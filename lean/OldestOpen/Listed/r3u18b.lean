import Mathlib
import OldestOpen.Euclid.BookI

/-!
# r3u18, half b: Apollonius, *Conics* I.27–49

Definitions relied on (Apollonius I, defs. 4–11 and the properties of the sections proved in I.11–16, which
Props. 27–49 use; the sections are taken in that form):
* A section is referred to a *diameter* and the *ordinate* direction conjugate to it. Every point of the plane is
  `V + x • d + y • e` (`Hb.pt`), with `V` the vertex, `d` a unit vector along the diameter (into the section) and `e`
  a unit vector along the ordinates, `d`, `e` independent (`Hb.Frame`). So `x` is the *abscissa* (the length cut
  off on the diameter from the vertex) and `|y|` the length of the *ordinate*. Statements whose content is about
  incidence, parallels, ratios on one line and lengths along the diameter or the ordinates are stated in these
  coordinates `(x, y)` (they are the same for every frame); statements about areas or oblique lengths use `Hb.pt`.
* With *upright side* (latus rectum) `p > 0`, the section is `F c p x y = y² − p x − c x² = 0`: the *parabola*
  has `c = 0`; with a signed number `A ≠ 0` and `c = −p/A`, it is the *hyperbola* when `A < 0` (transverse side
  `−A`, `y² = p x + (p/(−A)) x²`, I.12) and the *ellipse* when `A > 0` (transverse side `A`,
  `y² = p x − (p/A) x²`, I.13; the circle is the case `p = A`, `d ⊥ e`). The other end of the transverse side is
  `x = A`, the centre is `x = A/2`, the radius is `|A|/2`. The *second diameter* is the line through the centre
  parallel to the ordinates; the square on half of it is `|A| p / 4` (def. 11, I.15: it is the mean proportional
  between the sides of the figure).
* The *section* (`Hb.On`) is the branch through the vertex: `F = 0`, `x ≥ 0`. A hyperbola is one branch; the
  *opposite sections* (`A < 0`) are it and `Hb.On2`: `F = 0`, `x ≤ A` (I.14: same diameter and upright side).
  *Within* a section (`Hb.In`, `Hb.In2`): `F < 0` on the same side (`x > 0`, resp. `x < A`).
* A line through a point of the section in direction `(α, β) ≠ 0` *touches* it (def. of I.17: meets it and, produced,
  does not fall within it) when no point `(x + sα, y + sβ)` lies within (`Hb.Touches`, `Hb.Touches2`).
* "No other line falls between the tangent and the section" (I.32, 35, 36): every other line through the point of
  contact has points within the section.
* A proportion `a : b = c : d` of magnitudes is stated as `a d = b c` (Euclid VI.16) where it is a plain proportion,
  and with the source's divisions where it compounds ratios (I.39, I.40, I.41).
* Areas are Lebesgue measure (`OldestOpen.Euclid.area`) of triangles (convex hulls) and parallelograms (`Hb.pgram`).
  In I.41 the equiangular parallelograms are all drawn with sides along the same pair of unit vectors `u`, `w`
  (an equiangular parallelogram elsewhere is a congruent copy, of equal area).
-/

open OldestOpen.Euclid (Pt area)
open OldestOpen.Euclid.BookI.Prop39to42Aux (cross area_tri area_para area_T0_pos T0)

namespace OldestOpen.Listed.r3u18

namespace Hb

/-- `y² − p x − c x²`; the section is its zero set. -/
def F (c p x y : ℝ) : ℝ := y ^ 2 - p * x - c * x ^ 2

/-- The section (the branch through the vertex). -/
def On (c p x y : ℝ) : Prop := F c p x y = 0 ∧ 0 ≤ x

/-- Within the section. -/
def In (c p x y : ℝ) : Prop := F c p x y < 0 ∧ 0 < x

/-- The line through `(x, y)` in direction `(α, β)` touches the section at `(x, y)`. -/
def Touches (c p x y α β : ℝ) : Prop :=
  On c p x y ∧ (α ≠ 0 ∨ β ≠ 0) ∧ ∀ s : ℝ, ¬ In c p (x + s * α) (y + s * β)

/-- The opposite section of the hyperbola with transverse side `−A`. -/
def On2 (A p x y : ℝ) : Prop := F (-(p / A)) p x y = 0 ∧ x ≤ A

/-- Within the opposite section. -/
def In2 (A p x y : ℝ) : Prop := F (-(p / A)) p x y < 0 ∧ x < A

/-- Touching the opposite section. -/
def Touches2 (A p x y α β : ℝ) : Prop :=
  On2 A p x y ∧ (α ≠ 0 ∨ β ≠ 0) ∧ ∀ s : ℝ, ¬ In2 A p (x + s * α) (y + s * β)

/-- The linear coefficient of `F` along a line. -/
def Lt (c p x y α β : ℝ) : ℝ := 2 * y * β - α * (p + 2 * c * x)

/-- The point with abscissa `x` and ordinate `y`. -/
def pt (V d e : Pt) (x y : ℝ) : Pt := V + x • d + y • e

/-- Unit vectors along the diameter and the ordinates, not parallel. -/
def Frame (d e : Pt) : Prop := ‖d‖ = 1 ∧ ‖e‖ = 1 ∧ LinearIndependent ℝ ![d, e]

/-- The parallelogram with corner `O` and sides `v`, `w`. -/
noncomputable def pgram (O v w : Pt) : Set Pt := convexHull ℝ {O, O + v, O + v + w, O + w}

lemma F_line (c p x y α β s : ℝ) :
    F c p (x + s * α) (y + s * β) = F c p x y + s * Lt c p x y α β + s ^ 2 * (β ^ 2 - c * α ^ 2) := by
  unfold F Lt; ring

lemma not_yK {c p x y : ℝ} (hp : 0 < p) (hF : F c p x y = 0) (hy : y = 0) (hK : p + 2 * c * x = 0) :
    False := by
  unfold F at hF; subst hy
  have h1 : c * x = -p / 2 := by linarith
  have h2 : p * x = 0 := by
    have : c * x ^ 2 = (c * x) * x := by ring
    rw [this, h1] at hF; nlinarith
  have hx : x = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · exact h
  subst hx; simp at h1; linarith

lemma parab_x_nonneg {p x y : ℝ} (hp : 0 < p) (hF : F 0 p x y = 0) : 0 ≤ x := by
  unfold F at hF; nlinarith [sq_nonneg y]

lemma exists_in {c p x y α β : ℝ} (hp : 0 < p) (hO : On c p x y) (hL : Lt c p x y α β ≠ 0) :
    ∃ s : ℝ, In c p (x + s * α) (y + s * β) := by
  obtain ⟨hF, hx⟩ := hO
  have hL2 : 0 < (Lt c p x y α β) ^ 2 := by positivity
  have key : ∀ t : ℝ, 0 < t → (β ^ 2 - c * α ^ 2) * t < 1 →
      F c p (x + (-(Lt c p x y α β * t)) * α) (y + (-(Lt c p x y α β * t)) * β) < 0 := by
    intro t ht hQt
    have e : F c p (x + (-(Lt c p x y α β * t)) * α) (y + (-(Lt c p x y α β * t)) * β) =
        -((Lt c p x y α β) ^ 2 * t * (1 - (β ^ 2 - c * α ^ 2) * t)) := by
      rw [F_line, hF]; ring
    rw [e]
    have := sub_pos.2 hQt
    have : 0 < (Lt c p x y α β) ^ 2 * t * (1 - (β ^ 2 - c * α ^ 2) * t) := by positivity
    linarith
  have hQt : ∀ t : ℝ, 0 < t → t ≤ 1 / (|β ^ 2 - c * α ^ 2| + 1) → (β ^ 2 - c * α ^ 2) * t < 1 := by
    intro t ht h
    have h' : t * (|β ^ 2 - c * α ^ 2| + 1) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h
    have : (β ^ 2 - c * α ^ 2) * t ≤ |β ^ 2 - c * α ^ 2| * t :=
      mul_le_mul_of_nonneg_right (le_abs_self _) ht.le
    nlinarith
  rcases hx.lt_or_eq with hx | hx
  · set t := min (1 / (|β ^ 2 - c * α ^ 2| + 1)) (x / (|Lt c p x y α β * α| + 1)) with htdef
    have ht : 0 < t := lt_min (by positivity) (by positivity)
    have h1 : t ≤ 1 / (|β ^ 2 - c * α ^ 2| + 1) := min_le_left _ _
    have h2 : t ≤ x / (|Lt c p x y α β * α| + 1) := min_le_right _ _
    refine ⟨-(Lt c p x y α β * t), key t ht (hQt t ht h1), ?_⟩
    have h2' : t * (|Lt c p x y α β * α| + 1) ≤ x := by rwa [le_div_iff₀ (by positivity)] at h2
    have h3 : t * (Lt c p x y α β * α) ≤ t * |Lt c p x y α β * α| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
    nlinarith
  · subst hx
    have hy : y = 0 := by
      unfold F at hF
      have : y ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    subst hy
    have hLα : Lt c p 0 0 α β = -(α * p) := by unfold Lt; ring
    have hα : α ≠ 0 := by intro h0; apply hL; rw [hLα, h0]; ring
    have ht : (0 : ℝ) < 1 / (|β ^ 2 - c * α ^ 2| + 1) := by positivity
    refine ⟨-(Lt c p 0 0 α β * (1 / (|β ^ 2 - c * α ^ 2| + 1))), key _ ht (hQt _ ht le_rfl), ?_⟩
    rw [hLα]
    have : (0 : ℝ) + -(-(α * p) * (1 / (|β ^ 2 - c * α ^ 2| + 1))) * α =
        α ^ 2 * p * (1 / (|β ^ 2 - c * α ^ 2| + 1)) := by ring
    rw [this]
    have : 0 < α ^ 2 := lt_of_le_of_ne (sq_nonneg α) (Ne.symm (pow_ne_zero 2 hα))
    positivity

lemma L_of_touch {c p x y α β : ℝ} (hp : 0 < p) (hT : Touches c p x y α β) : Lt c p x y α β = 0 := by
  by_contra h
  obtain ⟨s, hs⟩ := exists_in hp hT.1 h
  exact hT.2.2 s hs

lemma Q_eq {c p x y α β : ℝ} (hF : F c p x y = 0) (hL : Lt c p x y α β = 0) :
    4 * y ^ 2 * (β ^ 2 - c * α ^ 2) = α ^ 2 * p ^ 2 := by
  unfold F Lt at *
  linear_combination (2 * y * β + α * (p + 2 * c * x)) * hL - 4 * c * α ^ 2 * hF

lemma alpha_zero_of_y0 {c p x y α β : ℝ} (hp : 0 < p) (hF : F c p x y = 0) (hL : Lt c p x y α β = 0)
    (hy : y = 0) : α = 0 := by
  by_contra hα
  apply not_yK hp hF hy
  unfold Lt at hL; rw [hy] at hL
  have : α * (p + 2 * c * x) = 0 := by linear_combination -hL
  exact (mul_eq_zero.1 this).resolve_left hα

lemma Q_nonneg {c p x y α β : ℝ} (hp : 0 < p) (hF : F c p x y = 0) (hL : Lt c p x y α β = 0) :
    0 ≤ β ^ 2 - c * α ^ 2 := by
  by_cases hy : y = 0
  · rw [alpha_zero_of_y0 hp hF hL hy]; simp; positivity
  · have h4 := Q_eq hF hL
    have : 0 < 4 * y ^ 2 := by
      have := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy)); linarith
    by_contra hneg; push Not at hneg
    nlinarith [sq_nonneg (α * p)]

lemma Q_pos {c p x y α β : ℝ} (hp : 0 < p) (hF : F c p x y = 0) (hL : Lt c p x y α β = 0)
    (hd : α ≠ 0 ∨ β ≠ 0) : 0 < β ^ 2 - c * α ^ 2 := by
  by_cases hy : y = 0
  · have hα := alpha_zero_of_y0 hp hF hL hy
    have hβ : β ≠ 0 := hd.resolve_left (not_not.2 hα)
    rw [hα]; simp; exact lt_of_le_of_ne (sq_nonneg β) (Ne.symm (pow_ne_zero 2 hβ))
  · rcases eq_or_ne α 0 with hα | hα
    · have hβ : β ≠ 0 := hd.resolve_left (not_not.2 hα)
      rw [hα]; simp; exact lt_of_le_of_ne (sq_nonneg β) (Ne.symm (pow_ne_zero 2 hβ))
    · have h4 := Q_eq hF hL
      have hap : 0 < α ^ 2 * p ^ 2 := by
        have := lt_of_le_of_ne (sq_nonneg α) (Ne.symm (pow_ne_zero 2 hα)); positivity
      have : 0 < 4 * y ^ 2 := by
        have := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy)); linarith
      by_contra hneg; push Not at hneg
      nlinarith

lemma touch_of_L {c p x y α β : ℝ} (hp : 0 < p) (hO : On c p x y) (hL : Lt c p x y α β = 0)
    (hd : α ≠ 0 ∨ β ≠ 0) : Touches c p x y α β := by
  refine ⟨hO, hd, fun s hs => ?_⟩
  have hQ := Q_nonneg hp hO.1 hL
  have h := hs.1
  rw [F_line, hO.1, hL] at h
  nlinarith [mul_nonneg (sq_nonneg s) hQ]

lemma L_ne_of_not_par {c p x y α β α' β' : ℝ} (hp : 0 < p) (hF : F c p x y = 0)
    (hL : Lt c p x y α β = 0) (hn : α' * β - β' * α ≠ 0) : Lt c p x y α' β' ≠ 0 := by
  intro h'
  unfold Lt at hL h'
  have hy : y * (α' * β - β' * α) = 0 := by linear_combination (α' / 2) * hL - (α / 2) * h'
  have hK : (p + 2 * c * x) * (α' * β - β' * α) = 0 := by linear_combination β' * hL - β * h'
  exact not_yK hp hF ((mul_eq_zero.1 hy).resolve_right hn) ((mul_eq_zero.1 hK).resolve_right hn)

lemma no_other {c p x y α β : ℝ} (hp : 0 < p) (hO : On c p x y) (hL : Lt c p x y α β = 0) :
    ∀ α' β' : ℝ, α' * β - β' * α ≠ 0 → ∃ s, In c p (x + s * α') (y + s * β') :=
  fun _ _ hn => exists_in hp hO (L_ne_of_not_par hp hO.1 hL hn)

/-! Central sections, `c = −p/A`. -/

lemma hAp {A p : ℝ} (hA : A ≠ 0) : A * (p / A) = p := by field_simp

lemma keyF {A p x y : ℝ} (hA : A ≠ 0) (h : F (-(p / A)) p x y = 0) : A * y ^ 2 = p * x * (A - x) := by
  have h' := hAp (p := p) hA
  unfold F at h; linear_combination A * h - x ^ 2 * h'

lemma keyL {A p x y α β : ℝ} (hA : A ≠ 0) (h : Lt (-(p / A)) p x y α β = 0) :
    A * y * β = -p * (x - A / 2) * α := by
  have h' := hAp (p := p) hA
  unfold Lt at h; linear_combination (A / 2) * h - α * x * h'

lemma keyL' {A p x y α β : ℝ} (hA : A ≠ 0) (h : A * y * β = -p * (x - A / 2) * α) :
    Lt (-(p / A)) p x y α β = 0 := by
  have h' := hAp (p := p) hA
  have : A * Lt (-(p / A)) p x y α β = 0 := by unfold Lt; linear_combination 2 * h + 2 * α * x * h'
  exact (mul_eq_zero.1 this).resolve_left hA

lemma F_refl {A p x y : ℝ} (hA : A ≠ 0) : F (-(p / A)) p (A - x) (-y) = F (-(p / A)) p x y := by
  have h' := hAp (p := p) hA
  unfold F; linear_combination (A - 2 * x) * h'

lemma refl_on {A p x y : ℝ} (hA : A ≠ 0) (h : On (-(p / A)) p x y) : On2 A p (A - x) (-y) :=
  ⟨by rw [F_refl hA]; exact h.1, by linarith [h.2]⟩

lemma refl_on2 {A p x y : ℝ} (hA : A ≠ 0) (h : On2 A p x y) : On (-(p / A)) p (A - x) (-y) :=
  ⟨by rw [F_refl hA]; exact h.1, by linarith [h.2]⟩

lemma refl_in {A p x y : ℝ} (hA : A ≠ 0) (h : In (-(p / A)) p x y) : In2 A p (A - x) (-y) :=
  ⟨by rw [F_refl hA]; exact h.1, by linarith [h.2]⟩

lemma touch2_refl {A p x y α β : ℝ} (hA : A ≠ 0) (hT : Touches2 A p x y α β) :
    Touches (-(p / A)) p (A - x) (-y) (-α) (-β) := by
  obtain ⟨hO, hd, hn⟩ := hT
  refine ⟨refl_on2 hA hO, ?_, fun s hs => hn s ?_⟩
  · rcases hd with h | h
    · exact Or.inl (neg_ne_zero.2 h)
    · exact Or.inr (neg_ne_zero.2 h)
  · have e : In (-(p / A)) p (A - (x + s * α)) (-(y + s * β)) := by convert hs using 2 <;> ring
    have := refl_in hA e
    convert this using 2 <;> ring

lemma keyL_t {A p x y α β : ℝ} (hA : A ≠ 0) (hp : 0 < p) (hT : Touches (-(p / A)) p x y α β) :
    A * y * β = -p * (x - A / 2) * α := keyL hA (L_of_touch hp hT)

lemma keyL_t2 {A p x y α β : ℝ} (hA : A ≠ 0) (hp : 0 < p) (hT : Touches2 A p x y α β) :
    A * y * β = -p * (x - A / 2) * α := by
  have := keyL hA (L_of_touch hp (touch2_refl hA hT))
  linear_combination this

lemma F_pos_strip {A p x y : ℝ} (hA : A < 0) (hp : 0 < p) (h1 : A < x) (h2 : x < 0) :
    0 < F (-(p / A)) p x y := by
  have h' := hAp (p := p) hA.ne
  have e : A * F (-(p / A)) p x y = A * y ^ 2 - p * x * (A - x) := by
    unfold F; linear_combination x ^ 2 * h'
  have h3 : 0 < x * (A - x) := mul_pos_of_neg_of_neg h2 (by linarith)
  have h4 : A * y ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA.le (sq_nonneg y)
  have h5 : A * F (-(p / A)) p x y < 0 := by rw [e]; nlinarith [mul_pos hp h3]
  by_contra hF; push Not at hF
  nlinarith

lemma quad_fac {Q L F0 r : ℝ} (hQ : Q ≠ 0) (hr2 : r ^ 2 = L ^ 2 - 4 * Q * F0) (s : ℝ) :
    F0 + s * L + s ^ 2 * Q = Q * (s - (-L + r) / (2 * Q)) * (s - (-L - r) / (2 * Q)) := by
  have e : Q * (s - (-L + r) / (2 * Q)) * (s - (-L - r) / (2 * Q)) =
      Q * s ^ 2 + L * s + (L ^ 2 - r ^ 2) / (4 * Q) := by
    field_simp; ring
  rw [e, hr2]; field_simp; ring

lemma opp_core {A p x1 y1 α β x0 y0 : ℝ} (hA : A < 0) (hp : 0 < p)
    (hT : Touches (-(p / A)) p x1 y1 α β) (hin : In2 A p x0 y0) :
    ∃ s1 s2 : ℝ, 0 < s1 ∧ s2 < 0 ∧ On2 A p (x0 + s1 * α) (y0 + s1 * β) ∧
      On2 A p (x0 + s2 * α) (y0 + s2 * β) := by
  have hL := L_of_touch hp hT
  have hQ := Q_pos hp hT.1.1 hL hT.2.1
  obtain ⟨hF0, hx0⟩ := hin
  have hG := fun s => F_line (-(p / A)) p x0 y0 α β s
  generalize F (-(p / A)) p x0 y0 = F0 at hG hF0
  generalize Lt (-(p / A)) p x0 y0 α β = L0 at hG
  generalize β ^ 2 - -(p / A) * α ^ 2 = Q at hG hQ
  have hD : 0 < L0 ^ 2 - 4 * Q * F0 := by nlinarith [sq_nonneg L0, mul_pos hQ (neg_pos.2 hF0)]
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = L0 ^ 2 - 4 * Q * F0 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt hD.le⟩
  have hr : |L0| < r := by
    have h1 : |L0| ^ 2 < r ^ 2 := by rw [sq_abs, hr2]; nlinarith [mul_pos hQ (neg_pos.2 hF0)]
    exact lt_of_pow_lt_pow_left₀ 2 hr0 h1
  have hfac : ∀ s, F (-(p / A)) p (x0 + s * α) (y0 + s * β) =
      Q * (s - (-L0 + r) / (2 * Q)) * (s - (-L0 - r) / (2 * Q)) :=
    fun s => (hG s).trans (quad_fac hQ.ne' hr2 s)
  have hs1 : 0 < (-L0 + r) / (2 * Q) := div_pos (by linarith [le_abs_self L0]) (by linarith)
  have hs2 : (-L0 - r) / (2 * Q) < 0 := div_neg_of_neg_of_pos (by linarith [neg_le_abs L0]) (by linarith)
  generalize (-L0 + r) / (2 * Q) = s1 at hfac hs1
  generalize (-L0 - r) / (2 * Q) = s2 at hfac hs2
  have hroot : ∀ s, (s = s1 ∨ s = s2) → F (-(p / A)) p (x0 + s * α) (y0 + s * β) = 0 := by
    rintro s (rfl | rfl) <;> rw [hfac] <;> ring
  have hbr : ∀ s, (s = s1 ∨ s = s2) → x0 + s * α ≤ A := by
    intro s hs
    have h0 := hroot s hs
    by_contra hgt; push Not at hgt
    by_cases hneg : x0 + s * α < 0
    · exact (F_pos_strip hA hp hgt hneg).ne' h0
    · push Not at hneg
      have hsα : 0 < s * α := by linarith
      set lam := (A / 2 - x0) / (s * α) with hlam
      have hl0 : 0 < lam := div_pos (by linarith) hsα
      have hl1 : lam < 1 := (div_lt_one hsα).2 (by linarith)
      have hx : x0 + (lam * s) * α = A / 2 := by
        rw [mul_assoc, hlam, div_mul_cancel₀ _ hsα.ne']; ring
      have hneg' : F (-(p / A)) p (x0 + (lam * s) * α) (y0 + (lam * s) * β) < 0 := by
        rw [hfac]
        have hb : lam * s - s1 < 0 ∧ 0 < lam * s - s2 := by
          rcases hs with rfl | rfl
          · constructor <;> nlinarith [mul_pos hl0 hs1, mul_lt_mul_of_pos_right hl1 hs1]
          · constructor <;> nlinarith [mul_neg_of_pos_of_neg hl0 hs2,
              mul_pos_of_neg_of_neg (sub_neg.2 hl1) hs2]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hQ hb.1) hb.2
      have hpos : 0 < F (-(p / A)) p (x0 + (lam * s) * α) (y0 + (lam * s) * β) :=
        F_pos_strip hA hp (by rw [hx]; linarith) (by rw [hx]; linarith)
      linarith
  exact ⟨s1, s2, hs1, hs2, ⟨hroot s1 (Or.inl rfl), hbr s1 (Or.inl rfl)⟩,
    ⟨hroot s2 (Or.inr rfl), hbr s2 (Or.inr rfl)⟩⟩

lemma harm {A p x1 y1 α β s xe : ℝ} (hA : A ≠ 0) (hp : 0 < p) (hT : Touches (-(p / A)) p x1 y1 α β)
    (hs : y1 + s * β = 0) (hxe : xe = x1 + s * α) : xe * (A - 2 * x1) = -(A * x1) := by
  have kL := keyL_t hA hp hT
  have kF := keyF hA hT.1.1
  have : p * (xe * (A - 2 * x1) + A * x1) = 0 := by
    linear_combination (-2 * s) * kL - 2 * kF + 2 * A * y1 * hs - 2 * p * (x1 - A / 2) * hxe
  have := (mul_eq_zero.1 this).resolve_left hp.ne'
  linarith

lemma sec_core {A p x1 y1 α β s yz : ℝ} (hA : A ≠ 0) (hp : 0 < p) (hT : Touches (-(p / A)) p x1 y1 α β)
    (hx : x1 + s * α = A / 2) (hyz : yz = y1 + s * β) :
    A * y1 * (yz - y1) = p * (x1 - A / 2) ^ 2 ∧ y1 * yz = p * A / 4 := by
  have kL := keyL_t hA hp hT
  have kF := keyF hA hT.1.1
  have k2 : A * y1 * (yz - y1) = p * (x1 - A / 2) ^ 2 := by
    linear_combination s * kL + A * y1 * hyz - p * (x1 - A / 2) * hx
  refine ⟨k2, ?_⟩
  have : A * (y1 * yz) = A * (p * A / 4) := by linear_combination k2 + kF
  exact mul_left_cancel₀ hA this

lemma bisect_core {A p x1 y1 α β x y t : ℝ} (hA : A ≠ 0) (hp : 0 < p)
    (hL : A * y1 * β = -p * (x1 - A / 2) * α) (hd : α ≠ 0 ∨ β ≠ 0)
    (hP : A * y ^ 2 = p * x * (A - x)) (hQ : A * (y + t * β) ^ 2 = p * (x + t * α) * (A - (x + t * α)))
    (ht : t ≠ 0) : (x + t * α / 2 - A / 2) * y1 - (y + t * β / 2) * (x1 - A / 2) = 0 := by
  have h2 : t * (2 * (A * (y + t * β / 2) * β + p * (x + t * α / 2 - A / 2) * α)) = 0 := by
    linear_combination hQ - hP
  have hM : A * (y + t * β / 2) * β + p * (x + t * α / 2 - A / 2) * α = 0 := by
    have := (mul_eq_zero.1 h2).resolve_left ht; linarith
  have hL' : A * y1 * β + p * (x1 - A / 2) * α = 0 := by linear_combination hL
  have e1 : ((x + t * α / 2 - A / 2) * y1 - (y + t * β / 2) * (x1 - A / 2)) * (p * α) = 0 := by
    linear_combination y1 * hM - (y + t * β / 2) * hL'
  have e2 : ((x + t * α / 2 - A / 2) * y1 - (y + t * β / 2) * (x1 - A / 2)) * (A * β) = 0 := by
    linear_combination (x + t * α / 2 - A / 2) * hL' - (x1 - A / 2) * hM
  rcases hd with h | h
  · exact (mul_eq_zero.1 e1).resolve_right (mul_ne_zero hp.ne' h)
  · exact (mul_eq_zero.1 e2).resolve_right (mul_ne_zero hA h)

/-! Plane geometry: coordinates and areas. -/

lemma pt_sub (V d e : Pt) (a b a' b' : ℝ) :
    pt V d e a b - pt V d e a' b' = (a - a') • d + (b - b') • e := by
  simp only [pt, sub_smul]; abel

lemma cross_comb (d e : Pt) (a b c f : ℝ) :
    cross (a • d + b • e) (c • d + f • e) = (a * f - b * c) * cross d e := by
  unfold cross; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma cross_smul (u w : Pt) (a b : ℝ) : cross (a • u) (b • w) = a * b * cross u w := by
  unfold cross; simp only [PiLp.smul_apply, smul_eq_mul]; ring

lemma area_tri_pt (V d e : Pt) (a1 b1 a2 b2 a3 b3 : ℝ) :
    area (convexHull ℝ {pt V d e a1 b1, pt V d e a2 b2, pt V d e a3 b3}) =
      |(a1 - a2) * (b3 - b2) - (b1 - b2) * (a3 - a2)| * (|cross d e| * area T0) := by
  rw [area_tri, pt_sub, pt_sub, cross_comb, abs_mul, mul_assoc]

lemma area_pgram' (O v w : Pt) : area (pgram O v w) = 2 * (|cross v w| * area T0) := by
  have h := area_para (O + v) O (O + w)
  have e1 : O + v + (O + w) - O = O + v + w := by abel
  have e2 : O + v - O = v := by abel
  have e3 : O + w - O = w := by abel
  rw [e1, e2, e3] at h
  have hs : ({O, O + v, O + v + w, O + w} : Set Pt) = {O + v, O, O + w, O + v + w} := by
    ext X; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [pgram, hs, h]

lemma area_pg_smul (O u w : Pt) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    area (pgram O (a • u) (b • w)) = 2 * (a * b * (|cross u w| * area T0)) := by
  rw [area_pgram', cross_smul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring

lemma dist_pt (V d e : Pt) (a b a' b' : ℝ) :
    dist (pt V d e a b) (pt V d e a' b') = ‖(a - a') • d + (b - b') • e‖ := by
  rw [dist_eq_norm, pt_sub]

lemma tri43 {A p x1 y1 α β x2 y2 s t t' : ℝ} (hA : A ≠ 0) (hp : 0 < p)
    (hL : A * y1 * β = -p * (x1 - A / 2) * α) (hy1 : y1 ≠ 0) (hu1 : x1 - A / 2 ≠ 0)
    (hF2 : A * y2 ^ 2 = p * x2 * (A - x2)) (hs : y2 + s * β = 0) (ht' : A / 2 + t' * (x1 - A / 2) = x2)
    (ht : |t * (x1 - A / 2)| = |A / 2|) :
    (A < 0 → |y2 * (s * α)| = |(A / 2 - x2) * (t' * y1)| - |(A / 2) * (t * y1)|) ∧
    (0 < A → |y2 * (s * α)| + |(A / 2 - x2) * (t' * y1)| = |(A / 2) * (t * y1)|) := by
  have hsα : p * (x1 - A / 2) * (s * α) = A * y1 * y2 := by linear_combination s * hL - A * y1 * hs
  have hX : |y2 * (s * α)| * (p * |x1 - A / 2|) = |A| * |y1| * y2 ^ 2 := by
    have e : y2 * (s * α) * (p * (x1 - A / 2)) = A * y1 * y2 ^ 2 := by linear_combination y2 * hsα
    calc |y2 * (s * α)| * (p * |x1 - A / 2|) = |y2 * (s * α) * (p * (x1 - A / 2))| := by
          rw [abs_mul (y2 * (s * α)), abs_mul p, abs_of_pos hp]
      _ = |A * y1 * y2 ^ 2| := by rw [e]
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y2)]
  have hY : |(A / 2 - x2) * (t' * y1)| * |x1 - A / 2| = (x2 - A / 2) ^ 2 * |y1| := by
    have e : (A / 2 - x2) * (t' * y1) * (x1 - A / 2) = -((x2 - A / 2) ^ 2 * y1) := by
      linear_combination (A / 2 - x2) * y1 * ht'
    calc |(A / 2 - x2) * (t' * y1)| * |x1 - A / 2| = |(A / 2 - x2) * (t' * y1) * (x1 - A / 2)| :=
          (abs_mul _ _).symm
      _ = |-((x2 - A / 2) ^ 2 * y1)| := by rw [e]
      _ = _ := by rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hZ : |(A / 2) * (t * y1)| * |x1 - A / 2| = (A / 2) ^ 2 * |y1| := by
    calc |(A / 2) * (t * y1)| * |x1 - A / 2| = |A / 2| * |t * (x1 - A / 2)| * |y1| := by
          rw [abs_mul, abs_mul t, abs_mul t]; ring
      _ = |A / 2| * |A / 2| * |y1| := by rw [ht]
      _ = (A / 2) ^ 2 * |y1| := by rw [abs_mul_abs_self, sq]
  have hF2' : A * y2 ^ 2 + p * (x2 - A / 2) ^ 2 = p * (A / 2) ^ 2 := by linear_combination hF2
  have hpu : 0 < p * |x1 - A / 2| := mul_pos hp (abs_pos.2 hu1)
  have e1 : |(A / 2 - x2) * (t' * y1)| * (p * |x1 - A / 2|) = p * ((x2 - A / 2) ^ 2 * |y1|) := by
    rw [← hY]; ring
  have e2 : |(A / 2) * (t * y1)| * (p * |x1 - A / 2|) = p * ((A / 2) ^ 2 * |y1|) := by
    rw [← hZ]; ring
  constructor
  · intro hn
    apply mul_right_cancel₀ hpu.ne'
    rw [hX, sub_mul, e1, e2, abs_of_neg hn]
    linear_combination (-|y1|) * hF2'
  · intro hpos
    apply mul_right_cancel₀ hpu.ne'
    rw [add_mul, hX, e1, e2, abs_of_pos hpos]
    linear_combination |y1| * hF2'

lemma tri45 {A p x1 y1 α β s yl x2 y2 s' ye t' : ℝ} (hA : A ≠ 0) (hp : 0 < p)
    (hF1 : A * y1 ^ 2 = p * x1 * (A - x1)) (hL : A * y1 * β = -p * (x1 - A / 2) * α)
    (hF2 : A * y2 ^ 2 = p * x2 * (A - x2)) (hs : x1 + s * α = A / 2) (hl : yl = y1 + s * β)
    (hs' : x2 + s' * α = A / 2) (he : ye = y2 + s' * β) (ht' : t' * y1 = y2) (hy1 : y1 ≠ 0) :
    (A < 0 → |(x2 - A / 2) * (y2 - ye)| = |y2 * (t' * (x1 - A / 2))| + |(x1 - A / 2) * yl|) ∧
    (0 < A → |(x2 - A / 2) * (y2 - ye)| + |y2 * (t' * (x1 - A / 2))| = |(x1 - A / 2) * yl|) := by
  have hsb : A * y1 * (s' * β) = p * (x1 - A / 2) * (x2 - A / 2) := by
    linear_combination s' * hL - p * (x1 - A / 2) * hs'
  have hyl : A * y1 * yl = p * (A / 2) ^ 2 := by
    linear_combination A * y1 * hl + s * hL - p * (x1 - A / 2) * hs + hF1
  have hX : |(x2 - A / 2) * (y2 - ye)| * (|A| * |y1|) = p * |x1 - A / 2| * (x2 - A / 2) ^ 2 := by
    have e : (x2 - A / 2) * (y2 - ye) * (A * y1) = -(p * (x1 - A / 2) * (x2 - A / 2) ^ 2) := by
      linear_combination (-(x2 - A / 2)) * hsb - (x2 - A / 2) * A * y1 * he
    calc |(x2 - A / 2) * (y2 - ye)| * (|A| * |y1|) = |(x2 - A / 2) * (y2 - ye) * (A * y1)| := by
          rw [abs_mul _ (A * y1), abs_mul A]
      _ = |-(p * (x1 - A / 2) * (x2 - A / 2) ^ 2)| := by rw [e]
      _ = _ := by rw [abs_neg, abs_mul, abs_mul, abs_of_pos hp, abs_of_nonneg (sq_nonneg (x2 - A / 2))]
  have hY : |y2 * (t' * (x1 - A / 2))| * (|A| * |y1|) = |A| * |x1 - A / 2| * y2 ^ 2 := by
    have e : y2 * (t' * (x1 - A / 2)) * (A * y1) = A * (x1 - A / 2) * y2 ^ 2 := by
      linear_combination A * (x1 - A / 2) * y2 * ht'
    calc |y2 * (t' * (x1 - A / 2))| * (|A| * |y1|) = |y2 * (t' * (x1 - A / 2)) * (A * y1)| := by
          rw [abs_mul _ (A * y1), abs_mul A]
      _ = |A * (x1 - A / 2) * y2 ^ 2| := by rw [e]
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y2)]
  have hZ : |(x1 - A / 2) * yl| * (|A| * |y1|) = |x1 - A / 2| * (p * (A / 2) ^ 2) := by
    calc |(x1 - A / 2) * yl| * (|A| * |y1|) = |x1 - A / 2| * |A * y1 * yl| := by
          rw [abs_mul (x1 - A / 2), abs_mul (A * y1), abs_mul A]; ring
      _ = _ := by rw [hyl, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p * (A / 2) ^ 2)]
  have hF2' : A * y2 ^ 2 + p * (x2 - A / 2) ^ 2 = p * (A / 2) ^ 2 := by linear_combination hF2
  have hAy : 0 < |A| * |y1| := mul_pos (abs_pos.2 hA) (abs_pos.2 hy1)
  constructor
  · intro hn
    apply mul_right_cancel₀ hAy.ne'
    rw [add_mul, hX, hY, hZ, abs_of_neg hn]
    linear_combination |x1 - A / 2| * hF2'
  · intro hpos
    apply mul_right_cancel₀ hAy.ne'
    rw [add_mul, hX, hY, hZ, abs_of_pos hpos]
    linear_combination |x1 - A / 2| * hF2'

end Hb

open Hb (pt)

/-! ### The propositions -/

/-- apollonius-conics-books-i-iv-i-27 (I.27): "If a straight line cuts the diameter of a parabola, produced both
ways it will meet the section." A line through a point of the diameter within the section (abscissa `x0 > 0`), not
parallel to the diameter, meets the parabola on both sides of that point. -/
def c26 : Prop :=
  ∀ p x0 α β : ℝ, 0 < p → 0 < x0 → β ≠ 0 →
    ∃ s1 s2 : ℝ, 0 < s1 ∧ s2 < 0 ∧ Hb.On 0 p (x0 + s1 * α) (s1 * β) ∧ Hb.On 0 p (x0 + s2 * α) (s2 * β)

theorem c26_true : c26 := by
  intro p x0 α β hp hx0 hβ
  have hG : ∀ s, Hb.F 0 p (x0 + s * α) (s * β) = -(p * x0) + s * (-(p * α)) + s ^ 2 * (β ^ 2) := by
    intro s; unfold Hb.F; ring
  have hQ : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  have hb2 : 0 < β ^ 2 := lt_of_le_of_ne (sq_nonneg β) (Ne.symm hQ)
  have hD : 0 ≤ (-(p * α)) ^ 2 - 4 * β ^ 2 * (-(p * x0)) := by
    nlinarith [sq_nonneg (p * α), mul_pos (mul_pos hb2 hp) hx0]
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = (-(p * α)) ^ 2 - 4 * β ^ 2 * (-(p * x0)) :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt hD⟩
  have hr : |p * α| < r := by
    have h1 : |p * α| ^ 2 < r ^ 2 := by rw [sq_abs, hr2]; nlinarith [mul_pos (mul_pos hb2 hp) hx0]
    exact lt_of_pow_lt_pow_left₀ 2 hr0 h1
  have hon : ∀ s, -(p * x0) + s * (-(p * α)) + s ^ 2 * (β ^ 2) = 0 → Hb.On 0 p (x0 + s * α) (s * β) := by
    intro s hs
    have hF : Hb.F 0 p (x0 + s * α) (s * β) = 0 := by rw [hG]; exact hs
    exact ⟨hF, Hb.parab_x_nonneg hp hF⟩
  have h2b : 0 < 2 * β ^ 2 := by linarith
  refine ⟨(-(-(p * α)) + r) / (2 * β ^ 2), (-(-(p * α)) - r) / (2 * β ^ 2), ?_, ?_, hon _ ?_, hon _ ?_⟩
  · apply div_pos _ h2b; linarith [neg_le_abs (p * α)]
  · apply div_neg_of_neg_of_pos _ h2b; linarith [le_abs_self (p * α)]
  · rw [Hb.quad_fac hQ hr2]; ring
  · rw [Hb.quad_fac hQ hr2]; ring

/-- apollonius-conics-books-i-iv-i-28 (I.28): "If a straight line touches one of the opposite sections, and a point
is taken within the other section, and through it a straight line is drawn parallel to the tangent, this produced
both ways will meet the section." Either section may be the one touched. -/
def c27 : Prop :=
  ∀ A p : ℝ, A < 0 → 0 < p →
    (∀ x1 y1 α β x0 y0 : ℝ, Hb.Touches (-(p / A)) p x1 y1 α β → Hb.In2 A p x0 y0 →
      ∃ s1 s2 : ℝ, 0 < s1 ∧ s2 < 0 ∧ Hb.On2 A p (x0 + s1 * α) (y0 + s1 * β) ∧
        Hb.On2 A p (x0 + s2 * α) (y0 + s2 * β)) ∧
    (∀ x1 y1 α β x0 y0 : ℝ, Hb.Touches2 A p x1 y1 α β → Hb.In (-(p / A)) p x0 y0 →
      ∃ s1 s2 : ℝ, 0 < s1 ∧ s2 < 0 ∧ Hb.On (-(p / A)) p (x0 + s1 * α) (y0 + s1 * β) ∧
        Hb.On (-(p / A)) p (x0 + s2 * α) (y0 + s2 * β))

theorem c27_true : c27 := by
  intro A p hA hp
  refine ⟨fun x1 y1 α β x0 y0 hT hin => Hb.opp_core hA hp hT hin, fun x1 y1 α β x0 y0 hT hin => ?_⟩
  obtain ⟨s1, s2, h1, h2, ho1, ho2⟩ :=
    Hb.opp_core hA hp (Hb.touch2_refl hA.ne hT) (Hb.refl_in hA.ne hin)
  refine ⟨s1, s2, h1, h2, ?_, ?_⟩
  · have := Hb.refl_on2 hA.ne ho1; convert this using 2 <;> ring
  · have := Hb.refl_on2 hA.ne ho2; convert this using 2 <;> ring

/-- apollonius-conics-books-i-iv-i-29 (I.29): "If in opposite sections a straight line through the centre meets
either of the sections, produced it will cut the other section." The centre is `(A/2, 0)`. -/
def c28 : Prop :=
  ∀ A p : ℝ, A < 0 → 0 < p →
    (∀ x y : ℝ, Hb.On (-(p / A)) p x y → ∃ s : ℝ, Hb.On2 A p (A / 2 + s * (x - A / 2)) (s * y)) ∧
    (∀ x y : ℝ, Hb.On2 A p x y → ∃ s : ℝ, Hb.On (-(p / A)) p (A / 2 + s * (x - A / 2)) (s * y))

theorem c28_true : c28 := by
  intro A p hA hp
  refine ⟨fun x y h => ⟨-1, ?_⟩, fun x y h => ⟨-1, ?_⟩⟩
  · have := Hb.refl_on hA.ne h; convert this using 2 <;> ring
  · have := Hb.refl_on2 hA.ne h; convert this using 2 <;> ring

/-- apollonius-conics-books-i-iv-i-30 (I.30): "If in an ellipse or in opposite sections a straight line is drawn on
both sides of the centre meeting the section, it will be bisected at the centre." For two points of the section
(the ellipse, `A > 0`, or both opposite sections, `A < 0`: `F = 0`) with the centre strictly between them on their
segment, the centre is the midpoint. -/
def c29 : Prop :=
  ∀ A p : ℝ, A ≠ 0 → 0 < p → ∀ x1 y1 x2 y2 t : ℝ,
    Hb.F (-(p / A)) p x1 y1 = 0 → Hb.F (-(p / A)) p x2 y2 = 0 → 0 < t → t < 1 →
    x1 + t * (x2 - x1) = A / 2 → y1 + t * (y2 - y1) = 0 →
    x1 + x2 = A ∧ y1 + y2 = 0

theorem c29_true : c29 := by
  intro A p hA hp x1 y1 x2 y2 t h1 h2 _ _ hx hy
  have k1 := Hb.keyF hA h1
  have k2 := Hb.keyF hA h2
  have g1 : A * y1 ^ 2 + p * (x1 - A / 2) ^ 2 = p * A ^ 2 / 4 := by linear_combination k1
  have g2 : A * y2 ^ 2 + p * (x2 - A / 2) ^ 2 = p * A ^ 2 / 4 := by linear_combination k2
  have hu : (1 - t) * (x1 - A / 2) = -(t * (x2 - A / 2)) := by linear_combination hx
  have hv : (1 - t) * y1 = -(t * y2) := by linear_combination hy
  have key : (1 - 2 * t) * (p * A ^ 2 / 4) = 0 := by
    linear_combination (-(1 - t) ^ 2) * g1 + t ^ 2 * g2 + A * ((1 - t) * y1 - t * y2) * hv +
      p * ((1 - t) * (x1 - A / 2) - t * (x2 - A / 2)) * hu
  have hpa : p * A ^ 2 / 4 ≠ 0 := div_ne_zero (mul_ne_zero hp.ne' (pow_ne_zero 2 hA)) four_ne_zero
  have ht : t = 1 / 2 := by have := (mul_eq_zero.1 key).resolve_right hpa; linarith
  rw [ht] at hx hy
  constructor <;> linarith

/-- apollonius-conics-books-i-iv-i-31 (I.31): "If on the transverse side of the figure of a hyperbola a point is
taken cutting off from the vertex of the section a straight line not less than half the transverse side of the
figure, and a straight line falls from it to the section, this produced will fall within the section on the parts
following it." With `Γ = (−g, 0)`, `−A/2 ≤ g ≤ −A`, and `Δ` on the hyperbola, every point of `ΓΔ` produced beyond
`Δ` is within the section. -/
def c30 : Prop :=
  ∀ A p g x1 y1 : ℝ, A < 0 → 0 < p → -A / 2 ≤ g → g ≤ -A → Hb.On (-(p / A)) p x1 y1 →
    ∀ s : ℝ, 1 < s → Hb.In (-(p / A)) p (-g + s * (x1 + g)) (s * y1)

theorem c30_true : c30 := by
  intro A p g x1 y1 hA hp hg1 hg2 hO s hs
  have kF := Hb.keyF hA.ne hO.1
  have h' := Hb.hAp (p := p) hA.ne
  have hx1 := hO.2
  have hg : 0 < g := by linarith
  have hX : 0 < -g + s * (x1 + g) := by nlinarith [mul_pos (sub_pos.2 hs) (by linarith : 0 < x1 + g)]
  refine ⟨?_, hX⟩
  have hAF : A * Hb.F (-(p / A)) p (-g + s * (x1 + g)) (s * y1) =
      p * ((g * (A + g)) * (1 - s) + (x1 * (A + 2 * g) + g ^ 2) * (s * (s - 1))) := by
    unfold Hb.F; linear_combination s ^ 2 * kF + (-g + s * (x1 + g)) ^ 2 * h'
  have h1 : 0 ≤ (g * (A + g)) * (1 - s) :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hg.le (by linarith)) (by linarith)
  have h2 : 0 < x1 * (A + 2 * g) + g ^ 2 := by
    nlinarith [mul_nonneg hx1 (by linarith : (0 : ℝ) ≤ A + 2 * g), pow_pos hg 2]
  have h3 : 0 < s * (s - 1) := mul_pos (by linarith) (by linarith)
  have h4 : 0 < A * Hb.F (-(p / A)) p (-g + s * (x1 + g)) (s * y1) := by
    rw [hAF]; nlinarith [mul_pos h2 h3]
  by_contra hF; push Not at hF
  nlinarith

/-- apollonius-conics-books-i-iv-i-32 (I.32): "If through the vertex of a section of a cone a straight line is
drawn parallel to an ordinate, it touches the section, and into the space between the section of the cone and the
straight line no other straight line will fall." For the parabola (`c = 0`), hyperbola and ellipse
(`c = −p/A`). -/
def c31 : Prop :=
  ∀ p c : ℝ, 0 < p → (c = 0 ∨ ∃ A : ℝ, A ≠ 0 ∧ c = -(p / A)) →
    Hb.Touches c p 0 0 0 1 ∧ ∀ α β : ℝ, α ≠ 0 → ∃ s : ℝ, Hb.In c p (s * α) (s * β)

theorem c31_true : c31 := by
  intro p c hp _
  have hO : Hb.On c p 0 0 := ⟨by unfold Hb.F; ring, le_refl 0⟩
  refine ⟨Hb.touch_of_L hp hO (by unfold Hb.Lt; ring) (Or.inr one_ne_zero), fun α β hα => ?_⟩
  have hL : Hb.Lt c p 0 0 α β ≠ 0 := by
    unfold Hb.Lt; intro h
    have : α * p = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · exact hα h
    · exact hp.ne' h
  obtain ⟨s, hs⟩ := Hb.exists_in hp hO hL
  exact ⟨s, by simpa only [zero_add] using hs⟩

/-- apollonius-conics-books-i-iv-i-33 (I.33): "If a point is taken on a parabola, and from it an ordinate is drawn
to the diameter, and to the straight line cut off by it on the diameter from the vertex an equal straight line is
laid down in a straight line from its end, the straight line drawn from the point so arising to the point taken
will touch the section." With `Γ = (x1, y1)` (not the vertex) and `E = (−x1, 0)`, the line `EΓ` (direction
`(2 x1, y1)`) touches. -/
def c32 : Prop :=
  ∀ p x1 y1 : ℝ, 0 < p → Hb.On 0 p x1 y1 → y1 ≠ 0 → Hb.Touches 0 p x1 y1 (2 * x1) y1

theorem c32_true : c32 := by
  intro p x1 y1 hp hO hy1
  have h := hO.1
  exact Hb.touch_of_L hp hO (by unfold Hb.F at h; unfold Hb.Lt; linear_combination 2 * h) (Or.inr hy1)

/-- apollonius-conics-books-i-iv-i-34 (I.34): "If on a hyperbola or ellipse or circumference of a circle a point is
taken, and from it an ordinate is drawn to the diameter, and as the straight lines cut off by the ordinate towards
the ends of the transverse side of the figure are to one another, so the parts of the transverse side are, so that
the parts towards the vertex correspond, the straight line joining the point taken on the transverse side and the
point taken on the section will touch the section." Ends `A` and the vertex `0`, ordinate foot `Δ = x1`, the point
`E = e ≠ Δ` on the diameter with `AΔ : ΔB = AE : EB`. -/
def c33 : Prop :=
  ∀ A p x1 y1 e : ℝ, A ≠ 0 → 0 < p → Hb.On (-(p / A)) p x1 y1 → y1 ≠ 0 → e ≠ x1 →
    |A - x1| * |e| = |A - e| * |x1| → Hb.Touches (-(p / A)) p x1 y1 (x1 - e) y1

theorem c33_true : c33 := by
  intro A p x1 y1 e hA hp hO hy1 hne habs
  have kF := Hb.keyF hA hO.1
  have hsq : (A - x1) ^ 2 * e ^ 2 = (A - e) ^ 2 * x1 ^ 2 := by
    have := congrArg (fun z => z ^ 2) habs
    simp only [mul_pow, sq_abs] at this; exact this
  have hfac : (A * (e - x1)) * ((A - x1) * e + (A - e) * x1) = 0 := by linear_combination hsq
  have hh : (A - x1) * e + (A - e) * x1 = 0 :=
    (mul_eq_zero.1 hfac).resolve_left (mul_ne_zero hA (sub_ne_zero.2 hne))
  have hL : A * y1 * y1 = -p * (x1 - A / 2) * (x1 - e) := by linear_combination kF + (p / 2) * hh
  exact Hb.touch_of_L hp hO (Hb.keyL' hA hL) (Or.inr hy1)

/-- apollonius-conics-books-i-iv-i-35 (I.35): "If a straight line touches a parabola meeting the diameter outside
the section, the straight line drawn ordinatewise from the point of contact to the diameter will cut off from the
diameter, towards the vertex of the section, a straight line equal to the one between it [the vertex] and the
tangent, and into the space between the tangent and the section no straight line will fall." -/
def c34 : Prop :=
  ∀ p x1 y1 α β s xe : ℝ, 0 < p → Hb.Touches 0 p x1 y1 α β → y1 + s * β = 0 → xe = x1 + s * α →
    ¬ Hb.In 0 p xe 0 → ¬ Hb.On 0 p xe 0 →
    |x1| = |xe| ∧ ∀ α' β' : ℝ, α' * β - β' * α ≠ 0 → ∃ s' : ℝ, Hb.In 0 p (x1 + s' * α') (y1 + s' * β')

theorem c34_true : c34 := by
  intro p x1 y1 α β s xe hp hT hs hxe _ _
  have hL := Hb.L_of_touch hp hT
  have hL' := hL
  unfold Hb.Lt at hL'
  have hF := hT.1.1
  unfold Hb.F at hF
  have h1 : p * (s * α) = p * (-2 * x1) := by linear_combination (-s) * hL' + 2 * y1 * hs - 2 * hF
  have h2 : s * α = -2 * x1 := mul_left_cancel₀ hp.ne' h1
  refine ⟨?_, Hb.no_other hp hT.1 hL⟩
  rw [hxe, h2, show x1 + -2 * x1 = -x1 by ring, abs_neg]

/-- apollonius-conics-books-i-iv-i-36 (I.36): "If a straight line touches a hyperbola or ellipse or circumference of
a circle meeting the transverse side of the figure, and from the point of contact an ordinate is drawn to the
diameter, then as the straight line cut off by the tangent towards the end of the transverse side is to the one cut
off by the tangent towards the other end, so will the straight line cut off by the ordinate towards that end be to
the one cut off by the ordinate towards the other end, so that the corresponding lines are continuous; and into the
space between the tangent and the section of the cone no other straight line will fall." `EA : EB = ΔA : ΔB`. -/
def c35 : Prop :=
  ∀ A p x1 y1 α β s xe : ℝ, A ≠ 0 → 0 < p → Hb.Touches (-(p / A)) p x1 y1 α β → y1 ≠ 0 →
    y1 + s * β = 0 → xe = x1 + s * α →
    |xe - A| * |x1| = |x1 - A| * |xe| ∧
    ∀ α' β' : ℝ, α' * β - β' * α ≠ 0 → ∃ s' : ℝ, Hb.In (-(p / A)) p (x1 + s' * α') (y1 + s' * β')

theorem c35_true : c35 := by
  intro A p x1 y1 α β s xe hA hp hT hy1 hs hxe
  have h := Hb.harm hA hp hT hs hxe
  have kF := Hb.keyF hA hT.1.1
  have hx1 : x1 ≠ 0 := by
    intro h0
    have : A * y1 ^ 2 = 0 := by rw [kF, h0]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact hA h
    · exact hy1 (pow_eq_zero_iff two_ne_zero |>.mp h)
  have hne : A - 2 * x1 ≠ 0 := by
    intro h0
    have : A * x1 = 0 := by have := h; rw [h0, mul_zero] at this; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hA h
    · exact hx1 h
  refine ⟨?_, Hb.no_other hp hT.1 (Hb.L_of_touch hp hT)⟩
  have e1 : (xe - A) * (A - 2 * x1) = A * (x1 - A) := by linear_combination h
  have this : |xe - A| * |x1| * |A - 2 * x1| = |x1 - A| * |xe| * |A - 2 * x1| := by
    calc |xe - A| * |x1| * |A - 2 * x1| = |(xe - A) * (A - 2 * x1)| * |x1| := by rw [abs_mul]; ring
      _ = |A * (x1 - A)| * |x1| := by rw [e1]
      _ = |x1 - A| * |xe * (A - 2 * x1)| := by rw [h, abs_neg, abs_mul, abs_mul]; ring
      _ = _ := by rw [abs_mul]; ring
  exact mul_right_cancel₀ (abs_ne_zero.2 hne) this

/-- apollonius-conics-books-i-iv-i-37 (I.37): "If a straight line touching a hyperbola or ellipse or circumference
of a circle meets the diameter, and from the point of contact an ordinate is drawn to the diameter, the straight
line cut off by the ordinate towards the centre of the section will with the one cut off by the tangent towards the
centre contain an area equal to the square on the radius of the section, and with the one between the ordinate and
the tangent will contain an area having to the square on the ordinate the ratio which the transverse side has to the
upright side." `ZΔ · ZE = ZB²` and `ZΔ · ΔE : ΓΔ² = a : p`. -/
def c36 : Prop :=
  ∀ A p x1 y1 α β s xe : ℝ, A ≠ 0 → 0 < p → Hb.Touches (-(p / A)) p x1 y1 α β → y1 ≠ 0 →
    y1 + s * β = 0 → xe = x1 + s * α →
    |x1 - A / 2| * |xe - A / 2| = (|A| / 2) ^ 2 ∧ p * (|x1 - A / 2| * |x1 - xe|) = |A| * y1 ^ 2

theorem c36_true : c36 := by
  intro A p x1 y1 α β s xe hA hp hT _ hs hxe
  have h := Hb.harm hA hp hT hs hxe
  have kF := Hb.keyF hA hT.1.1
  constructor
  · have k1 : (x1 - A / 2) * (xe - A / 2) = A ^ 2 / 4 := by linear_combination (-1 / 2) * h
    rw [← abs_mul, k1, show A ^ 2 / 4 = (|A| / 2) ^ 2 by rw [div_pow, sq_abs]; norm_num]
    exact abs_of_nonneg (by positivity)
  · calc p * (|x1 - A / 2| * |x1 - xe|) = |p * ((x1 - A / 2) * (x1 - xe))| := by
          rw [abs_mul p, abs_mul, abs_of_pos hp]
      _ = |-(A * y1 ^ 2)| := by congr 1; linear_combination (p / 2) * h + kF
      _ = |A| * y1 ^ 2 := by rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg y1)]

/-- apollonius-conics-books-i-iv-i-38 (I.38): "If a straight line touching a hyperbola or ellipse or circumference of
a circle meets the second diameter, and from the point of contact a straight line is drawn to the same diameter
parallel to the other diameter, the straight line cut off by it towards the centre will with the one cut off by the
tangent towards the centre contain an area equal to the square on half the second diameter, and with the one
between it and the tangent will contain an area having to the square on the line drawn to the diameter the ratio
which the upright side of the figure has to the transverse." Second diameter `x = A/2`; `Θ = (A/2, y1)`,
`Z = (A/2, yz)`: `HΘ · HZ = (|A| p)/4` and `ZΘ · ΘH : ΘE² = p : a`. -/
def c37 : Prop :=
  ∀ A p x1 y1 α β s yz : ℝ, A ≠ 0 → 0 < p → Hb.Touches (-(p / A)) p x1 y1 α β →
    x1 + s * α = A / 2 → yz = y1 + s * β →
    |y1| * |yz| = |A| * p / 4 ∧ |A| * (|yz - y1| * |y1|) = p * (x1 - A / 2) ^ 2

theorem c37_true : c37 := by
  intro A p x1 y1 α β s yz hA hp hT hx hyz
  obtain ⟨k2, k1⟩ := Hb.sec_core hA hp hT hx hyz
  constructor
  · rw [← abs_mul, k1, abs_div, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
  · calc |A| * (|yz - y1| * |y1|) = |A * y1 * (yz - y1)| := by rw [abs_mul, abs_mul]; ring
      _ = p * (x1 - A / 2) ^ 2 := by rw [k2]; exact abs_of_nonneg (by positivity)

/-- apollonius-conics-books-i-iv-i-38b (I.38, added theorem): "With the same suppositions it is to be shown that, as
the straight line between the tangent and the end of the diameter on the same side as the ordinate is to the one
between the tangent and the other end, so is the straight line between the other end and the ordinate to the one
between the other end and the ordinate." The enunciation is garbled ("the other end" twice); following the proof
(ΓZ : ZΔ = ΔΘ : ΘΓ, from ZH·HΘ = HΓ², with Δ the end nearer Z and Γ the end nearer Θ), each of `Z`, `Θ` is
measured to its farther and its nearer end of the second diameter: `Z_far : Z_near = Θ_far : Θ_near`. Second
diameter `x = A/2` with half-length `g`, `g² = |A| p / 4`; `Θ = (A/2, y1)`, `Z = (A/2, yz)`. -/
def c38 : Prop :=
  ∀ A p x1 y1 α β s yz g : ℝ, A ≠ 0 → 0 < p → Hb.Touches (-(p / A)) p x1 y1 α β →
    x1 + s * α = A / 2 → yz = y1 + s * β → 0 < g → g ^ 2 = |A| * p / 4 →
    (|yz| + g) * |(|y1| - g)| = (|y1| + g) * |(|yz| - g)|

theorem c38_true : c38 := by
  intro A p x1 y1 α β s yz g hA hp hT hx hyz hg hg2
  obtain ⟨_, k1⟩ := Hb.sec_core hA hp hT hx hyz
  have hprod : |y1| * |yz| = g ^ 2 := by
    rw [hg2, ← abs_mul, k1, abs_div, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
  have hh : 0 < |y1| := by
    rcases (abs_nonneg y1).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hprod; nlinarith
  have e0 : |y1| * (|yz| - g) = -(g * (|y1| - g)) := by linear_combination hprod
  have e1 : |y1| * |(|yz| - g)| = g * |(|y1| - g)| := by
    rw [← abs_of_pos hh, ← abs_mul, abs_abs, e0, abs_neg, abs_mul, abs_of_pos hg]
  apply mul_left_cancel₀ hh.ne'
  linear_combination |(|y1| - g)| * hprod - (|y1| + g) * e1

/-- apollonius-conics-books-i-iv-i-38c (I.38, corollary): "It is clear from what has been said that the straight line
EZ touches the section, whether the rectangle ZH·HΘ is equal to the square on HΓ, or the rectangle ZΘ·ΘH has to the
square on ΘE the said ratio; for it will be shown conversely." `E = (x1, y1)` on the section, `Z = (A/2, yz)` on
the second diameter placed as in the proposition (hyperbola: `Z`, `Θ` on opposite sides of the centre; ellipse,
circle: `Z` beyond `Θ` on the same side). -/
def c39 : Prop :=
  ∀ A p x1 y1 yz : ℝ, A ≠ 0 → 0 < p → Hb.On (-(p / A)) p x1 y1 →
    ((A < 0 ∧ y1 * yz < 0) ∨ (0 < A ∧ 0 < y1 * yz ∧ y1 ^ 2 < yz ^ 2)) →
    (|yz| * |y1| = |A| * p / 4 ∨ |A| * (|yz - y1| * |y1|) = p * (x1 - A / 2) ^ 2) →
    Hb.Touches (-(p / A)) p x1 y1 (A / 2 - x1) (yz - y1)

theorem c39_true : c39 := by
  intro A p x1 y1 yz hA hp hO hcfg hcond
  have kF := Hb.keyF hA hO.1
  have hyz : y1 * yz = p * A / 4 := by
    rcases hcfg with ⟨hAn, hneg⟩ | ⟨hApos, hpos, hsq⟩
    · rcases hcond with h | h
      · rw [← abs_mul, abs_of_neg hAn, mul_comm yz y1, abs_of_neg hneg] at h
        linear_combination -h
      · rw [abs_of_neg hAn, ← abs_mul, show (yz - y1) * y1 = y1 * yz - y1 ^ 2 by ring,
          abs_of_neg (by nlinarith [sq_nonneg y1] : y1 * yz - y1 ^ 2 < 0)] at h
        have : A * (y1 * yz) = A * (p * A / 4) := by linear_combination h + kF
        exact mul_left_cancel₀ hA this
    · rcases hcond with h | h
      · rw [← abs_mul, abs_of_pos hApos, mul_comm yz y1, abs_of_pos hpos] at h
        linear_combination h
      · have hy1 : y1 ≠ 0 := by intro h0; rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
        have hy0 : 0 < y1 ^ 2 := lt_of_le_of_ne (sq_nonneg y1) (Ne.symm (pow_ne_zero 2 hy1))
        have hgt : y1 ^ 2 < y1 * yz := by
          by_contra hle; push Not at hle
          have h1 := pow_le_pow_left₀ hpos.le hle 2
          have h2 := mul_lt_mul_of_pos_left hsq hy0
          nlinarith [h1, h2]
        rw [abs_of_pos hApos, ← abs_mul, show (yz - y1) * y1 = y1 * yz - y1 ^ 2 by ring,
          abs_of_pos (by linarith : 0 < y1 * yz - y1 ^ 2)] at h
        have : A * (y1 * yz) = A * (p * A / 4) := by linear_combination h + kF
        exact mul_left_cancel₀ hA this
  have hL : A * y1 * (yz - y1) = -p * (x1 - A / 2) * (A / 2 - x1) := by linear_combination A * hyz - kF
  have hne : yz - y1 ≠ 0 := by
    intro h0
    have : yz = y1 := by linarith
    rw [this] at hcfg
    rcases hcfg with ⟨_, h⟩ | ⟨_, _, h⟩
    · nlinarith [sq_nonneg y1]
    · exact lt_irrefl _ h
  exact Hb.touch_of_L hp hO (Hb.keyL' hA hL) (Or.inr hne)

/-- apollonius-conics-books-i-iv-i-39 (I.39): "If a straight line touching a hyperbola or ellipse or circumference of
a circle meets the diameter, and from the point of contact an ordinate is drawn to the diameter, then whichever of
the two straight lines is taken, the one between the ordinate and the centre of the section or the one between the
ordinate and the tangent, the ordinate will have to it the ratio compounded of the ratio the other of those lines
has to the ordinate and the ratio the upright side of the figure has to the transverse." -/
def c40 : Prop :=
  ∀ A p x1 y1 α β s xe : ℝ, A ≠ 0 → 0 < p → Hb.Touches (-(p / A)) p x1 y1 α β → y1 ≠ 0 →
    y1 + s * β = 0 → xe = x1 + s * α →
    |y1| / |x1 - A / 2| = (|x1 - xe| / |y1|) * (p / |A|) ∧
    |y1| / |x1 - xe| = (|x1 - A / 2| / |y1|) * (p / |A|)

theorem c40_true : c40 := by
  intro A p x1 y1 α β s xe hA hp hT hy1 hs hxe
  have h := Hb.harm hA hp hT hs hxe
  have kF := Hb.keyF hA hT.1.1
  have key2 : (x1 - A / 2) * (x1 - xe) = x1 * (x1 - A) := by linear_combination (1 / 2) * h
  have hprod : p * (|x1 - A / 2| * |x1 - xe|) = |A| * |y1| ^ 2 := by
    calc p * (|x1 - A / 2| * |x1 - xe|) = |p * ((x1 - A / 2) * (x1 - xe))| := by
          rw [abs_mul p, abs_mul, abs_of_pos hp]
      _ = |-(A * y1 ^ 2)| := by rw [key2]; congr 1; linear_combination kF
      _ = |A| * |y1| ^ 2 := by rw [abs_neg, abs_mul, abs_pow]
  have hpos : 0 < |A| * |y1| ^ 2 := mul_pos (abs_pos.2 hA) (pow_pos (abs_pos.2 hy1) 2)
  have hu : |x1 - A / 2| ≠ 0 := by intro h0; rw [h0, zero_mul, mul_zero] at hprod; linarith
  have hv : |x1 - xe| ≠ 0 := by intro h0; rw [h0, mul_zero, mul_zero] at hprod; linarith
  have hy : |y1| ≠ 0 := abs_ne_zero.2 hy1
  have ha : |A| ≠ 0 := abs_ne_zero.2 hA
  constructor
  · rw [div_mul_div_comm, div_eq_div_iff hu (mul_ne_zero hy ha)]; linear_combination -hprod
  · rw [div_mul_div_comm, div_eq_div_iff hv (mul_ne_zero hy ha)]; linear_combination -hprod

/-- apollonius-conics-books-i-iv-i-40 (I.40): "If a straight line touching a hyperbola or ellipse or circumference of
a circle meets the second diameter, and from the point of contact a straight line is drawn to the same diameter
parallel to the other diameter, then whichever of the two straight lines is taken, the one between the line drawn
to the diameter and the centre or the one between that line and the tangent, the line drawn to the diameter will
have to it the ratio compounded of the ratio the transverse side has to the upright and the ratio the other of
those lines has to the line drawn to the diameter." `EΘ = |x1 − A/2|`, `HΘ = |y1|`, `ΘZ = |yz − y1|`. -/
def c41 : Prop :=
  ∀ A p x1 y1 α β s yz : ℝ, A ≠ 0 → 0 < p → Hb.Touches (-(p / A)) p x1 y1 α β → x1 ≠ A / 2 →
    x1 + s * α = A / 2 → yz = y1 + s * β →
    |x1 - A / 2| / |y1| = (|A| / p) * (|yz - y1| / |x1 - A / 2|) ∧
    |x1 - A / 2| / |yz - y1| = (|A| / p) * (|y1| / |x1 - A / 2|)

theorem c41_true : c41 := by
  intro A p x1 y1 α β s yz hA hp hT hx1 hx hyz
  obtain ⟨k2, _⟩ := Hb.sec_core hA hp hT hx hyz
  have hprod : |A| * (|y1| * |yz - y1|) = p * |x1 - A / 2| ^ 2 := by
    calc |A| * (|y1| * |yz - y1|) = |A * y1 * (yz - y1)| := by rw [abs_mul, abs_mul]; ring
      _ = p * |x1 - A / 2| ^ 2 := by rw [k2, sq_abs]; exact abs_of_nonneg (by positivity)
  have hu : |x1 - A / 2| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hx1)
  have hpos : 0 < p * |x1 - A / 2| ^ 2 := mul_pos hp (pow_pos (abs_pos.2 (sub_ne_zero.2 hx1)) 2)
  have hy : |y1| ≠ 0 := by intro h0; rw [h0, zero_mul, mul_zero] at hprod; linarith
  have hw : |yz - y1| ≠ 0 := by intro h0; rw [h0, mul_zero, mul_zero] at hprod; linarith
  constructor
  · rw [div_mul_div_comm, div_eq_div_iff hy (mul_ne_zero hp.ne' hu)]; linear_combination -hprod
  · rw [div_mul_div_comm, div_eq_div_iff hw (mul_ne_zero hp.ne' hu)]; linear_combination -hprod

private lemma c42_lagrange (u w : Pt) : cross u w ^ 2 + inner ℝ u w ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hw : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [hu, hw]
  simp [cross, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma c42_abs_cross (u w : Pt) :
    |cross u w| = ‖u‖ * ‖w‖ * Real.sqrt (1 - Real.cos (InnerProductGeometry.angle u w) ^ 2) := by
  have hL := c42_lagrange u w
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm u w
  have h2 : cross u w ^ 2 = (‖u‖ * ‖w‖) ^ 2 * (1 - Real.cos (InnerProductGeometry.angle u w) ^ 2) := by
    rw [← hc] at hL; linear_combination hL
  rw [← Real.sqrt_sq (abs_nonneg (cross u w)), sq_abs, h2, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

/-- apollonius-conics-books-i-iv-i-41 (I.41): "If in a hyperbola or ellipse or circumference of a circle a straight
line is drawn ordinatewise to the diameter, and on the ordinate and on the radius equiangular parallelogrammic
figures are described, and the ordinate side has to the remaining side of the figure the ratio compounded of the
ratio of the radius to the remaining side of its figure and of the upright side of the figure of the section to the
transverse, then the figure on the straight line between the centre and the ordinate, similar to the figure on the
radius, in the hyperbola exceeds the figure on the ordinate by the figure on the radius, and in the ellipse and
circumference of a circle together with the figure on the ordinate is equal to the figure on the radius."
Any parallelograms `pgram O_i u_i w_i` with the same (non-degenerate) angle, sides `u_i` on the ordinate, the
radius and the line from the centre to the ordinate. -/
def c42 : Prop :=
  ∀ A p x1 y1 : ℝ, A ≠ 0 → 0 < p → Hb.On (-(p / A)) p x1 y1 → y1 ≠ 0 →
    ∀ O1 O2 O3 u1 w1 u2 w2 u3 w3 : Pt,
      ‖u1‖ = |y1| → ‖u2‖ = |A| / 2 → ‖u3‖ = |x1 - A / 2| → w1 ≠ 0 → w2 ≠ 0 → w3 ≠ 0 →
      0 < InnerProductGeometry.angle u2 w2 → InnerProductGeometry.angle u2 w2 < Real.pi →
      InnerProductGeometry.angle u1 w1 = InnerProductGeometry.angle u2 w2 →
      InnerProductGeometry.angle u3 w3 = InnerProductGeometry.angle u2 w2 →
      ‖u1‖ / ‖w1‖ = ‖u2‖ / ‖w2‖ * (p / |A|) → ‖u3‖ / ‖w3‖ = ‖u2‖ / ‖w2‖ →
      (A < 0 → area (Hb.pgram O3 u3 w3) - area (Hb.pgram O1 u1 w1) = area (Hb.pgram O2 u2 w2)) ∧
      (0 < A → area (Hb.pgram O3 u3 w3) + area (Hb.pgram O1 u1 w1) = area (Hb.pgram O2 u2 w2))

theorem c42_true : c42 := by
  intro A p x1 y1 hA hp hO _ O1 O2 O3 u1 w1 u2 w2 u3 w3 hu1 hu2 hu3 hw1 hw2 hw3 _ _ ha1 ha3 hr hr3
  have key : ∀ (O u w : Pt), area (Hb.pgram O u w) =
      2 * (‖u‖ * ‖w‖ * (Real.sqrt (1 - Real.cos (InnerProductGeometry.angle u w) ^ 2) * area T0)) := by
    intro O u w; rw [Hb.area_pgram', c42_abs_cross]; ring
  rw [key, key, key, ha1, ha3]
  have ht1 : 0 < ‖w1‖ := norm_pos_iff.2 hw1
  have ht2 : 0 < ‖w2‖ := norm_pos_iff.2 hw2
  have ht3 : 0 < ‖w3‖ := norm_pos_iff.2 hw3
  rw [hu1, hu2] at hr
  rw [hu2, hu3] at hr3
  rw [hu1, hu2, hu3]
  have kF := Hb.keyF hA hO.1
  have hp0 : p ≠ 0 := hp.ne'
  have ha : 0 < |A| := abs_pos.2 hA
  have hw3e : ‖w3‖ = |x1 - A / 2| * ‖w2‖ / (|A| / 2) := by
    rw [div_eq_div_iff ht3.ne' ht2.ne'] at hr3
    rw [eq_div_iff (by positivity)]; linarith
  rw [hw3e]
  set t1 := ‖w1‖
  set t2 := ‖w2‖
  set K := Real.sqrt (1 - Real.cos (InnerProductGeometry.angle u2 w2) ^ 2) * area T0
  have ht1' : t1 = 2 * |y1| * t2 / p := by
    have e : (|A| / 2) / t2 * (p / |A|) = p / (2 * t2) := by field_simp
    rw [e, div_eq_div_iff ht1.ne' (by positivity)] at hr
    rw [eq_div_iff hp0]; linear_combination -hr
  have hUU : |x1 - A / 2| * |x1 - A / 2| = (x1 - A / 2) ^ 2 := by rw [abs_mul_abs_self, sq]
  have hYY : |y1| * |y1| = p * x1 * (A - x1) / A := by
    rw [abs_mul_abs_self, eq_div_iff hA]; linear_combination kF
  have core : |x1 - A / 2| * (|x1 - A / 2| * t2 / (|A| / 2)) - |y1| * t1 =
      2 * t2 * ((|x1 - A / 2| * |x1 - A / 2|) / |A| - (|y1| * |y1|) / p) := by
    rw [ht1']; field_simp
  have core2 : |x1 - A / 2| * (|x1 - A / 2| * t2 / (|A| / 2)) + |y1| * t1 =
      2 * t2 * ((|x1 - A / 2| * |x1 - A / 2|) / |A| + (|y1| * |y1|) / p) := by
    rw [ht1']; field_simp
  rw [hUU, hYY] at core core2
  constructor
  · intro hn
    have v : 2 * t2 * ((x1 - A / 2) ^ 2 / |A| - p * x1 * (A - x1) / A / p) = |A| / 2 * t2 := by
      rw [abs_of_neg hn]; field_simp; ring
    linear_combination (2 * K) * (core.trans v)
  · intro hpos
    have v : 2 * t2 * ((x1 - A / 2) ^ 2 / |A| + p * x1 * (A - x1) / A / p) = |A| / 2 * t2 := by
      rw [abs_of_pos hpos]; field_simp; ring
    linear_combination (2 * K) * (core2.trans v)

/-- apollonius-conics-books-i-iv-i-42 (I.42): "If a straight line touching a parabola meets the diameter, and from
the point of contact a straight line is drawn ordinatewise to the diameter, and, a point being taken on the
section, two straight lines are drawn to the diameter, one parallel to the tangent, the other parallel to the
ordinate from the point of contact, the triangle formed by them is equal to the parallelogram contained by the
ordinate from the point of contact and the straight line cut off by the parallel towards the vertex of the
section." -/
def c43 : Prop :=
  ∀ (V d e : Pt) (p x1 y1 α β s0 x2 y2 s : ℝ), Hb.Frame d e → 0 < p → Hb.Touches 0 p x1 y1 α β →
    y1 + s0 * β = 0 → y1 ≠ 0 → Hb.On 0 p x2 y2 → y2 + s * β = 0 →
    area (convexHull ℝ {pt V d e x2 y2, pt V d e (x2 + s * α) 0, pt V d e x2 0}) =
      area (Hb.pgram V (x2 • d) (y1 • e))

theorem c43_true : c43 := by
  intro V d e p x1 y1 α β s0 x2 y2 s _ hp hT _ _ hO2 hs
  have hp0 : p ≠ 0 := hp.ne'
  have hL := Hb.L_of_touch hp hT
  unfold Hb.Lt at hL
  have hsa : s * α * p = -2 * y1 * y2 := by linear_combination (-s) * hL + 2 * y1 * hs
  have hF2 := hO2.1
  unfold Hb.F at hF2
  have hx2 : x2 = y2 ^ 2 / p := by rw [eq_div_iff hp0]; linear_combination -hF2
  rw [Hb.area_tri_pt, Hb.area_pgram', Hb.cross_smul]
  have key : |(x2 - (x2 + s * α)) * (0 - 0) - (y2 - 0) * (x2 - (x2 + s * α))| = 2 * |x2 * y1| := by
    have e1 : (x2 - (x2 + s * α)) * (0 - 0) - (y2 - 0) * (x2 - (x2 + s * α)) = (s * α * p) * y2 / p := by
      field_simp; ring
    rw [e1, hsa, hx2, show -2 * y1 * y2 * y2 / p = -(2 * (y2 ^ 2 / p * y1)) by ring, abs_neg, abs_mul,
      abs_of_pos two_pos]
  rw [key, abs_mul (x2 * y1)]; ring

/-- apollonius-conics-books-i-iv-i-43 (I.43): "If a straight line touching a hyperbola or ellipse or circumference of
a circle meets the diameter, and from the point of contact an ordinate is drawn to the diameter, and through the
vertex a parallel to it is drawn meeting the straight line through the point of contact and the centre, and, a point
being taken on the section, two straight lines are drawn to the diameter, one parallel to the tangent, the other
parallel to the ordinate from the point of contact, the triangle formed by them in the hyperbola will be less than
the triangle cut off by the straight line through the centre and the point of contact by the triangle on the radius
similar to the triangle cut off, and in the ellipse and circumference of a circle together with the triangle cut off
will be equal to the triangle on the radius similar to it." Centre `C = (A/2, 0)`, `H = (0, t y1)` on `CΓ`;
`K = (x2, y2)`, `M = (x2, 0)`, `Λ` where the parallel to the tangent meets the diameter, `N = (x2, t' y1)` on `CΓ`. -/
def c44 : Prop :=
  ∀ (V d e : Pt) (A p x1 y1 α β s0 t x2 y2 s t' : ℝ), Hb.Frame d e → A ≠ 0 → 0 < p →
    Hb.Touches (-(p / A)) p x1 y1 α β → y1 + s0 * β = 0 → y1 ≠ 0 → A / 2 + t * (x1 - A / 2) = 0 →
    Hb.On (-(p / A)) p x2 y2 → y2 + s * β = 0 → A / 2 + t' * (x1 - A / 2) = x2 →
    (A < 0 →
      area (convexHull ℝ {pt V d e x2 y2, pt V d e (x2 + s * α) 0, pt V d e x2 0}) =
        area (convexHull ℝ {pt V d e (A / 2) 0, pt V d e x2 0, pt V d e x2 (t' * y1)}) -
        area (convexHull ℝ {pt V d e (A / 2) 0, pt V d e 0 0, pt V d e 0 (t * y1)})) ∧
    (0 < A →
      area (convexHull ℝ {pt V d e x2 y2, pt V d e (x2 + s * α) 0, pt V d e x2 0}) +
        area (convexHull ℝ {pt V d e (A / 2) 0, pt V d e x2 0, pt V d e x2 (t' * y1)}) =
        area (convexHull ℝ {pt V d e (A / 2) 0, pt V d e 0 0, pt V d e 0 (t * y1)}))

theorem c44_true : c44 := by
  intro V d e A p x1 y1 α β s0 t x2 y2 s t' _ hA hp hT _ hy1 ht hO2 hs ht'
  have hL := Hb.keyL_t hA hp hT
  have hF2 := Hb.keyF hA hO2.1
  have hu1 : x1 - A / 2 ≠ 0 := by intro h0; rw [h0, mul_zero, add_zero] at ht; exact hA (by linarith)
  have htabs : |t * (x1 - A / 2)| = |A / 2| := by rw [show t * (x1 - A / 2) = -(A / 2) by linarith, abs_neg]
  obtain ⟨h1, h2⟩ := Hb.tri43 hA hp hL hy1 hu1 hF2 hs ht' htabs
  rw [Hb.area_tri_pt, Hb.area_tri_pt, Hb.area_tri_pt]
  have E1 : (x2 - (x2 + s * α)) * (0 - 0) - (y2 - 0) * (x2 - (x2 + s * α)) = y2 * (s * α) := by ring
  have E2 : (A / 2 - x2) * (t' * y1 - 0) - (0 - 0) * (x2 - x2) = (A / 2 - x2) * (t' * y1) := by ring
  have E3 : (A / 2 - 0) * (t * y1 - 0) - (0 - 0) * (0 - 0) = (A / 2) * (t * y1) := by ring
  rw [E1, E2, E3]
  exact ⟨fun hn => by rw [h1 hn]; ring, fun hpos => by rw [← h2 hpos]; ring⟩

/-- apollonius-conics-books-i-iv-i-44 (I.44): "If a straight line touching one of the opposite sections meets the
diameter, and from the point of contact an ordinate is drawn to the diameter, and through the vertex of the other
section a parallel to it is drawn meeting the straight line through the point of contact and the centre, and, a
point being taken on the [other] section, straight lines are drawn to the diameter, one parallel to the tangent, the
other parallel to the ordinate from the point of contact, the triangle formed by them will be less than the triangle
which the ordinate cuts off towards the centre of the section by the triangle on the radius similar to the triangle
cut off." Either section may be the one touched; the parallel is drawn through the vertex of the other section
(`x = A` when the first is touched, `x = 0` when the opposite one is). -/
def c45 : Prop :=
  ∀ (V d e : Pt) (A p x1 y1 α β s0 t x2 y2 s t' : ℝ), Hb.Frame d e → A < 0 → 0 < p →
    y1 + s0 * β = 0 → y1 ≠ 0 → y2 + s * β = 0 → A / 2 + t' * (x1 - A / 2) = x2 →
    (Hb.Touches (-(p / A)) p x1 y1 α β → A / 2 + t * (x1 - A / 2) = A → Hb.On2 A p x2 y2 →
      area (convexHull ℝ {pt V d e x2 y2, pt V d e (x2 + s * α) 0, pt V d e x2 0}) =
        area (convexHull ℝ {pt V d e (A / 2) 0, pt V d e x2 0, pt V d e x2 (t' * y1)}) -
        area (convexHull ℝ {pt V d e (A / 2) 0, pt V d e A 0, pt V d e A (t * y1)})) ∧
    (Hb.Touches2 A p x1 y1 α β → A / 2 + t * (x1 - A / 2) = 0 → Hb.On (-(p / A)) p x2 y2 →
      area (convexHull ℝ {pt V d e x2 y2, pt V d e (x2 + s * α) 0, pt V d e x2 0}) =
        area (convexHull ℝ {pt V d e (A / 2) 0, pt V d e x2 0, pt V d e x2 (t' * y1)}) -
        area (convexHull ℝ {pt V d e (A / 2) 0, pt V d e 0 0, pt V d e 0 (t * y1)}))

theorem c45_true : c45 := by
  intro V d e A p x1 y1 α β s0 t x2 y2 s t' _ hA hp _ hy1 hs ht'
  have E1 : (x2 - (x2 + s * α)) * (0 - 0) - (y2 - 0) * (x2 - (x2 + s * α)) = y2 * (s * α) := by ring
  have E2 : (A / 2 - x2) * (t' * y1 - 0) - (0 - 0) * (x2 - x2) = (A / 2 - x2) * (t' * y1) := by ring
  constructor
  · intro hT ht hO2
    have hL := Hb.keyL_t hA.ne hp hT
    have hF2 := Hb.keyF hA.ne hO2.1
    have hu1 : x1 - A / 2 ≠ 0 := by
      intro h0; rw [h0, mul_zero, add_zero] at ht; exact hA.ne (by linarith)
    have htabs : |t * (x1 - A / 2)| = |A / 2| := by rw [show t * (x1 - A / 2) = A / 2 by linarith]
    have h1 := (Hb.tri43 hA.ne hp hL hy1 hu1 hF2 hs ht' htabs).1 hA
    rw [Hb.area_tri_pt, Hb.area_tri_pt, Hb.area_tri_pt, E1, E2]
    have E3 : (A / 2 - A) * (t * y1 - 0) - (0 - 0) * (A - A) = -((A / 2) * (t * y1)) := by ring
    rw [E3, abs_neg, h1]; ring
  · intro hT ht hO2
    have hL := Hb.keyL_t2 hA.ne hp hT
    have hF2 := Hb.keyF hA.ne hO2.1
    have hu1 : x1 - A / 2 ≠ 0 := by
      intro h0; rw [h0, mul_zero, add_zero] at ht; exact hA.ne (by linarith)
    have htabs : |t * (x1 - A / 2)| = |A / 2| := by
      rw [show t * (x1 - A / 2) = -(A / 2) by linarith, abs_neg]
    have h1 := (Hb.tri43 hA.ne hp hL hy1 hu1 hF2 hs ht' htabs).1 hA
    rw [Hb.area_tri_pt, Hb.area_tri_pt, Hb.area_tri_pt, E1, E2]
    have E3 : (A / 2 - 0) * (t * y1 - 0) - (0 - 0) * (0 - 0) = (A / 2) * (t * y1) := by ring
    rw [E3, h1]; ring

/-- apollonius-conics-books-i-iv-i-45 (I.45): "If a straight line touching a hyperbola or ellipse or circumference of
a circle meets the second diameter, and from the point of contact a straight line is drawn to the same diameter
parallel to the other diameter, and through the point of contact and the centre a straight line is produced, and,
a point being taken on the section, two straight lines are drawn to the second diameter, one parallel to the
tangent, the other parallel to the line drawn ordinatewise, the triangle formed by them in the hyperbola will be
greater than the triangle which the ordinate cuts off towards the centre by the triangle whose base is the tangent
and vertex the centre of the section, and in the ellipse and circle together with the triangle cut off will be equal
to the triangle whose base is the tangent and vertex the centre." Centre `C = (A/2, 0)`, tangent meets the second
diameter at `Λ = (A/2, yl)`; `B = (x2, y2)`, `E' = (A/2, ye)`, `K = (A/2, y2)`, `N` on `CΓ` with ordinate `y2`. -/
def c46 : Prop :=
  ∀ (V d e : Pt) (A p x1 y1 α β s yl x2 y2 s' ye t' : ℝ), Hb.Frame d e → A ≠ 0 → 0 < p →
    Hb.Touches (-(p / A)) p x1 y1 α β → x1 + s * α = A / 2 → yl = y1 + s * β →
    Hb.On (-(p / A)) p x2 y2 → x2 + s' * α = A / 2 → ye = y2 + s' * β → t' * y1 = y2 →
    (A < 0 →
      area (convexHull ℝ {pt V d e x2 y2, pt V d e (A / 2) ye, pt V d e (A / 2) y2}) =
        area (convexHull ℝ {pt V d e (A / 2) 0, pt V d e (A / 2) y2,
          pt V d e (A / 2 + t' * (x1 - A / 2)) (t' * y1)}) +
        area (convexHull ℝ {pt V d e (A / 2) 0, pt V d e x1 y1, pt V d e (A / 2) yl})) ∧
    (0 < A →
      area (convexHull ℝ {pt V d e x2 y2, pt V d e (A / 2) ye, pt V d e (A / 2) y2}) +
        area (convexHull ℝ {pt V d e (A / 2) 0, pt V d e (A / 2) y2,
          pt V d e (A / 2 + t' * (x1 - A / 2)) (t' * y1)}) =
        area (convexHull ℝ {pt V d e (A / 2) 0, pt V d e x1 y1, pt V d e (A / 2) yl}))

theorem c46_true : c46 := by
  intro V d e A p x1 y1 α β s yl x2 y2 s' ye t' _ hA hp hT hs hl hO2 hs' he ht'
  have hL := Hb.keyL_t hA hp hT
  have hF1 := Hb.keyF hA hT.1.1
  have hF2 := Hb.keyF hA hO2.1
  have hy1 : y1 ≠ 0 := by
    obtain ⟨_, k1⟩ := Hb.sec_core hA hp hT hs hl
    intro h0; rw [h0, zero_mul] at k1
    exact mul_ne_zero hp.ne' hA (by linarith)
  obtain ⟨h1, h2⟩ := Hb.tri45 hA hp hF1 hL hF2 hs hl hs' he ht' hy1
  rw [Hb.area_tri_pt, Hb.area_tri_pt, Hb.area_tri_pt]
  have E1 : (x2 - A / 2) * (y2 - ye) - (y2 - ye) * (A / 2 - A / 2) = (x2 - A / 2) * (y2 - ye) := by ring
  have E2 : (A / 2 - A / 2) * (t' * y1 - y2) - (0 - y2) * (A / 2 + t' * (x1 - A / 2) - A / 2) =
      y2 * (t' * (x1 - A / 2)) := by ring
  have E3 : (A / 2 - x1) * (yl - y1) - (0 - y1) * (A / 2 - x1) = -((x1 - A / 2) * yl) := by ring
  rw [E1, E2, E3, abs_neg]
  exact ⟨fun hn => by rw [h1 hn]; ring, fun hpos => by rw [← h2 hpos]; ring⟩

/-- apollonius-conics-books-i-iv-i-46 (I.46): "If a straight line touching a parabola meets the diameter, the
straight line drawn through the point of contact parallel to the diameter, [drawn] towards the same parts as the
section, bisects the straight lines drawn in the section parallel to the tangent." The midpoint of every chord
parallel to the tangent has ordinate `y1`. -/
def c47 : Prop :=
  ∀ p x1 y1 α β x y t : ℝ, 0 < p → Hb.Touches 0 p x1 y1 α β → (∃ s0 : ℝ, y1 + s0 * β = 0) → t ≠ 0 →
    Hb.On 0 p x y → Hb.On 0 p (x + t * α) (y + t * β) → y + t * β / 2 = y1

theorem c47_true : c47 := by
  intro p x1 y1 α β x y t hp hT _ ht hP hQ
  have hL := Hb.L_of_touch hp hT
  unfold Hb.Lt at hL
  have hFP := hP.1
  have hFQ := hQ.1
  unfold Hb.F at hFP hFQ
  have h1 : t * (2 * y * β + t * β ^ 2 - p * α) = 0 := by linear_combination hFQ - hFP
  have h2 : 2 * y * β + t * β ^ 2 - p * α = 0 := (mul_eq_zero.1 h1).resolve_left ht
  have hβ : β ≠ 0 := by
    intro hb
    rw [hb] at hL
    have : α * p = 0 := by linear_combination -hL
    rcases hT.2.1 with h | h
    · exact h ((mul_eq_zero.1 this).resolve_right hp.ne')
    · exact h hb
  have h3 : β * (2 * y + t * β - 2 * y1) = 0 := by linear_combination h2 - hL
  have := (mul_eq_zero.1 h3).resolve_left hβ
  linarith

/-- apollonius-conics-books-i-iv-i-47 (I.47): "If a straight line touching a hyperbola or ellipse or circumference of
a circle meets the diameter, and through the point of contact and the centre a straight line is drawn, it bisects
the straight lines drawn in the section parallel to the tangent." The midpoint of every chord parallel to the
tangent lies on the line through the centre `(A/2, 0)` and the point of contact. -/
def c48 : Prop :=
  ∀ A p x1 y1 α β x y t : ℝ, A ≠ 0 → 0 < p → Hb.Touches (-(p / A)) p x1 y1 α β →
    (∃ s0 : ℝ, y1 + s0 * β = 0) → t ≠ 0 →
    Hb.On (-(p / A)) p x y → Hb.On (-(p / A)) p (x + t * α) (y + t * β) →
    (x + t * α / 2 - A / 2) * y1 - (y + t * β / 2) * (x1 - A / 2) = 0

theorem c48_true : c48 := by
  intro A p x1 y1 α β x y t hA hp hT _ ht hP hQ
  exact Hb.bisect_core hA hp (Hb.keyL_t hA hp hT) hT.2.1 (Hb.keyF hA hP.1) (Hb.keyF hA hQ.1) ht

/-- apollonius-conics-books-i-iv-i-48 (I.48): "If a straight line touching one of the opposite sections meets the
diameter, and through the point of contact and the centre a straight line is drawn and produced to the other
section, it bisects the straight lines drawn in the other section parallel to the tangent." -/
def c49 : Prop :=
  ∀ A p : ℝ, A < 0 → 0 < p →
    (∀ x1 y1 α β x y t : ℝ, Hb.Touches (-(p / A)) p x1 y1 α β → (∃ s0 : ℝ, y1 + s0 * β = 0) → t ≠ 0 →
      Hb.On2 A p x y → Hb.On2 A p (x + t * α) (y + t * β) →
      (x + t * α / 2 - A / 2) * y1 - (y + t * β / 2) * (x1 - A / 2) = 0) ∧
    (∀ x1 y1 α β x y t : ℝ, Hb.Touches2 A p x1 y1 α β → (∃ s0 : ℝ, y1 + s0 * β = 0) → t ≠ 0 →
      Hb.On (-(p / A)) p x y → Hb.On (-(p / A)) p (x + t * α) (y + t * β) →
      (x + t * α / 2 - A / 2) * y1 - (y + t * β / 2) * (x1 - A / 2) = 0)

theorem c49_true : c49 := by
  intro A p hA hp
  constructor
  · intro x1 y1 α β x y t hT _ ht hP hQ
    exact Hb.bisect_core hA.ne hp (Hb.keyL_t hA.ne hp hT) hT.2.1 (Hb.keyF hA.ne hP.1)
      (Hb.keyF hA.ne hQ.1) ht
  · intro x1 y1 α β x y t hT _ ht hP hQ
    exact Hb.bisect_core hA.ne hp (Hb.keyL_t2 hA.ne hp hT) hT.2.1 (Hb.keyF hA.ne hP.1)
      (Hb.keyF hA.ne hQ.1) ht

/-- apollonius-conics-books-i-iv-i-49 (I.49): "If a straight line touching a parabola meets the diameter, and
through the point of contact a straight line is drawn parallel to the diameter, and from the vertex a straight line
parallel to the ordinate, and it is made that as the part of the tangent between the [line drawn] ordinatewise and
the point of contact is to the part of the parallel between the point of contact and the [line drawn]
ordinatewise, so some straight line is to double the tangent, then any straight line drawn from the section
[parallel to the tangent] to the straight line through the point of contact parallel to the diameter will be equal
in square to the rectangle contained by the assumed straight line and the straight line cut off by it towards the
point of contact." `Γ` contact, `Δ` where the tangent meets the diameter, `E` and `Z` where the parallel to the
ordinates through the vertex meets the tangent and the new diameter: `EΓ : ΓZ = H : 2ΓΔ`, then `PN² = H · ΓN`. -/
def c50 : Prop :=
  ∀ (V d e : Pt) (p x1 y1 α β sD sE H : ℝ), Hb.Frame d e → 0 < p → Hb.Touches 0 p x1 y1 α β → y1 ≠ 0 →
    y1 + sD * β = 0 → x1 + sE * α = 0 → 0 < H →
    dist (pt V d e (x1 + sE * α) (y1 + sE * β)) (pt V d e x1 y1) / dist (pt V d e x1 y1) (pt V d e 0 y1) =
      H / (2 * dist (pt V d e x1 y1) (pt V d e (x1 + sD * α) (y1 + sD * β))) →
    ∀ x2 y2 s : ℝ, Hb.On 0 p x2 y2 → y2 + s * β = y1 →
      dist (pt V d e x2 y2) (pt V d e (x2 + s * α) (y2 + s * β)) ^ 2 =
        H * dist (pt V d e x1 y1) (pt V d e (x2 + s * α) (y2 + s * β))

theorem c50_true : c50 := by
  intro V d e p x1 y1 α β sD sE H hfr hp hT hy1 hsD hsE _ hratio x2 y2 s hO2 hN
  obtain ⟨hd1, _, hli⟩ := hfr
  have hp0 : p ≠ 0 := hp.ne'
  have hL := Hb.L_of_touch hp hT
  unfold Hb.Lt at hL
  have hF1 := hT.1.1
  unfold Hb.F at hF1
  have hF2 := hO2.1
  unfold Hb.F at hF2
  have hx1 : x1 = y1 ^ 2 / p := by rw [eq_div_iff hp0]; linear_combination -hF1
  have hx2 : x2 = y2 ^ 2 / p := by rw [eq_div_iff hp0]; linear_combination -hF2
  have hx1pos : 0 < x1 := by
    rw [hx1]; exact div_pos (lt_of_le_of_ne (sq_nonneg y1) (Ne.symm (pow_ne_zero 2 hy1))) hp
  have hα : α ≠ 0 := by intro h0; rw [h0, mul_zero, add_zero] at hsE; linarith
  have hsDα : sD * α = -2 * x1 := by
    have : p * (sD * α) = p * (-2 * x1) := by linear_combination (-sD) * hL + 2 * y1 * hsD - 2 * hF1
    exact mul_left_cancel₀ hp0 this
  have hsα : s * α = 2 * y1 * (y1 - y2) / p := by
    rw [eq_div_iff hp0]; linear_combination (-s) * hL + 2 * y1 * hN
  set n := ‖α • d + β • e‖ with hn
  have hn0 : n ≠ 0 := by
    rw [hn]; intro h0; rw [norm_eq_zero] at h0
    exact hα (LinearIndependent.pair_iff.1 hli α β h0).1
  have dline : ∀ x y k : ℝ, dist (pt V d e x y) (pt V d e (x + k * α) (y + k * β)) = |k| * n := by
    intro x y k
    rw [dist_comm, Hb.dist_pt, show x + k * α - x = k * α by ring, show y + k * β - y = k * β by ring,
      ← smul_smul, ← smul_smul, ← smul_add, norm_smul, Real.norm_eq_abs]
  have dEG : dist (pt V d e (x1 + sE * α) (y1 + sE * β)) (pt V d e x1 y1) = |sE| * n := by
    rw [dist_comm]; exact dline _ _ _
  have dGZ : dist (pt V d e x1 y1) (pt V d e 0 y1) = |x1| := by
    rw [Hb.dist_pt, show (x1 - 0) • d + (y1 - y1) • e = x1 • d by simp, norm_smul, hd1, mul_one,
      Real.norm_eq_abs]
  rw [dEG, dGZ, dline] at hratio
  rw [dline, hN]
  have dGN : dist (pt V d e x1 y1) (pt V d e (x2 + s * α) y1) = |x1 - (x2 + s * α)| := by
    rw [Hb.dist_pt, show (x1 - (x2 + s * α)) • d + (y1 - y1) • e = (x1 - (x2 + s * α)) • d by simp,
      norm_smul, hd1, mul_one, Real.norm_eq_abs]
  rw [dGN]
  have hsD0 : sD ≠ 0 := by intro h0; rw [h0, zero_mul] at hsDα; linarith
  have hden : 2 * (|sD| * n) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero (abs_ne_zero.2 hsD0) hn0)
  have hHe : H = |sE| * n / |x1| * (2 * (|sD| * n)) := by rw [eq_div_iff hden] at hratio; linarith
  have hsE' : sE = -x1 / α := by rw [eq_div_iff hα]; linarith
  have hsD' : sD = -2 * x1 / α := by rw [eq_div_iff hα]; linarith
  have hsEa : |sE| = x1 / |α| := by rw [hsE', abs_div, abs_neg, abs_of_pos hx1pos]
  have hsDa : |sD| = 2 * x1 / |α| := by
    rw [hsD', abs_div, abs_mul, abs_of_pos hx1pos]; norm_num
  have hNa : |x1 - (x2 + s * α)| = (y1 - y2) ^ 2 / p := by
    have : x1 - (x2 + s * α) = -((y1 - y2) ^ 2 / p) := by rw [hx1, hx2, hsα]; field_simp; ring
    rw [this, abs_neg, abs_of_nonneg (by positivity)]
  have hs2 : |s| ^ 2 = (2 * y1 * (y1 - y2) / p) ^ 2 / |α| ^ 2 := by
    rw [sq_abs, sq_abs, ← hsα]; field_simp
  have ha : |α| ≠ 0 := abs_ne_zero.2 hα
  rw [hHe, hsEa, hsDa, abs_of_pos hx1pos, hNa, mul_pow, hs2, hx1]
  field_simp

end OldestOpen.Listed.r3u18
