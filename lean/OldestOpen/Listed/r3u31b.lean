import Mathlib

/-!
# Unit r3u31, half b: Geminus, Introduction to the Phenomena 7-18

Conventions (spherics, R15):
* The sphere of the fixed stars is the unit sphere, written in the equatorial frame that turns with
  the stars: a star is the point `star α δ = (cos δ cos α, cos δ sin α, sin δ)` (right ascension `α`,
  declination `δ ∈ (-π/2, π/2)`; north is `+z`). The zodiac is the great circle with obliquity
  `ε ∈ (0, π/2)`; its point of longitude `l` (from the spring equinoctial point, in the order of
  the signs) is `ecl ε l = (cos l, sin l cos ε, sin l sin ε)`. Sign `k` (Aries = 0, ..., Pisces = 11)
  is the arc from `ecl ε (kπ/6)` to `ecl ε ((k+1)π/6)`; the summer tropical point is `l = π/2`.
* The observer's latitude is `φ ∈ (0, π/2)` (the pole is raised). The sphere turns uniformly, so
  time is measured by the turning angle `t` (sidereal time); a point `P` has altitude-sine
  `altP φ P t = sin φ · P_z + cos φ · (P_x cos t + P_y sin t)`, above the earth when positive.
* `P` rises at `t` when its altitude is zero and increasing there, and sets when zero and
  decreasing (`deriv`). An arc from `P` to `Q` "rises in time `s`" when `P` rises at some `t` and
  `Q` rises at `t + s` (so `s` is determined modulo a whole turn `2π`); likewise for setting. Two
  arcs rise "in equal times" when the same `s` serve for both.
* Time above / below the earth in one revolution is the Lebesgue measure of the hour angles
  `H ∈ (-π, π]` at which the altitude is positive / negative.
-/

open Real MeasureTheory Set

namespace OldestOpen.Listed.r3u31

namespace Hb

/-- Altitude-sine of the point `P` of the star sphere at turning angle `t`, latitude `φ`. -/
noncomputable def altP (φ : ℝ) (P : ℝ × ℝ × ℝ) (t : ℝ) : ℝ :=
  sin φ * P.2.2 + cos φ * (P.1 * cos t + P.2.1 * sin t)

/-- `P` rises at `t`: on the horizon and going up. -/
def risesP (φ : ℝ) (P : ℝ × ℝ × ℝ) (t : ℝ) : Prop :=
  altP φ P t = 0 ∧ 0 < deriv (altP φ P) t

/-- `P` sets at `t`: on the horizon and going down. -/
def setsP (φ : ℝ) (P : ℝ × ℝ × ℝ) (t : ℝ) : Prop :=
  altP φ P t = 0 ∧ deriv (altP φ P) t < 0

/-- The arc from `P` to `Q` rises in time `s`. -/
def risesIn (φ : ℝ) (P Q : ℝ × ℝ × ℝ) (s : ℝ) : Prop :=
  ∃ t, risesP φ P t ∧ risesP φ Q (t + s)

/-- The arc from `P` to `Q` sets in time `s`. -/
def setsIn (φ : ℝ) (P Q : ℝ × ℝ × ℝ) (s : ℝ) : Prop :=
  ∃ t, setsP φ P t ∧ setsP φ Q (t + s)

/-- The point of the zodiac at longitude `l`. -/
noncomputable def ecl (ε l : ℝ) : ℝ × ℝ × ℝ := (cos l, sin l * cos ε, sin l * sin ε)

/-- The fixed star of right ascension `α`, declination `δ`. -/
noncomputable def star (α δ : ℝ) : ℝ × ℝ × ℝ := (cos δ * cos α, cos δ * sin α, sin δ)

/-- Sign `k` rises in time `s` (taken in `[0, 2π)`). -/
def signRise (φ ε : ℝ) (k : ℕ) (s : ℝ) : Prop :=
  s ∈ Ico 0 (2 * π) ∧ risesIn φ (ecl ε (k * π / 6)) (ecl ε ((k + 1) * π / 6)) s

/-- Sign `k` sets in time `s` (taken in `[0, 2π)`). -/
def signSet (φ ε : ℝ) (k : ℕ) (s : ℝ) : Prop :=
  s ∈ Ico 0 (2 * π) ∧ setsIn φ (ecl ε (k * π / 6)) (ecl ε ((k + 1) * π / 6)) s

/-- Sign `k` rises in the longest time of all twelve. -/
def maxRise (φ ε : ℝ) (k : ℕ) : Prop :=
  ∀ j < 12, ∀ s sj, signRise φ ε k s → signRise φ ε j sj → sj ≤ s

/-- Sign `k` sets in the shortest time of all twelve. -/
def minSet (φ ε : ℝ) (k : ℕ) : Prop :=
  ∀ j < 12, ∀ s sj, signSet φ ε k s → signSet φ ε j sj → s ≤ sj

/-- Sign `k` rises in the shortest time of all twelve. -/
def minRise (φ ε : ℝ) (k : ℕ) : Prop :=
  ∀ j < 12, ∀ s sj, signRise φ ε k s → signRise φ ε j sj → s ≤ sj

/-- Sign `k` sets in the longest time of all twelve. -/
def maxSet (φ ε : ℝ) (k : ℕ) : Prop :=
  ∀ j < 12, ∀ s sj, signSet φ ε k s → signSet φ ε j sj → sj ≤ s

/-- Sign `k` rises in a middle time: some sign rises faster and some slower. -/
def midRise (φ ε : ℝ) (k : ℕ) : Prop :=
  ∀ s, signRise φ ε k s →
    (∃ j < 12, ∃ sj, signRise φ ε j sj ∧ sj < s) ∧ (∃ j < 12, ∃ sj, signRise φ ε j sj ∧ s < sj)

/-- Sign `k` sets in a middle time. -/
def midSet (φ ε : ℝ) (k : ℕ) : Prop :=
  ∀ s, signSet φ ε k s →
    (∃ j < 12, ∃ sj, signSet φ ε j sj ∧ sj < s) ∧ (∃ j < 12, ∃ sj, signSet φ ε j sj ∧ s < sj)

/-- Rate of change of the altitude-sine. -/
noncomputable def dalt (φ : ℝ) (P : ℝ × ℝ × ℝ) (t : ℝ) : ℝ :=
  cos φ * (-P.1 * sin t + P.2.1 * cos t)

lemma deriv_altP (φ : ℝ) (P : ℝ × ℝ × ℝ) (t : ℝ) : deriv (altP φ P) t = dalt φ P t := by
  have h : HasDerivAt (altP φ P) (cos φ * (P.1 * -sin t + P.2.1 * cos t)) t :=
    ((((hasDerivAt_cos t).const_mul P.1).add ((hasDerivAt_sin t).const_mul P.2.1)).const_mul
      (cos φ)).const_add (sin φ * P.2.2)
  rw [h.deriv, dalt]; ring

lemma rises_iff (φ : ℝ) (P : ℝ × ℝ × ℝ) (t : ℝ) :
    risesP φ P t ↔ altP φ P t = 0 ∧ 0 < dalt φ P t := by
  rw [risesP, deriv_altP]

lemma sets_iff (φ : ℝ) (P : ℝ × ℝ × ℝ) (t : ℝ) :
    setsP φ P t ↔ altP φ P t = 0 ∧ dalt φ P t < 0 := by
  rw [setsP, deriv_altP]

lemma alt_ecl_add_pi (φ ε l t : ℝ) : altP φ (ecl ε (l + π)) t = -altP φ (ecl ε l) t := by
  simp only [altP, ecl, cos_add_pi, sin_add_pi]; ring

lemma dalt_ecl_add_pi (φ ε l t : ℝ) : dalt φ (ecl ε (l + π)) t = -dalt φ (ecl ε l) t := by
  simp only [dalt, ecl, cos_add_pi, sin_add_pi]; ring

/-- Symmetry about the tropical points. -/
lemma trop (φ ε l t t' : ℝ) (h : t + t' = π) :
    risesP φ (ecl ε l) t ↔ setsP φ (ecl ε (π - l)) t' := by
  obtain rfl : t' = π - t := by linarith
  have hA : altP φ (ecl ε (π - l)) (π - t) = altP φ (ecl ε l) t := by
    simp only [altP, ecl, cos_pi_sub, sin_pi_sub]; ring
  have hD : dalt φ (ecl ε (π - l)) (π - t) = -dalt φ (ecl ε l) t := by
    simp only [dalt, ecl, cos_pi_sub, sin_pi_sub]; ring
  rw [rises_iff, sets_iff, hA, hD]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma eqA (φ ε l t t' : ℝ) (h : t + t' = -π) :
    altP φ (ecl ε (-l)) t' = -altP φ (ecl ε l) t ∧
      dalt φ (ecl ε (-l)) t' = dalt φ (ecl ε l) t := by
  obtain rfl : t' = -(t + π) := by linarith
  constructor
  · simp only [altP, ecl, cos_neg, sin_neg, cos_add_pi, sin_add_pi]; ring
  · simp only [dalt, ecl, cos_neg, sin_neg, cos_add_pi, sin_add_pi]; ring

/-- Symmetry about the equinoctial points (rising). -/
lemma eqR (φ ε l t t' : ℝ) (h : t + t' = -π) :
    risesP φ (ecl ε l) t ↔ risesP φ (ecl ε (-l)) t' := by
  obtain ⟨hA, hD⟩ := eqA φ ε l t t' h
  rw [rises_iff, rises_iff, hA, hD]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- Symmetry about the equinoctial points (setting). -/
lemma eqS (φ ε l t t' : ℝ) (h : t + t' = -π) :
    setsP φ (ecl ε l) t ↔ setsP φ (ecl ε (-l)) t' := by
  obtain ⟨hA, hD⟩ := eqA φ ε l t t' h
  rw [sets_iff, sets_iff, hA, hD]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

lemma sin_neg_gt_pi {s : ℝ} (hs : s ∈ Ico 0 (2 * π)) (h : sin s < 0) : π < s := by
  by_contra h'
  push Not at h'
  have := sin_nonneg_of_nonneg_of_le_pi hs.1 h'
  linarith

lemma sin_pos_lt_pi {s : ℝ} (hs : s ∈ Ico 0 (2 * π)) (h : 0 < sin s) : s < π := by
  by_contra h'
  push Not at h'
  have h2 := sin_nonneg_of_nonneg_of_le_pi (x := s - π) (by linarith) (by linarith [hs.2])
  rw [sin_sub_pi] at h2
  linarith

/-- Value `c` with: the star of declination `δ` is above the earth iff `cos H > c`. -/
noncomputable def cc (φ δ : ℝ) : ℝ := -(sin φ * sin δ) / (cos φ * cos δ)

lemma alt_star (φ α δ t : ℝ) :
    altP φ (star α δ) t = sin φ * sin δ + cos φ * cos δ * cos (t - α) ∧
      dalt φ (star α δ) t = -(cos φ * cos δ * sin (t - α)) := by
  constructor
  · simp only [altP, star, cos_sub]; ring
  · simp only [dalt, star, sin_sub]; ring

lemma risesStar {φ δ : ℝ} (hφ : 0 < cos φ) (hδ : 0 < cos δ) (α t : ℝ) :
    risesP φ (star α δ) t ↔ cos (t - α) = cc φ δ ∧ sin (t - α) < 0 := by
  have hK : 0 < cos φ * cos δ := mul_pos hφ hδ
  rw [rises_iff, (alt_star φ α δ t).1, (alt_star φ α δ t).2, cc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by field_simp; linarith, ?_⟩
    by_contra h; push Not at h; nlinarith [mul_nonneg hK.le h]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by nlinarith [mul_pos hK (neg_pos.2 h2)]⟩
    rw [h1]; field_simp; ring

lemma setsStar {φ δ : ℝ} (hφ : 0 < cos φ) (hδ : 0 < cos δ) (α t : ℝ) :
    setsP φ (star α δ) t ↔ cos (t - α) = cc φ δ ∧ 0 < sin (t - α) := by
  have hK : 0 < cos φ * cos δ := mul_pos hφ hδ
  rw [sets_iff, (alt_star φ α δ t).1, (alt_star φ α δ t).2, cc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by field_simp; linarith, ?_⟩
    by_contra h; push Not at h; nlinarith [mul_nonneg hK.le (neg_nonneg.2 h)]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by nlinarith [mul_pos hK h2]⟩
    rw [h1]; field_simp; ring

lemma c_bound {u c : ℝ} (h1 : cos u = c) (h2 : sin u ≠ 0) : -1 < c ∧ c < 1 := by
  have := sin_sq_add_cos_sq u
  have hs : 0 < sin u ^ 2 := by positivity
  constructor <;> nlinarith

lemma branch_neg {u c : ℝ} (h1 : cos u = c) (h2 : sin u < 0) :
    ∃ k : ℤ, u = -arccos c + k * (2 * π) := by
  obtain ⟨hc1, hc2⟩ := c_bound h1 h2.ne
  have hca : cos (arccos c) = cos u := by rw [cos_arccos hc1.le hc2.le, h1]
  obtain ⟨k, hk | hk⟩ := (cos_eq_cos_iff).1 hca
  · exfalso
    have : sin u = sin (arccos c) := by
      rw [hk, show 2 * (k : ℝ) * π + arccos c = arccos c + k * (2 * π) by ring,
        sin_add_int_mul_two_pi]
    rw [sin_arccos] at this
    have : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    linarith
  · exact ⟨k, by rw [hk]; ring⟩

lemma branch_pos {u c : ℝ} (h1 : cos u = c) (h2 : 0 < sin u) :
    ∃ k : ℤ, u = arccos c + k * (2 * π) := by
  obtain ⟨hc1, hc2⟩ := c_bound h1 h2.ne'
  have hca : cos (arccos c) = cos u := by rw [cos_arccos hc1.le hc2.le, h1]
  obtain ⟨k, hk | hk⟩ := (cos_eq_cos_iff).1 hca
  · exact ⟨k, by rw [hk]; ring⟩
  · exfalso
    have : sin u = -sin (arccos c) := by
      rw [hk, show 2 * (k : ℝ) * π - arccos c = -arccos c + k * (2 * π) by ring,
        sin_add_int_mul_two_pi, sin_neg]
    rw [sin_arccos] at this
    have : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    linarith

lemma at_branch {c : ℝ} (hc1 : -1 < c) (hc2 : c < 1) (k : ℤ) :
    cos (arccos c + k * (2 * π)) = c ∧ 0 < sin (arccos c + k * (2 * π)) ∧
      cos (-arccos c + k * (2 * π)) = c ∧ sin (-arccos c + k * (2 * π)) < 0 := by
  rw [cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi,
    sin_add_int_mul_two_pi, cos_neg, sin_neg, cos_arccos hc1.le hc2.le, sin_arccos]
  have : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  exact ⟨rfl, this, rfl, by linarith⟩

/-- An integer `k` with `0 < x + k·2π` and `x < 2π` has `k ≥ 0`. -/
lemma int_nonneg {x : ℝ} {k : ℤ} (hx : x < 2 * π) (h : 0 < x + k * (2 * π)) : (0 : ℝ) ≤ k := by
  have hk : (-1 : ℝ) < k := by
    by_contra h'; push Not at h'
    nlinarith [pi_pos]
  have : (-1 : ℤ) < k := by exact_mod_cast hk
  exact_mod_cast (show (0 : ℤ) ≤ k by omega)

lemma cc_lt {φ δ₁ δ₂ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < π / 2) (h1 : -(π / 2) < δ₁) (h12 : δ₁ < δ₂)
    (h2 : δ₂ < π / 2) : cc φ δ₂ < cc φ δ₁ := by
  have ht := tan_lt_tan_of_lt_of_lt_pi_div_two h1 h2 h12
  have hc1 : 0 < cos δ₁ := cos_pos_of_mem_Ioo ⟨h1, by linarith⟩
  have hc2 : 0 < cos δ₂ := cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have e : ∀ δ, cos δ ≠ 0 → cc φ δ = -(sin φ / cos φ) * tan δ := by
    intro δ hδ; rw [cc, tan_eq_sin_div_cos]; field_simp
  rw [e _ hc1.ne', e _ hc2.ne']
  have : 0 < sin φ / cos φ := div_pos hsφ hcφ
  nlinarith

/-- For `H ∈ [-π, π]` and `c ∈ [-1,1]`: `c < cos H ↔ |H| < arccos c`. -/
lemma cos_gt_iff {H c : ℝ} (hH1 : -π ≤ H) (hH2 : H ≤ π) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    (c < cos H ↔ |H| < arccos c) ∧ (cos H < c ↔ arccos c < |H|) := by
  have ha0 : 0 ≤ |H| := abs_nonneg H
  have haπ : |H| ≤ π := abs_le.2 ⟨by linarith, hH2⟩
  have hac : arccos (cos |H|) = |H| := arccos_cos ha0 haπ
  rw [← cos_abs H]
  have hm1 := neg_one_le_cos |H|
  have hm2 := cos_le_one |H|
  have A : ∀ x y : ℝ, -1 ≤ x → y ≤ 1 → x < y → arccos y < arccos x :=
    fun x y hx hy h => arccos_lt_arccos hx h hy
  constructor
  · constructor
    · intro h; rw [← hac]; exact A _ _ hc1 hm2 h
    · intro h
      rcases lt_trichotomy c (cos |H|) with h' | h' | h'
      · exact h'
      · exfalso; rw [h', hac] at h; linarith
      · exfalso; have := A _ _ hm1 hc2 h'; rw [hac] at this; linarith
  · constructor
    · intro h; rw [← hac]; exact A _ _ hm1 hc2 h
    · intro h
      rcases lt_trichotomy (cos |H|) c with h' | h' | h'
      · exact h'
      · exfalso; rw [← h', hac] at h; linarith
      · exfalso; have := A _ _ hc1 hm2 h'; rw [hac] at this; linarith

lemma meas_above {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    volume {H ∈ Ioc (-π) π | c < cos H} = ENNReal.ofReal (2 * arccos c) := by
  have ha := arccos_le_pi c
  have : {H ∈ Ioc (-π) π | c < cos H} = Ioo (-arccos c) (arccos c) := by
    ext H
    simp only [mem_setOf_eq, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact abs_lt.1 (((cos_gt_iff h1.le h2 hc1 hc2).1).1 h3)
    · rintro ⟨h1, h2⟩
      have h1' : -π < H := by linarith
      have h2' : H ≤ π := by linarith
      exact ⟨⟨h1', h2'⟩, ((cos_gt_iff h1'.le h2' hc1 hc2).1).2 (abs_lt.2 ⟨h1, h2⟩)⟩
  rw [this, Real.volume_Ioo]; congr 1; ring

lemma meas_below {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    volume {H ∈ Ioc (-π) π | cos H < c} = ENNReal.ofReal (2 * π - 2 * arccos c) := by
  have ha := arccos_le_pi c
  have ha0 := arccos_nonneg c
  have : {H ∈ Ioc (-π) π | cos H < c} = Ioo (-π) (-arccos c) ∪ Ioc (arccos c) π := by
    ext H
    simp only [mem_setOf_eq, mem_Ioc, mem_Ioo, mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have := ((cos_gt_iff h1.le h2 hc1 hc2).2).1 h3
      rcases lt_abs.1 this with h | h
      · right; exact ⟨h, h2⟩
      · left; exact ⟨h1, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨⟨h1, by linarith⟩, ((cos_gt_iff h1.le (by linarith) hc1 hc2).2).2 ?_⟩
        rw [lt_abs]; right; linarith
      · refine ⟨⟨by linarith, h2⟩, ((cos_gt_iff (by linarith) h2 hc1 hc2).2).2 ?_⟩
        rw [lt_abs]; left; exact h1
  rw [this, measure_union _ measurableSet_Ioc, Real.volume_Ioo, Real.volume_Ioc,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  · congr 1; ring
  · rw [Set.disjoint_left]
    rintro x ⟨_, hx⟩ ⟨hx', _⟩
    linarith

end Hb

open Hb

/-- `geminus-introduction-to-the-phenomena-7-13-17` (Geminus, Phaen. 7.13-17): "Aratus says: 'in
every night six twelfths of the circle always set, and as many rise' ... in both the longest and the
shortest nights a semicircle of the zodiac both rises and sets. This happens because of the
inclination of the zodiac: because of its obliquity the semicircles of the zodiac rise and set in
unequal times ... so in winter nights the signs that rise slowly come up, in summer nights those
that rise quickly." Stated: whenever a point of the zodiac sets the opposite point rises, and
whenever one rises the opposite sets (so from sunset to sunrise a semicircle rises and the other
sets); and the semicircle rising in the longest night (Cancer 1 to Capricorn 1) and that rising in
the shortest (Capricorn 1 to Cancer 1) rise in unequal times, the first in the longer (7.17); and
(7.15-16, R8: the zodiac lying low and oblique when Aries 1 rises, many parts rise together) every
initial arc of the semicircle from Aries 1 rises faster than the equal initial arc of the
semicircle from Libra 1. (Taken as wholes the two semicircles rise in equal times.) -/
def c26 : Prop :=
  ∀ φ ε : ℝ, 0 < φ → 0 < ε → φ + ε < π / 2 →
    ((∀ l t, setsP φ (ecl ε l) t ↔ risesP φ (ecl ε (l + π)) t) ∧
    (∀ l t, risesP φ (ecl ε l) t ↔ setsP φ (ecl ε (l + π)) t) ∧
    (∃ s, s ∈ Ico 0 (2 * π) ∧ risesIn φ (ecl ε (π / 2)) (ecl ε (3 * π / 2)) s) ∧
    (∃ s, s ∈ Ico 0 (2 * π) ∧ risesIn φ (ecl ε (3 * π / 2)) (ecl ε (π / 2)) s) ∧
    ∀ s₁ s₂, s₁ ∈ Ico 0 (2 * π) → s₂ ∈ Ico 0 (2 * π) →
      risesIn φ (ecl ε (π / 2)) (ecl ε (3 * π / 2)) s₁ →
      risesIn φ (ecl ε (3 * π / 2)) (ecl ε (π / 2)) s₂ → s₂ < s₁) ∧
    (∀ d, 0 < d → d < π → ∀ s₁ s₂, s₁ ∈ Ico 0 (2 * π) → s₂ ∈ Ico 0 (2 * π) →
      risesIn φ (ecl ε 0) (ecl ε d) s₁ → risesIn φ (ecl ε π) (ecl ε (π + d)) s₂ → s₁ < s₂)

/-- The clauses of `c26` from 7.13-14 and 7.17. -/
private theorem c26_part :
  ∀ φ ε : ℝ, 0 < φ → 0 < ε → φ + ε < π / 2 →
    (∀ l t, setsP φ (ecl ε l) t ↔ risesP φ (ecl ε (l + π)) t) ∧
    (∀ l t, risesP φ (ecl ε l) t ↔ setsP φ (ecl ε (l + π)) t) ∧
    (∃ s, s ∈ Ico 0 (2 * π) ∧ risesIn φ (ecl ε (π / 2)) (ecl ε (3 * π / 2)) s) ∧
    (∃ s, s ∈ Ico 0 (2 * π) ∧ risesIn φ (ecl ε (3 * π / 2)) (ecl ε (π / 2)) s) ∧
    ∀ s₁ s₂, s₁ ∈ Ico 0 (2 * π) → s₂ ∈ Ico 0 (2 * π) →
      risesIn φ (ecl ε (π / 2)) (ecl ε (3 * π / 2)) s₁ →
      risesIn φ (ecl ε (3 * π / 2)) (ecl ε (π / 2)) s₂ → s₂ < s₁ := by
  intro φ ε hφ hε hφε
  have hφ1 : φ < π / 2 := by linarith
  have hε1 : ε < π / 2 := by linarith
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hcε : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε (by linarith)
  set S := sin φ * sin ε with hS
  set C := cos φ * cos ε with hC
  have hS0 : 0 < S := mul_pos hsφ hsε
  have hC0 : 0 < C := mul_pos hcφ hcε
  have hSC : S < C := by
    have : 0 < cos (φ + ε) := cos_pos_of_mem_Ioo ⟨by linarith, hφε⟩
    rw [cos_add] at this; linarith
  have h3c : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two]; simp
  have h3s : sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  have hP : ∀ t, risesP φ (ecl ε (π / 2)) t ↔ S + C * sin t = 0 ∧ 0 < cos t := by
    intro t
    rw [rises_iff]
    simp only [altP, dalt, ecl, cos_pi_div_two, sin_pi_div_two]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [hS, hC]; linarith, ?_⟩
      by_contra h; push Not at h; nlinarith [mul_nonneg hC0.le (neg_nonneg.2 h)]
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [hS, hC] at h1; linarith, by nlinarith [mul_pos hC0 h2]⟩
  have hQ : ∀ t, risesP φ (ecl ε (3 * π / 2)) t ↔ S + C * sin t = 0 ∧ cos t < 0 := by
    intro t
    rw [rises_iff]
    simp only [altP, dalt, ecl, h3c, h3s]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [hS, hC]; linarith, ?_⟩
      by_contra h; push Not at h; nlinarith [mul_nonneg hC0.le h]
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [hS, hC] at h1; linarith, by nlinarith [mul_pos hC0 (neg_pos.2 h2)]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l t
    rw [sets_iff, rises_iff, alt_ecl_add_pi, dalt_ecl_add_pi]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · intro l t
    rw [sets_iff, rises_iff, alt_ecl_add_pi, dalt_ecl_add_pi]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · -- existence, winter semicircle
    set k := S / C
    have hk0 : 0 < k := div_pos hS0 hC0
    have hk1 : k < 1 := (div_lt_one hC0).2 hSC
    have hCk : C * k = S := by simp only [k]; field_simp
    set a := arcsin k
    have ha0 : 0 < a := arcsin_pos.2 hk0
    have ha1 : a < π / 2 := arcsin_lt_pi_div_two.2 hk1
    have hsa : sin a = k := sin_arcsin (by linarith) hk1.le
    have hca : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
    refine ⟨π + 2 * a, ⟨by linarith [pi_pos], by linarith⟩, -a, ?_, ?_⟩
    · rw [hP, sin_neg, cos_neg, hsa]; exact ⟨by linarith, hca⟩
    · rw [hQ, show -a + (π + 2 * a) = a + π by ring, sin_add_pi, cos_add_pi, hsa]
      exact ⟨by linarith, by linarith⟩
  · set k := S / C
    have hk0 : 0 < k := div_pos hS0 hC0
    have hk1 : k < 1 := (div_lt_one hC0).2 hSC
    have hCk : C * k = S := by simp only [k]; field_simp
    set a := arcsin k
    have ha0 : 0 < a := arcsin_pos.2 hk0
    have ha1 : a < π / 2 := arcsin_lt_pi_div_two.2 hk1
    have hsa : sin a = k := sin_arcsin (by linarith) hk1.le
    have hca : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
    refine ⟨π - 2 * a, ⟨by linarith, by linarith [pi_pos]⟩, a - π, ?_, ?_⟩
    · rw [hQ, sin_sub_pi, cos_sub_pi, hsa]; exact ⟨by linarith, by linarith⟩
    · rw [hP, show a - π + (π - 2 * a) = -a by ring, sin_neg, cos_neg, hsa]
      exact ⟨by linarith, hca⟩
  · intro s₁ s₂ hs₁ hs₂ ⟨t, ht1, ht2⟩ ⟨u, hu1, hu2⟩
    rw [hP] at ht1 hu2
    rw [hQ] at ht2 hu1
    -- winter: sin s₁ < 0
    have w : sin s₁ < 0 := by
      have hsin : sin (t + s₁) = sin t := by
        have : C * sin (t + s₁) = C * sin t := by linarith [ht1.1, ht2.1]
        exact mul_left_cancel₀ hC0.ne' this
      have hst : sin t < 0 := by
        by_contra hh; push Not at hh
        have := mul_nonneg hC0.le hh; linarith [ht1.1]
      have h1 : cos t * sin s₁ = sin t * (1 - cos s₁) := by rw [sin_add] at hsin; linarith
      by_contra hge; push Not at hge
      have e1 : 0 ≤ cos t * sin s₁ := mul_nonneg ht1.2.le hge
      have e2 : 1 - cos s₁ = 0 := by
        have : 0 ≤ 1 - cos s₁ := by linarith [cos_le_one s₁]
        have h3a : sin t * (1 - cos s₁) ≤ 0 := mul_nonpos_iff.2 (Or.inr ⟨hst.le, this⟩)
        have h3 : sin t * (1 - cos s₁) = 0 := le_antisymm h3a (by rw [← h1]; exact e1)
        exact (mul_eq_zero.1 h3).resolve_left hst.ne
      have hc1 : cos s₁ = 1 := by linarith
      have hs1 : sin s₁ = 0 := by
        have h4 := sin_sq_add_cos_sq s₁
        rw [hc1] at h4
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
      have := ht2.2
      rw [cos_add, hc1, hs1] at this
      linarith [ht1.2]
    have su : 0 < sin s₂ := by
      have hsin : sin (u + s₂) = sin u := by
        have : C * sin (u + s₂) = C * sin u := by linarith [hu1.1, hu2.1]
        exact mul_left_cancel₀ hC0.ne' this
      have hsu : sin u < 0 := by
        by_contra hh; push Not at hh
        have := mul_nonneg hC0.le hh; linarith [hu1.1]
      have h1 : cos u * sin s₂ = sin u * (1 - cos s₂) := by rw [sin_add] at hsin; linarith
      by_contra hge; push Not at hge
      have e1 : 0 ≤ cos u * sin s₂ := mul_nonneg_of_nonpos_of_nonpos hu1.2.le hge
      have e2 : 1 - cos s₂ = 0 := by
        have : 0 ≤ 1 - cos s₂ := by linarith [cos_le_one s₂]
        have h3a : sin u * (1 - cos s₂) ≤ 0 := mul_nonpos_iff.2 (Or.inr ⟨hsu.le, this⟩)
        have h3 : sin u * (1 - cos s₂) = 0 := le_antisymm h3a (by rw [← h1]; exact e1)
        exact (mul_eq_zero.1 h3).resolve_left hsu.ne
      have hc1 : cos s₂ = 1 := by linarith
      have hs1 : sin s₂ = 0 := by
        have h4 := sin_sq_add_cos_sq s₂
        rw [hc1] at h4
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
      have := hu2.2
      rw [cos_add, hc1, hs1] at this
      linarith [hu1.2]
    linarith [sin_neg_gt_pi hs₁ w, sin_pos_lt_pi hs₂ su]

/-- 7.15-16: each initial arc of the semicircle from Aries 1 rises faster than the equal initial
arc of the semicircle from Libra 1. -/
private lemma c26_new {φ ε : ℝ} (hφ : 0 < φ) (hε : 0 < ε) (hφε : φ + ε < π / 2) (d : ℝ)
    (hd0 : 0 < d) (hd1 : d < π) (s₁ s₂ : ℝ) (hs1 : s₁ ∈ Ico 0 (2 * π)) (hs2 : s₂ ∈ Ico 0 (2 * π))
    (h1 : risesIn φ (ecl ε 0) (ecl ε d) s₁) (h2 : risesIn φ (ecl ε π) (ecl ε (π + d)) s₂) :
    s₁ < s₂ := by
  obtain ⟨t, ht0, ht1⟩ := h1
  obtain ⟨u, hu0, hu1⟩ := h2
  have hp := pi_pos
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hcε : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hsd : 0 < sin d := sin_pos_of_pos_of_lt_pi hd0 hd1
  have hSC : sin φ * sin ε < cos φ * cos ε := by
    have := cos_pos_of_mem_Ioo (x := φ + ε) ⟨by linarith, hφε⟩
    rw [cos_add] at this; linarith
  -- Aries 1 rises at `t`, Libra 1 at `u`
  rw [rises_iff] at ht0 hu0
  have a0 : altP φ (ecl ε 0) t = cos φ * cos t := by simp [altP, Hb.ecl]
  have d0 : dalt φ (ecl ε 0) t = -(cos φ * sin t) := by simp [dalt, Hb.ecl]
  have a1 : altP φ (ecl ε π) u = -(cos φ * cos u) := by simp [altP, Hb.ecl]
  have d1 : dalt φ (ecl ε π) u = cos φ * sin u := by simp [dalt, Hb.ecl]
  rw [a0, d0] at ht0
  rw [a1, d1] at hu0
  have ct : cos t = 0 := by
    rcases mul_eq_zero.1 ht0.1 with h | h
    · linarith
    · exact h
  have st : sin t < 0 := by
    by_contra h; push Not at h; nlinarith [mul_nonneg hcφ.le h, ht0.2]
  have cu : cos u = 0 := by
    rcases mul_eq_zero.1 (neg_eq_zero.1 hu0.1) with h | h
    · linarith
    · exact h
  have su : 0 < sin u := by
    by_contra h; push Not at h; nlinarith [mul_nonneg hcφ.le (neg_nonneg.2 h), hu0.2]
  obtain ⟨k1, hk1⟩ := branch_neg ct st
  obtain ⟨k2, hk2⟩ := branch_pos cu su
  rw [arccos_zero] at hk1 hk2
  -- the point `ecl ε d` as a star
  have hy0 : 0 < sin d * cos ε := mul_pos hsd hcε
  have hR : 0 < cos d ^ 2 + (sin d * cos ε) ^ 2 := by positivity
  have hR0 : 0 < √(cos d ^ 2 + (sin d * cos ε) ^ 2) := Real.sqrt_pos.2 hR
  have hR2 : √(cos d ^ 2 + (sin d * cos ε) ^ 2) ^ 2 = cos d ^ 2 + (sin d * cos ε) ^ 2 :=
    sq_sqrt hR.le
  set R := √(cos d ^ 2 + (sin d * cos ε) ^ 2) with hRdef
  have hRne : R ≠ 0 := hR0.ne'
  have hxR : (cos d / R) ^ 2 + (sin d * cos ε / R) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hR2]; exact div_self (pow_ne_zero 2 hRne)
  have hb1 : -1 ≤ cos d / R := by nlinarith [sq_nonneg (sin d * cos ε / R)]
  have hb2 : cos d / R ≤ 1 := by nlinarith [sq_nonneg (sin d * cos ε / R)]
  have hca : cos (arccos (cos d / R)) = cos d / R := cos_arccos hb1 hb2
  have hsa : sin (arccos (cos d / R)) = sin d * cos ε / R := by
    rw [sin_arccos, show 1 - (cos d / R) ^ 2 = (sin d * cos ε / R) ^ 2 by linarith,
      Real.sqrt_sq (div_pos hy0 hR0).le]
  set α := arccos (cos d / R) with hαdef
  have hyR : 0 < sin d * cos ε / R := div_pos hy0 hR0
  have hα0 : 0 < α := lt_of_le_of_ne (arccos_nonneg _) (fun h => by
    rw [← h, sin_zero] at hsa; linarith)
  have hαπ : α < π := lt_of_le_of_ne (arccos_le_pi _) (fun h => by
    rw [h, sin_pi] at hsa; linarith)
  have hK : 0 < cos φ * R := mul_pos hcφ hR0
  have altQ : ∀ τ, altP φ (ecl ε d) τ = sin φ * (sin d * sin ε) + cos φ * R * cos (τ - α) := by
    intro τ; simp only [altP, Hb.ecl]; rw [cos_sub, hca, hsa]; field_simp; try ring
  have daltQ : ∀ τ, dalt φ (ecl ε d) τ = -(cos φ * R * sin (τ - α)) := by
    intro τ; simp only [dalt, Hb.ecl]; rw [sin_sub, hca, hsa]; field_simp; try ring
  set c := -(sin φ * (sin d * sin ε)) / (cos φ * R) with hcdef
  -- `ecl ε d` rises at `t + s₁` and sets at `u + s₂`
  rw [rises_iff, altQ, daltQ] at ht1
  rw [add_comm π d, rises_iff, alt_ecl_add_pi, dalt_ecl_add_pi, altQ, daltQ] at hu1
  have e1 : cos (t + s₁ - α) = c := by rw [hcdef, eq_div_iff hK.ne']; linarith [ht1.1]
  have e2 : sin (t + s₁ - α) < 0 := by
    by_contra h; push Not at h; linarith [mul_nonneg hK.le h, ht1.2]
  have e3 : cos (u + s₂ - α) = c := by rw [hcdef, eq_div_iff hK.ne']; linarith [hu1.1]
  have e4 : 0 < sin (u + s₂ - α) := by
    by_contra h; push Not at h; linarith [mul_nonneg hK.le (neg_nonneg.2 h), hu1.2]
  obtain ⟨k3, hk3⟩ := branch_neg e1 e2
  obtain ⟨k4, hk4⟩ := branch_pos e3 e4
  obtain ⟨cb1, cb2⟩ := c_bound e1 e2.ne
  have hc0 : c < 0 := by
    rw [hcdef]
    exact div_neg_of_neg_of_pos (by have := mul_pos hsφ (mul_pos hsd hsε); linarith) hK
  have hA1 : π / 2 < arccos c := by
    have := arccos_lt_arccos cb1.le hc0 (by norm_num : (0 : ℝ) ≤ 1)
    rwa [arccos_zero] at this
  have hA2 : arccos c < π := by
    have := arccos_lt_arccos (by norm_num : (-1 : ℝ) ≤ -1) cb1 cb2.le
    rwa [arccos_neg_one] at this
  -- the rising time of the arc is positive: `arccos c - π/2 < α`
  have key : arccos c - π / 2 < α := by
    by_contra hcon; push Not at hcon
    have hαh : α ≤ π / 2 := by linarith
    have ec : -c * (cos φ * R) = sin φ * (sin d * sin ε) := by rw [hcdef]; field_simp
    have es : sin α * (cos φ * R) = cos φ * (sin d * cos ε) := by rw [hsa]; field_simp
    have hlt : -c * (cos φ * R) < sin α * (cos φ * R) := by
      rw [ec, es]; linarith [mul_lt_mul_of_pos_left hSC hsd]
    have hlt' := lt_of_mul_lt_mul_right hlt hK.le
    have hle := sin_le_sin_of_le_of_le_pi_div_two (x := α) (y := arccos c - π / 2)
      (by linarith) (by linarith) hcon
    rw [sin_sub_pi_div_two, cos_arccos cb1.le cb2.le] at hle
    linarith
  have hs1e : s₁ = α - arccos c + π / 2 + ((k3 - k1 : ℤ) : ℝ) * (2 * π) := by
    push_cast; linarith
  have hs2e : s₂ = α + arccos c - π / 2 + ((k4 - k2 : ℤ) : ℝ) * (2 * π) := by
    push_cast; linarith
  obtain ⟨hs1a, hs1b⟩ := hs1
  obtain ⟨hs2a, hs2b⟩ := hs2
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have m1a : (-1 : ℝ) < ((k3 - k1 : ℤ) : ℝ) := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h h2π; linarith
  have m1b : ((k3 - k1 : ℤ) : ℝ) < 1 := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h h2π; linarith
  have m2a : (-1 : ℝ) < ((k4 - k2 : ℤ) : ℝ) := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h h2π; linarith
  have m2b : ((k4 - k2 : ℤ) : ℝ) < 1 := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h h2π; linarith
  have z1 : k3 - k1 = 0 := by
    have a : (-1 : ℤ) < k3 - k1 := by exact_mod_cast m1a
    have b : k3 - k1 < (1 : ℤ) := by exact_mod_cast m1b
    omega
  have z2 : k4 - k2 = 0 := by
    have a : (-1 : ℤ) < k4 - k2 := by exact_mod_cast m2a
    have b : k4 - k2 < (1 : ℤ) := by exact_mod_cast m2b
    omega
  rw [z1] at hs1e
  rw [z2] at hs2e
  simp only [Int.cast_zero, zero_mul, add_zero] at hs1e hs2e
  linarith

theorem c26_true : c26 := fun φ ε hφ hε hφε =>
  ⟨c26_part φ ε hφ hε hφε, fun d hd0 hd1 s₁ s₂ hs1 hs2 h1 h2 =>
    c26_new hφ hε hφε d hd0 hd1 s₁ s₂ hs1 hs2 h1 h2⟩

/-- `geminus-introduction-to-the-phenomena-7-18-22` (Geminus, Phaen. 7.18-22): "The ancients, as they
were ignorant about the signs in syzygy, so they also erred about the rising times of the signs.
For supposing the circle of the signs to be most upright when Cancer 1 culminates, since at that
time Libra rises and Aries sets, they declared that Libra rises in the most time and Aries sets in
the most time. Again, since the circle of the signs becomes lowest when Capricorn 1 culminates,
and at that time Aries rises and Libra sets, they declared that Aries rises fastest and Libra sets
in the least time. Again, since the circle of the signs takes a middle inclination to the horizon
when Aries 1 culminates, and at that time Cancer rises and Capricorn sets, they declared that
Cancer has a middle time of rising and Capricorn a middle time of setting. Again, when the Claws
culminate, Capricorn will have a middle time of rising and Cancer of setting." Stated: the view
reported, each extreme taken as held by the one sign alone ("and not only the Claws, as the
ancients supposed", 7.25). Refuted: Virgo rises in the same time as Libra (equinoctial symmetry,
`c29`), so Libra is not alone in the longest rising time. -/
def c27 : Prop :=
  ∀ φ ε : ℝ, 0 < φ → 0 < ε → φ + ε < π / 2 →
    (∀ j < 12, j ≠ 6 → ∀ s sj, signRise φ ε 6 s → signRise φ ε j sj → sj < s) ∧
    (∀ j < 12, j ≠ 0 → ∀ s sj, signSet φ ε 0 s → signSet φ ε j sj → sj < s) ∧
    (∀ j < 12, j ≠ 0 → ∀ s sj, signRise φ ε 0 s → signRise φ ε j sj → s < sj) ∧
    (∀ j < 12, j ≠ 6 → ∀ s sj, signSet φ ε 6 s → signSet φ ε j sj → s < sj) ∧
    midRise φ ε 3 ∧ midSet φ ε 9 ∧ midRise φ ε 9 ∧ midSet φ ε 3

/-- `geminus-introduction-to-the-phenomena-7-23-31` (Geminus, Phaen. 7.23-31): "This exposition of the
rising times by the ancients is mistaken ... Virgo and Libra rise in equal time ... and since the
circle of the signs is most upright when Gemini and Cancer culminate, Virgo and Libra rise in the
most time, and not only the Claws, as the ancients supposed ... since the circle of the signs is
lowest when Sagittarius and Capricorn culminate, Virgo and Libra set in the least time ... when
Pisces and Aries culminate the zodiac has a middle inclination, so Gemini and Cancer take a middle
time of rising, Sagittarius and Capricorn of setting ... Sagittarius and Capricorn will take a middle
time of rising, Gemini and Cancer of setting." Scribe's text (R7): the editor's insertions
"Pisces and Aries set (in the most time)" and "Pisces and Aries rise (in the least time)" are not
stated. Signs: Aries 0, Gemini 2, Cancer 3, Virgo 5, Libra 6, Sagittarius 8, Capricorn 9. -/
def c28 : Prop :=
  ∀ φ ε : ℝ, 0 < φ → 0 < ε → φ + ε < π / 2 →
    maxRise φ ε 5 ∧ maxRise φ ε 6 ∧ minSet φ ε 5 ∧ minSet φ ε 6 ∧
    midRise φ ε 2 ∧ midRise φ ε 3 ∧ midSet φ ε 8 ∧ midSet φ ε 9 ∧
    midRise φ ε 8 ∧ midRise φ ε 9 ∧ midSet φ ε 2 ∧ midSet φ ε 3

/-- `geminus-introduction-to-the-phenomena-7-32` (Geminus, Phaen. 7.32): "From these it is clear that
arcs equally distant from the tropical points [rise and set in equal time, the one rising, the
other setting], and [arcs equally distant] from the equinoctial points rise and set in equal time."
Stated (R8, the theorem of Euclid's Phaenomena): an arc rises in the time its mirror image about
the tropical point sets; an arc and its mirror image about the equinoctial point rise in equal times
and set in equal times. -/
def c29 : Prop :=
  ∀ φ ε : ℝ, 0 < φ → φ < π / 2 → 0 < ε → ε < π / 2 →
    ∀ l₁ l₂ : ℝ, l₁ < l₂ → l₂ < l₁ + 2 * π →
      (∀ s, risesIn φ (ecl ε l₁) (ecl ε l₂) s ↔ setsIn φ (ecl ε (π - l₂)) (ecl ε (π - l₁)) s) ∧
      (∀ s, risesIn φ (ecl ε l₁) (ecl ε l₂) s ↔ risesIn φ (ecl ε (-l₂)) (ecl ε (-l₁)) s) ∧
      (∀ s, setsIn φ (ecl ε l₁) (ecl ε l₂) s ↔ setsIn φ (ecl ε (-l₂)) (ecl ε (-l₁)) s)

theorem c29_true : c29 := by
  intro φ ε _ _ _ _ l₁ l₂ _ _
  refine ⟨fun s => ⟨?_, ?_⟩, fun s => ⟨?_, ?_⟩, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨t, h1, h2⟩
    refine ⟨π - t - s, (trop φ ε l₂ (t + s) _ (by ring)).1 h2, ?_⟩
    exact (trop φ ε l₁ t _ (by ring)).1 h1
  · rintro ⟨t, h1, h2⟩
    refine ⟨π - t - s, (trop φ ε l₁ _ (t + s) (by ring)).2 h2, ?_⟩
    exact (trop φ ε l₂ _ t (by ring)).2 h1
  · rintro ⟨t, h1, h2⟩
    exact ⟨-(t + s) - π, (eqR φ ε l₂ (t + s) _ (by ring)).1 h2,
      (eqR φ ε l₁ t _ (by ring)).1 h1⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨-(t + s) - π, (eqR φ ε l₁ (-(t + s) - π) (t + s) (by ring)).2 h2,
      (eqR φ ε l₂ (-(t + s) - π + s) t (by ring)).2 h1⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨-(t + s) - π, (eqS φ ε l₂ (t + s) _ (by ring)).1 h2,
      (eqS φ ε l₁ t _ (by ring)).1 h1⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨-(t + s) - π, (eqS φ ε l₁ (-(t + s) - π) (t + s) (by ring)).2 h2,
      (eqS φ ε l₂ (-(t + s) - π + s) t (by ring)).2 h1⟩

private lemma angle_ofB {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : ∃ θ, cos θ = c ∧ sin θ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hs : √(1 - c ^ 2) = |s| := by
    rw [show 1 - c ^ 2 = s ^ 2 by linarith]; exact Real.sqrt_sq_eq_abs s
  rcases le_or_gt 0 s with h0 | h0
  · exact ⟨arccos c, cos_arccos hc1 hc2, by rw [sin_arccos, hs, abs_of_nonneg h0]⟩
  · exact ⟨-arccos c, by rw [cos_neg, cos_arccos hc1 hc2],
      by rw [sin_neg, sin_arccos, hs, abs_of_neg h0, neg_neg]⟩

/-- A point off the poles whose parallel is cut by the horizon rises. -/
private lemma rise_exists {φ : ℝ} (hc : 0 < cos φ) (P : ℝ × ℝ × ℝ) (hR : 0 < P.1 ^ 2 + P.2.1 ^ 2)
    (hk : (sin φ * P.2.2) ^ 2 < cos φ ^ 2 * (P.1 ^ 2 + P.2.1 ^ 2)) : ∃ t, risesP φ P t := by
  have hR0 : 0 < √(P.1 ^ 2 + P.2.1 ^ 2) := Real.sqrt_pos.2 hR
  have hR2 : √(P.1 ^ 2 + P.2.1 ^ 2) ^ 2 = P.1 ^ 2 + P.2.1 ^ 2 := sq_sqrt hR.le
  set R := √(P.1 ^ 2 + P.2.1 ^ 2)
  have hRne : R ≠ 0 := hR0.ne'
  obtain ⟨α, hca, hsa⟩ := angle_ofB (c := P.1 / R) (s := P.2.1 / R) (by
    rw [div_pow, div_pow, ← add_div, hR2]; exact div_self hR.ne')
  have hx : P.1 = R * cos α := by rw [hca]; field_simp
  have hy : P.2.1 = R * sin α := by rw [hsa]; field_simp
  have hK : 0 < cos φ * R := mul_pos hc hR0
  have hKne : cos φ * R ≠ 0 := hK.ne'
  set c := -(sin φ * P.2.2) / (cos φ * R) with hcdef
  have hcK : cos φ * R * c = -(sin φ * P.2.2) := by rw [hcdef]; field_simp
  have hc2 : c ^ 2 < 1 := by
    have h1 : (cos φ * R * c) ^ 2 < (cos φ * R) ^ 2 := by
      rw [hcK, neg_sq, mul_pow (cos φ) R, hR2]; exact hk
    have hK2 : 0 < (cos φ * R) ^ 2 := by positivity
    nlinarith
  have hc1 : -1 < c := by nlinarith
  have hc1' : c < 1 := by nlinarith
  refine ⟨α - arccos c, ?_⟩
  rw [rises_iff]
  simp only [altP, dalt]
  rw [hx, hy, cos_sub, sin_sub, cos_arccos hc1.le hc1'.le, sin_arccos]
  have hsq : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  constructor
  · linear_combination hcK + cos φ * R * c * sin_sq_add_cos_sq α
  · have e : cos φ * (-(R * cos α) * (sin α * c - cos α * √(1 - c ^ 2)) +
        R * sin α * (cos α * c + sin α * √(1 - c ^ 2))) = cos φ * R * √(1 - c ^ 2) := by
      linear_combination cos φ * R * √(1 - c ^ 2) * sin_sq_add_cos_sq α
    rw [e]; exact mul_pos hK hsq

/-- Every point of the zodiac rises (where `φ + ε < π/2`). -/
private lemma ecl_rises {φ ε : ℝ} (hφ : 0 < φ) (hε : 0 < ε) (hφε : φ + ε < π / 2) (l : ℝ) :
    ∃ t, risesP φ (ecl ε l) t := by
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hsc : sin ε < cos φ := by
    rw [← sin_pi_div_two_sub]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hb : sin ε ^ 2 < cos φ ^ 2 := by nlinarith
  have hl := sin_sq_add_cos_sq l
  have he := sin_sq_add_cos_sq ε
  have hs2 : sin l ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cos l)]
  have hab : sin l ^ 2 * sin ε ^ 2 ≤ sin ε ^ 2 := by nlinarith [sq_nonneg (sin ε)]
  have hc1 : cos φ ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq φ, sq_nonneg (sin φ)]
  have key : (ecl ε l).1 ^ 2 + (ecl ε l).2.1 ^ 2 = 1 - sin l ^ 2 * sin ε ^ 2 := by
    show cos l ^ 2 + (sin l * cos ε) ^ 2 = 1 - sin l ^ 2 * sin ε ^ 2
    linear_combination (sin l ^ 2) * he + hl
  apply rise_exists hcφ
  · rw [key]; linarith
  · rw [key]
    show (sin φ * (sin l * sin ε)) ^ 2 < cos φ ^ 2 * (1 - sin l ^ 2 * sin ε ^ 2)
    have e : (sin φ * (sin l * sin ε)) ^ 2 = (1 - cos φ ^ 2) * (sin l ^ 2 * sin ε ^ 2) := by
      linear_combination (sin l ^ 2 * sin ε ^ 2) * sin_sq_add_cos_sq φ
    rw [e]; nlinarith

private lemma risesP_sub {φ : ℝ} (P : ℝ × ℝ × ℝ) (t : ℝ) (k : ℤ) :
    risesP φ P (t - k * (2 * π)) ↔ risesP φ P t := by
  rw [rises_iff, rises_iff]
  simp only [altP, dalt, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

private lemma rise_time_exists {φ : ℝ} {P Q : ℝ × ℝ × ℝ} (hP : ∃ t, risesP φ P t)
    (hQ : ∃ t, risesP φ Q t) : ∃ s, s ∈ Ico 0 (2 * π) ∧ risesIn φ P Q s := by
  obtain ⟨t1, h1⟩ := hP
  obtain ⟨t2, h2⟩ := hQ
  refine ⟨toIcoMod two_pi_pos 0 (t2 - t1),
    by simpa using toIcoMod_mem_Ico two_pi_pos 0 (t2 - t1), t1, h1, ?_⟩
  have e : t1 + toIcoMod two_pi_pos 0 (t2 - t1) =
      t2 - (toIcoDiv two_pi_pos 0 (t2 - t1) : ℝ) * (2 * π) := by
    unfold toIcoMod; rw [zsmul_eq_mul]; ring
  rw [e, risesP_sub]; exact h2

private lemma ecl_add_two_pi (ε x : ℝ) : ecl ε (x + 2 * π) = ecl ε x := by
  simp only [Hb.ecl, cos_add_two_pi, sin_add_two_pi]

theorem c27_false : ¬ c27 := by
  intro h
  have hp := pi_pos
  have hφ : (0 : ℝ) < π / 8 := by positivity
  have hφ1 : π / 8 < π / 2 := by linarith
  have hφε : π / 8 + π / 8 < π / 2 := by linarith
  obtain ⟨s, hs, hr⟩ := rise_time_exists (ecl_rises hφ hφ hφε (((6 : ℕ) : ℝ) * π / 6))
    (ecl_rises hφ hφ hφε ((((6 : ℕ) : ℝ) + 1) * π / 6))
  have h6 : signRise (π / 8) (π / 8) 6 s := ⟨hs, hr⟩
  have e1 : ecl (π / 8) (-((((5 : ℕ) : ℝ) + 1) * π / 6)) = ecl (π / 8) (((6 : ℕ) : ℝ) * π / 6) := by
    rw [show ((6 : ℕ) : ℝ) * π / 6 = -((((5 : ℕ) : ℝ) + 1) * π / 6) + 2 * π by push_cast; ring,
      ecl_add_two_pi]
  have e2 : ecl (π / 8) (-(((5 : ℕ) : ℝ) * π / 6)) =
      ecl (π / 8) ((((6 : ℕ) : ℝ) + 1) * π / 6) := by
    rw [show (((6 : ℕ) : ℝ) + 1) * π / 6 = -(((5 : ℕ) : ℝ) * π / 6) + 2 * π by push_cast; ring,
      ecl_add_two_pi]
  have hsym := (c29_true (π / 8) (π / 8) hφ hφ1 hφ hφ1 (((5 : ℕ) : ℝ) * π / 6)
    ((((5 : ℕ) : ℝ) + 1) * π / 6) (by push_cast; linarith) (by push_cast; linarith)).2.1 s
  have h5 : signRise (π / 8) (π / 8) 5 s := ⟨hs, hsym.2 (by rw [e1, e2]; exact hr)⟩
  exact lt_irrefl s ((h (π / 8) (π / 8) hφ hφ hφε).1 5 (by norm_num) (by norm_num) s s h6 h5)

/-- `geminus-introduction-to-the-phenomena-7-37` (Geminus, Phaen. 7.37): "And those of the signs which
rise in the most time set in the least time, and those which rise in the least time set in the
most time." -/
def c30 : Prop :=
  ∀ φ ε : ℝ, 0 < φ → 0 < ε → φ + ε < π / 2 → ∀ k < 12,
    (maxRise φ ε k → minSet φ ε k) ∧ (minRise φ ε k → maxSet φ ε k)

/-- `geminus-introduction-to-the-phenomena-8-44-45` (Geminus, Phaen. 8.44-45): "hence in no period
should the hollow months be made equal to the full, but the full must exceed the hollow. For if the
monthly time were only 29 1/2 days, the full and hollow months would have to be equal; but as it is
there is a perceptible part in the monthly time which makes up a day's magnitude, for which reason
the full months must exceed the hollow." A hollow month has 29 days, a full one 30; a period of `H`
hollow and `F` full months agrees with the moon when its days equal its number of months times the
mean month. -/
def c32 : Prop :=
  (∀ H F : ℕ, (29 * H + 30 * F : ℚ) = (H + F) * (59 / 2) → H = F) ∧
  ∀ m : ℚ, 59 / 2 < m → ∀ H F : ℕ, 0 < H + F → (29 * H + 30 * F : ℚ) = (H + F) * m → H < F

theorem c32_true : c32 := by
  refine ⟨fun H F h => ?_, fun m hm H F hHF h => ?_⟩
  · have : (H : ℚ) = F := by linarith
    exact_mod_cast this
  · have hpos : (0 : ℚ) < H + F := by exact_mod_cast hHF
    have : (H : ℚ) < F := by nlinarith
    exact_mod_cast this

/-- `geminus-introduction-to-the-phenomena-13-29` (Geminus, Phaen. 13.29): "For the stars lying on
the zodiac the morning rising and the evening setting happen together, and again the morning
setting and the evening rising together. For the other stars the said kinds are not accomplished
together, but differ in their times." Stated (true risings and settings, the sun at ecliptic
longitude `s`): for a star at an ecliptic point, it rises when the sun rises exactly when it sets
when the sun sets, and it sets when the sun rises exactly when it rises when the sun sets; for a
star off the zodiac that rises, there are positions of the sun for which one of each pair happens
and not the other. -/
def c45 : Prop :=
  ∀ φ ε : ℝ, 0 < φ → 0 < ε → φ + ε < π / 2 →
    (∀ l s : ℝ,
      ((∃ t, risesP φ (ecl ε l) t ∧ risesP φ (ecl ε s) t) ↔
        (∃ t, setsP φ (ecl ε l) t ∧ setsP φ (ecl ε s) t)) ∧
      ((∃ t, setsP φ (ecl ε l) t ∧ risesP φ (ecl ε s) t) ↔
        (∃ t, risesP φ (ecl ε l) t ∧ setsP φ (ecl ε s) t))) ∧
    (∀ α δ : ℝ, -(π / 2) < δ → δ < π / 2 → (∀ l, star α δ ≠ ecl ε l) →
      (∃ t, risesP φ (star α δ) t) →
      (∃ s, ¬ ((∃ t, risesP φ (star α δ) t ∧ risesP φ (ecl ε s) t) ↔
        (∃ t, setsP φ (star α δ) t ∧ setsP φ (ecl ε s) t))) ∧
      (∃ s, ¬ ((∃ t, setsP φ (star α δ) t ∧ risesP φ (ecl ε s) t) ↔
        (∃ t, risesP φ (star α δ) t ∧ setsP φ (ecl ε s) t))))

/-- `geminus-introduction-to-the-phenomena-14-1-3` (Geminus, Phaen. 14.1-3): "Of the stars, moving
in a circular course from east to west, those lying on the equator travel an equal course above
the earth and below it, for the equator is bisected by the horizon. Those lying north of the equator
travel a longer time above the earth and a shorter below ... the horizon cuts off greater segments
above the earth because of the elevation of the pole. Those lying south travel a shorter course
above the earth and a longer below." The star of declination `δ`, at hour angle `H`, has
altitude-sine `sin φ sin δ + cos φ cos δ cos H`; one revolution is `H ∈ (-π, π]`. -/
def c46 : Prop :=
  ∀ φ δ : ℝ, 0 < φ → φ < π / 2 → -(π / 2) < δ → δ < π / 2 →
    (δ = 0 →
      volume {H ∈ Ioc (-π) π | 0 < sin φ * sin δ + cos φ * cos δ * cos H} =
        volume {H ∈ Ioc (-π) π | sin φ * sin δ + cos φ * cos δ * cos H < 0}) ∧
    (0 < δ →
      volume {H ∈ Ioc (-π) π | sin φ * sin δ + cos φ * cos δ * cos H < 0} <
        volume {H ∈ Ioc (-π) π | 0 < sin φ * sin δ + cos φ * cos δ * cos H}) ∧
    (δ < 0 →
      volume {H ∈ Ioc (-π) π | 0 < sin φ * sin δ + cos φ * cos δ * cos H} <
        volume {H ∈ Ioc (-π) π | sin φ * sin δ + cos φ * cos δ * cos H < 0})

theorem c46_true : c46 := by
  intro φ δ hφ hφ1 hδ1 hδ2
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hcδ : 0 < cos δ := cos_pos_of_mem_Ioo ⟨hδ1, hδ2⟩
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hK : 0 < cos φ * cos δ := mul_pos hcφ hcδ
  set c := cc φ δ with hcdef
  have e : ∀ H, sin φ * sin δ + cos φ * cos δ * cos H = cos φ * cos δ * (cos H - c) := by
    intro H; rw [hcdef, cc]; field_simp; ring
  have hA : {H ∈ Ioc (-π) π | 0 < sin φ * sin δ + cos φ * cos δ * cos H} =
      {H ∈ Ioc (-π) π | c < cos H} := by
    ext H; simp only [mem_sep_iff, e, mul_pos_iff_of_pos_left hK, sub_pos]
  have hB : {H ∈ Ioc (-π) π | sin φ * sin δ + cos φ * cos δ * cos H < 0} =
      {H ∈ Ioc (-π) π | cos H < c} := by
    ext H; simp only [mem_sep_iff, e]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by by_contra h; push Not at h; nlinarith [mul_nonneg hK.le (sub_nonneg.2 h)]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by nlinarith [mul_pos hK (sub_pos.2 h2)]⟩
  rw [hA, hB]
  have hall1 : ∀ c' : ℝ, c' < -1 → {H ∈ Ioc (-π) π | c' < cos H} = Ioc (-π) π := by
    intro c' h; ext H; simp only [mem_sep_iff, and_iff_left_iff_imp]
    intro _; linarith [neg_one_le_cos H]
  have hemp1 : ∀ c' : ℝ, c' < -1 → {H ∈ Ioc (-π) π | cos H < c'} = ∅ := by
    intro c' h; ext H; simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and]
    intro _; linarith [neg_one_le_cos H]
  have hall2 : ∀ c' : ℝ, 1 < c' → {H ∈ Ioc (-π) π | cos H < c'} = Ioc (-π) π := by
    intro c' h; ext H; simp only [mem_sep_iff, and_iff_left_iff_imp]
    intro _; linarith [cos_le_one H]
  have hemp2 : ∀ c' : ℝ, 1 < c' → {H ∈ Ioc (-π) π | c' < cos H} = ∅ := by
    intro c' h; ext H; simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and]
    intro _; linarith [cos_le_one H]
  have hfull : (0 : ENNReal) < volume (Ioc (-π) π) := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.2 (by linarith [pi_pos])
  refine ⟨fun h0 => ?_, fun hpos => ?_, fun hneg => ?_⟩
  · have : c = 0 := by rw [hcdef, cc, h0]; simp
    rw [meas_above (by linarith) (by linarith), meas_below (by linarith) (by linarith), this,
      arccos_zero]
    congr 1; ring
  · have hsδ : 0 < sin δ := sin_pos_of_pos_of_lt_pi hpos (by linarith)
    have hc : c < 0 := by
      rw [hcdef, cc, neg_div]; exact neg_neg_of_pos (div_pos (mul_pos hsφ hsδ) hK)
    rcases lt_or_ge c (-1) with h | h
    · rw [hall1 c h, hemp1 c h, measure_empty]; exact hfull
    · rw [meas_above h (by linarith), meas_below h (by linarith)]
      have : π / 2 < arccos c := lt_of_not_ge (fun h' => by
        have := (arccos_le_pi_div_two).1 h'; linarith)
      rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]; linarith
  · have hsδ : sin δ < 0 := sin_neg_of_neg_of_neg_pi_lt hneg (by linarith)
    have hc : 0 < c := by
      rw [hcdef, cc, neg_div, ← div_neg]
      exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hsφ hsδ) (neg_neg_of_pos hK)
    rcases lt_or_ge 1 c with h | h
    · rw [hall2 c h, hemp2 c h, measure_empty]; exact hfull
    · rw [meas_above (by linarith) h, meas_below (by linarith) h]
      have : arccos c < π / 2 := arccos_lt_pi_div_two.2 hc
      rw [ENNReal.ofReal_lt_ofReal_iff (by linarith [pi_pos])]; linarith

/-- `geminus-introduction-to-the-phenomena-14-4-8` (Geminus, Phaen. 14.4-8): "Such being the motion of
the fixed stars, not all those rising together set together, but of those rising together the more
southern always set first, because they are carried through smaller segments above the earth.
Likewise not all those setting together rise together, for the more northern of them rise first,
because they are carried through smaller segments below the earth. Again, not all those rising
earlier set earlier: some of those rising earlier set together, some later. Likewise of those
setting earlier some do not rise earlier, but some rise together, some later. Aratus mentions this:
'Taurus, rising together with the Charioteer, always goes down first'." (The example of Taurus and
Auriga is a report about particular stars and is not stated.) The last two sentences are read
like 14.4-5: of two stars, the one rising earlier sets with the other or after it; the one setting
earlier rises next with the other or after it (the risings that follow the settings). -/
def c47 : Prop :=
  ∀ φ : ℝ, 0 < φ → φ < π / 2 →
    (∀ α₁ δ₁ α₂ δ₂ : ℝ, -(π / 2) < δ₁ → δ₁ < δ₂ → δ₂ < π / 2 →
      (∀ t₀, risesP φ (star α₁ δ₁) t₀ → risesP φ (star α₂ δ₂) t₀ →
        ∀ t, t₀ < t → setsP φ (star α₂ δ₂) t →
          ∃ t₁, t₀ < t₁ ∧ t₁ < t ∧ setsP φ (star α₁ δ₁) t₁) ∧
      (∀ t₀, setsP φ (star α₁ δ₁) t₀ → setsP φ (star α₂ δ₂) t₀ →
        ∀ t, t₀ < t → risesP φ (star α₁ δ₁) t →
          ∃ t₂, t₀ < t₂ ∧ t₂ < t ∧ risesP φ (star α₂ δ₂) t₂)) ∧
    (∃ αA δA αB δB tA tB s : ℝ, -(π / 2) < δA ∧ δA < π / 2 ∧ -(π / 2) < δB ∧ δB < π / 2 ∧
      tA < tB ∧ tB < s ∧ s - tA < 2 * π ∧ risesP φ (star αA δA) tA ∧
      risesP φ (star αB δB) tB ∧ setsP φ (star αA δA) s ∧ setsP φ (star αB δB) s) ∧
    (∃ αA δA αB δB tA tB sA sB : ℝ, -(π / 2) < δA ∧ δA < π / 2 ∧ -(π / 2) < δB ∧ δB < π / 2 ∧
      tA < tB ∧ tB < sB ∧ sB < sA ∧ sA - tA < 2 * π ∧ risesP φ (star αA δA) tA ∧
      risesP φ (star αB δB) tB ∧ setsP φ (star αA δA) sA ∧ setsP φ (star αB δB) sB) ∧
    (∃ αA δA αB δB sA sB r : ℝ, -(π / 2) < δA ∧ δA < π / 2 ∧ -(π / 2) < δB ∧ δB < π / 2 ∧
      sA < sB ∧ sB < r ∧ r - sA < 2 * π ∧ setsP φ (star αA δA) sA ∧
      setsP φ (star αB δB) sB ∧ risesP φ (star αA δA) r ∧ risesP φ (star αB δB) r) ∧
    (∃ αA δA αB δB sA sB rA rB : ℝ, -(π / 2) < δA ∧ δA < π / 2 ∧ -(π / 2) < δB ∧ δB < π / 2 ∧
      sA < sB ∧ sB < rB ∧ rB < rA ∧ rA - sA < 2 * π ∧ setsP φ (star αA δA) sA ∧
      setsP φ (star αB δB) sB ∧ risesP φ (star αA δA) rA ∧ risesP φ (star αB δB) rB)

theorem c47_true : c47 := by
  intro φ hφ hφ1
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith)
  refine ⟨?_, ?_⟩
  · intro α₁ δ₁ α₂ δ₂ h1 h12 h2
    have hc1 : 0 < cos δ₁ := cos_pos_of_mem_Ioo ⟨h1, by linarith⟩
    have hc2 : 0 < cos δ₂ := cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
    have hlt := cc_lt hφ hφ1 h1 h12 h2
    refine ⟨?_, ?_⟩
    · intro t₀ r1 r2 t ht s2
      rw [risesStar hcφ hc1] at r1
      rw [risesStar hcφ hc2] at r2
      rw [setsStar hcφ hc2] at s2
      obtain ⟨b1, b1'⟩ := c_bound r1.1 r1.2.ne
      obtain ⟨b2, b2'⟩ := c_bound r2.1 r2.2.ne
      obtain ⟨m1, hm1⟩ := branch_neg r1.1 r1.2
      obtain ⟨m2, hm2⟩ := branch_neg r2.1 r2.2
      obtain ⟨k2, hk2⟩ := branch_pos s2.1 s2.2
      have ha1 : arccos (cc φ δ₁) < arccos (cc φ δ₂) := arccos_lt_arccos b2.le hlt b1'.le
      have ha10 : 0 < arccos (cc φ δ₁) := arccos_pos.2 b1'
      have ha2π : arccos (cc φ δ₂) < π := by
        rcases (arccos_le_pi (cc φ δ₂)).lt_or_eq with h | h
        · exact h
        · rw [arccos_eq_pi] at h; linarith
      have hd : t - t₀ = 2 * arccos (cc φ δ₂) + ((k2 - m2 : ℤ) : ℝ) * (2 * π) := by
        push_cast; linarith
      have hk := int_nonneg (x := 2 * arccos (cc φ δ₂)) (k := k2 - m2) (by linarith)
        (by rw [← hd]; linarith)
      have hge : 2 * arccos (cc φ δ₂) ≤ t - t₀ := by
        rw [hd]; nlinarith [pi_pos]
      refine ⟨t₀ + 2 * arccos (cc φ δ₁), by linarith, by linarith, ?_⟩
      rw [setsStar hcφ hc1, show t₀ + 2 * arccos (cc φ δ₁) - α₁ =
        arccos (cc φ δ₁) + m1 * (2 * π) by linarith]
      exact ⟨(at_branch b1 b1' m1).1, (at_branch b1 b1' m1).2.1⟩
    · intro t₀ s1 s2 t ht r1
      rw [setsStar hcφ hc1] at s1
      rw [setsStar hcφ hc2] at s2
      rw [risesStar hcφ hc1] at r1
      obtain ⟨b1, b1'⟩ := c_bound s1.1 s1.2.ne'
      obtain ⟨b2, b2'⟩ := c_bound s2.1 s2.2.ne'
      obtain ⟨m1, hm1⟩ := branch_pos s1.1 s1.2
      obtain ⟨m2, hm2⟩ := branch_pos s2.1 s2.2
      obtain ⟨k1, hk1⟩ := branch_neg r1.1 r1.2
      have ha1 : arccos (cc φ δ₁) < arccos (cc φ δ₂) := arccos_lt_arccos b2.le hlt b1'.le
      have ha10 : 0 < arccos (cc φ δ₁) := arccos_pos.2 b1'
      have ha2π : arccos (cc φ δ₂) < π := by
        rcases (arccos_le_pi (cc φ δ₂)).lt_or_eq with h | h
        · exact h
        · rw [arccos_eq_pi] at h; linarith
      have hd : t - t₀ = -2 * arccos (cc φ δ₁) + ((k1 - m1 : ℤ) : ℝ) * (2 * π) := by
        push_cast; linarith
      -- k1 - m1 ≥ 1
      have hk : (1 : ℝ) ≤ ((k1 - m1 : ℤ) : ℝ) := by
        have h0 : (-1 : ℝ) < ((k1 - m1 - 1 : ℤ) : ℝ) := by
          by_contra h'; push Not at h'
          push_cast at h'
          nlinarith [pi_pos, arccos_le_pi (cc φ δ₁)]
        have : (-1 : ℤ) < k1 - m1 - 1 := by exact_mod_cast h0
        exact_mod_cast (show (1 : ℤ) ≤ k1 - m1 by omega)
      have hge : 2 * π - 2 * arccos (cc φ δ₁) ≤ t - t₀ := by
        rw [hd]; nlinarith [pi_pos]
      refine ⟨t₀ + 2 * π - 2 * arccos (cc φ δ₂), by linarith, by linarith, ?_⟩
      rw [risesStar hcφ hc2, show t₀ + 2 * π - 2 * arccos (cc φ δ₂) - α₂ =
        -arccos (cc φ δ₂) + ((m2 + 1 : ℤ) : ℝ) * (2 * π) by push_cast; linarith]
      exact ⟨(at_branch b2 b2' (m2 + 1)).2.2.1, (at_branch b2 b2' (m2 + 1)).2.2.2⟩
  · -- explicit stars: the equator star and a southern star with `cc = 1/2`
    set q := -(cos φ) / (2 * sin φ)
    set δB := arctan q
    have hB1 : -(π / 2) < δB := neg_pi_div_two_lt_arctan q
    have hB2 : δB < π / 2 := arctan_lt_pi_div_two q
    have hcB : 0 < cos δB := cos_arctan_pos q
    have hcc0 : cc φ 0 = 0 := by simp [cc]
    have hccB : cc φ δB = 1 / 2 := by
      rw [cc, show sin δB = tan δB * cos δB by rw [tan_eq_sin_div_cos]; field_simp, tan_arctan]
      simp only [q]; field_simp
    have hc0 : (0 : ℝ) < cos 0 := by simp
    have h0a : -(π / 2) < (0 : ℝ) := by linarith [pi_pos]
    have h0b : (0 : ℝ) < π / 2 := by linarith [pi_pos]
    have R0 : ∀ α t, t - α = -(π / 2) → risesP φ (star α 0) t := by
      intro α t h; rw [risesStar hcφ hc0, h, hcc0, cos_neg, sin_neg, cos_pi_div_two,
        sin_pi_div_two]; norm_num
    have S0 : ∀ α t, t - α = π / 2 → setsP φ (star α 0) t := by
      intro α t h; rw [setsStar hcφ hc0, h, hcc0, cos_pi_div_two, sin_pi_div_two]; norm_num
    have RB : ∀ α t, t - α = -(π / 3) → risesP φ (star α δB) t := by
      intro α t h; rw [risesStar hcφ hcB, h, hccB, cos_neg, sin_neg, cos_pi_div_three,
        sin_pi_div_three]
      refine ⟨by norm_num, ?_⟩
      have : 0 < √3 := by positivity
      linarith
    have SB : ∀ α t, t - α = π / 3 → setsP φ (star α δB) t := by
      intro α t h; rw [setsStar hcφ hcB, h, hccB, cos_pi_div_three, sin_pi_div_three]
      refine ⟨by norm_num, by positivity⟩
    have S0' : ∀ α t, t - α = π / 2 - 2 * π → setsP φ (star α 0) t := by
      intro α t h
      have e : star α 0 = star (α - 2 * π) 0 := by
        simp only [Hb.star, cos_sub_two_pi, sin_sub_two_pi]
      rw [e]; exact S0 _ _ (by linarith)
    have SB' : ∀ α t, t - α = π / 3 - 2 * π → setsP φ (star α δB) t := by
      intro α t h
      have e : star α δB = star (α - 2 * π) δB := by
        simp only [Hb.star, cos_sub_two_pi, sin_sub_two_pi]
      rw [e]; exact SB _ _ (by linarith)
    have hπ := pi_pos
    refine ⟨⟨0, 0, π / 6, δB, -(π / 2), -(π / 6), π / 2, h0a, h0b, hB1, hB2,
      by linarith, by linarith, by linarith, R0 _ _ (by ring), RB _ _ (by ring),
      S0 _ _ (by ring), SB _ _ (by ring)⟩,
      ⟨0, 0, 0, δB, -(π / 2), -(π / 3), π / 2, π / 3, h0a, h0b, hB1, hB2,
      by linarith, by linarith, by linarith, by linarith, R0 _ _ (by ring), RB _ _ (by ring),
      S0 _ _ (by ring), SB _ _ (by ring)⟩,
      ⟨-(π / 6), δB, 0, 0, -(11 * π / 6), -(3 * π / 2), -(π / 2), hB1, hB2, h0a, h0b,
      by linarith, by linarith, by linarith, SB' _ _ (by ring), S0' _ _ (by ring),
      RB _ _ (by ring), R0 _ _ (by ring)⟩,
      ⟨0, δB, 0, 0, -(5 * π / 3), -(3 * π / 2), -(π / 3), -(π / 2), hB1, hB2, h0a, h0b,
      by linarith, by linarith, by linarith, by linarith, SB' _ _ (by ring), S0' _ _ (by ring),
      RB _ _ (by ring), R0 _ _ (by ring)⟩⟩

/-- `geminus-introduction-to-the-phenomena-18-12` (Geminus, Phaen. 18.12): "And further, if three
numbers exceed one another by an equal amount, the extremes added together are double the middle." -/
def c50 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < d → b = a + d → c = b + d → a + c = 2 * b

theorem c50_true : c50 := by
  intro a b c d _ _ hb hc; omega

end OldestOpen.Listed.r3u31
