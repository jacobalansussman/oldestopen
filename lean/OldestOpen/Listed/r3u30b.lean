import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Listed claims, unit r3u30, half b (Manilius, Astronomica III; Geminus, Introduction to the Phenomena 1-2)

Conventions:
* Sphere model (Euclid, Phaenomena; Geminus): the celestial sphere is the unit sphere in equatorial coordinates
  fixed to the stars (x toward the spring equinoctial point, z toward the north pole). The ecliptic point of
  longitude `l` (from the spring equinox, in the order of the signs: Cancer at `π/2`, Libra at `π`, Capricorn at
  `3π/2`) is `(cos l, cos ε sin l, sin ε sin l)`, `ε` the obliquity, `0 < ε < π/2`. After the sphere has turned by
  the angle `t` (time: a whole turn `2π` is 24 equinoctial hours, so 15 degrees per hour), the observer's zenith
  (latitude `φ`, `-π/2 < φ < π/2` unless the pole is meant) is `(cos φ cos t, cos φ sin t, sin φ)`, the east point
  `(-sin t, cos t, 0)`, the north point `(-sin φ cos t, -sin φ sin t, cos φ)`. `Hb.alt` is the sine of the
  altitude, `Hb.east`, `Hb.north` the other two coordinates in the observer's frame, `Hb.hour` the component
  toward the meridian. The horizon passes through the centre (the earth is a point relative to the sky).
* A point rises at `t` when it is on the horizon on the eastern side, sets when on the horizon on the western side,
  culminates when on the upper meridian (east coordinate 0, toward the zenith side of the axis). The time an arc
  takes to rise (set) is the least positive `s` such that its first end rises (sets) at some `t` and its last at
  `t + s` (`Hb.RiseTime`, `Hb.SetTime`). A sign is an arc of `π/6`; sign `k` (Aries `k = 0`) runs from `kπ/6`.
* Length of day (night) with the sun at longitude `l`: the Lebesgue measure of the times `t ∈ (0, 2π]` at which
  the sun is above (below) the horizon (`Hb.day`, `Hb.night`); the sun is held at one ecliptic point during one
  revolution, as the sources do. Twelve hours is `π`.
* Plane figures use `OldestOpen.Euclid.Pt`. A circle divided into twelve equal signs has its division points at
  angles `θ + kπ/6` about the centre (`Hb.zp`). An arc of a circle is measured by the angle at the centre. A
  regular inscribed `n`-gon is `Hb.RegInscribed` (distinct vertices on the circle, equal sides, equal angles).
* Area on the sphere is the 2-dimensional Hausdorff measure `μH[2]` in `EuclideanSpace ℝ (Fin 3)`.
* c11, c23, c43, c49 use the model of the independent statements (private `Hb.ecl`, `Hb.rot`, `Hb.zen`,
  `Hb.dayLen`, `Hb.declSet`, `Hb.sunArc`): unit sphere in `Fin 3 → ℝ`, a revolution in 24 hours (time in hours),
  zenith `(cos φ, 0, sin φ)`, the signs the closed twelfths `[kπ/6, (k+1)π/6]`; for the eccentric (c43) the plane
  `ℂ` with the zodiac centred at `0`.
-/

namespace OldestOpen.Listed.r3u30

open OldestOpen.Euclid
open EuclideanGeometry Real MeasureTheory
open Set (Ioc Ico Icc Ioo)
open scoped Pointwise

namespace Hb

/-- Space of three dimensions. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Component, toward the meridian, of the ecliptic point `l` after the sphere has turned by `t`. -/
noncomputable def hour (ε l t : ℝ) : ℝ := cos t * cos l + sin t * (cos ε * sin l)

/-- Sine of the altitude of the ecliptic point `l` at latitude `φ` after turning `t`. -/
noncomputable def alt (ε φ l t : ℝ) : ℝ := cos φ * hour ε l t + sin φ * (sin ε * sin l)

/-- East coordinate of the ecliptic point `l` after turning `t`. -/
noncomputable def east (ε l t : ℝ) : ℝ := -(sin t * cos l) + cos t * (cos ε * sin l)

/-- North coordinate of the ecliptic point `l` at latitude `φ` after turning `t`. -/
noncomputable def north (ε φ l t : ℝ) : ℝ := -(sin φ * hour ε l t) + cos φ * (sin ε * sin l)

/-- The ecliptic point `l` rises at `t`. -/
def Rises (ε φ l t : ℝ) : Prop := alt ε φ l t = 0 ∧ 0 < east ε l t

/-- The ecliptic point `l` sets at `t`. -/
def Sets (ε φ l t : ℝ) : Prop := alt ε φ l t = 0 ∧ east ε l t < 0

/-- The ecliptic point `l` culminates (upper meridian) at `t`. -/
def Culm (ε l t : ℝ) : Prop := east ε l t = 0 ∧ 0 < hour ε l t

/-- The ecliptic point `l` culminates below the earth (lower meridian) at `t`. -/
def CulmBelow (ε l t : ℝ) : Prop := east ε l t = 0 ∧ hour ε l t < 0

/-- The arc from `a` to `e` takes time `s` to rise. -/
def RiseTime (ε φ a e s : ℝ) : Prop :=
  0 < s ∧ (∃ t, Rises ε φ a t ∧ Rises ε φ e (t + s)) ∧
    ∀ t s', Rises ε φ a t → Rises ε φ e (t + s') → 0 < s' → s ≤ s'

/-- The arc from `a` to `e` takes time `s` to set. -/
def SetTime (ε φ a e s : ℝ) : Prop :=
  0 < s ∧ (∃ t, Sets ε φ a t ∧ Sets ε φ e (t + s)) ∧
    ∀ t s', Sets ε φ a t → Sets ε φ e (t + s') → 0 < s' → s ≤ s'

/-- Length of day with the sun at `l`. -/
noncomputable def day (ε φ l : ℝ) : ENNReal := volume ({t | 0 < alt ε φ l t} ∩ Ioc 0 (2 * π))

/-- Length of night with the sun at `l`. -/
noncomputable def night (ε φ l : ℝ) : ENNReal := volume ({t | alt ε φ l t < 0} ∩ Ioc 0 (2 * π))

/-- The ecliptic points `l` and `l'` lie on the same parallel, make equal days and equal nights, and rise
and set at the same places of the horizon. -/
def Alike (ε φ l l' : ℝ) : Prop :=
  sin ε * sin l = sin ε * sin l' ∧ day ε φ l = day ε φ l' ∧ night ε φ l = night ε φ l' ∧
  (∀ t t', Rises ε φ l t → Rises ε φ l' t' → east ε l t = east ε l' t' ∧ north ε φ l t = north ε φ l' t') ∧
  (∀ t t', Sets ε φ l t → Sets ε φ l' t' → east ε l t = east ε l' t' ∧ north ε φ l t = north ε φ l' t')

/-- A point by coordinates. -/
def pt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

lemma pt0 (x y : ℝ) : pt x y 0 = x := rfl
lemma pt1 (x y : ℝ) : pt x y 1 = y := rfl

/-- The point at angle `x` on the circle with centre `O` and radius `r`. -/
noncomputable def cpt (O : Pt) (r x : ℝ) : Pt := O + pt (r * cos x) (r * sin x)

/-- The `k`-th division point of a circle divided into twelve signs. -/
noncomputable def zp (O : Pt) (r θ : ℝ) (k : ℕ) : Pt := cpt O r (θ + (k : ℝ) * (π / 6))

/-- `P` (indexed cyclically, period `n`) is a regular `n`-gon inscribed in the circle `(O, r)`. -/
def RegInscribed (O : Pt) (r : ℝ) (n : ℕ) (P : ℕ → Pt) : Prop :=
  (∀ k, P (k + n) = P k) ∧ (∀ a b, a < n → b < n → P a = P b → a = b) ∧ (∀ k, dist (P k) O = r) ∧
  (∀ k, dist (P k) (P (k + 1)) = dist (P 0) (P 1)) ∧
  (∀ k, ∠ (P k) (P (k + 1)) (P (k + 2)) = ∠ (P 0) (P 1) (P 2))

lemma hour_add_pi (ε l t : ℝ) : hour ε (l + π) t = -hour ε l t := by
  simp only [hour, cos_add_pi, sin_add_pi]; ring

lemma alt_add_pi (ε φ l t : ℝ) : alt ε φ (l + π) t = -alt ε φ l t := by
  simp only [alt, hour_add_pi, sin_add_pi]; ring

lemma east_add_pi (ε l t : ℝ) : east ε (l + π) t = -east ε l t := by
  simp only [east, cos_add_pi, sin_add_pi]; ring

lemma alt_cont (ε φ l : ℝ) : Continuous fun t => alt ε φ l t := by
  simp only [alt, hour]; fun_prop

lemma alt_cont_l (ε φ t : ℝ) : Continuous fun l => alt ε φ l t := by
  simp only [alt, hour]; fun_prop

lemma alt_per (ε φ l t : ℝ) : alt ε φ l (t + 2 * π) = alt ε φ l t := by
  simp only [alt, hour, cos_add_two_pi, sin_add_two_pi]

lemma day_add_pi (ε φ l : ℝ) : day ε φ (l + π) = night ε φ l := by
  unfold day night; congr 1; ext t; simp [alt_add_pi]

lemma night_add_pi (ε φ l : ℝ) : night ε φ (l + π) = day ε φ l := by
  unfold day night; congr 1; ext t; simp [alt_add_pi]

/-- Antiperiodic functions spend equal measure above `c` and below `-c` in a period. -/
lemma anti_meas (g : ℝ → ℝ) (hg : Continuous g) (ha : ∀ t, g (t + π) = -g t) (c : ℝ) :
    volume ({t | c < g t} ∩ Ioc 0 (2 * π)) = volume ({t | g t < -c} ∩ Ioc 0 (2 * π)) := by
  have hsplit : ∀ S : Set ℝ, MeasurableSet S →
      volume (S ∩ Ioc 0 (2 * π)) = volume (S ∩ Ioc 0 π) + volume (S ∩ Ioc π (2 * π)) := by
    intro S hS
    rw [← Set.Ioc_union_Ioc_eq_Ioc pi_pos.le (by linarith [pi_pos]), Set.inter_union_distrib_left]
    exact measure_union (Set.disjoint_left.2 fun t h1 h2 => by linarith [h1.2.2, h2.2.1])
      (hS.inter measurableSet_Ioc)
  have hP : MeasurableSet {t | c < g t} := (isOpen_lt continuous_const hg).measurableSet
  have hN : MeasurableSet {t | g t < -c} := (isOpen_lt hg continuous_const).measurableSet
  have e1 : {t | c < g t} ∩ Ioc π (2 * π) = (fun t => t + -π) ⁻¹' ({t | g t < -c} ∩ Ioc 0 π) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_preimage]
    have := ha (t + -π); rw [show t + -π + π = t by ring] at this
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  have e2 : {t | g t < -c} ∩ Ioc π (2 * π) = (fun t => t + -π) ⁻¹' ({t | c < g t} ∩ Ioc 0 π) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_preimage]
    have := ha (t + -π); rw [show t + -π + π = t by ring] at this
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  rw [hsplit _ hP, hsplit _ hN, e1, e2, measure_preimage_add_right, measure_preimage_add_right,
    add_comm]

/-- Reflection of time about `π/2` preserves the measure of a periodic open set in a period. -/
lemma refl_meas (g : ℝ → ℝ) (hg : Continuous g) (hp : ∀ t, g (t + 2 * π) = g t) (c : ℝ) :
    volume ({t | c < g (π - t)} ∩ Ioc 0 (2 * π)) = volume ({t | c < g t} ∩ Ioc 0 (2 * π)) := by
  have hP : MeasurableSet {t | c < g t} := (isOpen_lt continuous_const hg).measurableSet
  have e0 : {t | c < g (π - t)} ∩ Ioc 0 (2 * π) =
      -((fun s => s + π) ⁻¹' ({t | c < g t} ∩ Ico (-π) π)) := by
    ext t
    simp only [Set.mem_neg, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc,
      Set.mem_Ico]
    rw [show -t + π = π - t by ring]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have hae : volume ({t | c < g t} ∩ Ico (-π) π) = volume ({t | c < g t} ∩ Ioc (-π) π) := by
    apply le_antisymm
    · calc volume ({t | c < g t} ∩ Ico (-π) π)
          ≤ volume (({t | c < g t} ∩ Ioc (-π) π) ∪ {-π}) := measure_mono (fun t ht => by
            rcases eq_or_lt_of_le ht.2.1 with h | h
            · exact Or.inr (Set.mem_singleton_iff.2 h.symm)
            · exact Or.inl ⟨ht.1, h, ht.2.2.le⟩)
        _ ≤ volume ({t | c < g t} ∩ Ioc (-π) π) + volume ({-π} : Set ℝ) := measure_union_le _ _
        _ = volume ({t | c < g t} ∩ Ioc (-π) π) := by rw [Real.volume_singleton, add_zero]
    · calc volume ({t | c < g t} ∩ Ioc (-π) π)
          ≤ volume (({t | c < g t} ∩ Ico (-π) π) ∪ {π}) := measure_mono (fun t ht => by
            rcases eq_or_lt_of_le ht.2.2 with h | h
            · exact Or.inr (Set.mem_singleton_iff.2 h)
            · exact Or.inl ⟨ht.1, ht.2.1.le, h⟩)
        _ ≤ volume ({t | c < g t} ∩ Ico (-π) π) + volume ({π} : Set ℝ) := measure_union_le _ _
        _ = volume ({t | c < g t} ∩ Ico (-π) π) := by rw [Real.volume_singleton, add_zero]
  rw [e0, Measure.measure_neg, measure_preimage_add_right, hae]
  have split : ∀ a b e : ℝ, a ≤ b → b ≤ e → volume ({t | c < g t} ∩ Ioc a e) =
      volume ({t | c < g t} ∩ Ioc a b) + volume ({t | c < g t} ∩ Ioc b e) := by
    intro a b e h1 h2
    rw [← Set.Ioc_union_Ioc_eq_Ioc h1 h2, Set.inter_union_distrib_left]
    exact measure_union (Set.disjoint_left.2 fun t h1 h2 => by linarith [h1.2.2, h2.2.1])
      (hP.inter measurableSet_Ioc)
  have e3 : {t | c < g t} ∩ Ioc π (2 * π) =
      (fun t => t + -(2 * π)) ⁻¹' ({t | c < g t} ∩ Ioc (-π) 0) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_preimage]
    have := hp (t + -(2 * π)); rw [show t + -(2 * π) + 2 * π = t by ring] at this
    rw [this]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [split (-π) 0 π (by linarith [pi_pos]) pi_pos.le, split 0 π (2 * π) pi_pos.le
    (by linarith [pi_pos]), e3, measure_preimage_add_right, add_comm]

/-- The level sets of `A cos t + B sin t` are null. -/
lemma null_trig (A B C : ℝ) (h : A ≠ 0 ∨ B ≠ 0) :
    volume {t : ℝ | A * cos t + B * sin t = C} = 0 := by
  set w : ℂ := ⟨A, -B⟩ with hw_def
  have hw : w ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp [w] at h1 h2
    rcases h with h | h
    · exact h h1
    · exact h h2
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have key : ∀ t, A * cos t + B * sin t = ‖w‖ * cos (t + Complex.arg w) := by
    intro t
    rw [cos_add, Complex.cos_arg hw, Complex.sin_arg]
    field_simp
    simp [w]
    ring
  rcases Set.eq_empty_or_nonempty {t : ℝ | A * cos t + B * sin t = C} with he | ⟨t0, ht0⟩
  · rw [he, measure_empty]
  · apply measure_mono_null (t := Set.range (fun k : ℤ => 2 * k * π + t0) ∪
      Set.range (fun k : ℤ => 2 * k * π - t0 - 2 * Complex.arg w))
    · intro t ht
      simp only [Set.mem_ofPred_eq] at ht ht0
      have h3 : cos (t0 + Complex.arg w) = cos (t + Complex.arg w) := by
        have := ht0.trans ht.symm
        rw [key, key] at this
        exact mul_left_cancel₀ hn.ne' this
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 h3
      · left; exact ⟨k, by linarith⟩
      · right; exact ⟨k, by linarith⟩
    · exact ((Set.countable_range _).union (Set.countable_range _)).measure_zero _

lemma total {ε φ l : ℝ} (hcφ : 0 < cos φ) (hcε : 0 < cos ε) :
    day ε φ l + night ε φ l = ENNReal.ofReal (2 * π) := by
  have hZ : volume {t | alt ε φ l t = 0} = 0 := by
    have hAB : cos φ * cos l ≠ 0 ∨ cos φ * (cos ε * sin l) ≠ 0 := by
      by_contra h
      push Not at h
      obtain ⟨h1, h2⟩ := h
      have hcl : cos l = 0 := (mul_eq_zero.1 h1).resolve_left hcφ.ne'
      have hsl : sin l = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h hcφ.ne'
        · exact (mul_eq_zero.1 h).resolve_left hcε.ne'
      have := Real.sin_sq_add_cos_sq l
      rw [hcl, hsl] at this
      norm_num at this
    have : {t | alt ε φ l t = 0} = {t | (cos φ * cos l) * cos t + (cos φ * (cos ε * sin l)) * sin t =
        -(sin φ * (sin ε * sin l))} := by
      ext t
      simp only [Set.mem_ofPred_eq, alt, hour]
      constructor <;> intro h <;> linear_combination h
    rw [this]
    exact null_trig _ _ _ hAB
  have hI : volume (Ioc 0 (2 * π)) = ENNReal.ofReal (2 * π) := by
    rw [Real.volume_Ioc, sub_zero]
  have hN : MeasurableSet {t | alt ε φ l t < 0} :=
    (isOpen_lt (alt_cont ε φ l) continuous_const).measurableSet
  have hdisj : Disjoint ({t | 0 < alt ε φ l t} ∩ Ioc 0 (2 * π)) ({t | alt ε φ l t < 0} ∩ Ioc 0 (2 * π)) :=
    Set.disjoint_left.2 fun t h1 h2 => by
      have a := h1.1; have b := h2.1
      simp only [Set.mem_ofPred_eq] at a b
      linarith
  apply le_antisymm
  · rw [day, night, ← measure_union hdisj (hN.inter measurableSet_Ioc), ← hI]
    exact measure_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
  · rw [← hI]
    calc volume (Ioc 0 (2 * π)) ≤ volume ((({t | 0 < alt ε φ l t} ∩ Ioc 0 (2 * π)) ∪
          ({t | alt ε φ l t < 0} ∩ Ioc 0 (2 * π))) ∪ {t | alt ε φ l t = 0}) := by
          apply measure_mono
          intro t ht
          rcases lt_trichotomy (alt ε φ l t) 0 with h | h | h
          · exact Or.inl (Or.inr ⟨h, ht⟩)
          · exact Or.inr h
          · exact Or.inl (Or.inl ⟨h, ht⟩)
      _ ≤ volume (({t | 0 < alt ε φ l t} ∩ Ioc 0 (2 * π)) ∪
          ({t | alt ε φ l t < 0} ∩ Ioc 0 (2 * π))) + volume {t | alt ε φ l t = 0} :=
          measure_union_le _ _
      _ = day ε φ l + night ε φ l := by
          unfold day night; rw [hZ, add_zero, measure_union hdisj (hN.inter measurableSet_Ioc)]

lemma strict_north {ε φ l : ℝ} (hcφ : 0 < cos φ) (hsφ : 0 < sin φ) (hsε : 0 < sin ε)
    (hcε : 0 < cos ε) (hl : 0 < sin l) : night ε φ l < day ε φ l := by
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ → ℝ, u = fun t => cos φ * hour ε l t := ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ C : ℝ, C = sin φ * (sin ε * sin l) := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hC_def]; exact mul_pos hsφ (mul_pos hsε hl)
  have hu : Continuous u := by rw [hu_def]; simp only [hour]; fun_prop
  have ha : ∀ t, u (t + π) = -u t := by
    intro t; rw [hu_def]; simp only [hour, cos_add_pi, sin_add_pi]; ring
  have hday : day ε φ l = volume ({t | -C < u t} ∩ Ioc 0 (2 * π)) := by
    unfold day; congr 1; ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, alt, hu_def, hC_def]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  have hnight : night ε φ l = volume ({t | u t < -C} ∩ Ioc 0 (2 * π)) := by
    unfold night; congr 1; ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, alt, hu_def, hC_def]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  rw [hday, hnight, ← anti_meas u hu ha C]
  have hK : 0 < u (π / 2) := by
    rw [hu_def]; simp only [hour, cos_pi_div_two, sin_pi_div_two]; simp only [zero_mul, one_mul,
      zero_add]; exact mul_pos hcφ (mul_pos hcε hl)
  have h0 : (0 : ℝ) ∈ Icc (u (π / 2 + π)) (u (π / 2)) := by
    rw [ha]; exact ⟨by linarith, by linarith⟩
  obtain ⟨t0, ht0, hut0⟩ := intermediate_value_Icc' (by linarith [pi_pos] : π / 2 ≤ π / 2 + π)
    hu.continuousOn h0
  have hVo : IsOpen ({t | -C < u t} ∩ {t | u t < C} ∩ Ioo 0 (2 * π)) :=
    ((isOpen_lt continuous_const hu).inter (isOpen_lt hu continuous_const)).inter isOpen_Ioo
  have hVpos : 0 < volume ({t | -C < u t} ∩ {t | u t < C} ∩ Ioo 0 (2 * π)) := by
    apply hVo.measure_pos volume
    refine ⟨t0, ⟨?_, ?_⟩, ?_, ?_⟩
    · show -C < u t0; rw [hut0]; linarith
    · show u t0 < C; rw [hut0]; linarith
    · linarith [ht0.1, pi_pos]
    · linarith [ht0.2, pi_pos]
  have hAfin : volume ({t | C < u t} ∩ Ioc 0 (2 * π)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  have hdisj : Disjoint ({t | C < u t} ∩ Ioc 0 (2 * π)) ({t | -C < u t} ∩ {t | u t < C} ∩ Ioo 0 (2 * π)) :=
    Set.disjoint_left.2 fun t h1 h2 => by
      have a : C < u t := h1.1
      have b : u t < C := h2.1.2
      linarith
  calc volume ({t | C < u t} ∩ Ioc 0 (2 * π))
      < volume ({t | C < u t} ∩ Ioc 0 (2 * π)) +
          volume ({t | -C < u t} ∩ {t | u t < C} ∩ Ioo 0 (2 * π)) := ENNReal.lt_add_right hAfin hVpos.ne'
    _ = volume (({t | C < u t} ∩ Ioc 0 (2 * π)) ∪ ({t | -C < u t} ∩ {t | u t < C} ∩ Ioo 0 (2 * π))) :=
        (measure_union hdisj hVo.measurableSet).symm
    _ ≤ volume ({t | -C < u t} ∩ Ioc 0 (2 * π)) := by
        apply measure_mono
        apply Set.union_subset
        · intro t ht
          have a : C < u t := ht.1
          exact ⟨show -C < u t by linarith, ht.2⟩
        · intro t ht
          exact ⟨ht.1.1, Set.Ioo_subset_Ioc_self ht.2⟩

lemma strict_south {ε φ l : ℝ} (hcφ : 0 < cos φ) (hsφ : 0 < sin φ) (hsε : 0 < sin ε)
    (hcε : 0 < cos ε) (hl : sin l < 0) : day ε φ l < night ε φ l := by
  have := strict_north (l := l + π) hcφ hsφ hsε hcε (by rw [sin_add_pi]; linarith)
  rwa [day_add_pi, night_add_pi] at this

lemma half_eq {a b : ENNReal} (h : a = b) (hs : a + b = ENNReal.ofReal (2 * π)) :
    a = ENNReal.ofReal π := by
  subst h
  rw [← two_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at hs
  exact (ENNReal.mul_right_inj two_ne_zero (by norm_num)).1 hs

lemma gt_half {a b : ENNReal} (hlt : b < a) (hs : a + b = ENNReal.ofReal (2 * π)) :
    ENNReal.ofReal π < a := by
  by_contra h
  push Not at h
  have h2 : a + b < ENNReal.ofReal π + ENNReal.ofReal π :=
    ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) h (hlt.trans_le h)
  rw [hs, ← ENNReal.ofReal_add pi_pos.le pi_pos.le, show π + π = 2 * π by ring] at h2
  exact lt_irrefl _ h2

lemma lt_half {a b : ENNReal} (hlt : a < b) (hs : a + b = ENNReal.ofReal (2 * π)) :
    a < ENNReal.ofReal π := by
  by_contra h
  push Not at h
  have h2 : ENNReal.ofReal π + ENNReal.ofReal π < a + b :=
    ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top h (h.trans_lt hlt)
  rw [hs, ← ENNReal.ofReal_add pi_pos.le pi_pos.le, show π + π = 2 * π by ring] at h2
  exact lt_irrefl _ h2

/-- At the equator day equals night, each twelve hours. -/
lemma equator_day (ε l : ℝ) (hcε : 0 < cos ε) : day ε 0 l = ENNReal.ofReal π ∧ night ε 0 l = ENNReal.ofReal π := by
  have h := anti_meas (fun t => alt ε 0 l t) (alt_cont ε 0 l)
    (fun t => by simp only [alt, hour, cos_add_pi, sin_add_pi, sin_zero, cos_zero]; ring) 0
  rw [neg_zero] at h
  have hdn : day ε 0 l = night ε 0 l := h
  have ht := total (φ := 0) (l := l) (by rw [cos_zero]; norm_num) hcε
  have hd := half_eq hdn ht
  exact ⟨hd, hdn ▸ hd⟩

lemma sq_id (ε φ l t : ℝ) : east ε l t ^ 2 + north ε φ l t ^ 2 + alt ε φ l t ^ 2 = 1 := by
  unfold east north alt hour
  linear_combination ((cos t * cos l + sin t * (cos ε * sin l)) ^ 2 + (sin ε * sin l) ^ 2) *
      Real.sin_sq_add_cos_sq φ + (cos l ^ 2 + (cos ε * sin l) ^ 2) * Real.sin_sq_add_cos_sq t +
      sin l ^ 2 * Real.sin_sq_add_cos_sq ε + Real.sin_sq_add_cos_sq l

lemma north_mul (ε φ l t : ℝ) (h : alt ε φ l t = 0) : north ε φ l t * cos φ = sin ε * sin l := by
  unfold north
  unfold alt at h
  linear_combination (-sin φ) * h + (sin ε * sin l) * Real.sin_sq_add_cos_sq φ

lemma alike {ε φ l l' : ℝ} (hcφ : 0 < cos φ) (hc : cos l' = -cos l) (hs : sin l' = sin l) :
    Alike ε φ l l' := by
  have hrefl : ∀ t, alt ε φ l' t = alt ε φ l (π - t) := by
    intro t; simp only [alt, hour, hc, hs, cos_pi_sub, sin_pi_sub]; ring
  have hper : ∀ t, alt ε φ l (t + 2 * π) = alt ε φ l t := alt_per ε φ l
  have place : ∀ t t', alt ε φ l t = 0 → alt ε φ l' t' = 0 →
      north ε φ l t = north ε φ l' t' ∧ east ε l t ^ 2 = east ε l' t' ^ 2 := by
    intro t t' h1 h2
    have n1 := north_mul ε φ l t h1
    have n2 := north_mul ε φ l' t' h2
    rw [hs] at n2
    have hn : north ε φ l t = north ε φ l' t' := mul_right_cancel₀ hcφ.ne' (n1.trans n2.symm)
    refine ⟨hn, ?_⟩
    have s1 := sq_id ε φ l t
    have s2 := sq_id ε φ l' t'
    rw [h1, hn] at s1
    rw [h2] at s2
    linarith
  refine ⟨by rw [hs], ?_, ?_, ?_, ?_⟩
  · unfold day
    simp_rw [hrefl]
    exact (refl_meas (fun t => alt ε φ l t) (alt_cont ε φ l) hper 0).symm
  · unfold night
    have e1 : {t | alt ε φ l' t < 0} = {t | (0:ℝ) < (fun s => -alt ε φ l s) (π - t)} := by
      ext t; simp [hrefl]
    have e2 : {t | alt ε φ l t < 0} = {t | (0:ℝ) < (fun s => -alt ε φ l s) t} := by
      ext t; simp
    rw [e1, e2, refl_meas (fun s => -alt ε φ l s) (alt_cont ε φ l).neg (fun t => by simp [hper]) 0]
  · intro t t' h1 h2
    obtain ⟨hn, he⟩ := place t t' h1.1 h2.1
    exact ⟨(pow_left_inj₀ h1.2.le h2.2.le two_ne_zero).1 he, hn⟩
  · intro t t' h1 h2
    obtain ⟨hn, he⟩ := place t t' h1.1 h2.1
    have : -east ε l t = -east ε l' t' :=
      (pow_left_inj₀ (by linarith [h1.2]) (by linarith [h2.2]) two_ne_zero).1 (by rw [neg_sq, neg_sq, he])
    exact ⟨by linarith, hn⟩

lemma sin_one {l : ℝ} (h0 : 0 ≤ l) (h1 : l < 2 * π) (hs : sin l = 1) : l = π / 2 := by
  have : sin (π / 2) = sin l := by rw [sin_pi_div_two, hs]
  obtain ⟨k, hk⟩ := Real.sin_eq_sin_iff.1 this
  have hl : l = 2 * k * π + π / 2 := by rcases hk with hk | hk <;> linarith
  have a : -1 < (k : ℝ) := by
    by_contra hc; push Not at hc; nlinarith [pi_pos]
  have b : (k : ℝ) < 1 := by
    by_contra hc; push Not at hc; nlinarith [pi_pos]
  have a' : -1 < k := by exact_mod_cast a
  have b' : k < 1 := by exact_mod_cast b
  have : k = 0 := by omega
  subst this
  simpa using hl

lemma dist_cpt (O : Pt) {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    dist (cpt O r x) (cpt O r y) = r * √(2 - 2 * cos (x - y)) := by
  unfold cpt
  rw [dist_add_left, EuclideanSpace.dist_eq, Fin.sum_univ_two, pt0, pt0, pt1, pt1, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs,
    show (r * cos x - r * cos y) ^ 2 + (r * sin x - r * sin y) ^ 2 = r ^ 2 * (2 - 2 * cos (x - y)) by
      rw [cos_sub]; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq x + r ^ 2 * Real.sin_sq_add_cos_sq y,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

lemma dist_cpt_center (O : Pt) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : dist (cpt O r x) O = r := by
  unfold cpt
  rw [dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, pt0, pt1]
  rw [show (r * cos x) ^ 2 + (r * sin x) ^ 2 = r ^ 2 by linear_combination r ^ 2 * Real.sin_sq_add_cos_sq x,
    Real.sqrt_sq hr]

lemma dz (O : Pt) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (a b : ℕ) (x : ℝ) (hx : ((a : ℝ) - b) * (π / 6) = x) :
    dist (zp O r θ a) (zp O r θ b) = r * √(2 - 2 * cos x) := by
  unfold zp
  rw [dist_cpt O hr, ← hx, show θ + (a : ℝ) * (π / 6) - (θ + (b : ℝ) * (π / 6)) = ((a : ℝ) - b) * (π / 6) by
    ring]

lemma angle_of_dists {A B C : Pt} {a c d θ : ℝ} (ha : dist A B = a) (hc : dist C B = c)
    (hd : dist A C = d) (ha0 : 0 < a) (hc0 : 0 < c) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π)
    (h : d ^ 2 = a ^ 2 + c ^ 2 - 2 * a * c * cos θ) : ∠ A B C = θ := by
  have hl := EuclideanGeometry.law_cos A B C
  rw [ha, hc, hd] at hl
  have hcos : cos (∠ A B C) = cos θ := by
    have h2 : 2 * a * c * (cos (∠ A B C) - cos θ) = 0 := by linear_combination hl - h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (by positivity)
    · linarith
  exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨hθ0, hθ1⟩ hcos

lemma cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num

lemma cos_four_pi_div_three : cos (4 * π / 3) = -1 / 2 := by
  rw [show 4 * π / 3 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]; norm_num

lemma cos_three_pi_div_two : cos (3 * π / 2) = 0 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two]; norm_num

lemma sin_three_pi_div_two : sin (3 * π / 2) = -1 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]

lemma reg_exists (O : Pt) {r : ℝ} (hr : 0 < r) (n : ℕ) (hn : 3 ≤ n) :
    ∃ P : ℕ → Pt, RegInscribed O r n P := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn' : (n : ℝ) ≠ 0 := hn0.ne'
  have hcos1 : ∀ x : ℝ, -(2 * π) < x → x < 2 * π → cos x = 1 → x = 0 := fun x h1 h2 h =>
    (Real.cos_eq_one_iff_of_lt_of_lt h1 h2).1 h
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Pt, Q = fun k : ℕ => cpt O r ((k : ℝ) * (2 * π / n)) := ⟨_, rfl⟩
  have hdQ : ∀ a b : ℕ, dist (Q a) (Q b) = r * √(2 - 2 * cos (((a : ℝ) - b) * (2 * π / n))) := by
    intro a b
    rw [hQ]
    dsimp only
    rw [dist_cpt O hr.le, show (a : ℝ) * (2 * π / n) - (b : ℝ) * (2 * π / n) =
      ((a : ℝ) - b) * (2 * π / n) by ring]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have h2 : (n : ℝ) * (2 * π / n) = 2 * π := by field_simp
    rw [hQ]
    dsimp only
    unfold cpt
    rw [show ((k + n : ℕ) : ℝ) * (2 * π / n) = (k : ℝ) * (2 * π / n) + 2 * π by
      push_cast; rw [add_mul, h2], cos_add_two_pi, sin_add_two_pi]
  · intro a b ha hb hab
    have hd := hdQ a b
    rw [hab, dist_self] at hd
    have hsq : √(2 - 2 * cos (((a : ℝ) - b) * (2 * π / n))) = 0 := by
      rcases mul_eq_zero.1 hd.symm with h | h
      · exact absurd h hr.ne'
      · exact h
    rw [Real.sqrt_eq_zero'] at hsq
    have hc1 : cos (((a : ℝ) - b) * (2 * π / n)) = 1 := le_antisymm (cos_le_one _) (by linarith)
    have ha' : (a : ℝ) < n := by exact_mod_cast ha
    have hb' : (b : ℝ) < n := by exact_mod_cast hb
    have q1 : ((a : ℝ) - b) / n < 1 := (div_lt_one hn0).2 (by linarith [Nat.cast_nonneg (α := ℝ) b])
    have q2 : -1 < ((a : ℝ) - b) / n := by
      rw [lt_div_iff₀ hn0]; linarith [Nat.cast_nonneg (α := ℝ) a]
    have hxe : ((a : ℝ) - b) * (2 * π / n) = 2 * π * (((a : ℝ) - b) / n) := by ring
    rw [hxe] at hc1
    have h0 := hcos1 _ (by nlinarith [pi_pos]) (by nlinarith [pi_pos]) hc1
    have h3 : ((a : ℝ) - b) / n = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · linarith [pi_pos]
      · exact h
    rw [div_eq_zero_iff] at h3
    rcases h3 with h | h
    · exact_mod_cast (by linarith : (a : ℝ) = b)
    · exact absurd h hn'
  · intro k
    rw [hQ]
    exact dist_cpt_center O hr.le _
  · intro k
    rw [hdQ, hdQ, show ((k : ℝ) - ((k + 1 : ℕ) : ℝ)) * (2 * π / n) =
      (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * (2 * π / n) by push_cast; ring]
  · intro k
    have hδ : 0 < 2 * π / n := by positivity
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hδ2 : 2 * π / n < 2 * π := by
      rw [div_lt_iff₀ hn0]; nlinarith [pi_pos]
    have hcδ : cos (2 * π / n) < 1 := lt_of_le_of_ne (cos_le_one _) (fun h => by
      have := hcos1 _ (by linarith) hδ2 h; linarith)
    have hS : 0 < r * √(2 - 2 * cos (2 * π / n)) := mul_pos hr (Real.sqrt_pos.2 (by linarith))
    have e : ∀ m a b : ℕ, a = m + 1 → b = m + 2 →
        dist (Q m) (Q a) = r * √(2 - 2 * cos (2 * π / n)) ∧
        dist (Q b) (Q a) = r * √(2 - 2 * cos (2 * π / n)) ∧
        dist (Q m) (Q b) = r * √(2 - 2 * cos (2 * (2 * π / n))) := by
      rintro m a b rfl rfl
      rw [hdQ, hdQ, hdQ, show ((m : ℝ) - ((m + 1 : ℕ) : ℝ)) * (2 * π / n) = -(2 * π / n) by
          push_cast; ring,
        show (((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * (2 * π / n) = 2 * π / n by push_cast; ring,
        show ((m : ℝ) - ((m + 2 : ℕ) : ℝ)) * (2 * π / n) = -(2 * (2 * π / n)) by push_cast; ring,
        cos_neg, cos_neg]
      exact ⟨rfl, rfl, rfl⟩
    have l0 := EuclideanGeometry.law_cos (Q 0) (Q 1) (Q 2)
    obtain ⟨a0, b0, c0⟩ := e 0 1 2 rfl rfl
    rw [a0, b0, c0] at l0
    obtain ⟨ak, bk, ck⟩ := e k (k + 1) (k + 2) rfl rfl
    exact angle_of_dists ak bk ck hS hS (angle_nonneg _ _ _) (angle_le_pi _ _ _)
      (by linear_combination l0)

/-- Day exceeds night whenever the sun's declination lies on the side of the visible pole. -/
private lemma strict_gen {ε φ l : ℝ} (hC0 : 0 < sin φ * (sin ε * sin l)) : night ε φ l < day ε φ l := by
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ → ℝ, u = fun t => cos φ * hour ε l t := ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ C : ℝ, C = sin φ * (sin ε * sin l) := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hC_def]; exact hC0
  have hu : Continuous u := by rw [hu_def]; simp only [hour]; fun_prop
  have ha : ∀ t, u (t + π) = -u t := by
    intro t; rw [hu_def]; simp only [hour, cos_add_pi, sin_add_pi]; ring
  have hday : day ε φ l = volume ({t | -C < u t} ∩ Ioc 0 (2 * π)) := by
    unfold day; congr 1; ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, alt, hu_def, hC_def]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  have hnight : night ε φ l = volume ({t | u t < -C} ∩ Ioc 0 (2 * π)) := by
    unfold night; congr 1; ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, alt, hu_def, hC_def]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  rw [hday, hnight, ← anti_meas u hu ha C]
  have h0 : (0 : ℝ) ∈ Set.uIcc (u (π / 2)) (u (π / 2 + π)) := by
    rw [ha, Set.mem_uIcc]
    rcases le_total 0 (u (π / 2)) with h | h
    · right; exact ⟨by linarith, h⟩
    · left; exact ⟨h, by linarith⟩
  obtain ⟨t0, ht0, hut0⟩ := intermediate_value_uIcc hu.continuousOn h0
  rw [Set.uIcc_of_le (by linarith [pi_pos])] at ht0
  have hVo : IsOpen ({t | -C < u t} ∩ {t | u t < C} ∩ Ioo 0 (2 * π)) :=
    ((isOpen_lt continuous_const hu).inter (isOpen_lt hu continuous_const)).inter isOpen_Ioo
  have hVpos : 0 < volume ({t | -C < u t} ∩ {t | u t < C} ∩ Ioo 0 (2 * π)) := by
    apply hVo.measure_pos volume
    refine ⟨t0, ⟨?_, ?_⟩, ?_, ?_⟩
    · show -C < u t0; rw [hut0]; linarith
    · show u t0 < C; rw [hut0]; linarith
    · linarith [ht0.1, pi_pos]
    · linarith [ht0.2, pi_pos]
  have hAfin : volume ({t | C < u t} ∩ Ioc 0 (2 * π)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  have hdisj : Disjoint ({t | C < u t} ∩ Ioc 0 (2 * π)) ({t | -C < u t} ∩ {t | u t < C} ∩ Ioo 0 (2 * π)) :=
    Set.disjoint_left.2 fun t h1 h2 => by
      have a : C < u t := h1.1
      have b : u t < C := h2.1.2
      linarith
  calc volume ({t | C < u t} ∩ Ioc 0 (2 * π))
      < volume ({t | C < u t} ∩ Ioc 0 (2 * π)) +
          volume ({t | -C < u t} ∩ {t | u t < C} ∩ Ioo 0 (2 * π)) := ENNReal.lt_add_right hAfin hVpos.ne'
    _ = volume (({t | C < u t} ∩ Ioc 0 (2 * π)) ∪ ({t | -C < u t} ∩ {t | u t < C} ∩ Ioo 0 (2 * π))) :=
        (measure_union hdisj hVo.measurableSet).symm
    _ ≤ volume ({t | -C < u t} ∩ Ioc 0 (2 * π)) := by
        apply measure_mono
        apply Set.union_subset
        · intro t ht
          have a : C < u t := ht.1
          exact ⟨show -C < u t by linarith, ht.2⟩
        · intro t ht
          exact ⟨ht.1.1, Set.Ioo_subset_Ioc_self ht.2⟩

private lemma hour_le_one (ε l t : ℝ) : hour ε l t ≤ 1 := by
  unfold hour
  have h1 : cos ε ^ 2 * sin l ^ 2 ≤ sin l ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (cos_sq_le_one ε)
  nlinarith [sq_nonneg (cos t - cos l), sq_nonneg (sin t - cos ε * sin l), sin_sq_add_cos_sq t,
    sin_sq_add_cos_sq l]

/-- Near enough the pole the ecliptic within thirty degrees of the winter solstice never rises. -/
private lemma hidden_low {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 2) :
    ∃ φ, 0 < φ ∧ φ < π / 2 ∧ ∀ l, |l - 3 * π / 2| ≤ π / 6 → ∀ t, alt ε φ l t < 0 := by
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  set x : ℝ := 4 / sin ε with hx
  have hx0 : 0 < x := by positivity
  refine ⟨Real.arctan x, Real.arctan_pos.2 hx0, Real.arctan_lt_pi_div_two x, fun l hl t => ?_⟩
  have hc : 0 < cos (Real.arctan x) := Real.cos_arctan_pos x
  have hs : sin (Real.arctan x) = x * cos (Real.arctan x) := by
    rw [Real.sin_arctan, Real.cos_arctan]; field_simp
  have hsl : sin l ≤ -(1 / 2) := by
    have e : sin l = -cos (l - 3 * π / 2) := by
      rw [show l = (l - 3 * π / 2) + 3 * π / 2 by ring, sin_add]
      simp [cos_three_pi_div_two, sin_three_pi_div_two]
    have hcos : cos (π / 3) ≤ cos |l - 3 * π / 2| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) (by linarith)
    rw [Real.cos_abs, cos_pi_div_three] at hcos
    linarith
  have hh := hour_le_one ε l t
  unfold alt
  rw [hs]
  have k1 : cos (Real.arctan x) * hour ε l t ≤ cos (Real.arctan x) := by nlinarith
  have k2 : x * cos (Real.arctan x) * (sin ε * sin l) ≤ x * cos (Real.arctan x) * (sin ε * (-(1 / 2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsl hsε.le) (by positivity)
  have k3 : x * cos (Real.arctan x) * (sin ε * (-(1 / 2))) = -(2 * cos (Real.arctan x)) := by
    rw [hx]; field_simp; ring
  linarith

/-- Sine of the angle between the ecliptic and the horizon at the ecliptic point `l` after turning `t` (the
altitude component of the unit tangent to the ecliptic). -/
private noncomputable def riseSlope (ε φ l t : ℝ) : ℝ :=
  cos φ * (-(cos t * sin l) + sin t * (cos ε * cos l)) + sin φ * (sin ε * cos l)

/-! The following model (used for c11, c23, c43, c49) is the one of the independent statements: the unit sphere
in `Fin 3 → ℝ`, a revolution in 24 hours, zenith `(cos φ, 0, sin φ)`, the twelve signs closed twelfths. -/

private def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private noncomputable def ecl (ε l : ℝ) : Fin 3 → ℝ := ![cos l, sin l * cos ε, sin l * sin ε]

private noncomputable def rot (t : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![cos (2 * π * t / 24) * p 0 + sin (2 * π * t / 24) * p 1,
    -sin (2 * π * t / 24) * p 0 + cos (2 * π * t / 24) * p 1, p 2]

private noncomputable def zen (φ : ℝ) : Fin 3 → ℝ := ![cos φ, 0, sin φ]

private def above (φ t : ℝ) (p : Fin 3 → ℝ) : Prop := 0 < dot3 (rot t p) (zen φ)

private noncomputable def upTime (φ : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (volume {t ∈ Set.Ico (0 : ℝ) 24 | above φ t p}).toReal

private noncomputable def dayLen (ε φ l : ℝ) : ℝ := upTime φ (ecl ε l)

private noncomputable def signArc (k : Fin 12) : Set ℝ :=
  Set.Icc (((k : ℕ) : ℝ) * π / 6) ((((k : ℕ) : ℝ) + 1) * π / 6)

private noncomputable def declSet (ε : ℝ) (k : Fin 12) : Set ℝ := (fun l => ecl ε l 2) '' signArc k

private def quadrant : Fin 4 → Set ℂ :=
  ![{z | 0 ≤ z.re ∧ 0 ≤ z.im}, {z | z.re ≤ 0 ∧ 0 ≤ z.im}, {z | z.re ≤ 0 ∧ z.im ≤ 0},
    {z | 0 ≤ z.re ∧ z.im ≤ 0}]

private noncomputable def sunArc (c : ℂ) (R : ℝ) (q : Fin 4) : ℝ :=
  (volume {θ ∈ Set.Ico (0 : ℝ) (2 * π) | c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ quadrant q}).toReal

end Hb

open Hb

/-- manilius-astronomica-rising-times-c241. Manilius, Astronomica III.241-242: "although, in whatever sign
the day is led off, the sky has six signs above the earth and six beneath." -/
def c26 : Prop :=
  ∀ ε φ t : ℝ, volume ({l | 0 < alt ε φ l t} ∩ Ioc 0 (2 * π)) =
    volume ({l | alt ε φ l t < 0} ∩ Ioc 0 (2 * π))

theorem c26_true : c26 := by
  intro ε φ t
  have := anti_meas (fun l => alt ε φ l t) (alt_cont_l ε φ t) (fun l => alt_add_pi ε φ l t) 0
  rw [neg_zero] at this
  exact this

/-- manilius-astronomica-rising-times-c243. Manilius, Astronomica III.243-246: "whence it comes that not all
signs can rise in two hours each, since the space is not equal for the conflicting hours, if twice six hours
are kept under every daylight, a number which reason requires but practice does not hold." The premise (the
length of day varies) is asserted with the conclusion. -/
def c27 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → 0 < φ → φ + ε < π / 2 →
    (∃ l₁ l₂, day ε φ l₁ ≠ day ε φ l₂) ∧
    ¬ ∀ k : ℕ, k < 12 → RiseTime ε φ ((k : ℝ) * π / 6) (((k : ℝ) + 1) * π / 6) (π / 6)

theorem c27_true : c27 := by
  intro ε φ hε hφ hφε
  refine ⟨⟨π / 2, π / 2 + π, ?_⟩, fun hall => ?_⟩
  · have hs : 0 < sin φ * (sin ε * sin (π / 2)) := by
      rw [sin_pi_div_two, mul_one]
      exact mul_pos (sin_pos_of_pos_of_lt_pi hφ (by linarith [pi_pos]))
        (sin_pos_of_pos_of_lt_pi hε (by linarith [pi_pos]))
    rw [day_add_pi]; exact (strict_gen hs).ne'
  obtain ⟨-, ⟨θ, h1, h2⟩, -⟩ := hall 0 (by norm_num)
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith [pi_pos])
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε (by linarith [pi_pos])
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, one_mul] at h1 h2
  obtain ⟨ha1, he1⟩ := h1
  simp only [alt, hour, east, cos_zero, sin_zero, mul_one, mul_zero, add_zero] at ha1 he1
  have hc : cos θ = 0 := (mul_eq_zero.1 ha1).resolve_left hcφ.ne'
  have hs : sin θ = -1 := by
    have := Real.sin_sq_add_cos_sq θ
    rw [hc] at this
    have h5 : (sin θ + 1) * (sin θ - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h5 with h | h
    · linarith
    · linarith
  obtain ⟨ha2, -⟩ := h2
  simp only [alt, hour, cos_add, sin_add, hc, hs, cos_pi_div_six, sin_pi_div_six] at ha2
  nlinarith [mul_nonneg (mul_nonneg hcφ.le (Real.sqrt_nonneg 3)) (sub_nonneg.2 (cos_le_one ε)),
    mul_pos hsφ hsε]

/-- manilius-astronomica-rising-times-c252. Manilius, Astronomica III.252-255: "this will be when in Libra
the nights begin to overcome the light, or when they yield in mid-spring; for then only are the times equal,
spread over twice six hours, because Phoebus runs in the middle of heaven." The stated cause is the third clause: at the equinoxes the sun
is on the equator (its height above the equator's plane, `sin ε sin l`, is zero). -/
def c28 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → 0 < φ → φ < π / 2 → ∀ l : ℝ,
    (day ε φ l = night ε φ l ↔ sin l = 0) ∧
    (sin l = 0 → day ε φ l = ENNReal.ofReal π ∧ night ε φ l = ENNReal.ofReal π) ∧
    (sin l = 0 → sin ε * sin l = 0)

theorem c28_true : c28 := by
  intro ε φ hε0 hε1 hφ0 hφ1 l
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hφ1⟩
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_pos])
  have hcε : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hε1⟩
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have heq : sin l = 0 → day ε φ l = night ε φ l := by
    intro hl
    have h := anti_meas (fun t => alt ε φ l t) (alt_cont ε φ l)
      (fun t => by simp only [alt, hour, hl, cos_add_pi, sin_add_pi]; ring) 0
    rw [neg_zero] at h
    exact h
  refine ⟨⟨fun h => ?_, heq⟩, fun hl => ?_, fun hl => by rw [hl, mul_zero]⟩
  · by_contra hs
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · exact absurd h (strict_south hcφ hsφ hsε hcε hneg).ne
    · exact absurd h (strict_north hcφ hsφ hsε hcε hpos).ne'
  · have hd := half_eq (heq hl) (total hcφ hcε)
    exact ⟨hd, (heq hl) ▸ hd⟩

/-- manilius-astronomica-rising-times-c263. Manilius, Astronomica III.263-267: "thence the nights fall and
the days rise in time until they have struggled to the stars of burning Cancer; and there, turns reversed, they
change into the hours of midwinter: the day gives back the winter night, the light the winter darkness, and
alternately the times prevail." -/
def c29 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → 0 < φ → φ + ε < π / 2 →
    StrictMonoOn (day ε φ) (Icc (-(π / 2)) (π / 2)) ∧ StrictAntiOn (night ε φ) (Icc (-(π / 2)) (π / 2)) ∧
    StrictAntiOn (day ε φ) (Icc (π / 2) (3 * π / 2)) ∧ StrictMonoOn (night ε φ) (Icc (π / 2) (3 * π / 2)) ∧
    day ε φ (π / 2) = night ε φ (-(π / 2)) ∧ night ε φ (π / 2) = day ε φ (-(π / 2))

/-- manilius-astronomica-rising-times-c304. Manilius, Astronomica III.304-308, 315-322: "for where the
fleece of Phrixus' sign and the Claws and the just balance of Libra are carried, there all the signs rise in
two hours each, because the middle of the world is girdled in right order and turns equally about a transverse
axis ... nor does it matter in which sign Phoebus runs ... the zones rise in right order over the head and are
carried under the lands and rise again at equal intervals, and the world is hidden and open by a well-divided
circle." The stated cause comes first: at the equator the zenith `(cos t, sin t, 0)` is perpendicular to the axis
`(0, 0, 1)`, so the axis lies level in the horizon. -/
def c32 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    (∀ t : ℝ, cos 0 * cos t * 0 + cos 0 * sin t * 0 + sin 0 * 1 = 0) ∧
    ∀ k : ℕ, k < 12 → RiseTime ε 0 ((k : ℝ) * π / 6) (((k : ℝ) + 1) * π / 6) (π / 6)

private lemma aux_ne : (1 / 2 : ℝ) * (√3 / 2) + -(√3 / 2) * (√2 / 2 * (1 / 2)) ≠ 0 := by
  have h2 : √2 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  nlinarith [mul_pos h3 (sub_pos.2 h2)]

theorem c32_false : ¬ c32 := by
  intro h
  obtain ⟨-, ⟨θ, h1, h2⟩, -⟩ := (h (π / 4) (by positivity) (by linarith [pi_pos])).2 0 (by norm_num)
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, one_mul] at h1 h2
  obtain ⟨ha1, he1⟩ := h1
  simp only [alt, hour, east, cos_zero, sin_zero, mul_one, mul_zero, add_zero, one_mul, zero_mul]
    at ha1 he1
  have hs : sin θ = -1 := by
    have := Real.sin_sq_add_cos_sq θ
    rw [ha1] at this
    have h5 : (sin θ + 1) * (sin θ - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h5 with h | h
    · linarith
    · linarith
  obtain ⟨ha2, -⟩ := h2
  simp only [alt, hour, cos_add, sin_add, ha1, hs, cos_pi_div_six, sin_pi_div_six, cos_zero, sin_zero,
    cos_pi_div_four, one_mul, zero_mul, add_zero, mul_zero] at ha2
  apply aux_ne
  linear_combination ha2

/-- manilius-astronomica-rising-times-c309. Manilius, Astronomica III.309-314: "to them dark nights are
joined with days in perpetual peace; time stands in equal compact ... like night is returned to like for all
time; one autumn for all the signs, one spring, because one line is traversed by an equal Phoebus." -/
def c33 : Prop := ∀ ε l : ℝ, day ε 0 l = night ε 0 l

theorem c33_true : c33 := by
  intro ε l
  have h := anti_meas (fun t => alt ε 0 l t) (alt_cont ε 0 l)
    (fun t => by simp only [alt, hour, cos_add_pi, sin_add_pi, sin_zero, cos_zero]; ring) 0
  rw [neg_zero] at h
  exact h

/-- manilius-astronomica-rising-times-c330. Manilius, Astronomica III.323-340: "but as soon as you depart
from that part of the lands, whatever steps carry you toward the far poles over the convex heights of the earth
... as much as you have bent round the orb, so much will the position of the flying sky incline ... the belt of
the signs which was transverse will be in an oblique circle ... so reason compels the times to move and to bring
varying days under such a region." The sky inclines by as much as the arc travelled: between any two latitudes
the zeniths are as far apart as the latitudes (either hemisphere), and off the equator days vary. -/
def c34 : Prop :=
  (∀ φ₁ φ₂ t : ℝ, |φ₁| ≤ π / 2 → |φ₂| ≤ π / 2 →
    Real.arccos (cos φ₁ * cos t * (cos φ₂ * cos t) + cos φ₁ * sin t * (cos φ₂ * sin t) + sin φ₁ * sin φ₂) =
      |φ₁ - φ₂|) ∧
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → φ ≠ 0 → -(π / 2) < φ → φ < π / 2 → ∃ l₁ l₂, day ε φ l₁ ≠ day ε φ l₂

theorem c34_true : c34 := by
  refine ⟨fun φ₁ φ₂ t h1 h2 => ?_, fun ε φ hε0 hε1 hφ hφ0 hφ1 => ?_⟩
  · have e : cos φ₁ * cos t * (cos φ₂ * cos t) + cos φ₁ * sin t * (cos φ₂ * sin t) + sin φ₁ * sin φ₂ =
        cos |φ₁ - φ₂| := by
      rw [Real.cos_abs, cos_sub]
      linear_combination (cos φ₁ * cos φ₂) * sin_sq_add_cos_sq t
    rw [e]
    exact Real.arccos_cos (abs_nonneg _) (by linarith [abs_sub φ₁ φ₂])
  · have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
    refine ⟨π / 2, π / 2 + π, ?_⟩
    rw [day_add_pi]
    rcases lt_or_gt_of_ne hφ with hneg | hpos
    · have hsφ : sin φ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith)
      have := strict_gen (ε := ε) (φ := φ) (l := π / 2 + π)
        (by rw [sin_add_pi, sin_pi_div_two]; nlinarith)
      rw [night_add_pi, day_add_pi] at this
      exact this.ne
    · have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hpos (by linarith [pi_pos])
      have := strict_gen (ε := ε) (φ := φ) (l := π / 2)
        (by rw [sin_pi_div_two, mul_one]; exact mul_pos hsφ hsε)
      exact this.ne'

/-- manilius-astronomica-rising-times-c341. Manilius, Astronomica III.341-343: "a great delay is given in
proportion to the space: those which rise nearest to us are seen in long circles of the sky; those which shine
farthest are swiftly sunk into the shadows." At our latitudes (where every sign rises and sets), of two points
of the zodiac the one nearer us (farther north) stays longer above the horizon. -/
def c35 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → 0 < φ → φ + ε < π / 2 → ∀ l₁ l₂ : ℝ,
    sin ε * sin l₁ < sin ε * sin l₂ → day ε φ l₁ < day ε φ l₂

/-- manilius-astronomica-rising-times-c344. Manilius, Astronomica III.344-355: "and the nearer one comes to
the cold Bears, the more the winter signs escape the eyes, and scarcely risen they set. If one goes farther,
they will be hidden one by one with all their members and will draw thirty nights in connected time and take
away as many days ... and more signs, time stolen part by part, will be sought hidden by the middle swelling of
the earth ... months torn away, until the year is crippled." Clauses: a winter (southern) point of the zodiac stays up no
longer as one goes north; once hidden it stays hidden farther north; some whole sign is hidden at some latitude;
and more signs (two) are hidden at some latitude. -/
def c36 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    (∀ l : ℝ, sin l < 0 → ∀ φ₁ φ₂ : ℝ, 0 ≤ φ₁ → φ₁ ≤ φ₂ → φ₂ < π / 2 → day ε φ₂ l ≤ day ε φ₁ l) ∧
    (∀ φ₁ φ₂ l : ℝ, 0 ≤ φ₁ → φ₁ ≤ φ₂ → φ₂ < π / 2 → (∀ t, alt ε φ₁ l t < 0) → ∀ t, alt ε φ₂ l t < 0) ∧
    (∃ φ, 0 < φ ∧ φ < π / 2 ∧ ∃ k : ℕ, k < 12 ∧
      ∀ l ∈ Icc ((k : ℝ) * π / 6) (((k : ℝ) + 1) * π / 6), ∀ t, alt ε φ l t < 0) ∧
    (∃ φ, 0 < φ ∧ φ < π / 2 ∧ ∃ k₁ k₂ : ℕ, k₁ < 12 ∧ k₂ < 12 ∧ k₁ ≠ k₂ ∧
      (∀ l ∈ Icc ((k₁ : ℝ) * π / 6) (((k₁ : ℝ) + 1) * π / 6), ∀ t, alt ε φ l t < 0) ∧
      ∀ l ∈ Icc ((k₂ : ℝ) * π / 6) (((k₂ : ℝ) + 1) * π / 6), ∀ t, alt ε φ l t < 0)

theorem c36_true : c36 := by
  intro ε hε0 hε1
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have mono : ∀ φ₁ φ₂ : ℝ, 0 ≤ φ₁ → φ₁ ≤ φ₂ → φ₂ < π / 2 →
      cos φ₂ ≤ cos φ₁ ∧ sin φ₁ ≤ sin φ₂ ∧ 0 ≤ sin φ₁ ∧ 0 < cos φ₂ := fun φ₁ φ₂ h0 h12 h2 =>
    ⟨Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) h12,
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h2.le h12,
      sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos]),
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩⟩
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := hidden_low hε0 hε1
  have sign8 : ∀ l ∈ Icc (((8 : ℕ) : ℝ) * π / 6) ((((8 : ℕ) : ℝ) + 1) * π / 6), ∀ t, alt ε φ l t < 0 :=
    fun l hl => hφ l (by
      push_cast at hl
      rw [abs_le]; constructor <;> linarith [hl.1, hl.2, pi_pos])
  have sign9 : ∀ l ∈ Icc (((9 : ℕ) : ℝ) * π / 6) ((((9 : ℕ) : ℝ) + 1) * π / 6), ∀ t, alt ε φ l t < 0 :=
    fun l hl => hφ l (by
      push_cast at hl
      rw [abs_le]; constructor <;> linarith [hl.1, hl.2, pi_pos])
  refine ⟨fun l hl φ₁ φ₂ h0 h12 h2 => ?_, fun φ₁ φ₂ l h0 h12 h2 hid t => ?_,
    ⟨φ, hφ0, hφ1, 9, by norm_num, sign9⟩, ⟨φ, hφ0, hφ1, 8, 9, by norm_num, by norm_num, by norm_num,
      sign8, sign9⟩⟩
  · obtain ⟨hc, hs, hs0, hc2⟩ := mono φ₁ φ₂ h0 h12 h2
    have hd : sin ε * sin l < 0 := mul_neg_of_pos_of_neg hsε hl
    unfold day
    apply measure_mono
    intro t ht
    refine ⟨?_, ht.2⟩
    have a : 0 < alt ε φ₂ l t := ht.1
    show 0 < alt ε φ₁ l t
    unfold alt at a ⊢
    have hh : 0 < hour ε l t := by
      have : sin φ₂ * (sin ε * sin l) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hs0.trans hs) hd.le
      by_contra hn; push Not at hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hc2.le hn]
    nlinarith [mul_le_mul_of_nonneg_right hc hh.le, mul_le_mul_of_nonpos_right hs hd.le]
  · obtain ⟨hc, hs, hs0, hc2⟩ := mono φ₁ φ₂ h0 h12 h2
    -- the point lies south of the equator and the observer north of it
    have key : 0 < sin φ₁ ∧ sin ε * sin l < 0 := by
      have h0' : ∃ t0, 0 ≤ hour ε l t0 := by
        rcases le_total 0 (cos l) with h | h
        · exact ⟨0, by simp only [hour, cos_zero, sin_zero]; linarith⟩
        · exact ⟨π, by simp only [hour, cos_pi, sin_pi]; linarith⟩
      obtain ⟨t0, ht0⟩ := h0'
      have a := hid t0
      unfold alt at a
      have : sin φ₁ * (sin ε * sin l) < 0 := by nlinarith [mul_nonneg (hc2.le.trans hc) ht0]
      constructor
      · rcases hs0.lt_or_eq with h | h
        · exact h
        · rw [← h, zero_mul] at this; exact absurd this (lt_irrefl 0)
      · by_contra hn; push Not at hn
        nlinarith [mul_nonneg hs0 hn]
    obtain ⟨hs1, hd⟩ := key
    have a := hid t
    unfold alt at a ⊢
    rcases le_or_gt (hour ε l t) 0 with hh | hh
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hc2.le hh, mul_neg_of_pos_of_neg (hs1.trans_le hs) hd]
    · nlinarith [mul_le_mul_of_nonneg_right hc hh.le, mul_le_mul_of_nonpos_right hs hd.le]

/-- manilius-astronomica-rising-times-c356. Manilius, Astronomica III.356-384: "if nature let one stand under
the summit of the sky ... thence only six signs will lie open to you in an oblique circuit, never fleeing from
sight ... here there will be one day for six months ... because Phoebus will never set in so long a time while he
traverses twice three signs ... but when he descends ... through as many months one night will join the darkness
... this place divides the year into one day and one night." -/
def c37 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    (∀ l ∈ Ioo 0 π, ∀ t, 0 < alt ε (π / 2) l t) ∧ (∀ l ∈ Ioo π (2 * π), ∀ t, alt ε (π / 2) l t < 0)

theorem c37_true : c37 := by
  intro ε hε0 hε1
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  refine ⟨fun l hl t => ?_, fun l hl t => ?_⟩ <;>
    simp only [alt, cos_pi_div_two, sin_pi_div_two, zero_mul, one_mul, zero_add]
  · exact mul_pos hsε (sin_pos_of_pos_of_lt_pi hl.1 hl.2)
  · have h := sin_pos_of_pos_of_lt_pi (x := l - π) (by linarith [hl.1]) (by linarith [hl.2])
    rw [sin_sub_pi] at h
    exact mul_neg_of_pos_of_neg hsε (by linarith)

/-- manilius-astronomica-rising-times-c374. Manilius, Astronomica III.374-377: "for whoever looks from the
axis sees half of the whole round orb of the world; the lower part lies hidden, for the straight line of sight
does not go round it, and it is cut off at the middle belly." -/
def c38 : Prop :=
  ∀ n : E3, n ≠ 0 →
    μH[2] {x : E3 | ‖x‖ = 1 ∧ 0 < inner ℝ x n} = μH[2] {x : E3 | ‖x‖ = 1 ∧ inner ℝ x n < 0}

theorem c38_true : c38 := by
  intro n _
  have hiso : Isometry (fun x : E3 => -x) := Isometry.of_dist_eq fun x y => dist_neg_neg x y
  have h : {x : E3 | ‖x‖ = 1 ∧ inner ℝ x n < 0} =
      (fun x : E3 => -x) '' {x : E3 | ‖x‖ = 1 ∧ 0 < inner ℝ x n} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨-x, ⟨by rw [norm_neg]; exact h1, by rw [inner_neg_left]; linarith⟩, neg_neg x⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨by rw [norm_neg]; exact h1, by rw [inner_neg_left]; linarith⟩
  rw [h, hiso.hausdorffMeasure_image (Or.inl (by norm_num))]

/-- manilius-astronomica-rising-times-c415. Manilius, Astronomica III.415-416: "and with as great delays as
they are raised to their risings on either side, with so great they will be sunk to the shadows in the opposite
lot." -/
def c39 : Prop :=
  ∀ (ε φ : ℝ) (k : ℕ) (s : ℝ), SetTime ε φ ((k : ℝ) * π / 6) (((k : ℝ) + 1) * π / 6) s ↔
    RiseTime ε φ (((k : ℝ) + 6) * π / 6) (((k : ℝ) + 7) * π / 6) s

theorem c39_true : c39 := by
  intro ε φ k s
  have e1 : ((k : ℝ) + 6) * π / 6 = (k : ℝ) * π / 6 + π := by ring
  have e2 : ((k : ℝ) + 7) * π / 6 = ((k : ℝ) + 1) * π / 6 + π := by ring
  have hS : ∀ l θ, Sets ε φ l θ ↔ Rises ε φ (l + π) θ := by
    intro l θ
    simp [Rises, Sets, alt_add_pi, east_add_pi]
  rw [e1, e2]
  simp only [SetTime, RiseTime, hS]

/-- manilius-astronomica-rising-times-c483. Manilius, Astronomica III.483-491: "that rising way will also be
able to lead to the sign which, sent out from the waters, is returned to the world. For you will see what hour
of daylight it is, if it is sought by day, and you will multiply this number tenfold, adding moreover five for
each, because in any hour thrice five parts of the world's stars rise. When this number is established,
remember to join also those parts which the sun has passed in its sign." -/
def c40 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → -(π / 2) < φ → φ < π / 2 → ∀ ls t₀ h : ℝ, 0 ≤ h →
    Rises ε φ ls t₀ → (∀ s ∈ Ioc t₀ (t₀ + h * π / 12), 0 < alt ε φ ls s) →
    Rises ε φ (ls + h * π / 12) (t₀ + h * π / 12)

theorem c40_false : ¬ c40 := by
  intro h
  have hr : Rises (π / 4) 0 0 (-(π / 2)) := by
    simp only [Rises, alt, hour, east, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two, cos_zero,
      sin_zero]
    norm_num
  have hab : ∀ s ∈ Ioc (-(π / 2)) (-(π / 2) + 2 * π / 12), 0 < alt (π / 4) 0 0 s := by
    intro s hs
    simp only [alt, hour, cos_zero, sin_zero, mul_one, mul_zero, add_zero, one_mul, zero_mul]
    exact cos_pos_of_mem_Ioo ⟨hs.1, by linarith [hs.2, pi_pos]⟩
  have := (h (π / 4) 0 (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos]) (by positivity)
    0 (-(π / 2)) 2 (by norm_num) hr hab).1
  rw [show (0 : ℝ) + 2 * π / 12 = π / 6 by ring, show -(π / 2) + 2 * π / 12 = -(π / 3) by ring] at this
  simp only [alt, hour, cos_neg, sin_neg, cos_zero, sin_zero, cos_pi_div_three, sin_pi_div_three,
    cos_pi_div_six, sin_pi_div_six, cos_pi_div_four, one_mul, zero_mul, add_zero] at this
  apply aux_ne
  linear_combination this

/-- geminus-introduction-to-the-phenomena-1-10a. Geminus, Introduction 1.10: "the summer solstice is when
the sun, coming nearest to our habitation, describes the northernmost circle and makes the longest day of all in
the year and the shortest night; but the longest day is equal to the longest night, and the shortest day is
equal to the shortest night." -/
def c41 : Prop :=
  ∀ ε φ : ℝ, (⨆ l, day ε φ l) = (⨆ l, night ε φ l) ∧ (⨅ l, day ε φ l) = (⨅ l, night ε φ l)

theorem c41_true : c41 := by
  intro ε φ
  have h1 : ∀ l, night ε φ l = day ε φ (l + π) := fun l => (day_add_pi ε φ l).symm
  have h2 : ∀ l, day ε φ l = night ε φ (l + π) := fun l => (night_add_pi ε φ l).symm
  constructor
  · apply le_antisymm
    · exact iSup_le fun l => by rw [h2 l]; exact le_iSup (fun l => night ε φ l) (l + π)
    · exact iSup_le fun l => by rw [h1 l]; exact le_iSup (fun l => day ε φ l) (l + π)
  · apply le_antisymm
    · exact le_iInf fun l => by rw [h1 l]; exact iInf_le _ _
    · exact le_iInf fun l => by rw [h2 l]; exact iInf_le _ _

/-- geminus-introduction-to-the-phenomena-1-31-33. Geminus, Introduction 1.31-33: "if the sun moved on the
constellated zodiac, the times between the solstices and equinoxes would be equal, for moving at equal speed it
would traverse equal arcs in equal times. Likewise if the sun, carried below the zodiac, moved about the same
centre as the zodiac, the times would be equal; for all circles described about the same centre are divided
similarly by the diameters. So since the zodiac is cut into four equal parts by the diameters joining the
solstitial and equinoctial points, the sun's circle too must be divided into four equal parts by the same
diameters, and moving uniformly the sun would make the times of the quarters equal." The solstitial and equinoctial
diameters (directions `u`, `v`, the cardinal points being a quadrant apart) are perpendicular; the zodiac (radius
`R`) and the concentric sun's circle (radius `r`, speed `ω`) are both cut into four right-angle quadrants, so the
four seasons take equal times; concentric circles are divided alike by the diameters. -/
def c42 : Prop :=
  ∀ (O u v : Pt) (R r ω : ℝ), 0 < R → 0 < r → 0 < ω → u ≠ 0 → v ≠ 0 → inner ℝ u v = 0 →
    (∀ d₁ d₂ : Pt, ∠ (O + r • d₁) O (O + r • d₂) = ∠ (O + R • d₁) O (O + R • d₂)) ∧
    (∠ (O + R • u) O (O + R • v) = π / 2 ∧ ∠ (O + R • v) O (O + R • (-u)) = π / 2 ∧
      ∠ (O + R • (-u)) O (O + R • (-v)) = π / 2 ∧ ∠ (O + R • (-v)) O (O + R • u) = π / 2) ∧
    (∠ (O + r • u) O (O + r • v) = π / 2 ∧ ∠ (O + r • v) O (O + r • (-u)) = π / 2 ∧
      ∠ (O + r • (-u)) O (O + r • (-v)) = π / 2 ∧ ∠ (O + r • (-v)) O (O + r • u) = π / 2) ∧
    (r * ∠ (O + r • u) O (O + r • v) / ω = r * ∠ (O + r • v) O (O + r • (-u)) / ω ∧
      r * ∠ (O + r • v) O (O + r • (-u)) / ω = r * ∠ (O + r • (-u)) O (O + r • (-v)) / ω ∧
      r * ∠ (O + r • (-u)) O (O + r • (-v)) / ω = r * ∠ (O + r • (-v)) O (O + r • u) / ω)

theorem c42_true : c42 := by
  intro O u v R r ω hR hr hω hu hv huv
  have key : ∀ s : ℝ, s ≠ 0 → ∀ d₁ d₂ : Pt,
      ∠ (O + s • d₁) O (O + s • d₂) = InnerProductGeometry.angle d₁ d₂ := by
    intro s hs d₁ d₂
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, add_sub_cancel_left,
      InnerProductGeometry.angle_smul_smul hs]
  have q : ∀ x y : Pt, inner ℝ x y = 0 → InnerProductGeometry.angle x y = π / 2 :=
    fun x y h => (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two x y).1 h
  have a1 := q u v huv
  have a2 := q v (-u) (by rw [inner_neg_right, real_inner_comm, huv, neg_zero])
  have a3 := q (-u) (-v) (by rw [inner_neg_left, inner_neg_right, neg_neg, huv])
  have a4 := q (-v) u (by rw [inner_neg_left, real_inner_comm, huv, neg_zero])
  refine ⟨fun d₁ d₂ => by rw [key r hr.ne', key R hR.ne'], ?_, ?_, ?_⟩
  · rw [key R hR.ne', key R hR.ne', key R hR.ne', key R hR.ne']; exact ⟨a1, a2, a3, a4⟩
  · rw [key r hr.ne', key r hr.ne', key r hr.ne', key r hr.ne']; exact ⟨a1, a2, a3, a4⟩
  · rw [key r hr.ne', key r hr.ne', key r hr.ne', key r hr.ne', a1, a2, a3, a4]
    exact ⟨rfl, rfl, rfl⟩

/-- geminus-introduction-to-the-phenomena-1-34-39. Geminus, Introduction 1.34-39: "but in fact the sun is
carried lower and moves on an eccentric circle; for the centre of the sun's circle and of the zodiac is not the
same ... because of such a position the solar course is divided into four unequal parts ... the sun, moving
uniformly on its own circle, traverses the unequal arcs in unequal times ... the greatest arc lies under the quadrant from the first degree of
Aries to the thirtieth of Gemini, the least under that from the first of Libra to the thirtieth of Sagittarius."
Plane `ℂ`, zodiac centre `0`, the sun's circle centre `c` and radius `R`; `sunArc c R q` is the angle (about `c`)
of the sun's circle lying in zodiac quadrant `q` (0: Aries-Gemini, 1: Cancer-Virgo, 2: Libra-Sagittarius,
3: Capricorn-Pisces); the time is proportional to it. The displacement of the eccentre toward the Aries-Gemini
quadrant (Geminus' figure) is the hypothesis of the second clause. -/
def c43 : Prop :=
  (∀ (c : ℂ) (R : ℝ), c ≠ 0 → ‖c‖ < R → ¬ ∀ q, sunArc c R q = π / 2) ∧
  ∀ (c : ℂ) (R : ℝ), 0 < c.re → 0 < c.im → ‖c‖ < R →
    (∀ q, q ≠ 0 → sunArc c R q < sunArc c R 0) ∧ ∀ q, q ≠ 2 → sunArc c R 2 < sunArc c R q

/-- geminus-introduction-to-the-phenomena-2-2-4. Geminus, Introduction 2.2-4: "diametrically opposite are the
signs lying on the same diameter ... it happens to them that when one of them rises the diametrically opposite
one sets, and conversely. The account holds for the twelfths, not the constellated signs. For when Aries rises
Libra sets, when Taurus rises Scorpius sets; and the same for the other opposite signs." -/
def c44 : Prop :=
  ∀ ε φ l t : ℝ, (Rises ε φ l t ↔ Sets ε φ (l + π) t) ∧ (Sets ε φ l t ↔ Rises ε φ (l + π) t)

theorem c44_true : c44 := by
  intro ε φ l t
  simp [Rises, Sets, alt_add_pi, east_add_pi]

/-- geminus-introduction-to-the-phenomena-2-7. Geminus, Introduction 2.7: "in triangle are Aries Leo
Sagittarius, Taurus Virgo Capricorn, Gemini Libra Aquarius, Cancer Scorpius Pisces, in all four equilateral
triangles; the side of the triangle subtends four signs and 120 degrees." -/
def c45 : Prop :=
  ∀ (O : Pt) (r θ : ℝ), 0 < r →
    (∀ k < 12, ∃! j, j < 4 ∧ (k = j ∨ k = j + 4 ∨ k = j + 8)) ∧
    ∀ j < 4,
      dist (zp O r θ j) (zp O r θ (j + 4)) = dist (zp O r θ (j + 4)) (zp O r θ (j + 8)) ∧
      dist (zp O r θ (j + 4)) (zp O r θ (j + 8)) = dist (zp O r θ (j + 8)) (zp O r θ j) ∧
      ∠ (zp O r θ j) O (zp O r θ (j + 4)) = 2 * π / 3 ∧
      ∠ (zp O r θ (j + 4)) O (zp O r θ (j + 8)) = 2 * π / 3 ∧
      ∠ (zp O r θ (j + 8)) O (zp O r θ j) = 2 * π / 3

theorem c45_true : c45 := by
  intro O r θ hr
  refine ⟨fun k hk => ⟨k % 4, ⟨by omega, by omega⟩, fun j hj => by rcases hj with ⟨h1, h2 | h2 | h2⟩ <;> omega⟩, fun j _ => ?_⟩
  have d1 := dz O hr.le θ j (j + 4) (-(2 * π / 3)) (by push_cast; ring)
  have d2 := dz O hr.le θ (j + 4) (j + 8) (-(2 * π / 3)) (by push_cast; ring)
  have d3 := dz O hr.le θ (j + 8) j (4 * π / 3) (by push_cast; ring)
  rw [cos_neg, cos_two_pi_div_three] at d1 d2
  rw [cos_four_pi_div_three] at d3
  have hc : ∀ k, dist (zp O r θ k) O = r := fun k => dist_cpt_center O hr.le _
  have hpi : 0 < π := pi_pos
  have h3 : (r * √(2 - 2 * (-1 / 2))) ^ 2 = r ^ 2 + r ^ 2 - 2 * r * r * cos (2 * π / 3) := by
    rw [cos_two_pi_div_three, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  refine ⟨by rw [d1, d2], by rw [d2, d3], ?_, ?_, ?_⟩
  · exact angle_of_dists (hc _) (hc _) d1 hr hr (by positivity) (by linarith) h3
  · exact angle_of_dists (hc _) (hc _) d2 hr hr (by positivity) (by linarith) h3
  · exact angle_of_dists (hc _) (hc _) d3 hr hr (by positivity) (by linarith) h3

/-- geminus-introduction-to-the-phenomena-2-15. Geminus, Introduction 2.15: "just as triangles and squares
are inscribed in the circle, so also the hexagon, the octagon and the dodecagon." Inscribing is a construction: in the circle with centre
`O` through `A`, the vertices of the regular `n`-gon are constructible from `O` and `A`. -/
def c46 : Prop :=
  ∀ n ∈ ({3, 4, 6, 8, 12} : Finset ℕ), ∀ O A : Pt, O ≠ A →
    ∃ P : ℕ → Pt, (∀ i < n, Constructible {O, A} (P i) ∧ dist (P i) O = dist A O ∧
      ∠ (P i) O (P ((i + 1) % n)) = 2 * π / n) ∧ Set.InjOn P (Set.Iio n)

/-- geminus-introduction-to-the-phenomena-2-16. Geminus, Introduction 2.16: "in square are Aries Cancer Libra
Capricorn, Taurus Leo Scorpius Aquarius, Gemini Virgo Sagittarius Pisces, in all three squares; the side of the
square subtends three signs and 90 degrees." -/
def c47 : Prop :=
  ∀ (O : Pt) (r θ : ℝ), 0 < r →
    (∀ k < 12, ∃! j, j < 3 ∧ (k = j ∨ k = j + 3 ∨ k = j + 6 ∨ k = j + 9)) ∧
    ∀ j < 3,
      dist (zp O r θ j) (zp O r θ (j + 3)) = dist (zp O r θ (j + 3)) (zp O r θ (j + 6)) ∧
      dist (zp O r θ (j + 3)) (zp O r θ (j + 6)) = dist (zp O r θ (j + 6)) (zp O r θ (j + 9)) ∧
      dist (zp O r θ (j + 6)) (zp O r θ (j + 9)) = dist (zp O r θ (j + 9)) (zp O r θ j) ∧
      ∠ (zp O r θ (j + 9)) (zp O r θ j) (zp O r θ (j + 3)) = π / 2 ∧
      ∠ (zp O r θ j) (zp O r θ (j + 3)) (zp O r θ (j + 6)) = π / 2 ∧
      ∠ (zp O r θ (j + 3)) (zp O r θ (j + 6)) (zp O r θ (j + 9)) = π / 2 ∧
      ∠ (zp O r θ (j + 6)) (zp O r θ (j + 9)) (zp O r θ j) = π / 2 ∧
      ∠ (zp O r θ j) O (zp O r θ (j + 3)) = π / 2 ∧
      ∠ (zp O r θ (j + 3)) O (zp O r θ (j + 6)) = π / 2 ∧
      ∠ (zp O r θ (j + 6)) O (zp O r θ (j + 9)) = π / 2 ∧
      ∠ (zp O r θ (j + 9)) O (zp O r θ j) = π / 2

theorem c47_true : c47 := by
  intro O r θ hr
  refine ⟨fun k hk => ⟨k % 3, ⟨by omega, by omega⟩,
    fun j hj => by rcases hj with ⟨h1, h2 | h2 | h2 | h2⟩ <;> omega⟩, fun j _ => ?_⟩
  have hpi : 0 < π := pi_pos
  have hc : ∀ k, dist (zp O r θ k) O = r := fun k => dist_cpt_center O hr.le _
  have hz : cos (π / 2) = 0 := cos_pi_div_two
  -- sides
  have s1 := dz O hr.le θ j (j + 3) (-(π / 2)) (by push_cast; ring)
  have s2 := dz O hr.le θ (j + 3) (j + 6) (-(π / 2)) (by push_cast; ring)
  have s3 := dz O hr.le θ (j + 6) (j + 9) (-(π / 2)) (by push_cast; ring)
  have s4 := dz O hr.le θ (j + 9) j (3 * π / 2) (by push_cast; ring)
  have s1' := dz O hr.le θ (j + 3) j (π / 2) (by push_cast; ring)
  have s2' := dz O hr.le θ (j + 6) (j + 3) (π / 2) (by push_cast; ring)
  have s3' := dz O hr.le θ (j + 9) (j + 6) (π / 2) (by push_cast; ring)
  have s4' := dz O hr.le θ j (j + 9) (-(3 * π / 2)) (by push_cast; ring)
  have g1 := dz O hr.le θ (j + 9) (j + 3) π (by push_cast; ring)
  have g2 := dz O hr.le θ j (j + 6) (-π) (by push_cast; ring)
  have g3 := dz O hr.le θ (j + 3) (j + 9) (-π) (by push_cast; ring)
  have g4 := dz O hr.le θ (j + 6) j π (by push_cast; ring)
  simp only [cos_neg, hz, cos_three_pi_div_two, cos_pi] at s1 s2 s3 s4 s1' s2' s3' s4' g1 g2 g3 g4
  have hs : 0 < r * √(2 - 2 * 0) := by positivity
  have hq : (r * √(2 - 2 * -1)) ^ 2 = (r * √(2 - 2 * 0)) ^ 2 + (r * √(2 - 2 * 0)) ^ 2 -
      2 * (r * √(2 - 2 * 0)) * (r * √(2 - 2 * 0)) * cos (π / 2) := by
    rw [hz, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; ring
  have hq' : (r * √(2 - 2 * 0)) ^ 2 = r ^ 2 + r ^ 2 - 2 * r * r * cos (π / 2) := by
    rw [hz, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  refine ⟨by rw [s1, s2], by rw [s2, s3], by rw [s3, s4], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact angle_of_dists s4 s1' g1 hs hs (by positivity) (by linarith) hq
  · exact angle_of_dists s1 s2' g2 hs hs (by positivity) (by linarith) hq
  · exact angle_of_dists s2 s3' g3 hs hs (by positivity) (by linarith) hq
  · exact angle_of_dists s3 s4' g4 hs hs (by positivity) (by linarith) hq
  · exact angle_of_dists (hc _) (hc _) s1 hr hr (by positivity) (by linarith) hq'
  · exact angle_of_dists (hc _) (hc _) s2 hr hr (by positivity) (by linarith) hq'
  · exact angle_of_dists (hc _) (hc _) s3 hr hr (by positivity) (by linarith) hq'
  · exact angle_of_dists (hc _) (hc _) s4 hr hr (by positivity) (by linarith) hq'

/-- geminus-introduction-to-the-phenomena-2-19-23. Geminus, Introduction 2.19-23: "for when one sign of a
square sets they supposed the next culminates above the earth, the next rises, and the last culminates under
the earth ... Such a precept agrees roughly with the phenomena for the one square containing the solstices and
equinoxes, but disagrees with exact reasoning. For when the first degree of Capricorn sets, the first degree of
Aries will culminate, the first degree of Cancer rise, and the first degree of Libra culminate under the earth;
for then the zodiac is divided into four equal parts by the colures, so that the interval of the zodiac from
culmination to rising and to setting is equal. In the other positions of this square and of the others the
zodiac is not divided into four equal parts; hence the interval from culmination to rising and setting, taken on
the zodiac, is not always equal. On a parallel circle the interval from culmination to rising and to setting is
always equal; hence for the sun, carried each day on parallel circles, the course from rising to culmination is
equal to that from culmination to setting." -/
def c48 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → 0 < φ → φ + ε < π / 2 →
    (∀ t, Sets ε φ (3 * π / 2) t → Culm ε 0 t ∧ Rises ε φ (π / 2) t ∧ CulmBelow ε π t) ∧
    (∃ t lm lr ls : ℝ, Culm ε lm t ∧ Rises ε φ lr t ∧ Sets ε φ ls t ∧
      ((lr - lm : ℝ) : Real.Angle) ≠ ((lm - ls : ℝ) : Real.Angle)) ∧
    (∀ l t s : ℝ, Culm ε l t → (Rises ε φ l (t - s) ↔ Sets ε φ l (t + s)))

theorem c48_false : ¬ c48 := by
  intro h
  set t := -Real.arcsin (1 / 3) with ht
  have hst : sin t = -(1 / 3) := by
    rw [ht, sin_neg, Real.sin_arcsin (by norm_num) (by norm_num)]
  have hct : 0 < cos t := by
    rw [ht, cos_neg, Real.cos_arcsin]; exact Real.sqrt_pos.2 (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hset : Sets (π / 6) (π / 6) (3 * π / 2) t := by
    simp only [Sets, alt, hour, east, cos_three_pi_div_two, sin_three_pi_div_two, cos_pi_div_six,
      sin_pi_div_six, hst]
    constructor
    · linear_combination (1 / 12 : ℝ) * h3
    · nlinarith [mul_pos hct (Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num))]
  have := ((h (π / 6) (π / 6) (by positivity) (by positivity) (by linarith [pi_pos])).1 t hset).1.1
  simp only [east, cos_zero, sin_zero, mul_one, mul_zero, add_zero, hst] at this
  norm_num at this

/-- strabo-geography-mathematical-passages-2-5-43. Strabo 2.5.43: "The amphiscii ... This however only occurs in
places situated between the tropics ... In regions where the sun remains above the horizon during an entire
revolution of the earth, the shadow must evidently have turned in a complete circle round the gnomon." Model of the
independent statements (`Hb.ecl`, `Hb.rot`, `Hb.zen`): the noon shadow falls on both sides only between the tropics;
where the sun stays up a whole revolution, the shadow (the horizontal part of the sun's direction, reversed) points
in every horizontal direction at some time (for an obliquity below half a right angle). -/
def c11 : Prop :=
  (∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| ≤ π / 2 →
    (∃ l, sin φ < ecl ε l 2) → (∃ l, ecl ε l 2 < sin φ) → |φ| < ε) ∧
  ∀ ε φ l : ℝ, 0 < ε → ε < π / 4 → |φ| ≤ π / 2 → (∀ t, above φ t (ecl ε l)) →
    ∀ u : Fin 3 → ℝ, dot3 u (zen φ) = 0 → u ≠ 0 →
      ∃ t c : ℝ, 0 < c ∧
        -(rot t (ecl ε l) - dot3 (rot t (ecl ε l)) (zen φ) • zen φ) = c • u

/-- manilius-astronomica-rising-times-c218. Manilius, Astronomica III.218-224: "nor does the order of the common
reckoning escape me, which gives two hours to each rising sign and distributes the stars in equal spaces ..." The
common rule: at every latitude where all signs rise and set, each sign takes two hours (`π/6`) to rise. -/
def c21 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| < π / 2 - ε → ∀ k : ℕ, k < 12 →
    RiseTime ε φ ((k : ℝ) * π / 6) (((k : ℝ) + 1) * π / 6) (π / 6)

theorem c21_false : ¬ c21 := by
  intro h
  have hpi := pi_pos
  exact (c27_true (π / 6) (π / 6) (by positivity) (by positivity) (by linarith)).2
    (fun k hk => h (π / 6) (π / 6) (by positivity) (by linarith)
      (by rw [abs_of_pos (by positivity)]; linarith) k hk)

/-- manilius-astronomica-rising-times-c225. Manilius, Astronomica III.226-228: "and some stars rise with bent
limbs, while for others the order is more upright as they rise, as each star is nearer to us or farther." At our
latitudes the angle the zodiac makes with the horizon at a rising point is not the same for all points
(`Hb.riseSlope` is the sine of that angle). -/
def c22 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → 0 < φ → φ + ε < π / 2 →
    ∃ l₁ t₁ l₂ t₂ : ℝ, Rises ε φ l₁ t₁ ∧ Rises ε φ l₂ t₂ ∧ |riseSlope ε φ l₁ t₁| ≠ |riseSlope ε φ l₂ t₂|

theorem c22_true : c22 := by
  intro ε φ hε hφ hφε
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε (by linarith [pi_pos])
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith [pi_pos])
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hcε : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  refine ⟨0, -(π / 2), π, π / 2, ?_, ?_, ?_⟩
  · simp only [Rises, alt, hour, east, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero]
    norm_num
  · simp only [Rises, alt, hour, east, cos_pi, sin_pi, cos_pi_div_two, sin_pi_div_two]
    norm_num
  · simp only [riseSlope, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, cos_pi, sin_pi]
    intro h
    rcases abs_eq_abs.1 h with h | h
    · nlinarith [mul_pos hsφ hsε]
    · nlinarith [mul_pos hcφ hcε]

/-- manilius-astronomica-rising-times-c229. Manilius, Astronomica III.229-232: "Cancer scarcely ends the daylight,
winter scarcely brings it back; as short as that circle lies, so long is this; Libra and Aries render night and day
equal." Model of the independent statements (`Hb.dayLen`, hours): at northern latitudes the day is longest with the
sun at the summer solstice, shortest at the winter solstice, exceeding and falling short of twelve hours by the same
amount, and twelve hours at the equinoxes. -/
def c23 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → 0 < φ → φ < π / 2 →
    (∀ l, dayLen ε φ l ≤ dayLen ε φ (π / 2)) ∧ (∀ l, dayLen ε φ (3 * π / 2) ≤ dayLen ε φ l) ∧
    dayLen ε φ (π / 2) - 12 = 12 - dayLen ε φ (3 * π / 2) ∧
    dayLen ε φ 0 = 12 ∧ dayLen ε φ π = 12

/-- manilius-astronomica-rising-times-c233. Manilius, Astronomica III.233-234: "nor do the times of night vary less
than those of light, but the same order stands only in the opposite months." The night with the sun at `l` is the
day with the sun at the opposite point `l + π` (six months away). -/
def c24 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → -(π / 2) < φ → φ < π / 2 → ∀ l, night ε φ l = day ε φ (l + π)

theorem c24_true : c24 := fun ε φ _ _ _ _ l => (day_add_pi ε φ l).symm

/-- manilius-astronomica-rising-times-c238. Manilius, Astronomica III.238-240: "add that the measure of the hour is
uncertain and no hour follows equal to another, but as the sum of the days turns, so the parts rise and recede
again." The (seasonal) hour is a twelfth of the day; at northern latitudes it is not constant. -/
def c25 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → 0 < φ → φ < π / 2 → ∃ l₁ l₂, day ε φ l₁ / 12 ≠ day ε φ l₂ / 12

theorem c25_true : c25 := by
  intro ε φ hε0 hε1 hφ0 hφ1
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_pos])
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  refine ⟨π / 2, π / 2 + π, ?_⟩
  rw [day_add_pi]
  have h := strict_gen (ε := ε) (φ := φ) (l := π / 2) (by rw [sin_pi_div_two, mul_one]; exact mul_pos hsφ hsε)
  intro he
  have := congrArg (fun x => x * 12) he
  rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num),
    ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at this
  exact h.ne' this

/-- geminus-introduction-to-the-phenomena-2-28-32. Geminus, Introduction 2.28-32: the ancients held that Cancer has
no syzygy with another sign, rising and setting northernmost, and Capricorn likewise southernmost; the other
syzygies: Gemini with Leo, Taurus with Virgo, Aries with Libra, Pisces with Scorpius, Aquarius with Sagittarius.
Model of the independent statements: two signs are in syzygy when they lie between the same parallels
(`Hb.declSet`, the heights above the equator's plane swept by the sign). -/
def c49 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    declSet ε 2 = declSet ε 4 ∧ declSet ε 1 = declSet ε 5 ∧ declSet ε 0 = declSet ε 6 ∧
    declSet ε 11 = declSet ε 7 ∧ declSet ε 10 = declSet ε 8 ∧
    (∀ j, j ≠ 3 → declSet ε j ≠ declSet ε 3) ∧ (∀ j, j ≠ 9 → declSet ε j ≠ declSet ε 9) ∧
    (∀ j, ∀ x ∈ declSet ε j, ∃ y ∈ declSet ε 3, x ≤ y) ∧
    (∀ j, ∀ x ∈ declSet ε j, ∃ y ∈ declSet ε 9, y ≤ x)

theorem c49_false : ¬ c49 := by
  intro h
  have hpi := pi_pos
  have hs4 : 0 < sin (π / 4) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have h24 := (h (π / 4) (by positivity) (by linarith)).1
  have hmem : sin (π / 4) ∈ declSet (π / 4) 2 := by
    refine ⟨π / 2, ?_, ?_⟩
    · simp only [signArc, Set.mem_Icc]
      norm_num
      constructor <;> linarith
    · simp [ecl]
  rw [h24] at hmem
  obtain ⟨l, hl, hle⟩ := hmem
  simp only [signArc, Set.mem_Icc] at hl
  norm_num at hl
  simp only [ecl] at hle
  norm_num at hle
  obtain ⟨hl1, hl2⟩ := hl
  have h1 : sin l = 1 := hle
  have hlt : cos (l - π / 2) < cos 0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  rw [Real.cos_sub_pi_div_two, cos_zero] at hlt
  linarith

/-- geminus-introduction-to-the-phenomena-2-33-39. Geminus, Introduction 2.33-39: "the solstices do not take
place in the whole of Cancer, but there is one point, seen by reason, at which the sun makes the solstice; for
the solstices take place in an instant. The whole twelfth of Cancer lies like Gemini, and each is equally distant
from the summer solstitial point; for which reason the lengths of the days are equal in Gemini and in Cancer ...
hence they are contained by the same parallel circles, and so Gemini and Cancer rise from the same place and set
in the same place. The same account holds for Capricorn ... the lengths of days and nights are the same in
Sagittarius and in Capricorn ... Sagittarius and Capricorn rise from the same place and set in the same place." -/
def c50 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → -(π / 2) < φ → φ < π / 2 →
    (∀ l ∈ Ico 0 (2 * π), (∀ l', sin ε * sin l' ≤ sin ε * sin l) ↔ l = π / 2) ∧
    (∀ l ∈ Ico 0 (2 * π), (∀ l', sin ε * sin l ≤ sin ε * sin l') ↔ l = 3 * π / 2) ∧
    (∀ l ∈ Icc (π / 3) (π / 2), |l - π / 2| = |(π - l) - π / 2| ∧ Alike ε φ l (π - l)) ∧
    (∀ l ∈ Icc (4 * π / 3) (3 * π / 2), |l - 3 * π / 2| = |(3 * π - l) - 3 * π / 2| ∧
      Alike ε φ l (3 * π - l))

theorem c50_true : c50 := by
  intro ε φ hε0 hε1 hφ0 hφ1
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨hφ0, hφ1⟩
  refine ⟨fun l hl => ⟨fun h => ?_, ?_⟩, fun l hl => ⟨fun h => ?_, ?_⟩, fun l _ => ⟨?_, ?_⟩,
    fun l _ => ⟨?_, ?_⟩⟩
  · have h1 := h (π / 2)
    rw [sin_pi_div_two, mul_one] at h1
    have : 1 ≤ sin l := le_of_mul_le_mul_left (by linarith) hsε
    exact sin_one hl.1 hl.2 (le_antisymm (sin_le_one l) this)
  · rintro rfl l'
    rw [sin_pi_div_two, mul_one]
    exact mul_le_of_le_one_right hsε.le (sin_le_one l')
  · have h1 := h (-(π / 2))
    rw [sin_neg, sin_pi_div_two] at h1
    have h2 : sin l ≤ -1 := le_of_mul_le_mul_left (by linarith) hsε
    have hs : sin l = -1 := le_antisymm h2 (neg_one_le_sin l)
    have hlpi : π ≤ l := by
      by_contra hc
      push Not at hc
      have := sin_nonneg_of_nonneg_of_le_pi hl.1 hc.le
      linarith
    have := sin_one (l := l - π) (by linarith) (by linarith [hl.2, pi_pos])
      (by rw [sin_sub_pi, hs]; norm_num)
    linarith
  · rintro rfl l'
    rw [sin_three_pi_div_two]
    exact mul_le_mul_of_nonneg_left (neg_one_le_sin l') hsε.le
  · rw [show π - l - π / 2 = -(l - π / 2) by ring, abs_neg]
  · exact alike hcφ (cos_pi_sub l) (sin_pi_sub l)
  · rw [show 3 * π - l - 3 * π / 2 = -(l - 3 * π / 2) by ring, abs_neg]
  · apply alike hcφ
    · rw [show 3 * π - l = (π - l) + 2 * π by ring, cos_add_two_pi, cos_pi_sub]
    · rw [show 3 * π - l = (π - l) + 2 * π by ring, sin_add_two_pi, sin_pi_sub]

/-- manilius-astronomica-rising-times-c301. Manilius, Astronomica III.301-303: "but neither is the measure of
days and shadows the same through all lands, nor are the times changed by a like sum: the manner varies under
one rule." -/
def c31 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    (∃ l φ₁ φ₂ : ℝ, -(π / 2) < φ₁ ∧ φ₁ < π / 2 ∧ -(π / 2) < φ₂ ∧ φ₂ < π / 2 ∧
      day ε φ₁ l ≠ day ε φ₂ l ∧ night ε φ₁ l ≠ night ε φ₂ l) ∧
    (∃ φ₁ φ₂ : ℝ, -(π / 2) < φ₁ ∧ φ₁ < π / 2 ∧ -(π / 2) < φ₂ ∧ φ₂ < π / 2 ∧
      (⨆ l, day ε φ₁ l) - (⨅ l, day ε φ₁ l) ≠ (⨆ l, day ε φ₂ l) - (⨅ l, day ε φ₂ l))

theorem c31_true : c31 := by
  intro ε hε0 hε1
  have hpi := pi_pos
  have hcε : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hc4 : 0 < cos (π / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs4 : 0 < sin (π / 4) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hsl : 0 < sin (π / 2) := by rw [sin_pi_div_two]; norm_num
  have hN := strict_north hc4 hs4 hsε hcε hsl
  have hT := total (l := π / 2) hc4 hcε
  refine ⟨⟨π / 2, 0, π / 4, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩,
    ⟨0, π / 4, by linarith, by linarith, by linarith, by linarith, ?_⟩⟩
  · rw [(equator_day ε _ hcε).1]; exact (gt_half hN hT).ne
  · rw [(equator_day ε _ hcε).2]
    have : night ε (π / 4) (π / 2) < ENNReal.ofReal π := lt_half hN (by rw [add_comm]; exact hT)
    exact this.ne'
  · have hf : ∀ l, day ε 0 l = ENNReal.ofReal π := fun l => (equator_day ε l hcε).1
    simp only [hf, iSup_const, iInf_const, tsub_self]
    have hlt : (⨅ l, day ε (π / 4) l) < ⨆ l, day ε (π / 4) l := by
      calc (⨅ l, day ε (π / 4) l) ≤ day ε (π / 4) (π / 2 + π) := iInf_le _ _
        _ = night ε (π / 4) (π / 2) := day_add_pi _ _ _
        _ < day ε (π / 4) (π / 2) := hN
        _ ≤ ⨆ l, day ε (π / 4) l := le_iSup (fun l => day ε (π / 4) l) _
    exact (tsub_pos_of_lt hlt).ne

end OldestOpen.Listed.r3u30
