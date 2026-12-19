import Mathlib

/-!
# r3u31, half a: Geminus, *Introduction to the Phenomena* (chs. 2, 4-7)

Conventions (the rules leave the model of the sphere open; these are ours):

* The celestial sphere is the unit sphere `S` in `ℝ × ℝ × ℝ`; the celestial north pole is
  `NP = (0,0,1)`, the south pole `SP = (0,0,-1)`, the equator is `z = 0`.
* A parallel circle of declination `δ` is `parallel δ = {p ∈ S | z = sin δ}`; its size is its
  radius `radius δ = cos δ`.
* `ε` is the obliquity, `0 < ε < π/2`; the tropics are the parallels of declination `±ε`.
* The ecliptic point of longitude `l` (Aries 1 at `l = 0`, the summer solstice at `π/2`) is
  `ecl ε l = (cos l, cos ε sin l, sin ε sin l)`; its declination is
  `decl ε l = arcsin (sin ε sin l)`. The twelfth-part number `k` (Aries = 0, Taurus = 1, ...,
  Pisces = 11) is the longitude arc `zsign k = [kπ/6, (k+1)π/6]`; `tw k = kπ/6`.
* An observer at latitude `φ` (the elevation of the north pole) has zenith
  `zenith φ = (cos φ, 0, sin φ)`; with longitude `ψ` also, `zenithL φ ψ =
  (cos φ cos ψ, cos φ sin ψ, sin φ)`. A point `p` is above the horizon when
  `alt Z p = ⟪Z, p⟫ > 0`, on it when `= 0`. The arctic circle of latitude `φ` is the parallel of
  declination `π/2 - φ` (the greatest always-visible circle, touching the horizon), the
  antarctic circle the parallel of declination `-(π/2 - φ)`.
* The sky turns uniformly about the poles: `rot t` is the rotation by `t` about the polar axis.
* Day and night arcs: the point of the parallel `δ` at hour angle `h` has altitude-sine
  `sin φ sin δ + cos φ cos δ cos h`. `day φ δ` (`night φ δ`) is the measure of the set of hour
  angles `h ∈ ℝ/2πℤ` where this is `> 0` (`< 0`): the arc of the parallel above (below) the
  horizon. Since the sky turns uniformly, the length of a day spent on that parallel is
  proportional to it.
* Rising: the rising-place of a star of declination `δ` at latitude `φ` is its amplitude
  `riseAmp φ δ = arcsin (sin δ / cos φ)` (angle along the horizon north of the east point). The
  sky's turning angle at which ecliptic point `l` rises is `riseAngle = RA l - arccos (-tan φ
  tan δ)`, `RA` being the right ascension (a continuous lift of `tan RA = cos ε tan l`), and the
  rising time of the arc from `l₁` to `l₂` is the difference of these angles.
* Distances between parallels are arcs of the meridian, i.e. differences of declinations.
-/

namespace OldestOpen.Listed.r3u31

open MeasureTheory Real

noncomputable section

namespace Ha

instance fact2pi : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The circle of hour angles. -/
abbrev Circ := AddCircle (2 * π)

def cosA (x : Circ) : ℝ := Real.Angle.cos x

/-- measure of the hour angles where `a + b cos h > 0` -/
def A (a b : ℝ) : ENNReal := volume {x : Circ | 0 < a + b * cosA x}
/-- measure of the hour angles where `a + b cos h < 0` -/
def B (a b : ℝ) : ENNReal := volume {x : Circ | a + b * cosA x < 0}

/-- arc of the parallel of declination `δ` above the horizon of latitude `φ` -/
def day (φ δ : ℝ) : ENNReal := A (sin φ * sin δ) (cos φ * cos δ)
/-- arc of the parallel of declination `δ` below the horizon of latitude `φ` -/
def night (φ δ : ℝ) : ENNReal := B (sin φ * sin δ) (cos φ * cos δ)

abbrev P3 := ℝ × ℝ × ℝ

def S : Set P3 := {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}
def parallel (δ : ℝ) : Set P3 := {p | p ∈ S ∧ p.2.2 = sin δ}
def radius (δ : ℝ) : ℝ := cos δ
def NP : P3 := (0, 0, 1)
def SP : P3 := (0, 0, -1)
def alt (Z p : P3) : ℝ := Z.1 * p.1 + Z.2.1 * p.2.1 + Z.2.2 * p.2.2
def zenith (φ : ℝ) : P3 := (cos φ, 0, sin φ)
def horizon (φ : ℝ) : Set P3 := {p | p ∈ S ∧ alt (zenith φ) p = 0}
def zenithL (φ ψ : ℝ) : P3 := (cos φ * cos ψ, cos φ * sin ψ, sin φ)
def horizonL (φ ψ : ℝ) : Set P3 := {p | p ∈ S ∧ alt (zenithL φ ψ) p = 0}
/-- the great circle through the poles and the zenith `zenithL φ ψ` -/
def meridian (φ ψ : ℝ) : Set P3 := {p | p ∈ S ∧ cos φ * (cos ψ * p.2.1 - sin ψ * p.1) = 0}
def rot (t : ℝ) (p : P3) : P3 := (cos t * p.1 - sin t * p.2.1, sin t * p.1 + cos t * p.2.1, p.2.2)
def ecl (ε l : ℝ) : P3 := (cos l, cos ε * sin l, sin ε * sin l)
def decl (ε l : ℝ) : ℝ := arcsin (sin ε * sin l)
def tw (k : ℕ) : ℝ := k * π / 6
def zsign (k : ℕ) : Set ℝ := Set.Icc (tw k) (tw (k + 1))
/-- the solstitial colure: the great circle through the poles and the solstitial points -/
def colureSol : Set P3 := {p | p ∈ S ∧ p.1 = 0}
/-- the equinoctial colure: the great circle through the poles and the equinoctial points -/
def colureEq : Set P3 := {p | p ∈ S ∧ p.2.1 = 0}
def pairs : List (ℕ × ℕ) := [(2, 3), (1, 4), (0, 5), (11, 6), (10, 7), (9, 8)]
def RA (ε l : ℝ) : ℝ :=
  l - arctan ((1 - cos ε) * sin l * cos l / (cos l ^ 2 + cos ε * sin l ^ 2))
def riseAngle (ε φ l : ℝ) : ℝ := RA ε l - arccos (-(tan φ * tan (decl ε l)))
def riseTime (ε φ l₁ l₂ : ℝ) : ℝ := riseAngle ε φ l₂ - riseAngle ε φ l₁
def riseAmp (φ δ : ℝ) : ℝ := arcsin (sin δ / cos φ)

/-! ### lemmas -/

lemma cosA_coe (r : ℝ) : cosA (r : Circ) = cos r := Real.Angle.cos_coe r

lemma cosA_cont : Continuous cosA := Real.Angle.continuous_cos

lemma cosA_bd (x : Circ) : -1 ≤ cosA x ∧ cosA x ≤ 1 := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [show cosA (QuotientAddGroup.mk r) = Real.cos r from Real.Angle.cos_coe r]
    exact ⟨neg_one_le_cos r, cos_le_one r⟩

lemma lt_of_open {S T U : Set Circ} (hST : S ⊆ T) (hU : IsOpen U) (hne : U.Nonempty)
    (hUT : U ⊆ T) (hd : Disjoint S U) : volume S < volume T := by
  have h1 : volume S ≠ ⊤ := measure_ne_top _ _
  have h2 : volume U ≠ 0 := (hU.measure_pos volume hne).ne'
  calc volume S < volume S + volume U := ENNReal.lt_add_right h1 h2
    _ = volume (S ∪ U) := (measure_union hd hU.measurableSet).symm
    _ ≤ volume T := measure_mono (Set.union_subset hST hUT)

lemma B_eq (a b : ℝ) : B a b = A (-a) b := by
  unfold A B
  have := measure_preimage_add_right (volume : Measure Circ) ((π : ℝ) : Circ)
    {x : Circ | 0 < -a + b * cosA x}
  rw [← this]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  rw [show cosA (x + ((π : ℝ) : Circ)) = -cosA x from Real.Angle.cos_add_pi x]
  constructor <;> intro h <;> linarith

lemma L2 {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : A (-a) b < A a b := by
  unfold A
  apply lt_of_open (U := {x | -a < b * cosA x} ∩ {x | b * cosA x < a})
  · intro x hx; simp only [Set.mem_setOf_eq] at *; linarith
  · exact (isOpen_lt continuous_const (continuous_const.mul cosA_cont)).inter
      (isOpen_lt (continuous_const.mul cosA_cont) continuous_const)
  · refine ⟨((π / 2 : ℝ) : Circ), ?_, ?_⟩ <;>
      simp only [Set.mem_setOf_eq, cosA_coe, cos_pi_div_two, mul_zero] <;> linarith
  · intro x hx; simp only [Set.mem_setOf_eq, Set.mem_inter_iff] at *; linarith [hx.1]
  · rw [Set.disjoint_left]; intro x h1 h2
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff] at *; linarith [h2.2]

lemma L3 {t1 t2 : ℝ} (h : t2 < t1) (h2 : t2 < 1) (h1 : -1 < t1) :
    volume {x : Circ | t1 < cosA x} < volume {x : Circ | t2 < cosA x} := by
  apply lt_of_open (U := {x | t2 < cosA x} ∩ {x | cosA x < t1})
  · intro x hx; simp only [Set.mem_setOf_eq] at *; linarith
  · exact (isOpen_lt continuous_const cosA_cont).inter (isOpen_lt cosA_cont continuous_const)
  · have hm : max t2 (-1) < min t1 1 := max_lt (lt_min h h2) (lt_min h1 (by norm_num))
    set y := (max t2 (-1) + min t1 1) / 2 with hy
    have a1 := le_max_left t2 (-1)
    have a2 := le_max_right t2 (-1)
    have a3 := min_le_left t1 1
    have a4 := min_le_right t1 1
    have hc : cos (arccos y) = y := cos_arccos (by linarith) (by linarith)
    refine ⟨((arccos y : ℝ) : Circ), ?_, ?_⟩ <;>
      simp only [Set.mem_setOf_eq, cosA_coe, hc] <;> linarith
  · intro x hx; exact hx.1
  · rw [Set.disjoint_left]; intro x h1 h2
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff] at *; linarith [h2.2]

lemma setT (a b t : ℝ) (hb : 0 < b) (ht : a = t * b) :
    {x : Circ | 0 < a + b * cosA x} = {x | -t < cosA x} := by
  ext x; simp only [Set.mem_setOf_eq]; subst ht
  constructor
  · intro h; by_contra h'; push_neg at h'
    nlinarith [mul_le_mul_of_nonneg_left h' hb.le]
  · intro h; nlinarith [mul_pos hb (show 0 < t + cosA x by linarith)]

lemma tanprod (φ δ : ℝ) (h1 : 0 < cos φ) (h2 : 0 < cos δ) :
    sin φ * sin δ = tan φ * tan δ * (cos φ * cos δ) := by
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]; field_simp

lemma dayT {φ δ : ℝ} (h1 : 0 < cos φ) (h2 : 0 < cos δ) :
    day φ δ = volume {x : Circ | -(tan φ * tan δ) < cosA x} := by
  unfold day A
  rw [setT _ _ (tan φ * tan δ) (mul_pos h1 h2) (tanprod φ δ h1 h2)]

lemma nightT {φ δ : ℝ} (h1 : 0 < cos φ) (h2 : 0 < cos δ) :
    night φ δ = volume {x : Circ | tan φ * tan δ < cosA x} := by
  unfold night
  rw [B_eq]; unfold A
  rw [setT _ _ (-(tan φ * tan δ)) (mul_pos h1 h2) (by rw [tanprod φ δ h1 h2]; ring), neg_neg]

lemma day_gt {φ δ : ℝ} (h : 0 < sin φ * sin δ) (hb : 0 ≤ cos φ * cos δ) :
    night φ δ < day φ δ := by
  unfold night day; rw [B_eq]; exact L2 h hb

lemma day_lt {φ δ : ℝ} (h : sin φ * sin δ < 0) (hb : 0 ≤ cos φ * cos δ) :
    day φ δ < night φ δ := by
  unfold night day; rw [B_eq]
  have := L2 (a := -(sin φ * sin δ)) (by linarith) hb
  rwa [neg_neg] at this

lemma vol_single (x : Circ) : volume ({x} : Set Circ) = 0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro r hr _
  have hr' : (0 : ℝ) < r := hr
  calc volume ({x} : Set Circ) ≤ volume (Metric.closedBall x ((r : ℝ) / 2)) :=
        measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by positivity)))
    _ = ENNReal.ofReal (min (2 * π) (2 * ((r : ℝ) / 2))) := AddCircle.volume_closedBall _ _
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by
        have := min_le_right (2 * π) (2 * ((r : ℝ) / 2)); linarith)
    _ = 0 + (r : ENNReal) := by rw [zero_add, ENNReal.ofReal_coe_nnreal]

lemma sumAB (a b : ℝ) (hb : 0 < b) : A a b + B a b = volume (Set.univ : Set Circ) := by
  unfold A B
  have hZ : volume {x : Circ | a + b * cosA x = 0} = 0 := by
    by_cases hne : ({x : Circ | a + b * cosA x = 0} : Set Circ).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      apply measure_mono_null (t := {x0, -x0})
      · intro x hx
        simp only [Set.mem_setOf_eq] at hx hx0
        have hc : cosA x = cosA x0 := by
          have := mul_left_cancel₀ hb.ne' (show b * cosA x = b * cosA x0 by linarith)
          exact this
        have := Real.Angle.cos_eq_iff_eq_or_eq_neg.mp hc
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr h
      · exact measure_union_null (vol_single _) (vol_single _)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  have hN : MeasurableSet {x : Circ | a + b * cosA x < 0} :=
    (isOpen_lt (continuous_const.add (continuous_const.mul cosA_cont)) continuous_const).measurableSet
  have hset : {x : Circ | 0 < a + b * cosA x} ∪ {x | a + b * cosA x < 0} =
      Set.univ \ {x | a + b * cosA x = 0} := by
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_diff, Set.mem_univ, true_and]
    constructor
    · rintro (h | h) <;> intro h' <;> linarith
    · intro h
      rcases lt_trichotomy (a + b * cosA x) 0 with h1 | h1 | h1
      · exact Or.inr h1
      · exact absurd h1 h
      · exact Or.inl h1
  rw [← measure_union ?_ hN, hset, measure_diff_null hZ]
  rw [Set.disjoint_left]; intro x h1 h2; simp only [Set.mem_setOf_eq] at *; linarith

lemma sin_bd (ε l : ℝ) (h0 : 0 < ε) (h1 : ε < π / 2) :
    -1 ≤ sin ε * sin l ∧ sin ε * sin l ≤ 1 := by
  have := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have := sin_le_one ε; have := neg_one_le_sin l; have := sin_le_one l
  constructor <;> nlinarith

lemma sin_decl (ε l : ℝ) (h0 : 0 < ε) (h1 : ε < π / 2) : sin (decl ε l) = sin ε * sin l :=
  sin_arcsin (sin_bd ε l h0 h1).1 (sin_bd ε l h0 h1).2

lemma decl_bd (ε l : ℝ) (h0 : 0 < ε) (h1 : ε < π / 2) : -ε ≤ decl ε l ∧ decl ε l ≤ ε := by
  have hs := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have := neg_one_le_sin l; have := sin_le_one l
  have e : arcsin (sin ε) = ε := arcsin_sin (by linarith) (by linarith)
  constructor
  · have : arcsin (-sin ε) ≤ decl ε l := monotone_arcsin (by nlinarith)
    rw [arcsin_neg, e] at this; exact this
  · have : decl ε l ≤ arcsin (sin ε) := monotone_arcsin (by nlinarith)
    rw [e] at this; exact this

lemma decl_lt (ε l1 l2 : ℝ) (h0 : 0 < ε) (h1 : ε < π / 2) (h : sin l1 < sin l2) :
    decl ε l1 < decl ε l2 := by
  have hs := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  exact arcsin_lt_arcsin (sin_bd ε l1 h0 h1).1 (mul_lt_mul_of_pos_left h hs)
    (sin_bd ε l2 h0 h1).2

lemma tan_le_of {x y : ℝ} (hx : -(π / 2) < x) (hy : y < π / 2) (h : x ≤ y) : tan x ≤ tan y := by
  rcases h.lt_or_eq with h | h
  · exact (tan_lt_tan_of_lt_of_lt_pi_div_two hx hy h).le
  · rw [h]

lemma tb {ε φ δ : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) (hφ0 : 0 ≤ φ) (hφ : φ < π / 2 - ε)
    (hd0 : -ε ≤ δ) (hd1 : δ ≤ ε) : -1 < tan φ * tan δ ∧ tan φ * tan δ < 1 := by
  have hte : 0 < tan ε := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have htφ : 0 ≤ tan φ := by
    rcases hφ0.lt_or_eq with h | h
    · exact (tan_pos_of_pos_of_lt_pi_div_two h (by linarith)).le
    · rw [← h, tan_zero]
  have hlt : tan φ < tan (π / 2 - ε) :=
    tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hφ
  rw [tan_pi_div_two_sub] at hlt
  have hk : tan φ * tan ε < 1 := by
    have := mul_lt_mul_of_pos_right hlt hte
    rwa [inv_mul_cancel₀ hte.ne'] at this
  have u1 : tan δ ≤ tan ε := tan_le_of (by linarith) h1 hd1
  have u2 : tan (-ε) ≤ tan δ := tan_le_of (by linarith) (by linarith) hd0
  rw [tan_neg] at u2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left u2 htφ]
  · nlinarith [mul_le_mul_of_nonneg_left u1 htφ]

lemma cosφ_pos {ε φ : ℝ} (h0 : 0 ≤ φ) (h : φ < π / 2 - ε) (he : 0 < ε) : 0 < cos φ :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩

lemma cosδ_pos {ε δ : ℝ} (h1 : ε < π / 2) (hd0 : -ε ≤ δ) (hd1 : δ ≤ ε) : 0 < cos δ :=
  cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

lemma day_mono {ε φ δ1 δ2 : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) (hφ0 : 0 < φ)
    (hφ : φ < π / 2 - ε) (hd0 : -ε ≤ δ1) (h12 : δ1 < δ2) (hd1 : δ2 ≤ ε) :
    day φ δ1 < day φ δ2 := by
  rw [dayT (cosφ_pos hφ0.le hφ h0) (cosδ_pos h1 hd0 (by linarith)),
    dayT (cosφ_pos hφ0.le hφ h0) (cosδ_pos h1 (by linarith) hd1)]
  have htφ := tan_pos_of_pos_of_lt_pi_div_two hφ0 (by linarith)
  have ht := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) h12
  have b1 := tb h0 h1 hφ0.le hφ hd0 (by linarith)
  have b2 := tb h0 h1 hφ0.le hφ (by linarith) hd1
  apply L3
  · have := mul_lt_mul_of_pos_left ht htφ; linarith
  · linarith [b2.1]
  · linarith [b1.2]

lemma night_anti {ε φ δ1 δ2 : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) (hφ0 : 0 < φ)
    (hφ : φ < π / 2 - ε) (hd0 : -ε ≤ δ1) (h12 : δ1 < δ2) (hd1 : δ2 ≤ ε) :
    night φ δ2 < night φ δ1 := by
  rw [nightT (cosφ_pos hφ0.le hφ h0) (cosδ_pos h1 hd0 (by linarith)),
    nightT (cosφ_pos hφ0.le hφ h0) (cosδ_pos h1 (by linarith) hd1)]
  have htφ := tan_pos_of_pos_of_lt_pi_div_two hφ0 (by linarith)
  have ht := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) h12
  have b1 := tb h0 h1 hφ0.le hφ hd0 (by linarith)
  have b2 := tb h0 h1 hφ0.le hφ (by linarith) hd1
  apply L3
  · exact mul_lt_mul_of_pos_left ht htφ
  · linarith [b1.2]
  · linarith [b2.1]

lemma img_refl {β : Type*} (ε : ℝ) (m : ℤ) (A B : Set ℝ)
    (h : (fun l => (2 * (m : ℝ) + 1) * π - l) '' A = B) (g : ℝ → β) :
    (fun l => g (decl ε l)) '' A = (fun l => g (decl ε l)) '' B := by
  rw [← h, Set.image_image]
  apply Set.image_congr
  intro l _
  simp only [decl]
  rw [show (2 * (m : ℝ) + 1) * π - l = (π - l) + m * (2 * π) by ring, sin_add_int_mul_two_pi,
    sin_pi_sub]

lemma pair_refl : ∀ ab ∈ pairs, ∃ m : ℤ,
    (fun l => (2 * (m : ℝ) + 1) * π - l) '' zsign ab.1 = zsign ab.2 := by
  intro ab hab
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hab
  rcases hab with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨0, ?_⟩; dsimp only; simp only [zsign, tw, Set.image_const_sub_Icc]; push_cast
    congr 1 <;> ring
  · refine ⟨0, ?_⟩; dsimp only; simp only [zsign, tw, Set.image_const_sub_Icc]; push_cast
    congr 1 <;> ring
  · refine ⟨0, ?_⟩; dsimp only; simp only [zsign, tw, Set.image_const_sub_Icc]; push_cast
    congr 1 <;> ring
  · refine ⟨1, ?_⟩; dsimp only; simp only [zsign, tw, Set.image_const_sub_Icc]; push_cast
    congr 1 <;> ring
  · refine ⟨1, ?_⟩; dsimp only; simp only [zsign, tw, Set.image_const_sub_Icc]; push_cast
    congr 1 <;> ring
  · refine ⟨1, ?_⟩; dsimp only; simp only [zsign, tw, Set.image_const_sub_Icc]; push_cast
    congr 1 <;> ring

lemma cos_zero_Ico {l : ℝ} (h0 : 0 ≤ l) (h1 : l < 2 * π) (h : cos l = 0) :
    l = π / 2 ∨ l = 3 * π / 2 := by
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp h
  have hp := pi_pos
  rw [hk] at h0 h1
  have k1 : (-1 : ℝ) < k := by
    by_contra hc; push_neg at hc; nlinarith
  have k2 : (k : ℝ) < 2 := by
    by_contra hc; push_neg at hc; nlinarith
  have k1' : -1 < k := by exact_mod_cast k1
  have k2' : k < 2 := by exact_mod_cast k2
  interval_cases k
  · left; rw [hk]; push_cast; ring
  · right; rw [hk]; push_cast; ring

lemma sin_zero_Ico {l : ℝ} (h0 : 0 ≤ l) (h1 : l < 2 * π) (h : sin l = 0) :
    l = 0 ∨ l = π := by
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp h
  have hp := pi_pos
  rw [← hk] at h0 h1
  have k1 : (-1 : ℝ) < k := by
    by_contra hc; push_neg at hc; nlinarith
  have k2 : (k : ℝ) < 2 := by
    by_contra hc; push_neg at hc; nlinarith
  have k1' : -1 < k := by exact_mod_cast k1
  have k2' : k < 2 := by exact_mod_cast k2
  interval_cases k
  · left; rw [← hk]; push_cast; ring
  · right; rw [← hk]; push_cast; ring

lemma sin_3pi2 : sin (3 * π / 2) = -1 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]

lemma cos_3pi2 : cos (3 * π / 2) = 0 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]

lemma ecl_S (ε l : ℝ) : ecl ε l ∈ S := by
  simp only [S, ecl, Set.mem_setOf_eq]
  linear_combination (sin l ^ 2) * sin_sq_add_cos_sq ε + sin_sq_add_cos_sq l

lemma sin_pos_Ico {l : ℝ} (h0 : 0 ≤ l) (h1 : l < 2 * π) : 0 < sin l ↔ 0 < l ∧ l < π := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rcases h0.lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0, sin_zero] at h; exact absurd h (lt_irrefl 0)
    · by_contra hc; push_neg at hc
      have := sin_nonneg_of_nonneg_of_le_pi (x := l - π) (by linarith) (by linarith)
      rw [sin_sub_pi] at this; linarith
  · rintro ⟨a, b⟩; exact sin_pos_of_pos_of_lt_pi a b

lemma sin_neg_Ico {l : ℝ} (h0 : 0 ≤ l) (h1 : l < 2 * π) : sin l < 0 ↔ π < l ∧ l < 2 * π := by
  constructor
  · intro h
    refine ⟨?_, h1⟩
    by_contra hc; push_neg at hc
    have := sin_nonneg_of_nonneg_of_le_pi h0 hc; linarith
  · rintro ⟨a, _⟩
    have := sin_pos_of_pos_of_lt_pi (x := l - π) (by linarith) (by linarith)
    rw [sin_sub_pi] at this; linarith

lemma arccos_ne (y : ℝ) (hy : y ≠ 0) : arccos y ≠ π / 2 := by
  intro h
  rcases le_or_gt y (-1) with h1 | h1
  · rw [arccos_of_le_neg_one h1] at h; linarith [pi_pos]
  rcases le_or_gt 1 y with h2 | h2
  · rw [arccos_of_one_le h2] at h; linarith [pi_pos]
  have := cos_arccos h1.le h2.le
  rw [h, cos_pi_div_two] at this; exact hy this.symm

lemma RA_add_pi (ε l : ℝ) : RA ε (l + π) = RA ε l + π := by
  unfold RA
  simp only [sin_add_pi, cos_add_pi, neg_sq, mul_neg, neg_mul, neg_neg]
  ring

lemma decl_add_pi (ε l : ℝ) : decl ε (l + π) = -decl ε l := by
  unfold decl; rw [sin_add_pi, mul_neg, arcsin_neg]

lemma riseAngle_add_pi (ε φ l : ℝ) :
    riseAngle ε φ (l + π) = RA ε l + arccos (-(tan φ * tan (decl ε l))) := by
  unfold riseAngle
  rw [RA_add_pi, decl_add_pi, tan_neg, mul_neg, neg_neg]
  have := arccos_neg (-(tan φ * tan (decl ε l)))
  rw [neg_neg] at this
  linarith

lemma decl_zero (ε : ℝ) : decl ε 0 = 0 := by simp [decl]

lemma RA_zero (ε : ℝ) : RA ε 0 = 0 := by simp [RA]

lemma RA_pi2 (ε : ℝ) : RA ε (π / 2) = π / 2 := by simp [RA]

/-! ### rising and setting places, gnomon lines, places at a longitude -/

/-- `p` rises at turning `t` (latitude `φ`): on the horizon and going up (the altitude-sine of
`rot t p` has derivative `-cos φ · (rot t p).2.1` in `t`). -/
def risesA (φ : ℝ) (p : P3) (t : ℝ) : Prop := alt (zenith φ) (rot t p) = 0 ∧ (rot t p).2.1 < 0
/-- `p` sets at turning `t`: on the horizon and going down. -/
def setsA (φ : ℝ) (p : P3) (t : ℝ) : Prop := alt (zenith φ) (rot t p) = 0 ∧ 0 < (rot t p).2.1
/-- the places of the horizon at which `p` rises -/
def risePlace (φ : ℝ) (p : P3) : Set P3 := {q | ∃ t, risesA φ p t ∧ q = rot t p}
/-- the places of the horizon at which `p` sets -/
def setPlace (φ : ℝ) (p : P3) : Set P3 := {q | ∃ t, setsA φ p t ∧ q = rot t p}
/-- the line traced in a day by the tip of the shadow of a unit gnomon (tip at the centre, the
dial plane one unit below it), the sun being at `p` -/
def gnomonLine (φ : ℝ) (p : P3) : Set P3 :=
  {x | ∃ t, 0 < alt (zenith φ) (rot t p) ∧ x = -(alt (zenith φ) (rot t p))⁻¹ • rot t p}
/-- `p` rises at turning `t` for the place of latitude `φ` and longitude `ψ` -/
def risesL (φ ψ : ℝ) (p : P3) (t : ℝ) : Prop :=
  alt (zenithL φ ψ) (rot t p) = 0 ∧ (rot t p).2.1 * cos ψ - (rot t p).1 * sin ψ < 0
/-- `p` sets at turning `t` for the place of latitude `φ` and longitude `ψ` -/
def setsL (φ ψ : ℝ) (p : P3) (t : ℝ) : Prop :=
  alt (zenithL φ ψ) (rot t p) = 0 ∧ 0 < (rot t p).2.1 * cos ψ - (rot t p).1 * sin ψ
/-- the sky's turning angle at which ecliptic point `l` sets -/
def setAngle (ε φ l : ℝ) : ℝ := RA ε l + arccos (-(tan φ * tan (decl ε l)))
def setTime (ε φ l₁ l₂ : ℝ) : ℝ := setAngle ε φ l₂ - setAngle ε φ l₁
/-- the claims of 2.44-45 for the signs `a`, `b`: equally distant from the tropical points, between
the same parallels, rising and setting at the same places, with the same days, nights and
gnomon lines -/
def syz (ε φ : ℝ) (a b : ℕ) : Prop :=
  (∃ m : ℤ, (fun l => (2 * (m : ℝ) + 1) * π - l) '' zsign a = zsign b) ∧
  decl ε '' zsign a = decl ε '' zsign b ∧
  (⋃ l ∈ zsign a, risePlace φ (ecl ε l)) = (⋃ l ∈ zsign b, risePlace φ (ecl ε l)) ∧
  (⋃ l ∈ zsign a, setPlace φ (ecl ε l)) = (⋃ l ∈ zsign b, setPlace φ (ecl ε l)) ∧
  (fun l => day φ (decl ε l)) '' zsign a = (fun l => day φ (decl ε l)) '' zsign b ∧
  (fun l => night φ (decl ε l)) '' zsign a = (fun l => night φ (decl ε l)) '' zsign b ∧
  (fun l => gnomonLine φ (ecl ε l)) '' zsign a = (fun l => gnomonLine φ (ecl ε l)) '' zsign b
def sinA (x : Circ) : ℝ := Real.Angle.sin x
/-- arc of the parallel through `p` above the horizon of the place `(φ, ψ)` (hour angles) -/
def dayAt (φ ψ : ℝ) (p : P3) : ENNReal :=
  volume {x : Circ | 0 < alt (zenithL φ ψ)
    (cosA x * p.1 - sinA x * p.2.1, sinA x * p.1 + cosA x * p.2.1, p.2.2)}
/-- the sundial line of the place `(φ, ψ)` for the sun at `p`, in the frame of that place -/
def dialAt (φ ψ : ℝ) (p : P3) : Set P3 :=
  {y | ∃ t, 0 < alt (zenithL φ ψ) (rot t p) ∧
    y = -(alt (zenithL φ ψ) (rot t p))⁻¹ • rot (-ψ) (rot t p)}
/-- midday at the place `(φ, ψ)`: the sun at `p` is at its highest -/
def noonAt (φ ψ : ℝ) (p : P3) (t : ℝ) : Prop :=
  ∀ s, alt (zenithL φ ψ) (rot s p) ≤ alt (zenithL φ ψ) (rot t p)
/-- midnight at the place `(φ, ψ)`: the sun at `p` is at its lowest -/
def midnightAt (φ ψ : ℝ) (p : P3) (t : ℝ) : Prop :=
  ∀ s, alt (zenithL φ ψ) (rot t p) ≤ alt (zenithL φ ψ) (rot s p)
/-- index of the arc `[cπ/6, (c+1)π/6] ⊆ [-π/2, π/2]` with the same sines as sign `k` -/
def canon : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 0
  | 6 => -1 | 7 => -2 | 8 => -3 | 9 => -3 | 10 => -2 | 11 => -1 | _ => 0

private lemma angle_of {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : ∃ θ, cos θ = c ∧ sin θ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hs : √(1 - c ^ 2) = |s| := by
    rw [show 1 - c ^ 2 = s ^ 2 by linarith]; exact Real.sqrt_sq_eq_abs s
  rcases le_or_gt 0 s with h0 | h0
  · exact ⟨arccos c, cos_arccos hc1 hc2, by rw [sin_arccos, hs, abs_of_nonneg h0]⟩
  · exact ⟨-arccos c, by rw [cos_neg, cos_arccos hc1 hc2],
      by rw [sin_neg, sin_arccos, hs, abs_of_neg h0, neg_neg]⟩

private lemma rot_add (a b : ℝ) (p : P3) : rot a (rot b p) = rot (a + b) p := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show cos a * (cos b * p.1 - sin b * p.2.1) - sin a * (sin b * p.1 + cos b * p.2.1) =
      cos (a + b) * p.1 - sin (a + b) * p.2.1
    rw [cos_add, sin_add]; ring
  · show sin a * (cos b * p.1 - sin b * p.2.1) + cos a * (sin b * p.1 + cos b * p.2.1) =
      sin (a + b) * p.1 + cos (a + b) * p.2.1
    rw [cos_add, sin_add]; ring

private lemma orbit {p q : P3} (hp : p ∈ S) (hq : q ∈ S) (hz : p.2.2 = q.2.2) :
    ∃ θ, rot θ p = q := by
  simp only [S, Set.mem_setOf_eq] at hp hq
  have hq' : q.1 ^ 2 + q.2.1 ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 := by rw [hz] at hp; linarith
  rcases eq_or_lt_of_le (show 0 ≤ p.1 ^ 2 + p.2.1 ^ 2 by positivity) with h0 | h0
  · have s1 := sq_nonneg p.1; have s2 := sq_nonneg p.2.1
    have s3 := sq_nonneg q.1; have s4 := sq_nonneg q.2.1
    have a1 : p.1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
    have a2 : p.2.1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
    have a3 : q.1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
    have a4 : q.2.1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
    refine ⟨0, Prod.ext ?_ (Prod.ext ?_ hz)⟩
    · show cos 0 * p.1 - sin 0 * p.2.1 = q.1
      rw [a1, a2, a3]; ring
    · show sin 0 * p.1 + cos 0 * p.2.1 = q.2.1
      rw [a1, a2, a4]; ring
  · have hne : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 := h0.ne'
    obtain ⟨θ, hc, hs⟩ := angle_of (c := (p.1 * q.1 + p.2.1 * q.2.1) / (p.1 ^ 2 + p.2.1 ^ 2))
      (s := (p.1 * q.2.1 - p.2.1 * q.1) / (p.1 ^ 2 + p.2.1 ^ 2)) (by
        rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hne)]
        linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * hq')
    refine ⟨θ, Prod.ext ?_ (Prod.ext ?_ hz)⟩
    · show cos θ * p.1 - sin θ * p.2.1 = q.1
      rw [hc, hs]; field_simp; ring
    · show sin θ * p.1 + cos θ * p.2.1 = q.2.1
      rw [hc, hs]; field_simp; ring

private lemma orbit_set (Q : P3 → P3 → Prop) {p q : P3} {θ : ℝ} (h : rot θ p = q) :
    {x | ∃ t, Q (rot t q) x} = {x | ∃ t, Q (rot t p) x} := by
  ext x; constructor
  · rintro ⟨t, ht⟩; exact ⟨t + θ, by rw [← rot_add, h]; exact ht⟩
  · rintro ⟨t, ht⟩; exact ⟨t - θ, by rw [← h, rot_add, sub_add_cancel]; exact ht⟩

private lemma same_z {p q : P3} (hp : p ∈ S) (hq : q ∈ S) (hz : p.2.2 = q.2.2) (φ : ℝ) :
    risePlace φ p = risePlace φ q ∧ setPlace φ p = setPlace φ q ∧
      gnomonLine φ p = gnomonLine φ q := by
  obtain ⟨θ, h⟩ := orbit hp hq hz
  exact ⟨(orbit_set (fun r x => (alt (zenith φ) r = 0 ∧ r.2.1 < 0) ∧ x = r) h).symm,
    (orbit_set (fun r x => (alt (zenith φ) r = 0 ∧ 0 < r.2.1) ∧ x = r) h).symm,
    (orbit_set (fun r x => 0 < alt (zenith φ) r ∧ x = -(alt (zenith φ) r)⁻¹ • r) h).symm⟩

private lemma ecl_refl_z (ε l : ℝ) (m : ℤ) :
    (ecl ε l).2.2 = (ecl ε ((2 * (m : ℝ) + 1) * π - l)).2.2 := by
  show sin ε * sin l = sin ε * sin ((2 * (m : ℝ) + 1) * π - l)
  rw [show (2 * (m : ℝ) + 1) * π - l = (π - l) + m * (2 * π) by ring, sin_add_int_mul_two_pi,
    sin_pi_sub]

private lemma union_refl (ε : ℝ) (m : ℤ) (A B : Set ℝ)
    (h : (fun l => (2 * (m : ℝ) + 1) * π - l) '' A = B) (F : P3 → Set P3)
    (hF : ∀ p q, p ∈ S → q ∈ S → p.2.2 = q.2.2 → F p = F q) :
    (⋃ l ∈ A, F (ecl ε l)) = ⋃ l ∈ B, F (ecl ε l) := by
  rw [← h, Set.biUnion_image]
  exact Set.iUnion₂_congr fun l _ => hF _ _ (ecl_S _ _) (ecl_S _ _) (ecl_refl_z ε l m)

private lemma image_refl' {β : Type*} (ε : ℝ) (m : ℤ) (A B : Set ℝ)
    (h : (fun l => (2 * (m : ℝ) + 1) * π - l) '' A = B) (g : P3 → β)
    (hg : ∀ p q, p ∈ S → q ∈ S → p.2.2 = q.2.2 → g p = g q) :
    (fun l => g (ecl ε l)) '' A = (fun l => g (ecl ε l)) '' B := by
  rw [← h, Set.image_image]
  exact Set.image_congr fun l _ => hg _ _ (ecl_S _ _) (ecl_S _ _) (ecl_refl_z ε l m)

private lemma syz_of (ε φ : ℝ) (a b : ℕ) (m : ℤ)
    (hm : (fun l => (2 * (m : ℝ) + 1) * π - l) '' zsign a = zsign b) : syz ε φ a b := by
  refine ⟨⟨m, hm⟩, by simpa using img_refl ε m _ _ hm (fun x => x),
    union_refl ε m _ _ hm _ fun p q hp hq hz => (same_z hp hq hz φ).1,
    union_refl ε m _ _ hm _ fun p q hp hq hz => (same_z hp hq hz φ).2.1,
    img_refl ε m _ _ hm _, img_refl ε m _ _ hm _,
    image_refl' ε m _ _ hm _ fun p q hp hq hz => (same_z hp hq hz φ).2.2⟩

private lemma sim_id {a b c d : ℝ} (h1 : a = c) (h2 : b = d) :
    sin '' Set.Icc a b = sin '' Set.Icc c d := by rw [h1, h2]

private lemma sim_refl {a b c d : ℝ} (h1 : π - b = c) (h2 : π - a = d) :
    sin '' Set.Icc a b = sin '' Set.Icc c d := by
  rw [← h1, ← h2, ← Set.image_const_sub_Icc, Set.image_image]
  exact Set.image_congr fun l _ => (sin_pi_sub l).symm

private lemma sim_shift {a b c d : ℝ} (h1 : a - 2 * π = c) (h2 : b - 2 * π = d) :
    sin '' Set.Icc a b = sin '' Set.Icc c d := by
  rw [← h1, ← h2, ← Set.image_sub_const_Icc, Set.image_image]
  exact Set.image_congr fun l _ => (sin_sub_two_pi l).symm

private lemma sin_zsign (k : ℕ) (hk : k < 12) :
    sin '' zsign k = sin '' Set.Icc ((canon k : ℝ) * π / 6) (((canon k : ℝ) + 1) * π / 6) := by
  unfold zsign tw
  interval_cases k
  · exact sim_id (by simp only [canon] <;> push_cast <;> ring)
      (by simp only [canon] <;> push_cast <;> ring)
  · exact sim_id (by simp only [canon] <;> push_cast <;> ring)
      (by simp only [canon] <;> push_cast <;> ring)
  · exact sim_id (by simp only [canon] <;> push_cast <;> ring)
      (by simp only [canon] <;> push_cast <;> ring)
  · exact sim_refl (by simp only [canon] <;> push_cast <;> ring)
      (by simp only [canon] <;> push_cast <;> ring)
  · exact sim_refl (by simp only [canon] <;> push_cast <;> ring)
      (by simp only [canon] <;> push_cast <;> ring)
  · exact sim_refl (by simp only [canon] <;> push_cast <;> ring)
      (by simp only [canon] <;> push_cast <;> ring)
  · exact sim_refl (by simp only [canon] <;> push_cast <;> ring)
      (by simp only [canon] <;> push_cast <;> ring)
  · exact sim_refl (by simp only [canon] <;> push_cast <;> ring)
      (by simp only [canon] <;> push_cast <;> ring)
  · exact sim_refl (by simp only [canon] <;> push_cast <;> ring)
      (by simp only [canon] <;> push_cast <;> ring)
  · exact sim_shift (by simp only [canon] <;> push_cast <;> ring)
      (by simp only [canon] <;> push_cast <;> ring)
  · exact sim_shift (by simp only [canon] <;> push_cast <;> ring)
      (by simp only [canon] <;> push_cast <;> ring)
  · exact sim_shift (by simp only [canon] <;> push_cast <;> ring)
      (by simp only [canon] <;> push_cast <;> ring)

private lemma canon_bd (k : ℕ) (hk : k < 12) : -3 ≤ canon k ∧ canon k ≤ 2 := by
  interval_cases k <;> decide

private lemma canon_le {a b : ℤ} (ha : -3 ≤ a ∧ a ≤ 2) (hb : -3 ≤ b ∧ b ≤ 2)
    (h : sin '' Set.Icc ((a : ℝ) * π / 6) (((a : ℝ) + 1) * π / 6) =
      sin '' Set.Icc ((b : ℝ) * π / 6) (((b : ℝ) + 1) * π / 6)) : b ≤ a := by
  have hp := pi_pos
  have a1 : (-3 : ℝ) ≤ a := by exact_mod_cast ha.1
  have a2 : (a : ℝ) ≤ 2 := by exact_mod_cast ha.2
  have b1 : (-3 : ℝ) ≤ b := by exact_mod_cast hb.1
  have b2 : (b : ℝ) ≤ 2 := by exact_mod_cast hb.2
  have hm : sin ((a : ℝ) * π / 6) ∈ sin '' Set.Icc ((b : ℝ) * π / 6) (((b : ℝ) + 1) * π / 6) := by
    rw [← h]; exact ⟨_, ⟨le_rfl, by linarith⟩, rfl⟩
  obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := hm
  have hyx : y = (a : ℝ) * π / 6 :=
    injOn_sin ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ hy
  have h3 : (b : ℝ) * π / 6 ≤ (a : ℝ) * π / 6 := hyx ▸ hy1
  have h4 : (b : ℝ) ≤ a := by nlinarith
  exact_mod_cast h4

private lemma decl_img_iff (ε : ℝ) (h0 : 0 < ε) (h1 : ε < π / 2) (A B : Set ℝ) :
    decl ε '' A = decl ε '' B ↔ sin '' A = sin '' B := by
  have e : ∀ C : Set ℝ, decl ε '' C = (fun x => arcsin (sin ε * x)) '' (sin '' C) := by
    intro C; rw [Set.image_image]; rfl
  have hs := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hs1 := sin_le_one ε
  have bd : ∀ C : Set ℝ, ∀ x ∈ sin '' C, -1 ≤ x ∧ x ≤ 1 := by
    rintro C x ⟨l, _, rfl⟩; exact ⟨neg_one_le_sin l, sin_le_one l⟩
  have inj : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
      arcsin (sin ε * x) = arcsin (sin ε * y) → x = y := by
    intro x y x1 x2 y1 y2 h
    have := (arcsin_inj (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)).1 h
    exact mul_left_cancel₀ hs.ne' this
  have sub : ∀ C D : Set ℝ, (fun x => arcsin (sin ε * x)) '' (sin '' C) =
      (fun x => arcsin (sin ε * x)) '' (sin '' D) → sin '' C ⊆ sin '' D := by
    intro C D h x hx
    have hx' : arcsin (sin ε * x) ∈ (fun x => arcsin (sin ε * x)) '' (sin '' D) := by
      rw [← h]; exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hx'
    have := inj y x (bd D y hy).1 (bd D y hy).2 (bd C x hx).1 (bd C x hx).2 hyx
    rw [← this]; exact hy
  rw [e A, e B]
  constructor
  · intro h; exact Set.Subset.antisymm (sub A B h) (sub B A h.symm)
  · intro h; rw [h]

private lemma pair_dec : ∀ j < 12, ∀ k < 12, j ≠ k →
    (canon j = canon k ↔ ((j, k) ∈ pairs ∨ (k, j) ∈ pairs)) := by
  intro j hj k hk hjk
  interval_cases j <;> interval_cases k <;> simp_all [canon, pairs]

private lemma day_neg (φ δ : ℝ) : day φ (-δ) = night φ δ := by
  unfold day night; rw [B_eq, sin_neg, cos_neg, mul_neg]

private lemma night_neg (φ δ : ℝ) : night φ (-δ) = day φ δ := by
  unfold day night; rw [B_eq, sin_neg, cos_neg, mul_neg, neg_neg]

/-- a point of the sphere not below the winter tropic comes above or onto the horizon -/
private lemma seen_whole {ε φ : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) (hφ0 : 0 < φ)
    (hφ : φ < π / 2 - ε) {p : P3} (hp : p ∈ S) (hz : -sin ε ≤ p.2.2) :
    ∃ t, 0 ≤ alt (zenith φ) (rot t p) := by
  have hS := hp
  simp only [S, Set.mem_setOf_eq] at hS
  have hz1 : p.2.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
  have hq : ((√(1 - p.2.2 ^ 2), 0, p.2.2) : P3) ∈ S := by
    simp only [S, Set.mem_setOf_eq]; rw [sq_sqrt (by linarith)]; ring
  obtain ⟨θ, hθ⟩ := orbit hp hq rfl
  refine ⟨θ, ?_⟩
  rw [hθ]
  simp only [alt, zenith]
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_pos])
  have hr0 : 0 ≤ √(1 - p.2.2 ^ 2) := Real.sqrt_nonneg _
  rcases le_or_gt 0 p.2.2 with hz0 | hz0
  · nlinarith [mul_nonneg hcφ.le hr0, mul_nonneg hsφ.le hz0]
  · have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
    have hrc : cos ε ≤ √(1 - p.2.2 ^ 2) := by
      have : √(cos ε ^ 2) ≤ √(1 - p.2.2 ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sin_sq_add_cos_sq ε])
      rwa [Real.sqrt_sq hce.le] at this
    have hcos : 0 < cos (φ + ε) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    rw [cos_add] at hcos
    nlinarith [mul_le_mul_of_nonneg_left hrc hcφ.le, mul_le_mul_of_nonneg_left hz hsφ.le]

/-- a point is never below the horizon iff its parallel is within the arctic circle -/
private lemma never_below {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < π / 2) {p : P3} (hp : p ∈ S) :
    (∀ t, 0 ≤ alt (zenith φ) (rot t p)) ↔ cos φ ≤ p.2.2 := by
  have hS := hp
  simp only [S, Set.mem_setOf_eq] at hS
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hφ1⟩
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_pos])
  have hφ2 := sin_sq_add_cos_sq φ
  have hz1 : p.2.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
  constructor
  · intro h
    have hq : ((-√(1 - p.2.2 ^ 2), 0, p.2.2) : P3) ∈ S := by
      simp only [S, Set.mem_setOf_eq]; rw [neg_sq, sq_sqrt (by linarith)]; ring
    obtain ⟨θ, hθ⟩ := orbit hp hq rfl
    have := h θ
    rw [hθ] at this
    simp only [alt, zenith] at this
    have hr0 : 0 ≤ √(1 - p.2.2 ^ 2) := Real.sqrt_nonneg _
    have hr2 : √(1 - p.2.2 ^ 2) ^ 2 = 1 - p.2.2 ^ 2 := sq_sqrt (by linarith)
    have hle : cos φ * √(1 - p.2.2 ^ 2) ≤ sin φ * p.2.2 := by linarith
    have hz0 : 0 ≤ p.2.2 := by
      by_contra hc; push_neg at hc
      nlinarith [mul_nonneg hcφ.le hr0, mul_pos hsφ (neg_pos.2 hc)]
    have hsq := mul_self_le_mul_self (mul_nonneg hcφ.le hr0) hle
    by_contra hc; push_neg at hc
    nlinarith [mul_self_lt_mul_self hz0 hc]
  · intro h t
    have key : (rot t p).1 ^ 2 + (rot t p).2.1 ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 := by
      simp only [rot]; linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * sin_sq_add_cos_sq t
    have hx : (rot t p).1 ^ 2 ≤ sin φ ^ 2 := by
      nlinarith [sq_nonneg (rot t p).2.1, mul_self_le_mul_self hcφ.le h]
    have hx' : -sin φ ≤ (rot t p).1 := by
      by_contra hc; push_neg at hc
      nlinarith
    show 0 ≤ cos φ * (rot t p).1 + 0 * (rot t p).2.1 + sin φ * p.2.2
    nlinarith [mul_le_mul_of_nonneg_left hx' hcφ.le, mul_le_mul_of_nonneg_left h hsφ.le]

/-- the arc of longitudes with `sin l ≥ cos w` is the arc of half-width `w` about `π/2` -/
private lemma arc_set {w : ℝ} (hw0 : 0 < w) (hw1 : w < π / 2) :
    {l | l ∈ Set.Ico 0 (2 * π) ∧ cos w ≤ sin l} = Set.Icc (π / 2 - w) (π / 2 + w) := by
  have hp := pi_pos
  have hcw : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith, hw1⟩
  rw [← sin_pi_div_two_sub] at hcw ⊢
  ext l
  simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_Icc]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    constructor
    · by_contra hc; push_neg at hc
      have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hc
      linarith
    · by_contra hc; push_neg at hc
      rcases le_or_gt l π with hl | hl
      · have := sin_lt_sin_of_lt_of_le_pi_div_two (x := π - l) (by linarith) (by linarith)
          (show π - l < π / 2 - w by linarith)
        rw [sin_pi_sub] at this; linarith
      · have := (sin_neg_Ico a b).2 ⟨hl, b⟩; linarith
  · rintro ⟨a, b⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rcases le_or_gt l (π / 2) with hl | hl
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hl a
    · rw [← sin_pi_sub l]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma c17_arc {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) {w : ℝ} (hw0 : 0 < w)
    (hw1 : w < π / 2) : ∃ φ, 0 < φ ∧ φ < π / 2 ∧
      {l | l ∈ Set.Ico 0 (2 * π) ∧ ∀ t, 0 ≤ alt (zenith φ) (rot t (ecl ε l))} =
        Set.Icc (π / 2 - w) (π / 2 + w) := by
  have hp := pi_pos
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hse1 : sin ε < 1 := by
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h1
    rwa [sin_pi_div_two] at this
  have hcw : 0 < cos w := cos_pos_of_mem_Ioo ⟨by linarith, hw1⟩
  have hcw1 : cos w ≤ 1 := cos_le_one w
  have c0 : 0 < sin ε * cos w := mul_pos hse hcw
  have c1 : sin ε * cos w < 1 := by nlinarith
  refine ⟨arccos (sin ε * cos w), arccos_pos.2 c1, arccos_lt_pi_div_two.2 c0, ?_⟩
  have hcos : cos (arccos (sin ε * cos w)) = sin ε * cos w := cos_arccos (by linarith) c1.le
  rw [← arc_set hw0 hw1]
  ext l
  simp only [Set.mem_setOf_eq]
  rw [never_below (arccos_pos.2 c1) (arccos_lt_pi_div_two.2 c0) (ecl_S ε l), hcos]
  show _ ∧ sin ε * cos w ≤ sin ε * sin l ↔ _ ∧ cos w ≤ sin l
  constructor <;> rintro ⟨a, b⟩ <;> refine ⟨a, ?_⟩
  · exact le_of_mul_le_mul_left b hse
  · exact mul_le_mul_of_nonneg_left b hse.le

/-- two places of the same latitude at which a point is on the horizon at the same moment, on the
same (rising or setting) side, have the same longitude -/
private lemma same_frame {φ ψ1 ψ2 : ℝ} (hc : 0 < cos φ) (q : P3)
    (h1 : alt (zenithL φ ψ1) q = 0) (h2 : alt (zenithL φ ψ2) q = 0)
    (hs : 0 < (q.2.1 * cos ψ1 - q.1 * sin ψ1) * (q.2.1 * cos ψ2 - q.1 * sin ψ2)) :
    (ψ1 : Real.Angle) = ψ2 := by
  simp only [alt, zenithL] at h1 h2
  have hu : q.1 * cos ψ1 + q.2.1 * sin ψ1 = q.1 * cos ψ2 + q.2.1 * sin ψ2 :=
    mul_left_cancel₀ hc.ne' (by linear_combination h1 - h2)
  have hsq : ((q.2.1 * cos ψ1 - q.1 * sin ψ1) - (q.2.1 * cos ψ2 - q.1 * sin ψ2)) *
      ((q.2.1 * cos ψ1 - q.1 * sin ψ1) + (q.2.1 * cos ψ2 - q.1 * sin ψ2)) = 0 := by
    linear_combination (q.1 ^ 2 + q.2.1 ^ 2) * sin_sq_add_cos_sq ψ1 -
      (q.1 ^ 2 + q.2.1 ^ 2) * sin_sq_add_cos_sq ψ2 -
      ((q.1 * cos ψ1 + q.2.1 * sin ψ1) + (q.1 * cos ψ2 + q.2.1 * sin ψ2)) * hu
  have hv : q.2.1 * cos ψ1 - q.1 * sin ψ1 = q.2.1 * cos ψ2 - q.1 * sin ψ2 := by
    rcases mul_eq_zero.1 hsq with e | e
    · linarith
    · nlinarith
  have hr : 0 < q.1 ^ 2 + q.2.1 ^ 2 := by
    by_contra hc'; push_neg at hc'
    have a1 : q.1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (by nlinarith [sq_nonneg q.1, sq_nonneg q.2.1])
    have a2 : q.2.1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (by nlinarith [sq_nonneg q.1, sq_nonneg q.2.1])
    rw [a1, a2] at hs; simp at hs
  have hC : cos ψ1 = cos ψ2 := by
    have : (q.1 ^ 2 + q.2.1 ^ 2) * (cos ψ1 - cos ψ2) = 0 := by
      linear_combination q.1 * hu + q.2.1 * hv
    rcases mul_eq_zero.1 this with e | e
    · linarith
    · linarith
  have hS : sin ψ1 = sin ψ2 := by
    have : (q.1 ^ 2 + q.2.1 ^ 2) * (sin ψ1 - sin ψ2) = 0 := by
      linear_combination q.2.1 * hu - q.1 * hv
    rcases mul_eq_zero.1 this with e | e
    · linarith
    · linarith
  have h1' : cos (ψ1 - ψ2) = 1 := by
    rw [cos_sub, ← hC, ← hS]; linear_combination sin_sq_add_cos_sq ψ1
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h1'
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨n, by linarith⟩

/-- two moments at which a point is on the horizon on the same side give the same place -/
private lemma same_place {φ : ℝ} (hc : 0 < cos φ) (p : P3) (s s' : ℝ)
    (h : alt (zenith φ) (rot s p) = 0) (h' : alt (zenith φ) (rot s' p) = 0)
    (hy : 0 < (rot s p).2.1 * (rot s' p).2.1) : rot s p = rot s' p := by
  have key : ∀ u, (rot u p).1 ^ 2 + (rot u p).2.1 ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 := by
    intro u; simp only [rot]; linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * sin_sq_add_cos_sq u
  have hx : (rot s p).1 = (rot s' p).1 := by
    show cos s * p.1 - sin s * p.2.1 = cos s' * p.1 - sin s' * p.2.1
    apply mul_left_cancel₀ hc.ne'
    have h1 := h; have h2 := h'
    simp only [alt, zenith, rot] at h1 h2
    linear_combination h1 - h2
  have hy' : (rot s p).2.1 = (rot s' p).2.1 := by
    have hsq : ((rot s p).2.1 - (rot s' p).2.1) * ((rot s p).2.1 + (rot s' p).2.1) = 0 := by
      linear_combination key s - key s' - ((rot s p).1 + (rot s' p).1) * hx
    rcases mul_eq_zero.1 hsq with e | e
    · linarith
    · nlinarith
  exact Prod.ext hx (Prod.ext hy' rfl)

lemma setAngle_eq (ε φ l : ℝ) : setAngle ε φ l = riseAngle ε φ (l + π) := by
  rw [riseAngle_add_pi]; rfl

lemma riseAngle_add_two_pi (ε φ l : ℝ) :
    riseAngle ε φ (l + π + π) = riseAngle ε φ l + 2 * π := by
  rw [riseAngle_add_pi, RA_add_pi, decl_add_pi, tan_neg, mul_neg, neg_neg]
  unfold riseAngle
  have := arccos_neg (tan φ * tan (decl ε l))
  linarith

end Ha

open Ha

/-! ### the records -/

/-- geminus-introduction-to-the-phenomena-2-40-42. "In the same way it has turned out that the
other syzygies are in error; the error is most evident in the syzygy of Aries. For they declare
Aries in syzygy with Libra, as though these signs rose from the same place and set into the same
place. But Aries rises and sets northern, for it lies north of the equator; Libra rises and sets
southern, for it lies south of the equator. How then can Aries be in syzygy with Libra? They rise
from different places, and likewise set; so these signs cannot be contained by the same parallel
circles."
Stated: the points of Aries after its first point lie north of the equator, those of Libra after
its first point south; the two signs do not occupy the same parallels; and at every latitude no
point of the one rises, or sets, at a place where a point of the other rises, or sets. -/
def c01 : Prop := ∀ ε : ℝ, 0 < ε → ε < π / 2 →
  (∀ l ∈ Set.Ioc (tw 0) (tw 1), 0 < decl ε l) ∧
  (∀ l ∈ Set.Ioc (tw 6) (tw 7), decl ε l < 0) ∧
  decl ε '' zsign 0 ≠ decl ε '' zsign 6 ∧
  ∀ φ : ℝ, ∀ a ∈ Set.Ioc (tw 0) (tw 1), ∀ b ∈ Set.Ioc (tw 6) (tw 7),
    Disjoint (risePlace φ (ecl ε a)) (risePlace φ (ecl ε b)) ∧
    Disjoint (setPlace φ (ecl ε a)) (setPlace φ (ecl ε b))

theorem c01_true : c01 := by
  intro ε h0 h1
  have hs := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hp := pi_pos
  have A1 : ∀ l ∈ Set.Ioc (tw 0) (tw 1), 0 < decl ε l := by
    intro l hl; simp only [tw, Set.mem_Ioc] at hl; push_cast at hl
    have := sin_pos_of_pos_of_lt_pi (x := l) (by linarith) (by linarith)
    exact arcsin_pos.mpr (mul_pos hs this)
  refine ⟨A1, ?_, ?_, ?_⟩
  rotate_left 2
  · intro φ a ha b hb
    simp only [tw, Set.mem_Ioc] at ha hb; push_cast at ha hb
    have za : 0 < (ecl ε a).2.2 :=
      mul_pos hs (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have zb : (ecl ε b).2.2 < 0 := by
      have := sin_pos_of_pos_of_lt_pi (x := b - π) (by linarith) (by linarith)
      rw [sin_sub_pi] at this
      show sin ε * sin b < 0
      nlinarith
    constructor
    · rw [Set.disjoint_left]
      rintro q ⟨t, -, rfl⟩ ⟨t', -, h⟩
      have e : (rot t (ecl ε a)).2.2 = (rot t' (ecl ε b)).2.2 := congrArg (fun r : P3 => r.2.2) h
      change (ecl ε a).2.2 = (ecl ε b).2.2 at e
      linarith
    · rw [Set.disjoint_left]
      rintro q ⟨t, -, rfl⟩ ⟨t', -, h⟩
      have e : (rot t (ecl ε a)).2.2 = (rot t' (ecl ε b)).2.2 := congrArg (fun r : P3 => r.2.2) h
      change (ecl ε a).2.2 = (ecl ε b).2.2 at e
      linarith
  · intro l hl; simp only [tw, Set.mem_Ioc] at hl; push_cast at hl
    have := sin_pos_of_pos_of_lt_pi (x := l - π) (by linarith) (by linarith)
    rw [sin_sub_pi] at this
    by_contra hc; push_neg at hc
    have := arcsin_nonneg.mp hc; nlinarith
  · intro h
    have hm : decl ε (tw 1) ∈ decl ε '' zsign 0 :=
      ⟨tw 1, ⟨by simp only [tw]; push_cast; linarith, le_refl _⟩, rfl⟩
    rw [h] at hm
    obtain ⟨l, hl, hl'⟩ := hm
    simp only [zsign, tw, Set.mem_Icc] at hl; push_cast at hl
    have := sin_nonneg_of_nonneg_of_le_pi (x := l - π) (by linarith) (by linarith)
    rw [sin_sub_pi] at this
    have hd : decl ε l ≤ 0 := le_of_not_gt (fun h => by
      have := arcsin_pos.mp h; nlinarith)
    have := A1 (tw 1) ⟨by simp only [tw]; push_cast; linarith, le_refl _⟩
    linarith

/-- geminus-introduction-to-the-phenomena-2-44-45. "There are then in truth six syzygies:
Gemini with Cancer, Taurus with Leo, Aries with Virgo, Pisces with Libra, Aquarius with Scorpius,
Capricorn with Sagittarius. For these both rise from the same place and set into the same place,
are contained by the same parallel circles, and lie equally distant from the tropical points.
For in these the magnitudes of the days and of the nights are equal, and the tips of the gnomons
in the sundials trace the same lines."
Stated: two different signs occupy the same declinations (lie between the same parallels, i.e. are
in true syzygy) exactly when they form one of the six listed pairs; and for each listed pair the
reflection about the solstitial diameter carries the one sign onto the other (equal distance from
the tropical points), the two signs occupy the same declinations, and at every latitude they rise
at the same places and set at the same places, and have the same days (arcs above the horizon),
nights and gnomon lines (`syz`). -/
def c02 : Prop := ∀ ε : ℝ, 0 < ε → ε < π / 2 →
  (∀ j k : ℕ, j < 12 → k < 12 → j ≠ k →
    (decl ε '' zsign j = decl ε '' zsign k ↔ ((j, k) ∈ pairs ∨ (k, j) ∈ pairs))) ∧
  ∀ ab ∈ pairs, ∀ φ : ℝ, syz ε φ ab.1 ab.2

theorem c02_true : c02 := by
  intro ε h0 h1
  refine ⟨fun j k hj hk hjk => ?_, fun ab hab φ => ?_⟩
  · rw [decl_img_iff ε h0 h1, sin_zsign j hj, sin_zsign k hk]
    have hb1 := canon_bd j hj
    have hb2 := canon_bd k hk
    rw [← pair_dec j hj k hk hjk]
    constructor
    · intro h; exact le_antisymm (canon_le hb2 hb1 h.symm) (canon_le hb1 hb2 h)
    · intro h; rw [h]
  · obtain ⟨m, hm⟩ := pair_refl ab hab
    exact syz_of ε φ ab.1 ab.2 m hm

/-- geminus-introduction-to-the-phenomena-4-3-4. "There are, however, some places on the earth
where it happens that the pole that is always visible with us is invisible to them, and the pole
invisible with us is visible to them. And again there is a place on the earth where the two poles
lie alike on the horizon." -/
def c03 : Prop :=
  (∃ φ ∈ Set.Icc (-(π / 2)) (π / 2), alt (zenith φ) NP < 0 ∧ 0 < alt (zenith φ) SP) ∧
  (∃ φ ∈ Set.Icc (-(π / 2)) (π / 2), alt (zenith φ) NP = 0 ∧ alt (zenith φ) SP = 0)

theorem c03_true : c03 := by
  have hp := pi_pos
  have h4 := sin_pos_of_pos_of_lt_pi (x := π / 4) (by linarith) (by linarith)
  refine ⟨⟨-(π / 4), ⟨by linarith, by linarith⟩, ?_, ?_⟩, ⟨0, ⟨by linarith, by linarith⟩, ?_, ?_⟩⟩
  · simp only [alt, zenith, NP, sin_neg]; linarith
  · simp only [alt, zenith, SP, sin_neg]; linarith
  · simp [alt, zenith, NP]
  · simp [alt, zenith, SP]

/-- geminus-introduction-to-the-phenomena-5-10. "Of the five parallel circles mentioned, the
greatest is the equator, next in magnitude the tropics, and smallest, with respect to our
habitation, the arctic circles."
Stated for a latitude `0 < φ < π/2 - ε` (the arctic circle within the summer tropic, as in our
habitation): radius of equator > radius of each tropic > radius of each arctic circle. -/
def c04 : Prop := ∀ ε φ : ℝ, 0 < ε → 0 < φ → φ < π / 2 - ε →
  (radius ε < radius 0 ∧ radius (-ε) < radius 0) ∧
  (radius (π / 2 - φ) < radius ε ∧ radius (-(π / 2 - φ)) < radius ε ∧
    radius (π / 2 - φ) < radius (-ε) ∧ radius (-(π / 2 - φ)) < radius (-ε))

theorem c04_true : c04 := by
  intro ε φ h0 hφ h
  have hp := pi_pos
  have a : cos ε < cos 0 := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0
  have b : cos (π / 2 - φ) < cos ε := cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith) (by linarith)
  simp only [radius, cos_neg]
  exact ⟨⟨a, a⟩, b, b, b, b⟩

/-- geminus-introduction-to-the-phenomena-5-19-22. "The summer tropic circle is cut by the
horizon into two unequal parts, the greater segment cut off above the earth, the lesser below.
Not in every region and city is the summer tropic cut alike by the horizon, but according to the
differences of the climata the excess of the segments differs. For those living further north
than us the summer tropic is cut into more unequal parts, and the limit is a region in which the
whole summer tropic comes to be above the earth. For those living further south than us it is cut
into ever more equal parts, and the limit is a region lying south of us in which the summer
tropic is bisected by the horizon."
Stated: at a latitude `0 < φ < π/2 - ε` the summer tropic has a positive part below and a greater
part above; northward (from the equator up to `π/2 - ε`) the part above strictly grows and the
part below strictly shrinks; at `φ = π/2 - ε` nothing of it is below; at `φ = 0` it is bisected. -/
def c05 : Prop := ∀ ε : ℝ, 0 < ε → ε < π / 2 →
  (∀ φ, 0 < φ → φ < π / 2 - ε → 0 < night φ ε ∧ night φ ε < day φ ε) ∧
  (∀ φ1 φ2, 0 ≤ φ1 → φ1 < φ2 → φ2 ≤ π / 2 - ε →
    day φ1 ε < day φ2 ε ∧ night φ2 ε < night φ1 ε) ∧
  night (π / 2 - ε) ε = 0 ∧
  day 0 ε = night 0 ε

theorem c05_true : c05 := by
  intro ε h0 h1
  have hp := pi_pos
  have hte : 0 < tan ε := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ hφ0 hφ
    have hcφ := cosφ_pos hφ0.le hφ h0
    refine ⟨?_, day_gt (mul_pos (sin_pos_of_pos_of_lt_pi hφ0 (by linarith)) hse)
      (mul_pos hcφ hce).le⟩
    rw [nightT hcφ hce]
    have b := tb h0 h1 hφ0.le hφ (by linarith) le_rfl
    apply IsOpen.measure_pos volume (isOpen_lt continuous_const cosA_cont)
    exact ⟨((0 : ℝ) : Circ), by simp only [Set.mem_setOf_eq, cosA_coe, cos_zero]; linarith [b.2]⟩
  · intro φ1 φ2 h10 h12 h2
    have c1 := cosφ_pos h10 (show φ1 < π / 2 - ε by linarith) h0
    have c2 : 0 < cos φ2 := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have ht := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) h12
    have t2 := tan_pos_of_pos_of_lt_pi_div_two (show 0 < φ2 by linarith) (by linarith)
    have b1 := tb h0 h1 h10 (show φ1 < π / 2 - ε by linarith) (by linarith) le_rfl
    have m := mul_lt_mul_of_pos_right ht hte
    constructor
    · rw [dayT c1 hce, dayT c2 hce]
      apply L3
      · linarith
      · nlinarith
      · linarith [b1.2]
    · rw [nightT c1 hce, nightT c2 hce]
      apply L3
      · linarith
      · linarith [b1.2]
      · nlinarith
  · unfold night B
    rw [sin_pi_div_two_sub, cos_pi_div_two_sub]
    apply measure_mono_null (t := ∅) _ measure_empty
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have := (cosA_bd x).1
    nlinarith [mul_pos hse hce]
  · unfold day night; rw [sin_zero, zero_mul, B_eq, neg_zero]

/-- geminus-introduction-to-the-phenomena-5-26. "The equator is bisected by the horizon over the
whole inhabited world, so that a semicircle is cut off above the earth and a semicircle below;
for which reason the equinoxes occur on this circle." -/
def c06 : Prop := ∀ φ : ℝ, day φ 0 = night φ 0

theorem c06_true : c06 := by
  intro φ; unfold day night; rw [sin_zero, mul_zero, B_eq, neg_zero]

/-- geminus-introduction-to-the-phenomena-5-27. "The winter tropic is cut by the horizon so that
the lesser segment is above the earth, the greater below. The inequality of the segments has in
all the climata the same variation as on the summer tropic; for the alternate segments of the
tropic circles are always equal to one another. For which reason the longest day is equal to the
longest night, and the shortest day to the shortest night."
Stated: at a latitude `0 < φ < π/2 - ε` the winter tropic has less above than below; at every
latitude the arc of the summer tropic above equals the arc of the winter tropic below, and the arc
of the summer tropic below equals the arc of the winter tropic above; and at every latitude the
longest day of the year equals the longest night and the shortest day the shortest night (the
sun's days and nights being the arcs of the parallels of its declinations). -/
def c07 : Prop := ∀ ε : ℝ, 0 < ε → ε < π / 2 →
  (∀ φ, 0 < φ → φ < π / 2 - ε → day φ (-ε) < night φ (-ε)) ∧
  (∀ φ : ℝ, day φ ε = night φ (-ε) ∧ night φ ε = day φ (-ε)) ∧
  (∀ φ : ℝ, (⨆ l, day φ (decl ε l)) = (⨆ l, night φ (decl ε l)) ∧
    (⨅ l, day φ (decl ε l)) = (⨅ l, night φ (decl ε l)))

theorem c07_true : c07 := by
  intro ε h0 h1
  have hp := pi_pos
  refine ⟨fun φ hφ0 hφ => ?_, fun φ => ⟨?_, ?_⟩, fun φ => ?_⟩
  rotate_left 3
  · have hr : Set.range (fun l => day φ (decl ε l)) = Set.range (fun l => night φ (decl ε l)) := by
      ext x; constructor
      · rintro ⟨l, rfl⟩; exact ⟨l + π, by simp only [decl_add_pi, night_neg]⟩
      · rintro ⟨l, rfl⟩; exact ⟨l + π, by simp only [decl_add_pi, day_neg]⟩
    exact ⟨by rw [← sSup_range, ← sSup_range, hr], by rw [← sInf_range, ← sInf_range, hr]⟩
  · apply day_lt
    · rw [sin_neg, mul_neg]
      have := mul_pos (sin_pos_of_pos_of_lt_pi hφ0 (by linarith))
        (sin_pos_of_pos_of_lt_pi h0 (by linarith))
      linarith
    · rw [cos_neg]
      exact (mul_pos (cosφ_pos hφ0.le hφ h0) (cos_pos_of_mem_Ioo ⟨by linarith, h1⟩)).le
  · unfold day night; rw [sin_neg, cos_neg, B_eq, mul_neg, neg_neg]
  · unfold day night; rw [sin_neg, cos_neg, B_eq, mul_neg]

/-- geminus-introduction-to-the-phenomena-5-30-36. "For some the circles are greater, for others
less: the tropics and the equator are equal in magnitude over the whole inhabited world, but the
arctic circles change in magnitude. For those living to the north the arctic circles become
greater ... For those still further north the summer tropic at some point becomes arctic, so that
the two circles coincide ... For more northerly places the arctic circles become greater than the
summer tropic. The limit is a region lying to the north in which the pole is at the zenith, and
the arctic circle takes the place of the horizon and coincides with it, and takes the same
magnitude as the equator, so that the three circles, arctic, equator and horizon, have the same
position. Again, for those living south of us the poles are lower and the arctic circles smaller.
The limit is a region to the south, called 'under the equator', in which the poles are on the
horizon and the arctic circles are abolished altogether, so that instead of five parallels there
are three, the tropics and the equator."
(The tropics and the equator do not depend on the latitude in the model, so their constancy is
not a separate clause.) -/
def c08 : Prop := ∀ ε : ℝ, 0 < ε → ε < π / 2 →
  (∀ φ1 φ2, 0 ≤ φ1 → φ1 < φ2 → φ2 ≤ π / 2 → radius (π / 2 - φ1) < radius (π / 2 - φ2)) ∧
  parallel (π / 2 - (π / 2 - ε)) = parallel ε ∧
  (∀ φ, π / 2 - ε < φ → φ ≤ π / 2 → radius ε < radius (π / 2 - φ)) ∧
  (zenith (π / 2) = NP ∧ parallel (π / 2 - π / 2) = horizon (π / 2) ∧
    parallel (π / 2 - π / 2) = parallel 0 ∧ radius (π / 2 - π / 2) = radius 0) ∧
  (alt (zenith 0) NP = 0 ∧ alt (zenith 0) SP = 0 ∧ radius (π / 2 - 0) = 0)

theorem c08_true : c08 := by
  intro ε h0 h1
  have hp := pi_pos
  refine ⟨?_, by rw [sub_sub_cancel], ?_, ⟨?_, ?_, by rw [sub_self], by rw [sub_self]⟩, ?_⟩
  · intro φ1 φ2 a b c
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  · intro φ a b
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  · simp [zenith, NP]
  · ext p; simp [parallel, horizon, alt, zenith]
  · refine ⟨by simp [alt, zenith, NP], by simp [alt, zenith, SP], by simp [radius]⟩

/-- geminus-introduction-to-the-phenomena-5-40. "For those living further north than us it at
some point comes about that first is the summer tropic, second the arctic, third the equator,
fourth the antarctic, fifth the winter tropic. For where the arctic circle becomes greater than
the summer tropic, this order must hold."
Stated: at a latitude `0 < φ < π/2` where the arctic circle is greater than the summer tropic, the
declinations, from north to south, are summer tropic > arctic > equator > antarctic > winter
tropic. -/
def c09 : Prop := ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → 0 < φ → φ < π / 2 →
  radius ε < radius (π / 2 - φ) →
  π / 2 - φ < ε ∧ 0 < π / 2 - φ ∧ -(π / 2 - φ) < 0 ∧ -ε < -(π / 2 - φ)

theorem c09_true : c09 := by
  intro ε φ h0 h1 hφ0 hφ h
  have hp := pi_pos
  have : π / 2 - φ < ε := by
    by_contra hc; push_neg at hc
    have := cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) hc
    simp only [radius] at h; linarith
  refine ⟨this, by linarith, by linarith, by linarith⟩

/-- geminus-introduction-to-the-phenomena-5-44. "With them [under the equator] all the parallels
become equators; for with them there is always equinox, since all the parallel circles are
bisected by the horizon." -/
def c10 : Prop := ∀ δ : ℝ, day 0 δ = night 0 δ

theorem c10_true : c10 := by
  intro δ; unfold day night; rw [sin_zero, zero_mul, B_eq, neg_zero]

/-- geminus-introduction-to-the-phenomena-5-47-48. "Not in every region and city do the circles
have the same distances from one another. The tropics have the same distance from the equator in
every clima, but the tropics do not have the same distance from the arctic circles at all
horizons: for some they are less apart, for others more. Likewise the arctic circles do not have
an equal distance from the poles in every clima, but for some less, for others more."
(The distance of the tropics from the equator is `ε` by the model, at every latitude.) -/
def c11 : Prop := ∀ ε : ℝ, 0 < ε → ε < π / 2 →
  (∃ φ1 φ2, 0 < φ1 ∧ φ1 < π / 2 - ε ∧ 0 < φ2 ∧ φ2 < π / 2 - ε ∧
    (π / 2 - φ1) - ε ≠ (π / 2 - φ2) - ε) ∧
  (∃ φ1 φ2, 0 < φ1 ∧ φ1 < π / 2 ∧ 0 < φ2 ∧ φ2 < π / 2 ∧
    π / 2 - (π / 2 - φ1) ≠ π / 2 - (π / 2 - φ2))

theorem c11_true : c11 := by
  intro ε h0 h1
  have hp := pi_pos
  refine ⟨⟨(π / 2 - ε) / 2, (π / 2 - ε) / 4, by linarith, by linarith, by linarith, by linarith,
    fun h => by linarith⟩, ⟨π / 4, π / 8, by linarith, by linarith, by linarith, by linarith,
    fun h => by linarith⟩⟩

/-- geminus-introduction-to-the-phenomena-5-50. "For the other circles are seen whole in the
revolution of the cosmos, but of the colures some parts are unseen, those cut off below the
horizon by the antarctic circle. These circles are drawn through the tropical and equinoctial
points and divide the circle through the middle of the signs into four equal parts."
Stated: the colures pass through the poles and through the tropical, resp. equinoctial, points;
the points of the ecliptic on them are exactly the longitudes `0, π/2, π, 3π/2` (four equal
quarters); at a latitude `0 < φ ≤ π/2` each colure has a point never above the horizon; and at
our latitudes (`0 < φ < π/2 - ε`) every point of the equator, the tropics, the arctic circle and
the ecliptic comes onto or above the horizon in the revolution (those circles are seen whole). -/
def c12 : Prop := ∀ ε : ℝ, 0 < ε → ε < π / 2 →
  (NP ∈ colureSol ∧ SP ∈ colureSol ∧ NP ∈ colureEq ∧ SP ∈ colureEq) ∧
  (ecl ε (π / 2) ∈ colureSol ∧ ecl ε (3 * π / 2) ∈ colureSol ∧
    ecl ε 0 ∈ colureEq ∧ ecl ε π ∈ colureEq) ∧
  {l | l ∈ Set.Ico 0 (2 * π) ∧ ecl ε l ∈ colureSol ∪ colureEq} = {0, π / 2, π, 3 * π / 2} ∧
  (∀ φ, 0 < φ → φ ≤ π / 2 →
    (∃ p ∈ colureSol, ∀ t, alt (zenith φ) (rot t p) < 0) ∧
    (∃ p ∈ colureEq, ∀ t, alt (zenith φ) (rot t p) < 0)) ∧
  (∀ φ, 0 < φ → φ < π / 2 - ε → ∀ p, (p ∈ parallel 0 ∨ p ∈ parallel ε ∨ p ∈ parallel (-ε) ∨
      p ∈ parallel (π / 2 - φ) ∨ p ∈ Set.range (ecl ε)) → ∃ t, 0 ≤ alt (zenith φ) (rot t p))

theorem c12_true : c12 := by
  intro ε h0 h1
  have hp := pi_pos
  have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hSP : SP ∈ S := by simp [S, SP]
  have hNP : NP ∈ S := by simp [S, NP]
  refine ⟨⟨⟨hNP, rfl⟩, ⟨hSP, rfl⟩, ⟨hNP, rfl⟩, ⟨hSP, rfl⟩⟩,
    ⟨⟨ecl_S _ _, by simp [ecl]⟩, ⟨ecl_S _ _, by simp [ecl, cos_3pi2]⟩,
     ⟨ecl_S _ _, by simp [ecl]⟩, ⟨ecl_S _ _, by simp [ecl]⟩⟩, ?_, ?_, ?_⟩
  rotate_left 2
  · have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    intro φ hφ0 hφ p hp
    rcases hp with ⟨hS, hz⟩ | ⟨hS, hz⟩ | ⟨hS, hz⟩ | ⟨hS, hz⟩ | ⟨l, rfl⟩
    · exact seen_whole h0 h1 hφ0 hφ hS (by rw [hz, sin_zero]; linarith)
    · exact seen_whole h0 h1 hφ0 hφ hS (by rw [hz]; linarith)
    · exact seen_whole h0 h1 hφ0 hφ hS (by rw [hz, sin_neg])
    · have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      exact seen_whole h0 h1 hφ0 hφ hS (by rw [hz, sin_pi_div_two_sub]; linarith)
    · refine seen_whole h0 h1 hφ0 hφ (ecl_S ε l) ?_
      show -sin ε ≤ sin ε * sin l
      nlinarith [neg_one_le_sin l, sin_le_one l]
  · ext l
    simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, colureSol, colureEq, ecl]
    constructor
    · rintro ⟨⟨a, b⟩, (⟨_, hc⟩ | ⟨_, hs⟩)⟩
      · rcases cos_zero_Ico a b hc with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
      · have : sin l = 0 := by
          rcases mul_eq_zero.mp hs with h | h
          · exact absurd h hce.ne'
          · exact h
        rcases sin_zero_Ico a b this with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨le_rfl, by linarith⟩, Or.inr ⟨ecl_S ε 0, by simp⟩⟩
      · exact ⟨⟨by linarith, by linarith⟩, Or.inl ⟨ecl_S ε _, by simp⟩⟩
      · exact ⟨⟨by linarith, by linarith⟩, Or.inr ⟨ecl_S ε _, by simp⟩⟩
      · exact ⟨⟨by linarith, by linarith⟩, Or.inl ⟨ecl_S ε _, cos_3pi2⟩⟩
  · intro φ hφ0 hφ
    have hs := sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
    refine ⟨⟨SP, ⟨hSP, rfl⟩, fun t => ?_⟩, ⟨SP, ⟨hSP, rfl⟩, fun t => ?_⟩⟩ <;>
      simp only [alt, zenith, rot, SP] <;> nlinarith

/-- geminus-introduction-to-the-phenomena-5-52. "This [the circle through the middle of the
signs] touches two equal and parallel circles, the summer tropic at the first degree of Cancer
and the winter tropic at the first degree of Capricorn; and it bisects the equator at the first
degree of Aries and the first degree of Libra."
Stated: the tropics have equal radii; the ecliptic lies between them and meets the summer tropic
only at longitude `π/2` (Cancer 1), the winter tropic only at `3π/2` (Capricorn 1), and the
equator only at `0` and `π` (Aries 1, Libra 1), which are diametrically opposite. -/
def c13 : Prop := ∀ ε : ℝ, 0 < ε → ε < π / 2 →
  radius ε = radius (-ε) ∧
  (∀ l, (ecl ε l).2.2 ≤ sin ε ∧ sin (-ε) ≤ (ecl ε l).2.2) ∧
  {l | l ∈ Set.Ico 0 (2 * π) ∧ ecl ε l ∈ parallel ε} = {π / 2} ∧
  {l | l ∈ Set.Ico 0 (2 * π) ∧ ecl ε l ∈ parallel (-ε)} = {3 * π / 2} ∧
  {l | l ∈ Set.Ico 0 (2 * π) ∧ ecl ε l ∈ parallel 0} = {0, π} ∧
  ecl ε π = -ecl ε 0

theorem c13_true : c13 := by
  intro ε h0 h1
  have hp := pi_pos
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have cz : ∀ l, sin l = 1 ∨ sin l = -1 → cos l = 0 := by
    intro l h
    have := sin_sq_add_cos_sq l
    rcases h with h | h <;> rw [h] at this <;> nlinarith [sq_nonneg (cos l)]
  refine ⟨by simp [radius], fun l => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ecl, sin_neg]
    have := neg_one_le_sin l; have := sin_le_one l
    constructor <;> nlinarith
  · ext l
    simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_singleton_iff, parallel, ecl]
    constructor
    · rintro ⟨⟨a, b⟩, _, h⟩
      have h' : sin l = 1 := by
        have := mul_left_cancel₀ hse.ne' (show sin ε * sin l = sin ε * 1 by linarith)
        exact this
      rcases cos_zero_Ico a b (cz l (Or.inl h')) with h | h
      · exact h
      · rw [h, sin_3pi2] at h'; norm_num at h'
    · rintro rfl
      exact ⟨⟨by linarith, by linarith⟩, ecl_S ε _, by simp⟩
  · ext l
    simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_singleton_iff, parallel, ecl, sin_neg]
    constructor
    · rintro ⟨⟨a, b⟩, _, h⟩
      have h' : sin l = -1 := by
        have := mul_left_cancel₀ hse.ne' (show sin ε * sin l = sin ε * (-1) by linarith)
        exact this
      rcases cos_zero_Ico a b (cz l (Or.inr h')) with h | h
      · rw [h, sin_pi_div_two] at h'; norm_num at h'
      · exact h
    · rintro rfl
      exact ⟨⟨by linarith, by linarith⟩, ecl_S ε _, by rw [sin_3pi2]; ring⟩
  · ext l
    simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_insert_iff, Set.mem_singleton_iff,
      parallel, ecl, sin_zero]
    constructor
    · rintro ⟨⟨a, b⟩, _, h⟩
      have h' : sin l = 0 := by
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h hse.ne'
        · exact h
      exact sin_zero_Ico a b h'
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, by linarith⟩, ecl_S ε _, by simp⟩
      · exact ⟨⟨by linarith, by linarith⟩, ecl_S ε _, by simp⟩
  · simp [ecl]

/-- geminus-introduction-to-the-phenomena-5-60. "For those living on the same parallel, even if
they are ten thousand stades apart, the horizon is different, but the clima is the same and all
the phenomena similar. The beginnings and ends of the days, however, will not be at the same time
for all who live on the same parallel."
Stated for places at the same latitude `|φ| < π/2`: two whose longitudes differ by
`0 < |ψ₂-ψ₁| < π` (ten thousand stades is far less than half a parallel) have different horizons,
and the turning of the sky through the angle `ψ₂ - ψ₁` (a nonzero time) carries the first horizon
exactly onto the second, so that each sees what the other sees, later or earlier by that turning;
and at two places of different longitude nothing rises (begins its day) or sets (ends it) at the
same moment. -/
def c14 : Prop := ∀ φ : ℝ, -(π / 2) < φ → φ < π / 2 →
  (∀ ψ1 ψ2 : ℝ, 0 < |ψ2 - ψ1| → |ψ2 - ψ1| < π →
    horizonL φ ψ1 ≠ horizonL φ ψ2 ∧
    (∀ p, p ∈ horizonL φ ψ1 ↔ rot (ψ2 - ψ1) p ∈ horizonL φ ψ2)) ∧
  (∀ ψ1 ψ2 : ℝ, (ψ1 : Real.Angle) ≠ ψ2 → ∀ p t,
    (risesL φ ψ1 p t → ¬ risesL φ ψ2 p t) ∧ (setsL φ ψ1 p t → ¬ setsL φ ψ2 p t))

lemma Ha.sin_ne_of_abs {d : ℝ} (h0 : 0 < |d|) (h1 : |d| < π) : sin d ≠ 0 := by
  rcases lt_or_gt_of_ne (abs_pos.mp h0) with h | h
  · rw [abs_of_neg h] at h1
    have := sin_pos_of_pos_of_lt_pi (x := -d) (by linarith) h1
    rw [sin_neg] at this; linarith
  · rw [abs_of_pos h] at h1
    exact (sin_pos_of_pos_of_lt_pi h h1).ne'

theorem c14_true : c14 := by
  intro φ hφ0 hφ1
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨hφ0, hφ1⟩
  refine ⟨fun ψ1 ψ2 hd0 hd1 => ?_, fun ψ1 ψ2 hne p t => ⟨?_, ?_⟩⟩
  rotate_left
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    exact hne (same_frame hc _ a1 a2 (mul_pos_of_neg_of_neg b1 b2))
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    exact hne (same_frame hc _ a1 a2 (mul_pos b1 b2))
  have hs := sin_ne_of_abs hd0 hd1
  constructor
  · intro h
    have hp : ((-sin ψ1, cos ψ1, 0) : P3) ∈ horizonL φ ψ1 := by
      refine ⟨?_, ?_⟩
      · simp only [S, Set.mem_setOf_eq]; nlinarith [sin_sq_add_cos_sq ψ1]
      · simp only [alt, zenithL]; ring
    rw [h] at hp
    have h2 := hp.2
    simp only [alt, zenithL] at h2
    have : cos φ * sin (ψ2 - ψ1) = 0 := by rw [sin_sub]; linarith
    exact mul_ne_zero hc.ne' hs this
  · intro p
    set θ := ψ2 - ψ1 with hθ
    have e : ψ2 = ψ1 + θ := by rw [hθ]; ring
    have key : alt (zenithL φ ψ2) (rot θ p) = alt (zenithL φ ψ1) p := by
      rw [e]
      simp only [alt, zenithL, rot, cos_add, sin_add]
      linear_combination (cos φ * (cos ψ1 * p.1 + sin ψ1 * p.2.1)) * sin_sq_add_cos_sq θ
    have keyS : rot θ p ∈ S ↔ p ∈ S := by
      simp only [S, rot, Set.mem_setOf_eq]
      constructor <;> intro h
      · linear_combination h - (p.1 ^ 2 + p.2.1 ^ 2) * sin_sq_add_cos_sq θ
      · linear_combination h + (p.1 ^ 2 + p.2.1 ^ 2) * sin_sq_add_cos_sq θ
    simp only [horizonL, Set.mem_setOf_eq, key, keyS]

/-- geminus-introduction-to-the-phenomena-5-67 (with 5.66). "Not in every region and city is the
meridian the same ... in the exactness of reasoning, with any passage at all toward the east or
toward the west another meridian arises. For in a passage toward the north or toward the south,
even if ten thousand stades lie between, the meridian stays the same, but in a passage from east
to west there are differences of meridians."
Stated: the meridian (great circle through the poles and the zenith) of a place does not change
with latitude (away from the poles), and two places whose longitudes differ by `0 < |ψ₂-ψ₁| < π`
have different meridians. (The 400 stades "to perception" of 5.66 is physical and unstated.) -/
def c15 : Prop :=
  (∀ φ1 φ2 ψ : ℝ, -(π / 2) < φ1 → φ1 < π / 2 → -(π / 2) < φ2 → φ2 < π / 2 →
    meridian φ1 ψ = meridian φ2 ψ) ∧
  (∀ φ ψ1 ψ2 : ℝ, -(π / 2) < φ → φ < π / 2 → 0 < |ψ2 - ψ1| → |ψ2 - ψ1| < π →
    meridian φ ψ1 ≠ meridian φ ψ2)

theorem c15_true : c15 := by
  constructor
  · intro φ1 φ2 ψ a b c d
    have h1 : cos φ1 ≠ 0 := (cos_pos_of_mem_Ioo ⟨a, b⟩).ne'
    have h2 : cos φ2 ≠ 0 := (cos_pos_of_mem_Ioo ⟨c, d⟩).ne'
    ext p; simp [meridian, h1, h2]
  · intro φ ψ1 ψ2 a b hd0 hd1 h
    have hc : cos φ ≠ 0 := (cos_pos_of_mem_Ioo ⟨a, b⟩).ne'
    have hs := sin_ne_of_abs hd0 hd1
    have hp : ((cos ψ1, sin ψ1, 0) : P3) ∈ meridian φ ψ1 := by
      refine ⟨?_, ?_⟩
      · simp only [S, Set.mem_setOf_eq]; nlinarith [sin_sq_add_cos_sq ψ1]
      · simp only; ring
    rw [h] at hp
    have h2 := hp.2
    simp only at h2
    have : cos φ * sin (ψ2 - ψ1) = 0 := by rw [sin_sub]; linarith
    exact mul_ne_zero hc hs this

/-- geminus-introduction-to-the-phenomena-7-9-11. "The inclination of the zodiac being such, it
happens that the twelfths, though equal in magnitude, make their risings and settings in unequal
times. Those signs which rise while the zodiac is upright take a longer time ... those which rise
while the zodiac lies slanting to the horizon come up in a shorter time ..."
Stated: at every latitude where the whole zodiac rises and sets (`|φ| < π/2 - ε`), some two of the
twelve equal twelfths rise in unequal times, and some two set in unequal times. (The comparison by
uprightness is qualitative and left unstated.) -/
def c25 : Prop := ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| < π / 2 - ε →
  (∃ j < 12, ∃ k < 12, riseTime ε φ (tw j) (tw (j + 1)) ≠ riseTime ε φ (tw k) (tw (k + 1))) ∧
  (∃ j < 12, ∃ k < 12, setTime ε φ (tw j) (tw (j + 1)) ≠ setTime ε φ (tw k) (tw (k + 1)))

private lemma c25_rise06 {ε φ : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) (hφ : |φ| < π / 2 - ε)
    (hz : φ ≠ 0) : riseTime ε φ (tw 0) (tw 1) ≠ riseTime ε φ (tw 6) (tw 7) := by
  have hp := pi_pos
  have hφ' := abs_lt.mp hφ
  have tw0 : tw 0 = 0 := by simp [tw]
  have tw1 : tw 1 = π / 6 := by simp only [tw]; push_cast; ring
  have tw6 : tw 6 = tw 0 + π := by simp only [tw]; push_cast; ring
  have tw7 : tw 7 = tw 1 + π := by simp only [tw]; push_cast; ring
  rw [tw6, tw7]
  unfold riseTime
  rw [riseAngle_add_pi, riseAngle_add_pi]
  unfold riseAngle
  rw [tw0, decl_zero, tan_zero, mul_zero, neg_zero, arccos_zero]
  intro h
  have hH : arccos (-(tan φ * tan (decl ε (tw 1)))) = π / 2 := by linarith
  apply arccos_ne _ _ hH
  have hd := decl_bd ε (tw 1) h0 h1
  have hdpos : 0 < decl ε (tw 1) := by
    rw [tw1]; unfold decl
    apply arcsin_pos.mpr
    exact mul_pos (sin_pos_of_pos_of_lt_pi h0 (by linarith))
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have htd := tan_pos_of_pos_of_lt_pi_div_two hdpos (by linarith [hd.2])
  have htφ : tan φ ≠ 0 := by
    rcases lt_or_gt_of_ne hz with h | h
    · exact (tan_neg_of_neg_of_pi_div_two_lt h (by linarith)).ne
    · exact (tan_pos_of_pos_of_lt_pi_div_two h (by linarith)).ne'
  exact neg_ne_zero.mpr (mul_ne_zero htφ htd.ne')

private lemma c25_rise {ε φ : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) (hφ : |φ| < π / 2 - ε) :
    ∃ j < 12, ∃ k < 12, riseTime ε φ (tw j) (tw (j + 1)) ≠ riseTime ε φ (tw k) (tw (k + 1)) := by
  have hp := pi_pos
  have hφ' := abs_lt.mp hφ
  have tw0 : tw 0 = 0 := by simp [tw]
  have tw1 : tw 1 = π / 6 := by simp only [tw]; push_cast; ring
  by_cases hz : φ = 0
  · subst hz
    have rt : ∀ a b, riseTime ε 0 a b = RA ε b - RA ε a := by
      intro a b; simp only [riseTime, riseAngle, tan_zero, zero_mul, neg_zero, arccos_zero]; ring
    by_contra hc
    push_neg at hc
    have e1 := hc 0 (by norm_num) 1 (by norm_num)
    have e2 := hc 0 (by norm_num) 2 (by norm_num)
    rw [rt, rt] at e1 e2
    have tw3 : tw (2 + 1) = π / 2 := by simp only [tw]; push_cast; ring
    rw [tw3, RA_pi2] at e2
    simp only [zero_add] at e1 e2
    rw [tw0, RA_zero] at e1 e2
    have hR : RA ε (tw 1) = π / 6 := by linarith
    rw [tw1] at hR
    unfold RA at hR
    have ha : arctan ((1 - cos ε) * sin (π / 6) * cos (π / 6) /
        (cos (π / 6) ^ 2 + cos ε * sin (π / 6) ^ 2)) = 0 := by linarith
    rw [arctan_eq_zero_iff] at ha
    have hc1 : cos ε < 1 := by
      have := cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl (by linarith) h0
      rwa [cos_zero] at this
    have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have s6 : 0 < sin (π / 6) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have c6 : 0 < cos (π / 6) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have : 0 < (1 - cos ε) * sin (π / 6) * cos (π / 6) /
        (cos (π / 6) ^ 2 + cos ε * sin (π / 6) ^ 2) := by
      apply div_pos
      · exact mul_pos (mul_pos (by linarith) s6) c6
      · positivity
    linarith
  · exact ⟨0, by norm_num, 6, by norm_num, c25_rise06 h0 h1 hφ hz⟩

theorem c25_true : c25 := by
  intro ε φ h0 h1 hφ
  refine ⟨c25_rise h0 h1 hφ, ?_⟩
  have sr : ∀ a b, setTime ε φ a b = riseTime ε φ (a + π) (b + π) := by
    intro a b; simp only [setTime, riseTime, setAngle_eq]
  by_cases hz : φ = 0
  · subst hz
    obtain ⟨j, hj, k, hk, h⟩ := c25_rise h0 h1 hφ
    refine ⟨j, hj, k, hk, ?_⟩
    have e : ∀ a b, setTime ε 0 a b = riseTime ε 0 a b := by
      intro a b
      simp only [setTime, setAngle, riseTime, riseAngle, tan_zero, zero_mul, neg_zero, arccos_zero]
      ring
    rwa [e, e]
  · refine ⟨0, by norm_num, 6, by norm_num, ?_⟩
    show setTime ε φ (tw 0) (tw 1) ≠ setTime ε φ (tw 6) (tw 7)
    have e0 : tw 6 = tw 0 + π := by simp only [tw]; push_cast; ring
    have e1 : tw 7 = tw 1 + π := by simp only [tw]; push_cast; ring
    have H := c25_rise06 h0 h1 hφ hz
    rw [sr, sr, e0, e1]
    unfold riseTime at H ⊢
    rw [riseAngle_add_two_pi, riseAngle_add_two_pi]
    rw [e0, e1] at H
    intro h; apply H; linarith

/-- geminus-introduction-to-the-phenomena-6-3-4. "For which reason not every night-and-day taken
together is equal to every night-and-day taken together; to perception the magnitudes are equal,
but in the exactness of reasoning there is a small and imperceptible variation. For the
revolutions of the cosmos are of equal time, but the risings of the arcs which the sun passes over
in the revolution of the cosmos are not of equal time."
Stated (the mathematical ground): at every latitude where the whole zodiac rises and sets, for
every length `d` of the sun's daily arc (any `0 < d < π/6`, less than a sign) there are arcs of the
ecliptic of that length that rise in unequal times. (The lengths of actual days, and their
imperceptible difference, are physical and unstated.) -/
def c16 : Prop := ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| < π / 2 - ε →
  ∀ d, 0 < d → d < π / 6 → ∃ l1 l2 : ℝ, riseTime ε φ l1 (l1 + d) ≠ riseTime ε φ l2 (l2 + d)

theorem c16_true : c16 := by
  intro ε φ h0 h1 hφ d hd0 hd1
  have hp := pi_pos
  have hφ' := abs_lt.mp hφ
  by_cases hz : φ = 0
  · subst hz
    have rt : ∀ a b, riseTime ε 0 a b = RA ε b - RA ε a := by
      intro a b; simp only [riseTime, riseAngle, tan_zero, zero_mul, neg_zero, arccos_zero]; ring
    refine ⟨0, π / 2 - d, ?_⟩
    rw [rt, rt, show π / 2 - d + d = π / 2 by ring, RA_pi2, zero_add, RA_zero]
    have hc1 : cos ε < 1 := by
      have := cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl (by linarith) h0
      rwa [cos_zero] at this
    have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have X : ∀ x, 0 < x → x < π / 2 →
        0 < arctan ((1 - cos ε) * sin x * cos x / (cos x ^ 2 + cos ε * sin x ^ 2)) := by
      intro x hx0 hx1
      have hcx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
      apply arctan_pos.2
      apply div_pos
      · exact mul_pos (mul_pos (by linarith) (sin_pos_of_pos_of_lt_pi hx0 (by linarith))) hcx
      · exact add_pos_of_pos_of_nonneg (pow_pos hcx 2) (mul_nonneg hce.le (sq_nonneg _))
    have a := X d hd0 (by linarith)
    have b := X (π / 2 - d) (by linarith) (by linarith)
    unfold RA
    intro h
    linarith
  · refine ⟨π / 2 + π, π / 2, ?_⟩
    intro h
    unfold riseTime at h
    rw [show π / 2 + π + d = (π / 2 + d) + π by ring, riseAngle_add_pi, riseAngle_add_pi] at h
    unfold riseAngle at h
    have hE : arccos (-(tan φ * tan (decl ε (π / 2 + d)))) =
        arccos (-(tan φ * tan (decl ε (π / 2)))) := by linarith
    have hsl : sin (π / 2 + d) < sin (π / 2) := by
      rw [add_comm, sin_add_pi_div_two, sin_pi_div_two]
      have := cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl (by linarith) hd0
      rwa [cos_zero] at this
    have hdl := decl_lt ε _ _ h0 h1 hsl
    have hb1 := decl_bd ε (π / 2 + d) h0 h1
    have hb2 := decl_bd ε (π / 2) h0 h1
    have ht := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) hdl
    have B : ∀ δ, -ε ≤ δ → δ ≤ ε → -1 < tan φ * tan δ ∧ tan φ * tan δ < 1 := by
      intro δ a b
      rcases le_or_gt 0 φ with hφ0 | hφ0
      · exact tb h0 h1 hφ0 (by linarith) a b
      · have := tb (φ := -φ) (δ := -δ) h0 h1 (by linarith) (by linarith) (by linarith)
          (by linarith)
        rw [tan_neg, tan_neg, neg_mul_neg] at this; exact this
    have e1 := B _ hb1.1 hb1.2
    have e2 := B _ hb2.1 hb2.2
    have hcE := congrArg cos hE
    rw [cos_arccos (x := -(tan φ * tan (decl ε (π / 2 + d)))) (by linarith) (by linarith),
      cos_arccos (x := -(tan φ * tan (decl ε (π / 2)))) (by linarith) (by linarith)] at hcE
    have htφ : tan φ ≠ 0 := by
      rcases lt_or_gt_of_ne hz with h | h
      · exact (tan_neg_of_neg_of_pi_div_two_lt h (by linarith)).ne
      · exact (tan_pos_of_pos_of_lt_pi_div_two h (by linarith)).ne'
    have : tan (decl ε (π / 2 + d)) = tan (decl ε (π / 2)) :=
      mul_left_cancel₀ htφ (by linarith)
    linarith

/-- geminus-introduction-to-the-phenomena-6-13-17. "As we go still further north the summer tropic
comes to be wholly above the earth, so that at the summer solstice the day there is of 24
equinoctial hours. For those living still further north ... a month-long day ... [corrupt].
The limit is a region furthest north in which the pole is at the zenith, and six signs of the
zodiac are cut off above the horizon and six below; the longest day there is six months long, and
likewise the night ..."
Stated: at a latitude `π/2 - ε < φ ≤ π/2` every point of the summer tropic is above the horizon;
further north (6.14, the scribe's words: a part of the zodiac is cut off above the horizon and the
day is a month long; where two signs are above, [a two-month] day) there is a latitude where the
ecliptic points never below the horizon are exactly the arc of one sign (a month of the sun's
course) about the summer solstice, and one where they are exactly the arc of two signs; at the
pole the horizon is the equator, the ecliptic points above the horizon are exactly the longitudes
in `(0, π)` (the six signs Aries to Virgo) and those below exactly `(π, 2π)`. (The durations, which
depend on the sun's motion, are not stated beyond the arcs.) -/
def c17 : Prop := ∀ ε : ℝ, 0 < ε → ε < π / 2 →
  (∀ φ, π / 2 - ε < φ → φ ≤ π / 2 → ∀ p ∈ parallel ε, 0 < alt (zenith φ) p) ∧
  {l | l ∈ Set.Ico 0 (2 * π) ∧ 0 < alt (zenith (π / 2)) (ecl ε l)} = Set.Ioo 0 π ∧
  {l | l ∈ Set.Ico 0 (2 * π) ∧ alt (zenith (π / 2)) (ecl ε l) < 0} = Set.Ioo π (2 * π) ∧
  (∃ φ, 0 < φ ∧ φ < π / 2 ∧
    {l | l ∈ Set.Ico 0 (2 * π) ∧ ∀ t, 0 ≤ alt (zenith φ) (rot t (ecl ε l))} =
      Set.Icc (π / 2 - π / 12) (π / 2 + π / 12)) ∧
  (∃ φ, 0 < φ ∧ φ < π / 2 ∧
    {l | l ∈ Set.Ico 0 (2 * π) ∧ ∀ t, 0 ≤ alt (zenith φ) (rot t (ecl ε l))} =
      Set.Icc (π / 2 - π / 6) (π / 2 + π / 6)) ∧
  horizon (π / 2) = parallel 0

theorem c17_true : c17 := by
  intro ε h0 h1
  have hp := pi_pos
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  refine ⟨?_, ?_, ?_, c17_arc h0 h1 (by positivity) (by linarith),
    c17_arc h0 h1 (by positivity) (by linarith), ?_⟩
  rotate_left 3
  · ext p
    simp [horizon, parallel, alt, zenith]
  · intro φ hφ0 hφ1 p ⟨hS, hz⟩
    simp only [S, Set.mem_setOf_eq] at hS
    simp only [alt, zenith]
    rw [hz] at hS ⊢
    have hcφ : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith, hφ1⟩
    have hp1 : -cos ε ≤ p.1 := by nlinarith [sin_sq_add_cos_sq ε, sq_nonneg p.2.1]
    have hneg : cos (φ + ε) < 0 := cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    rw [cos_add] at hneg
    nlinarith [mul_le_mul_of_nonneg_left hp1 hcφ]
  · ext l
    simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_Ioo, alt, zenith, ecl, cos_pi_div_two,
      sin_pi_div_two, zero_mul, zero_add, one_mul]
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      exact (sin_pos_Ico a b).mp (pos_of_mul_pos_right h hse.le)
    · rintro ⟨a, b⟩
      exact ⟨⟨a.le, by linarith⟩, mul_pos hse ((sin_pos_Ico a.le (by linarith)).mpr ⟨a, b⟩)⟩
  · ext l
    simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_Ioo, alt, zenith, ecl, cos_pi_div_two,
      sin_pi_div_two, zero_mul, zero_add, one_mul]
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      have : sin l < 0 := by
        by_contra hc; push_neg at hc; nlinarith
      exact (sin_neg_Ico a b).mp this
    · rintro ⟨a, b⟩
      have := (sin_neg_Ico (l := l) (by linarith) b).mpr ⟨a, b⟩
      exact ⟨⟨by linarith, b⟩, by nlinarith⟩

/-- geminus-introduction-to-the-phenomena-6-24-28. "For the inequality of the days arises from no
other cause than the elevation of the pole, which is called the inclination of the cosmos. For
through the elevation of the pole it happens that of the circles drawn from the equator to the
summer tropic the segments above the earth are greater and those below less, and of the circles
drawn from the equator to the winter tropic the segments above the earth are less and those below
greater. Where the poles fall on the horizon, the cause of the inequality of the days, the
inclination, being removed, there is reasonably always equinox with them. For the sun goes round
all the circles in equal time, the greater and the less ... so that the inequality of the days
arises not from the magnitudes of the circles but from the inequality of the segments."
Stated: with the pole elevated (`0 < φ < π/2`), parallels of declination in `(0, ε]` have more
above than below, those in `[-ε, 0)` less; with the poles on the horizon (`φ = 0`) every parallel
has equal parts above and below. (The equal time of revolution is built into the model.) -/
def c18 : Prop := ∀ ε : ℝ, 0 < ε → ε < π / 2 →
  (∀ φ δ, 0 < φ → φ < π / 2 → 0 < δ → δ ≤ ε → night φ δ < day φ δ) ∧
  (∀ φ δ, 0 < φ → φ < π / 2 → -ε ≤ δ → δ < 0 → day φ δ < night φ δ) ∧
  (∀ δ, day 0 δ = night 0 δ)

theorem c18_true : c18 := by
  intro ε h0 h1
  have hp := pi_pos
  refine ⟨fun φ δ a b c d => ?_, fun φ δ a b c d => ?_, c10_true⟩
  · exact day_gt (mul_pos (sin_pos_of_pos_of_lt_pi a (by linarith))
      (sin_pos_of_pos_of_lt_pi c (by linarith)))
      (mul_pos (cos_pos_of_mem_Ioo ⟨by linarith, b⟩) (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)).le
  · have hs : sin δ < 0 := by
      have := sin_pos_of_pos_of_lt_pi (x := -δ) (by linarith) (by linarith)
      rw [sin_neg] at this; linarith
    exact day_lt (mul_neg_of_pos_of_neg (sin_pos_of_pos_of_lt_pi a (by linarith)) hs)
      (mul_pos (cos_pos_of_mem_Ioo ⟨by linarith, b⟩) (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)).le

/-- geminus-introduction-to-the-phenomena-6-39. "The same account holds for the daily and the
nightly [arcs]: for always by as much as the day increases, by so much the night decreases."
Stated: at every latitude `-π/2 < φ < π/2`, for any two parallels the sun runs on (declinations
in `[-ε, ε]`), day + night is the same. -/
def c19 : Prop := ∀ ε : ℝ, 0 < ε → ε < π / 2 → ∀ φ, -(π / 2) < φ → φ < π / 2 →
  ∀ δ1 δ2, -ε ≤ δ1 → δ1 ≤ ε → -ε ≤ δ2 → δ2 ≤ ε →
  day φ δ1 + night φ δ1 = day φ δ2 + night φ δ2

theorem c19_true : c19 := by
  intro ε h0 h1 φ hφ0 hφ1 δ1 δ2 a b c d
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hφ1⟩
  unfold day night
  rw [sumAB _ _ (mul_pos hc (cosδ_pos h1 a b)), sumAB _ _ (mul_pos hc (cosδ_pos h1 c d))]

/-- geminus-introduction-to-the-phenomena-6-40-43. "The days become greater than the nights in six
signs, Aries, Taurus, Gemini, Cancer, Leo, Virgo, which is the semicircle of the zodiac from Aries
1 to Virgo 30; it is northern. Conversely the nights become greater than the days in the remaining
signs, Libra, Scorpius, Sagittarius, Capricorn, Aquarius, Pisces, which is again the semicircle
from Libra 1 to Pisces 30; it is southern. The increase of the days takes place from Capricorn 1
to Gemini 30, which is the semicircle from the winter solstice to the summer solstice; the
increase of the nights from Cancer 1 to Sagittarius 30, the semicircle from the summer solstice to
the winter solstice."
Stated at a latitude `0 < φ < π/2 - ε` (Capricorn 1 = `3π/2`, Gemini 30 = `5π/2 ≡ π/2`). -/
def c20 : Prop := ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → 0 < φ → φ < π / 2 - ε →
  (∀ l ∈ Set.Ioo 0 π, night φ (decl ε l) < day φ (decl ε l)) ∧
  (∀ l ∈ Set.Ioo π (2 * π), day φ (decl ε l) < night φ (decl ε l)) ∧
  (∀ l1 ∈ Set.Icc (3 * π / 2) (5 * π / 2), ∀ l2 ∈ Set.Icc (3 * π / 2) (5 * π / 2), l1 < l2 →
    day φ (decl ε l1) < day φ (decl ε l2)) ∧
  (∀ l1 ∈ Set.Icc (π / 2) (3 * π / 2), ∀ l2 ∈ Set.Icc (π / 2) (3 * π / 2), l1 < l2 →
    night φ (decl ε l1) < night φ (decl ε l2))

theorem c20_true : c20 := by
  intro ε φ h0 h1 hφ0 hφ
  have hp := pi_pos
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hcφ := cosφ_pos hφ0.le hφ h0
  have cpos : ∀ l, 0 ≤ cos φ * cos (decl ε l) := fun l =>
    (mul_pos hcφ (cosδ_pos h1 (decl_bd ε l h0 h1).1 (decl_bd ε l h0 h1).2)).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro l ⟨a, b⟩
    apply day_gt _ (cpos l)
    rw [sin_decl ε l h0 h1]
    exact mul_pos hsφ (mul_pos hse (sin_pos_of_pos_of_lt_pi a b))
  · rintro l ⟨a, b⟩
    apply day_lt _ (cpos l)
    rw [sin_decl ε l h0 h1]
    have := (sin_neg_Ico (l := l) (by linarith) b).mpr ⟨a, b⟩
    exact mul_neg_of_pos_of_neg hsφ (mul_neg_of_pos_of_neg hse this)
  · rintro l1 ⟨a1, b1⟩ l2 ⟨a2, b2⟩ h
    have hs : sin l1 < sin l2 := by
      have := sin_lt_sin_of_lt_of_le_pi_div_two (x := l1 - 2 * π) (y := l2 - 2 * π)
        (by linarith) (by linarith) (by linarith)
      rwa [sin_sub_two_pi, sin_sub_two_pi] at this
    exact day_mono h0 h1 hφ0 hφ (decl_bd ε l1 h0 h1).1 (decl_lt ε l1 l2 h0 h1 hs)
      (decl_bd ε l2 h0 h1).2
  · rintro l1 ⟨a1, b1⟩ l2 ⟨a2, b2⟩ h
    have hs : sin l2 < sin l1 := by
      have := sin_lt_sin_of_lt_of_le_pi_div_two (x := π - l2) (y := π - l1)
        (by linarith) (by linarith) (by linarith)
      rwa [sin_pi_sub, sin_pi_sub] at this
    exact night_anti h0 h1 hφ0 hφ (decl_bd ε l2 h0 h1).1 (decl_lt ε l2 l1 h0 h1 hs)
      (decl_bd ε l1 h0 h1).2

/-- geminus-introduction-to-the-phenomena-6-44. "Some supposed that the greatest days occur in
Cancer, since the summer solstice takes place in that sign, and the greatest nights in Capricorn,
since the winter solstice takes place in Capricorn, making an error like that about the
syzygies."
Stated (the view reported): at every latitude `0 < φ < π/2 - ε`, every point of Cancer has a day
as long as any, and every point of Capricorn a night as long as any. Refuted (as Geminus does in
6.45-48): the end of Cancer has a shorter day than its first degree. -/
def c21 : Prop := ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → 0 < φ → φ < π / 2 - ε →
  (∀ l ∈ zsign 3, ∀ m : ℝ, day φ (decl ε m) ≤ day φ (decl ε l)) ∧
  (∀ l ∈ zsign 9, ∀ m : ℝ, night φ (decl ε m) ≤ night φ (decl ε l))

theorem c21_false : ¬ c21 := by
  intro h
  have hp := pi_pos
  have h0 : (0 : ℝ) < π / 4 := by linarith
  have h1 : π / 4 < π / 2 := by linarith
  have hφ0 : (0 : ℝ) < π / 8 := by linarith
  have hφ : π / 8 < π / 2 - π / 4 := by linarith
  have H := (h (π / 4) (π / 8) h0 h1 hφ0 hφ).1 (tw 4)
    ⟨by simp only [tw]; push_cast; linarith, le_refl _⟩ (π / 2)
  have hs : sin (tw 4) < sin (π / 2) := by
    have e : tw 4 = π - π / 3 := by simp only [tw]; push_cast; ring
    rw [e, sin_pi_sub]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
  have := day_mono h0 h1 hφ0 hφ (decl_bd (π / 4) (tw 4) h0 h1).1
    (decl_lt (π / 4) _ _ h0 h1 hs) (decl_bd (π / 4) (π / 2) h0 h1).2
  exact absurd H (not_le.mpr this)

/-- geminus-introduction-to-the-phenomena-6-49-50. "In general, whichever of the signs are in
syzygy with one another, these signs contain equal days and nights. There will then be equal days
in Gemini and Cancer, Taurus and Leo, Aries and Virgo, Pisces and Libra, Aquarius and Scorpius,
Sagittarius and Capricorn."
With 6.45-48 (also cited): Cancer as a whole has the same distance from the summer tropical point
as Gemini, is contained by the same parallels, rises from the same place and sets into the same
place; so the days and nights in Gemini and Cancer are equal, and the tip of the gnomon's shadow
draws the same lines in them; Capricorn and Sagittarius have the same distance from the winter
tropical point and are contained by the same parallels.
Stated at every latitude: for the six pairs listed the days (arcs above the horizon) and nights in
the one sign are the same as in the other; Gemini and Cancer satisfy all of `syz`; Sagittarius and
Capricorn are reflections of one another about the winter solstice and occupy the same
declinations. -/
def c22 : Prop := ∀ ε : ℝ, 0 < ε → ε < π / 2 → ∀ φ : ℝ,
  (∀ ab ∈ pairs,
    (fun l => day φ (decl ε l)) '' zsign ab.1 = (fun l => day φ (decl ε l)) '' zsign ab.2 ∧
    (fun l => night φ (decl ε l)) '' zsign ab.1 = (fun l => night φ (decl ε l)) '' zsign ab.2) ∧
  syz ε φ 2 3 ∧
  ((∃ m : ℤ, (fun l => (2 * (m : ℝ) + 1) * π - l) '' zsign 9 = zsign 8) ∧
    decl ε '' zsign 9 = decl ε '' zsign 8)

theorem c22_true : c22 := by
  intro ε h0 h1 φ
  have H := (c02_true ε h0 h1).2
  have h23 : ((2 : ℕ), (3 : ℕ)) ∈ pairs := by simp [pairs]
  have h98 : ((9 : ℕ), (8 : ℕ)) ∈ pairs := by simp [pairs]
  exact ⟨fun ab hab => ⟨(H ab hab φ).2.2.2.2.1, (H ab hab φ).2.2.2.2.2.1⟩, H _ h23 φ,
    (H _ h98 φ).1, (H _ h98 φ).2.1⟩

/-- geminus-introduction-to-the-phenomena-7-1-3. "The cosmos being spherical and moving with a
circular motion from east to west, it happens that all the points on the sphere are carried on
parallel circles. From which it is evident that all the stars too make their motion on parallel
circles; and for this reason all the fixed stars rise from the same place and set into the same
place. Likewise the parallel circles rise from the same place and set into the same place."
Stated: the turning of the sky keeps every point of the sphere on the sphere and on its own
parallel, and after a whole revolution returns it to the same position; and at every latitude
`|φ| < π/2` every point rises always at the same place and sets always at the same place. -/
def c23 : Prop := ∀ p ∈ S,
  (∀ t : ℝ, rot t p ∈ S ∧ (rot t p).2.2 = p.2.2 ∧ rot (t + 2 * π) p = rot t p) ∧
  ∀ φ : ℝ, -(π / 2) < φ → φ < π / 2 → ∀ t t' : ℝ,
    (risesA φ p t → risesA φ p t' → rot t p = rot t' p) ∧
    (setsA φ p t → setsA φ p t' → rot t p = rot t' p)

theorem c23_true : c23 := by
  intro p hp
  refine ⟨fun t => ⟨?_, rfl, ?_⟩, fun φ hφ0 hφ1 t t' => ?_⟩
  · simp only [S, rot, Set.mem_setOf_eq] at *
    linear_combination hp + (p.1 ^ 2 + p.2.1 ^ 2) * sin_sq_add_cos_sq t
  · simp [rot, cos_add_two_pi, sin_add_two_pi]
  · have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨hφ0, hφ1⟩
    exact ⟨fun h1 h2 => same_place hc p t t' h1.1 h2.1 (mul_pos_of_neg_of_neg h1.2 h2.2),
      fun h1 h2 => same_place hc p t t' h1.1 h2.1 (mul_pos h1.2 h2.2)⟩

/-- geminus-introduction-to-the-phenomena-7-4-6. "The circle of the signs, being oblique in its
position to the parallels, does not have all its parts rising from the same place and setting into
the same place ... for the zodiac makes its risings and settings over a breadth. The breadth of
its rising is that from where the first degree of Cancer rises to where the first degree of
Capricorn comes up; for as great as is the arc of the horizon between these degrees, so great is
the passage in breadth on the horizon of the zodiac."
Stated at a latitude `0 ≤ φ < π/2 - ε`: the rising places of the ecliptic points fill exactly the
arc of the horizon between the rising place of Capricorn 1 and that of Cancer 1, and these two
differ. -/
def c24 : Prop := ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → 0 ≤ φ → φ < π / 2 - ε →
  Set.range (fun l => riseAmp φ (decl ε l)) =
    Set.Icc (riseAmp φ (decl ε (3 * π / 2))) (riseAmp φ (decl ε (π / 2))) ∧
  riseAmp φ (decl ε (3 * π / 2)) < riseAmp φ (decl ε (π / 2))

theorem c24_true : c24 := by
  intro ε φ h0 h1 hφ0 hφ
  have hp := pi_pos
  have hcφ := cosφ_pos hφ0 hφ h0
  have hse : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hlt : sin ε < cos φ := by
    have := cos_lt_cos_of_nonneg_of_le_pi hφ0 (by linarith) hφ
    rwa [cos_pi_div_two_sub] at this
  set k := sin ε / cos φ with hk
  have k0 : 0 < k := div_pos hse hcφ
  have k1 : k < 1 := (div_lt_one hcφ).mpr hlt
  have ra : ∀ l, riseAmp φ (decl ε l) = arcsin (k * sin l) := by
    intro l; unfold riseAmp; rw [sin_decl ε l h0 h1, hk]; congr 1; ring
  rw [ra, ra, sin_3pi2, sin_pi_div_two, mul_one, mul_neg_one]
  have hsk : sin (arcsin k) = k := sin_arcsin (by linarith) k1.le
  have hsk' : sin (arcsin (-k)) = -k := sin_arcsin (by linarith) (by linarith)
  refine ⟨?_, arcsin_lt_arcsin (by linarith) (by linarith) k1.le⟩
  ext y
  simp only [Set.mem_range, Set.mem_Icc]
  constructor
  · rintro ⟨l, rfl⟩
    rw [ra]
    have := neg_one_le_sin l; have := sin_le_one l
    exact ⟨monotone_arcsin (by nlinarith), monotone_arcsin (by nlinarith)⟩
  · rintro ⟨a, b⟩
    have y1 : -(π / 2) ≤ y := le_trans (neg_pi_div_two_le_arcsin _) a
    have y2 : y ≤ π / 2 := le_trans b (arcsin_le_pi_div_two _)
    have u1 : sin y ≤ k := by
      have := sin_le_sin_of_le_of_le_pi_div_two y1 (arcsin_le_pi_div_two _) b
      rwa [hsk] at this
    have u2 : -k ≤ sin y := by
      have := sin_le_sin_of_le_of_le_pi_div_two (neg_pi_div_two_le_arcsin _) y2 a
      rwa [hsk'] at this
    have w1 : -1 ≤ sin y / k := by rw [le_div_iff₀ k0]; linarith
    have w2 : sin y / k ≤ 1 := by rw [div_le_iff₀ k0]; linarith
    refine ⟨arcsin (sin y / k), ?_⟩
    rw [ra, sin_arcsin w1 w2, mul_div_cancel₀ _ k0.ne', arcsin_sin y1 y2]

/-- geminus-introduction-to-the-phenomena-16-13-18. "Of those dwelling on the earth, for all who
dwell on the same parallel the same phenomena occur at their dwellings: the magnitudes of the days
are equal, the magnitudes of the eclipses alike, and the drawings of the sundials the same ... The
beginnings and the ends of the days, however, do not happen for all at once, but for some earlier,
for others later ... For those dwelling on the same meridian ... once a greater distance is passed
toward the north or the south another inclination arises, so that all the phenomena become
different: the magnitudes of the days and of the eclipses and the drawings of the sundials differ
...; but the middles of the days and the middles of the nights happen at once for all who dwell on
the same meridian."
Stated at latitudes `|φ| < π/2`: places on the same parallel have, for every position of the sun,
the same day (arc of its parallel above the horizon) and the same sundial line (in each place's
own frame), and at two places of different longitude the sun never rises, or sets, at the same
moment; two places on the same meridian at different latitudes have, for some position of the sun
on the ecliptic, different days and, for some, different sundial lines, while the sun is at its
highest (midday), or lowest (midnight), at the same moments for both. (The eclipse sizes, the
400-stade tolerances and the hours of the example are physical or illustrative and unstated.) -/
def c48 : Prop := ∀ ε : ℝ, 0 < ε → ε < π / 2 → ∀ φ : ℝ, -(π / 2) < φ → φ < π / 2 →
  (∀ ψ1 ψ2 : ℝ, ∀ p ∈ S, dayAt φ ψ1 p = dayAt φ ψ2 p ∧ dialAt φ ψ1 p = dialAt φ ψ2 p) ∧
  (∀ ψ1 ψ2 : ℝ, (ψ1 : Real.Angle) ≠ ψ2 → ∀ p t,
    (risesL φ ψ1 p t → ¬ risesL φ ψ2 p t) ∧ (setsL φ ψ1 p t → ¬ setsL φ ψ2 p t)) ∧
  (∀ φ' : ℝ, -(π / 2) < φ' → φ' < π / 2 → φ ≠ φ' → ∀ ψ : ℝ,
    (∃ l, dayAt φ ψ (ecl ε l) ≠ dayAt φ' ψ (ecl ε l)) ∧
    (∃ l, dialAt φ ψ (ecl ε l) ≠ dialAt φ' ψ (ecl ε l)) ∧
    ∀ p t, (noonAt φ ψ p t ↔ noonAt φ' ψ p t) ∧ (midnightAt φ ψ p t ↔ midnightAt φ' ψ p t))

end

end OldestOpen.Listed.r3u31
