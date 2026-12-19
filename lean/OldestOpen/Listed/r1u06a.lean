import Mathlib

/-!
Unit r1u06, half a.

Conventions.
* "Incomposite" (πρῶτος καὶ ἀσύνθετος) numbers include 1, as in the source's own list
  (1, 2, 3, 5, 7); a number `n ≥ 1` is incomposite iff `n = 1` or `n` is prime.
* Solids (c15) live in `Plane × ℝ` with `Plane = EuclideanSpace ℝ (Fin 2)` and Lebesgue
  volume. The pyramid (or cone) with base `B` (a measurable subset of the plane `z = 0`)
  and apex `(a, h)` is the union of the segments from the points of `B` to the apex; the
  prism (or cylinder) with the same base and height is `B × [0, h]`. A cone is the case
  where `B` is a disc.
* Menaechmus' conics (c18, c19) are stated in coordinates along the two perpendicular
  lines of the figure: a point on the parabola with axis `DH` and parameter `A` has
  coordinates `x` (along the axis) and `y` with `y^2 = A x`, etc.
* The square pyramid (c05) is given combinatorially: base vertices `0,1,2,3`, apex `4`,
  faces the base and the four triangles.
-/

open MeasureTheory

namespace OldestOpen.Listed.r1u06

/-- `n` is "first and incomposite" in Speusippus' sense: 1 or a prime. -/
def incomp (n : ℕ) : Prop := n = 1 ∨ n.Prime

instance : DecidablePred incomp := fun n => by unfold incomp; infer_instance

/-- Number of incomposites among `1, …, n`. -/
def nIncomp (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter incomp).card

/-- Number of composites among `1, …, n`. -/
def nComp (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => ¬ incomp k)).card

/-- speusippus-on-pythagorean-numbers-s04. "Ten has equally many first and incomposite
numbers and second and composite ones." -/
def c01 : Prop := nIncomp 10 = nComp 10

theorem c01_true : c01 := by unfold c01; decide

/-- speusippus-on-pythagorean-numbers-s05. "Ten has equally many; and no other number smaller than ten
has this property ... and [ten is] the first having it and the smallest of those having it." -/
def c02 : Prop := nIncomp 10 = nComp 10 ∧ ∀ n, 1 ≤ n → n < 10 → nIncomp n ≠ nComp n

theorem c02_true : c02 := by
  refine ⟨by decide, fun n h1 h2 => ?_⟩
  interval_cases n <;> decide

/-- speusippus-on-pythagorean-numbers-s06. "A larger number perhaps has it too, for twelve does, and some
others, but ten is their base": twelve has it, some number beyond twelve has it, and every number having it
is at least ten. -/
def c03 : Prop :=
  nIncomp 12 = nComp 12 ∧ (∃ n, 12 < n ∧ nIncomp n = nComp n) ∧
    ∀ n, 1 ≤ n → nIncomp n = nComp n → 10 ≤ n

theorem c03_true : c03 := by
  refine ⟨by decide, ⟨14, by norm_num, by decide⟩, fun n h1 h => ?_⟩
  by_contra hn
  exact c02_true.2 n h1 (by omega) h

/-- speusippus-on-pythagorean-numbers-s10. "The first progression seen in them, exceeding by an equal amount
(1, 2, 3, 4), has its end in ten": each term exceeds the one before by the same amount (one), and the terms
make ten. -/
def c04 : Prop :=
  (∀ i < 3, [1, 2, 3, 4][i + 1]! - [1, 2, 3, 4][i]! = 1) ∧ [1, 2, 3, 4].sum = 10

theorem c04_true : c04 := by unfold c04; decide

/-- Faces of the pyramid erected on a square: base vertices 0–3, apex 4. -/
def sqPyrFaces : Finset (Finset (Fin 5)) :=
  {{0, 1, 2, 3}, {0, 1, 4}, {1, 2, 4}, {2, 3, 4}, {3, 0, 4}}

/-- speusippus-on-pythagorean-numbers-s15. "The second pyramid, erected on a square, ...
has the angle at the base contained by three planes, the angle at the vertex enclosed by
four." -/
def c05 : Prop :=
  (∀ v : Fin 5, v ≠ 4 → (sqPyrFaces.filter (v ∈ ·)).card = 3) ∧
    (sqPyrFaces.filter ((4 : Fin 5) ∈ ·)).card = 4

theorem c05_true : c05 := by unfold c05; decide

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The pyramid (cone) with base `B` in the plane `z = 0` and apex `(a, h)`. -/
def pyramid (B : Set Plane) (a : Plane) (h : ℝ) : Set (Plane × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ h ∧ ∃ b ∈ B, q.1 = (1 - q.2 / h) • b + (q.2 / h) • a}

/-- The prism (cylinder) with base `B` and height `h`. -/
def prism (B : Set Plane) (h : ℝ) : Set (Plane × ℝ) := B ×ˢ Set.Icc 0 h

/-- eudoxus-proportion-and-exhaustion-pyramid-cone-sc. "Every pyramid is a third part of
the prism having the same base as the pyramid and equal height, and every cone is a third
part of the cylinder having the same base as the cone and equal height." -/
def c15 : Prop :=
  (∀ B : Set Plane, MeasurableSet B → ∀ (a : Plane) (h : ℝ), 0 < h →
      volume (pyramid B a h) = volume (prism B h) / 3) ∧
    (∀ (c : Plane) (r : ℝ), 0 < r → ∀ (a : Plane) (h : ℝ), 0 < h →
      volume (pyramid (Metric.closedBall c r) a h) =
        volume (prism (Metric.closedBall c r) h) / 3)

/-- The pyramid without its apex, in a form that is visibly measurable. -/
private def S' (B : Set Plane) (a : Plane) (h : ℝ) : Set (Plane × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 < h ∧ (1 - q.2 / h)⁻¹ • (q.1 + -((q.2 / h) • a)) ∈ B}

private lemma S'_meas {B : Set Plane} (hB : MeasurableSet B) (a : Plane) (h : ℝ) :
    MeasurableSet (S' B a h) := by
  have hf : Measurable (fun q : Plane × ℝ => (1 - q.2 / h)⁻¹ • (q.1 + -((q.2 / h) • a))) := by
    fun_prop
  exact (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_const).inter (hf hB))

private lemma S'_sub {B : Set Plane} {a : Plane} {h : ℝ} (hh : 0 < h) :
    S' B a h ⊆ pyramid B a h := by
  rintro q ⟨h0, hlt, hB⟩
  have hc : (1 - q.2 / h) ≠ 0 := by have := (div_lt_one hh).2 hlt; linarith
  refine ⟨h0, hlt.le, _, hB, ?_⟩
  rw [smul_inv_smul₀ hc, neg_add_cancel_right]

private lemma pyr_sub {B : Set Plane} {a : Plane} {h : ℝ} (hh : 0 < h) :
    pyramid B a h ⊆ S' B a h ∪ {(a, h)} := by
  intro q hq
  obtain ⟨h0, h1, b, hb, hp⟩ := hq
  rcases h1.lt_or_eq with hlt | heq
  · left
    have hc : (1 - q.2 / h) ≠ 0 := by have := (div_lt_one hh).2 hlt; linarith
    refine ⟨h0, hlt, ?_⟩
    rw [hp, add_neg_cancel_right, inv_smul_smul₀ hc]; exact hb
  · right
    rw [Set.mem_singleton_iff]
    refine Prod.ext ?_ heq
    rw [hp, heq, div_self hh.ne', sub_self, zero_smul, one_smul, zero_add]

private lemma pt_null (a : Plane) (h : ℝ) : volume ({(a, h)} : Set (Plane × ℝ)) = 0 := by
  have hs : ({(a, h)} : Set (Plane × ℝ)) ⊆ Set.univ ×ˢ {h} := by
    intro q hq; rw [Set.mem_singleton_iff] at hq; subst hq; simp
  exact measure_mono_null hs (by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero])

private lemma sec_eq (B : Set Plane) (a : Plane) (h z : ℝ) (hh : 0 < h) :
    volume ((fun p : Plane => (p, z)) ⁻¹' S' B a h) =
      (Set.Ico 0 h).indicator (fun z => ENNReal.ofReal ((1 - z / h) ^ 2) * volume B) z := by
  by_cases hz : z ∈ Set.Ico 0 h
  · rw [Set.indicator_of_mem hz]
    have hc : (1 - z / h) ≠ 0 := by have := (div_lt_one hh).2 hz.2; linarith
    have hs : (fun p : Plane => (p, z)) ⁻¹' S' B a h =
        (fun p => p + -((z / h) • a)) ⁻¹' ((fun p => (1 - z / h)⁻¹ • p) ⁻¹' B) := by
      ext p; simp [S', hz.1, hz.2]
    rw [hs, measure_preimage_add_right, Measure.addHaar_preimage_smul volume (inv_ne_zero hc),
      finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg _)]
  · have hs : (fun p : Plane => (p, z)) ⁻¹' S' B a h = ∅ := by
      ext p
      simp only [Set.mem_preimage, S', Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩; exact hz ⟨h1, h2⟩
    rw [hs, measure_empty]
    simp [Set.indicator, hz]

private lemma integral_sq (h : ℝ) (hh : 0 < h) :
    ∫ z in Set.Ico 0 h, (1 - z / h) ^ 2 = h / 3 := by
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hh.le]
  have hd : ∀ x ∈ Set.uIcc 0 h,
      HasDerivAt (fun x : ℝ => -(h / 3) * (1 - x / h) ^ 3) ((1 - x / h) ^ 2) x := by
    intro x _
    have hh0 : h ≠ 0 := hh.ne'
    have := ((((hasDerivAt_id' x).div_const h).const_sub 1).pow 3).const_mul (-(h / 3))
    convert this using 1
    simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl]
    rw [show -(h / 3) * (3 * (1 - x / h) ^ 2 * -(1 / h)) = (h * (1 / h)) * (1 - x / h) ^ 2 by ring,
      mul_one_div_cancel hh0, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => (1 - x / h) ^ 2).intervalIntegrable 0 h)]
  have : h / h = 1 := div_self hh.ne'
  simp only [this, zero_div, sub_self, sub_zero]
  ring

private lemma vol_S' {B : Set Plane} (hB : MeasurableSet B) (a : Plane) {h : ℝ} (hh : 0 < h) :
    volume (S' B a h) = ENNReal.ofReal (h / 3) * volume B := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (S'_meas hB a h)]
  simp_rw [sec_eq B a h _ hh]
  rw [lintegral_indicator measurableSet_Ico,
    lintegral_mul_const _
      (by fun_prop : Continuous fun z : ℝ => (1 - z / h) ^ 2).measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun z : ℝ => (1 - z / h) ^ 2).integrableOn_Icc.mono_set
        Set.Ico_subset_Icc_self)
      (ae_of_all _ (fun z => by simp only [Pi.zero_apply]; positivity)),
    integral_sq h hh]

private lemma pyr_vol {B : Set Plane} (hB : MeasurableSet B) (a : Plane) {h : ℝ} (hh : 0 < h) :
    volume (pyramid B a h) = volume (prism B h) / 3 := by
  have hpy : volume (pyramid B a h) = volume (S' B a h) := by
    apply le_antisymm
    · calc volume (pyramid B a h) ≤ volume (S' B a h ∪ {(a, h)}) := measure_mono (pyr_sub hh)
        _ ≤ volume (S' B a h) + volume ({(a, h)} : Set (Plane × ℝ)) := measure_union_le _ _
        _ = volume (S' B a h) := by rw [pt_null, add_zero]
    · exact measure_mono (S'_sub hh)
  have hpr : volume (prism B h) = volume B * ENNReal.ofReal h := by
    rw [prism, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
  rw [hpy, vol_S' hB a hh, hpr, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3),
    ENNReal.ofReal_ofNat, mul_comm, mul_div_assoc]

theorem c15_true : c15 :=
  ⟨fun _ hB _ _ hh => pyr_vol hB _ hh,
    fun _ _ _ _ _ hh => pyr_vol measurableSet_closedBall _ hh⟩

/-- menaechmus-conic-solutions-two-mean-proportionals-s1. "Let the two given lines be A,
E; we must find two mean proportionals between A and E." Draw through D the parabola with
axis DH and parameter A, and the hyperbola in the asymptotes KD, DZ whose rectangle
equals the rectangle A, E; "it will cut the parabola"; at the meeting point Θ, with
ZΘ = B and DZ = C, "A, B, C, E are in continued proportion". -/
def c18 : Prop :=
  ∀ A E : ℝ, 0 < A → 0 < E →
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ y ^ 2 = A * x ∧ x * y = A * E) ∧
    ∀ x y : ℝ, 0 < x → 0 < y → y ^ 2 = A * x → x * y = A * E →
      A / y = y / x ∧ y / x = x / E

private lemma cbrt_exists (k : ℝ) (hk : 0 < k) : ∃ y : ℝ, 0 < y ∧ y ^ 3 = k :=
  ⟨k ^ ((3 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow hk.le (by norm_num)⟩

theorem c18_true : c18 := by
  intro A E hA hE
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hy3⟩ := cbrt_exists (A ^ 2 * E) (by positivity)
    refine ⟨y ^ 2 / A, y, by positivity, hy, by field_simp, ?_⟩
    field_simp; rw [← hy3]
  · intro x y hx hy h1 h2
    have h3 : x ^ 2 = y * E := by
      have : y * (x ^ 2) = y * (y * E) := by nlinarith
      exact mul_left_cancel₀ hy.ne' this
    constructor
    · rw [div_eq_div_iff hy.ne' hx.ne']; nlinarith
    · rw [div_eq_div_iff hx.ne' hE.ne']; nlinarith

/-- menaechmus-conic-solutions-two-mean-proportionals-s2. "Otherwise. Let the given lines
AB, BC be at right angles", draw the parabola about axis BE whose ordinates square to the
rectangles on BC, and the parabola about axis BD whose ordinates square to the rectangles
on AB; "they will cut each other" at Z, and with ZD, ZE perpendicular,
"as CB to BD, so BD to BE and EB to BA". Coordinates: `x = BD`, `y = BE`, `c = BC`,
`a = AB`. -/
def c19 : Prop :=
  ∀ a c : ℝ, 0 < a → 0 < c →
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ^ 2 = c * y ∧ y ^ 2 = a * x) ∧
    ∀ x y : ℝ, 0 < x → 0 < y → x ^ 2 = c * y → y ^ 2 = a * x →
      c / x = x / y ∧ x / y = y / a

theorem c19_true : c19 := by
  intro a c ha hc
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hx3⟩ := cbrt_exists (c ^ 2 * a) (by positivity)
    refine ⟨x, x ^ 2 / c, hx, by positivity, by field_simp, ?_⟩
    field_simp; rw [← hx3]
  · intro x y hx hy h1 h2
    constructor
    · rw [div_eq_div_iff hx.ne' hy.ne']; nlinarith
    · rw [div_eq_div_iff hy.ne' ha.ne']; nlinarith

/-- menaechmus-conic-solutions-two-mean-proportionals-t4. Propositions can be elements of
each other: "that the angles of a rectilinear figure are equal to so many right angles
follows from the exterior angles being equal to four right angles, and conversely".
For an `n`-gon with interior angles `θ i` and exterior angles `π - θ i`. -/
def c20 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ θ : Fin n → ℝ,
    (∑ i, θ i = (2 * n - 4) * (Real.pi / 2) ↔ ∑ i, (Real.pi - θ i) = 4 * (Real.pi / 2))

theorem c20_true : c20 := by
  intro n _ θ
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  constructor <;> intro h <;> linarith

/-- Hexagonal numbers `n (2n - 1)`, `n ≥ 1`. -/
def hexagonal (k : ℕ) : Prop := ∃ n, 1 ≤ n ∧ k = n * (2 * n - 1)

/-- Triangular numbers `m (m + 1) / 2`, `m ≥ 1`. -/
def triangular (k : ℕ) : Prop := ∃ m, 1 ≤ m ∧ 2 * k = m * (m + 1)

/-- menaechmus-conic-solutions-two-mean-proportionals-t6. "Every hexagonal number is
triangular, but it is no longer true that every triangular number is hexagonal." -/
def c21 : Prop := (∀ k, hexagonal k → triangular k) ∧ ¬ ∀ k, triangular k → hexagonal k

theorem c21_true : c21 := by
  refine ⟨?_, ?_⟩
  · rintro k ⟨n, hn, rfl⟩
    refine ⟨2 * n - 1, by omega, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [this]; ring
  · intro h
    obtain ⟨n, hn, h3⟩ := h 3 ⟨2, by norm_num, by norm_num⟩
    have : n ≤ 2 := by
      by_contra hc; push Not at hc
      have : 5 ≤ 2 * n - 1 := by omega
      nlinarith
    interval_cases n <;> omega

/-- aristotle-analytics-mathematical-passages-apr-i-23-diag. "The diagonal is
incommensurable [with the side], because odd numbers become equal to even ones if it is
assumed commensurable." Stated: the diagonal `d` of a square of side `s` (so
`d² = 2 s²`) has no common measure with `s`. -/
def c25 : Prop :=
  ∀ s d : ℝ, 0 < s → 0 < d → d ^ 2 = 2 * s ^ 2 →
    ¬ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (n : ℝ) * d = m * s

theorem c25_true : c25 := by
  rintro s d hs hd hsq ⟨m, n, -, hn, hmn⟩
  have hd' : d = Real.sqrt 2 * s := by
    rw [← Real.sqrt_sq hd.le, hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply irrational_sqrt_two
  refine ⟨(m : ℚ) / n, ?_⟩
  push_cast
  rw [hd'] at hmn
  field_simp
  have := mul_right_cancel₀ hs.ne' (by linarith [hmn] : (n : ℝ) * Real.sqrt 2 * s = m * s)
  linarith

end OldestOpen.Listed.r1u06
