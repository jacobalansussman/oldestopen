import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI
import OldestOpen.Listed.r4u10a

/-!
# r4u10, half b: Epaphroditus and Vitruvius Rufus, *Geometry* (§§17–39, Bubnov's edition)

Conventions (not fixed by the rules):
* Plane figures live in `Pt` with `area` (Lebesgue measure) from `Euclid/Basic.lean`.
* A regular `n`-gon is `Ha.region n c r θ` (centre `c`, circumradius `r > 0`, phase `θ`) with side `Ha.side n c r θ`,
  as in half a. The text's "Omnis octogonus aequis habetur lateribus" ("every octagon with equal sides") is read, as
  the summary has it, as the regular polygon; refuting the rule for regular polygons refutes it for all equilateral
  ones.
* In §§17–24 the text calls the side "ipsa aera"; the rules are read with that word as the side.
* A circle of diameter `d` is the closed disc of radius `d/2`; its circumference is `2πr` (the definition of `π`).
* An *apse drawn with the compass* (§29) is a circular segment less than a semicircle (the semicircle is §28's own
  figure): the part of the closed disc (centre `O`, radius `R`) cut off by a chord `PQ` whose midpoint `M` is not the
  centre, on the side away from the centre. Its base is `PQ`, its height ("curvatura") `R − OM`.
* A circle *touches* a side `PQ` of a triangle when it is tangent to the line `PQ` at a point of the segment `PQ`:
  some `T ∈ [P, Q]` has `dist T I = r` and `IT ⊥ PQ`.
* *Numbers* (§§17–24 sums, §35, §38) are natural numbers; "taking a sixth part" is exact division in `ℕ`. The
  `n`-th `k`-gonal number is `∑_{i<n} (1 + (k−2) i)`.
-/

namespace OldestOpen.Listed.r4u10

open OldestOpen.Euclid Real MeasureTheory
open scoped Pointwise

namespace Hb

/-- The `n`-th `k`-gonal number. -/
def poly (k n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (1 + (k - 2) * i)

/-- The circle with centre `I`, radius `r` touches the side `PQ`. -/
def touches (I : Pt) (r : ℝ) (P Q : Pt) : Prop :=
  ∃ T ∈ segment ℝ P Q, dist T I = r ∧ inner ℝ (T - I) (Q - P) = 0

lemma area_disk (O : Pt) {r : ℝ} (hr : 0 < r) : area (Metric.closedBall O r) = π * r ^ 2 := by
  rw [area, EuclideanSpace.volume_closedBall_fin_two]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal pi_pos.le]
  ring

lemma nsq (x y : Pt) (hxy : inner ℝ x y = 0) (α β : ℝ) :
    ‖α • x + β • y‖ ^ 2 = α ^ 2 * ‖x‖ ^ 2 + β ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hxy, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

lemma inn (x y : Pt) (hxy : inner ℝ x y = 0) (α β γ δ : ℝ) :
    inner ℝ (α • x + β • y) (γ • x + δ • y) = α * γ * ‖x‖ ^ 2 + β * δ * ‖y‖ ^ 2 := by
  have hyx : inner ℝ y x = 0 := by rw [real_inner_comm]; exact hxy
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hxy, hyx,
    real_inner_self_eq_norm_sq]
  ring

lemma span2 (x y w : Pt) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : inner ℝ x y = 0) :
    ∃ p q : ℝ, w = p • x + q • y := by
  have hli : LinearIndependent ℝ ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (fun v => inner ℝ v x) hst
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left] at h1
    rw [real_inner_comm, hxy] at h1
    have hx2 : ‖x‖ ^ 2 ≠ 0 := by positivity
    have hs : s = 0 := by
      have : s * ‖x‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hx2
    subst hs
    simp only [zero_smul, zero_add] at hst
    exact ⟨rfl, (smul_eq_zero.mp hst).resolve_right hy⟩
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hw : w ∈ Submodule.span ℝ (Set.range ![x, y]) := by rw [htop]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, hc⟩ := hw
  exact ⟨c 0, c 1, by rw [← hc, Fin.sum_univ_two]; rfl⟩

lemma mem_seg {P Q T : Pt} (h : T ∈ segment ℝ P Q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ T = P + t • (Q - P) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  refine ⟨b, hb, by linarith, ?_⟩
  obtain rfl : a = 1 - b := by linarith
  module

lemma sum_sq (n : ℕ) : 6 * ∑ j ∈ Finset.Icc 1 n, j ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring

lemma sum_id (n : ℕ) : 2 * ∑ j ∈ Finset.Icc 1 n, j = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring

lemma sum_cube (n : ℕ) : 4 * ∑ j ∈ Finset.Icc 1 n, j ^ 3 = (n * (n + 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring

lemma poly_succ (k n : ℕ) : poly k (n + 1) = poly k n + 1 + (k - 2) * n := by
  simp [poly, Finset.sum_range_succ]; ring

lemma poly_closed (k n : ℕ) : 2 * poly k n + (k - 2) * n = 2 * n + (k - 2) * n ^ 2 := by
  induction n with
  | zero => simp [poly]
  | succ n ih => rw [poly_succ]; nlinarith [ih]

lemma sum_poly (k n : ℕ) :
    6 * ∑ j ∈ Finset.Icc 1 n, poly k j = (n + 1) * (2 * poly k n + n) := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih, poly_succ]
    have := poly_closed k n
    nlinarith [this]

end Hb

/-! ### §§20–24: areas of regular polygons -/

/-- **epaphroditus-and-vitruvius-rufus-geometry-20-rule** (§20).
"Every octagon has equal sides; I multiply one side by itself and then make it six times; I take away the side
four times; I take half. I call it the octagon." (example: side 10 gives area 280.) -/
def c15 : Prop :=
  ∀ (c : Pt) (r θ : ℝ), 0 < r →
    area (Ha.region 8 c r θ) = (6 * Ha.side 8 c r θ ^ 2 - 4 * Ha.side 8 c r θ) / 2

/-- **epaphroditus-and-vitruvius-rufus-geometry-21-rule** (§21).
"Every nonagon has equal sides; I multiply one side by itself and then make it seven times; I take away the side
five times; I take half. I call it the nonagon." (example: side 10 gives area 325.) -/
def c16 : Prop :=
  ∀ (c : Pt) (r θ : ℝ), 0 < r →
    area (Ha.region 9 c r θ) = (7 * Ha.side 9 c r θ ^ 2 - 5 * Ha.side 9 c r θ) / 2

/-- **epaphroditus-and-vitruvius-rufus-geometry-22-rule** (§22).
"Every decagon has equal sides; I multiply one side by itself; I take away the side six times; I take half. I call
it the decagon." The rule omits the multiplier; the worked example ("this I make eight times, it makes 800") supplies
eight, which is followed here (R17). -/
def c17 : Prop :=
  ∀ (c : Pt) (r θ : ℝ), 0 < r →
    area (Ha.region 10 c r θ) = (8 * Ha.side 10 c r θ ^ 2 - 6 * Ha.side 10 c r θ) / 2

/-- **epaphroditus-and-vitruvius-rufus-geometry-23-rule** (§23).
"Every hendecagon has equal sides; I multiply one side by itself and then make it nine times; I take away the side
seven times; I take half." -/
def c18 : Prop :=
  ∀ (c : Pt) (r θ : ℝ), 0 < r →
    area (Ha.region 11 c r θ) = (9 * Ha.side 11 c r θ ^ 2 - 7 * Ha.side 11 c r θ) / 2

/-- **epaphroditus-and-vitruvius-rufus-geometry-24-rule** (§24).
"Every dodecagon has equal sides; I multiply the side by itself and again make it ten times; I take away the side
eight times; I take half." -/
def c19 : Prop :=
  ∀ (c : Pt) (r θ : ℝ), 0 < r →
    area (Ha.region 12 c r θ) = (10 * Ha.side 12 c r θ ^ 2 - 8 * Ha.side 12 c r θ) / 2

theorem c15_false : ¬ c15 := by
  intro h
  obtain ⟨ha, hs, hne⟩ := Ha.ngon_scale 8 (by norm_num)
  have h1 := h 0 1 0 one_pos
  have h2 := h 0 2 0 two_pos
  rw [ha, hs] at h2
  exact hne (by linear_combination (4 * h1 - h2) / 4)

theorem c16_false : ¬ c16 := by
  intro h
  obtain ⟨ha, hs, hne⟩ := Ha.ngon_scale 9 (by norm_num)
  have h1 := h 0 1 0 one_pos
  have h2 := h 0 2 0 two_pos
  rw [ha, hs] at h2
  exact hne (by linear_combination (4 * h1 - h2) / 5)

theorem c17_false : ¬ c17 := by
  intro h
  obtain ⟨ha, hs, hne⟩ := Ha.ngon_scale 10 (by norm_num)
  have h1 := h 0 1 0 one_pos
  have h2 := h 0 2 0 two_pos
  rw [ha, hs] at h2
  exact hne (by linear_combination (4 * h1 - h2) / 6)

theorem c18_false : ¬ c18 := by
  intro h
  obtain ⟨ha, hs, hne⟩ := Ha.ngon_scale 11 (by norm_num)
  have h1 := h 0 1 0 one_pos
  have h2 := h 0 2 0 two_pos
  rw [ha, hs] at h2
  exact hne (by linear_combination (4 * h1 - h2) / 7)

theorem c19_false : ¬ c19 := by
  intro h
  obtain ⟨ha, hs, hne⟩ := Ha.ngon_scale 12 (by norm_num)
  have h1 := h 0 1 0 one_pos
  have h2 := h 0 2 0 two_pos
  rw [ha, hs] at h2
  exact hne (by linear_combination (4 * h1 - h2) / 8)

/-! ### Sums of polygonal numbers, squares, cubes -/

/-- **epaphroditus-and-vitruvius-rufus-geometry-sum-rule** (§17, applied through §24).
"If you are asked: from one up to ten in the pentagon. The given number in the pentagon makes 145; this I double,
it makes 290; I add the side itself which you were asked, it makes 300; you multiply by one more, that is 11, it
makes 3300, and you take the sixth part, it makes 550." -/
def c20 : Prop :=
  ∀ k n : ℕ, 3 ≤ k → 1 ≤ n →
    ∑ j ∈ Finset.Icc 1 n, Hb.poly k j = (n + 1) * (2 * Hb.poly k n + n) / 6

theorem c20_true : c20 := by
  intro k n _ _
  exact (Nat.div_eq_of_eq_mul_left (by norm_num) (by rw [← Hb.sum_poly]; ring)).symm

/-- **epaphroditus-and-vitruvius-rufus-geometry-35-rule** (§35).
"Otherwise, from one to ten squared: the given number by itself makes 100; you double it, add the number itself, it
makes 210; this you multiply by one more, and always take the sixth part, it makes 385." -/
def c25 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.Icc 1 n, j ^ 2 = (2 * (n * n) + n) * (n + 1) / 6

theorem c25_true : c25 := by
  intro n _
  refine (Nat.div_eq_of_eq_mul_left (by norm_num) ?_).symm
  rw [mul_comm _ 6, Hb.sum_sq]; ring

/-- **epaphroditus-and-vitruvius-rufus-geometry-38-rule** (§38).
"Likewise from one up to ten cubed: the given number in the triangle makes 55; this by itself makes 3025." -/
def c26 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.Icc 1 n, j ^ 3 = (∑ j ∈ Finset.Icc 1 n, j) ^ 2

theorem c26_true : c26 := by
  intro n _
  have h1 := Hb.sum_id n
  have h2 := Hb.sum_cube n
  have : 4 * ∑ j ∈ Finset.Icc 1 n, j ^ 3 = 4 * (∑ j ∈ Finset.Icc 1 n, j) ^ 2 := by
    rw [h2, ← h1]; ring
  omega

/-! ### §§26–30: circle, apse, inscribed circle -/

/-- **epaphroditus-and-vitruvius-rufus-geometry-26-rule** (§26).
"If there is a circle whose diameter is 14 feet, I seek the area of this circle. I make the diameter by itself, it
makes 196, and this I multiply by 11, 2156; of this we take the fourteenth part, it makes 154. So many feet will be
the area of this circle." -/
def c21 : Prop :=
  ∀ (O : Pt) (d : ℝ), 0 < d → area (Metric.closedBall O (d / 2)) = d * d * 11 / 14

theorem c21_false : ¬ c21 := by
  intro h
  have h1 := h 0 2 (by norm_num)
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Hb.area_disk 0 one_pos] at h1
  have := Real.pi_lt_d4
  norm_num at h1; linarith

/-- **epaphroditus-and-vitruvius-rufus-geometry-27-rule** (§27).
"If the circumference is 44 feet [written XLIII], the diameter 14 feet, I seek its area. I take half the
circumference, it makes 22, and half the diameter, it makes 7; this I multiply by 22, it makes 154. So many will be
the feet of this area." -/
def c22 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * π * r) / 2 * ((2 * r) / 2)

theorem c22_true : c22 := by
  intro O r hr
  rw [Hb.area_disk O hr]; ring

/-- **epaphroditus-and-vitruvius-rufus-geometry-29-rule** (§29).
"An apse drawn with the compass: let the curvature of the height be given, by the base; I multiply by eleven; I take
the fourteenth part; it will be the area." -/
def c23 : Prop :=
  ∀ (O P Q : Pt) (R : ℝ), 0 < R → dist P O = R → dist Q O = R → P ≠ Q → midpoint ℝ P Q ≠ O →
    area {X : Pt | dist X O ≤ R ∧ 0 ≤ inner ℝ (X - midpoint ℝ P Q) (midpoint ℝ P Q - O)} =
      (R - dist O (midpoint ℝ P Q)) * dist P Q * 11 / 14

open OldestOpen.Euclid.BookI in
private lemma c23_areaT0 : area Prop39to42Aux.T0 = 1 / 2 := by
  have h : AffineIndependent ℝ ![Prop39to42Aux.e₀, 0, Prop39to42Aux.e₁] := by
    rw [Prop43to46Aux.affInd_iff]; simp [Prop43to46Aux.det2]
  rw [Prop39to42Aux.T0, Prop43to46Aux.area_tri h]; simp [Prop43to46Aux.det2]

open OldestOpen.Euclid.BookI in
/-- The segment of the circle of radius 13 cut off by the chord from `(-5, 12)` to `(5, 12)` (height 1, base 10)
lies in the trapezoid bounded by the chord, the tangents at its ends and the tangent at the top, of area `38/5`;
the rule gives `55/7 > 38/5`. -/
theorem c23_false : ¬ c23 := by
  intro h
  set P : Pt := !₂[-5, 12]
  set Q : Pt := !₂[5, 12]
  set M : Pt := !₂[0, 12]
  have hM : midpoint ℝ P Q = M := by
    ext i; fin_cases i <;> simp [midpoint_eq_smul_add, P, Q, M] <;> norm_num
  have dP : dist P 0 = 13 := by
    rw [Prop39to42Aux.dist_eq', show (P 0 - (0 : Pt) 0) ^ 2 + (P 1 - (0 : Pt) 1) ^ 2 = 13 ^ 2 by
      simp [P]; norm_num, Real.sqrt_sq (by norm_num)]
  have dQ : dist Q 0 = 13 := by
    rw [Prop39to42Aux.dist_eq', show (Q 0 - (0 : Pt) 0) ^ 2 + (Q 1 - (0 : Pt) 1) ^ 2 = 13 ^ 2 by
      simp [Q]; norm_num, Real.sqrt_sq (by norm_num)]
  have dM : dist (0 : Pt) M = 12 := by
    rw [Prop39to42Aux.dist_eq', show ((0 : Pt) 0 - M 0) ^ 2 + ((0 : Pt) 1 - M 1) ^ 2 = 12 ^ 2 by
      simp [M], Real.sqrt_sq (by norm_num)]
  have dPQ : dist P Q = 10 := by
    rw [Prop39to42Aux.dist_eq', show (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 = 10 ^ 2 by
      simp [P, Q]; norm_num, Real.sqrt_sq (by norm_num)]
  have hPQ : P ≠ Q := by
    intro e; have := congrArg (fun X : Pt => X 0) e; simp [P, Q] at this; norm_num at this
  have hM0 : midpoint ℝ P Q ≠ 0 := by
    rw [hM]; intro e; have := congrArg (fun X : Pt => X 1) e; simp [M] at this
  have h1 := h 0 P Q 13 (by norm_num) dP dQ hPQ hM0
  rw [hM, dM, dPQ] at h1
  set S : Set Pt := {X : Pt | dist X 0 ≤ 13 ∧ 0 ≤ inner ℝ (X - M) (M - 0)}
  set A : Pt := !₂[-5, 12]
  set B : Pt := !₂[5, 12]
  set C : Pt := !₂[13 / 5, 13]
  set D : Pt := !₂[-13 / 5, 13]
  set T1 : Set Pt := convexHull ℝ {B, A, C} with hT1
  set T2 : Set Pt := convexHull ℝ {C, A, D} with hT2
  have hsub : S ⊆ T1 ∪ T2 := by
    rintro x ⟨hd, hi⟩
    rw [Prop39to42Aux.dist_eq'] at hd
    have hq0 : 0 ≤ (x 0 - (0 : Pt) 0) ^ 2 + (x 1 - (0 : Pt) 1) ^ 2 := by positivity
    have hd' : x 0 ^ 2 + x 1 ^ 2 ≤ 169 := by
      have := Real.sq_sqrt hq0
      have := Real.sqrt_nonneg ((x 0 - (0 : Pt) 0) ^ 2 + (x 1 - (0 : Pt) 1) ^ 2)
      simp only [PiLp.zero_apply, sub_zero] at *
      nlinarith
    have hi' : 12 ≤ x 1 := by
      simp [M, PiLp.inner_apply, Fin.sum_univ_two] at hi
      nlinarith
    have hp : 5 * x 0 + 12 * x 1 ≤ 169 := by nlinarith [sq_nonneg (12 * x 0 - 5 * x 1)]
    have hm : -5 * x 0 + 12 * x 1 ≤ 169 := by nlinarith [sq_nonneg (12 * x 0 + 5 * x 1)]
    have hx13 : x 1 ≤ 13 := by nlinarith
    rcases le_total (5 * (x 0 + 5)) (38 * (x 1 - 12)) with hc | hc
    · right
      rw [hT2, Prop39to42Aux.tri_eq]
      refine ⟨!₂[(5 * (x 0 + 5) - 12 * (x 1 - 12)) / 26, (x 1 - 12) - (5 * (x 0 + 5) - 12 * (x 1 - 12)) / 26],
        Prop39to42Aux.T0_expl ⟨?_, ?_, ?_⟩, ?_⟩
      · simp; linarith
      · simp; linarith
      · simp; linarith
      · ext i; fin_cases i <;> simp [Prop39to42Aux.aff_apply, A, C, D] <;> ring
    · left
      rw [hT1, Prop39to42Aux.tri_eq]
      refine ⟨!₂[((x 0 + 5) - 38 / 5 * (x 1 - 12)) / 10, x 1 - 12],
        Prop39to42Aux.T0_expl ⟨?_, ?_, ?_⟩, ?_⟩
      · simp; linarith
      · simp; linarith
      · simp; linarith
      · ext i; fin_cases i <;> simp [Prop39to42Aux.aff_apply, A, B, C] <;> ring
  have f1 : MeasureTheory.volume T1 ≠ ⊤ := ((Set.toFinite _).isCompact_convexHull ℝ).measure_lt_top.ne
  have f2 : MeasureTheory.volume T2 ≠ ⊤ := ((Set.toFinite _).isCompact_convexHull ℝ).measure_lt_top.ne
  have hle : area S ≤ area T1 + area T2 := by
    unfold area
    rw [← ENNReal.toReal_add f1 f2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f1, f2⟩)
      ((MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _))
  have a1 : area T1 = 5 := by
    rw [hT1, Prop39to42Aux.area_tri, c23_areaT0]; simp [Prop39to42Aux.cross, B, A, C]; norm_num
  have a2 : area T2 = 13 / 5 := by
    rw [hT2, Prop39to42Aux.area_tri, c23_areaT0]; simp [Prop39to42Aux.cross, C, A, D]; norm_num
  rw [h1, a1, a2] at hle
  norm_num at hle

/-- **epaphroditus-and-vitruvius-rufus-geometry-30-rule** (§30).
"To inscribe in a right-angled triangle a circle which touches all its lines. Thus: join the cathetus and the base,
take away the hypotenuse; it will be the diameter of the circle." Read as: a circle touching the three sides exists,
and every such circle has diameter `CA + CB − AB` (right angle at `C`). -/
def c24 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → EuclideanGeometry.angle A C B = π / 2 →
    (∃ (I : Pt) (r : ℝ), 0 < r ∧ Hb.touches I r C A ∧ Hb.touches I r C B ∧ Hb.touches I r A B ∧
      2 * r = dist C A + dist C B - dist A B) ∧
    (∀ (I : Pt) (r : ℝ), 0 < r → Hb.touches I r C A → Hb.touches I r C B → Hb.touches I r A B →
      2 * r = dist C A + dist C B - dist A B)

theorem c24_true : c24 := by
  intro A B C hind hang
  obtain ⟨x, rfl⟩ : ∃ x, A = C + x := ⟨A - C, by abel⟩
  obtain ⟨y, rfl⟩ : ∃ y, B = C + y := ⟨B - C, by abel⟩
  have hxy : inner ℝ x y = 0 := by
    have := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two
      ((C + x) -ᵥ C) ((C + y) -ᵥ C)).mpr hang
    simpa using this
  have hAC : C + x ≠ C := fun h => by
    have := hind.injective.ne (show (0 : Fin 3) ≠ 2 by decide); simp_all
  have hBC : C + y ≠ C := fun h => by
    have := hind.injective.ne (show (1 : Fin 3) ≠ 2 by decide); simp_all
  have hx : x ≠ 0 := fun h => hAC (by simp [h])
  have hy : y ≠ 0 := fun h => hBC (by simp [h])
  set b := ‖x‖ with hbdef
  set a := ‖y‖ with hadef
  have hb : 0 < b := norm_pos_iff.mpr hx
  have ha : 0 < a := norm_pos_iff.mpr hy
  have hdCA : dist C (C + x) = b := by rw [dist_comm, dist_eq_norm]; simp [b]
  have hdCB : dist C (C + y) = a := by rw [dist_comm, dist_eq_norm]; simp [a]
  have hxy' : (C + y) - (C + x) = (-1 : ℝ) • x + (1 : ℝ) • y := by module
  set c := dist (C + x) (C + y) with hcdef
  have hc2 : c ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hcdef, dist_comm, dist_eq_norm, hxy', Hb.nsq x y hxy]; ring
  have hc : 0 < c := by
    rw [hcdef]; exact dist_pos.mpr (fun h => by
      have := hind.injective.ne (show (0 : Fin 3) ≠ 1 by decide); simp_all)
  have hca : a < c := by nlinarith
  have hcb : b < c := by nlinarith
  rw [hdCA, hdCB]
  -- a point `T` at distance `r` from `I`: `dist T I = r ↔ ‖T - I‖² = r²`
  have hdist : ∀ (T I : Pt) (r : ℝ), 0 ≤ r → (dist T I = r ↔ ‖T - I‖ ^ 2 = r ^ 2) := by
    intro T I r hr
    rw [dist_eq_norm]
    constructor
    · rintro h; rw [h]
    · intro h; exact (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).mp h
  constructor
  · -- existence: the incircle
    set r := (a + b - c) / 2 with hr
    have hr0 : 0 < r := by nlinarith
    refine ⟨C + (r / b) • x + (r / a) • y, r, hr0, ?_, ?_, ?_, by ring⟩
    · refine ⟨C + (r / b) • x, ⟨1 - r / b, r / b, ?_, ?_, by ring, by module⟩, ?_, ?_⟩
      · rw [sub_nonneg, div_le_one hb]; nlinarith
      · positivity
      · rw [hdist _ _ _ hr0.le, show C + (r / b) • x - (C + (r / b) • x + (r / a) • y)
          = (0 : ℝ) • x + (-(r / a)) • y by module, Hb.nsq x y hxy, ← hbdef, ← hadef]
        field_simp; ring_nf
      · rw [show C + (r / b) • x - (C + (r / b) • x + (r / a) • y)
          = (0 : ℝ) • x + (-(r / a)) • y by module,
          show C + x - C = (1 : ℝ) • x + (0 : ℝ) • y by module, Hb.inn x y hxy]
        ring
    · refine ⟨C + (r / a) • y, ⟨1 - r / a, r / a, ?_, ?_, by ring, by module⟩, ?_, ?_⟩
      · rw [sub_nonneg, div_le_one ha]; nlinarith
      · positivity
      · rw [hdist _ _ _ hr0.le, show C + (r / a) • y - (C + (r / b) • x + (r / a) • y)
          = (-(r / b)) • x + (0 : ℝ) • y by module, Hb.nsq x y hxy, ← hbdef, ← hadef]
        field_simp; ring_nf
      · rw [show C + (r / a) • y - (C + (r / b) • x + (r / a) • y)
          = (-(r / b)) • x + (0 : ℝ) • y by module,
          show C + y - C = (0 : ℝ) • x + (1 : ℝ) • y by module, Hb.inn x y hxy]
        ring
    · have hr2 : 2 * r = a + b - c := by rw [hr]; ring
      set t := (b - r) / c
      have e1 : (1 - t - r / b) * b = (b - r) * (c - b) / c := by simp only [t]; field_simp; ring
      have e2 : (t - r / a) * a = ((b - r) * a - r * c) / c := by simp only [t]; field_simp
      have ht0 : 0 ≤ t := div_nonneg (by nlinarith) hc.le
      have ht1 : t ≤ 1 := by rw [div_le_one hc]; nlinarith
      refine ⟨C + x + t • (y - x), ⟨1 - t, t, by linarith, ht0, by ring, by module⟩, ?_, ?_⟩
      · rw [hdist _ _ _ hr0.le, show C + x + t • (y - x) - (C + (r / b) • x + (r / a) • y)
          = (1 - t - r / b) • x + (t - r / a) • y by module, Hb.nsq x y hxy, ← hbdef, ← hadef]
        rw [show (1 - t - r / b) ^ 2 * b ^ 2 + (t - r / a) ^ 2 * a ^ 2
          = ((1 - t - r / b) * b) ^ 2 + ((t - r / a) * a) ^ 2 by ring, e1, e2, div_pow, div_pow,
          ← add_div, div_eq_iff (by positivity)]
        linear_combination (b - r) * (c - b + r) * hc2 - c * (b - r) * (c - b + a) * hr2
      · rw [show C + x + t • (y - x) - (C + (r / b) • x + (r / a) • y)
          = (1 - t - r / b) • x + (t - r / a) • y by module, hxy', Hb.inn x y hxy, ← hbdef, ← hadef]
        rw [show (1 - t - r / b) * -1 * b ^ 2 + (t - r / a) * 1 * a ^ 2
          = -((1 - t - r / b) * b) * b + ((t - r / a) * a) * a by ring, e1, e2,
          show -((b - r) * (c - b) / c) * b + ((b - r) * a - r * c) / c * a
          = (-(b - r) * (c - b) * b + ((b - r) * a - r * c) * a) / c by ring, div_eq_zero_iff]
        left
        linear_combination (c / 2 - (b - r)) * hc2 - c * (c - b + a) / 2 * hr2
  · -- uniqueness
    intro I r hr0 h1 h2 h3
    obtain ⟨p, q, hpq⟩ := Hb.span2 x y (I - C) hx hy hxy
    have hI : I = C + (p • x + q • y) := by rw [← hpq]; abel
    subst hI
    obtain ⟨T1, hT1, hd1, hi1⟩ := h1
    obtain ⟨T2, hT2, hd2, hi2⟩ := h2
    obtain ⟨T3, hT3, hd3, hi3⟩ := h3
    obtain ⟨s1, hs10, hs11, rfl⟩ := Hb.mem_seg hT1
    obtain ⟨s2, hs20, hs21, rfl⟩ := Hb.mem_seg hT2
    obtain ⟨s3, hs30, hs31, rfl⟩ := Hb.mem_seg hT3
    rw [hdist _ _ _ hr0.le] at hd1 hd2 hd3
    rw [show C + s1 • (C + x - C) - (C + (p • x + q • y)) = (s1 - p) • x + (-q) • y by module,
      Hb.nsq x y hxy] at hd1
    rw [show C + s1 • (C + x - C) - (C + (p • x + q • y)) = (s1 - p) • x + (-q) • y by module,
      show C + x - C = (1 : ℝ) • x + (0 : ℝ) • y by module, Hb.inn x y hxy] at hi1
    rw [show C + s2 • (C + y - C) - (C + (p • x + q • y)) = (-p) • x + (s2 - q) • y by module,
      Hb.nsq x y hxy] at hd2
    rw [show C + s2 • (C + y - C) - (C + (p • x + q • y)) = (-p) • x + (s2 - q) • y by module,
      show C + y - C = (0 : ℝ) • x + (1 : ℝ) • y by module, Hb.inn x y hxy] at hi2
    rw [show C + x + s3 • (C + y - (C + x)) - (C + (p • x + q • y))
      = (1 - s3 - p) • x + (s3 - q) • y by module, Hb.nsq x y hxy] at hd3
    rw [show C + x + s3 • (C + y - (C + x)) - (C + (p • x + q • y))
      = (1 - s3 - p) • x + (s3 - q) • y by module, hxy', Hb.inn x y hxy] at hi3
    rw [← hbdef, ← hadef] at hd1 hd2 hd3 hi1 hi2 hi3
    have hb2 : 0 < b ^ 2 := by positivity
    have ha2 : 0 < a ^ 2 := by positivity
    have hsp : s1 = p := by
      have : (s1 - p) * b ^ 2 = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right hb2.ne'; linarith
    have hsq : s2 = q := by
      have : (s2 - q) * a ^ 2 = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right ha2.ne'; linarith
    subst hsp hsq
    have hpb : s1 * b = r := by
      have : (s1 * b) ^ 2 = r ^ 2 := by have := hd2; ring_nf at this ⊢; linarith
      have h0 : 0 ≤ s1 * b := by positivity
      exact (pow_left_inj₀ h0 hr0.le two_ne_zero).mp this
    have hqa : s2 * a = r := by
      have : (s2 * a) ^ 2 = r ^ 2 := by have := hd1; ring_nf at this ⊢; linarith
      have h0 : 0 ≤ s2 * a := by positivity
      exact (pow_left_inj₀ h0 hr0.le two_ne_zero).mp this
    set α := 1 - s3 - s1
    set β := s3 - s2
    have E1 : α * b ^ 2 = β * a ^ 2 := by linarith
    have E3 : α ^ 2 * b ^ 2 + β ^ 2 * a ^ 2 = r ^ 2 := by linarith
    have k1 : (α + β) * b ^ 2 = β * c ^ 2 := by linear_combination E1 - β * hc2
    have k2 : β ^ 2 * a ^ 2 * c ^ 2 = r ^ 2 * b ^ 2 := by
      linear_combination β ^ 2 * a ^ 2 * hc2 + b ^ 2 * E3 - (α * b ^ 2 + β * a ^ 2) * E1
    have k3 : (α + β) ^ 2 * a ^ 2 * b ^ 2 = r ^ 2 * c ^ 2 := by
      have : b ^ 2 * ((α + β) ^ 2 * a ^ 2 * b ^ 2 - r ^ 2 * c ^ 2) = 0 := by
        linear_combination a ^ 2 * ((α + β) * b ^ 2 + β * c ^ 2) * k1 + c ^ 2 * k2
      have := (mul_eq_zero.mp this).resolve_left hb2.ne'; linarith
    have k4 : (α + β) * a * b = a * b - r * a - r * b := by
      simp only [α, β]; linear_combination (-a) * hpb - b * hqa
    have k5 : (a * b - r * a - r * b - r * c) * (a * b - r * a - r * b + r * c) = 0 := by
      linear_combination k3 - ((α + β) * a * b + (a * b - r * a - r * b)) * k4
    have hrb : r ≤ b := by nlinarith
    have habc : 0 < a + b + c := by linarith
    have habc' : 0 < a + b - c := by nlinarith
    rcases mul_eq_zero.mp k5 with h | h
    · have : (2 * r - (a + b - c)) * (a + b + c) = 0 := by linear_combination (-2) * h + hc2
      have := (mul_eq_zero.mp this).resolve_right habc.ne'; linarith
    · have : (2 * r - (a + b + c)) * (a + b - c) = 0 := by linear_combination (-2) * h + hc2
      have := (mul_eq_zero.mp this).resolve_right habc'.ne'; linarith

/-! ### §39 -/

-- c27 (§39, measuring a tree or tower by lying face down and backing away until the top is seen): not statable.

end OldestOpen.Listed.r4u10
