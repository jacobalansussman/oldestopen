import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
Conventions (half a of unit r3u47: Heron, *Definitions*; Marcus Junius Nipsus, *Podismus*; Diophantus,
porisms quoted in *Arithmetica* V; Katyayana, *Sulbasutra*).

* Plane geometry is in `Pt` (`OldestOpen.Euclid`). A rectangle `ABCD` (`Ha.IsRect`) has corner `A`, sides
  `AB` (the breadth) and `AD` (the length) perpendicular and of positive length, and `C = B + (D - A)`;
  its diagonal is `AC`. A square (`Ha.IsSquare`) is a rectangle with `AB = AD`.
* "The cord `PQ` produces (karani) a figure" = the square erected on `PQ` (`Ha.sqOn P Q`, a region of the
  plane) has that area; areas are `area` (Lebesgue measure) of the actual region.
* The circumference of a circle of radius `r` is `2πr`; the circle (as a figure) is the closed disc.
* The interior angle of a regular `n`-gon is `(n - 2)π / n`.
* For a polygon with right angles (c06) the plane is `ℂ`, so that turning at a vertex is the oriented angle
  `arg ((P (k+2) - P (k+1)) / (P (k+1) - P k))`; a vertex has a right interior angle when the polygon,
  traversed in its own sense, turns there by a right angle (all turns `+π/2`, or all `-π/2`).
* Diophantus' numbers are positive rationals; a "square" is the square of a rational.
* "Rational" (Heron, Def. 136, 35): commensurable in length with the assumed unit `u`, i.e. `q * u`, `q : ℚ`;
  "rational only in square": the square is a rational multiple of `u ^ 2`.
-/

namespace OldestOpen.Listed.r3u47

open OldestOpen.Euclid EuclideanGeometry Real
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2 area_pgram area_tri affInd_iff norm_mul_sin)

namespace Ha

/-- Rotation of a vector of the plane by a right angle. -/
noncomputable def rot (v : Pt) : Pt := !₂[-(v 1), v 0]

/-- The square erected on the segment `PQ`. -/
noncomputable def sqOn (P Q : Pt) : Set Pt :=
  convexHull ℝ {P, Q, Q + rot (Q - P), P + rot (Q - P)}

/-- A rectangle `ABCD` with corner `A`, breadth `AB`, length `AD`. -/
def IsRect (A B C D : Pt) : Prop :=
  A ≠ B ∧ A ≠ D ∧ inner ℝ (B - A) (D - A) = 0 ∧ C = B + (D - A)

/-- A square `ABCD`. -/
def IsSquare (A B C D : Pt) : Prop := IsRect A B C D ∧ dist A B = dist A D

/-- A rational square. -/
abbrev IsSq (q : ℚ) : Prop := ∃ r : ℚ, q = r ^ 2

lemma dist_sq (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma area_sqOn (P Q : Pt) : area (sqOn P Q) = dist P Q ^ 2 := by
  rw [sqOn, area_pgram (a := P) (b := Q) (c := Q + rot (Q - P)) (d := P + rot (Q - P)) (by abel),
    show P + rot (Q - P) - P = rot (Q - P) by abel, dist_sq]
  have hdet : det2 (Q - P) (rot (Q - P)) = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
    simp [det2, rot]; ring
  rw [hdet, abs_of_nonneg (by positivity)]

lemma rect_diag {A B C D : Pt} (h : IsRect A B C D) :
    dist A C ^ 2 = dist A B ^ 2 + dist A D ^ 2 := by
  obtain ⟨-, -, hi, hC⟩ := h
  rw [dist_comm A C, dist_comm A B, dist_comm A D, dist_eq_norm C A, dist_eq_norm B A, dist_eq_norm D A, hC,
    show B + (D - A) - A = (B - A) + (D - A) by abel, norm_add_sq_real, hi]
  ring

lemma norm_comb {w u : Pt} (h : inner ℝ w u = 0) (x y : ℝ) :
    ‖x • w + y • u‖ ^ 2 = x ^ 2 * ‖w‖ ^ 2 + y ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

lemma no_sq_two {a b : ℚ} (hb : b ≠ 0) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  have hb' : ((b : ℝ)) ^ 2 ≠ 0 := by exact_mod_cast pow_ne_zero 2 hb
  have e : (2 : ℝ) = (((|a / b| : ℚ)) : ℝ) ^ 2 := by
    push_cast
    rw [sq_abs, div_pow, eq_div_iff hb']
    exact_mod_cast h.symm
  apply irrational_sqrt_two
  refine ⟨|a / b|, ?_⟩
  rw [e, Real.sqrt_sq (by exact_mod_cast abs_nonneg (a / b))]

lemma step_pos {x y : ℂ} (hn : ‖y‖ = ‖x‖) (h : Complex.arg (y / x) = π / 2) : y = Complex.I * x := by
  obtain ⟨hre, him⟩ := Complex.arg_eq_pi_div_two_iff.mp h
  have hx : x ≠ 0 := by rintro rfl; simp at him
  have h1 : ‖y / x‖ = 1 := by rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr hx)]
  have h2 : (y / x).im = 1 := by
    have h3 := Complex.sq_norm (y / x)
    rw [h1, Complex.normSq_apply, hre] at h3
    nlinarith
  have hz : y / x = Complex.I := Complex.ext (by simpa using hre) (by simpa using h2)
  rw [← hz]
  exact (div_mul_cancel₀ y hx).symm

lemma step_neg {x y : ℂ} (hn : ‖y‖ = ‖x‖) (h : Complex.arg (y / x) = -(π / 2)) :
    y = -Complex.I * x := by
  obtain ⟨hre, him⟩ := Complex.arg_eq_neg_pi_div_two_iff.mp h
  have hx : x ≠ 0 := by rintro rfl; simp at him
  have h1 : ‖y / x‖ = 1 := by rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr hx)]
  have h2 : (y / x).im = -1 := by
    have h3 := Complex.sq_norm (y / x)
    rw [h1, Complex.normSq_apply, hre] at h3
    nlinarith
  have hz : y / x = -Complex.I := Complex.ext (by simpa using hre) (by simpa using h2)
  rw [← hz]
  exact (div_mul_cancel₀ y hx).symm

end Ha

/-- `hero-definitions-136-27` (Heron, *Definitions* 136, 27): "It is impossible to find a square number that is
double a square number, or an isosceles right-angled triangle whose hypotenuse is equal [in numbers] to the two
sides enclosing the right angle." No positive whole numbers `m, n` with `m² = 2n²`, and no isosceles right
triangle with legs `a` and hypotenuse `h` whole numbers (`h² = a² + a²`). -/
def c01 : Prop :=
  (¬ ∃ m n : ℕ, 0 < n ∧ m ^ 2 = 2 * n ^ 2) ∧ (¬ ∃ a h : ℕ, 0 < a ∧ h ^ 2 = a ^ 2 + a ^ 2)

theorem c01_true : c01 := by
  have key : ¬ ∃ m n : ℕ, 0 < n ∧ m ^ 2 = 2 * n ^ 2 := by
    rintro ⟨m, n, hn, hmn⟩
    apply Ha.no_sq_two (a := (m : ℚ)) (b := (n : ℚ)) (by exact_mod_cast hn.ne')
    exact_mod_cast hmn
  refine ⟨key, ?_⟩
  rintro ⟨a, h, ha, hh⟩
  exact key ⟨h, a, ha, by rw [hh]; ring⟩

/-- `hero-definitions-136-30` (Heron, *Definitions* 136, 30): "It is possible to prove that curvilinear figures
are equal to rectilinear ones. So Archimedes proved that every circle is equal to a triangle when its radius is
equal to one of the sides enclosing the right angle, and the circumference to the base." For every circle (closed
disc, radius `r > 0`) and every triangle `ABC` with a right angle at `B`, `BA = r`, `BC = 2πr`, the areas are
equal. -/
def c02 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → ∀ A B C : Pt, ∠ A B C = π / 2 → dist B A = r → dist B C = 2 * π * r →
    area (Metric.closedBall O r) = area (convexHull ℝ {A, B, C})

theorem c02_true : c02 := by
  intro O r hr A B C hang hA hC
  have h1 : area (Metric.closedBall O r) = π * r ^ 2 := by
    rw [area, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  have hs := norm_mul_sin (A - B) (C - B)
  have hang' : InnerProductGeometry.angle (A - B) (C - B) = π / 2 := hang
  rw [hang', Real.sin_pi_div_two, mul_one, ← dist_eq_norm A B, ← dist_eq_norm C B, dist_comm A B,
    dist_comm C B, hA, hC] at hs
  have hdet : det2 (A - B) (C - B) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hs
    have := mul_pos (mul_pos hr hr) Real.pi_pos
    nlinarith
  have hind : AffineIndependent ℝ ![B, A, C] := affInd_iff.mpr hdet
  have hset : ({A, B, C} : Set Pt) = {B, A, C} := Set.insert_comm A B {C}
  rw [h1, hset, area_tri hind, ← hs]
  ring

/-- `hero-definitions-136-35` (Heron, *Definitions* 136, 35): "If the side of the square is assumed rational,
the diameter turns out rational only in square; for in length it turns out irrational; and conversely, if the
diameter is rational, the side is rational only in square." With unit `u > 0`: for every square `ABCD` with
diagonal `AC`, if `AB` is a rational multiple of `u` then `AC²` is a rational multiple of `u²` and `AC` is not a
rational multiple of `u`; and conversely with `AB`, `AC` exchanged. -/
def c03 : Prop :=
  ∀ (u : ℝ), 0 < u → ∀ A B C D : Pt, Ha.IsSquare A B C D →
    ((∃ q : ℚ, dist A B = q * u) →
      (∃ q : ℚ, dist A C ^ 2 = q * u ^ 2) ∧ ¬ ∃ q : ℚ, dist A C = q * u) ∧
    ((∃ q : ℚ, dist A C = q * u) →
      (∃ q : ℚ, dist A B ^ 2 = q * u ^ 2) ∧ ¬ ∃ q : ℚ, dist A B = q * u)

theorem c03_true : c03 := by
  intro u hu A B C D hS
  obtain ⟨hR, hsq⟩ := hS
  have hd : dist A C ^ 2 = 2 * dist A B ^ 2 := by rw [Ha.rect_diag hR, ← hsq]; ring
  have hpos : 0 < dist A B := dist_pos.mpr hR.1
  have key : ∀ q q' : ℚ, q ≠ 0 → ((q' : ℝ) * u) ^ 2 ≠ 2 * ((q : ℝ) * u) ^ 2 := by
    intro q q' hq h
    apply Ha.no_sq_two hq (a := q')
    have hu2 : u ^ 2 ≠ 0 := by positivity
    have h' : ((q' : ℝ)) ^ 2 * u ^ 2 = (2 * (q : ℝ) ^ 2) * u ^ 2 := by linear_combination h
    exact_mod_cast mul_right_cancel₀ hu2 h'
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    refine ⟨⟨2 * q ^ 2, ?_⟩, ?_⟩
    · rw [hd, hq]; push_cast; ring
    · rintro ⟨q', hq'⟩
      have hq0 : q ≠ 0 := by
        rintro rfl
        have h0 : dist A B = 0 := by rw [hq]; simp
        linarith
      exact key q q' hq0 (by rw [← hq', ← hq, hd])
  · rintro ⟨q, hq⟩
    refine ⟨⟨q ^ 2 / 2, ?_⟩, ?_⟩
    · have : dist A B ^ 2 = dist A C ^ 2 / 2 := by rw [hd]; ring
      rw [this, hq]; push_cast; ring
    · rintro ⟨q', hq'⟩
      have hq0 : q' ≠ 0 := by
        rintro rfl
        have h0 : dist A B = 0 := by rw [hq']; simp
        linarith
      exact key q' q hq0 (by rw [← hq, ← hq', hd])

/-- `hero-definitions-136-45` (Heron, *Definitions* 136, 45): "There are only three polygons that can fill the
space round a point: an equilateral triangle, a square, and the equilateral and equiangular hexagon." For a
regular `n`-gon (`n ≥ 3`, interior angle `(n-2)π/n`), some number of copies fill the angle round a point
(`k` angles make `2π`) exactly when `n` is 3, 4 or 6. -/
def c04 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ((∃ k : ℕ, (k : ℝ) * (((n : ℝ) - 2) * π / n) = 2 * π) ↔ (n = 3 ∨ n = 4 ∨ n = 6))

theorem c04_true : c04 := by
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
    have e : (k : ℝ) * ((((j + 3 : ℕ) : ℝ) - 2) * π / ((j + 3 : ℕ) : ℝ)) =
        ((k : ℝ) * (j + 1) / (j + 3)) * π := by
      push_cast; ring
    rw [e] at hk
    have h2 := mul_right_cancel₀ Real.pi_ne_zero hk
    rw [div_eq_iff (by positivity)] at h2
    have h3 : k * (j + 1) = 2 * (j + 3) := by exact_mod_cast h2
    have hk3 : 3 ≤ k := by
      by_contra hc
      push_neg at hc
      interval_cases k <;> omega
    have hj : j ≤ 3 := by nlinarith
    interval_cases j <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨6, by push_cast; ring⟩
    · exact ⟨4, by push_cast; ring⟩
    · exact ⟨3, by push_cast; ring⟩

/-- `hero-definitions-136-48` (Heron, *Definitions* 136, 48): "e.g. an isosceles triangle is assumed: in every
isosceles triangle the angles at the base are equal to one another, and: a triangle that has the angles at the
base equal is isosceles. Another conversion: in every triangle that has two angles equal, the opposite sides are
also equal, and conversely likewise." For every triangle `ABC`: `AB = AC` iff `∠ABC = ∠ACB`. -/
def c05 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → (dist A B = dist A C ↔ ∠ A B C = ∠ A C B)

theorem c05_true : c05 := fun A B C h =>
  ⟨fun e => (OldestOpen.Euclid.BookI.Prop05_true A B C h e).1,
    fun e => OldestOpen.Euclid.BookI.Prop06_true A B C h e⟩

/-- `hero-definitions-136-55` (Heron, *Definitions* 136, 55): "Of all figures the square is the only one that
has equal sides and right angles." A closed polygon `P 0, ..., P (n-1)` (`n ≥ 3`, distinct vertices, indices
mod `n`) in `ℂ` with all sides equal and a right interior angle at every vertex (it turns by `+π/2` at every
vertex, or by `-π/2` at every vertex) has four vertices. -/
def c06 : Prop :=
  ∀ (n : ℕ) (P : ℕ → ℂ), 3 ≤ n → (∀ k, P (k + n) = P k) →
    (∀ i j, i < n → j < n → P i = P j → i = j) →
    (∀ k, ‖P (k + 2) - P (k + 1)‖ = ‖P (k + 1) - P k‖) →
    ((∀ k, Complex.arg ((P (k + 2) - P (k + 1)) / (P (k + 1) - P k)) = π / 2) ∨
      (∀ k, Complex.arg ((P (k + 2) - P (k + 1)) / (P (k + 1) - P k)) = -(π / 2))) →
    n = 4

theorem c06_true : c06 := by
  intro n P hn hper hinj hlen hturn
  obtain ⟨w, hw2, hs⟩ : ∃ w : ℂ, w ^ 2 = -1 ∧
      ∀ k, P (k + 2) - P (k + 1) = w * (P (k + 1) - P k) := by
    rcases hturn with h | h
    · exact ⟨Complex.I, Complex.I_sq, fun k => Ha.step_pos (hlen k) (h k)⟩
    · exact ⟨-Complex.I, by rw [neg_sq, Complex.I_sq], fun k => Ha.step_neg (hlen k) (h k)⟩
  have h0 : P 1 - P 0 ≠ 0 := by
    intro h
    have := hinj 1 0 (by omega) (by omega) (sub_eq_zero.mp h)
    omega
  have e1 : P 2 - P 1 = w * (P 1 - P 0) := hs 0
  have e2 : P 3 - P 2 = w * (P 2 - P 1) := hs 1
  have e3 : P 4 - P 3 = w * (P 3 - P 2) := hs 2
  have h3 : P 3 - P 0 = w * (P 1 - P 0) := by
    linear_combination e2 + (1 + w) * e1 + (P 1 - P 0) * hw2
  have h32 : P 3 - P 2 = -(P 1 - P 0) := by
    linear_combination e2 + w * e1 + (P 1 - P 0) * hw2
  have h4 : P 4 = P 0 := by linear_combination e3 + h3 + w * h32
  by_contra hne
  rcases (show n = 3 ∨ 5 ≤ n by omega) with rfl | h5
  · have hp : P 3 = P 0 := hper 0
    rw [hp, sub_self] at h3
    have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw2
    exact h0 ((mul_eq_zero.mp h3.symm).resolve_left hw0)
  · have := hinj 4 0 (by omega) (by omega) h4
    omega

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-p1a`: For a triangle obtuse at B, the foot of the perpendicular from A lies on CB produced beyond B at distance (AC^2-BC^2-AB^2)/2/BC. -/
def c07 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → π / 2 < ∠ A B C →
    ∀ t : ℝ, inner ℝ (A - (B + t • (C - B))) (C - B) = 0 →
      t < 0 ∧
        dist B (B + t • (C - B)) = (dist A C ^ 2 - dist B C ^ 2 - dist A B ^ 2) / 2 / dist B C

theorem c07_true : c07 := by
  intro A B C hind hob t ht
  have hBC : B ≠ C := fun h => by
    have := hind.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
    simp [h] at this
  have hu : 0 < ‖C - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBC.symm)
  have hq : inner ℝ (A - B) (C - B) < 0 := by
    have hcos : Real.cos (∠ A B C) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hob
        (by linarith [EuclideanGeometry.angle_le_pi A B C, Real.pi_pos])
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle] at hcos
    simp only [vsub_eq_sub] at hcos
    by_contra hc
    push_neg at hc
    exact absurd hcos (not_lt.mpr (div_nonneg hc (by positivity)))
  rw [show A - (B + t • (C - B)) = (A - B) - t • (C - B) by abel, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at ht
  have htneg : t < 0 := by nlinarith [mul_pos hu hu]
  refine ⟨htneg, ?_⟩
  rw [dist_eq_norm B (B + t • (C - B)), show B - (B + t • (C - B)) = -(t • (C - B)) by abel, norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_neg htneg, dist_eq_norm A C,
    show A - C = (A - B) - (C - B) by abel, norm_sub_sq_real, dist_comm B C, dist_eq_norm C B,
    dist_eq_norm A B, div_div, eq_div_iff (mul_pos two_pos hu).ne']
  linear_combination 2 * ht

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-p1b`: In the obtuse triangle of c07, AD = sqrt(AB^2 - BD^2). -/
def c08 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → π / 2 < ∠ A B C →
    ∀ t : ℝ, inner ℝ (A - (B + t • (C - B))) (C - B) = 0 →
      dist A (B + t • (C - B)) = Real.sqrt (dist A B ^ 2 - dist B (B + t • (C - B)) ^ 2)

theorem c08_true : c08 := by
  intro A B C _ _ t ht
  rw [show A - (B + t • (C - B)) = (A - B) - t • (C - B) by abel, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at ht
  have key : dist A B ^ 2 - dist B (B + t • (C - B)) ^ 2 = dist A (B + t • (C - B)) ^ 2 := by
    rw [dist_eq_norm A B, dist_eq_norm B (B + t • (C - B)), dist_eq_norm A (B + t • (C - B)),
      show B - (B + t • (C - B)) = -(t • (C - B)) by abel,
      show A - (B + t • (C - B)) = (A - B) - t • (C - B) by abel,
      norm_neg, norm_sub_sq_real (A - B) (t • (C - B)), real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linear_combination (2 * t) * ht
  rw [key, Real.sqrt_sq dist_nonneg]

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-p5-rule`: For odd n >= 3, b=(n^2-1)/2 > 0 and n^2+b^2=(b+1)^2. -/
def c09 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n →
    0 < (n ^ 2 - 1) / 2 ∧ n ^ 2 + ((n ^ 2 - 1) / 2) ^ 2 = ((n ^ 2 - 1) / 2 + 1) ^ 2

theorem c09_true : c09 := by
  rintro n ⟨k, rfl⟩ hn
  have e : ((2 * k + 1) ^ 2 - 1) / 2 = 2 * k ^ 2 + 2 * k := by
    have : (2 * k + 1) ^ 2 - 1 = 2 * (2 * k ^ 2 + 2 * k) := by
      rw [Nat.sub_eq_iff_eq_add (Nat.one_le_iff_ne_zero.mpr (by positivity))]
      ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [e]
  refine ⟨by nlinarith, by ring⟩

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-p6-rule`: For every even n >= 4, (n/2)^2 - 1 > 0 and n^2 + ((n/2)^2-1)^2 is the square of a whole number. -/
def c10 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → 0 < (n / 2) ^ 2 - 1 ∧ ∃ h : ℕ, n ^ 2 + ((n / 2) ^ 2 - 1) ^ 2 = h ^ 2

theorem c10_true : c10 := by
  rintro n ⟨k, rfl⟩ hn
  have e : (k + k) / 2 = k := by omega
  rw [e]
  have hk : 2 ≤ k := by omega
  obtain ⟨m, hm⟩ : ∃ m, k ^ 2 = m + 1 :=
    ⟨k ^ 2 - 1, by have : 1 ≤ k ^ 2 := by nlinarith
                   omega⟩
  rw [hm, Nat.add_sub_cancel]
  refine ⟨by nlinarith, m + 2, ?_⟩
  have : (k + k) ^ 2 = 4 * (m + 1) := by rw [← hm]; ring
  rw [this]
  ring

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-p7-rule`: For every triangle ABC with sides a, b, c and s = (a+b+c)/2, the area of the triangle is sqrt(s(s-a)(s-b)(s-c)). -/
def c11 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∀ a b c s : ℝ, a = dist B C → b = dist C A → c = dist A B → s = (a + b + c) / 2 →
      area (convexHull ℝ {A, B, C}) = Real.sqrt (s * (s - a) * (s - b) * (s - c))

theorem c11_true : c11 := by
  intro A B C h a b c s ha hb hc hs
  rw [area_tri h]
  have ka : a ^ 2 = (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2 := by rw [ha, Ha.dist_sq]
  have kb : b ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by rw [hb, Ha.dist_sq]
  have kc : c ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by rw [hc, Ha.dist_sq]
  have key : s * (s - a) * (s - b) * (s - c) =
      (2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - (a ^ 2) ^ 2 - (b ^ 2) ^ 2
        - (c ^ 2) ^ 2) / 16 := by
    rw [hs]; ring
  rw [key, ka, kb, kc, ← Real.sqrt_sq (by positivity : 0 ≤ |det2 (B - A) (C - A)| / 2)]
  congr 1
  rw [div_pow, sq_abs]
  simp only [det2, PiLp.sub_apply]
  ring

/-- `diophantus-porisms-por1` (Diophantus, *Arithmetica* V.3, quoting the *Porisms*): "if two numbers, each of
them and their product, with the same given number make a square, they have arisen from two consecutive
squares." For positive rationals `a, x, y`: if `x + a`, `y + a`, `xy + a` are squares, then `x + a`, `y + a`
are `m²` and `(m+1)²` in some order, for a positive rational `m` (consecutive squares are squares of positive
numbers `m`, `m + 1`). -/
def c12 : Prop :=
  ∀ a x y : ℚ, 0 < a → 0 < x → 0 < y → Ha.IsSq (x + a) → Ha.IsSq (y + a) → Ha.IsSq (x * y + a) →
    ∃ m : ℚ, 0 < m ∧ ((x + a = m ^ 2 ∧ y + a = (m + 1) ^ 2) ∨ (y + a = m ^ 2 ∧ x + a = (m + 1) ^ 2))

theorem c12_false : ¬ c12 := by
  intro h
  obtain ⟨m, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h 1 3 120 (by norm_num) (by norm_num) (by norm_num)
    ⟨2, by norm_num⟩ ⟨11, by norm_num⟩ ⟨19, by norm_num⟩
  · have hm : m = 58 := by linear_combination (h1 - h2) / 2
    subst hm
    norm_num at h1
  · have hm : m = -59 := by linear_combination (h1 - h2) / 2
    subst hm
    norm_num at h1

/-- `diophantus-porisms-por2` (Diophantus, *Arithmetica* V.5, quoting the *Porisms*): "To any two consecutive
squares there is found another number, which is twice their sum and greater by two, which makes the greatest of
three numbers, such that the product of any two, whether it takes in their sum or the remaining one, makes a
square." For every positive rational `m`, with `a = m²`, `b = (m+1)²`, `c = 2(a+b)+2`: `c` is the greatest, and
`ab+a+b`, `ab+c`, `ac+a+c`, `ac+b`, `bc+b+c`, `bc+a` are squares. -/
def c13 : Prop :=
  ∀ m : ℚ, 0 < m → ∀ a b c : ℚ, a = m ^ 2 → b = (m + 1) ^ 2 → c = 2 * (a + b) + 2 →
    a < c ∧ b < c ∧
    Ha.IsSq (a * b + (a + b)) ∧ Ha.IsSq (a * b + c) ∧
    Ha.IsSq (a * c + (a + c)) ∧ Ha.IsSq (a * c + b) ∧
    Ha.IsSq (b * c + (b + c)) ∧ Ha.IsSq (b * c + a)

theorem c13_true : c13 := by
  intro m hm a b c ha hb hc
  subst ha hb
  subst hc
  refine ⟨by nlinarith, by nlinarith, ⟨m ^ 2 + m + 1, by ring⟩, ⟨m ^ 2 + m + 2, by ring⟩,
    ⟨2 * m ^ 2 + m + 2, by ring⟩, ⟨2 * m ^ 2 + m + 1, by ring⟩,
    ⟨2 * (m + 1) ^ 2 - (m + 1) + 2, by ring⟩, ⟨2 * (m + 1) ^ 2 - (m + 1) + 1, by ring⟩⟩

/-- `diophantus-porisms-por3` (Diophantus, *Arithmetica* V.16, quoting the *Porisms*): "the difference of any two
cubes is [the sum of two] cubes" (the bracketed words are the editor's supplement of a gap). For positive
rationals `b < a` there are positive rationals `x, y` with `a³ - b³ = x³ + y³`. -/
def c14 : Prop :=
  ∀ a b : ℚ, 0 < b → b < a → ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ a ^ 3 - b ^ 3 = x ^ 3 + y ^ 3

/-- `katyayana-sulbasutra-1-2`: For distinct pegs P,Q there are R != R', constructible from P,Q, each at distance PQ from both pegs, with RR' perpendicular to PQ. -/
def c15 : Prop :=
  ∀ P Q : Pt, P ≠ Q → ∃ R R' : Pt, Constructible {P, Q} R ∧ Constructible {P, Q} R' ∧ R ≠ R' ∧
    dist R P = dist P Q ∧ dist R Q = dist P Q ∧ dist R' P = dist P Q ∧ dist R' Q = dist P Q ∧
    inner ℝ (R' - R) (Q - P) = 0

theorem c15_true : c15 := by
  intro P Q hPQ
  obtain ⟨w, hw, hn⟩ := OldestOpen.Euclid.BookI.Prop09to12Aux.exists_apex_vector P Q
  have hP : Constructible {P, Q} P := .of_mem (by simp)
  have hQ : Constructible {P, Q} Q := .of_mem (by simp)
  have hw' : inner ℝ (-w) (Q - P) = 0 := by rw [inner_neg_left, hw, neg_zero]
  have hn' : ‖-w‖ ^ 2 = 3 / 4 * ‖Q - P‖ ^ 2 := by rw [norm_neg, hn]
  have hQP : 0 < ‖Q - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPQ.symm)
  have hd : ∀ x y : ℝ, x ^ 2 = 1 → y ^ 2 = 1 / 4 → ‖x • w + y • (Q - P)‖ = dist P Q := by
    intro x y hx hy
    rw [dist_comm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Ha.norm_comb hw, hx, hy, hn]
    ring
  refine ⟨midpoint ℝ P Q + w, midpoint ℝ P Q + -w,
    OldestOpen.Euclid.BookI.Prop09to12Aux.constructible_apex hP hQ hPQ hw hn,
    OldestOpen.Euclid.BookI.Prop09to12Aux.constructible_apex hP hQ hPQ hw' hn', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : w = -w := add_left_cancel h
    have h2 : w + w = 0 := by nth_rewrite 2 [h1]; exact add_neg_cancel w
    have h0 : w = 0 := by
      rw [← two_smul ℝ w] at h2
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [h0, norm_zero] at hn
    nlinarith
  · rw [dist_eq_norm, show midpoint ℝ P Q + w - P = (1 : ℝ) • w + (1 / 2 : ℝ) • (Q - P) by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module]
    exact hd 1 (1 / 2) (by norm_num) (by norm_num)
  · rw [dist_eq_norm, show midpoint ℝ P Q + w - Q = (1 : ℝ) • w + (-1 / 2 : ℝ) • (Q - P) by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module]
    exact hd 1 (-1 / 2) (by norm_num) (by norm_num)
  · rw [dist_eq_norm, show midpoint ℝ P Q + -w - P = (-1 : ℝ) • w + (1 / 2 : ℝ) • (Q - P) by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module]
    exact hd (-1) (1 / 2) (by norm_num) (by norm_num)
  · rw [dist_eq_norm, show midpoint ℝ P Q + -w - Q = (-1 : ℝ) • w + (-1 / 2 : ℝ) • (Q - P) by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module]
    exact hd (-1) (-1 / 2) (by norm_num) (by norm_num)
  · rw [show midpoint ℝ P Q + -w - (midpoint ℝ P Q + w) = (-2 : ℝ) • w by module,
      real_inner_smul_left, hw, mul_zero]

/-- `katyayana-sulbasutra-2-4`: For every rectangle with breadth p>0 and length 3p, the square on the diagonal has area 10p^2. -/
def c16 : Prop :=
  ∀ (p : ℝ) (A B C D : Pt), 0 < p → Ha.IsRect A B C D → dist A B = p → dist A D = 3 * p →
    area (Ha.sqOn A C) = 10 * p ^ 2

theorem c16_true : c16 := by
  intro p A B C D _ h hAB hAD
  rw [Ha.area_sqOn, Ha.rect_diag h, hAB, hAD]
  ring

/-- `katyayana-sulbasutra-2-5`: For every rectangle with breadth 2p and length 6p (p>0), the square on the diagonal has area 40p^2. -/
def c17 : Prop :=
  ∀ (p : ℝ) (A B C D : Pt), 0 < p → Ha.IsRect A B C D → dist A B = 2 * p → dist A D = 6 * p →
    area (Ha.sqOn A C) = 40 * p ^ 2

theorem c17_true : c17 := by
  intro p A B C D _ h hAB hAD
  rw [Ha.area_sqOn, Ha.rect_diag h, hAB, hAD]
  ring

/-- `katyayana-sulbasutra-2-7`: For every rectangle with breadth AB < length AD, the square on the diagonal AC has the area of the squares on AB and AD together. -/
def c18 : Prop :=
  ∀ A B C D : Pt, Ha.IsRect A B C D → dist A B < dist A D →
    area (Ha.sqOn A C) = area (Ha.sqOn A B) + area (Ha.sqOn A D)

theorem c18_true : c18 := by
  intro A B C D h _
  rw [Ha.area_sqOn, Ha.area_sqOn, Ha.area_sqOn, Ha.rect_diag h]

/-- `katyayana-sulbasutra-2-8`: For every square ABCD, the square on the diagonal AC has twice the area of the square on AB. -/
def c19 : Prop :=
  ∀ A B C D : Pt, Ha.IsSquare A B C D → area (Ha.sqOn A C) = 2 * area (Ha.sqOn A B)

theorem c19_true : c19 := by
  intro A B C D h
  rw [Ha.area_sqOn, Ha.area_sqOn, Ha.rect_diag h.1, ← h.2]
  ring

/-- `katyayana-sulbasutra-2-10`: For every rectangle whose length produces twice what its breadth produces, the diagonal produces three times that. -/
def c20 : Prop :=
  ∀ A B C D : Pt, Ha.IsRect A B C D → area (Ha.sqOn A D) = 2 * area (Ha.sqOn A B) →
    area (Ha.sqOn A C) = 3 * area (Ha.sqOn A B)

theorem c20_true : c20 := by
  intro A B C D h hD
  rw [Ha.area_sqOn, Ha.area_sqOn] at hD
  rw [Ha.area_sqOn, Ha.area_sqOn, Ha.rect_diag h, hD]
  ring

/-- `katyayana-sulbasutra-2-11`: For a measure PQ: the square on PQ/3 is a ninth of the square on PQ; and a rectangle of breadth PQ/3 whose length produces twice its breadth has a diagonal producing three ninths of the square on PQ. -/
def c21 : Prop :=
  ∀ P Q : Pt, P ≠ Q →
    (∀ R T : Pt, dist R T = dist P Q / 3 → area (Ha.sqOn R T) = area (Ha.sqOn P Q) / 9) ∧
    (∀ A B C D : Pt, Ha.IsRect A B C D → dist A B = dist P Q / 3 →
      area (Ha.sqOn A D) = 2 * area (Ha.sqOn A B) →
        area (Ha.sqOn A C) = 3 * (area (Ha.sqOn P Q) / 9))

theorem c21_true : c21 := by
  intro P Q _
  refine ⟨fun R T h => ?_, fun A B C D h hAB hD => ?_⟩
  · rw [Ha.area_sqOn, Ha.area_sqOn, h]; ring
  · rw [Ha.area_sqOn, Ha.area_sqOn] at hD
    rw [Ha.area_sqOn, Ha.area_sqOn, Ha.rect_diag h, hD, hAB]
    ring

/-- `katyayana-sulbasutra-2-13`: For squares on PQ < RT, the rectangle with sides PQ, RT has a diagonal whose square equals both squares together. -/
def c22 : Prop :=
  ∀ P Q R T A B C D : Pt, P ≠ Q → dist P Q < dist R T → Ha.IsRect A B C D → dist A B = dist P Q →
    dist A D = dist R T → area (Ha.sqOn A C) = area (Ha.sqOn P Q) + area (Ha.sqOn R T)

theorem c22_true : c22 := by
  intro P Q R T A B C D _ _ h hAB hAD
  rw [Ha.area_sqOn, Ha.area_sqOn, Ha.area_sqOn, Ha.rect_diag h, hAB, hAD]

/-- `katyayana-sulbasutra-3-1`: For the strip AEFD of a square (AE < AD) there is a constructible G on AD with EG = EF such that the square on AG is the larger square less the smaller. -/
def c23 : Prop :=
  ∀ A E F D : Pt, Ha.IsRect A E F D → dist A E < dist A D →
    ∃ G : Pt, Constructible {A, E, F, D} G ∧ Wbtw ℝ A G D ∧ dist E G = dist E F ∧
      area (Ha.sqOn A G) = area (Ha.sqOn A D) - area (Ha.sqOn A E)

theorem c23_true : c23 := by
  intro A E F D hR hlt
  obtain ⟨hAE, hAD, hi, hF⟩ := hR
  have hb : 0 < ‖D - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAD.symm)
  have hab : ‖E - A‖ < ‖D - A‖ := by
    rwa [dist_comm A E, dist_eq_norm E A, dist_comm A D, dist_eq_norm D A] at hlt
  obtain ⟨t, ht0, ht1, htb⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t ^ 2 * ‖D - A‖ ^ 2 = ‖D - A‖ ^ 2 - ‖E - A‖ ^ 2 := by
    refine ⟨Real.sqrt (‖D - A‖ ^ 2 - ‖E - A‖ ^ 2) / ‖D - A‖, by positivity, ?_, ?_⟩
    · rw [div_le_one hb]
      calc Real.sqrt (‖D - A‖ ^ 2 - ‖E - A‖ ^ 2) ≤ Real.sqrt (‖D - A‖ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (E - A)])
        _ = ‖D - A‖ := Real.sqrt_sq (norm_nonneg _)
    · rw [div_pow, Real.sq_sqrt (by nlinarith [norm_nonneg (E - A)]), div_mul_cancel₀ _ (by positivity)]
  have hG : AffineMap.lineMap A D t = A + t • (D - A) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have hEG : ‖E - AffineMap.lineMap A D t‖ = ‖D - A‖ := by
    rw [hG, show E - (A + t • (D - A)) = (1 : ℝ) • (E - A) + (-t) • (D - A) by module,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Ha.norm_comb hi]
    linear_combination htb
  have hEF : ‖E - F‖ = ‖D - A‖ := by
    rw [hF, show E - (E + (D - A)) = -(D - A) by abel, norm_neg]
  have hAG : ‖AffineMap.lineMap A D t - A‖ ^ 2 = ‖D - A‖ ^ 2 - ‖E - A‖ ^ 2 := by
    rw [hG, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, htb]
  refine ⟨AffineMap.lineMap A D t, ?_, ?_, ?_, ?_⟩
  · refine Constructible.lineCircle (a := A) (b := D) (c := E) (r := F) (.of_mem (by simp))
      (.of_mem (by simp)) (.of_mem (by simp)) (.of_mem (by simp)) hAD
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (AffineMap.lineMap A D t) E, hEG, norm_sub_rev F E, hEF]
  · unfold Wbtw affineSegment
    exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
  · rw [dist_eq_norm E (AffineMap.lineMap A D t), dist_eq_norm E F, hEG, hEF]
  · rw [Ha.area_sqOn, Ha.area_sqOn, Ha.area_sqOn, dist_comm A (AffineMap.lineMap A D t),
      dist_eq_norm (AffineMap.lineMap A D t) A, hAG, dist_comm A D, dist_eq_norm D A, dist_comm A E,
      dist_eq_norm E A]

/-- `katyayana-sulbasutra-3-2`: For every oblong ABCD (AB < AD) there are points X,Y constructible from its vertices with the square on XY equal in area to the oblong. -/
def c24 : Prop :=
  ∀ A B C D : Pt, Ha.IsRect A B C D → dist A B < dist A D →
    ∃ X Y : Pt, Constructible {A, B, C, D} X ∧ Constructible {A, B, C, D} Y ∧
      area (Ha.sqOn X Y) = area (convexHull ℝ {A, B, C, D})

theorem c24_true : c24 := by
  intro A B C D hR hlt
  obtain ⟨hAB, hAD, hi, hC⟩ := hR
  have cA : Constructible {A, B, C, D} A := .of_mem (by simp)
  have cB : Constructible {A, B, C, D} B := .of_mem (by simp)
  have cD : Constructible {A, B, C, D} D := .of_mem (by simp)
  obtain ⟨a, ha_def⟩ : ∃ a, a = ‖B - A‖ := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = ‖D - A‖ := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm)
  have hb : 0 < b := by rw [hb_def]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hAD.symm)
  have hab : a < b := by
    rwa [dist_comm A B, dist_eq_norm B A, dist_comm A D, dist_eq_norm D A, ← ha_def, ← hb_def] at hlt
  have hlm : ∀ (X Y : Pt) (s : ℝ), AffineMap.lineMap X Y s = X + s • (Y - X) := by
    intro X Y s; rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have cA' : Constructible {A, B, C, D} (AffineMap.lineMap A D (-(a / b))) := by
    refine Constructible.lineCircle (a := A) (b := D) (c := A) (r := B) cA cD cA cB hAD
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [hlm, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← hb_def,
      ← ha_def, abs_neg, abs_of_pos (div_pos ha hb), div_mul_cancel₀ _ hb.ne']
  have hA'D : AffineMap.lineMap A D (-(a / b)) ≠ D := by
    intro h
    have h2 := congrArg (fun X => ‖X - A‖) h
    simp only [hlm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg] at h2
    rw [← hb_def, abs_of_pos (div_pos ha hb), div_mul_cancel₀ _ hb.ne'] at h2
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (1 - a / b) / 2 := ⟨_, rfl⟩
  have hMeq : midpoint ℝ (AffineMap.lineMap A D (-(a / b))) D = A + m • (D - A) := by
    rw [hm, midpoint_eq_smul_add, invOf_eq_inv, hlm]; module
  have cM : Constructible {A, B, C, D} (A + m • (D - A)) :=
    hMeq ▸ OldestOpen.Euclid.BookI.Prop09to12Aux.constructible_midpoint cA' cD hA'D
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.sqrt (a * b) / a := ⟨_, rfl⟩
  have hs : s ^ 2 * a ^ 2 = a * b := by
    rw [hs_def, div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have cG : Constructible {A, B, C, D} (A + s • (B - A)) := by
    refine Constructible.lineCircle (a := A) (b := B) (c := A + m • (D - A)) (r := D) cA cB cM cD hAB
      (by rw [← hlm]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      show A + s • (B - A) - (A + m • (D - A)) = s • (B - A) + (-m) • (D - A) by module,
      show D - (A + m • (D - A)) = (0 : ℝ) • (B - A) + (1 - m) • (D - A) by module,
      Ha.norm_comb hi, Ha.norm_comb hi, ← ha_def, ← hb_def, hs, hm]
    field_simp
    ring
  have hrect : area (convexHull ℝ {A, B, C, D}) = a * b := by
    rw [area_pgram hC]
    have h1 := norm_mul_sin (B - A) (D - A)
    rw [(InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp hi, Real.sin_pi_div_two,
      mul_one] at h1
    rw [← h1, ha_def, hb_def]
  refine ⟨A, A + s • (B - A), cA, cG, ?_⟩
  rw [Ha.area_sqOn, hrect, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, ← ha_def, hs]

/-- `katyayana-sulbasutra-3-7`: For n >= 1 and p > 0, the square on a cord of n p has area (n n) p^2. -/
def c25 : Prop :=
  ∀ (n : ℕ) (p : ℝ) (P Q : Pt), 0 < n → 0 < p → dist P Q = n * p →
    area (Ha.sqOn P Q) = ((n * n : ℕ) : ℝ) * p ^ 2

theorem c25_true : c25 := by
  intro n p P Q _ _ h
  rw [Ha.area_sqOn, h]
  push_cast
  ring

end OldestOpen.Listed.r3u47
