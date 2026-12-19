import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Unit r3u48, half b: Hiranyakesin (Satyasadha) Sulbasutra (SatSS 25)

Conventions.
* Plane points are `Pt` and areas are `area` (Lebesgue measure) from `OldestOpen.Euclid.Basic`.
* A rectangle with sides `AB`, `BC` and diagonal `AC` is the right angle `∠ A B C = π / 2` (with `A ≠ B`,
  `B ≠ C`); a square is the case `dist A B = dist B C`.
* "A cord makes (an area)" means the square on that cord has that area; by
  `OldestOpen.Euclid.BookI.Prop47to48Aux.area_square_on` the square on a segment `XY` has area `XY²`, so
  "makes `k` times" is stated as `XY² = k · (unit)²`.
* Where an area is that of an actual square or rectangle region, the region is the convex hull of its four
  vertices taken in order (`Hb.IsRectB`, `Hb.IsSqB`, `Hb.quadB`; `Hb.SqOfB s Q`: `Q` is a square region of side `s`).
* Vedi figures with a fixed shape are placed in coordinates (x eastward from the western side, y northward from
  the prsthya); the claims are invariant under congruence. The somic vedi in units of the prakrama is
  `Hb.somic`; laid out with unit `u` it is `u • Hb.somic`.
-/

namespace OldestOpen.Listed.r3u48

open EuclideanGeometry Real
open OldestOpen.Euclid (Pt area Constructible)
open scoped Pointwise

namespace Hb

lemma pyth {A B C : Pt} (h : ∠ A B C = π / 2) :
    dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2 := by
  have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
  rw [dist_comm C B] at this
  nlinarith [this]

lemma circling_ne : π * (1 / 2 + (1 * √2 / 2 - 1 / 2) / 3) ^ 2 ≠ (1:ℝ) ^ 2 := by
  intro h
  have hs : (1.4 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp := Real.pi_gt_d2
  have h' : π * (6 + 4 * √2) = 36 := by nlinarith [h, hs2]
  nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 hs)]

/-- The somic vedi in units of the prakrama: 36 long (x from 0 to 36), 30 across the west, 24 across the east. -/
def somic : Set Pt := {p | 0 ≤ p 0 ∧ p 0 ≤ 36 ∧ |p 1| ≤ 15 - p 0 / 12}

/-- A rectangle `a b c d`, vertices in order, with positive sides. -/
private def IsRectB (a b c d : Pt) : Prop :=
  a ≠ b ∧ b ≠ c ∧ ∠ d a b = π / 2 ∧ ∠ a b c = π / 2 ∧ ∠ b c d = π / 2 ∧ ∠ c d a = π / 2

/-- A square `a b c d`, vertices in order. -/
private def IsSqB (a b c d : Pt) : Prop := IsRectB a b c d ∧ dist a b = dist b c

/-- The region of the quadrilateral `a b c d`. -/
private def quadB (a b c d : Pt) : Set Pt := convexHull ℝ {a, b, c, d}

/-- `Q` is the region of a square of side `s`. -/
private def SqOfB (s : ℝ) (Q : Set Pt) : Prop :=
  ∃ a b c d, IsSqB a b c d ∧ dist a b = s ∧ Q = quadB a b c d

open OldestOpen.Euclid.BookI.Prop47to48Aux in
private lemma par4 {a b c d : Pt} (h1 : ∠ d a b = π / 2) (h2 : ∠ a b c = π / 2) (h3 : ∠ b c d = π / 2)
    (h4 : ∠ c d a = π / 2) : d = a + c - b := by
  have e1 := (angle_eq_pi_div_two_iff_coord _ _ _).1 h1
  have e2 := (angle_eq_pi_div_two_iff_coord _ _ _).1 h2
  have e3 := (angle_eq_pi_div_two_iff_coord _ _ _).1 h3
  have e4 := (angle_eq_pi_div_two_iff_coord _ _ _).1 h4
  have key : (d 0 - a 0 - c 0 + b 0) ^ 2 + (d 1 - a 1 - c 1 + b 1) ^ 2 = 0 := by
    linear_combination e1 + e2 + e3 + e4
  have k0 : d 0 - a 0 - c 0 + b 0 = 0 := by
    nlinarith [sq_nonneg (d 0 - a 0 - c 0 + b 0), sq_nonneg (d 1 - a 1 - c 1 + b 1)]
  have k1 : d 1 - a 1 - c 1 + b 1 = 0 := by
    nlinarith [sq_nonneg (d 0 - a 0 - c 0 + b 0), sq_nonneg (d 1 - a 1 - c 1 + b 1)]
  ext i
  fin_cases i
  · simp [PiLp.add_apply, PiLp.sub_apply]; linarith
  · simp [PiLp.add_apply, PiLp.sub_apply]; linarith

open OldestOpen.Euclid.BookI.Prop47to48Aux in
private lemma sqArea {s : ℝ} {Q : Set Pt} (h : SqOfB s Q) : area Q = s ^ 2 := by
  obtain ⟨a, b, c, d, ⟨⟨-, -, h1, h2, h3, h4⟩, hs⟩, rfl, rfl⟩ := h
  have hd := par4 h1 h2 h3 h4
  subst hd
  have e1 : dist c (a + c - b) = dist a b := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev a b]; congr 1; abel
  have e2 : dist a (a + c - b) = dist b c := by
    rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
  unfold quadB
  rw [area_rectangle e1.symm h1 h2, e2, ← hs]; ring

/-- A cord stretched so: lengths `x` from `W`, `y` from `E`, `L = WE` with `x² + L² = y²` give a right angle at
`W`. -/
private lemma rightAt {W E S : Pt} {L x y : ℝ} (hWE : dist W E = L) (h1 : dist W S = x) (h2 : dist E S = y)
    (h : x ^ 2 + L ^ 2 = y ^ 2) : ∠ E W S = π / 2 := by
  apply (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two E W S).1
  rw [dist_comm E W, dist_comm S W, hWE, h1, h2]; linear_combination -h

private lemma angSeg {p q r u : Pt} (h : ∠ p q r = π / 2) (hu : u ∈ segment ℝ q r) : ∠ p q u = π / 2 := by
  rw [segment_eq_image'] at hu
  obtain ⟨θ, -, rfl⟩ := hu
  have e := (OldestOpen.Euclid.BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord _ _ _).1 h
  rw [OldestOpen.Euclid.BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination θ * e

open OldestOpen.Euclid.BookI.Prop47to48Aux in
/-- The two points (south and north) at distances `x`, `y` from `W`, `E` with `x² + WE² = y²` are `2x` apart. -/
private lemma pair {W E S₁ S₂ : Pt} {L x y : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (hWE : dist W E = L)
    (hne : S₁ ≠ S₂) (h1 : dist W S₁ = x) (h2 : dist E S₁ = y) (h3 : dist W S₂ = x) (h4 : dist E S₂ = y)
    (hy : x ^ 2 + L ^ 2 = y ^ 2) : dist S₁ S₂ = 2 * x := by
  have q1 : (S₁ 0 - W 0) ^ 2 + (S₁ 1 - W 1) ^ 2 = x ^ 2 := by rw [← h1, dist_sq_coord]; ring
  have q2 : (S₂ 0 - W 0) ^ 2 + (S₂ 1 - W 1) ^ 2 = x ^ 2 := by rw [← h3, dist_sq_coord]; ring
  have qd : (E 0 - W 0) ^ 2 + (E 1 - W 1) ^ 2 = L ^ 2 := by rw [← hWE, dist_sq_coord]; ring
  have q3 : (S₁ 0 - W 0 - (E 0 - W 0)) ^ 2 + (S₁ 1 - W 1 - (E 1 - W 1)) ^ 2 = y ^ 2 := by
    rw [← h2, dist_sq_coord]; ring
  have q4 : (S₂ 0 - W 0 - (E 0 - W 0)) ^ 2 + (S₂ 1 - W 1 - (E 1 - W 1)) ^ 2 = y ^ 2 := by
    rw [← h4, dist_sq_coord]; ring
  have ad : (S₁ 0 - W 0) * (E 0 - W 0) + (S₁ 1 - W 1) * (E 1 - W 1) = 0 := by
    linear_combination (q1 + qd - q3 + hy) / 2
  have bd : (S₂ 0 - W 0) * (E 0 - W 0) + (S₂ 1 - W 1) * (E 1 - W 1) = 0 := by
    linear_combination (q2 + qd - q4 + hy) / 2
  have cr : ((S₁ 0 - W 0) * (S₂ 1 - W 1) - (S₁ 1 - W 1) * (S₂ 0 - W 0)) * L ^ 2 = 0 := by
    linear_combination ((E 0 - W 0) * (S₂ 1 - W 1) - (E 1 - W 1) * (S₂ 0 - W 0)) * ad +
      ((E 1 - W 1) * (S₁ 0 - W 0) - (E 0 - W 0) * (S₁ 1 - W 1)) * bd -
      ((S₁ 0 - W 0) * (S₂ 1 - W 1) - (S₁ 1 - W 1) * (S₂ 0 - W 0)) * qd
  have cr0 := (mul_eq_zero.1 cr).resolve_right (by positivity)
  have dot : ((S₁ 0 - W 0) * (S₂ 0 - W 0) + (S₁ 1 - W 1) * (S₂ 1 - W 1) - x ^ 2) *
      ((S₁ 0 - W 0) * (S₂ 0 - W 0) + (S₁ 1 - W 1) * (S₂ 1 - W 1) + x ^ 2) = 0 := by
    linear_combination ((S₂ 0 - W 0) ^ 2 + (S₂ 1 - W 1) ^ 2) * q1 + x ^ 2 * q2 -
      ((S₁ 0 - W 0) * (S₂ 1 - W 1) - (S₁ 1 - W 1) * (S₂ 0 - W 0)) * cr0
  apply (pow_left_inj₀ dist_nonneg (by positivity : (0:ℝ) ≤ 2 * x) two_ne_zero).1
  rw [dist_sq_coord]
  rcases mul_eq_zero.1 dot with h | h
  · exfalso; apply hne
    have z : (S₁ 0 - S₂ 0) ^ 2 + (S₁ 1 - S₂ 1) ^ 2 = 0 := by linear_combination q1 + q2 - 2 * h
    obtain ⟨z0, z1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 z
    have z0' := (pow_eq_zero_iff two_ne_zero).1 z0
    have z1' := (pow_eq_zero_iff two_ne_zero).1 z1
    exact OldestOpen.Euclid.BookI.Prop43to46Aux.ext2 (by linarith) (by linarith)
  · linear_combination q1 + q2 - 2 * h

/-- The stakes at distance `k` from `W` on the two cords `W S₁`, `W S₂` of `pair` are `2k` apart. -/
private lemma pairSeg {W E S₁ S₂ T₁ T₂ : Pt} {L x y k : ℝ} (hL : 0 < L) (hx : 0 < x) (hWE : dist W E = L)
    (hne : S₁ ≠ S₂) (h1 : dist W S₁ = x) (h2 : dist E S₁ = y) (h3 : dist W S₂ = x) (h4 : dist E S₂ = y)
    (hy : x ^ 2 + L ^ 2 = y ^ 2) (hT₁ : T₁ ∈ segment ℝ W S₁) (hk₁ : dist W T₁ = k)
    (hT₂ : T₂ ∈ segment ℝ W S₂) (hk₂ : dist W T₂ = k) : dist T₁ T₂ = 2 * k := by
  have hp := pair hL hx.le hWE hne h1 h2 h3 h4 hy
  rw [segment_eq_image'] at hT₁ hT₂
  obtain ⟨θ₁, ⟨a₁, -⟩, rfl⟩ := hT₁
  obtain ⟨θ₂, ⟨a₂, -⟩, rfl⟩ := hT₂
  have dW : ∀ (S : Pt) (θ : ℝ), 0 ≤ θ → dist W (W + θ • (S - W)) = θ * dist W S := by
    intro S θ hθ
    rw [dist_eq_norm, dist_eq_norm, show W - (W + θ • (S - W)) = -(θ • (S - W)) by abel, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ, norm_sub_rev]
  rw [dW _ _ a₁, h1] at hk₁
  rw [dW _ _ a₂, h3] at hk₂
  have e : θ₂ = θ₁ := by
    have := hk₁.trans hk₂.symm
    exact (mul_right_cancel₀ hx.ne' this).symm
  subst e
  rw [dist_eq_norm, show W + θ₂ • (S₁ - W) - (W + θ₂ • (S₂ - W)) = θ₂ • (S₁ - S₂) by module, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg a₁, ← dist_eq_norm, hp, ← hk₁]
  ring

open OldestOpen.Euclid.BookI.Prop47to48Aux OldestOpen.Euclid.BookI.Prop43to46Aux in
/-- The square of side `WE` on the spine, `W` and `E` the middles of its western and eastern sides, is
constructible from `W`, `E`. -/
private lemma spineSquare (W E : Pt) (hWE : W ≠ E) : ∃ S₁ S₂ A₁ A₂ : Pt,
    Constructible ({W, E} : Set Pt) S₁ ∧ Constructible ({W, E} : Set Pt) S₂ ∧
    Constructible ({W, E} : Set Pt) A₁ ∧ Constructible ({W, E} : Set Pt) A₂ ∧
    IsSqB S₁ S₂ A₂ A₁ ∧ midpoint ℝ S₁ S₂ = W ∧ midpoint ℝ A₁ A₂ = E := by
  obtain ⟨D, -, hD, -, hWD, -, -, hang, -, -, -⟩ := OldestOpen.Euclid.BookI.Prop46_true W E hWE
  have hW : Constructible ({W, E} : Set Pt) W := .base (by simp)
  have hE : Constructible ({W, E} : Set Pt) E := .base (by simp)
  have hS₁ := C_mid hW hD
  have hS₂ := C_reflect hS₁ hW
  have hA₁ := C_trans hW hE hS₁
  have hA₂ := C_trans hW hE hS₂
  have ha := (angle_eq_pi_div_two_iff_coord _ _ _).1 hang
  have hd : (W 0 - D 0) ^ 2 + (W 1 - D 1) ^ 2 = (W 0 - E 0) ^ 2 + (W 1 - E 1) ^ 2 := by
    rw [← dist_sq_coord, ← dist_sq_coord, hWD]
  have hpos : 0 < (W 0 - E 0) ^ 2 + (W 1 - E 1) ^ 2 := by
    rw [← dist_sq_coord]; have := dist_pos.2 hWE; positivity
  refine ⟨_, _, _, _, hS₁, hS₂, hA₁, hA₂, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun p : Pt => p 0) h
    have h1 := congrArg (fun p : Pt => p 1) h
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
    have : (W 0 - E 0) ^ 2 + (W 1 - E 1) ^ 2 = 0 := by
      rw [← hd, show D 0 = W 0 by linarith, show D 1 = W 1 by linarith]; ring
    linarith
  · intro h
    have h0 := congrArg (fun p : Pt => p 0) h
    have h1 := congrArg (fun p : Pt => p 1) h
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
    have : (W 0 - E 0) ^ 2 + (W 1 - E 1) ^ 2 = 0 := by
      rw [show E 0 = W 0 by linarith, show E 1 = W 1 by linarith]; ring
    linarith
  all_goals first
    | (rw [angle_eq_pi_div_two_iff_coord]
       simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
       first | linear_combination ha | linear_combination -ha)
    | (apply dist_eq_of_sq
       rw [dist_sq2, dist_sq2]
       simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
       linear_combination hd)
    | (apply ext2 <;> simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.add_apply, PiLp.sub_apply,
         PiLp.smul_apply, smul_eq_mul] <;> ring)

lemma area_smul (c : ℝ) (hc : 0 < c) (V : Set Pt) : area (c • V) = c ^ 2 * area V := by
  rw [area, area, MeasureTheory.Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), abs_of_nonneg (by positivity : (0:ℝ) ≤ c ^ 2)]

open OldestOpen.Euclid.BookI.Prop47to48Aux in
lemma iso (p : ℝ) (X Y : Pt) (hp : 0 < p) (hd : 0 < dist X Y) (h2 : dist X Y < 2 * p) :
    ∃ Z : Pt, dist X Z = p ∧ dist Y Z = p := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := ⟨_, rfl⟩
  have hDd : dist X Y ^ 2 = D := by rw [hD, dist_sq_coord]
  have hD0 : 0 < D := by rw [← hDd]; positivity
  have hD4 : D < 4 * p ^ 2 := by rw [← hDd]; nlinarith [dist_nonneg (x := X) (y := Y)]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ^ 2 * D = p ^ 2 - D / 4 :=
    ⟨Real.sqrt ((p ^ 2 - D / 4) / D), by
      rw [Real.sq_sqrt (div_nonneg (by linarith) hD0.le), div_mul_cancel₀ _ hD0.ne']⟩
  let Z : Pt := WithLp.toLp 2 ![(X 0 + Y 0) / 2 - t * (Y 1 - X 1), (X 1 + Y 1) / 2 + t * (Y 0 - X 0)]
  have hZ0 : Z 0 = (X 0 + Y 0) / 2 - t * (Y 1 - X 1) := rfl
  have hZ1 : Z 1 = (X 1 + Y 1) / 2 + t * (Y 0 - X 0) := rfl
  have key : ∀ A : Pt, dist A Z ^ 2 = p ^ 2 → dist A Z = p := fun A h =>
    (pow_left_inj₀ dist_nonneg hp.le two_ne_zero).1 h
  refine ⟨Z, key _ ?_, key _ ?_⟩
  · rw [dist_sq_coord, hZ0, hZ1]; linear_combination ht - (t ^ 2 + 1 / 4) * hD
  · rw [dist_sq_coord, hZ0, hZ1]; linear_combination ht - (t ^ 2 + 1 / 4) * hD

end Hb

open Hb

/-- hiranyakesin-sulbasutra-1-15 (SatSS 25.1.15): "The diagonal cord of a square makes a ground twice as large;
it is the double-maker of the square." -/
def c26 : Prop :=
  ∀ A B C : Pt, A ≠ B → ∠ A B C = π / 2 → dist A B = dist B C → dist A C ^ 2 = 2 * dist A B ^ 2

theorem c26_true : c26 := by
  intro A B C _ h h2; rw [pyth h, ← h2]; ring

/-- hiranyakesin-sulbasutra-1-20-22 (SatSS 25.1.20-22): "Another method: he makes a cord of the measure with
loops at both ends, a mark in the middle and at the middles of the halves; stretching the cord along the prsthya
he drives stakes at the loops and the marks. ... Fastening the loops at the middle stake, over the sign, he
stretches southward by the middle mark and drives a stake; fastening one loop at that and the other at the
eastern stake, he stretches by the middle mark to the southern amsa; loosening it from the eastern and fastening
it at the western, by the same middle mark he stretches to the southern sroni; so on the north the sroni and
amsa."
Stated as the construction (the cord's stretchings are compass steps): for the stakes `W`, `E` at the ends of
the measure on the prsthya there are points `S₁ S₂ A₁ A₂`, constructible from `W`, `E`, forming a square
`S₁ S₂ A₂ A₁` of side `WE` whose western side `S₁ S₂` has middle `W` and eastern side `A₁ A₂` middle `E`. -/
def c27 : Prop :=
  ∀ W E : Pt, W ≠ E → ∃ S₁ S₂ A₁ A₂ : Pt,
    Constructible ({W, E} : Set Pt) S₁ ∧ Constructible ({W, E} : Set Pt) S₂ ∧
    Constructible ({W, E} : Set Pt) A₁ ∧ Constructible ({W, E} : Set Pt) A₂ ∧
    IsSqB S₁ S₂ A₂ A₁ ∧ midpoint ℝ S₁ S₂ = W ∧ midpoint ℝ A₁ A₂ = E

theorem c27_true : c27 := spineSquare

/-- hiranyakesin-sulbasutra-1-24 (SatSS 25.1.24): "The measure as the cross side, the double-maker as the length:
its diagonal cord is the triple-maker." (The OCR shows `dvi-` before `karaṇī`; the commentary and the parallel
Apastamba 2.2 read `trikaraṇī`, which is stated.) -/
def c28 : Prop :=
  ∀ A B C D E F : Pt, A ≠ B → ∠ A B C = π / 2 → dist A B = dist B C →
    ∠ D E F = π / 2 → dist D E = dist A B → dist E F = dist A C →
    dist D F ^ 2 = 3 * dist A B ^ 2

theorem c28_true : c28 := by
  intro A B C D E F _ h1 h2 h3 h4 h5
  rw [pyth h3, h4, h5, pyth h1, ← h2]; ring

/-- hiranyakesin-sulbasutra-1-25 (SatSS 25.1.25): "The third-maker is explained by this; but the division is
ninefold."
Stated: if `t` is the triple-maker of the measure `m` (the square on `t` is three times the square on `m`),
the square on a third of `t` (the ninefold division) is a ninth of the square on `t` and a third of the square on
`m`. -/
def c29 : Prop :=
  ∀ (m t : ℝ) (Q₀ Q₃ Q : Set Pt), 0 < m → 0 < t → SqOfB m Q₀ → SqOfB t Q₃ →
    area Q₃ = 3 * area Q₀ → SqOfB (t / 3) Q → area Q = area Q₃ / 9 ∧ area Q = area Q₀ / 3

theorem c29_true : c29 := by
  intro m t Q₀ Q₃ Q _ _ h₀ h₃ h3 h
  rw [sqArea h₀, sqArea h₃] at h3
  rw [sqArea h, sqArea h₃, sqArea h₀]
  exact ⟨by ring, by linear_combination h3 / 9⟩

/-- hiranyakesin-sulbasutra-1-26 (SatSS 25.1.26): "The combining of two equal squares has been stated."
Stated: the diagonal of a square makes the two squares on its sides together. -/
def c30 : Prop :=
  ∀ A B C : Pt, A ≠ B → ∠ A B C = π / 2 → dist A B = dist B C →
    dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2

theorem c30_true : c30 := fun _ _ _ _ h _ => pyth h

/-- hiranyakesin-sulbasutra-1-27-29 (SatSS 25.1.27-29): "The combining of two squares of different measures:
with the side of the smaller one should mark off an oblong on the larger; the diagonal cord of the oblong makes
both." -/
def c31 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → 0 < dist B C → dist B C < dist A B →
    dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2

theorem c31_true : c31 := fun _ _ _ h _ _ => pyth h

/-- hiranyakesin-sulbasutra-1-30-31 (SatSS 25.1.30-31): "Wishing to remove a square from a square, mark off an
oblong on the larger with the side of the one to be removed; bring the long side of the oblong diagonally onto
the other side; where it falls, cut that off. By the cut-off part it is removed."
Stated: with `BC` the side of the smaller square and `AC` (the swung long side, the side of the larger) the
hypotenuse, the cut-off part `AB` makes the difference. -/
def c32 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → 0 < dist B C → dist B C < dist A C →
    dist A B ^ 2 = dist A C ^ 2 - dist B C ^ 2

theorem c32_true : c32 := by
  intro A B C h _ _; rw [pyth h]; ring

/-- hiranyakesin-sulbasutra-1-32-35 (SatSS 25.1.32-35): "The drawn-in diagonal cord is the four-maker. What the
cut part and the other make separately, it makes both. The cross side makes one purusa, the rest three. That
has been stated."
Stated (lengths in purusas): in the right triangle with cross side `BC = 1` and swung side `AC = 2`, `AC` makes
four, it makes what `AB` and `BC` make together, `BC` makes one and `AB` makes three. -/
def c33 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist B C = 1 → dist A C = 2 →
    dist A C ^ 2 = 4 ∧ dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2 ∧ dist B C ^ 2 = 1 ∧ dist A B ^ 2 = 3

theorem c33_true : c33 := by
  intro A B C h h1 h2
  have := pyth h
  refine ⟨by rw [h2]; norm_num, this, by rw [h1]; norm_num, ?_⟩
  rw [h1, h2] at this; linarith

/-- hiranyakesin-sulbasutra-1-36-38 (SatSS 25.1.36-38): "Wishing to make an oblong into a square, cut off (a
square) with the cross side, divide the rest in two and place (the halves) on both sides; fill the (missing)
corner with an added piece; its removal has been stated."
Stated as the construction: for every oblong `a b c d` there is a square `e f g h`, its corners constructible
from the corners of the oblong, of the same area. -/
def c34 : Prop :=
  ∀ a b c d : Pt, IsRectB a b c d → ∃ e f g h : Pt,
    Constructible ({a, b, c, d} : Set Pt) e ∧ Constructible ({a, b, c, d} : Set Pt) f ∧
    Constructible ({a, b, c, d} : Set Pt) g ∧ Constructible ({a, b, c, d} : Set Pt) h ∧
    IsSqB e f g h ∧ area (quadB e f g h) = area (quadB a b c d)

/-- hiranyakesin-sulbasutra-1-40-44 (SatSS 25.1.40-44): "Wishing to make a square into a circle, bring (the cord)
from the middle to the corner; drawing it round to the side, draw the circle with (the half-side) together with
a third of the excess. That is an inexact circle. As much as is lost, so much is added."
Stated: for a square of side `a` the circle of radius `a/2 + (a√2/2 - a/2)/3` does not have the area `a²` of
the square. -/
def c35 : Prop :=
  ∀ a : ℝ, 0 < a → π * (a / 2 + (a * √2 / 2 - a / 2) / 3) ^ 2 ≠ a ^ 2

theorem c35_true : c35 := by
  intro a ha h
  apply circling_ne
  have e : π * (a / 2 + (a * √2 / 2 - a / 2) / 3) ^ 2 =
      a ^ 2 * (π * (1 / 2 + (1 * √2 / 2 - 1 / 2) / 3) ^ 2) := by ring
  rw [e] at h
  have ha2 : a ^ 2 ≠ 0 := by positivity
  have := mul_left_cancel₀ ha2 (h.trans (mul_one _).symm)
  rw [this]; norm_num

/-- hiranyakesin-sulbasutra-1-45 (SatSS 25.1.45): "Wishing to make a circle into a square, make the diameter
fifteen parts and remove two; thirteen remain: that is an inexact square." -/
def c36 : Prop :=
  ∀ d : ℝ, 0 < d → (13 * d / 15) ^ 2 ≠ π * (d / 2) ^ 2

theorem c36_true : c36 := by
  intro d hd h
  have hp := Real.pi_gt_d2
  have hd2 : 0 < d ^ 2 := by positivity
  have : (13 * d / 15) ^ 2 = d ^ 2 * (169 / 225) := by ring
  have e2 : π * (d / 2) ^ 2 = d ^ 2 * (π / 4) := by ring
  rw [this, e2] at h
  have := mul_left_cancel₀ hd2.ne' h
  linarith

/-- hiranyakesin-sulbasutra-1-50 (SatSS 25.1.50): "A cord of as many measures makes as many rows of as many
squares."
Stated: the square on a cord of `n` measures `u` has the area of `n` rows of `n` squares on the measure. -/
def c37 : Prop :=
  ∀ (n : ℕ) (u : ℝ) (Q Q₁ : Set Pt), 0 < n → 0 < u → SqOfB (n * u) Q → SqOfB u Q₁ →
    area Q = (n * n : ℕ) * area Q₁

theorem c37_true : c37 := by
  intro n u Q Q₁ _ _ h h₁
  rw [sqArea h, sqArea h₁]; push_cast; ring

/-- hiranyakesin-sulbasutra-1-54-55 (SatSS 25.1.54-55): "By whatever excess he draws (the square), he places
that on the two sides; the square he makes with it (goes) in the corner." -/
def c38 : Prop := ∀ a b : ℝ, 0 < a → 0 < b → (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2

theorem c38_true : c38 := fun a b _ _ => by ring

/-- hiranyakesin-sulbasutra-2-7-8 (SatSS 25.2.7-8): "Thirty padas or prakramas is the western breadth, thirty-six
the length, twenty-four the eastern breadth: so it is heard for the somic vedi. Adding eighteen to the
thirty-six cord, (make) a mark at twelve and at fifteen from the western end; fixing the ends at the ends of the
prsthya, stretching south by the fifteen-mark he drives a stake; so on the north: these are the sronis. With
the cord reversed, stretching by the same (mark), he drives a stake at the twelve: so on the north, the amsas."
Stated (unit `p`, spine `W E` of 36): the cord pieces 15 from `W` and 39 from `E` give a right angle at `W`
(the sronis); reversed (15 from `E`, 39 from `W`), the stake at 12 on the 15-piece gives a right angle at `E`
(the amsas); the two sronis are 30 apart (western breadth) and the two amsas 24 (eastern breadth). -/
def c39 : Prop :=
  ∀ (p : ℝ) (W E : Pt), 0 < p → dist W E = 36 * p →
    (∀ S, dist W S = 15 * p → dist E S = 39 * p → ∠ E W S = π / 2) ∧
    (∀ S A, dist E S = 15 * p → dist W S = 39 * p → A ∈ segment ℝ E S → dist E A = 12 * p →
      ∠ W E A = π / 2) ∧
    (∀ S₁ S₂, S₁ ≠ S₂ → dist W S₁ = 15 * p → dist E S₁ = 39 * p → dist W S₂ = 15 * p →
      dist E S₂ = 39 * p → dist S₁ S₂ = 30 * p) ∧
    (∀ S₁ S₂ A₁ A₂, S₁ ≠ S₂ → dist E S₁ = 15 * p → dist W S₁ = 39 * p → dist E S₂ = 15 * p →
      dist W S₂ = 39 * p → A₁ ∈ segment ℝ E S₁ → dist E A₁ = 12 * p →
      A₂ ∈ segment ℝ E S₂ → dist E A₂ = 12 * p → dist A₁ A₂ = 24 * p)

theorem c39_true : c39 := by
  intro p W E hp hWE
  have hEW : dist E W = 36 * p := by rw [dist_comm]; exact hWE
  refine ⟨fun S h1 h2 => rightAt hWE h1 h2 (by ring), fun S A h1 h2 hA _ =>
    angSeg (rightAt hEW h1 h2 (by ring)) hA, fun S₁ S₂ hne h1 h2 h3 h4 => ?_,
    fun S₁ S₂ A₁ A₂ hne h1 h2 h3 h4 hA₁ h5 hA₂ h6 => ?_⟩
  · rw [pair (by positivity) (by positivity) hWE hne h1 h2 h3 h4 (by ring)]; ring
  · rw [pairSeg (by positivity) (by positivity) hEW hne h1 h2 h3 h4 (by ring) hA₁ h5 hA₂ h6]; ring

/-- hiranyakesin-sulbasutra-2-17-18 (SatSS 25.2.17-18): "From the southern amsa he should drop (a line) at
twelve onto the southern sroni; turning the cut piece round he should place it on the other side; that great
vedi is an oblong; so joined he should reckon it."
Stated (x from the west, y north of the prsthya): the vedi is cut along `y = -12`, and the cut piece, turned and
moved north, makes with the rest the oblong `[0, 36] × [-12, 15]`. -/
def c40 : Prop :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 36 ∧ |p.2| ≤ 15 - p.1 / 12} =
      {p : ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 36 ∧ |p.2| ≤ 15 - p.1 / 12) ∧ -12 ≤ p.2} ∪
        {p : ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 36 ∧ |p.2| ≤ 15 - p.1 / 12) ∧ p.2 ≤ -12} ∧
    {p : ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 36 ∧ |p.2| ≤ 15 - p.1 / 12) ∧ -12 ≤ p.2} ∪
        (fun p : ℝ × ℝ => (36 - p.1, p.2 + 27)) ''
          {p : ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 36 ∧ |p.2| ≤ 15 - p.1 / 12) ∧ p.2 ≤ -12} =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 36 ∧ -12 ≤ p.2 ∧ p.2 ≤ 15}

theorem c40_true : c40 := by
  refine ⟨?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      by_cases hy : y ≤ -12
      · exact Or.inr ⟨h, hy⟩
      · exact Or.inl ⟨h, by linarith⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro (⟨⟨h0, h1, h2⟩, h3⟩ | ⟨a, b, ⟨⟨h0, h1, h2⟩, h3⟩, rfl, rfl⟩)
      · rw [abs_le] at h2
        exact ⟨h0, h1, h3, by linarith⟩
      · rw [abs_le] at h2
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩
      by_cases hy : y ≤ 15 - x / 12
      · exact Or.inl ⟨⟨h0, h1, abs_le.2 ⟨by linarith, hy⟩⟩, h2⟩
      · refine Or.inr ⟨36 - x, y - 27, ⟨⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩,
          by linarith⟩, by ring, by ring⟩

/-- hiranyakesin-sulbasutra-2-19-21 (SatSS 25.2.19-21): "'He sacrifices on a third of the somic vedi,' it is
known for the sautramani. The third-maker of the prakrama takes the place of the prakrama; or with the
triple-maker."
Stated: the somic vedi laid out with the third-maker `t` (`t² = u²/3`) of the prakrama `u`, or with a third of
the triple-maker `T` (`T² = 3u²`), has a third of the area of the somic vedi laid out with `u`. -/
def c41 : Prop :=
  ∀ u t T : ℝ, 0 < u → 0 < t → t ^ 2 = u ^ 2 / 3 → 0 < T → T ^ 2 = 3 * u ^ 2 →
    area (t • somic) = area (u • somic) / 3 ∧ area ((T / 3) • somic) = area (u • somic) / 3

theorem c41_true : c41 := by
  intro u t T hu ht ht2 hT hT2
  refine ⟨?_, ?_⟩
  · rw [area_smul t ht, area_smul u hu, ht2]; ring
  · rw [area_smul (T / 3) (by positivity), area_smul u hu, div_pow, hT2]; ring

/-- hiranyakesin-sulbasutra-2-25-26 (SatSS 25.2.25-26): "'The vedi is twice as large,' it is known at the
asvamedha. The double-maker of the prakrama takes the place of the prakrama." -/
def c42 : Prop :=
  ∀ u T : ℝ, 0 < u → 0 < T → T ^ 2 = 2 * u ^ 2 → area (T • somic) = 2 * area (u • somic)

theorem c42_true : c42 := by
  intro u T hu hT hT2
  rw [area_smul T hT, area_smul u hu, hT2]; ring

/-- hiranyakesin-sulbasutra-2-39 (SatSS 25.2.39): "Or with aratnis: six the length, four the western breadth,
three the eastern breadth. This is stated with one cord: on the cord increased by a half, marks at two, two and
a half and six; ... fixing (the ends), stretching south by the two-and-a-half mark he drives a stake at two: so
on the north, the sronis; with the cord reversed, stretching by the same, he drives a stake at one and a half:
so on the north, the amsas."
Stated (aratni `a`, spine `W E` of 6): the cord pieces 5/2 from `W` and 13/2 from `E`, with the stake at 2 on
the first, give a right angle at `W` (the sronis); reversed, the stake at 3/2 gives a right angle at `E` (the
amsas); the sronis are 4 apart and the amsas 3. -/
def c43 : Prop :=
  ∀ (a : ℝ) (W E : Pt), 0 < a → dist W E = 6 * a →
    (∀ S T, dist W S = 5 / 2 * a → dist E S = 13 / 2 * a → T ∈ segment ℝ W S → dist W T = 2 * a →
      ∠ E W T = π / 2) ∧
    (∀ S A, dist E S = 5 / 2 * a → dist W S = 13 / 2 * a → A ∈ segment ℝ E S →
      dist E A = 3 / 2 * a → ∠ W E A = π / 2) ∧
    (∀ S₁ S₂ T₁ T₂, S₁ ≠ S₂ → dist W S₁ = 5 / 2 * a → dist E S₁ = 13 / 2 * a →
      dist W S₂ = 5 / 2 * a → dist E S₂ = 13 / 2 * a → T₁ ∈ segment ℝ W S₁ → dist W T₁ = 2 * a →
      T₂ ∈ segment ℝ W S₂ → dist W T₂ = 2 * a → dist T₁ T₂ = 4 * a) ∧
    (∀ S₁ S₂ A₁ A₂, S₁ ≠ S₂ → dist E S₁ = 5 / 2 * a → dist W S₁ = 13 / 2 * a →
      dist E S₂ = 5 / 2 * a → dist W S₂ = 13 / 2 * a → A₁ ∈ segment ℝ E S₁ →
      dist E A₁ = 3 / 2 * a → A₂ ∈ segment ℝ E S₂ → dist E A₂ = 3 / 2 * a → dist A₁ A₂ = 3 * a)

theorem c43_true : c43 := by
  intro a W E ha hWE
  have hEW : dist E W = 6 * a := by rw [dist_comm]; exact hWE
  refine ⟨fun S T h1 h2 hT _ => angSeg (rightAt hWE h1 h2 (by ring)) hT, fun S A h1 h2 hA _ =>
    angSeg (rightAt hEW h1 h2 (by ring)) hA, fun S₁ S₂ T₁ T₂ hne h1 h2 h3 h4 hT₁ h5 hT₂ h6 => ?_,
    fun S₁ S₂ A₁ A₂ hne h1 h2 h3 h4 hA₁ h5 hA₂ h6 => ?_⟩
  · rw [pairSeg (by positivity) (by positivity) hWE hne h1 h2 h3 h4 (by ring) hT₁ h5 hT₂ h6]; ring
  · rw [pairSeg (by positivity) (by positivity) hEW hne h1 h2 h3 h4 (by ring) hA₁ h5 hA₂ h6]; ring

/-- hiranyakesin-sulbasutra-3-14 (SatSS 25.3.14-15): "For (altars) of eight-fold (area) and more, what is other
than the seven he should divide sevenfold and add one (part) to each purusa, since a change of shape is not
enjoined."
Stated: seven purusa squares each increased by a seventh of the excess over seven make the `n`-fold area. -/
def c44 : Prop := ∀ n : ℝ, 8 ≤ n → 7 * (1 + (n - 7) / 7) = n

theorem c44_true : c44 := fun n _ => by ring

/-- hiranyakesin-sulbasutra-3-16-21 (SatSS 25.3.16-21): "He measures with a bamboo of a man's height ... he makes
holes in the bamboo as far apart as the sacrificer with raised arms; a third in the middle; laying the bamboo
along the prsthya ... he drives stakes at the holes and, loosening it from the western ones, draws (an arc)
southward ...; that is the purusa square."
Stated as the construction (swinging the bamboo about a stake is a compass step): the purusa square on the
spine `W E` (`WE` the purusa), `W`, `E` the middles of its western and eastern sides, is constructible from
`W`, `E`. -/
def c45 : Prop :=
  ∀ W E : Pt, W ≠ E → ∃ S₁ S₂ A₁ A₂ : Pt,
    Constructible ({W, E} : Set Pt) S₁ ∧ Constructible ({W, E} : Set Pt) S₂ ∧
    Constructible ({W, E} : Set Pt) A₁ ∧ Constructible ({W, E} : Set Pt) A₂ ∧
    IsSqB S₁ S₂ A₂ A₁ ∧ midpoint ℝ S₁ S₂ = W ∧ midpoint ℝ A₁ A₂ = E

theorem c45_true : c45 := spineSquare

/-- hiranyakesin-sulbasutra-3-29 (SatSS 25.3.29): "For (altars) with wings and tail, when the vidhas are
increased or decreased, making the side producing a seventh of the vidha (area) stand for the purusa, he should
lay out with it."
Stated: an altar `R` of seven purusas (purusa side `u`) laid out with the side `v` producing a seventh of the
vidha `V` (`v² = V u² / 7`) as the purusa, i.e. `R` scaled by `v / u`, has area `V` purusas. -/
def c46 : Prop :=
  ∀ (V u v : ℝ) (R : Set Pt) (c : Pt), 0 < V → 0 < u → 0 < v → v ^ 2 = V * u ^ 2 / 7 →
    MeasurableSet R → area R = 7 * u ^ 2 →
    area (AffineMap.homothety c (v / u) '' R) = V * u ^ 2

theorem c46_true : c46 := by
  intro V u v R c _ hu hv hvu _ hR
  rw [area, MeasureTheory.Measure.addHaar_image_homothety, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  rw [abs_of_pos (by positivity : (0:ℝ) < (v / u) ^ 2)]
  change (v / u) ^ 2 * area R = _
  rw [hR, div_pow, hvu]
  field_simp

/-- hiranyakesin-sulbasutra-4-24-25 (SatSS 25.4.24-25): "Making a square ground twice as large as the altar with
its aratni and pradesa, he should draw from the middle of the eastern side to the sronis: that is the exact
prauga."
Stated: the square `A B C D` (`D = A + C - B`, eastern side `A B`) has area `2X`; the triangle from the midpoint
of `A B` to the western corners has area `X`. -/
def c47 : Prop :=
  ∀ (A B C : Pt) (X : ℝ), A ≠ B → dist A B = dist B C → ∠ A B C = π / 2 →
    area (convexHull ℝ {A, B, C, A + C - B}) = 2 * X →
    area (convexHull ℝ {midpoint ℝ A B, C, A + C - B}) = X

theorem c47_true : c47 := by
  intro A B C X _ _ _ hX
  rw [OldestOpen.Euclid.BookI.Prop39to42Aux.area_para] at hX
  rw [OldestOpen.Euclid.BookI.Prop39to42Aux.area_tri]
  have h : OldestOpen.Euclid.BookI.Prop39to42Aux.cross (midpoint ℝ A B - C) (A + C - B - C) =
      OldestOpen.Euclid.BookI.Prop39to42Aux.cross (A - B) (C - B) := by
    simp only [OldestOpen.Euclid.BookI.Prop39to42Aux.cross, midpoint_eq_smul_add, invOf_eq_inv,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h]; linarith

/-- hiranyakesin-sulbasutra-4-28-29 (SatSS 25.4.28-29): "As with a cart facing both ways: making just that (area)
as an oblong of double size, he should drop from the middles of the eastern and western sides to the southern
and northern (middles): that is the exact double prauga."
Stated: the rectangle `A B C D` (`D = A + C - B`) has area `2X`; the figure on the midpoints of its sides has
area `X`. -/
def c48 : Prop :=
  ∀ (A B C : Pt) (X : ℝ), A ≠ B → B ≠ C → ∠ A B C = π / 2 →
    area (convexHull ℝ {A, B, C, A + C - B}) = 2 * X →
    area (convexHull ℝ {midpoint ℝ A B, midpoint ℝ B C, midpoint ℝ C (A + C - B),
      midpoint ℝ (A + C - B) A}) = X

theorem c48_true : c48 := by
  intro A B C X _ _ _ hX
  rw [OldestOpen.Euclid.BookI.Prop39to42Aux.area_para] at hX
  have hD : midpoint ℝ (A + C - B) A = midpoint ℝ A B + midpoint ℝ C (A + C - B) - midpoint ℝ B C := by
    ext i
    simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  rw [hD, OldestOpen.Euclid.BookI.Prop39to42Aux.area_para]
  have h : OldestOpen.Euclid.BookI.Prop39to42Aux.cross (midpoint ℝ A B - midpoint ℝ B C)
      (midpoint ℝ C (A + C - B) - midpoint ℝ B C) =
      OldestOpen.Euclid.BookI.Prop39to42Aux.cross (A - B) (C - B) / 2 := by
    simp only [OldestOpen.Euclid.BookI.Prop39to42Aux.cross, midpoint_eq_smul_add, invOf_eq_inv,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h, abs_div, abs_two]
  linarith

/-- hiranyakesin-sulbasutra-5-14-16 (SatSS 25.5.14-16): "He makes a cord of two purusas with loops at both ends,
(and) a mark in the middle. Fixing its ends at the western corners of the wing, he should stretch it eastward by
the mark; so in front: (this is) the bend. By this the northern wing is explained."
Stated (a mechanical construction, existence only): for wing corners `X`, `Y` less than two purusas `2p` apart,
there is a point one purusa `p` from each. -/
def c50 : Prop :=
  ∀ (p : ℝ) (X Y : Pt), 0 < p → 0 < dist X Y → dist X Y < 2 * p → ∃ Z : Pt, dist X Z = p ∧ dist Y Z = p

theorem c50_true : c50 := fun p X Y hp hd h2 => iso p X Y hp hd h2

end OldestOpen.Listed.r3u48
