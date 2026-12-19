import Mathlib
import OldestOpen.Euclid.BookI
import OldestOpen.Euclid.BookII

/-!
# r3u52, half a: Hero, *De mensuris* and *Geometrica*

Conventions (beyond rules R1-R18):
* The plane is `Pt`; an area is `area` (Lebesgue measure) of the actual region. A triangle's region is the convex
  hull of its vertices; a circle's region is the closed disc.
* The circumference of a circle of radius `r` is `2 * π * r` (its arc length); its diameter is `2 * r`.
* The height of a triangle on side `BC` is `dist A H` for the foot `H ∈ line BC` with `AH ⊥ BC`.
* A square is given by two consecutive vertices `A B`; the other two are `B + J (B - A)` and `A + J (B - A)`, `J` the
  quarter turn `Ha.rot`. Every square has such a labelling. An oblong is `A, B, B + t J (B - A), A + t J (B - A)`.
* A circle is inscribed in a figure when it touches every side (Euclid IV def. 5): it meets the side's segment and no
  point of that segment lies inside the circle (`Ha.touches`).
* A circular segment: circle of centre `O`, radius `r`, unit direction `u`, chord on the line at signed distance `δ`
  (`-r < δ < r`); the segment is the part of the disc with `δ ≤ ⟪x - O, u⟫` (`Ha.segm`). Its base (chord) is
  `2 √(r² - δ²)` and its height `r - δ`. It is a semicircle when `δ = 0`, greater than a semicircle when `δ < 0`
  (it contains the centre), less when `δ > 0`.
* A regular `n`-gon: vertices `O + ρ (cos (θ + 2πk/n), sin (θ + 2πk/n))`, `k < n`; its side is the distance of
  two consecutive vertices.
* Kinds of triangles (c17): equilateral (three sides equal), isosceles (two sides equal, not all three), scalene
  (no two equal); right / obtuse (some angle right / obtuse), acute (all angles acute).
-/

namespace OldestOpen.Listed.r3u52

open OldestOpen.Euclid EuclideanGeometry Real MeasureTheory
open OldestOpen.Euclid.BookI.Prop39to42Aux (cross)
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2)

namespace Ha

/-- The quarter turn. -/
noncomputable def rot (v : Pt) : Pt := !₂[-(v 1), v 0]

lemma rot0 (v : Pt) : rot v 0 = -(v 1) := by simp [rot]
lemma rot1 (v : Pt) : rot v 1 = v 0 := by simp [rot]

/-- The circle `(O, r)` touches the side `PQ`. -/
def touches (O : Pt) (r : ℝ) (P Q : Pt) : Prop :=
  (∃ T ∈ segment ℝ P Q, dist O T = r) ∧ ∀ X ∈ segment ℝ P Q, r ≤ dist O X

/-- The circular segment cut from the disc `(O, r)` by the chord at signed distance `δ` in direction `u`. -/
def segm (O u : Pt) (r δ : ℝ) : Set Pt := {x | dist x O ≤ r ∧ δ ≤ inner ℝ (x - O) u}

noncomputable def regVert (n : ℕ) (O : Pt) (ρ θ : ℝ) (k : ℕ) : Pt :=
  O + !₂[ρ * Real.cos (θ + 2 * π * (k : ℝ) / n), ρ * Real.sin (θ + 2 * π * (k : ℝ) / n)]

noncomputable def regPoly (n : ℕ) (O : Pt) (ρ θ : ℝ) : Set Pt :=
  convexHull ℝ (Set.range fun k : Fin n => regVert n O ρ θ k)

/-- Rule: the area of every regular `n`-gon is its side squared times `c`. -/
def regRule (n : ℕ) (c : ℝ) : Prop :=
  ∀ (O : Pt) (ρ θ : ℝ), 0 < ρ →
    area (regPoly n O ρ θ) = dist (regVert n O ρ θ 0) (regVert n O ρ θ 1) ^ 2 * c

inductive SideKind | equi | iso | scal
  deriving DecidableEq

inductive AngleKind | right | obtuse | acute
  deriving DecidableEq

def sideKind (A B C : Pt) : SideKind → Prop
  | .equi => dist A B = dist B C ∧ dist B C = dist C A
  | .iso => (dist A B = dist B C ∨ dist B C = dist C A ∨ dist C A = dist A B) ∧
      ¬ (dist A B = dist B C ∧ dist B C = dist C A)
  | .scal => dist A B ≠ dist B C ∧ dist B C ≠ dist C A ∧ dist C A ≠ dist A B

def angleKind (A B C : Pt) : AngleKind → Prop
  | .right => ∠ B A C = π / 2 ∨ ∠ A B C = π / 2 ∨ ∠ A C B = π / 2
  | .obtuse => π / 2 < ∠ B A C ∨ π / 2 < ∠ A B C ∨ π / 2 < ∠ A C B
  | .acute => ∠ B A C < π / 2 ∧ ∠ A B C < π / 2 ∧ ∠ A C B < π / 2

/-- Hero's units: a schoinion has 10 fathoms; a modius of land is 200 square fathoms and 40 litrai. -/
def fathomsPerSchoinion : ℚ := 10
def sqFathomsPerModius : ℚ := 200
def litraPerModius : ℚ := 40
def modiiOfSqFathoms (x : ℚ) : ℚ := x / sqFathomsPerModius

lemma dsq (p q : Pt) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 :=
  BookI.Prop43to46Aux.dist_sq2 p q

lemma inr (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  ring

lemma sq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma dist_of_sq {P Q : Pt} {v : ℝ} (hv : 0 ≤ v) (h : dist P Q ^ 2 = v ^ 2) : dist P Q = v :=
  (pow_left_inj₀ dist_nonneg hv two_ne_zero).1 h

lemma deq {P Q R S : Pt} (h : dist P Q ^ 2 = dist R S ^ 2) : dist P Q = dist R S :=
  (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h

lemma dne {P Q R S : Pt} (h : dist P Q ^ 2 ≠ dist R S ^ 2) : dist P Q ≠ dist R S :=
  fun e => h (by rw [e])

lemma sq_le {r d : ℝ} (hr : 0 < r) (h : r ≤ d) : r ^ 2 ≤ d ^ 2 := by nlinarith

lemma areaT0 : area BookI.Prop39to42Aux.T0 = 1 / 2 := by
  have hai : AffineIndependent ℝ ![BookI.Prop39to42Aux.e₀, (0 : Pt), BookI.Prop39to42Aux.e₁] := by
    apply BookI.Prop39to42Aux.ai_of_cross_ne_zero
    simp [cross]
  have h := BookI.Prop43to46Aux.area_tri hai
  unfold BookI.Prop39to42Aux.T0
  rw [h]
  simp [det2]

lemma area_tri (p q r : Pt) : area (convexHull ℝ {p, q, r}) = |cross (p - q) (r - q)| / 2 := by
  rw [BookI.Prop39to42Aux.area_tri, areaT0]; ring

lemma area_foot {a b c h : Pt} (hh : h ∈ line[ℝ, b, c]) (hp : inner ℝ (a - h) (c - b) = 0) :
    area (convexHull ℝ {a, b, c}) = dist b c * dist a h / 2 := by
  obtain ⟨t, rfl⟩ := BookI.Prop43to46Aux.mem_line_iff.1 hh
  rw [inr] at hp
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp
  rw [area_tri]
  have key : |cross (a - b) (c - b)| ^ 2 = (dist b c * dist a (b + t • (c - b))) ^ 2 := by
    rw [sq_abs, mul_pow, dsq, dsq]
    simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-((a 0 - (b 0 + t * (c 0 - b 0))) * (c 0 - b 0) +
      (a 1 - (b 1 + t * (c 1 - b 1))) * (c 1 - b 1))) * hp
  rw [(pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).1 key]

lemma area_right {P Q R : Pt} (h : ∠ P R Q = π / 2) :
    area (convexHull ℝ {P, Q, R}) = dist R Q * dist P R / 2 := by
  have hp : inner ℝ (P - R) (Q - R) = 0 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h
    simpa [vsub_eq_sub] using h
  have hm : R ∈ line[ℝ, R, Q] := BookI.Prop43to46Aux.mem_line_iff.2 ⟨0, by simp⟩
  rw [Set.pair_comm Q R]
  exact area_foot hm hp

lemma area_iso {A B C : Pt} (h : dist A B = dist A C) :
    area (convexHull ℝ {A, B, C}) = dist B C * √(dist A B ^ 2 - dist B C ^ 2 / 4) / 2 := by
  have hmem : B + (1 / 2 : ℝ) • (C - B) ∈ line[ℝ, B, C] :=
    BookI.Prop43to46Aux.mem_line_iff.2 ⟨1 / 2, rfl⟩
  have h2 : dist A B ^ 2 = dist A C ^ 2 := by rw [h]
  rw [dsq, dsq] at h2
  have hp : inner ℝ (A - (B + (1 / 2 : ℝ) • (C - B))) (C - B) = 0 := by
    rw [inr]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (1 / 2) * h2
  have hd : dist A (B + (1 / 2 : ℝ) • (C - B)) ^ 2 = dist A B ^ 2 - dist B C ^ 2 / 4 := by
    rw [dsq, dsq, dsq]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-1 / 2) * h2
  rw [area_foot hmem hp, ← hd, Real.sqrt_sq dist_nonneg]

lemma ai_ne {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := h.injective.ne (show (0 : Fin 3) ≠ 1 by decide); simp [e] at this
  · have := h.injective.ne (show (0 : Fin 3) ≠ 2 by decide); simp [e] at this
  · have := h.injective.ne (show (1 : Fin 3) ≠ 2 by decide); simp [e] at this

lemma acute_of {A B C : Pt} (hAB : A ≠ B) (hCB : C ≠ B)
    (h : dist A C ^ 2 < dist A B ^ 2 + dist C B ^ 2) : ∠ A B C < π / 2 := by
  have hl := EuclideanGeometry.law_cos A B C
  have hp : 0 < dist A B * dist C B := mul_pos (dist_pos.2 hAB) (dist_pos.2 hCB)
  have hc : 0 < Real.cos (∠ A B C) := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le hc]
  by_contra h'; push_neg at h'
  have := Real.cos_nonpos_of_pi_div_two_le_of_le h'
    (by linarith [EuclideanGeometry.angle_le_pi A B C, Real.pi_pos])
  linarith

lemma obtuse_of {A B C : Pt} (hAB : A ≠ B) (hCB : C ≠ B)
    (h : dist A B ^ 2 + dist C B ^ 2 < dist A C ^ 2) : π / 2 < ∠ A B C := by
  have hl := EuclideanGeometry.law_cos A B C
  have hp : 0 < dist A B * dist C B := mul_pos (dist_pos.2 hAB) (dist_pos.2 hCB)
  have hc : Real.cos (∠ A B C) < 0 := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg hp.le hc]
  by_contra h'; push_neg at h'
  have := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [EuclideanGeometry.angle_nonneg A B C, Real.pi_pos], h'⟩
  linarith

lemma sq_lt_of_acute {A B C : Pt} (hAB : A ≠ B) (hCB : C ≠ B) (h : ∠ A B C < π / 2) :
    dist A C ^ 2 < dist A B ^ 2 + dist C B ^ 2 := by
  have hl := EuclideanGeometry.law_cos A B C
  have hp : 0 < dist A B * dist C B := mul_pos (dist_pos.2 hAB) (dist_pos.2 hCB)
  have hc : 0 < Real.cos (∠ A B C) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [EuclideanGeometry.angle_nonneg A B C, Real.pi_pos], h⟩
  nlinarith [mul_pos hp hc]

lemma sq_gt_of_obtuse {A B C : Pt} (hAB : A ≠ B) (hCB : C ≠ B) (h : π / 2 < ∠ A B C) :
    dist A B ^ 2 + dist C B ^ 2 < dist A C ^ 2 := by
  have hl := EuclideanGeometry.law_cos A B C
  have hp : 0 < dist A B * dist C B := mul_pos (dist_pos.2 hAB) (dist_pos.2 hCB)
  have hc : Real.cos (∠ A B C) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt h
      (by linarith [EuclideanGeometry.angle_le_pi A B C, Real.pi_pos])
  nlinarith [mul_pos hp (neg_pos.2 hc)]

lemma acute_of_sq {A B C : Pt} (hai : AffineIndependent ℝ ![A, B, C])
    (h1 : dist B C ^ 2 < dist B A ^ 2 + dist C A ^ 2) (h2 : dist A C ^ 2 < dist A B ^ 2 + dist C B ^ 2)
    (h3 : dist A B ^ 2 < dist A C ^ 2 + dist B C ^ 2) : angleKind A B C .acute := by
  obtain ⟨n1, n2, n3⟩ := ai_ne hai
  simp only [angleKind]
  exact ⟨acute_of n1.symm n2.symm h1, acute_of n1 n3.symm h2, acute_of n2 n3 h3⟩

lemma obtuse_A {A B C : Pt} (hai : AffineIndependent ℝ ![A, B, C])
    (h : dist B A ^ 2 + dist C A ^ 2 < dist B C ^ 2) : angleKind A B C .obtuse := by
  obtain ⟨n1, n2, -⟩ := ai_ne hai
  simp only [angleKind]
  exact Or.inl (obtuse_of n1.symm n2.symm h)

lemma right_A {A B C : Pt} (h : (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) = 0) :
    angleKind A B C .right := by
  simp only [angleKind]
  exact Or.inl ((BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord B A C).2 h)

lemma iso_A {A B C : Pt} (h1 : dist C A ^ 2 = dist A B ^ 2) (h2 : dist A B ^ 2 ≠ dist B C ^ 2) :
    sideKind A B C .iso := by
  simp only [sideKind]
  exact ⟨Or.inr (Or.inr (deq h1)), fun h => dne h2 h.1⟩

lemma scal_of {A B C : Pt} (h1 : dist A B ^ 2 ≠ dist B C ^ 2) (h2 : dist B C ^ 2 ≠ dist C A ^ 2)
    (h3 : dist C A ^ 2 ≠ dist A B ^ 2) : sideKind A B C .scal := by
  simp only [sideKind]
  exact ⟨dne h1, dne h2, dne h3⟩

lemma aiC {A B C : Pt} (h : cross (A - B) (C - B) ≠ 0) : AffineIndependent ℝ ![A, B, C] :=
  BookI.Prop39to42Aux.ai_of_cross_ne_zero h

lemma equi_acute {A B C : Pt} (hai : AffineIndependent ℝ ![A, B, C]) (h1 : dist A B = dist B C)
    (h2 : dist B C = dist C A) : angleKind A B C .acute := by
  obtain ⟨n1, -, -⟩ := ai_ne hai
  have hs := dist_pos.2 n1
  have e1 : dist B A = dist A B := dist_comm _ _
  have e2 : dist C A = dist A B := h2.symm.trans h1.symm
  have e3 : dist A C = dist A B := (dist_comm A C).trans e2
  have e4 : dist C B = dist A B := (dist_comm C B).trans h1.symm
  have e5 : dist B C = dist A B := h1.symm
  apply acute_of_sq hai
  · rw [e5, e1, e2]; nlinarith
  · rw [e3, e4]; nlinarith
  · rw [e3, e5]; nlinarith

/-! A concrete equilateral triangle of side 2. -/
noncomputable def eA : Pt := !₂[1, √3]
noncomputable def eB : Pt := !₂[0, 0]
noncomputable def eC : Pt := !₂[2, 0]
noncomputable def eH : Pt := !₂[1, 0]

lemma e_AB : dist eA eB = 2 := dist_of_sq (by norm_num) (by simp [dsq, eA, eB, sq3] <;> norm_num)
lemma e_BC : dist eB eC = 2 := dist_of_sq (by norm_num) (by simp [dsq, eB, eC] <;> norm_num)
lemma e_CA : dist eC eA = 2 := dist_of_sq (by norm_num) (by simp [dsq, eA, eC, sq3] <;> norm_num)
lemma e_cross : cross (eA - eB) (eC - eB) = -(2 * √3) := by
  simp [cross, eA, eB, eC]; ring
lemma e_ai : AffineIndependent ℝ ![eA, eB, eC] :=
  aiC (by rw [e_cross]; exact neg_ne_zero.2 (by positivity))
lemma e_area : area (convexHull ℝ {eA, eB, eC}) = √3 := by
  rw [area_tri, e_cross, abs_neg, abs_of_pos (by positivity)]; ring
lemma e_line : eH ∈ line[ℝ, eB, eC] :=
  BookI.Prop43to46Aux.mem_line_iff.2 ⟨1 / 2, by ext i; fin_cases i <;> simp [eH, eB, eC]⟩
lemma e_perp : inner ℝ (eA - eH) (eC - eB) = 0 := by
  rw [inr]; simp [eA, eH, eC, eB]
lemma e_AH : dist eA eH = √3 := dist_of_sq (Real.sqrt_nonneg _) (by simp [dsq, eA, eH, sq3])

lemma sqrt3_ne : √3 ≠ 26 / 15 := by
  intro h
  have h3 := sq3
  rw [h] at h3
  norm_num at h3

lemma rat_sq_ne_two (q : ℚ) : (q : ℝ) ^ 2 ≠ 2 := by
  intro h
  apply irrational_sqrt_two
  refine ⟨|q|, ?_⟩
  rw [← h, Real.sqrt_sq_eq_abs, Rat.cast_abs]

lemma area_ball (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.ball O r) = π * r ^ 2 := by
  unfold area
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) O r]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Real.pi_nonneg]
  try ring

lemma area_cball (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.closedBall O r) = π * r ^ 2 := by
  unfold area
  rw [Measure.addHaar_closedBall_eq_addHaar_ball]
  exact area_ball O hr

lemma touches_iff {O P Q : Pt} {r : ℝ} (h : touches O r P Q) :
    ∃ t1 : ℝ, 0 ≤ t1 ∧ t1 ≤ 1 ∧ dist O (P + t1 • (Q - P)) = r ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → r ≤ dist O (P + t • (Q - P)) := by
  obtain ⟨⟨T, hT, hd⟩, hall⟩ := h
  rw [segment_eq_image'] at hT
  obtain ⟨t1, ⟨h0, h1⟩, rfl⟩ := hT
  refine ⟨t1, h0, h1, hd, fun t h0 h1 => hall _ ?_⟩
  rw [segment_eq_image']
  exact ⟨t, ⟨h0, h1⟩, rfl⟩

lemma touches_symm {O P Q : Pt} {r : ℝ} (h : touches O r P Q) : touches O r Q P := by
  unfold touches at *
  rwa [segment_symm]

lemma sq_alg (x y p q r a1 b1 c1 d1 : ℝ) (hN : 0 < p ^ 2 + q ^ 2)
    (F1 : r ^ 2 = (x - a1 * p) ^ 2 + (y - a1 * q) ^ 2)
    (F2 : r ^ 2 ≤ (x - c1 * p) ^ 2 + (y - c1 * q) ^ 2)
    (G1 : r ^ 2 = (x + q - c1 * p) ^ 2 + (y - p - c1 * q) ^ 2)
    (G2 : r ^ 2 ≤ (x + q - a1 * p) ^ 2 + (y - p - a1 * q) ^ 2)
    (H1 : r ^ 2 = (x + d1 * q) ^ 2 + (y - d1 * p) ^ 2)
    (H2 : r ^ 2 ≤ (x + b1 * q) ^ 2 + (y - b1 * p) ^ 2)
    (K1 : r ^ 2 = (x - p + b1 * q) ^ 2 + (y - q - b1 * p) ^ 2)
    (K2 : r ^ 2 ≤ (x - p + d1 * q) ^ 2 + (y - q - d1 * p) ^ 2)
    (M : r ^ 2 ≤ (x - p / 2) ^ 2 + (y - q / 2) ^ 2) : 4 * r ^ 2 = p ^ 2 + q ^ 2 := by
  have i1 : (x + q - a1 * p) ^ 2 + (y - p - a1 * q) ^ 2 =
      (x - a1 * p) ^ 2 + (y - a1 * q) ^ 2 + (p ^ 2 + q ^ 2 + 2 * (q * x - p * y)) := by ring
  have i2 : (x + q - c1 * p) ^ 2 + (y - p - c1 * q) ^ 2 =
      (x - c1 * p) ^ 2 + (y - c1 * q) ^ 2 + (p ^ 2 + q ^ 2 + 2 * (q * x - p * y)) := by ring
  have hK : p ^ 2 + q ^ 2 + 2 * (q * x - p * y) = 0 := by linarith
  have j1 : (x - p + b1 * q) ^ 2 + (y - q - b1 * p) ^ 2 =
      (x + b1 * q) ^ 2 + (y - b1 * p) ^ 2 + (p ^ 2 + q ^ 2 - 2 * (x * p + y * q)) := by ring
  have j2 : (x - p + d1 * q) ^ 2 + (y - q - d1 * p) ^ 2 =
      (x + d1 * q) ^ 2 + (y - d1 * p) ^ 2 + (p ^ 2 + q ^ 2 - 2 * (x * p + y * q)) := by ring
  have hK' : p ^ 2 + q ^ 2 - 2 * (x * p + y * q) = 0 := by linarith
  have hxy : (x ^ 2 + y ^ 2) * (p ^ 2 + q ^ 2) = (p ^ 2 + q ^ 2) ^ 2 / 2 := by
    linear_combination (-(1 / 2) * ((x * p + y * q) + (p ^ 2 + q ^ 2) / 2)) * hK' +
      ((1 / 2) * ((q * x - p * y) - (p ^ 2 + q ^ 2) / 2)) * hK
  have hxy' : x ^ 2 + y ^ 2 = (p ^ 2 + q ^ 2) / 2 := by
    apply mul_right_cancel₀ hN.ne'
    linear_combination hxy
  have hf : r ^ 2 = (p ^ 2 + q ^ 2) * ((a1 - 1 / 2) ^ 2 + 1 / 4) := by
    linear_combination F1 + hxy' + a1 * hK'
  have hm : (x - p / 2) ^ 2 + (y - q / 2) ^ 2 = (p ^ 2 + q ^ 2) / 4 := by
    linear_combination hxy' + (1 / 2) * hK'
  nlinarith [mul_nonneg hN.le (sq_nonneg (a1 - 1 / 2))]

end Ha

open Ha

/-- **hero-de-mensuris-c56** (De mensuris 56). "Let us measure a round field like a threshing floor, whose
perimeter is 540 akainai and diameter 180 akainai. Do thus: the third of the diameter times the periphery; and you
will find the truth." Stated as the rule: the area of a circle is a third of its diameter times its circumference. -/
def c01 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * r) / 3 * (2 * π * r)

theorem c01_false : ¬ c01 := by
  intro h
  have := h 0 1 one_pos
  rw [area_cball 0 zero_le_one] at this
  nlinarith [Real.pi_pos]

/-- Two closed convex sets with disjoint interiors meet in a null set. -/
private lemma inter_null {K L : Set Pt} (hK : Convex ℝ K) (hL : Convex ℝ L) (hKc : IsClosed K)
    (hLc : IsClosed L) (h : Disjoint (interior K) (interior L)) : volume (K ∩ L) = 0 := by
  apply measure_mono_null (t := frontier K ∪ frontier L)
  · rintro x ⟨hxK, hxL⟩
    by_cases hx : x ∈ interior K
    · right; rw [hLc.frontier_eq]; exact ⟨hxL, fun hx' => Set.disjoint_left.1 h hx hx'⟩
    · left; rw [hKc.frontier_eq]; exact ⟨hxK, hx⟩
  · exact measure_union_null (hK.addHaar_frontier volume) (hL.addHaar_frontier volume)

private lemma area_union2 {K L : Set Pt} (hK : IsCompact K) (hL : IsCompact L) (h : volume (K ∩ L) = 0) :
    area (K ∪ L) = area K + area L := by
  unfold area
  rw [measure_union₀ hL.isClosed.measurableSet.nullMeasurableSet h,
    ENNReal.toReal_add hK.measure_lt_top.ne hL.measure_lt_top.ne]

private lemma area_iUnion_cvx {ι : Type*} [Fintype ι] (K : ι → Set Pt) (hc : ∀ i, Convex ℝ (K i))
    (hk : ∀ i, IsCompact (K i)) (hd : Pairwise fun i j => Disjoint (interior (K i)) (interior (K j))) :
    area (⋃ i, K i) = ∑ i, area (K i) := by
  unfold area
  rw [measure_iUnion₀ (fun i j hij => inter_null (hc i) (hc j) (hk i).isClosed (hk j).isClosed (hd hij))
    (fun i => (hk i).isClosed.measurableSet.nullMeasurableSet), tsum_fintype,
    ENNReal.toReal_sum (fun i _ => (hk i).measure_lt_top.ne)]

/-- **hero-de-mensuris-c57** (De mensuris 57). "Let us measure a field which has a square and on it two
triangles: the square separately and the triangles separately, in two figures." Stated: a square `ABCD` and two
triangles, no two overlapping (disjoint interiors): the area of the whole is the square's area plus the two
triangles' areas. -/
def c02 : Prop :=
  ∀ A B C D P₁ Q₁ R₁ P₂ Q₂ R₂ : Pt,
    ((A ≠ B ∧ A ≠ D ∧ inner ℝ (B - A) (D - A) = 0 ∧ C - B = D - A) ∧ dist A B = dist A D) →
    AffineIndependent ℝ ![P₁, Q₁, R₁] → AffineIndependent ℝ ![P₂, Q₂, R₂] →
    Disjoint (interior (convexHull ℝ {A, B, C, D})) (interior (convexHull ℝ {P₁, Q₁, R₁})) →
    Disjoint (interior (convexHull ℝ {A, B, C, D})) (interior (convexHull ℝ {P₂, Q₂, R₂})) →
    Disjoint (interior (convexHull ℝ {P₁, Q₁, R₁})) (interior (convexHull ℝ {P₂, Q₂, R₂})) →
    area (convexHull ℝ {A, B, C, D} ∪ convexHull ℝ {P₁, Q₁, R₁} ∪ convexHull ℝ {P₂, Q₂, R₂}) =
      area (convexHull ℝ {A, B, C, D}) + area (convexHull ℝ {P₁, Q₁, R₁}) + area (convexHull ℝ {P₂, Q₂, R₂})

theorem c02_true : c02 := by
  intro A B C D P₁ Q₁ R₁ P₂ Q₂ R₂ _ _ _ d1 d2 d3
  have cQ : IsCompact (convexHull ℝ ({A, B, C, D} : Set Pt)) := (Set.toFinite _).isCompact_convexHull ℝ
  have c1 : IsCompact (convexHull ℝ ({P₁, Q₁, R₁} : Set Pt)) := (Set.toFinite _).isCompact_convexHull ℝ
  have c2 : IsCompact (convexHull ℝ ({P₂, Q₂, R₂} : Set Pt)) := (Set.toFinite _).isCompact_convexHull ℝ
  have n1 := inter_null (convex_convexHull ℝ _) (convex_convexHull ℝ _) cQ.isClosed c1.isClosed d1
  have n2 := inter_null (convex_convexHull ℝ _) (convex_convexHull ℝ _) cQ.isClosed c2.isClosed d2
  have n3 := inter_null (convex_convexHull ℝ _) (convex_convexHull ℝ _) c1.isClosed c2.isClosed d3
  rw [area_union2 (cQ.union c1) c2 (by rw [Set.union_inter_distrib_right]; exact measure_union_null n2 n3),
    area_union2 cQ c1 n1]

/-- **hero-geometrica-3-25a** (Geometrica 3.25). "In every triangle the two sides, taken in any way, are greater
than the remaining one." -/
def c03 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    dist B C < dist B A + dist A C ∧ dist A C < dist A B + dist B C ∧ dist A B < dist B C + dist C A

theorem c03_true : c03 := BookI.Prop20_true

/-- **hero-geometrica-3-25b** (Geometrica 3.25). "In every right-angled triangle the squares on the two sides
enclosing the right angle are equal to the square on the hypotenuse." (squares as figures, as in Elements I.47) -/
def c04 : Prop :=
  ∀ A B C D E F G H K : Pt,
    AffineIndependent ℝ ![A, B, C] →
    ∠ B A C = π / 2 →
    (dist B D = dist D E ∧ dist D E = dist E C ∧ dist E C = dist C B ∧
      ∠ C B D = π / 2 ∧ ∠ B D E = π / 2 ∧ ∠ D E C = π / 2 ∧ ∠ E C B = π / 2) →
    (dist B F = dist F G ∧ dist F G = dist G A ∧ dist G A = dist A B ∧
      ∠ A B F = π / 2 ∧ ∠ B F G = π / 2 ∧ ∠ F G A = π / 2 ∧ ∠ G A B = π / 2) →
    (dist A H = dist H K ∧ dist H K = dist K C ∧ dist K C = dist C A ∧
      ∠ C A H = π / 2 ∧ ∠ A H K = π / 2 ∧ ∠ H K C = π / 2 ∧ ∠ K C A = π / 2) →
    area (convexHull ℝ {B, D, E, C}) =
      area (convexHull ℝ {B, F, G, A}) + area (convexHull ℝ {A, H, K, C})

theorem c04_true : c04 := BookI.Prop47_true

/-- **hero-geometrica-3-25c** (Geometrica 3.25). "The circumference of every circle is three times the diameter and
a seventh besides." -/
def c05 : Prop := ∀ r : ℝ, 0 < r → 2 * π * r = (3 + 1 / 7) * (2 * r)

theorem c05_false : ¬ c05 := by
  intro h
  have := h 1 one_pos
  nlinarith [Real.pi_lt_d4]

/-- **hero-geometrica-3-25d** (Geometrica 3.25). "Eleven squares on the diameter of the circle are equal to
fourteen circles." -/
def c06 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → ∀ X X' Y' Y : Pt, dist X Y = 2 * r →
    (dist X X' = dist X' Y' ∧ dist X' Y' = dist Y' Y ∧ dist Y' Y = dist Y X ∧
      ∠ Y X X' = π / 2 ∧ ∠ X X' Y' = π / 2 ∧ ∠ X' Y' Y = π / 2 ∧ ∠ Y' Y X = π / 2) →
    11 * area (convexHull ℝ {X, X', Y', Y}) = 14 * area (Metric.closedBall O r)

theorem c06_false : ¬ c06 := by
  intro h
  have hAB : dist (0 : Pt) (!₂[2, 0] : Pt) = 2 := dist_of_sq (by norm_num) (by rw [dsq]; simp <;> norm_num)
  have hne : (0 : Pt) ≠ (!₂[2, 0] : Pt) := fun e => by rw [e, dist_self] at hAB; norm_num at hAB
  obtain ⟨D, E, -, -, h1, h2, h3, h4, h5, h6, h7⟩ := BookI.Prop46_true _ _ hne
  have hsq : dist (0 : Pt) D = dist D E ∧ dist D E = dist E (!₂[2, 0] : Pt) ∧
      dist E (!₂[2, 0] : Pt) = dist (!₂[2, 0] : Pt) 0 ∧ ∠ (!₂[2, 0] : Pt) 0 D = π / 2 ∧
      ∠ 0 D E = π / 2 ∧ ∠ D E (!₂[2, 0] : Pt) = π / 2 ∧ ∠ E (!₂[2, 0] : Pt) 0 = π / 2 :=
    ⟨by rw [h1, h2], by rw [h2, h3], by rw [h3, dist_comm], h4, h5, h6, h7⟩
  have := h 0 1 one_pos 0 D E (!₂[2, 0] : Pt) (by rw [hAB]; norm_num) hsq
  rw [BookI.Prop47to48Aux.area_square_on hsq, area_cball 0 zero_le_one, hAB] at this
  nlinarith [Real.pi_lt_d4]

/-- **hero-geometrica-7-2-rule** (Geometrica 7.2). "For with every measure, if it is in schoinia, half the product
gives the number of modii; if in fathoms, the fathoms of the product divided by 200 give the number of modii; and
since one modius has 40 litrai and 200 fathoms, 5 fathoms fall to each litra." (A product in square schoinia is
converted with 1 schoinion = 10 fathoms.) -/
def c07 : Prop :=
  (∀ a : ℚ, 0 < a → modiiOfSqFathoms (a * fathomsPerSchoinion ^ 2) = a / 2) ∧
  (∀ a : ℚ, 0 < a → modiiOfSqFathoms a = a / 200) ∧
  sqFathomsPerModius / litraPerModius = 5

theorem c07_true : c07 := by
  refine ⟨fun a _ => ?_, fun a _ => ?_, ?_⟩
  · unfold modiiOfSqFathoms fathomsPerSchoinion sqFathomsPerModius; ring
  · unfold modiiOfSqFathoms sqFathomsPerModius; rfl
  · unfold sqFathomsPerModius litraPerModius; norm_num

/-- **hero-geometrica-7-5** (Geometrica 7.5). "One must know that in every right-angled triangle the products of
the two sides of the right angle [each with itself] are equal to the product of the remaining one, the
hypotenuse." -/
def c08 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C = π / 2 →
    dist A B ^ 2 + dist A C ^ 2 = dist B C ^ 2

theorem c08_true : c08 := by
  intro A B C _ h
  have := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B A C).2 h
  rw [dist_comm A B, dist_comm A C]
  linear_combination -this

/-- **hero-geometrica-8-1-rule** (Geometrica 8.1). "The method of Pythagoras for the right-angled triangle: from an
odd number as the leg: the number squared, less one, halved, is the base; that plus one is the hypotenuse." -/
def c09 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n ^ 2 + ((n ^ 2 - 1) / 2) ^ 2 = ((n ^ 2 - 1) / 2 + 1) ^ 2

theorem c09_true : c09 := by
  rintro n ⟨k, rfl⟩ _
  have h : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
  rw [h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ two_pos]
  ring

/-- **hero-geometrica-9-1-rule** (Geometrica 9.1). "The method of Plato: from an even number as the leg: half of
it, times itself, less one, is the base; the base plus two is the hypotenuse." -/
def c10 : Prop :=
  ∀ n : ℕ, Even n → 2 < n → n ^ 2 + ((n / 2) ^ 2 - 1) ^ 2 = ((n / 2) ^ 2 - 1 + 2) ^ 2

theorem c10_true : c10 := by
  rintro n ⟨m, rfl⟩ hn
  have hm : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨j, hj⟩ : ∃ j, m ^ 2 = j + 1 := ⟨m ^ 2 - 1, by omega⟩
  rw [show (m + m) / 2 = m by omega, show (m + m) ^ 2 = 4 * m ^ 2 by ring, hj, Nat.add_sub_cancel]
  ring

/-- **hero-geometrica-10-1-rule** (Geometrica 10.1). "To find the area of any equilateral triangle: multiply one of
the sides by itself and take of the product 1/3 + 1/10; that is the area of the equilateral triangle." -/
def c11 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist B C → dist B C = dist C A →
    area (convexHull ℝ {A, B, C}) = dist A B ^ 2 * (1 / 3 + 1 / 10)

theorem c11_false : ¬ c11 := by
  intro h
  have := h _ _ _ e_ai (e_AB.trans e_BC.symm) (e_BC.trans e_CA.symm)
  rw [e_area, e_AB] at this
  exact sqrt3_ne (by rw [this]; norm_num)

/-- **hero-geometrica-10-3-rule** (Geometrica 10.3). "To find the height of an equilateral triangle: subtract always
1/10 + 1/30 of the side, and know that the rest is the height." -/
def c12 : Prop :=
  ∀ A B C H : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist B C → dist B C = dist C A →
    H ∈ line[ℝ, B, C] → inner ℝ (A - H) (C - B) = 0 →
    dist A H = dist B C - dist B C / 10 - dist B C / 30

theorem c12_false : ¬ c12 := by
  intro h
  have := h _ _ _ _ e_ai (e_AB.trans e_BC.symm) (e_BC.trans e_CA.symm) e_line e_perp
  rw [e_AH, e_BC] at this
  exact sqrt3_ne (by rw [this]; norm_num)

/-- **hero-geometrica-12-14** (Geometrica 12.14). "These three scalene triangles are one figure, one number and one
magnitude ... the figures of the scalene triangles have shown only this, that one never goes outside the given
magnitude, whether one sets the base as side or the side as base." Stated for the triangle the text names, the
scalene triangle with sides 13, 14, 15: with each side as base, half the base times the height on it is the area. -/
def c13 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] →
    dist B C = 13 → dist C A = 14 → dist A B = 15 →
    D ∈ line[ℝ, B, C] → inner ℝ (A - D) (C - B) = 0 →
    E ∈ line[ℝ, C, A] → inner ℝ (B - E) (A - C) = 0 →
    F ∈ line[ℝ, A, B] → inner ℝ (C - F) (B - A) = 0 →
    dist B C * dist A D / 2 = area (convexHull ℝ {A, B, C}) ∧
    dist C A * dist B E / 2 = area (convexHull ℝ {A, B, C}) ∧
    dist A B * dist C F / 2 = area (convexHull ℝ {A, B, C})

theorem c13_true : c13 := by
  intro A B C D E F _ _ _ _ hD hpD hE hpE hF hpF
  have s1 : (convexHull ℝ {B, C, A} : Set Pt) = convexHull ℝ {A, B, C} := by
    congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have s2 : (convexHull ℝ {C, A, B} : Set Pt) = convexHull ℝ {A, B, C} := by
    congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨(area_foot hD hpD).symm, ?_, ?_⟩
  · rw [← s1, area_foot hE hpE]
  · rw [← s2, area_foot hF hpF]

/-- **hero-geometrica-12-14b** (Geometrica 12.14). "In every scalene acute-angled triangle the two sides enclosing
the right [sic] angle, multiplied by themselves, are greater than the remaining one, the hypotenuse; and in every
scalene obtuse-angled triangle the two sides enclosing the right [sic] angle, multiplied by themselves, are less than
the remaining one." Read with the angle the sides enclose (the editor marks "right" as corrupt; an acute triangle has
no right angle): acute for the acute triangle, obtuse for the obtuse one. -/
def c14 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    dist A B ≠ dist B C → dist B C ≠ dist C A → dist C A ≠ dist A B →
    ((∠ B A C < π / 2 ∧ ∠ A B C < π / 2 ∧ ∠ A C B < π / 2) →
      dist B C ^ 2 < dist A B ^ 2 + dist A C ^ 2) ∧
    (π / 2 < ∠ B A C → dist A B ^ 2 + dist A C ^ 2 < dist B C ^ 2)

theorem c14_true : c14 := by
  intro A B C hai _ _ _
  obtain ⟨n1, n2, -⟩ := ai_ne hai
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := sq_lt_of_acute n1.symm n2.symm h.1
    rwa [dist_comm B A, dist_comm C A] at this
  · have := sq_gt_of_obtuse n1.symm n2.symm h
    rwa [dist_comm B A, dist_comm C A] at this

/-- **hero-geometrica-12-31-rule** (Geometrica 12.31-32). The method (add the three sides, take half, subtract each
side, multiply the half-sum and the three remainders, take the square root) "we do for the equilateral, the
isosceles, the scalene and the right-angled alike ... and this method holds for every triangle." -/
def c15 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    area (convexHull ℝ {A, B, C}) =
      √((dist B C + dist C A + dist A B) / 2 * ((dist B C + dist C A + dist A B) / 2 - dist B C) *
        ((dist B C + dist C A + dist A B) / 2 - dist C A) *
        ((dist B C + dist C A + dist A B) / 2 - dist A B))

theorem c15_true : c15 := by
  intro A B C _
  have key : ∀ a b c : ℝ, (a + b + c) / 2 * ((a + b + c) / 2 - a) * ((a + b + c) / 2 - b) *
      ((a + b + c) / 2 - c) =
      (2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - (a ^ 2) ^ 2 - (b ^ 2) ^ 2 -
        (c ^ 2) ^ 2) / 16 := by intros; ring
  rw [key, area_tri, dsq B C, dsq C A, dsq A B]
  rw [← Real.sqrt_sq (show 0 ≤ |cross (A - B) (C - B)| / 2 by positivity)]
  congr 1
  rw [div_pow, sq_abs]
  simp only [cross, PiLp.sub_apply]
  ring

/-- **hero-geometrica-12-41** (Geometrica 12.41). "In obtuse-angled triangles the square on the side subtending the
obtuse angle is greater than the squares on the sides enclosing the obtuse angle by twice the rectangle contained by
one of the sides about the obtuse angle, on which the perpendicular falls, and the straight line cut off outside by
the perpendicular towards the obtuse angle." -/
def c16 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → π / 2 < ∠ A B C →
    D ∈ line[ℝ, B, C] → inner ℝ (A - D) (C - B) = 0 →
    Sbtw ℝ D B C ∧ dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2 + 2 * (dist B C * dist B D)

private lemma ai_swap' {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : AffineIndependent ℝ ![b, a, c] := by
  rw [BookI.Prop43to46Aux.affInd_iff] at *; simp only [det2, PiLp.sub_apply] at *
  intro h'; apply h; linear_combination -h'

theorem c16_true : c16 := by
  intro A B C D hT hob hD hp
  have hBC : B ≠ C := (ai_ne hT).2.2
  have e12 := BookII.Prop12_true B A C D (ai_swap' hT) hob (by rw [Set.pair_comm]; exact hD)
    hp
  refine ⟨?_, by rw [dist_comm C B] at e12; exact e12⟩
  obtain ⟨t, rfl⟩ := BookI.Prop43to46Aux.mem_line_iff.1 hD
  have hin : inner ℝ (A - B) (C - B) < 0 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle] at hob
    simpa [vsub_eq_sub] using hob
  rw [inr] at hin hp
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hin
  have hN : 0 < (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 := by
    have h1 := dist_pos.2 hBC.symm; have h2 := dsq C B; nlinarith
  have key : (A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1) =
      t * ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) := by linear_combination hp
  have ht : t < 0 := by
    by_contra h0; push_neg at h0; nlinarith [mul_nonneg h0 hN.le]
  have h1t : (1 - t) ≠ 0 := by intro h0; linarith
  rw [sbtw_iff_mem_image_Ioo_and_ne]
  refine ⟨⟨-t / (1 - t), ⟨div_pos (by linarith) (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩, ?_⟩, ?_⟩
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      show C - (B + t • (C - B)) = (1 - t) • (C - B) by module, smul_smul, div_mul_cancel₀ _ h1t]
    module
  · intro h0
    apply hBC
    have h2 : (1 - t) • (C - B) = 0 := by
      rw [show (1 - t) • (C - B) = C - (B + t • (C - B)) by module, h0, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 h1t
    · exact (sub_eq_zero.1 h3).symm

/-- **hero-geometrica-12-73** (Geometrica 12.73). "There are 7 kinds of triangles: the equilateral one kind; the
isosceles is either right-angled or obtuse-angled or acute-angled; and the scalene likewise." Stated: the kinds
(by sides, by angles) that some triangle has are exactly these seven. -/
def c17 : Prop :=
  {k : SideKind × AngleKind |
      ∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ sideKind A B C k.1 ∧ angleKind A B C k.2} =
    {(.equi, .acute), (.iso, .right), (.iso, .obtuse), (.iso, .acute),
      (.scal, .right), (.scal, .obtuse), (.scal, .acute)}

theorem c17_true : c17 := by
  ext ⟨s, a⟩
  constructor
  · rintro ⟨A, B, C, hai, hs, ha⟩
    cases s <;> cases a <;> simp
    · simp only [sideKind] at hs
      have := equi_acute hai hs.1 hs.2
      simp only [angleKind] at ha this
      rcases ha with h | h | h <;> linarith [this.1, this.2.1, this.2.2]
    · simp only [sideKind] at hs
      have := equi_acute hai hs.1 hs.2
      simp only [angleKind] at ha this
      rcases ha with h | h | h <;> linarith [this.1, this.2.1, this.2.2]
  · intro hmem
    cases s <;> cases a <;> simp at hmem
    · exact ⟨eA, eB, eC, e_ai, by simp only [sideKind]; exact ⟨e_AB.trans e_BC.symm, e_BC.trans e_CA.symm⟩,
        equi_acute e_ai (e_AB.trans e_BC.symm) (e_BC.trans e_CA.symm)⟩
    · exact ⟨!₂[0, 0], !₂[1, 0], !₂[0, 1], aiC (by simp [cross]),
        iso_A (by simp [dsq]) (by simp [dsq] <;> norm_num), right_A (by simp)⟩
    · have hai : AffineIndependent ℝ ![(!₂[0, 1] : Pt), !₂[-2, 0], !₂[2, 0]] :=
        aiC (by simp [cross] <;> norm_num)
      exact ⟨_, _, _, hai, iso_A (by simp [dsq] <;> norm_num) (by simp [dsq] <;> norm_num),
        obtuse_A hai (by simp [dsq] <;> norm_num)⟩
    · have hai : AffineIndependent ℝ ![(!₂[0, 3] : Pt), !₂[-1, 0], !₂[1, 0]] :=
        aiC (by simp [cross] <;> norm_num)
      exact ⟨_, _, _, hai, iso_A (by simp [dsq] <;> norm_num) (by simp [dsq] <;> norm_num),
        acute_of_sq hai (by simp [dsq] <;> norm_num) (by simp [dsq] <;> norm_num) (by simp [dsq] <;> norm_num)⟩
    · exact ⟨!₂[0, 0], !₂[3, 0], !₂[0, 4], aiC (by simp [cross]),
        scal_of (by simp [dsq] <;> norm_num) (by simp [dsq] <;> norm_num) (by simp [dsq] <;> norm_num),
        right_A (by simp)⟩
    · have hai : AffineIndependent ℝ ![(!₂[0, 0] : Pt), !₂[4, 0], !₂[-1, 1]] :=
        aiC (by simp [cross] <;> norm_num)
      exact ⟨_, _, _, hai,
        scal_of (by simp [dsq] <;> norm_num) (by simp [dsq] <;> norm_num) (by simp [dsq] <;> norm_num),
        obtuse_A hai (by simp [dsq] <;> norm_num)⟩
    · have hai : AffineIndependent ℝ ![(!₂[0, 0] : Pt), !₂[4, 0], !₂[1, 3]] :=
        aiC (by simp [cross] <;> norm_num)
      exact ⟨_, _, _, hai,
        scal_of (by simp [dsq] <;> norm_num) (by simp [dsq] <;> norm_num) (by simp [dsq] <;> norm_num),
        acute_of_sq hai (by simp [dsq] <;> norm_num) (by simp [dsq] <;> norm_num) (by simp [dsq] <;> norm_num)⟩

/-- **hero-geometrica-12-74** (Geometrica 12.74). "It is not possible to find a square number that is double a
square number, nor an isosceles right-angled triangle that has the hypotenuse rational [commensurable] with the two
sides enclosing the right angle." -/
def c18 : Prop :=
  (¬ ∃ m n : ℕ, 0 < n ∧ m ^ 2 = 2 * n ^ 2) ∧
  ¬ ∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ ∠ B A C = π / 2 ∧ dist A B = dist A C ∧
    ∃ q : ℚ, dist B C = q * dist A B

theorem c18_true : c18 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, n, hn, h⟩
    apply rat_sq_ne_two ((m : ℚ) / n)
    have hn' : (n : ℝ) ≠ 0 := by positivity
    push_cast
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hn')]
    exact_mod_cast h
  · rintro ⟨A, B, C, hai, hr, hiso, q, hq⟩
    have hp := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B A C).2 hr
    have hAB : 0 < dist A B := dist_pos.2 (ai_ne hai).1
    rw [dist_comm B A, dist_comm C A, ← hiso, hq] at hp
    apply rat_sq_ne_two q
    have h2 : (q : ℝ) ^ 2 * dist A B ^ 2 = 2 * dist A B ^ 2 := by linear_combination hp
    exact mul_right_cancel₀ (pow_ne_zero 2 hAB.ne') h2

/-- **hero-geometrica-14-16b** (Geometrica 14.16). "Note that the isosceles triangle [base 12, sides 10] is equal to
the two right-angled triangles [6, 8, 10]; for it too, divided along the perpendicular, produces two other
right-angled triangles of the same measures." Stated: the foot `H` of the height cuts the triangle into two
right-angled triangles with sides 6, 8 (and 10), whose areas add up to the whole; and the whole equals any two
triangles with sides 6, 8, 10. -/
def c19 : Prop :=
  ∀ A B C H : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = 10 → dist A C = 10 → dist B C = 12 →
    H ∈ line[ℝ, B, C] → inner ℝ (A - H) (C - B) = 0 →
    (dist B H = 6 ∧ dist C H = 6 ∧ dist A H = 8 ∧ ∠ A H B = π / 2 ∧ ∠ A H C = π / 2) ∧
    area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {A, B, H}) + area (convexHull ℝ {A, H, C}) ∧
    ∀ P Q R P' Q' R' : Pt, dist P Q = 6 → dist Q R = 8 → dist P R = 10 →
      dist P' Q' = 6 → dist Q' R' = 8 → dist P' R' = 10 →
      area (convexHull ℝ {A, B, C}) =
        area (convexHull ℝ {P, Q, R}) + area (convexHull ℝ {P', Q', R'})

private lemma area6810 {P Q R : Pt} (h1 : dist P Q = 6) (h2 : dist Q R = 8) (h3 : dist P R = 10) :
    area (convexHull ℝ {P, Q, R}) = 24 := by
  have hang : ∠ P Q R = π / 2 := by
    rw [← EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two, h1, h3, dist_comm R Q, h2]
    norm_num
  rw [Set.pair_comm Q R, area_right hang, h2, h1]; norm_num

theorem c19_true : c19 := by
  intro A B C H _ hAB hAC hBC hH hp
  have hp0 := hp
  have hH0 := hH
  obtain ⟨t, rfl⟩ := BookI.Prop43to46Aux.mem_line_iff.1 hH
  have e1 : dist A B ^ 2 = 100 := by rw [hAB]; norm_num
  have e2 : dist A C ^ 2 = 100 := by rw [hAC]; norm_num
  have e3 : dist B C ^ 2 = 144 := by rw [hBC]; norm_num
  rw [dsq] at e1 e2 e3
  rw [inr] at hp
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp
  have ht : t = 1 / 2 := by
    linear_combination (1 / 288) * e1 - (1 / 288) * e2 - (1 / 144) * hp - ((2 * t - 1) / 288) * e3
  subst ht
  have dBH : dist B (B + (1 / 2 : ℝ) • (C - B)) = 6 := by
    refine dist_of_sq (by norm_num) ?_
    rw [dsq]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (1 / 4) * e3
  have dCH : dist C (B + (1 / 2 : ℝ) • (C - B)) = 6 := by
    refine dist_of_sq (by norm_num) ?_
    rw [dsq]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (1 / 4) * e3
  have dAH : dist A (B + (1 / 2 : ℝ) • (C - B)) = 8 := by
    refine dist_of_sq (by norm_num) ?_
    rw [dsq]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination e1 - hp - (1 / 4) * e3
  have a1 : ∠ A (B + (1 / 2 : ℝ) • (C - B)) B = π / 2 := by
    rw [BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-1 / 2) * hp
  have a2 : ∠ A (B + (1 / 2 : ℝ) • (C - B)) C = π / 2 := by
    rw [BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (1 / 2) * hp
  have aT : area (convexHull ℝ {A, B, C}) = 48 := by
    rw [area_foot hH0 hp0, hBC, dAH]; norm_num
  refine ⟨⟨dBH, dCH, dAH, a1, a2⟩, ?_, ?_⟩
  · rw [aT, area_right a1, Set.pair_comm (B + (1 / 2 : ℝ) • (C - B)) C, area_right a2, dist_comm _ B,
      dist_comm _ C, dBH, dCH, dAH]
    norm_num
  · intro P Q R P' Q' R' h1 h2 h3 h4 h5 h6
    rw [aT, area6810 h1 h2 h3, area6810 h4 h5 h6]
    norm_num

/-- **hero-geometrica-14-18** (Geometrica 14.18). "Note also that the said obtuse-angled triangles [sides 5, 5, 8]
are equal to the acute-angled little triangles described before [sides 5, 5, 6]." -/
def c20 : Prop :=
  ∀ A B C A' B' C' : Pt, dist A B = 5 → dist A C = 5 → dist B C = 8 →
    dist A' B' = 5 → dist A' C' = 5 → dist B' C' = 6 →
    π / 2 < ∠ B A C ∧ (∠ B' A' C' < π / 2 ∧ ∠ A' B' C' < π / 2 ∧ ∠ A' C' B' < π / 2) ∧
    area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {A', B', C'})

theorem c20_true : c20 := by
  intro A B C A' B' C' h1 h2 h3 h4 h5 h6
  have ne : ∀ X Y : Pt, 0 < dist X Y → X ≠ Y := fun X Y h => dist_pos.1 h
  refine ⟨obtuse_of (ne B A (by rw [dist_comm, h1]; norm_num)) (ne C A (by rw [dist_comm, h2]; norm_num)) (by
      rw [dist_comm B A, dist_comm C A, h1, h2, h3]; norm_num),
    ⟨acute_of (ne B' A' (by rw [dist_comm, h4]; norm_num)) (ne C' A' (by rw [dist_comm, h5]; norm_num)) (by
      rw [dist_comm B' A', dist_comm C' A', h4, h5, h6]; norm_num),
    acute_of (ne A' B' (by rw [h4]; norm_num)) (ne C' B' (by rw [dist_comm, h6]; norm_num)) (by
      rw [dist_comm C' B', h4, h5, h6]; norm_num),
    acute_of (ne A' C' (by rw [h5]; norm_num)) (ne B' C' (by rw [h6]; norm_num)) (by
      rw [h4, h5, h6]; norm_num)⟩, ?_⟩
  rw [area_iso (h1.trans h2.symm), area_iso (h4.trans h5.symm), h1, h3, h4, h6,
    show (5 : ℝ) ^ 2 - 8 ^ 2 / 4 = 3 ^ 2 by norm_num, show (5 : ℝ) ^ 2 - 6 ^ 2 / 4 = 4 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num

/-- **hero-geometrica-14-22** (Geometrica 14.22). "Such a parallelogram, whether measured as one or divided into
various pieces as stated, agrees everywhere and in no way goes outside the correct value." Stated: a parallelogram
`ABCD` divided into any convex pieces (polygons, as the text's rhombus and triangles; disjoint interiors) has the
sum of their areas as its area. -/
def c21 : Prop :=
  ∀ (A B C D : Pt) (n : ℕ) (P : Fin n → Finset Pt), AffineIndependent ℝ ![A, B, D] → C - B = D - A →
    (Pairwise fun i j => Disjoint (interior (convexHull ℝ (P i : Set Pt)))
      (interior (convexHull ℝ (P j : Set Pt)))) →
    (⋃ i, convexHull ℝ (P i : Set Pt)) = convexHull ℝ {A, B, C, D} →
    area (convexHull ℝ {A, B, C, D}) = ∑ i, area (convexHull ℝ (P i : Set Pt))

theorem c21_true : c21 := by
  intro A B C D n P _ _ hd hU
  rw [← hU]
  exact area_iUnion_cvx (fun i => convexHull ℝ (P i : Set Pt)) (fun i => convex_convexHull ℝ _)
    (fun i => (P i).finite_toSet.isCompact_convexHull ℝ) hd

/-- **hero-geometrica-16-6b** (Geometrica 16.6, 16.10, 16.13). The right trapezium (top 8, base 16, height 12)
divided three ways: "The parallelogram is the double of the right-angled triangle." "The right-angled triangle is the
double of the obtuse-angled triangle." "The isosceles triangle is the double of the right-angled triangle."
(`A`, `B` the base, `D` above `A`, `C` above the midpoint `E` of the base.) -/
def c22 : Prop :=
  ∀ A B C D E : Pt, ∠ D A B = π / 2 → dist A B = 16 → dist A D = 12 →
    C - D = (1 / 2 : ℝ) • (B - A) → E = A + (1 / 2 : ℝ) • (B - A) →
    area (convexHull ℝ {A, E, C, D}) = 2 * area (convexHull ℝ {E, B, C}) ∧
    area (convexHull ℝ {A, B, D}) = 2 * area (convexHull ℝ {B, C, D}) ∧
    area (convexHull ℝ {A, B, C}) = 2 * area (convexHull ℝ {A, C, D})

theorem c22_true : c22 := by
  intro A B C D E _ _ _ hC hE
  have hC' : C = D + (1 / 2 : ℝ) • (B - A) := by rw [← hC]; abel
  subst hC' hE
  have g1 : ∀ X Y : ℝ, X = Y ∨ X = -Y → |X| = 2 * (|Y| / 2) := by
    rintro X Y (h | h) <;> rw [h] <;> (try simp only [abs_neg]) <;> ring
  have g2 : ∀ X Y : ℝ, X = 2 * Y ∨ X = -(2 * Y) → |X| / 2 = 2 * (|Y| / 2) := by
    rintro X Y (h | h) <;> rw [h] <;> (try simp only [abs_neg, abs_mul, abs_two]) <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [BookI.Prop43to46Aux.area_pgram (by abel), area_tri]
    apply g1
    right
    simp only [cross, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [area_tri, area_tri]
    apply g2
    left
    simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [area_tri, area_tri]
    apply g2
    left
    simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- **hero-geometrica-17-18-rule** (Geometrica 17.18). "Since diameter times circumference is 4 times the area of
the circle, take diameter times circumference, and a quarter of it." -/
def c23 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → (2 * r) * (2 * π * r) = 4 * area (Metric.closedBall O r)

theorem c23_true : c23 := by
  intro O r hr
  rw [area_cball O hr.le]; ring

/-- **hero-geometrica-19-1-rule** (Geometrica 19.1). "A segment less than a semicircle, base 16, height 6; to find
its area. Do thus: height plus base, half of it, times the height; and a fourteenth of the square on half the base
added." Stated as the rule for every segment less than a semicircle. -/
def c24 : Prop :=
  ∀ (O u : Pt) (r δ : ℝ), 0 < r → ‖u‖ = 1 → 0 < δ → δ < r →
    area (segm O u r δ) =
      (2 * √(r ^ 2 - δ ^ 2) + (r - δ)) / 2 * (r - δ) + (2 * √(r ^ 2 - δ ^ 2) / 2) ^ 2 / 14

theorem c24_false : ¬ c24 := by
  intro h
  have hu : ‖(!₂[0, 1] : Pt)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have hA := h 0 (!₂[0, 1]) 1 (999 / 1000) one_pos hu (by norm_num) (by norm_num)
  set s := √((1 : ℝ) ^ 2 - (999 / 1000) ^ 2) with hs_def
  have hs2 : s ^ 2 = (1 : ℝ) ^ 2 - (999 / 1000) ^ 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsub : segm 0 (!₂[0, 1]) 1 (999 / 1000) ⊆
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.Icc ![-s, 999 / 1000] ![s, 1] := by
    rintro x ⟨hx1, hx2⟩
    have hd : dist x 0 ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := x) (y := 0)]
    rw [dsq] at hd
    simp only [PiLp.zero_apply, sub_zero] at hd
    rw [inr] at hx2
    simp at hx2
    have hx0 : |x 0| ≤ s := Real.abs_le_sqrt (by nlinarith)
    have hx0' := abs_le.1 hx0
    rw [Set.mem_preimage, Set.mem_Icc]
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> nlinarith
  have hm := measure_mono (μ := volume) hsub
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_two] at hm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hm
  rw [← ENNReal.ofReal_mul (by linarith)] at hm
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (by nlinarith)] at hle
  have hle' : area (segm 0 (!₂[0, 1]) 1 (999 / 1000)) ≤ (s - -s) * (1 - 999 / 1000) := hle
  rw [hA] at hle'
  have hs4 : 0.04 < s := by nlinarith
  have hs5 : s < 0.045 := by nlinarith
  nlinarith

/-- **hero-geometrica-20-13** (Geometrica 20.13). "If a segment of a circle is given and the base is drawn below and
known, and the height ... drawn from the vertex to the base, to find whether the segment is a semicircle or less or
greater than a semicircle. This is found thus: if the perpendicular is equal to half the base, it is a full
semicircle; if greater, greater than the semicircle; if less, less." (Segment by the convention at the top.) -/
def c25 : Prop :=
  ∀ r δ : ℝ, 0 < r → -r < δ → δ < r →
    (r - δ = 2 * √(r ^ 2 - δ ^ 2) / 2 → δ = 0) ∧
    (2 * √(r ^ 2 - δ ^ 2) / 2 < r - δ → δ < 0) ∧
    (r - δ < 2 * √(r ^ 2 - δ ^ 2) / 2 → 0 < δ)

theorem c25_true : c25 := by
  intro r δ hr h1 h2
  have hs2 : √(r ^ 2 - δ ^ 2) ^ 2 = r ^ 2 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ √(r ^ 2 - δ ^ 2) := Real.sqrt_nonneg _
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' : √(r ^ 2 - δ ^ 2) = r - δ := by linarith
    have : δ * (δ - r) = 0 := by
      linear_combination (-(1 / 2) * (r - δ + √(r ^ 2 - δ ^ 2))) * h' + (1 / 2) * hs2
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  · have h' : √(r ^ 2 - δ ^ 2) < r - δ := by linarith
    have : √(r ^ 2 - δ ^ 2) ^ 2 < (r - δ) ^ 2 := by nlinarith
    by_contra hd; push_neg at hd
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd (by linarith : δ - r ≤ 0)]
  · have h' : r - δ < √(r ^ 2 - δ ^ 2) := by linarith
    have : (r - δ) ^ 2 < √(r ^ 2 - δ ^ 2) ^ 2 := by nlinarith
    by_contra hd; push_neg at hd
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hd (by linarith : δ - r ≤ 0)]

/-- **hero-geometrica-21-5-rule** (Geometrica 21.5). "Archimedes proves in the Measurement of the Circle that the
product of the circumference and the radius is double the circle ... Now the product of the radius and the half
periphery is equal to the circle." (The report about Archimedes is not stated; the two equalities are.) -/
def c26 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r →
    (2 * π * r) * r = 2 * area (Metric.closedBall O r) ∧
    r * ((2 * π * r) / 2) = area (Metric.closedBall O r)

theorem c26_true : c26 := by
  intro O r hr
  rw [area_cball O hr.le]
  constructor <;> ring

/-- **hero-geometrica-21-24** (Geometrica 21.24). "The polygons that are not equilateral and equiangular are
measured by dividing them into triangles." Stated: a figure divided into triangles (disjoint interiors) has the sum
of the triangles' areas as its area. -/
def c27 : Prop :=
  ∀ (n : ℕ) (P Q R : Fin n → Pt), (∀ i, AffineIndependent ℝ ![P i, Q i, R i]) →
    (Pairwise fun i j => Disjoint (interior (convexHull ℝ {P i, Q i, R i}))
      (interior (convexHull ℝ {P j, Q j, R j}))) →
    area (⋃ i, convexHull ℝ {P i, Q i, R i}) = ∑ i, area (convexHull ℝ {P i, Q i, R i})

theorem c27_true : c27 := by
  intro n P Q R hind hdisj
  rw [BookI.Prop43to46Aux.area_union P Q R hind hdisj]
  exact Finset.sum_congr rfl (fun i _ => (BookI.Prop43to46Aux.area_tri (hind i)).symm)

/-- **hero-geometrica-21-28** (Geometrica 21.28-29, addition of Makarios). "If I want to make an equilateral
triangle from any given area, I do thus: 30 times the given area, the thirteenth of it I set equal to the square of
the triangle's side; then I take the square root and have exactly the number of the side." "Further let the height
of an equilateral triangle be given us, 26. If I want to find from it the size of each side, I do thus: always
2 times the height, then I take of the product the 13th and add it to the units of the height." (The fraction is
garbled in the edition; the 13th is the reading that gives the side 30 from the height 26, Hero's 13/15 rule.) -/
def c28 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist B C → dist B C = dist C A →
    dist B C ^ 2 = 30 * area (convexHull ℝ {A, B, C}) / 13 ∧
    ∀ H : Pt, H ∈ line[ℝ, B, C] → inner ℝ (A - H) (C - B) = 0 → dist B C = dist A H + 2 * dist A H / 13

theorem c28_false : ¬ c28 := by
  intro h
  have := (h _ _ _ e_ai (e_AB.trans e_BC.symm) (e_BC.trans e_CA.symm)).1
  rw [e_area, e_BC] at this
  exact sqrt3_ne (by linarith)

/-- **hero-geometrica-21-30** (Geometrica 21.30). "In any scalene acute-angled triangle the squares on the two sides
enclosing the acute angle are greater than the square on the remaining, opposite one. And in any scalene
obtuse-angled triangle the squares on the two sides enclosing the obtuse angle are less than the square on the
remaining, opposite one. And in any right-angled triangle the squares on the two sides enclosing the right angle are
equal to the square on the remaining, opposite one. In every triangle the two sides in any combination are greater
than the remaining one. And in every circle the circumference is 3 1/7 of the diameter." -/
def c29 : Prop :=
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    dist A B ≠ dist B C → dist B C ≠ dist C A → dist C A ≠ dist A B →
    ∠ B A C < π / 2 → ∠ A B C < π / 2 → ∠ A C B < π / 2 →
    dist B C ^ 2 < dist A B ^ 2 + dist A C ^ 2) ∧
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    dist A B ≠ dist B C → dist B C ≠ dist C A → dist C A ≠ dist A B →
    π / 2 < ∠ B A C → dist A B ^ 2 + dist A C ^ 2 < dist B C ^ 2) ∧
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C = π / 2 →
    dist A B ^ 2 + dist A C ^ 2 = dist B C ^ 2) ∧
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    dist B C < dist B A + dist A C ∧ dist A C < dist A B + dist B C ∧ dist A B < dist B C + dist C A) ∧
  (∀ r : ℝ, 0 < r → 2 * π * r = (3 + 1 / 7) * (2 * r))

theorem c29_false : ¬ c29 := fun h => c05_false h.2.2.2.2

/-- **hero-geometrica-22-13** (Geometrica 22.13-24). Summary rules. Equilateral triangle: side times side, times 13,
a thirtieth of it is the area; "and again another way: side times side, half the base times half the base, subtract
this from the former, take the square root; this is the height." Any triangle: base times height, half of it.
Equilateral quadrilateral: side times side; the diagonal is the root of twice the area. Oblong: side times side; the
diagonal the root of the sum of the squares of the sides. Pentagon side² × 5/3, hexagon × 13/5, heptagon × 43/12,
octagon × 29/6, nonagon × 51/8, decagon × 15/2, "and again another way × 38/5; this is the more accurate",
hendecagon × 66/7, dodecagon × 45/4. Circle: d² × 11/14; circumference 3 d and a seventh of d, or 22 d / 7; area
from the circumference C² × 7/88; from diameter and circumference added: (d + C) × 7/29 is the diameter, and half
the diameter times half the circumference the area. Of semicircles: area d² × 11/28; the periphery d × 22/14; the
diameter from the periphery × 14/22; the area from the periphery C² × 7/44; the periphery from the area: root of
area × 44/7; the diameter from the area: root of area × 28/11. (The semicircle is the segment `segm O u r 0`, its
periphery the arc `π r`.) -/
def c30 : Prop :=
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist B C → dist B C = dist C A →
    area (convexHull ℝ {A, B, C}) = dist A B ^ 2 * 13 / 30 ∧
    ∀ H : Pt, H ∈ line[ℝ, B, C] → inner ℝ (A - H) (C - B) = 0 →
      dist A H = √(dist A B ^ 2 - (dist B C / 2) ^ 2)) ∧
  (∀ A B C H : Pt, AffineIndependent ℝ ![A, B, C] → H ∈ line[ℝ, B, C] → inner ℝ (A - H) (C - B) = 0 →
    area (convexHull ℝ {A, B, C}) = dist B C * dist A H / 2) ∧
  (∀ A B : Pt, A ≠ B →
    area (convexHull ℝ {A, B, B + rot (B - A), A + rot (B - A)}) = dist A B ^ 2 ∧
    dist A (B + rot (B - A)) = √(2 * area (convexHull ℝ {A, B, B + rot (B - A), A + rot (B - A)}))) ∧
  (∀ (A B : Pt) (t : ℝ), A ≠ B → 0 < t →
    area (convexHull ℝ {A, B, B + t • rot (B - A), A + t • rot (B - A)}) =
      dist A B * dist A (A + t • rot (B - A)) ∧
    dist A (B + t • rot (B - A)) = √(dist A B ^ 2 + dist A (A + t • rot (B - A)) ^ 2)) ∧
  regRule 5 (5 / 3) ∧ regRule 6 (13 / 5) ∧ regRule 7 (43 / 12) ∧ regRule 8 (29 / 6) ∧
  regRule 9 (51 / 8) ∧ regRule 10 (15 / 2) ∧ regRule 10 (38 / 5) ∧
  (∀ (O : Pt) (ρ θ : ℝ), 0 < ρ →
    |area (regPoly 10 O ρ θ) - dist (regVert 10 O ρ θ 0) (regVert 10 O ρ θ 1) ^ 2 * (38 / 5)| <
      |area (regPoly 10 O ρ θ) - dist (regVert 10 O ρ θ 0) (regVert 10 O ρ θ 1) ^ 2 * (15 / 2)|) ∧
  regRule 11 (66 / 7) ∧ regRule 12 (45 / 4) ∧
  (∀ (O : Pt) (r : ℝ), 0 < r →
    area (Metric.closedBall O r) = (2 * r) ^ 2 * 11 / 14 ∧
    2 * π * r = 3 * (2 * r) + (2 * r) / 7 ∧
    2 * π * r = (2 * r) * 22 / 7 ∧
    area (Metric.closedBall O r) = (2 * π * r) ^ 2 * 7 / 88 ∧
    2 * r = (2 * r + 2 * π * r) * 7 / 29 ∧
    area (Metric.closedBall O r) = (2 * r) / 2 * ((2 * π * r) / 2)) ∧
  (∀ (O u : Pt) (r : ℝ), ‖u‖ = 1 → 0 < r →
    area (segm O u r 0) = (2 * r) ^ 2 * 11 / 28 ∧
    π * r = (2 * r) * 22 / 14 ∧
    2 * r = (π * r) * 14 / 22 ∧
    area (segm O u r 0) = (π * r) ^ 2 * 7 / 44 ∧
    π * r = √(area (segm O u r 0) * 44 / 7) ∧
    2 * r = √(area (segm O u r 0) * 28 / 11))

theorem c30_false : ¬ c30 := by
  intro h
  have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 1 one_pos).2.2.1
  nlinarith [Real.pi_lt_d4]

/-- **hero-geometrica-24-17** (Geometrica 24.17). "Let there be a square with each side 4 feet, and a circle
inscribed in it; to find its diameter. The diameter of the circle will be found as great as the side of the
square." Stated for every square. -/
def c31 : Prop :=
  ∀ A B : Pt, A ≠ B → ∀ (O : Pt) (r : ℝ), 0 < r →
    touches O r A B → touches O r B (B + rot (B - A)) →
    touches O r (B + rot (B - A)) (A + rot (B - A)) → touches O r (A + rot (B - A)) A →
    2 * r = dist A B

theorem c31_true : c31 := by
  intro A B hAB O r hr t1 t2 t3 t4
  obtain ⟨a1, ha0, ha1, hda, hall_a⟩ := touches_iff t1
  obtain ⟨b1, hb0, hb1, hdb, hall_b⟩ := touches_iff t2
  obtain ⟨c1, hc0, hc1, hdc, hall_c⟩ := touches_iff (touches_symm t3)
  obtain ⟨d1, hd0, hd1, hdd, hall_d⟩ := touches_iff (touches_symm t4)
  have hN : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
    have hd := dist_pos.2 hAB
    have := dsq A B
    nlinarith
  have key := sq_alg (O 0 - A 0) (O 1 - A 1) (B 0 - A 0) (B 1 - A 1) r a1 b1 c1 d1 hN
    (by rw [← hda, dsq]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot0, rot1]; ring)
    ((sq_le hr (hall_a c1 hc0 hc1)).trans_eq (by
      rw [dsq]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot0, rot1]; ring))
    (by rw [← hdc, dsq]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot0, rot1]; ring)
    ((sq_le hr (hall_c a1 ha0 ha1)).trans_eq (by
      rw [dsq]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot0, rot1]; ring))
    (by rw [← hdd, dsq]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot0, rot1]; ring)
    ((sq_le hr (hall_d b1 hb0 hb1)).trans_eq (by
      rw [dsq]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot0, rot1]; ring))
    (by rw [← hdb, dsq]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot0, rot1]; ring)
    ((sq_le hr (hall_b d1 hd0 hd1)).trans_eq (by
      rw [dsq]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot0, rot1]; ring))
    ((sq_le hr (hall_a (1 / 2) (by norm_num) (by norm_num))).trans_eq (by
      rw [dsq]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot0, rot1]; ring))
  refine (pow_left_inj₀ (by positivity) dist_nonneg two_ne_zero).1 ?_
  rw [dsq A B]
  linear_combination key

end OldestOpen.Listed.r3u52
