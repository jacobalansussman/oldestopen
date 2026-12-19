import Mathlib
import OldestOpen.Euclid.BookI

/-!
Conventions.
* Plane geometry is in `Pt = EuclideanSpace ℝ (Fin 2)` (`OldestOpen.Euclid.Basic`). A circle with centre `O` and
  radius `r` is the set of points `X` with `dist X O = r`; "inside" is `dist X O < r`, "outside" is `r < dist X O`.
* Euclid's *Data*: a thing is "given" (in magnitude, in position, in ratio, Data defs. 1-4) when it is fixed by
  the data. So "if ... then X is given" is stated as: any two figures that agree in all the given data agree in
  `X`. A circle "given in magnitude" is one of a given radius; "given in position" is a fixed centre and radius.
* "Two straight lines contain an area in an angle": the parallelogram with sides `BA`, `BC` at the angle `ABC`,
  i.e. the region `convexHull ℝ {B, A, A + (C - B), C}`, measured by `area`. "The rectangle contained by `X`, `Y`"
  and "the square on `X`" are taken by their size (`X * Y`, `X ^ 2`), as in `OldestOpen.Euclid.BookII`.
* A ratio of lines is the quotient of their lengths (positive reals).
* "At right angles" for two lines is a zero inner product of their directions.
* Where the text leaves a choice of side (the two tangents from a point, the two points of a circle at a given
  chord from a point, the two segments a chord cuts off) the side is fixed as part of the data (R8): two figures
  are compared only when the sought point lies on the same side.
-/

namespace OldestOpen.Listed.r2u04

open EuclideanGeometry OldestOpen.Euclid Real

/-! ## Helpers -/

private lemma dsq (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

private lemma sq_of_dist {x y : Pt} {r : ℝ} (h : dist x y = r) :
    (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = r ^ 2 := by rw [← dsq, h]

private lemma dist_of_sq {x y : Pt} {r : ℝ} (hr : 0 ≤ r) (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = r ^ 2) :
    dist x y = r := by
  have := dsq x y
  rw [h] at this
  exact (pow_left_inj₀ dist_nonneg hr two_ne_zero).1 this

private lemma inn (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two] <;> ring

private lemma ext2 {x y : Pt} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma lm (P Q : Pt) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap P Q t i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module']
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

private lemma mid (A B : Pt) (i : Fin 2) : midpoint ℝ A B i = (A i + B i) / 2 := by
  rw [midpoint, lm]; simp only [invOf_eq_inv]; ring

private lemma ne_coord {x y : Pt} (h : x ≠ y) : x 0 - y 0 ≠ 0 ∨ x 1 - y 1 ≠ 0 := by
  by_contra hc
  push_neg at hc
  exact h (ext2 (by linarith [hc.1]) (by linarith [hc.2]))

private lemma npos {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < a ^ 2 + b ^ 2 := by
  rcases h with h | h
  · have := lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg b]
  · have := lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg a]

/-- In the plane, two vectors perpendicular to the same nonzero vector are parallel. -/
private lemma par2 {u0 u1 v0 v1 w0 w1 : ℝ} (hw : w0 ≠ 0 ∨ w1 ≠ 0) (hu : u0 * w0 + u1 * w1 = 0)
    (hv : v0 * w0 + v1 * w1 = 0) : u0 * v1 - u1 * v0 = 0 := by
  have h0 : (u0 * v1 - u1 * v0) * w0 = 0 := by linear_combination v1 * hu - u1 * hv
  have h1 : (u0 * v1 - u1 * v0) * w1 = 0 := by linear_combination (-v0) * hu + u0 * hv
  rcases hw with hw | hw
  · exact (mul_eq_zero.1 h0).resolve_right hw
  · exact (mul_eq_zero.1 h1).resolve_right hw

/-- Two distinct points at equal distances from two distinct points `P`, `Q` lie on opposite sides of the line
`PQ`. -/
private lemma opp {P Q X Y : Pt} (hPQ : P ≠ Q) (hXY : X ≠ Y) (hP : dist X P = dist Y P)
    (hQ : dist X Q = dist Y Q) : line[ℝ, P, Q].SOppSide X Y := by
  have eP : (X 0 - P 0) ^ 2 + (X 1 - P 1) ^ 2 = (Y 0 - P 0) ^ 2 + (Y 1 - P 1) ^ 2 := by
    rw [← dsq, ← dsq, hP]
  have eQ : (X 0 - Q 0) ^ 2 + (X 1 - Q 1) ^ 2 = (Y 0 - Q 0) ^ 2 + (Y 1 - Q 1) ^ 2 := by
    rw [← dsq, ← dsq, hQ]
  have hw := ne_coord hXY
  have hqw : (Q 0 - P 0) * (X 0 - Y 0) + (Q 1 - P 1) * (X 1 - Y 1) = 0 := by
    linear_combination (eP - eQ) / 2
  have hmw : ((X 0 + Y 0) / 2 - P 0) * (X 0 - Y 0) + ((X 1 + Y 1) / 2 - P 1) * (X 1 - Y 1) = 0 := by
    linear_combination eP / 2
  have hK := par2 hw hmw hqw
  have hn := npos (ne_coord hPQ.symm)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) =
      ((X 0 + Y 0) / 2 - P 0) * (Q 0 - P 0) + ((X 1 + Y 1) / 2 - P 1) * (Q 1 - P 1) :=
    ⟨_, div_mul_cancel₀ _ hn.ne'⟩
  have hM : midpoint ℝ X Y = AffineMap.lineMap P Q t := by
    apply ext2
    · rw [mid, lm]
      have : ((X 0 + Y 0) / 2 - P 0 - t * (Q 0 - P 0)) * ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) = 0 := by
        linear_combination (Q 1 - P 1) * hK - (Q 0 - P 0) * ht
      linarith [(mul_eq_zero.1 this).resolve_right hn.ne']
    · rw [mid, lm]
      have : ((X 1 + Y 1) / 2 - P 1 - t * (Q 1 - P 1)) * ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) = 0 := by
        linear_combination (-(Q 0 - P 0)) * hK - (Q 1 - P 1) * ht
      linarith [(mul_eq_zero.1 this).resolve_right hn.ne']
  have hMl : midpoint ℝ X Y ∈ line[ℝ, P, Q] := by
    rw [hM]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hwpos := npos hw
  refine ⟨(wbtw_midpoint ℝ X Y).wOppSide₁₃ hMl, ?_, ?_⟩
  · intro hx
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hx
    have h0 := congrArg (fun p : Pt => p 0) hs
    have h1 := congrArg (fun p : Pt => p 1) hs
    simp only [lm] at h0 h1
    have : (X 0 - P 0) * (X 0 - Y 0) + (X 1 - P 1) * (X 1 - Y 1) = 0 := by
      linear_combination s * hqw - (X 0 - Y 0) * h0 - (X 1 - Y 1) * h1
    have : (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 = 0 := by linear_combination 2 * this - 2 * hmw
    linarith
  · intro hy
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hy
    have h0 := congrArg (fun p : Pt => p 0) hs
    have h1 := congrArg (fun p : Pt => p 1) hs
    simp only [lm] at h0 h1
    have : (Y 0 - P 0) * (X 0 - Y 0) + (Y 1 - P 1) * (X 1 - Y 1) = 0 := by
      linear_combination s * hqw - (X 0 - Y 0) * h0 - (X 1 - Y 1) * h1
    have : (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 = 0 := by linear_combination -2 * this + 2 * hmw
    linarith

private theorem fact2 : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩

private noncomputable def ori : Module.Oriented ℝ Pt (Fin 2) :=
  ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation⟩

/-- A chord is twice the radius times the sine of the angle in its segment. -/
private lemma chord {O A B C : Pt} {r : ℝ} (hA : dist A O = r) (hB : dist B O = r) (hC : dist C O = r)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) : dist A C = 2 * r * Real.sin (∠ A B C) := by
  have := fact2
  letI := ori
  let s : EuclideanGeometry.Sphere Pt := ⟨O, r⟩
  have h := EuclideanGeometry.Sphere.dist_div_sin_oangle_eq_two_mul_radius (s := s)
    (EuclideanGeometry.mem_sphere.2 hA) (EuclideanGeometry.mem_sphere.2 hB)
    (EuclideanGeometry.mem_sphere.2 hC) hAB hAC hBC
  have hang : ∠ A B C = |(∡ A B C).toReal| := EuclideanGeometry.angle_eq_abs_oangle_toReal hAB hBC.symm
  have hsin : Real.sin (∠ A B C) = |(∡ A B C).sin| := by
    rw [hang, ← Real.Angle.sin_toReal]
    have h1 := Real.Angle.neg_pi_lt_toReal (∡ A B C)
    have h2 := Real.Angle.toReal_le_pi (∡ A B C)
    rcases le_total 0 (∡ A B C).toReal with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht h2)]
    · have : 0 ≤ Real.sin (-(∡ A B C).toReal) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at this
      rw [abs_of_nonpos ht, Real.sin_neg, abs_of_nonpos (by linarith)]
  rw [hsin]
  have hr : 0 < r := by
    rcases (dist_nonneg : 0 ≤ dist A O).lt_or_eq with h0 | h0
    · linarith
    · exfalso; apply hAB
      have e1 : A = O := dist_eq_zero.1 h0.symm
      have e2 : B = O := dist_eq_zero.1 (by rw [hB, ← hA, ← h0])
      rw [e1, e2]
  by_cases hz : |(∡ A B C).sin| = 0
  · rw [hz, div_zero] at h; linarith
  · rw [div_eq_iff hz] at h
    exact h

/-- The parallelogram on `BA`, `BC` has area `BA · BC · sin ABC`. -/
private lemma pg_area (A B C : Pt) :
    area (convexHull ℝ {B, A, A + (C - B), C}) = dist A B * dist C B * Real.sin (∠ A B C) := by
  rw [BookI.Prop43to46Aux.area_pgram (a := B) (b := A) (c := A + (C - B)) (d := C) rfl,
    ← BookI.Prop43to46Aux.norm_mul_sin]
  simp only [EuclideanGeometry.angle, dist_eq_norm, vsub_eq_sub]

/-! ## Euclid, *Data* -/

/-- euclid-data-prop82 (Data 82). "If four straight lines are proportional, then as the first is to the line to
which the second has a given ratio, so will the third be to the line to which the fourth has a given ratio."
Stated: for each given ratio `k` there is a ratio `m`, fixed by `k` alone, such that whenever `A : B = C : D`,
`B : E = k` and `D : F = m`, then `A : E = C : F`. -/
def c01 : Prop :=
  ∀ k : ℝ, 0 < k → ∃ m : ℝ, 0 < m ∧ ∀ A B C D E F : ℝ, 0 < A → 0 < B → 0 < C → 0 < D → 0 < E → 0 < F →
    A / B = C / D → B / E = k → D / F = m → A / E = C / F

theorem c01_true : c01 := by
  intro k hk
  refine ⟨k, hk, ?_⟩
  intro A B C D E F hA hB hC hD hE hF h hBE hDF
  rw [div_eq_iff hE.ne'] at hBE
  rw [div_eq_iff hF.ne'] at hDF
  rw [div_eq_div_iff hB.ne' hD.ne'] at h
  rw [div_eq_div_iff hE.ne' hF.ne']
  subst hBE hDF
  have : k * (A * F) = k * (C * E) := by linear_combination h
  exact mul_left_cancel₀ hk.ne' this

/-- euclid-data-prop83 (Data 83). "If four straight lines are so related to one another that, any three of them
being taken and a fourth added to which the remaining one has a given ratio, the four are proportional, then as
the fourth is to the third, so will the second be to the line to which the first has a given ratio."
Stated as in the proof: `A : B = C : E` where `D : E = k` is given; then for a ratio `m` fixed by `k` alone,
whenever `A : G = m`, `D : C = B : G`. -/
def c02 : Prop :=
  ∀ k : ℝ, 0 < k → ∃ m : ℝ, 0 < m ∧ ∀ A B C D E G : ℝ, 0 < A → 0 < B → 0 < C → 0 < D → 0 < E → 0 < G →
    D / E = k → A / B = C / E → A / G = m → D / C = B / G

theorem c02_true : c02 := by
  intro k hk
  refine ⟨k, hk, ?_⟩
  intro A B C D E G hA hB hC hD hE hG hDE h hAG
  rw [div_eq_iff hE.ne'] at hDE
  rw [div_eq_iff hG.ne'] at hAG
  rw [div_eq_div_iff hB.ne' hE.ne'] at h
  rw [div_eq_div_iff hC.ne' hG.ne']
  subst hDE hAG
  linear_combination h

/-- euclid-data-prop84 (Data 84). "If two straight lines contain a given area in a given angle, and one is
greater than the other by a given line, each of them will be given." The lines are `BA`, `BC` with `BA` the
greater. -/
def c03 : Prop :=
  ∀ A B C A' B' C' : Pt, A ≠ B → C ≠ B → A' ≠ B' → C' ≠ B' → 0 < ∠ A B C → ∠ A B C < π →
    ∠ A' B' C' = ∠ A B C →
    area (convexHull ℝ {B, A, A + (C - B), C}) = area (convexHull ℝ {B', A', A' + (C' - B'), C'}) →
    dist B C < dist A B → dist A B - dist B C = dist A' B' - dist B' C' →
    dist A B = dist A' B' ∧ dist B C = dist B' C'

/-- The parallelogram in a given angle `θ` (`0 < θ < π`) with sides `x`, `y`: equal areas give equal products. -/
private lemma prod_eq {A B C A' B' C' : Pt} (h0 : 0 < ∠ A B C) (hπ : ∠ A B C < π)
    (ha : ∠ A' B' C' = ∠ A B C)
    (har : area (convexHull ℝ {B, A, A + (C - B), C}) = area (convexHull ℝ {B', A', A' + (C' - B'), C'})) :
    dist A B * dist B C = dist A' B' * dist B' C' := by
  rw [pg_area, pg_area, ha, dist_comm C B, dist_comm C' B'] at har
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  exact mul_right_cancel₀ hs.ne' har

theorem c03_true : c03 := by
  intro A B C A' B' C' hAB hCB hAB' hCB' h0 hπ ha har hlt hd
  have hp := prod_eq h0 hπ ha har
  have hx := dist_pos.2 hAB
  have hy := dist_pos.2 hCB.symm
  have hy' := dist_pos.2 hCB'.symm
  have hx' := dist_pos.2 hAB'
  set x := dist A B; set y := dist B C; set x' := dist A' B'; set y' := dist B' C'
  have hyy : (y - y') * (y + y' + (x - y)) = 0 := by
    have : x' = y' + (x - y) := by linarith
    rw [this] at hp; linear_combination hp
  have hpos : 0 < y + y' + (x - y) := by linarith
  have := (mul_eq_zero.1 hyy).resolve_right hpos.ne'
  constructor <;> linarith

/-- euclid-data-prop85 (Data 85). "If two straight lines contain a given area in a given angle, and their sum is
given, each of them will be given." Nothing tells the two lines apart, so "each is given" is read as: the pair
of lengths is fixed (R8). -/
def c04 : Prop :=
  ∀ A B C A' B' C' : Pt, A ≠ B → C ≠ B → A' ≠ B' → C' ≠ B' → 0 < ∠ A B C → ∠ A B C < π →
    ∠ A' B' C' = ∠ A B C →
    area (convexHull ℝ {B, A, A + (C - B), C}) = area (convexHull ℝ {B', A', A' + (C' - B'), C'}) →
    dist A B + dist B C = dist A' B' + dist B' C' →
    (dist A B = dist A' B' ∧ dist B C = dist B' C') ∨ (dist A B = dist B' C' ∧ dist B C = dist A' B')

theorem c04_true : c04 := by
  intro A B C A' B' C' _ _ _ _ h0 hπ ha har hs
  have hp := prod_eq h0 hπ ha har
  set x := dist A B; set y := dist B C; set x' := dist A' B'; set y' := dist B' C'
  have : (x - x') * (x - y') = 0 := by
    have : y = x' + y' - x := by linarith
    rw [this] at hp; linear_combination -hp
  rcases mul_eq_zero.1 this with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- euclid-data-prop86 (Data 86). "If two straight lines contain a given area in a given angle, and the square
on one is greater than the square on the other by a given area more than in a ratio, each of them will be
given." The square on `BC` exceeds `k` times the square on `BA` by a given positive area. -/
def c05 : Prop :=
  ∀ k : ℝ, 0 < k → ∀ A B C A' B' C' : Pt, A ≠ B → C ≠ B → A' ≠ B' → C' ≠ B' → 0 < ∠ A B C → ∠ A B C < π →
    ∠ A' B' C' = ∠ A B C →
    area (convexHull ℝ {B, A, A + (C - B), C}) = area (convexHull ℝ {B', A', A' + (C' - B'), C'}) →
    0 < dist B C ^ 2 - k * dist A B ^ 2 →
    dist B C ^ 2 - k * dist A B ^ 2 = dist B' C' ^ 2 - k * dist A' B' ^ 2 →
    dist A B = dist A' B' ∧ dist B C = dist B' C'

theorem c05_true : c05 := by
  intro k hk A B C A' B' C' hAB hCB hAB' hCB' h0 hπ ha har _ he
  have hp := prod_eq h0 hπ ha har
  have hx := dist_pos.2 hAB
  have hy := dist_pos.2 hCB.symm
  have hy' := dist_pos.2 hCB'.symm
  have hx' := dist_pos.2 hAB'
  set x := dist A B; set y := dist B C; set x' := dist A' B'; set y' := dist B' C'
  have hxx : x = x' := by
    rcases lt_trichotomy x x' with h | h | h
    · exfalso
      have hyy : y' < y := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left (mul_self_lt_mul_self hx.le h) hk,
        mul_self_lt_mul_self hy'.le hyy]
    · exact h
    · exfalso
      have hyy : y < y' := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left (mul_self_lt_mul_self hx'.le h) hk,
        mul_self_lt_mul_self hy.le hyy]
  refine ⟨hxx, ?_⟩
  rw [hxx] at hp
  exact mul_left_cancel₀ hx'.ne' hp

/-- euclid-data-prop87 (Data 87). "If in a circle given in magnitude a straight line is drawn cutting off a
segment containing a given angle, the line drawn is given in magnitude." -/
def c06 : Prop :=
  ∀ (O A B C O' A' B' C' : Pt) (r : ℝ), dist A O = r → dist B O = r → dist C O = r →
    dist A' O' = r → dist B' O' = r → dist C' O' = r → A ≠ B → A ≠ C → B ≠ C →
    A' ≠ B' → A' ≠ C' → B' ≠ C' → ∠ A B C = ∠ A' B' C' → dist A C = dist A' C'

theorem c06_true : c06 := by
  intro O A B C O' A' B' C' r hA hB hC hA' hB' hC' h1 h2 h3 h1' h2' h3' ha
  rw [chord hA hB hC h1 h2 h3, chord hA' hB' hC' h1' h2' h3', ha]

/-- euclid-data-prop88 (Data 88). "If in a circle given in magnitude a straight line given in magnitude is drawn,
it will cut off a segment containing a given angle." The chord `AC` cuts off two segments; the angle at `B` in
the segment on the same side as the centre, or in the other one, is compared with the angle in the
corresponding segment of the second figure. -/
def c07 : Prop :=
  ∀ (O A B C O' A' B' C' : Pt) (r : ℝ), dist A O = r → dist B O = r → dist C O = r →
    dist A' O' = r → dist B' O' = r → dist C' O' = r → A ≠ B → A ≠ C → B ≠ C →
    A' ≠ B' → A' ≠ C' → B' ≠ C' → dist A C = dist A' C' →
    (line[ℝ, A, C].SSameSide B O ↔ line[ℝ, A', C'].SSameSide B' O') → ∠ A B C = ∠ A' B' C'

/-- euclid-data-prop89 (Data 89). "If on a circle given in position a given point is taken, and from it a
straight line is inflected to the circumference making a given angle, the other end of the inflected line is
given." The line `BAC` is inflected at `A` on the circumference; `C` is compared on the same side of the line
from `B` through the centre. -/
def c08 : Prop :=
  ∀ (O B A C A' C' : Pt) (r : ℝ), 0 < r → dist B O = r → dist A O = r → dist C O = r → dist A' O = r →
    dist C' O = r → A ≠ B → A ≠ C → B ≠ C → A' ≠ B → A' ≠ C' → B ≠ C' → ∠ B A C = ∠ B A' C' →
    ¬ line[ℝ, B, O].SOppSide C C' → C = C'

theorem c08_true : c08 := by
  intro O B A C A' C' r hr hB hA hC hA' hC' h1 h2 h3 h1' h2' h3' ha hside
  have e1 := chord hB hA hC h1.symm h3 h2
  have e2 := chord hB hA' hC' h1'.symm h3' h2'
  have hBO : B ≠ O := by
    intro h; rw [h, dist_self] at hB; linarith
  by_contra hne
  exact hside (opp hBO hne (by rw [dist_comm C B, dist_comm C' B, e1, e2, ha]) (by rw [hC, hC']))

/-- From a tangent: the touching point `A` of a line from `C` satisfies `CA² + r² = CO²`. -/
private lemma tangent_sq {O C A : Pt} {r : ℝ} (hC : r < dist C O) (hA : dist A O = r)
    (ht : ∀ X ∈ line[ℝ, C, A], r ≤ dist X O) :
    (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 = (C 0 - O 0) ^ 2 + (C 1 - O 1) ^ 2 - r ^ 2 := by
  have eA := sq_of_dist hA
  have hr : 0 ≤ r := by rw [← hA]; exact dist_nonneg
  have hCA : C ≠ A := by intro h; rw [h, hA] at hC; linarith
  have hu := ne_coord hCA
  have hn := npos hu
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (A 0 - O 0) * (A 0 - C 0) + (A 1 - O 1) * (A 1 - C 1) := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n : ℝ, n = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := ⟨_, rfl⟩
  rw [← hn'] at hn
  have key : ∀ s : ℝ, 0 ≤ 2 * s * p + s ^ 2 * n := by
    intro s
    have h := ht (AffineMap.lineMap C A (1 + s)) (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
    have h2 : r ^ 2 ≤ dist (AffineMap.lineMap C A (1 + s)) O ^ 2 := pow_le_pow_left₀ hr h 2
    rw [dsq, lm, lm] at h2
    rw [hp, hn']
    nlinarith [h2, eA]
  have hp0 : p = 0 := by
    have h := key (-p / n)
    have hsn : (-p / n) * n = -p := div_mul_cancel₀ _ hn.ne'
    have h3 : (-p / n) ^ 2 * n = -((-p / n) * p) := by rw [pow_two, mul_assoc, hsn]; ring
    have h2 : 0 ≤ (-p / n) * p := by linarith
    have h4 : 0 ≤ ((-p / n) * p) * n := mul_nonneg h2 hn.le
    have h5 : ((-p / n) * p) * n = -p ^ 2 := by rw [mul_comm (-p / n) p, mul_assoc, hsn]; ring
    have : p ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg p)
    exact (pow_eq_zero_iff two_ne_zero).1 this
  linear_combination (-1 : ℝ) * eA - 2 * hp + 2 * hp0

/-- euclid-data-prop90 (Data 90). "If from a given point a straight line is drawn touching a circle given in
position, the line drawn is given in position and in magnitude." A line touches the circle when it meets it and
no point of it is inside. Any two tangents from the point are equal in length (given in magnitude); the touching
point `A`, hence the tangent, is fixed once its side of the line from the point to the centre is fixed (given in
position, R8). -/
def c09 : Prop :=
  ∀ (O C A A' : Pt) (r : ℝ), 0 < r → r < dist C O → dist A O = r → dist A' O = r →
    (∀ X ∈ line[ℝ, C, A], r ≤ dist X O) → (∀ X ∈ line[ℝ, C, A'], r ≤ dist X O) →
    dist C A = dist C A' ∧ (¬ line[ℝ, C, O].SOppSide A A' → A = A')

theorem c09_true : c09 := by
  intro O C A A' r hr hC hA hA' ht ht'
  have e1 := tangent_sq hC hA ht
  have e2 := tangent_sq hC hA' ht'
  have hCO : C ≠ O := by intro h; rw [h, dist_self] at hC; linarith
  have hd : dist A C = dist A' C := by
    rw [dist_comm A C, dist_comm A' C]
    have h1 : dist C A ^ 2 = dist C A' ^ 2 := by rw [dsq, dsq, e1, e2]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h1
  refine ⟨by rw [dist_comm C A, dist_comm C A', hd], fun hside => ?_⟩
  by_contra hne
  exact hside (opp hCO hne hd (by rw [hA, hA']))

/-- euclid-data-prop91 (Data 91). "If a given point is taken outside a circle given in position, and from the
point a straight line is drawn through the circle, the rectangle contained by the whole line drawn and the part
between the point and the convex circumference is given." The line from `D` meets the circle first at `P`, then
at `Q`. -/
def c10 : Prop :=
  ∀ (O D P Q P' Q' : Pt) (r : ℝ), r < dist D O → dist P O = r → dist Q O = r → dist P' O = r →
    dist Q' O = r → Sbtw ℝ D P Q → Sbtw ℝ D P' Q' → dist D Q * dist D P = dist D Q' * dist D P'

theorem c10_true : c10 := by
  intro O D P Q P' Q' r _ hP hQ hP' hQ' h h'
  have hc : Cospherical ({P, Q, P', Q'} : Set Pt) := ⟨O, r, by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption⟩
  have := EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical_of_angle_eq_zero hc h.ne_right
    h'.ne_right h.angle₂₁₃_eq_zero h'.angle₂₁₃_eq_zero
  rw [dist_comm D Q, dist_comm D P, dist_comm D Q', dist_comm D P', mul_comm (dist Q D),
    mul_comm (dist Q' D)]
  exact this

/-- euclid-data-prop92 (Data 92). "If a given point is taken inside a circle given in position, and through the
point a straight line is drawn across the circle, the rectangle contained by the segments of the line drawn is
given." -/
def c11 : Prop :=
  ∀ (O E P Q P' Q' : Pt) (r : ℝ), dist E O < r → dist P O = r → dist Q O = r → dist P' O = r →
    dist Q' O = r → Sbtw ℝ P E Q → Sbtw ℝ P' E Q' → dist P E * dist E Q = dist P' E * dist E Q'

theorem c11_true : c11 := by
  intro O E P Q P' Q' r _ hP hQ hP' hQ' h h'
  have hc : Cospherical ({P, Q, P', Q'} : Set Pt) := ⟨O, r, by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption⟩
  have := EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical_of_angle_eq_pi hc h.angle₁₂₃_eq_pi
    h'.angle₁₂₃_eq_pi
  rw [dist_comm E Q, dist_comm E Q']
  exact this

/-- euclid-data-prop93 (Data 93). "If in a circle given in magnitude a straight line is drawn cutting off a
segment containing a given angle, and the angle in the segment is bisected, the sum of the lines containing the
given angle will have a given ratio to the bisector, and the rectangle contained by that sum and the part of the
bisector cut off below, towards the circumference, will be given." Chord `BC`, angle `BAC`, bisector `AD`
meeting the chord at `E` and the circle again at `D`. -/
def c12 : Prop :=
  ∀ (O A B C D E O' A' B' C' D' E' : Pt) (r : ℝ),
    dist A O = r → dist B O = r → dist C O = r → dist D O = r →
    dist A' O' = r → dist B' O' = r → dist C' O' = r → dist D' O' = r →
    A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
    A' ≠ B' → A' ≠ C' → A' ≠ D' → B' ≠ C' → B' ≠ D' → C' ≠ D' →
    ∠ B A C = ∠ B' A' C' →
    ∠ B A D = ∠ D A C → 2 * ∠ B A D = ∠ B A C → ∠ B' A' D' = ∠ D' A' C' → 2 * ∠ B' A' D' = ∠ B' A' C' →
    Sbtw ℝ B E C → Sbtw ℝ A E D → Sbtw ℝ B' E' C' → Sbtw ℝ A' E' D' →
    (dist A B + dist A C) / dist A D = (dist A' B' + dist A' C') / dist A' D' ∧
    (dist A B + dist A C) * dist E D = (dist A' B' + dist A' C') * dist E' D'

/-- One figure of Data 93: the ratio is `BC / BD` and the product is `BC · BD`. -/
private lemma d93 {O A B C D E : Pt} {r : ℝ}
    (hA : dist A O = r) (hB : dist B O = r) (hC : dist C O = r) (hD : dist D O = r)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (hbis : ∠ B A D = ∠ D A C) (hBEC : Sbtw ℝ B E C) (hAED : Sbtw ℝ A E D) :
    (dist A B + dist A C) / dist A D = (2 * r * Real.sin (∠ B A C)) / (2 * r * Real.sin (∠ B A D)) ∧
    (dist A B + dist A C) * dist E D = (2 * r * Real.sin (∠ B A C)) * (2 * r * Real.sin (∠ B A D)) := by
  have eBC := chord hB hA hC hAB.symm hBC hAC
  have eBD := chord hB hA hD hAB.symm hBD hAD
  have eDC := chord hD hA hC hAD.symm hCD.symm hAC
  rw [← hbis] at eDC
  rw [← eBC, ← eBD]
  have hc : Cospherical ({A, B, D, C} : Set Pt) := ⟨O, r, by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption⟩
  have pt := EuclideanGeometry.mul_dist_add_mul_dist_eq_mul_dist_of_cospherical hc
    hAED.angle₁₂₃_eq_pi hBEC.angle₁₂₃_eq_pi
  have hDC : dist D C = dist B D := by rw [eDC, eBD]
  have hc2 : Cospherical ({A, D, B, C} : Set Pt) := ⟨O, r, by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption⟩
  have pw := EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical_of_angle_eq_pi hc2
    hAED.angle₁₂₃_eq_pi hBEC.angle₁₂₃_eq_pi
  have st := EuclideanGeometry.dist_sq_mul_dist_add_dist_sq_mul_dist D B C E hBEC.angle₁₂₃_eq_pi
  have hsum : dist B E + dist E C = dist B C := hBEC.wbtw.dist_add_dist
  have hsum2 : dist A E + dist E D = dist A D := hAED.wbtw.dist_add_dist
  have hBDp : 0 < dist B D := dist_pos.2 hBD
  have hADp : 0 < dist A D := dist_pos.2 hAD
  have hBCp : 0 < dist B C := dist_pos.2 hBC
  have c1 : dist D B = dist B D := dist_comm _ _
  have c2 : dist C A = dist A C := dist_comm _ _
  have c3 : dist C E = dist E C := dist_comm _ _
  have c4 : dist D E = dist E D := dist_comm _ _
  rw [hDC, c2] at pt
  rw [c4, c3] at pw
  rw [c1, hDC, c4, c3] at st
  have h1 : dist B C * dist B D ^ 2 = dist B C * (dist E D ^ 2 + dist B E * dist E C) := by
    calc dist B C * dist B D ^ 2 = dist B D ^ 2 * (dist B E + dist E C) := by rw [hsum]; ring
      _ = dist B D ^ 2 * dist E C + dist B D ^ 2 * dist B E := by ring
      _ = _ := st
  have h2 := mul_left_cancel₀ hBCp.ne' h1
  have hbd2 : dist A D * dist E D = dist B D ^ 2 := by
    rw [← hsum2]; linear_combination pw - h2
  have hs : (dist A B + dist A C) * dist B D = dist A D * dist B C := by linear_combination pt
  constructor
  · rw [div_eq_div_iff hADp.ne' hBDp.ne']; linear_combination hs
  · have : (dist A B + dist A C) * dist E D * dist B D = dist B C * dist B D * dist B D := by
      calc (dist A B + dist A C) * dist E D * dist B D
          = (dist A B + dist A C) * dist B D * dist E D := by ring
        _ = dist B C * (dist A D * dist E D) := by rw [hs]; ring
        _ = dist B C * dist B D * dist B D := by rw [hbd2]; ring
    exact mul_right_cancel₀ hBDp.ne' this

theorem c12_true : c12 := by
  intro O A B C D E O' A' B' C' D' E' r hA hB hC hD hA' hB' hC' hD' h1 h2 h3 h4 h5 h6 h1' h2' h3' h4' h5' h6'
    ha hb hb2 hb' hb2' hBEC hAED hBEC' hAED'
  obtain ⟨r1, p1⟩ := d93 hA hB hC hD h1 h2 h3 h4 h5 h6 hb hBEC hAED
  obtain ⟨r2, p2⟩ := d93 hA' hB' hC' hD' h1' h2' h3' h4' h5' h6' hb' hBEC' hAED'
  have e : ∠ B A D = ∠ B' A' D' := by linarith
  constructor
  · rw [r1, r2, ha, e]
  · rw [p1, p2, ha, e]

/-- euclid-data-prop94 (Data 94). "If on the diameter of a circle given in position a given point is taken, and
from the point a straight line is drawn to the circle, and from the intersection a line is drawn at right angles
to the line drawn, and through the point where the perpendicular meets the circumference a parallel to the line
drawn is drawn, the point where the parallel meets the diameter is given, and the rectangle contained by the
parallels is given." Diameter `BC` (centre its midpoint), given point `D` on it, line `DA`, perpendicular `AF`,
parallel `FG` meeting the diameter at `G`. -/
def c13 : Prop :=
  ∀ (B C D A F G A' F' G' : Pt), B ≠ C → Sbtw ℝ B D C →
    dist A (midpoint ℝ B C) = dist B (midpoint ℝ B C) → dist F (midpoint ℝ B C) = dist B (midpoint ℝ B C) →
    F ≠ A → ∠ D A F = π / 2 → G ∈ line[ℝ, B, C] → (∃ t : ℝ, G - F = t • (A - D)) →
    dist A' (midpoint ℝ B C) = dist B (midpoint ℝ B C) → dist F' (midpoint ℝ B C) = dist B (midpoint ℝ B C) →
    F' ≠ A' → ∠ D A' F' = π / 2 → G' ∈ line[ℝ, B, C] → (∃ t : ℝ, G' - F' = t • (A' - D)) →
    G = G' ∧ dist D A * dist G F = dist D A' * dist G' F'

/-- One figure of Data 94: the parallel meets the diameter at `B + C - D` (the reflection of `D` in the centre),
and the rectangle of the parallels is `r² - OD²`. -/
private lemma d94 {B C D A F G : Pt} (hBC : B ≠ C) (hD : Sbtw ℝ B D C)
    (hA : dist A (midpoint ℝ B C) = dist B (midpoint ℝ B C))
    (hF : dist F (midpoint ℝ B C) = dist B (midpoint ℝ B C))
    (hFA : F ≠ A) (hang : ∠ D A F = π / 2) (hG : G ∈ line[ℝ, B, C]) (ht : ∃ t : ℝ, G - F = t • (A - D)) :
    G = B + C - D ∧
      dist D A * dist G F = dist B (midpoint ℝ B C) ^ 2 - dist D (midpoint ℝ B C) ^ 2 := by
  obtain ⟨t, ht⟩ := ht
  have eA : (A 0 - (B 0 + C 0) / 2) ^ 2 + (A 1 - (B 1 + C 1) / 2) ^ 2 =
      (B 0 - (B 0 + C 0) / 2) ^ 2 + (B 1 - (B 1 + C 1) / 2) ^ 2 := by
    have := congrArg (· ^ 2) hA; simp only [dsq, mid] at this; exact this
  have eF : (F 0 - (B 0 + C 0) / 2) ^ 2 + (F 1 - (B 1 + C 1) / 2) ^ 2 =
      (B 0 - (B 0 + C 0) / 2) ^ 2 + (B 1 - (B 1 + C 1) / 2) ^ 2 := by
    have := congrArg (· ^ 2) hF; simp only [dsq, mid] at this; exact this
  obtain ⟨⟨τ, ⟨hτ0, hτ1⟩, hDτ⟩, hDB, hDC⟩ := hD
  have dD0 := congrArg (fun p : Pt => p 0) hDτ
  have dD1 := congrArg (fun p : Pt => p 1) hDτ
  simp only [lm] at dD0 dD1
  have hτp : 0 < τ := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hDB; rw [← hDτ, ← h, AffineMap.lineMap_apply_zero]
  have hτl : τ < 1 := by
    rcases hτ1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hDC; rw [← hDτ, h, AffineMap.lineMap_apply_one]
  obtain ⟨γ, hγ⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hG
  have gG0 := congrArg (fun p : Pt => p 0) hγ
  have gG1 := congrArg (fun p : Pt => p 1) hγ
  simp only [lm] at gG0 gG1
  have gt0 := congrArg (fun p : Pt => p 0) ht
  have gt1 := congrArg (fun p : Pt => p 1) ht
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at gt0 gt1
  have perp := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hang
  rw [inn] at perp
  simp only [vsub_eq_sub, PiLp.sub_apply] at perp
  have hE := npos (ne_coord hBC.symm)
  -- D is strictly inside
  have hδ : (D 0 - (B 0 + C 0) / 2) ^ 2 + (D 1 - (B 1 + C 1) / 2) ^ 2 <
      (B 0 - (B 0 + C 0) / 2) ^ 2 + (B 1 - (B 1 + C 1) / 2) ^ 2 := by
    rw [← dD0, ← dD1]
    have e : (B 0 - (B 0 + C 0) / 2) ^ 2 + (B 1 - (B 1 + C 1) / 2) ^ 2 -
        ((B 0 + τ * (C 0 - B 0) - (B 0 + C 0) / 2) ^ 2 + (B 1 + τ * (C 1 - B 1) - (B 1 + C 1) / 2) ^ 2) =
        τ * (1 - τ) * ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) := by ring
    have := mul_pos (mul_pos hτp (sub_pos.2 hτl)) hE
    linarith
  have hAD : A ≠ D := by
    intro h; rw [h] at eA; linarith
  have hu := npos (ne_coord hAD)
  have hu' : (A 0 - D 0) * (F 0 - A 0) + (A 1 - D 1) * (F 1 - A 1) = 0 := by linear_combination -perp
  have hv : (F 0 + A 0 - B 0 - C 0) * (F 0 - A 0) + (F 1 + A 1 - B 1 - C 1) * (F 1 - A 1) = 0 := by
    linear_combination eF - eA
  have K1 := par2 (ne_coord hFA) hu' hv
  have K2 : (A 0 - D 0) * (C 1 - B 1) - (A 1 - D 1) * (C 0 - B 0) ≠ 0 := by
    intro hK
    have L : ((F 0 - A 0) * (A 0 - (B 0 + C 0) / 2) + (F 1 - A 1) * (A 1 - (B 1 + C 1) / 2)) *
        ((A 0 - D 0) ^ 2 + (A 1 - D 1) ^ 2) = 0 := by
      linear_combination ((A 0 - (B 0 + C 0) / 2) * (A 0 - D 0) + (A 1 - (B 1 + C 1) / 2) * (A 1 - D 1)) * hu'
        + ((A 0 - D 0) * (F 1 - A 1) - (A 1 - D 1) * (F 0 - A 0)) *
          ((τ - 1 / 2) * hK - (A 0 - D 0) * dD1 + (A 1 - D 1) * dD0)
    have L2 := (mul_eq_zero.1 L).resolve_right hu.ne'
    have : (F 0 - A 0) ^ 2 + (F 1 - A 1) ^ 2 = 0 := by linear_combination eF - eA - 2 * L2
    have := npos (ne_coord hFA)
    linarith
  have T : (γ + τ - 1) * ((A 0 - D 0) * (C 1 - B 1) - (A 1 - D 1) * (C 0 - B 0)) = 0 := by
    linear_combination (A 0 - D 0) * gG1 + (A 0 - D 0) * dD1 + (A 0 - D 0) * gt1
      - (A 1 - D 1) * gG0 - (A 1 - D 1) * dD0 - (A 1 - D 1) * gt0 + K1
  have hγτ := (mul_eq_zero.1 T).resolve_right K2
  have hG0 : G 0 = B 0 + C 0 - D 0 := by linear_combination -gG0 - dD0 + (C 0 - B 0) * hγτ
  have hG1 : G 1 = B 1 + C 1 - D 1 := by linear_combination -gG1 - dD1 + (C 1 - B 1) * hγτ
  refine ⟨ext2 (by rw [hG0]; simp only [PiLp.add_apply, PiLp.sub_apply])
    (by rw [hG1]; simp only [PiLp.add_apply, PiLp.sub_apply]), ?_⟩
  have key : t * ((A 0 - D 0) ^ 2 + (A 1 - D 1) ^ 2) =
      ((D 0 - (B 0 + C 0) / 2) ^ 2 + (D 1 - (B 1 + C 1) / 2) ^ 2) -
        ((B 0 - (B 0 + C 0) / 2) ^ 2 + (B 1 - (B 1 + C 1) / 2) ^ 2) := by
    linear_combination (-1 : ℝ) * eA - hu' + (A 0 - D 0) * hG0 + (A 1 - D 1) * hG1
      - (A 0 - D 0) * gt0 - (A 1 - D 1) * gt1
  have htn : t < 0 := by
    by_contra h; push_neg at h
    have := mul_nonneg h hu.le
    linarith
  have hGF : dist G F = |t| * dist A D := by
    rw [dist_eq_norm, ht, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  rw [hGF, abs_of_neg htn, dist_comm D A, dsq B, dsq D]
  simp only [mid]
  rw [show dist A D * (-t * dist A D) = -(t * dist A D ^ 2) by ring, dsq A D]
  linear_combination -key

theorem c13_true : c13 := by
  intro B C D A F G A' F' G' hBC hD hA hF hFA hang hG ht hA' hF' hFA' hang' hG' ht'
  obtain ⟨e1, p1⟩ := d94 hBC hD hA hF hFA hang hG ht
  obtain ⟨e2, p2⟩ := d94 hBC hD hA' hF' hFA' hang' hG' ht'
  exact ⟨e1.trans e2.symm, p1.trans p2.symm⟩

/-- euclid-data-alt-prop (Data, additional proposition in P and Vat.). "If two straight lines contain a given
area in a given angle, and the square on the greater is greater than the square on the less by a given area,
each of them will be given." `BA` is the greater. -/
def c14 : Prop :=
  ∀ A B C A' B' C' : Pt, A ≠ B → C ≠ B → A' ≠ B' → C' ≠ B' → 0 < ∠ A B C → ∠ A B C < π →
    ∠ A' B' C' = ∠ A B C →
    area (convexHull ℝ {B, A, A + (C - B), C}) = area (convexHull ℝ {B', A', A' + (C' - B'), C'}) →
    dist B C < dist A B → dist B' C' < dist A' B' →
    dist A B ^ 2 - dist B C ^ 2 = dist A' B' ^ 2 - dist B' C' ^ 2 →
    dist A B = dist A' B' ∧ dist B C = dist B' C'

theorem c14_true : c14 := by
  intro A B C A' B' C' hAB hCB hAB' hCB' h0 hπ ha har _ _ he
  have hp := prod_eq h0 hπ ha har
  have hx := dist_pos.2 hAB
  have hy := dist_pos.2 hCB.symm
  have hy' := dist_pos.2 hCB'.symm
  have hx' := dist_pos.2 hAB'
  set x := dist A B; set y := dist B C; set x' := dist A' B'; set y' := dist B' C'
  have hxx : x = x' := by
    rcases lt_trichotomy x x' with h | h | h
    · exfalso
      have hyy : y' < y := by nlinarith
      nlinarith [mul_self_lt_mul_self hx.le h, mul_self_lt_mul_self hy'.le hyy]
    · exact h
    · exfalso
      have hyy : y < y' := by nlinarith
      nlinarith [mul_self_lt_mul_self hx'.le h, mul_self_lt_mul_self hy.le hyy]
  refine ⟨hxx, ?_⟩
  rw [hxx] at hp
  exact mul_left_cancel₀ hx'.ne' hp

/-- euclid-data-alt-lemma (Data, lemma after the additional proposition). "How is the rectangle contained by
`AB`, `BC` given when the angle `ABC` is supposed obtuse?" Answered by the proof: it is given (fixed by the given
angle and the given parallelogram). -/
def c15 : Prop :=
  ∀ A B C A' B' C' : Pt, A ≠ B → C ≠ B → A' ≠ B' → C' ≠ B' → π / 2 < ∠ A B C → ∠ A B C < π →
    ∠ A' B' C' = ∠ A B C →
    area (convexHull ℝ {B, A, A + (C - B), C}) = area (convexHull ℝ {B', A', A' + (C' - B'), C'}) →
    dist A B * dist B C = dist A' B' * dist B' C'

theorem c15_true : c15 := by
  intro A B C A' B' C' _ _ _ _ h0 hπ ha har
  exact prod_eq (by linarith [Real.pi_pos]) hπ ha har

/-! ## Euclid, *Elements* III -/

/-- euclid-elements-iii-1 (Elements III.1). "To find the centre of a given circle." The circle is given as its
points; the centre is constructible from them. -/
def c16 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → Constructible (Metric.sphere O r) O

theorem c16_true : c16 := by
  intro O r hr
  obtain ⟨e0, c00, c01⟩ : ∃ e0 : Pt, e0 0 = r ∧ e0 1 = 0 :=
    ⟨EuclideanSpace.single 0 r, by simp, by simp⟩
  obtain ⟨e1, c10, c11⟩ : ∃ e1 : Pt, e1 0 = 0 ∧ e1 1 = r :=
    ⟨EuclideanSpace.single 1 r, by simp, by simp⟩
  have mem : ∀ X : Pt, (X 0 - O 0) ^ 2 + (X 1 - O 1) ^ 2 = r ^ 2 → Constructible (Metric.sphere O r) X :=
    fun X h => .base (Metric.mem_sphere.2 (dist_of_sq hr.le h))
  have hP := mem (O + e0) (by simp only [PiLp.add_apply, c00, c01]; ring)
  have hQ := mem (O - e0) (by simp only [PiLp.sub_apply, c00, c01]; ring)
  have hP' := mem (O + e1) (by simp only [PiLp.add_apply, c10, c11]; ring)
  have hQ' := mem (O - e1) (by simp only [PiLp.sub_apply, c10, c11]; ring)
  have hPQ : O + e0 ≠ O - e0 := by
    intro h; have := congrArg (fun p : Pt => p 0) h
    simp only [PiLp.add_apply, PiLp.sub_apply, c00] at this; linarith
  have hPQ' : O + e1 ≠ O - e1 := by
    intro h; have := congrArg (fun p : Pt => p 1) h
    simp only [PiLp.add_apply, PiLp.sub_apply, c11] at this; linarith
  have hO1 : O = AffineMap.lineMap (O + e0) (O - e0) (1 / 2 : ℝ) := by
    apply ext2 <;> rw [lm] <;> simp only [PiLp.add_apply, PiLp.sub_apply] <;> ring
  have hO2 : O = AffineMap.lineMap (O + e1) (O - e1) (1 / 2 : ℝ) := by
    apply ext2 <;> rw [lm] <;> simp only [PiLp.add_apply, PiLp.sub_apply] <;> ring
  refine .lineLine hP hQ hP' hQ' hPQ hPQ' ?_ ?_ ?_
  · intro h
    have hm : O + e1 ∈ line[ℝ, O + e0, O - e0] := by rw [h]; exact left_mem_affineSpan_pair ℝ _ _
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hm
    have := congrArg (fun p : Pt => p 1) hs
    simp only [lm, PiLp.add_apply, PiLp.sub_apply, c01, c11] at this
    have : r = 0 := by linear_combination -this
    linarith
  · have := AffineMap.lineMap_mem_affineSpan_pair (1 / 2 : ℝ) (O + e0) (O - e0)
    rwa [← hO1] at this
  · have := AffineMap.lineMap_mem_affineSpan_pair (1 / 2 : ℝ) (O + e1) (O - e1)
    rwa [← hO2] at this

/-- euclid-elements-iii-1c (Elements III.1, porism). "If in a circle a straight line cuts a straight line into two
equal parts and at right angles, the centre of the circle is on the cutting line." Both lines are chords. -/
def c17 : Prop :=
  ∀ (O A B P Q : Pt) (r : ℝ), dist A O = r → dist B O = r → dist P O = r → dist Q O = r → A ≠ B → P ≠ Q →
    midpoint ℝ A B ∈ line[ℝ, P, Q] → inner ℝ (Q - P) (B - A) = 0 → Wbtw ℝ P O Q

theorem c17_true : c17 := by
  intro O A B P Q r hA hB hP hQ hAB hPQ hm hperp
  have eA := sq_of_dist hA
  have eB := sq_of_dist hB
  have eP := sq_of_dist hP
  have eQ := sq_of_dist hQ
  rw [inn] at hperp
  simp only [PiLp.sub_apply] at hperp
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hm
  have hm0 := congrArg (fun p : Pt => p 0) ht
  have hm1 := congrArg (fun p : Pt => p 1) ht
  simp only [lm, mid] at hm0 hm1
  have hop : (O 0 - P 0) * (B 0 - A 0) + (O 1 - P 1) * (B 1 - A 1) = 0 := by
    linear_combination (1 / 2 : ℝ) * eA - (1 / 2 : ℝ) * eB - (B 0 - A 0) * hm0 - (B 1 - A 1) * hm1
      + t * hperp
  have hK := par2 (ne_coord hAB.symm) hperp hop
  have hdot : (O 0 - P 0) * (Q 0 - P 0) + (O 1 - P 1) * (Q 1 - P 1) =
      ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) / 2 := by
    linear_combination (1 / 2 : ℝ) * eP - (1 / 2 : ℝ) * eQ
  have hn := npos (ne_coord hPQ.symm)
  have k0 : ((O 0 - P 0) - (Q 0 - P 0) / 2) * ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) = 0 := by
    linear_combination (Q 0 - P 0) * hdot - (Q 1 - P 1) * hK
  have k1 : ((O 1 - P 1) - (Q 1 - P 1) / 2) * ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) = 0 := by
    linear_combination (Q 1 - P 1) * hdot + (Q 0 - P 0) * hK
  have z0 := (mul_eq_zero.1 k0).resolve_right hn.ne'
  have z1 := (mul_eq_zero.1 k1).resolve_right hn.ne'
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  apply ext2 <;> rw [lm] <;> linarith

/-- euclid-elements-iii-2 (Elements III.2). "If on the circumference of a circle two points be taken at random,
the straight line joining the points will fall within the circle." -/
def c18 : Prop :=
  ∀ (O A B X : Pt) (r : ℝ), dist A O = r → dist B O = r → A ≠ B → Sbtw ℝ A X B → dist X O < r

theorem c18_true : c18 := by
  intro O A B X r hA hB _ h
  have := h.dist_lt_max_dist O
  rw [hA, hB, max_self] at this
  exact this

/-- euclid-elements-iii-3 (Elements III.3). "If in a circle a straight line through the centre bisects a straight
line not through the centre, it also cuts it at right angles; and if it cut it at right angles, it also bisects
it." -/
def c19 : Prop :=
  ∀ (O A B P : Pt) (r : ℝ), dist A O = r → dist B O = r → A ≠ B → O ∉ line[ℝ, A, B] → P ≠ O →
    (midpoint ℝ A B ∈ line[ℝ, O, P] → inner ℝ (P - O) (B - A) = 0) ∧
    (∀ E : Pt, E ∈ line[ℝ, O, P] → Wbtw ℝ A E B → inner ℝ (P - O) (B - A) = 0 → E = midpoint ℝ A B)

theorem c19_true : c19 := by
  intro O A B P r hA hB hAB hO hPO
  have eA := sq_of_dist hA
  have eB := sq_of_dist hB
  have hMl : midpoint ℝ A B ∈ line[ℝ, A, B] := by
    have : midpoint ℝ A B = AffineMap.lineMap A B (1 / 2 : ℝ) := by
      apply ext2 <;> rw [mid, lm] <;> ring
    rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  constructor
  · intro hm
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hm
    have hm0 := congrArg (fun p : Pt => p 0) ht
    have hm1 := congrArg (fun p : Pt => p 1) ht
    simp only [lm, mid] at hm0 hm1
    have ht0 : t ≠ 0 := by
      intro h0
      apply hO
      have : O = midpoint ℝ A B := by
        rw [← ht, h0]; simp
      rw [this]; exact hMl
    have h1 : t * ((P 0 - O 0) * (B 0 - A 0) + (P 1 - O 1) * (B 1 - A 1)) = 0 := by
      linear_combination (-1 / 2 : ℝ) * eA + (1 / 2 : ℝ) * eB + (B 0 - A 0) * hm0 + (B 1 - A 1) * hm1
    rw [inn]; simp only [PiLp.sub_apply]
    exact (mul_eq_zero.1 h1).resolve_left ht0
  · intro E hE hw hperp
    rw [inn] at hperp; simp only [PiLp.sub_apply] at hperp
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hE
    obtain ⟨s, -, hs⟩ := hw
    have hEO0 := congrArg (fun p : Pt => p 0) ht
    have hEO1 := congrArg (fun p : Pt => p 1) ht
    have hE0 := congrArg (fun p : Pt => p 0) hs
    have hE1 := congrArg (fun p : Pt => p 1) hs
    simp only [lm] at hEO0 hEO1 hE0 hE1
    have key : (s - 1 / 2) * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) = 0 := by
      linear_combination (B 0 - A 0) * hE0 + (B 1 - A 1) * hE1 + (1 / 2 : ℝ) * eA - (1 / 2 : ℝ) * eB
        + t * hperp - (B 0 - A 0) * hEO0 - (B 1 - A 1) * hEO1
    have hn := npos (ne_coord hAB.symm)
    have hs2 : s = 1 / 2 := by linarith [(mul_eq_zero.1 key).resolve_right hn.ne']
    rw [← hs, hs2]
    apply ext2 <;> rw [lm, mid] <;> ring

/-- euclid-elements-iii-4 (Elements III.4). "If in a circle two straight lines which do not pass through the
centre cut one another, they do not bisect one another." -/
def c20 : Prop :=
  ∀ (O A C B D E : Pt) (r : ℝ), dist A O = r → dist C O = r → dist B O = r → dist D O = r → A ≠ C → B ≠ D →
    line[ℝ, A, C] ≠ line[ℝ, B, D] → O ∉ line[ℝ, A, C] → O ∉ line[ℝ, B, D] → Wbtw ℝ A E C → Wbtw ℝ B E D →
    ¬ (E = midpoint ℝ A C ∧ E = midpoint ℝ B D)

theorem c20_true : c20 := by
  intro O A C B D E r hA hC hB hD hAC hBD hne hOAC _ _ _ ⟨h1, h2⟩
  have eA := sq_of_dist hA
  have eC := sq_of_dist hC
  have eB := sq_of_dist hB
  have eD := sq_of_dist hD
  have e10 := congrArg (fun p : Pt => p 0) h1
  have e11 := congrArg (fun p : Pt => p 1) h1
  have e20 := congrArg (fun p : Pt => p 0) h2
  have e21 := congrArg (fun p : Pt => p 1) h2
  simp only [mid] at e10 e11 e20 e21
  have hp1 : (C 0 - A 0) * (E 0 - O 0) + (C 1 - A 1) * (E 1 - O 1) = 0 := by
    linear_combination (C 0 - A 0) * e10 + (C 1 - A 1) * e11 - (1 / 2 : ℝ) * eA + (1 / 2 : ℝ) * eC
  have hp2 : (D 0 - B 0) * (E 0 - O 0) + (D 1 - B 1) * (E 1 - O 1) = 0 := by
    linear_combination (D 0 - B 0) * e20 + (D 1 - B 1) * e21 - (1 / 2 : ℝ) * eB + (1 / 2 : ℝ) * eD
  have hEO : E ≠ O := by
    intro h; apply hOAC; rw [← h, h1]
    have : midpoint ℝ A C = AffineMap.lineMap A C (1 / 2 : ℝ) := by
      apply ext2 <;> rw [mid, lm] <;> ring
    rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hK := par2 (ne_coord hEO) hp1 hp2
  have hn := npos (ne_coord hAC.symm)
  obtain ⟨k, hkn⟩ : ∃ k : ℝ, k * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) =
      (D 0 - B 0) * (C 0 - A 0) + (D 1 - B 1) * (C 1 - A 1) := ⟨_, div_mul_cancel₀ _ hn.ne'⟩
  have hk0 : D 0 - B 0 = k * (C 0 - A 0) := by
    have : (D 0 - B 0 - k * (C 0 - A 0)) * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) = 0 := by
      linear_combination (-(C 1 - A 1)) * hK - (C 0 - A 0) * hkn
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hn.ne')
  have hk1 : D 1 - B 1 = k * (C 1 - A 1) := by
    have : (D 1 - B 1 - k * (C 1 - A 1)) * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) = 0 := by
      linear_combination (C 0 - A 0) * hK - (C 1 - A 1) * hkn
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hn.ne')
  have hk : k ≠ 0 := by
    intro h; rw [h] at hk0 hk1
    exact hBD (ext2 (by linarith) (by linarith))
  have mB : B ∈ line[ℝ, A, C] := by
    have : B = AffineMap.lineMap A C ((1 - k) / 2) := by
      apply ext2 <;> rw [lm]
      · linear_combination e10 - e20 - (1 / 2 : ℝ) * hk0
      · linear_combination e11 - e21 - (1 / 2 : ℝ) * hk1
    rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have mD : D ∈ line[ℝ, A, C] := by
    have : D = AffineMap.lineMap A C ((1 + k) / 2) := by
      apply ext2 <;> rw [lm]
      · linear_combination e10 - e20 + (1 / 2 : ℝ) * hk0
      · linear_combination e11 - e21 + (1 / 2 : ℝ) * hk1
    rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hs1 : (k - 1) / (2 * k) * k = (k - 1) / 2 := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hk]
  have hs2 : (k + 1) / (2 * k) * k = (k + 1) / 2 := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hk]
  have mA : A ∈ line[ℝ, B, D] := by
    have : A = AffineMap.lineMap B D ((k - 1) / (2 * k)) := by
      apply ext2 <;> rw [lm]
      · rw [hk0, ← mul_assoc, hs1]; linear_combination -e10 + e20 + (1 / 2 : ℝ) * hk0
      · rw [hk1, ← mul_assoc, hs1]; linear_combination -e11 + e21 + (1 / 2 : ℝ) * hk1
    rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have mC : C ∈ line[ℝ, B, D] := by
    have : C = AffineMap.lineMap B D ((k + 1) / (2 * k)) := by
      apply ext2 <;> rw [lm]
      · rw [hk0, ← mul_assoc, hs2]; linear_combination -e10 + e20 + (1 / 2 : ℝ) * hk0
      · rw [hk1, ← mul_assoc, hs2]; linear_combination -e11 + e21 + (1 / 2 : ℝ) * hk1
    rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  exact hne (le_antisymm (affineSpan_pair_le_of_mem_of_mem mA mC) (affineSpan_pair_le_of_mem_of_mem mB mD))

/-- euclid-elements-iii-5 (Elements III.5). "If two circles cut one another, they will not have the same centre."
Two circles cut one another when they meet and the first has points both inside and outside the second. -/
def c21 : Prop :=
  ∀ (O₁ O₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → (∃ P : Pt, dist P O₁ = r₁ ∧ dist P O₂ = r₂) →
    (∃ X : Pt, dist X O₁ = r₁ ∧ dist X O₂ < r₂) → (∃ Y : Pt, dist Y O₁ = r₁ ∧ r₂ < dist Y O₂) → O₁ ≠ O₂

theorem c21_true : c21 := by
  rintro O₁ O₂ r₁ r₂ _ _ ⟨P, hP1, hP2⟩ ⟨X, hX1, hX2⟩ - rfl
  rw [hP1] at hP2
  rw [hX1, hP2] at hX2
  exact lt_irrefl _ hX2

/-- euclid-elements-iii-6 (Elements III.6). "If two circles touch one another, they will not have the same
centre." Two (distinct) circles touch when they meet and do not cut one another. -/
def c22 : Prop :=
  ∀ (O₁ O₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → (O₁, r₁) ≠ (O₂, r₂) →
    (∃ P : Pt, dist P O₁ = r₁ ∧ dist P O₂ = r₂) →
    ¬ ((∃ X : Pt, dist X O₁ = r₁ ∧ dist X O₂ < r₂) ∧ (∃ Y : Pt, dist Y O₁ = r₁ ∧ r₂ < dist Y O₂)) →
    O₁ ≠ O₂

theorem c22_true : c22 := by
  rintro O₁ O₂ r₁ r₂ _ _ hne ⟨P, hP1, hP2⟩ _ rfl
  rw [hP1] at hP2
  exact hne (by rw [hP2])

/-- Distance from `F = O + μ (D - O)` to any point `P`. -/
private lemma fdist {O D F P : Pt} {μ : ℝ} (f0 : O 0 + μ * (D 0 - O 0) = F 0)
    (f1 : O 1 + μ * (D 1 - O 1) = F 1) :
    dist F P ^ 2 = μ ^ 2 * ((D 0 - O 0) ^ 2 + (D 1 - O 1) ^ 2) + ((P 0 - O 0) ^ 2 + (P 1 - O 1) ^ 2)
      - 2 * μ * ((P 0 - O 0) * (D 0 - O 0) + (P 1 - O 1) * (D 1 - O 1)) := by
  rw [dsq]
  linear_combination (-(F 0 - P 0 + μ * (D 0 - O 0) - (P 0 - O 0))) * f0
    + (-(F 1 - P 1 + μ * (D 1 - O 1) - (P 1 - O 1))) * f1

/-- The common part of III.7 and III.8: a point `F = O + μ (D - O)` (`μ > 0`) on the line of the diameter `AD`. -/
private lemma pieces {O A D F : Pt} {r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ)
    (eD : (D 0 - O 0) ^ 2 + (D 1 - O 1) ^ 2 = r ^ 2)
    (m0 : O 0 = (A 0 + D 0) / 2) (m1 : O 1 = (A 1 + D 1) / 2)
    (f0 : O 0 + μ * (D 0 - O 0) = F 0) (f1 : O 1 + μ * (D 1 - O 1) = F 1) :
    (∀ P : Pt, dist P O = r → P ≠ A → dist F P < dist F A) ∧
    (∀ P : Pt, dist P O = r → P ≠ D → dist F D < dist F P) ∧
    (∀ P : Pt, dist P O = r → P ≠ A → P ≠ D → ∃ Q : Pt, dist Q O = r ∧ Q ≠ P ∧ dist F Q = dist F P ∧
      line[ℝ, A, D].SOppSide P Q ∧ ∀ X : Pt, dist X O = r → dist F X = dist F P → X = P ∨ X = Q) ∧
    Sbtw ℝ F O A ∧ dist O F = μ * r := by
  have hA0 : A 0 = 2 * O 0 - D 0 := by linarith
  have hA1 : A 1 = 2 * O 1 - D 1 := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have hOF : dist O F = μ * r := by
    apply dist_of_sq (by positivity)
    rw [← f0, ← f1]; linear_combination μ ^ 2 * eD
  have hOFne : O ≠ F := by
    intro h; rw [h, dist_self] at hOF; nlinarith
  have hOA : O ≠ A := by
    intro h
    have : (D 0 - O 0) ^ 2 + (D 1 - O 1) ^ 2 = 0 := by
      rw [h] at hA0 hA1 ⊢; nlinarith [hA0, hA1]
    linarith
  have hAD : A ≠ D := by
    intro h; apply hOA
    apply ext2
    · rw [m0, h]; ring
    · rw [m1, h]; ring
  refine ⟨?_, ?_, ?_, ?_, hOF⟩
  · intro P hP hPA
    have eP := sq_of_dist hP
    have hpos := npos (ne_coord hPA)
    rw [hA0, hA1] at hpos
    have hpd : -(r ^ 2) < (P 0 - O 0) * (D 0 - O 0) + (P 1 - O 1) * (D 1 - O 1) := by
      nlinarith [hpos, eP, eD]
    apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
    rw [fdist f0 f1, fdist f0 f1, hA0, hA1]
    nlinarith [mul_pos hμ (show 0 < (P 0 - O 0) * (D 0 - O 0) + (P 1 - O 1) * (D 1 - O 1) + r ^ 2 by
      linarith)]
  · intro P hP hPD
    have eP := sq_of_dist hP
    have hpos := npos (ne_coord hPD)
    have hpd : (P 0 - O 0) * (D 0 - O 0) + (P 1 - O 1) * (D 1 - O 1) < r ^ 2 := by
      nlinarith [hpos, eP, eD]
    apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
    rw [fdist f0 f1, fdist f0 f1]
    nlinarith [mul_pos hμ (show 0 < r ^ 2 - ((P 0 - O 0) * (D 0 - O 0) + (P 1 - O 1) * (D 1 - O 1)) by
      linarith)]
  · intro P hP hPA hPD
    have eP := sq_of_dist hP
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l * r ^ 2 = (P 0 - O 0) * (D 0 - O 0) + (P 1 - O 1) * (D 1 - O 1) :=
      ⟨_, div_mul_cancel₀ _ hr2.ne'⟩
    obtain ⟨Q, q0, q1⟩ : ∃ Q : Pt, Q 0 = O 0 + 2 * l * (D 0 - O 0) - (P 0 - O 0) ∧
        Q 1 = O 1 + 2 * l * (D 1 - O 1) - (P 1 - O 1) :=
      by
        refine ⟨O + (2 * l) • (D - O) - (P - O), ?_, ?_⟩ <;>
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    have eQ : (Q 0 - O 0) ^ 2 + (Q 1 - O 1) ^ 2 = r ^ 2 := by
      rw [q0, q1]; linear_combination 4 * l ^ 2 * eD + eP + 4 * l * hl
    have hQO : dist Q O = r := dist_of_sq hr.le eQ
    have hQP : Q ≠ P := by
      intro hQP
      rw [hQP] at q0 q1
      have e0 : P 0 - O 0 = l * (D 0 - O 0) := by linarith
      have e1 : P 1 - O 1 = l * (D 1 - O 1) := by linarith
      have h3 : (l ^ 2 - 1) * r ^ 2 = 0 := by
        linear_combination (-l ^ 2) * eD - (P 0 - O 0 + l * (D 0 - O 0)) * e0
          - (P 1 - O 1 + l * (D 1 - O 1)) * e1 + eP
      have h4 : (l - 1) * (l + 1) = 0 := by
        have := (mul_eq_zero.1 h3).resolve_right hr2.ne'
        linear_combination this
      rcases mul_eq_zero.1 h4 with h | h
      · have hl1 : l = 1 := by linarith
        rw [hl1] at e0 e1
        exact hPD (ext2 (by linarith) (by linarith))
      · have hl1 : l = -1 := by linarith
        rw [hl1] at e0 e1
        exact hPA (ext2 (by linarith) (by linarith))
    have hFQ : dist F Q = dist F P := by
      have : dist F Q ^ 2 = dist F P ^ 2 := by
        rw [fdist f0 f1, fdist f0 f1, q0, q1]
        linear_combination (4 * l ^ 2 - 4 * μ * l) * eD + (4 * l - 4 * μ) * hl
      exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
    have hPAQ : dist P A = dist Q A := by
      have : dist P A ^ 2 = dist Q A ^ 2 := by
        rw [dsq, dsq, hA0, hA1, q0, q1]
        linear_combination (-4 * (1 + l)) * hl - 4 * l * (1 + l) * eD
      exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
    have hPDQ : dist P D = dist Q D := by
      have : dist P D ^ 2 = dist Q D ^ 2 := by
        rw [dsq, dsq, q0, q1]
        linear_combination (-4 * (l - 1)) * hl - 4 * l * (l - 1) * eD
      exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
    refine ⟨Q, hQO, hQP, hFQ, opp hAD hQP.symm hPAQ hPDQ, ?_⟩
    intro X hX hFX
    exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
      (r₂ := dist F P) hOFne hQP.symm hP hQO hX (dist_comm _ _) (by rw [dist_comm, hFQ])
      (by rw [dist_comm, hFX])
  · have h1μ : (0 : ℝ) < 1 + μ := by linarith
    have hs : μ / (1 + μ) * (1 + μ) = μ := div_mul_cancel₀ _ h1μ.ne'
    refine ⟨⟨μ / (1 + μ), ⟨div_nonneg hμ.le h1μ.le, (div_le_one h1μ).2 (by linarith)⟩, ?_⟩, hOFne, hOA⟩
    apply ext2 <;> rw [lm]
    · linear_combination (μ / (1 + μ) - 1) * f0 - 2 * (μ / (1 + μ)) * m0 - (D 0 - O 0) * hs
    · linear_combination (μ / (1 + μ) - 1) * f1 - 2 * (μ / (1 + μ)) * m1 - (D 1 - O 1) * hs

/-- On a line from `F` through the inside of the circle, the far point `P` satisfies `FO · cos PFO < FP`. -/
private lemma concave_gt {F O P : Pt} {r : ℝ} (hP : dist P O = r)
    (hX : ∃ X, Sbtw ℝ F X P ∧ dist X O < r) : dist O F * Real.cos (∠ P F O) < dist P F := by
  obtain ⟨X, hXs, hXO⟩ := hX
  have hy : dist X F < dist P F := by
    have := hXs.dist_lt_max_dist F
    rwa [dist_self, max_eq_right dist_nonneg] at this
  have hang : ∠ X F O = ∠ P F O := by
    rw [angle_comm, angle_comm P]
    exact angle_eq_angle_of_angle_eq_pi O hXs.angle₁₂₃_eq_pi
  have lX := law_cos X F O
  have lP := law_cos P F O
  rw [hang] at lX
  rw [hP] at lP
  have h2 : dist X O * dist X O < r * r := mul_self_lt_mul_self dist_nonneg hXO
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg (sub_nonneg.2 hy.le) (show 0 ≤ 2 * (dist O F * Real.cos (∠ P F O)) - dist P F - dist X F
    by linarith)]

/-- A point `P` of the circle seen from the outside point `F` with no inside point on `FP` satisfies
`FP ≤ FO · cos PFO`. -/
private lemma convex_le {F O P : Pt} {r : ℝ} (hr : 0 < r) (hFO : r < dist O F) (hP : dist P O = r)
    (hn : ¬ ∃ X, Sbtw ℝ F X P ∧ dist X O < r) : dist P F ≤ dist O F * Real.cos (∠ P F O) := by
  by_contra h
  push_neg at h
  have lP := law_cos P F O
  rw [hP] at lP
  have hPF : F ≠ P := by intro e; rw [← e, dist_comm] at hP; linarith
  have hx : 0 < dist P F := dist_pos.2 hPF.symm
  set x := dist P F
  set f := dist O F
  set c := Real.cos (∠ P F O)
  have hfc : 0 < f * c := by nlinarith
  have hσ0 : 0 < f * c / x := div_pos hfc hx
  have hσ1 : f * c / x < 1 := (div_lt_one hx).2 h
  apply hn
  refine ⟨AffineMap.lineMap F P (f * c / x), sbtw_lineMap_iff.2 ⟨hPF, hσ0, hσ1⟩, ?_⟩
  have hXF : dist (AffineMap.lineMap F P (f * c / x)) F = f * c := by
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos hσ0, dist_comm, div_mul_cancel₀ _ hx.ne']
  have hang : ∠ (AffineMap.lineMap F P (f * c / x)) F O = ∠ P F O := by
    rw [angle_comm, angle_comm P]
    exact angle_eq_angle_of_angle_eq_pi O (sbtw_lineMap_iff.2 ⟨hPF, hσ0, hσ1⟩).angle₁₂₃_eq_pi
  have lX := law_cos (AffineMap.lineMap F P (f * c / x)) F O
  rw [hang, hXF] at lX
  rw [mul_self_lt_mul_self_iff dist_nonneg hr.le, lX]
  nlinarith [sq_pos_of_pos (sub_pos.2 h)]

/-- euclid-elements-iii-7 (Elements III.7). "If on the diameter of a circle a point be taken which is not the
centre of the circle, and from the point straight lines fall upon the circle, that will be greatest on which the
centre is, the remainder of the same diameter will be least, and of the rest the nearer to the straight line
through the centre is always greater than the more remote, and only two equal straight lines will fall from the
point on the circle, one on each side of the least." Diameter `AD`, point `F` between the centre and `D`;
"nearer" is a smaller angle with `FA` at `F`. -/
def c23 : Prop :=
  ∀ (O A D F : Pt) (r : ℝ), 0 < r → dist A O = r → O = midpoint ℝ A D → Sbtw ℝ O F D →
    (∀ P : Pt, dist P O = r → P ≠ A → dist F P < dist F A) ∧
    (∀ P : Pt, dist P O = r → P ≠ D → dist F D < dist F P) ∧
    (∀ P Q : Pt, dist P O = r → dist Q O = r → ∠ A F P < ∠ A F Q → dist F Q < dist F P) ∧
    (∀ P : Pt, dist P O = r → P ≠ A → P ≠ D → ∃ Q : Pt, dist Q O = r ∧ Q ≠ P ∧ dist F Q = dist F P ∧
      line[ℝ, A, D].SOppSide P Q ∧ ∀ X : Pt, dist X O = r → dist F X = dist F P → X = P ∨ X = Q)

theorem c23_true : c23 := by
  intro O A D F r hr hA hmid hF
  have eA := sq_of_dist hA
  have m0 := congrArg (fun p : Pt => p 0) hmid
  have m1 := congrArg (fun p : Pt => p 1) hmid
  simp only [mid] at m0 m1
  have eD : (D 0 - O 0) ^ 2 + (D 1 - O 1) ^ 2 = r ^ 2 := by
    linear_combination eA - 2 * (D 0 - A 0) * m0 - 2 * (D 1 - A 1) * m1
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hFt⟩, hFO, hFD⟩ := hF
  have f0 := congrArg (fun p : Pt => p 0) hFt
  have f1 := congrArg (fun p : Pt => p 1) hFt
  simp only [lm] at f0 f1
  have htp : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hFO; rw [← hFt, ← h, AffineMap.lineMap_apply_zero]
  have htl : t < 1 := by
    rcases ht1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hFD; rw [← hFt, h, AffineMap.lineMap_apply_one]
  obtain ⟨p1, p2, p3, hS, hOF⟩ := pieces hr htp eD m0 m1 f0 f1
  refine ⟨p1, p2, ?_, p3⟩
  intro P Q hP hQ hlt
  have angP : ∠ A F P = ∠ P F O := by
    rw [angle_comm]; exact (angle_eq_angle_of_angle_eq_pi P hS.angle₁₂₃_eq_pi).symm
  have angQ : ∠ A F Q = ∠ Q F O := by
    rw [angle_comm]; exact (angle_eq_angle_of_angle_eq_pi Q hS.angle₁₂₃_eq_pi).symm
  rw [angP, angQ] at hlt
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _) hlt
  have lP := law_cos P F O
  have lQ := law_cos Q F O
  rw [hP, hOF] at lP
  rw [hQ, hOF] at lQ
  have hPF : P ≠ F := by
    intro e; rw [e, dist_comm, hOF] at hP; nlinarith
  have hQF : Q ≠ F := by
    intro e; rw [e, dist_comm, hOF] at hQ; nlinarith
  have hx : 0 < dist P F := dist_pos.2 hPF
  have hy : 0 < dist Q F := dist_pos.2 hQF
  rw [dist_comm F Q, dist_comm F P]
  set x := dist P F
  set y := dist Q F
  set c := Real.cos (∠ P F O)
  set d := Real.cos (∠ Q F O)
  have hf : 0 < t * r := mul_pos htp hr
  have hfr : t * r < r := by nlinarith
  have hy2 : 2 * (t * r) * d < y := by
    by_contra h; push_neg at h
    nlinarith [mul_nonneg hy.le (sub_nonneg.2 h)]
  by_contra hge
  push_neg at hge
  nlinarith [mul_nonneg (sub_nonneg.2 hge) (show 0 ≤ y + x - 2 * (t * r) * d by linarith),
    mul_pos (mul_pos hf hx) (sub_pos.2 hc)]

/-- euclid-elements-iii-8 (Elements III.8). "If a point be taken outside a circle and from the point straight
lines be drawn through to the circle, one of which is through the centre and the others as may happen, then, of
the straight lines which fall on the concave circumference, that through the centre is greatest, while of the
rest the nearer to that through the centre is always greater than the more remote, but, of the straight lines
falling on the convex circumference, that between the point and the diameter is least, while of the rest the
nearer to the least is always less than the more remote, and only two equal straight lines will fall on the
circle from the point, one on each side of the least." `F` outside; the line `FO` meets the circle at `D` (near)
and `A` (far). A point `P` of the circle is on the concave circumference when the segment `FP` passes inside the
circle, otherwise on the convex circumference. -/
def c24 : Prop :=
  ∀ (O A D F : Pt) (r : ℝ), 0 < r → dist D O = r → O = midpoint ℝ A D → Sbtw ℝ F D O →
    (∀ P : Pt, dist P O = r → (∃ X, Sbtw ℝ F X P ∧ dist X O < r) → P ≠ A → dist F P < dist F A) ∧
    (∀ P Q : Pt, dist P O = r → dist Q O = r → (∃ X, Sbtw ℝ F X P ∧ dist X O < r) →
      (∃ X, Sbtw ℝ F X Q ∧ dist X O < r) → ∠ A F P < ∠ A F Q → dist F Q < dist F P) ∧
    (∀ P : Pt, dist P O = r → ¬ (∃ X, Sbtw ℝ F X P ∧ dist X O < r) → P ≠ D → dist F D < dist F P) ∧
    (∀ P Q : Pt, dist P O = r → dist Q O = r → ¬ (∃ X, Sbtw ℝ F X P ∧ dist X O < r) →
      ¬ (∃ X, Sbtw ℝ F X Q ∧ dist X O < r) → ∠ D F P < ∠ D F Q → dist F P < dist F Q) ∧
    (∀ P : Pt, dist P O = r → P ≠ A → P ≠ D → ∃ Q : Pt, dist Q O = r ∧ Q ≠ P ∧ dist F Q = dist F P ∧
      line[ℝ, A, D].SOppSide P Q ∧ ∀ X : Pt, dist X O = r → dist F X = dist F P → X = P ∨ X = Q)

theorem c24_true : c24 := by
  intro O A D F r hr hD hmid hF
  have eD := sq_of_dist hD
  have m0 := congrArg (fun p : Pt => p 0) hmid
  have m1 := congrArg (fun p : Pt => p 1) hmid
  simp only [mid] at m0 m1
  obtain ⟨⟨s, ⟨hs0, hs1⟩, hDs⟩, hDF, hDO⟩ := hF
  have d0 := congrArg (fun p : Pt => p 0) hDs
  have d1 := congrArg (fun p : Pt => p 1) hDs
  simp only [lm] at d0 d1
  have hsp : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hDF; rw [← hDs, ← h, AffineMap.lineMap_apply_zero]
  have hsl : s < 1 := by
    rcases hs1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hDO; rw [← hDs, h, AffineMap.lineMap_apply_one]
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ * (1 - s) = 1 := ⟨_, div_mul_cancel₀ _ (by linarith : (1 : ℝ) - s ≠ 0)⟩
  have hμ1 : 1 < μ := by nlinarith
  have f0 : O 0 + μ * (D 0 - O 0) = F 0 := by linear_combination (-μ) * d0 - (O 0 - F 0) * hμ
  have f1 : O 1 + μ * (D 1 - O 1) = F 1 := by linear_combination (-μ) * d1 - (O 1 - F 1) * hμ
  obtain ⟨p1, p2, p3, hS, hOF⟩ := pieces hr (by linarith) eD m0 m1 f0 f1
  have hfr : r < dist O F := by rw [hOF]; nlinarith
  have hf : 0 < dist O F := by linarith
  have angA : ∀ P : Pt, ∠ A F P = ∠ P F O := fun P => by
    rw [angle_comm]; exact (angle_eq_angle_of_angle_eq_pi P hS.angle₁₂₃_eq_pi).symm
  have angD : ∀ P : Pt, ∠ D F P = ∠ P F O := fun P => by
    rw [angle_comm]; exact angle_eq_angle_of_angle_eq_pi P
      (Sbtw.angle₁₂₃_eq_pi ⟨⟨s, ⟨hs0, hs1⟩, hDs⟩, hDF, hDO⟩)
  have hPF : ∀ P : Pt, dist P O = r → 0 < dist P F := fun P hP => by
    apply dist_pos.2; intro e; rw [e, dist_comm] at hP; linarith
  refine ⟨fun P hP _ hPA => p1 P hP hPA, ?_, fun P hP _ hPD => p2 P hP hPD, ?_, p3⟩
  · intro P Q hP hQ hcP hcQ hlt
    rw [angA, angA] at hlt
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _) hlt
    have gP := concave_gt hP hcP
    have gQ := concave_gt hQ hcQ
    have lP := law_cos P F O
    have lQ := law_cos Q F O
    rw [hP] at lP
    rw [hQ] at lQ
    have hx := hPF P hP
    have hy := hPF Q hQ
    rw [dist_comm F Q, dist_comm F P]
    set x := dist P F
    set y := dist Q F
    set f := dist O F
    set c := Real.cos (∠ P F O)
    set d := Real.cos (∠ Q F O)
    have hfd : f * d < f * c := mul_lt_mul_of_pos_left hc hf
    by_contra hge
    push_neg at hge
    nlinarith [mul_nonneg (sub_nonneg.2 hge) (show 0 ≤ y + x - 2 * f * d by linarith),
      mul_pos (mul_pos hf hx) (sub_pos.2 hc)]
  · intro P Q hP hQ hcP hcQ hlt
    rw [angD, angD] at hlt
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _) hlt
    have gP := convex_le hr hfr hP hcP
    have gQ := convex_le hr hfr hQ hcQ
    have lP := law_cos P F O
    have lQ := law_cos Q F O
    rw [hP] at lP
    rw [hQ] at lQ
    have hx := hPF P hP
    have hy := hPF Q hQ
    rw [dist_comm F Q, dist_comm F P]
    set x := dist P F
    set y := dist Q F
    set f := dist O F
    set c := Real.cos (∠ P F O)
    set d := Real.cos (∠ Q F O)
    have hfd : f * d < f * c := mul_lt_mul_of_pos_left hc hf
    by_contra hge
    push_neg at hge
    nlinarith [mul_nonneg (sub_nonneg.2 hge) (show 0 ≤ 2 * f * c - x - y by linarith),
      mul_pos (mul_pos hf hy) (sub_pos.2 hc)]

/-- euclid-elements-iii-9 (Elements III.9). "If a point be taken within a circle, and more than two equal
straight lines fall from the point on the circle, the point taken is the centre of the circle." -/
def c25 : Prop :=
  ∀ (O F P₁ P₂ P₃ : Pt) (r : ℝ), dist F O < r → dist P₁ O = r → dist P₂ O = r → dist P₃ O = r →
    P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ → dist F P₁ = dist F P₂ → dist F P₁ = dist F P₃ → F = O

theorem c25_true : c25 := by
  intro O F P₁ P₂ P₃ r _ h1 h2 h3 h12 h13 h23 e2 e3
  by_contra hFO
  have := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
    (r₂ := dist F P₁) (Ne.symm hFO) h12 h1 h2 h3 (by rw [dist_comm]) (by rw [dist_comm P₂ F, ← e2])
    (by rw [dist_comm P₃ F, ← e3])
  rcases this with h | h
  · exact h13 h.symm
  · exact h23 h.symm

end OldestOpen.Listed.r2u04
