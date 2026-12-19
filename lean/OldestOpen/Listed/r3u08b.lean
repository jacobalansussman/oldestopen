import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
Conventions (half b of unit r3u08: Archimedes' lost mechanical works, Measurement of the Circle,
Equilibrium of Planes I).

* Statics is read in its standard mathematical model.
  - A lever: weights `w₁, w₂ > 0` hung at distances `d₁, d₂ > 0` on the two sides of the fulcrum
    *balance* when `w₁ d₁ = w₂ d₂`, and the lever *inclines toward* the first weight when
    `w₂ d₂ < w₁ d₁` (moments).
  - A magnitude is represented by its weight (`> 0`) and its centre of gravity; the centre of gravity
    of a magnitude composed of several is the weighted mean `(∑ wᵢ)⁻¹ • ∑ wᵢ • pᵢ` of their centres.
  - Centres "on a straight line at equal intervals" are `a + i • v` (`i = 0, 1, ...`, `v ≠ 0`).
  - In space (`Fin 3 → ℝ`, third coordinate vertical, `e = (0,0,1)`) a body of point weights hung from
    a point `P` is at rest when the total moment about `P` of the weights `-wᵢ • e` vanishes.
    A rotated position of the body is given by a rotation matrix `R` (special orthogonal).
  - A beam on columns: the loads on the columns are reactions `≥ 0` satisfying the equilibrium of
    forces and of moments; a uniform beam of weight `W` and length `L` has moment `W · L/2` about
    its end.
* Circles: the circumference of a circle of radius `r` is `2πr`, and the arc a radius `r` sweeps
  through the angle `θ` has length `r θ` (radian measure). Areas are `area` of the actual region
  (`Metric.ball` for a circle, the convex hull for a triangle or square).
-/

namespace OldestOpen.Listed.r3u08

open OldestOpen.Euclid EuclideanGeometry Real

namespace Hb

/-- Centre of gravity of weights `w i` with centres `p i`. -/
noncomputable def cg {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (w : Fin n → ℝ) (p : Fin n → E) :
    E := (∑ i, w i)⁻¹ • ∑ i, w i • p i

/-- Balance on a lever. -/
def bal (w₁ d₁ w₂ d₂ : ℝ) : Prop := w₁ * d₁ = w₂ * d₂

/-- The lever inclines toward the first weight. -/
def incl (w₁ d₁ w₂ d₂ : ℝ) : Prop := w₂ * d₂ < w₁ * d₁

/-- Vertical unit vector. -/
def ev : Fin 3 → ℝ := ![0, 0, 1]

/-- The body (weights `w`, points `z` relative to the suspension point) is at rest. -/
def rest {n : ℕ} (w : Fin n → ℝ) (z : Fin n → Fin 3 → ℝ) : Prop :=
  ∑ i, crossProduct (z i) (-(w i) • ev) = 0

/-- Circumference of a circle of radius `r`. -/
noncomputable def circum (r : ℝ) : ℝ := 2 * π * r

/-- Arc swept by a radius `r` through the angle `θ`. -/
def arcLen (r θ : ℝ) : ℝ := r * θ

lemma rest_coord {n : ℕ} (w : Fin n → ℝ) (z : Fin n → Fin 3 → ℝ) (h : rest w z) :
    (∑ i, w i • z i) 0 = 0 ∧ (∑ i, w i • z i) 1 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [cross_apply, ev, Finset.sum_apply] at h0 h1 ⊢
  constructor
  · rw [← h1]; exact Finset.sum_congr rfl fun i _ => by ring
  · rw [← h0]; exact Finset.sum_congr rfl fun i _ => by ring

lemma vert_of {u : Fin 3 → ℝ} (h0 : u 0 = 0) (h1 : u 1 = 0) : u = u 2 • ev := by
  ext j; fin_cases j <;> simp [ev, h0, h1]

lemma cg_sub {n : ℕ} (w : Fin n → ℝ) (hw : (∑ i, w i) ≠ 0) (x : Fin n → Fin 3 → ℝ) (P : Fin 3 → ℝ) :
    cg w x = P + (∑ i, w i)⁻¹ • ∑ i, w i • (x i - P) := by
  simp only [cg, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, smul_sub, smul_smul,
    inv_mul_cancel₀ hw, one_smul]
  abel

lemma symSum {N : ℕ} (w : Fin N → ℝ) (hw : ∀ i, w i = w (Fin.rev i)) :
    ∑ i, w i * ((i : ℕ) : ℝ) = ((N : ℝ) - 1) / 2 * ∑ i, w i := by
  have h1 : ∑ i, w i * ((i : ℕ) : ℝ) = ∑ i, w i * ((N : ℝ) - 1 - ((i : ℕ) : ℝ)) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i => w i * ((i : ℕ) : ℝ))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply]
    rw [← hw i, Fin.val_rev]
    have := i.isLt
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have h2 : ∑ i, w i * ((N : ℝ) - 1 - ((i : ℕ) : ℝ)) =
      ((N : ℝ) - 1) * ∑ i, w i - ∑ i, w i * ((i : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

lemma cg_sym {N : ℕ} (w : Fin N → ℝ) (hpos : ∀ i, 0 < w i) (hN : 0 < N)
    (hw : ∀ i, w i = w (Fin.rev i)) (a v : Pt) :
    cg w (fun i => a + ((i : ℕ) : ℝ) • v) = a + (((N : ℝ) - 1) / 2) • v := by
  have hS : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hpos i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have e1 : ∑ i, w i • (a + ((i : ℕ) : ℝ) • v) = (∑ i, w i) • a + (∑ i, w i * ((i : ℕ) : ℝ)) • v := by
    rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_add, smul_smul]
  rw [cg, e1, symSum w hw, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
  congr 1
  rw [mul_comm (((N : ℝ) - 1) / 2), ← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul]

end Hb

open Hb

/-- `archimedes-lost-mechanical-works-plan-eq-i4-cited` (Plane Equilibria I.4, citing an earlier
proof): "for that it [the centre of gravity of the magnitude composed of the two equal magnitudes
A, B] is on AB has been proved before." For two equal magnitudes with distinct centres `a`, `b`, the
centre of gravity of the whole lies on the segment `ab`. -/
def c27 : Prop :=
  ∀ (w : ℝ) (a b : Pt), 0 < w → a ≠ b → cg ![w, w] ![a, b] ∈ segment ℝ a b

theorem c27_true : c27 := by
  intro w a b hw _
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [cg, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_add, smul_smul]
  have : (w + w)⁻¹ * w = 1 / 2 := by field_simp; ring
  rw [this]

/-- `archimedes-lost-mechanical-works-suspension-vertical` (Quadrature of the Parabola 6): "each of the
suspended bodies, from whatever point it is set up, stays so that the point of suspension and the
centre of gravity of the suspended body are on the vertical; for this too has been proved."
Any body of point weights hung from any point `P` and at rest has its centre of gravity on the
vertical through `P`. -/
def c28 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ) (x : Fin n → Fin 3 → ℝ) (P : Fin 3 → ℝ), 0 < n → (∀ i, 0 < w i) →
    rest w (fun i => x i - P) → ∃ t : ℝ, cg w x = P + t • ev

theorem c28_true : c28 := by
  intro n w x P hn hw hr
  have hS : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨h0, h1⟩ := rest_coord w _ hr
  have hv := vert_of h0 h1
  refine ⟨(∑ i, w i)⁻¹ * (∑ i, w i • (x i - P)) 2, ?_⟩
  rw [cg_sub w hS.ne' x P]
  conv_lhs => rw [hv]
  rw [smul_smul]

/-- `archimedes-lost-mechanical-works-heron-suspension-lines` (Heron, Mechanics I.24): "So all the
lines that serve for hanging meet in one point, namely the one called the centre of inclination and
of gravity." For a body of point weights, whatever point `P` of it it is hung from and in whatever
rotated position `R` it rests, the line of suspension (the vertical through `P`, carried back into
the body) passes through the centre of gravity. -/
def c29 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ) (x : Fin n → Fin 3 → ℝ) (P : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ), 0 < n → (∀ i, 0 < w i) →
    R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    rest w (fun i => R.mulVec (x i - P)) → ∃ t : ℝ, cg w x = P + t • (R.transpose.mulVec ev)

theorem c29_true : c29 := by
  intro n w x P R hn hw hR hr
  have hS : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨h0, h1⟩ := rest_coord w _ hr
  have hRR : R.transpose * R = 1 := by
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1
      ((Matrix.mem_specialOrthogonalGroup_iff).1 hR).1
  set u := ∑ i, w i • (x i - P) with hu
  have hRu : ∑ i, w i • R.mulVec (x i - P) = R.mulVec u := by
    rw [hu, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => (Matrix.mulVec_smul _ _ _).symm
  rw [hRu] at h0 h1
  have hv := vert_of h0 h1
  have hu' : u = (R.mulVec u) 2 • R.transpose.mulVec ev := by
    rw [← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
  refine ⟨(∑ i, w i)⁻¹ * (R.mulVec u) 2, ?_⟩
  rw [cg_sub w hS.ne' x P]
  conv_lhs => rw [← hu, hu']
  rw [smul_smul]

/-- `archimedes-lost-mechanical-works-heron-arc-double` (Heron, Mechanics I): "let us make the diameter
γε double the diameter δ; then the arc εζγ will be double the arc ξηδ, for Archimedes has already
proved this." Of two circles about one centre turned through the same angle, the arc of the one
whose diameter is double is double the arc of the other. -/
def c30 : Prop :=
  ∀ d θ : ℝ, 0 < d → 0 < θ → θ ≤ 2 * π → arcLen ((2 * d) / 2) θ = 2 * arcLen (d / 2) θ

theorem c30_true : c30 := by
  intro d θ _ _ _; unfold arcLen; ring

/-- `archimedes-lost-mechanical-works-supports-two` (Heron, Mechanics I.26): "Let a uniformly thick and
uniformly dense load αβ lie on two columns αγ and βδ; then each of the two columns bears half the
load αβ." For a uniform beam of length `L`, weight `W` on columns at its ends, any loads
`R₁, R₂ ≥ 0` on the columns in equilibrium (forces, and moments about the first end) are `W/2`
each. -/
def c31 : Prop :=
  ∀ L W R₁ R₂ : ℝ, 0 < L → 0 < W → 0 ≤ R₁ → 0 ≤ R₂ →
    R₁ + R₂ = W → R₂ * L = W * (L / 2) → R₁ = W / 2 ∧ R₂ = W / 2

theorem c31_true : c31 := by
  intro L W R₁ R₂ hL _ _ _ h1 h2
  have : R₂ = W / 2 := mul_right_cancel₀ hL.ne' (h2.trans (by ring : W * (L / 2) = W / 2 * L))
  exact ⟨by linarith, this⟩

/-- `archimedes-lost-mechanical-works-supports-three` (Heron, Mechanics I.26): "let there be a third
column εζ dividing the distance arbitrarily ... the part αε bears on each of the columns αγ, εζ with
half its weight and the part εβ on each of εζ, βδ with half its weight, because it makes no
difference for what bears on the columns whether the object laid on them is continuous or broken
... On the column εζ comes half the weight of εβ and half of αε, i.e. half the whole weight αβ."
Beam `[0, L]` of weight `W`, columns at `0`, `e`, `L`. Broken: each part resting on its two columns
puts half its weight on each. Continuous: any loads `R₀, Rₑ, R_L ≥ 0` in equilibrium are these,
`W e/(2L)`, `W/2`, `W(L-e)/(2L)`. -/
def c32 : Prop :=
  ∀ L e W : ℝ, 0 < e → e < L → 0 < W →
    (∀ a₁ b₁ a₂ b₂ : ℝ,
      (a₁ + b₁ = W * e / L ∧ b₁ * e = W * e / L * (e / 2)) →
      (a₂ + b₂ = W * (L - e) / L ∧ b₂ * (L - e) = W * (L - e) / L * ((L - e) / 2)) →
      a₁ = W * e / (2 * L) ∧ b₁ + a₂ = W / 2 ∧ b₂ = W * (L - e) / (2 * L)) ∧
    (∀ R₀ Rₑ R_L : ℝ, 0 ≤ R₀ → 0 ≤ Rₑ → 0 ≤ R_L →
      R₀ + Rₑ + R_L = W → Rₑ * e + R_L * L = W * (L / 2) →
      R₀ = W * e / (2 * L) ∧ Rₑ = W / 2 ∧ R_L = W * (L - e) / (2 * L))

theorem c32_false : ¬ c32 := by
  intro h
  have := (h 2 1 4 (by norm_num) (by norm_num) (by norm_num)).2 (1 / 2) 3 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- `archimedes-measurement-of-a-circle-p1`: For every circle of radius r>0 and every triangle ABC right-angled at C with CA = r and CB = 2πr, the area of the disc equals the area of the triangle. -/
def c33 : Prop :=
  ∀ (O A B C : Pt) (r : ℝ), 0 < r → ∠ A C B = π / 2 → dist C A = r → dist C B = circum r →
    area (Metric.ball O r) = area (convexHull ℝ {A, B, C})

private lemma area_ball (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.ball O r) = π * r ^ 2 := by
  unfold area
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) O r]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Real.pi_nonneg]
  try ring

theorem c33_true : c33 := by
  intro O A B C r hr hang hA hB
  have hAC : A ≠ C := by
    intro h; rw [h, dist_self] at hA; exact hr.ne' hA.symm
  have hBC : B ≠ C := by
    intro h; rw [h, dist_self] at hB; unfold circum at hB; nlinarith [Real.pi_pos]
  have hind : AffineIndependent ℝ ![C, A, B] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    have := (collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi).1
      (by simpa [Set.insert_comm] using hcol : Collinear ℝ {A, C, B})
    rcases this with h | h | h | h
    · exact hAC h
    · exact hBC h
    · rw [hang] at h; linarith [Real.pi_pos]
    · rw [hang] at h; linarith [Real.pi_pos]
  have hset : ({A, B, C} : Set Pt) = {C, A, B} := by
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hset, BookI.Prop43to46Aux.area_tri hind, ← BookI.Prop43to46Aux.norm_mul_sin, area_ball O hr.le]
  have : InnerProductGeometry.angle (A - C) (B - C) = π / 2 := hang
  rw [this, Real.sin_pi_div_two, ← dist_eq_norm, ← dist_eq_norm, dist_comm A C, dist_comm B C, hA, hB]
  unfold circum; ring

/-- `archimedes-measurement-of-a-circle-p2`: For every circle of radius r>0 and every square on a segment of length 2r, area(disc)/area(square) = 11/14. -/
def c34 : Prop :=
  ∀ (O X X' Y' Y : Pt) (r : ℝ), 0 < r → dist X Y = 2 * r →
    (dist X X' = dist X' Y' ∧ dist X' Y' = dist Y' Y ∧ dist Y' Y = dist Y X ∧
      ∠ Y X X' = π / 2 ∧ ∠ X X' Y' = π / 2 ∧ ∠ X' Y' Y = π / 2 ∧ ∠ Y' Y X = π / 2) →
    area (Metric.ball O r) / area (convexHull ℝ {X, X', Y', Y}) = 11 / 14

theorem c34_false : ¬ c34 := by
  intro h
  let O : Pt := WithLp.toLp 2 ![0, 0]
  let Y : Pt := WithLp.toLp 2 ![2, 0]
  have hY : dist O Y = 2 * 1 := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    simp [O, Y, Fin.sum_univ_two]; norm_num
  obtain ⟨X', Y', hsq⟩ := BookI.Prop47to48Aux.exists_square_on O Y
  have := h O O X' Y' Y 1 one_pos hY hsq
  rw [BookI.Prop47to48Aux.area_square_on hsq, area_ball O zero_le_one, hY] at this
  have hpi := Real.pi_lt_d4
  have hpi' := Real.pi_gt_d4
  norm_num at this
  nlinarith

/-- `archimedes-measurement-of-a-circle-p3`: For every r>0, with circumference 2πr and diameter 2r: 2πr − 3·2r < 2r/7 and 2πr − 3·2r > (10/71)·2r. -/
def c35 : Prop :=
  ∀ r : ℝ, 0 < r →
    circum r - 3 * (2 * r) < (2 * r) / 7 ∧ 10 / 71 * (2 * r) < circum r - 3 * (2 * r)

theorem c35_true : c35 := by
  intro r hr
  have h1 := Real.pi_lt_d4
  have h2 := Real.pi_gt_d4
  unfold circum
  constructor <;> nlinarith

/-- `archimedes-on-the-equilibrium-of-planes-i-1`: Positive weights w1,w2 balancing at equal positive distances (w1 d = w2 d) are equal. -/
def c42 : Prop := ∀ w₁ w₂ d : ℝ, 0 < w₁ → 0 < w₂ → 0 < d → bal w₁ d w₂ d → w₁ = w₂

theorem c42_true : c42 := fun _ _ _ _ _ hd h => mul_right_cancel₀ hd.ne' h

/-- `archimedes-on-the-equilibrium-of-planes-i-2`: Unequal positive weights at equal distances do not balance, and the moment of the greater exceeds that of the lesser. -/
def c43 : Prop :=
  ∀ w₁ w₂ d : ℝ, 0 < w₁ → 0 < w₂ → 0 < d → w₁ ≠ w₂ →
    ¬ bal w₁ d w₂ d ∧ (w₂ < w₁ → incl w₁ d w₂ d) ∧ (w₁ < w₂ → incl w₂ d w₁ d)

theorem c43_true : c43 := by
  intro w₁ w₂ d _ _ hd hne
  refine ⟨fun h => hne (mul_right_cancel₀ hd.ne' h), fun h => ?_, fun h => ?_⟩ <;>
    unfold incl <;> nlinarith

/-- `archimedes-on-the-equilibrium-of-planes-i-3`: If w2 < w1 balance at positive distances d1,d2 (w1 d1 = w2 d2), then d1 < d2. -/
def c44 : Prop :=
  ∀ w₁ w₂ d₁ d₂ : ℝ, 0 < w₁ → 0 < w₂ → 0 < d₁ → 0 < d₂ → w₂ < w₁ → bal w₁ d₁ w₂ d₂ → d₁ < d₂

theorem c44_true : c44 := by
  intro w₁ w₂ d₁ d₂ _ _ h1 _ hw hb
  unfold bal at hb
  by_contra hc; push Not at hc; nlinarith

/-- `archimedes-on-the-equilibrium-of-planes-i-3-cor`: Positive weights balancing at unequal positive distances are unequal, the greater at the lesser distance. -/
def c45 : Prop :=
  ∀ w₁ w₂ d₁ d₂ : ℝ, 0 < w₁ → 0 < w₂ → 0 < d₁ → 0 < d₂ → d₁ ≠ d₂ → bal w₁ d₁ w₂ d₂ →
    w₁ ≠ w₂ ∧ (d₁ < d₂ → w₂ < w₁) ∧ (d₂ < d₁ → w₁ < w₂)

theorem c45_true : c45 := by
  intro w₁ w₂ d₁ d₂ h1 h2 h3 h4 hne hb
  unfold bal at hb
  refine ⟨fun h => hne ?_, fun h => ?_, fun h => ?_⟩
  · subst h; exact (mul_left_cancel₀ h1.ne' hb)
  · by_contra hc; push Not at hc; nlinarith
  · by_contra hc; push Not at hc; nlinarith

/-- `archimedes-on-the-equilibrium-of-planes-i-4`: Two equal positive weights at distinct points a, b have centre of gravity the midpoint of ab. -/
def c46 : Prop :=
  ∀ (w : ℝ) (a b : Pt), 0 < w → a ≠ b → cg ![w, w] ![a, b] = midpoint ℝ a b

theorem c46_true : c46 := by
  intro w a b hw _
  rw [midpoint_eq_smul_add]
  simp only [cg, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    ← smul_add, smul_smul, invOf_eq_inv]
  congr 1
  field_simp; ring

/-- `archimedes-on-the-equilibrium-of-planes-i-5`: Three equal positive weights at a, a+v, a+2v (v nonzero) have centre of gravity a+v. -/
def c47 : Prop :=
  ∀ (w : ℝ) (a v : Pt), 0 < w → v ≠ 0 →
    cg (fun _ : Fin 3 => w) (fun i => a + ((i : ℕ) : ℝ) • v) = a + ((1 : ℕ) : ℝ) • v

theorem c47_true : c47 := by
  intro w a v hw _
  rw [cg_sym (fun _ : Fin 3 => w) (fun _ => hw) (by norm_num) (fun _ => rfl) a v]
  norm_num

/-- `archimedes-on-the-equilibrium-of-planes-i-5-cor1`: 2m+1 positive weights at a+i v, symmetric about the middle, have centre of gravity a+m v (the middle centre). -/
def c48 : Prop :=
  ∀ (m : ℕ) (w : Fin (2 * m + 1) → ℝ) (a v : Pt), 1 ≤ m → (∀ i, 0 < w i) →
    (∀ i, w i = w (Fin.rev i)) → v ≠ 0 →
    cg w (fun i => a + ((i : ℕ) : ℝ) • v) = a + (m : ℝ) • v

theorem c48_true : c48 := by
  intro m w a v _ hpos hsym _
  rw [cg_sym w hpos (by omega) hsym a v]
  congr 2; push_cast; ring

/-- `archimedes-on-the-equilibrium-of-planes-i-5-cor2`: 2m positive weights (m>=1) at a+i v (v nonzero), symmetric under reversal, have centre of gravity the midpoint of a and a+(2m-1)v, the first and last centres. -/
def c49 : Prop :=
  ∀ (m : ℕ) (w : Fin (2 * m) → ℝ) (a v : Pt), 1 ≤ m → (∀ i, 0 < w i) →
    (∀ i, w i = w (Fin.rev i)) → v ≠ 0 →
    cg w (fun i => a + ((i : ℕ) : ℝ) • v) = midpoint ℝ a (a + (2 * (m : ℝ) - 1) • v)

theorem c49_true : c49 := by
  intro m w a v hm hpos hsym _
  rw [cg_sym w hpos (by omega) hsym a v, midpoint_eq_smul_add, invOf_eq_inv]
  ext i
  simp
  push_cast
  ring

/-- `archimedes-on-the-equilibrium-of-planes-i-6`: Positive weights with rational ratio and w1/w2 = d2/d1 balance (w1 d1 = w2 d2). -/
def c50 : Prop :=
  ∀ w₁ w₂ d₁ d₂ : ℝ, 0 < w₁ → 0 < w₂ → 0 < d₁ → 0 < d₂ → (∃ q : ℚ, w₁ / w₂ = q) →
    w₁ / w₂ = d₂ / d₁ → bal w₁ d₁ w₂ d₂

theorem c50_true : c50 := by
  intro w₁ w₂ d₁ d₂ _ h2 h3 _ _ h
  unfold bal
  rw [div_eq_div_iff h2.ne' h3.ne'] at h
  linarith

end OldestOpen.Listed.r3u08
