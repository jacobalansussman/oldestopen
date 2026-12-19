import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r4u08, half a

Conventions not fixed by the rules:
* Plane figures live in `OldestOpen.Euclid.Pt`; a compound ratio is the product of the ratios.
* The sphere (Menelaus, *Sphaerica* III, Halley's Latin) is the unit sphere of `ℝ³` with centre `0`, so the
  sphere's radius is `1`. A great-circle arc less than a semicircle between points `x`, `y` of the sphere has
  length `arc x y = InnerProductGeometry.angle x y` (the angle at the centre); "the sine of an arc" is `sin` of
  that angle (Menelaus's sine is the half chord of the double arc, `R sin`, and with `R = 1` the two agree; every
  claim is a ratio, so the radius does not matter).
* A spherical triangle `ABC` is three points of the sphere joined by such arcs and not on one great circle,
  i.e. linearly independent. Its angle at `B` (`sang A B C`) is the angle between the tangents at `B` to the arcs
  `BA`, `BC`, i.e. between the components of `A`, `C` orthogonal to `B`.
* A point "within" the arc `PQ` is `aP + bQ` (`a, b > 0`) on the sphere. A great circle is given by its pole
  `n` (unit normal); the foot of the perpendicular arc from `X` to it is the point of the circle in the direction
  of the component of `X` orthogonal to `n` (the nearer foot). Two great circles are at right angles when their
  poles are orthogonal. The parallel (to the great circle with pole `n`) through `X` has radius
  `√(1 - ⟪X, n⟫²)`; the parallel that touches a great circle with pole `m` is the one through the point of that
  circle nearest the pole `n`.
* Hyginus's sphere of the world: the unit sphere with north pole `k` (axis), zenith `z` with
  `0 < ⟪k, z⟫ < 1` (one pole always above the earth), and horizon the great circle with pole `z`; a point is
  above the earth when `⟪z, x⟫ > 0`. A star's daily path is the parallel through it; for the times of rising and
  setting a star at height `h = ⟪k, x⟫` and phase `α` is at `h k + √(1-h²)(cos(t+α) u + sin(t+α) w)` at time `t`,
  for an orthonormal frame `u, w, k`. The arctic circle is the parallel touching the horizon, at height
  `√(1 - ⟪k, z⟫²)`.
-/

namespace OldestOpen.Listed.r4u08

open scoped RealInnerProductSpace EuclideanGeometry
open InnerProductGeometry OldestOpen.Euclid Real

namespace Ha

/-- Three-dimensional space, for the sphere. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The great-circle arc between two points of the unit sphere. -/
noncomputable def arc (x y : E3) : ℝ := angle x y

/-- The component of `X` orthogonal to `V` (the tangent at `V` toward `X`). -/
noncomputable def tang (V X : E3) : E3 := X - ⟪V, X⟫ • V

/-- The spherical angle at `V` between the arcs `VX` and `VY`. -/
noncomputable def sang (X V Y : E3) : ℝ := angle (tang V X) (tang V Y)

/-- A spherical triangle. -/
def Tri (A B C : E3) : Prop := ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ ‖C‖ = 1 ∧ LinearIndependent ℝ ![A, B, C]

/-- `X` lies strictly within the arc `PQ`. -/
def Within (P Q X : E3) : Prop := ‖X‖ = 1 ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ X = a • P + b • Q

/-- `X` is a point of the sphere on the great circle through `P`, `Q`. -/
def OnGC (P Q X : E3) : Prop := ‖X‖ = 1 ∧ ∃ a b : ℝ, X = a • P + b • Q

/-- `P` strictly inside the triangle `ABC`. -/
def Inside (A B C P : E3) : Prop := ‖P‖ = 1 ∧ ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ P = a • A + b • B + c • C

/-- `n` is a pole of the great circle through `P`, `Q`. -/
def IsPole (P Q n : E3) : Prop := ‖n‖ = 1 ∧ ⟪n, P⟫ = 0 ∧ ⟪n, Q⟫ = 0

/-- `X` lies on the great circle with pole `n`. -/
def OnC (n X : E3) : Prop := ‖X‖ = 1 ∧ ⟪X, n⟫ = 0

/-- `F` is the foot of the perpendicular arc from `X` to the great circle with pole `n`. -/
def Foot (n X F : E3) : Prop := OnC n F ∧ ∃ c : ℝ, 0 < c ∧ X - ⟪X, n⟫ • n = c • F

/-- The great circles `PQ` and `RS` are at right angles. -/
def PerpGC (P Q R S : E3) : Prop := ∃ u v : E3, IsPole P Q u ∧ IsPole R S v ∧ ⟪u, v⟫ = 0

/-- Radius of the parallel to the great circle with pole `n` through `X`. -/
noncomputable def par (n X : E3) : ℝ := √(1 - ⟪X, n⟫ ^ 2)

/-- `ρ` is the radius of the parallel (to the circle with pole `n`) that touches the great circle with pole `m`. -/
def Touch (n m : E3) (ρ : ℝ) : Prop :=
  ∃ T : E3, OnC m T ∧ (∀ X : E3, OnC m X → ⟪X, n⟫ ≤ ⟪T, n⟫) ∧ ρ = par n T

/-- The figure of *Sphaerica* III.15: the great circle `BΓ` with pole `n`, the great circle `BA` with pole `m`
inclined to it, `B` a common point, and `A` the point of `BA` nearest the pole `n`. -/
def Cfg (n m B A : E3) : Prop :=
  ‖n‖ = 1 ∧ ‖m‖ = 1 ∧ 0 < |⟪n, m⟫| ∧ |⟪n, m⟫| < 1 ∧ OnC n B ∧ OnC m B ∧ OnC m A ∧
    ∀ X : E3, OnC m X → ⟪X, n⟫ ≤ ⟪A, n⟫

/-- Hyginus's sky: orthonormal frame `u, w, k` (`k` the north pole) and zenith `z`. -/
def Frame (u w k z : E3) : Prop :=
  ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ‖k‖ = 1 ∧ ⟪u, w⟫ = 0 ∧ ⟪u, k⟫ = 0 ∧ ⟪w, k⟫ = 0 ∧ ‖z‖ = 1 ∧
    0 < ⟪k, z⟫ ∧ ⟪k, z⟫ < 1

/-- Height of the arctic circle (the parallel touching the horizon). -/
noncomputable def arcticH (k z : E3) : ℝ := √(1 - ⟪k, z⟫ ^ 2)

/-- Altitude sign of the star of height `h` and phase `α` at time `t`. -/
noncomputable def alt (u w k z : E3) (h α t : ℝ) : ℝ :=
  ⟪z, h • k + √(1 - h ^ 2) • (Real.cos (t + α) • u + Real.sin (t + α) • w)⟫

/-- Part of the daily turning (as a measure of time in one revolution) during which the parallel at height `h`
is above the earth. -/
noncomputable def above (u w k z : E3) (h : ℝ) : ENNReal :=
  MeasureTheory.volume {t : ℝ | t ∈ Set.Ico 0 (2 * π) ∧ 0 < alt u w k z h 0 t}

/-- Part below the earth. -/
noncomputable def below (u w k z : E3) (h : ℝ) : ENNReal :=
  MeasureTheory.volume {t : ℝ | t ∈ Set.Ico 0 (2 * π) ∧ alt u w k z h 0 t < 0}

/-- The star with altitude function `f` rises at `t`. -/
def Rises (f : ℝ → ℝ) (t : ℝ) : Prop := f t = 0 ∧ ∃ ε > 0, ∀ τ ∈ Set.Ioo t (t + ε), 0 < f τ
/-- The star with altitude function `f` sets at `t`. -/
def Sets (f : ℝ → ℝ) (t : ℝ) : Prop := f t = 0 ∧ ∃ ε > 0, ∀ τ ∈ Set.Ioo t (t + ε), f τ < 0
/-- After `t` the star next sets at `s`. -/
def NextSet (f : ℝ → ℝ) (t s : ℝ) : Prop := t < s ∧ f s = 0 ∧ ∀ τ ∈ Set.Ioo t s, 0 < f τ
/-- After `t` the star next rises at `s`. -/
def NextRise (f : ℝ → ℝ) (t s : ℝ) : Prop := t < s ∧ f s = 0 ∧ ∀ τ ∈ Set.Ioo t s, f τ < 0

/-! ### Lemmas -/

lemma tang_inner (V X Y : E3) (hV : ‖V‖ = 1) :
    ⟪tang V X, tang V Y⟫ = ⟪X, Y⟫ - ⟪V, X⟫ * ⟪V, Y⟫ := by
  have hVV : ⟪V, V⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV]; norm_num
  have c1 := real_inner_comm V X
  simp only [tang, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hVV, c1]
  ring

lemma inner_tang (V X : E3) (hV : ‖V‖ = 1) : ⟪V, tang V X⟫ = 0 := by
  have hVV : ⟪V, V⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hV]; norm_num
  simp only [tang, inner_sub_right, real_inner_smul_right, hVV]; ring

lemma sin_arc (X Y : E3) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) : Real.sin (arc X Y) = √(1 - ⟪X, Y⟫ ^ 2) := by
  have h := sin_angle_mul_norm_mul_norm X Y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hX, hY] at h
  simp only [one_pow, mul_one] at h
  rw [arc, h, sq]

lemma norm_tang (V X : E3) (hV : ‖V‖ = 1) (hX : ‖X‖ = 1) : ‖tang V X‖ = √(1 - ⟪V, X⟫ ^ 2) := by
  rw [norm_eq_sqrt_real_inner, tang_inner _ _ _ hV, real_inner_self_eq_norm_sq, hX]; congr 1; ring

lemma key_sine (V X Y : E3) (hV : ‖V‖ = 1) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) :
    Real.sin (sang X V Y) * Real.sin (arc V X) * Real.sin (arc V Y) =
      √(1 - ⟪V, X⟫ ^ 2 - ⟪V, Y⟫ ^ 2 - ⟪X, Y⟫ ^ 2 + 2 * ⟪V, X⟫ * ⟪V, Y⟫ * ⟪X, Y⟫) := by
  have h := sin_angle_mul_norm_mul_norm (tang V X) (tang V Y)
  rw [tang_inner _ _ _ hV, tang_inner _ _ _ hV, tang_inner _ _ _ hV, norm_tang _ _ hV hX,
    norm_tang _ _ hV hY, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hX, hY] at h
  rw [sin_arc _ _ hV hX, sin_arc _ _ hV hY, mul_assoc]
  unfold sang
  rw [h]; congr 1; ring

/-- Linear independence of three vectors, in a form easy to permute. -/
def IndP (A B C : E3) : Prop := ∀ a b c : ℝ, a • A + b • B + c • C = 0 → a = 0 ∧ b = 0 ∧ c = 0

lemma indP_of_li {A B C : E3} (h : LinearIndependent ℝ ![A, B, C]) : IndP A B C := by
  intro a b c habc
  rw [Fintype.linearIndependent_iff] at h
  have := h ![a, b, c] (by simpa [Fin.sum_univ_three] using habc)
  exact ⟨by simpa using this 0, by simpa using this 1, by simpa using this 2⟩

lemma IndP.s12 {A B C : E3} (h : IndP A B C) : IndP B A C := by
  intro a b c habc
  obtain ⟨h1, h2, h3⟩ := h b a c (by rw [← habc]; abel)
  exact ⟨h2, h1, h3⟩

lemma IndP.s23 {A B C : E3} (h : IndP A B C) : IndP A C B := by
  intro a b c habc
  obtain ⟨h1, h2, h3⟩ := h a c b (by rw [← habc]; abel)
  exact ⟨h1, h3, h2⟩

lemma sin_arc_pos {X Y W : E3} (hind : IndP X Y W) : 0 < Real.sin (arc X Y) := by
  unfold arc
  rcases (sin_angle_nonneg X Y).lt_or_eq with h | h
  · exact h
  · exfalso
    rcases sin_eq_zero_iff_angle_eq_zero_or_angle_eq_pi.1 h.symm with h0 | hπ
    · obtain ⟨_, r, _, hr⟩ := angle_eq_zero_iff.1 h0
      have := hind r (-1) 0 (by rw [hr]; module)
      norm_num at this
    · obtain ⟨_, r, _, hr⟩ := angle_eq_pi_iff.1 hπ
      have := hind r (-1) 0 (by rw [hr]; module)
      norm_num at this

lemma sin_sang_pos {X V Y : E3} (hind : IndP X V Y) : 0 < Real.sin (sang X V Y) := by
  unfold sang
  rcases (sin_angle_nonneg (tang V X) (tang V Y)).lt_or_eq with h | h
  · exact h
  · exfalso
    rcases sin_eq_zero_iff_angle_eq_zero_or_angle_eq_pi.1 h.symm with h0 | hπ
    · obtain ⟨_, r, _, hr⟩ := angle_eq_zero_iff.1 h0
      unfold tang at hr
      have := hind r (⟪V, Y⟫ - r * ⟪V, X⟫) (-1) (by linear_combination (norm := module) (-1 : ℝ) • hr)
      norm_num at this
    · obtain ⟨_, r, _, hr⟩ := angle_eq_pi_iff.1 hπ
      unfold tang at hr
      have := hind r (⟪V, Y⟫ - r * ⟪V, X⟫) (-1) (by linear_combination (norm := module) (-1 : ℝ) • hr)
      norm_num at this

/-- Law of sines for a spherical triangle: `sin A · sin AB = sin C · sin BC`. -/
lemma law_sines {A B C : E3} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hind : IndP A B C) :
    Real.sin (sang B A C) * Real.sin (arc A B) = Real.sin (sang A C B) * Real.sin (arc B C) := by
  have h1 := key_sine A B C hA hB hC
  have h2 := key_sine C A B hC hA hB
  rw [real_inner_comm A C, real_inner_comm B C] at h2
  have e1 : arc C A = arc A C := angle_comm _ _
  have e2 : arc C B = arc B C := angle_comm _ _
  rw [e1, e2] at h2
  have hG : √(1 - ⟪A, B⟫ ^ 2 - ⟪A, C⟫ ^ 2 - ⟪B, C⟫ ^ 2 + 2 * ⟪A, B⟫ * ⟪A, C⟫ * ⟪B, C⟫) =
      √(1 - ⟪A, C⟫ ^ 2 - ⟪B, C⟫ ^ 2 - ⟪A, B⟫ ^ 2 + 2 * ⟪A, C⟫ * ⟪B, C⟫ * ⟪A, B⟫) := by
    congr 1; ring
  have E := h1.trans (hG.trans h2.symm)
  have hAC : 0 < Real.sin (arc A C) := sin_arc_pos hind.s23
  apply mul_right_cancel₀ hAC.ne'
  linear_combination E

lemma sin_inj {x y : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) (hy0 : 0 ≤ y) (hyπ : y ≤ π)
    (h : Real.sin x = Real.sin y) : x = y ∨ x + y = π := by
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 h
  · have hk0 : (k : ℝ) = 0 := by
      have hk1 : (k : ℝ) < 1 := by nlinarith [pi_pos]
      have hk2 : (-1 : ℝ) < k := by nlinarith [pi_pos]
      have h3 : k < 1 := by exact_mod_cast hk1
      have h4 : -1 < k := by exact_mod_cast hk2
      have : k = 0 := by omega
      simp [this]
    left; rw [hk, hk0]; ring
  · have hk0 : (k : ℝ) = 0 := by
      have hk1 : (k : ℝ) < 1 := by nlinarith [pi_pos]
      have hk2 : (-1 : ℝ) < k := by nlinarith [pi_pos]
      have h3 : k < 1 := by exact_mod_cast hk1
      have h4 : -1 < k := by exact_mod_cast hk2
      have : k = 0 := by omega
      simp [this]
    right; rw [hk, hk0]; ring

/-! Plane lemmas. -/

lemma aff3 {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) (x y : ℝ)
    (hxy : x • (B - A) + y • (C - A) = 0) : x = 0 ∧ y = 0 := by
  have := h.eq_zero_of_sum_eq_zero (s := Finset.univ) (w := ![-x - y, x, y])
    (by simp [Fin.sum_univ_three]; ring) (by simp [Fin.sum_univ_three]; rw [← hxy]; module)
  exact ⟨by simpa using this 1 (by simp), by simpa using this 2 (by simp)⟩

lemma inner2 (x y : Pt) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring

lemma pt_ext {P Q : Pt} (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i; fin_cases i <;> simp [h0, h1]

lemma sin_angle2 (a e : Pt) (ha : a ≠ 0) (he : e ≠ 0) :
    Real.sin (angle a e) = |a 0 * e 1 - a 1 * e 0| / (‖a‖ * ‖e‖) := by
  have h := sin_angle_mul_norm_mul_norm a e
  rw [inner2, inner2, inner2] at h
  have : (a 0 * a 0 + a 1 * a 1) * (e 0 * e 0 + e 1 * e 1) - (a 0 * e 0 + a 1 * e 1) * (a 0 * e 0 + a 1 * e 1) =
      (a 0 * e 1 - a 1 * e 0) ^ 2 := by ring
  rw [this, Real.sqrt_sq_eq_abs] at h
  rw [eq_div_iff (mul_ne_zero (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 he))]
  exact h

lemma pm (x0 x1 y0 y1 : ℝ) (hc : x0 * y1 - x1 * y0 = 0) (hn : x0 ^ 2 + x1 ^ 2 = y0 ^ 2 + y1 ^ 2) :
    (y0 = x0 ∧ y1 = x1) ∨ (y0 = -x0 ∧ y1 = -x1) := by
  have hD : (x0 * y0 + x1 * y1 - (x0 ^ 2 + x1 ^ 2)) * (x0 * y0 + x1 * y1 + (x0 ^ 2 + x1 ^ 2)) = 0 := by
    linear_combination (-(x0 * y1 - x1 * y0)) * hc + (-(x0 ^ 2 + x1 ^ 2)) * hn
  rcases mul_eq_zero.1 hD with h | h
  · have h0 : (x0 - y0) ^ 2 = 0 := by nlinarith [sq_nonneg (x0 - y0), sq_nonneg (x1 - y1)]
    have h1 : (x1 - y1) ^ 2 = 0 := by nlinarith [sq_nonneg (x0 - y0), sq_nonneg (x1 - y1)]
    left; constructor
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0; linarith
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1; linarith
  · have h0 : (x0 + y0) ^ 2 = 0 := by nlinarith [sq_nonneg (x0 + y0), sq_nonneg (x1 + y1)]
    have h1 : (x1 + y1) ^ 2 = 0 := by nlinarith [sq_nonneg (x0 + y0), sq_nonneg (x1 + y1)]
    right; constructor
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0; linarith
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1; linarith

lemma norm_sq2 (x : Pt) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner2]; ring

/-- Core of Lemma II: `E` on the chord line `AΓ`, `B` on the circle on the ray from the centre through `E`. -/
lemma c03_core (O A B Γ E : Pt) (r σ k : ℝ) (hr : 0 < r) (hA : dist A O = r) (hB : dist B O = r)
    (hΓ : dist Γ O = r) (hAΓ : A ≠ Γ) (hBA : B ≠ A) (hBΓ : B ≠ Γ) (hE : AffineMap.lineMap A Γ σ = E)
    (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) (hk : 0 < k) (hBk : B -ᵥ O = k • (E -ᵥ O)) :
    dist A E / dist E Γ = Real.sin (∠ A O B) / Real.sin (∠ B O Γ) := by
  have hAE : dist A E = |σ| * dist A Γ := by
    rw [dist_comm, ← hE, dist_lineMap_left, Real.norm_eq_abs]
  have hEΓ : dist E Γ = |1 - σ| * dist A Γ := by
    rw [← hE, dist_lineMap_right, Real.norm_eq_abs]
  have hdAΓ : dist A Γ ≠ 0 := dist_ne_zero.2 hAΓ
  have hσ1' : 1 - σ ≠ 0 := sub_ne_zero.2 (Ne.symm hσ1)
  have hL : dist A E / dist E Γ = |σ| / |1 - σ| := by
    rw [hAE, hEΓ]; field_simp
  rw [hL]
  -- coordinates
  have hE' : E = σ • (Γ - A) + A := by rw [← hE, AffineMap.lineMap_apply]; rfl
  have he0 : E 0 = σ * (Γ 0 - A 0) + A 0 := by rw [hE']; simp
  have he1 : E 1 = σ * (Γ 1 - A 1) + A 1 := by rw [hE']; simp
  have hb0 : B 0 - O 0 = k * (E 0 - O 0) := by
    have := congrArg (fun v : Pt => v 0) hBk; simpa using this
  have hb1 : B 1 - O 1 = k * (E 1 - O 1) := by
    have := congrArg (fun v : Pt => v 1) hBk; simpa using this
  have hna : ‖A -ᵥ O‖ = r := by rw [← dist_eq_norm_vsub]; exact hA
  have hnb : ‖B -ᵥ O‖ = r := by rw [← dist_eq_norm_vsub]; exact hB
  have hng : ‖Γ -ᵥ O‖ = r := by rw [← dist_eq_norm_vsub]; exact hΓ
  have ha0 : A -ᵥ O ≠ 0 := by intro h; rw [h, norm_zero] at hna; linarith
  have hg0 : Γ -ᵥ O ≠ 0 := by intro h; rw [h, norm_zero] at hng; linarith
  have he00 : E -ᵥ O ≠ 0 := by
    intro h; rw [h, smul_zero] at hBk; rw [hBk, norm_zero] at hnb; linarith
  have hS1 : ∠ A O B = angle (A -ᵥ O) (E -ᵥ O) := by
    rw [EuclideanGeometry.angle, hBk, angle_smul_right_of_pos _ _ hk]
  have hS2 : ∠ B O Γ = angle (E -ᵥ O) (Γ -ᵥ O) := by
    rw [EuclideanGeometry.angle, hBk, angle_smul_left_of_pos _ _ hk]
  rw [hS1, hS2, sin_angle2 _ _ ha0 he00, sin_angle2 _ _ he00 hg0, hna, hng]
  simp only [vsub_eq_sub, PiLp.sub_apply]
  rw [he0, he1]
  set C := (A 0 - O 0) * (Γ 1 - O 1) - (A 1 - O 1) * (Γ 0 - O 0) with hC
  have c1 : (A 0 - O 0) * (σ * (Γ 1 - A 1) + A 1 - O 1) - (A 1 - O 1) * (σ * (Γ 0 - A 0) + A 0 - O 0) =
      σ * C := by rw [hC]; ring
  have c2 : (σ * (Γ 0 - A 0) + A 0 - O 0) * (Γ 1 - O 1) - (σ * (Γ 1 - A 1) + A 1 - O 1) * (Γ 0 - O 0) =
      (1 - σ) * C := by rw [hC]; ring
  rw [c1, c2]
  have hCne : C ≠ 0 := by
    intro hC0
    have na : (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 = r ^ 2 := by
      rw [← hna, norm_sq2]; simp
    have nb : (B 0 - O 0) ^ 2 + (B 1 - O 1) ^ 2 = r ^ 2 := by
      rw [← hnb, norm_sq2]; simp
    have ng : (Γ 0 - O 0) ^ 2 + (Γ 1 - O 1) ^ 2 = r ^ 2 := by
      rw [← hng, norm_sq2]; simp
    have cb : (A 0 - O 0) * (B 1 - O 1) - (A 1 - O 1) * (B 0 - O 0) = 0 := by
      rw [hb0, hb1, he0, he1]
      linear_combination (k * σ) * hC0
    rcases pm _ _ _ _ cb (na.trans nb.symm) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hBA (pt_ext (by linarith) (by linarith))
    · rcases pm _ _ _ _ hC0 (na.trans ng.symm) with ⟨g0, g1⟩ | ⟨g0, g1⟩
      · exact hAΓ (pt_ext (by linarith) (by linarith))
      · exact hBΓ (pt_ext (by linarith) (by linarith))
  rw [abs_mul, abs_mul]
  have hCa : |C| ≠ 0 := abs_ne_zero.2 hCne
  have hen : ‖E -ᵥ O‖ ≠ 0 := norm_ne_zero_iff.2 he00
  have hσa : |1 - σ| ≠ 0 := abs_ne_zero.2 hσ1'
  have hen' : ‖E - O‖ ≠ 0 := hen
  field_simp

lemma tang_norm_sq (V X : E3) (hV : ‖V‖ = 1) (hX : ‖X‖ = 1) : ‖tang V X‖ ^ 2 = 1 - ⟪V, X⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, tang_inner _ _ _ hV, real_inner_self_eq_norm_sq, hX]; ring

end Ha

open Ha

/-! ### Menelaus, *Sphaerica* III (Halley) -/

/-- `menelaus-sphaerica-iii-lemma1` (III, Lemma I). "If to two straight lines `AB`, `AΓ` meeting at `A` two
straight lines `ΓΔ`, `BE` are drawn, cutting one another at the point `Z`: I say that the straight line `AE` is to
`EΓ` in the ratio compounded of the ratio of `ΔZ` to `ZΓ` and the ratio of `BA` to `BΔ`." As in the proof's figure,
`Δ` lies on `AB` and `E` on `AΓ`; the two lines cut one another within both. -/
def c01 : Prop :=
  ∀ A B Γ Δ E Z : Pt, AffineIndependent ℝ ![A, B, Γ] → Sbtw ℝ A Δ B → Sbtw ℝ A E Γ →
    Wbtw ℝ Γ Z Δ → Wbtw ℝ B Z E →
    dist A E / dist E Γ = (dist A B / dist B Δ) * (dist Δ Z / dist Z Γ)

/-- `menelaus-sphaerica-iii-lemma1-b` (III, Lemma I, second part). "The same things being supposed, I say also
that `ΓA` is to `AE` in the ratio compounded of the ratio which `ΓΔ` has to `ΔZ` and of that which `ZB` has
to `BE`." (The enunciation and the proof's conclusion, "ratio ΓA ad AE composita est ex ratione ΓΔ ad ΔZ et ratione
ZB ad BE".) The two lines cut one another within both (R18). -/
def c02 : Prop :=
  ∀ A B Γ Δ E Z : Pt, ¬ Collinear ℝ {A, B, Γ} → Sbtw ℝ A Δ B → Sbtw ℝ A E Γ →
    Sbtw ℝ Γ Z Δ → Sbtw ℝ B Z E →
    dist Γ A / dist A E = (dist Γ Δ / dist Δ Z) * (dist Z B / dist B E)

/-- `menelaus-sphaerica-iii-lemma2` (III, Lemma II). "If in a circle a straight line drawn from the centre divides
any arc and its subtending chord, the segments of the chord will be proportional to the sines of the segments of
the arc. ... And it is manifest that the thing holds in the same way if the straight line from the centre of the
circle meets the chord produced outside the circle." Sines are taken of the angles at the centre (Menelaus's
sine `R sin` gives the same ratio). -/
def c03 : Prop :=
  ∀ (O A B Γ E : Pt) (r : ℝ), 0 < r → dist A O = r → dist B O = r → dist Γ O = r → A ≠ Γ → B ≠ A → B ≠ Γ →
    ((Sbtw ℝ A E Γ ∧ Sbtw ℝ O E B) ∨ (E ∈ line[ℝ, A, Γ] ∧ ¬ Wbtw ℝ A E Γ ∧ Sbtw ℝ O B E)) →
    dist A E / dist E Γ = Real.sin (∠ A O B) / Real.sin (∠ B O Γ)

/-- `menelaus-sphaerica-iii-2` (III.2). "If of two spherical triangles two angles are equal, and two other angles
either equal or together equal to two right angles: I say that the sines of the sides which subtend the two equal
angles are to the sines of the sides which subtend the two other angles ... in the same ratio." Triangles `ABΓ`,
`ΔEZ`, `A = Δ`, and `Γ`, `Z` equal or supplementary: `sin AB : sin BΓ = sin ΔE : sin EZ`. -/
def c04 : Prop :=
  ∀ A B Γ Δ E Z : E3, Tri A B Γ → Tri Δ E Z → sang B A Γ = sang E Δ Z →
    (sang A Γ B = sang Δ Z E ∨ sang A Γ B + sang Δ Z E = π) →
    Real.sin (arc A B) / Real.sin (arc B Γ) = Real.sin (arc Δ E) / Real.sin (arc E Z)

/-- `menelaus-sphaerica-iii-2-conv` (III.2, converse). "If we suppose the angles `A`, `Δ` equal, and as the sine of
arc `AB` to the sine of arc `BΓ` so the sine of arc `ΔE` to the sine of arc `EZ`: I say that the angles `Γ`, `Z` are
equal, or taken together equal to two right angles." -/
def c05 : Prop :=
  ∀ A B Γ Δ E Z : E3, Tri A B Γ → Tri Δ E Z → sang B A Γ = sang E Δ Z →
    Real.sin (arc A B) / Real.sin (arc B Γ) = Real.sin (arc Δ E) / Real.sin (arc E Z) →
    (sang A Γ B = sang Δ Z E ∨ sang A Γ B + sang Δ Z E = π)

/-- `menelaus-sphaerica-iii-3` (III.3). "If two spherical triangles have the angles at the base right, and the other
angles at the bases equal but not right, the sines of the two sides containing the right angle in one triangle will
be to one another in the ratio compounded of the ratio of the sines of the sides containing the right angle in the
other, taken in the same way, and of the ratio of the sine of the arc between the vertex of the first triangle and
the pole of its base to the sine of the arc between the vertex of the other and the pole of its base." Triangles
`ABΓ`, `ΔEZ`, right at `A`, `Δ`, `Γ = Z` not right, `H`, `Θ` poles of the bases `ΓA`, `ZΔ`:
`sin AB : sin AΓ = (sin EΔ : sin ΔZ)(sin HB : sin EΘ)`. -/
def c06 : Prop :=
  ∀ A B Γ Δ E Z H Θ : E3, Tri A B Γ → Tri Δ E Z → sang B A Γ = π / 2 → sang E Δ Z = π / 2 →
    sang A Γ B = sang Δ Z E → sang A Γ B ≠ π / 2 → IsPole Γ A H → IsPole Z Δ Θ →
    Real.sin (arc A B) / Real.sin (arc A Γ) =
      (Real.sin (arc E Δ) / Real.sin (arc Δ Z)) * (Real.sin (arc H B) / Real.sin (arc E Θ))

/-- `menelaus-sphaerica-iii-4` (III.4). "If two spherical triangles have the angles at their bases equal each to
each, and none of them right, and from the vertical angles arcs are drawn perpendicular to the bases: the sines of
the segments of the bases will be proportional." Triangles `ABΓ`, `ΔEZ`, `A = Δ`, `Γ = Z`, feet `H`, `Θ` of the
perpendiculars from `B`, `E`: `sin AH : sin HΓ = sin ΔΘ : sin ΘZ`. -/
def c07 : Prop :=
  ∀ A B Γ Δ E Z H Θ n m : E3, Tri A B Γ → Tri Δ E Z → sang B A Γ = sang E Δ Z → sang A Γ B = sang Δ Z E →
    sang B A Γ ≠ π / 2 → sang A Γ B ≠ π / 2 → IsPole A Γ n → IsPole Δ Z m → Foot n B H → Foot m E Θ →
    Real.sin (arc A H) / Real.sin (arc H Γ) = Real.sin (arc Δ Θ) / Real.sin (arc Θ Z)

/-- `menelaus-sphaerica-iii-5` (III.5). "If two spherical triangles have the two angles at either base right, and
the other angles equal and acute, and the sides ... less than a quadrant: the sine of the sum of the two arcs
containing the acute angle in one triangle will be to the sine of the difference of the same arcs as the sine of the
sum of the arcs containing the acute angle in the other to the sine of their difference." Triangles `ABΓ`, `ΔEZ`
right at `A`, `Δ`, `Γ = Z` acute, `ΓA`, `ZΔ` less than a quadrant. -/
def c08 : Prop :=
  ∀ A B Γ Δ E Z : E3, Tri A B Γ → Tri Δ E Z → sang B A Γ = π / 2 → sang E Δ Z = π / 2 →
    sang A Γ B = sang Δ Z E → sang A Γ B < π / 2 → arc Γ A < π / 2 → arc Z Δ < π / 2 →
    Real.sin (arc B Γ + arc Γ A) / Real.sin (arc B Γ - arc Γ A) =
      Real.sin (arc E Z + arc Z Δ) / Real.sin (arc E Z - arc Z Δ)

/-- `menelaus-sphaerica-iii-6` (III.6). "[If an arc bisects the angle of a spherical triangle,] the sines of the two
sides will be to the sines of the two segments of the base in the same ratio; and conversely; and [likewise when the
angle adjacent is bisected] ... the converse of this is manifest." Triangle `ABΓ`, the arc `BΔ` to the base `AΓ`
bisecting `B`; and the arc `BE` bisecting the exterior angle (between `BΓ` and `AB` produced, i.e. toward `-A`)
meeting `AΓ` produced at `E` (with `Γ` within the arc `AE`). -/
def c09 : Prop :=
  ∀ A B Γ : E3, Tri A B Γ →
    (∀ Δ : E3, Within A Γ Δ → sang A B Δ = sang Δ B Γ →
      Real.sin (arc A B) / Real.sin (arc B Γ) = Real.sin (arc A Δ) / Real.sin (arc Δ Γ)) ∧
    (∀ Δ : E3, Within A Γ Δ →
      Real.sin (arc A B) / Real.sin (arc B Γ) = Real.sin (arc A Δ) / Real.sin (arc Δ Γ) →
      sang A B Δ = sang Δ B Γ) ∧
    (∀ E : E3, ‖E‖ = 1 → Within A E Γ → sang Γ B E = sang E B (-A) →
      Real.sin (arc A B) / Real.sin (arc B Γ) = Real.sin (arc A E) / Real.sin (arc E Γ)) ∧
    (∀ E : E3, ‖E‖ = 1 → Within A E Γ →
      Real.sin (arc A B) / Real.sin (arc B Γ) = Real.sin (arc A E) / Real.sin (arc E Γ) →
      sang Γ B E = sang E B (-A))

/-- `menelaus-sphaerica-iii-7` (III.7). "If from the vertex of a spherical triangle arcs are drawn to the base
containing equal angles [with the sides], the rectangles contained by the [sines of the] segments of the base will be
to one another as the squares of the sines of the sides of the triangle"; and conversely ("if it be supposed that
...: I say that the angle `ABΔ` is equal to the angle `ΓBE`"). -/
def c10 : Prop :=
  ∀ A B Γ Δ E : E3, Tri A B Γ → Within A Γ Δ → Within A Γ E →
    (sang A B Δ = sang Γ B E ↔
      Real.sin (arc A B) ^ 2 / Real.sin (arc B Γ) ^ 2 =
        (Real.sin (arc A Δ) * Real.sin (arc A E)) / (Real.sin (arc Γ Δ) * Real.sin (arc Γ E)))

/-- `menelaus-sphaerica-iii-8` (III.8). "If from the right angle of a right-angled spherical triangle two arcs are
drawn to the base containing equal angles with one of its sides, the sine of the arc composed of the base and the arc
added to it will be to the sine of the added arc as the sine of the segment of the base adjacent to the remaining
side of the triangle to the sine of the other segment of the base; and conversely." `ABΓ` right at `B`, `BΔ` to the
base and `BE` to the base produced beyond `A`, making equal angles with `AB`: `sin ΓE : sin EA = sin ΓΔ : sin ΔA`;
the two converses of the source (the angle is right; the angles are equal). -/
def c11 : Prop :=
  ∀ A B Γ Δ E : E3, Tri A B Γ → Within A Γ Δ → ‖E‖ = 1 → Within Γ E A →
    (sang A B Γ = π / 2 → sang A B Δ = sang A B E →
      Real.sin (arc Γ E) / Real.sin (arc E A) = Real.sin (arc Γ Δ) / Real.sin (arc Δ A)) ∧
    (sang A B Δ = sang A B E →
      Real.sin (arc Γ E) / Real.sin (arc E A) = Real.sin (arc Γ Δ) / Real.sin (arc Δ A) →
      sang A B Γ = π / 2) ∧
    (sang A B Γ = π / 2 →
      Real.sin (arc Γ E) / Real.sin (arc E A) = Real.sin (arc Γ Δ) / Real.sin (arc Δ A) →
      sang A B Δ = sang A B E)

/-- `menelaus-sphaerica-iii-9` (III.9). "Let the two angles at `A` and `Γ` of the spherical triangle `ABΓ` be
bisected by the arcs `AΔ`, `ΔΓ` meeting at `Δ`, and let `B`, `Δ` be joined by the arc `BΔ`: I say that the arc
`BΔ` bisects the angle [at `B`]." -/
def c12 : Prop :=
  ∀ A B Γ Δ : E3, Tri A B Γ → Inside A B Γ Δ → sang B A Δ = sang Δ A Γ → sang A Γ Δ = sang Δ Γ B →
    sang A B Δ = sang Δ B Γ

/-- `menelaus-sphaerica-iii-10` (III.10). "Let `ABΓ` be a spherical triangle, and from [`A`, `Γ`] let arcs `AΔ`,
`ΓE` be drawn perpendicular to the opposite sides, meeting at the point `Z`, and let `BZ` be produced to meet `AΓ` at
`H`: I say that the arc `BH` is perpendicular to the arc `AΓ`." As in the figure and proof (R17, R18): the feet
`Δ`, `E` fall within the sides `BΓ`, `AB`, the perpendiculars meet at `Z` within both, `BZ` produced meets `AΓ` at
`H` within it, `Z` lying between `B` and `H`; the conclusion is the right angle at `H`. -/
def c13 : Prop :=
  ∀ A B Γ Δ E Z H : E3, Tri A B Γ → Within B Γ Δ → sang A Δ B = π / 2 → Within A B E → sang Γ E A = π / 2 →
    Within A Δ Z → Within Γ E Z → Within A Γ H → Within B H Z → sang B H A = π / 2

/-- `menelaus-sphaerica-iii-15` (III.15). "If on the surface of a sphere two great circles are inclined to one
another, and on one of them two points are taken, through which arcs are drawn to the other at right angles: then
the sine of the arc intercepted between the feet of the two perpendiculars will be to the sine of the arc taken
between the two points as the rectangle contained by the radius of the sphere and the radius of the circle which
touches one of the circles and is parallel to the other, to the rectangle contained by the radii of the two circles
passing through the two points and parallel to the other of the said great circles." -/
def c14 : Prop :=
  ∀ (n m Δ Z E H : E3) (ρ : ℝ), ‖n‖ = 1 → ‖m‖ = 1 → 0 < |⟪n, m⟫| → |⟪n, m⟫| < 1 →
    OnC m Δ → OnC m Z → Δ ≠ Z → Δ ≠ -Z → Foot n Δ E → Foot n Z H → Touch n m ρ →
    Real.sin (arc E H) / Real.sin (arc Δ Z) = (1 * ρ) / (par n Δ * par n Z)

/-- `menelaus-sphaerica-iii-15-c` (III.15, further). "Now if two great circles `AB`, `BΘ` are inclined to one
another, and the circle through the poles of both is drawn, and the point `Z` is the pole of [`BΘ`], and from `Z`
the arc `ZKM` of a great circle is drawn meeting [`AB` at `K` and] `ΘB` at `M`, so that the sine of the arc `ZK` is
a mean proportional between [the radius of the sphere and the sine of `ZA`]: I say that the excess by which the arc
`BK` exceeds the arc `BM` is given, and that excess greater than any other between two arcs cut off in this way."
`A` is the point of `AB` nearest `Z`; `K`, and the competing points, lie within the quadrant `BA`. "The excess by
which `BK` exceeds `BM`" asserts that `BK` exceeds `BM` (R10); "given" (fixed by the figure) is not stated. -/
def c15 : Prop :=
  ∀ n m B A K M : E3, Cfg n m B A → Within B A K → Foot n K M →
    Real.sin (arc n K) ^ 2 = 1 * Real.sin (arc n A) →
    arc B M < arc B K ∧
    ∀ K' M' : E3, Within B A K' → K' ≠ K → Foot n K' M' → arc B K' - arc B M' < arc B K - arc B M

/-- `menelaus-sphaerica-iii-15-d` (III.15, further). "Let now the point `Z` be the pole of the circle `BHΓ`, and
let the arc `BΔ` be not greater than a quadrant; and let the arcs `ΓΔZ`, `HEZ` pass through the pole `Z`, so that
the arc `ΓH` is greater than the arc `ΔE`: I say that the ratio of `ΓH` to `ΔE` is less than the ratio of the
diameter of the sphere to the diameter of the circle parallel to the circle `BΓ` and passing through the point `Δ`."
`E` lies between `B` and `Δ` (as in the proof, `HB < BE`). -/
def c16 : Prop :=
  ∀ n m B A Δ E Γ H : E3, Cfg n m B A → (Δ = A ∨ Within B A Δ) → Within B Δ E → Foot n Δ Γ → Foot n E H →
    arc Δ E < arc Γ H → arc Γ H / arc Δ E < 1 / par n Δ

/-- `menelaus-sphaerica-iii-15-e` (III.15, further). "Since the sine of the arc `ΓH` is to the sine of the arc `ΔE`
as the rectangle under the radius of the sphere and the radius of the circle which touches the circle `BEΔ` and is
parallel to the plane `BΓ`, to the rectangle under the radii of the circles through the points `Δ`, `E` parallel to
the same plane: if the arc `ΓH` be greater than `ΔE`, I say that the ratio of the arc `ΓH` to the arc `ΔE` is greater
than the said ratio of the rectangles. ... In the same way it will be established that if the arc `ΓH` be less than
`ΔE`, these arcs will be in a less ratio than those [rectangles] have to one another." The cited words restate
the general proportion of III.15 and fix no further figure (R3): any two points `Δ`, `E` of the inclined circle, as
in `c14`. -/
def c17 : Prop :=
  ∀ (n m Δ E Γ H : E3) (ρ : ℝ), ‖n‖ = 1 → ‖m‖ = 1 → 0 < |⟪n, m⟫| → |⟪n, m⟫| < 1 →
    OnC m Δ → OnC m E → Δ ≠ E → Δ ≠ -E → Foot n Δ Γ → Foot n E H → Touch n m ρ →
    (arc Δ E < arc Γ H → (1 * ρ) / (par n Δ * par n E) < arc Γ H / arc Δ E) ∧
    (arc Γ H < arc Δ E → arc Γ H / arc Δ E < (1 * ρ) / (par n Δ * par n E))

/-- `menelaus-sphaerica-iii-15-f` (III.15, further). "Let the arc `ΓH` be less than the arc `ΔE`, or [what is the
same] the rectangle under the diameter of the sphere and the diameter of the circle touching the circle `BΔ` and
parallel to the plane of the circle `BΓ`, less than the rectangle under the diameters of the circles through the
points `Δ`, `E`: I say that the ratio of the arc `ΓH` to the arc `ΔE` is greater than the ratio of the diameter of
the circle which touches the circle `BΔ` to the diameter of the circle through the point `E`." Same figure. The
"or" restates the posit and asserts nothing (R16); the ratio of diameters is the ratio of radii. -/
def c18 : Prop :=
  ∀ (n m B A Δ E Γ H : E3) (ρ : ℝ), Cfg n m B A → (Δ = A ∨ Within B A Δ) → Within B Δ E →
    Foot n Δ Γ → Foot n E H → Touch n m ρ →
    arc Γ H < arc Δ E → ρ / par n E < arc Γ H / arc Δ E

/-! ### Hyginus, *De astronomia* IV -/

/-- `hyginus-de-astronomia-h-iv-3-aries` (IV.3). "[Aries] he shows to be the swiftest of the constellations,
surpassing even the Lesser Bear, which turns in a short space ... For since the equinoctial circle is the greatest
circle in the sphere, ... the sphere must turn once; and since this happens and Aries is on the greatest circle and
reaches its place in the same time as the other stars, it must be called the swiftest." The mathematics: in one
turning each point describes its parallel, and the path of a point on the equator is longer than that of any point
off it. -/
def c19 : Prop :=
  ∀ k p q : E3, ‖k‖ = 1 → ‖p‖ = 1 → ‖q‖ = 1 → ⟪k, q⟫ = 0 → ⟪k, p⟫ ≠ 0 →
    2 * π * ‖p - ⟪k, p⟫ • k‖ < 2 * π * ‖q - ⟪k, q⟫ • k‖

/-- `hyginus-de-astronomia-h-iv-11-circumpolar` (IV.11). "So, the world turning about both poles and the axis,
and the sphere so placed that one pole is always above the earth and the other never rises, the Bears and the other
bodies which are within the arctic circle must never set; and all the rest rise and set, because they are below the
circle which we said never sets." "All the rest" are the stars between the arctic circle and the circle about the
hidden pole (which, the same sentence says, never rises). -/
def c21 : Prop :=
  ∀ k z : E3, ‖k‖ = 1 → ‖z‖ = 1 → 0 < ⟪k, z⟫ → ⟪k, z⟫ < 1 →
    (∀ p : E3, ‖p‖ = 1 → arcticH k z < ⟪k, p⟫ →
      ∀ x : E3, ‖x‖ = 1 → ⟪k, x⟫ = ⟪k, p⟫ → 0 < ⟪z, x⟫) ∧
    (∀ p : E3, ‖p‖ = 1 → -arcticH k z < ⟪k, p⟫ → ⟪k, p⟫ < arcticH k z →
      (∃ x : E3, ‖x‖ = 1 ∧ ⟪k, x⟫ = ⟪k, p⟫ ∧ 0 < ⟪z, x⟫) ∧
      (∃ x : E3, ‖x‖ = 1 ∧ ⟪k, x⟫ = ⟪k, p⟫ ∧ ⟪z, x⟫ < 0))

/-- `hyginus-de-astronomia-h-iv-11-arcs` (IV.11). "With this inclination of the sky ... whatever circles there are
in the sphere from the equinoctial to the pole called boreal, there will be none of them that has not the greater
part of its circuit above the earth; those from the equinoctial to the pole called notial will all have the lower
part greater than the upper; and the nearer they come to the notial pole, the greater part they will be seen to have
under the earth, and the nearer to the boreal end, the greater part above." "The greater part" is more than half of
the turning (`π`). The comparisons are made for all the circles of each side, as the text says ("whatever circles");
where a circle is already wholly above (or the nearer-pole one wholly below) "the greater part" can only be
non-strict, so the strict comparison is stated when the smaller part above is not already the whole turning (north)
and the larger is not nothing (south). -/
def c22 : Prop :=
  ∀ u w k z : E3, Frame u w k z →
    (∀ h : ℝ, 0 < h → h < 1 → π < (above u w k z h).toReal) ∧
    (∀ h : ℝ, -1 < h → h < 0 → (above u w k z h).toReal < π) ∧
    (∀ h₁ h₂ : ℝ, 0 < h₁ → h₁ < h₂ → h₂ < 1 →
      (above u w k z h₁).toReal ≤ (above u w k z h₂).toReal ∧
      ((above u w k z h₁).toReal < 2 * π → (above u w k z h₁).toReal < (above u w k z h₂).toReal)) ∧
    (∀ h₁ h₂ : ℝ, -1 < h₁ → h₁ < h₂ → h₂ < 0 →
      (above u w k z h₁).toReal ≤ (above u w k z h₂).toReal ∧
      (0 < (above u w k z h₂).toReal → (above u w k z h₁).toReal < (above u w k z h₂).toReal))

/-- `hyginus-de-astronomia-h-iv-11-rise-set` (IV.11). "If two stars have risen together, one from the arctic
[side], the other from the antarctic, that star will set later which rose from the arctic side, because it has the
greater circuit of the sphere ...; if they set together, that sign will rise later which rose from the antarctic
side ... It happens also that ... if some of those placed toward the notial pole have risen earlier, they nevertheless
set before the bodies figured toward the boreal pole." Stars between the arctic and antarctic circles, `p` northern
and `q` southern. -/
def c23 : Prop :=
  ∀ u w k z : E3, Frame u w k z →
    (∀ hp αp hq αq t sp sq : ℝ, hq < 0 → 0 < hp → -arcticH k z < hq → hp < arcticH k z →
      Rises (alt u w k z hp αp) t → Rises (alt u w k z hq αq) t →
      NextSet (alt u w k z hp αp) t sp → NextSet (alt u w k z hq αq) t sq → sq < sp) ∧
    (∀ hp αp hq αq t rp rq : ℝ, hq < 0 → 0 < hp → -arcticH k z < hq → hp < arcticH k z →
      Sets (alt u w k z hp αp) t → Sets (alt u w k z hq αq) t →
      NextRise (alt u w k z hp αp) t rp → NextRise (alt u w k z hq αq) t rq → rp < rq) ∧
    (∃ hp αp hq αq tp tq sp sq : ℝ, hq < 0 ∧ 0 < hp ∧ -arcticH k z < hq ∧ hp < arcticH k z ∧
      Rises (alt u w k z hq αq) tq ∧ Rises (alt u w k z hp αp) tp ∧ tq < tp ∧
      NextSet (alt u w k z hq αq) tq sq ∧ NextSet (alt u w k z hp αp) tp sp ∧ sq < sp)

/-! ### Marcus Junius Nipsus, *Fluminis varatio* -/

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-fv` (Lachmann 285-286). From the line `TS` sighted across
the river to the mark `S`, turn a right angle at `T` and lay out `TU`; turn a right angle at `U` to the other side;
bisect `TU` and sight from the midpoint to `S`, producing the sight line to meet the line at `U` in `V`. "Since the
line which you cut in the middle shows two triangles, and since perpendicular is equal to perpendicular, base will be
equal to base. ... From this base which you measured take away the number which you measured from the station `T` to
the river (`TR`); the remainder will be the width of the river (`RS`)." -/
def c25 : Prop :=
  ∀ T U S V R : Pt, T ≠ U → S ≠ T → ∠ S T U = π / 2 → ∠ T U V = π / 2 →
    Sbtw ℝ S (midpoint ℝ T U) V → Sbtw ℝ T R S →
    dist U V = dist T S ∧ dist R S = dist U V - dist T R

/-! ### Proofs -/

theorem c01_true : c01 := by
  intro A B Γ Δ E Z hT hΔ hE hZ1 hZ2
  obtain ⟨⟨s, ⟨hs0, hs1⟩, rfl⟩, hΔA, hΔB⟩ := hΔ
  obtain ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hEA, hEΓ⟩ := hE
  obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hZ1
  obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := hZ2
  have hs0' : 0 < s := lt_of_le_of_ne hs0 (fun h => hΔA (by rw [← h]; simp))
  have hs1' : s < 1 := lt_of_le_of_ne hs1 (fun h => hΔB (by rw [h]; simp))
  have ht0' : 0 < t := lt_of_le_of_ne ht0 (fun h => hEA (by rw [← h]; simp))
  have ht1' : t < 1 := lt_of_le_of_ne ht1 (fun h => hEΓ (by rw [h]; simp))
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hv
  obtain ⟨h1, h2⟩ := aff3 hT (1 - v - u * s) (v * t + u - 1) (by linear_combination (norm := module) hv)
  have hu : u * (1 - s * t) = 1 - t := by linear_combination h2 + t * h1
  have hst : 0 < 1 - s * t := by nlinarith
  have hu' : u = (1 - t) / (1 - s * t) := by rw [eq_div_iff hst.ne']; exact hu
  have hAB : A ≠ B := fun h => by
    have := aff3 hT 1 0 (by rw [h]; simp); norm_num at this
  have hAΓ : A ≠ Γ := fun h => by
    have := aff3 hT 0 1 (by rw [h]; simp); norm_num at this
  have hΓΔ : Γ ≠ AffineMap.lineMap A B s := fun h => by
    have := aff3 hT s (-1) (by rw [h, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; module)
    norm_num at this
  have e1 : dist A (AffineMap.lineMap A Γ t) = t * dist A Γ := by
    rw [dist_comm, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht0]
  have e2 : dist (AffineMap.lineMap A Γ t) Γ = (1 - t) * dist A Γ := by
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have e3 : dist B (AffineMap.lineMap A B s) = (1 - s) * dist A B := by
    rw [dist_comm, dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have e4 : dist (AffineMap.lineMap A B s) (AffineMap.lineMap Γ (AffineMap.lineMap A B s) u) =
      (1 - u) * dist Γ (AffineMap.lineMap A B s) := by
    rw [dist_comm, dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have e5 : dist (AffineMap.lineMap Γ (AffineMap.lineMap A B s) u) Γ =
      u * dist Γ (AffineMap.lineMap A B s) := by
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hu0]
  rw [e1, e2, e3, e4, e5]
  have d1 : dist A Γ ≠ 0 := dist_ne_zero.2 hAΓ
  have d2 : dist A B ≠ 0 := dist_ne_zero.2 hAB
  have d3 : dist Γ (AffineMap.lineMap A B s) ≠ 0 := dist_ne_zero.2 hΓΔ
  have ht' : (1 : ℝ) - t ≠ 0 := by linarith
  have hs' : (1 : ℝ) - s ≠ 0 := by linarith
  have hu0' : u ≠ 0 := by rintro rfl; linarith
  have key : t * ((1 - s) * u) = (1 - t) * (1 - u) := by linear_combination t * h1 + h2
  have hR : dist A B / ((1 - s) * dist A B) * ((1 - u) * dist Γ (AffineMap.lineMap A B s) /
      (u * dist Γ (AffineMap.lineMap A B s))) = (1 - u) / ((1 - s) * u) := by
    field_simp
  rw [hR, mul_div_mul_right _ _ d1, div_eq_div_iff ht' (mul_ne_zero hs' hu0')]
  linear_combination key

theorem c02_true : c02 := by
  intro A B Γ Δ E Z hT0 hΔ hE hZ1 hZ2
  have hT : AffineIndependent ℝ ![A, B, Γ] := affineIndependent_iff_not_collinear_set.2 hT0
  replace hZ1 := hZ1.wbtw
  replace hZ2 := hZ2.wbtw
  obtain ⟨⟨s, ⟨hs0, hs1⟩, rfl⟩, hΔA, hΔB⟩ := hΔ
  obtain ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hEA, hEΓ⟩ := hE
  obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hZ1
  obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := hZ2
  have hs0' : 0 < s := lt_of_le_of_ne hs0 (fun h => hΔA (by rw [← h]; simp))
  have hs1' : s < 1 := lt_of_le_of_ne hs1 (fun h => hΔB (by rw [h]; simp))
  have ht0' : 0 < t := lt_of_le_of_ne ht0 (fun h => hEA (by rw [← h]; simp))
  have ht1' : t < 1 := lt_of_le_of_ne ht1 (fun h => hEΓ (by rw [h]; simp))
  have hv' := hv
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hv'
  obtain ⟨h1, h2⟩ := aff3 hT (1 - v - u * s) (v * t + u - 1) (by linear_combination (norm := module) hv')
  have hst : 0 < 1 - s * t := by nlinarith
  have hu : u * (1 - s * t) = 1 - t := by linear_combination h2 + t * h1
  have hvv : v * (1 - s * t) = 1 - s := by linear_combination (-1) * h1 - s * h2
  have hvpos : 0 < v := by
    by_contra hc
    have h0 : v = 0 := le_antisymm (not_lt.1 hc) hv0
    rw [h0] at hvv; linarith
  have k0 : (1 - u - t * v) * (1 - s * t) = 0 := by linear_combination (-1) * hu - t * hvv
  have key : 1 - u = t * v := by
    rcases mul_eq_zero.1 k0 with h | h
    · linarith
    · linarith
  have hAΓ : A ≠ Γ := fun h => by
    have := aff3 hT 0 1 (by rw [h]; simp); norm_num at this
  have hBE : B ≠ AffineMap.lineMap A Γ t := fun h => by
    have := aff3 hT 1 (-t) (by rw [h, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; module)
    norm_num at this
  have hΓΔ : Γ ≠ AffineMap.lineMap A B s := fun h => by
    have := aff3 hT s (-1) (by rw [h, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; module)
    norm_num at this
  have e1 : dist A (AffineMap.lineMap A Γ t) = t * dist A Γ := by
    rw [dist_comm, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht0]
  have e4 : dist (AffineMap.lineMap A B s) (AffineMap.lineMap Γ (AffineMap.lineMap A B s) u) =
      (1 - u) * dist Γ (AffineMap.lineMap A B s) := by
    rw [dist_comm, dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [dist_comm Γ A, e1, e4, ← hv]
  have e6 : dist (AffineMap.lineMap B (AffineMap.lineMap A Γ t) v) B =
      v * dist B (AffineMap.lineMap A Γ t) := by
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hv0]
  rw [e6, key]
  have d1 : dist A Γ ≠ 0 := dist_ne_zero.2 hAΓ
  have d3 : dist B (AffineMap.lineMap A Γ t) ≠ 0 := dist_ne_zero.2 hBE
  have d4 : dist Γ (AffineMap.lineMap A B s) ≠ 0 := dist_ne_zero.2 hΓΔ
  have ht0'' : t ≠ 0 := ht0'.ne'
  have hv0'' : v ≠ 0 := hvpos.ne'
  field_simp

theorem c03_true : c03 := by
  intro O A B Γ E r hr hA hB hΓ hAΓ hBA hBΓ hcase
  rcases hcase with ⟨⟨⟨σ, ⟨hσ0, hσ1⟩, hEσ⟩, hEA, hEΓ⟩, ⟨⟨τ, ⟨hτ0, hτ1⟩, hEτ⟩, hEO, hEB⟩⟩ |
      ⟨hEl, hnw, ⟨⟨τ, ⟨hτ0, hτ1⟩, hBτ⟩, hBO, hBE⟩⟩
  · have hσ0' : σ ≠ 0 := fun h => hEA (by rw [← hEσ, h]; simp)
    have hσ1' : σ ≠ 1 := fun h => hEΓ (by rw [← hEσ, h]; simp)
    have hτ0' : 0 < τ := lt_of_le_of_ne hτ0 (fun h => hEO (by rw [← hEτ, ← h]; simp))
    have hv : E -ᵥ O = τ • (B -ᵥ O) := by rw [← hEτ, AffineMap.lineMap_vsub_left]
    have hBk : B -ᵥ O = τ⁻¹ • (E -ᵥ O) := by
      rw [hv, smul_smul, inv_mul_cancel₀ hτ0'.ne', one_smul]
    exact c03_core O A B Γ E r σ τ⁻¹ hr hA hB hΓ hAΓ hBA hBΓ hEσ hσ0' hσ1' (inv_pos.2 hτ0') hBk
  · obtain ⟨σ, hEσ⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hEl
    have hσ0' : σ ≠ 0 := fun h => hnw (by rw [← hEσ, h]; simp [wbtw_self_left])
    have hσ1' : σ ≠ 1 := fun h => hnw (by rw [← hEσ, h]; simp [wbtw_self_right])
    have hτ0' : 0 < τ := lt_of_le_of_ne hτ0 (fun h => hBO (by rw [← hBτ, ← h]; simp))
    have hBk : B -ᵥ O = τ • (E -ᵥ O) := by rw [← hBτ, AffineMap.lineMap_vsub_left]
    exact c03_core O A B Γ E r σ τ hr hA hB hΓ hAΓ hBA hBΓ hEσ hσ0' hσ1' hτ0' hBk

theorem c04_true : c04 := by
  intro A B Γ Δ E Z hT1 hT2 hA hΓZ
  obtain ⟨hA1, hB1, hΓ1, hli1⟩ := hT1
  obtain ⟨hΔ1, hE1, hZ1, hli2⟩ := hT2
  have i1 := indP_of_li hli1
  have i2 := indP_of_li hli2
  have L1 := law_sines hA1 hB1 hΓ1 i1
  have L2 := law_sines hΔ1 hE1 hZ1 i2
  have hsZ : Real.sin (sang Δ Z E) = Real.sin (sang A Γ B) := by
    rcases hΓZ with h | h
    · rw [h]
    · rw [show sang Δ Z E = π - sang A Γ B by linarith, Real.sin_pi_sub]
  rw [← hA, hsZ] at L2
  have pA : 0 < Real.sin (sang B A Γ) := sin_sang_pos i1.s12
  have pBΓ : 0 < Real.sin (arc B Γ) := sin_arc_pos i1.s12.s23
  have pEZ : 0 < Real.sin (arc E Z) := sin_arc_pos i2.s12.s23
  rw [div_eq_div_iff pBΓ.ne' pEZ.ne']
  apply mul_left_cancel₀ pA.ne'
  linear_combination Real.sin (arc E Z) * L1 - Real.sin (arc B Γ) * L2

theorem c05_true : c05 := by
  intro A B Γ Δ E Z hT1 hT2 hA hr
  obtain ⟨hA1, hB1, hΓ1, hli1⟩ := hT1
  obtain ⟨hΔ1, hE1, hZ1, hli2⟩ := hT2
  have i1 := indP_of_li hli1
  have i2 := indP_of_li hli2
  have L1 := law_sines hA1 hB1 hΓ1 i1
  have L2 := law_sines hΔ1 hE1 hZ1 i2
  rw [← hA] at L2
  have pBΓ : 0 < Real.sin (arc B Γ) := sin_arc_pos i1.s12.s23
  have pEZ : 0 < Real.sin (arc E Z) := sin_arc_pos i2.s12.s23
  rw [div_eq_div_iff pBΓ.ne' pEZ.ne'] at hr
  have key : (Real.sin (sang A Γ B) - Real.sin (sang Δ Z E)) * (Real.sin (arc B Γ) * Real.sin (arc E Z)) = 0 := by
    linear_combination (-Real.sin (arc E Z)) * L1 + Real.sin (arc B Γ) * L2 + Real.sin (sang B A Γ) * hr
  have hs : Real.sin (sang A Γ B) = Real.sin (sang Δ Z E) := by
    have := (mul_eq_zero.1 key).resolve_right (mul_pos pBΓ pEZ).ne'
    linarith
  exact sin_inj (angle_nonneg _ _) (angle_le_pi _ _) (angle_nonneg _ _) (angle_le_pi _ _) hs

theorem c19_true : c19 := by
  intro k p q hk hp hq hqk hpk
  show 2 * π * ‖tang k p‖ < 2 * π * ‖tang k q‖
  have h1 := tang_norm_sq k p hk hp
  have h2 := tang_norm_sq k q hk hq
  rw [hqk] at h2
  have hq1 : ‖tang k q‖ = 1 := by
    have := norm_nonneg (tang k q); nlinarith
  have hp1 : ‖tang k p‖ < 1 := by
    have := norm_nonneg (tang k p)
    have : 0 < ⟪k, p⟫ ^ 2 := by positivity
    nlinarith
  rw [hq1]
  exact mul_lt_mul_of_pos_left hp1 (by positivity)

theorem c21_true : c21 := by
  intro k z hk hz hs0 hs1
  have hc2 : arcticH k z ^ 2 = 1 - ⟪k, z⟫ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc0 : 0 ≤ arcticH k z := Real.sqrt_nonneg _
  have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  have hkk : ⟪k, k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hk]; norm_num
  have hvn : ‖tang k z‖ = arcticH k z := by
    rw [norm_tang _ _ hk hz]; rfl
  set s := ⟪k, z⟫ with hs
  set c := arcticH k z with hcdef
  constructor
  · intro p hp hpk x hx hxk
    have hw2 := tang_norm_sq k x hk hx
    have hzx : ⟪z, x⟫ = ⟪tang k z, tang k x⟫ + s * ⟪k, x⟫ := by
      rw [tang_inner _ _ _ hk]; ring
    have hlow : -(‖tang k z‖ * ‖tang k x‖) ≤ ⟪tang k z, tang k x⟫ :=
      (abs_le.1 (abs_real_inner_le_norm _ _)).1
    rw [hzx]; rw [hvn] at hlow
    have hN0 := norm_nonneg (tang k x)
    have hhc : c < ⟪k, x⟫ := by rw [hxk]; exact hpk
    have hNs : ‖tang k x‖ < s := by nlinarith
    nlinarith [mul_pos hs0 (sub_pos.2 hhc), mul_nonneg hc0 (sub_nonneg.2 hNs.le)]
  · intro p hp hl hu
    set h := ⟪k, p⟫ with hh
    have hc : 0 < c := by linarith
    have hh1 : h ^ 2 < 1 := by nlinarith
    set N := √(1 - h ^ 2) with hNdef
    have hN2 : N ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by linarith)
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hNs : s < N := by nlinarith
    have hNp : 0 < N := by linarith
    have e1 : ⟪k, tang k z⟫ = 0 := inner_tang k z hk
    have e4 : ⟪tang k z, k⟫ = 0 := by rw [real_inner_comm]; exact e1
    have e2 : ⟪tang k z, tang k z⟫ = c ^ 2 := by rw [real_inner_self_eq_norm_sq, hvn]
    have ezk : ⟪z, k⟫ = s := real_inner_comm k z
    have e3 : ⟪z, tang k z⟫ = c ^ 2 := by
      rw [hc2]; simp only [tang, inner_sub_right, real_inner_smul_right, hzz, ezk]; ring
    have comp : ∀ b : ℝ, ⟪h • k + b • tang k z, h • k + b • tang k z⟫ = h ^ 2 + b ^ 2 * c ^ 2 ∧
        ⟪k, h • k + b • tang k z⟫ = h ∧ ⟪z, h • k + b • tang k z⟫ = h * s + b * c ^ 2 := by
      intro b
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, e1, e2, e3,
          e4, hkk, ezk] <;> ring
    have hb2 : ∀ b : ℝ, b ^ 2 = (N / c) ^ 2 → ‖h • k + b • tang k z‖ = 1 := by
      intro b hb
      have h3 : ‖h • k + b • tang k z‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, (comp b).1, hb, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hc.ne')]
        linarith
      have := norm_nonneg (h • k + b • tang k z)
      nlinarith
    have hNc : N / c * c ^ 2 = N * c := by field_simp
    refine ⟨⟨h • k + (N / c) • tang k z, hb2 _ rfl, (comp _).2.1, ?_⟩,
      ⟨h • k + (-(N / c)) • tang k z, hb2 _ (by ring), (comp _).2.1, ?_⟩⟩
    · rw [(comp _).2.2, hNc]
      rcases le_or_gt 0 h with h0 | h0
      · nlinarith [mul_pos hNp hc, mul_nonneg h0 hs0.le]
      · nlinarith [mul_pos hNp (show 0 < c + h by linarith), mul_pos (show 0 < -h by linarith) (sub_pos.2 hNs)]
    · rw [(comp _).2.2, neg_mul, hNc]
      rcases le_or_gt h 0 with h0 | h0
      · nlinarith [mul_pos hNp hc, mul_nonpos_of_nonpos_of_nonneg h0 hs0.le]
      · nlinarith [mul_pos hNp (show 0 < c - h by linarith), mul_pos h0 (sub_pos.2 hNs)]

theorem c25_true : c25 := by
  intro T U S V R hTU hST h1 h2 hM hR
  rw [EuclideanGeometry.angle, ← inner_eq_zero_iff_angle_eq_pi_div_two] at h1 h2
  simp only [vsub_eq_sub] at h1 h2
  obtain ⟨⟨l, ⟨hl0, hl1⟩, hl⟩, hMS, hMV⟩ := hM
  have hl0' : l ≠ 0 := by
    rintro rfl; apply hMS; rw [← hl]; simp
  have e : l • (V - S) = (1 / 2 : ℝ) • (T + U) - S := by
    have := hl
    rw [AffineMap.lineMap_apply, midpoint_eq_smul_add] at this
    simp only [vsub_eq_sub, vadd_eq_add, invOf_eq_inv] at this
    linear_combination (norm := module) this
  have eVS : V - S = (1 / l) • ((1 / 2 : ℝ) • (T + U) - S) := by
    rw [← e, smul_smul, one_div, inv_mul_cancel₀ hl0', one_smul]
  have eV : V - U = (S - T) - (U - T) + (1 / l) • ((1 / 2 : ℝ) • (U - T) - (S - T)) := by
    linear_combination (norm := module) eVS
  have hb : ⟪U - T, S - T⟫ = 0 := by rw [real_inner_comm]; exact h1
  have hi : ⟪T - U, V - U⟫ = ‖U - T‖ ^ 2 * (1 - (1 / l) * (1 / 2)) := by
    rw [eV, show T - U = -(U - T) by abel]
    generalize S - T = a at hb ⊢
    generalize U - T = b at hb ⊢
    simp only [inner_neg_left, inner_add_right, inner_sub_right, real_inner_smul_right, hb,
      real_inner_self_eq_norm_sq]
    ring
  have hl2 : (1 : ℝ) / l = 2 := by
    have h3 : ‖U - T‖ ^ 2 * (1 - (1 / l) * (1 / 2)) = 0 := by rw [← hi]; exact h2
    have hn : ‖U - T‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hTU.symm))
    have := (mul_eq_zero.1 h3).resolve_left hn
    linarith
  have hUV : U - V = S - T := by
    rw [hl2] at eV
    linear_combination (norm := module) (-1 : ℝ) • eV
  have d1 : dist U V = dist T S := by
    rw [dist_eq_norm, hUV, dist_eq_norm, norm_sub_rev]
  refine ⟨d1, ?_⟩
  have := hR.wbtw.dist_add_dist
  rw [d1]; linarith

end OldestOpen.Listed.r4u08
