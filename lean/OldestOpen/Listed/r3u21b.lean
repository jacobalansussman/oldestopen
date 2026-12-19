import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u21, half b: Apollonius, *Conics* Book IV, Props. 1-25

Conventions (beyond the shared rules):
* The plane is `Pt` of `OldestOpen.Euclid.Basic`. A section of a cone is taken by its symptoma (Book I, 11-13 and
  52-60, where Apollonius shows that the sections of a cone are exactly the curves with these properties): in
  suitable oblique coordinates along a diameter and its ordinates it is a parabola, an ellipse, or one branch of a
  hyperbola. So a section is `Hb.Sec f k`, the image under an affine bijection `f` of the standard curve of kind `k`
  (`par`: `y² = x`; `ell`: `x² + y² = 1`; `hyp`: `x² - y² = 1, x > 0`). A circle is a particular `ell`. The
  opposite sections of a hyperbola `Sec f .hyp` are it and `Sec f .hyn` (`x² - y² = 1, x < 0`); since `f` is any
  affine bijection, either branch may play either role.
* The inside of a section (the region on its concave side) is the image of the standard open region (`Hb.Ins`). A
  line touches a section (Book I, def.: it meets it and, produced, does not cut it) when it meets the section and
  no point of it lies inside (`Hb.Touch f k D A`: the line through `D` and the point of contact `A`). A point is
  outside a section when it is neither on it nor inside it; "between the opposite sections" means outside both.
* The asymptotes of `Sec f .hyp` are the images of `y = x` and `y = -x`; `Hb.OnAsym f s D` (`s = ±1`) says `D` is
  on the image of `y = s x`, `Hb.ParAsym f s P R` that `P ≠ R` and the line `PR` is parallel to it. "Within the
  angle of the asymptotes" (containing the section `x > 0`) is `|y| < x`; "the adjacent angle" is `|x| < |y|`; for
  opposite sections "within the angle" is `|y| < |x|`.
* `Hb.Ln P R` is the line through `P` and `R`. "E, C enclose B" (on the hyperbola) is read along the branch, which
  `y` parametrises monotonically: `y(B)` lies strictly between `y(E)` and `y(C)`.
* Points named as on a line "from D" in the order D, E, C are given with `Sbtw`; a segment "laid down equal in a
  straight line" is `Sbtw ℝ D E Z ∧ dist E Z = dist D E`.
* "Meets the curve" for the line from the point of contact means at a further point (not the point of contact).
* Where the hyperbola admits several positions of the point, and the enunciation is general while the proof treats
  one position (IV.1, IV.6, IV.22), the statement takes the position the proof uses (see the notes).
-/

namespace OldestOpen.Listed.r3u21

open OldestOpen.Euclid

namespace Hb

/-- Kinds of standard section: parabola, ellipse (circle included), the two branches of a hyperbola. -/
inductive Kind | par | ell | hyp | hyn
  deriving DecidableEq

/-- The quadratic whose zero set is the standard section; it is negative inside. -/
def Q : Kind → Pt → ℝ
  | .par, p => p 1 ^ 2 - p 0
  | .ell, p => p 0 ^ 2 + p 1 ^ 2 - 1
  | .hyp, p => p 1 ^ 2 - p 0 ^ 2 + 1
  | .hyn, p => p 1 ^ 2 - p 0 ^ 2 + 1

/-- Which branch. -/
def Side : Kind → Pt → Prop
  | .hyp, p => 0 < p 0
  | .hyn, p => p 0 < 0
  | _, _ => True

/-- The section of kind `k` placed by the affine bijection `f`. -/
def Sec (f : Pt ≃ᵃ[ℝ] Pt) (k : Kind) : Set Pt := {X | Q k (f.symm X) = 0 ∧ Side k (f.symm X)}

/-- Its inside. -/
def Ins (f : Pt ≃ᵃ[ℝ] Pt) (k : Kind) : Set Pt := {X | Q k (f.symm X) < 0 ∧ Side k (f.symm X)}

/-- The straight line through `P` and `R`. -/
def Ln (P R : Pt) : Set Pt := {X | ∃ t : ℝ, X = P + t • (R - P)}

/-- The line `DA` touches the section at `A`. -/
def Touch (f : Pt ≃ᵃ[ℝ] Pt) (k : Kind) (D A : Pt) : Prop :=
  A ∈ Sec f k ∧ D ≠ A ∧ ∀ X ∈ Ln D A, X ∉ Ins f k

/-- `D` is outside the section. -/
def Outside (f : Pt ≃ᵃ[ℝ] Pt) (k : Kind) (D : Pt) : Prop := D ∉ Sec f k ∧ D ∉ Ins f k

/-- `D` is between the opposite sections `Sec f .hyp`, `Sec f .hyn`. -/
def Between (f : Pt ≃ᵃ[ℝ] Pt) (D : Pt) : Prop := Outside f .hyp D ∧ Outside f .hyn D

/-- `D` is within the angle of the asymptotes containing `Sec f .hyp`. -/
def InAngle (f : Pt ≃ᵃ[ℝ] Pt) (D : Pt) : Prop := |(f.symm D) 1| < (f.symm D) 0

/-- `D` is within the (vertical) angles of the asymptotes containing the opposite sections. -/
def InAngles (f : Pt ≃ᵃ[ℝ] Pt) (D : Pt) : Prop := |(f.symm D) 1| < |(f.symm D) 0|

/-- `D` is in an angle adjacent to the angle of the asymptotes. -/
def Adj (f : Pt ≃ᵃ[ℝ] Pt) (D : Pt) : Prop := |(f.symm D) 0| < |(f.symm D) 1|

/-- `D` lies on the asymptote `y = s x` (`s = ±1`). -/
def OnAsym (f : Pt ≃ᵃ[ℝ] Pt) (s : ℝ) (D : Pt) : Prop := (f.symm D) 1 = s * (f.symm D) 0

/-- The line `PR` is parallel to the asymptote `y = s x`. -/
def ParAsym (f : Pt ≃ᵃ[ℝ] Pt) (s : ℝ) (P R : Pt) : Prop :=
  P ≠ R ∧ (f.symm R - f.symm P) 1 = s * (f.symm R - f.symm P) 0

/-- On the hyperbola, `E` and `C` enclose `B`. -/
def Encl (f : Pt ≃ᵃ[ℝ] Pt) (E C B : Pt) : Prop :=
  ((f.symm E) 1 < (f.symm B) 1 ∧ (f.symm B) 1 < (f.symm C) 1) ∨
    ((f.symm C) 1 < (f.symm B) 1 ∧ (f.symm B) 1 < (f.symm E) 1)

/-- The intersections `E, C` of one line enclose the intersections `E', C'` of the other. -/
def Encl2 (f : Pt ≃ᵃ[ℝ] Pt) (E C E' C' : Pt) : Prop := Encl f E C E' ∧ Encl f E C C'

/-! ### Proof devices: polarity -/

/-- The polar form of `Q`. -/
noncomputable def Pol : Kind → Pt → Pt → ℝ
  | .par, d, x => d 1 * x 1 - (d 0 + x 0) / 2
  | .ell, d, x => d 0 * x 0 + d 1 * x 1 - 1
  | .hyp, d, x => d 1 * x 1 - d 0 * x 0 + 1
  | .hyn, d, x => d 1 * x 1 - d 0 * x 0 + 1

/-- The quadratic part of `Q`. -/
def Aq : Kind → Pt → ℝ
  | .par, w => w 1 ^ 2
  | .ell, w => w 0 ^ 2 + w 1 ^ 2
  | .hyp, w => w 1 ^ 2 - w 0 ^ 2
  | .hyn, w => w 1 ^ 2 - w 0 ^ 2

theorem cA (p r : Pt) (t : ℝ) (i : Fin 2) : (p + t • (r - p)) i = p i + t * (r i - p i) := by
  simp

theorem QL (k : Kind) (p r : Pt) (t : ℝ) :
    Q k (p + t • (r - p)) = (1 - t) ^ 2 * Q k p + 2 * t * (1 - t) * Pol k p r + t ^ 2 * Q k r := by
  cases k <;> simp only [Q, Pol, cA] <;> ring

theorem PL (k : Kind) (d p r : Pt) (t : ℝ) :
    Pol k d (p + t • (r - p)) = (1 - t) * Pol k d p + t * Pol k d r := by
  cases k <;> simp only [Pol, cA] <;> ring

theorem Psymm (k : Kind) (d x : Pt) : Pol k d x = Pol k x d := by
  cases k <;> simp only [Pol] <;> ring

theorem Pself (k : Kind) (x : Pt) : Pol k x x = Q k x := by
  cases k <;> simp only [Pol, Q] <;> ring

theorem Aid (k : Kind) (p r : Pt) : Aq k (r - p) = Q k p - 2 * Pol k p r + Q k r := by
  cases k <;> simp [Aq, Q, Pol] <;> ring

theorem Aq_smul (k : Kind) (t : ℝ) (w : Pt) : Aq k (t • w) = t ^ 2 * Aq k w := by
  cases k <;> simp [Aq] <;> ring

theorem Aq_zero (k : Kind) : Aq k 0 = 0 := by
  cases k <;> simp [Aq]

theorem point_root (k : Kind) (p q : Pt) (s : ℝ) :
    Q k (p + s • (q - p)) = Q k p + 2 * (Pol k p q - Q k p) * s + Aq k (q - p) * s ^ 2 := by
  rw [QL, Aid]; ring

theorem gl (g : Pt ≃ᵃ[ℝ] Pt) (P R : Pt) (t : ℝ) : g (P + t • (R - P)) = g P + t • (g R - g P) := by
  have h := g.toAffineMap.apply_lineMap P R t
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, AffineEquiv.coe_toAffineMap] at h
  rw [add_comm, h, add_comm]

theorem pt_ne {x y : Pt} (h : x ≠ y) : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
  by_contra h'
  push Not at h'
  apply h
  ext i
  fin_cases i <;> simp [h'.1, h'.2]

/-! ### Betweenness and ratios -/

theorem sbtw_param {X Y Z : Pt} (h : Sbtw ℝ X Y Z) : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ Y = X + a • (Z - X) := by
  obtain ⟨⟨a, ⟨h0, h1⟩, hY⟩, hYX, hYZ⟩ := h
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hY
  refine ⟨a, lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_, by rw [← hY, add_comm]⟩
  · rintro rfl; apply hYX; rw [← hY]; simp
  · rintro rfl; apply hYZ; rw [← hY]; simp

theorem sbtw_far {X Y Z : Pt} (h : Sbtw ℝ X Y Z) : ∃ b : ℝ, 1 < b ∧ Z = X + b • (Y - X) := by
  obtain ⟨a, ha0, ha1, hY⟩ := sbtw_param h
  refine ⟨1 / a, by rw [lt_div_iff₀ ha0]; linarith, ?_⟩
  rw [hY, show X + a • (Z - X) - X = a • (Z - X) by abel, smul_smul, one_div, inv_mul_cancel₀ ha0.ne',
    one_smul]
  abel

theorem sbtw_mid {X Y Z : Pt} (h : Sbtw ℝ X Y Z) : ∃ t : ℝ, t < 0 ∧ X = Y + t • (Z - Y) := by
  obtain ⟨a, ha0, ha1, hY⟩ := sbtw_param h
  refine ⟨-a / (1 - a), div_neg_of_neg_of_pos (by linarith) (by linarith), ?_⟩
  rw [hY, show Z - (X + a • (Z - X)) = (1 - a) • (Z - X) by module, smul_smul,
    div_mul_cancel₀ _ (by linarith : (1 - a) ≠ 0)]
  module

theorem dist_ln (P V : Pt) (a b : ℝ) : dist (P + a • V) (P + b • V) = |a - b| * ‖V‖ := by
  rw [dist_eq_norm, show P + a • V - (P + b • V) = (a - b) • V by module, norm_smul, Real.norm_eq_abs]

theorem dist_ln0 (P V : Pt) (a : ℝ) : dist (P + a • V) P = |a| * ‖V‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]

theorem dist_ln0' (P V : Pt) (a : ℝ) : dist P (P + a • V) = |a| * ‖V‖ := by
  rw [dist_comm, dist_ln0]

theorem dist_ln1 (P R : Pt) (a : ℝ) : dist (P + a • (R - P)) R = |a - 1| * ‖R - P‖ := by
  rw [dist_eq_norm, show P + a • (R - P) - R = (a - 1) • (R - P) by module, norm_smul, Real.norm_eq_abs]

/-- The ratio `CF : FE = CD : DE` on a line through `D` makes `F` (other than `D`) the harmonic conjugate. -/
theorem ratio_harm {D R E C F : Pt} {t1 t2 τ : ℝ} (hDR : D ≠ R) (h12 : t1 ≠ t2) (hτ0 : τ ≠ 0)
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (hE : E = D + t1 • (R - D)) (hC : C = D + t2 • (R - D))
    (hF : F = D + τ • (R - D)) (h : dist C F / dist F E = dist C D / dist D E) :
    τ * (t1 + t2) = 2 * t1 * t2 := by
  subst hE hC hF
  have hn : 0 < ‖R - D‖ := norm_pos_iff.2 (sub_ne_zero.2 hDR.symm)
  rw [dist_ln, dist_ln, dist_ln0, dist_ln0'] at h
  by_cases hτ1 : τ = t1
  · subst hτ1
    rw [sub_self, abs_zero, zero_mul, div_zero] at h
    have : 0 < |t2| * ‖R - D‖ / (|τ| * ‖R - D‖) := by positivity
    linarith
  rw [div_eq_div_iff (mul_ne_zero (abs_ne_zero.2 (sub_ne_zero.2 hτ1)) hn.ne')
    (mul_ne_zero (abs_ne_zero.2 ht1) hn.ne')] at h
  have h' : |t2 - τ| * |t1| = |t2| * |τ - t1| := by
    have e : (|t2 - τ| * |t1| - |t2| * |τ - t1|) * (‖R - D‖ * ‖R - D‖) = 0 := by linear_combination h
    rcases mul_eq_zero.1 e with e | e
    · linarith
    · nlinarith
  have h'' : (t2 - τ) ^ 2 * t1 ^ 2 = t2 ^ 2 * (τ - t1) ^ 2 := by
    have := congrArg (fun x => x ^ 2) h'
    simp only [mul_pow, sq_abs] at this
    exact this
  have e : (2 * t1 * t2 - τ * (t1 + t2)) * (τ * (t2 - t1)) = 0 := by linear_combination h''
  rcases mul_eq_zero.1 e with e | e
  · linarith
  · exfalso
    rcases mul_eq_zero.1 e with e | e
    · exact hτ0 e
    · exact h12 (by linarith)

/-! ### Polars -/

/-- Two points on a line through `D` on the curve: the harmonic conjugate lies on the polar of `D`. -/
theorem harm {g : Pt ≃ᵃ[ℝ] Pt} {k : Kind} {D R : Pt} {t1 t2 τ : ℝ} (ht : t1 ≠ t2)
    (h1 : Q k (g (D + t1 • (R - D))) = 0) (h2 : Q k (g (D + t2 • (R - D))) = 0)
    (hτ : τ * (t1 + t2) = 2 * t1 * t2) :
    Pol k (g D) (g (D + τ • (R - D))) = 0 ∧
      Q k (g (D + τ • (R - D))) * (t1 * t2) = Q k (g D) * ((τ - t1) * (τ - t2)) ∧
      Q k (g D) = Aq k (g R - g D) * t1 * t2 := by
  rw [gl, QL] at h1 h2
  simp only [gl]
  rw [PL, QL, Aid, Pself]
  have e : (t1 - t2) * (2 * (Pol k (g D) (g R) - Q k (g D)) +
      (Q k (g D) - 2 * Pol k (g D) (g R) + Q k (g R)) * (t1 + t2)) = 0 := by
    linear_combination h1 - h2
  have h3 := (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 ht)
  have h4 : Q k (g D) - (Q k (g D) - 2 * Pol k (g D) (g R) + Q k (g R)) * t1 * t2 = 0 := by
    linear_combination h1 - t1 * h3
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h4 + (τ / 2) * h3 - ((Q k (g D) - 2 * Pol k (g D) (g R) + Q k (g R)) / 2) * hτ
  · linear_combination (t1 * t2 - (τ - t1) * (τ - t2)) * h4 + τ * t1 * t2 * h3
  · linear_combination h4

theorem touch_of_polar {f : Pt ≃ᵃ[ℝ] Pt} {k : Kind} {D A : Pt} (hA : A ∈ Sec f k)
    (hP : Pol k (f.symm D) (f.symm A) = 0) (hD : 0 < Q k (f.symm D)) : Touch f k D A := by
  refine ⟨hA, ?_, ?_⟩
  · rintro rfl; linarith [hA.1]
  · rintro X ⟨t, rfl⟩ hX
    have h := hX.1
    rw [gl, QL, hP, hA.1] at h
    nlinarith [sq_nonneg (1 - t)]

theorem exists_small (P q w : ℝ) (hP : P ≠ 0) :
    ∃ t : ℝ, 2 * t * (1 - t) * P + t ^ 2 * q < 0 ∧ |t * w| < 1 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + |2 * P - q| := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 1 + |P| * |w| := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; linarith [abs_nonneg (2 * P - q)]
  have hN1 : 1 ≤ N := by rw [hN]; nlinarith [abs_nonneg P, abs_nonneg w]
  have hMN : 0 < M * N := by positivity
  refine ⟨-P / (M * N), ?_, ?_⟩
  · have key : 2 * (-P / (M * N)) * (1 - -P / (M * N)) * P + (-P / (M * N)) ^ 2 * q =
        -(P ^ 2 / (M * N)) * (2 + (2 * P - q) / (M * N)) := by
      field_simp; ring
    rw [key]
    have h1 : |(2 * P - q) / (M * N)| < 1 := by
      rw [abs_div, abs_of_pos hMN, div_lt_one hMN]
      have : |2 * P - q| < M := by rw [hM]; linarith
      nlinarith
    have h2 := (abs_lt.1 h1).1
    have h3 : 0 < P ^ 2 / (M * N) := by positivity
    nlinarith
  · rw [abs_mul, abs_div, abs_neg, abs_of_pos hMN, div_mul_eq_mul_div, div_lt_one hMN]
    have : |P| * |w| < N := by rw [hN]; linarith
    nlinarith

/-- The tangent at `B` passes through the pole: `D` lies on the polar of `B`. -/
theorem polar_of_touch {f : Pt ≃ᵃ[ℝ] Pt} {k : Kind} {D B : Pt} (h : Touch f k D B) :
    Pol k (f.symm D) (f.symm B) = 0 := by
  obtain ⟨⟨hB, hS⟩, -, hL⟩ := h
  by_contra hP
  rw [Psymm] at hP
  obtain ⟨t, ht1, ht2⟩ := exists_small (Pol k (f.symm B) (f.symm D)) (Q k (f.symm D))
    ((f.symm D) 0 - (f.symm B) 0) hP
  apply hL (B + t • (D - B)) ⟨1 - t, by module⟩
  refine ⟨?_, ?_⟩
  · rw [gl, QL, hB]; linarith
  · rw [gl]
    have hw := abs_lt.1 ht2
    cases k with
    | par => trivial
    | ell => trivial
    | hyp =>
      simp only [Side, cA] at hS ⊢
      simp only [Q] at hB
      have : 1 ≤ (f.symm B) 0 := by nlinarith [sq_nonneg ((f.symm B) 1)]
      nlinarith
    | hyn =>
      simp only [Side, cA] at hS ⊢
      simp only [Q] at hB
      have : (f.symm B) 0 ≤ -1 := by nlinarith [sq_nonneg ((f.symm B) 1)]
      nlinarith

theorem pos_form (b0 b1 u0 u1 : ℝ) (hb0 : 0 < b0) (hq : b1 ^ 2 - b0 ^ 2 + 1 = 0) (hu : u0 ≠ 0 ∨ u1 ≠ 0) :
    0 < b0 * (u0 ^ 2 + u1 ^ 2) - 2 * b1 * u0 * u1 := by
  have hu2 : 0 < u0 ^ 2 + u1 ^ 2 := by
    rcases hu with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg u1]
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg u0]
  rcases le_total 0 b1 with h | h
  · have hlt : b1 < b0 := by nlinarith
    nlinarith [mul_pos (sub_pos.2 hlt) hu2, mul_nonneg h (sq_nonneg (u0 - u1))]
  · have hlt : -b1 < b0 := by nlinarith
    nlinarith [mul_pos (sub_pos.2 hlt) hu2, mul_nonneg (neg_nonneg.2 h) (sq_nonneg (u0 + u1))]

theorem second_Q (k : Kind) {b p : Pt} (hb : Q k b = 0) (hα : Aq k (p - b) ≠ 0) :
    Q k (b + (-2 * Pol k b p / Aq k (p - b)) • (p - b)) = 0 := by
  rw [QL, hb]
  have hA := Aid k b p
  rw [hb] at hA
  have hQp : Q k p = Aq k (p - b) + 2 * Pol k b p := by linarith
  rw [hQp]
  field_simp
  ring

theorem key_hyp {b p : Pt} (hb : Q .hyp b = 0) (hα : Aq .hyp (p - b) ≠ 0) :
    (b + (-2 * Pol .hyp b p / Aq .hyp (p - b)) • (p - b)) 0 * Aq .hyp (p - b) =
      b 0 * ((p 0 - b 0) ^ 2 + (p 1 - b 1) ^ 2) - 2 * b 1 * (p 0 - b 0) * (p 1 - b 1) := by
  rw [cA]
  have hs : (-2 * Pol .hyp b p / Aq .hyp (p - b)) * Aq .hyp (p - b) = -2 * Pol .hyp b p :=
    div_mul_cancel₀ _ hα
  calc (b 0 + (-2 * Pol .hyp b p / Aq .hyp (p - b)) * (p 0 - b 0)) * Aq .hyp (p - b)
      = b 0 * Aq .hyp (p - b) + (p 0 - b 0) * ((-2 * Pol .hyp b p / Aq .hyp (p - b)) * Aq .hyp (p - b)) := by
        ring
    _ = b 0 * Aq .hyp (p - b) + (p 0 - b 0) * (-2 * Pol .hyp b p) := by rw [hs]
    _ = _ := by
        simp only [Aq, Pol, Q, PiLp.sub_apply] at hb ⊢
        linear_combination (-2 * (p 0 - b 0)) * hb

theorem uv_ne {b p : Pt} (h : b ≠ p) : p 0 - b 0 ≠ 0 ∨ p 1 - b 1 ≠ 0 := by
  rcases pt_ne h with h | h
  · exact Or.inl (sub_ne_zero.2 (Ne.symm h))
  · exact Or.inr (sub_ne_zero.2 (Ne.symm h))

theorem side_T1 (k : Kind) {b p : Pt} (hb : Q k b = 0) (hs : Side k b) (hα : 0 < Aq k (p - b)) :
    Side k (b + (-2 * Pol k b p / Aq k (p - b)) • (p - b)) := by
  have hbp : b ≠ p := by intro h; rw [h, sub_self, Aq_zero] at hα; exact lt_irrefl _ hα
  cases k with
  | par => trivial
  | ell => trivial
  | hyp =>
    have key := key_hyp hb hα.ne'
    have hq : b 1 ^ 2 - b 0 ^ 2 + 1 = 0 := hb
    have := pos_form (b 0) (b 1) _ _ hs hq (uv_ne hbp)
    show 0 < _
    by_contra h
    push Not at h
    nlinarith
  | hyn =>
    have key := key_hyp (b := b) (p := p) hb hα.ne'
    have hq : (-b 1) ^ 2 - (-b 0) ^ 2 + 1 = 0 := by have : b 1 ^ 2 - b 0 ^ 2 + 1 = 0 := hb; linarith
    have hs' : 0 < -b 0 := by have : b 0 < 0 := hs; linarith
    have := pos_form (-b 0) (-b 1) _ _ hs' hq (uv_ne hbp)
    show _ < 0
    by_contra h
    push Not at h
    have hα' : 0 < Aq .hyp (p - b) := hα
    have h' : 0 ≤ (b + (-2 * Pol .hyp b p / Aq .hyp (p - b)) • (p - b)) 0 := h
    nlinarith

/-- From the point of contact `B` and a further point `P` (inside) of the polar of `D`: the second point of contact. -/
theorem famT1 {f : Pt ≃ᵃ[ℝ] Pt} {k : Kind} {D B P : Pt} (hB : B ∈ Sec f k)
    (hPB : Pol k (f.symm D) (f.symm B) = 0) (hPP : Pol k (f.symm D) (f.symm P) = 0)
    (hQP : Q k (f.symm P) < 0) (hQD : 0 < Q k (f.symm D)) (hα : 0 < Aq k (f.symm P - f.symm B)) :
    ∃ A, A ∈ Sec f k ∧ A ≠ B ∧ A ∈ Ln B P ∧ Touch f k D A := by
  obtain ⟨hQb, hSb⟩ := hB
  have hne : P ≠ B := by intro h; rw [h] at hQP; linarith
  have hpp : Pol k (f.symm B) (f.symm P) ≠ 0 := by
    have := Aid k (f.symm B) (f.symm P); intro h0; rw [h0, hQb] at this; linarith
  have hmem : B + (-2 * Pol k (f.symm B) (f.symm P) / Aq k (f.symm P - f.symm B)) • (P - B) ∈ Sec f k := by
    rw [Sec, Set.mem_setOf_eq, gl]
    exact ⟨second_Q k hQb hα.ne', side_T1 k hQb hSb hα⟩
  refine ⟨_, hmem, ?_, ⟨_, rfl⟩, touch_of_polar hmem (by rw [gl, PL, hPB, hPP]; ring) hQD⟩
  intro h
  have h2 : (-2 * Pol k (f.symm B) (f.symm P) / Aq k (f.symm P - f.symm B)) • (P - B) = 0 := by
    calc _ = (B + (-2 * Pol k (f.symm B) (f.symm P) / Aq k (f.symm P - f.symm B)) • (P - B)) - B := by abel
      _ = 0 := by rw [h, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (div_ne_zero (mul_ne_zero (by norm_num) hpp) hα.ne')
  · exact hne (sub_eq_zero.1 h3)

/-- As `famT1`, the polar meeting the opposite branch. -/
theorem famT1neg {f : Pt ≃ᵃ[ℝ] Pt} {D B P : Pt} (hB : B ∈ Sec f .hyp)
    (hPB : Pol .hyp (f.symm D) (f.symm B) = 0) (hPP : Pol .hyp (f.symm D) (f.symm P) = 0)
    (hQD : 0 < Q .hyp (f.symm D)) (hα : Aq .hyp (f.symm P - f.symm B) < 0) :
    ∃ A, A ∈ Sec f .hyn ∧ A ∈ Ln B P ∧ Touch f .hyn D A := by
  obtain ⟨hQb, hSb⟩ := hB
  have hbp : f.symm B ≠ f.symm P := by
    intro h; rw [h, sub_self, Aq_zero] at hα; exact lt_irrefl _ hα
  have hmem : B + (-2 * Pol .hyp (f.symm B) (f.symm P) / Aq .hyp (f.symm P - f.symm B)) • (P - B) ∈
      Sec f .hyn := by
    rw [Sec, Set.mem_setOf_eq, gl]
    refine ⟨second_Q .hyp hQb hα.ne, ?_⟩
    have key := key_hyp hQb hα.ne
    have hq : (f.symm B) 1 ^ 2 - (f.symm B) 0 ^ 2 + 1 = 0 := hQb
    have := pos_form _ _ _ _ hSb hq (uv_ne hbp)
    show _ < 0
    by_contra h
    push Not at h
    nlinarith
  exact ⟨_, hmem, ⟨_, rfl⟩, touch_of_polar hmem
    (by show Pol .hyp _ _ = 0; rw [gl, PL, hPB, hPP]; ring) hQD⟩

theorem quad_root {α γ c r s : ℝ} (hα : α ≠ 0) (hr : r ^ 2 = γ ^ 2 - α * c)
    (hs : s = (-γ + r) / α ∨ s = (-γ - r) / α) : c + 2 * γ * s + α * s ^ 2 = 0 := by
  have e : α * (c + 2 * γ * s + α * s ^ 2) = 0 := by
    rcases hs with hs | hs
    · have ht : α * s = -γ + r := by rw [hs]; field_simp
      calc α * (c + 2 * γ * s + α * s ^ 2) = α * c + 2 * γ * (α * s) + (α * s) ^ 2 := by ring
        _ = α * c + 2 * γ * (-γ + r) + (-γ + r) ^ 2 := by rw [ht]
        _ = 0 := by linear_combination hr
    · have ht : α * s = -γ - r := by rw [hs]; field_simp
      calc α * (c + 2 * γ * s + α * s ^ 2) = α * c + 2 * γ * (α * s) + (α * s) ^ 2 := by ring
        _ = α * c + 2 * γ * (-γ - r) + (-γ - r) ^ 2 := by rw [ht]
        _ = 0 := by linear_combination hr
  exact (mul_eq_zero.1 e).resolve_left hα

/-- Two points `P`, `P'` of the polar of `D`, `P` inside, the polar crossing the section: two points of contact. -/
theorem famT2 {f : Pt ≃ᵃ[ℝ] Pt} {k : Kind} {D P P' : Pt} (hP : Pol k (f.symm D) (f.symm P) = 0)
    (hP' : Pol k (f.symm D) (f.symm P') = 0) (hQP : Q k (f.symm P) < 0) (hQD : 0 < Q k (f.symm D))
    (hα : 0 < Aq k (f.symm P' - f.symm P))
    (hS : ∀ x : Pt, Q k x = 0 → Pol k (f.symm D) x = 0 → Side k x) :
    ∃ A A', A ≠ A' ∧ A ∈ Sec f k ∧ A' ∈ Sec f k ∧ A ∈ Ln P P' ∧ A' ∈ Ln P P' ∧
      Touch f k D A ∧ Touch f k D A' := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = Pol k (f.symm P) (f.symm P') - Q k (f.symm P) := ⟨_, rfl⟩
  have hdisc : 0 < γ ^ 2 - Aq k (f.symm P' - f.symm P) * Q k (f.symm P) := by
    nlinarith [sq_nonneg γ, mul_pos hα (neg_pos.2 hQP)]
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (γ ^ 2 - Aq k (f.symm P' - f.symm P) * Q k (f.symm P)) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = γ ^ 2 - Aq k (f.symm P' - f.symm P) * Q k (f.symm P) := by rw [hr, Real.sq_sqrt hdisc.le]
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 hdisc
  have mem : ∀ s, (s = (-γ + r) / Aq k (f.symm P' - f.symm P) ∨ s = (-γ - r) / Aq k (f.symm P' - f.symm P)) →
      P + s • (P' - P) ∈ Sec f k ∧ Touch f k D (P + s • (P' - P)) := by
    intro s hs
    have hq : Q k (f.symm (P + s • (P' - P))) = 0 := by
      rw [gl, point_root]
      have := quad_root hα.ne' hr2 hs
      rw [hγ] at this
      linear_combination this
    have hpol : Pol k (f.symm D) (f.symm (P + s • (P' - P))) = 0 := by rw [gl, PL, hP, hP']; ring
    have hmem : P + s • (P' - P) ∈ Sec f k := ⟨hq, hS _ hq hpol⟩
    exact ⟨hmem, touch_of_polar hmem hpol hQD⟩
  obtain ⟨h1, t1⟩ := mem _ (Or.inl rfl)
  obtain ⟨h2, t2⟩ := mem _ (Or.inr rfl)
  refine ⟨_, _, ?_, h1, h2, ⟨_, rfl⟩, ⟨_, rfl⟩, t1, t2⟩
  intro h
  have h' := add_left_cancel h
  rw [← sub_eq_zero, ← sub_smul] at h'
  rcases smul_eq_zero.1 h' with h3 | h3
  · have e : (-γ + r) / Aq k (f.symm P' - f.symm P) - (-γ - r) / Aq k (f.symm P' - f.symm P) =
        2 * r / Aq k (f.symm P' - f.symm P) := by ring
    rw [e] at h3
    exact absurd h3 (by positivity)
  · rw [sub_eq_zero] at h3
    rw [h3, sub_self, Aq_zero] at hα
    exact lt_irrefl _ hα

theorem steep_le (x0 x1 y0 y1 : ℝ) (hx : x1 ^ 2 - x0 ^ 2 + 1 = 0) (hy : y1 ^ 2 - y0 ^ 2 + 1 = 0)
    (hs : 0 < x0 * y0) : (y0 - x0) ^ 2 ≤ (y1 - x1) ^ 2 := by
  have hx' : x1 ^ 2 = x0 ^ 2 - 1 := by linarith
  have hy' : y1 ^ 2 = y0 ^ 2 - 1 := by linarith
  have hxy : x1 * y1 < x0 * y0 := by
    have h1 : (x1 * y1) ^ 2 < (x0 * y0) ^ 2 := by
      calc (x1 * y1) ^ 2 = x1 ^ 2 * y1 ^ 2 := by ring
        _ = (x0 ^ 2 - 1) * (y0 ^ 2 - 1) := by rw [hx', hy']
        _ < (x0 * y0) ^ 2 := by nlinarith [sq_nonneg x1, sq_nonneg y1]
    by_contra h
    push Not at h
    nlinarith
  have k1 : (y0 - x0) ^ 2 * (y0 + x0) ^ 2 = (y1 - x1) ^ 2 * (y1 + x1) ^ 2 := by
    have : (y0 - x0) * (y0 + x0) = (y1 - x1) * (y1 + x1) := by linear_combination hx - hy
    calc _ = ((y0 - x0) * (y0 + x0)) ^ 2 := by ring
      _ = ((y1 - x1) * (y1 + x1)) ^ 2 := by rw [this]
      _ = _ := by ring
  have k2 : (y1 + x1) ^ 2 < (y0 + x0) ^ 2 := by nlinarith
  by_contra h
  push Not at h
  nlinarith [mul_le_mul_of_nonneg_right h.le (sq_nonneg (y1 + x1)),
    mul_lt_mul_of_pos_left k2 (lt_of_le_of_lt (sq_nonneg _) h)]

theorem disc_adj {d p q : Pt} (hp : Pol .hyp d p = 0) (hq : Pol .hyp d q = 0) :
    d 1 ^ 2 * ((Pol .hyp p q - Q .hyp p) ^ 2 - Aq .hyp (q - p) * Q .hyp p) = (q 0 - p 0) ^ 2 * Q .hyp d := by
  simp only [Pol, Q, Aq, PiLp.sub_apply] at *
  linear_combination
    (p 1 * (d 1 * ((p 1 * q 1 - p 0 * q 0 + 1) - (p 1 ^ 2 - p 0 ^ 2 + 1)) +
        (q 0 - p 0) * (d 0 * p 1 - d 1 * p 0)) -
      (p 1 ^ 2 - p 0 ^ 2 + 1) * (d 1 * (q 1 - p 1) + d 0 * (q 0 - p 0))) * hq -
    (p 1 * (d 1 * ((p 1 * q 1 - p 0 * q 0 + 1) - (p 1 ^ 2 - p 0 ^ 2 + 1)) +
        (q 0 - p 0) * (d 0 * p 1 - d 1 * p 0)) -
      (p 1 ^ 2 - p 0 ^ 2 + 1) * (d 1 * (q 1 - p 1) + d 0 * (q 0 - p 0))) * hp -
    (q 0 - p 0) ^ 2 * (d 0 * p 0 - d 1 * p 1 + 1) * hp

theorem qpos_adj {f : Pt ≃ᵃ[ℝ] Pt} {D : Pt} (ha : Adj f D) : 0 < Q .hyp (f.symm D) := by
  have := sq_lt_sq.2 ha
  simp only [Q]
  linarith

theorem aq_pos {k : Kind} {d b p : Pt}
    (hk : k = .par ∨ k = .ell ∨ ((k = .hyp ∨ k = .hyn) ∧ |d 1| < |d 0|))
    (hb : Pol k d b = 0) (hp : Pol k d p = 0) (hne : b ≠ p) : 0 < Aq k (p - b) := by
  have hu := uv_ne hne
  rcases hk with rfl | rfl | ⟨hk, hd⟩
  · simp only [Pol, Aq, PiLp.sub_apply] at hb hp ⊢
    have : p 1 - b 1 ≠ 0 := by
      intro h1
      have e : p 1 = b 1 := by linarith
      rw [e] at hp
      rcases hu with h | h
      · exact h (by linarith)
      · exact h h1
    positivity
  · simp only [Aq, PiLp.sub_apply]
    rcases hu with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (p 1 - b 1)]
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (p 0 - b 0)]
  · have e : d 0 * (p 0 - b 0) = d 1 * (p 1 - b 1) := by
      rcases hk with rfl | rfl <;> simp only [Pol] at hb hp <;> linear_combination hb - hp
    have hA : Aq k (p - b) = (p 1 - b 1) ^ 2 - (p 0 - b 0) ^ 2 := by
      rcases hk with rfl | rfl <;> simp [Aq]
    rw [hA]
    have hd2 : d 1 ^ 2 < d 0 ^ 2 := sq_lt_sq.2 hd
    have hd0 : d 0 ≠ 0 := by intro h0; rw [h0] at hd2; nlinarith [sq_nonneg (d 1)]
    have hu1 : p 1 - b 1 ≠ 0 := by
      intro h1
      rw [h1, mul_zero] at e
      have := (mul_eq_zero.1 e).resolve_left hd0
      rcases hu with h | h
      · exact h this
      · exact h h1
    have hsq := pow_pos (abs_pos.2 hu1) 2
    rw [sq_abs] at hsq
    have e2 : d 0 ^ 2 * (p 0 - b 0) ^ 2 = d 1 ^ 2 * (p 1 - b 1) ^ 2 := by rw [← mul_pow, ← mul_pow, e]
    have h3 : 0 < d 0 ^ 2 * ((p 1 - b 1) ^ 2 - (p 0 - b 0) ^ 2) := by
      nlinarith [mul_lt_mul_of_pos_right hd2 hsq]
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (d 0))]

theorem aq_neg {d b p : Pt} (hd : |d 0| < |d 1|) (hb : Pol .hyp d b = 0) (hp : Pol .hyp d p = 0)
    (hne : b ≠ p) : Aq .hyp (p - b) < 0 := by
  have hu := uv_ne hne
  have e : d 0 * (p 0 - b 0) = d 1 * (p 1 - b 1) := by
    simp only [Pol] at hb hp; linear_combination hb - hp
  simp only [Aq, PiLp.sub_apply]
  have hd2 : d 0 ^ 2 < d 1 ^ 2 := sq_lt_sq.2 hd
  have hd1 : d 1 ≠ 0 := by intro h0; rw [h0] at hd2; nlinarith [sq_nonneg (d 0)]
  have hu0 : p 0 - b 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e
    have := (mul_eq_zero.1 e.symm).resolve_left hd1
    rcases hu with h | h
    · exact h h0
    · exact h this
  have hsq := pow_pos (abs_pos.2 hu0) 2
  rw [sq_abs] at hsq
  have e2 : d 0 ^ 2 * (p 0 - b 0) ^ 2 = d 1 ^ 2 * (p 1 - b 1) ^ 2 := by rw [← mul_pow, ← mul_pow, e]
  have h3 : 0 < d 1 ^ 2 * ((p 0 - b 0) ^ 2 - (p 1 - b 1) ^ 2) := by
    nlinarith [mul_lt_mul_of_pos_right hd2 hsq]
  by_contra h
  push Not at h
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (d 1))]

theorem sign_polar {d x : Pt} (hP : Pol .hyp d x = 0) (hQ : Q .hyp x ≤ 0) (hd : |d 1| < |d 0|) :
    0 < d 0 * x 0 := by
  simp only [Pol, Q] at hP hQ
  have hd2 : d 1 ^ 2 < d 0 ^ 2 := sq_lt_sq.2 hd
  have hx2 : x 1 ^ 2 < x 0 ^ 2 := by linarith
  have hx0 : 0 < x 0 ^ 2 := by nlinarith [sq_nonneg (x 1)]
  have h1 : (d 1 * x 1) ^ 2 < (d 0 * x 0) ^ 2 := by
    rw [mul_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hx2.le (sq_nonneg (d 1)), mul_lt_mul_of_pos_right hd2 hx0]
  have hc : d 0 * x 0 = d 1 * x 1 + 1 := by linarith
  rw [hc] at h1 ⊢
  by_contra h
  push Not at h
  nlinarith

theorem qpos_out {f : Pt ≃ᵃ[ℝ] Pt} {k : Kind} {D : Pt} (hk : k = .par ∨ k = .ell) (h : Outside f k D) :
    0 < Q k (f.symm D) := by
  have hs : Side k (f.symm D) := by rcases hk with rfl | rfl <;> trivial
  rcases lt_trichotomy (Q k (f.symm D)) 0 with h1 | h1 | h1
  · exact absurd ⟨h1, hs⟩ h.2
  · exact absurd ⟨h1, hs⟩ h.1
  · exact h1

theorem qpos_angle {f : Pt ≃ᵃ[ℝ] Pt} {D : Pt} (h : Outside f .hyp D) (ha : InAngle f D) :
    0 < Q .hyp (f.symm D) := by
  have hs : Side .hyp (f.symm D) := lt_of_le_of_lt (abs_nonneg _) ha
  rcases lt_trichotomy (Q .hyp (f.symm D)) 0 with h1 | h1 | h1
  · exact absurd ⟨h1, hs⟩ h.2
  · exact absurd ⟨h1, hs⟩ h.1
  · exact h1

theorem qpos_between {f : Pt ≃ᵃ[ℝ] Pt} {D : Pt} (h : Between f D) : 0 < Q .hyp (f.symm D) := by
  by_contra h1
  push Not at h1
  have h0 : (f.symm D) 0 ≠ 0 := by
    intro h0; simp only [Q] at h1; rw [h0] at h1; nlinarith [sq_nonneg ((f.symm D) 1)]
  rcases lt_or_gt_of_ne h0 with h2 | h2
  · rcases lt_or_eq_of_le h1 with h3 | h3
    · exact h.2.2 ⟨h3, h2⟩
    · exact h.2.1 ⟨h3, h2⟩
  · rcases lt_or_eq_of_le h1 with h3 | h3
    · exact h.1.2 ⟨h3, h2⟩
    · exact h.1.1 ⟨h3, h2⟩

theorem qpos_asym {f : Pt ≃ᵃ[ℝ] Pt} {D : Pt} {s : ℝ} (hs : s = 1 ∨ s = -1) (h : OnAsym f s D) :
    0 < Q .hyp (f.symm D) := by
  simp only [Q]
  rw [h]
  rcases hs with rfl | rfl <;> ring_nf <;> norm_num

theorem aq0 {f : Pt ≃ᵃ[ℝ] Pt} {s : ℝ} {D E : Pt} (hs : s = 1 ∨ s = -1) (h : ParAsym f s D E) :
    Aq .hyp (f.symm E - f.symm D) = 0 := by
  simp only [Aq]
  rw [h.2]
  rcases hs with rfl | rfl <;> ring

theorem ne_of_lines {D E E' F F' : Pt} {τ τ' : ℝ} (hF : F = D + τ • (E - D)) (hF' : F' = D + τ' • (E' - D))
    (hτ' : τ' ≠ 0) (hl : E' ∉ Ln D E) : F ≠ F' := by
  intro h
  apply hl
  refine ⟨τ / τ', ?_⟩
  have e : τ' • (E' - D) = τ • (E - D) := by rw [hF, hF'] at h; exact (add_left_cancel h).symm
  calc E' = D + (1 / τ') • (τ' • (E' - D)) := by
        rw [smul_smul, one_div, inv_mul_cancel₀ hτ', one_smul]; abel
    _ = D + (τ / τ') • (E - D) := by rw [e, smul_smul]; congr 2; ring

theorem dbl {f : Pt ≃ᵃ[ℝ] Pt} {k : Kind} {D E Z : Pt} (hE : Q k (f.symm E) = 0)
    (hA : Aq k (f.symm E - f.symm D) = 0) (h : Sbtw ℝ D E Z) (hd : dist E Z = dist D E) :
    Pol k (f.symm D) (f.symm Z) = 0 ∧ Q k (f.symm Z) = -Q k (f.symm D) ∧
      f.symm Z - f.symm D = (2 : ℝ) • (f.symm E - f.symm D) := by
  obtain ⟨a, ha0, ha1, hEa⟩ := sbtw_param h
  have hDZ : D ≠ Z := h.left_ne_right
  have hn : 0 < ‖Z - D‖ := norm_pos_iff.2 (sub_ne_zero.2 hDZ.symm)
  rw [hEa, dist_ln1, dist_ln0'] at hd
  have ha : a = 1 / 2 := by
    have : |a - 1| = |a| := mul_right_cancel₀ hn.ne' hd
    rw [abs_of_neg (by linarith), abs_of_pos ha0] at this
    linarith
  have hZ : Z = D + (2 : ℝ) • (E - D) := by rw [hEa, ha]; module
  have hA' := Aid k (f.symm D) (f.symm E)
  rw [hA, hE] at hA'
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ, gl, PL, Pself]; linarith
  · rw [hZ, gl, QL, hE]; linarith
  · rw [hZ, gl, add_sub_cancel_left]

theorem secant_in {f : Pt ≃ᵃ[ℝ] Pt} {k : Kind} {D E C F : Pt} (hE : Q k (f.symm E) = 0)
    (hC : Q k (f.symm C) = 0) (h1 : Sbtw ℝ D E C) (h2 : Sbtw ℝ E F C)
    (hr : dist C F / dist F E = dist C D / dist D E) (hQD : 0 < Q k (f.symm D)) :
    Pol k (f.symm D) (f.symm F) = 0 ∧ Q k (f.symm F) < 0 ∧ (∃ τ : ℝ, τ ≠ 0 ∧ F = D + τ • (C - D)) ∧
      (∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ f.symm F = f.symm E + μ • (f.symm C - f.symm E)) ∧
      Aq k (f.symm F - f.symm D) ≠ 0 := by
  have hDC : D ≠ C := h1.left_ne_right
  obtain ⟨a, ha0, ha1, hEa⟩ := sbtw_param h1
  obtain ⟨μ, hμ0, hμ1, hFμ⟩ := sbtw_param h2
  have hF : F = D + (a + μ * (1 - a)) • (C - D) := by rw [hFμ, hEa]; module
  have hτ0 : a + μ * (1 - a) ≠ 0 := by nlinarith
  have hC1 : C = D + (1 : ℝ) • (C - D) := by simp
  have hτ := ratio_harm hDC (by linarith : a ≠ 1) hτ0 ha0.ne' one_ne_zero hEa hC1 hF hr
  have hE' : Q k (f.symm (D + a • (C - D))) = 0 := by rw [← hEa]; exact hE
  have hC' : Q k (f.symm (D + (1 : ℝ) • (C - D))) = 0 := by rw [← hC1]; exact hC
  obtain ⟨hP, hQ, hα⟩ := harm (by linarith : a ≠ 1) hE' hC' hτ
  refine ⟨by rw [hF]; exact hP, ?_, ⟨_, hτ0, hF⟩, ⟨μ, hμ0, hμ1, by rw [hFμ, gl]⟩, ?_⟩
  · rw [hF]
    have h3 : Q k (f.symm D) * ((a + μ * (1 - a) - a) * (a + μ * (1 - a) - 1)) < 0 := by
      apply mul_neg_of_pos_of_neg hQD
      apply mul_neg_of_pos_of_neg <;> nlinarith
    nlinarith
  · rw [hF, gl, add_sub_cancel_left, Aq_smul]
    have : Aq k (f.symm C - f.symm D) ≠ 0 := by intro h0; rw [h0] at hα; linarith
    exact mul_ne_zero (pow_ne_zero _ hτ0) this

theorem secant_out {f : Pt ≃ᵃ[ℝ] Pt} {D C E F : Pt} (hC : Q .hyp (f.symm C) = 0) (hCs : (f.symm C) 0 < 0)
    (hE : Q .hyp (f.symm E) = 0) (hEs : 0 < (f.symm E) 0) (h1 : Sbtw ℝ C D E) (h2 : Sbtw ℝ D E F)
    (hr : dist C F / dist F E = dist C D / dist D E) (hQD : 0 < Q .hyp (f.symm D)) :
    Pol .hyp (f.symm D) (f.symm F) = 0 ∧ Q .hyp (f.symm F) < 0 ∧ 0 < (f.symm F) 0 ∧
      (∃ τ : ℝ, τ ≠ 0 ∧ F = D + τ • (E - D)) := by
  have hDE : D ≠ E := h1.2.2
  obtain ⟨t2, ht2, hCt⟩ := sbtw_mid h1
  obtain ⟨τ, hτ1, hFτ⟩ := sbtw_far h2
  have hE1 : E = D + (1 : ℝ) • (E - D) := by simp
  have hτ := ratio_harm hDE (by linarith : (1 : ℝ) ≠ t2) (by linarith : τ ≠ 0) one_ne_zero ht2.ne hE1 hCt
    hFτ hr
  have hE' : Q .hyp (f.symm (D + (1 : ℝ) • (E - D))) = 0 := by rw [← hE1]; exact hE
  have hC' : Q .hyp (f.symm (D + t2 • (E - D))) = 0 := by rw [← hCt]; exact hC
  obtain ⟨hP, hQ, -⟩ := harm (by linarith : (1 : ℝ) ≠ t2) hE' hC' hτ
  refine ⟨by rw [hFτ]; exact hP, ?_, ?_, ⟨τ, by linarith, hFτ⟩⟩
  · rw [hFτ]
    have h3 : 0 < Q .hyp (f.symm D) * ((τ - 1) * (τ - t2)) := by
      apply mul_pos hQD; apply mul_pos <;> linarith
    nlinarith
  · have hc0 : (f.symm C) 0 = (f.symm D) 0 + t2 * ((f.symm E) 0 - (f.symm D) 0) := by rw [hCt, gl, cA]
    have e : (1 - t2) * ((f.symm E) 0 - (f.symm D) 0) = (f.symm E) 0 - (f.symm C) 0 := by rw [hc0]; ring
    have hed : 0 < (f.symm E) 0 - (f.symm D) 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 - t2)]
    rw [hFτ, gl, cA]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < τ - 1) hed]

theorem secant_ext {f : Pt ≃ᵃ[ℝ] Pt} {D G Th H : Pt} (hG : Q .hyp (f.symm G) = 0)
    (hTh : Q .hyp (f.symm Th) = 0) (h1 : Sbtw ℝ G D Th) (hH : H ∈ Ln G Th) (hHD : H ≠ D)
    (hr : dist G H / dist H Th = dist G D / dist D Th) (hQD : 0 < Q .hyp (f.symm D)) :
    Pol .hyp (f.symm D) (f.symm H) = 0 ∧ Aq .hyp (f.symm H - f.symm D) ≠ 0 := by
  have hDTh : D ≠ Th := h1.2.2
  obtain ⟨t2, ht2, hGt⟩ := sbtw_mid h1
  obtain ⟨t, rfl⟩ := hH
  have hHt : G + t • (Th - G) = D + (t2 + t * (1 - t2)) • (Th - D) := by rw [hGt]; module
  have hτ0 : t2 + t * (1 - t2) ≠ 0 := by intro h0; apply hHD; rw [hHt, h0, zero_smul, add_zero]
  have hTh1 : Th = D + (1 : ℝ) • (Th - D) := by simp
  have hτ := ratio_harm hDTh (by linarith : (1 : ℝ) ≠ t2) hτ0 one_ne_zero ht2.ne hTh1 hGt hHt hr
  have hTh' : Q .hyp (f.symm (D + (1 : ℝ) • (Th - D))) = 0 := by rw [← hTh1]; exact hTh
  have hG' : Q .hyp (f.symm (D + t2 • (Th - D))) = 0 := by rw [← hGt]; exact hG
  obtain ⟨hP, -, hα⟩ := harm (by linarith : (1 : ℝ) ≠ t2) hTh' hG' hτ
  refine ⟨by rw [hHt]; exact hP, ?_⟩
  rw [hHt, gl, add_sub_cancel_left, Aq_smul]
  have : Aq .hyp (f.symm Th - f.symm D) ≠ 0 := by intro h0; rw [h0] at hα; linarith
  exact mul_ne_zero (pow_ne_zero _ hτ0) this

theorem famPar {f : Pt ≃ᵃ[ℝ] Pt} {D P P' : Pt} {s : ℝ} (hs : s = 1 ∨ s = -1) (hD : OnAsym f s D)
    (hP : Pol .hyp (f.symm D) (f.symm P) = 0) (hP' : Pol .hyp (f.symm D) (f.symm P') = 0) (hne : P ≠ P') :
    ParAsym f s P P' := by
  refine ⟨hne, ?_⟩
  simp only [OnAsym] at hD
  simp only [Pol] at hP hP'
  simp only [PiLp.sub_apply]
  rw [hD] at hP hP'
  have hd0 : (f.symm D) 0 ≠ 0 := by intro h0; rw [h0] at hP; linarith
  have e : (f.symm D) 0 * (((f.symm P') 0 - (f.symm P) 0) - s * ((f.symm P') 1 - (f.symm P) 1)) = 0 := by
    linear_combination hP - hP'
  have e2 := (mul_eq_zero.1 e).resolve_left hd0
  rcases hs with rfl | rfl <;> linarith

theorem famAsym {f : Pt ≃ᵃ[ℝ] Pt} {D P P' : Pt} {s : ℝ} (hs : s = 1 ∨ s = -1) (hD : OnAsym f s D)
    (hd0 : 0 < (f.symm D) 0) (hP : Pol .hyp (f.symm D) (f.symm P) = 0)
    (hP' : Pol .hyp (f.symm D) (f.symm P') = 0) (hne : P ≠ P') :
    ∃ A, A ∈ Sec f .hyp ∧ A ∈ Ln P P' ∧ Touch f .hyp D A := by
  have hpar := (famPar hs hD hP hP' hne).2
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  simp only [PiLp.sub_apply] at hpar
  have hu0 : (f.symm P') 0 - (f.symm P) 0 ≠ 0 := by
    intro h0
    apply hne
    apply f.symm.injective
    rw [h0, mul_zero] at hpar
    ext i
    fin_cases i
    · simp; linarith
    · simp; linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((f.symm D) 0 - (f.symm P) 0 - s * (f.symm P) 1) /
      (2 * ((f.symm P') 0 - (f.symm P) 0)) := ⟨_, rfl⟩
  have htm : t * (2 * ((f.symm P') 0 - (f.symm P) 0)) = (f.symm D) 0 - (f.symm P) 0 - s * (f.symm P) 1 := by
    rw [ht]; exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hu0)
  have hpol : Pol .hyp (f.symm D) (f.symm (P + t • (P' - P))) = 0 := by rw [gl, PL, hP, hP']; ring
  have hD' : (f.symm D) 1 = s * (f.symm D) 0 := hD
  have h2 : (f.symm (P + t • (P' - P))) 0 + s * (f.symm (P + t • (P' - P))) 1 = (f.symm D) 0 := by
    rw [gl, cA, cA]
    linear_combination htm + (s * t) * hpar + (t * ((f.symm P') 0 - (f.symm P) 0)) * hs2
  have h1 : (f.symm D) 0 * ((f.symm (P + t • (P' - P))) 0 - s * (f.symm (P + t • (P' - P))) 1) = 1 := by
    simp only [Pol] at hpol
    rw [hD'] at hpol
    linear_combination -hpol
  have hmem : P + t • (P' - P) ∈ Sec f .hyp := by
    refine ⟨?_, ?_⟩
    · simp only [Q]
      linear_combination (-(f.symm (P + t • (P' - P))) 1 ^ 2) * hs2 -
        ((f.symm (P + t • (P' - P))) 0 - s * (f.symm (P + t • (P' - P))) 1) * h2 - h1
    · show 0 < (f.symm (P + t • (P' - P))) 0
      have : 0 < (f.symm (P + t • (P' - P))) 0 - s * (f.symm (P + t • (P' - P))) 1 := by
        by_contra h
        push Not at h
        nlinarith
      linarith
  exact ⟨_, hmem, ⟨t, rfl⟩, touch_of_polar hmem hpol (qpos_asym hs hD)⟩

theorem d0_of_inside {d x : Pt} {s : ℝ} (hs : s = 1 ∨ s = -1) (hD : d 1 = s * d 0)
    (hP : Pol .hyp d x = 0) (hQ : Q .hyp x < 0) (hx : 0 < x 0) : 0 < d 0 := by
  simp only [Pol, Q] at hP hQ
  rw [hD] at hP
  have h1 : s * x 1 < x 0 := by rcases hs with rfl | rfl <;> nlinarith [sq_nonneg (x 1)]
  have h2 : d 0 * (x 0 - s * x 1) = 1 := by linear_combination -hP
  by_contra h
  push Not at h
  nlinarith

theorem d0_of_par {d b : Pt} {s : ℝ} (hs : s = 1 ∨ s = -1) (hD : d 1 = s * d 0) (hB : Q .hyp b = 0)
    (hb : 0 < b 0) (hpar : b 1 - d 1 = -s * (b 0 - d 0)) : 0 < d 0 := by
  simp only [Q] at hB
  rcases hs with rfl | rfl <;> nlinarith [sq_nonneg (b 1)]

/-- Two points of the polar of `D` in an adjacent angle: the polar meets each opposite section. -/
theorem famT2adj {f : Pt ≃ᵃ[ℝ] Pt} {D P P' : Pt} (hP : Pol .hyp (f.symm D) (f.symm P) = 0)
    (hP' : Pol .hyp (f.symm D) (f.symm P') = 0) (hne : P ≠ P') (hadj : Adj f D) :
    ∃ A A', A ∈ Sec f .hyp ∧ A' ∈ Sec f .hyn ∧ A ∈ Ln P P' ∧ A' ∈ Ln P P' ∧
      Touch f .hyp D A ∧ Touch f .hyn D A' := by
  have hpq : f.symm P ≠ f.symm P' := f.symm.injective.ne hne
  have hd : |(f.symm D) 0| < |(f.symm D) 1| := hadj
  have hQD := qpos_adj hadj
  have hα := aq_neg hd hP hP' hpq
  have hαc : ((f.symm P') 1 - (f.symm P) 1) ^ 2 - ((f.symm P') 0 - (f.symm P) 0) ^ 2 < 0 := hα
  have hu0 : (f.symm P') 0 - (f.symm P) 0 ≠ 0 := by
    intro h0; rw [h0] at hαc; nlinarith [sq_nonneg ((f.symm P') 1 - (f.symm P) 1)]
  have hd1 : 0 < (f.symm D) 1 ^ 2 := by
    have := lt_of_le_of_lt (abs_nonneg _) hd
    have := pow_pos this 2; rwa [sq_abs] at this
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = Pol .hyp (f.symm P) (f.symm P') - Q .hyp (f.symm P) := ⟨_, rfl⟩
  have hdisc : 0 < γ ^ 2 - Aq .hyp (f.symm P' - f.symm P) * Q .hyp (f.symm P) := by
    have e := disc_adj hP hP'
    rw [← hγ] at e
    have : 0 < ((f.symm P') 0 - (f.symm P) 0) ^ 2 * Q .hyp (f.symm D) := by positivity
    rw [← e] at this
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h hd1.le]
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (γ ^ 2 - Aq .hyp (f.symm P' - f.symm P) * Q .hyp (f.symm P)) :=
    ⟨_, rfl⟩
  have hr2 : r ^ 2 = γ ^ 2 - Aq .hyp (f.symm P' - f.symm P) * Q .hyp (f.symm P) := by
    rw [hr, Real.sq_sqrt hdisc.le]
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 hdisc
  have root : ∀ s, (s = (-γ + r) / Aq .hyp (f.symm P' - f.symm P) ∨
      s = (-γ - r) / Aq .hyp (f.symm P' - f.symm P)) → Q .hyp (f.symm (P + s • (P' - P))) = 0 := by
    intro s hs
    rw [gl, point_root]
    have := quad_root hα.ne hr2 hs
    rw [hγ] at this
    linear_combination this
  have pol : ∀ s : ℝ, Pol .hyp (f.symm D) (f.symm (P + s • (P' - P))) = 0 := by
    intro s; rw [gl, PL, hP, hP']; ring
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = (-γ + r) / Aq .hyp (f.symm P' - f.symm P) := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = (-γ - r) / Aq .hyp (f.symm P' - f.symm P) := ⟨_, rfl⟩
  have hx := root s1 (Or.inl hs1)
  have hy := root s2 (Or.inr hs2)
  have hs12 : s1 - s2 ≠ 0 := by
    rw [hs1, hs2, show (-γ + r) / Aq .hyp (f.symm P' - f.symm P) - (-γ - r) / Aq .hyp (f.symm P' - f.symm P) =
      2 * r / Aq .hyp (f.symm P' - f.symm P) by ring]
    exact div_ne_zero (by positivity) hα.ne
  have hx' := hx
  have hy' := hy
  rw [gl] at hx' hy'
  simp only [Q, cA] at hx' hy'
  have hopp : ((f.symm P) 0 + s1 * ((f.symm P') 0 - (f.symm P) 0)) *
      ((f.symm P) 0 + s2 * ((f.symm P') 0 - (f.symm P) 0)) < 0 := by
    by_contra h
    push Not at h
    have hx0 : (f.symm P) 0 + s1 * ((f.symm P') 0 - (f.symm P) 0) ≠ 0 := by
      intro h0; rw [h0] at hx'; nlinarith [sq_nonneg ((f.symm P) 1 + s1 * ((f.symm P') 1 - (f.symm P) 1))]
    have hy0 : (f.symm P) 0 + s2 * ((f.symm P') 0 - (f.symm P) 0) ≠ 0 := by
      intro h0; rw [h0] at hy'; nlinarith [sq_nonneg ((f.symm P) 1 + s2 * ((f.symm P') 1 - (f.symm P) 1))]
    have hpos := lt_of_le_of_ne h (Ne.symm (mul_ne_zero hx0 hy0))
    have := steep_le _ _ _ _ hx' hy' hpos
    have hsq := pow_pos (abs_pos.2 hs12) 2
    rw [sq_abs] at hsq
    nlinarith [mul_lt_mul_of_pos_left hαc hsq]
  have hmem : ∀ s : ℝ, Q .hyp (f.symm (P + s • (P' - P))) = 0 →
      (0 < (f.symm P) 0 + s * ((f.symm P') 0 - (f.symm P) 0) → P + s • (P' - P) ∈ Sec f .hyp) ∧
      ((f.symm P) 0 + s * ((f.symm P') 0 - (f.symm P) 0) < 0 → P + s • (P' - P) ∈ Sec f .hyn) := by
    intro s hq
    refine ⟨fun h => ⟨hq, ?_⟩, fun h => ⟨hq, ?_⟩⟩
    · show 0 < _; rw [gl, cA]; exact h
    · show _ < 0; rw [gl, cA]; exact h
  rcases lt_or_gt_of_ne (show (f.symm P) 0 + s1 * ((f.symm P') 0 - (f.symm P) 0) ≠ 0 by
      intro h0; rw [h0, zero_mul] at hopp; exact lt_irrefl _ hopp) with h | h
  · have h' : 0 < (f.symm P) 0 + s2 * ((f.symm P') 0 - (f.symm P) 0) := by nlinarith
    have m1 := (hmem s2 hy).1 h'
    have m2 := (hmem s1 hx).2 h
    exact ⟨_, _, m1, m2, ⟨_, rfl⟩, ⟨_, rfl⟩, touch_of_polar m1 (pol s2) hQD, touch_of_polar m2 (pol s1) hQD⟩
  · have h' : (f.symm P) 0 + s2 * ((f.symm P') 0 - (f.symm P) 0) < 0 := by nlinarith
    have m1 := (hmem s1 hx).1 h
    have m2 := (hmem s2 hy).2 h'
    exact ⟨_, _, m1, m2, ⟨_, rfl⟩, ⟨_, rfl⟩, touch_of_polar m1 (pol s1) hQD, touch_of_polar m2 (pol s2) hQD⟩

end Hb

open Hb

/-! ## The records -/

/-- apollonius-conics-books-i-iv-iv-1 (*Conics* IV.1). "If a point is taken outside a section of a cone or the
circumference of a circle, and from it two straight lines fall on the section, of which one touches and the other cuts
it in two points, and the straight line cut off inside is divided in the ratio that the whole cutting line has to the
part cut off outside between the point and the curve, so that the homologous lines are at the same point, the straight
line drawn from the point of contact to the point of division will meet the curve, and the straight line drawn from
the meeting point to the outside point will touch the curve." For the hyperbola the point is taken within the angle of
the asymptotes, where the proof (another tangent from `D` to the same section) applies; IV.2-5 treat the hyperbola. -/
def c26 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (k : Kind), k ≠ .hyn → ∀ D B E C F : Pt,
    Outside f k D → (k = .hyp → InAngle f D) → Touch f k D B → E ∈ Sec f k → C ∈ Sec f k →
    Sbtw ℝ D E C → Sbtw ℝ E F C → dist C F / dist F E = dist C D / dist D E →
    ∃ A, A ∈ Sec f k ∧ A ≠ B ∧ A ∈ Ln B F ∧ Touch f k D A

theorem c26_true : c26 := by
  intro f k hk D B E C F hout hang hT hE hC h1 h2 hr
  have hQD : 0 < Q k (f.symm D) := by
    cases k with
    | par => exact qpos_out (Or.inl rfl) hout
    | ell => exact qpos_out (Or.inr rfl) hout
    | hyp => exact qpos_angle hout (hang rfl)
    | hyn => exact absurd rfl hk
  obtain ⟨hPF, hQF, -, -, -⟩ := secant_in hE.1 hC.1 h1 h2 hr hQD
  have hPB := polar_of_touch hT
  have hne : f.symm B ≠ f.symm F := by intro h; have := hT.1.1; rw [h] at this; linarith
  refine famT1 hT.1 hPB hPF hQF hQD (aq_pos ?_ hPB hPF hne)
  cases k with
  | par => exact Or.inl rfl
  | ell => exact Or.inr (Or.inl rfl)
  | hyp => exact Or.inr (Or.inr ⟨Or.inl rfl, lt_of_lt_of_le (hang rfl) (le_abs_self _)⟩)
  | hyn => exact absurd rfl hk

/-- apollonius-conics-books-i-iv-iv-2 (*Conics* IV.2). "These things are shown in common for all the sections; but
for the hyperbola alone: if ΔB touches, and ΔΓ cuts in two points E, Γ, and E, Γ enclose the contact at B, and the
point Δ is within the angle contained by the asymptotes, the proof will be the same; for it is possible to draw from
Δ another tangent ΔA and do the rest of the proof likewise." -/
def c27 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (D B E C F : Pt),
    Outside f .hyp D → InAngle f D → Touch f .hyp D B → E ∈ Sec f .hyp → C ∈ Sec f .hyp → Encl f E C B →
    Sbtw ℝ D E C → Sbtw ℝ E F C → dist C F / dist F E = dist C D / dist D E →
    ∃ A, A ∈ Sec f .hyp ∧ A ≠ B ∧ A ∈ Ln B F ∧ Touch f .hyp D A

theorem c27_true : c27 := fun f D B E C F hout hang hT hE hC _ h1 h2 hr =>
  c26_true f .hyp (by decide) D B E C F hout (fun _ => hang) hT hE hC h1 h2 hr

/-- apollonius-conics-books-i-iv-iv-3 (*Conics* IV.3). "With the same things, let the points E, Γ not enclose the
contact at B between them, and let the point Δ be within the angle contained by the asymptotes. It is then possible
to draw from Δ another tangent ΔA and prove the rest likewise." -/
def c28 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (D B E C F : Pt),
    Outside f .hyp D → InAngle f D → Touch f .hyp D B → E ∈ Sec f .hyp → C ∈ Sec f .hyp → ¬ Encl f E C B →
    Sbtw ℝ D E C → Sbtw ℝ E F C → dist C F / dist F E = dist C D / dist D E →
    ∃ A, A ∈ Sec f .hyp ∧ A ≠ B ∧ A ∈ Ln B F ∧ Touch f .hyp D A

theorem c28_true : c28 := fun f D B E C F hout hang hT hE hC _ h1 h2 hr =>
  c26_true f .hyp (by decide) D B E C F hout (fun _ => hang) hT hE hC h1 h2 hr

/-- apollonius-conics-books-i-iv-iv-4 (*Conics* IV.4). "With the same things, if the meeting points E, Γ enclose the
contact at B, and the point Δ is in the angle adjacent to the angle contained by the asymptotes, the straight line
drawn from the contact to the point of division will meet the opposite section, and the straight line drawn from the
meeting point will touch the opposite section." -/
def c29 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (D B E C F : Pt),
    Outside f .hyp D → Adj f D → Touch f .hyp D B → E ∈ Sec f .hyp → C ∈ Sec f .hyp → Encl f E C B →
    Sbtw ℝ D E C → Sbtw ℝ E F C → dist C F / dist F E = dist C D / dist D E →
    ∃ A, A ∈ Sec f .hyn ∧ A ∈ Ln B F ∧ Touch f .hyn D A

theorem c29_true : c29 := by
  intro f D B E C F _ hadj hT hE hC _ h1 h2 hr
  have hQD := qpos_adj hadj
  obtain ⟨hPF, hQF, -, -, -⟩ := secant_in hE.1 hC.1 h1 h2 hr hQD
  have hPB := polar_of_touch hT
  have hne : f.symm B ≠ f.symm F := by intro h; have := hT.1.1; rw [h] at this; linarith
  exact famT1neg hT.1 hPB hPF hQD (aq_neg hadj hPB hPF hne)

/-- apollonius-conics-books-i-iv-iv-5 (*Conics* IV.5). "With the same things, if the point Δ is on one of the
asymptotes, the line drawn from B to Z will be parallel to that same asymptote." -/
def c30 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (s : ℝ), (s = 1 ∨ s = -1) → ∀ D B E C F : Pt,
    Outside f .hyp D → OnAsym f s D → Touch f .hyp D B → E ∈ Sec f .hyp → C ∈ Sec f .hyp →
    Sbtw ℝ D E C → Sbtw ℝ E F C → dist C F / dist F E = dist C D / dist D E →
    ParAsym f s B F

theorem c30_true : c30 := by
  intro f s hs D B E C F _ hD hT hE hC h1 h2 hr
  have hQD := qpos_asym hs hD
  obtain ⟨hPF, hQF, -, -, -⟩ := secant_in hE.1 hC.1 h1 h2 hr hQD
  have hPB := polar_of_touch hT
  have hne : B ≠ F := by intro h; have := hT.1.1; rw [h] at this; linarith
  exact famPar hs hD hPB hPF hne

/-- apollonius-conics-books-i-iv-iv-6 (*Conics* IV.6). "If a point is taken outside a hyperbola, and from it two
straight lines are drawn to the section, of which one touches and the other is parallel to one of the asymptotes, and
a line equal to the part of the parallel cut off between the section and the point is laid down in a straight line
inside the section, the line joined from the contact to the point so obtained will meet the section, and the line
drawn from the meeting point to the outside point will touch the section." The proof takes Δ within the angle of the
asymptotes ("first"); IV.7 and IV.8 take the other positions. -/
def c31 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (s : ℝ), (s = 1 ∨ s = -1) → ∀ D B E Z : Pt,
    Outside f .hyp D → InAngle f D → Touch f .hyp D B → E ∈ Sec f .hyp → ParAsym f s D E →
    Sbtw ℝ D E Z → dist E Z = dist D E →
    ∃ A, A ∈ Sec f .hyp ∧ A ≠ B ∧ A ∈ Ln B Z ∧ Touch f .hyp D A

theorem c31_true : c31 := by
  intro f s hs D B E Z hout hang hT hE hpar h hd
  have hQD := qpos_angle hout hang
  obtain ⟨hPZ, hQZ, -⟩ := dbl hE.1 (aq0 hs hpar) h hd
  have hQZ' : Q .hyp (f.symm Z) < 0 := by rw [hQZ]; linarith
  have hPB := polar_of_touch hT
  have hne : f.symm B ≠ f.symm Z := by intro h; have := hT.1.1; rw [h] at this; linarith
  exact famT1 hT.1 hPB hPZ hQZ' hQD
    (aq_pos (Or.inr (Or.inr ⟨Or.inl rfl, lt_of_lt_of_le hang (le_abs_self _)⟩)) hPB hPZ hne)

/-- apollonius-conics-books-i-iv-iv-7 (*Conics* IV.7). "With the same things, let the point Δ be in the angle adjacent
to the angle contained by the asymptotes. I say that thus too the same things will result." (The proof draws the
tangent ΔΘ to the opposite section and shows ΘB passes through Z.) -/
def c32 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (s : ℝ), (s = 1 ∨ s = -1) → ∀ D B E Z : Pt,
    Outside f .hyp D → Adj f D → Touch f .hyp D B → E ∈ Sec f .hyp → ParAsym f s D E →
    Sbtw ℝ D E Z → dist E Z = dist D E →
    ∃ A, A ∈ Sec f .hyn ∧ A ∈ Ln B Z ∧ Touch f .hyn D A

theorem c32_true : c32 := by
  intro f s hs D B E Z _ hadj hT hE hpar h hd
  have hQD := qpos_adj hadj
  obtain ⟨hPZ, hQZ, -⟩ := dbl hE.1 (aq0 hs hpar) h hd
  have hPB := polar_of_touch hT
  have hne : f.symm B ≠ f.symm Z := by intro h; have := hT.1.1; rw [h, hQZ] at this; linarith
  exact famT1neg hT.1 hPB hPZ hQD (aq_neg hadj hPB hPZ hne)

/-- apollonius-conics-books-i-iv-iv-8 (*Conics* IV.8). "With the same things, let the point Δ be on one of the
asymptotes, and the rest be done the same. I say that the line drawn from the contact to the end of the line laid off
will be parallel to the asymptote on which the point Δ is." -/
def c33 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (s s' : ℝ), (s = 1 ∨ s = -1) → (s' = 1 ∨ s' = -1) → ∀ D B E Z : Pt,
    Outside f .hyp D → OnAsym f s D → Touch f .hyp D B → E ∈ Sec f .hyp → ParAsym f s' D E →
    Sbtw ℝ D E Z → dist E Z = dist D E →
    ParAsym f s B Z

theorem c33_true : c33 := by
  intro f s s' hs hs' D B E Z _ hD hT hE hpar h hd
  have hQD := qpos_asym hs hD
  obtain ⟨hPZ, hQZ, -⟩ := dbl hE.1 (aq0 hs' hpar) h hd
  have hPB := polar_of_touch hT
  have hne : B ≠ Z := by intro h; have := hT.1.1; rw [h, hQZ] at this; linarith
  exact famPar hs hD hPB hPZ hne

/-- apollonius-conics-books-i-iv-iv-9 (*Conics* IV.9). "If from the same point two straight lines are drawn each
cutting a section of a cone or the circumference of a circle in two points, and as the wholes are to the parts cut off
outside, so the parts cut off inside are divided, so that the homologous lines are at the same point, the straight
line drawn through the points of division will meet the section in two points, and the lines drawn from the meeting
points to the outside point will touch the curve." For the hyperbola the point is within the angle of the asymptotes
(IV.10-13 treat the hyperbola). -/
def c34 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (k : Kind), k ≠ .hyn → ∀ D E C F E' C' F' : Pt,
    Outside f k D → (k = .hyp → InAngle f D) →
    E ∈ Sec f k → C ∈ Sec f k → E' ∈ Sec f k → C' ∈ Sec f k → C' ∉ Ln D C →
    Sbtw ℝ D E C → Sbtw ℝ E F C → dist C F / dist F E = dist C D / dist D E →
    Sbtw ℝ D E' C' → Sbtw ℝ E' F' C' → dist C' F' / dist F' E' = dist C' D / dist D E' →
    ∃ A A', A ≠ A' ∧ A ∈ Sec f k ∧ A' ∈ Sec f k ∧ A ∈ Ln F F' ∧ A' ∈ Ln F F' ∧
      Touch f k D A ∧ Touch f k D A'

theorem c34_true : c34 := by
  intro f k hk D E C F E' C' F' hout hang hE hC hE' hC' hl h1 h2 hr h1' h2' hr'
  have hQD : 0 < Q k (f.symm D) := by
    cases k with
    | par => exact qpos_out (Or.inl rfl) hout
    | ell => exact qpos_out (Or.inr rfl) hout
    | hyp => exact qpos_angle hout (hang rfl)
    | hyn => exact absurd rfl hk
  obtain ⟨hPF, hQF, ⟨τ, hτ, hFτ⟩, -, -⟩ := secant_in hE.1 hC.1 h1 h2 hr hQD
  obtain ⟨hPF', -, ⟨τ', hτ', hF'τ⟩, -, -⟩ := secant_in hE'.1 hC'.1 h1' h2' hr' hQD
  have hne : F ≠ F' := ne_of_lines hFτ hF'τ hτ' hl
  refine famT2 hPF hPF' hQF hQD (aq_pos ?_ hPF hPF' (f.symm.injective.ne hne)) ?_
  · cases k with
    | par => exact Or.inl rfl
    | ell => exact Or.inr (Or.inl rfl)
    | hyp => exact Or.inr (Or.inr ⟨Or.inl rfl, lt_of_lt_of_le (hang rfl) (le_abs_self _)⟩)
    | hyn => exact absurd rfl hk
  · intro x hx hpx
    cases k with
    | par => trivial
    | ell => trivial
    | hyp =>
      have h1 := sign_polar hpx hx.le (lt_of_lt_of_le (hang rfl) (le_abs_self _))
      have h0 : 0 < (f.symm D) 0 := lt_of_le_of_lt (abs_nonneg _) (hang rfl)
      show 0 < x 0
      by_contra h
      push Not at h
      nlinarith
    | hyn => exact absurd rfl hk

/-- apollonius-conics-books-i-iv-iv-10 (*Conics* IV.10). "These things in common; but for the hyperbola alone: if
the other things are the same, but the meeting points of one line enclose the meeting points of the other, and the
point Δ is within the angle contained by the asymptotes, the same will happen as before, as was said in the second
theorem." -/
def c35 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (D E C F E' C' F' : Pt),
    Outside f .hyp D → InAngle f D →
    E ∈ Sec f .hyp → C ∈ Sec f .hyp → E' ∈ Sec f .hyp → C' ∈ Sec f .hyp → C' ∉ Ln D C →
    Sbtw ℝ D E C → Sbtw ℝ E F C → dist C F / dist F E = dist C D / dist D E →
    Sbtw ℝ D E' C' → Sbtw ℝ E' F' C' → dist C' F' / dist F' E' = dist C' D / dist D E' →
    Encl2 f E C E' C' →
    ∃ A A', A ≠ A' ∧ A ∈ Sec f .hyp ∧ A' ∈ Sec f .hyp ∧ A ∈ Ln F F' ∧ A' ∈ Ln F F' ∧
      Touch f .hyp D A ∧ Touch f .hyp D A'

theorem c35_true : c35 := fun f D E C F E' C' F' hout hang hE hC hE' hC' hl h1 h2 hr h1' h2' hr' _ =>
  c34_true f .hyp (by decide) D E C F E' C' F' hout (fun _ => hang) hE hC hE' hC' hl h1 h2 hr h1' h2' hr'

/-- apollonius-conics-books-i-iv-iv-11 (*Conics* IV.11). "With the same things, if the meeting points of the one do
not enclose the meeting points of the other, the point Δ will be within the angle contained by the asymptotes, and
the figure and the proof are the same as for the ninth." -/
def c36 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (D E C F E' C' F' : Pt),
    Outside f .hyp D →
    E ∈ Sec f .hyp → C ∈ Sec f .hyp → E' ∈ Sec f .hyp → C' ∈ Sec f .hyp → C' ∉ Ln D C →
    Sbtw ℝ D E C → Sbtw ℝ E F C → dist C F / dist F E = dist C D / dist D E →
    Sbtw ℝ D E' C' → Sbtw ℝ E' F' C' → dist C' F' / dist F' E' = dist C' D / dist D E' →
    ¬ Encl2 f E C E' C' → ¬ Encl2 f E' C' E C →
    InAngle f D ∧
      ∃ A A', A ≠ A' ∧ A ∈ Sec f .hyp ∧ A' ∈ Sec f .hyp ∧ A ∈ Ln F F' ∧ A' ∈ Ln F F' ∧
        Touch f .hyp D A ∧ Touch f .hyp D A'

/-- apollonius-conics-books-i-iv-iv-12 (*Conics* IV.12). "With the same things, if the meeting points of the one line
enclose those of the other, and the point taken is in the angle adjacent to the angle contained by the asymptotes,
the straight line drawn through the points of division, produced, will meet the opposite section, and the lines drawn
from the meeting points to the point Δ will touch the opposite sections." (The proof: the line meets both the section
and the opposite one.) -/
def c37 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (D E C F E' C' F' : Pt),
    Outside f .hyp D → Adj f D →
    E ∈ Sec f .hyp → C ∈ Sec f .hyp → E' ∈ Sec f .hyp → C' ∈ Sec f .hyp → C' ∉ Ln D C →
    Sbtw ℝ D E C → Sbtw ℝ E F C → dist C F / dist F E = dist C D / dist D E →
    Sbtw ℝ D E' C' → Sbtw ℝ E' F' C' → dist C' F' / dist F' E' = dist C' D / dist D E' →
    Encl2 f E C E' C' →
    ∃ A A', A ∈ Sec f .hyp ∧ A' ∈ Sec f .hyn ∧ A ∈ Ln F F' ∧ A' ∈ Ln F F' ∧
      Touch f .hyp D A ∧ Touch f .hyn D A'

theorem c37_true : c37 := by
  intro f D E C F E' C' F' _ hadj hE hC hE' hC' hl h1 h2 hr h1' h2' hr' _
  have hQD := qpos_adj hadj
  obtain ⟨hPF, -, ⟨τ, hτ, hFτ⟩, -, -⟩ := secant_in hE.1 hC.1 h1 h2 hr hQD
  obtain ⟨hPF', -, ⟨τ', hτ', hF'τ⟩, -, -⟩ := secant_in hE'.1 hC'.1 h1' h2' hr' hQD
  exact famT2adj hPF hPF' (ne_of_lines hFτ hF'τ hτ' hl) hadj

/-- apollonius-conics-books-i-iv-iv-13 (*Conics* IV.13). "With the same things, if the point Δ is on one of the
asymptotes, and the rest are the same, the line drawn through the points of division will be parallel to the asymptote
on which the point is, and produced will meet the section, and the line drawn from the meeting point to the point will
touch the section." -/
def c38 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (s : ℝ), (s = 1 ∨ s = -1) → ∀ D E C F E' C' F' : Pt,
    Outside f .hyp D → OnAsym f s D →
    E ∈ Sec f .hyp → C ∈ Sec f .hyp → E' ∈ Sec f .hyp → C' ∈ Sec f .hyp → C' ∉ Ln D C →
    Sbtw ℝ D E C → Sbtw ℝ E F C → dist C F / dist F E = dist C D / dist D E →
    Sbtw ℝ D E' C' → Sbtw ℝ E' F' C' → dist C' F' / dist F' E' = dist C' D / dist D E' →
    ParAsym f s F F' ∧ ∃ A, A ∈ Sec f .hyp ∧ A ∈ Ln F F' ∧ Touch f .hyp D A

theorem c38_true : c38 := by
  intro f s hs D E C F E' C' F' _ hD hE hC hE' hC' hl h1 h2 hr h1' h2' hr'
  have hQD := qpos_asym hs hD
  obtain ⟨hPF, hQF, ⟨τ, hτ, hFτ⟩, ⟨μ, hμ0, hμ1, hFμ⟩, -⟩ := secant_in hE.1 hC.1 h1 h2 hr hQD
  obtain ⟨hPF', -, ⟨τ', hτ', hF'τ⟩, -, -⟩ := secant_in hE'.1 hC'.1 h1' h2' hr' hQD
  have hne := ne_of_lines hFτ hF'τ hτ' hl
  have he : 0 < (f.symm E) 0 := hE.2
  have hc : 0 < (f.symm C) 0 := hC.2
  have hF0 : 0 < (f.symm F) 0 := by
    rw [hFμ, cA]; nlinarith [mul_pos hμ0 hc, mul_pos (by linarith : (0 : ℝ) < 1 - μ) he]
  have hd0 := d0_of_inside hs hD hPF hQF hF0
  exact ⟨famPar hs hD hPF hPF' hne, famAsym hs hD hd0 hPF hPF' hne⟩

/-- apollonius-conics-books-i-iv-iv-14 (*Conics* IV.14). "With the same things, if the point Δ is on one of the
asymptotes, and ΔE cuts the section in two points, and ΔH in H only, being parallel to the other asymptote, and it is
made as ΔE to ΔΘ so EK to KΘ, and HΛ equal to ΔH is laid down in a straight line, the line drawn through the points
K, Λ will both be parallel to the asymptote and meet the section, and the line from the meeting point to Δ will touch
the section." -/
def c39 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (s : ℝ), (s = 1 ∨ s = -1) → ∀ D Th E K H L : Pt,
    Outside f .hyp D → OnAsym f s D → Th ∈ Sec f .hyp → E ∈ Sec f .hyp →
    Sbtw ℝ D Th E → Sbtw ℝ Th K E → dist D E / dist D Th = dist E K / dist K Th →
    H ∈ Sec f .hyp → ParAsym f (-s) D H → Sbtw ℝ D H L → dist H L = dist D H →
    ParAsym f s K L ∧ ∃ A, A ∈ Sec f .hyp ∧ A ∈ Ln K L ∧ Touch f .hyp D A

theorem c39_true : c39 := by
  intro f s hs D Th E K H L _ hD hTh hE h1 h2 hr hH hpar h3 hd
  have hQD := qpos_asym hs hD
  have hr' : dist E K / dist K Th = dist E D / dist D Th := by rw [dist_comm E D]; exact hr.symm
  obtain ⟨hPK, hQK, -, ⟨μ, hμ0, hμ1, hKμ⟩, hαK⟩ := secant_in hTh.1 hE.1 h1 h2 hr' hQD
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨hPL, -, hL2⟩ := dbl hH.1 (aq0 hs' hpar) h3 hd
  have he : 0 < (f.symm E) 0 := hE.2
  have ht : 0 < (f.symm Th) 0 := hTh.2
  have hK0 : 0 < (f.symm K) 0 := by
    rw [hKμ, cA]; nlinarith [mul_pos hμ0 he, mul_pos (by linarith : (0 : ℝ) < 1 - μ) ht]
  have hd0 := d0_of_inside hs hD hPK hQK hK0
  have hne : K ≠ L := by
    intro h; apply hαK; rw [h, hL2, Aq_smul, aq0 hs' hpar, mul_zero]
  exact ⟨famPar hs hD hPK hPL hne, famAsym hs hD hd0 hPK hPL hne⟩

/-- apollonius-conics-books-i-iv-iv-15 (*Conics* IV.15). "If in opposite sections a point is taken between the two
sections, and from it one straight line touches one of the opposite sections and another cuts each of the opposite
sections, and as the line between the other section, which the line does not touch, and the point is to the line
between the point and the other section, so a line greater than the line between the sections is to its excess,
lying in a straight line and at the same end as the homologous line, the line drawn from the end of the greater line
to the contact will meet the section, and the line drawn from the meeting point to the point taken will touch the
section." The proof takes Δ within the angle containing the section; IV.16, IV.17 the other positions. -/
def c40 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (D B C E F : Pt),
    Between f D → InAngle f D → Touch f .hyp D B → C ∈ Sec f .hyn → E ∈ Sec f .hyp →
    Sbtw ℝ C D E → Sbtw ℝ D E F → dist C F / dist F E = dist C D / dist D E →
    ∃ A, A ∈ Sec f .hyp ∧ A ≠ B ∧ A ∈ Ln B F ∧ Touch f .hyp D A

theorem c40_true : c40 := by
  intro f D B C E F hbt hang hT hC hE h1 h2 hr
  have hQD := qpos_between hbt
  obtain ⟨hPF, hQF, -, -⟩ := secant_out hC.1 hC.2 hE.1 hE.2 h1 h2 hr hQD
  have hPB := polar_of_touch hT
  have hne : f.symm B ≠ f.symm F := by intro h; have := hT.1.1; rw [h] at this; linarith
  exact famT1 hT.1 hPB hPF hQF hQD
    (aq_pos (Or.inr (Or.inr ⟨Or.inl rfl, lt_of_lt_of_le hang (le_abs_self _)⟩)) hPB hPF hne)

/-- apollonius-conics-books-i-iv-iv-16 (*Conics* IV.16). "With the same things, let the point Δ be in the angle
adjacent to the angle contained by the asymptotes, and the rest be done the same. I say that the line joined from Z to
Γ, produced, will meet the opposite section, and the line from the meeting point to Δ will touch the opposite
section." -/
def c41 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (D B C E F : Pt),
    Between f D → Adj f D → Touch f .hyp D B → C ∈ Sec f .hyn → E ∈ Sec f .hyp →
    Sbtw ℝ C D E → Sbtw ℝ D E F → dist C F / dist F E = dist C D / dist D E →
    ∃ A, A ∈ Sec f .hyn ∧ A ∈ Ln B F ∧ Touch f .hyn D A

theorem c41_true : c41 := by
  intro f D B C E F _ hadj hT hC hE h1 h2 hr
  have hQD := qpos_adj hadj
  obtain ⟨hPF, hQF, -, -⟩ := secant_out hC.1 hC.2 hE.1 hE.2 h1 h2 hr hQD
  have hPB := polar_of_touch hT
  have hne : f.symm B ≠ f.symm F := by intro h; have := hT.1.1; rw [h] at this; linarith
  exact famT1neg hT.1 hPB hPF hQD (aq_neg hadj hPB hPF hne)

/-- apollonius-conics-books-i-iv-iv-17 (*Conics* IV.17). "With the same things, let the point Δ be on one of the
asymptotes. I say that the line drawn from Z to Γ will be parallel to the asymptote on which the point is." -/
def c42 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (s : ℝ), (s = 1 ∨ s = -1) → ∀ D B C E F : Pt,
    Between f D → OnAsym f s D → Touch f .hyp D B → C ∈ Sec f .hyn → E ∈ Sec f .hyp →
    Sbtw ℝ C D E → Sbtw ℝ D E F → dist C F / dist F E = dist C D / dist D E →
    ParAsym f s B F

theorem c42_true : c42 := by
  intro f s hs D B C E F _ hD hT hC hE h1 h2 hr
  have hQD := qpos_asym hs hD
  obtain ⟨hPF, hQF, -, -⟩ := secant_out hC.1 hC.2 hE.1 hE.2 h1 h2 hr hQD
  have hPB := polar_of_touch hT
  have hne : B ≠ F := by intro h; have := hT.1.1; rw [h] at this; linarith
  exact famPar hs hD hPB hPF hne

/-- apollonius-conics-books-i-iv-iv-18 (*Conics* IV.18). "If in opposite sections a point is taken between the two
sections, and from it two straight lines are drawn cutting each of the sections, and as the lines between one section
and the point are to the lines between the other section and the same point, so are the lines greater than those cut
off between the opposite sections to their excesses, the line drawn through the ends of the greater lines will meet
the sections, and the lines drawn from the meeting points to the point taken will touch the curves." The proof takes
Δ first within the angle contained by the asymptotes (IV.19, IV.20 the other positions); both points of contact are
then on the section nearer Δ. -/
def c43 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (D C E F C' E' F' : Pt),
    Between f D → InAngles f D →
    C ∈ Sec f .hyn → E ∈ Sec f .hyp → C' ∈ Sec f .hyn → E' ∈ Sec f .hyp → E' ∉ Ln D E →
    Sbtw ℝ C D E → Sbtw ℝ D E F → dist C F / dist F E = dist C D / dist D E →
    Sbtw ℝ C' D E' → Sbtw ℝ D E' F' → dist C' F' / dist F' E' = dist C' D / dist D E' →
    ∃ A A', A ≠ A' ∧ A ∈ Sec f .hyp ∧ A' ∈ Sec f .hyp ∧ A ∈ Ln F F' ∧ A' ∈ Ln F F' ∧
      Touch f .hyp D A ∧ Touch f .hyp D A'

theorem c43_true : c43 := by
  intro f D C E F C' E' F' hbt hang hC hE hC' hE' hl h1 h2 hr h1' h2' hr'
  have hQD := qpos_between hbt
  obtain ⟨hPF, hQF, hF0, ⟨τ, hτ, hFτ⟩⟩ := secant_out hC.1 hC.2 hE.1 hE.2 h1 h2 hr hQD
  obtain ⟨hPF', -, -, ⟨τ', hτ', hF'τ⟩⟩ := secant_out hC'.1 hC'.2 hE'.1 hE'.2 h1' h2' hr' hQD
  have hne := ne_of_lines hFτ hF'τ hτ' hl
  have hdF := sign_polar hPF hQF.le hang
  have hd0 : 0 < (f.symm D) 0 := by
    by_contra h
    push Not at h
    nlinarith
  refine famT2 hPF hPF' hQF hQD
    (aq_pos (Or.inr (Or.inr ⟨Or.inl rfl, hang⟩)) hPF hPF' (f.symm.injective.ne hne)) ?_
  intro x hx hpx
  have := sign_polar hpx hx.le hang
  show 0 < x 0
  by_contra h
  push Not at h
  nlinarith

/-- apollonius-conics-books-i-iv-iv-19 (*Conics* IV.19). "Let the point Δ be taken in the angle adjacent to the angle
contained by the asymptotes, and let the lines be drawn cutting the sections and divided as said. I say that the line
through K, H, produced, will meet each of the opposite sections, and the lines from the meeting points to Δ will
touch the sections." -/
def c44 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (D C E F C' E' F' : Pt),
    Between f D → Adj f D →
    C ∈ Sec f .hyn → E ∈ Sec f .hyp → C' ∈ Sec f .hyn → E' ∈ Sec f .hyp → E' ∉ Ln D E →
    Sbtw ℝ C D E → Sbtw ℝ D E F → dist C F / dist F E = dist C D / dist D E →
    Sbtw ℝ C' D E' → Sbtw ℝ D E' F' → dist C' F' / dist F' E' = dist C' D / dist D E' →
    ∃ A A', A ∈ Sec f .hyp ∧ A' ∈ Sec f .hyn ∧ A ∈ Ln F F' ∧ A' ∈ Ln F F' ∧
      Touch f .hyp D A ∧ Touch f .hyn D A'

theorem c44_true : c44 := by
  intro f D C E F C' E' F' _ hadj hC hE hC' hE' hl h1 h2 hr h1' h2' hr'
  have hQD := qpos_adj hadj
  obtain ⟨hPF, -, -, ⟨τ, hτ, hFτ⟩⟩ := secant_out hC.1 hC.2 hE.1 hE.2 h1 h2 hr hQD
  obtain ⟨hPF', -, -, ⟨τ', hτ', hF'τ⟩⟩ := secant_out hC'.1 hC'.2 hE'.1 hE'.2 h1' h2' hr' hQD
  exact famT2adj hPF hPF' (ne_of_lines hFτ hF'τ hτ' hl) hadj

/-- apollonius-conics-books-i-iv-iv-20 (*Conics* IV.20). "If the point taken is on one of the asymptotes, and the rest
are done the same, the line drawn through the ends of the excesses will be parallel to the asymptote on which the
point is, and the line from the point to the meeting of the section and the line drawn through the ends will touch
the section." -/
def c45 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (s : ℝ), (s = 1 ∨ s = -1) → ∀ D C E F C' E' F' : Pt,
    Between f D → OnAsym f s D →
    C ∈ Sec f .hyn → E ∈ Sec f .hyp → C' ∈ Sec f .hyn → E' ∈ Sec f .hyp → E' ∉ Ln D E →
    Sbtw ℝ C D E → Sbtw ℝ D E F → dist C F / dist F E = dist C D / dist D E →
    Sbtw ℝ C' D E' → Sbtw ℝ D E' F' → dist C' F' / dist F' E' = dist C' D / dist D E' →
    ParAsym f s F F' ∧ ∃ A, A ∈ Sec f .hyp ∧ A ∈ Ln F F' ∧ Touch f .hyp D A

theorem c45_true : c45 := by
  intro f s hs D C E F C' E' F' _ hD hC hE hC' hE' hl h1 h2 hr h1' h2' hr'
  have hQD := qpos_asym hs hD
  obtain ⟨hPF, hQF, hF0, ⟨τ, hτ, hFτ⟩⟩ := secant_out hC.1 hC.2 hE.1 hE.2 h1 h2 hr hQD
  obtain ⟨hPF', -, -, ⟨τ', hτ', hF'τ⟩⟩ := secant_out hC'.1 hC'.2 hE'.1 hE'.2 h1' h2' hr' hQD
  have hne := ne_of_lines hFτ hF'τ hτ' hl
  have hd0 := d0_of_inside hs hD hPF hQF hF0
  exact ⟨famPar hs hD hPF hPF' hne, famAsym hs hD hd0 hPF hPF' hne⟩

/-- apollonius-conics-books-i-iv-iv-21 (*Conics* IV.21). "Let again A, B be opposite sections, and the point Δ on one
of the asymptotes, and let ΔBK meet the section in one point only, B, being parallel to the other asymptote, and ΓΔΘ
meet each of the sections, and let ΓH be to HΘ as ΓΔ to ΔΘ, and BK be equal to ΔB. I say that the line through the
points K, H will meet the section and be parallel to the asymptote on which Δ is, and the line drawn from the meeting
point to Δ will touch the section." -/
def c46 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (s : ℝ), (s = 1 ∨ s = -1) → ∀ D B K G Th H : Pt,
    OnAsym f s D → B ∈ Sec f .hyp → ParAsym f (-s) D B → Sbtw ℝ D B K → dist B K = dist D B →
    G ∈ Sec f .hyn → Th ∈ Sec f .hyp → Sbtw ℝ G D Th → H ∈ Ln G Th → H ≠ D →
    dist G H / dist H Th = dist G D / dist D Th →
    (∃ A, A ∈ Sec f .hyp ∧ A ∈ Ln K H ∧ Touch f .hyp D A) ∧ ParAsym f s K H

theorem c46_true : c46 := by
  intro f s hs D B K G Th H hD hB hpar h3 hd hG hTh h1 hH hHD hr
  have hQD := qpos_asym hs hD
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨hPK, -, hK2⟩ := dbl hB.1 (aq0 hs' hpar) h3 hd
  obtain ⟨hPH, hαH⟩ := secant_ext hG.1 hTh.1 h1 hH hHD hr hQD
  have hne : K ≠ H := by
    intro h; apply hαH; rw [← h, hK2, Aq_smul, aq0 hs' hpar, mul_zero]
  have hd0 : 0 < (f.symm D) 0 := by
    have hp := hpar.2
    simp only [PiLp.sub_apply] at hp
    exact d0_of_par hs hD hB.1 hB.2 hp
  exact ⟨famAsym hs hD hd0 hPK hPH hne, famPar hs hD hPK hPH hne⟩

/-- apollonius-conics-books-i-iv-iv-22 (*Conics* IV.22). "Let likewise the opposite sections and the asymptotes be,
and the point Δ taken likewise, and ΓΔΘ cutting the sections, and ΔB parallel to one of the asymptotes, and let ΓΗ be
to HΘ as ΓΔ to ΔΘ, and BK equal to ΔB. I say that the line through K, H will meet each of the opposite sections, and
the lines from the meeting points to Δ will touch the opposite sections." Δ is taken in an angle adjacent to the angle
of the asymptotes, the only position in which the line through K, H meets both sections (on an asymptote, IV.21, it
meets only one). -/
def c47 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (s : ℝ), (s = 1 ∨ s = -1) → ∀ D B K G Th H : Pt,
    Adj f D → (B ∈ Sec f .hyp ∨ B ∈ Sec f .hyn) → ParAsym f s D B → Sbtw ℝ D B K → dist B K = dist D B →
    G ∈ Sec f .hyn → Th ∈ Sec f .hyp → Sbtw ℝ G D Th → H ∈ Ln G Th → H ≠ D →
    dist G H / dist H Th = dist G D / dist D Th →
    ∃ A A', A ∈ Sec f .hyp ∧ A' ∈ Sec f .hyn ∧ A ∈ Ln K H ∧ A' ∈ Ln K H ∧
      Touch f .hyp D A ∧ Touch f .hyn D A'

theorem c47_true : c47 := by
  intro f s hs D B K G Th H hadj hB hpar h3 hd hG hTh h1 hH hHD hr
  have hQD := qpos_adj hadj
  have hQB : Q .hyp (f.symm B) = 0 := by rcases hB with h | h; exact h.1; exact h.1
  obtain ⟨hPK, -, hK2⟩ := dbl hQB (aq0 hs hpar) h3 hd
  obtain ⟨hPH, hαH⟩ := secant_ext hG.1 hTh.1 h1 hH hHD hr hQD
  have hne : K ≠ H := by
    intro h; apply hαH; rw [← h, hK2, Aq_smul, aq0 hs hpar, mul_zero]
  exact famT2adj hPK hPH hne hadj

/-- apollonius-conics-books-i-iv-iv-23 (*Conics* IV.23). "Let again A, B be opposite sections, and the point Δ in the
angle adjacent to the angle contained by the asymptotes, and let BΔ be drawn cutting the section B in one point only,
parallel to the other asymptote, and ΔA cutting the section A likewise, and let ΔB be equal to BH, and ΔA to AK. I
say that the line through K, H meets the sections, and the lines drawn from the meeting points to Δ will touch the
sections." -/
def c48 : Prop :=
  ∀ (f : Pt ≃ᵃ[ℝ] Pt) (s : ℝ), (s = 1 ∨ s = -1) → ∀ D B A H K : Pt,
    Adj f D → B ∈ Sec f .hyp → ParAsym f s D B → A ∈ Sec f .hyn → ParAsym f (-s) D A →
    Sbtw ℝ D B H → dist B H = dist D B → Sbtw ℝ D A K → dist A K = dist D A →
    ∃ X Y, X ∈ Sec f .hyp ∧ Y ∈ Sec f .hyn ∧ X ∈ Ln K H ∧ Y ∈ Ln K H ∧
      Touch f .hyp D X ∧ Touch f .hyn D Y

theorem c48_true : c48 := by
  intro f s hs D B A H K hadj hB hparB hA hparA h3 hd3 h4 hd4
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨hPH, -, hH2⟩ := dbl hB.1 (aq0 hs hparB) h3 hd3
  obtain ⟨hPK, -, hK2⟩ := dbl hA.1 (aq0 hs' hparA) h4 hd4
  have hne : K ≠ H := by
    intro h
    have e : f.symm A - f.symm D = f.symm B - f.symm D := by
      have : (2 : ℝ) • (f.symm A - f.symm D) = (2 : ℝ) • (f.symm B - f.symm D) := by rw [← hK2, ← hH2, h]
      exact smul_right_injective _ two_ne_zero this
    have hb1 := hparB.2
    have ha1 := hparA.2
    rw [e] at ha1
    have hu0 : (f.symm B - f.symm D) 0 = 0 := by rcases hs with rfl | rfl <;> linarith
    have hu1 : (f.symm B - f.symm D) 1 = 0 := by rw [hb1, hu0, mul_zero]
    apply hparB.1
    apply f.symm.injective
    simp only [PiLp.sub_apply] at hu0 hu1
    ext i
    fin_cases i
    · simp; linarith
    · simp; linarith
  exact famT2adj hPK hPH hne hadj

/-- apollonius-conics-books-i-iv-iv-24 (*Conics* IV.24). "A section of a cone does not meet a section of a cone or the
circumference of a circle in such a way that a part is the same and a part is not common." A common part is an arc of
the one (the part of it within some disc about one of its points) lying on the other. -/
def c49 : Prop :=
  ∀ (f₁ f₂ : Pt ≃ᵃ[ℝ] Pt) (k₁ k₂ : Kind), k₁ ≠ .hyn → k₂ ≠ .hyn →
    (∃ X ∈ Sec f₁ k₁, ∃ ε > 0, Sec f₁ k₁ ∩ Metric.ball X ε ⊆ Sec f₂ k₂) → Sec f₁ k₁ = Sec f₂ k₂

/-- apollonius-conics-books-i-iv-iv-25 (*Conics* IV.25). "A section of a cone does not cut a section of a cone or the
circumference of a circle in more than four points." -/
def c50 : Prop :=
  ∀ (f₁ f₂ : Pt ≃ᵃ[ℝ] Pt) (k₁ k₂ : Kind), k₁ ≠ .hyn → k₂ ≠ .hyn →
    Sec f₁ k₁ ≠ Sec f₂ k₂ → (Sec f₁ k₁ ∩ Sec f₂ k₂).encard ≤ 4

end OldestOpen.Listed.r3u21
