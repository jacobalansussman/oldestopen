import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Unit r3u20, half b: Apollonius, *Conics* III.7–31 (Heiberg)

Conventions (beyond `OldestOpen.Euclid.Basic`):
* A frame is a point `O` and two vectors `u`, `v` with `cr u v ≠ 0` (`cr` the cross product); the coordinates
  of a point `X` in it are `cx O u v X`, `cy O u v X` (so `X = O + cx • u + cy • v`), those of a vector `w` are
  `dx u v w`, `dy u v w`. Every conic section of the plane is, in a suitable frame, one of:
  - an ellipse or circle `Ell`: `x² + y² = 1`, within it `x² + y² < 1`;
  - a parabola `Par`: `y² = x`, within it `y² < x`;
  - a hyperbola (one section) `Br O u v 1`: `x² - y² = 1, x > 0`, within it `x² - y² > 1, x > 0`.
  Opposite sections are `Br O u v 1` and `Br O u v (-1)` (`x < 0`), together `Hyp O u v`; `O` is their centre,
  `O ± u` the ends of a transverse diameter and `O ± v` the ends of its conjugate (upright, "recta") diameter.
  Conjugate opposite sections add `Cnj O u v`: `y² - x² = 1`, whose sections are `CBr O u v 1` (`y > 0`) and
  `CBr O u v (-1)` (`y < 0`). The asymptotes (II.1) are the lines through `O` in the directions `u + v`, `u - v`.
  The quadratic `ev a b c d O u v X = a x² + b y² + c x + d` describes all of these.
* A line through `B` in direction `τ ≠ 0` *touches* a section at `B` (Apollonius's definition: it meets the section
  and, produced, does not fall within it) when `B` is on the section and no point `B + s τ` lies within
  (`Touches`). "`P` on the line through `X` parallel to `TA`" is `P = X + s • (T - A)`.
* Rectangles and squares on segments are products of lengths; "as the squares to one another, so the rectangles"
  is an equation of quotients. Triangle areas are areas (Lebesgue measure) of convex hulls.
* III.22 (`c41`): the upright side (latus rectum) `p` of the figure on the diameter `AB` is given by its symptom
  (I.21): for every point `Y` of the sections and `V` on `AB` with `VY` drawn ordinatewise (parallel to the tangent
  at `A`), `VY² : AV·VB = p : AB`.
* III.27 (`c46`): the figure on a diameter `d` of an ellipse is the rectangle of `d` and its upright side `p`, and
  `p · d = d'²` (`d'` the conjugate diameter, I.15); a figure similar and similarly placed on a segment `s` has
  area `s² · p / d = s² · d'² / d²`.
* III.8, III.9 (records c27, c28) are not stated: their conclusions name the compared quadrilaterals only by
  letters of the lost figure (and the letters in this text are corrupt). III.7, III.10–12, III.14, III.15 (c26,
  c29–c31, c33, c34) are verbal and are stated: a quadrilateral is a genuine one (`ConvQuad4`, its diagonals
  cross; the quadrilaterals here are trapezia, convex whenever they are simple), measured as the area of the
  region; "differs by" is the absolute difference, except where the author's proof fixes the order (III.11).
-/

namespace OldestOpen.Listed.r3u20

open OldestOpen.Euclid

namespace Hb

/-- Cross product of two plane vectors. -/
def cr (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

/-- First coordinate of `X` in the frame `(O, u, v)`. -/
noncomputable def cx (O u v X : Pt) : ℝ := cr (X - O) v / cr u v
/-- Second coordinate of `X` in the frame `(O, u, v)`. -/
noncomputable def cy (O u v X : Pt) : ℝ := cr u (X - O) / cr u v
/-- First coordinate of the vector `w` in the basis `(u, v)`. -/
noncomputable def dx (u v w : Pt) : ℝ := cr w v / cr u v
/-- Second coordinate of the vector `w` in the basis `(u, v)`. -/
noncomputable def dy (u v w : Pt) : ℝ := cr u w / cr u v

/-- The quadratic `a x² + b y² + c x + d` at `X`. -/
noncomputable def ev (a b c d : ℝ) (O u v X : Pt) : ℝ :=
  a * cx O u v X ^ 2 + b * cy O u v X ^ 2 + c * cx O u v X + d
/-- Its quadratic part on a vector. -/
noncomputable def Qd (a b : ℝ) (u v w : Pt) : ℝ := a * dx u v w ^ 2 + b * dy u v w ^ 2
/-- Its derivative at `X` in the direction `w`. -/
noncomputable def Ld (a b c : ℝ) (O u v X w : Pt) : ℝ :=
  2 * a * cx O u v X * dx u v w + 2 * b * cy O u v X * dy u v w + c * dx u v w

/-- Ellipse (or circle). -/
def Ell (O u v : Pt) : Set Pt := {X | ev 1 1 0 (-1) O u v X = 0}
/-- Within the ellipse. -/
def EllIn (O u v : Pt) : Set Pt := {X | ev 1 1 0 (-1) O u v X < 0}
/-- Parabola. -/
def Par (O u v : Pt) : Set Pt := {X | ev 0 1 (-1) 0 O u v X = 0}
/-- Within the parabola. -/
def ParIn (O u v : Pt) : Set Pt := {X | ev 0 1 (-1) 0 O u v X < 0}
/-- Opposite sections (both). -/
def Hyp (O u v : Pt) : Set Pt := {X | ev (-1) 1 0 1 O u v X = 0}
/-- One of the opposite sections (`σ = 1`: `x > 0`; `σ = -1`: `x < 0`). -/
def Br (O u v : Pt) (σ : ℝ) : Set Pt := {X | ev (-1) 1 0 1 O u v X = 0 ∧ 0 < σ * cx O u v X}
/-- Within that section. -/
def BrIn (O u v : Pt) (σ : ℝ) : Set Pt := {X | ev (-1) 1 0 1 O u v X < 0 ∧ 0 < σ * cx O u v X}
/-- The conjugate opposite sections `y² - x² = 1` (both). -/
def Cnj (O u v : Pt) : Set Pt := {X | ev 1 (-1) 0 1 O u v X = 0}
/-- One of the conjugate sections (`σ = 1`: `y > 0`; `σ = -1`: `y < 0`). -/
def CBr (O u v : Pt) (σ : ℝ) : Set Pt := {X | ev 1 (-1) 0 1 O u v X = 0 ∧ 0 < σ * cy O u v X}
/-- Within that conjugate section. -/
def CBrIn (O u v : Pt) (σ : ℝ) : Set Pt := {X | ev 1 (-1) 0 1 O u v X < 0 ∧ 0 < σ * cy O u v X}

/-- A section of a cone or the circumference of a circle `K`, with `I` the region within it. -/
def Sect (K I : Set Pt) : Prop :=
  ∃ O u v : Pt, cr u v ≠ 0 ∧
    ((K = Ell O u v ∧ I = EllIn O u v) ∨ (K = Par O u v ∧ I = ParIn O u v) ∨
      (K = Br O u v 1 ∧ I = BrIn O u v 1))

/-- The line through `B` in direction `τ` touches the section `K` (within it `I`) at `B`. -/
def Touches (K I : Set Pt) (B τ : Pt) : Prop := B ∈ K ∧ τ ≠ 0 ∧ ∀ s : ℝ, B + s • τ ∉ I

/-- The upright side `p` of the figure on the diameter `AB` of the opposite sections `Hyp O u v`, ordinates in
direction `τ` (by the symptom I.21). -/
def Upright (O u v A B τ : Pt) (p : ℝ) : Prop :=
  0 < p ∧ ∀ Y V : Pt, Y ∈ Hyp O u v → (∃ t : ℝ, V = A + t • (B - A)) → (∃ s : ℝ, Y = V + s • τ) →
    dist V Y ^ 2 * dist A B = p * (dist A V * dist V B)

/-! Lemmas. -/

lemma cx_add (O u v X w : Pt) (s : ℝ) : cx O u v (X + s • w) = cx O u v X + s * dx u v w := by
  simp only [cx, dx, cr, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma cy_add (O u v X w : Pt) (s : ℝ) : cy O u v (X + s • w) = cy O u v X + s * dy u v w := by
  simp only [cy, dy, cr, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma dx_sub (O : Pt) {u v : Pt} (X Y : Pt) : dx u v (Y - X) = cx O u v Y - cx O u v X := by
  simp only [cx, dx, cr, PiLp.sub_apply]; ring

lemma dy_sub (O : Pt) {u v : Pt} (X Y : Pt) : dy u v (Y - X) = cy O u v Y - cy O u v X := by
  simp only [cy, dy, cr, PiLp.sub_apply]; ring

lemma dx_smul (u v w : Pt) (h : ℝ) : dx u v (h • w) = h * dx u v w := by
  simp only [dx, cr, PiLp.smul_apply, smul_eq_mul]; ring

lemma dy_smul (u v w : Pt) (h : ℝ) : dy u v (h • w) = h * dy u v w := by
  simp only [dy, cr, PiLp.smul_apply, smul_eq_mul]; ring

lemma cx_self (O u v : Pt) : cx O u v O = 0 := by simp [cx, cr]

lemma cy_self (O u v : Pt) : cy O u v O = 0 := by simp [cy, cr]

lemma dx_u {u v : Pt} (huv : cr u v ≠ 0) : dx u v u = 1 := div_self huv
lemma dy_u (u v : Pt) : dy u v u = 0 := by
  simp only [dy, cr]; rw [mul_comm (u 0) (u 1), sub_self, zero_div]
lemma dx_v (u v : Pt) : dx u v v = 0 := by
  simp only [dx, cr]; rw [mul_comm (v 0) (v 1), sub_self, zero_div]
lemma dy_v {u v : Pt} (huv : cr u v ≠ 0) : dy u v v = 1 := div_self huv

lemma dx_upv {u v : Pt} (huv : cr u v ≠ 0) : dx u v (u + v) = 1 := by
  rw [dx, div_eq_iff huv]; simp only [cr, PiLp.add_apply]; ring
lemma dy_upv {u v : Pt} (huv : cr u v ≠ 0) : dy u v (u + v) = 1 := by
  rw [dy, div_eq_iff huv]; simp only [cr, PiLp.add_apply]; ring
lemma dx_umv {u v : Pt} (huv : cr u v ≠ 0) : dx u v (u - v) = 1 := by
  rw [dx, div_eq_iff huv]; simp only [cr, PiLp.sub_apply]; ring
lemma dy_umv {u v : Pt} (huv : cr u v ≠ 0) : dy u v (u - v) = -1 := by
  rw [dy, div_eq_iff huv]; simp only [cr, PiLp.sub_apply]; ring

lemma cr_frame {u v : Pt} (huv : cr u v ≠ 0) (w₁ w₂ : Pt) :
    cr w₁ w₂ = (dx u v w₁ * dy u v w₂ - dy u v w₁ * dx u v w₂) * cr u v := by
  unfold dx dy; field_simp; unfold cr; ring

lemma ev_add (a b c d : ℝ) (O u v X w : Pt) (s : ℝ) :
    ev a b c d O u v (X + s • w) = Qd a b u v w * s ^ 2 + Ld a b c O u v X w * s + ev a b c d O u v X := by
  simp only [ev, Qd, Ld, cx_add, cy_add]; ring

lemma Ld_add (a b c : ℝ) (O u v X w τ : Pt) (t : ℝ) :
    Ld a b c O u v (X + t • w) τ = Ld a b c O u v X τ +
      t * (2 * a * dx u v w * dx u v τ + 2 * b * dy u v w * dy u v τ) := by
  simp only [Ld, cx_add, cy_add]; ring

lemma Qd_u {u v : Pt} (huv : cr u v ≠ 0) (a b : ℝ) : Qd a b u v u = a := by
  simp only [Qd, dx_u huv, dy_u]; ring
lemma Qd_v {u v : Pt} (huv : cr u v ≠ 0) (a b : ℝ) : Qd a b u v v = b := by
  simp only [Qd, dx_v, dy_v huv]; ring
lemma Ld_u {u v : Pt} (huv : cr u v ≠ 0) (a b c : ℝ) (O X : Pt) :
    Ld a b c O u v X u = 2 * a * cx O u v X + c := by
  simp only [Ld, dx_u huv, dy_u]; ring
lemma Ld_v {u v : Pt} (huv : cr u v ≠ 0) (a b c : ℝ) (O X : Pt) :
    Ld a b c O u v X v = 2 * b * cy O u v X := by
  simp only [Ld, dx_v, dy_v huv]; ring

lemma Qd_neg (u v w : Pt) : Qd 1 (-1) u v w = -Qd (-1) 1 u v w := by unfold Qd; ring

lemma dAdd (X w : Pt) (s : ℝ) : dist X (X + s • w) = |s| * ‖w‖ := by
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]

lemma dAdd2 (X w : Pt) (s t : ℝ) : dist (X + s • w) (X + t • w) = |s - t| * ‖w‖ := by
  rw [dist_eq_norm, show X + s • w - (X + t • w) = (s - t) • w by rw [sub_smul]; abel, norm_smul,
    Real.norm_eq_abs]

lemma dEnd (A B : Pt) (t : ℝ) : dist (A + t • (B - A)) B = |t - 1| * ‖B - A‖ := by
  rw [dist_eq_norm, show A + t • (B - A) - B = (t - 1) • (B - A) by module, norm_smul, Real.norm_eq_abs]

lemma dTwo (E w : Pt) : dist (E + w) (E - w) = 2 * ‖w‖ := by
  rw [dist_eq_norm, show E + w - (E - w) = (2 : ℝ) • w by module, norm_smul, Real.norm_eq_abs, abs_two]

lemma dOne (E w : Pt) : dist (E + w) E = ‖w‖ := by rw [dist_eq_norm, add_sub_cancel_left]

lemma kvieta {Q L E s t : ℝ} (hs : Q * s ^ 2 + L * s + E = 0) (ht : Q * t ^ 2 + L * t + E = 0)
    (hst : s ≠ t) : Q * (s + t) + L = 0 ∧ E = Q * s * t := by
  have h1 : Q * (s + t) + L = 0 := by
    have := sub_ne_zero.2 hst
    apply mul_left_cancel₀ this; linear_combination hs - ht
  exact ⟨h1, by linear_combination hs - s * h1⟩

lemma kchord {a b c d : ℝ} {O u v X w : Pt} {s t : ℝ} (hs : ev a b c d O u v (X + s • w) = 0)
    (ht : ev a b c d O u v (X + t • w) = 0) (hst : s ≠ t) : ev a b c d O u v X = Qd a b u v w * s * t := by
  rw [ev_add] at hs ht; exact (kvieta hs ht hst).2

lemma ktanpow {a b c d : ℝ} {O u v A w : Pt} (hA : ev a b c d O u v A = 0) (hL : Ld a b c O u v A w = 0)
    (s : ℝ) : ev a b c d O u v (A + s • w) = Qd a b u v w * s ^ 2 := by
  rw [ev_add, hA, hL]; ring

lemma kone (A T : Pt) : A + (1 : ℝ) • (T - A) = T := by rw [one_smul]; abel

lemma ktanT {a b c d : ℝ} {O u v A T : Pt} (hA : ev a b c d O u v A = 0)
    (hL : Ld a b c O u v A (T - A) = 0) : ev a b c d O u v T = Qd a b u v (T - A) := by
  have h := ktanpow hA hL 1
  rwa [kone, one_pow, mul_one] at h

lemma knear (p q : ℝ) (hp : 0 < p) : ∃ ε > 0, ∀ s : ℝ, |s| < ε → 0 < p + s * q := by
  refine ⟨p / (|q| + 1), by positivity, fun s hs => ?_⟩
  have h1 : |s * q| < p := by
    rw [abs_mul]
    calc |s| * |q| ≤ |s| * (|q| + 1) := by nlinarith [abs_nonneg s]
      _ < p / (|q| + 1) * (|q| + 1) := by apply mul_lt_mul_of_pos_right hs; positivity
      _ = p := div_mul_cancel₀ p (by positivity)
  linarith [neg_abs_le (s * q)]

lemma near_cx {O u v A : Pt} {σ : ℝ} (w : Pt) (h : 0 < σ * cx O u v A) :
    ∃ ε > 0, ∀ s : ℝ, |s| < ε → 0 < σ * cx O u v (A + s • w) := by
  obtain ⟨ε, hε, H⟩ := knear _ (σ * dx u v w) h
  exact ⟨ε, hε, fun s hs => by have := H s hs; rw [cx_add]; linarith⟩

lemma near_cy {O u v A : Pt} {σ : ℝ} (w : Pt) (h : 0 < σ * cy O u v A) :
    ∃ ε > 0, ∀ s : ℝ, |s| < ε → 0 < σ * cy O u v (A + s • w) := by
  obtain ⟨ε, hε, H⟩ := knear _ (σ * dy u v w) h
  exact ⟨ε, hε, fun s hs => by have := H s hs; rw [cy_add]; linarith⟩

lemma neg_step (Q L ε : ℝ) (hε : 0 < ε) (hL : L ≠ 0) : ∃ s : ℝ, |s| < ε ∧ Q * s ^ 2 + L * s < 0 := by
  have hk0 : 0 < min (1 / (|Q| + 1)) (ε / (2 * (|L| + 1))) := lt_min (by positivity) (by positivity)
  obtain ⟨k, hk, hQk, hLk⟩ : ∃ k : ℝ, 0 < k ∧ Q * k < 1 ∧ |L| * k < ε := by
    refine ⟨_, hk0, ?_, ?_⟩
    · have h1 := min_le_left (1 / (|Q| + 1)) (ε / (2 * (|L| + 1)))
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [le_abs_self Q, abs_nonneg Q]
    · have h1 := min_le_right (1 / (|Q| + 1)) (ε / (2 * (|L| + 1)))
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [abs_nonneg L]
  refine ⟨-(L * k), by rw [abs_neg, abs_mul, abs_of_pos hk]; exact hLk, ?_⟩
  have hL2 : 0 < L ^ 2 := lt_of_le_of_ne (sq_nonneg L) (Ne.symm (pow_ne_zero 2 hL))
  nlinarith [mul_pos (mul_pos hL2 hk) (sub_pos.2 hQk)]

lemma ktan0 {a b c d : ℝ} {O u v A w : Pt} {G : Pt → Prop}
    (hA : ev a b c d O u v A = 0) (hG : ∃ ε > 0, ∀ s : ℝ, |s| < ε → G (A + s • w))
    (hno : ∀ s : ℝ, ¬ (ev a b c d O u v (A + s • w) < 0 ∧ G (A + s • w))) :
    Ld a b c O u v A w = 0 := by
  obtain ⟨ε, hε, hG⟩ := hG
  by_contra hL
  obtain ⟨s, hs, hneg⟩ := neg_step (Qd a b u v w) (Ld a b c O u v A w) ε hε hL
  apply hno s
  refine ⟨?_, hG s hs⟩
  rw [ev_add, hA]; linarith

lemma tan_br {O u v A τ : Pt} {σ : ℝ} (h : Touches (Br O u v σ) (BrIn O u v σ) A τ) :
    Ld (-1) 1 0 O u v A τ = 0 :=
  ktan0 (G := fun X => 0 < σ * cx O u v X) h.1.1 (near_cx τ h.1.2) (fun s hs => h.2.2 s hs)

lemma tan_cbr {O u v A τ : Pt} {σ : ℝ} (h : Touches (CBr O u v σ) (CBrIn O u v σ) A τ) :
    Ld 1 (-1) 0 O u v A τ = 0 :=
  ktan0 (G := fun X => 0 < σ * cy O u v X) h.1.1 (near_cy τ h.1.2) (fun s hs => h.2.2 s hs)

lemma tan_ell {O u v A τ : Pt} (h : Touches (Ell O u v) (EllIn O u v) A τ) : Ld 1 1 0 O u v A τ = 0 :=
  ktan0 (G := fun _ => True) (h.1 : ev 1 1 0 (-1) O u v A = 0) ⟨1, one_pos, fun _ _ => trivial⟩
    (fun s hs => h.2.2 s hs.1)

lemma tan_par {O u v A τ : Pt} (h : Touches (Par O u v) (ParIn O u v) A τ) : Ld 0 1 (-1) O u v A τ = 0 :=
  ktan0 (G := fun _ => True) (h.1 : ev 0 1 (-1) 0 O u v A = 0) ⟨1, one_pos, fun _ _ => trivial⟩
    (fun s hs => h.2.2 s hs.1)

lemma w_zero {u v w : Pt} (huv : cr u v ≠ 0) (h1 : dx u v w = 0) (h2 : dy u v w = 0) : w = 0 := by
  have a : cr w v = 0 := by rw [dx, div_eq_zero_iff] at h1; tauto
  have b : cr u w = 0 := by rw [dy, div_eq_zero_iff] at h2; tauto
  unfold cr at a b huv
  have e0 : w 0 = 0 := by
    apply mul_left_cancel₀ huv; linear_combination (u 0) * a + (v 0) * b
  have e1 : w 1 = 0 := by
    apply mul_left_cancel₀ huv; linear_combination (u 1) * a + (v 1) * b
  ext i; fin_cases i <;> simp [e0, e1]

lemma nd_hyp {O u v : Pt} (huv : cr u v ≠ 0) : ∀ X w : Pt, ev (-1) 1 0 1 O u v X = 0 →
    Ld (-1) 1 0 O u v X w = 0 → Qd (-1) 1 u v w = 0 → w = 0 := by
  intro X w hX hL hQ
  unfold ev at hX; unfold Ld at hL; unfold Qd at hQ
  have hp : dx u v w ^ 2 = 0 := by
    linear_combination dx u v w ^ 2 * hX + (-(cx O u v X * dx u v w + cy O u v X * dy u v w) / 2) * hL +
      cy O u v X ^ 2 * hQ
  have hp' : dx u v w = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hp
  have hq : dy u v w ^ 2 = 0 := by linear_combination hQ + hp
  exact w_zero huv hp' (pow_eq_zero_iff two_ne_zero |>.1 hq)

lemma nd_cnj {O u v : Pt} (huv : cr u v ≠ 0) : ∀ X w : Pt, ev 1 (-1) 0 1 O u v X = 0 →
    Ld 1 (-1) 0 O u v X w = 0 → Qd 1 (-1) u v w = 0 → w = 0 := by
  intro X w hX hL hQ
  unfold ev at hX; unfold Ld at hL; unfold Qd at hQ
  have hp : dx u v w ^ 2 = 0 := by
    linear_combination dx u v w ^ 2 * hX - (cx O u v X * dx u v w + cy O u v X * dy u v w) / 2 * hL +
      cy O u v X ^ 2 * hQ
  have hp' : dx u v w = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hp
  have hq : dy u v w ^ 2 = 0 := by linear_combination -hQ + hp
  exact w_zero huv hp' (pow_eq_zero_iff two_ne_zero |>.1 hq)

lemma nd_ell {O u v : Pt} (huv : cr u v ≠ 0) : ∀ X w : Pt, ev 1 1 0 (-1) O u v X = 0 →
    Ld 1 1 0 O u v X w = 0 → Qd 1 1 u v w = 0 → w = 0 := by
  intro X w _ _ hQ
  unfold Qd at hQ
  have hp : dx u v w ^ 2 = 0 := by nlinarith [sq_nonneg (dx u v w), sq_nonneg (dy u v w)]
  have hq : dy u v w ^ 2 = 0 := by nlinarith [sq_nonneg (dx u v w), sq_nonneg (dy u v w)]
  exact w_zero huv (pow_eq_zero_iff two_ne_zero |>.1 hp) (pow_eq_zero_iff two_ne_zero |>.1 hq)

lemma nd_par {O u v : Pt} (huv : cr u v ≠ 0) : ∀ X w : Pt, ev 0 1 (-1) 0 O u v X = 0 →
    Ld 0 1 (-1) O u v X w = 0 → Qd 0 1 u v w = 0 → w = 0 := by
  intro X w _ hL hQ
  unfold Qd at hQ; unfold Ld at hL
  have hq : dy u v w = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hQ)
  have hp : dx u v w = 0 := by rw [hq] at hL; linear_combination -hL
  exact w_zero huv hp hq

lemma sect_data {K I : Set Pt} (h : Sect K I) : ∃ (a b c d : ℝ) (O u v : Pt), cr u v ≠ 0 ∧
    (∀ X ∈ K, ev a b c d O u v X = 0) ∧
    (∀ A τ, Touches K I A τ → Ld a b c O u v A τ = 0) ∧
    (∀ X w, ev a b c d O u v X = 0 → Ld a b c O u v X w = 0 → Qd a b u v w = 0 → w = 0) := by
  obtain ⟨O, u, v, huv, h⟩ := h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, 1, 0, -1, O, u, v, huv, fun X hX => hX, fun A τ h => tan_ell h, nd_ell huv⟩
  · exact ⟨0, 1, -1, 0, O, u, v, huv, fun X hX => hX, fun A τ h => tan_par h, nd_par huv⟩
  · exact ⟨-1, 1, 0, 1, O, u, v, huv, fun X hX => hX.1, fun A τ h => tan_br h, nd_hyp huv⟩

lemma core16 {a b c d : ℝ} {O u v T A B : Pt} {s t r : ℝ}
    (hnd : ∀ X w, ev a b c d O u v X = 0 → Ld a b c O u v X w = 0 → Qd a b u v w = 0 → w = 0)
    (eA : ev a b c d O u v A = 0) (eB : ev a b c d O u v B = 0)
    (hLA : Ld a b c O u v A (T - A) = 0) (hLB : Ld a b c O u v B (T - B) = 0) (hTA : T - A ≠ 0)
    (hP : ev a b c d O u v (B + r • (T - B) + s • (T - A)) = 0)
    (hQ : ev a b c d O u v (B + r • (T - B) + t • (T - A)) = 0) (hst : s ≠ t) (hr : r ≠ 0) :
    dist T A ^ 2 / dist T B ^ 2 = dist (B + r • (T - B)) (B + r • (T - B) + s • (T - A)) *
      dist (B + r • (T - B)) (B + r • (T - B) + t • (T - A)) / dist (B + r • (T - B)) B ^ 2 := by
  have hQA : Qd a b u v (T - A) ≠ 0 := fun h0 => hTA (hnd _ _ eA hLA h0)
  have hEq : Qd a b u v (T - A) = Qd a b u v (T - B) := (ktanT eA hLA).symm.trans (ktanT eB hLB)
  have hv := kchord hP hQ hst
  have eR := ktanpow eB hLB r
  have key : s * t = r ^ 2 := by
    apply mul_left_cancel₀ hQA
    linear_combination -hv + eR - r ^ 2 * hEq
  rw [dist_eq_norm T A, dist_eq_norm T B, dAdd, dAdd, dist_comm (B + r • (T - B)) B, dAdd]
  have habs : |s| * |t| = |r| ^ 2 := by rw [← abs_mul, key, abs_pow]
  have hr2 : |r| ^ 2 ≠ 0 := pow_ne_zero 2 (abs_ne_zero.2 hr)
  rw [show |s| * ‖T - A‖ * (|t| * ‖T - A‖) / (|r| * ‖T - B‖) ^ 2 =
    (|s| * |t|) * ‖T - A‖ ^ 2 / (|r| ^ 2 * ‖T - B‖ ^ 2) by ring, habs, mul_div_mul_left _ _ hr2]

lemma ratio4 {QA QB s1 s2 t1 t2 : ℝ} (wA wB : Pt) (hQ : QA = QB) (hQA : QA ≠ 0)
    (h : QA * s1 * s2 = QB * t1 * t2) (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) :
    ‖wA‖ ^ 2 / ‖wB‖ ^ 2 = |s1| * ‖wA‖ * (|s2| * ‖wA‖) / (|t1| * ‖wB‖ * (|t2| * ‖wB‖)) := by
  have e : s1 * s2 = t1 * t2 := by
    rw [← hQ] at h; apply mul_left_cancel₀ hQA; linear_combination h
  have hm : |s1| * |s2| = |t1| * |t2| := by rw [← abs_mul, ← abs_mul, e]
  have hm0 : |t1| * |t2| ≠ 0 := mul_ne_zero (abs_ne_zero.2 ht1) (abs_ne_zero.2 ht2)
  rw [show |s1| * ‖wA‖ * (|s2| * ‖wA‖) / (|t1| * ‖wB‖ * (|t2| * ‖wB‖)) =
    (|s1| * |s2|) * ‖wA‖ ^ 2 / ((|t1| * |t2|) * ‖wB‖ ^ 2) by ring, hm, mul_div_mul_left _ _ hm0]

lemma chordQ {a b c d : ℝ} {O u v A G : Pt}
    (hnd : ∀ X w, ev a b c d O u v X = 0 → Ld a b c O u v X w = 0 → Qd a b u v w = 0 → w = 0)
    (eA : ev a b c d O u v A = 0) (eG : ev a b c d O u v G = 0) (hne : G - A ≠ 0) :
    Qd a b u v (G - A) ≠ 0 := by
  intro h0
  have h := ev_add a b c d O u v A (G - A) 1
  rw [kone, eG, eA, h0] at h
  exact hne (hnd _ _ eA (by linear_combination -h) h0)

lemma br_ne {O u v X w : Pt} {s t : ℝ} (h1 : X + s • w ∈ Br O u v 1) (h2 : X + t • w ∈ Br O u v (-1)) :
    s ≠ t := by
  rintro rfl; have a := h1.2; have b := h2.2; linarith

lemma br_ne' {O u v A B : Pt} (h1 : A ∈ Br O u v 1) (h2 : B ∈ Br O u v (-1)) : B - A ≠ 0 := by
  intro h; rw [sub_eq_zero] at h; subst h; have a := h1.2; have b := h2.2; linarith

lemma par_ne {X w : Pt} {s t : ℝ} (h : X + s • w ≠ X + t • w) : s ≠ t := by rintro rfl; exact h rfl

lemma par_ne0 {X w : Pt} {s : ℝ} (h : X ≠ X + s • w) : s ≠ 0 := by rintro rfl; apply h; simp

/-- Bisection by the parallel to an asymptote (III.30–31). -/
lemma bisect {O u v : Pt} (huv : cr u v ≠ 0) {T A G w : Pt} {s m μ : ℝ}
    (eA : ev (-1) 1 0 1 O u v A = 0) (eG : ev (-1) 1 0 1 O u v G = 0)
    (LA : Ld (-1) 1 0 O u v A (T - A) = 0) (LG : Ld (-1) 1 0 O u v G (T - G) = 0) (hTA : T - A ≠ 0)
    (hw : w = u + v ∨ w = u - v) (eB : ev (-1) 1 0 1 O u v (T + s • w) = 0)
    (hM : T + m • w = A + μ • (G - A)) :
    dist T (T + s • w) = dist (T + s • w) (T + m • w) := by
  have hevT : ev (-1) 1 0 1 O u v T ≠ 0 := by
    rw [ktanT eA LA]; exact fun h0 => hTA (nd_hyp huv _ _ eA LA h0)
  have hx := congrArg (cx O u v) hM
  have hy := congrArg (cy O u v) hM
  rw [cx_add, cx_add, dx_sub O] at hx
  rw [cy_add, cy_add, dy_sub O] at hy
  rw [ev_add] at eB
  unfold Ld at LA LG eB
  rw [dx_sub O, dy_sub O] at LA LG
  unfold Qd at eB
  unfold ev at eA eG eB hevT
  have key : m = 2 * s := by
    rcases hw with rfl | rfl
    · simp only [dx_upv huv, dy_upv huv] at hx hy eB
      have h1 : (-cx O u v T ^ 2 + cy O u v T ^ 2 + 1) + m * (-cx O u v T + cy O u v T) = 0 := by
        linear_combination (1 - μ) / 2 * LA + (1 - μ) * eA + μ / 2 * LG + μ * eG - cx O u v T * hx +
          cy O u v T * hy
      have hl : -cx O u v T + cy O u v T ≠ 0 := by
        intro h0; apply hevT; linear_combination h1 - m * h0
      apply mul_right_cancel₀ hl; linear_combination h1 - eB
    · simp only [dx_umv huv, dy_umv huv] at hx hy eB
      have h1 : (-cx O u v T ^ 2 + cy O u v T ^ 2 + 1) + m * (-cx O u v T - cy O u v T) = 0 := by
        linear_combination (1 - μ) / 2 * LA + (1 - μ) * eA + μ / 2 * LG + μ * eG - cx O u v T * hx +
          cy O u v T * hy
      have hl : -cx O u v T - cy O u v T ≠ 0 := by
        intro h0; apply hevT; linear_combination h1 - m * h0
      apply mul_right_cancel₀ hl; linear_combination h1 - eB
  rw [dAdd, dAdd2, key, show s - 2 * s = -s by ring, abs_neg]

lemma vu {a b c d : ℝ} {E u v X : Pt} (huv : cr u v ≠ 0) {s t : ℝ}
    (h1 : ev a b c d E u v (X + s • u) = 0) (h2 : ev a b c d E u v (X + t • u) = 0) (hne : s ≠ t) :
    a * (s + t) + (2 * a * cx E u v X + c) = 0 ∧ ev a b c d E u v X = a * s * t := by
  rw [ev_add] at h1 h2
  obtain ⟨k1, k2⟩ := kvieta h1 h2 hne
  rw [Qd_u huv, Ld_u huv] at k1; rw [Qd_u huv] at k2
  exact ⟨k1, k2⟩

lemma vv {a b c d : ℝ} {E u v X : Pt} (huv : cr u v ≠ 0) {s t : ℝ}
    (h1 : ev a b c d E u v (X + s • v) = 0) (h2 : ev a b c d E u v (X + t • v) = 0) (hne : s ≠ t) :
    b * (s + t) + 2 * b * cy E u v X = 0 ∧ ev a b c d E u v X = b * s * t := by
  rw [ev_add] at h1 h2
  obtain ⟨k1, k2⟩ := kvieta h1 h2 hne
  rw [Qd_v huv, Ld_v huv] at k1; rw [Qd_v huv] at k2
  exact ⟨k1, k2⟩

lemma ev_sum (E u v X : Pt) : ev (-1) 1 0 1 E u v X + ev 1 (-1) 0 1 E u v X = 2 := by unfold ev; ring

lemma u_ne {u v : Pt} (huv : cr u v ≠ 0) : u ≠ 0 := by rintro rfl; apply huv; simp [cr]
lemma v_ne {u v : Pt} (huv : cr u v ≠ 0) : v ≠ 0 := by rintro rfl; apply huv; simp [cr]

/-- The two rectangles of III.24–26. -/
lemma rects {E u v Ξ : Pt} (huv : cr u v ≠ 0) {s s' t t' : ℝ}
    (hZ : Ξ + s • u ∈ Hyp E u v) (hΛ : Ξ + s' • u ∈ Hyp E u v) (hZΛ : Ξ + s • u ≠ Ξ + s' • u)
    (hM : Ξ + t • v ∈ Cnj E u v) (hP : Ξ + t' • v ∈ Cnj E u v) (hMP : Ξ + t • v ≠ Ξ + t' • v) :
    dist Ξ (Ξ + s • u) * dist Ξ (Ξ + s' • u) = |ev (-1) 1 0 1 E u v Ξ| * ‖u‖ ^ 2 ∧
    dist Ξ (Ξ + t • v) * dist Ξ (Ξ + t' • v) * (dist (E + u) (E - u) ^ 2 / dist (E + v) (E - v) ^ 2) =
      |ev 1 (-1) 0 1 E u v Ξ| * ‖u‖ ^ 2 := by
  have k1 := (vu huv hZ hΛ (par_ne hZΛ)).2
  have k2 := (vv huv hM hP (par_ne hMP)).2
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 (v_ne huv)
  refine ⟨?_, ?_⟩
  · rw [dAdd, dAdd, k1, show (-1 : ℝ) * s * s' = -(s * s') by ring, abs_neg, abs_mul]; ring
  · rw [dAdd, dAdd, k2, dTwo, dTwo, show (-1 : ℝ) * t * t' = -(t * t') by ring, abs_neg, abs_mul]
    field_simp

end Hb

open Hb

/-- apollonius-conics-books-i-iv-iii-13 (*Conics* III.13): "If in conjugate opposite sections straight lines
touching sections placed next to one another meet, and diameters are drawn through the points of contact, the
triangles whose common vertex is the centre of the opposite sections will be equal." Tangents at `A` (on a section
of `Hyp O u v`) and at `B` (on an adjacent section, of `Cnj O u v`) meet at `T`; the diameter `OB` meets the tangent
at `A` in `H`, the diameter `OA` meets the tangent at `B` in `Z`; then triangle `OAH` = triangle `OBZ`. -/
def c32 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 → ∀ σ ρ : ℝ, ∀ A B T H Z : Pt,
    Touches (Br O u v σ) (BrIn O u v σ) A (T - A) → Touches (CBr O u v ρ) (CBrIn O u v ρ) B (T - B) →
    (∃ h : ℝ, H = A + h • (T - A)) → (∃ k : ℝ, H = O + k • (B - O)) →
    (∃ z : ℝ, Z = B + z • (T - B)) → (∃ l : ℝ, Z = O + l • (A - O)) →
    area (convexHull ℝ {O, A, H}) = area (convexHull ℝ {O, B, Z})

theorem c32_true : c32 := by
  intro O u v huv σ ρ A B T H Z hA hB ⟨h, hH1⟩ ⟨k, hH2⟩ ⟨z, hZ1⟩ ⟨l, hZ2⟩
  subst hH1 hZ1
  have eA := hA.1.1
  have eB := hB.1.1
  have LA := tan_br hA
  have LB := tan_cbr hB
  have hx1 := congrArg (cx O u v) hH2
  have hy1 := congrArg (cy O u v) hH2
  have hx2 := congrArg (cx O u v) hZ2
  have hy2 := congrArg (cy O u v) hZ2
  rw [cx_add, cx_add, dx_sub O, dx_sub O, cx_self] at hx1 hx2
  rw [cy_add, cy_add, dy_sub O, dy_sub O, cy_self] at hy1 hy2
  unfold Ld at LA LB
  rw [dx_sub O, dy_sub O] at LA LB
  unfold ev at eA eB
  have hcr : ∀ P Q : Pt, OldestOpen.Euclid.BookI.Prop39to42Aux.cross P Q = cr P Q := fun _ _ => rfl
  rw [OldestOpen.Euclid.BookI.Prop39to42Aux.area_tri, OldestOpen.Euclid.BookI.Prop39to42Aux.area_tri,
    hcr, hcr, cr_frame huv (O - A), cr_frame huv (O - B)]
  simp only [add_sub_cancel_left, dx_smul, dy_smul, dx_sub O, dy_sub O, cx_self, cy_self]
  set a1 := cx O u v A
  set a2 := cy O u v A
  set b1 := cx O u v B
  set b2 := cy O u v B
  set xT := cx O u v T
  set yT := cy O u v T
  have hp1 : xT - a1 = (a1 * (yT - a2) - a2 * (xT - a1)) * a2 := by
    linear_combination (xT - a1) * eA - a1 / 2 * LA
  have hp2 : yT - a2 = (a1 * (yT - a2) - a2 * (xT - a1)) * a1 := by
    linear_combination (yT - a2) * eA - a2 / 2 * LA
  have hq1 : xT - b1 = -(b1 * (yT - b2) - b2 * (xT - b1)) * b2 := by
    linear_combination (xT - b1) * eB - b1 / 2 * LB
  have hq2 : yT - b2 = -(b1 * (yT - b2) - b2 * (xT - b1)) * b1 := by
    linear_combination (yT - b2) * eB - b2 / 2 * LB
  have e1 : (a1 + h * (xT - a1)) * b2 - (a2 + h * (yT - a2)) * b1 = 0 := by
    linear_combination b2 * hx1 - b1 * hy1
  have e2 : (b1 + z * (xT - b1)) * a2 - (b2 + z * (yT - b2)) * a1 = 0 := by
    linear_combination a2 * hx2 - a1 * hy2
  have E1 : a1 * b2 - a2 * b1 + h * (a1 * (yT - a2) - a2 * (xT - a1)) * (a2 * b2 - a1 * b1) = 0 := by
    linear_combination e1 - h * b2 * hp1 + h * b1 * hp2
  have E2 : a1 * b2 - a2 * b1 + z * (b1 * (yT - b2) - b2 * (xT - b1)) * (a2 * b2 - a1 * b1) = 0 := by
    linear_combination -e2 + z * a2 * hq1 - z * a1 * hq2
  have hd : (a2 * b2 - a1 * b1) ^ 2 - (a1 * b2 - a2 * b1) ^ 2 = -1 := by
    linear_combination (b2 ^ 2 - b1 ^ 2) * eA + eB
  have hc : a2 * b2 - a1 * b1 ≠ 0 := by
    intro h0
    have h3 : a1 * b2 - a2 * b1 = 0 := by rw [h0] at E1; linarith
    rw [h0, h3] at hd; norm_num at hd
  have key : h * (a1 * (yT - a2) - a2 * (xT - a1)) = z * (b1 * (yT - b2) - b2 * (xT - b1)) := by
    apply mul_right_cancel₀ hc; linear_combination E1 - E2
  congr 2
  linear_combination (-cr u v) * key

/-- apollonius-conics-books-i-iv-iii-16 (*Conics* III.16): "If two straight lines touching a section of a cone or
the circumference of a circle meet, and from some point on the section a straight line is drawn parallel to one of
the tangents, cutting the section and the other tangent, then as the squares on the tangents are to one another, so
will the area contained by the straight lines between the section and the tangent be to the square on the line cut
off at the point of contact." Tangents `TA`, `TB`; the parallel to `TA` from `P` meets the section again at `Q` and
`TB` at `R`: `TA² : TB² = RP·RQ : RB²`. -/
def c35 : Prop :=
  ∀ K I : Set Pt, Sect K I →
  ∀ T A B P Q R : Pt, A ≠ B → Touches K I A (T - A) → Touches K I B (T - B) →
    P ∈ K → Q ∈ K → P ≠ Q → (∃ s : ℝ, P = R + s • (T - A)) → (∃ s : ℝ, Q = R + s • (T - A)) →
    (∃ r : ℝ, R = B + r • (T - B)) → R ≠ B →
    dist T A ^ 2 / dist T B ^ 2 = dist R P * dist R Q / dist R B ^ 2

theorem c35_true : c35 := by
  intro K I hS T A B P Q R _ hA hB hP hQ hPQ hPl hQl hRl hRB
  obtain ⟨r, rfl⟩ := hRl
  obtain ⟨s, rfl⟩ := hPl
  obtain ⟨t, rfl⟩ := hQl
  obtain ⟨a, b, c, d, O, u, v, -, hK, htan, hnd⟩ := sect_data hS
  have hr : r ≠ 0 := by rintro rfl; apply hRB; simp
  exact core16 hnd (hK _ hA.1) (hK _ hB.1) (htan _ _ hA) (htan _ _ hB) hA.2.1 (hK _ hP) (hK _ hQ)
    (par_ne hPQ) hr

/-- apollonius-conics-books-i-iv-iii-17 (*Conics* III.17): "If two straight lines touching a section of a cone or
the circumference of a circle meet, and any two points are taken on the section, and from them straight lines are
drawn in the section parallel to the tangents, cutting one another and the line, then as the squares on the
tangents are to one another, so will the rectangles contained by the straight lines taken in the same way be."
Tangents `TA`, `TB`; the chord `PP'` parallel to `TA` and the chord `QQ'` parallel to `TB` meet at `X`:
`TA² : TB² = XP·XP' : XQ·XQ'`. -/
def c36 : Prop :=
  ∀ K I : Set Pt, Sect K I →
  ∀ T A B X P P' Q Q' : Pt, A ≠ B → Touches K I A (T - A) → Touches K I B (T - B) →
    P ∈ K → P' ∈ K → P ≠ P' → Q ∈ K → Q' ∈ K → Q ≠ Q' →
    (∃ s : ℝ, P = X + s • (T - A)) → (∃ s : ℝ, P' = X + s • (T - A)) →
    (∃ s : ℝ, Q = X + s • (T - B)) → (∃ s : ℝ, Q' = X + s • (T - B)) → X ≠ Q → X ≠ Q' →
    dist T A ^ 2 / dist T B ^ 2 = dist X P * dist X P' / (dist X Q * dist X Q')

theorem c36_true : c36 := by
  rintro K I hS T A B X P P' Q Q' _ hA hB hP hP' hPP hQ hQ' hQQ ⟨s1, rfl⟩ ⟨s2, rfl⟩ ⟨t1, rfl⟩ ⟨t2, rfl⟩
    hXQ hXQ'
  obtain ⟨a, b, c, d, O, u, v, -, hK, htan, hnd⟩ := sect_data hS
  have eA := hK _ hA.1
  have eB := hK _ hB.1
  have LA := htan _ _ hA
  have LB := htan _ _ hB
  have hQA : Qd a b u v (T - A) ≠ 0 := fun h0 => hA.2.1 (hnd _ _ eA LA h0)
  have hEq : Qd a b u v (T - A) = Qd a b u v (T - B) := (ktanT eA LA).symm.trans (ktanT eB LB)
  have h1 := kchord (hK _ hP) (hK _ hP') (par_ne hPP)
  have h2 := kchord (hK _ hQ) (hK _ hQ') (par_ne hQQ)
  rw [dist_eq_norm T A, dist_eq_norm T B, dAdd, dAdd, dAdd, dAdd]
  exact ratio4 _ _ hEq hQA (h1.symm.trans h2) (par_ne0 hXQ) (par_ne0 hXQ')

/-- apollonius-conics-books-i-iv-iii-18 (*Conics* III.18): "If two straight lines touching the opposite sections
meet, and some point is taken on either of the sections, and from it a straight line is drawn parallel to one of
the tangents, cutting the section and the other tangent, then as the squares on the tangents are to one another, so
will the rectangle contained by the straight lines between the section and the tangent be to the square on the line
cut off at the point of contact." Tangents `TA` (to one section) and `TB` (to the opposite one); the parallel to
`TA` from `P` meets the sections again at `Q` and `TB` at `R`: `TA² : TB² = RP·RQ : RB²`. -/
def c37 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 →
  ∀ T A B P Q R : Pt, Touches (Br O u v 1) (BrIn O u v 1) A (T - A) →
    Touches (Br O u v (-1)) (BrIn O u v (-1)) B (T - B) →
    P ∈ Hyp O u v → Q ∈ Hyp O u v → P ≠ Q → (∃ s : ℝ, P = R + s • (T - A)) →
    (∃ s : ℝ, Q = R + s • (T - A)) → (∃ r : ℝ, R = B + r • (T - B)) → R ≠ B →
    dist T A ^ 2 / dist T B ^ 2 = dist R P * dist R Q / dist R B ^ 2

theorem c37_true : c37 := by
  intro O u v huv T A B P Q R hA hB hP hQ hPQ hPl hQl hRl hRB
  obtain ⟨r, rfl⟩ := hRl
  obtain ⟨s, rfl⟩ := hPl
  obtain ⟨t, rfl⟩ := hQl
  have hr : r ≠ 0 := by rintro rfl; apply hRB; simp
  exact core16 (nd_hyp huv) hA.1.1 hB.1.1 (tan_br hA) (tan_br hB) hA.2.1 hP hQ (par_ne hPQ) hr

/-- apollonius-conics-books-i-iv-iii-19 (*Conics* III.19): "If two straight lines touching the opposite sections
meet, and straight lines are drawn parallel to the tangents, cutting one another and the section, then as the
squares on the tangents are to one another, so will the rectangle contained by the straight lines between the
section and the meeting point of the lines be to the rectangle contained by the straight lines taken in the same
way." Tangents `TA`, `TB` to the two sections; chords `PP' ∥ TA`, `QQ' ∥ TB` meeting at `X`:
`TA² : TB² = XP·XP' : XQ·XQ'`. -/
def c38 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 →
  ∀ T A B X P P' Q Q' : Pt, Touches (Br O u v 1) (BrIn O u v 1) A (T - A) →
    Touches (Br O u v (-1)) (BrIn O u v (-1)) B (T - B) →
    P ∈ Hyp O u v → P' ∈ Hyp O u v → P ≠ P' → Q ∈ Hyp O u v → Q' ∈ Hyp O u v → Q ≠ Q' →
    (∃ s : ℝ, P = X + s • (T - A)) → (∃ s : ℝ, P' = X + s • (T - A)) →
    (∃ s : ℝ, Q = X + s • (T - B)) → (∃ s : ℝ, Q' = X + s • (T - B)) → X ≠ Q → X ≠ Q' →
    dist T A ^ 2 / dist T B ^ 2 = dist X P * dist X P' / (dist X Q * dist X Q')

theorem c38_true : c38 := by
  rintro O u v huv T A B X P P' Q Q' hA hB hP hP' hPP hQ hQ' hQQ ⟨s1, rfl⟩ ⟨s2, rfl⟩ ⟨t1, rfl⟩ ⟨t2, rfl⟩
    hXQ hXQ'
  have eA := hA.1.1
  have eB := hB.1.1
  have LA := tan_br hA
  have LB := tan_br hB
  have hQA : Qd (-1) 1 u v (T - A) ≠ 0 := fun h0 => hA.2.1 (nd_hyp huv _ _ eA LA h0)
  have hEq : Qd (-1) 1 u v (T - A) = Qd (-1) 1 u v (T - B) := (ktanT eA LA).symm.trans (ktanT eB LB)
  have h1 := kchord hP hP' (par_ne hPP)
  have h2 := kchord hQ hQ' (par_ne hQQ)
  rw [dist_eq_norm T A, dist_eq_norm T B, dAdd, dAdd, dAdd, dAdd]
  exact ratio4 _ _ hEq hQA (h1.symm.trans h2) (par_ne0 hXQ) (par_ne0 hXQ')

/-- apollonius-conics-books-i-iv-iii-20 (*Conics* III.20): "If two straight lines touching the opposite sections
meet, and through the meeting point a straight line is drawn parallel to the line joining the points of contact,
meeting each section, and another straight line is also drawn parallel to the same, cutting the sections and the
tangents, then as the rectangle contained by the straight lines from the meeting point to the sections is to the
square on the tangent, so will the rectangle contained by the straight lines between the sections and the tangent be
to the square on the straight line cut off at the point of contact." Tangents `TA`, `TΓ`; the parallel to `AΓ`
through `T` meets the sections at `P₁`, `P₂`; another parallel meets the sections at `Q₁`, `Q₂`, the tangent `TA` at
`R` and `TΓ` at `R'`: `TP₁·TP₂ : TA² = RQ₁·RQ₂ : RA²`. -/
def c39 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 →
  ∀ T A Γ P₁ P₂ R R' Q₁ Q₂ : Pt, Touches (Br O u v 1) (BrIn O u v 1) A (T - A) →
    Touches (Br O u v (-1)) (BrIn O u v (-1)) Γ (T - Γ) →
    P₁ ∈ Br O u v 1 → P₂ ∈ Br O u v (-1) → (∃ s : ℝ, P₁ = T + s • (Γ - A)) → (∃ s : ℝ, P₂ = T + s • (Γ - A)) →
    (∃ r : ℝ, R = A + r • (T - A)) → R ≠ A → (∃ r : ℝ, R' = Γ + r • (T - Γ)) →
    (∃ s : ℝ, R' = R + s • (Γ - A)) →
    Q₁ ∈ Br O u v 1 → Q₂ ∈ Br O u v (-1) → (∃ s : ℝ, Q₁ = R + s • (Γ - A)) → (∃ s : ℝ, Q₂ = R + s • (Γ - A)) →
    dist T P₁ * dist T P₂ / dist T A ^ 2 = dist R Q₁ * dist R Q₂ / dist R A ^ 2

theorem c39_true : c39 := by
  intro O u v huv T A Γ P₁ P₂ R R' Q₁ Q₂ hA hΓ hP₁ hP₂ ⟨p1, hp1⟩ ⟨p2, hp2⟩ ⟨r, hr⟩ hRA _ _ hQ₁ hQ₂
    ⟨q1, hq1⟩ ⟨q2, hq2⟩
  subst hp1 hp2 hq1 hq2 hr
  have eA := hA.1.1
  have eΓ := hΓ.1.1
  have LA := tan_br hA
  have hQw := chordQ (nd_hyp huv) eA eΓ (br_ne' hA.1 hΓ.1)
  have evT1 := ktanT eA LA
  have evT2 := kchord hP₁.1 hP₂.1 (br_ne hP₁ hP₂)
  have evR1 := ktanpow eA LA r
  have evR2 := kchord hQ₁.1 hQ₂.1 (br_ne hQ₁ hQ₂)
  have key : q1 * q2 = p1 * p2 * r ^ 2 := by
    apply mul_left_cancel₀ hQw
    linear_combination -evR2 + evR1 + r ^ 2 * evT2 - r ^ 2 * evT1
  have hr0 : r ≠ 0 := by rintro rfl; apply hRA; simp
  have hr2 : |r| ^ 2 ≠ 0 := pow_ne_zero 2 (abs_ne_zero.2 hr0)
  have habs : |q1| * |q2| = |p1| * |p2| * |r| ^ 2 := by
    rw [← abs_mul, key, abs_mul, abs_mul, abs_pow]
  rw [dist_eq_norm T A, dAdd, dAdd, dAdd, dAdd, dist_comm (A + r • (T - A)) A, dAdd,
    show |q1| * ‖Γ - A‖ * (|q2| * ‖Γ - A‖) / (|r| * ‖T - A‖) ^ 2 =
      (|q1| * |q2|) * ‖Γ - A‖ ^ 2 / (|r| ^ 2 * ‖T - A‖ ^ 2) by ring, habs,
    show |p1| * |p2| * |r| ^ 2 * ‖Γ - A‖ ^ 2 / (|r| ^ 2 * ‖T - A‖ ^ 2) =
      |r| ^ 2 * (|p1| * |p2| * ‖Γ - A‖ ^ 2) / (|r| ^ 2 * ‖T - A‖ ^ 2) by ring, mul_div_mul_left _ _ hr2]
  ring

/-- apollonius-conics-books-i-iv-iii-21 (*Conics* III.21): "The same things being supposed, if two points are taken
on the section and straight lines are drawn through them, one parallel to the tangent, the other parallel to the
line joining the points of contact, cutting one another and the sections, then as the rectangle contained by the
straight lines from the meeting point [of the tangents] to the sections is to the square on the tangent, so will the
rectangle contained by the straight lines between the sections and the meeting point [of the drawn lines] be to the
rectangle contained by the straight lines between the section and the meeting point." With the figure of III.20:
the parallel to `TA` meets one section at `S₁`, `S₂`, the parallel to `AΓ` meets the sections at `Q₁`, `Q₂`, the two
meet at `X`: `TP₁·TP₂ : TA² = XQ₁·XQ₂ : XS₁·XS₂`. -/
def c40 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 →
  ∀ T A Γ P₁ P₂ X S₁ S₂ Q₁ Q₂ : Pt, Touches (Br O u v 1) (BrIn O u v 1) A (T - A) →
    Touches (Br O u v (-1)) (BrIn O u v (-1)) Γ (T - Γ) →
    P₁ ∈ Br O u v 1 → P₂ ∈ Br O u v (-1) → (∃ s : ℝ, P₁ = T + s • (Γ - A)) → (∃ s : ℝ, P₂ = T + s • (Γ - A)) →
    ((S₁ ∈ Br O u v 1 ∧ S₂ ∈ Br O u v 1) ∨ (S₁ ∈ Br O u v (-1) ∧ S₂ ∈ Br O u v (-1))) → S₁ ≠ S₂ →
    (∃ s : ℝ, S₁ = X + s • (T - A)) → (∃ s : ℝ, S₂ = X + s • (T - A)) → X ≠ S₁ → X ≠ S₂ →
    Q₁ ∈ Br O u v 1 → Q₂ ∈ Br O u v (-1) → (∃ s : ℝ, Q₁ = X + s • (Γ - A)) → (∃ s : ℝ, Q₂ = X + s • (Γ - A)) →
    dist T P₁ * dist T P₂ / dist T A ^ 2 = dist X Q₁ * dist X Q₂ / (dist X S₁ * dist X S₂)

theorem c40_true : c40 := by
  intro O u v huv T A Γ P₁ P₂ X S₁ S₂ Q₁ Q₂ hA hΓ hP₁ hP₂ ⟨p1, hp1⟩ ⟨p2, hp2⟩ hSb hSS ⟨s1, hs1⟩ ⟨s2, hs2⟩
    hXS₁ hXS₂ hQ₁ hQ₂ ⟨q1, hq1⟩ ⟨q2, hq2⟩
  subst hp1 hp2 hq1 hq2 hs1 hs2
  have eA := hA.1.1
  have eΓ := hΓ.1.1
  have LA := tan_br hA
  have hQw := chordQ (nd_hyp huv) eA eΓ (br_ne' hA.1 hΓ.1)
  have eS1 : ev (-1) 1 0 1 O u v (X + s1 • (T - A)) = 0 := by rcases hSb with h | h; exacts [h.1.1, h.1.1]
  have eS2 : ev (-1) 1 0 1 O u v (X + s2 • (T - A)) = 0 := by rcases hSb with h | h; exacts [h.2.1, h.2.1]
  have evT1 := ktanT eA LA
  have evT2 := kchord hP₁.1 hP₂.1 (br_ne hP₁ hP₂)
  have evX1 := kchord eS1 eS2 (par_ne hSS)
  have evX2 := kchord hQ₁.1 hQ₂.1 (br_ne hQ₁ hQ₂)
  have key : q1 * q2 = p1 * p2 * (s1 * s2) := by
    apply mul_left_cancel₀ hQw
    linear_combination -evX2 + evX1 + s1 * s2 * evT2 - s1 * s2 * evT1
  have hm : |s1| * |s2| ≠ 0 := mul_ne_zero (abs_ne_zero.2 (par_ne0 hXS₁)) (abs_ne_zero.2 (par_ne0 hXS₂))
  have habs : |q1| * |q2| = |p1| * |p2| * (|s1| * |s2|) := by
    rw [← abs_mul, key, abs_mul, abs_mul, abs_mul]
  rw [dist_eq_norm T A, dAdd, dAdd, dAdd, dAdd, dAdd, dAdd,
    show |q1| * ‖Γ - A‖ * (|q2| * ‖Γ - A‖) / (|s1| * ‖T - A‖ * (|s2| * ‖T - A‖)) =
      (|q1| * |q2|) * ‖Γ - A‖ ^ 2 / ((|s1| * |s2|) * ‖T - A‖ ^ 2) by ring, habs,
    show |p1| * |p2| * (|s1| * |s2|) * ‖Γ - A‖ ^ 2 / ((|s1| * |s2|) * ‖T - A‖ ^ 2) =
      (|s1| * |s2|) * (|p1| * |p2| * ‖Γ - A‖ ^ 2) / ((|s1| * |s2|) * ‖T - A‖ ^ 2) by ring,
    mul_div_mul_left _ _ hm]
  ring

/-- apollonius-conics-books-i-iv-iii-22 (*Conics* III.22): "If two parallel straight lines touch the opposite
sections, and straight lines are drawn cutting one another and the sections, one parallel to the tangent, the other
parallel to the line joining the points of contact, then as the transverse side of the figure applied to the line
joining the points of contact is to the upright side, so will the rectangle contained by the straight lines between
the sections and the meeting point be to the rectangle contained by the straight lines between the section and the
meeting point." Parallel tangents (direction `τ`) at `A`, `B`; `p` the upright side of the figure on `AB`; the
parallel to the tangent meets a section at `S₁`, `S₂`, the parallel to `AB` meets the sections at `Q₁`, `Q₂`, the
two meet at `X`: `AB : p = XQ₁·XQ₂ : XS₁·XS₂`. -/
def c41 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 →
  ∀ (A B τ X S₁ S₂ Q₁ Q₂ : Pt) (p : ℝ), Touches (Br O u v 1) (BrIn O u v 1) A τ →
    Touches (Br O u v (-1)) (BrIn O u v (-1)) B τ → Upright O u v A B τ p →
    ((S₁ ∈ Br O u v 1 ∧ S₂ ∈ Br O u v 1) ∨ (S₁ ∈ Br O u v (-1) ∧ S₂ ∈ Br O u v (-1))) → S₁ ≠ S₂ →
    (∃ s : ℝ, S₁ = X + s • τ) → (∃ s : ℝ, S₂ = X + s • τ) → X ≠ S₁ → X ≠ S₂ →
    Q₁ ∈ Br O u v 1 → Q₂ ∈ Br O u v (-1) → (∃ s : ℝ, Q₁ = X + s • (B - A)) → (∃ s : ℝ, Q₂ = X + s • (B - A)) →
    dist A B / p = dist X Q₁ * dist X Q₂ / (dist X S₁ * dist X S₂)

private lemma upr_val {Qw Qτ p nw nt e m : ℝ} (he : e ≠ 0) (hnw : 0 < nw) (hm : 0 < m)
    (hmQ : m * Qτ = -(Qw * e)) (hU : m * nt ^ 2 * nw = p * (|e| * nw ^ 2)) :
    p * (|Qτ| * nw) = |Qw| * nt ^ 2 := by
  have h1 : m * |Qτ| = |Qw| * |e| := by
    have := congrArg abs hmQ
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos hm] at this; exact this
  have h2 : m * nt ^ 2 = p * |e| * nw := by
    apply mul_right_cancel₀ hnw.ne'; linear_combination hU
  have he' : 0 < |e| := abs_pos.2 he
  apply mul_left_cancel₀ he'.ne'
  linear_combination (-|Qτ|) * h2 + nt ^ 2 * h1

theorem c41_true : c41 := by
  intro O u v huv A B τ X S₁ S₂ Q₁ Q₂ p hA hB hU hSb hSS ⟨s1, hs1⟩ ⟨s2, hs2⟩ hXS₁ hXS₂ hQ₁ hQ₂
    ⟨q1, hq1⟩ ⟨q2, hq2⟩
  subst hs1 hs2 hq1 hq2
  have eA := hA.1.1
  have eB := hB.1.1
  have LA := tan_br hA
  have LB := tan_br hB
  have hw := br_ne' hA.1 hB.1
  have hQτ : Qd (-1) 1 u v τ ≠ 0 := fun h0 => hA.2.1 (nd_hyp huv _ _ eA LA h0)
  have hQw := chordQ (nd_hyp huv) eA eB hw
  have hB1 : A + (1 : ℝ) • (B - A) = B := kone A B
  have hBil := Ld_add (-1) 1 0 O u v A (B - A) τ 1
  rw [hB1, LB, LA, one_mul, zero_add] at hBil
  have hLV : ∀ t : ℝ, Ld (-1) 1 0 O u v (A + t • (B - A)) τ = 0 := by
    intro t; rw [Ld_add, LA, ← hBil, mul_zero, zero_add]
  have hevw := ev_add (-1) 1 0 1 O u v A (B - A) 1
  rw [hB1, eB, eA] at hevw
  have hevV : ∀ t : ℝ, ev (-1) 1 0 1 O u v (A + t • (B - A)) = Qd (-1) 1 u v (B - A) * (t ^ 2 - t) := by
    intro t; rw [ev_add, eA]; linear_combination -t * hevw
  have hnw : 0 < ‖B - A‖ := norm_pos_iff.2 hw
  have key : ∀ t : ℝ, t ^ 2 - t ≠ 0 → 0 < -(Qd (-1) 1 u v (B - A) * (t ^ 2 - t)) / Qd (-1) 1 u v τ →
      p * (|Qd (-1) 1 u v τ| * ‖B - A‖) = |Qd (-1) 1 u v (B - A)| * ‖τ‖ ^ 2 := by
    intro t he hm
    set m := -(Qd (-1) 1 u v (B - A) * (t ^ 2 - t)) / Qd (-1) 1 u v τ with hmdef
    have hmQ : m * Qd (-1) 1 u v τ = -(Qd (-1) 1 u v (B - A) * (t ^ 2 - t)) := by
      rw [hmdef]; field_simp
    have hY : A + t • (B - A) + Real.sqrt m • τ ∈ Hyp O u v := by
      show ev (-1) 1 0 1 O u v _ = 0
      rw [ev_add, hLV t, hevV t, Real.sq_sqrt hm.le]
      linear_combination hmQ
    have h := hU.2 _ _ hY ⟨t, rfl⟩ ⟨Real.sqrt m, rfl⟩
    rw [dAdd, dAdd, dist_comm A B, dist_eq_norm B A, dEnd] at h
    apply upr_val he hnw hm hmQ
    rw [show t ^ 2 - t = t * (t - 1) by ring, abs_mul]
    calc m * ‖τ‖ ^ 2 * ‖B - A‖ = (|Real.sqrt m| * ‖τ‖) ^ 2 * ‖B - A‖ := by
          rw [mul_pow, sq_abs, Real.sq_sqrt hm.le]
      _ = p * (|t| * ‖B - A‖ * (|t - 1| * ‖B - A‖)) := h
      _ = p * (|t| * |t - 1| * ‖B - A‖ ^ 2) := by ring
  have hp : p * (|Qd (-1) 1 u v τ| * ‖B - A‖) = |Qd (-1) 1 u v (B - A)| * ‖τ‖ ^ 2 := by
    rcases lt_or_gt_of_ne (div_ne_zero hQw hQτ) with hneg | hpos
    · apply key 2 (by norm_num)
      rw [show -(Qd (-1) 1 u v (B - A) * ((2 : ℝ) ^ 2 - 2)) / Qd (-1) 1 u v τ =
        -2 * (Qd (-1) 1 u v (B - A) / Qd (-1) 1 u v τ) by ring]
      linarith
    · apply key (1 / 2) (by norm_num)
      rw [show -(Qd (-1) 1 u v (B - A) * ((1 / 2 : ℝ) ^ 2 - 1 / 2)) / Qd (-1) 1 u v τ =
        1 / 4 * (Qd (-1) 1 u v (B - A) / Qd (-1) 1 u v τ) by ring]
      linarith
  have eS1 : ev (-1) 1 0 1 O u v (X + s1 • τ) = 0 := by rcases hSb with h | h; exacts [h.1.1, h.1.1]
  have eS2 : ev (-1) 1 0 1 O u v (X + s2 • τ) = 0 := by rcases hSb with h | h; exacts [h.2.1, h.2.1]
  have evX1 := kchord eS1 eS2 (par_ne hSS)
  have evX2 := kchord hQ₁.1 hQ₂.1 (br_ne hQ₁ hQ₂)
  have hq : |Qd (-1) 1 u v (B - A)| * (|q1| * |q2|) = |Qd (-1) 1 u v τ| * (|s1| * |s2|) := by
    have e : Qd (-1) 1 u v (B - A) * (q1 * q2) = Qd (-1) 1 u v τ * (s1 * s2) := by
      linear_combination -evX2 + evX1
    simpa only [abs_mul] using congrArg abs e
  have hτ0 : ‖τ‖ ≠ 0 := norm_ne_zero_iff.2 hA.2.1
  have hden : |s1| * ‖τ‖ * (|s2| * ‖τ‖) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (abs_ne_zero.2 (par_ne0 hXS₁)) hτ0)
      (mul_ne_zero (abs_ne_zero.2 (par_ne0 hXS₂)) hτ0)
  rw [dist_comm A B, dist_eq_norm B A, dAdd, dAdd, dAdd, dAdd, div_eq_div_iff hU.1.ne' hden]
  apply mul_left_cancel₀ (abs_ne_zero.2 hQw)
  linear_combination (-(‖B - A‖ * |s1| * |s2|)) * hp + (-(p * ‖B - A‖ ^ 2)) * hq

/-- apollonius-conics-books-i-iv-iii-23 (*Conics* III.23): "If in conjugate opposite sections two straight lines
touching sections opposite to one another meet on any of the sections, and straight lines are drawn parallel to the
tangents, cutting one another and the sections, then as the squares on the tangents are to one another, so will the
rectangle contained by the straight lines between the sections and the meeting point of the lines be to the
rectangle contained by the straight lines taken in the same way." Tangents `TA`, `TE` to the opposite sections
`Br 1`, `Br (-1)`, meeting at `T` on the conjugate sections; chords `PP' ∥ TE`, `QQ' ∥ TA` of the conjugate
sections meeting at `X`: `TE² : TA² = XP·XP' : XQ·XQ'`. -/
def c42 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 →
  ∀ T A E X P P' Q Q' : Pt, Touches (Br O u v 1) (BrIn O u v 1) A (T - A) →
    Touches (Br O u v (-1)) (BrIn O u v (-1)) E (T - E) → T ∈ Cnj O u v →
    P ∈ Cnj O u v → P' ∈ Cnj O u v → P ≠ P' → Q ∈ Cnj O u v → Q' ∈ Cnj O u v → Q ≠ Q' →
    (∃ s : ℝ, P = X + s • (T - E)) → (∃ s : ℝ, P' = X + s • (T - E)) →
    (∃ s : ℝ, Q = X + s • (T - A)) → (∃ s : ℝ, Q' = X + s • (T - A)) → X ≠ Q → X ≠ Q' →
    dist T E ^ 2 / dist T A ^ 2 = dist X P * dist X P' / (dist X Q * dist X Q')

theorem c42_true : c42 := by
  rintro O u v huv T A E X P P' Q Q' hA hE _ hP hP' hPP hQ hQ' hQQ ⟨s1, rfl⟩ ⟨s2, rfl⟩ ⟨t1, rfl⟩ ⟨t2, rfl⟩
    hXQ hXQ'
  have eA := hA.1.1
  have eE := hE.1.1
  have LA := tan_br hA
  have LE := tan_br hE
  have hQE : Qd (-1) 1 u v (T - E) ≠ 0 := fun h0 => hE.2.1 (nd_hyp huv _ _ eE LE h0)
  have hEq : Qd 1 (-1) u v (T - E) = Qd 1 (-1) u v (T - A) := by
    rw [Qd_neg, Qd_neg, ← ktanT eA LA, ← ktanT eE LE]
  have h1 := kchord hP hP' (par_ne hPP)
  have h2 := kchord hQ hQ' (par_ne hQQ)
  rw [dist_eq_norm T E, dist_eq_norm T A, dAdd, dAdd, dAdd, dAdd]
  exact ratio4 _ _ hEq (by rw [Qd_neg]; exact neg_ne_zero.2 hQE) (h1.symm.trans h2) (par_ne0 hXQ)
    (par_ne0 hXQ')

/-- apollonius-conics-books-i-iv-iii-24 (*Conics* III.24): "If in conjugate opposite sections two straight lines are
drawn from the centre to the sections, and one of them is taken as a transverse diameter, the other as an upright
diameter, and straight lines parallel to these two diameters are drawn meeting one another and the sections, and the
meeting point lies in the space between the four sections, then the rectangle contained by the segments of the
straight line parallel to the transverse diameter, together with the area to which the rectangle contained by the
segments of the straight line parallel to the upright diameter has the ratio that the square on the upright diameter
has to the square on the transverse, will be equal to twice the square on half the transverse diameter." Centre `E`,
transverse diameter `AΓ` (`A = E + u`, `Γ = E - u`), upright `BΔ` (`E ± v`); `Ξ` between the four sections; the
parallel to `AΓ` meets the sections `A`, `Γ` at `Z`, `Λ`, the parallel to `BΔ` meets the sections `B`, `Δ` at `M`,
`P`: `ZΞ·ΞΛ + MΞ·ΞP·AΓ²/BΔ² = 2 AE²`. -/
def c43 : Prop :=
  ∀ E u v : Pt, cr u v ≠ 0 →
  ∀ Ξ Z Λ M P : Pt, 0 < ev (-1) 1 0 1 E u v Ξ → 0 < ev 1 (-1) 0 1 E u v Ξ →
    Z ∈ Hyp E u v → Λ ∈ Hyp E u v → Z ≠ Λ → (∃ s : ℝ, Z = Ξ + s • u) → (∃ s : ℝ, Λ = Ξ + s • u) →
    M ∈ Cnj E u v → P ∈ Cnj E u v → M ≠ P → (∃ s : ℝ, M = Ξ + s • v) → (∃ s : ℝ, P = Ξ + s • v) →
    dist Ξ Z * dist Ξ Λ + dist Ξ M * dist Ξ P * (dist (E + u) (E - u) ^ 2 / dist (E + v) (E - v) ^ 2) =
      2 * dist (E + u) E ^ 2

theorem c43_true : c43 := by
  intro E u v huv Ξ Z Λ M P h1 h2 hZ hΛ hZΛ ⟨s, hs⟩ ⟨s', hs'⟩ hM hP hMP ⟨t, ht⟩ ⟨t', ht'⟩
  subst hs hs' ht ht'
  obtain ⟨r1, r2⟩ := rects huv hZ hΛ hZΛ hM hP hMP
  rw [r1, r2, abs_of_pos h1, abs_of_pos h2, dOne]
  linear_combination ‖u‖ ^ 2 * ev_sum E u v Ξ

/-- apollonius-conics-books-i-iv-iii-25 (*Conics* III.25): "The same things being supposed, let the meeting point of
the straight lines parallel to `AΓ`, `BΔ` lie within one of the sections `Δ`, `B`. I say that the rectangle
contained by the segments of the straight line parallel to the transverse diameter will be greater than the area to
which the rectangle contained by the segments of the straight line parallel to the upright diameter has the ratio
that the square on the upright has to the square on the transverse, by twice the square on half the transverse."
`ZΞ·ΞΛ = MΞ·ΞP·AΓ²/BΔ² + 2 AE²`. -/
def c44 : Prop :=
  ∀ E u v : Pt, cr u v ≠ 0 →
  ∀ Ξ Z Λ M P : Pt, (Ξ ∈ CBrIn E u v 1 ∨ Ξ ∈ CBrIn E u v (-1)) →
    Z ∈ Hyp E u v → Λ ∈ Hyp E u v → Z ≠ Λ → (∃ s : ℝ, Z = Ξ + s • u) → (∃ s : ℝ, Λ = Ξ + s • u) →
    M ∈ Cnj E u v → P ∈ Cnj E u v → M ≠ P → (∃ s : ℝ, M = Ξ + s • v) → (∃ s : ℝ, P = Ξ + s • v) →
    dist Ξ Z * dist Ξ Λ =
      dist Ξ M * dist Ξ P * (dist (E + u) (E - u) ^ 2 / dist (E + v) (E - v) ^ 2) + 2 * dist (E + u) E ^ 2

theorem c44_true : c44 := by
  intro E u v huv Ξ Z Λ M P hΞ hZ hΛ hZΛ ⟨s, hs⟩ ⟨s', hs'⟩ hM hP hMP ⟨t, ht⟩ ⟨t', ht'⟩
  subst hs hs' ht ht'
  have h2 : ev 1 (-1) 0 1 E u v Ξ < 0 := by rcases hΞ with h | h; exacts [h.1, h.1]
  have hsum := ev_sum E u v Ξ
  have h1 : 0 < ev (-1) 1 0 1 E u v Ξ := by linarith
  obtain ⟨r1, r2⟩ := rects huv hZ hΛ hZΛ hM hP hMP
  rw [r1, r2, abs_of_pos h1, abs_of_neg h2, dOne]
  linear_combination ‖u‖ ^ 2 * hsum

/-- apollonius-conics-books-i-iv-iii-26 (*Conics* III.26): "But if the meeting point of the parallels lies within
one of the sections `A`, `Γ`, the rectangle contained by the segments of the straight line parallel to the
transverse diameter will be less than the area to which the rectangle contained by the segments of the other has the
ratio that the square on the upright diameter has to the square on the transverse, by twice the square on half the
transverse diameter." `ZΞ·ΞΛ + 2 AE² = MΞ·ΞP·AΓ²/BΔ²`. -/
def c45 : Prop :=
  ∀ E u v : Pt, cr u v ≠ 0 →
  ∀ Ξ Z Λ M P : Pt, (Ξ ∈ BrIn E u v 1 ∨ Ξ ∈ BrIn E u v (-1)) →
    Z ∈ Hyp E u v → Λ ∈ Hyp E u v → Z ≠ Λ → (∃ s : ℝ, Z = Ξ + s • u) → (∃ s : ℝ, Λ = Ξ + s • u) →
    M ∈ Cnj E u v → P ∈ Cnj E u v → M ≠ P → (∃ s : ℝ, M = Ξ + s • v) → (∃ s : ℝ, P = Ξ + s • v) →
    dist Ξ Z * dist Ξ Λ + 2 * dist (E + u) E ^ 2 =
      dist Ξ M * dist Ξ P * (dist (E + u) (E - u) ^ 2 / dist (E + v) (E - v) ^ 2)

theorem c45_true : c45 := by
  intro E u v huv Ξ Z Λ M P hΞ hZ hΛ hZΛ ⟨s, hs⟩ ⟨s', hs'⟩ hM hP hMP ⟨t, ht⟩ ⟨t', ht'⟩
  subst hs hs' ht ht'
  have h1 : ev (-1) 1 0 1 E u v Ξ < 0 := by rcases hΞ with h | h; exacts [h.1, h.1]
  have hsum := ev_sum E u v Ξ
  have h2 : 0 < ev 1 (-1) 0 1 E u v Ξ := by linarith
  obtain ⟨r1, r2⟩ := rects huv hZ hΛ hZΛ hM hP hMP
  rw [r1, r2, abs_of_neg h1, abs_of_pos h2, dOne]
  linear_combination (-‖u‖ ^ 2) * hsum

/-- apollonius-conics-books-i-iv-iii-27 (*Conics* III.27): "If conjugate diameters of an ellipse or the
circumference of a circle are drawn, and one of them is taken as the upright diameter, the other as the transverse,
and two straight lines are drawn parallel to them, meeting one another and the line, then the squares on the
straight lines cut off on the line parallel to the transverse diameter between the meeting point and the line,
together with the figures described on the straight lines cut off on the line parallel to the upright diameter
between the meeting point and the line, similar and similarly described to the figure set out on the upright
diameter, will be equal to the square on the transverse diameter." Centre `E`, upright diameter `AΓ` (`E ± v`),
transverse `BΔ` (`E ± u`); the parallel to `BΔ` meets the ellipse at `N`, `O`, the parallel to `AΓ` at `K`, `M`, both
through `Ξ`: `NΞ² + ΞO² + (KΞ² + ΞM²)·BΔ²/AΓ² = BΔ²`. -/
def c46 : Prop :=
  ∀ E u v : Pt, cr u v ≠ 0 →
  ∀ Ξ N O K M : Pt, N ∈ Ell E u v → O ∈ Ell E u v → N ≠ O → (∃ s : ℝ, N = Ξ + s • u) →
    (∃ s : ℝ, O = Ξ + s • u) → K ∈ Ell E u v → M ∈ Ell E u v → K ≠ M → (∃ s : ℝ, K = Ξ + s • v) →
    (∃ s : ℝ, M = Ξ + s • v) →
    dist N Ξ ^ 2 + dist Ξ O ^ 2 +
      (dist K Ξ ^ 2 + dist Ξ M ^ 2) * (dist (E + u) (E - u) ^ 2 / dist (E + v) (E - v) ^ 2) =
      dist (E + u) (E - u) ^ 2

theorem c46_true : c46 := by
  intro E u v huv Ξ N O K M hN hO hNO ⟨s, hs⟩ ⟨s', hs'⟩ hK hM hKM ⟨t, ht⟩ ⟨t', ht'⟩
  subst hs hs' ht ht'
  obtain ⟨k1, k2⟩ := vu huv hN hO (par_ne hNO)
  obtain ⟨k3, k4⟩ := vv huv hK hM (par_ne hKM)
  unfold ev at k2 k4
  have hS : s ^ 2 + s' ^ 2 + (t ^ 2 + t' ^ 2) = 4 := by
    linear_combination (s + s' - 2 * cx E u v Ξ) * k1 + (t + t' - 2 * cy E u v Ξ) * k3 + 2 * k2 + 2 * k4
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 (v_ne huv)
  have hr : ‖v‖ ^ 2 * ((2 * ‖u‖) ^ 2 / (2 * ‖v‖) ^ 2) = ‖u‖ ^ 2 := by field_simp
  rw [dist_comm (Ξ + s • u) Ξ, dist_comm (Ξ + t • v) Ξ, dAdd, dAdd, dAdd, dAdd, dTwo, dTwo]
  simp only [mul_pow, sq_abs] at hr ⊢
  linear_combination ‖u‖ ^ 2 * hS + (t ^ 2 + t' ^ 2) * hr

/-- apollonius-conics-books-i-iv-iii-28 (*Conics* III.28): "If in conjugate opposite sections conjugate diameters
are drawn, and one of them is taken as the upright diameter, the other as the transverse, and two straight lines are
drawn parallel to them, meeting one another and the sections, then the squares on the straight lines on the line
parallel to the upright diameter taken between the meeting point of the lines and the sections have to the squares
on the straight lines on the line parallel to the transverse [taken in the same way] the ratio that the square on
the upright diameter has to the square on the transverse." Upright diameter `AΓ` (`E ± v`, ends on the conjugate
sections), transverse `BΔ` (`E ± u`); the parallel to `AΓ` through `H` meets the conjugate sections at `Λ`, `N`, the
parallel to `BΔ` meets the sections `B`, `Δ` at `Z`, `K`: `(ΛH² + HN²) : (ZH² + HK²) = AΓ² : BΔ²`. -/
def c47 : Prop :=
  ∀ E u v : Pt, cr u v ≠ 0 →
  ∀ H Z K Λ N : Pt, Z ∈ Hyp E u v → K ∈ Hyp E u v → Z ≠ K → (∃ s : ℝ, Z = H + s • u) →
    (∃ s : ℝ, K = H + s • u) → Λ ∈ Cnj E u v → N ∈ Cnj E u v → Λ ≠ N → (∃ s : ℝ, Λ = H + s • v) →
    (∃ s : ℝ, N = H + s • v) →
    (dist Λ H ^ 2 + dist H N ^ 2) / (dist Z H ^ 2 + dist H K ^ 2) =
      dist (E + v) (E - v) ^ 2 / dist (E + u) (E - u) ^ 2

/-- The sums of squares of III.28–29. -/
private lemma sq_sums {E u v H : Pt} (huv : cr u v ≠ 0) {s s' t t' : ℝ}
    (hZ : H + s • u ∈ Hyp E u v) (hK : H + s' • u ∈ Hyp E u v) (hZK : s ≠ s')
    (hΛ : H + t • v ∈ Cnj E u v) (hN : H + t' • v ∈ Cnj E u v) (hΛN : t ≠ t') :
    s ^ 2 + s' ^ 2 = 2 * cx E u v H ^ 2 + 2 * cy E u v H ^ 2 + 2 ∧
    t ^ 2 + t' ^ 2 = 2 * cx E u v H ^ 2 + 2 * cy E u v H ^ 2 + 2 := by
  obtain ⟨k1, k2⟩ := vu huv hZ hK hZK
  obtain ⟨k3, k4⟩ := vv huv hΛ hN hΛN
  unfold ev at k2 k4
  constructor
  · linear_combination (-(s + s') + 2 * cx E u v H) * k1 - 2 * k2
  · linear_combination (-(t + t') + 2 * cy E u v H) * k3 - 2 * k4

theorem c47_true : c47 := by
  intro E u v huv H Z K Λ N hZ hK hZK ⟨s, hs⟩ ⟨s', hs'⟩ hΛ hN hΛN ⟨t, ht⟩ ⟨t', ht'⟩
  subst hs hs' ht ht'
  obtain ⟨S1, S2⟩ := sq_sums huv hZ hK (par_ne hZK) hΛ hN (par_ne hΛN)
  have hD : 0 < 2 * cx E u v H ^ 2 + 2 * cy E u v H ^ 2 + 2 := by positivity
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 (u_ne huv)
  rw [dist_comm (H + t • v) H, dist_comm (H + s • u) H, dAdd, dAdd, dAdd, dAdd, dTwo, dTwo]
  simp only [mul_pow, sq_abs]
  rw [div_eq_div_iff (by rw [← add_mul, S1]; exact mul_ne_zero hD.ne' (pow_ne_zero 2 hu0.ne'))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0.ne'))]
  linear_combination (2 ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2) * S2 - (2 ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2) * S1

/-- apollonius-conics-books-i-iv-iii-29 (*Conics* III.29): "The same things being supposed, if the straight line
parallel to the upright diameter cuts the asymptotes, the squares on the straight lines on the line parallel to the
upright diameter cut off between the meeting point of the lines and the asymptotes, with half the square on the
upright diameter added, have to the squares on the straight lines on the line parallel to the transverse diameter
cut off between the meeting point of the lines and the sections the ratio that the square on the upright diameter
has to the square on the transverse." The parallel to `AΓ` through `H` meets the asymptotes (`E + k(u ± v)`) at `Ξ'`,
`O'`, two distinct points (the line cuts the asymptotes): `(Ξ'H² + HO'² + AΓ²/2) : (ZH² + HK²) = AΓ² : BΔ²`. -/
def c48 : Prop :=
  ∀ E u v : Pt, cr u v ≠ 0 →
  ∀ H Z K Ξ' O' : Pt, Z ∈ Hyp E u v → K ∈ Hyp E u v → Z ≠ K → (∃ s : ℝ, Z = H + s • u) →
    (∃ s : ℝ, K = H + s • u) → (∃ r : ℝ, Ξ' = H + r • v) → (∃ k : ℝ, Ξ' = E + k • (u + v)) →
    (∃ r : ℝ, O' = H + r • v) → (∃ k : ℝ, O' = E + k • (u - v)) → Ξ' ≠ O' →
    (dist Ξ' H ^ 2 + dist H O' ^ 2 + dist (E + v) (E - v) ^ 2 / 2) / (dist Z H ^ 2 + dist H K ^ 2) =
      dist (E + v) (E - v) ^ 2 / dist (E + u) (E - u) ^ 2

theorem c48_true : c48 := by
  intro E u v huv H Z K Ξ' O' hZ hK hZK ⟨s, hs⟩ ⟨s', hs'⟩ ⟨r1, hr1⟩ ⟨k1, hk1⟩ ⟨r2, hr2⟩ ⟨k2, hk2⟩ _
  subst hs hs' hr1 hr2
  obtain ⟨a1, a2⟩ := vu huv hZ hK (par_ne hZK)
  unfold ev at a2
  have hS : s ^ 2 + s' ^ 2 = 2 * cx E u v H ^ 2 + 2 * cy E u v H ^ 2 + 2 := by
    linear_combination (-(s + s') + 2 * cx E u v H) * a1 - 2 * a2
  have x1 := congrArg (cx E u v) hk1
  have y1 := congrArg (cy E u v) hk1
  have x2 := congrArg (cx E u v) hk2
  have y2 := congrArg (cy E u v) hk2
  rw [cx_add, cx_add, cx_self, dx_v, dx_upv huv] at x1
  rw [cy_add, cy_add, cy_self, dy_v huv, dy_upv huv] at y1
  rw [cx_add, cx_add, cx_self, dx_v, dx_umv huv] at x2
  rw [cy_add, cy_add, cy_self, dy_v huv, dy_umv huv] at y2
  have hr1 : r1 = cx E u v H - cy E u v H := by linear_combination y1 - x1
  have hr2 : r2 = -cx E u v H - cy E u v H := by linear_combination y2 + x2
  have hD : 0 < 2 * cx E u v H ^ 2 + 2 * cy E u v H ^ 2 + 2 := by positivity
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 (u_ne huv)
  rw [dist_comm (H + r1 • v) H, dist_comm (H + s • u) H, dAdd, dAdd, dAdd, dAdd, dTwo, dTwo]
  simp only [mul_pow, sq_abs]
  rw [div_eq_div_iff (by rw [← add_mul, hS]; exact mul_ne_zero hD.ne' (pow_ne_zero 2 hu0.ne'))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0.ne')), hr1, hr2]
  linear_combination (-(2 ^ 2 * ‖v‖ ^ 2 * ‖u‖ ^ 2)) * hS

/-- apollonius-conics-books-i-iv-iii-30 (*Conics* III.30): "If two straight lines touching a hyperbola meet, and a
straight line is drawn through the points of contact, and through the meeting point a straight line is drawn
parallel to either of the asymptotes, cutting the section and the line joining the points of contact, the straight
line between the meeting point and the line joining the points of contact will be bisected by the section."
Tangents at `A`, `Γ` meet at `T`; the parallel to an asymptote through `T` meets the section at `B` and `AΓ` at `M`:
`TB = BM`. -/
def c49 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 →
  ∀ T A Γ B M w : Pt, A ≠ Γ → Touches (Br O u v 1) (BrIn O u v 1) A (T - A) →
    Touches (Br O u v 1) (BrIn O u v 1) Γ (T - Γ) → (w = u + v ∨ w = u - v) →
    B ∈ Br O u v 1 → (∃ s : ℝ, B = T + s • w) → (∃ m : ℝ, M = T + m • w) → (∃ μ : ℝ, M = A + μ • (Γ - A)) →
    dist T B = dist B M

theorem c49_true : c49 := by
  intro O u v huv T A Γ B M w _ hA hΓ hw hB ⟨s, hs⟩ ⟨m, hm⟩ ⟨μ, hμ⟩
  subst hs hm
  exact bisect huv hA.1.1 hΓ.1.1 (tan_br hA) (tan_br hΓ) hA.2.1 hw hB.1 hμ

/-- apollonius-conics-books-i-iv-iii-31 (*Conics* III.31): "If two straight lines touching the opposite sections
meet, and a straight line is drawn through the points of contact, and through the meeting point a straight line is
drawn parallel to an asymptote, cutting the section and the line joining the points of contact, the straight line
between the meeting point and the line joining the points of contact will be bisected by the section." Tangents at
`A`, `B` (on the two sections) meet at `Γ`; the parallel to an asymptote through `Γ` meets a section at `H` and `AB`
at `Θ`: `ΓH = HΘ`. -/
def c50 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 →
  ∀ Γ A B H Θ w : Pt, Touches (Br O u v 1) (BrIn O u v 1) A (Γ - A) →
    Touches (Br O u v (-1)) (BrIn O u v (-1)) B (Γ - B) → (w = u + v ∨ w = u - v) →
    H ∈ Hyp O u v → (∃ s : ℝ, H = Γ + s • w) → (∃ m : ℝ, Θ = Γ + m • w) → (∃ μ : ℝ, Θ = A + μ • (B - A)) →
    dist Γ H = dist H Θ

theorem c50_true : c50 := by
  intro O u v huv Γ A B H Θ w hA hB hw hH ⟨s, hs⟩ ⟨m, hm⟩ ⟨μ, hμ⟩
  subst hs hm
  exact bisect huv hA.1.1 hB.1.1 (tan_br hA) (tan_br hB) hA.2.1 hw hH hμ

/-! ### III.7, III.10–12, III.14, III.15 -/

/-- The quadrilateral `P₁P₂P₃P₄` is a genuine (convex) quadrilateral: its diagonals cross. -/
private def ConvQuad4 (P₁ P₂ P₃ P₄ : Pt) : Prop :=
  (openSegment ℝ P₁ P₃ ∩ openSegment ℝ P₂ P₄).Nonempty ∧ ¬ Collinear ℝ {P₁, P₂, P₃, P₄}

/-- apollonius-conics-books-i-iv-iii-7 (*Conics* III.7): "The same being supposed, if points are taken on each
section, and from them straight lines are drawn parallel to the tangents, meeting both the tangents and the
diameters, the quadrilaterals made by the lines so drawn and standing on the diameters will be equal to one
another." Tangents at `A ≠ B` of the section `Br O u v 1` meet at `E`; the diameters through the points of contact
are `OA`, `OB`. One point on each section (`Z`, `H`); `X` is the meeting of the parallel through `Z` to `EA` with
the parallel through `H` to `EB`; the parallels to `EB` through `Z`, `H` meet `OA` at `P₁`, `P₂`, the parallels to
`EA` through `H`, `Z` meet `OB` at `Q₁`, `Q₂`; then `P₁ZXP₂ = Q₁HXQ₂` (both labellings of the two points). -/
def c26 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 → ∀ A B E Z H X P₁ P₂ Q₁ Q₂ : Pt, A ≠ B →
    Touches (Br O u v 1) (BrIn O u v 1) A (E - A) → Touches (Br O u v 1) (BrIn O u v 1) B (E - B) →
    (Z ∈ Br O u v 1 ∧ H ∈ Br O u v (-1) ∨ Z ∈ Br O u v (-1) ∧ H ∈ Br O u v 1) →
    (∃ s : ℝ, X = Z + s • (E - A)) → (∃ s : ℝ, X = H + s • (E - B)) →
    (∃ s : ℝ, P₁ = Z + s • (E - B)) → (∃ s : ℝ, P₁ = O + s • (A - O)) →
    (∃ s : ℝ, P₂ = H + s • (E - B)) → (∃ s : ℝ, P₂ = O + s • (A - O)) →
    (∃ s : ℝ, Q₁ = H + s • (E - A)) → (∃ s : ℝ, Q₁ = O + s • (B - O)) →
    (∃ s : ℝ, Q₂ = Z + s • (E - A)) → (∃ s : ℝ, Q₂ = O + s • (B - O)) →
    ConvQuad4 P₁ Z X P₂ → ConvQuad4 Q₁ H X Q₂ →
    area (convexHull ℝ {P₁, Z, X, P₂}) = area (convexHull ℝ {Q₁, H, X, Q₂})

/-- apollonius-conics-books-i-iv-iii-10 (*Conics* III.10): "The same being supposed, let the points not be taken
where the diameters meet the sections; it is to be shown that the quadrilaterals are equal." III.7 for points not on
the diameters `OA`, `OB`. -/
def c29 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 → ∀ A B E Z H X P₁ P₂ Q₁ Q₂ : Pt, A ≠ B →
    Touches (Br O u v 1) (BrIn O u v 1) A (E - A) → Touches (Br O u v 1) (BrIn O u v 1) B (E - B) →
    (Z ∈ Br O u v 1 ∧ H ∈ Br O u v (-1) ∨ Z ∈ Br O u v (-1) ∧ H ∈ Br O u v 1) →
    (¬ ∃ s : ℝ, Z = O + s • (A - O)) → (¬ ∃ s : ℝ, Z = O + s • (B - O)) →
    (¬ ∃ s : ℝ, H = O + s • (A - O)) → (¬ ∃ s : ℝ, H = O + s • (B - O)) →
    (∃ s : ℝ, X = Z + s • (E - A)) → (∃ s : ℝ, X = H + s • (E - B)) →
    (∃ s : ℝ, P₁ = Z + s • (E - B)) → (∃ s : ℝ, P₁ = O + s • (A - O)) →
    (∃ s : ℝ, P₂ = H + s • (E - B)) → (∃ s : ℝ, P₂ = O + s • (A - O)) →
    (∃ s : ℝ, Q₁ = H + s • (E - A)) → (∃ s : ℝ, Q₁ = O + s • (B - O)) →
    (∃ s : ℝ, Q₂ = Z + s • (E - A)) → (∃ s : ℝ, Q₂ = O + s • (B - O)) →
    ConvQuad4 P₁ Z X P₂ → ConvQuad4 Q₁ H X Q₂ →
    area (convexHull ℝ {P₁, Z, X, P₂}) = area (convexHull ℝ {Q₁, H, X, Q₂})

/-- apollonius-conics-books-i-iv-iii-11 (*Conics* III.11): "The same being supposed, if a point is taken on either
section, and from it straight lines are drawn parallel, one to the tangent, the other to the line joining the points
of contact, the triangle made by them at the diameter drawn through the meeting point of the tangents differs from
the triangle cut off at the tangent and the diameter through the point of contact by the triangle cut off at the
meeting point of the tangents." Tangents at `A` (on `Br O u v 1`) and `Δ` (on `Br O u v (-1)`) meet at `E`; through
`H` on the sections the parallel to `AΔ` meets `OE` at `Θ`, the tangent at `A` at `K`, the diameter `OA` at `Λ`;
the parallel to the tangent `AE` meets `OE` at `M`. As the proof concludes: `HΘM = AKΛ + KEΘ`. -/
def c30 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 → ∀ A Δ E H Θ M K Λ : Pt,
    Touches (Br O u v 1) (BrIn O u v 1) A (E - A) → Touches (Br O u v (-1)) (BrIn O u v (-1)) Δ (E - Δ) →
    H ∈ Hyp O u v →
    (∃ s : ℝ, Θ = H + s • (Δ - A)) → (∃ s : ℝ, Θ = O + s • (E - O)) →
    (∃ s : ℝ, M = H + s • (E - A)) → (∃ s : ℝ, M = O + s • (E - O)) →
    (∃ s : ℝ, K = H + s • (Δ - A)) → (∃ s : ℝ, K = A + s • (E - A)) →
    (∃ s : ℝ, Λ = H + s • (Δ - A)) → (∃ s : ℝ, Λ = O + s • (A - O)) →
    area (convexHull ℝ {H, Θ, M}) = area (convexHull ℝ {A, K, Λ}) + area (convexHull ℝ {K, E, Θ})

/-- apollonius-conics-books-i-iv-iii-12 (*Conics* III.12): "The same being supposed, if two points are taken on
one section, and parallels are drawn from each, the quadrilaterals made by them will in the same way be equal."
Figure of III.11; `Z`, `H` on one section; `X` is the meeting of the parallel through `H` to `AΔ` with the parallel
through `Z` to the tangent `AE`; the parallels to `AE` through `Z`, `H` meet `OE` at `Q₁`, `Q₂`, the parallels to
`AΔ` through `H`, `Z` meet the diameter `OA` at `Q₃`, `Q₄`; then `Q₁Q₂HX = Q₃Q₄ZX`. -/
def c31 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 → ∀ A Δ E Z H X Q₁ Q₂ Q₃ Q₄ : Pt,
    Touches (Br O u v 1) (BrIn O u v 1) A (E - A) → Touches (Br O u v (-1)) (BrIn O u v (-1)) Δ (E - Δ) →
    (Z ∈ Br O u v 1 ∧ H ∈ Br O u v 1 ∨ Z ∈ Br O u v (-1) ∧ H ∈ Br O u v (-1)) →
    (∃ s : ℝ, X = H + s • (Δ - A)) → (∃ s : ℝ, X = Z + s • (E - A)) →
    (∃ s : ℝ, Q₁ = Z + s • (E - A)) → (∃ s : ℝ, Q₁ = O + s • (E - O)) →
    (∃ s : ℝ, Q₂ = H + s • (E - A)) → (∃ s : ℝ, Q₂ = O + s • (E - O)) →
    (∃ s : ℝ, Q₃ = H + s • (Δ - A)) → (∃ s : ℝ, Q₃ = O + s • (A - O)) →
    (∃ s : ℝ, Q₄ = Z + s • (Δ - A)) → (∃ s : ℝ, Q₄ = O + s • (A - O)) →
    ConvQuad4 Q₁ Q₂ H X → ConvQuad4 Q₃ Q₄ Z X →
    area (convexHull ℝ {Q₁, Q₂, H, X}) = area (convexHull ℝ {Q₃, Q₄, Z, X})

/-- apollonius-conics-books-i-iv-iii-14 (*Conics* III.14): "The same being supposed (III.13), if a point is taken on
either of the sections, and from it straight lines are drawn parallel to the tangents as far as the diameters, the
triangle formed at the centre will differ from the triangle formed in the same angle by the triangle having the
tangent as base and the centre as vertex." Tangents at `A` (on `Br O u v 1`) and `B` (on the adjacent conjugate
section `CBr O u v 1`) meet at `E`; the diameter `OB` meets the tangent at `A` in `H`, `OA` meets the tangent at `B`
in `Z`; through `X` on either touched section the parallel to `EA` meets `OA`, `OB` at `a₁`, `a₂`, the parallel to
`EB` meets them at `b₁`, `b₂`: `|Oa₁a₂ - Xa₁b₁| = OAH` and `|Ob₁b₂ - Xa₂b₂| = OBZ`. -/
def c33 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 → ∀ A B E X a₁ a₂ b₁ b₂ H Z : Pt,
    Touches (Br O u v 1) (BrIn O u v 1) A (E - A) → Touches (CBr O u v 1) (CBrIn O u v 1) B (E - B) →
    X ∈ Br O u v 1 ∪ CBr O u v 1 →
    (∃ s : ℝ, a₁ = X + s • (E - A)) → (∃ s : ℝ, a₁ = O + s • (A - O)) →
    (∃ s : ℝ, a₂ = X + s • (E - A)) → (∃ s : ℝ, a₂ = O + s • (B - O)) →
    (∃ s : ℝ, b₁ = X + s • (E - B)) → (∃ s : ℝ, b₁ = O + s • (A - O)) →
    (∃ s : ℝ, b₂ = X + s • (E - B)) → (∃ s : ℝ, b₂ = O + s • (B - O)) →
    (∃ s : ℝ, H = A + s • (E - A)) → (∃ s : ℝ, H = O + s • (B - O)) →
    (∃ s : ℝ, Z = B + s • (E - B)) → (∃ s : ℝ, Z = O + s • (A - O)) →
    |area (convexHull ℝ {O, a₁, a₂}) - area (convexHull ℝ {X, a₁, b₁})| = area (convexHull ℝ {O, A, H}) ∧
      |area (convexHull ℝ {O, b₁, b₂}) - area (convexHull ℝ {X, a₂, b₂})| = area (convexHull ℝ {O, B, Z})

/-- apollonius-conics-books-i-iv-iii-15 (*Conics* III.15): "If straight lines touching one of the conjugate
opposite sections meet, and diameters are drawn through the points of contact, and a point is taken on any of the
conjugate sections, and from it straight lines are drawn parallel to the tangents as far as the diameters, the
triangle made by them at the section is greater than the triangle formed at the centre by the triangle having the
tangent as base and the centre of the opposite sections as vertex." Tangents at `A ≠ B` of `Br O u v 1` meet at
`E`; `X` on the conjugate sections `Cnj O u v`; points as in III.14: `Xa₁b₁ = Oa₁a₂ + OAH`, `Xa₂b₂ = Ob₁b₂ + OBZ`. -/
def c34 : Prop :=
  ∀ O u v : Pt, cr u v ≠ 0 → ∀ A B E X a₁ a₂ b₁ b₂ H Z : Pt, A ≠ B →
    Touches (Br O u v 1) (BrIn O u v 1) A (E - A) → Touches (Br O u v 1) (BrIn O u v 1) B (E - B) →
    X ∈ Cnj O u v →
    (∃ s : ℝ, a₁ = X + s • (E - A)) → (∃ s : ℝ, a₁ = O + s • (A - O)) →
    (∃ s : ℝ, a₂ = X + s • (E - A)) → (∃ s : ℝ, a₂ = O + s • (B - O)) →
    (∃ s : ℝ, b₁ = X + s • (E - B)) → (∃ s : ℝ, b₁ = O + s • (A - O)) →
    (∃ s : ℝ, b₂ = X + s • (E - B)) → (∃ s : ℝ, b₂ = O + s • (B - O)) →
    (∃ s : ℝ, H = A + s • (E - A)) → (∃ s : ℝ, H = O + s • (B - O)) →
    (∃ s : ℝ, Z = B + s • (E - B)) → (∃ s : ℝ, Z = O + s • (A - O)) →
    area (convexHull ℝ {X, a₁, b₁}) = area (convexHull ℝ {O, a₁, a₂}) + area (convexHull ℝ {O, A, H}) ∧
      area (convexHull ℝ {X, a₂, b₂}) = area (convexHull ℝ {O, b₁, b₂}) + area (convexHull ℝ {O, B, Z})

end OldestOpen.Listed.r3u20
