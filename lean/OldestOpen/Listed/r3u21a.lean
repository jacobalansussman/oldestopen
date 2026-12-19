import Mathlib
import OldestOpen.Euclid.Basic

/-!
Unit r3u21, half a: Apollonius, *Conics* III.32–56 (Heiberg).

Conventions (not fixed by the rules).
* The plane is `Pt` of `OldestOpen.Euclid.Basic`. A *frame* is a pair `u, v` of linearly independent vectors; with an
  origin `O` it gives oblique coordinates `O + x • u + y • v`.
* Conic sections are taken, as in units r2u02 and r3u12, as affine images of standard curves (every section of a cone
  in the plane is one of these, and each of these is such a section):
  - parabola: `y = x²` (`O` a point of the section, `v` the direction of its diameter, `u` that of its ordinates);
  - ellipse (circle included): `x² + y² = 1` (`O` the centre, `u`, `v` conjugate half-diameters);
  - hyperbola (one section): `x y = 1`, `x > 0` (`O` the centre, the asymptotes the lines through `O` in the
    directions `u` and `v`); the opposite section: `x y = 1`, `x < 0`; the opposites: both.
  What lies *within* the section is `x² < y`, `x² + y² < 1`, `x > 0 ∧ x y > 1` (for the opposites `x y > 1`).
* A line `PΔ` *touches* the section at `P` (Apollonius I def., as in r2u02) when `P` is on the section, `Δ ≠ P`, and
  no point of the line `PΔ` falls within the section. A tangent from `Δ` touching at `P` is the line `PΔ`.
* "Ordinate-wise to a diameter `AB`" (the conjugate direction) is the direction `e` of the tangent at the end `A`
  (Apollonius I.17, II.5–6). The *figure* on a diameter `AB` of a central section is the rectangle of `AB` and the
  upright side `ℓ` (I.21 and the definitions of I.11–13): for every point `X` of the section, `L` on the line `AB`
  with `XL` ordinate-wise, `XL² = (ℓ / AB) · AL · LB` (`Fig`). The *axis* is a diameter whose ordinates are
  perpendicular to it (`Axis`).
* The points "arising from the application" (III.45–52, the foci): `F = A + t (B - A)` and the symmetric
  `F' = B + t (A - B)` with `AF · FB` equal to a quarter of the figure; in the ellipse `0 < t < 1` (falling short
  by a square), in the hyperbola and the opposites `t < 0` or `t > 1` (exceeding by a square) (`Appl`, `Defic`, `Exc`).
* A ratio of magnitudes is written as a quotient of lengths; "the whole is to the outer part as the inner parts to
  each other" is written with the products of the extremes and the means.
-/

open EuclideanGeometry Real
open OldestOpen.Euclid (Pt)

namespace OldestOpen.Listed.r3u21

namespace Ha

/-- Linearly independent pair. -/
def Frame (u v : Pt) : Prop := LinearIndependent ℝ ![u, v]

/-- Parabola `y = x²`. -/
def par (O u v : Pt) : Set Pt := {X | ∃ x y : ℝ, y = x ^ 2 ∧ X = O + x • u + y • v}
/-- Within the parabola. -/
def parIn (O u v : Pt) : Set Pt := {X | ∃ x y : ℝ, x ^ 2 < y ∧ X = O + x • u + y • v}
/-- Ellipse (circle included) `x² + y² = 1`. -/
def ell (O u v : Pt) : Set Pt := {X | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ X = O + x • u + y • v}
/-- Within the ellipse. -/
def ellIn (O u v : Pt) : Set Pt := {X | ∃ x y : ℝ, x ^ 2 + y ^ 2 < 1 ∧ X = O + x • u + y • v}
/-- Hyperbola (one section) `x y = 1`, `x > 0`; asymptotes `O + s u`, `O + s v`. -/
def hyp (O u v : Pt) : Set Pt := {X | ∃ x y : ℝ, 0 < x ∧ x * y = 1 ∧ X = O + x • u + y • v}
/-- Within the hyperbola. -/
def hypIn (O u v : Pt) : Set Pt := {X | ∃ x y : ℝ, 0 < x ∧ 1 < x * y ∧ X = O + x • u + y • v}
/-- The section opposite to `hyp O u v`. -/
def hypOpp (O u v : Pt) : Set Pt := {X | ∃ x y : ℝ, x < 0 ∧ x * y = 1 ∧ X = O + x • u + y • v}
/-- The opposite sections. -/
def opp (O u v : Pt) : Set Pt := {X | ∃ x y : ℝ, x * y = 1 ∧ X = O + x • u + y • v}
/-- Within the opposite sections. -/
def oppIn (O u v : Pt) : Set Pt := {X | ∃ x y : ℝ, 1 < x * y ∧ X = O + x • u + y • v}

/-- The line `PΔ` touches the section `K` (with inside `Kin`) at `P`. -/
def Touches (K Kin : Set Pt) (P Δ : Pt) : Prop := P ∈ K ∧ P ≠ Δ ∧ ∀ s : ℝ, P + s • (Δ - P) ∉ Kin

/-- A section of a cone, the circumference of a circle, or the opposite sections. -/
def Sec (K Kin : Set Pt) : Prop := ∃ O u v : Pt, Frame u v ∧
  ((K = par O u v ∧ Kin = parIn O u v) ∨ (K = ell O u v ∧ Kin = ellIn O u v) ∨
    (K = hyp O u v ∧ Kin = hypIn O u v) ∨ (K = opp O u v ∧ Kin = oppIn O u v))

/-- A section of a cone or the circumference of a circle. -/
def Sec3 (K Kin : Set Pt) : Prop := ∃ O u v : Pt, Frame u v ∧
  ((K = par O u v ∧ Kin = parIn O u v) ∨ (K = ell O u v ∧ Kin = ellIn O u v) ∨
    (K = hyp O u v ∧ Kin = hypIn O u v))

/-- An ellipse (or circle) with centre `O`. -/
def IsEll (K Kin : Set Pt) (O : Pt) : Prop := ∃ u v : Pt, Frame u v ∧ K = ell O u v ∧ Kin = ellIn O u v
/-- A hyperbola with centre `O`. -/
def IsHyp (K Kin : Set Pt) (O : Pt) : Prop := ∃ u v : Pt, Frame u v ∧ K = hyp O u v ∧ Kin = hypIn O u v
/-- Opposite sections with centre `O`. -/
def IsOpp (K Kin : Set Pt) (O : Pt) : Prop := ∃ u v : Pt, Frame u v ∧ K = opp O u v ∧ Kin = oppIn O u v
/-- A hyperbola, ellipse, circle or opposites with centre `O`. -/
def Cen (K Kin : Set Pt) (O : Pt) : Prop := IsEll K Kin O ∨ IsHyp K Kin O ∨ IsOpp K Kin O

/-- `ℓ` is the upright side of the figure on the diameter `AB`, ordinates in the direction `e`. -/
def Fig (K : Set Pt) (A B e : Pt) (ℓ : ℝ) : Prop :=
  0 < ℓ ∧ ∀ X ∈ K, ∀ L : Pt, ∀ s c : ℝ, L = A + s • (B - A) → X = L + c • e →
    dist X L ^ 2 = ℓ / dist A B * (dist A L * dist L B)

/-- `AB` is an axis: `A` on the section, the ordinates `e` (tangent at `A`) perpendicular to `AB`. -/
def Axis (K Kin : Set Pt) (A B e : Pt) : Prop :=
  A ∈ K ∧ Touches K Kin A (A + e) ∧ inner ℝ e (B - A) = 0

/-- The two points `F`, `F'` of the application of a quarter of the figure to `AB` on both sides. -/
def Appl (A B : Pt) (ℓ t : ℝ) (F F' : Pt) : Prop :=
  F = A + t • (B - A) ∧ F' = B + t • (A - B) ∧ dist A F * dist F B = ℓ * dist A B / 4

/-- Ellipse, application falling short by a square. -/
def Defic (K Kin : Set Pt) (A B : Pt) (t : ℝ) : Prop := IsEll K Kin (midpoint ℝ A B) ∧ 0 < t ∧ t < 1

/-- Hyperbola or opposites, application exceeding by a square. -/
def Exc (K Kin : Set Pt) (A B : Pt) (t : ℝ) : Prop :=
  (IsHyp K Kin (midpoint ℝ A B) ∨ IsOpp K Kin (midpoint ℝ A B)) ∧ (t < 0 ∨ 1 < t)

/-- The tangent at `E` meets the perpendiculars `A + s e`, `B + s e` at `Γ`, `Δ`. -/
def Meets (K Kin : Set Pt) (A B e E Γ Δ : Pt) : Prop :=
  Touches K Kin E Γ ∧ (∃ s : ℝ, Γ = A + s • e) ∧ (∃ s : ℝ, Δ = B + s • e) ∧ ∃ s : ℝ, Δ = E + s • (Γ - E)

/-! ### Coordinates -/

lemma fr_eq {u v : Pt} (hF : Frame u v) {O : Pt} {a b c d : ℝ}
    (h : O + a • u + b • v = O + c • u + d • v) : a = c ∧ b = d := by
  have h' : (a - c) • u + (b - d) • v = 0 := by
    have : (a - c) • u + (b - d) • v = (O + a • u + b • v) - (O + c • u + d • v) := by module
    rw [this, h, sub_self]
  have := (LinearIndependent.pair_iff.mp hF) _ _ h'
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma fr_span {u v : Pt} (hF : Frame u v) (O X : Pt) : ∃ a b : ℝ, X = O + a • u + b • v := by
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ Pt := by simp
  let bs := basisOfLinearIndependentOfCardEqFinrank hF hcard
  have h := bs.sum_repr (X - O)
  rw [Fin.sum_univ_two] at h
  have hb : ⇑bs = ![u, v] := coe_basisOfLinearIndependentOfCardEqFinrank hF hcard
  have h0 : bs 0 = u := by rw [hb]; rfl
  have h1 : bs 1 = v := by rw [hb]; rfl
  rw [h0, h1] at h
  refine ⟨bs.repr (X - O) 0, bs.repr (X - O) 1, ?_⟩
  rw [add_assoc, h]; abel

lemma fr_ne {u v : Pt} (hF : Frame u v) (c : ℝ) : u + c • v ≠ 0 := by
  intro h
  have := (LinearIndependent.pair_iff.mp hF) 1 c (by rw [one_smul]; exact h)
  norm_num at this

lemma frame_swap {u v : Pt} (hF : Frame u v) : Frame v u := by
  rw [Frame, LinearIndependent.pair_iff] at *
  intro s t h
  have := hF t s (by rw [add_comm]; exact h)
  exact ⟨this.2, this.1⟩

lemma hyp_swap (O u v : Pt) : hyp O u v = hyp O v u := by
  ext X; constructor <;>
  · rintro ⟨x, y, hx, hxy, rfl⟩
    refine ⟨y, x, ?_, by linarith [mul_comm x y], by abel⟩
    by_contra h; rw [not_lt] at h; nlinarith

lemma hypIn_swap (O u v : Pt) : hypIn O u v = hypIn O v u := by
  ext X; constructor <;>
  · rintro ⟨x, y, hx, hxy, rfl⟩
    refine ⟨y, x, ?_, by linarith [mul_comm x y], by abel⟩
    by_contra h; rw [not_lt] at h; nlinarith

lemma hypOpp_swap (O u v : Pt) : hypOpp O u v = hypOpp O v u := by
  ext X; constructor <;>
  · rintro ⟨x, y, hx, hxy, rfl⟩
    refine ⟨y, x, ?_, by linarith [mul_comm x y], by abel⟩
    by_contra h; rw [not_lt] at h; nlinarith

lemma hyp_sub {O u v X : Pt} (h : X ∈ hyp O u v) : X ∈ opp O u v := by
  obtain ⟨x, y, -, h1, h2⟩ := h; exact ⟨x, y, h1, h2⟩

lemma hypOpp_sub {O u v X : Pt} (h : X ∈ hypOpp O u v) : X ∈ opp O u v := by
  obtain ⟨x, y, -, h1, h2⟩ := h; exact ⟨x, y, h1, h2⟩

lemma hyp_hypOpp {O u v X : Pt} (hF : Frame u v) (h1 : X ∈ hyp O u v) (h2 : X ∈ hypOpp O u v) : False := by
  obtain ⟨x, y, hx, -, rfl⟩ := h1
  obtain ⟨x', y', hx', -, he⟩ := h2
  have := (fr_eq hF he).1; linarith

/-! ### Quadrics and polars -/

/-- Coefficients of a quadratic `a x² + b x y + c y² + d x + e y + f`. -/
structure Cf where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

/-- The quadratic. -/
noncomputable def Q (k : Cf) (x y : ℝ) : ℝ := k.a * x ^ 2 + k.b * x * y + k.c * y ^ 2 + k.d * x + k.e * y + k.f

/-- Its polar form. -/
noncomputable def Gp (k : Cf) (x y x' y' : ℝ) : ℝ :=
  k.a * x * x' + k.b * (x * y' + x' * y) / 2 + k.c * y * y' + k.d * (x + x') / 2 + k.e * (y + y') / 2 + k.f

/-- Its quadratic part. -/
noncomputable def qd (k : Cf) (α β : ℝ) : ℝ := k.a * α ^ 2 + k.b * α * β + k.c * β ^ 2

/-- Ellipse. -/
noncomputable def kE : Cf := ⟨1, 0, 1, 0, 0, -1⟩
/-- Parabola. -/
noncomputable def kP : Cf := ⟨1, 0, 0, 0, -1, 0⟩
/-- Hyperbola. -/
noncomputable def kH : Cf := ⟨0, 1, 0, 0, 0, -1⟩

lemma harm0 {A B C t t' : ℝ} (h1 : C + 2 * B + A = 0) (h2 : C + 2 * B * t + A * t ^ 2 = 0) (ht : t ≠ 1)
    (hK : C + B * t' = 0) (hnl : ¬ (A = 0 ∧ B = 0 ∧ C = 0)) : t' * (1 + t) = 2 * t := by
  have hB : 2 * B + A * (1 + t) = 0 := by
    have : (1 - t) * (2 * B + A * (1 + t)) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linarith : t = 1) ht
    · exact h
  have hC : C = A * t := by linear_combination h1 - hB
  by_cases hA : A = 0
  · exfalso; apply hnl
    have hB0 : B = 0 := by rw [hA] at hB; linarith
    exact ⟨hA, hB0, by rw [hC, hA, zero_mul]⟩
  · apply mul_left_cancel₀ hA
    linear_combination t' * hB - 2 * hK + 2 * hC

lemma harm1 (k : Cf) {a b α β t t' : ℝ}
    (hnl : ¬ (qd k α β = 0 ∧ Gp k a b (a + α) (b + β) - Q k a b = 0 ∧ Q k a b = 0))
    (h1 : Q k (a + α) (b + β) = 0) (h2 : Q k (a + t * α) (b + t * β) = 0) (ht : t ≠ 1)
    (hK : Gp k a b (a + t' * α) (b + t' * β) = 0) : t' * (1 + t) = 2 * t := by
  apply harm0 (A := qd k α β) (B := Gp k a b (a + α) (b + β) - Q k a b) (C := Q k a b) ?_ ?_ ht ?_ hnl
  · simp only [Q, Gp, qd] at h1 ⊢; linear_combination h1
  · simp only [Q, Gp, qd] at h2 ⊢; linear_combination h2
  · simp only [Q, Gp] at hK ⊢; linear_combination hK

/-! ### Tangents -/

lemma small {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) : ∃ δ > 0, δ * A < 1 ∧ δ * B < c := by
  refine ⟨min (1 / (A + 1)) (c / (B + 1)), lt_min (by positivity) (by positivity), ?_, ?_⟩
  · calc min (1 / (A + 1)) (c / (B + 1)) * A ≤ 1 / (A + 1) * A :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hA
      _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
  · calc min (1 / (A + 1)) (c / (B + 1)) * B ≤ c / (B + 1) * B :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hB
      _ < c := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith

lemma sqpos {k : ℝ} (hk : k ≠ 0) : 0 < k ^ 2 := lt_of_le_of_ne (sq_nonneg k) (Ne.symm (pow_ne_zero 2 hk))

lemma tanH {O u v P Δ : Pt} {x y a b : ℝ} (hP : P = O + x • u + y • v) (hxy : x * y = 1)
    (hΔ : Δ = O + a • u + b • v)
    (hT : ∀ s x' y' : ℝ, 0 < x' * x → 1 < x' * y' → P + s • (Δ - P) ≠ O + x' • u + y' • v) :
    Gp kH x y a b = 0 := by
  simp only [Gp, kH]
  by_contra hne
  have hk : x * (b - y) + y * (a - x) ≠ 0 := by
    intro h; apply hne; linear_combination (1 / 2) * h + hxy
  have hx : x ≠ 0 := by rintro rfl; simp at hxy
  obtain ⟨k, hk_def⟩ : ∃ k, k = x * (b - y) + y * (a - x) := ⟨_, rfl⟩
  rw [← hk_def] at hk
  obtain ⟨δ, hδ, h1, h2⟩ := small (abs_nonneg ((a - x) * (b - y))) (abs_nonneg (k * (a - x)))
    (abs_pos.mpr hx)
  apply hT (δ * k) (x + δ * k * (a - x)) (y + δ * k * (b - y))
  · have e1 : |δ * (k * (a - x)) * x| = δ * |k * (a - x)| * |x| := by
      rw [abs_mul, abs_mul, abs_of_pos hδ]
    have e2 := neg_abs_le (δ * (k * (a - x)) * x)
    have e3 : δ * |k * (a - x)| * |x| < |x| * |x| := mul_lt_mul_of_pos_right h2 (abs_pos.mpr hx)
    have e4 : |x| * |x| = x * x := abs_mul_abs_self x
    nlinarith
  · have e1 : |δ * ((a - x) * (b - y))| = δ * |(a - x) * (b - y)| := by rw [abs_mul, abs_of_pos hδ]
    have e2 := neg_abs_le (δ * ((a - x) * (b - y)))
    have e5 : (x + δ * k * (a - x)) * (y + δ * k * (b - y)) =
        1 + δ * k ^ 2 * (1 + δ * ((a - x) * (b - y))) := by
      linear_combination hxy - δ * k * hk_def
    rw [e5]
    have : 0 < δ * k ^ 2 * (1 + δ * ((a - x) * (b - y))) :=
      mul_pos (mul_pos hδ (sqpos hk)) (by linarith)
    linarith
  · rw [hP, hΔ]; module

lemma tanE {O u v P Δ : Pt} {x y a b : ℝ} (hP : P = O + x • u + y • v) (hxy : x ^ 2 + y ^ 2 = 1)
    (hΔ : Δ = O + a • u + b • v)
    (hT : ∀ s x' y' : ℝ, x' ^ 2 + y' ^ 2 < 1 → P + s • (Δ - P) ≠ O + x' • u + y' • v) :
    Gp kE x y a b = 0 := by
  simp only [Gp, kE]
  by_contra hne
  have hk : x * (a - x) + y * (b - y) ≠ 0 := by
    intro h; apply hne; linear_combination h + hxy
  obtain ⟨k, hk_def⟩ : ∃ k, k = x * (a - x) + y * (b - y) := ⟨_, rfl⟩
  rw [← hk_def] at hk
  have hS : 0 ≤ (a - x) ^ 2 + (b - y) ^ 2 := by positivity
  obtain ⟨δ, hδ, h1, -⟩ := small hS (le_refl 0) one_pos
  apply hT (-(δ * k)) (x - δ * k * (a - x)) (y - δ * k * (b - y))
  · have e : (x - δ * k * (a - x)) ^ 2 + (y - δ * k * (b - y)) ^ 2 =
        1 - δ * k ^ 2 * (2 - δ * ((a - x) ^ 2 + (b - y) ^ 2)) := by
      linear_combination hxy + 2 * δ * k * hk_def
    rw [e]
    have : 0 < δ * k ^ 2 * (2 - δ * ((a - x) ^ 2 + (b - y) ^ 2)) :=
      mul_pos (mul_pos hδ (sqpos hk)) (by linarith)
    linarith
  · rw [hP, hΔ]; module

lemma tanP {O u v P Δ : Pt} {x y a b : ℝ} (hP : P = O + x • u + y • v) (hxy : y = x ^ 2)
    (hΔ : Δ = O + a • u + b • v)
    (hT : ∀ s x' y' : ℝ, x' ^ 2 < y' → P + s • (Δ - P) ≠ O + x' • u + y' • v) :
    Gp kP x y a b = 0 := by
  simp only [Gp, kP]
  by_contra hne
  have hk : (b - y) - 2 * x * (a - x) ≠ 0 := by
    intro h; apply hne; linear_combination (-1 / 2) * h - hxy
  obtain ⟨k, hk_def⟩ : ∃ k, k = (b - y) - 2 * x * (a - x) := ⟨_, rfl⟩
  rw [← hk_def] at hk
  obtain ⟨δ, hδ, h1, -⟩ := small (sq_nonneg (a - x)) (le_refl 0) one_pos
  apply hT (δ * k) (x + δ * k * (a - x)) (y + δ * k * (b - y))
  · have e : (y + δ * k * (b - y)) - (x + δ * k * (a - x)) ^ 2 = δ * k ^ 2 * (1 - δ * (a - x) ^ 2) := by
      linear_combination hxy - δ * k * hk_def
    have : 0 < δ * k ^ 2 * (1 - δ * (a - x) ^ 2) := mul_pos (mul_pos hδ (sqpos hk)) (by linarith)
    linarith
  · rw [hP, hΔ]; module

/-- Coordinate data of a section: frame, equation, tangents, no line on it. -/
def KD (O u v : Pt) (k : Cf) (K Kin : Set Pt) : Prop :=
  Frame u v ∧ (∀ X ∈ K, ∃ x y : ℝ, Q k x y = 0 ∧ X = O + x • u + y • v) ∧
  (∀ P Δ : Pt, Touches K Kin P Δ → ∀ x y a b : ℝ, P = O + x • u + y • v → Δ = O + a • u + b • v →
    Gp k x y a b = 0) ∧
  (∀ a b α β : ℝ, qd k α β = 0 → Gp k a b (a + α) (b + β) - Q k a b = 0 → Q k a b = 0 → α = 0 ∧ β = 0)

lemma nol_H (a b α β : ℝ) (h1 : qd kH α β = 0) (h2 : Gp kH a b (a + α) (b + β) - Q kH a b = 0)
    (h3 : Q kH a b = 0) : α = 0 ∧ β = 0 := by
  simp only [qd, Gp, Q, kH] at h1 h2 h3
  have hab : a * b = 1 := by linear_combination h3
  have hαβ : α * β = 0 := by linear_combination h1
  have h2' : a * β + α * b = 0 := by linear_combination 2 * h2
  have ha : a ≠ 0 := by rintro rfl; simp at hab
  have hb : b ≠ 0 := by rintro rfl; simp at hab
  rcases mul_eq_zero.mp hαβ with h | h
  · subst h
    have : a * β = 0 := by linarith
    exact ⟨rfl, (mul_eq_zero.mp this).resolve_left ha⟩
  · subst h
    have : α * b = 0 := by linarith
    exact ⟨(mul_eq_zero.mp this).resolve_right hb, rfl⟩

lemma kd_ell {O u v : Pt} (hF : Frame u v) : KD O u v kE (ell O u v) (ellIn O u v) := by
  refine ⟨hF, ?_, ?_, ?_⟩
  · rintro X ⟨x, y, h, rfl⟩; exact ⟨x, y, by simp only [Q, kE]; linear_combination h, rfl⟩
  · rintro P Δ ⟨⟨x0, y0, h0, hP0⟩, -, hT⟩ x y a b hP hΔ
    obtain ⟨rfl, rfl⟩ := fr_eq hF (hP0.symm.trans hP)
    exact tanE hP h0 hΔ (fun s x' y' h' he => hT s ⟨x', y', h', he⟩)
  · intro a b α β h1 h2 h3
    simp only [qd, kE] at h1
    constructor <;> nlinarith [sq_nonneg α, sq_nonneg β]

lemma kd_par {O u v : Pt} (hF : Frame u v) : KD O u v kP (par O u v) (parIn O u v) := by
  refine ⟨hF, ?_, ?_, ?_⟩
  · rintro X ⟨x, y, h, rfl⟩; exact ⟨x, y, by simp only [Q, kP]; linear_combination -h, rfl⟩
  · rintro P Δ ⟨⟨x0, y0, h0, hP0⟩, -, hT⟩ x y a b hP hΔ
    obtain ⟨rfl, rfl⟩ := fr_eq hF (hP0.symm.trans hP)
    exact tanP hP h0 hΔ (fun s x' y' h' he => hT s ⟨x', y', h', he⟩)
  · intro a b α β h1 h2 h3
    simp only [qd, Gp, Q, kP] at h1 h2 h3
    have hα : α = 0 := by nlinarith [sq_nonneg α]
    subst hα
    exact ⟨rfl, by linarith⟩

lemma kd_hyp {O u v : Pt} (hF : Frame u v) : KD O u v kH (hyp O u v) (hypIn O u v) := by
  refine ⟨hF, ?_, ?_, nol_H⟩
  · rintro X ⟨x, y, -, h, rfl⟩; exact ⟨x, y, by simp only [Q, kH]; linear_combination h, rfl⟩
  · rintro P Δ ⟨⟨x0, y0, hx0, h0, hP0⟩, -, hT⟩ x y a b hP hΔ
    obtain ⟨rfl, rfl⟩ := fr_eq hF (hP0.symm.trans hP)
    refine tanH hP h0 hΔ (fun s x' y' h' h'' he => hT s ⟨x', y', ?_, h'', he⟩)
    by_contra hc; rw [not_lt] at hc; nlinarith

lemma kd_opp {O u v : Pt} (hF : Frame u v) : KD O u v kH (opp O u v) (oppIn O u v) := by
  refine ⟨hF, ?_, ?_, nol_H⟩
  · rintro X ⟨x, y, h, rfl⟩; exact ⟨x, y, by simp only [Q, kH]; linear_combination h, rfl⟩
  · rintro P Δ ⟨⟨x0, y0, h0, hP0⟩, -, hT⟩ x y a b hP hΔ
    obtain ⟨rfl, rfl⟩ := fr_eq hF (hP0.symm.trans hP)
    exact tanH hP h0 hΔ (fun s x' y' _ h'' he => hT s ⟨x', y', h'', he⟩)

lemma sec_kd {K Kin : Set Pt} (h : Sec K Kin) : ∃ O u v : Pt, ∃ k : Cf, KD O u v k K Kin := by
  obtain ⟨O, u, v, hF, h | h | h | h⟩ := h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨O, u, v, _, kd_par hF⟩
  · exact ⟨O, u, v, _, kd_ell hF⟩
  · exact ⟨O, u, v, _, kd_hyp hF⟩
  · exact ⟨O, u, v, _, kd_opp hF⟩

lemma sec3_kd {K Kin : Set Pt} (h : Sec3 K Kin) : ∃ O u v : Pt, ∃ k : Cf, KD O u v k K Kin := by
  obtain ⟨O, u, v, hF, h | h | h⟩ := h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨O, u, v, _, kd_par hF⟩
  · exact ⟨O, u, v, _, kd_ell hF⟩
  · exact ⟨O, u, v, _, kd_hyp hF⟩

/-! ### Harmonic division -/

lemma harm_geo {O u v : Pt} {k : Cf} {K Kin : Set Pt} (hk : KD O u v k K Kin) {S X₁ X₂ H : Pt}
    {a b t t' : ℝ} (hS : S = O + a • u + b • v) (h1 : X₁ ∈ K) (h2 : X₂ ∈ K) (hne : X₁ ≠ X₂)
    (ht : X₂ = S + t • (X₁ - S)) (hH : H = S + t' • (X₁ - S))
    (hpol : ∀ x y : ℝ, X₁ = O + x • u + y • v → H = O + (a + t' * (x - a)) • u + (b + t' * (y - b)) • v →
      Gp k a b (a + t' * (x - a)) (b + t' * (y - b)) = 0) :
    t' * (1 + t) = 2 * t := by
  obtain ⟨hF, hmem, -, hnol⟩ := hk
  obtain ⟨x1, y1, q1, e1⟩ := hmem _ h1
  obtain ⟨x2, y2, q2, e2⟩ := hmem _ h2
  have e2' : X₂ = O + (a + t * (x1 - a)) • u + (b + t * (y1 - b)) • v := by rw [ht, hS, e1]; module
  obtain ⟨rfl, rfl⟩ := fr_eq hF (e2.symm.trans e2')
  have htne : t ≠ 1 := by rintro rfl; apply hne; rw [ht]; module
  have hH' : H = O + (a + t' * (x1 - a)) • u + (b + t' * (y1 - b)) • v := by rw [hH, hS, e1]; module
  refine harm1 k ?_ (by rw [show a + (x1 - a) = x1 by ring, show b + (y1 - b) = y1 by ring]; exact q1)
    q2 htne (hpol x1 y1 e1 hH')
  rintro ⟨hA, hB, hC⟩
  obtain ⟨h0, h0'⟩ := hnol a b (x1 - a) (y1 - b) hA hB hC
  apply hne
  have : X₁ = S := by rw [e1, hS, show x1 = a by linarith, show y1 = b by linarith]
  rw [ht, this]; module

lemma harm_fin (S X : Pt) {t t' : ℝ} (h : t' * (1 + t) = 2 * t) :
    dist S (S + t • (X - S)) * dist (S + t' • (X - S)) X =
      dist S X * dist (S + t' • (X - S)) (S + t • (X - S)) := by
  have d1 : dist S (S + t • (X - S)) = |t| * ‖X - S‖ := by
    rw [dist_eq_norm, show S - (S + t • (X - S)) = (-t) • (X - S) by module, norm_smul, Real.norm_eq_abs,
      abs_neg]
  have d2 : dist (S + t' • (X - S)) X = |t' - 1| * ‖X - S‖ := by
    rw [dist_eq_norm, show S + t' • (X - S) - X = (t' - 1) • (X - S) by module, norm_smul, Real.norm_eq_abs]
  have d3 : dist S X = ‖X - S‖ := by rw [dist_comm, dist_eq_norm]
  have d4 : dist (S + t' • (X - S)) (S + t • (X - S)) = |t' - t| * ‖X - S‖ := by
    rw [dist_eq_norm, show S + t' • (X - S) - (S + t • (X - S)) = (t' - t) • (X - S) by module, norm_smul,
      Real.norm_eq_abs]
  have e : |t| * |t' - 1| = |t' - t| := by
    rw [← abs_mul, show t * (t' - 1) = -(t' - t) by linear_combination h, abs_neg]
  rw [d1, d2, d3, d4, ← e]; ring

lemma mid_co {O u v P Q : Pt} {p1 p2 q1 q2 : ℝ} (hP : P = O + p1 • u + p2 • v) (hQ : Q = O + q1 • u + q2 • v) :
    midpoint ℝ P Q = O + ((p1 + q1) / 2) • u + ((p2 + q2) / 2) • v := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, hP, hQ]; module

lemma ratio_line {X Y Z W w : Pt} {c1 c2 : ℝ} (h1 : X - Y = c1 • w) (h2 : Z - W = c2 • w) (hw : w ≠ 0) :
    dist X Y / dist Z W = |c1| / |c2| := by
  rw [dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw)

/-- Midpoint lemma for III.32–33: the parallel to an asymptote through the midpoint of the chord of contact. -/
lemma mid_asym {O u v P Q Δ Y : Pt} (hF : Frame u v) {p1 p2 q1 q2 a b r s : ℝ}
    (hP : P = O + p1 • u + p2 • v) (hQ : Q = O + q1 • u + q2 • v) (hp : p1 * p2 = 1) (hq : q1 * q2 = 1)
    (hΔ : Δ = O + a • u + b • v) (tP : Gp kH p1 p2 a b = 0) (tQ : Gp kH q1 q2 a b = 0)
    (hY : Y = Δ + r • (Q - P)) :
    (Y = midpoint ℝ P Q + s • u →
      midpoint ℝ (midpoint ℝ P Q) Y = O + ((p1 + q1) / 2 + s / 2) • u + ((p2 + q2) / 2) • v ∧
      ((p1 + q1) / 2 + s / 2) * ((p2 + q2) / 2) = 1) ∧
    (Y = midpoint ℝ P Q + s • v →
      midpoint ℝ (midpoint ℝ P Q) Y = O + ((p1 + q1) / 2) • u + ((p2 + q2) / 2 + s / 2) • v ∧
      ((p1 + q1) / 2) * ((p2 + q2) / 2 + s / 2) = 1) := by
  have hM := mid_co hP hQ
  have hY1 : Y = O + (a + r * (q1 - p1)) • u + (b + r * (q2 - p2)) • v := by rw [hY, hΔ, hP, hQ]; module
  simp only [Gp, kH] at tP tQ
  constructor
  · intro hs
    have hY2 : Y = O + ((p1 + q1) / 2 + s) • u + ((p2 + q2) / 2) • v := by rw [hs, hM]; module
    obtain ⟨e1, e2⟩ := fr_eq hF (hY1.symm.trans hY2)
    refine ⟨by rw [hs, hM, midpoint_eq_smul_add, invOf_eq_inv]; module, ?_⟩
    linear_combination (1 / 2) * tP + (1 / 2) * tQ + (r / 2) * hq - (r / 2) * hp
      - ((p1 + q1) / 2 / 2) * e2 - ((p2 + q2) / 2 / 2) * e1
  · intro hs
    have hY2 : Y = O + ((p1 + q1) / 2) • u + ((p2 + q2) / 2 + s) • v := by rw [hs, hM]; module
    obtain ⟨e1, e2⟩ := fr_eq hF (hY1.symm.trans hY2)
    refine ⟨by rw [hs, hM, midpoint_eq_smul_add, invOf_eq_inv]; module, ?_⟩
    linear_combination (1 / 2) * tP + (1 / 2) * tQ + (r / 2) * hq - (r / 2) * hp
      - ((p1 + q1) / 2 / 2) * e2 - ((p2 + q2) / 2 / 2) * e1

end Ha

open Ha

/-! ### III.32–36: the hyperbola and its asymptotes -/

/-- apollonius-conics-books-i-iv-iii-32 (Conics III.32): "If two straight lines touching a hyperbola meet, and a
straight line is drawn through the points of contact, and through the meeting point of the tangents a straight line
is drawn parallel to the line joining the points of contact, and through the midpoint of the line joining the points
of contact a straight line is drawn parallel to either of the asymptotes, the straight line between the midpoint and
the parallel will be bisected by the section." -/
def c01 : Prop :=
  ∀ O u v : Pt, Frame u v → ∀ P Q Δ Y w : Pt, (w = u ∨ w = v) →
    Touches (hyp O u v) (hypIn O u v) P Δ → Touches (hyp O u v) (hypIn O u v) Q Δ → P ≠ Q →
    (∃ r : ℝ, Y = Δ + r • (Q - P)) → (∃ s : ℝ, Y = midpoint ℝ P Q + s • w) →
    midpoint ℝ (midpoint ℝ P Q) Y ∈ hyp O u v

theorem c01_true : c01 := by
  rintro O u v hF P Q Δ Y w hw hP hQ - ⟨r, hr⟩ ⟨s, hs⟩
  obtain ⟨p1, p2, hp0, hp, hP'⟩ := hP.1
  obtain ⟨q1, q2, hq0, hq, hQ'⟩ := hQ.1
  obtain ⟨a, b, hΔ⟩ := fr_span hF O Δ
  have tP := (kd_hyp hF).2.2.1 _ _ hP _ _ _ _ hP' hΔ
  have tQ := (kd_hyp hF).2.2.1 _ _ hQ _ _ _ _ hQ' hΔ
  have hp2 : 0 < p2 := by by_contra h; rw [not_lt] at h; nlinarith
  have hq2 : 0 < q2 := by by_contra h; rw [not_lt] at h; nlinarith
  obtain ⟨hu, hv⟩ := mid_asym (s := s) hF hP' hQ' hp hq hΔ tP tQ hr
  rcases hw with rfl | rfl
  · obtain ⟨e, h⟩ := hu hs
    refine ⟨_, _, ?_, h, e⟩
    by_contra hc; rw [not_lt] at hc; nlinarith
  · obtain ⟨e, h⟩ := hv hs
    exact ⟨_, _, by linarith, h, e⟩

/-- apollonius-conics-books-i-iv-iii-33 (Conics III.33): "If two straight lines touching the opposite sections
meet, and a straight line is drawn through the points of contact, and through the meeting point of the tangents a
straight line parallel to the line joining the points of contact, and through the midpoint of the line joining the
points of contact a straight line parallel to either of the asymptotes, meeting the section and the parallel drawn
through the meeting point, the straight line between the midpoint and the parallel will be bisected by the
section." The two tangents touch one section each. -/
def c02 : Prop :=
  ∀ O u v : Pt, Frame u v → ∀ P Q Δ Y w : Pt, (w = u ∨ w = v) → P ∈ hyp O u v → Q ∈ hypOpp O u v →
    Touches (opp O u v) (oppIn O u v) P Δ → Touches (opp O u v) (oppIn O u v) Q Δ →
    (∃ r : ℝ, Y = Δ + r • (Q - P)) → (∃ s : ℝ, Y = midpoint ℝ P Q + s • w) →
    midpoint ℝ (midpoint ℝ P Q) Y ∈ opp O u v

theorem c02_true : c02 := by
  rintro O u v hF P Q Δ Y w hw - - hP hQ ⟨r, hr⟩ ⟨s, hs⟩
  obtain ⟨p1, p2, hp, hP'⟩ := hP.1
  obtain ⟨q1, q2, hq, hQ'⟩ := hQ.1
  obtain ⟨a, b, hΔ⟩ := fr_span hF O Δ
  have tP := (kd_opp hF).2.2.1 _ _ hP _ _ _ _ hP' hΔ
  have tQ := (kd_opp hF).2.2.1 _ _ hQ _ _ _ _ hQ' hΔ
  obtain ⟨hu, hv⟩ := mid_asym (s := s) hF hP' hQ' hp hq hΔ tP tQ hr
  rcases hw with rfl | rfl
  · obtain ⟨e, h⟩ := hu hs; exact ⟨_, _, h, e⟩
  · obtain ⟨e, h⟩ := hv hs; exact ⟨_, _, h, e⟩

private lemma c03_core {O u v : Pt} (hF : Frame u v) {H P Z : Pt} (hH : ∃ c : ℝ, H = O + c • u)
    (hT : Touches (hyp O u v) (hypIn O u v) P H) (hZ1 : ∃ r : ℝ, Z = P + r • u)
    (hZ2 : ∃ r : ℝ, Z = H + r • v) : midpoint ℝ H Z ∈ hyp O u v := by
  obtain ⟨c, rfl⟩ := hH
  obtain ⟨r, hr⟩ := hZ1
  obtain ⟨r', hr'⟩ := hZ2
  obtain ⟨p1, p2, hp0, hp, hP'⟩ := hT.1
  have tP := (kd_hyp hF).2.2.1 _ _ hT p1 p2 c 0 hP' (by module)
  simp only [Gp, kH] at tP
  have e1 : Z = O + (p1 + r) • u + p2 • v := by rw [hr, hP']; module
  have e2 : Z = O + c • u + r' • v := by rw [hr']
  obtain ⟨-, h2⟩ := fr_eq hF (e1.symm.trans e2)
  have hp2 : 0 < p2 := by by_contra h; rw [not_lt] at h; nlinarith
  refine ⟨c, r' / 2, by nlinarith, by rw [← h2]; linear_combination tP, ?_⟩
  rw [hr', midpoint_eq_smul_add, invOf_eq_inv]; module

/-- apollonius-conics-books-i-iv-iii-34 (Conics III.34): "If on either of the asymptotes of a hyperbola some point
is taken, and from it a straight line touches the section, and through the point of contact a straight line is
drawn parallel to the asymptote, the straight line drawn through the point taken parallel to the other asymptote
will be bisected by the section." (Bisected between the point taken and the parallel through the contact.) -/
def c03 : Prop :=
  ∀ O u v : Pt, Frame u v → ∀ w w' : Pt, (w = u ∧ w' = v ∨ w = v ∧ w' = u) → ∀ H P Z : Pt,
    (∃ c : ℝ, H = O + c • w) → Touches (hyp O u v) (hypIn O u v) P H →
    (∃ r : ℝ, Z = P + r • w) → (∃ r : ℝ, Z = H + r • w') → midpoint ℝ H Z ∈ hyp O u v

theorem c03_true : c03 := by
  rintro O u v hF w w' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) H P Z hH hT h1 h2
  · exact c03_core hF hH hT h1 h2
  · rw [hyp_swap] at hT ⊢; rw [hypIn_swap] at hT
    exact c03_core (frame_swap hF) hH hT h1 h2

private lemma c04_core {O u v : Pt} (hF : Frame u v) {H P X₁ X₂ Kp : Pt} (hH : ∃ c : ℝ, H = O + c • u)
    (hT : Touches (hyp O u v) (hypIn O u v) P H) (h1 : X₁ ∈ hyp O u v) (h2 : X₂ ∈ hyp O u v)
    (hne : X₁ ≠ X₂) (ht : ∃ t : ℝ, X₂ = H + t • (X₁ - H)) (hK : ∃ t' : ℝ, Kp = H + t' • (X₁ - H))
    (hKP : ∃ r : ℝ, Kp = P + r • u) : dist H X₂ * dist Kp X₁ = dist H X₁ * dist Kp X₂ := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨t, ht⟩ := ht
  obtain ⟨t', hK⟩ := hK
  obtain ⟨r, hr⟩ := hKP
  obtain ⟨p1, p2, -, -, hP'⟩ := hT.1
  have hc' : H = O + c • u + (0 : ℝ) • v := by rw [hc]; module
  have tP := (kd_hyp hF).2.2.1 _ _ hT p1 p2 c 0 hP' hc'
  have key := harm_geo (kd_hyp hF) hc' h1 h2 hne ht hK (fun x y _ hK' => by
    have e : Kp = O + (p1 + r) • u + p2 • v := by rw [hr, hP']; module
    obtain ⟨-, e2⟩ := fr_eq hF (hK'.symm.trans e)
    rw [e2]; simp only [Gp, kH] at tP ⊢; linear_combination tP)
  subst ht hK
  exact harm_fin H X₁ key

/-- apollonius-conics-books-i-iv-iii-35 (Conics III.35): "The same being supposed, if from the point taken a
straight line is drawn cutting the section in two points, then as the whole is to the part cut off outside, so will
be the parts cut off within" (by the parallel through the point of contact). -/
def c04 : Prop :=
  ∀ O u v : Pt, Frame u v → ∀ w w' : Pt, (w = u ∧ w' = v ∨ w = v ∧ w' = u) → ∀ H P X₁ X₂ Kp : Pt,
    (∃ c : ℝ, H = O + c • w) → Touches (hyp O u v) (hypIn O u v) P H →
    X₁ ∈ hyp O u v → X₂ ∈ hyp O u v → X₁ ≠ X₂ → (∃ t : ℝ, X₂ = H + t • (X₁ - H)) →
    (∃ t' : ℝ, Kp = H + t' • (X₁ - H)) → (∃ r : ℝ, Kp = P + r • w) →
    dist H X₂ * dist Kp X₁ = dist H X₁ * dist Kp X₂

theorem c04_true : c04 := by
  rintro O u v hF w w' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) H P X₁ X₂ Kp hH hT h1 h2 hne ht hK hKP
  · exact c04_core hF hH hT h1 h2 hne ht hK hKP
  · rw [hyp_swap] at hT h1 h2; rw [hypIn_swap] at hT
    exact c04_core (frame_swap hF) hH hT h1 h2 hne ht hK hKP

private lemma c05_core {O u v : Pt} (hF : Frame u v) {H P Θ Kp : Pt} (hH : ∃ c : ℝ, H = O + c • u)
    (hT : Touches (hyp O u v) (hypIn O u v) P H) (hΘ : Θ ∈ hyp O u v) (hΘP : Θ ≠ P)
    (hpar : ∀ k : ℝ, Θ - H ≠ k • v)
    (hone : ∀ X ∈ hyp O u v, (∃ s : ℝ, X = H + s • (Θ - H)) → X = Θ)
    (hK : ∃ s : ℝ, Kp = H + s • (Θ - H)) (hKP : ∃ r : ℝ, Kp = P + r • u) :
    (∃ Δ ∈ hypOpp O u v, ∃ s : ℝ, Δ = H + s • (Θ - H)) ∧
    ∀ Δ ∈ hypOpp O u v, (∃ s : ℝ, Δ = H + s • (Θ - H)) → dist Δ Kp * dist H Θ = dist Kp Θ * dist Δ H := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨p1, p2, hp0, hp, hP'⟩ := hT.1
  have hc' : H = O + c • u + (0 : ℝ) • v := by rw [hc]; module
  have tP := (kd_hyp hF).2.2.1 _ _ hT p1 p2 c 0 hP' hc'
  simp only [Gp, kH] at tP
  have hcp : c = 2 * p1 := by linear_combination 2 * p1 * tP - c * hp
  obtain ⟨θ1, θ2, hθ0, hθ, hΘ'⟩ := hΘ
  have hα : c - θ1 ≠ 0 := by
    intro h0; apply hpar θ2; rw [hΘ', hc, show θ1 = c by linarith]; module
  have hpt : H + (θ1 / (c - θ1)) • (Θ - H) = O + (c - θ1) • u + (1 / (c - θ1)) • v := by
    have e0 : H + (θ1 / (c - θ1)) • (Θ - H) =
        O + (c + θ1 / (c - θ1) * (θ1 - c)) • u + (θ1 / (c - θ1) * θ2) • v := by rw [hc, hΘ']; module
    have e1 : c + θ1 / (c - θ1) * (θ1 - c) = c - θ1 := by field_simp; ring
    have e2 : θ1 / (c - θ1) * θ2 = 1 / (c - θ1) := by rw [div_mul_eq_mul_div, hθ]
    rw [e0, e1, e2]
  constructor
  · rcases lt_or_gt_of_ne hα with hneg | hpos
    · exact ⟨_, ⟨c - θ1, 1 / (c - θ1), hneg, by field_simp, hpt⟩, _, rfl⟩
    · exfalso
      have hmem : H + (θ1 / (c - θ1)) • (Θ - H) ∈ hyp O u v := ⟨c - θ1, 1 / (c - θ1), hpos, by field_simp, hpt⟩
      have := hone _ hmem ⟨_, rfl⟩
      rw [hpt, hΘ'] at this
      obtain ⟨h1, h2⟩ := fr_eq hF this
      apply hΘP
      have hθ1 : θ1 = p1 := by linarith
      have hθ2 : θ2 = p2 := by
        have : p1 * (θ2 - p2) = 0 := by linear_combination hθ - hp - θ2 * hθ1
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hp0.ne')
      rw [hΘ', hP', hθ1, hθ2]
  · rintro Δ hΔ ⟨t, ht⟩
    obtain ⟨t', hK⟩ := hK
    obtain ⟨r, hr⟩ := hKP
    have hne : Θ ≠ Δ := by
      intro h; rw [h] at hΘ'; exact hyp_hypOpp hF ⟨θ1, θ2, hθ0, hθ, hΘ'⟩ hΔ
    have key := harm_geo (kd_opp hF) hc' (hyp_sub ⟨θ1, θ2, hθ0, hθ, hΘ'⟩) (hypOpp_sub hΔ) hne ht hK
      (fun x y _ hK' => by
        have e : Kp = O + (p1 + r) • u + p2 • v := by rw [hr, hP']; module
        obtain ⟨-, e2⟩ := fr_eq hF (hK'.symm.trans e)
        rw [e2]; simp only [Gp, kH]; linear_combination tP)
    subst ht hK
    have := harm_fin H Θ key
    rw [dist_comm (H + t • (Θ - H)) (H + t' • (Θ - H)), dist_comm (H + t • (Θ - H)) H]
    linear_combination -this

/-- apollonius-conics-books-i-iv-iii-36 (Conics III.36): "The same being supposed, if a straight line drawn from
that point neither cuts the section in two points nor is parallel to the asymptote, it will meet the opposite
section, and as the whole is to the part between the section and the parallel drawn through the point of contact,
so will be the straight line between the opposite section and the asymptote to the straight line between the
asymptote and the other section." The line `HΘ` meets the section at `Θ`, is not the tangent (`Θ ≠ P`), is not
parallel to the other asymptote, and meets the section in no other point; `Kp` is its meeting with the parallel
through the point of contact. -/
def c05 : Prop :=
  ∀ O u v : Pt, Frame u v → ∀ w w' : Pt, (w = u ∧ w' = v ∨ w = v ∧ w' = u) → ∀ H P Θ Kp : Pt,
    (∃ c : ℝ, H = O + c • w) → Touches (hyp O u v) (hypIn O u v) P H →
    Θ ∈ hyp O u v → Θ ≠ P → (∀ k : ℝ, Θ - H ≠ k • w') →
    (∀ X ∈ hyp O u v, (∃ s : ℝ, X = H + s • (Θ - H)) → X = Θ) →
    (∃ s : ℝ, Kp = H + s • (Θ - H)) → (∃ r : ℝ, Kp = P + r • w) →
    (∃ Δ ∈ hypOpp O u v, ∃ s : ℝ, Δ = H + s • (Θ - H)) ∧
    ∀ Δ ∈ hypOpp O u v, (∃ s : ℝ, Δ = H + s • (Θ - H)) → dist Δ Kp * dist H Θ = dist Kp Θ * dist Δ H

theorem c05_true : c05 := by
  rintro O u v hF w w' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) H P Θ Kp hH hT hΘ hΘP hpar hone hK hKP
  · exact c05_core hF hH hT hΘ hΘP hpar hone hK hKP
  · rw [hyp_swap] at hT hΘ hone; rw [hypIn_swap] at hT; rw [hypOpp_swap]
    exact c05_core (frame_swap hF) hH hT hΘ hΘP hpar hone hK hKP

/-! ### III.37–40: harmonic division by the chord of contact -/

/-- apollonius-conics-books-i-iv-iii-37 (Conics III.37): "If two straight lines touching a section of a cone or
the circumference of a circle or the opposite sections meet, and a straight line is drawn joining their points of
contact, and from the meeting point of the tangents a straight line is drawn cutting the line in two points, then
as the whole is to the part cut off outside, so will be the parts made by the line joining the points of
contact." For a section or circle the line cuts it twice; for the opposite sections the tangents touch one section
each and the line cuts one section in two points (the line cutting both sections is III.39, `c08`). -/
def c06 : Prop :=
  (∀ K Kin : Set Pt, Sec3 K Kin → ∀ P Q Δ X₁ X₂ H : Pt, P ≠ Q → Touches K Kin P Δ → Touches K Kin Q Δ →
    X₁ ∈ K → X₂ ∈ K → X₁ ≠ X₂ → (∃ t : ℝ, X₂ = Δ + t • (X₁ - Δ)) → (∃ t' : ℝ, H = Δ + t' • (X₁ - Δ)) →
    (∃ r : ℝ, H = P + r • (Q - P)) → dist Δ X₂ * dist H X₁ = dist Δ X₁ * dist H X₂) ∧
  (∀ O u v : Pt, Frame u v → ∀ P Q Δ X₁ X₂ H : Pt, P ∈ hyp O u v → Q ∈ hypOpp O u v →
    Touches (opp O u v) (oppIn O u v) P Δ → Touches (opp O u v) (oppIn O u v) Q Δ →
    (X₁ ∈ hyp O u v ∧ X₂ ∈ hyp O u v ∨ X₁ ∈ hypOpp O u v ∧ X₂ ∈ hypOpp O u v) → X₁ ≠ X₂ →
    (∃ t : ℝ, X₂ = Δ + t • (X₁ - Δ)) → (∃ t' : ℝ, H = Δ + t' • (X₁ - Δ)) →
    (∃ r : ℝ, H = P + r • (Q - P)) → dist Δ X₂ * dist H X₁ = dist Δ X₁ * dist H X₂)

private lemma c06_core {O u v : Pt} {k : Cf} {K Kin : Set Pt} (hk : KD O u v k K Kin) {P Q Δ X₁ X₂ H : Pt}
    (hP : Touches K Kin P Δ) (hQ : Touches K Kin Q Δ) (h1 : X₁ ∈ K) (h2 : X₂ ∈ K) (hne : X₁ ≠ X₂)
    (ht : ∃ t : ℝ, X₂ = Δ + t • (X₁ - Δ)) (hH : ∃ t' : ℝ, H = Δ + t' • (X₁ - Δ)) (hr : ∃ r : ℝ, H = P + r • (Q - P)) :
    dist Δ X₂ * dist H X₁ = dist Δ X₁ * dist H X₂ := by
  obtain ⟨t, ht⟩ := ht
  obtain ⟨t', hH⟩ := hH
  obtain ⟨r, hr⟩ := hr
  obtain ⟨a, b, hΔ⟩ := fr_span hk.1 O Δ
  obtain ⟨p1, p2, -, hP'⟩ := hk.2.1 _ hP.1
  obtain ⟨q1, q2, -, hQ'⟩ := hk.2.1 _ hQ.1
  have tP := hk.2.2.1 _ _ hP _ _ _ _ hP' hΔ
  have tQ := hk.2.2.1 _ _ hQ _ _ _ _ hQ' hΔ
  have key := harm_geo hk hΔ h1 h2 hne ht hH (fun x y _ hH' => by
    have e : H = O + (p1 + r * (q1 - p1)) • u + (p2 + r * (q2 - p2)) • v := by rw [hr, hP', hQ']; module
    obtain ⟨e1, e2⟩ := fr_eq hk.1 (hH'.symm.trans e)
    rw [e1, e2]; simp only [Gp] at tP tQ ⊢; linear_combination (1 - r) * tP + r * tQ)
  subst ht hH
  exact harm_fin Δ X₁ key

private lemma c06_br {O u v X₁ X₂ : Pt}
    (hX : X₁ ∈ hyp O u v ∧ X₂ ∈ hyp O u v ∨ X₁ ∈ hypOpp O u v ∧ X₂ ∈ hypOpp O u v) :
    X₁ ∈ opp O u v ∧ X₂ ∈ opp O u v := by
  rcases hX with ⟨a, b⟩ | ⟨a, b⟩
  exacts [⟨hyp_sub a, hyp_sub b⟩, ⟨hypOpp_sub a, hypOpp_sub b⟩]

theorem c06_true : c06 := by
  refine ⟨?_, ?_⟩
  · rintro K Kin hS P Q Δ X₁ X₂ H - hP hQ h1 h2 hne ht hH hr
    obtain ⟨O, u, v, k, hk⟩ := sec3_kd hS
    exact c06_core hk hP hQ h1 h2 hne ht hH hr
  · rintro O u v hF P Q Δ X₁ X₂ H - - hP hQ hX hne ht hH hr
    exact c06_core (kd_opp hF) hP hQ (c06_br hX).1 (c06_br hX).2 hne ht hH hr

private lemma c07_core {O u v : Pt} {k : Cf} {K Kin : Set Pt} (hk : KD O u v k K Kin) {P Q Δ X₁ X₂ Z : Pt}
    (hP : Touches K Kin P Δ) (hQ : Touches K Kin Q Δ) (h1 : X₁ ∈ K) (h2 : X₂ ∈ K) (hne : X₁ ≠ X₂)
    (ht : ∃ t : ℝ, X₂ = midpoint ℝ P Q + t • (X₁ - midpoint ℝ P Q))
    (hZ : ∃ t' : ℝ, Z = midpoint ℝ P Q + t' • (X₁ - midpoint ℝ P Q)) (hr : ∃ r : ℝ, Z = Δ + r • (Q - P)) :
    dist Z X₂ * dist (midpoint ℝ P Q) X₁ = dist Z X₁ * dist (midpoint ℝ P Q) X₂ := by
  obtain ⟨t, ht⟩ := ht
  obtain ⟨t', hZ⟩ := hZ
  obtain ⟨r, hr⟩ := hr
  obtain ⟨a, b, hΔ⟩ := fr_span hk.1 O Δ
  obtain ⟨p1, p2, qp, hP'⟩ := hk.2.1 _ hP.1
  obtain ⟨q1, q2, qq, hQ'⟩ := hk.2.1 _ hQ.1
  have tP := hk.2.2.1 _ _ hP _ _ _ _ hP' hΔ
  have tQ := hk.2.2.1 _ _ hQ _ _ _ _ hQ' hΔ
  have hM := mid_co hP' hQ'
  have key := harm_geo hk hM h1 h2 hne ht hZ (fun x y _ hZ' => by
    have e : Z = O + (a + r * (q1 - p1)) • u + (b + r * (q2 - p2)) • v := by rw [hr, hΔ, hP', hQ']; module
    obtain ⟨e1, e2⟩ := fr_eq hk.1 (hZ'.symm.trans e)
    rw [e1, e2]; simp only [Gp, Ha.Q] at tP tQ qp qq ⊢
    linear_combination (1 / 2) * tP + (1 / 2) * tQ + (r / 2) * qq - (r / 2) * qp)
  subst ht hZ
  have := harm_fin (midpoint ℝ P Q) X₁ key
  linear_combination -this

/-- apollonius-conics-books-i-iv-iii-38 (Conics III.38): "The same being supposed, if through the meeting point of
the tangents a straight line is drawn parallel to the line joining the points of contact, and a straight line drawn
through the midpoint of the line joining the points of contact cuts the section in two points and the straight line
drawn through the meeting point parallel to the line joining the points of contact, then as the whole line so drawn
is to the part cut off outside between the section and the parallel, so will be the parts made by the line drawn to
the points of contact." As in III.37: for the opposite sections the tangents touch one section each and the line
cuts one section in two points (the line cutting both sections is III.40, `c09`). -/
def c07 : Prop :=
  (∀ K Kin : Set Pt, Sec3 K Kin → ∀ P Q Δ X₁ X₂ Z : Pt, P ≠ Q → Touches K Kin P Δ → Touches K Kin Q Δ →
    X₁ ∈ K → X₂ ∈ K → X₁ ≠ X₂ →
    (∃ t : ℝ, X₂ = midpoint ℝ P Q + t • (X₁ - midpoint ℝ P Q)) →
    (∃ t' : ℝ, Z = midpoint ℝ P Q + t' • (X₁ - midpoint ℝ P Q)) → (∃ r : ℝ, Z = Δ + r • (Q - P)) →
    dist Z X₂ * dist (midpoint ℝ P Q) X₁ = dist Z X₁ * dist (midpoint ℝ P Q) X₂) ∧
  (∀ O u v : Pt, Frame u v → ∀ P Q Δ X₁ X₂ Z : Pt, P ∈ hyp O u v → Q ∈ hypOpp O u v →
    Touches (opp O u v) (oppIn O u v) P Δ → Touches (opp O u v) (oppIn O u v) Q Δ →
    (X₁ ∈ hyp O u v ∧ X₂ ∈ hyp O u v ∨ X₁ ∈ hypOpp O u v ∧ X₂ ∈ hypOpp O u v) → X₁ ≠ X₂ →
    (∃ t : ℝ, X₂ = midpoint ℝ P Q + t • (X₁ - midpoint ℝ P Q)) →
    (∃ t' : ℝ, Z = midpoint ℝ P Q + t' • (X₁ - midpoint ℝ P Q)) → (∃ r : ℝ, Z = Δ + r • (Q - P)) →
    dist Z X₂ * dist (midpoint ℝ P Q) X₁ = dist Z X₁ * dist (midpoint ℝ P Q) X₂)

theorem c07_true : c07 := by
  refine ⟨?_, ?_⟩
  · rintro K Kin hS P Q Δ X₁ X₂ Z - hP hQ h1 h2 hne ht hZ hr
    obtain ⟨O, u, v, k, hk⟩ := sec3_kd hS
    exact c07_core hk hP hQ h1 h2 hne ht hZ hr
  · rintro O u v hF P Q Δ X₁ X₂ Z - - hP hQ hX hne ht hZ hr
    exact c07_core (kd_opp hF) hP hQ (c06_br hX).1 (c06_br hX).2 hne ht hZ hr

/-- apollonius-conics-books-i-iv-iii-39 (Conics III.39): "If two straight lines touching the opposite sections
meet, and a straight line is drawn through the points of contact, and from the meeting point of the tangents a
straight line is drawn cutting both sections and the line joining the points of contact, then as the whole line so
drawn is to the part cut off outside between the section and the line joining the points of contact, so will be
the segments of the line made by the sections and the meeting point of the tangents" (`EH : HZ = EΔ : ΔZ`). -/
def c08 : Prop :=
  ∀ O u v : Pt, Frame u v → ∀ P Q Δ E Z H : Pt, P ∈ hyp O u v → Q ∈ hypOpp O u v →
    Touches (opp O u v) (oppIn O u v) P Δ → Touches (opp O u v) (oppIn O u v) Q Δ →
    (E ∈ hyp O u v ∧ Z ∈ hypOpp O u v ∨ E ∈ hypOpp O u v ∧ Z ∈ hyp O u v) →
    (∃ t : ℝ, Z = Δ + t • (E - Δ)) → (∃ t' : ℝ, H = Δ + t' • (E - Δ)) → (∃ r : ℝ, H = P + r • (Q - P)) →
    dist E H * dist Δ Z = dist H Z * dist E Δ

theorem c08_true : c08 := by
  rintro O u v hF P Q Δ E Z H - - hP hQ hEZ ⟨t, ht⟩ ⟨t', hH⟩ ⟨r, hr⟩
  have hk := kd_opp (O := O) hF
  have hE : E ∈ opp O u v := by rcases hEZ with ⟨h, -⟩ | ⟨h, -⟩; exacts [hyp_sub h, hypOpp_sub h]
  have hZ : Z ∈ opp O u v := by rcases hEZ with ⟨-, h⟩ | ⟨-, h⟩; exacts [hypOpp_sub h, hyp_sub h]
  have hne : E ≠ Z := by
    rintro rfl; rcases hEZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [hyp_hypOpp hF h1 h2, hyp_hypOpp hF h2 h1]
  obtain ⟨a, b, hΔ⟩ := fr_span hF O Δ
  obtain ⟨p1, p2, -, hP'⟩ := hk.2.1 _ hP.1
  obtain ⟨q1, q2, -, hQ'⟩ := hk.2.1 _ hQ.1
  have tP := hk.2.2.1 _ _ hP _ _ _ _ hP' hΔ
  have tQ := hk.2.2.1 _ _ hQ _ _ _ _ hQ' hΔ
  have key := harm_geo hk hΔ hE hZ hne ht hH (fun x y _ hH' => by
    have e : H = O + (p1 + r * (q1 - p1)) • u + (p2 + r * (q2 - p2)) • v := by rw [hr, hP', hQ']; module
    obtain ⟨e1, e2⟩ := fr_eq hF (hH'.symm.trans e)
    rw [e1, e2]; simp only [Gp] at tP tQ ⊢; linear_combination (1 - r) * tP + r * tQ)
  subst ht hH
  have := harm_fin Δ E key
  rw [dist_comm E, dist_comm E Δ]
  linear_combination this

/-- apollonius-conics-books-i-iv-iii-40 (Conics III.40): "The same being supposed, if through the meeting point of
the tangents a straight line is drawn parallel to the line joining the points of contact, and a straight line drawn
from the midpoint of the line joining the points of contact cuts both sections and the straight line parallel to
the line joining the points of contact, then as the whole line so drawn is to the part cut off outside between the
parallel and the section, so will be the parts of the line made by the sections and the line joining the points of
contact." -/
def c09 : Prop :=
  ∀ O u v : Pt, Frame u v → ∀ P Q Δ X₁ X₂ Z : Pt, P ∈ hyp O u v → Q ∈ hypOpp O u v →
    Touches (opp O u v) (oppIn O u v) P Δ → Touches (opp O u v) (oppIn O u v) Q Δ →
    (X₁ ∈ hyp O u v ∧ X₂ ∈ hypOpp O u v ∨ X₁ ∈ hypOpp O u v ∧ X₂ ∈ hyp O u v) →
    (∃ t : ℝ, X₂ = midpoint ℝ P Q + t • (X₁ - midpoint ℝ P Q)) →
    (∃ t' : ℝ, Z = midpoint ℝ P Q + t' • (X₁ - midpoint ℝ P Q)) → (∃ r : ℝ, Z = Δ + r • (Q - P)) →
    dist Z X₂ * dist (midpoint ℝ P Q) X₁ = dist Z X₁ * dist (midpoint ℝ P Q) X₂

theorem c09_true : c09 := by
  rintro O u v hF P Q Δ X₁ X₂ Z - - hP hQ hX ht hZ hr
  have h1 : X₁ ∈ opp O u v := by rcases hX with ⟨h, -⟩ | ⟨h, -⟩; exacts [hyp_sub h, hypOpp_sub h]
  have h2 : X₂ ∈ opp O u v := by rcases hX with ⟨-, h⟩ | ⟨-, h⟩; exacts [hypOpp_sub h, hyp_sub h]
  have hne : X₁ ≠ X₂ := by
    rintro rfl; rcases hX with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [hyp_hypOpp hF h1 h2, hyp_hypOpp hF h2 h1]
  exact c07_core (kd_opp hF) hP hQ h1 h2 hne ht hZ hr

/-! ### III.41–44 -/

/-- apollonius-conics-books-i-iv-iii-41 (Conics III.41): "If three straight lines touching a parabola meet one
another, they will be cut in the same ratio." In Apollonius' lettering (tangents `AΔE` at `A`, `EZΓ` at `Γ`,
`ΔBZ` at `B`): `ΓZ : ZE = EΔ : ΔA = ZB : BΔ`. -/
def c10 : Prop :=
  ∀ O u v : Pt, Frame u v → ∀ A B Γ Δ E Z : Pt, A ≠ B → B ≠ Γ → A ≠ Γ →
    Touches (par O u v) (parIn O u v) A E → Touches (par O u v) (parIn O u v) Γ E →
    Touches (par O u v) (parIn O u v) A Δ → Touches (par O u v) (parIn O u v) B Δ →
    Touches (par O u v) (parIn O u v) B Z → Touches (par O u v) (parIn O u v) Γ Z →
    dist Γ Z / dist Z E = dist E Δ / dist Δ A ∧ dist E Δ / dist Δ A = dist Z B / dist B Δ

private lemma c10_meet {O u v : Pt} (hF : Frame u v) {A Γ E : Pt} {a g : ℝ} (hA : A = O + a • u + a ^ 2 • v)
    (hG : Γ = O + g • u + g ^ 2 • v) (hag : a ≠ g)
    (h1 : Touches (par O u v) (parIn O u v) A E) (h2 : Touches (par O u v) (parIn O u v) Γ E) :
    E = O + ((a + g) / 2) • u + (a * g) • v := by
  obtain ⟨e1, e2, hE⟩ := fr_span hF O E
  have tA := (kd_par hF).2.2.1 _ _ h1 _ _ _ _ hA hE
  have tG := (kd_par hF).2.2.1 _ _ h2 _ _ _ _ hG hE
  simp only [Gp, kP] at tA tG
  have he1 : e1 = (a + g) / 2 := by
    have : (a - g) * (e1 - (a + g) / 2) = 0 := by linear_combination tA - tG
    exact by linarith [(mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hag)]
  have he2 : e2 = a * g := by linear_combination -2 * tA + 2 * a * he1
  rw [hE, he1, he2]

theorem c10_true : c10 := by
  rintro O u v hF A B Γ Δ E Z hAB hBΓ hAΓ hAE hΓE hAΔ hBΔ hBZ hΓZ
  obtain ⟨a, a2, rfl, hA⟩ := hAE.1
  obtain ⟨b, b2, rfl, hB⟩ := hBΔ.1
  obtain ⟨g, g2, rfl, hG⟩ := hΓE.1
  have hab : a ≠ b := by rintro rfl; exact hAB (hA.trans hB.symm)
  have hbg : b ≠ g := by rintro rfl; exact hBΓ (hB.trans hG.symm)
  have hag : a ≠ g := by rintro rfl; exact hAΓ (hA.trans hG.symm)
  have hE := c10_meet hF hA hG hag hAE hΓE
  have hΔ := c10_meet hF hA hB hab hAΔ hBΔ
  have hZ := c10_meet hF hB hG hbg hBZ hΓZ
  have r1 : dist Γ Z / dist Z E = |(g - b) / 2| / |(b - a) / 2| :=
    ratio_line (w := u + (2 * g) • v) (by rw [hG, hZ]; module) (by rw [hZ, hE]; module) (fr_ne hF _)
  have r2 : dist E Δ / dist Δ A = |(g - b) / 2| / |(b - a) / 2| :=
    ratio_line (w := u + (2 * a) • v) (by rw [hE, hΔ]; module) (by rw [hΔ, hA]; module) (fr_ne hF _)
  have r3 : dist Z B / dist B Δ = |(g - b) / 2| / |(b - a) / 2| :=
    ratio_line (w := u + (2 * b) • v) (by rw [hZ, hB]; module) (by rw [hB, hΔ]; module) (fr_ne hF _)
  rw [r1, r2, r3]; exact ⟨rfl, rfl⟩

/-- A tangent to the hyperbola meets the asymptotes at `O + 2x u` and `O + 2y v`. -/
private lemma hyp_asym {O u v : Pt} (hF : Frame u v) {K Kin : Set Pt} (hk : KD O u v kH K Kin) {P Γ Δ : Pt}
    {p1 p2 : ℝ} (hP' : P = O + p1 • u + p2 • v) (hp : p1 * p2 = 1)
    (hT : Touches K Kin P Γ) (hΓ : ∃ c : ℝ, Γ = O + c • u) (hΔ : ∃ d : ℝ, Δ = O + d • v)
    (hl : ∃ s : ℝ, Δ = P + s • (Γ - P)) : Γ = O + (2 * p1) • u ∧ Δ = O + (2 * p2) • v := by
  obtain ⟨c, hc⟩ := hΓ
  obtain ⟨d, hd⟩ := hΔ
  obtain ⟨s, hs⟩ := hl
  have tP := hk.2.2.1 _ _ hT p1 p2 c 0 hP' (by rw [hc]; module)
  simp only [Gp, kH] at tP
  have hcp : c = 2 * p1 := by linear_combination 2 * p1 * tP - c * hp
  have e1 : Δ = O + (p1 + s * (c - p1)) • u + (p2 - s * p2) • v := by rw [hs, hP', hc]; module
  have e2 : Δ = O + (0 : ℝ) • u + d • v := by rw [hd]; module
  obtain ⟨h1, h2⟩ := fr_eq hF (e1.symm.trans e2)
  have hp1 : p1 ≠ 0 := by rintro rfl; simp at hp
  have hs1 : s = -1 := by
    have : p1 * (1 + s) = 0 := by rw [hcp] at h1; linear_combination h1
    linarith [(mul_eq_zero.mp this).resolve_left hp1]
  refine ⟨by rw [hc, hcp], ?_⟩
  rw [hd, ← h2, hs1]; congr 2; ring

private lemma dist_O (O w : Pt) (c : ℝ) : dist O (O + c • w) = |c| * ‖w‖ := by
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]

/-- apollonius-conics-books-i-iv-iii-43 (Conics III.43): "If a straight line touches a hyperbola, it will cut off
from the asymptotes, toward the centre of the section, straight lines containing a rectangle equal to the rectangle
contained by the straight lines cut off by the straight line touching at the vertex of the section on the axis."
The vertex `V` of the axis is a point of the section whose tangent is perpendicular to `OV`. -/
def c12 : Prop :=
  ∀ O u v : Pt, Frame u v → ∀ P Γ Δ V Γ' Δ' : Pt,
    Touches (hyp O u v) (hypIn O u v) P Γ → (∃ c : ℝ, Γ = O + c • u) → (∃ d : ℝ, Δ = O + d • v) →
    (∃ s : ℝ, Δ = P + s • (Γ - P)) →
    Touches (hyp O u v) (hypIn O u v) V Γ' → inner ℝ (Γ' - V) (V - O) = 0 →
    (∃ c : ℝ, Γ' = O + c • u) → (∃ d : ℝ, Δ' = O + d • v) → (∃ s : ℝ, Δ' = V + s • (Γ' - V)) →
    dist O Γ * dist O Δ = dist O Γ' * dist O Δ'

private lemma c12_aux {O u v : Pt} (hF : Frame u v) {P Γ Δ : Pt} (hT : Touches (hyp O u v) (hypIn O u v) P Γ)
    (hΓ : ∃ c : ℝ, Γ = O + c • u) (hΔ : ∃ d : ℝ, Δ = O + d • v) (hl : ∃ s : ℝ, Δ = P + s • (Γ - P)) :
    dist O Γ * dist O Δ = 4 * (‖u‖ * ‖v‖) := by
  obtain ⟨p1, p2, hp0, hp, hP'⟩ := hT.1
  obtain ⟨h1, h2⟩ := hyp_asym hF (kd_hyp hF) hP' hp hT hΓ hΔ hl
  have hp2 : 0 < p2 := by by_contra h; rw [not_lt] at h; nlinarith
  rw [h1, h2, dist_O, dist_O, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  linear_combination (4 * ‖u‖ * ‖v‖) * hp

theorem c12_true : c12 := by
  rintro O u v hF P Γ Δ V Γ' Δ' hT hΓ hΔ hl hT' - hΓ' hΔ' hl'
  rw [c12_aux hF hT hΓ hΔ hl, c12_aux hF hT' hΓ' hΔ' hl']

/-- apollonius-conics-books-i-iv-iii-44 (Conics III.44): "If two straight lines touching a hyperbola or the
opposite sections meet the asymptotes, the straight lines drawn to the points of meeting will be parallel to the
straight line joining the points of contact." (The lines joining, crosswise, the meeting of each tangent with one
asymptote to the meeting of the other tangent with the other asymptote.) -/
def c13 : Prop :=
  ∀ O u v : Pt, Frame u v → ∀ K Kin : Set Pt,
    (K = hyp O u v ∧ Kin = hypIn O u v ∨ K = opp O u v ∧ Kin = oppIn O u v) →
    ∀ P Q Γ₁ Δ₁ Γ₂ Δ₂ : Pt, P ≠ Q →
    Touches K Kin P Γ₁ → (∃ c : ℝ, Γ₁ = O + c • u) → (∃ d : ℝ, Δ₁ = O + d • v) →
    (∃ s : ℝ, Δ₁ = P + s • (Γ₁ - P)) →
    Touches K Kin Q Γ₂ → (∃ c : ℝ, Γ₂ = O + c • u) → (∃ d : ℝ, Δ₂ = O + d • v) →
    (∃ s : ℝ, Δ₂ = Q + s • (Γ₂ - Q)) →
    (∃ k : ℝ, Δ₂ - Γ₁ = k • (Q - P)) ∧ (∃ k : ℝ, Δ₁ - Γ₂ = k • (Q - P))

private lemma c13_par {O u v P Q : Pt} (hF : Frame u v) {p1 p2 q1 q2 : ℝ} (hP' : P = O + p1 • u + p2 • v)
    (hQ' : Q = O + q1 • u + q2 • v) (hp : p1 * p2 = 1) (hq : q1 * q2 = 1) (hPQ : P ≠ Q) :
    ∃ k : ℝ, O + (2 * q2) • v - (O + (2 * p1) • u) = k • (Q - P) := by
  have hpq : q1 - p1 ≠ 0 := by
    intro h
    have h1 : q1 = p1 := by linarith
    have hp1 : p1 ≠ 0 := by rintro rfl; simp at hp
    have h2 : q2 = p2 := by
      have : p1 * (q2 - p2) = 0 := by linear_combination hq - hp - q2 * h1
      linarith [(mul_eq_zero.mp this).resolve_left hp1]
    exact hPQ (by rw [hP', hQ', h1, h2])
  refine ⟨-2 * p1 / (q1 - p1), ?_⟩
  have k1 : -2 * p1 / (q1 - p1) * (q1 - p1) = -2 * p1 := div_mul_cancel₀ _ hpq
  have k2 : -2 * p1 / (q1 - p1) * (q2 - p2) = 2 * q2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hpq]; linear_combination 2 * hp - 2 * hq
  calc O + (2 * q2) • v - (O + (2 * p1) • u) = (-2 * p1) • u + (2 * q2) • v := by module
    _ = (-2 * p1 / (q1 - p1) * (q1 - p1)) • u + (-2 * p1 / (q1 - p1) * (q2 - p2)) • v := by rw [k1, k2]
    _ = _ := by rw [hP', hQ']; module

theorem c13_true : c13 := by
  rintro O u v hF K Kin hK P Q Γ₁ Δ₁ Γ₂ Δ₂ hPQ hT1 hc1 hd1 hl1 hT2 hc2 hd2 hl2
  have hk : KD O u v kH K Kin := by
    rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [kd_hyp hF, kd_opp hF]
  obtain ⟨p1, p2, qp, hP'⟩ := hk.2.1 _ hT1.1
  obtain ⟨q1, q2, qq, hQ'⟩ := hk.2.1 _ hT2.1
  simp only [Ha.Q, kH] at qp qq
  have hp : p1 * p2 = 1 := by linear_combination qp
  have hq : q1 * q2 = 1 := by linear_combination qq
  obtain ⟨e1, e2⟩ := hyp_asym hF hk hP' hp hT1 hc1 hd1 hl1
  obtain ⟨f1, f2⟩ := hyp_asym hF hk hQ' hq hT2 hc2 hd2 hl2
  refine ⟨?_, ?_⟩
  · rw [e1, f2]; exact c13_par hF hP' hQ' hp hq hPQ
  · obtain ⟨k, hk⟩ := c13_par hF hQ' hP' hq hp hPQ.symm
    exact ⟨-k, by rw [f1, e2, hk]; module⟩

/-! ### Central sections in conjugate-diameter coordinates -/

namespace Ha

/-- Coordinates `O + l g + m h` with `l² + ε m² = 1` on the section, `A = O + g`, ordinates `e = c h`, tangents
`l γ₁ + ε m γ₂ = 1`, and a point of the section off the diameter. -/
def Std (K Kin : Set Pt) (O A e g h : Pt) (c ε : ℝ) : Prop :=
  Frame g h ∧ (ε = 1 ∨ ε = -1) ∧ A = O + g ∧ e = c • h ∧ c ≠ 0 ∧
  (∀ X ∈ K, ∃ l m : ℝ, l ^ 2 + ε * m ^ 2 = 1 ∧ X = O + l • g + m • h) ∧
  (∀ X Γ : Pt, Touches K Kin X Γ → ∀ l m γ1 γ2 : ℝ, X = O + l • g + m • h → Γ = O + γ1 • g + γ2 • h →
    l * γ1 + ε * m * γ2 = 1) ∧
  (∃ l m : ℝ, l ^ 2 + ε * m ^ 2 = 1 ∧ m ≠ 0 ∧ O + l • g + m • h ∈ K)

lemma std_ell {K Kin : Set Pt} {O A e : Pt} (hC : IsEll K Kin O) (hA : A ∈ K) (hT : Touches K Kin A (A + e)) :
    ∃ g h : Pt, ∃ c : ℝ, Std K Kin O A e g h c 1 := by
  obtain ⟨u, v, hF, rfl, rfl⟩ := hC
  obtain ⟨a1, a2, ha, hA'⟩ := hA
  obtain ⟨b1, b2, hB'⟩ := fr_span hF O (A + e)
  have tA := (kd_ell hF).2.2.1 _ _ hT a1 a2 b1 b2 hA' hB'
  simp only [Gp, kE] at tA
  have hee : e = (A + e) - A := by abel
  have s1 : b1 - a1 = (a1 * b2 - a2 * b1) * (-a2) := by linear_combination a1 * tA - b1 * ha
  have s2 : b2 - a2 = (a1 * b2 - a2 * b1) * a1 := by linear_combination a2 * tA - b2 * ha
  have he : e = (a1 * b2 - a2 * b1) • ((-a2) • u + a1 • v) := by
    rw [hee, hB', hA']
    calc O + b1 • u + b2 • v - (O + a1 • u + a2 • v) = (b1 - a1) • u + (b2 - a2) • v := by module
      _ = _ := by rw [s1, s2]; module
  refine ⟨a1 • u + a2 • v, (-a2) • u + a1 • v, a1 * b2 - a2 * b1, ?_, Or.inl rfl, by rw [hA', add_assoc], he,
    ?_, ?_, ?_, ?_⟩
  · rw [Frame, LinearIndependent.pair_iff]; intro s t hst
    have := (LinearIndependent.pair_iff.mp hF) (s * a1 - t * a2) (s * a2 + t * a1) (by rw [← hst]; module)
    exact ⟨by linear_combination a1 * this.1 + a2 * this.2 - s * ha,
      by linear_combination -a2 * this.1 + a1 * this.2 - t * ha⟩
  · intro hc; apply hT.2.1; rw [he, hc, zero_smul, add_zero]
  · rintro X ⟨x, y, hxy, rfl⟩
    refine ⟨a1 * x + a2 * y, -a2 * x + a1 * y, by linear_combination (x ^ 2 + y ^ 2) * ha + hxy, ?_⟩
    have e1 : (a1 * x + a2 * y) * a1 + (-a2 * x + a1 * y) * (-a2) = x := by linear_combination x * ha
    have e2 : (a1 * x + a2 * y) * a2 + (-a2 * x + a1 * y) * a1 = y := by linear_combination y * ha
    calc O + x • u + y • v = O + ((a1 * x + a2 * y) * a1 + (-a2 * x + a1 * y) * (-a2)) • u +
          ((a1 * x + a2 * y) * a2 + (-a2 * x + a1 * y) * a1) • v := by rw [e1, e2]
      _ = _ := by module
  · intro X Γ hX l m γ1 γ2 hXe hΓe
    have hX' : X = O + (l * a1 - m * a2) • u + (l * a2 + m * a1) • v := by rw [hXe]; module
    have hΓ' : Γ = O + (γ1 * a1 - γ2 * a2) • u + (γ1 * a2 + γ2 * a1) • v := by rw [hΓe]; module
    have tX := (kd_ell hF).2.2.1 _ _ hX _ _ _ _ hX' hΓ'
    simp only [Gp, kE] at tX
    linear_combination tX - (l * γ1 + m * γ2) * ha
  · exact ⟨0, 1, by norm_num, one_ne_zero, ⟨-a2, a1, by linear_combination ha, by module⟩⟩

lemma std_H {K Kin : Set Pt} {O u v A e : Pt} (hk : KD O u v kH K Kin) (hA : A ∈ K)
    (hT : Touches K Kin A (A + e))
    (hwit : ∀ p q : ℝ, A = O + p • u + q • v → O + (2 * p) • u + (q / 2) • v ∈ K) :
    ∃ g h : Pt, ∃ c : ℝ, Std K Kin O A e g h c (-1) := by
  obtain ⟨hF, hmem, htan, -⟩ := hk
  obtain ⟨p, q, hpq, hA'⟩ := hmem _ hA
  simp only [Q, kH] at hpq
  have hpq' : p * q = 1 := by linear_combination hpq
  obtain ⟨b1, b2, hB'⟩ := fr_span hF O (A + e)
  have tA := htan _ _ hT p q b1 b2 hA' hB'
  simp only [Gp, kH] at tA
  have hp : p ≠ 0 := by rintro rfl; simp at hpq'
  have hq : q ≠ 0 := by rintro rfl; simp at hpq'
  have hee : e = (A + e) - A := by abel
  have s1 : b1 - p = (b1 * q - 1) * p := by linear_combination -b1 * hpq'
  have s2 : b2 - q = (b1 * q - 1) * (-q) := by linear_combination 2 * q * tA - b2 * hpq'
  have he : e = (b1 * q - 1) • (p • u + (-q) • v) := by
    rw [hee, hB', hA']
    calc O + b1 • u + b2 • v - (O + p • u + q • v) = (b1 - p) • u + (b2 - q) • v := by module
      _ = _ := by rw [s1, s2]; module
  refine ⟨p • u + q • v, p • u + (-q) • v, b1 * q - 1, ?_, Or.inr rfl, by rw [hA', add_assoc], he,
    ?_, ?_, ?_, ?_⟩
  · rw [Frame, LinearIndependent.pair_iff]; intro s t hst
    have := (LinearIndependent.pair_iff.mp hF) ((s + t) * p) ((s - t) * q) (by rw [← hst]; module)
    have h1 := (mul_eq_zero.mp this.1).resolve_right hp
    have h2 := (mul_eq_zero.mp this.2).resolve_right hq
    exact ⟨by linarith, by linarith⟩
  · intro hc; apply hT.2.1; rw [he, hc, zero_smul, add_zero]
  · intro X hX
    obtain ⟨x, y, hxy, rfl⟩ := hmem _ hX
    simp only [Q, kH] at hxy
    refine ⟨(x * q + y * p) / 2, (x * q - y * p) / 2, by linear_combination x * y * hpq' + hxy, ?_⟩
    have e1 : (x * q + y * p) / 2 * p + (x * q - y * p) / 2 * p = x := by linear_combination x * hpq'
    have e2 : (x * q + y * p) / 2 * q + (x * q - y * p) / 2 * (-q) = y := by linear_combination y * hpq'
    calc O + x • u + y • v = O + ((x * q + y * p) / 2 * p + (x * q - y * p) / 2 * p) • u +
          ((x * q + y * p) / 2 * q + (x * q - y * p) / 2 * (-q)) • v := by rw [e1, e2]
      _ = _ := by module
  · intro X Γ hX l m γ1 γ2 hXe hΓe
    have hX' : X = O + ((l + m) * p) • u + ((l - m) * q) • v := by rw [hXe]; module
    have hΓ' : Γ = O + ((γ1 + γ2) * p) • u + ((γ1 - γ2) * q) • v := by rw [hΓe]; module
    have tX := htan _ _ hX _ _ _ _ hX' hΓ'
    simp only [Gp, kH] at tX
    linear_combination tX - (l * γ1 - m * γ2) * hpq'
  · refine ⟨5 / 4, 3 / 4, by norm_num, by norm_num, ?_⟩
    have := hwit p q hA'
    convert this using 1; module

lemma std_hypopp {K Kin : Set Pt} {O A e : Pt} (hC : IsHyp K Kin O ∨ IsOpp K Kin O) (hA : A ∈ K)
    (hT : Touches K Kin A (A + e)) : ∃ g h : Pt, ∃ c : ℝ, Std K Kin O A e g h c (-1) := by
  rcases hC with ⟨u, v, hF, rfl, rfl⟩ | ⟨u, v, hF, rfl, rfl⟩
  · refine std_H (kd_hyp hF) hA hT (fun p q hpq => ?_)
    obtain ⟨p0, q0, hp0, h0, hA0⟩ := hA
    obtain ⟨rfl, rfl⟩ := fr_eq hF (hA0.symm.trans hpq)
    exact ⟨2 * p0, q0 / 2, by linarith, by linear_combination h0, rfl⟩
  · refine std_H (kd_opp hF) hA hT (fun p q hpq => ?_)
    obtain ⟨p0, q0, h0, hA0⟩ := hA
    obtain ⟨rfl, rfl⟩ := fr_eq hF (hA0.symm.trans hpq)
    exact ⟨2 * p0, q0 / 2, by linear_combination h0, rfl⟩

lemma std_cen {K Kin : Set Pt} {O A e : Pt} (hC : Cen K Kin O) (hA : A ∈ K) (hT : Touches K Kin A (A + e)) :
    ∃ g h : Pt, ∃ c ε : ℝ, Std K Kin O A e g h c ε := by
  rcases hC with hE | hH | hO
  · obtain ⟨g, h, c, hs⟩ := std_ell hE hA hT; exact ⟨g, h, c, 1, hs⟩
  · obtain ⟨g, h, c, hs⟩ := std_hypopp (Or.inl hH) hA hT; exact ⟨g, h, c, -1, hs⟩
  · obtain ⟨g, h, c, hs⟩ := std_hypopp (Or.inr hO) hA hT; exact ⟨g, h, c, -1, hs⟩

lemma mid_other {A B g : Pt} (h : A = midpoint ℝ A B + g) : B = midpoint ℝ A B + (-1 : ℝ) • g := by
  have hg : g = A - midpoint ℝ A B := eq_sub_of_add_eq' h.symm
  rw [hg, midpoint_eq_smul_add, invOf_eq_inv]; module

lemma fr_g {g h : Pt} (hF : Frame g h) : g ≠ 0 := by
  intro h0
  have := (LinearIndependent.pair_iff.mp hF) 1 0 (by rw [h0]; simp)
  norm_num at this

lemma fr_h {g h : Pt} (hF : Frame g h) : h ≠ 0 := by
  intro h0
  have := (LinearIndependent.pair_iff.mp hF) 0 1 (by rw [h0]; simp)
  norm_num at this

lemma fig_std {K Kin : Set Pt} {O A B e g h : Pt} {c ε ℓ : ℝ} (hS : Std K Kin O A e g h c ε)
    (hB : B = O + (-1 : ℝ) • g) (hFig : Fig K A B e ℓ) : ℓ * ‖g‖ = 2 * ‖h‖ ^ 2 := by
  obtain ⟨hF, hε, hA, he, hc, -, -, l0, m0, hl0, hm0, hX0⟩ := hS
  have hgp : 0 < ‖g‖ := norm_pos_iff.mpr (fr_g hF)
  have key := hFig.2 _ hX0 (O + l0 • g) ((1 - l0) / 2) (m0 / c)
    (by rw [hA, hB]; module) (by rw [he, smul_smul, div_mul_cancel₀ _ hc])
  have d1 : dist (O + l0 • g + m0 • h) (O + l0 • g) = |m0| * ‖h‖ := by
    rw [dist_eq_norm, show O + l0 • g + m0 • h - (O + l0 • g) = m0 • h by abel, norm_smul, Real.norm_eq_abs]
  have d2 : dist A B = 2 * ‖g‖ := by
    rw [dist_eq_norm, hA, hB, show O + g - (O + (-1 : ℝ) • g) = (2 : ℝ) • g by module, norm_smul,
      Real.norm_eq_abs, abs_two]
  have d3 : dist A (O + l0 • g) = |1 - l0| * ‖g‖ := by
    rw [dist_eq_norm, hA, show O + g - (O + l0 • g) = (1 - l0) • g by module, norm_smul, Real.norm_eq_abs]
  have d4 : dist (O + l0 • g) B = |l0 + 1| * ‖g‖ := by
    rw [dist_eq_norm, hB, show O + l0 • g - (O + (-1 : ℝ) • g) = (l0 + 1) • g by module, norm_smul,
      Real.norm_eq_abs]
  rw [d1, d2, d3, d4] at key
  have hab : |1 - l0| * |l0 + 1| = m0 ^ 2 := by
    rw [← abs_mul, show (1 - l0) * (l0 + 1) = ε * m0 ^ 2 by linear_combination -hl0]
    rcases hε with rfl | rfl
    · rw [one_mul, abs_of_nonneg (sq_nonneg _)]
    · rw [neg_one_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have k2 : m0 ^ 2 * ‖h‖ ^ 2 = m0 ^ 2 * (ℓ * ‖g‖ / 2) := by
    have : (|m0| * ‖h‖) ^ 2 = m0 ^ 2 * ‖h‖ ^ 2 := by rw [mul_pow, sq_abs]
    rw [← this, key, show |1 - l0| * ‖g‖ * (|l0 + 1| * ‖g‖) = (|1 - l0| * |l0 + 1|) * ‖g‖ ^ 2 by ring, hab,
      div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  have := mul_left_cancel₀ (pow_ne_zero 2 hm0) k2
  linarith

/-- The tangent at `X` meeting the ordinate-wise lines at the ends of the diameter. -/
lemma tan_pair {K Kin : Set Pt} {O A e g h X Γ Δ : Pt} {c ε s s' r : ℝ} (hS : Std K Kin O A e g h c ε)
    (hX : Touches K Kin X Γ) (hs : Γ = A + s • e) (hs' : Δ = O + (-1 : ℝ) • g + s' • e)
    (hr : Δ = X + r • (Γ - X)) :
    ∃ l m : ℝ, X = O + l • g + m • h ∧ l ^ 2 + ε * m ^ 2 = 1 ∧ m ≠ 0 ∧
      Γ = O + (1 : ℝ) • g + (s * c) • h ∧ Δ = O + (-1 : ℝ) • g + (s' * c) • h ∧
      l + ε * m * (s * c) = 1 ∧ -l + ε * m * (s' * c) = 1 ∧ (s * c) * (s' * c) = ε := by
  obtain ⟨hF, hε, hA, he, hc, hmem, htan, -⟩ := hS
  obtain ⟨l, m, hlm, hXe⟩ := hmem _ hX.1
  have hΓe : Γ = O + (1 : ℝ) • g + (s * c) • h := by rw [hs, hA, he]; module
  have hΔe : Δ = O + (-1 : ℝ) • g + (s' * c) • h := by rw [hs', he]; module
  have t1 := htan _ _ hX l m 1 (s * c) hXe hΓe
  have hΔ2 : Δ = O + (l + r * (1 - l)) • g + (m + r * (s * c - m)) • h := by rw [hr, hXe, hΓe]; module
  obtain ⟨q1, q2⟩ := fr_eq hF (hΔ2.symm.trans hΔe)
  have t2 : -l + ε * m * (s' * c) = 1 := by
    linear_combination hlm + r * t1 - r * hlm - l * q1 - ε * m * q2
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hm : m ≠ 0 := by rintro rfl; linarith
  refine ⟨l, m, hXe, hlm, hm, hΓe, hΔe, by linear_combination t1, t2, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hm)
  linear_combination -(m ^ 2 * ((s * c) * (s' * c))) * hε2 + (ε * m * (s' * c)) * t1 + (1 - l) * t2 - hlm

lemma ip {g h : Pt} (hgh : inner ℝ g h = 0) (a1 a2 b1 b2 : ℝ) :
    inner ℝ (a1 • g + a2 • h) (b1 • g + b2 • h) = a1 * b1 * ‖g‖ ^ 2 + a2 * b2 * ‖h‖ ^ 2 := by
  have hhg : inner ℝ h g = 0 := by rw [real_inner_comm]; exact hgh
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hgh, hhg]
  ring

lemma nsq {g h : Pt} (hgh : inner ℝ g h = 0) (a1 a2 : ℝ) :
    ‖a1 • g + a2 • h‖ ^ 2 = a1 ^ 2 * ‖g‖ ^ 2 + a2 ^ 2 * ‖h‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ip hgh]; ring

lemma right_angle {X Y Z : Pt} (h : inner ℝ (X - Y) (Z - Y) = 0) : ∠ X Y Z = π / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simpa [vsub_eq_sub] using h

lemma foc_base {K Kin : Set Pt} {A B e F F' : Pt} {ℓ t : ℝ} (hk : Defic K Kin A B t ∨ Exc K Kin A B t)
    (hAx : Axis K Kin A B e) (hFig : Fig K A B e ℓ) (hAp : Appl A B ℓ t F F') :
    ∃ g h : Pt, ∃ c ε φ : ℝ, Std K Kin (midpoint ℝ A B) A e g h c ε ∧ inner ℝ g h = 0 ∧
      B = midpoint ℝ A B + (-1 : ℝ) • g ∧ F = midpoint ℝ A B + φ • g ∧ F' = midpoint ℝ A B + (-φ) • g ∧
      φ ^ 2 * ‖g‖ ^ 2 = ‖g‖ ^ 2 - ε * ‖h‖ ^ 2 ∧ ℓ * ‖g‖ = 2 * ‖h‖ ^ 2 ∧
      ((ε = 1 ∧ 0 < t ∧ t < 1) ∨ (ε = -1 ∧ (t < 0 ∨ 1 < t))) := by
  obtain ⟨hA, hT, hperp⟩ := hAx
  obtain ⟨g, h, c, ε, hS, hεt⟩ : ∃ g h : Pt, ∃ c ε : ℝ, Std K Kin (midpoint ℝ A B) A e g h c ε ∧
      ((ε = 1 ∧ 0 < t ∧ t < 1) ∨ (ε = -1 ∧ (t < 0 ∨ 1 < t))) := by
    rcases hk with ⟨hE, ht⟩ | ⟨hH, ht⟩
    · obtain ⟨g, h, c, hS⟩ := std_ell hE hA hT; exact ⟨g, h, c, 1, hS, Or.inl ⟨rfl, ht⟩⟩
    · obtain ⟨g, h, c, hS⟩ := std_hypopp hH hA hT; exact ⟨g, h, c, -1, hS, Or.inr ⟨rfl, ht⟩⟩
  have hB := mid_other hS.2.2.1
  have hℓ := fig_std hS hB hFig
  have hS' := hS
  obtain ⟨hF, hε, hAg, he, hc, -⟩ := hS
  obtain ⟨hF1, hF2, hd⟩ := hAp
  set O := midpoint ℝ A B with hO
  have hgh : inner ℝ g h = 0 := by
    have hBA : B - A = (-2 : ℝ) • g := by rw [hB, hAg]; module
    rw [he, hBA, real_inner_smul_left, real_inner_smul_right] at hperp
    have : inner ℝ h g = 0 := by
      rcases mul_eq_zero.mp hperp with h1 | h1
      · exact absurd h1 hc
      · linarith
    rw [real_inner_comm]; exact this
  have hFe : F = O + (1 - 2 * t) • g := by rw [hF1, hB, hAg]; module
  have hF'e : F' = O + (-(1 - 2 * t)) • g := by rw [hF2, hB, hAg]; module
  have d1 : dist A F = |2 * t| * ‖g‖ := by
    rw [dist_eq_norm, hFe, hAg, show O + g - (O + (1 - 2 * t) • g) = (2 * t) • g by module, norm_smul,
      Real.norm_eq_abs]
  have d2 : dist F B = |2 - 2 * t| * ‖g‖ := by
    rw [dist_eq_norm, hFe, hB, show O + (1 - 2 * t) • g - (O + (-1 : ℝ) • g) = (2 - 2 * t) • g by module,
      norm_smul, Real.norm_eq_abs]
  have d3 : dist A B = 2 * ‖g‖ := by
    rw [dist_eq_norm, hAg, hB, show O + g - (O + (-1 : ℝ) • g) = (2 : ℝ) • g by module, norm_smul,
      Real.norm_eq_abs, abs_two]
  rw [d1, d2, d3] at hd
  have hH : ‖h‖ ^ 2 = |2 * t * (2 - 2 * t)| * ‖g‖ ^ 2 := by
    rw [abs_mul]; linear_combination -hd - (1 / 2) * hℓ
  have hεabs : ε * |2 * t * (2 - 2 * t)| = 2 * t * (2 - 2 * t) := by
    rcases hεt with ⟨rfl, h0, h1⟩ | ⟨rfl, h0 | h0⟩
    · rw [abs_of_pos (by nlinarith), one_mul]
    · rw [abs_of_neg (by nlinarith), neg_one_mul, neg_neg]
    · rw [abs_of_neg (by nlinarith), neg_one_mul, neg_neg]
  refine ⟨g, h, c, ε, 1 - 2 * t, hS', hgh, hB, hFe, hF'e, ?_, hℓ, hεt⟩
  rw [hH]; linear_combination ‖g‖ ^ 2 * hεabs

lemma norm_of_sq {v : Pt} {r : ℝ} (hr : 0 ≤ r) (h : ‖v‖ ^ 2 = r ^ 2) : ‖v‖ = r :=
  (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).mp h

lemma focdist {g h : Pt} (hgh : inner ℝ g h = 0) {l m φ ε : ℝ}
    (hφ : φ ^ 2 * ‖g‖ ^ 2 = ‖g‖ ^ 2 - ε * ‖h‖ ^ 2) (hlm : l ^ 2 + ε * m ^ 2 = 1) (hε2 : ε ^ 2 = 1) :
    ‖(l - φ) • g + m • h‖ = |l * φ - 1| * ‖g‖ := by
  apply norm_of_sq (by positivity)
  rw [nsq hgh, mul_pow, sq_abs]
  linear_combination (1 - l ^ 2) * hφ + ‖h‖ ^ 2 * ε * hlm - ‖h‖ ^ 2 * m ^ 2 * hε2

/-! ### Adapted frame at the meeting point of two tangents -/

lemma tan_only {O u v : Pt} {k : Cf} {K Kin : Set Pt} (hk : KD O u v k K Kin) {A Δ Y : Pt}
    (hT : Touches K Kin A Δ) (hY : Y ∈ K) {s : ℝ} (hs : Y = A + s • (Δ - A)) : s = 0 := by
  by_contra hs0
  obtain ⟨a1, a2, qa, hA'⟩ := hk.2.1 _ hT.1
  obtain ⟨d1, d2, hΔ'⟩ := fr_span hk.1 O Δ
  have tA := hk.2.2.1 _ _ hT _ _ _ _ hA' hΔ'
  obtain ⟨y1, y2, qy, hY'⟩ := hk.2.1 _ hY
  have e : Y = O + (a1 + s * (d1 - a1)) • u + (a2 + s * (d2 - a2)) • v := by rw [hs, hA', hΔ']; module
  obtain ⟨rfl, rfl⟩ := fr_eq hk.1 (hY'.symm.trans e)
  have hq : s ^ 2 * qd k (d1 - a1) (d2 - a2) = 0 := by
    simp only [Q, Gp, qd] at qa qy tA ⊢; linear_combination qy - (1 - 2 * s) * qa - 2 * s * tA
  have hqd : qd k (d1 - a1) (d2 - a2) = 0 := (mul_eq_zero.mp hq).resolve_left (pow_ne_zero 2 hs0)
  obtain ⟨h1, h2⟩ := hk.2.2.2 a1 a2 (d1 - a1) (d2 - a2) hqd
    (by simp [show a1 + (d1 - a1) = d1 by ring, show a2 + (d2 - a2) = d2 by ring, tA, qa]) qa
  apply hT.2.1; rw [hA', hΔ', show d1 = a1 by linarith, show d2 = a2 by linarith]

lemma adapt {O u v : Pt} {k : Cf} {K Kin : Set Pt} (hk : KD O u v k K Kin) {A Γ Δ : Pt}
    (hA : Touches K Kin A Δ) (hΓ : Touches K Kin Γ Δ) (hAΓ : A ≠ Γ) :
    Frame (A - Δ) (Γ - Δ) ∧ ∃ mm nn : ℝ, mm ≠ 0 ∧
      ∀ X ∈ K, ∀ x y : ℝ, X = Δ + x • (A - Δ) + y • (Γ - Δ) → mm * (x + y - 1) ^ 2 + nn * (x * y) = 0 := by
  obtain ⟨a1, a2, qa, hA'⟩ := hk.2.1 _ hA.1
  obtain ⟨g1, g2, qg, hΓ'⟩ := hk.2.1 _ hΓ.1
  obtain ⟨d1, d2, hΔ'⟩ := fr_span hk.1 O Δ
  have tA := hk.2.2.1 _ _ hA _ _ _ _ hA' hΔ'
  have tG := hk.2.2.1 _ _ hΓ _ _ _ _ hΓ' hΔ'
  refine ⟨?_, Q k d1 d2, 2 * (k.a * (a1 - d1) * (g1 - d1) + k.b * ((a1 - d1) * (g2 - d2) +
    (a2 - d2) * (g1 - d1)) / 2 + k.c * (a2 - d2) * (g2 - d2)) - 2 * Q k d1 d2, ?_, ?_⟩
  · rw [Frame, LinearIndependent.pair_iff]; intro s t hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, smul_eq_zero] at hst
      rcases hst with h | h
      · exact ⟨h, rfl⟩
      · exact absurd (sub_eq_zero.mp h) hA.2.1
    · exfalso
      have h2 : Γ - Δ = (-(s / t)) • (A - Δ) := by
        calc Γ - Δ = t⁻¹ • (t • (Γ - Δ)) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = t⁻¹ • (-(s • (A - Δ))) := by
            rw [show t • (Γ - Δ) = -(s • (A - Δ)) from eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hst)]
          _ = (-(s / t)) • (A - Δ) := by rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
      have hΓl : Γ = A + (1 + s / t) • (Δ - A) := by
        calc Γ = Δ + (Γ - Δ) := by abel
          _ = _ := by rw [h2]; module
      have := tan_only hk hA hΓ.1 hΓl
      apply hAΓ; rw [hΓl, this, zero_smul, add_zero]
  · intro hm
    have hqd : qd k (d1 - a1) (d2 - a2) = 0 := by
      simp only [Q, Gp, qd] at qa tA hm ⊢; linear_combination hm + qa - 2 * tA
    obtain ⟨h1, h2⟩ := hk.2.2.2 a1 a2 (d1 - a1) (d2 - a2) hqd
      (by simp [show a1 + (d1 - a1) = d1 by ring, show a2 + (d2 - a2) = d2 by ring, tA, qa]) qa
    apply hA.2.1; rw [hA', hΔ', show d1 = a1 by linarith, show d2 = a2 by linarith]
  · intro X hX x y hXe
    obtain ⟨x1, y1, qx, hX'⟩ := hk.2.1 _ hX
    have e : X = O + (d1 + x * (a1 - d1) + y * (g1 - d1)) • u + (d2 + x * (a2 - d2) + y * (g2 - d2)) • v := by
      rw [hXe, hA', hΓ', hΔ']; module
    obtain ⟨rfl, rfl⟩ := fr_eq hk.1 (hX'.symm.trans e)
    simp only [Q, Gp] at qx qa qg tA tG ⊢
    linear_combination qx - (2 * x - 2 * x ^ 2) * tA - (2 * y - 2 * y ^ 2) * tG - x ^ 2 * qa - y ^ 2 * qg

lemma dsm {X Y d : Pt} {r : ℝ} (h : X - Y = r • d) : dist X Y = |r| * ‖d‖ := by
  rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs]

lemma c54_core {O u v : Pt} {k : Cf} {K Kin : Set Pt} (hk : KD O u v k K Kin) {A Γ Δ Bp Θ Z H : Pt}
    (hA : Touches K Kin A Δ) (hΓ : Touches K Kin Γ Δ) (hAΓ : A ≠ Γ) (hB : Bp ∈ K)
    (hBl : ∃ β : ℝ, Bp = Δ + β • (midpoint ℝ A Γ - Δ)) (hΘ : Θ ∈ K)
    (hZ1 : ∃ z : ℝ, Z = A + z • (Δ - Γ)) (hZ2 : ∃ z : ℝ, Z = Γ + z • (Θ - Γ))
    (hH1 : ∃ w : ℝ, H = Γ + w • (Δ - A)) (hH2 : ∃ w : ℝ, H = A + w • (Θ - A)) :
    dist A Z * dist Γ H / dist A Γ ^ 2 =
      (dist (midpoint ℝ A Γ) Bp ^ 2 / dist Bp Δ ^ 2) * (dist A Δ * dist Δ Γ / (dist A Γ ^ 2 / 4)) := by
  obtain ⟨β, hβ⟩ := hBl
  obtain ⟨z, hz⟩ := hZ1
  obtain ⟨z', hz'⟩ := hZ2
  obtain ⟨w, hw⟩ := hH1
  obtain ⟨w', hw'⟩ := hH2
  obtain ⟨hF2, mm, nn, hm, hcon⟩ := adapt hk hA hΓ hAΓ
  obtain ⟨x, y, hΘe⟩ := fr_span hF2 Δ Θ
  have cΘ := hcon _ hΘ x y hΘe
  have cB := hcon _ hB (β / 2) (β / 2) (by rw [hβ, midpoint_eq_smul_add, invOf_eq_inv]; module)
  have hZa : Z = Δ + (1 : ℝ) • (A - Δ) + (-z) • (Γ - Δ) := by rw [hz]; module
  have hZb : Z = Δ + (z' * x) • (A - Δ) + (1 + z' * (y - 1)) • (Γ - Δ) := by rw [hz', hΘe]; module
  obtain ⟨e1, e2⟩ := fr_eq hF2 (hZa.symm.trans hZb)
  have hHa : H = Δ + (-w) • (A - Δ) + (1 : ℝ) • (Γ - Δ) := by rw [hw]; module
  have hHb : H = Δ + (1 + w' * (x - 1)) • (A - Δ) + (w' * y) • (Γ - Δ) := by rw [hw', hΘe]; module
  obtain ⟨f1, f2⟩ := fr_eq hF2 (hHa.symm.trans hHb)
  have zx : z * x = -(x + y - 1) := by linear_combination -x * e2 + (y - 1) * e1
  have wy : w * y = -(x + y - 1) := by linear_combination -y * f1 + (x - 1) * f2
  have hx : x ≠ 0 := by rintro rfl; simp at e1
  have hy : y ≠ 0 := by rintro rfl; simp at f2
  have hβ0 : β ≠ 0 := by
    rintro rfl; apply hm; linear_combination cB
  have hzw : z * w * β ^ 2 = 4 * (β - 1) ^ 2 := by
    have : mm * (x * y) * (z * w * β ^ 2 - 4 * (β - 1) ^ 2) = 0 := by
      linear_combination mm * β ^ 2 * w * y * zx - mm * β ^ 2 * (x + y - 1) * wy + β ^ 2 * cΘ - 4 * x * y * cB
    rcases mul_eq_zero.mp this with h0 | h0
    · exfalso; rcases mul_eq_zero.mp h0 with h1 | h1
      · exact hm h1
      · exact mul_ne_zero hx hy h1
    · linarith
  have hzw0 : 0 ≤ z * w := by
    have : z * w = 4 * (β - 1) ^ 2 / β ^ 2 := by field_simp; linarith
    rw [this]; positivity
  have habs : |z| * |w| = 4 * (β - 1) ^ 2 / β ^ 2 := by
    rw [← abs_mul, abs_of_nonneg hzw0]; field_simp; linarith
  have dZ : dist A Z = |z| * ‖Δ - Γ‖ := by
    rw [dist_comm]; exact dsm (by rw [hz]; abel)
  have dH : dist Γ H = |w| * ‖Δ - A‖ := by
    rw [dist_comm]; exact dsm (by rw [hw]; abel)
  have dE : dist (midpoint ℝ A Γ) Bp = |1 - β| * ‖midpoint ℝ A Γ - Δ‖ := dsm (by rw [hβ]; module)
  have dB : dist Bp Δ = |β| * ‖midpoint ℝ A Γ - Δ‖ := dsm (by rw [hβ]; module)
  have dAΔ : dist A Δ = ‖Δ - A‖ := by rw [dist_comm, dist_eq_norm]
  have dΔΓ : dist Δ Γ = ‖Δ - Γ‖ := dist_eq_norm _ _
  have hN : ‖midpoint ℝ A Γ - Δ‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; intro h0
    have hmid : midpoint ℝ A Γ - Δ = (1 / 2 : ℝ) • (A - Δ) + (1 / 2 : ℝ) • (Γ - Δ) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [hmid] at h0
    have := (LinearIndependent.pair_iff.mp hF2) _ _ h0
    norm_num at this
  have hAG : dist A Γ ≠ 0 := dist_ne_zero.mpr hAΓ
  rw [dZ, dH, dE, dB, dAΔ, dΔΓ, show |z| * ‖Δ - Γ‖ * (|w| * ‖Δ - A‖) = (|z| * |w|) * (‖Δ - Γ‖ * ‖Δ - A‖) by ring,
    habs, mul_pow, mul_pow, sq_abs, sq_abs]
  field_simp
  ring

lemma ang_eq {x1 y1 x2 y2 : Pt} (h : inner ℝ x1 y1 / (‖x1‖ * ‖y1‖) = inner ℝ x2 y2 / (‖x2‖ * ‖y2‖)) :
    InnerProductGeometry.angle x1 y1 = InnerProductGeometry.angle x2 y2 := by
  unfold InnerProductGeometry.angle; rw [h]

lemma sgn_eq {x y : ℝ} (h : 0 < x * y) : x / |x| = y / |y| := by
  rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at h) with hx | hx
  · have hy : y < 0 := by nlinarith
    rw [abs_of_neg hx, abs_of_neg hy, div_neg_self hx.ne, div_neg_self hy.ne]
  · have hy : 0 < y := by nlinarith
    rw [abs_of_pos hx, abs_of_pos hy, div_self hx.ne', div_self hy.ne']

lemma fr_ne2 {g h : Pt} (hF : Frame g h) {a b : ℝ} (hb : b ≠ 0) : ‖a • g + b • h‖ ≠ 0 := by
  rw [norm_ne_zero_iff]; intro h0
  exact hb ((LinearIndependent.pair_iff.mp hF) _ _ h0).2

lemma fr_ne1 {g h : Pt} (hF : Frame g h) {a b : ℝ} (ha : a ≠ 0) : ‖a • g + b • h‖ ≠ 0 := by
  rw [norm_ne_zero_iff]; intro h0
  exact ha ((LinearIndependent.pair_iff.mp hF) _ _ h0).1

end Ha

/-! ### III.42–56 -/

/-- apollonius-conics-books-i-iv-iii-42 (Conics III.42): "If in a hyperbola or ellipse or circle or the opposite
sections straight lines are drawn from the ends of a diameter parallel to the ordinates, and some other straight
line is drawn touching anyhow, it will cut off from them straight lines containing a rectangle equal to the fourth
part of the figure applied to the same diameter." -/
def c11 : Prop :=
  ∀ (K Kin : Set Pt) (A B e : Pt) (ℓ : ℝ), Cen K Kin (midpoint ℝ A B) → A ∈ K → Touches K Kin A (A + e) →
    Fig K A B e ℓ → ∀ X Γ Δ : Pt, Touches K Kin X Γ → (∃ s : ℝ, Γ = A + s • e) → (∃ s : ℝ, Δ = B + s • e) →
    (∃ s : ℝ, Δ = X + s • (Γ - X)) → dist A Γ * dist B Δ = ℓ * dist A B / 4

theorem c11_true : c11 := by
  intro K Kin A B e ℓ hC hA hT hFig X Γ Δ hX ⟨s, hs⟩ ⟨s', hs'⟩ ⟨r, hr⟩
  obtain ⟨g, h, c, ε, hS⟩ := std_cen hC hA hT
  have hB := mid_other hS.2.2.1
  have hℓ := fig_std hS hB hFig
  obtain ⟨l, m, -, -, -, hΓe, hΔe, -, -, hσ⟩ := tan_pair hS hX hs (hs'.trans (congrArg (· + s' • e) hB)) hr
  have hAg := hS.2.2.1
  set O := midpoint ℝ A B
  have d1 : dist A Γ = |s * c| * ‖h‖ := by rw [dist_comm]; exact dsm (by rw [hΓe, hAg]; module)
  have d2 : dist B Δ = |s' * c| * ‖h‖ := by rw [dist_comm]; exact dsm (by rw [hΔe, hB]; module)
  have d3 : dist A B = 2 * ‖g‖ := by
    rw [dsm (r := 2) (d := g) (by rw [hAg, hB]; module), abs_two]
  have hab : |s * c| * |s' * c| = 1 := by
    rw [← abs_mul, hσ]; rcases hS.2.1 with h1 | h1 <;> rw [h1] <;> norm_num
  rw [d1, d2, d3]
  linear_combination ‖h‖ ^ 2 * hab - (1 / 2) * hℓ

/-- apollonius-conics-books-i-iv-iii-53 (Conics III.53): "If in a hyperbola or ellipse or circle or the opposite
sections straight lines are drawn from the ends of a diameter parallel to the ordinates, and from the same ends
straight lines drawn to the same point of the line cut the parallels, the rectangle contained by the parts cut off
is equal to the figure applied to the same diameter." (`AΓ` the diameter; `ΓB` cuts the parallel at `A` in `Δ`,
`AB` cuts the parallel at `Γ` in `E`; `AΔ · ΓE` equals the figure.) -/
def c22 : Prop :=
  ∀ (K Kin : Set Pt) (A Γ e : Pt) (ℓ : ℝ), Cen K Kin (midpoint ℝ A Γ) → A ∈ K → Touches K Kin A (A + e) →
    Fig K A Γ e ℓ → ∀ Bp Δ E : Pt, Bp ∈ K → Bp ≠ A → Bp ≠ Γ →
    (∃ s : ℝ, Δ = A + s • e) → (∃ s : ℝ, Δ = Γ + s • (Bp - Γ)) →
    (∃ s : ℝ, E = Γ + s • e) → (∃ s : ℝ, E = A + s • (Bp - A)) → dist A Δ * dist Γ E = ℓ * dist A Γ

theorem c22_true : c22 := by
  intro K Kin A Γ e ℓ hC hA hT hFig Bp Δ E hB hBA hBΓ ⟨s, hs⟩ ⟨k, hk⟩ ⟨s', hs'⟩ ⟨k', hk'⟩
  obtain ⟨g, h, c, ε, hS⟩ := std_cen hC hA hT
  have hΓ := mid_other hS.2.2.1
  have hℓ := fig_std hS hΓ hFig
  obtain ⟨hF, hε, hAg, he, hc, hmem, -⟩ := hS
  set O := midpoint ℝ A Γ
  obtain ⟨l, m, hlm, hBe⟩ := hmem _ hB
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hΔ1 : Δ = O + (-1 + k * (l + 1)) • g + (k * m) • h := by rw [hk, hΓ, hBe]; module
  have hΔ2 : Δ = O + (1 : ℝ) • g + (s * c) • h := by rw [hs, hAg, he]; module
  obtain ⟨a1, p1⟩ := fr_eq hF (hΔ1.symm.trans hΔ2)
  have hE1 : E = O + (1 + k' * (l - 1)) • g + (k' * m) • h := by rw [hk', hAg, hBe]; module
  have hE2 : E = O + (-1 : ℝ) • g + (s' * c) • h := by rw [hs', hΓ, he]; module
  obtain ⟨a2, p2⟩ := fr_eq hF (hE1.symm.trans hE2)
  have hprod : (s * c) * (s' * c) = 4 * ε := by
    linear_combination ε * (k' * (1 - l)) * a1 - 2 * ε * a2 + ε * k * k' * hlm - k * k' * m ^ 2 * hε2
      - k' * m * p1 - s * c * p2
  have d1 : dist A Δ = |s * c| * ‖h‖ := by rw [dist_comm]; exact dsm (by rw [hΔ2, hAg]; module)
  have d2 : dist Γ E = |s' * c| * ‖h‖ := by rw [dist_comm]; exact dsm (by rw [hE2, hΓ]; module)
  have d3 : dist A Γ = 2 * ‖g‖ := by
    rw [dsm (r := 2) (d := g) (by rw [hAg, hΓ]; module), abs_two]
  have hab : |s * c| * |s' * c| = 4 := by
    rw [← abs_mul, hprod]; rcases hε with h1 | h1 <;> rw [h1] <;> norm_num
  rw [d1, d2, d3]
  linear_combination ‖h‖ ^ 2 * hab - 2 * hℓ

/-- apollonius-conics-books-i-iv-iii-45 (Conics III.45): "If in a hyperbola or ellipse or circle or the opposite
sections straight lines are drawn from the ends of the axis at right angles, and a space equal to the fourth part
of the figure is applied to the axis on each side, in the hyperbola and the opposites exceeding by a square figure,
in the ellipse falling short, and a straight line is drawn touching the section and meeting the perpendiculars, the
straight lines drawn from the points of meeting to the points arising from the application make right angles at
those points." -/
def c14 : Prop :=
  ∀ (K Kin : Set Pt) (A B e : Pt) (ℓ t : ℝ) (F F' E Γ Δ : Pt),
    (Defic K Kin A B t ∨ Exc K Kin A B t) → Axis K Kin A B e → Fig K A B e ℓ → Appl A B ℓ t F F' →
    Meets K Kin A B e E Γ Δ → ∠ Γ F Δ = π / 2 ∧ ∠ Γ F' Δ = π / 2

theorem c14_true : c14 := by
  intro K Kin A B e ℓ t F F' E Γ Δ hk hAx hFig hAp ⟨hT, ⟨s, hs⟩, ⟨s', hs'⟩, ⟨r, hr⟩⟩
  obtain ⟨g, h, c, ε, φ, hS, hgh, hB, hFe, hF'e, hφ, -, -⟩ := foc_base hk hAx hFig hAp
  obtain ⟨l, m, -, -, -, hΓe, hΔe, -, -, hσ⟩ := tan_pair hS hT hs (hs'.trans (congrArg (· + s' • e) hB)) hr
  constructor
  · apply right_angle
    rw [show Γ - F = (1 - φ) • g + (s * c) • h by rw [hΓe, hFe]; module,
      show Δ - F = (-1 - φ) • g + (s' * c) • h by rw [hΔe, hFe]; module, ip hgh]
    linear_combination hφ + ‖h‖ ^ 2 * hσ
  · apply right_angle
    rw [show Γ - F' = (1 + φ) • g + (s * c) • h by rw [hΓe, hF'e]; module,
      show Δ - F' = (-1 + φ) • g + (s' * c) • h by rw [hΔe, hF'e]; module, ip hgh]
    linear_combination hφ + ‖h‖ ^ 2 * hσ

/-- apollonius-conics-books-i-iv-iii-46 (Conics III.46): "The same being supposed, the straight lines drawn make
equal angles with the tangents" (`∠AΓZ = ∠ΔΓH`, `∠ΓΔZ = ∠BΔH`, `Z`, `H` the points of the application). -/
def c15 : Prop :=
  ∀ (K Kin : Set Pt) (A B e : Pt) (ℓ t : ℝ) (F F' E Γ Δ : Pt),
    (Defic K Kin A B t ∨ Exc K Kin A B t) → Axis K Kin A B e → Fig K A B e ℓ → Appl A B ℓ t F F' →
    Meets K Kin A B e E Γ Δ → ∠ A Γ F = ∠ Δ Γ F' ∧ ∠ Γ Δ F = ∠ B Δ F'

theorem c15_true : c15 := by
  intro K Kin A B e ℓ t F F' E Γ Δ hk hAx hFig hAp ⟨hT, ⟨s, hs⟩, ⟨s', hs'⟩, ⟨r, hr⟩⟩
  obtain ⟨g, h, c, ε, φ, hS, hgh, hB, hFe, hF'e, hφ, -, -⟩ := foc_base hk hAx hFig hAp
  obtain ⟨l, m, -, -, -, hΓe, hΔe, -, -, hσ⟩ :=
    tan_pair hS hT hs (hs'.trans (congrArg (· + s' • e) hB)) hr
  have hF := hS.1
  have hAg := hS.2.2.1
  set O := midpoint ℝ A B
  set σ := s * c
  set σ' := s' * c
  have hε0 : ε ≠ 0 := by rcases hS.2.1 with h1 | h1 <;> rw [h1] <;> norm_num
  have hσ0 : σ ≠ 0 := by intro h0; rw [h0, zero_mul] at hσ; exact hε0 hσ.symm
  have hσ'0 : σ' ≠ 0 := by intro h0; rw [h0, mul_zero] at hσ; exact hε0 hσ.symm
  have hHp : 0 < ‖h‖ := norm_pos_iff.mpr (fr_h hF)
  constructor
  · rw [EuclideanGeometry.angle, EuclideanGeometry.angle]
    simp only [vsub_eq_sub]
    apply ang_eq
    have v1 : A - Γ = (0 : ℝ) • g + (-σ) • h := by rw [hAg, hΓe]; module
    have v2 : F - Γ = (φ - 1) • g + (-σ) • h := by rw [hFe, hΓe]; module
    have v3 : Δ - Γ = (-2 : ℝ) • g + (σ' - σ) • h := by rw [hΔe, hΓe]; module
    have v4 : F' - Γ = (-φ - 1) • g + (-σ) • h := by rw [hF'e, hΓe]; module
    have n1 : ‖A - Γ‖ = |σ| * ‖h‖ := by
      rw [show A - Γ = (-σ) • h by rw [hAg, hΓe]; module, norm_smul, Real.norm_eq_abs, abs_neg]
    have i1 : inner ℝ (A - Γ) (F - Γ) = σ ^ 2 * ‖h‖ ^ 2 := by rw [v1, v2, ip hgh]; ring
    have i2 : inner ℝ (Δ - Γ) (F' - Γ) = ‖F' - Γ‖ ^ 2 := by
      rw [v3, v4, ip hgh, nsq hgh]; linear_combination -hφ - ‖h‖ ^ 2 * hσ
    have p2 : 0 < ‖F - Γ‖ := lt_of_le_of_ne (norm_nonneg _) (by rw [v2]; exact (fr_ne2 hF (neg_ne_zero.mpr hσ0)).symm)
    have p3 : 0 < ‖Δ - Γ‖ := lt_of_le_of_ne (norm_nonneg _) (by rw [v3]; exact (fr_ne1 hF (by norm_num)).symm)
    have p4 : 0 < ‖F' - Γ‖ := lt_of_le_of_ne (norm_nonneg _) (by rw [v4]; exact (fr_ne2 hF (neg_ne_zero.mpr hσ0)).symm)
    have sq : (|σ| * ‖h‖ * ‖Δ - Γ‖) ^ 2 = (‖F - Γ‖ * ‖F' - Γ‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs, v3, v2, v4, nsq hgh, nsq hgh, nsq hgh]
      linear_combination ((‖h‖ ^ 2) ^ 2 * ε - 2 * (‖h‖ ^ 2) ^ 2 * σ ^ 2 + (‖h‖ ^ 2) ^ 2 * σ * σ') * hσ
        + (-‖g‖ ^ 2 * φ ^ 2 + ‖g‖ ^ 2 + ‖h‖ ^ 2 * ε - 2 * ‖h‖ ^ 2 * σ ^ 2) * hφ
    have key := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp sq
    have habs : |σ| ^ 2 = σ ^ 2 := sq_abs σ
    rw [i1, i2, n1, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (|σ| * ‖h‖ * ‖F' - Γ‖) * key - ‖h‖ ^ 2 * ‖Δ - Γ‖ * ‖F' - Γ‖ * habs
  · rw [EuclideanGeometry.angle, EuclideanGeometry.angle]
    simp only [vsub_eq_sub]
    apply ang_eq
    have v1 : Γ - Δ = (2 : ℝ) • g + (σ - σ') • h := by rw [hΓe, hΔe]; module
    have v2 : F - Δ = (φ + 1) • g + (-σ') • h := by rw [hFe, hΔe]; module
    have v3 : B - Δ = (0 : ℝ) • g + (-σ') • h := by rw [hB, hΔe]; module
    have v4 : F' - Δ = (-φ + 1) • g + (-σ') • h := by rw [hF'e, hΔe]; module
    have n3 : ‖B - Δ‖ = |σ'| * ‖h‖ := by
      rw [show B - Δ = (-σ') • h by rw [hB, hΔe]; module, norm_smul, Real.norm_eq_abs, abs_neg]
    have i1 : inner ℝ (Γ - Δ) (F - Δ) = ‖F - Δ‖ ^ 2 := by
      rw [v1, v2, ip hgh, nsq hgh]; linear_combination -hφ - ‖h‖ ^ 2 * hσ
    have i2 : inner ℝ (B - Δ) (F' - Δ) = σ' ^ 2 * ‖h‖ ^ 2 := by rw [v3, v4, ip hgh]; ring
    have p1 : 0 < ‖Γ - Δ‖ := lt_of_le_of_ne (norm_nonneg _) (by rw [v1]; exact (fr_ne1 hF (by norm_num)).symm)
    have p2 : 0 < ‖F - Δ‖ := lt_of_le_of_ne (norm_nonneg _) (by rw [v2]; exact (fr_ne2 hF (neg_ne_zero.mpr hσ'0)).symm)
    have p4 : 0 < ‖F' - Δ‖ := lt_of_le_of_ne (norm_nonneg _) (by rw [v4]; exact (fr_ne2 hF (neg_ne_zero.mpr hσ'0)).symm)
    have sq : (|σ'| * ‖h‖ * ‖Γ - Δ‖) ^ 2 = (‖F - Δ‖ * ‖F' - Δ‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs, v1, v2, v4, nsq hgh, nsq hgh, nsq hgh]
      linear_combination ((‖h‖ ^ 2) ^ 2 * ε + (‖h‖ ^ 2) ^ 2 * σ * σ' - 2 * (‖h‖ ^ 2) ^ 2 * σ' ^ 2) * hσ
        + (-‖g‖ ^ 2 * φ ^ 2 + ‖g‖ ^ 2 + ‖h‖ ^ 2 * ε - 2 * ‖h‖ ^ 2 * σ' ^ 2) * hφ
    have key := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp sq
    have habs : |σ'| ^ 2 = σ' ^ 2 := sq_abs σ'
    rw [i1, i2, n3, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -(|σ'| * ‖h‖ * ‖F - Δ‖) * key + ‖h‖ ^ 2 * ‖Γ - Δ‖ * ‖F - Δ‖ * habs

/-- apollonius-conics-books-i-iv-iii-47 (Conics III.47): "The same being supposed, the straight line drawn from the
meeting point of the drawn lines to the point of contact will be perpendicular to the tangent" (`ΓH`, `ZΔ` meet at
`Θ`; `EΘ` is perpendicular to `ΓΔ`). -/
def c16 : Prop :=
  ∀ (K Kin : Set Pt) (A B e : Pt) (ℓ t : ℝ) (F F' E Γ Δ : Pt),
    (Defic K Kin A B t ∨ Exc K Kin A B t) → Axis K Kin A B e → Fig K A B e ℓ → Appl A B ℓ t F F' →
    Meets K Kin A B e E Γ Δ → ∀ Θ : Pt, (∃ a : ℝ, Θ = Γ + a • (F' - Γ)) → (∃ b : ℝ, Θ = Δ + b • (F - Δ)) →
    inner ℝ (Θ - E) (Δ - Γ) = 0

theorem c16_true : c16 := by
  intro K Kin A B e ℓ t F F' E Γ Δ hk hAx hFig hAp ⟨hT, ⟨s, hs⟩, ⟨s', hs'⟩, ⟨r, hr⟩⟩ Θ ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨g, h, c, ε, φ, hS, hgh, hB, hFe, hF'e, hφ, -, -⟩ := foc_base hk hAx hFig hAp
  obtain ⟨l, m, hEe, hlm, hm, hΓe, hΔe, t1, t2, -⟩ := tan_pair hS hT hs (hs'.trans (congrArg (· + s' • e) hB)) hr
  have hF := hS.1
  have hε2 : ε ^ 2 = 1 := by rcases hS.2.1 with h1 | h1 <;> rw [h1] <;> norm_num
  set O := midpoint ℝ A B
  set σ := s * c
  set σ' := s' * c
  set G := ‖g‖ ^ 2 with hG
  set H := ‖h‖ ^ 2 with hH
  have hΘ1 : Θ = O + (1 + a * (-φ - 1)) • g + (σ - a * σ) • h := by rw [ha, hΓe, hF'e]; module
  have hΘ2 : Θ = O + (-1 + b * (φ + 1)) • g + (σ' - b * σ') • h := by rw [hb, hΔe, hFe]; module
  obtain ⟨q1, q2⟩ := fr_eq hF (hΘ1.symm.trans hΘ2)
  have s1 : (σ + σ') * (1 + a * (-φ - 1)) = φ * (σ' - σ) := by linear_combination (1 + φ) * q2 + σ' * q1
  have u1 : m * (σ + σ') = 2 * ε := by linear_combination ε * t1 + ε * t2 - m * (σ + σ') * hε2
  have u2 : m * (σ' - σ) = 2 * ε * l := by linear_combination ε * t2 - ε * t1 - m * (σ' - σ) * hε2
  have u3 : m * σ = ε * (1 - l) := by linear_combination ε * t1 - m * σ * hε2
  have s2 : 1 + a * (-φ - 1) = φ * l := by
    linear_combination (ε / 2) * m * s1 - (ε / 2) * (1 + a * (-φ - 1)) * u1 + (ε / 2) * φ * u2
      - ((1 + a * (-φ - 1)) - φ * l) * hε2
  have s3 : (1 + φ) * (σ - a * σ) = φ * m := by
    have : m * ((1 + φ) * (σ - a * σ) - φ * m) = 0 := by
      linear_combination φ * (1 + l) * u3 + m * σ * s2 - ε * φ * hlm + φ * m ^ 2 * hε2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hm)
  have hp : 1 + φ ≠ 0 := by
    intro h0
    have hφ1 : φ = -1 := by linarith
    rw [hφ1] at hφ
    have : ε * H = 0 := by linarith
    have hH0 : H = 0 := by rcases hS.2.1 with h1 | h1 <;> rw [h1] at this <;> linarith
    exact fr_h hF (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hH0))
  rw [show Θ - E = ((1 + a * (-φ - 1)) - l) • g + ((σ - a * σ) - m) • h by rw [hΘ1, hEe]; module,
    show Δ - Γ = (-2 : ℝ) • g + (σ' - σ) • h by rw [hΔe, hΓe]; module, ip hgh]
  have : ((1 + φ) * m) * (((1 + a * (-φ - 1)) - l) * (-2) * G + ((σ - a * σ) - m) * (σ' - σ) * H) = 0 := by
    linear_combination -2 * (1 + φ) * m * G * s2 + m * (σ' - σ) * H * s3 - m * H * u2 - 2 * l * m * hφ
  exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hp hm)

/-- apollonius-conics-books-i-iv-iii-48 (Conics III.48): "The same being supposed, it is to be shown that the
straight lines drawn from the point of contact to the points arising from the application make equal angles with
the tangent" (`∠ΓEZ = ∠HEΔ`). -/
def c17 : Prop :=
  ∀ (K Kin : Set Pt) (A B e : Pt) (ℓ t : ℝ) (F F' E Γ Δ : Pt),
    (Defic K Kin A B t ∨ Exc K Kin A B t) → Axis K Kin A B e → Fig K A B e ℓ → Appl A B ℓ t F F' →
    Meets K Kin A B e E Γ Δ → ∠ Γ E F = ∠ Δ E F'

theorem c17_true : c17 := by
  intro K Kin A B e ℓ t F F' E Γ Δ hk hAx hFig hAp ⟨hT, ⟨s, hs⟩, ⟨s', hs'⟩, ⟨r, hr⟩⟩
  obtain ⟨g, h, c, ε, φ, hS, hgh, hB, hFe, hF'e, hφ, -, hεt⟩ := foc_base hk hAx hFig hAp
  obtain ⟨l, m, hEe, hlm, hm, hΓe, hΔe, t1, t2, -⟩ :=
    tan_pair hS hT hs (hs'.trans (congrArg (· + s' • e) hB)) hr
  have hF := hS.1
  have hε2 : ε ^ 2 = 1 := by rcases hS.2.1 with h1 | h1 <;> rw [h1] <;> norm_num
  set O := midpoint ℝ A B
  set σ := s * c
  set σ' := s' * c
  have hGp : 0 < ‖g‖ := norm_pos_iff.mpr (fr_g hF)
  have hHp : 0 < ‖h‖ := norm_pos_iff.mpr (fr_h hF)
  have u3 : m * σ = ε * (1 - l) := by linear_combination ε * t1 - m * σ * hε2
  have u4 : m * σ' = ε * (1 + l) := by linear_combination ε * t2 - m * σ' * hε2
  have hΓE : Γ - E = ((1 - l) / m) • (m • g + (-ε * l) • h) := by
    have e1 : σ - m = (1 - l) / m * (-ε * l) := by
      rw [div_mul_eq_mul_div, eq_div_iff hm]; linear_combination u3 - ε * hlm + m ^ 2 * hε2
    have e0 : (1 - l) / m * m = 1 - l := div_mul_cancel₀ _ hm
    calc Γ - E = (1 - l) • g + (σ - m) • h := by rw [hΓe, hEe]; module
      _ = ((1 - l) / m * m) • g + ((1 - l) / m * (-ε * l)) • h := by rw [e0, e1]
      _ = _ := by module
  have hΔE : Δ - E = (-(1 + l) / m) • (m • g + (-ε * l) • h) := by
    have e1 : σ' - m = -(1 + l) / m * (-ε * l) := by
      rw [div_mul_eq_mul_div, eq_div_iff hm]; linear_combination u4 - ε * hlm + m ^ 2 * hε2
    have e0 : -(1 + l) / m * m = -(1 + l) := div_mul_cancel₀ _ hm
    calc Δ - E = (-(1 + l)) • g + (σ' - m) • h := by rw [hΔe, hEe]; module
      _ = (-(1 + l) / m * m) • g + (-(1 + l) / m * (-ε * l)) • h := by rw [e0, e1]
      _ = _ := by module
  have i1 : inner ℝ (m • g + (-ε * l) • h) (F - E) = m * ‖g‖ ^ 2 * φ * (1 - l * φ) := by
    rw [show F - E = (φ - l) • g + (-m) • h by rw [hFe, hEe]; module, ip hgh]
    linear_combination l * m * hφ
  have i2 : inner ℝ (m • g + (-ε * l) • h) (F' - E) = -(m * ‖g‖ ^ 2 * φ * (1 + l * φ)) := by
    rw [show F' - E = (-φ - l) • g + (-m) • h by rw [hF'e, hEe]; module, ip hgh]
    linear_combination l * m * hφ
  have n1 : ‖F - E‖ = |l * φ - 1| * ‖g‖ := by
    rw [show F - E = -((l - φ) • g + m • h) by rw [hFe, hEe]; module, norm_neg, focdist hgh hφ hlm hε2]
  have n2 : ‖F' - E‖ = |l * φ + 1| * ‖g‖ := by
    rw [show F' - E = -((l - -φ) • g + m • h) by rw [hF'e, hEe]; module, norm_neg,
      focdist hgh (by rw [neg_sq]; exact hφ) hlm hε2, show l * -φ - 1 = -(l * φ + 1) by ring, abs_neg]
  have hl1 : 1 - l ≠ 0 := by
    intro h0; rw [show l = 1 by linarith] at hlm
    have : ε * m ^ 2 = 0 := by linarith
    rcases hS.2.1 with h1 | h1 <;> rw [h1] at this <;>
      exact hm (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
  have hl2 : 1 + l ≠ 0 := by
    intro h0; rw [show l = -1 by linarith] at hlm
    have : ε * m ^ 2 = 0 := by linarith
    rcases hS.2.1 with h1 | h1 <;> rw [h1] at this <;>
      exact hm (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
  have hκ : (1 - l) / m * (-(1 + l) / m) = -ε := by
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hm hm)]; linear_combination hlm
  have hφG : φ ^ 2 * ‖g‖ ^ 2 = ‖g‖ ^ 2 - ε * ‖h‖ ^ 2 := hφ
  have hpos : 0 < (1 - l) / m * (1 - l * φ) * (-(-(1 + l) / m) * (1 + l * φ)) := by
    rw [show (1 - l) / m * (1 - l * φ) * (-(-(1 + l) / m) * (1 + l * φ)) =
      ε * (1 - (l * φ) ^ 2) by linear_combination -(1 - (l * φ) ^ 2) * hκ]
    have hG2 : 0 < ‖g‖ ^ 2 := by positivity
    have hH2 : 0 < ‖h‖ ^ 2 := by positivity
    rcases hεt with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at hlm hφG ⊢
    · have h3 : φ ^ 2 * ‖g‖ ^ 2 < 1 * ‖g‖ ^ 2 := by linarith
      have hφ1 : φ ^ 2 < 1 := lt_of_mul_lt_mul_right h3 hG2.le
      have hl : l ^ 2 ≤ 1 := by linarith [sq_nonneg m]
      have := mul_le_mul_of_nonneg_right hl (sq_nonneg φ)
      rw [mul_pow]; linarith
    · have h3 : 1 * ‖g‖ ^ 2 < φ ^ 2 * ‖g‖ ^ 2 := by linarith
      have hφ1 : 1 < φ ^ 2 := lt_of_mul_lt_mul_right h3 hG2.le
      have hl : 1 ≤ l ^ 2 := by linarith [sq_nonneg m]
      have := mul_le_mul_of_nonneg_right hl (sq_nonneg φ)
      rw [mul_pow]; linarith
  have hd : ‖m • g + (-ε * l) • h‖ ≠ 0 := fr_ne1 hF hm
  have hk1 : |(1 - l) / m| ≠ 0 := abs_ne_zero.mpr (div_ne_zero hl1 hm)
  have hk2 : |-(1 + l) / m| ≠ 0 := abs_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr hl2) hm)
  have ha1 : |l * φ - 1| ≠ 0 := by
    intro h0; rw [abs_eq_zero] at h0
    have h00 : (1 - l) / m * (1 - l * φ) = 0 := by rw [show 1 - l * φ = -(l * φ - 1) by ring, h0]; ring
    rw [h00, zero_mul] at hpos; exact lt_irrefl _ hpos
  have ha2 : |l * φ + 1| ≠ 0 := by
    intro h0; rw [abs_eq_zero] at h0
    have h00 : -(-(1 + l) / m) * (1 + l * φ) = 0 := by rw [show 1 + l * φ = l * φ + 1 by ring, h0]; ring
    rw [h00, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hg0 : ‖g‖ ≠ 0 := hGp.ne'
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle]
  simp only [vsub_eq_sub]
  apply ang_eq
  rw [hΓE, hΔE, real_inner_smul_left, real_inner_smul_left, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, i1, i2, n1, n2]
  have L : (1 - l) / m * (m * ‖g‖ ^ 2 * φ * (1 - l * φ)) /
      (|(1 - l) / m| * ‖m • g + (-ε * l) • h‖ * (|l * φ - 1| * ‖g‖)) =
      (m * ‖g‖ ^ 2 * φ / (‖m • g + (-ε * l) • h‖ * ‖g‖)) *
        ((1 - l) / m * (1 - l * φ) / |(1 - l) / m * (1 - l * φ)|) := by
    rw [abs_mul, abs_sub_comm 1 (l * φ)]; field_simp
  have R : -(1 + l) / m * -(m * ‖g‖ ^ 2 * φ * (1 + l * φ)) /
      (|-(1 + l) / m| * ‖m • g + (-ε * l) • h‖ * (|l * φ + 1| * ‖g‖)) =
      (m * ‖g‖ ^ 2 * φ / (‖m • g + (-ε * l) • h‖ * ‖g‖)) *
        (-(-(1 + l) / m) * (1 + l * φ) / |-(-(1 + l) / m) * (1 + l * φ)|) := by
    rw [abs_mul, abs_neg, show 1 + l * φ = l * φ + 1 by ring]; field_simp
  rw [L, R, sgn_eq hpos]

/-- apollonius-conics-books-i-iv-iii-49 (Conics III.49): "The same being supposed, if from either of the points a
perpendicular is drawn to the tangent, the straight lines drawn from the point so arising to the ends of the axis
make a right angle." -/
def c18 : Prop :=
  ∀ (K Kin : Set Pt) (A B e : Pt) (ℓ t : ℝ) (F F' E Γ Δ : Pt),
    (Defic K Kin A B t ∨ Exc K Kin A B t) → Axis K Kin A B e → Fig K A B e ℓ → Appl A B ℓ t F F' →
    Meets K Kin A B e E Γ Δ → ∀ Φ Θ : Pt, (Φ = F ∨ Φ = F') → (∃ k : ℝ, Θ = E + k • (Γ - E)) →
    inner ℝ (Φ - Θ) (Γ - E) = 0 → ∠ A Θ B = π / 2

theorem c18_true : c18 := by
  intro K Kin A B e ℓ t F F' E Γ Δ hk hAx hFig hAp ⟨hT, ⟨s, hs⟩, ⟨s', hs'⟩, ⟨r, hr⟩⟩ Φ Θ hΦ ⟨k, hkΘ⟩ hperp
  obtain ⟨g, h, c, ε, φ, hS, hgh, hB, hFe, hF'e, hφ, -, -⟩ := foc_base hk hAx hFig hAp
  obtain ⟨l, m, hEe, hlm, hm, hΓe, hΔe, t1, t2, -⟩ := tan_pair hS hT hs (hs'.trans (congrArg (· + s' • e) hB)) hr
  have hF := hS.1
  have hAg := hS.2.2.1
  have hε2 : ε ^ 2 = 1 := by rcases hS.2.1 with h1 | h1 <;> rw [h1] <;> norm_num
  set O := midpoint ℝ A B
  set σ := s * c
  obtain ⟨φ', hΦe, hφ'⟩ : ∃ φ' : ℝ, Φ = O + φ' • g ∧ φ' ^ 2 * ‖g‖ ^ 2 = ‖g‖ ^ 2 - ε * ‖h‖ ^ 2 := by
    rcases hΦ with rfl | rfl
    · exact ⟨φ, hFe, hφ⟩
    · exact ⟨-φ, hF'e, by rw [neg_sq]; exact hφ⟩
  set G := ‖g‖ ^ 2 with hG
  set H := ‖h‖ ^ 2 with hH
  have hGp : 0 < G := by have := norm_pos_iff.mpr (fr_g hF); positivity
  have hHp : 0 < H := by have := norm_pos_iff.mpr (fr_h hF); positivity
  set θ1 := l + k * (1 - l)
  set θ2 := m + k * (σ - m)
  have hΘe : Θ = O + θ1 • g + θ2 • h := by rw [hkΘ, hEe, hΓe]; module
  rw [show Φ - Θ = (φ' - θ1) • g + (0 - θ2) • h by rw [hΦe, hΘe]; module,
    show Γ - E = (1 - l) • g + (σ - m) • h by rw [hΓe, hEe]; module, ip hgh] at hperp
  have T : l * θ1 + ε * m * θ2 = 1 := by linear_combination hlm + k * t1 - k * hlm
  have u3 : m * σ = ε * (1 - l) := by linear_combination ε * t1 - m * σ * hε2
  have hl1 : 1 - l ≠ 0 := by
    intro h0
    have : ε * m ^ 2 = 0 := by rw [show l = 1 by linarith] at hlm; linarith
    rcases hS.2.1 with h1 | h1 <;> rw [h1] at this <;> exact hm (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
  have P' : (φ' - θ1) * m * G + ε * l * θ2 * H = 0 := by
    have : (1 - l) * ((φ' - θ1) * m * G + ε * l * θ2 * H) = 0 := by
      linear_combination m * hperp + θ2 * H * u3 - ε * θ2 * H * hlm + θ2 * H * m ^ 2 * hε2
    exact (mul_eq_zero.mp this).resolve_left hl1
  set D := m ^ 2 * G + l ^ 2 * H with hD
  have hDp : 0 < D := by have := sq_pos_of_ne_zero hm; positivity
  have e1 : θ1 * D = φ' * m ^ 2 * G + l * H := by linear_combination -m * P' + l * H * T
  have e2 : θ2 * D = ε * m * G * (1 - l * φ') := by linear_combination ε * l * P' + ε * m * G * T - θ2 * D * hε2
  apply right_angle
  rw [show A - Θ = (1 - θ1) • g + (0 - θ2) • h by rw [hAg, hΘe]; module,
    show B - Θ = (-1 - θ1) • g + (0 - θ2) • h by rw [hB, hΘe]; module, ip hgh]
  have : D ^ 2 * ((1 - θ1) * (-1 - θ1) * G + (0 - θ2) * (0 - θ2) * H) = 0 := by
    linear_combination (θ1 * D + (φ' * m ^ 2 * G + l * H)) * G * e1
      + (θ2 * D + ε * m * G * (1 - l * φ')) * H * e2
      + (G ^ 2 * m ^ 4 + G * H * ε ^ 2 * l ^ 2 * m ^ 2) * hφ'
      + (G ^ 2 * H * ε ^ 2 * m ^ 2 - 2 * G ^ 2 * H * m ^ 2 - G * H ^ 2 * ε ^ 3 * m ^ 2 + G * H ^ 2 * ε * m ^ 2
        - G * H ^ 2 * l ^ 2) * hlm
      + (-G ^ 2 * H * ε * m ^ 4 - 2 * G ^ 2 * H * l * m ^ 2 * φ' + 2 * G ^ 2 * H * m ^ 2
        + G * H ^ 2 * ε ^ 2 * m ^ 4 - G * H ^ 2 * ε * m ^ 2) * hε2
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hDp.ne')

/-- apollonius-conics-books-i-iv-iii-50 (Conics III.50): "The same being supposed, if from the centre of the section
a straight line is drawn to the tangent parallel to the straight line through the point of contact and one of the
points, it will be equal to half the axis." -/
def c19 : Prop :=
  ∀ (K Kin : Set Pt) (A B e : Pt) (ℓ t : ℝ) (F F' E Γ Δ : Pt),
    (Defic K Kin A B t ∨ Exc K Kin A B t) → Axis K Kin A B e → Fig K A B e ℓ → Appl A B ℓ t F F' →
    Meets K Kin A B e E Γ Δ → ∀ Φ Λ : Pt, (Φ = F ∨ Φ = F') → (∃ k : ℝ, Λ = E + k • (Γ - E)) →
    (∃ j : ℝ, Λ = midpoint ℝ A B + j • (E - Φ)) → dist (midpoint ℝ A B) Λ = dist A B / 2

theorem c19_true : c19 := by
  intro K Kin A B e ℓ t F F' E Γ Δ hk hAx hFig hAp ⟨hT, ⟨s, hs⟩, ⟨s', hs'⟩, ⟨r, hr⟩⟩ Φ Λ hΦ ⟨k, hkΛ⟩ ⟨j, hj⟩
  obtain ⟨g, h, c, ε, φ, hS, hgh, hB, hFe, hF'e, hφ, -, -⟩ := foc_base hk hAx hFig hAp
  obtain ⟨l, m, hEe, hlm, hm, hΓe, hΔe, t1, t2, -⟩ := tan_pair hS hT hs (hs'.trans (congrArg (· + s' • e) hB)) hr
  have hF := hS.1
  have hAg := hS.2.2.1
  have hε2 : ε ^ 2 = 1 := by rcases hS.2.1 with h1 | h1 <;> rw [h1] <;> norm_num
  set O := midpoint ℝ A B
  set σ := s * c
  obtain ⟨φ', hΦe, hφ'⟩ : ∃ φ' : ℝ, Φ = O + φ' • g ∧ φ' ^ 2 * ‖g‖ ^ 2 = ‖g‖ ^ 2 - ε * ‖h‖ ^ 2 := by
    rcases hΦ with rfl | rfl
    · exact ⟨φ, hFe, hφ⟩
    · exact ⟨-φ, hF'e, by rw [neg_sq]; exact hφ⟩
  have hΛ1 : Λ = O + (l + k * (1 - l)) • g + (m + k * (σ - m)) • h := by rw [hkΛ, hEe, hΓe]; module
  have hΛ2 : Λ = O + (j * (l - φ')) • g + (j * m) • h := by rw [hj, hEe, hΦe]; module
  obtain ⟨q1, q2⟩ := fr_eq hF (hΛ1.symm.trans hΛ2)
  have T : l * (l + k * (1 - l)) + ε * m * (m + k * (σ - m)) = 1 := by
    linear_combination hlm + k * t1 - k * hlm
  have hjj : j * (1 - l * φ') = 1 := by linear_combination T - l * q1 - ε * m * q2 - j * hlm
  have d3 : dist A B = 2 * ‖g‖ := by
    rw [dsm (r := 2) (d := g) (by rw [hAg, hB]; module), abs_two]
  rw [d3, dist_comm, dist_eq_norm, hΛ2, show O + (j * (l - φ')) • g + (j * m) • h - O =
    (j * (l - φ')) • g + (j * m) • h by abel]
  apply norm_of_sq (by positivity)
  rw [nsq hgh]
  linear_combination j ^ 2 * (1 - l ^ 2) * hφ' + j ^ 2 * ‖h‖ ^ 2 * ε * hlm - j ^ 2 * ‖h‖ ^ 2 * m ^ 2 * hε2
    + ‖g‖ ^ 2 * (j * (1 - l * φ') + 1) * hjj

/-- apollonius-conics-books-i-iv-iii-51 (Conics III.51): "If to the axis of a hyperbola or of the opposite sections
a space equal to the fourth part of the figure is applied on each side exceeding by a square figure, and from the
points arising from the application straight lines are broken to either of the sections, the greater exceeds the
less by the axis." -/
def c20 : Prop :=
  ∀ (K Kin : Set Pt) (A B e : Pt) (ℓ t : ℝ) (F F' : Pt),
    Exc K Kin A B t → Axis K Kin A B e → Fig K A B e ℓ → Appl A B ℓ t F F' →
    ∀ X ∈ K, |dist X F - dist X F'| = dist A B

theorem c20_true : c20 := by
  intro K Kin A B e ℓ t F F' hk hAx hFig hAp X hX
  obtain ⟨g, h, c, ε, φ, hS, hgh, hB, hFe, hF'e, hφ, -, hεt⟩ := foc_base (Or.inr hk) hAx hFig hAp
  have hε : ε = -1 := by
    rcases hεt with ⟨-, h0, h1⟩ | ⟨h, -⟩
    · exfalso; rcases hk.2 with h2 | h2 <;> linarith
    · exact h
  subst hε
  have hF := hS.1
  have hAg := hS.2.2.1
  obtain ⟨l, m, hlm, hXe⟩ := hS.2.2.2.2.2.1 X hX
  set O := midpoint ℝ A B
  have hGp : 0 < ‖g‖ := norm_pos_iff.mpr (fr_g hF)
  have hHp : 0 < ‖h‖ := norm_pos_iff.mpr (fr_h hF)
  have d1 : dist X F = |l * φ - 1| * ‖g‖ := by
    rw [dist_eq_norm, hXe, hFe, show O + l • g + m • h - (O + φ • g) = (l - φ) • g + m • h by module]
    exact focdist hgh hφ hlm (by norm_num)
  have d2 : dist X F' = |l * φ + 1| * ‖g‖ := by
    rw [dist_eq_norm, hXe, hF'e, show O + l • g + m • h - (O + (-φ) • g) = (l - -φ) • g + m • h by module,
      focdist hgh (by rw [neg_sq]; exact hφ) hlm (by norm_num), show l * -φ - 1 = -(l * φ + 1) by ring, abs_neg]
  have d3 : dist A B = 2 * ‖g‖ := by
    rw [dsm (r := 2) (d := g) (by rw [hAg, hB]; module), abs_two]
  have hl : 1 ≤ l ^ 2 := by nlinarith [sq_nonneg m]
  have hφ1 : 1 < φ ^ 2 := by
    have : 0 < ‖h‖ ^ 2 := by positivity
    have : 0 < ‖g‖ ^ 2 := by positivity
    nlinarith
  have hlφ : 1 < (l * φ) ^ 2 := by rw [mul_pow]; nlinarith
  rw [d1, d2, d3]
  rcases lt_or_gt_of_ne (show l * φ ≠ 0 by intro h0; rw [h0] at hlφ; norm_num at hlφ) with hn | hp
  · have : l * φ < -1 := by nlinarith
    rw [abs_of_neg (by linarith : l * φ - 1 < 0), abs_of_neg (by linarith : l * φ + 1 < 0),
      show -(l * φ - 1) * ‖g‖ - -(l * φ + 1) * ‖g‖ = 2 * ‖g‖ by ring, abs_of_pos (by positivity)]
  · have : 1 < l * φ := by nlinarith
    rw [abs_of_pos (by linarith : 0 < l * φ - 1), abs_of_pos (by linarith : 0 < l * φ + 1),
      show (l * φ - 1) * ‖g‖ - (l * φ + 1) * ‖g‖ = -(2 * ‖g‖) by ring, abs_neg, abs_of_pos (by positivity)]

/-- apollonius-conics-books-i-iv-iii-52 (Conics III.52): "If in an ellipse a space equal to the fourth part of the
figure is applied to the major axis on each side falling short by a square figure, and from the points arising
from the application straight lines are broken to the line, they will be equal to the axis." The axis `AB` is the
major one: the upright side is less than `AB`. -/
def c21 : Prop :=
  ∀ (K Kin : Set Pt) (A B e : Pt) (ℓ t : ℝ) (F F' : Pt),
    Defic K Kin A B t → Axis K Kin A B e → Fig K A B e ℓ → ℓ < dist A B → Appl A B ℓ t F F' →
    ∀ X ∈ K, dist X F + dist X F' = dist A B

theorem c21_true : c21 := by
  rintro K Kin A B e ℓ t F F' hk hAx hFig - hAp X hX
  obtain ⟨g, h, c, ε, φ, hS, hgh, hB, hFe, hF'e, hφ, -, hεt⟩ := foc_base (Or.inl hk) hAx hFig hAp
  have hε : ε = 1 := by
    rcases hεt with ⟨h, -⟩ | ⟨-, h0⟩
    · exact h
    · exfalso; rcases h0 with h2 | h2 <;> linarith [hk.2.1, hk.2.2]
  subst hε
  have hF := hS.1
  have hAg := hS.2.2.1
  obtain ⟨l, m, hlm, hXe⟩ := hS.2.2.2.2.2.1 X hX
  set O := midpoint ℝ A B
  have hGp : 0 < ‖g‖ := norm_pos_iff.mpr (fr_g hF)
  have hHp : 0 < ‖h‖ := norm_pos_iff.mpr (fr_h hF)
  have d1 : dist X F = |l * φ - 1| * ‖g‖ := by
    rw [dist_eq_norm, hXe, hFe, show O + l • g + m • h - (O + φ • g) = (l - φ) • g + m • h by module]
    exact focdist hgh hφ hlm (by norm_num)
  have d2 : dist X F' = |l * φ + 1| * ‖g‖ := by
    rw [dist_eq_norm, hXe, hF'e, show O + l • g + m • h - (O + (-φ) • g) = (l - -φ) • g + m • h by module,
      focdist hgh (by rw [neg_sq]; exact hφ) hlm (by norm_num), show l * -φ - 1 = -(l * φ + 1) by ring, abs_neg]
  have d3 : dist A B = 2 * ‖g‖ := by
    rw [dsm (r := 2) (d := g) (by rw [hAg, hB]; module), abs_two]
  have hl : l ^ 2 ≤ 1 := by nlinarith [sq_nonneg m]
  have hφ1 : φ ^ 2 < 1 := by
    have : 0 < ‖h‖ ^ 2 := by positivity
    have : 0 < ‖g‖ ^ 2 := by positivity
    nlinarith
  have hlφ : (l * φ) ^ 2 < 1 := by rw [mul_pow]; nlinarith [sq_nonneg φ]
  have h1 : l * φ < 1 := by nlinarith [sq_nonneg (l * φ - 1)]
  have h2 : -1 < l * φ := by nlinarith [sq_nonneg (l * φ + 1)]
  rw [d1, d2, d3, abs_of_neg (by linarith : l * φ - 1 < 0), abs_of_pos (by linarith : 0 < l * φ + 1)]
  ring

/-- apollonius-conics-books-i-iv-iii-54 (Conics III.54): "If two straight lines touching a section of a cone or the
circumference of a circle meet, and through the points of contact parallels to the tangents are drawn, and from the
points of contact straight lines are drawn to the same point of the line cutting the parallels, the rectangle
contained by the parts cut off has to the square on the line joining the points of contact the ratio compounded of
the ratio which the inner part of the line joining the meeting point of the tangents and the midpoint of the line
joining the points of contact has to the rest in square, and of the ratio which the rectangle contained by the
tangents has to the fourth part of the square on the line joining the points of contact." -/
def c23 : Prop :=
  ∀ K Kin : Set Pt, Sec3 K Kin → ∀ A Γ Δ Bp Θ Z H : Pt, A ≠ Γ → Touches K Kin A Δ → Touches K Kin Γ Δ →
    Bp ∈ K → (∃ β : ℝ, 0 < β ∧ β < 1 ∧ Bp = Δ + β • (midpoint ℝ A Γ - Δ)) →
    Θ ∈ K → Θ ≠ A → Θ ≠ Γ →
    (∃ z : ℝ, Z = A + z • (Δ - Γ)) → (∃ z : ℝ, Z = Γ + z • (Θ - Γ)) →
    (∃ w : ℝ, H = Γ + w • (Δ - A)) → (∃ w : ℝ, H = A + w • (Θ - A)) →
    dist A Z * dist Γ H / dist A Γ ^ 2 =
      (dist (midpoint ℝ A Γ) Bp ^ 2 / dist Bp Δ ^ 2) * (dist A Δ * dist Δ Γ / (dist A Γ ^ 2 / 4))

theorem c23_true : c23 := by
  rintro K Kin hS A Γ Δ Bp Θ Z H hAΓ hA hΓ hB ⟨β, -, -, hβ⟩ hΘ - - hZ1 hZ2 hH1 hH2
  obtain ⟨O, u, v, k, hk⟩ := sec3_kd hS
  exact c54_core hk hA hΓ hAΓ hB ⟨β, hβ⟩ hΘ hZ1 hZ2 hH1 hH2

/-- apollonius-conics-books-i-iv-iii-55 (Conics III.55): "If two straight lines touching the opposite sections meet,
and through the meeting point a straight line is drawn parallel to the line joining the points of contact, and
from the points of contact straight lines are drawn parallel to the tangents, and from the points of contact
straight lines fall to the same point of the other section cutting the parallels, the rectangle contained by the
parts cut off will have to the square on the line joining the points of contact the ratio which the rectangle
contained by the tangents has to the square on the line drawn through the meeting point parallel to the line
joining the points of contact as far as the section." The point `Z` is taken on either section. -/
def c24 : Prop :=
  ∀ O u v : Pt, Frame u v → ∀ A Δ H Γ Z N Ξ : Pt, A ∈ hyp O u v → Δ ∈ hypOpp O u v →
    Touches (opp O u v) (oppIn O u v) A H → Touches (opp O u v) (oppIn O u v) Δ H →
    Γ ∈ opp O u v → (∃ s : ℝ, Γ = H + s • (Δ - A)) → Z ∈ opp O u v → Z ≠ A → Z ≠ Δ →
    (∃ s : ℝ, N = A + s • (H - Δ)) → (∃ s : ℝ, N = Δ + s • (Z - Δ)) →
    (∃ s : ℝ, Ξ = Δ + s • (H - A)) → (∃ s : ℝ, Ξ = A + s • (Z - A)) →
    dist A N * dist Δ Ξ / dist A Δ ^ 2 = dist A H * dist H Δ / dist Γ H ^ 2

theorem c24_true : c24 := by
  rintro O u v hF A Δ H Γ Z N Ξ hA hΔ hTA hTΔ hΓ ⟨g, hg⟩ hZ - - ⟨n, hn⟩ ⟨n', hn'⟩ ⟨p, hp⟩ ⟨p', hp'⟩
  have hk := kd_opp (O := O) hF
  have hAΔ : A ≠ Δ := by rintro rfl; exact hyp_hypOpp hF hA hΔ
  obtain ⟨hF2, mm, nn, hm, hcon⟩ := adapt hk hTA hTΔ hAΔ
  obtain ⟨x, y, hZe⟩ := fr_span hF2 H Z
  have cZ := hcon _ hZ x y hZe
  have cΓ := hcon _ hΓ (-g) g (by rw [hg]; module)
  have hNa : N = H + (1 : ℝ) • (A - H) + (-n) • (Δ - H) := by rw [hn]; module
  have hNb : N = H + (n' * x) • (A - H) + (1 + n' * (y - 1)) • (Δ - H) := by rw [hn', hZe]; module
  obtain ⟨e1, e2⟩ := fr_eq hF2 (hNa.symm.trans hNb)
  have hΞa : Ξ = H + (-p) • (A - H) + (1 : ℝ) • (Δ - H) := by rw [hp]; module
  have hΞb : Ξ = H + (1 + p' * (x - 1)) • (A - H) + (p' * y) • (Δ - H) := by rw [hp', hZe]; module
  obtain ⟨f1, f2⟩ := fr_eq hF2 (hΞa.symm.trans hΞb)
  have nx : n * x = -(x + y - 1) := by linear_combination -x * e2 + (y - 1) * e1
  have py : p * y = -(x + y - 1) := by linear_combination -y * f1 + (x - 1) * f2
  have hx : x ≠ 0 := by rintro rfl; simp at e1
  have hy : y ≠ 0 := by rintro rfl; simp at f2
  have hg0 : g ≠ 0 := by rintro rfl; apply hm; linear_combination cΓ
  have hnp : n * p * g ^ 2 = -1 := by
    have : mm * (x * y) * (n * p * g ^ 2 + 1) = 0 := by
      linear_combination g ^ 2 * mm * p * y * nx - g ^ 2 * mm * (x + y - 1) * py + g ^ 2 * cZ + x * y * cΓ
    rcases mul_eq_zero.mp this with h0 | h0
    · exfalso; rcases mul_eq_zero.mp h0 with h1 | h1
      · exact hm h1
      · exact mul_ne_zero hx hy h1
    · linarith
  have habs : |n| * |p| = 1 / g ^ 2 := by
    rw [← abs_mul, show n * p = -(1 / g ^ 2) by field_simp; linarith, abs_neg, abs_of_pos (by positivity)]
  have dN : dist A N = |n| * ‖H - Δ‖ := by rw [dist_comm]; exact dsm (by rw [hn]; abel)
  have dΞ : dist Δ Ξ = |p| * ‖H - A‖ := by rw [dist_comm]; exact dsm (by rw [hp]; abel)
  have dΓ : dist Γ H = |g| * ‖Δ - A‖ := dsm (by rw [hg]; abel)
  have dAΔ : dist A Δ = ‖Δ - A‖ := by rw [dist_comm, dist_eq_norm]
  have dAH : dist A H = ‖H - A‖ := by rw [dist_comm, dist_eq_norm]
  have dHΔ : dist H Δ = ‖H - Δ‖ := dist_eq_norm _ _
  have hAΔ' : ‖Δ - A‖ ≠ 0 := by rw [norm_ne_zero_iff, sub_ne_zero]; exact hAΔ.symm
  rw [dN, dΞ, dΓ, dAΔ, dAH, dHΔ, show |n| * ‖H - Δ‖ * (|p| * ‖H - A‖) = (|n| * |p|) * (‖H - Δ‖ * ‖H - A‖) by ring,
    habs, mul_pow, sq_abs]
  field_simp

/-- apollonius-conics-books-i-iv-iii-56 (Conics III.56): "If two straight lines touching one of the opposite
sections meet, and through the points of contact parallels to the tangents are drawn, and from the points of
contact straight lines are drawn to the same point of the other section cutting the parallels, the rectangle
contained by the parts cut off will have to the square on the line joining the points of contact the ratio
compounded of the ratio which the part of the line joining the meeting point and the midpoint of the line joining
the points of contact, between the midpoint and the other section, has to the line between the same section and
the meeting point in square, and of the ratio which the rectangle contained by the tangents has to the fourth part
of the square on the line joining the points of contact." -/
def c25 : Prop :=
  ∀ O u v : Pt, Frame u v → ∀ A B Δ W Γ N M : Pt, A ∈ hyp O u v → B ∈ hyp O u v → A ≠ B →
    Touches (opp O u v) (oppIn O u v) A Δ → Touches (opp O u v) (oppIn O u v) B Δ →
    W ∈ hypOpp O u v → (∃ s : ℝ, W = Δ + s • (midpoint ℝ A B - Δ)) → Γ ∈ hypOpp O u v →
    (∃ s : ℝ, N = A + s • (Δ - B)) → (∃ s : ℝ, N = B + s • (Γ - B)) →
    (∃ s : ℝ, M = B + s • (Δ - A)) → (∃ s : ℝ, M = A + s • (Γ - A)) →
    dist A N * dist B M / dist A B ^ 2 =
      (dist (midpoint ℝ A B) W ^ 2 / dist W Δ ^ 2) * (dist A Δ * dist Δ B / (dist A B ^ 2 / 4))

theorem c25_true : c25 := by
  rintro O u v hF A B Δ W Γ N M - - hAB hA hB hW hWl hΓ hN1 hN2 hM1 hM2
  exact c54_core (kd_opp hF) hA hB hAB (hypOpp_sub hW) hWl (hypOpp_sub hΓ) hN1 hN2 hM1 hM2


end OldestOpen.Listed.r3u21
