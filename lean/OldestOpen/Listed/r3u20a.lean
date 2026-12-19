import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
Unit r3u20, half a: Apollonius, *Conics* II.37–53 and III.1–6 (Heiberg's Latin).

Conventions.
* Plane geometry uses `Pt`, `area` and `Constructible` from `OldestOpen.Euclid.Basic`.
* Conic sections are taken, as in the earlier units, as affine images of the standard curves (by Apollonius's own
  "symptoms", I.11–14, every section of a cone is one of these and each of these is a section): `F O u v x y` is the
  point `O + x u + y v` of the oblique frame `(O, u, v)`, `u`, `v` linearly independent (`Fr u v`).
  - ellipse (circle included) `ell`: `x² + y² = 1`, within it `x² + y² < 1`;
  - parabola `para`: `y = x²`, within it `x² < y`;
  - hyperbola (one section) `hyp`: `x y = 1, x > 0` (frame along the asymptotes), within it `x y > 1, x > 0`;
  - opposite sections: `hyp` and `oppB` (`x y = 1, x < 0`), together `opp`, within them `oppIn` (`x y > 1`);
    their conjugate opposite sections `conjA`, `conjB`: `x y = -1` with `x > 0`, `x < 0`;
  - for statements about axes, a principal frame (`⟪u, v⟫ = 0`): the ellipse `ell` with axes along `u`, `v`,
    the parabola `para` with axis the line through `O` along `v`, the hyperbola `hypP`: `x² - y² = 1, x > 0` with
    axis along `u`. The centre of an ellipse or hyperbola is the frame origin `O`.
* Lines: `L X w = {X + r w}`; `Par d w` says `w` is a multiple of `d`.
* Touching (Apollonius I.17 and following): a line through `X` with direction `w ≠ 0` touches the section `C` at
  `P` when `P ∈ C` lies on it and no point of the line falls within the section.
* Diameter (I def. 4): a line `L X w` meeting the curve and bisecting all chords of the curve parallel to some
  direction `d` not along the line, at least one such chord existing (`diamWith C X w d`). Axis (I def. 7): a
  diameter perpendicular to the chords it bisects. For opposite sections (I defs. 5–6): a transverse diameter
  meets both sections and bisects all chords of either section parallel to `d`; an upright diameter meets
  neither section and bisects all lines between the two sections parallel to `d`. Conjugate diameters (I def. 7/8):
  each bisects the lines parallel to the other, expressed by giving each one the other's direction as `d`.
* Constructions (R6): the given section's points count as given (the section is drawn, and Apollonius takes any
  point on it); a construction asserts points constructible with straightedge and compass from the section and the
  other given points.
* "Cutting one another" (R18): the two chords meet at a point inside both. A quadrilateral of Book III is the convex
  region with its four vertices in order, the hypothesis `ConvQuad` saying that its diagonals cross; triangles and
  quadrilaterals are compared by `area` of the convex hull.
-/

namespace OldestOpen.Listed.r3u20

open EuclideanGeometry Real
open OldestOpen.Euclid (Pt Constructible area)

namespace Ha

/-- The point with coordinates `(x, y)` in the frame `(O, u, v)`. -/
def F (O u v : Pt) (x y : ℝ) : Pt := O + x • u + y • v

/-- `u`, `v` form a frame. -/
def Fr (u v : Pt) : Prop := LinearIndependent ℝ ![u, v]

/-- The curve (or region) `{F x y | p x y}`. -/
def curve (O u v : Pt) (p : ℝ → ℝ → Prop) : Set Pt := {P | ∃ x y, p x y ∧ P = F O u v x y}

/-- The line through `X` with direction `w`. -/
def L (X w : Pt) : Set Pt := {Y | ∃ r : ℝ, Y = X + r • w}

/-- `w` is parallel to `d` (a multiple of it). -/
def Par (d w : Pt) : Prop := ∃ c : ℝ, w = c • d

def ell (O u v : Pt) : Set Pt := curve O u v fun x y => x ^ 2 + y ^ 2 = 1
def ellIn (O u v : Pt) : Set Pt := curve O u v fun x y => x ^ 2 + y ^ 2 < 1
def para (O u v : Pt) : Set Pt := curve O u v fun x y => y = x ^ 2
def paraIn (O u v : Pt) : Set Pt := curve O u v fun x y => x ^ 2 < y
def hyp (O u v : Pt) : Set Pt := curve O u v fun x y => x * y = 1 ∧ 0 < x
def hypIn (O u v : Pt) : Set Pt := curve O u v fun x y => 1 < x * y ∧ 0 < x
def oppB (O u v : Pt) : Set Pt := curve O u v fun x y => x * y = 1 ∧ x < 0
def opp (O u v : Pt) : Set Pt := curve O u v fun x y => x * y = 1
def oppIn (O u v : Pt) : Set Pt := curve O u v fun x y => 1 < x * y
def conjA (O u v : Pt) : Set Pt := curve O u v fun x y => x * y = -1 ∧ 0 < x
def conjB (O u v : Pt) : Set Pt := curve O u v fun x y => x * y = -1 ∧ x < 0
def hypP (O u v : Pt) : Set Pt := curve O u v fun x y => x ^ 2 - y ^ 2 = 1 ∧ 0 < x
def hypPIn (O u v : Pt) : Set Pt := curve O u v fun x y => 1 < x ^ 2 - y ^ 2 ∧ 0 < x

/-- `C` is a section of a cone (ellipse or circle, parabola, hyperbola) and `W` the region within it. -/
def Section (C W : Set Pt) : Prop :=
  ∃ O u v, Fr u v ∧ ((C = ell O u v ∧ W = ellIn O u v) ∨ (C = para O u v ∧ W = paraIn O u v) ∨
    (C = hyp O u v ∧ W = hypIn O u v))

/-- The line through `X` with direction `w` touches `C` (within it `W`) at `P`. -/
def touches (C W : Set Pt) (P X w : Pt) : Prop :=
  P ∈ C ∧ w ≠ 0 ∧ P ∈ L X w ∧ ∀ Y ∈ L X w, Y ∉ W

/-- I def. 4: `L X w` is a diameter of `C` bisecting the chords parallel to `d`. -/
def diamWith (C : Set Pt) (X w d : Pt) : Prop :=
  w ≠ 0 ∧ ¬ Par w d ∧ (L X w ∩ C).Nonempty ∧ (∃ P ∈ C, ∃ Q ∈ C, P ≠ Q ∧ Par d (Q - P)) ∧
    ∀ P ∈ C, ∀ Q ∈ C, P ≠ Q → Par d (Q - P) → midpoint ℝ P Q ∈ L X w

/-- `L X w` is a diameter of `C`. -/
def diam (C : Set Pt) (X w : Pt) : Prop := ∃ d, diamWith C X w d

/-- I def. 7: `L X w` is an axis of `C`. -/
def axis (C : Set Pt) (X w : Pt) : Prop := ∃ d, inner ℝ w d = 0 ∧ diamWith C X w d

/-- I def. 5: `L X w` is a transverse diameter of the opposite sections `A`, `B`, bisecting the chords parallel
to `d`. -/
def transv (A B : Set Pt) (X w d : Pt) : Prop :=
  w ≠ 0 ∧ ¬ Par w d ∧ (L X w ∩ A).Nonempty ∧ (L X w ∩ B).Nonempty ∧
    (∃ P Q, ((P ∈ A ∧ Q ∈ A) ∨ (P ∈ B ∧ Q ∈ B)) ∧ P ≠ Q ∧ Par d (Q - P)) ∧
    ∀ P Q, ((P ∈ A ∧ Q ∈ A) ∨ (P ∈ B ∧ Q ∈ B)) → P ≠ Q → Par d (Q - P) → midpoint ℝ P Q ∈ L X w

/-- I def. 6: `L X w` is the upright diameter of the opposite sections `A`, `B`, bisecting the lines between
them parallel to `d`. -/
def upright (A B : Set Pt) (X w d : Pt) : Prop :=
  w ≠ 0 ∧ ¬ Par w d ∧ L X w ∩ (A ∪ B) = ∅ ∧ (∃ P ∈ A, ∃ Q ∈ B, Par d (Q - P)) ∧
    ∀ P ∈ A, ∀ Q ∈ B, Par d (Q - P) → midpoint ℝ P Q ∈ L X w

/-- The quadrilateral `P₁P₂P₃P₄` is a genuine (convex) quadrilateral: its diagonals cross. -/
def ConvQuad (P₁ P₂ P₃ P₄ : Pt) : Prop :=
  (openSegment ℝ P₁ P₃ ∩ openSegment ℝ P₂ P₄).Nonempty ∧ ¬ Collinear ℝ {P₁, P₂, P₃, P₄}

/-- A tangent to `C` drawn from `K`, constructible from `C` and `K`, touching `C` in one point. -/
def tanFrom (C W : Set Pt) (K : Pt) : Prop :=
  ∃ X, Constructible (C ∪ {K}) X ∧ X ≠ K ∧ ∃ P, touches C W P K (X - K) ∧
    ∀ P' ∈ C, P' ∈ L K (X - K) → P' = P

/-! Coordinates. -/

lemma coords {u v : Pt} (hf : Fr u v) :
    ∃ f g : Pt →ₗ[ℝ] ℝ, f u = 1 ∧ f v = 0 ∧ g u = 0 ∧ g v = 1 ∧ ∀ w, w = f w • u + g w • v := by
  have hs : Submodule.span ℝ (Set.range ![u, v]) = ⊤ := hf.span_eq_top_of_card_eq_finrank' (by simp)
  let b := Module.Basis.mk hf hs.ge
  have h0 : b 0 = u := (Module.Basis.mk_apply hf hs.ge 0).trans rfl
  have h1 : b 1 = v := (Module.Basis.mk_apply hf hs.ge 1).trans rfl
  refine ⟨b.coord 0, b.coord 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h0]; simp
  · rw [← h1]; simp
  · rw [← h0]; simp
  · rw [← h1]; simp
  · intro w
    have := b.sum_repr w
    rw [Fin.sum_univ_two, h0, h1] at this
    simp only [Module.Basis.coord_apply]; exact this.symm

lemma pt_eq {u v : Pt} {f g : Pt →ₗ[ℝ] ℝ} (hw : ∀ w, w = f w • u + g w • v) {P Q : Pt}
    (h1 : f P = f Q) (h2 : g P = g Q) : P = Q := by
  rw [hw P, hw Q, h1, h2]

lemma lin_mid (f : Pt →ₗ[ℝ] ℝ) (P Q : Pt) : f (midpoint ℝ P Q) = (f P + f Q) / 2 := by
  rw [midpoint_eq_smul_add, map_smul, map_add, smul_eq_mul, invOf_eq_inv]; ring

lemma mid_mem (P Q : Pt) : midpoint ℝ P Q ∈ L P (Q - P) :=
  ⟨1 / 2, by rw [midpoint_eq_smul_add, invOf_eq_inv]; module⟩

lemma L_swap (P Q : Pt) : L Q (P - Q) = L P (Q - P) := by
  ext Y; constructor
  · rintro ⟨r, rfl⟩; exact ⟨1 - r, by module⟩
  · rintro ⟨r, rfl⟩; exact ⟨1 - r, by module⟩

lemma L_shift {X w Y : Pt} (hY : Y ∈ L X w) (r : ℝ) : Y + r • w ∈ L X w := by
  obtain ⟨r0, rfl⟩ := hY; exact ⟨r0 + r, by module⟩

/-- A line along the tangent direction at a point of `x y = 1` never falls within (`x y > 1`). -/
lemma tangent_out {O u v : Pt} {f g : Pt →ₗ[ℝ] ℝ} (fu : f u = 1) (fv : f v = 0) (gu : g u = 0)
    (gv : g v = 1) (hw : ∀ w, w = f w • u + g w • v) {c c' : ℝ} (hc : c * c' = 1) {X w : Pt}
    (hP : F O u v c c' ∈ L X w) (ht : f w * c' + g w * c = 0) (Y : Pt) (hY : Y ∈ L X w)
    (x y : ℝ) (hYF : Y = F O u v x y) : x * y ≤ 1 := by
  obtain ⟨r0, hr0⟩ := hP
  obtain ⟨r, rfl⟩ := hY
  have ex := congrArg f hYF
  have ey := congrArg g hYF
  have px := congrArg f hr0
  have py := congrArg g hr0
  simp only [F, map_add, map_smul, smul_eq_mul, fu, fv, gu, gv, mul_one, mul_zero, add_zero,
    zero_add] at ex ey px py
  set α := f w
  set β := g w
  have hx : x = c + (r - r0) * α := by linarith
  have hy : y = c' + (r - r0) * β := by linarith
  have hab : α * β * c ^ 2 = -α ^ 2 := by
    linear_combination (α * c) * ht - α ^ 2 * hc
  have hc2 : 0 < c ^ 2 := by
    have : c ≠ 0 := by rintro rfl; simp at hc
    positivity
  have hab' : α * β ≤ 0 := by
    by_contra h; push Not at h; nlinarith [sq_nonneg α]
  rw [hx, hy]
  have : (c + (r - r0) * α) * (c' + (r - r0) * β) = 1 + (r - r0) * (f w * c' + g w * c) +
      (r - r0) ^ 2 * (α * β) := by linear_combination hc
  rw [this, ht]; nlinarith [sq_nonneg (r - r0)]

/-- Conversely, a line touching `x y = 1` (never within `x y > 1`) at a point has the tangent direction. -/
lemma tangent_dir {O u v : Pt} {f g : Pt →ₗ[ℝ] ℝ} (fu : f u = 1) (fv : f v = 0) (gu : g u = 0)
    (gv : g v = 1) (hw : ∀ w, w = f w • u + g w • v) {c c' : ℝ} (hc : c * c' = 1) {X w : Pt}
    (hP : F O u v c c' ∈ L X w) (hout : ∀ Y ∈ L X w, Y ∉ oppIn O u v) : f w * c' + g w * c = 0 := by
  by_contra hne
  set α := f w
  set β := g w
  set e := α * c' + β * c
  set K := |α * β| + 1
  have hK : 0 < K := by positivity
  set s := e / (2 * K)
  have hs : s ≠ 0 := by
    simp only [s]; exact div_ne_zero hne (by positivity)
  have hse : e = 2 * K * s := by simp only [s]; field_simp
  apply hout (F O u v c c' + s • w) (L_shift hP s)
  refine ⟨c + s * α, c' + s * β, ?_, ?_⟩
  · show 1 < (c + s * α) * (c' + s * β)
    have h1 : (c + s * α) * (c' + s * β) = 1 + s * e + s ^ 2 * (α * β) := by
      simp only [e]; linear_combination hc
    rw [h1, hse]
    have : 0 < s ^ 2 := by positivity
    have h2 : -(α * β) ≤ |α * β| := neg_le_abs _
    nlinarith
  · apply pt_eq hw <;> simp only [F, map_add, map_smul, smul_eq_mul, fu, fv, gu, gv, mul_one, mul_zero,
      add_zero, zero_add, α, β] <;> ring

set_option hygiene false in
/-- Coordinate simplification (needs `fu fv gu gv` in scope). -/
macro "r3u20a_cs" : tactic => `(tactic| simp only [OldestOpen.Listed.r3u20.Ha.F, map_add, map_sub,
  map_smul, smul_eq_mul, fu, fv, gu, gv, mul_one, mul_zero, add_zero, zero_add,
  OldestOpen.Listed.r3u20.Ha.lin_mid])

set_option hygiene false in
macro "r3u20a_cs" "at" h:ident : tactic => `(tactic| simp only [OldestOpen.Listed.r3u20.Ha.F, map_add,
  map_sub, map_smul, smul_eq_mul, fu, fv, gu, gv, mul_one, mul_zero, add_zero, zero_add,
  OldestOpen.Listed.r3u20.Ha.lin_mid] at $h:ident)

lemma L_eq_of {X w X' w' : Pt} (hX : X' ∈ L X w) (c : ℝ) (hc : c ≠ 0) (hw' : w' = c • w) :
    L X' w' = L X w := by
  obtain ⟨r0, rfl⟩ := hX
  ext Y; constructor
  · rintro ⟨r, rfl⟩; exact ⟨r0 + r * c, by rw [hw']; module⟩
  · rintro ⟨r, rfl⟩
    refine ⟨(r - r0) / c, ?_⟩
    rw [hw', smul_smul, div_mul_cancel₀ _ hc]; module

lemma upright_congr {A B : Set Pt} {X w d X' w' : Pt} (h : upright A B X w d) (hX : X' ∈ L X w) (c : ℝ)
    (hc : c ≠ 0) (hw' : w' = c • w) : upright A B X' w' d := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [← L_eq_of hX c hc hw'] at h3 h5
  refine ⟨by rw [hw']; exact smul_ne_zero hc h1, ?_, h3, h4, h5⟩
  rintro ⟨k, hk⟩; exact h2 ⟨k * c, by rw [hk, hw', smul_smul]⟩

lemma transv_dir {A B : Set Pt} {X w d d' : Pt} (h : transv A B X w d) (c : ℝ) (hc : c ≠ 0)
    (hd : d' = c • d) : transv A B X w d' := by
  obtain ⟨h1, h2, h3, h4, ⟨P, Q, hPQ, hne, k, hk⟩, h6⟩ := h
  refine ⟨h1, ?_, h3, h4, ⟨P, Q, hPQ, hne, k / c, ?_⟩, ?_⟩
  · rintro ⟨m, hm⟩; apply h2; refine ⟨m / c, ?_⟩
    rw [hd] at hm; rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← hm, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rw [hk, hd, smul_smul, div_mul_cancel₀ _ hc]
  · rintro P' Q' h h' ⟨m, hm⟩; exact h6 P' Q' h h' ⟨m * c, by rw [hm, hd, smul_smul]⟩

lemma on_tangent {O u v : Pt} {f g : Pt →ₗ[ℝ] ℝ} (fu : f u = 1) (fv : f v = 0) (gu : g u = 0)
    (gv : g v = 1) {c : ℝ} (hc : c ≠ 0) {τ T : Pt} (ht : f τ * c⁻¹ + g τ * c = 0)
    (hT : T ∈ L (F O u v c c⁻¹) τ) : (f T - f O) * c⁻¹ + (g T - g O) * c = 2 := by
  obtain ⟨r, rfl⟩ := hT
  r3u20a_cs
  linear_combination r * ht + 2 * (mul_inv_cancel₀ hc)

lemma meet_coords {a b x y : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h1 : x * a⁻¹ + y * a = 2)
    (h2 : x * b⁻¹ + y * b = 2) : a + b ≠ 0 ∧ x * (a + b) = 2 * a * b ∧ y * (a + b) = 2 := by
  have h1' : x + y * a ^ 2 = 2 * a := by linear_combination a * h1 - x * (mul_inv_cancel₀ ha)
  have h2' : x + y * b ^ 2 = 2 * b := by linear_combination b * h2 - x * (mul_inv_cancel₀ hb)
  have hy : y * (a + b) = 2 := by
    have : (a - b) * (y * (a + b)) = (a - b) * 2 := by linear_combination h1' - h2'
    exact mul_left_cancel₀ (sub_ne_zero.2 hab) this
  refine ⟨?_, ?_, hy⟩
  · intro h; rw [h, mul_zero] at hy; norm_num at hy
  · linear_combination (a + b) * h1' - a ^ 2 * hy

/-- The two tangents at `F a a⁻¹` and `F b b⁻¹` (`a ≠ b`) meeting at `T`. -/
lemma tangents_meet {O u v : Pt} {f g : Pt →ₗ[ℝ] ℝ} (fu : f u = 1) (fv : f v = 0) (gu : g u = 0)
    (gv : g v = 1) (hw : ∀ w, w = f w • u + g w • v) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    {τ σ T : Pt} (hτ : touches (opp O u v) (oppIn O u v) (F O u v a a⁻¹) (F O u v a a⁻¹) τ)
    (hσ : touches (opp O u v) (oppIn O u v) (F O u v b b⁻¹) (F O u v b b⁻¹) σ)
    (hT1 : T ∈ L (F O u v a a⁻¹) τ) (hT2 : T ∈ L (F O u v b b⁻¹) σ) :
    a + b ≠ 0 ∧ (f T - f O) * (a + b) = 2 * a * b ∧ (g T - g O) * (a + b) = 2 := by
  have t1 := tangent_dir fu fv gu gv hw (mul_inv_cancel₀ ha) hτ.2.2.1 hτ.2.2.2
  have t2 := tangent_dir fu fv gu gv hw (mul_inv_cancel₀ hb) hσ.2.2.1 hσ.2.2.2
  exact meet_coords ha hb hab (on_tangent fu fv gu gv ha t1 hT1) (on_tangent fu fv gu gv hb t2 hT2)

/-- Every axis of a parabola is one fixed line (through the frame, determined by `u`, `v`). -/
lemma para_axis {O u v : Pt} (hf : Fr u v) {X w : Pt} (hax : axis (para O u v) X w) :
    L X w = L (F O u v ((-(inner ℝ v u) / inner ℝ v v) / 2)
      ((-(inner ℝ v u) / inner ℝ v v) ^ 2 / 4 + 1)) v := by
  obtain ⟨f, g, fu, fv, gu, gv, hw⟩ := coords hf
  obtain ⟨d, hwd, hw0, -, -, ⟨P, ⟨p, _, rfl, rfl⟩, Q, ⟨q, _, rfl, rfl⟩, hPQ, c, hc⟩, hbis⟩ := hax
  have hv0 : v ≠ 0 := by simpa using hf.ne_zero 1
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [zero_smul, sub_eq_zero] at hc; exact hPQ hc.symm
  have e1 := congrArg f hc; have e2 := congrArg g hc
  r3u20a_cs at e1; r3u20a_cs at e2
  set s := p + q with hs
  set k := f d with hk_def
  have hqp : q - p ≠ 0 := by
    intro h; apply hPQ; obtain rfl : p = q := by linarith
    rfl
  have hk : k ≠ 0 := by intro h; rw [h, mul_zero] at e1; exact hqp (by linarith)
  have hgd : g d = k * s := by
    have : c * g d = c * (k * s) := by linear_combination -e2 + s * e1
    exact mul_left_cancel₀ hc0 this
  have mid : ∀ i : ℝ, i ≠ 0 → F O u v (s / 2) (s ^ 2 / 4 + i ^ 2) ∈ L X w := by
    intro i hi
    have h := hbis (F O u v (s / 2 + i) ((s / 2 + i) ^ 2)) ⟨_, _, rfl, rfl⟩
      (F O u v (s / 2 - i) ((s / 2 - i) ^ 2)) ⟨_, _, rfl, rfl⟩ ?_ ⟨-2 * i / k, ?_⟩
    · convert h using 1; apply pt_eq hw <;> r3u20a_cs <;> ring
    · intro h; have := congrArg f h; r3u20a_cs at this; exact hi (by linarith)
    · apply pt_eq hw
      · r3u20a_cs; rw [← hk_def]; field_simp; ring
      · r3u20a_cs; rw [hgd]; field_simp; ring
  obtain ⟨r1, h1⟩ := mid 1 one_ne_zero
  obtain ⟨r2, h2⟩ := mid 2 two_ne_zero
  have a1 := congrArg f h1; have a2 := congrArg f h2; have b1 := congrArg g h1; have b2 := congrArg g h2
  r3u20a_cs at a1; r3u20a_cs at a2; r3u20a_cs at b1; r3u20a_cs at b2
  have hr : (r2 - r1) * g w = 3 := by linear_combination b1 - b2
  have hr0 : r2 - r1 ≠ 0 := by intro h; rw [h, zero_mul] at hr; norm_num at hr
  have hfw : f w = 0 := by
    have : (r2 - r1) * f w = (r2 - r1) * 0 := by linear_combination a1 - a2
    exact mul_left_cancel₀ hr0 this
  set κ := g w with hκ
  have hκ0 : κ ≠ 0 := by intro h; rw [h, mul_zero] at hr; norm_num at hr
  have hwv : w = κ • v := by apply pt_eq hw <;> simp [hfw, fv, gv, ← hκ]
  have hdd : d = k • u + (k * s) • v := by
    apply pt_eq hw <;> simp [fu, fv, gu, gv, ← hk_def, hgd]
  have hin : κ * k * (inner ℝ v u + s * inner ℝ v v) = 0 := by
    rw [hwv, hdd] at hwd
    simp only [inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hwd
    linear_combination hwd
  have hvv : 0 < inner ℝ v v := real_inner_self_pos.2 hv0
  have hs0 : -(inner ℝ v u) / inner ℝ v v = s := by
    have h3 := (mul_eq_zero.1 hin).resolve_left (mul_ne_zero hκ0 hk)
    field_simp; linarith
  have hm := mid 1 one_ne_zero
  rw [one_pow] at hm
  rw [hs0]
  exact (L_eq_of hm (1 / κ) (by simpa using hκ0)
    (by rw [hwv, smul_smul, one_div, inv_mul_cancel₀ hκ0, one_smul])).symm

end Ha

open Ha

/-! ### Book II -/

/-- apollonius-conics-books-i-iv-ii-37 (II.37): "If a straight line not drawn through the centre cuts the
opposite sections, the straight line drawn from its midpoint to the centre is the so-called upright diameter of the
opposite sections, and the transverse diameter conjugate with it is the straight line drawn from the centre
parallel to the bisected line." -/
def c01 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ P ∈ hyp O u v, ∀ Q ∈ oppB O u v, O ∉ L P (Q - P) →
    midpoint ℝ P Q ≠ O ∧ upright (hyp O u v) (oppB O u v) O (midpoint ℝ P Q - O) (Q - P) ∧
      transv (hyp O u v) (oppB O u v) O (Q - P) (midpoint ℝ P Q - O)

/-- apollonius-conics-books-i-iv-ii-38 (II.38): "If two straight lines meeting one another touch the opposite
sections, the straight line drawn from the point of meeting to the midpoint of the line joining the points of
contact will be the so-called upright diameter of the opposite sections, and the transverse diameter conjugate with
it is the one drawn through the centre parallel to the line joining the points of contact." -/
def c02 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ P ∈ hyp O u v, ∀ Q ∈ oppB O u v, ∀ τ σ T : Pt,
    touches (opp O u v) (oppIn O u v) P P τ → touches (opp O u v) (oppIn O u v) Q Q σ →
    T ∈ L P τ → T ∈ L Q σ →
    T ≠ midpoint ℝ P Q ∧ upright (hyp O u v) (oppB O u v) T (midpoint ℝ P Q - T) (Q - P) ∧
      transv (hyp O u v) (oppB O u v) O (Q - P) (midpoint ℝ P Q - T)

/-- apollonius-conics-books-i-iv-ii-39 (II.39): "If two straight lines meeting one another touch the opposite
sections, the straight line drawn through the centre and the point of meeting of the tangents bisects the straight
line joining the points of contact." -/
def c03 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ P ∈ hyp O u v, ∀ Q ∈ oppB O u v, ∀ τ σ T : Pt,
    touches (opp O u v) (oppIn O u v) P P τ → touches (opp O u v) (oppIn O u v) Q Q σ →
    T ∈ L P τ → T ∈ L Q σ → T ≠ O ∧ midpoint ℝ P Q ∈ L O (T - O)

/-- apollonius-conics-books-i-iv-ii-40 (II.40): "If two straight lines touching the opposite sections meet, and
through the point of meeting a straight line is drawn parallel to the line joining the points of contact, meeting
the sections, the straight lines drawn from the points of meeting to the midpoint of the line joining the points of
contact touch the sections." -/
def c04 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ P ∈ hyp O u v, ∀ Q ∈ oppB O u v, ∀ τ σ T : Pt,
    touches (opp O u v) (oppIn O u v) P P τ → touches (opp O u v) (oppIn O u v) Q Q σ →
    T ∈ L P τ → T ∈ L Q σ → ∀ R ∈ opp O u v, R ∈ L T (Q - P) →
    touches (opp O u v) (oppIn O u v) R R (midpoint ℝ P Q - R)

/-- apollonius-conics-books-i-iv-ii-41 (II.41): "If in the opposite sections two straight lines not drawn
through the centre cut one another, they do not bisect one another." -/
def c05 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ P Q R S K : Pt, P ∈ opp O u v → Q ∈ opp O u v → R ∈ opp O u v →
    S ∈ opp O u v → P ≠ Q → R ≠ S → L P (Q - P) ≠ L R (S - R) →
    K ∈ openSegment ℝ P Q → K ∈ openSegment ℝ R S → O ∉ L P (Q - P) → O ∉ L R (S - R) →
    ¬ (K = midpoint ℝ P Q ∧ K = midpoint ℝ R S)

/-- apollonius-conics-books-i-iv-ii-42 (II.42): "If in the conjugate opposite sections two straight lines not
drawn through the centre cut one another, they do not bisect one another." (As in the proof, which applies II.37 to
each line, one line joins the two sections of one pair and the other the two sections of the conjugate pair.) -/
def c06 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ P ∈ hyp O u v, ∀ Q ∈ oppB O u v, ∀ R ∈ conjA O u v, ∀ S ∈ conjB O u v,
    ∀ K : Pt, K ∈ openSegment ℝ P Q → K ∈ openSegment ℝ R S → O ∉ L P (Q - P) → O ∉ L R (S - R) →
    ¬ (K = midpoint ℝ P Q ∧ K = midpoint ℝ R S)

/-- apollonius-conics-books-i-iv-ii-43 (II.43): "If a straight line cuts one of the conjugate opposite sections in
two points, and through the centre one straight line is drawn to the midpoint of the cutting line and another
parallel to the cutting line, these will be conjugate diameters of the opposite sections." Conjugate in the full
sense of I def. 7/8, for both pairs: each line bisects the parallels to the other, as transverse diameter of one pair
and upright diameter of the other. The cut section is taken as `hyp`; every frame is quantified, so `(O, -u, -v)`
and `(O, u, -v)` give the other three sections. -/
def c07 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ P ∈ hyp O u v, ∀ Q ∈ hyp O u v, P ≠ Q →
    midpoint ℝ P Q ≠ O ∧ transv (hyp O u v) (oppB O u v) O (midpoint ℝ P Q - O) (Q - P) ∧
      upright (hyp O u v) (oppB O u v) O (Q - P) (midpoint ℝ P Q - O) ∧
      transv (conjA O u v) (conjB O u v) O (Q - P) (midpoint ℝ P Q - O) ∧
      upright (conjA O u v) (conjB O u v) O (midpoint ℝ P Q - O) (Q - P)

/-- apollonius-conics-books-i-iv-ii-44 (II.44): "To find a diameter of a given section of a cone." -/
def c08 : Prop :=
  ∀ C W : Set Pt, Section C W →
    ∃ X Y, Constructible C X ∧ Constructible C Y ∧ X ≠ Y ∧ diam C X (Y - X)

/-- apollonius-conics-books-i-iv-ii-45 (II.45): "To find the centre of a given ellipse or hyperbola." -/
def c09 : Prop :=
  ∀ O u v : Pt, Fr u v → Constructible (ell O u v) O ∧ Constructible (hyp O u v) O

/-- apollonius-conics-books-i-iv-ii-46 (II.46): "To find the axis of a given section of a cone" (first the
parabola). -/
def c10 : Prop :=
  ∀ O u v : Pt, Fr u v → ∃ X Y, Constructible (para O u v) X ∧ Constructible (para O u v) Y ∧ X ≠ Y ∧
    axis (para O u v) X (Y - X)

/-- apollonius-conics-books-i-iv-ii-46b (II.46): "And it is manifest that the parabola has only one axis." -/
def c11 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ X w X' w' : Pt, axis (para O u v) X w → axis (para O u v) X' w' →
    L X w = L X' w'

/-- apollonius-conics-books-i-iv-ii-47 (II.47): "To find the axis of a given hyperbola or ellipse." -/
def c12 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ C, (C = ell O u v ∨ C = hyp O u v) →
    ∃ X Y, Constructible C X ∧ Constructible C Y ∧ X ≠ Y ∧ axis C X (Y - X)

/-- apollonius-conics-books-i-iv-ii-48 (II.48): "These things being shown, let it next be shown that there are no
other axes of the same sections" (than the axes found in II.47; the ellipse is not a circle). Principal frame
(`⟪u, v⟫ = 0`, for the ellipse `‖u‖ ≠ ‖v‖`): every axis is one of the two lines through the centre along `u`, `v`
that II.47 finds. -/
def c13 : Prop :=
  ∀ O u v : Pt, Fr u v → inner ℝ u v = 0 → ∀ C, ((C = ell O u v ∧ ‖u‖ ≠ ‖v‖) ∨ C = hypP O u v) →
    ∀ X w, axis C X w → L X w = L O u ∨ L X w = L O v

/-- apollonius-conics-books-i-iv-ii-49 (II.49): "Given a section of a cone and a point not placed within the
section, to draw from the point a straight line touching the section in one point." (For the hyperbola the text
shows the problem impossible when the point lies in the angle vertical to the one containing the section,
`x ≤ 0, y ≤ 0` in the asymptote frame; that case is excluded.) -/
def c14 : Prop :=
  ∀ O u v : Pt, Fr u v →
    (∀ K ∉ ellIn O u v, tanFrom (ell O u v) (ellIn O u v) K) ∧
    (∀ K ∉ paraIn O u v, tanFrom (para O u v) (paraIn O u v) K) ∧
    (∀ x y : ℝ, ¬ (x ≤ 0 ∧ y ≤ 0) → F O u v x y ∉ hypIn O u v →
      tanFrom (hyp O u v) (hypIn O u v) (F O u v x y))

/-- apollonius-conics-books-i-iv-ii-49b (II.49, hyperbola, the given point within the angle of the asymptotes
containing the section): "And it is manifest that another straight line touching the section can also be drawn
from K on the other side." -/
def c15 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ x₀ y₀ : ℝ, 0 < x₀ → 0 < y₀ → x₀ * y₀ < 1 →
    ∃ P₁ P₂ : Pt, Constructible (hyp O u v ∪ {F O u v x₀ y₀}) P₁ ∧
      Constructible (hyp O u v ∪ {F O u v x₀ y₀}) P₂ ∧ P₁ ≠ P₂ ∧
      touches (hyp O u v) (hypIn O u v) P₁ (F O u v x₀ y₀) (P₁ - F O u v x₀ y₀) ∧
      touches (hyp O u v) (hypIn O u v) P₂ (F O u v x₀ y₀) (P₂ - F O u v x₀ y₀) ∧
      P₁ ∉ L O (F O u v x₀ y₀ - O) ∧ P₂ ∉ L O (F O u v x₀ y₀ - O) ∧
      ∃ X ∈ openSegment ℝ P₁ P₂, X ∈ L O (F O u v x₀ y₀ - O)

/-- apollonius-conics-books-i-iv-ii-50 (II.50): "To draw a straight line touching a given section of a cone which
makes with the axis, towards the same parts as the section, an angle equal to a given acute angle." (Principal
frame; the angle at the meeting point `Z` with the axis is taken between the ray to the point of contact and the
axis ray towards the section: `+v` for the parabola, `+u` for the hyperbola, towards the centre for the ellipse. For
the hyperbola the text adds the condition that the given angle exceed half the angle of the asymptotes.) -/
def c16 : Prop :=
  ∀ O u v : Pt, Fr u v → inner ℝ u v = 0 → ∀ A₁ B₁ C₁ : Pt, 0 < ∠ A₁ B₁ C₁ → ∠ A₁ B₁ C₁ < π / 2 →
    (∃ X Y, Constructible (para O u v ∪ {A₁, B₁, C₁}) X ∧ Constructible (para O u v ∪ {A₁, B₁, C₁}) Y ∧
      X ≠ Y ∧ ∃ P Z, touches (para O u v) (paraIn O u v) P X (Y - X) ∧ Z ∈ L X (Y - X) ∧ Z ∈ L O v ∧
        Z ≠ P ∧ ∠ P Z (Z + v) = ∠ A₁ B₁ C₁) ∧
    (∠ (O + u + v) O (O + u) < ∠ A₁ B₁ C₁ →
      ∃ X Y, Constructible (hypP O u v ∪ {A₁, B₁, C₁}) X ∧ Constructible (hypP O u v ∪ {A₁, B₁, C₁}) Y ∧
        X ≠ Y ∧ ∃ P Z, touches (hypP O u v) (hypPIn O u v) P X (Y - X) ∧ Z ∈ L X (Y - X) ∧ Z ∈ L O u ∧
          Z ≠ P ∧ ∠ P Z (Z + u) = ∠ A₁ B₁ C₁) ∧
    (∃ X Y, Constructible (ell O u v ∪ {A₁, B₁, C₁}) X ∧ Constructible (ell O u v ∪ {A₁, B₁, C₁}) Y ∧
      X ≠ Y ∧ ∃ P Z, touches (ell O u v) (ellIn O u v) P X (Y - X) ∧ Z ∈ L X (Y - X) ∧ Z ∈ L O u ∧
        Z ≠ P ∧ Z ≠ O ∧ ∠ P Z O = ∠ A₁ B₁ C₁)

/-- apollonius-conics-books-i-iv-ii-51 (II.51): "To draw a straight line touching a given section of a cone which
contains with the diameter drawn through the point of contact an angle equal to a given acute angle" (the parabola
and the hyperbola). -/
def c17 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ A₁ B₁ C₁ : Pt, 0 < ∠ A₁ B₁ C₁ → ∠ A₁ B₁ C₁ < π / 2 →
    ∀ C W, (C = para O u v ∧ W = paraIn O u v) ∨ (C = hyp O u v ∧ W = hypIn O u v) →
      ∃ X Y, Constructible (C ∪ {A₁, B₁, C₁}) X ∧ Constructible (C ∪ {A₁, B₁, C₁}) Y ∧ X ≠ Y ∧
        ∃ P, touches C W P X (Y - X) ∧ ∃ w, diam C P w ∧
          ∃ Q ∈ L X (Y - X), ∃ R ∈ L P w, Q ≠ P ∧ R ≠ P ∧ ∠ Q P R = ∠ A₁ B₁ C₁

/-- apollonius-conics-books-i-iv-ii-52 (II.52): "If a straight line touches an ellipse, the angle which it makes
with the diameter drawn through the point of contact is not less than the angle adjacent to the angle contained by
the straight lines inflected to the middle of the section" (from the ends of the major axis to an end of the minor
axis). -/
def c18 : Prop :=
  ∀ O u v : Pt, Fr u v → inner ℝ u v = 0 → ‖v‖ < ‖u‖ → ∀ P τ w : Pt,
    touches (ell O u v) (ellIn O u v) P P τ → diam (ell O u v) P w →
    ∀ Q ∈ L P τ, ∀ R ∈ L P w, Q ≠ P → R ≠ P → π - ∠ (O - u) (O + v) (O + u) ≤ ∠ Q P R

/-- apollonius-conics-books-i-iv-ii-53 (II.53): "To draw a straight line touching a given ellipse which makes with
the diameter drawn through the point of contact an angle equal to a given acute angle; the given acute angle must
then not be less than the angle adjacent to the angle contained by the lines inflected to the middle of the
section." Both the necessity of the limit (every such tangent makes an angle not less than it) and the
construction under it. -/
def c19 : Prop :=
  ∀ O u v : Pt, Fr u v → inner ℝ u v = 0 → ‖v‖ < ‖u‖ → ∀ A₁ B₁ C₁ : Pt, 0 < ∠ A₁ B₁ C₁ → ∠ A₁ B₁ C₁ < π / 2 →
    (∀ P τ w : Pt, touches (ell O u v) (ellIn O u v) P P τ → diam (ell O u v) P w →
      ∀ Q ∈ L P τ, ∀ R ∈ L P w, Q ≠ P → R ≠ P → ∠ Q P R = ∠ A₁ B₁ C₁ →
        π - ∠ (O - u) (O + v) (O + u) ≤ ∠ A₁ B₁ C₁) ∧
    (π - ∠ (O - u) (O + v) (O + u) ≤ ∠ A₁ B₁ C₁ →
    ∃ X Y, Constructible (ell O u v ∪ {A₁, B₁, C₁}) X ∧ Constructible (ell O u v ∪ {A₁, B₁, C₁}) Y ∧
      X ≠ Y ∧ ∃ P, touches (ell O u v) (ellIn O u v) P X (Y - X) ∧ ∃ w, diam (ell O u v) P w ∧
        ∃ Q ∈ L X (Y - X), ∃ R ∈ L P w, Q ≠ P ∧ R ≠ P ∧ ∠ Q P R = ∠ A₁ B₁ C₁)

/-! ### Book III -/

/-- apollonius-conics-books-i-iv-iii-1 (III.1): "If straight lines touching a section of a cone or the
circumference of a circle meet one another, and diameters are drawn through the points of contact meeting the
tangents, the vertically opposite triangles so formed will be equal." (Tangents `AE`, `BE` at `A`, `B`; the
diameter through `B` meets the tangent at `A` in `Γ`, the diameter through `A` meets the tangent at `B` in `Δ`;
`AΔE = EBΓ`.) -/
def c20 : Prop :=
  ∀ C W : Set Pt, Section C W → ∀ A B τA τB wA wB E Γ Δ : Pt, A ≠ B →
    touches C W A A τA → touches C W B B τB → diam C A wA → diam C B wB →
    E ∈ L A τA → E ∈ L B τB → Γ ∈ L A τA → Γ ∈ L B wB → Δ ∈ L B τB → Δ ∈ L A wA →
    area (convexHull ℝ {A, Δ, E}) = area (convexHull ℝ {E, B, Γ})

/-- apollonius-conics-books-i-iv-iii-2 (III.2): "The same being supposed, if some point is taken on the section or
the circumference of the circle, and through it straight lines are drawn parallel to the tangents as far as the
diameters, the quadrilateral formed on one of the tangents and one of the diameters will be equal to the triangle
formed on the same tangent and the other diameter." (Through `H` the parallel to the tangent at `B` meets the
tangent at `A` in `I` and the diameter through `A` in `M`; the parallel to the tangent at `A` meets the diameter
through `B` in `Λ`; `AIM = ΓΛHI`.) -/
def c21 : Prop :=
  ∀ C W : Set Pt, Section C W → ∀ A B τA τB wA wB E Γ H I M Λ : Pt, A ≠ B →
    touches C W A A τA → touches C W B B τB → diam C A wA → diam C B wB →
    E ∈ L A τA → E ∈ L B τB → Γ ∈ L A τA → Γ ∈ L B wB → H ∈ C →
    I ∈ L H τB → I ∈ L A τA → M ∈ L H τB → M ∈ L A wA → Λ ∈ L H τA → Λ ∈ L B wB → ConvQuad Γ Λ H I →
    area (convexHull ℝ {A, I, M}) = area (convexHull ℝ {Γ, Λ, H, I})

/-- apollonius-conics-books-i-iv-iii-3 (III.3): "The same being supposed, if two points are taken on the section or
the circumference, and through them straight lines are drawn parallel to the tangents as far as the diameters, the
quadrilaterals formed by the lines so drawn and standing on the diameters will be equal to one another." (For
points `Z`, `H`: `X` is the meeting of the parallel through `Z` to the tangent at `A` with the parallel through `H`
to the tangent at `B`; the quadrilateral on the diameter through `A` cut off by the parallels through `Z` equals
the one on the diameter through `B` cut off by the parallels through `H`; exchanging `Z` and `H` gives the other
pair.) -/
def c22 : Prop :=
  ∀ C W : Set Pt, Section C W → ∀ A B τA τB wA wB E Z H X P₁ P₂ Q₁ Q₂ : Pt, A ≠ B →
    touches C W A A τA → touches C W B B τB → diam C A wA → diam C B wB →
    E ∈ L A τA → E ∈ L B τB → Z ∈ C → H ∈ C →
    X ∈ L Z τA → X ∈ L H τB → P₁ ∈ L Z τB → P₁ ∈ L A wA → P₂ ∈ L H τB → P₂ ∈ L A wA →
    Q₁ ∈ L H τA → Q₁ ∈ L B wB → Q₂ ∈ L Z τA → Q₂ ∈ L B wB →
    ConvQuad P₁ Z X P₂ → ConvQuad Q₁ H X Q₂ →
    area (convexHull ℝ {P₁, Z, X, P₂}) = area (convexHull ℝ {Q₁, H, X, Q₂})

/-- apollonius-conics-books-i-iv-iii-4 (III.4): "If two straight lines touching the opposite sections meet one
another, and diameters are drawn through the points of contact meeting the tangents, the triangles at the tangents
will be equal." (Tangents `AΓ`, `BΓ`, centre `Δ = O`; the diameter through `A` meets the tangent at `B` in `Z`, the
one through `B` meets the tangent at `A` in `H`; `AHΔ = BZΔ` and `AΓZ = BΓH`.) -/
def c23 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ A ∈ hyp O u v, ∀ B ∈ oppB O u v, ∀ τ σ G wA wB dA dB Z H : Pt,
    touches (opp O u v) (oppIn O u v) A A τ → touches (opp O u v) (oppIn O u v) B B σ →
    G ∈ L A τ → G ∈ L B σ → transv (hyp O u v) (oppB O u v) A wA dA →
    transv (hyp O u v) (oppB O u v) B wB dB → Z ∈ L A wA → Z ∈ L B σ → H ∈ L B wB → H ∈ L A τ →
    area (convexHull ℝ {A, H, O}) = area (convexHull ℝ {B, Z, O}) ∧
      area (convexHull ℝ {A, G, Z}) = area (convexHull ℝ {B, G, H})

/-- apollonius-conics-books-i-iv-iii-5 (III.5): "If two straight lines touching the opposite sections meet one
another, and some point is taken on either section, and from it two straight lines are drawn, one parallel to a
tangent, the other parallel to the line joining the points of contact, the triangle made by them at the diameter
drawn through the point of meeting differs from the triangle cut off at the meeting point of the tangents by the
triangle cut off at the tangent and the diameter drawn through the point of contact." (Contacts `E`, `Z`, meeting
point `Δ`, centre `Γ = O`; through `H` the parallel to `EZ` meets `ΓΔ` in `Θ`, the tangent at `Z` in `K`, the
diameter through `Z` in `Λ`; the parallel to the tangent at `Z` meets `ΓΔ` in `M`; `HΘM = KΘΔ + KΛZ`.) -/
def c24 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ E ∈ hyp O u v, ∀ Z ∈ oppB O u v, ∀ τ σ D wZ dZ H Θ M K Λ : Pt,
    touches (opp O u v) (oppIn O u v) E E τ → touches (opp O u v) (oppIn O u v) Z Z σ →
    D ∈ L E τ → D ∈ L Z σ → transv (hyp O u v) (oppB O u v) Z wZ dZ → H ∈ opp O u v →
    Θ ∈ L H (Z - E) → Θ ∈ L O (D - O) → M ∈ L H σ → M ∈ L O (D - O) →
    K ∈ L H (Z - E) → K ∈ L Z σ → Λ ∈ L H (Z - E) → Λ ∈ L Z wZ →
    area (convexHull ℝ {H, Θ, M}) = area (convexHull ℝ {K, Θ, D}) + area (convexHull ℝ {K, Λ, Z})

/-- apollonius-conics-books-i-iv-iii-6 (III.6): "The same being supposed, if some point is taken on one of the
opposite sections, and from it straight lines are drawn parallel to the tangents, meeting both the tangents and
the diameters, the quadrilateral made by them on one of the tangents and one of the diameters will be equal to the
triangle made on the same tangent and the other diameter." (Tangents at `A`, `B` on one section meeting in `E`,
the point `H` on the opposite section; points as in III.2.) -/
def c25 : Prop :=
  ∀ O u v : Pt, Fr u v → ∀ A ∈ hyp O u v, ∀ B ∈ hyp O u v, ∀ τA τB wA wB dA dB E Γ I M Λ : Pt,
    ∀ H ∈ oppB O u v, A ≠ B →
    touches (opp O u v) (oppIn O u v) A A τA → touches (opp O u v) (oppIn O u v) B B τB →
    transv (hyp O u v) (oppB O u v) A wA dA → transv (hyp O u v) (oppB O u v) B wB dB →
    E ∈ L A τA → E ∈ L B τB → Γ ∈ L A τA → Γ ∈ L B wB →
    I ∈ L H τB → I ∈ L A τA → M ∈ L H τB → M ∈ L A wA → Λ ∈ L H τA → Λ ∈ L B wB → ConvQuad Γ Λ H I →
    area (convexHull ℝ {A, I, M}) = area (convexHull ℝ {Γ, Λ, H, I})

/-! ### Proofs -/

theorem c05_true : c05 := by
  intro O u v hf P Q R S K hP hQ hR hS _ _ hL _ _ hOP _ ⟨hK1, hK2⟩
  obtain ⟨f, g, fu, fv, gu, gv, hw⟩ := coords hf
  obtain ⟨a, a', ha, rfl⟩ := hP
  obtain ⟨b, b', hb, rfl⟩ := hQ
  obtain ⟨c, c', hc, rfl⟩ := hR
  obtain ⟨d, d', hd, rfl⟩ := hS
  have e1 := congrArg f (hK1.symm.trans hK2)
  have e2 := congrArg g (hK1.symm.trans hK2)
  r3u20a_cs at e1; r3u20a_cs at e2
  have E1 : a + b = c + d := by linarith
  have E2 : a' + b' = c' + d' := by linarith
  have hab : a * b * (a' + b') = a + b := by linear_combination b * ha + a * hb
  have hcd : c * d * (c' + d') = c + d := by linear_combination d * hc + c * hd
  by_cases h0 : a + b = 0
  · apply hOP
    have hm : a' + b' = 0 := by
      have : a' + b' = (a + b) * (a' * b') := by linear_combination (-b') * ha - a' * hb
      rw [this, h0, zero_mul]
    refine ⟨1 / 2, pt_eq hw ?_ ?_⟩ <;> r3u20a_cs <;> linarith
  · have hm : a' + b' ≠ 0 := by
      intro h; rw [h, mul_zero] at hab; exact h0 hab.symm
    have hk : a * b = c * d := by
      have : a * b * (a' + b') = c * d * (a' + b') := by rw [hab, E2, hcd, E1]
      exact mul_right_cancel₀ hm this
    have hq : (c - a) * (c - b) = 0 := by linear_combination (-c) * E1 + hk
    rcases mul_eq_zero.1 hq with h | h
    · obtain rfl : c = a := by linarith
      obtain rfl : d = b := by linarith
      obtain rfl : c' = a' := by linear_combination a' * hc - c' * ha
      obtain rfl : d' = b' := by linear_combination b' * hd - d' * hb
      exact hL rfl
    · obtain rfl : c = b := by linarith
      obtain rfl : d = a := by linarith
      obtain rfl : c' = b' := by linear_combination b' * hc - c' * hb
      obtain rfl : d' = a' := by linear_combination a' * hd - d' * ha
      exact hL (L_swap _ _).symm

theorem c06_true : c06 := by
  intro O u v hf P hP Q hQ R hR S hS K _ _ hOP _ ⟨hK1, hK2⟩
  obtain ⟨f, g, fu, fv, gu, gv, hw⟩ := coords hf
  obtain ⟨a, a', ⟨ha, ha0⟩, rfl⟩ := hP
  obtain ⟨b, b', ⟨hb, hb0⟩, rfl⟩ := hQ
  obtain ⟨c, c', ⟨hc, hc0⟩, rfl⟩ := hR
  obtain ⟨d, d', ⟨hd, hd0⟩, rfl⟩ := hS
  have e1 := congrArg f (hK1.symm.trans hK2)
  have e2 := congrArg g (hK1.symm.trans hK2)
  r3u20a_cs at e1; r3u20a_cs at e2
  have E1 : a + b = c + d := by linarith
  have E2 : a' + b' = c' + d' := by linarith
  have hab : a * b * (a' + b') = a + b := by linear_combination b * ha + a * hb
  have hcd : c * d * (c' + d') = -(c + d) := by linear_combination d * hc + c * hd
  by_cases h0 : a + b = 0
  · apply hOP
    have hm : a' + b' = 0 := by
      have : a' + b' = (a + b) * (a' * b') := by linear_combination (-b') * ha - a' * hb
      rw [this, h0, zero_mul]
    refine ⟨1 / 2, pt_eq hw ?_ ?_⟩ <;> r3u20a_cs <;> linarith
  · have hm : a' + b' ≠ 0 := by
      intro h; rw [h, mul_zero] at hab; exact h0 hab.symm
    have hk : (a * b + c * d) * (a' + b') = 0 := by linear_combination hab + hcd + (c * d) * E2 + E1
    have := (mul_eq_zero.1 hk).resolve_right hm
    nlinarith [mul_neg_of_pos_of_neg ha0 hb0, mul_neg_of_pos_of_neg hc0 hd0]

theorem c03_true : c03 := by
  intro O u v hf P hP Q hQ τ σ T hτ hσ hT1 hT2
  obtain ⟨f, g, fu, fv, gu, gv, hw⟩ := coords hf
  obtain ⟨a, a', ⟨ha, ha0⟩, rfl⟩ := hP
  obtain rfl : a' = a⁻¹ := eq_inv_of_mul_eq_one_right ha
  obtain ⟨b, b', ⟨hb, hb0⟩, rfl⟩ := hQ
  obtain rfl : b' = b⁻¹ := eq_inv_of_mul_eq_one_right hb
  have ha1 : a ≠ 0 := ha0.ne'
  have hb1 : b ≠ 0 := hb0.ne
  obtain ⟨hs, hx, hy⟩ := tangents_meet fu fv gu gv hw ha1 hb1 (by intro h; linarith) hτ hσ hT1 hT2
  refine ⟨?_, (a + b) ^ 2 / (4 * a * b), pt_eq hw ?_ ?_⟩
  · intro h; rw [h, sub_self, zero_mul] at hy; norm_num at hy
  · r3u20a_cs
    have key : (a + b) ^ 2 / (4 * a * b) * (f T - f O) = (a + b) / 2 := by
      calc (a + b) ^ 2 / (4 * a * b) * (f T - f O) = (a + b) / (4 * a * b) * ((f T - f O) * (a + b)) := by
            ring
        _ = (a + b) / 2 := by rw [hx]; field_simp; ring
    linear_combination -key
  · r3u20a_cs
    have key : (a + b) ^ 2 / (4 * a * b) * (g T - g O) = (a⁻¹ + b⁻¹) / 2 := by
      calc (a + b) ^ 2 / (4 * a * b) * (g T - g O) = (a + b) / (4 * a * b) * ((g T - g O) * (a + b)) := by
            ring
        _ = (a⁻¹ + b⁻¹) / 2 := by rw [hy]; field_simp; ring
    linear_combination -key

theorem c01_true : c01 := by
  intro O u v hf P hP Q hQ hO
  obtain ⟨f, g, fu, fv, gu, gv, hw⟩ := coords hf
  obtain ⟨a, a', ⟨ha, ha0⟩, rfl⟩ := hP
  obtain rfl : a' = a⁻¹ := eq_inv_of_mul_eq_one_right ha
  obtain ⟨b, b', ⟨hb, hb0⟩, rfl⟩ := hQ
  obtain rfl : b' = b⁻¹ := eq_inv_of_mul_eq_one_right hb
  have ha1 : a ≠ 0 := ha0.ne'
  have hb1 : b ≠ 0 := hb0.ne
  have hba : b - a ≠ 0 := by intro h; linarith
  have hk : a * b < 0 := mul_neg_of_pos_of_neg ha0 hb0
  have hMO : midpoint ℝ (F O u v a a⁻¹) (F O u v b b⁻¹) ≠ O := by
    intro h; have := mid_mem (F O u v a a⁻¹) (F O u v b b⁻¹); rw [h] at this; exact hO this
  have hs : a + b ≠ 0 := by
    intro hs; apply hMO
    obtain rfl : b = -a := by linarith
    apply pt_eq hw
    · r3u20a_cs; ring
    · r3u20a_cs; rw [inv_neg]; ring
  have k1 : (b⁻¹ - a⁻¹) * (a * b) = a - b := by field_simp; try ring
  have k2 : (a⁻¹ + b⁻¹) * (a * b) = a + b := by field_simp; try ring
  set t := √(-(a * b)) with ht_def
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have ht2 : t ^ 2 = -(a * b) := Real.sq_sqrt (by linarith)
  have ht1 : t ≠ 0 := ht.ne'
  refine ⟨hMO, ⟨sub_ne_zero.2 hMO, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  -- upright: not parallel
  · rintro ⟨c, hc⟩
    have e1 := congrArg f hc; have e2 := congrArg g hc
    r3u20a_cs at e1; r3u20a_cs at e2
    have E1 : b - a = c * ((a + b) / 2) := by linear_combination e1
    have E2 : b⁻¹ - a⁻¹ = c * ((a⁻¹ + b⁻¹) / 2) := by linear_combination e2
    have : a - b = b - a := by
      calc a - b = (b⁻¹ - a⁻¹) * (a * b) := k1.symm
        _ = c * ((a⁻¹ + b⁻¹) * (a * b)) / 2 := by rw [E2]; ring
        _ = b - a := by rw [k2, E1]; ring
    linarith
  -- upright: meets neither section
  · ext Y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨r, rfl⟩ hY
    obtain ⟨x, y, hxy, e⟩ : ∃ x y, x * y = 1 ∧
        O + r • (midpoint ℝ (F O u v a a⁻¹) (F O u v b b⁻¹) - O) = F O u v x y := by
      rcases hY with ⟨x, y, ⟨h, _⟩, e⟩ | ⟨x, y, ⟨h, _⟩, e⟩ <;> exact ⟨x, y, h, e⟩
    have e1 := congrArg f e; have e2 := congrArg g e
    r3u20a_cs at e1; r3u20a_cs at e2
    have X : x = r * ((a + b) / 2) := by linear_combination -e1
    have Y : y = r * ((a⁻¹ + b⁻¹) / 2) := by linear_combination -e2
    have : x * y * (a * b) = r ^ 2 * (a + b) ^ 2 / 4 := by
      rw [X, Y]; linear_combination (r ^ 2 * (a + b) / 4) * k2
    rw [hxy] at this
    have : 0 ≤ r ^ 2 * (a + b) ^ 2 / 4 := by positivity
    linarith
  -- upright: a line between the sections parallel to `PQ` exists
  · exact ⟨_, ⟨a, a⁻¹, ⟨ha, ha0⟩, rfl⟩, _, ⟨b, b⁻¹, ⟨hb, hb0⟩, rfl⟩, 1, (one_smul _ _).symm⟩
  -- upright: bisects them all
  · rintro P₁ ⟨p, p', ⟨hp, hp0⟩, rfl⟩ Q₁ ⟨q, q', ⟨hq, hq0⟩, rfl⟩ ⟨c, hc⟩
    obtain rfl : p' = p⁻¹ := eq_inv_of_mul_eq_one_right hp
    obtain rfl : q' = q⁻¹ := eq_inv_of_mul_eq_one_right hq
    have hp1 : p ≠ 0 := hp0.ne'
    have hq1 : q ≠ 0 := hq0.ne
    have e1 := congrArg f hc; have e2 := congrArg g hc
    r3u20a_cs at e1; r3u20a_cs at e2
    have E1 : q - p = c * (b - a) := by linear_combination e1
    have E2 : q⁻¹ - p⁻¹ = c * (b⁻¹ - a⁻¹) := by linear_combination e2
    have k3 : (q⁻¹ - p⁻¹) * (p * q) = p - q := by field_simp; try ring
    have hqp : q - p ≠ 0 := by intro h; linarith
    have hpq : p * q = a * b := by
      have : (q - p) * (a * b) = (q - p) * (p * q) := by
        calc (q - p) * (a * b) = -((q⁻¹ - p⁻¹) * (p * q)) * (a * b) := by rw [k3]; ring
          _ = -(c * ((b⁻¹ - a⁻¹) * (a * b))) * (p * q) := by rw [E2]; ring
          _ = (q - p) * (p * q) := by rw [k1, E1]; ring
      exact (mul_left_cancel₀ hqp this).symm
    refine ⟨(p + q) / (a + b), pt_eq hw ?_ ?_⟩
    · r3u20a_cs; field_simp; ring
    · r3u20a_cs
      have key : p⁻¹ + q⁻¹ = (p + q) / (a + b) * (a⁻¹ + b⁻¹) := by
        rw [show p⁻¹ + q⁻¹ = (p + q) / (p * q) by field_simp; try ring,
          show a⁻¹ + b⁻¹ = (a + b) / (a * b) by field_simp; try ring, hpq]
        field_simp
      linear_combination key / 2
  -- transverse: direction nonzero
  · intro h
    have := congrArg f (sub_eq_zero.1 h); r3u20a_cs at this
    exact hba (by linarith)
  -- transverse: not parallel
  · rintro ⟨c, hc⟩
    have e1 := congrArg f hc; have e2 := congrArg g hc
    r3u20a_cs at e1; r3u20a_cs at e2
    have E1 : (a + b) / 2 = c * (b - a) := by linear_combination e1
    have E2 : (a⁻¹ + b⁻¹) / 2 = c * (b⁻¹ - a⁻¹) := by linear_combination e2
    have : (a + b) / 2 = -((a + b) / 2) := by
      calc (a + b) / 2 = (a⁻¹ + b⁻¹) / 2 * (a * b) := by rw [← k2]; ring
        _ = c * ((b⁻¹ - a⁻¹) * (a * b)) := by rw [E2]; ring
        _ = -((a + b) / 2) := by rw [k1]; linear_combination E1
    exact hs (by linarith)
  -- transverse: meets the first section
  · refine ⟨O + (t / (b - a)) • (F O u v b b⁻¹ - F O u v a a⁻¹), ⟨_, rfl⟩, t, t⁻¹,
      ⟨mul_inv_cancel₀ ht1, ht⟩, pt_eq hw ?_ ?_⟩
    · r3u20a_cs; field_simp; ring
    · r3u20a_cs
      have key : t / (b - a) * (b⁻¹ - a⁻¹) = t⁻¹ := by
        rw [show b⁻¹ - a⁻¹ = -(b - a) / (a * b) by field_simp; try ring,
          show a * b = -t ^ 2 by linarith]
        field_simp
      linear_combination key
  -- transverse: meets the second section
  · refine ⟨O + (-t / (b - a)) • (F O u v b b⁻¹ - F O u v a a⁻¹), ⟨_, rfl⟩, -t, -t⁻¹,
      ⟨by field_simp, by linarith⟩, pt_eq hw ?_ ?_⟩
    · r3u20a_cs; field_simp; ring
    · r3u20a_cs
      have key : -t / (b - a) * (b⁻¹ - a⁻¹) = -t⁻¹ := by
        rw [show b⁻¹ - a⁻¹ = -(b - a) / (a * b) by field_simp; try ring,
          show a * b = -t ^ 2 by linarith]
        field_simp
      linear_combination key
  -- transverse: a chord of a section parallel to the upright diameter exists
  · refine ⟨F O u v (2 * t) (2 * t)⁻¹, F O u v (t / 2) (t / 2)⁻¹, Or.inl ⟨⟨2 * t, _, ⟨by field_simp, by positivity⟩, rfl⟩,
      ⟨t / 2, _, ⟨by field_simp, by positivity⟩, rfl⟩⟩, ?_, -3 * t / (a + b), ?_⟩
    · intro h; have := congrArg f h; r3u20a_cs at this; linarith
    · apply pt_eq hw
      · r3u20a_cs; field_simp; ring
      · r3u20a_cs
        have key : (t / 2)⁻¹ - (2 * t)⁻¹ = -3 * t / (a + b) * ((a⁻¹ + b⁻¹) / 2) := by
          rw [show a⁻¹ + b⁻¹ = (a + b) / (a * b) by field_simp; try ring, show a * b = -t ^ 2 by linarith]
          field_simp; ring
        linear_combination key
  -- transverse: bisects the chords of either section parallel to the upright diameter
  · rintro P₁ Q₁ hPQ hne ⟨c, hc⟩
    obtain ⟨p, q, hp1, hq1, rfl, rfl⟩ : ∃ p q : ℝ, p ≠ 0 ∧ q ≠ 0 ∧ P₁ = F O u v p p⁻¹ ∧ Q₁ = F O u v q q⁻¹ := by
      rcases hPQ with ⟨⟨p, p', ⟨hp, _⟩, rfl⟩, ⟨q, q', ⟨hq, _⟩, rfl⟩⟩ | ⟨⟨p, p', ⟨hp, _⟩, rfl⟩, ⟨q, q', ⟨hq, _⟩, rfl⟩⟩ <;>
      exact ⟨p, q, left_ne_zero_of_mul_eq_one hp, left_ne_zero_of_mul_eq_one hq,
        by rw [eq_inv_of_mul_eq_one_right hp], by rw [eq_inv_of_mul_eq_one_right hq]⟩
    have hqp : q - p ≠ 0 := by
      intro h; apply hne; obtain rfl : q = p := by linarith
      rfl
    have e1 := congrArg f hc; have e2 := congrArg g hc
    r3u20a_cs at e1; r3u20a_cs at e2
    have E1 : q - p = c * ((a + b) / 2) := by linear_combination e1
    have E2 : q⁻¹ - p⁻¹ = c * ((a⁻¹ + b⁻¹) / 2) := by linear_combination e2
    have k3 : (q⁻¹ - p⁻¹) * (p * q) = p - q := by field_simp; try ring
    have hpq : p * q = -(a * b) := by
      have : (q - p) * (-(a * b)) = (q - p) * (p * q) := by
        calc (q - p) * (-(a * b)) = ((q⁻¹ - p⁻¹) * (p * q)) * (a * b) := by rw [k3]; ring
          _ = c * ((a⁻¹ + b⁻¹) * (a * b)) / 2 * (p * q) := by rw [E2]; ring
          _ = (q - p) * (p * q) := by rw [k2, E1]; ring
      exact (mul_left_cancel₀ hqp this).symm
    refine ⟨(p + q) / (2 * (b - a)), pt_eq hw ?_ ?_⟩
    · r3u20a_cs; field_simp; ring
    · r3u20a_cs
      have key : (p⁻¹ + q⁻¹) / 2 = (p + q) / (2 * (b - a)) * (b⁻¹ - a⁻¹) := by
        rw [show p⁻¹ + q⁻¹ = (p + q) / (p * q) by field_simp; try ring,
          show b⁻¹ - a⁻¹ = -(b - a) / (a * b) by field_simp; try ring, hpq]
        field_simp; try ring
      linear_combination key

private theorem c07_old : ∀ O u v : Pt, Fr u v → ∀ P ∈ hyp O u v, ∀ Q ∈ hyp O u v, P ≠ Q →
    midpoint ℝ P Q ≠ O ∧ transv (hyp O u v) (oppB O u v) O (midpoint ℝ P Q - O) (Q - P) ∧
      transv (conjA O u v) (conjB O u v) O (Q - P) (midpoint ℝ P Q - O) := by
  intro O u v hf P hP Q hQ hPQ
  obtain ⟨f, g, fu, fv, gu, gv, hw⟩ := coords hf
  obtain ⟨a, a', ⟨ha, ha0⟩, rfl⟩ := hP
  obtain rfl : a' = a⁻¹ := eq_inv_of_mul_eq_one_right ha
  obtain ⟨b, b', ⟨hb, hb0⟩, rfl⟩ := hQ
  obtain rfl : b' = b⁻¹ := eq_inv_of_mul_eq_one_right hb
  have ha1 : a ≠ 0 := ha0.ne'
  have hb1 : b ≠ 0 := hb0.ne'
  have hba : b - a ≠ 0 := by
    intro h; apply hPQ; obtain rfl : b = a := by linarith
    rfl
  have hs : a + b ≠ 0 := by intro h; linarith
  have hk : 0 < a * b := mul_pos ha0 hb0
  have hMO : midpoint ℝ (F O u v a a⁻¹) (F O u v b b⁻¹) ≠ O := by
    intro h; have := congrArg f h; r3u20a_cs at this; linarith
  have k1 : (b⁻¹ - a⁻¹) * (a * b) = a - b := by field_simp; try ring
  have k2 : (a⁻¹ + b⁻¹) * (a * b) = a + b := by field_simp; try ring
  set t := √(a * b) with ht_def
  have ht : 0 < t := Real.sqrt_pos.2 hk
  have ht2 : t ^ 2 = a * b := Real.sq_sqrt hk.le
  have ht1 : t ≠ 0 := ht.ne'
  refine ⟨hMO, ⟨sub_ne_zero.2 hMO, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨c, hc⟩
    have e1 := congrArg f hc; have e2 := congrArg g hc
    r3u20a_cs at e1; r3u20a_cs at e2
    have E1 : b - a = c * ((a + b) / 2) := by linear_combination e1
    have E2 : b⁻¹ - a⁻¹ = c * ((a⁻¹ + b⁻¹) / 2) := by linear_combination e2
    have : a - b = b - a := by
      calc a - b = (b⁻¹ - a⁻¹) * (a * b) := k1.symm
        _ = c * ((a⁻¹ + b⁻¹) * (a * b)) / 2 := by rw [E2]; ring
        _ = b - a := by rw [k2, E1]; ring
    exact hba (by linarith)
  · refine ⟨O + (2 * t / (a + b)) • (midpoint ℝ (F O u v a a⁻¹) (F O u v b b⁻¹) - O), ⟨_, rfl⟩, t, t⁻¹,
      ⟨mul_inv_cancel₀ ht1, ht⟩, pt_eq hw ?_ ?_⟩
    · r3u20a_cs; field_simp; ring
    · r3u20a_cs
      have key : 2 * t / (a + b) * ((a⁻¹ + b⁻¹) / 2) = t⁻¹ := by
        rw [show a⁻¹ + b⁻¹ = (a + b) / (a * b) by field_simp; try ring, ← ht2]
        field_simp; try ring
      linear_combination key
  · refine ⟨O + (-2 * t / (a + b)) • (midpoint ℝ (F O u v a a⁻¹) (F O u v b b⁻¹) - O), ⟨_, rfl⟩, -t, -t⁻¹,
      ⟨by field_simp, by linarith⟩, pt_eq hw ?_ ?_⟩
    · r3u20a_cs; field_simp; ring
    · r3u20a_cs
      have key : -2 * t / (a + b) * ((a⁻¹ + b⁻¹) / 2) = -t⁻¹ := by
        rw [show a⁻¹ + b⁻¹ = (a + b) / (a * b) by field_simp; try ring, ← ht2]
        field_simp; try ring
      linear_combination key
  · exact ⟨_, _, Or.inl ⟨⟨a, a⁻¹, ⟨ha, ha0⟩, rfl⟩, ⟨b, b⁻¹, ⟨hb, hb0⟩, rfl⟩⟩, hPQ, 1, (one_smul _ _).symm⟩
  · rintro P₁ Q₁ hPQ' hne ⟨c, hc⟩
    obtain ⟨p, q, hp1, hq1, rfl, rfl⟩ : ∃ p q : ℝ, p ≠ 0 ∧ q ≠ 0 ∧ P₁ = F O u v p p⁻¹ ∧ Q₁ = F O u v q q⁻¹ := by
      rcases hPQ' with ⟨⟨p, p', ⟨hp, _⟩, rfl⟩, ⟨q, q', ⟨hq, _⟩, rfl⟩⟩ | ⟨⟨p, p', ⟨hp, _⟩, rfl⟩, ⟨q, q', ⟨hq, _⟩, rfl⟩⟩ <;>
      exact ⟨p, q, left_ne_zero_of_mul_eq_one hp, left_ne_zero_of_mul_eq_one hq,
        by rw [eq_inv_of_mul_eq_one_right hp], by rw [eq_inv_of_mul_eq_one_right hq]⟩
    have hqp : q - p ≠ 0 := by
      intro h; apply hne; obtain rfl : q = p := by linarith
      rfl
    have e1 := congrArg f hc; have e2 := congrArg g hc
    r3u20a_cs at e1; r3u20a_cs at e2
    have E1 : q - p = c * (b - a) := by linear_combination e1
    have E2 : q⁻¹ - p⁻¹ = c * (b⁻¹ - a⁻¹) := by linear_combination e2
    have k3 : (q⁻¹ - p⁻¹) * (p * q) = p - q := by field_simp; try ring
    have hpq : p * q = a * b := by
      have : (q - p) * (a * b) = (q - p) * (p * q) := by
        calc (q - p) * (a * b) = -((q⁻¹ - p⁻¹) * (p * q)) * (a * b) := by rw [k3]; ring
          _ = -(c * ((b⁻¹ - a⁻¹) * (a * b))) * (p * q) := by rw [E2]; ring
          _ = (q - p) * (p * q) := by rw [k1, E1]; ring
      exact (mul_left_cancel₀ hqp this).symm
    refine ⟨(p + q) / (a + b), pt_eq hw ?_ ?_⟩
    · r3u20a_cs; field_simp; ring
    · r3u20a_cs
      have key : p⁻¹ + q⁻¹ = (p + q) / (a + b) * (a⁻¹ + b⁻¹) := by
        rw [show p⁻¹ + q⁻¹ = (p + q) / (p * q) by field_simp; try ring,
          show a⁻¹ + b⁻¹ = (a + b) / (a * b) by field_simp; try ring, hpq]
        field_simp
      linear_combination key / 2
  · intro h
    have := congrArg f (sub_eq_zero.1 h); r3u20a_cs at this
    exact hba (by linarith)
  · rintro ⟨c, hc⟩
    have e1 := congrArg f hc; have e2 := congrArg g hc
    r3u20a_cs at e1; r3u20a_cs at e2
    have E1 : (a + b) / 2 = c * (b - a) := by linear_combination e1
    have E2 : (a⁻¹ + b⁻¹) / 2 = c * (b⁻¹ - a⁻¹) := by linear_combination e2
    have : (a + b) / 2 = -((a + b) / 2) := by
      calc (a + b) / 2 = (a⁻¹ + b⁻¹) / 2 * (a * b) := by rw [← k2]; ring
        _ = c * ((b⁻¹ - a⁻¹) * (a * b)) := by rw [E2]; ring
        _ = -((a + b) / 2) := by rw [k1]; linear_combination E1
    exact hs (by linarith)
  · refine ⟨O + (t / (b - a)) • (F O u v b b⁻¹ - F O u v a a⁻¹), ⟨_, rfl⟩, t, -t⁻¹,
      ⟨by field_simp, ht⟩, pt_eq hw ?_ ?_⟩
    · r3u20a_cs; field_simp; ring
    · r3u20a_cs
      have key : t / (b - a) * (b⁻¹ - a⁻¹) = -t⁻¹ := by
        rw [show b⁻¹ - a⁻¹ = -(b - a) / (a * b) by field_simp; try ring, ← ht2]
        field_simp; try ring
      linear_combination key
  · refine ⟨O + (-t / (b - a)) • (F O u v b b⁻¹ - F O u v a a⁻¹), ⟨_, rfl⟩, -t, t⁻¹,
      ⟨by field_simp, by linarith⟩, pt_eq hw ?_ ?_⟩
    · r3u20a_cs; field_simp; ring
    · r3u20a_cs
      have key : -t / (b - a) * (b⁻¹ - a⁻¹) = t⁻¹ := by
        rw [show b⁻¹ - a⁻¹ = -(b - a) / (a * b) by field_simp; try ring, ← ht2]
        field_simp; try ring
      linear_combination key
  · refine ⟨F O u v (2 * t) (-(2 * t)⁻¹), F O u v (t / 2) (-(t / 2)⁻¹),
      Or.inl ⟨⟨2 * t, _, ⟨by field_simp, by positivity⟩, rfl⟩, ⟨t / 2, _, ⟨by field_simp, by positivity⟩, rfl⟩⟩,
      ?_, -3 * t / (a + b), ?_⟩
    · intro h; have := congrArg f h; r3u20a_cs at this; linarith
    · apply pt_eq hw
      · r3u20a_cs; field_simp; ring
      · r3u20a_cs
        have key : -(t / 2)⁻¹ - -(2 * t)⁻¹ = -3 * t / (a + b) * ((a⁻¹ + b⁻¹) / 2) := by
          rw [show a⁻¹ + b⁻¹ = (a + b) / (a * b) by field_simp; try ring, ← ht2]
          field_simp; ring
        linear_combination key
  · rintro P₁ Q₁ hPQ' hne ⟨c, hc⟩
    obtain ⟨p, q, hp1, hq1, rfl, rfl⟩ :
        ∃ p q : ℝ, p ≠ 0 ∧ q ≠ 0 ∧ P₁ = F O u v p (-p⁻¹) ∧ Q₁ = F O u v q (-q⁻¹) := by
      rcases hPQ' with ⟨⟨p, p', ⟨hp, _⟩, rfl⟩, ⟨q, q', ⟨hq, _⟩, rfl⟩⟩ | ⟨⟨p, p', ⟨hp, _⟩, rfl⟩, ⟨q, q', ⟨hq, _⟩, rfl⟩⟩ <;>
      · have hp1 : p ≠ 0 := by rintro rfl; simp at hp
        have hq1 : q ≠ 0 := by rintro rfl; simp at hq
        refine ⟨p, q, hp1, hq1, ?_, ?_⟩
        · congr 1; field_simp; linear_combination hp
        · congr 1; field_simp; linear_combination hq
    have hqp : q - p ≠ 0 := by
      intro h; apply hne; obtain rfl : q = p := by linarith
      rfl
    have e1 := congrArg f hc; have e2 := congrArg g hc
    r3u20a_cs at e1; r3u20a_cs at e2
    have E1 : q - p = c * ((a + b) / 2) := by linear_combination e1
    have E2 : p⁻¹ - q⁻¹ = c * ((a⁻¹ + b⁻¹) / 2) := by linear_combination e2
    have k3 : (p⁻¹ - q⁻¹) * (p * q) = q - p := by field_simp; try ring
    have hpq : p * q = a * b := by
      have : (q - p) * (a * b) = (q - p) * (p * q) := by
        calc (q - p) * (a * b) = ((p⁻¹ - q⁻¹) * (p * q)) * (a * b) := by rw [k3]
          _ = c * ((a⁻¹ + b⁻¹) * (a * b)) / 2 * (p * q) := by rw [E2]; ring
          _ = (q - p) * (p * q) := by rw [k2, E1]; ring
      exact (mul_left_cancel₀ hqp this).symm
    refine ⟨(p + q) / (2 * (b - a)), pt_eq hw ?_ ?_⟩
    · r3u20a_cs; field_simp; ring
    · r3u20a_cs
      have key : (-p⁻¹ + -q⁻¹) / 2 = (p + q) / (2 * (b - a)) * (b⁻¹ - a⁻¹) := by
        rw [show -p⁻¹ + -q⁻¹ = -(p + q) / (p * q) by field_simp; try ring,
          show b⁻¹ - a⁻¹ = -(b - a) / (a * b) by field_simp; try ring, hpq]
        field_simp; try ring
      linear_combination key

private lemma upright_dir' {A B : Set Pt} {X w d d' : Pt} (h : upright A B X w d) (c : ℝ) (hc : c ≠ 0)
    (hd : d' = c • d) : upright A B X w d' := by
  obtain ⟨h1, h2, h3, ⟨P, hP, Q, hQ, k, hk⟩, h5⟩ := h
  refine ⟨h1, ?_, h3, ⟨P, hP, Q, hQ, k / c, ?_⟩, ?_⟩
  · rintro ⟨m, hm⟩; apply h2; refine ⟨m / c, ?_⟩
    rw [hd] at hm; rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← hm, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rw [hk, hd, smul_smul, div_mul_cancel₀ _ hc]
  · rintro P' hP' Q' hQ' ⟨m, hm⟩; exact h5 P' hP' Q' hQ' ⟨m * c, by rw [hm, hd, smul_smul]⟩

private lemma fr_neg' {u v : Pt} (hf : Fr u v) : Fr u (-v) := by
  unfold Fr at *
  rw [LinearIndependent.pair_iff] at *
  intro s t h
  have := hf s (-t) (by rw [neg_smul, ← smul_neg]; exact h)
  exact ⟨this.1, by linarith [this.2]⟩

private lemma hyp_neg' (O u v : Pt) : hyp O u (-v) = conjA O u v := by
  ext X; constructor
  · rintro ⟨x, y, ⟨h1, h2⟩, rfl⟩
    exact ⟨x, -y, ⟨by rw [mul_neg, h1], h2⟩, by simp only [F]; module⟩
  · rintro ⟨x, y, ⟨h1, h2⟩, rfl⟩
    exact ⟨x, -y, ⟨by rw [mul_neg, h1, neg_neg], h2⟩, by simp only [F]; module⟩

private lemma oppB_neg' (O u v : Pt) : oppB O u (-v) = conjB O u v := by
  ext X; constructor
  · rintro ⟨x, y, ⟨h1, h2⟩, rfl⟩
    exact ⟨x, -y, ⟨by rw [mul_neg, h1], h2⟩, by simp only [F]; module⟩
  · rintro ⟨x, y, ⟨h1, h2⟩, rfl⟩
    exact ⟨x, -y, ⟨by rw [mul_neg, h1, neg_neg], h2⟩, by simp only [F]; module⟩

theorem c07_true : c07 := by
  intro O u v hf P hP Q hQ hPQ
  obtain ⟨hMO, h1, h2⟩ := c07_old O u v hf P hP Q hQ hPQ
  refine ⟨hMO, h1, ?_, h2, ?_⟩ <;> clear h1 h2
  all_goals
    obtain ⟨f, g, fu, fv, gu, gv, hw⟩ := coords hf
    obtain ⟨a, a', ⟨ha, ha0⟩, rfl⟩ := hP
    obtain rfl : a' = a⁻¹ := eq_inv_of_mul_eq_one_right ha
    obtain ⟨b, b', ⟨hb, hb0⟩, rfl⟩ := hQ
    obtain rfl : b' = b⁻¹ := eq_inv_of_mul_eq_one_right hb
    have hab : 0 < a * b := mul_pos ha0 hb0
    obtain ⟨p, q, hp, hq, hpq, hs⟩ : ∃ p q : ℝ, 0 < p ∧ q < 0 ∧ p * q = -(a * b) ∧ p + q ≠ 0 := by
      refine ⟨a + b, -(a * b) / (a + b), by positivity, div_neg_of_neg_of_pos (by linarith) (by positivity),
        by field_simp, ?_⟩
      intro h
      have : (a + b) * ((a + b) + -(a * b) / (a + b)) = (a + b) ^ 2 - a * b := by field_simp; ring
      rw [h, mul_zero] at this; nlinarith
    have hp1 : p ≠ 0 := hp.ne'
    have hq1 : q ≠ 0 := hq.ne
    have hqp : q - p ≠ 0 := by intro h; linarith
    have i1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp1
    have i2 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq1
    have hinv : p⁻¹ + q⁻¹ = -(p + q) / (a * b) := by
      rw [inv_add_inv hp1 hq1, hpq, div_neg, neg_div]
    have hinv2 : q⁻¹ - p⁻¹ = (q - p) / (a * b) := by
      rw [inv_sub_inv hq1 hp1, mul_comm, hpq, div_neg, ← neg_div, neg_sub]
    have hainv : a⁻¹ + b⁻¹ = (a + b) / (a * b) := inv_add_inv ha0.ne' hb0.ne'
    have hbinv : b⁻¹ - a⁻¹ = (a - b) / (b * a) := inv_sub_inv hb0.ne' ha0.ne'
    have hab0 : a * b ≠ 0 := hab.ne'
    have hs2 : a + b ≠ 0 := by positivity
  -- the line through the centre parallel to the cut line bisects the lines between `hyp` and `oppB`
  · have hO' : O ∉ L (F O u v p p⁻¹) (F O u v q q⁻¹ - F O u v p p⁻¹) := by
      rintro ⟨r, hr⟩
      have e1 := congrArg f hr; have e2 := congrArg g hr
      r3u20a_cs at e1; r3u20a_cs at e2
      have E1 : p + r * (q - p) = 0 := by linear_combination -e1
      have E2 : p⁻¹ + r * (q⁻¹ - p⁻¹) = 0 := by linear_combination -e2
      exact hs (by linear_combination E1 + p * q * E2 + (r * q - q) * i1 - r * p * i2)
    obtain ⟨-, hup, -⟩ := c01_true O u v hf _ ⟨p, p⁻¹, ⟨i1, hp⟩, rfl⟩ _ ⟨q, q⁻¹, ⟨i2, hq⟩, rfl⟩ hO'
    refine upright_dir' (upright_congr hup ⟨0, by simp⟩ (2 * (b - a) / (p + q)) ?_ ?_) ((a + b) / (2 * (q - p)))
      ?_ ?_
    · have : b - a ≠ 0 := by
        intro h; apply hPQ; obtain rfl : b = a := by linarith
        rfl
      exact div_ne_zero (mul_ne_zero two_ne_zero this) hs
    · apply pt_eq hw
      · r3u20a_cs
        have key : b - a = 2 * (b - a) / (p + q) * ((p + q) / 2) := by field_simp
        linear_combination key
      · r3u20a_cs
        have key : b⁻¹ - a⁻¹ = 2 * (b - a) / (p + q) * ((p⁻¹ + q⁻¹) / 2) := by
          rw [hinv, hbinv]; field_simp; ring
        linear_combination key
    · exact div_ne_zero hs2 (mul_ne_zero two_ne_zero hqp)
    · apply pt_eq hw
      · r3u20a_cs
        have key : (a + b) / 2 = (a + b) / (2 * (q - p)) * (q - p) := by field_simp
        linear_combination key
      · r3u20a_cs
        have key : (a⁻¹ + b⁻¹) / 2 = (a + b) / (2 * (q - p)) * (q⁻¹ - p⁻¹) := by
          rw [hinv2, hainv]; field_simp
        linear_combination key
  -- the line through the centre and the midpoint bisects the lines between `conjA` and `conjB`
  · have hO' : O ∉ L (F O u v p (-p⁻¹)) (F O u v q (-q⁻¹) - F O u v p (-p⁻¹)) := by
      rintro ⟨r, hr⟩
      have e1 := congrArg f hr; have e2 := congrArg g hr
      r3u20a_cs at e1; r3u20a_cs at e2
      have E1 : p + r * (q - p) = 0 := by linear_combination -e1
      have E2 : p⁻¹ + r * (q⁻¹ - p⁻¹) = 0 := by linear_combination e2
      exact hs (by linear_combination E1 + p * q * E2 + (r * q - q) * i1 - r * p * i2)
    have hP'' : F O u v p (-p⁻¹) ∈ hyp O u (-v) := ⟨p, p⁻¹, ⟨i1, hp⟩, by simp only [F]; module⟩
    have hQ'' : F O u v q (-q⁻¹) ∈ oppB O u (-v) := ⟨q, q⁻¹, ⟨i2, hq⟩, by simp only [F]; module⟩
    obtain ⟨-, hup, -⟩ := c01_true O u (-v) (fr_neg' hf) _ hP'' _ hQ'' hO'
    rw [hyp_neg', oppB_neg'] at hup
    refine upright_dir' (upright_congr hup ⟨0, by simp⟩ ((a + b) / (p + q)) ?_ ?_) ((b - a) / (q - p)) ?_ ?_
    · exact div_ne_zero hs2 hs
    · apply pt_eq hw
      · r3u20a_cs
        have key : (a + b) / 2 = (a + b) / (p + q) * ((p + q) / 2) := by field_simp
        linear_combination key
      · r3u20a_cs
        have key : (a⁻¹ + b⁻¹) / 2 = (a + b) / (p + q) * ((-p⁻¹ + -q⁻¹) / 2) := by
          rw [← neg_add, hinv, hainv]; field_simp
        linear_combination key
    · have : b - a ≠ 0 := by
        intro h; apply hPQ; obtain rfl : b = a := by linarith
        rfl
      exact div_ne_zero this hqp
    · apply pt_eq hw
      · r3u20a_cs
        have key : b - a = (b - a) / (q - p) * (q - p) := by field_simp
        linear_combination key
      · r3u20a_cs
        have key : b⁻¹ - a⁻¹ = (b - a) / (q - p) * (-q⁻¹ - -p⁻¹) := by
          rw [show -q⁻¹ - -p⁻¹ = -(q⁻¹ - p⁻¹) by ring, hinv2, hbinv]; field_simp; ring
        linear_combination key

theorem c02_true : c02 := by
  intro O u v hf P hP Q hQ τ σ T hτ hσ hT1 hT2
  have hP' := hP; have hQ' := hQ
  obtain ⟨f, g, fu, fv, gu, gv, hw⟩ := coords hf
  obtain ⟨a, a', ⟨ha, ha0⟩, rfl⟩ := hP
  obtain rfl : a' = a⁻¹ := eq_inv_of_mul_eq_one_right ha
  obtain ⟨b, b', ⟨hb, hb0⟩, rfl⟩ := hQ
  obtain rfl : b' = b⁻¹ := eq_inv_of_mul_eq_one_right hb
  have ha1 : a ≠ 0 := ha0.ne'
  have hb1 : b ≠ 0 := hb0.ne
  have hk : a * b < 0 := mul_neg_of_pos_of_neg ha0 hb0
  obtain ⟨hs, hx, hy⟩ := tangents_meet fu fv gu gv hw ha1 hb1 (by intro h; linarith) hτ hσ hT1 hT2
  have k1 : (b⁻¹ - a⁻¹) * (a * b) = a - b := by field_simp; try ring
  have hO : O ∉ L (F O u v a a⁻¹) (F O u v b b⁻¹ - F O u v a a⁻¹) := by
    rintro ⟨r, hr⟩
    have e1 := congrArg f hr; have e2 := congrArg g hr
    r3u20a_cs at e1; r3u20a_cs at e2
    apply hs
    linear_combination -e1 - (a * b) * e2 - b * ha - r * k1
  obtain ⟨hMO, hup, htr⟩ := c01_true O u v hf _ hP' _ hQ' hO
  set M := midpoint ℝ (F O u v a a⁻¹) (F O u v b b⁻¹) with hM
  set lam := 4 * a * b / (a + b) ^ 2 with hlam
  have hfT : f T - f O = 2 * a * b / (a + b) := by rw [eq_div_iff hs]; linear_combination hx
  have hgT : g T - g O = 2 / (a + b) := by rw [eq_div_iff hs]; linear_combination hy
  have hTL : T = O + lam • (M - O) := by
    apply pt_eq hw
    · rw [hM]; r3u20a_cs
      have : lam * ((f O + a + (f O + b)) / 2 - f O) = f T - f O := by
        rw [hfT, hlam]; field_simp; ring
      linear_combination -this
    · rw [hM]; r3u20a_cs
      have : lam * ((g O + a⁻¹ + (g O + b⁻¹)) / 2 - g O) = g T - g O := by
        rw [hgT, hlam]; field_simp; ring
      linear_combination -this
  have hlam0 : lam < 0 := by
    rw [hlam]; apply div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hmu : (1 - lam) ≠ 0 := by intro h; linarith
  have hMT : M - T = (1 - lam) • (M - O) := by rw [hTL]; module
  refine ⟨?_, upright_congr hup ⟨lam, hTL⟩ (1 - lam) hmu hMT, transv_dir htr (1 - lam) hmu hMT⟩
  intro h
  have : (1 - lam) • (M - O) = 0 := by rw [← hMT, h, sub_self]
  exact hMO (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hmu))

theorem c04_true : c04 := by
  intro O u v hf P hP Q hQ τ σ T hτ hσ hT1 hT2 R hR hRL
  obtain ⟨f, g, fu, fv, gu, gv, hw⟩ := coords hf
  obtain ⟨a, a', ⟨ha, ha0⟩, rfl⟩ := hP
  obtain rfl : a' = a⁻¹ := eq_inv_of_mul_eq_one_right ha
  obtain ⟨b, b', ⟨hb, hb0⟩, rfl⟩ := hQ
  obtain rfl : b' = b⁻¹ := eq_inv_of_mul_eq_one_right hb
  have ha1 : a ≠ 0 := ha0.ne'
  have hb1 : b ≠ 0 := hb0.ne
  have hk : a * b < 0 := mul_neg_of_pos_of_neg ha0 hb0
  have hab0 : a * b ≠ 0 := hk.ne
  obtain ⟨hs, hx, hy⟩ := tangents_meet fu fv gu gv hw ha1 hb1 (by intro h; linarith) hτ hσ hT1 hT2
  have k1 : (b⁻¹ - a⁻¹) * (a * b) = a - b := by field_simp; try ring
  have k2 : (a⁻¹ + b⁻¹) * (a * b) = a + b := by field_simp; try ring
  have hR' := hR
  obtain ⟨c, c', hc, rfl⟩ := hR
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  obtain rfl : c' = c⁻¹ := eq_inv_of_mul_eq_one_right hc
  obtain ⟨ρ, hρ⟩ := hRL
  have e1 := congrArg f hρ; have e2 := congrArg g hρ
  r3u20a_cs at e1; r3u20a_cs at e2
  have E1 : c = (f T - f O) + ρ * (b - a) := by linear_combination e1
  have E2 : c⁻¹ = (g T - g O) + ρ * (b⁻¹ - a⁻¹) := by linear_combination e2
  have hl : a * b * c⁻¹ + c = a * b * (g T - g O) + (f T - f O) := by
    linear_combination (a * b) * E2 + E1 + ρ * k1
  have key4 : (a + b) * c⁻¹ + (a⁻¹ + b⁻¹) * c = 4 := by
    have : a * b * ((a + b) * c⁻¹ + (a⁻¹ + b⁻¹) * c) = a * b * 4 := by
      linear_combination (c * b) * (mul_inv_cancel₀ ha1) + (c * a) * (mul_inv_cancel₀ hb1) + (a + b) * hl +
        (a * b) * hy + hx
    exact mul_left_cancel₀ hab0 this
  have ht : f (midpoint ℝ (F O u v a a⁻¹) (F O u v b b⁻¹) - F O u v c c⁻¹) * c⁻¹ +
      g (midpoint ℝ (F O u v a a⁻¹) (F O u v b b⁻¹) - F O u v c c⁻¹) * c = 0 := by
    r3u20a_cs
    linear_combination key4 / 2 - 2 * (mul_inv_cancel₀ hc0)
  have hP0 : F O u v c c⁻¹ ∈ L (F O u v c c⁻¹)
      (midpoint ℝ (F O u v a a⁻¹) (F O u v b b⁻¹) - F O u v c c⁻¹) := ⟨0, by simp⟩
  refine ⟨hR', ?_, hP0, ?_⟩
  · intro h
    have hMR := sub_eq_zero.1 h
    have h1 := congrArg f hMR; have h2 := congrArg g hMR
    r3u20a_cs at h1; r3u20a_cs at h2
    have hc1 : c = (a + b) / 2 := by linear_combination -h1
    have hc2 : c⁻¹ = (a⁻¹ + b⁻¹) / 2 := by linear_combination -h2
    have hl' : a + b = a * b * (g T - g O) + (f T - f O) := by
      linear_combination hl - (a * b) * hc2 - hc1 - k2 / 2
    have : (a + b) ^ 2 = 4 * (a * b) := by linear_combination (a + b) * hl' + (a * b) * hy + hx
    nlinarith [sq_nonneg (a + b)]
  · rintro Y hY ⟨x, y, hxy, hYF⟩
    have := tangent_out fu fv gu gv hw (mul_inv_cancel₀ hc0) hP0 ht Y hY x y hYF
    exact absurd hxy (not_lt.2 this)

theorem c15_true : c15 := by
  intro O u v hf x₀ y₀ hx0 hy0 hxy
  obtain ⟨f, g, fu, fv, gu, gv, hw⟩ := coords hf
  set D := √(1 - x₀ * y₀) with hD_def
  have hD : 0 < D := Real.sqrt_pos.2 (by linarith)
  have hD2 : D ^ 2 = 1 - x₀ * y₀ := Real.sq_sqrt (by linarith)
  have hD1 : D < 1 := by nlinarith [mul_pos hx0 hy0]
  have hx1 : x₀ ≠ 0 := hx0.ne'
  have hy1 : y₀ ≠ 0 := hy0.ne'
  -- the two points of contact
  have mem : ∀ e : ℝ, e = 1 ∨ e = -1 →
      F O u v ((1 - e * D) / y₀) ((1 + e * D) / x₀) ∈ hyp O u v := by
    intro e he
    refine ⟨_, _, ⟨?_, ?_⟩, rfl⟩
    · have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
      field_simp; linear_combination (-1 : ℝ) * hD2 - D ^ 2 * he2
    · rcases he with rfl | rfl
      · apply div_pos (by linarith) hy0
      · apply div_pos (by linarith) hy0
  have tch : ∀ e : ℝ, e = 1 ∨ e = -1 →
      touches (hyp O u v) (hypIn O u v) (F O u v ((1 - e * D) / y₀) ((1 + e * D) / x₀)) (F O u v x₀ y₀)
        (F O u v ((1 - e * D) / y₀) ((1 + e * D) / x₀) - F O u v x₀ y₀) := by
    intro e he
    have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
    have hcc : (1 - e * D) / y₀ * ((1 + e * D) / x₀) = 1 := by
      field_simp; linear_combination (-1 : ℝ) * hD2 - D ^ 2 * he2
    have hP0 : F O u v ((1 - e * D) / y₀) ((1 + e * D) / x₀) ∈ L (F O u v x₀ y₀)
        (F O u v ((1 - e * D) / y₀) ((1 + e * D) / x₀) - F O u v x₀ y₀) := ⟨1, by module⟩
    have ht : f (F O u v ((1 - e * D) / y₀) ((1 + e * D) / x₀) - F O u v x₀ y₀) * ((1 + e * D) / x₀) +
        g (F O u v ((1 - e * D) / y₀) ((1 + e * D) / x₀) - F O u v x₀ y₀) * ((1 - e * D) / y₀) = 0 := by
      r3u20a_cs
      linear_combination 2 * hcc - (1 + e * D) * (mul_inv_cancel₀ hx1) - (1 - e * D) * (mul_inv_cancel₀ hy1)
    refine ⟨mem e he, ?_, hP0, ?_⟩
    · intro h
      have h0 := sub_eq_zero.1 h
      have h1 := congrArg f h0; have h2 := congrArg g h0
      r3u20a_cs at h1; r3u20a_cs at h2
      have a1 : (1 - e * D) / y₀ = x₀ := by linarith
      have a2 : (1 + e * D) / x₀ = y₀ := by linarith
      rw [a1, a2] at hcc; linarith
    · rintro Y hY ⟨x, y, ⟨h1, _⟩, hYF⟩
      have := tangent_out fu fv gu gv hw hcc hP0 ht Y hY x y hYF
      linarith
  have off : ∀ e : ℝ, e = 1 ∨ e = -1 →
      F O u v ((1 - e * D) / y₀) ((1 + e * D) / x₀) ∉ L O (F O u v x₀ y₀ - O) := by
    intro e he ⟨r, hr⟩
    have h1 := congrArg f hr; have h2 := congrArg g hr
    r3u20a_cs at h1; r3u20a_cs at h2
    have a1 : 1 - e * D = r * x₀ * y₀ := by field_simp at h1; linear_combination h1
    have a2 : 1 + e * D = r * x₀ * y₀ := by field_simp at h2; linear_combination h2
    have : e * D = 0 := by linarith
    rcases he with rfl | rfl <;> simp at this <;> linarith
  refine ⟨F O u v ((1 - 1 * D) / y₀) ((1 + 1 * D) / x₀), F O u v ((1 - -1 * D) / y₀) ((1 + -1 * D) / x₀),
    Constructible.base (Or.inl (mem 1 (Or.inl rfl))), Constructible.base (Or.inl (mem (-1) (Or.inr rfl))),
    ?_, tch 1 (Or.inl rfl), tch (-1) (Or.inr rfl), off 1 (Or.inl rfl), off (-1) (Or.inr rfl), ?_⟩
  · intro h; have := congrArg f h; r3u20a_cs at this
    field_simp at this; linarith
  · refine ⟨(1 / 2 : ℝ) • F O u v ((1 - 1 * D) / y₀) ((1 + 1 * D) / x₀) +
      (1 / 2 : ℝ) • F O u v ((1 - -1 * D) / y₀) ((1 + -1 * D) / x₀),
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩, 1 / (x₀ * y₀), pt_eq hw ?_ ?_⟩
    · r3u20a_cs; field_simp; ring
    · r3u20a_cs; field_simp; ring

theorem c09_true : c09 := by
  intro O u v hf
  obtain ⟨f, g, fu, fv, gu, gv, hw⟩ := coords hf
  have cmid := @OldestOpen.Euclid.BookI.Prop39to42Aux.constructible_midpoint
  constructor
  · have h := cmid (S := ell O u v) (Constructible.base ⟨1, 0, by norm_num, rfl⟩)
      (Constructible.base ⟨-1, 0, by norm_num, rfl⟩)
    convert h using 1
    apply pt_eq hw <;> r3u20a_cs <;> ring
  · have cm : ∀ p q : ℝ, 0 < p → 0 < q →
        Constructible (hyp O u v) ((1 / 2 : ℝ) • (F O u v p p⁻¹ + F O u v q q⁻¹)) := fun p q hp hq =>
      cmid (Constructible.base ⟨p, p⁻¹, ⟨by field_simp, hp⟩, rfl⟩)
        (Constructible.base ⟨q, q⁻¹, ⟨by field_simp, hq⟩, rfl⟩)
    have ml := @OldestOpen.Euclid.BookI.Prop43to46Aux.mem_line_iff
    refine Constructible.lineLine (cm 1 4 (by norm_num) (by norm_num)) (cm (1 / 2) 8 (by norm_num) (by norm_num))
      (cm (1 / 4) 1 (by norm_num) (by norm_num)) (cm (1 / 8) 2 (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_
    · intro h; have := congrArg f h; r3u20a_cs at this; ring_nf at this <;> norm_num at this
    · intro h; have := congrArg f h; r3u20a_cs at this; ring_nf at this <;> norm_num at this
    · intro h
      have hN : (1 / 2 : ℝ) • (F O u v (1 / 4) (1 / 4)⁻¹ + F O u v 1 1⁻¹) ∈
          line[ℝ, (1 / 2 : ℝ) • (F O u v (1 / 4) (1 / 4)⁻¹ + F O u v 1 1⁻¹),
            (1 / 2 : ℝ) • (F O u v (1 / 8) (1 / 8)⁻¹ + F O u v 2 2⁻¹)] := left_mem_affineSpan_pair _ _ _
      rw [← h, ml] at hN
      obtain ⟨r, hr⟩ := hN
      have e1 := congrArg f hr; have e2 := congrArg g hr
      r3u20a_cs at e1; r3u20a_cs at e2
      norm_num at e1 e2
      linarith
    · rw [ml]; refine ⟨-10 / 7, pt_eq hw ?_ ?_⟩ <;> r3u20a_cs <;> norm_num <;> ring
    · rw [ml]; refine ⟨-10 / 7, pt_eq hw ?_ ?_⟩ <;> r3u20a_cs <;> norm_num <;> ring

theorem c08_true : c08 := by
  rintro C W ⟨O, u, v, hf, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    obtain ⟨f, g, fu, fv, gu, gv, hw⟩ := coords hf
  -- ellipse: the diameter through `F 1 0`, `F (-1) 0`, bisecting the chords along `v`
  · refine ⟨F O u v 1 0, F O u v (-1) 0, .base ⟨1, 0, by norm_num, rfl⟩, .base ⟨-1, 0, by norm_num, rfl⟩,
      ?_, v, ?_, ?_, ⟨F O u v 1 0, ⟨0, by simp⟩, ⟨1, 0, by norm_num, rfl⟩⟩,
      ⟨F O u v 0 1, ⟨0, 1, by norm_num, rfl⟩, F O u v 0 (-1), ⟨0, -1, by norm_num, rfl⟩, ?_, -2, ?_⟩, ?_⟩
    · intro h; have := congrArg f h; r3u20a_cs at this; ring_nf at this <;> norm_num at this
    · intro h; have := congrArg f (sub_eq_zero.1 h); r3u20a_cs at this; ring_nf at this <;> norm_num at this
    · rintro ⟨c, hc⟩; have := congrArg g hc; r3u20a_cs at this; ring_nf at this <;> norm_num at this
    · intro h; have := congrArg g h; r3u20a_cs at this; ring_nf at this <;> norm_num at this
    · apply pt_eq hw <;> r3u20a_cs <;> ring
    · rintro P ⟨x, y, hxy, rfl⟩ Q ⟨x', y', hxy', rfl⟩ hne ⟨c, hc⟩
      have e1 := congrArg f hc; have e2 := congrArg g hc
      r3u20a_cs at e1; r3u20a_cs at e2
      obtain rfl : x = x' := by linarith
      have hy : y' ≠ y := by rintro rfl; exact hne rfl
      have : (y' - y) * (y' + y) = 0 := by linear_combination hxy' - hxy
      have hy' : y' = -y := by
        have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hy); linarith
      refine ⟨(1 - x) / 2, pt_eq hw ?_ ?_⟩ <;> r3u20a_cs <;> (try rw [hy']) <;> ring
  -- parabola: the diameter through the midpoints of two chords along `u`
  · have cmid := @OldestOpen.Euclid.BookI.Prop39to42Aux.constructible_midpoint
    refine ⟨(1 / 2 : ℝ) • (F O u v (-1) 1 + F O u v 1 1), (1 / 2 : ℝ) • (F O u v (-2) 4 + F O u v 2 4),
      cmid (.base ⟨-1, 1, by norm_num, rfl⟩) (.base ⟨1, 1, by norm_num, rfl⟩),
      cmid (.base ⟨-2, 4, by norm_num, rfl⟩) (.base ⟨2, 4, by norm_num, rfl⟩), ?_, u, ?_, ?_,
      ⟨O, ⟨-1 / 3, ?_⟩, ⟨0, 0, by norm_num, by simp [F]⟩⟩,
      ⟨F O u v (-1) 1, ⟨-1, 1, by norm_num, rfl⟩, F O u v 1 1, ⟨1, 1, by norm_num, rfl⟩, ?_, 2, ?_⟩, ?_⟩
    · intro h; have := congrArg g h; r3u20a_cs at this; ring_nf at this <;> norm_num at this
    · intro h; have := congrArg g (sub_eq_zero.1 h); r3u20a_cs at this; ring_nf at this <;> norm_num at this
    · rintro ⟨c, hc⟩; have := congrArg f hc; r3u20a_cs at this; ring_nf at this <;> norm_num at this
    · apply pt_eq hw <;> r3u20a_cs <;> ring
    · intro h; have := congrArg f h; r3u20a_cs at this; ring_nf at this <;> norm_num at this
    · apply pt_eq hw <;> r3u20a_cs <;> ring
    · rintro P ⟨x, y, hxy, rfl⟩ Q ⟨x', y', hxy', rfl⟩ hne ⟨c, hc⟩
      have e1 := congrArg f hc; have e2 := congrArg g hc
      r3u20a_cs at e1; r3u20a_cs at e2
      obtain rfl : y = y' := by linarith
      have hx : x' ≠ x := by rintro rfl; exact hne rfl
      have : (x' - x) * (x' + x) = 0 := by linear_combination hxy - hxy'
      have hx' : x' = -x := by
        have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hx); linarith
      refine ⟨(y - 1) / 3, pt_eq hw ?_ ?_⟩ <;> r3u20a_cs <;> (try rw [hx']) <;> ring
  -- hyperbola: the diameter through the midpoints of two chords along `u - v`
  · have cmid := @OldestOpen.Euclid.BookI.Prop39to42Aux.constructible_midpoint
    refine ⟨(1 / 2 : ℝ) • (F O u v (1 / 2) 2 + F O u v 2 (1 / 2)),
      (1 / 2 : ℝ) • (F O u v (1 / 4) 4 + F O u v 4 (1 / 4)),
      cmid (.base ⟨1 / 2, 2, by norm_num, rfl⟩) (.base ⟨2, 1 / 2, by norm_num, rfl⟩),
      cmid (.base ⟨1 / 4, 4, by norm_num, rfl⟩) (.base ⟨4, 1 / 4, by norm_num, rfl⟩), ?_, u - v, ?_, ?_,
      ⟨F O u v 1 1, ⟨-2 / 7, ?_⟩, ⟨1, 1, by norm_num, rfl⟩⟩,
      ⟨F O u v (1 / 2) 2, ⟨1 / 2, 2, by norm_num, rfl⟩, F O u v 2 (1 / 2), ⟨2, 1 / 2, by norm_num, rfl⟩, ?_,
        3 / 2, ?_⟩, ?_⟩
    · intro h; have := congrArg f h; r3u20a_cs at this; ring_nf at this <;> norm_num at this
    · intro h; have := congrArg f (sub_eq_zero.1 h); r3u20a_cs at this; ring_nf at this <;> norm_num at this
    · rintro ⟨c, hc⟩
      have e1 := congrArg f hc; have e2 := congrArg g hc
      r3u20a_cs at e1; r3u20a_cs at e2; norm_num at e1 e2; linarith
    · apply pt_eq hw <;> r3u20a_cs <;> ring
    · intro h; have := congrArg f h; r3u20a_cs at this; ring_nf at this <;> norm_num at this
    · apply pt_eq hw <;> r3u20a_cs <;> ring
    · rintro P ⟨p, p', ⟨hp, hp0⟩, rfl⟩ Q ⟨q, q', ⟨hq, hq0⟩, rfl⟩ hne ⟨c, hc⟩
      obtain rfl : p' = p⁻¹ := eq_inv_of_mul_eq_one_right hp
      obtain rfl : q' = q⁻¹ := eq_inv_of_mul_eq_one_right hq
      have hp1 : p ≠ 0 := hp0.ne'
      have hq1 : q ≠ 0 := hq0.ne'
      have e1 := congrArg f hc; have e2 := congrArg g hc
      r3u20a_cs at e1; r3u20a_cs at e2
      have hqp : q - p ≠ 0 := by
        intro h; apply hne; obtain rfl : q = p := by linarith
        rfl
      have k3 : (q⁻¹ - p⁻¹) * (p * q) = p - q := by field_simp; try ring
      have E : q⁻¹ - p⁻¹ = -(q - p) := by linear_combination e2 + e1
      have hpq : p * q = 1 := by
        have : (q - p) * (p * q) = (q - p) * 1 := by linear_combination -k3 + (p * q) * E
        exact mul_left_cancel₀ hqp this
      have hs : p⁻¹ + q⁻¹ = p + q := by
        rw [show p⁻¹ + q⁻¹ = (p + q) / (p * q) by field_simp; try ring, hpq, div_one]
      refine ⟨((p + q) / 2 - 5 / 4) / (7 / 8), pt_eq hw ?_ ?_⟩ <;> r3u20a_cs
      · ring
      · linear_combination hs / 2

theorem c11_true : c11 := by
  intro O u v hf X w X' w' h h'
  rw [para_axis hf h, para_axis hf h']

end OldestOpen.Listed.r3u20
