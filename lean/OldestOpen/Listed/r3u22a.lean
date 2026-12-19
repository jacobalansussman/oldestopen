import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u22, half a: Apollonius, *Conics* IV (contact and meeting of conic sections)

Conventions (not fixed by the rules):
* The plane is `Pt` of `Euclid/Basic.lean`. A *section* (`Ha.Sec`) is given by a kind, a point `O` and two vectors
  `u`, `v` with `det u v ≠ 0` (`Sec.ok`, i.e. `u`, `v` linearly independent):
  an ellipse (circle included) is `{O + cos θ • u + sin θ • v}`, within it the image of the open disc;
  a parabola is `{O + t • u + t² • v}`, within it `{O + x • u + y • v | x² < y}`;
  a hyperbola (one section, as Apollonius uses the word) is `{O + t • u + t⁻¹ • v | t > 0}`, within it
  `{O + x • u + y • v | x > 0, x y > 1}`; its centre is `O`, and the section opposite to it (`Sec.opp`) is the
  same with `-u`, `-v`. Every conic section of the plane is of one of these forms, and the centre of an ellipse is `O`.
* A line through `P` in direction `τ ≠ 0` *touches* a section at `P` (Apollonius's definition, I def. 7 / I.17) when
  `P` is on the section and the line, produced either way, does not fall within it. Two sections *touch one another*
  at `P` when one line touches both at `P` (as the proofs use: "the tangent from A will touch both sections").
* "Meet" is having a common point; "cut" is read as "meet". "At more than n points" is "at n + 1 distinct points".
  The other curve in each proposition is a different curve from the section(s) it is compared with.
* The *arc* of a section between two of its points `P ≠ Q`: on a parabola or hyperbola the points whose parameter lies
  strictly between those of `P`, `Q`; on an ellipse either of the two arcs. Two arcs between `P` and `Q` have their
  concave (convex) parts toward the same side when they lie on the same side of the line `PQ` (the chord is on the
  concave side of each arc), and *reversed* when they lie on opposite sides (sign of `Ha.side`).
  "Not having its convex parts toward the same side" (IV.35) is read as: between no two common points do the arcs of
  the two curves lie on the same side of the chord.
* "Falling outside / inside it" (IV.31, IV.32) is read near the points of contact (R8: a parabola cannot lie wholly
  inside an ellipse): every point of the parabola near a contact is not within / on or within the other section.
* "Touches with its concave parts" (IV.39), i.e. on the concave side of the hyperbola: near the contact the section
  lies on or within the hyperbola.
* IV.28 and IV.29 (c03, c04) are cases in the proof of IV.27, stated as the conclusion under the case's hypothesis.
-/

open Real
open OldestOpen.Euclid (Pt)

namespace OldestOpen.Listed.r3u22

namespace Ha

/-- Kind of a conic section. -/
inductive Kind
  | ell
  | par
  | hyp
  deriving DecidableEq

/-- Data of a section: kind, `O`, `u`, `v`. -/
structure Sec where
  k : Kind
  O : Pt
  u : Pt
  v : Pt

/-- Determinant of two vectors of the plane. -/
def det (a b : Pt) : ℝ := a 0 * b 1 - a 1 * b 0

/-- Non-degenerate data. -/
def Sec.ok (s : Sec) : Prop := det s.u s.v ≠ 0

/-- The point of parameter `t`. -/
noncomputable def Sec.pt (s : Sec) (t : ℝ) : Pt :=
  match s.k with
  | .ell => s.O + Real.cos t • s.u + Real.sin t • s.v
  | .par => s.O + t • s.u + (t ^ 2) • s.v
  | .hyp => s.O + t • s.u + t⁻¹ • s.v

/-- Parameter domain. -/
def Sec.dom (s : Sec) : Set ℝ :=
  match s.k with
  | .hyp => Set.Ioi 0
  | _ => Set.univ

/-- The section as a set of points. -/
noncomputable def Sec.curve (s : Sec) : Set Pt := s.pt '' s.dom

/-- The region within the section (on its concave side). -/
def Sec.within (s : Sec) : Set Pt :=
  match s.k with
  | .ell => {X | ∃ x y : ℝ, X = s.O + x • s.u + y • s.v ∧ x ^ 2 + y ^ 2 < 1}
  | .par => {X | ∃ x y : ℝ, X = s.O + x • s.u + y • s.v ∧ x ^ 2 < y}
  | .hyp => {X | ∃ x y : ℝ, X = s.O + x • s.u + y • s.v ∧ 0 < x ∧ 1 < x * y}

/-- The section opposite to a hyperbola. -/
def Sec.opp (s : Sec) : Sec := ⟨s.k, s.O, -s.u, -s.v⟩

/-- Signed side of `X` relative to the line from `P` to `Q`. -/
def side (P Q X : Pt) : ℝ := (Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0)

/-- `α` is an arc of `s` between its points `P` and `Q`. -/
def IsArc (s : Sec) (P Q : Pt) (α : Set Pt) : Prop :=
  match s.k with
  | .ell => ∃ a b : ℝ, a < b ∧ b < a + 2 * π ∧ P = s.pt a ∧ Q = s.pt b ∧
      (α = s.pt '' Set.Ioo a b ∨ α = s.pt '' Set.Ioo b (a + 2 * π))
  | _ => ∃ a ∈ s.dom, ∃ b ∈ s.dom, a < b ∧ ((P = s.pt a ∧ Q = s.pt b) ∨ (P = s.pt b ∧ Q = s.pt a)) ∧
      α = s.pt '' Set.Ioo a b

/-- The line through `P` in direction `τ` touches `s` at `P`. -/
def TouchLine (s : Sec) (P τ : Pt) : Prop :=
  P ∈ s.curve ∧ τ ≠ 0 ∧ ∀ r : ℝ, P + r • τ ∉ s.within

/-- `s` and `s'` touch one another at `P`. -/
def TouchEach (s s' : Sec) (P : Pt) : Prop := ∃ τ : Pt, TouchLine s P τ ∧ TouchLine s' P τ

/-- Between `P` and `Q`, arcs of `s` and `s'` have their concave parts toward the same side. -/
def SameConcave (s s' : Sec) (P Q : Pt) : Prop :=
  ∃ α β : Set Pt, IsArc s P Q α ∧ IsArc s' P Q β ∧ ∃ X ∈ α, ∃ Y ∈ β, 0 < side P Q X * side P Q Y

/-- Between `P` and `Q`, arcs of `s` and `s'` have their convex parts reversed. -/
def Reversed (s s' : Sec) (P Q : Pt) : Prop :=
  ∃ α β : Set Pt, IsArc s P Q α ∧ IsArc s' P Q β ∧ ∃ X ∈ α, ∃ Y ∈ β, side P Q X * side P Q Y < 0

lemma norm_comb_le (O u v : Pt) (x y : ℝ) (h : x ^ 2 + y ^ 2 ≤ 1) :
    ‖O + x • u + y • v‖ ≤ ‖O‖ + ‖u‖ + ‖v‖ := by
  have hx : |x| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg y]
  have hy : |y| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg x]
  calc ‖O + x • u + y • v‖ ≤ ‖O‖ + ‖x • u‖ + ‖y • v‖ := norm_add₃_le
    _ ≤ ‖O‖ + ‖u‖ + ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have := mul_le_of_le_one_left (norm_nonneg u) hx
      have := mul_le_of_le_one_left (norm_nonneg v) hy
      linarith

lemma side_coord (O u v : Pt) (x1 y1 x2 y2 x3 y3 : ℝ) :
    side (O + x1 • u + y1 • v) (O + x2 • u + y2 • v) (O + x3 • u + y3 • v) =
      det u v * ((x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1)) := by
  simp [side, det]; ring

lemma side_swap (P Q X : Pt) : side Q P X = - side P Q X := by
  simp [side]; ring

/-- On an arc of a section, the points of the arc and the points of the section off the arc lie on opposite sides
(weakly) of the chord. -/
lemma arc_side (K : Sec) (P Q : Pt) (α : Set Pt) (hα : IsArc K P Q α) (X : Pt) (hX : X ∈ α)
    (W : Pt) (hW : W ∈ K.curve) (hWα : W ∉ α) : side P Q X * side P Q W ≤ 0 := by
  obtain ⟨w, hwd, rfl⟩ := hW
  rcases hk : K.k with _ | _ | _
  · -- ellipse
    simp only [IsArc, hk] at hα
    obtain ⟨a, b, hab, hba, rfl, rfl, hα⟩ := hα
    have hF : ∀ t, side (K.pt a) (K.pt b) (K.pt t) =
        det K.u K.v * (4 * Real.sin ((b - a) / 2) * Real.sin ((t - a) / 2) * Real.sin ((t - b) / 2)) := by
      intro t
      simp only [Sec.pt, hk]
      rw [side_coord]
      simp only [Real.cos_sub_cos, Real.sin_sub_sin]
      have h : Real.sin ((t - b) / 2) = Real.sin ((t + a) / 2) * Real.cos ((b + a) / 2) -
          Real.cos ((t + a) / 2) * Real.sin ((b + a) / 2) := by
        rw [← Real.sin_sub]; congr 1; ring
      rw [h]; ring
    have hper : ∀ n : ℤ, K.pt (w - n * (2 * π)) = K.pt w := by
      intro n; simp [Sec.pt, hk, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    set w' := toIcoMod two_pi_pos a w with hw'
    have hw'mem := toIcoMod_mem_Ico two_pi_pos a w
    have hw'eq : K.pt w' = K.pt w := by
      have : w' = w - (toIcoDiv two_pi_pos a w : ℝ) * (2 * π) := by
        rw [hw', ← zsmul_eq_mul]; rfl
      rw [this, hper]
    rw [← hw'eq] at hWα ⊢
    rw [← hw'] at hw'mem
    obtain ⟨hw1, hw2⟩ := hw'mem
    have s1 : 0 < Real.sin ((b - a) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hd : 0 ≤ det K.u K.v ^ 2 := sq_nonneg _
    rcases hα with rfl | rfl
    · obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hX
      have hw : w' = a ∨ b ≤ w' := by
        by_contra hc; push Not at hc
        exact hWα ⟨w', ⟨lt_of_le_of_ne hw1 (Ne.symm hc.1), hc.2⟩, rfl⟩
      have sx2 : 0 < Real.sin ((x - a) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have sx3 : Real.sin ((x - b) / 2) < 0 := by
        have : 0 < Real.sin ((b - x) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have e : (x - b) / 2 = -((b - x) / 2) := by ring
        rw [e, Real.sin_neg]; linarith
      have hw23 : 0 ≤ Real.sin ((w' - a) / 2) * Real.sin ((w' - b) / 2) := by
        rcases hw with h | hw
        · rw [h]; simp
        · exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
            (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      rw [hF, hF]
      have hx : Real.sin ((x - a) / 2) * Real.sin ((x - b) / 2) < 0 := mul_neg_of_pos_of_neg sx2 sx3
      have e : det K.u K.v * (4 * Real.sin ((b - a) / 2) * Real.sin ((x - a) / 2) * Real.sin ((x - b) / 2)) *
          (det K.u K.v * (4 * Real.sin ((b - a) / 2) * Real.sin ((w' - a) / 2) * Real.sin ((w' - b) / 2))) =
          (16 * det K.u K.v ^ 2 * Real.sin ((b - a) / 2) ^ 2) *
            (Real.sin ((x - a) / 2) * Real.sin ((x - b) / 2)) *
            (Real.sin ((w' - a) / 2) * Real.sin ((w' - b) / 2)) := by ring
      rw [e]
      have hc : 0 ≤ 16 * det K.u K.v ^ 2 * Real.sin ((b - a) / 2) ^ 2 := by positivity
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc hx.le) hw23
    · obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hX
      have hw : w' ≤ b := by
        by_contra hc; push Not at hc
        exact hWα ⟨w', ⟨hc, hw2⟩, rfl⟩
      have sx2 : 0 < Real.sin ((x - a) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have sx3 : 0 < Real.sin ((x - b) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hw23 : Real.sin ((w' - a) / 2) * Real.sin ((w' - b) / 2) ≤ 0 := by
        have h2 : 0 ≤ Real.sin ((w' - a) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have h3 : 0 ≤ Real.sin ((b - w') / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have e : (w' - b) / 2 = -((b - w') / 2) := by ring
        rw [e, Real.sin_neg]; nlinarith
      rw [hF, hF]
      have hx : 0 < Real.sin ((x - a) / 2) * Real.sin ((x - b) / 2) := mul_pos sx2 sx3
      have e : det K.u K.v * (4 * Real.sin ((b - a) / 2) * Real.sin ((x - a) / 2) * Real.sin ((x - b) / 2)) *
          (det K.u K.v * (4 * Real.sin ((b - a) / 2) * Real.sin ((w' - a) / 2) * Real.sin ((w' - b) / 2))) =
          (16 * det K.u K.v ^ 2 * Real.sin ((b - a) / 2) ^ 2) *
            (Real.sin ((x - a) / 2) * Real.sin ((x - b) / 2)) *
            (Real.sin ((w' - a) / 2) * Real.sin ((w' - b) / 2)) := by ring
      rw [e]
      have hc : 0 ≤ 16 * det K.u K.v ^ 2 * Real.sin ((b - a) / 2) ^ 2 := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc hx.le) hw23
  all_goals
    simp only [IsArc, hk] at hα
    obtain ⟨a, ha, b, hb, hab, hPQ, rfl⟩ := hα
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hX
    have hw : w ≤ a ∨ b ≤ w := by
      by_contra hc; push Not at hc
      exact hWα ⟨w, ⟨hc.1, hc.2⟩, rfl⟩
    have hwn : 0 ≤ (w - a) * (w - b) := by rcases hw with hw | hw <;> nlinarith
    have hxn : (x - a) * (x - b) < 0 := by nlinarith
    suffices key : side (K.pt a) (K.pt b) (K.pt x) * side (K.pt a) (K.pt b) (K.pt w) ≤ 0 by
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact key
      · rw [side_swap (K.pt a) (K.pt b) (K.pt x), side_swap (K.pt a) (K.pt b) (K.pt w), neg_mul_neg]
        exact key
  · -- parabola
    simp only [Sec.pt, hk]
    rw [side_coord, side_coord]
    have e : det K.u K.v * ((b - a) * (x ^ 2 - a ^ 2) - (b ^ 2 - a ^ 2) * (x - a)) *
        (det K.u K.v * ((b - a) * (w ^ 2 - a ^ 2) - (b ^ 2 - a ^ 2) * (w - a))) =
        (det K.u K.v ^ 2 * (b - a) ^ 2) * ((x - a) * (x - b)) * ((w - a) * (w - b)) := by ring
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hxn.le) hwn
  · -- hyperbola
    simp only [Sec.dom, hk, Set.mem_Ioi] at ha hb hwd
    simp only [Sec.pt, hk]
    rw [side_coord, side_coord]
    have hx0 : 0 < x := by linarith
    have e : det K.u K.v * ((b - a) * (x⁻¹ - a⁻¹) - (b⁻¹ - a⁻¹) * (x - a)) *
        (det K.u K.v * ((b - a) * (w⁻¹ - a⁻¹) - (b⁻¹ - a⁻¹) * (w - a))) =
        (det K.u K.v ^ 2 * (b - a) ^ 2 / (a * b) ^ 2 / (x * w)) * ((x - a) * (x - b)) * ((w - a) * (w - b)) := by
      field_simp; ring
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hxn.le) hwn

/-- An arc of a hyperbola and the whole of the opposite section lie on the same side of the chord. -/
lemma opp_side (H : Sec) (hH : H.ok) (hh : H.k = .hyp) (P Q : Pt) (β : Set Pt) (hβ : IsArc H P Q β)
    (Y : Pt) (hY : Y ∈ β) (W : Pt) (hW : W ∈ H.opp.curve) : 0 < side P Q Y * side P Q W := by
  simp only [IsArc, hh] at hβ
  obtain ⟨a, ha, b, hb, hab, hPQ, rfl⟩ := hβ
  obtain ⟨y, ⟨hy1, hy2⟩, rfl⟩ := hY
  obtain ⟨s, hs, rfl⟩ := hW
  simp only [Sec.dom, Sec.opp, hh, Set.mem_Ioi] at ha hb hs
  suffices key : side (H.pt a) (H.pt b) (H.pt y) * side (H.pt a) (H.pt b) (H.opp.pt s) > 0 by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key
    · rw [side_swap (H.pt a) (H.pt b) (H.pt y), side_swap (H.pt a) (H.pt b) (H.opp.pt s), neg_mul_neg]
      exact key
  have hop : H.opp.pt s = H.O + (-s) • H.u + (-s⁻¹) • H.v := by
    simp [Sec.pt, Sec.opp, hh, neg_smul, smul_neg]
  rw [hop]
  simp only [Sec.pt, hh]
  rw [side_coord, side_coord]
  have hy0 : 0 < y := by linarith
  have e : det H.u H.v * ((b - a) * (y⁻¹ - a⁻¹) - (b⁻¹ - a⁻¹) * (y - a)) *
      (det H.u H.v * ((b - a) * (-s⁻¹ - a⁻¹) - (b⁻¹ - a⁻¹) * (-s - a))) =
      (det H.u H.v ^ 2 * (b - a) ^ 2 / (a * b) ^ 2 / (y * s)) * (-((y - a) * (y - b))) *
        (a * b + b * s + s * s + a * s) := by
    field_simp; ring
  rw [e]
  have hd : 0 < det H.u H.v ^ 2 := by have := hH; unfold Sec.ok at this; positivity
  have h1 : 0 < -((y - a) * (y - b)) := by nlinarith
  have hba : 0 < (b - a) ^ 2 := by nlinarith
  apply mul_pos (mul_pos (by positivity) h1); positivity

/-! ### Helpers for IV.35 -/

/-- `R` lies on an arc of `s` between `P` and `Q`. -/
def Mid (s : Sec) (P Q R : Pt) : Prop := ∃ α : Set Pt, IsArc s P Q α ∧ R ∈ α

/-- Some arc of `s` between `P` and `Q` has a point on the other side of `PQ` from `R`. -/
def Opp (s : Sec) (P Q R : Pt) : Prop :=
  ∃ α : Set Pt, IsArc s P Q α ∧ ∃ X ∈ α, side P Q X * side P Q R < 0

/-- `r` strictly between `p` and `q`. -/
def B (p q r : ℝ) : Prop := (p < r ∧ r < q) ∨ (q < r ∧ r < p)

lemma same_of_mid (K L : Sec) (P Q R : Pt) (h1 : Mid K P Q R) (h2 : Mid L P Q R) (h0 : side P Q R ≠ 0) :
    SameConcave K L P Q := by
  obtain ⟨α, hα, hR⟩ := h1
  obtain ⟨β, hβ, hR'⟩ := h2
  exact ⟨α, β, hα, hβ, R, hR, R, hR', mul_self_pos.mpr h0⟩

lemma same_of_opp (K L : Sec) (P Q R : Pt) (h1 : Opp K P Q R) (h2 : Opp L P Q R) : SameConcave K L P Q := by
  obtain ⟨α, hα, X, hX, h1⟩ := h1
  obtain ⟨β, hβ, Y, hY, h2⟩ := h2
  refine ⟨α, β, hα, hβ, X, hX, Y, hY, ?_⟩
  have h := mul_pos_of_neg_of_neg h1 h2
  have e : side P Q X * side P Q R * (side P Q Y * side P Q R) =
      side P Q X * side P Q Y * side P Q R ^ 2 := by ring
  rw [e] at h
  by_contra hc
  push Not at hc
  nlinarith [sq_nonneg (side P Q R)]

lemma order3 (p q r : ℝ) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (B p q r ∨ B q r p ∨ B p r q) ∧ ¬(B p q r ∧ B q r p) ∧ ¬(B p q r ∧ B p r q) ∧ ¬(B q r p ∧ B p r q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold B
    rcases lt_or_gt_of_ne hpq with h1 | h1 <;> rcases lt_or_gt_of_ne hpr with h2 | h2 <;>
      rcases lt_or_gt_of_ne hqr with h3 | h3 <;>
      first
      | exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
      | exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
      | exact Or.inr (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
      | exact Or.inr (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
      | (exfalso; linarith)
  all_goals
    unfold B
    rintro ⟨h1, h2⟩
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

lemma isArc_lin (s : Sec) (hk : s.k ≠ .ell) (P Q : Pt) (α : Set Pt) :
    IsArc s P Q α ↔ ∃ a ∈ s.dom, ∃ b ∈ s.dom, a < b ∧ ((P = s.pt a ∧ Q = s.pt b) ∨ (P = s.pt b ∧ Q = s.pt a)) ∧
      α = s.pt '' Set.Ioo a b := by
  rcases hk' : s.k with _ | _ | _
  · exact absurd hk' hk
  all_goals simp only [IsArc, hk']

lemma dom_conv (s : Sec) {a t : ℝ} (ha : a ∈ s.dom) (hat : a ≤ t) : t ∈ s.dom := by
  rcases hk : s.k with _ | _ | _ <;> simp only [Sec.dom, hk, Set.mem_Ioi, Set.mem_univ] at ha ⊢ <;> linarith

lemma lin_side (s : Sec) (hk : s.k ≠ .ell) (a b t : ℝ) (ha : a ∈ s.dom) (hb : b ∈ s.dom) (ht : t ∈ s.dom) :
    ∃ g : ℝ, 0 < g ∧ side (s.pt a) (s.pt b) (s.pt t) = det s.u s.v * ((b - a) * (t - a) * (t - b)) * g := by
  rcases hk' : s.k with _ | _ | _
  · exact absurd hk' hk
  · refine ⟨1, one_pos, ?_⟩
    simp only [Sec.pt, hk']
    rw [side_coord]; ring
  · simp only [Sec.dom, hk', Set.mem_Ioi] at ha hb ht
    refine ⟨1 / (a * b * t), by positivity, ?_⟩
    simp only [Sec.pt, hk']
    rw [side_coord]; field_simp; ring

lemma lin_inj (s : Sec) (hs : s.ok) (hk : s.k ≠ .ell) {a b : ℝ} (h : s.pt a = s.pt b) : a = b := by
  have h0 := congrArg (fun X : Pt => X 0) h
  have h1 := congrArg (fun X : Pt => X 1) h
  rcases hk' : s.k with _ | _ | _
  · exact absurd hk' hk
  all_goals
    simp only [Sec.pt, hk'] at h0 h1
    simp at h0 h1
    have : (a - b) * det s.u s.v = 0 := by
      unfold det; linear_combination (s.v 1) * h0 - (s.v 0) * h1
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hs

lemma lin_pair_ord (s : Sec) (hs : s.ok) (hk : s.k ≠ .ell) (a b r : ℝ) (ha : a ∈ s.dom) (hb : b ∈ s.dom)
    (hr : r ∈ s.dom) (hab : a < b) (hra : r ≠ a) (hrb : r ≠ b) :
    (Mid s (s.pt a) (s.pt b) (s.pt r) ↔ (a < r ∧ r < b)) ∧
    (¬ (a < r ∧ r < b) → Opp s (s.pt a) (s.pt b) (s.pt r)) ∧ side (s.pt a) (s.pt b) (s.pt r) ≠ 0 := by
  have hArc : IsArc s (s.pt a) (s.pt b) (s.pt '' Set.Ioo a b) :=
    (isArc_lin s hk _ _ _).2 ⟨a, ha, b, hb, hab, Or.inl ⟨rfl, rfl⟩, rfl⟩
  have hdet : det s.u s.v ≠ 0 := hs
  obtain ⟨g, hg, hside⟩ := lin_side s hk a b r ha hb hr
  refine ⟨⟨?_, fun h => ⟨_, hArc, r, h, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨α, hα, hR⟩
    obtain ⟨a', ha', b', hb', hab', hPQ, rfl⟩ := (isArc_lin s hk _ _ _).1 hα
    obtain ⟨t, ⟨ht1, ht2⟩, htr⟩ := hR
    have htr' := lin_inj s hs hk htr
    rcases hPQ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := lin_inj s hs hk e1; have := lin_inj s hs hk e2
      subst_vars; exact ⟨ht1, ht2⟩
    · have := lin_inj s hs hk e1; have := lin_inj s hs hk e2
      subst_vars; exact absurd hab' (by linarith)
  · intro h
    have hm : (a + b) / 2 ∈ s.dom := dom_conv s ha (by linarith)
    obtain ⟨g1, hg1, hside1⟩ := lin_side s hk a b ((a + b) / 2) ha hb hm
    refine ⟨_, hArc, s.pt ((a + b) / 2), ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    rw [hside1, hside]
    have hr' : 0 < (r - a) * (r - b) := by
      rcases lt_or_gt_of_ne hra with h1 | h1
      · nlinarith
      · have : b < r := by
          by_contra hc; push Not at hc
          exact h ⟨h1, lt_of_le_of_ne hc hrb⟩
        nlinarith
    have hm' : ((a + b) / 2 - a) * ((a + b) / 2 - b) < 0 := by nlinarith
    have e : det s.u s.v * ((b - a) * ((a + b) / 2 - a) * ((a + b) / 2 - b)) * g1 *
        (det s.u s.v * ((b - a) * (r - a) * (r - b)) * g) =
        (det s.u s.v ^ 2 * (b - a) ^ 2 * g1 * g) * (((a + b) / 2 - a) * ((a + b) / 2 - b)) *
          ((r - a) * (r - b)) := by ring
    rw [e]
    have hpos : 0 < det s.u s.v ^ 2 * (b - a) ^ 2 * g1 * g := by
      have : 0 < b - a := by linarith
      positivity
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos hm') hr'
  · rw [hside]
    exact mul_ne_zero (mul_ne_zero hdet (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.ne')
      (sub_ne_zero.mpr hra)) (sub_ne_zero.mpr hrb))) hg.ne'

lemma mid_swap_lin (s : Sec) (hk : s.k ≠ .ell) (P Q R : Pt) : Mid s P Q R → Mid s Q P R := by
  rintro ⟨α, h, hR⟩
  obtain ⟨a, ha, b, hb, hab, hPQ, rfl⟩ := (isArc_lin s hk _ _ _).1 h
  exact ⟨_, (isArc_lin s hk _ _ _).2 ⟨a, ha, b, hb, hab, hPQ.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩), rfl⟩, hR⟩

lemma opp_swap_lin (s : Sec) (hk : s.k ≠ .ell) (P Q R : Pt) : Opp s P Q R → Opp s Q P R := by
  rintro ⟨α, h, X, hX, hneg⟩
  obtain ⟨a, ha, b, hb, hab, hPQ, rfl⟩ := (isArc_lin s hk _ _ _).1 h
  refine ⟨_, (isArc_lin s hk _ _ _).2 ⟨a, ha, b, hb, hab, hPQ.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩), rfl⟩, X, hX, ?_⟩
  rw [side_swap P Q X, side_swap P Q R, neg_mul_neg]; exact hneg

lemma lin_pair (s : Sec) (hs : s.ok) (hk : s.k ≠ .ell) (p q r : ℝ) (hp : p ∈ s.dom) (hq : q ∈ s.dom)
    (hr : r ∈ s.dom) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (Mid s (s.pt p) (s.pt q) (s.pt r) ↔ B p q r) ∧ (¬ B p q r → Opp s (s.pt p) (s.pt q) (s.pt r)) ∧
      side (s.pt p) (s.pt q) (s.pt r) ≠ 0 := by
  rcases lt_or_gt_of_ne hpq with h | h
  · obtain ⟨h1, h2, h3⟩ := lin_pair_ord s hs hk p q r hp hq hr h (Ne.symm hpr) (Ne.symm hqr)
    refine ⟨?_, fun hb => h2 (fun hc => hb (Or.inl hc)), h3⟩
    rw [h1]; unfold B
    constructor
    · exact Or.inl
    · rintro (hc | ⟨hc1, hc2⟩)
      · exact hc
      · exact absurd h (by linarith)
  · obtain ⟨h1, h2, h3⟩ := lin_pair_ord s hs hk q p r hq hp hr h (Ne.symm hqr) (Ne.symm hpr)
    refine ⟨?_, fun hb => opp_swap_lin s hk _ _ _ (h2 (fun hc => hb (Or.inr hc))), ?_⟩
    · constructor
      · intro hm
        have := (h1.1 (mid_swap_lin s hk _ _ _ hm)); exact Or.inr this
      · rintro (⟨hc1, hc2⟩ | hc)
        · exact absurd h (by linarith)
        · exact mid_swap_lin s hk _ _ _ (h1.2 hc)
    · rw [side_swap]; exact neg_ne_zero.mpr h3

lemma ell_mod (s : Sec) (hk : s.k = .ell) (a w : ℝ) : s.pt (toIcoMod two_pi_pos a w) = s.pt w := by
  have hper : ∀ n : ℤ, s.pt (w - n * (2 * π)) = s.pt w := by
    intro n; simp [Sec.pt, hk, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  have : toIcoMod two_pi_pos a w = w - (toIcoDiv two_pi_pos a w : ℝ) * (2 * π) := by
    rw [← zsmul_eq_mul]; rfl
  rw [this, hper]

lemma side_ell (s : Sec) (hk : s.k = .ell) (a b t : ℝ) : side (s.pt a) (s.pt b) (s.pt t) =
    det s.u s.v * (4 * Real.sin ((b - a) / 2) * Real.sin ((t - a) / 2) * Real.sin ((t - b) / 2)) := by
  simp only [Sec.pt, hk]
  rw [side_coord]
  simp only [Real.cos_sub_cos, Real.sin_sub_sin]
  have h : Real.sin ((t - b) / 2) = Real.sin ((t + a) / 2) * Real.cos ((b + a) / 2) -
      Real.cos ((t + a) / 2) * Real.sin ((b + a) / 2) := by
    rw [← Real.sin_sub]; congr 1; ring
  rw [h]; ring

lemma sin_in (a b t : ℝ) (h1 : a < t) (h2 : t < b) (h3 : b < a + 2 * π) :
    Real.sin ((t - a) / 2) * Real.sin ((t - b) / 2) < 0 := by
  have s2 : 0 < Real.sin ((t - a) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have : 0 < Real.sin ((b - t) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : (t - b) / 2 = -((b - t) / 2) := by ring
  rw [e, Real.sin_neg]; nlinarith

lemma sin_out (a b t : ℝ) (hab : a < b) (h1 : b < t) (h2 : t < a + 2 * π) :
    0 < Real.sin ((t - a) / 2) * Real.sin ((t - b) / 2) :=
  mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

lemma ell_pair (s : Sec) (hs : s.ok) (hk : s.k = .ell) (P Q R : Pt) (hP : P ∈ s.curve) (hQ : Q ∈ s.curve)
    (hR : R ∈ s.curve) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    Mid s P Q R ∧ Opp s P Q R ∧ side P Q R ≠ 0 := by
  obtain ⟨p, -, rfl⟩ := hP
  obtain ⟨q, -, rfl⟩ := hQ
  obtain ⟨r, -, rfl⟩ := hR
  have hdet : det s.u s.v ≠ 0 := hs
  rw [← ell_mod s hk p q, ← ell_mod s hk p r] at *
  have hbm := toIcoMod_mem_Ico two_pi_pos p q
  have hcm := toIcoMod_mem_Ico two_pi_pos p r
  set b := toIcoMod two_pi_pos p q
  set c := toIcoMod two_pi_pos p r
  obtain ⟨hb1, hb2⟩ := hbm
  obtain ⟨hc1, hc2⟩ := hcm
  have hpb : p < b := lt_of_le_of_ne hb1 (fun h => hPQ (by rw [h]))
  have hpc : p < c := lt_of_le_of_ne hc1 (fun h => hPR (by rw [h]))
  have hbc : b ≠ c := fun h => hQR (by rw [h])
  have arc1 : IsArc s (s.pt p) (s.pt b) (s.pt '' Set.Ioo p b) := by
    simp only [IsArc, hk]; exact ⟨p, b, hpb, hb2, rfl, rfl, Or.inl rfl⟩
  have arc2 : IsArc s (s.pt p) (s.pt b) (s.pt '' Set.Ioo b (p + 2 * π)) := by
    simp only [IsArc, hk]; exact ⟨p, b, hpb, hb2, rfl, rfl, Or.inr rfl⟩
  have S : 0 < Real.sin ((b - p) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have key : ∀ x y : ℝ, side (s.pt p) (s.pt b) (s.pt x) * side (s.pt p) (s.pt b) (s.pt y) =
      (16 * det s.u s.v ^ 2 * Real.sin ((b - p) / 2) ^ 2) *
        (Real.sin ((x - p) / 2) * Real.sin ((x - b) / 2)) * (Real.sin ((y - p) / 2) * Real.sin ((y - b) / 2)) := by
    intro x y; rw [side_ell s hk, side_ell s hk]; ring
  have hpos : 0 < 16 * det s.u s.v ^ 2 * Real.sin ((b - p) / 2) ^ 2 := by positivity
  have hne : ∀ x, Real.sin ((x - p) / 2) * Real.sin ((x - b) / 2) ≠ 0 →
      side (s.pt p) (s.pt b) (s.pt x) ≠ 0 := by
    intro x hx; rw [side_ell s hk]
    have : 4 * Real.sin ((b - p) / 2) * Real.sin ((x - p) / 2) * Real.sin ((x - b) / 2) =
        (4 * Real.sin ((b - p) / 2)) * (Real.sin ((x - p) / 2) * Real.sin ((x - b) / 2)) := by ring
    rw [this]; exact mul_ne_zero hdet (mul_ne_zero (by positivity) hx)
  rcases lt_or_gt_of_ne hbc.symm with h | h
  · have hc := sin_in p b c hpc h hb2
    have hm := sin_out p b ((b + (p + 2 * π)) / 2) hpb (by linarith) (by linarith)
    refine ⟨⟨_, arc1, c, ⟨hpc, h⟩, rfl⟩, ⟨_, arc2, s.pt ((b + (p + 2 * π)) / 2), ⟨(b + (p + 2 * π)) / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩, hne c hc.ne⟩
    rw [key]; exact mul_neg_of_pos_of_neg (mul_pos hpos hm) hc
  · have hc := sin_out p b c hpb h hc2
    have hm := sin_in p b ((p + b) / 2) (by linarith) (by linarith) hb2
    refine ⟨⟨_, arc2, c, ⟨h, hc2⟩, rfl⟩, ⟨_, arc1, s.pt ((p + b) / 2), ⟨(p + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩, hne c hc.ne'⟩
    rw [key]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos hm) hc

lemma three_facts (s : Sec) (hs : s.ok) (P Q R : Pt) (hP : P ∈ s.curve) (hQ : Q ∈ s.curve) (hR : R ∈ s.curve)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    (side P Q R ≠ 0 ∧ side Q R P ≠ 0 ∧ side P R Q ≠ 0) ∧
    (Mid s P Q R ∨ Opp s P Q R) ∧ (Mid s Q R P ∨ Opp s Q R P) ∧ (Mid s P R Q ∨ Opp s P R Q) ∧
    (Mid s P Q R ∨ Mid s Q R P ∨ Mid s P R Q) ∧
    ((¬(Mid s P Q R ∧ Mid s Q R P) ∧ ¬(Mid s P Q R ∧ Mid s P R Q) ∧ ¬(Mid s Q R P ∧ Mid s P R Q)) ∨
      (Opp s P Q R ∧ Opp s Q R P ∧ Opp s P R Q)) := by
  by_cases hk : s.k = .ell
  · have h1 := ell_pair s hs hk P Q R hP hQ hR hPQ hPR hQR
    have h2 := ell_pair s hs hk Q R P hQ hR hP hQR hPQ.symm hPR.symm
    have h3 := ell_pair s hs hk P R Q hP hR hQ hPR hPQ hQR.symm
    tauto
  · obtain ⟨p, hp, rfl⟩ := hP
    obtain ⟨q, hq, rfl⟩ := hQ
    obtain ⟨r, hr, rfl⟩ := hR
    have pq : p ≠ q := fun h => hPQ (by rw [h])
    have pr : p ≠ r := fun h => hPR (by rw [h])
    have qr : q ≠ r := fun h => hQR (by rw [h])
    have h1 := lin_pair s hs hk p q r hp hq hr pq pr qr
    have h2 := lin_pair s hs hk q r p hq hr hp qr pq.symm pr.symm
    have h3 := lin_pair s hs hk p r q hp hr hq pr pq qr.symm
    have o := order3 p q r pq pr qr
    rw [h1.1, h2.1, h3.1]
    exact ⟨⟨h1.2.2, h2.2.2, h3.2.2⟩, (em _).imp_right h1.2.1, (em _).imp_right h2.2.1, (em _).imp_right h3.2.1,
      o.1, Or.inl o.2⟩

end Ha

open Ha

/-- apollonius-conics-books-i-iv-iv-26: "If some of the said lines [sections of a cone or circumferences of a circle]
touch one another at one point, they do not meet one another at other points more than two." -/
def c01 : Prop :=
  ∀ K L : Sec, K.ok → L.ok → K.curve ≠ L.curve → ∀ A : Pt, TouchEach K L A →
    ∀ X ∈ K.curve ∩ L.curve, ∀ Y ∈ K.curve ∩ L.curve, ∀ Z ∈ K.curve ∩ L.curve,
      X ≠ A → Y ≠ A → Z ≠ A → X = Y ∨ X = Z ∨ Y = Z

/-- apollonius-conics-books-i-iv-iv-27: "If some of the aforesaid lines touch one another at two points, they do not
meet one another at another." -/
def c02 : Prop :=
  ∀ K L : Sec, K.ok → L.ok → K.curve ≠ L.curve → ∀ A B : Pt, A ≠ B → TouchEach K L A → TouchEach K L B →
    K.curve ∩ L.curve ⊆ {A, B}

/-- apollonius-conics-books-i-iv-iv-28 (case in the proof of IV.27): "But if ΓΗ is parallel to the tangents at the
points Α, Β, as on the ellipse in the second figure, joining ΑΒ we shall say that it will be a diameter of the
sections ... which is absurd. Therefore the lines do not meet one another at another point, but only at Α, Β."
Two sections touching one another at `A`, `B` with parallel tangents there meet only at `A`, `B`. -/
def c03 : Prop :=
  ∀ K L : Sec, K.ok → L.ok → K.curve ≠ L.curve → ∀ A B τ : Pt, A ≠ B →
    TouchLine K A τ → TouchLine L A τ → TouchLine K B τ → TouchLine L B τ →
    K.curve ∩ L.curve ⊆ {A, B}

/-- apollonius-conics-books-i-iv-iv-29 (case in the proof of IV.27): "Now let Γ be between the points of contact, as
in the third figure. ... which is impossible. And similarly also, if the tangents are parallel, the impossibility
will be shown in the same way as above." Two sections touching one another at `A`, `B` have no common point on an
arc of the first between the points of contact. -/
def c04 : Prop :=
  ∀ K L : Sec, K.ok → L.ok → K.curve ≠ L.curve → ∀ A B : Pt, A ≠ B → TouchEach K L A → TouchEach K L B →
    ∀ α : Set Pt, IsArc K A B α → ∀ Γ ∈ α, Γ ∉ L.curve

/-- apollonius-conics-books-i-iv-iv-30: "A parabola will not touch a parabola at more points than one." -/
def c05 : Prop :=
  ∀ K L : Sec, K.ok → L.ok → K.k = .par → L.k = .par → K.curve ≠ L.curve →
    ∀ A B : Pt, TouchEach K L A → TouchEach K L B → A = B

/-- apollonius-conics-books-i-iv-iv-31: "A parabola will not touch a hyperbola at two points, falling outside it." -/
def c06 : Prop :=
  ∀ K L : Sec, K.ok → L.ok → K.k = .par → L.k = .hyp →
    ¬ ∃ A B : Pt, A ≠ B ∧ TouchEach K L A ∧ TouchEach K L B ∧
      ∃ ε > 0, ∀ X ∈ K.curve, (dist X A < ε ∨ dist X B < ε) → X ∉ L.within

/-- apollonius-conics-books-i-iv-iv-32: "A parabola will not touch an ellipse or circumference of a circle at two
points, falling inside it." -/
def c07 : Prop :=
  ∀ K L : Sec, K.ok → L.ok → K.k = .par → L.k = .ell →
    ¬ ∃ A B : Pt, A ≠ B ∧ TouchEach K L A ∧ TouchEach K L B ∧
      ∃ ε > 0, ∀ X ∈ K.curve, (dist X A < ε ∨ dist X B < ε) → X ∈ L.curve ∪ L.within

/-- apollonius-conics-books-i-iv-iv-33: "A hyperbola having the same centre as a hyperbola will not touch it at two
points." -/
def c08 : Prop :=
  ∀ K L : Sec, K.ok → L.ok → K.k = .hyp → L.k = .hyp → K.O = L.O → K.curve ≠ L.curve →
    ¬ ∃ A B : Pt, A ≠ B ∧ TouchEach K L A ∧ TouchEach K L B

/-- apollonius-conics-books-i-iv-iv-34: "If an ellipse touches an ellipse or circumference of a circle at two
points, having the same centre, the line joining the points of contact will pass through the centre." -/
def c09 : Prop :=
  ∀ K L : Sec, K.ok → L.ok → K.k = .ell → L.k = .ell → K.O = L.O → K.curve ≠ L.curve →
    ∀ A B : Pt, A ≠ B → TouchEach K L A → TouchEach K L B → K.O ∈ line[ℝ, A, B]

/-- apollonius-conics-books-i-iv-iv-35: "A section of a cone or circumference of a circle will not meet a section of
a cone or circumference of a circle, not having its convex parts toward the same side, at more than two points." -/
def c10 : Prop :=
  ∀ K L : Sec, K.ok → L.ok → K.curve ≠ L.curve →
    (∀ P ∈ K.curve ∩ L.curve, ∀ Q ∈ K.curve ∩ L.curve, P ≠ Q → ¬ SameConcave K L P Q) →
    ∀ X ∈ K.curve ∩ L.curve, ∀ Y ∈ K.curve ∩ L.curve, ∀ Z ∈ K.curve ∩ L.curve, X = Y ∨ X = Z ∨ Y = Z

theorem c10_true : c10 := by
  intro K L hK hL _ hyp X hX Y hY Z hZ
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hXY, hXZ, hYZ⟩ := hne
  obtain ⟨⟨s1, s2, s3⟩, fK⟩ := three_facts K hK X Y Z hX.1 hY.1 hZ.1 hXY hXZ hYZ
  obtain ⟨-, fL⟩ := three_facts L hL X Y Z hX.2 hY.2 hZ.2 hXY hXZ hYZ
  have n1 := hyp X hX Y hY hXY
  have n2 := hyp Y hY Z hZ hYZ
  have n3 := hyp X hX Z hZ hXZ
  have m1 := fun h1 h2 => same_of_mid K L X Y Z h1 h2 s1
  have m2 := fun h1 h2 => same_of_mid K L Y Z X h1 h2 s2
  have m3 := fun h1 h2 => same_of_mid K L X Z Y h1 h2 s3
  have o1 := same_of_opp K L X Y Z
  have o2 := same_of_opp K L Y Z X
  have o3 := same_of_opp K L X Z Y
  have cof1 : ¬ Mid K X Y Z → Mid L X Y Z := fun na =>
    fL.1.resolve_right (fun e => n1 (o1 (fK.1.resolve_left na) e))
  have cof2 : ¬ Mid K Y Z X → Mid L Y Z X := fun na =>
    fL.2.1.resolve_right (fun e => n2 (o2 (fK.2.1.resolve_left na) e))
  have cof3 : ¬ Mid K X Z Y → Mid L X Z Y := fun na =>
    fL.2.2.1.resolve_right (fun e => n3 (o3 (fK.2.2.1.resolve_left na) e))
  rcases fK.2.2.2.2 with ⟨k12, k13, k23⟩ | ⟨d1, d2, d3⟩
  · rcases fL.2.2.2.2 with ⟨l12, l13, l23⟩ | ⟨e1, e2, _⟩
    · rcases fK.2.2.2.1 with a1 | a2 | a3
      · exact l23 ⟨cof2 (fun a2 => k12 ⟨a1, a2⟩), cof3 (fun a3 => k13 ⟨a1, a3⟩)⟩
      · exact l13 ⟨cof1 (fun a1 => k12 ⟨a1, a2⟩), cof3 (fun a3 => k23 ⟨a2, a3⟩)⟩
      · exact l12 ⟨cof1 (fun a1 => k13 ⟨a1, a3⟩), cof2 (fun a2 => k23 ⟨a2, a3⟩)⟩
    · exact k12 ⟨fK.1.resolve_right (fun d => n1 (o1 d e1)), fK.2.1.resolve_right (fun d => n2 (o2 d e2))⟩
  · rcases fK.2.2.2.1 with a | a | a
    · exact n1 (m1 a (fL.1.resolve_right (fun e => n1 (o1 d1 e))))
    · exact n2 (m2 a (fL.2.1.resolve_right (fun e => n2 (o2 d2 e))))
    · exact n3 (m3 a (fL.2.2.1.resolve_right (fun e => n3 (o3 d3 e))))

/-- apollonius-conics-books-i-iv-iv-36: "If a section of a cone or circumference of a circle meets one of the
opposite sections at two points, and the lines between the meeting points have their concave parts toward the same
side, the line produced beyond the meeting points will not meet the other of the opposite sections." -/
def c11 : Prop :=
  ∀ K H : Sec, K.ok → H.ok → H.k = .hyp → K.curve ≠ H.curve → K.curve ≠ H.opp.curve →
    ∀ A Z : Pt, A ≠ Z → A ∈ K.curve ∩ H.curve → Z ∈ K.curve ∩ H.curve →
    ∀ α β : Set Pt, IsArc K A Z α → IsArc H A Z β →
      (∃ X ∈ α, ∃ Y ∈ β, 0 < side A Z X * side A Z Y) →
      ∀ W ∈ K.curve, W ∉ α → W ∉ H.opp.curve

theorem c11_true : c11 := by
  intro K H _ hH hh _ _ A Z _ _ _ α β hα hβ ⟨X, hX, Y, hY, hXY⟩ W hW hWα hWo
  have h1 := arc_side K A Z α hα X hX W hW hWα
  have h2 := opp_side H hH hh A Z β hβ Y hY W hWo
  have e : (side A Z X * side A Z Y) * (side A Z Y * side A Z W) =
      side A Z Y ^ 2 * (side A Z X * side A Z W) := by ring
  have := mul_pos hXY h2
  rw [e] at this
  nlinarith [sq_nonneg (side A Z Y)]

/-- apollonius-conics-books-i-iv-iv-37: "If a section of a cone or circumference of a circle meets one of the
opposite sections, it will not meet the remaining one at more than two points." -/
def c12 : Prop :=
  ∀ K H : Sec, K.ok → H.ok → H.k = .hyp → K.curve ≠ H.curve → K.curve ≠ H.opp.curve →
    (K.curve ∩ H.curve).Nonempty →
    ∀ X ∈ K.curve ∩ H.opp.curve, ∀ Y ∈ K.curve ∩ H.opp.curve, ∀ Z ∈ K.curve ∩ H.opp.curve,
      X = Y ∨ X = Z ∨ Y = Z

/-- apollonius-conics-books-i-iv-iv-38: "A section of a cone or circumference of a circle will not meet the opposite
sections at more than four points." -/
def c13 : Prop :=
  ∀ K H : Sec, K.ok → H.ok → H.k = .hyp → K.curve ≠ H.curve → K.curve ≠ H.opp.curve →
    ∀ f : Fin 5 → Pt, (∀ i, f i ∈ K.curve ∩ (H.curve ∪ H.opp.curve)) → ¬ Function.Injective f

/-- apollonius-conics-books-i-iv-iv-39: "If a section of a cone or circumference of a circle touches one of the
opposite sections with its concave parts, it will not meet the other of the opposite sections." -/
def c14 : Prop :=
  ∀ K H : Sec, K.ok → H.ok → H.k = .hyp → K.curve ≠ H.curve → K.curve ≠ H.opp.curve →
    ∀ A : Pt, TouchEach K H A → (∃ ε > 0, ∀ X ∈ K.curve, dist X A < ε → X ∈ H.curve ∪ H.within) →
      K.curve ∩ H.opp.curve = ∅

/-- apollonius-conics-books-i-iv-iv-40: "If a section of a cone or circumference of a circle touches each of the
opposite sections at one point, it will not meet the opposite sections at another." -/
def c15 : Prop :=
  ∀ K H : Sec, K.ok → H.ok → H.k = .hyp → K.curve ≠ H.curve → K.curve ≠ H.opp.curve →
    ∀ A B : Pt, TouchEach K H A → TouchEach K H.opp B → K.curve ∩ (H.curve ∪ H.opp.curve) ⊆ {A, B}

/-- apollonius-conics-books-i-iv-iv-41: "If a hyperbola meets one of the opposite sections at two points, having its
convex parts reversed, the section opposite to it will not meet the other of the opposite sections." -/
def c16 : Prop :=
  ∀ G H : Sec, G.ok → H.ok → G.k = .hyp → H.k = .hyp → G.curve ≠ H.curve → G.curve ≠ H.opp.curve →
    ∀ A B : Pt, A ≠ B → A ∈ G.curve ∩ H.curve → B ∈ G.curve ∩ H.curve → Reversed G H A B →
      G.opp.curve ∩ H.opp.curve = ∅

/-- apollonius-conics-books-i-iv-iv-42: "If a hyperbola meets each of the opposite sections, the section opposite to
it will meet neither of the opposite sections at two points." -/
def c17 : Prop :=
  ∀ G H : Sec, G.ok → H.ok → G.k = .hyp → H.k = .hyp → G.curve ≠ H.curve → G.curve ≠ H.opp.curve →
    (G.curve ∩ H.curve).Nonempty → (G.curve ∩ H.opp.curve).Nonempty →
    (∀ X ∈ G.opp.curve ∩ H.curve, ∀ Y ∈ G.opp.curve ∩ H.curve, X = Y) ∧
    (∀ X ∈ G.opp.curve ∩ H.opp.curve, ∀ Y ∈ G.opp.curve ∩ H.opp.curve, X = Y)

/-- apollonius-conics-books-i-iv-iv-43: "If a hyperbola cuts each of the opposite sections at two points, having its
convex parts reversed toward each, the section opposite to it will meet none of the opposite sections." -/
def c18 : Prop :=
  ∀ G H : Sec, G.ok → H.ok → G.k = .hyp → H.k = .hyp → G.curve ≠ H.curve → G.curve ≠ H.opp.curve →
    ∀ A B C D : Pt, A ≠ B → C ≠ D → A ∈ G.curve ∩ H.curve → B ∈ G.curve ∩ H.curve →
      C ∈ G.curve ∩ H.opp.curve → D ∈ G.curve ∩ H.opp.curve → Reversed G H A B → Reversed G H.opp C D →
      G.opp.curve ∩ (H.curve ∪ H.opp.curve) = ∅

/-- apollonius-conics-books-i-iv-iv-44: "If a hyperbola cuts one of the opposite sections at four points, the section
opposite to it will not meet the other of the opposite sections." -/
def c19 : Prop :=
  ∀ G H : Sec, G.ok → H.ok → G.k = .hyp → H.k = .hyp → G.curve ≠ H.curve → G.curve ≠ H.opp.curve →
    ∀ f : Fin 4 → Pt, Function.Injective f → (∀ i, f i ∈ G.curve ∩ H.curve) →
      G.opp.curve ∩ H.opp.curve = ∅

/-- apollonius-conics-books-i-iv-iv-45: "If a hyperbola meets one of the opposite sections at two points, having its
concave parts toward the same side with it, and the other at one point, the section opposite to it will meet neither
of the opposite sections." -/
def c20 : Prop :=
  ∀ G H : Sec, G.ok → H.ok → G.k = .hyp → H.k = .hyp → G.curve ≠ H.curve → G.curve ≠ H.opp.curve →
    ∀ A B C : Pt, A ≠ B → A ∈ G.curve ∩ H.curve → B ∈ G.curve ∩ H.curve → SameConcave G H A B →
      C ∈ G.curve ∩ H.opp.curve → G.opp.curve ∩ (H.curve ∪ H.opp.curve) = ∅

/-- apollonius-conics-books-i-iv-iv-46: "If a hyperbola meets one of the opposite sections at three points, the
section opposite to it will not meet the other of the opposite sections except at one point." -/
def c21 : Prop :=
  ∀ G H : Sec, G.ok → H.ok → G.k = .hyp → H.k = .hyp → G.curve ≠ H.curve → G.curve ≠ H.opp.curve →
    ∀ A B C : Pt, A ≠ B → A ≠ C → B ≠ C → A ∈ G.curve ∩ H.curve → B ∈ G.curve ∩ H.curve →
      C ∈ G.curve ∩ H.curve →
      ∀ X ∈ G.opp.curve ∩ H.opp.curve, ∀ Y ∈ G.opp.curve ∩ H.opp.curve, X = Y

/-- apollonius-conics-books-i-iv-iv-47: "If a hyperbola touches one of the opposite sections and cuts the other at
two points, the section opposite to it will meet none of the opposite sections." -/
def c22 : Prop :=
  ∀ G H : Sec, G.ok → H.ok → G.k = .hyp → H.k = .hyp → G.curve ≠ H.curve → G.curve ≠ H.opp.curve →
    ∀ A B C : Pt, TouchEach G H A → B ≠ C → B ∈ G.curve ∩ H.opp.curve → C ∈ G.curve ∩ H.opp.curve →
      G.opp.curve ∩ (H.curve ∪ H.opp.curve) = ∅

/-- apollonius-conics-books-i-iv-iv-48: "If a hyperbola touches one of the opposite sections at one point and meets it
at two, the section opposite to it will not meet the opposite one." -/
def c23 : Prop :=
  ∀ G H : Sec, G.ok → H.ok → G.k = .hyp → H.k = .hyp → G.curve ≠ H.curve → G.curve ≠ H.opp.curve →
    ∀ A B C : Pt, TouchEach G H A → A ≠ B → A ≠ C → B ≠ C → B ∈ G.curve ∩ H.curve → C ∈ G.curve ∩ H.curve →
      G.opp.curve ∩ H.opp.curve = ∅

/-- apollonius-conics-books-i-iv-iv-49: "If a hyperbola touching one of the opposite sections meets it at another
point, the section opposite to it will not meet the other of the opposite sections at more points than one." -/
def c24 : Prop :=
  ∀ G H : Sec, G.ok → H.ok → G.k = .hyp → H.k = .hyp → G.curve ≠ H.curve → G.curve ≠ H.opp.curve →
    ∀ A B : Pt, TouchEach G H A → A ≠ B → B ∈ G.curve ∩ H.curve →
      ∀ X ∈ G.opp.curve ∩ H.opp.curve, ∀ Y ∈ G.opp.curve ∩ H.opp.curve, X = Y

/-- apollonius-conics-books-i-iv-iv-50: "If a hyperbola touches one of the opposite sections at one point, the section
opposite to it will not meet the other of the opposite sections at more points than two." -/
def c25 : Prop :=
  ∀ G H : Sec, G.ok → H.ok → G.k = .hyp → H.k = .hyp → G.curve ≠ H.curve → G.curve ≠ H.opp.curve →
    ∀ A : Pt, TouchEach G H A →
      ∀ X ∈ G.opp.curve ∩ H.opp.curve, ∀ Y ∈ G.opp.curve ∩ H.opp.curve, ∀ Z ∈ G.opp.curve ∩ H.opp.curve,
        X = Y ∨ X = Z ∨ Y = Z

end OldestOpen.Listed.r3u22
