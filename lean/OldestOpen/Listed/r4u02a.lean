import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# r4u02, half a: Apollonius, *Cutting off of a Ratio* I, loci 4–6 (Halley's Latin, 1706)

Conventions (not fixed by the rules):
* The plane is `Pt`. Every configuration of these loci is two straight lines meeting at `E`; we write them
  `L₁ = {E + x u}` and `L₂ = {E + y v}` with `u`, `v` linearly independent (any two distinct lines through `E`).
  `L₁` is the line carrying the given point `Z = E + z u` (`z > 0`), `L₂` the line on which the given point is `E`
  itself. The point of a figure `E + x u + y v` is `Ha.pt E u v x y`; nothing is placed on axes, `u`, `v` are any
  independent vectors, so this is the general configuration.
* The given point `H = E + a u + b v`, `b > 0` (the sign of `v` is chosen so). The parallel through `H` to `L₂`
  meets `L₁` at `E + a u` (Halley's `Λ` in locus 4, `Z` itself in locus 5 (`a = z`), `Θ` in locus 6).
  Locus 4: `a < 0` (`H` in the angle on the far side of `L₂` from `Z`). Locus 5: `a = z`. Locus 6: `a > z`
  (the parallel falls beyond `Z`).
* A line through `H` *cuts* `L₁` at `X = E + x u` and `L₂` at `Y = E + y v` (`Ha.cut`: `Y` lies on the line `XH`).
  It cuts off the ratio `EY : ZX` (`Ha.rat`), the segment of `L₂` from `E` to that of `L₁` from `Z` (Halley's
  letters for these two points change from case to case; the ratio is always this one).
* A *case* is fixed by the two rays named in the text: an open interval of `x` (the ray or segment on `L₁`) and a
  sign of `y` (the ray of `L₂`); these are the sets and predicates passed to `Ha.Ln`. The rays are: locus 4,
  case 1 `x > z`, `y > 0`; case 2 `0 < x < z`, `y > 0`; case 3 `a < x < 0`, `y < 0`; case 4 `x < a`, `y > 0`.
  Locus 5: case 1 `x > z`, `y > 0`; case 2 `0 < x < z`, `y < 0`; case 3 `x < 0`, `y > 0`. Locus 6: case 1 `x > a`,
  `y > 0`; case 2 `z < x < a`, `y < 0`; case 3 `0 < x < z`, `y < 0`; case 4 `x < 0`, `y > 0`.
* A line through `H` is determined by its point `X` on `L₁`; "only one line" is uniqueness of `x`.
* "Lines nearer to `E`": the text compares two lines by the segments `EY` they cut from `E` (Locus 6 case 1:
  "nearer to `E`, as the line `OP`", whose `EP` is the smaller); so a line is nearer to `E` when its `EY` is shorter.
  "Lines nearer to the extreme line `HK`": its point on `L₁` is nearer to that of `HK`, on the same side.
* A given ratio is a positive real `r`; "applying to a line a rectangle deficient (exceeding) by a square" gives a
  point strictly inside (outside) the segment, with the stated product of distances. Auxiliary points the text
  constructs on `L₁` (`P`, `M`, `Λ`) are placed on the side the analysis puts them, and given by their distance.
* A problem ("to draw through `H` a line cutting off the given ratio") also asserts the constructibility of its
  lines (R6): `Ha.ConSol` says that every line of the case cutting off a ratio given as the ratio of two segments
  `M₁M₂ : N₁N₂` meets `L₁` at a point constructible from `E`, `Z`, the point `E + v` of `L₂`, `H` and the ends of the
  two segments.
* A "construction" of the limiting ratio (records c11, c18, c25) is stated as the property of the points its recipe
  defines.
-/

namespace OldestOpen.Listed.r4u02

open OldestOpen.Euclid

namespace Ha

/-- The point `E + x u + y v`. -/
def pt (E u v : Pt) (x y : ℝ) : Pt := E + x • u + y • v

/-- The straight line through `H = pt a b` and the point `pt x 0` of `L₁` meets `L₂` at `pt 0 y`. -/
def cut (E u v : Pt) (a b x y : ℝ) : Prop :=
  pt E u v 0 y ∈ line[ℝ, pt E u v x 0, pt E u v a b]

/-- The ratio `EY : ZX` cut off, `Y = pt 0 y`, `X = pt x 0`, `Z = pt z 0`. -/
noncomputable def rat (E u v : Pt) (z x y : ℝ) : ℝ :=
  dist E (pt E u v 0 y) / dist (pt E u v z 0) (pt E u v x 0)

/-- A line through `H` of the case `(s, S)`: it cuts `L₁` at `pt x 0` with `x ∈ s`, and `L₂` at `pt 0 y` with
`S y`. -/
def Ln (E u v : Pt) (a b : ℝ) (s : Set ℝ) (S : ℝ → Prop) (x y : ℝ) : Prop :=
  x ∈ s ∧ S y ∧ cut E u v a b x y

/-- `pt x 0` is the point on `L₁` of a line through `H` of the case `(s, S)` cutting off the ratio `r`. -/
def Sol (E u v : Pt) (a b z r : ℝ) (s : Set ℝ) (S : ℝ → Prop) (x : ℝ) : Prop :=
  ∃ y, Ln E u v a b s S x y ∧ rat E u v z x y = r

/-! ### Reduction to one real variable -/

/-- The scaled ratio cut off by the line through `H` and `pt x 0`. -/
noncomputable def G (a b z x : ℝ) : ℝ := b * |x| / (|x - a| * |x - z|)

/-- The scaled segment `EY` cut off by the line through `H` and `pt x 0`. -/
noncomputable def Hh (a b x : ℝ) : ℝ := b * |x| / |x - a|

lemma dist_pt (E u v : Pt) (x y x' y' : ℝ) :
    dist (pt E u v x y) (pt E u v x' y') = ‖(x - x') • u + (y - y') • v‖ := by
  rw [dist_eq_norm]; congr 1; unfold pt; module

lemma d_xx (E u v : Pt) (x x' : ℝ) : dist (pt E u v x 0) (pt E u v x' 0) = |x - x'| * ‖u‖ := by
  rw [dist_pt]; simp [norm_smul]

lemma d_E (E u v : Pt) (x : ℝ) : dist (pt E u v x 0) E = |x| * ‖u‖ := by
  rw [dist_eq_norm]; unfold pt; simp [norm_smul]

lemma d_Ey (E u v : Pt) (y : ℝ) : dist E (pt E u v 0 y) = |y| * ‖v‖ := by
  rw [dist_comm, dist_eq_norm]; unfold pt; simp [norm_smul]

lemma d_H (E u v : Pt) (a b : ℝ) : dist (pt E u v a 0) (pt E u v a b) = |b| * ‖v‖ := by
  rw [dist_pt]; simp [norm_smul]

lemma cut_iff {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b x y : ℝ} (hx : x ≠ a) :
    cut E u v a b x y ↔ y = b * x / (x - a) := by
  have hxa : x - a ≠ 0 := sub_ne_zero.2 hx
  unfold cut
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, hs⟩
    rw [AffineMap.lineMap_apply_module] at hs
    have key : ((1 - s) * x + s * a) • u + (s * b - y) • v = 0 := by
      rw [← sub_eq_zero.2 hs]; unfold pt; module
    obtain ⟨h1, h2⟩ := (LinearIndependent.pair_iff.1 h) _ _ key
    rw [eq_div_iff hxa]
    linear_combination (-b) * h1 - (x - a) * h2
  · intro hy
    refine ⟨x / (x - a), ?_⟩
    rw [AffineMap.lineMap_apply_module]
    have h1 : (1 - x / (x - a)) * x + x / (x - a) * a = 0 := by field_simp; ring
    have h2 : x / (x - a) * b = y := by rw [hy]; ring
    unfold pt
    calc (1 - x / (x - a)) • (E + x • u + (0:ℝ) • v) + (x / (x - a)) • (E + a • u + b • v)
        = E + ((1 - x / (x - a)) * x + x / (x - a) * a) • u + (x / (x - a) * b) • v := by module
      _ = E + (0:ℝ) • u + y • v := by rw [h1, h2]

lemma nu_pos {u v : Pt} (h : LinearIndependent ℝ ![u, v]) : 0 < ‖u‖ :=
  norm_pos_iff.2 (by simpa using h.ne_zero 0)

lemma nv_pos {u v : Pt} (h : LinearIndependent ℝ ![u, v]) : 0 < ‖v‖ :=
  norm_pos_iff.2 (by simpa using h.ne_zero 1)

/-- On a line through `H`, `EY` and the ratio cut off, in terms of `x`. -/
lemma ln_facts {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b z x y : ℝ} (hb : 0 < b)
    (hxa : x ≠ a) (hxz : x ≠ z) (hc : cut E u v a b x y) :
    dist E (pt E u v 0 y) = ‖v‖ * Hh a b x ∧ rat E u v z x y = ‖v‖ / ‖u‖ * G a b z x := by
  rw [cut_iff h hxa] at hc
  subst hc
  have hu := nu_pos h
  have h1 : 0 < |x - a| := abs_pos.2 (sub_ne_zero.2 hxa)
  have h2 : 0 < |x - z| := abs_pos.2 (sub_ne_zero.2 hxz)
  have ey : dist E (pt E u v 0 (b * x / (x - a))) = ‖v‖ * Hh a b x := by
    rw [d_Ey, Hh, abs_div, abs_mul, abs_of_pos hb]; ring
  refine ⟨ey, ?_⟩
  rw [rat, ey, d_xx, abs_sub_comm, Hh, G]
  field_simp

/-- The solutions of a case, in terms of `x`. -/
lemma sol_iff {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b z r x : ℝ} {s : Set ℝ} {S : ℝ → Prop}
    (hb : 0 < b) (hxa : x ≠ a) (hxz : x ≠ z) (hS : S (b * x / (x - a))) :
    Sol E u v a b z r s S x ↔ x ∈ s ∧ r * ‖u‖ / ‖v‖ * (|x - a| * |x - z|) = b * |x| := by
  have hu := nu_pos h
  have hv := nv_pos h
  have h1 : 0 < |x - a| := abs_pos.2 (sub_ne_zero.2 hxa)
  have h2 : 0 < |x - z| := abs_pos.2 (sub_ne_zero.2 hxz)
  have key : ∀ y, cut E u v a b x y → (rat E u v z x y = r ↔
      r * ‖u‖ / ‖v‖ * (|x - a| * |x - z|) = b * |x|) := by
    intro y hc
    rw [(ln_facts h hb hxa hxz hc).2, G]
    constructor
    · intro e; rw [← e]; field_simp
    · intro e; rw [← e]; field_simp
  constructor
  · rintro ⟨y, ⟨hs, -, hc⟩, hr⟩
    exact ⟨hs, (key y hc).1 hr⟩
  · rintro ⟨hs, e⟩
    have hc : cut E u v a b x (b * x / (x - a)) := (cut_iff h hxa).2 rfl
    exact ⟨_, ⟨hs, hS, hc⟩, (key _ hc).2 e⟩

/-- Uniqueness from strict monotonicity of `G` on the case. -/
lemma uniq_of {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b z r : ℝ} {s : Set ℝ} {S : ℝ → Prop}
    (hb : 0 < b) (hr : 0 < r) (hs : ∀ x ∈ s, x ≠ a ∧ x ≠ z ∧ S (b * x / (x - a)))
    (hG : StrictMonoOn (G a b z) s ∨ StrictAntiOn (G a b z) s)
    (hex : ∀ c, 0 < c → ∃ x ∈ s, c * (|x - a| * |x - z|) = b * |x|) :
    ∃! x, Sol E u v a b z r s S x := by
  have hu := nu_pos h
  have hv := nv_pos h
  have hGc : ∀ x ∈ s, (Sol E u v a b z r s S x ↔ G a b z x = r * ‖u‖ / ‖v‖) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hs x hx
    rw [sol_iff (E := E) (r := r) (S := S) h hb h1 h2 h3, G]
    have p1 : 0 < |x - a| := abs_pos.2 (sub_ne_zero.2 h1)
    have p2 : 0 < |x - z| := abs_pos.2 (sub_ne_zero.2 h2)
    rw [div_eq_iff (by positivity)]
    constructor
    · rintro ⟨-, e⟩; linarith
    · intro e; exact ⟨hx, by linarith⟩
  obtain ⟨x, hx, e⟩ := hex (r * ‖u‖ / ‖v‖) (by positivity)
  refine ⟨x, ?_, ?_⟩
  · have := (sol_iff (E := E) (r := r) (S := S) h hb (hs x hx).1 (hs x hx).2.1 (hs x hx).2.2).2 ⟨hx, e⟩
    exact this
  · intro x' hx'
    have hx's : x' ∈ s := by obtain ⟨_, ⟨hm, _⟩, _⟩ := hx'; exact hm
    have e1 := (hGc x' hx's).1 hx'
    have e2 := (hGc x hx).1 ((sol_iff (E := E) (r := r) (S := S) h hb (hs x hx).1 (hs x hx).2.1 (hs x hx).2.2).2 ⟨hx, e⟩)
    rcases hG with hG | hG
    · exact hG.injOn hx's hx (e1.trans e2.symm)
    · exact hG.injOn hx's hx (e1.trans e2.symm)

/-- The comparison clause "lines nearer to `E` cut off greater/smaller ratios", from monotonicity. -/
lemma near_of {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b z : ℝ} {s : Set ℝ} {S : ℝ → Prop}
    (hb : 0 < b) (hs : ∀ x ∈ s, x ≠ a ∧ x ≠ z) {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : Ln E u v a b s S x₁ y₁) (h2 : Ln E u v a b s S x₂ y₂) :
    (dist E (pt E u v 0 y₁) < dist E (pt E u v 0 y₂) ↔ Hh a b x₁ < Hh a b x₂) ∧
    (rat E u v z x₁ y₁ < rat E u v z x₂ y₂ ↔ G a b z x₁ < G a b z x₂) := by
  have hu := nu_pos h
  have hv := nv_pos h
  obtain ⟨d1, r1⟩ := ln_facts h hb (hs _ h1.1).1 (hs _ h1.1).2 h1.2.2
  obtain ⟨d2, r2⟩ := ln_facts h hb (hs _ h2.1).1 (hs _ h2.1).2 h2.2.2
  rw [d1, d2, r1, r2]
  exact ⟨mul_lt_mul_iff_right₀ hv, mul_lt_mul_iff_right₀ (by positivity)⟩


/-- `G` and the equation of a solution. -/
lemma G_eq_iff {a b z c x : ℝ} (hxa : x ≠ a) (hxz : x ≠ z) :
    G a b z x = c ↔ c * (|x - a| * |x - z|) = b * |x| := by
  have p1 : 0 < |x - a| := abs_pos.2 (sub_ne_zero.2 hxa)
  have p2 : 0 < |x - z| := abs_pos.2 (sub_ne_zero.2 hxz)
  rw [G, div_eq_iff (by positivity)]
  constructor <;> intro e <;> linarith

/-- The solutions of a case are the zeros of `G - c`. -/
lemma sol_G {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b z r x : ℝ} {s : Set ℝ} {S : ℝ → Prop}
    (hb : 0 < b) (hs : ∀ x ∈ s, x ≠ a ∧ x ≠ z ∧ S (b * x / (x - a))) :
    Sol E u v a b z r s S x ↔ x ∈ s ∧ G a b z x = r * ‖u‖ / ‖v‖ := by
  constructor
  · intro hx
    have hxs : x ∈ s := by obtain ⟨_, ⟨hm, _⟩, _⟩ := hx; exact hm
    obtain ⟨h1, h2, h3⟩ := hs x hxs
    rw [sol_iff h hb h1 h2 h3] at hx
    exact ⟨hxs, (G_eq_iff h1 h2).2 hx.2⟩
  · rintro ⟨hxs, e⟩
    obtain ⟨h1, h2, h3⟩ := hs x hxs
    rw [sol_iff h hb h1 h2 h3]
    exact ⟨hxs, (G_eq_iff h1 h2).1 e⟩

/-- A solution with an auxiliary point `W = pt w 0` such that `ΛH : ZW` is the given ratio. -/
lemma sol_aux {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b z r x w : ℝ} {s : Set ℝ} {S : ℝ → Prop}
    (hb : 0 < b) (hr : 0 < r) (hs : ∀ x ∈ s, x ≠ a ∧ x ≠ z ∧ S (b * x / (x - a)))
    (hx : Sol E u v a b z r s S x)
    (hd : dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v w 0)) :
    x ∈ s ∧ |x - a| * |x - z| = |z - w| * |x| := by
  have hu := nu_pos h
  have hv := nv_pos h
  have hxs : x ∈ s := by obtain ⟨_, ⟨hm, _⟩, _⟩ := hx; exact hm
  obtain ⟨h1, h2, h3⟩ := hs x hxs
  rw [sol_iff h hb h1 h2 h3] at hx
  obtain ⟨-, e1⟩ := hx
  rw [d_H, d_xx, abs_of_pos hb] at hd
  rw [div_mul_eq_mul_div, div_eq_iff hv.ne'] at e1
  refine ⟨hxs, ?_⟩
  apply mul_left_cancel₀ (show r * ‖u‖ ≠ 0 by positivity)
  linear_combination e1 + |x| * hd

/-- The intermediate value theorem in the form used. -/
lemma ivt {f : ℝ → ℝ} (hf : Continuous f) {l h : ℝ} (hlh : l < h) (hs : f l * f h < 0) :
    ∃ x, l < x ∧ x < h ∧ f x = 0 := by
  have hc : ContinuousOn f (Set.Icc l h) := hf.continuousOn
  rcases lt_or_gt_of_ne (show f l ≠ 0 from fun e => by rw [e, zero_mul] at hs; exact lt_irrefl _ hs)
    with hl | hl
  · have hh : 0 < f h := by
      by_contra hh; push Not at hh; nlinarith
    obtain ⟨x, ⟨h1, h2⟩, hx⟩ := intermediate_value_Ioo hlh.le hc ⟨hl, hh⟩
    exact ⟨x, h1, h2, hx⟩
  · have hh : f h < 0 := by
      by_contra hh; push Not at hh; nlinarith
    obtain ⟨x, ⟨h1, h2⟩, hx⟩ := intermediate_value_Ioo' hlh.le hc ⟨hh, hl⟩
    exact ⟨x, h1, h2, hx⟩

lemma root {a b z c l h : ℝ} (hlh : l < h)
    (hl : c * (|l - a| * |l - z|) - b * |l| < 0) (hh : 0 < c * (|h - a| * |h - z|) - b * |h|) :
    ∃ x, l < x ∧ x < h ∧ c * (|x - a| * |x - z|) = b * |x| := by
  obtain ⟨x, h1, h2, e⟩ := ivt (f := fun x => c * (|x - a| * |x - z|) - b * |x|) (by fun_prop) hlh
    (mul_neg_of_neg_of_pos hl hh)
  exact ⟨x, h1, h2, by have e' : c * (|x - a| * |x - z|) - b * |x| = 0 := e; linarith⟩

lemma root' {a b z c l h : ℝ} (hlh : l < h)
    (hl : 0 < c * (|l - a| * |l - z|) - b * |l|) (hh : c * (|h - a| * |h - z|) - b * |h| < 0) :
    ∃ x, l < x ∧ x < h ∧ c * (|x - a| * |x - z|) = b * |x| := by
  obtain ⟨x, h1, h2, e⟩ := ivt (f := fun x => c * (|x - a| * |x - z|) - b * |x|) (by fun_prop) hlh
    (mul_neg_of_pos_of_neg hl hh)
  exact ⟨x, h1, h2, by have e' : c * (|x - a| * |x - z|) - b * |x| = 0 := e; linarith⟩

macro "abs_simp" : tactic =>
  `(tactic| repeat (first | rw [abs_of_pos (by linarith)] | rw [abs_of_neg (by linarith)] |
      simp only [sub_self, abs_zero, mul_zero, zero_mul]))

/-! ### The cases, in one real variable -/

lemma L4c1 {a b z : ℝ} (hz : 0 < z) (ha : a < 0) (hb : 0 < b) :
    (∀ x ∈ Set.Ioi z, x ≠ a ∧ x ≠ z ∧ (0 < b * x / (x - a))) ∧
    StrictAntiOn (G a b z) (Set.Ioi z) ∧ StrictMonoOn (Hh a b) (Set.Ioi z) ∧
    (∀ c, 0 < c → ∃ x ∈ Set.Ioi z, c * (|x - a| * |x - z|) = b * |x|) := by
  refine ⟨fun x (hx : z < x) => ⟨by linarith, by linarith, div_pos (by nlinarith) (by linarith)⟩,
    ?_, ?_, ?_⟩
  · intro x₁ (h1 : z < x₁) x₂ (h2 : z < x₂) h12
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < x₁ * x₂ - a * z by nlinarith))]
  · intro x₁ (h1 : z < x₁) x₂ (h2 : z < x₂) h12
    simp only [Hh]; abs_simp
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (neg_pos.2 ha))]
  · intro c hc
    have hbc : 0 < b / c := div_pos hb hc
    have key : c * ((z + b / c - a) * (z + b / c - z)) = b * (z + b / c) - a * b := by
      field_simp; ring
    obtain ⟨x, h1, -, e⟩ := root (a := a) (b := b) (z := z) (c := c) (l := z) (h := z + b / c)
      (by linarith) (by abs_simp; nlinarith) (by abs_simp; nlinarith [mul_pos hb (neg_pos.2 ha)])
    exact ⟨x, h1, e⟩

lemma L4c2 {a b z : ℝ} (hz : 0 < z) (ha : a < 0) (hb : 0 < b) :
    (∀ x ∈ Set.Ioo 0 z, x ≠ a ∧ x ≠ z ∧ (0 < b * x / (x - a))) ∧
    StrictMonoOn (G a b z) (Set.Ioo 0 z) ∧ StrictMonoOn (Hh a b) (Set.Ioo 0 z) ∧
    (∀ c, 0 < c → ∃ x ∈ Set.Ioo 0 z, c * (|x - a| * |x - z|) = b * |x|) := by
  refine ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.2],
    div_pos (by nlinarith [hx.1]) (by linarith [hx.1])⟩, ?_, ?_, ?_⟩
  · intro x₁ h1 x₂ h2 h12
    obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < x₁ * x₂ - a * z by nlinarith))]
  · intro x₁ h1 x₂ h2 h12
    obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
    simp only [Hh]; abs_simp
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (neg_pos.2 ha))]
  · intro c hc
    obtain ⟨x, h1, h2, e⟩ := root' (a := a) (b := b) (z := z) (c := c) (l := 0) (h := z)
      hz (by abs_simp; nlinarith [mul_pos (mul_pos hc (neg_pos.2 ha)) hz]) (by abs_simp; nlinarith)
    exact ⟨x, ⟨h1, h2⟩, e⟩

lemma L4c3 {a b z : ℝ} (hz : 0 < z) (ha : a < 0) (hb : 0 < b) :
    (∀ x ∈ Set.Ioo a 0, x ≠ a ∧ x ≠ z ∧ (b * x / (x - a) < 0)) ∧
    StrictAntiOn (G a b z) (Set.Ioo a 0) ∧ StrictAntiOn (Hh a b) (Set.Ioo a 0) ∧
    (∀ c, 0 < c → ∃ x ∈ Set.Ioo a 0, c * (|x - a| * |x - z|) = b * |x|) := by
  refine ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.2],
    div_neg_of_neg_of_pos (by nlinarith [hx.2]) (by linarith [hx.1])⟩, ?_, ?_, ?_⟩
  · intro x₁ h1 x₂ h2 h12
    obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < x₁ * x₂ - a * z by nlinarith))]
  · intro x₁ h1 x₂ h2 h12
    obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
    simp only [Hh]; abs_simp
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (neg_pos.2 ha))]
  · intro c hc
    obtain ⟨x, h1, h2, e⟩ := root (a := a) (b := b) (z := z) (c := c) (l := a) (h := 0)
      ha (by abs_simp; nlinarith [mul_pos hb (neg_pos.2 ha)])
      (by abs_simp; nlinarith [mul_pos (mul_pos hc (neg_pos.2 ha)) hz])
    exact ⟨x, ⟨h1, h2⟩, e⟩

lemma L4c4 {a b z : ℝ} (hz : 0 < z) (ha : a < 0) (hb : 0 < b) :
    (∀ x ∈ Set.Iio a, x ≠ a ∧ x ≠ z ∧ (0 < b * x / (x - a))) ∧
    StrictMonoOn (G a b z) (Set.Iio a) ∧ StrictMonoOn (Hh a b) (Set.Iio a) ∧
    (∀ c, 0 < c → ∃ x ∈ Set.Iio a, c * (|x - a| * |x - z|) = b * |x|) := by
  refine ⟨fun x (hx : x < a) => ⟨by linarith, by linarith,
    div_pos_of_neg_of_neg (by nlinarith) (by linarith)⟩, ?_, ?_, ?_⟩
  · intro x₁ (h1 : x₁ < a) x₂ (h2 : x₂ < a) h12
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < x₁ * x₂ - a * z by nlinarith))]
  · intro x₁ (h1 : x₁ < a) x₂ (h2 : x₂ < a) h12
    simp only [Hh]; abs_simp
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (neg_pos.2 ha))]
  · intro c hc
    have hbc : 0 < b / c := div_pos hb hc
    have key : c * ((-(2 * a - b / c - a)) * (-(2 * a - b / c - z))) - b * (-(2 * a - b / c)) =
        b * z - a * b - c * a * z + 2 * c * a ^ 2 := by
      field_simp; ring
    obtain ⟨x, -, h2, e⟩ := root' (a := a) (b := b) (z := z) (c := c) (l := 2 * a - b / c) (h := a)
      (by linarith) (by
        abs_simp
        nlinarith [mul_pos hb hz, mul_pos hb (neg_pos.2 ha), mul_pos (mul_pos hc (neg_pos.2 ha)) hz,
          mul_pos hc (mul_pos (neg_pos.2 ha) (neg_pos.2 ha))])
      (by abs_simp; nlinarith [mul_pos hb (neg_pos.2 ha)])
    exact ⟨x, h2, e⟩

/-- The comparison clause from the monotonicity of `Hh` and `G` on a case. -/
lemma near {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b z : ℝ} {s : Set ℝ} {S : ℝ → Prop}
    (hb : 0 < b) (hs : ∀ x ∈ s, x ≠ a ∧ x ≠ z)
    (hHG : ∀ x₁ ∈ s, ∀ x₂ ∈ s, Hh a b x₁ < Hh a b x₂ → G a b z x₂ < G a b z x₁)
    {x₁ y₁ x₂ y₂ : ℝ} (h1 : Ln E u v a b s S x₁ y₁) (h2 : Ln E u v a b s S x₂ y₂)
    (hd : dist E (pt E u v 0 y₁) < dist E (pt E u v 0 y₂)) :
    rat E u v z x₂ y₂ < rat E u v z x₁ y₁ := by
  rw [(near_of h hb hs h2 h1).2]
  exact hHG _ h1.1 _ h2.1 ((near_of h hb hs h1 h2).1.1 hd)

lemma near' {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b z : ℝ} {s : Set ℝ} {S : ℝ → Prop}
    (hb : 0 < b) (hs : ∀ x ∈ s, x ≠ a ∧ x ≠ z)
    (hHG : ∀ x₁ ∈ s, ∀ x₂ ∈ s, Hh a b x₁ < Hh a b x₂ → G a b z x₁ < G a b z x₂)
    {x₁ y₁ x₂ y₂ : ℝ} (h1 : Ln E u v a b s S x₁ y₁) (h2 : Ln E u v a b s S x₂ y₂)
    (hd : dist E (pt E u v 0 y₁) < dist E (pt E u v 0 y₂)) :
    rat E u v z x₁ y₁ < rat E u v z x₂ y₂ := by
  rw [(near_of h hb hs h1 h2).2]
  exact hHG _ h1.1 _ h2.1 ((near_of h hb hs h1 h2).1.1 hd)

lemma L5c1 {b z : ℝ} (hz : 0 < z) (hb : 0 < b) :
    (∀ x ∈ Set.Ioi z, x ≠ z ∧ x ≠ z ∧ (0 < b * x / (x - z))) ∧
    StrictAntiOn (G z b z) (Set.Ioi z) ∧ StrictAntiOn (Hh z b) (Set.Ioi z) ∧
    (∀ c, 0 < c → ∃ x ∈ Set.Ioi z, c * (|x - z| * |x - z|) = b * |x|) := by
  refine ⟨fun x (hx : z < x) => ⟨by linarith, by linarith, div_pos (by nlinarith) (by linarith)⟩,
    ?_, ?_, ?_⟩
  · intro x₁ (h1 : z < x₁) x₂ (h2 : z < x₂) h12
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < x₁ * x₂ - z * z by nlinarith))]
  · intro x₁ (h1 : z < x₁) x₂ (h2 : z < x₂) h12
    simp only [Hh]; abs_simp
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) hz)]
  · intro c hc
    have hbc : 0 < b / c := div_pos hb hc
    have key : c * ((2 * z + b / c - z) * (2 * z + b / c - z)) - b * (2 * z + b / c) = c * z ^ 2 := by
      field_simp; ring
    obtain ⟨x, h1, -, e⟩ := root (a := z) (b := b) (z := z) (c := c) (l := z) (h := 2 * z + b / c)
      (by linarith) (by abs_simp; nlinarith) (by abs_simp; nlinarith [mul_pos hc (mul_pos hz hz)])
    exact ⟨x, h1, e⟩

lemma L5c2 {b z : ℝ} (hz : 0 < z) (hb : 0 < b) :
    (∀ x ∈ Set.Ioo 0 z, x ≠ z ∧ x ≠ z ∧ (b * x / (x - z) < 0)) ∧
    StrictMonoOn (G z b z) (Set.Ioo 0 z) ∧ StrictMonoOn (Hh z b) (Set.Ioo 0 z) ∧
    (∀ c, 0 < c → ∃ x ∈ Set.Ioo 0 z, c * (|x - z| * |x - z|) = b * |x|) := by
  refine ⟨fun x hx => ⟨by linarith [hx.2], by linarith [hx.2],
    div_neg_of_pos_of_neg (by nlinarith [hx.1]) (by linarith [hx.2])⟩, ?_, ?_, ?_⟩
  · intro x₁ h1 x₂ h2 h12
    obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < z * z - x₁ * x₂ by nlinarith))]
  · intro x₁ h1 x₂ h2 h12
    obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
    simp only [Hh]; abs_simp
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) hz)]
  · intro c hc
    obtain ⟨x, h1, h2, e⟩ := root' (a := z) (b := b) (z := z) (c := c) (l := 0) (h := z)
      hz (by abs_simp; nlinarith [mul_pos hc (mul_pos hz hz)]) (by abs_simp; nlinarith)
    exact ⟨x, ⟨h1, h2⟩, e⟩

/-- Locus 5, case 3: `G` rises up to `x = -z` and falls after it; its greatest value is `b / (4 z)`. -/
lemma L5c3 {b z : ℝ} (hz : 0 < z) (hb : 0 < b) :
    (∀ x ∈ Set.Iio 0, x ≠ z ∧ x ≠ z ∧ (0 < b * x / (x - z))) ∧
    StrictMonoOn (G z b z) (Set.Iic (-z)) ∧ StrictAntiOn (G z b z) (Set.Ico (-z) 0) ∧
    G z b z (-z) = b / (4 * z) ∧
    (∀ c, 0 < c → c < b / (4 * z) →
      (∃ x, x < -z ∧ c * (|x - z| * |x - z|) = b * |x|) ∧
      (∃ x, -z < x ∧ x < 0 ∧ c * (|x - z| * |x - z|) = b * |x|)) := by
  refine ⟨fun x (hx : x < 0) => ⟨by linarith, by linarith,
    div_pos_of_neg_of_neg (by nlinarith) (by linarith)⟩, ?_, ?_, ?_, ?_⟩
  · intro x₁ (h1 : x₁ ≤ -z) x₂ (h2 : x₂ ≤ -z) h12
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < x₁ * x₂ - z * z by nlinarith))]
  · intro x₁ h1 x₂ h2 h12
    obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < z * z - x₁ * x₂ by nlinarith))]
  · simp only [G]; abs_simp; field_simp; ring
  · intro c hc hcm
    have hbc : 0 < b / c := div_pos hb hc
    have hm : c * (4 * z) < b := by rwa [lt_div_iff₀ (by positivity)] at hcm
    have key : c * ((-(-z - b / c - z)) * (-(-z - b / c - z))) - b * (-(-z - b / c)) =
        4 * c * z ^ 2 + 3 * b * z := by
      field_simp; ring
    constructor
    · obtain ⟨x, -, h2, e⟩ := root' (a := z) (b := b) (z := z) (c := c) (l := -z - b / c) (h := -z)
        (by linarith) (by abs_simp; nlinarith [mul_pos hc (mul_pos hz hz), mul_pos hb hz])
        (by abs_simp; nlinarith)
      exact ⟨x, h2, e⟩
    · obtain ⟨x, h1, h2, e⟩ := root (a := z) (b := b) (z := z) (c := c) (l := -z) (h := 0)
        (by linarith) (by abs_simp; nlinarith) (by abs_simp; nlinarith [mul_pos hc (mul_pos hz hz)])
      exact ⟨x, h1, h2, e⟩

lemma L6c1 {a b z : ℝ} (hz : 0 < z) (hza : z < a) (hb : 0 < b) :
    (∀ x ∈ Set.Ioi a, x ≠ a ∧ x ≠ z ∧ (0 < b * x / (x - a))) ∧
    StrictAntiOn (G a b z) (Set.Ioi a) ∧ StrictAntiOn (Hh a b) (Set.Ioi a) ∧
    (∀ c, 0 < c → ∃ x ∈ Set.Ioi a, c * (|x - a| * |x - z|) = b * |x|) := by
  refine ⟨fun x (hx : a < x) => ⟨by linarith, by linarith, div_pos (by nlinarith) (by linarith)⟩,
    ?_, ?_, ?_⟩
  · intro x₁ (h1 : a < x₁) x₂ (h2 : a < x₂) h12
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < x₁ * x₂ - a * z by nlinarith))]
  · intro x₁ (h1 : a < x₁) x₂ (h2 : a < x₂) h12
    simp only [Hh]; abs_simp
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < a by linarith))]
  · intro c hc
    have hbc : 0 < b / c := div_pos hb hc
    have key : c * ((2 * a + b / c - a) * (2 * a + b / c - z)) - b * (2 * a + b / c) =
        (c * a + b) * (a - z) + c * a ^ 2 := by
      field_simp; ring
    obtain ⟨x, h1, -, e⟩ := root (a := a) (b := b) (z := z) (c := c) (l := a) (h := 2 * a + b / c)
      (by linarith) (by abs_simp; nlinarith)
      (by abs_simp; nlinarith [mul_pos (show 0 < c * a + b by nlinarith) (sub_pos.2 hza),
        mul_pos hc (mul_pos (show 0 < a by linarith) (show 0 < a by linarith))])
    exact ⟨x, h1, e⟩

/-- Locus 6, case 2: `G` falls down to the mean proportional `k` and rises after it; its least value is
`b / (a + z - 2 k)`. -/
lemma L6c2 {a b z k : ℝ} (hz : 0 < z) (hza : z < a) (hb : 0 < b) (hk : 0 < k) (hkk : k ^ 2 = a * z) :
    z < k ∧ k < a ∧ 0 < a + z - 2 * k ∧
    (∀ x ∈ Set.Ioo z a, x ≠ a ∧ x ≠ z ∧ (b * x / (x - a) < 0)) ∧
    StrictAntiOn (G a b z) (Set.Ioc z k) ∧ StrictMonoOn (G a b z) (Set.Ico k a) ∧
    G a b z k = b / (a + z - 2 * k) ∧
    (∀ c, b / (a + z - 2 * k) < c →
      (∃ x, z < x ∧ x < k ∧ c * (|x - a| * |x - z|) = b * |x|) ∧
      (∃ x, k < x ∧ x < a ∧ c * (|x - a| * |x - z|) = b * |x|)) := by
  have hzk : z < k := by nlinarith
  have hka : k < a := by nlinarith
  have hd : 0 < a + z - 2 * k := by nlinarith [sq_nonneg (a - k), sq_nonneg (k - z)]
  refine ⟨hzk, hka, hd, fun x hx => ⟨by linarith [hx.2], by linarith [hx.1],
    div_neg_of_pos_of_neg (by nlinarith [hx.1]) (by linarith [hx.2])⟩, ?_, ?_, ?_, ?_⟩
  · intro x₁ h1 x₂ h2 h12
    obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < a * z - x₁ * x₂ by nlinarith))]
  · intro x₁ h1 x₂ h2 h12
    obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < x₁ * x₂ - a * z by nlinarith))]
  · simp only [G]; abs_simp
    rw [div_eq_div_iff (mul_pos (by linarith) (by linarith)).ne' hd.ne']
    linear_combination (-b) * hkk
  · intro c hc
    have hm : b < c * (a + z - 2 * k) := by rwa [div_lt_iff₀ hd] at hc
    have hFk : 0 < c * ((a - k) * (k - z)) - b * k := by
      have : (a - k) * (k - z) = k * (a + z - 2 * k) := by linear_combination hkk
      rw [this]; nlinarith
    constructor
    · obtain ⟨x, h1, h2, e⟩ := root (a := a) (b := b) (z := z) (c := c) (l := z) (h := k)
        hzk (by abs_simp; nlinarith) (by abs_simp; linarith)
      exact ⟨x, h1, h2, e⟩
    · obtain ⟨x, h1, h2, e⟩ := root' (a := a) (b := b) (z := z) (c := c) (l := k) (h := a)
        hka (by abs_simp; linarith) (by abs_simp; nlinarith)
      exact ⟨x, h1, h2, e⟩

lemma L6c3 {a b z : ℝ} (hz : 0 < z) (hza : z < a) (hb : 0 < b) :
    (∀ x ∈ Set.Ioo 0 z, x ≠ a ∧ x ≠ z ∧ (b * x / (x - a) < 0)) ∧
    StrictMonoOn (G a b z) (Set.Ioo 0 z) ∧ StrictMonoOn (Hh a b) (Set.Ioo 0 z) ∧
    (∀ c, 0 < c → ∃ x ∈ Set.Ioo 0 z, c * (|x - a| * |x - z|) = b * |x|) := by
  refine ⟨fun x hx => ⟨by linarith [hx.2], by linarith [hx.2],
    div_neg_of_pos_of_neg (by nlinarith [hx.1]) (by linarith [hx.2])⟩, ?_, ?_, ?_⟩
  · intro x₁ h1 x₂ h2 h12
    obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < a * z - x₁ * x₂ by nlinarith))]
  · intro x₁ h1 x₂ h2 h12
    obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
    simp only [Hh]; abs_simp
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < a by linarith))]
  · intro c hc
    obtain ⟨x, h1, h2, e⟩ := root' (a := a) (b := b) (z := z) (c := c) (l := 0) (h := z)
      hz (by abs_simp; nlinarith [mul_pos hc (mul_pos (show 0 < a by linarith) hz)])
      (by abs_simp; nlinarith)
    exact ⟨x, ⟨h1, h2⟩, e⟩

/-- Locus 6, case 4: `G` rises up to `x = -k` and falls after it; its greatest value is `b / (a + z + 2 k)`. -/
lemma L6c4 {a b z k : ℝ} (hz : 0 < z) (hza : z < a) (hb : 0 < b) (hk : 0 < k) (hkk : k ^ 2 = a * z) :
    (∀ x ∈ Set.Iio 0, x ≠ a ∧ x ≠ z ∧ (0 < b * x / (x - a))) ∧
    StrictMonoOn (G a b z) (Set.Iic (-k)) ∧ StrictAntiOn (G a b z) (Set.Ico (-k) 0) ∧
    G a b z (-k) = b / (a + z + 2 * k) ∧
    (∀ c, 0 < c → c < b / (a + z + 2 * k) →
      (∃ x, x < -k ∧ c * (|x - a| * |x - z|) = b * |x|) ∧
      (∃ x, -k < x ∧ x < 0 ∧ c * (|x - a| * |x - z|) = b * |x|)) := by
  have ha : 0 < a := by linarith
  refine ⟨fun x (hx : x < 0) => ⟨by linarith, by linarith,
    div_pos_of_neg_of_neg (by nlinarith) (by linarith)⟩, ?_, ?_, ?_, ?_⟩
  · intro x₁ (h1 : x₁ ≤ -k) x₂ (h2 : x₂ ≤ -k) h12
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < x₁ * x₂ - a * z by nlinarith))]
  · intro x₁ h1 x₂ h2 h12
    obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
    simp only [G]; abs_simp
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h12) (show 0 < a * z - x₁ * x₂ by nlinarith))]
  · simp only [G]; abs_simp
    rw [div_eq_div_iff (mul_pos (by linarith) (by linarith)).ne' (by positivity)]
    linear_combination b * hkk
  · intro c hc hcm
    have hbc : 0 < b / c := div_pos hb hc
    have hm : c * (a + z + 2 * k) < b := by rwa [lt_div_iff₀ (by positivity)] at hcm
    have hFk : c * ((a + k) * (z + k)) - b * k < 0 := by
      have : (a + k) * (z + k) = k * (a + z + 2 * k) := by linear_combination -hkk
      rw [this]; nlinarith
    have key : c * ((-(-k - b / c - a)) * (-(-k - b / c - z))) - b * (-(-k - b / c)) =
        c * a * z + c * (a + z) * (k + b / c) + c * k * (k + b / c) := by
      field_simp; ring
    constructor
    · obtain ⟨x, -, h2, e⟩ := root' (a := a) (b := b) (z := z) (c := c) (l := -k - b / c) (h := -k)
        (by linarith) (by
          abs_simp
          nlinarith [mul_pos hc (mul_pos ha hz), mul_pos (mul_pos hc (show 0 < a + z by linarith))
            (show 0 < k + b / c by linarith), mul_pos (mul_pos hc hk) (show 0 < k + b / c by linarith)])
        (by abs_simp; nlinarith)
      exact ⟨x, h2, e⟩
    · obtain ⟨x, h1, h2, e⟩ := root (a := a) (b := b) (z := z) (c := c) (l := -k) (h := 0)
        (by linarith) (by abs_simp; nlinarith) (by abs_simp; nlinarith [mul_pos hc (mul_pos ha hz)])
      exact ⟨x, h1, h2, e⟩

macro "abs_simp_at " h:ident : tactic =>
  `(tactic| repeat (first | rw [abs_of_pos (by linarith)] at $h:ident | rw [abs_of_neg (by linarith)] at $h:ident |
      simp only [sub_self, abs_zero, mul_zero, zero_mul] at $h:ident))

/-- The ratio cut off by a line of a case. -/
lemma rat_G {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b z x y : ℝ} {s : Set ℝ} {S : ℝ → Prop}
    (hb : 0 < b) (hs : ∀ x ∈ s, x ≠ a ∧ x ≠ z ∧ S (b * x / (x - a))) (hl : Ln E u v a b s S x y) :
    rat E u v z x y = ‖v‖ / ‖u‖ * G a b z x :=
  (ln_facts h hb (hs x hl.1).1 (hs x hl.1).2.1 hl.2.2).2

/-- The classification of the solutions of a case where `G` has a greatest value at `x₀`. -/
lemma peak_class {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b z r x₀ : ℝ} {s L R : Set ℝ}
    {S : ℝ → Prop} (hb : 0 < b) (hs : ∀ x ∈ s, x ≠ a ∧ x ≠ z ∧ S (b * x / (x - a)))
    (hx0 : x₀ ∈ s) (hL : StrictMonoOn (G a b z) L) (hR : StrictAntiOn (G a b z) R)
    (hsL : ∀ x ∈ s, x ≤ x₀ → x ∈ L) (hsR : ∀ x ∈ s, x₀ ≤ x → x ∈ R)
    (hex : r * ‖u‖ / ‖v‖ < G a b z x₀ → (∃ x ∈ s, x < x₀ ∧ G a b z x = r * ‖u‖ / ‖v‖) ∧
      (∃ x ∈ s, x₀ < x ∧ G a b z x = r * ‖u‖ / ‖v‖)) :
    (∀ x ∈ s, x ≠ x₀ → G a b z x < G a b z x₀) ∧
    (r * ‖u‖ / ‖v‖ = G a b z x₀ → ∀ x, Sol E u v a b z r s S x ↔ x = x₀) ∧
    (G a b z x₀ < r * ‖u‖ / ‖v‖ → ¬∃ x, Sol E u v a b z r s S x) ∧
    (r * ‖u‖ / ‖v‖ < G a b z x₀ → ∃ x₁ x₂, x₁ < x₀ ∧ x₀ < x₂ ∧ Sol E u v a b z r s S x₁ ∧
      Sol E u v a b z r s S x₂ ∧ ∀ x, Sol E u v a b z r s S x → x = x₁ ∨ x = x₂) := by
  have hmax : ∀ x ∈ s, x ≠ x₀ → G a b z x < G a b z x₀ := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hL (hsL x hx hlt.le) (hsL x₀ hx0 le_rfl) hlt
    · exact hR (hsR x₀ hx0 le_rfl) (hsR x hx hgt.le) hgt
  refine ⟨hmax, ?_, ?_, ?_⟩
  · intro hc x
    rw [sol_G h hb hs]
    constructor
    · rintro ⟨hx, e⟩
      by_contra hne
      have := hmax x hx hne
      linarith
    · rintro rfl; exact ⟨hx0, hc.symm⟩
  · rintro hc ⟨x, hx⟩
    rw [sol_G h hb hs] at hx
    obtain ⟨hxs, e⟩ := hx
    by_cases hne : x = x₀
    · subst hne; linarith
    · have := hmax x hxs hne; linarith
  · intro hc
    obtain ⟨⟨x₁, hx1, hlt1, e1⟩, ⟨x₂, hx2, hlt2, e2⟩⟩ := hex hc
    refine ⟨x₁, x₂, hlt1, hlt2, (sol_G h hb hs).2 ⟨hx1, e1⟩, (sol_G h hb hs).2 ⟨hx2, e2⟩, ?_⟩
    intro x hx
    rw [sol_G h hb hs] at hx
    obtain ⟨hxs, e⟩ := hx
    rcases lt_trichotomy x x₀ with hlt | heq | hgt
    · left; exact hL.injOn (hsL x hxs hlt.le) (hsL x₁ hx1 hlt1.le) (e.trans e1.symm)
    · subst heq; linarith
    · right; exact hR.injOn (hsR x hxs hgt.le) (hsR x₂ hx2 hlt2.le) (e.trans e2.symm)

/-- The classification of the solutions of a case where `G` has a least value at `x₀`. -/
lemma valley_class {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b z r x₀ : ℝ} {s L R : Set ℝ}
    {S : ℝ → Prop} (hb : 0 < b) (hs : ∀ x ∈ s, x ≠ a ∧ x ≠ z ∧ S (b * x / (x - a)))
    (hx0 : x₀ ∈ s) (hL : StrictAntiOn (G a b z) L) (hR : StrictMonoOn (G a b z) R)
    (hsL : ∀ x ∈ s, x ≤ x₀ → x ∈ L) (hsR : ∀ x ∈ s, x₀ ≤ x → x ∈ R)
    (hex : G a b z x₀ < r * ‖u‖ / ‖v‖ → (∃ x ∈ s, x < x₀ ∧ G a b z x = r * ‖u‖ / ‖v‖) ∧
      (∃ x ∈ s, x₀ < x ∧ G a b z x = r * ‖u‖ / ‖v‖)) :
    (∀ x ∈ s, x ≠ x₀ → G a b z x₀ < G a b z x) ∧
    (r * ‖u‖ / ‖v‖ = G a b z x₀ → ∀ x, Sol E u v a b z r s S x ↔ x = x₀) ∧
    (r * ‖u‖ / ‖v‖ < G a b z x₀ → ¬∃ x, Sol E u v a b z r s S x) ∧
    (G a b z x₀ < r * ‖u‖ / ‖v‖ → ∃ x₁ x₂, x₁ < x₀ ∧ x₀ < x₂ ∧ Sol E u v a b z r s S x₁ ∧
      Sol E u v a b z r s S x₂ ∧ ∀ x, Sol E u v a b z r s S x → x = x₁ ∨ x = x₂) := by
  have hmin : ∀ x ∈ s, x ≠ x₀ → G a b z x₀ < G a b z x := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hL (hsL x hx hlt.le) (hsL x₀ hx0 le_rfl) hlt
    · exact hR (hsR x₀ hx0 le_rfl) (hsR x hx hgt.le) hgt
  refine ⟨hmin, ?_, ?_, ?_⟩
  · intro hc x
    rw [sol_G h hb hs]
    constructor
    · rintro ⟨hx, e⟩
      by_contra hne
      have := hmin x hx hne
      linarith
    · rintro rfl; exact ⟨hx0, hc.symm⟩
  · rintro hc ⟨x, hx⟩
    rw [sol_G h hb hs] at hx
    obtain ⟨hxs, e⟩ := hx
    by_cases hne : x = x₀
    · subst hne; linarith
    · have := hmin x hxs hne; linarith
  · intro hc
    obtain ⟨⟨x₁, hx1, hlt1, e1⟩, ⟨x₂, hx2, hlt2, e2⟩⟩ := hex hc
    refine ⟨x₁, x₂, hlt1, hlt2, (sol_G h hb hs).2 ⟨hx1, e1⟩, (sol_G h hb hs).2 ⟨hx2, e2⟩, ?_⟩
    intro x hx
    rw [sol_G h hb hs] at hx
    obtain ⟨hxs, e⟩ := hx
    rcases lt_trichotomy x x₀ with hlt | heq | hgt
    · left; exact hL.injOn (hsL x hxs hlt.le) (hsL x₁ hx1 hlt1.le) (e.trans e1.symm)
    · subst heq; linarith
    · right; exact hR.injOn (hsR x hxs hgt.le) (hsR x₂ hx2 hlt2.le) (e.trans e2.symm)

lemma exc_s {p q x : ℝ} (h : 0 < (x - p) * (x - q)) : |(|p - x| - |x - q|)| = |p - q| := by
  rcases lt_or_ge p x with hp | hp
  · have hq : q < x := by by_contra hq; push Not at hq; nlinarith
    rw [abs_of_neg (by linarith : p - x < 0), abs_of_pos (by linarith : 0 < x - q),
      show -(p - x) - (x - q) = q - p by ring, abs_sub_comm]
  · have hp' : x < p := lt_of_le_of_ne hp (by rintro rfl; simp at h)
    have hq : x < q := by by_contra hq; push Not at hq; nlinarith
    rw [abs_of_pos (by linarith : 0 < p - x), abs_of_neg (by linarith : x - q < 0),
      show p - x - -(x - q) = p - q by ring]

lemma def_s {p q x : ℝ} (h : (x - p) * (x - q) < 0) : |p - x| + |x - q| = |p - q| := by
  rcases lt_or_ge p x with hp | hp
  · have hq : x < q := by by_contra hq; push Not at hq; nlinarith
    rw [abs_of_neg (by linarith : p - x < 0), abs_of_neg (by linarith : x - q < 0),
      abs_of_neg (by linarith : p - q < 0)]; ring
  · have hq : q < x := by by_contra hq; push Not at hq; nlinarith
    rw [abs_of_nonneg (by linarith : 0 ≤ p - x), abs_of_pos (by linarith : 0 < x - q),
      abs_of_pos (by linarith : 0 < p - q)]; ring

/-- A point of `L₁` outside a segment of `L₁` (exceeding application). -/
lemma exc_pt (E u v : Pt) {p q x : ℝ} (h : 0 < (x - p) * (x - q)) :
    |dist (pt E u v p 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v q 0)| =
      dist (pt E u v p 0) (pt E u v q 0) := by
  simp only [d_xx]
  rw [← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg u), exc_s h]

/-- A point of `L₁` inside a segment of `L₁` (deficient application). -/
lemma def_pt (E u v : Pt) {p q x : ℝ} (h : (x - p) * (x - q) < 0) :
    dist (pt E u v p 0) (pt E u v x 0) + dist (pt E u v x 0) (pt E u v q 0) =
      dist (pt E u v p 0) (pt E u v q 0) := by
  simp only [d_xx]
  rw [← add_mul, def_s h]

/-- A concrete independent pair, for counterexamples. -/
lemma indep01 : LinearIndependent ℝ ![(EuclideanSpace.single 0 1 : Pt), EuclideanSpace.single 1 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrArg (fun w : Pt => w 0) hst
  have h1 := congrArg (fun w : Pt => w 1) hst
  simp at h0 h1
  exact ⟨h0, h1⟩

lemma conv {nu nv r g : ℝ} (hu : 0 < nu) (hv : 0 < nv) :
    (r = nv / nu * g ↔ r * nu / nv = g) ∧ (r < nv / nu * g ↔ r * nu / nv < g) ∧
    (nv / nu * g < r ↔ g < r * nu / nv) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro e
    · rw [e]; field_simp
    · rw [← e]; field_simp
  · rw [div_lt_iff₀ hv, show nv / nu * g = (nv * g) / nu by ring, lt_div_iff₀ hu]
    constructor <;> intro e <;> linarith
  · rw [lt_div_iff₀ hv, show nv / nu * g = (nv * g) / nu by ring, div_lt_iff₀ hu]
    constructor <;> intro e <;> linarith

/-- Locus 5, case 3: the classification of its solutions about the extreme line through `pt (-z) 0`. -/
lemma L5c3_class {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {z b r : ℝ} (hz : 0 < z) (hb : 0 < b)
    (hr : 0 < r) :
    (∀ x ∈ Set.Iio 0, x ≠ -z → G z b z x < G z b z (-z)) ∧
    (r * ‖u‖ / ‖v‖ = G z b z (-z) → ∀ x, Sol E u v z b z r (Set.Iio 0) (0 < ·) x ↔ x = -z) ∧
    (G z b z (-z) < r * ‖u‖ / ‖v‖ → ¬∃ x, Sol E u v z b z r (Set.Iio 0) (0 < ·) x) ∧
    (r * ‖u‖ / ‖v‖ < G z b z (-z) → ∃ x₁ x₂, x₁ < -z ∧ -z < x₂ ∧ Sol E u v z b z r (Set.Iio 0) (0 < ·) x₁ ∧
      Sol E u v z b z r (Set.Iio 0) (0 < ·) x₂ ∧
      ∀ x, Sol E u v z b z r (Set.Iio 0) (0 < ·) x → x = x₁ ∨ x = x₂) := by
  have hu := nu_pos h
  have hv := nv_pos h
  have L := L5c3 hz hb
  exact peak_class (E := E) (r := r) (S := (0 < ·)) h hb L.1 (show -z ∈ Set.Iio 0 by simp; linarith) L.2.1 L.2.2.1
    (fun x _ hx => hx) (fun x hx hx' => ⟨hx', hx⟩) (by
      intro hc
      rw [L.2.2.2.1] at hc
      have hc0 : 0 < r * ‖u‖ / ‖v‖ := by positivity
      obtain ⟨⟨x₁, h1, e1⟩, ⟨x₂, h2, h2', e2⟩⟩ := L.2.2.2.2 _ hc0 hc
      exact ⟨⟨x₁, by simp; linarith, h1, (G_eq_iff (by linarith) (by linarith)).2 e1⟩,
        ⟨x₂, h2', h2, (G_eq_iff (by linarith) (by linarith)).2 e2⟩⟩)

lemma L6c2_class {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {z a b r k : ℝ} (hz : 0 < z) (hza : z < a)
    (hb : 0 < b) (hk : 0 < k) (hkk : k ^ 2 = a * z) :
    (∀ x ∈ Set.Ioo z a, x ≠ k → G a b z k < G a b z x) ∧
    (r * ‖u‖ / ‖v‖ = G a b z k → ∀ x, Sol E u v a b z r (Set.Ioo z a) (· < 0) x ↔ x = k) ∧
    (r * ‖u‖ / ‖v‖ < G a b z k → ¬∃ x, Sol E u v a b z r (Set.Ioo z a) (· < 0) x) ∧
    (G a b z k < r * ‖u‖ / ‖v‖ → ∃ x₁ x₂, x₁ < k ∧ k < x₂ ∧ Sol E u v a b z r (Set.Ioo z a) (· < 0) x₁ ∧
      Sol E u v a b z r (Set.Ioo z a) (· < 0) x₂ ∧
      ∀ x, Sol E u v a b z r (Set.Ioo z a) (· < 0) x → x = x₁ ∨ x = x₂) := by
  obtain ⟨hzk, hka, -, hs, hL, hR, hval, hex⟩ := L6c2 hz hza hb hk hkk
  exact valley_class h hb hs ⟨hzk, hka⟩ hL hR (fun x hx hx' => ⟨hx.1, hx'⟩) (fun x hx hx' => ⟨hx', hx.2⟩)
    (by
      intro hc
      rw [hval] at hc
      obtain ⟨⟨x₁, h1, h1', e1⟩, ⟨x₂, h2, h2', e2⟩⟩ := hex _ hc
      exact ⟨⟨x₁, ⟨h1, by linarith⟩, h1', (G_eq_iff (by linarith) (by linarith)).2 e1⟩,
        ⟨x₂, ⟨by linarith, h2'⟩, h2, (G_eq_iff (by linarith) (by linarith)).2 e2⟩⟩)

lemma L6c4_class {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {z a b r k : ℝ} (hz : 0 < z) (hza : z < a)
    (hb : 0 < b) (hr : 0 < r) (hk : 0 < k) (hkk : k ^ 2 = a * z) :
    (∀ x ∈ Set.Iio 0, x ≠ -k → G a b z x < G a b z (-k)) ∧
    (r * ‖u‖ / ‖v‖ = G a b z (-k) → ∀ x, Sol E u v a b z r (Set.Iio 0) (0 < ·) x ↔ x = -k) ∧
    (G a b z (-k) < r * ‖u‖ / ‖v‖ → ¬∃ x, Sol E u v a b z r (Set.Iio 0) (0 < ·) x) ∧
    (r * ‖u‖ / ‖v‖ < G a b z (-k) → ∃ x₁ x₂, x₁ < -k ∧ -k < x₂ ∧ Sol E u v a b z r (Set.Iio 0) (0 < ·) x₁ ∧
      Sol E u v a b z r (Set.Iio 0) (0 < ·) x₂ ∧
      ∀ x, Sol E u v a b z r (Set.Iio 0) (0 < ·) x → x = x₁ ∨ x = x₂) := by
  have hu := nu_pos h
  have hv := nv_pos h
  obtain ⟨hs, hL, hR, hval, hex⟩ := L6c4 hz hza hb hk hkk
  exact peak_class h hb hs (show -k ∈ Set.Iio 0 by simp; linarith) hL hR (fun x _ hx => hx)
    (fun x hx hx' => ⟨hx', hx⟩) (by
      intro hc
      rw [hval] at hc
      have hc0 : 0 < r * ‖u‖ / ‖v‖ := by positivity
      obtain ⟨⟨x₁, h1, e1⟩, ⟨x₂, h2, h2', e2⟩⟩ := hex _ hc0 hc
      exact ⟨⟨x₁, by simp; linarith, h1, (G_eq_iff (by linarith) (by linarith)).2 e1⟩,
        ⟨x₂, h2', h2, (G_eq_iff (by linarith) (by linarith)).2 e2⟩⟩)

/-- If the midpoint `W` of `ΘM` gives `ΘW·WM = ΘE·ZM`, then `EW` is a mean proportional between `ΘE`, `EZ`. -/
lemma mid_mean (E u v : Pt) {a z m : ℝ} (ha : 0 < a) (hz : 0 < z) (hm : 0 < m)
    (he : dist (pt E u v a 0) (pt E u v ((a + (z - m)) / 2) 0) *
        dist (pt E u v ((a + (z - m)) / 2) 0) (pt E u v (z - m) 0) =
      dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z - m) 0)) :
    dist (pt E u v ((a + (z - m)) / 2) 0) E ^ 2 = dist (pt E u v a 0) E * dist (pt E u v z 0) E := by
  simp only [d_xx, d_E] at he ⊢
  rw [abs_of_pos ha, abs_of_pos (show 0 < z - (z - m) by linarith)] at he
  have hprod : |a - (a + (z - m)) / 2| * |(a + (z - m)) / 2 - (z - m)| =
      (a - (a + (z - m)) / 2) * ((a + (z - m)) / 2 - (z - m)) := by
    rw [← abs_mul]; exact abs_of_nonneg (by nlinarith [sq_nonneg (a - z + m)])
  rw [abs_of_pos ha, abs_of_pos hz, mul_pow, sq_abs]
  linear_combination he - ‖u‖ ^ 2 * hprod

/-! ### Straightedge and compass in a frame `M, M + u, M + v` (for the constructibility of the lines found) -/

section Kon

open OldestOpen.Euclid.BookI.Prop43to46Aux (C_trans C_inter C_reflect C_apex apex sqrt3_sq mem_line_det
  dist_eq_of_sq dist_sq2 det2 ext2)

/-- A frame of constructible points. -/
private structure Fr (S : Set Pt) (M u v : Pt) : Prop where
  hM : Constructible S M
  hu : Constructible S (M + u)
  hv : Constructible S (M + v)
  hD : det2 u v ≠ 0

private lemma fr_u_ne {u v : Pt} (hD : det2 u v ≠ 0) : u ≠ 0 := by
  rintro rfl; apply hD; simp [det2]

private lemma fr_det2 {u v : Pt} (h : LinearIndependent ℝ ![u, v]) : det2 u v ≠ 0 := by
  intro hd
  have h' := LinearIndependent.pair_iff.1 h
  have e1 : (v 1) • u + (-(u 1)) • v = 0 := by
    apply ext2
    · simp only [det2] at hd; simp; linarith
    · simp; ring
  have e0 : (v 0) • u + (-(u 0)) • v = 0 := by
    apply ext2
    · simp; ring
    · simp only [det2] at hd; simp; linarith
  obtain ⟨-, b1⟩ := h' _ _ e1
  obtain ⟨-, b0⟩ := h' _ _ e0
  have hu : u = 0 := ext2 (by simp; linarith) (by simp; linarith)
  have := (h' 1 0 (by simp [hu])).1
  norm_num at this

private lemma fr_tr0 {S : Set Pt} {M u v : Pt} (hM : Constructible S M) (hu : Constructible S (M + u))
    (hv : Constructible S (M + v)) (hD : det2 u v ≠ 0) {x : ℝ} (hx : Constructible S (M + x • u)) :
    Constructible S (M + x • v) := by
  have hd := C_trans hu hv hx
  refine C_inter hM hv hx hd ?_ ?_ ?_
  · have : det2 (M + v - M) (M + x • u + (M + v - (M + u)) - (M + x • u)) = det2 u v := by
      simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact hD
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

section
variable {S : Set Pt} {M u v : Pt}

private lemma fr_symm (F : Fr S M u v) : Fr S M v u :=
  ⟨F.hM, F.hv, F.hu, by intro h; apply F.hD; simp only [det2] at h ⊢; linarith⟩

private lemma fr_tr (F : Fr S M u v) {x : ℝ} (hx : Constructible S (M + x • u)) :
    Constructible S (M + x • v) :=
  fr_tr0 F.hM F.hu F.hv F.hD hx

private lemma fr_one (F : Fr S M u v) : Constructible S (M + (1 : ℝ) • u) := by rw [one_smul]; exact F.hu

private lemma fr_add (F : Fr S M u v) {x y : ℝ} (hx : Constructible S (M + x • u))
    (hy : Constructible S (M + y • u)) : Constructible S (M + (x + y) • u) := by
  have := C_trans F.hM hx hy
  rw [show M + (x + y) • u = M + y • u + (M + x • u - M) by module]; exact this

private lemma fr_neg (F : Fr S M u v) {x : ℝ} (hx : Constructible S (M + x • u)) :
    Constructible S (M + (-x) • u) := by
  have := C_reflect hx F.hM
  rw [show M + (-x) • u = M + (M - (M + x • u)) by module]; exact this

private lemma fr_mul (F : Fr S M u v) {x y : ℝ} (hx : Constructible S (M + x • u))
    (hy : Constructible S (M + y • u)) : Constructible S (M + (x * y) • u) := by
  have hyv := fr_tr F hy
  have hd := C_trans F.hv hx hyv
  refine C_inter F.hM F.hu hyv hd ?_ ?_ ?_
  · have : det2 (M + u - M) (M + y • v + (M + x • u - (M + v)) - (M + y • v)) = -det2 u v := by
      simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact neg_ne_zero.mpr F.hD
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma fr_inv (F : Fr S M u v) {x : ℝ} (hx : Constructible S (M + x • u)) (hx0 : x ≠ 0) :
    Constructible S (M + x⁻¹ • u) := by
  have hd := C_trans hx F.hv F.hu
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  have h1 : Constructible S (M + x⁻¹ • v) := by
    refine C_inter F.hM F.hv F.hu hd ?_ ?_ ?_
    · have : det2 (M + v - M) (M + u + (M + v - (M + x • u)) - (M + u)) = x * det2 u v := by
        simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; exact mul_ne_zero hx0 F.hD
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-(u 0 * v 1 - u 1 * v 0)) * hxx
  exact fr_tr (fr_symm F) h1

private lemma fr_sqrt (F : Fr S M u v) {x : ℝ} (hx : Constructible S (M + x • u)) (hx0 : 0 ≤ x) :
    Constructible S (M + √x • u) := by
  have hu2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    by_contra hc
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    exact F.hD (by simp [det2, h0, h1])
  have hu0 : u ≠ 0 := fr_u_ne F.hD
  have hm1 : Constructible S (M + (-1 : ℝ) • u) := fr_neg F (fr_one F)
  have hne : M + (-1 : ℝ) • u ≠ M + u := by
    intro h
    apply hu0
    have h2 : (2 : ℝ) • u = 0 := by
      calc (2 : ℝ) • u = (M + u) - (M + (-1 : ℝ) • u) := by module
        _ = 0 := by rw [h, sub_self]
    have := congrArg (fun w : Pt => (1 / 2 : ℝ) • w) h2
    simpa [smul_smul] using this
  have hs3 : (-(√3 / 2)) ^ 2 = 3 / 4 := by rw [neg_sq]; exact sqrt3_sq
  have e1 := C_apex hm1 F.hu hne sqrt3_sq
  have e2 := C_apex hm1 F.hu hne hs3
  have hC : Constructible S (M + ((x - 1) / 2) • u) := by
    have := fr_mul F (fr_add F hx (fr_neg F (fr_one F))) (fr_inv F (fr_add F (fr_one F) (fr_one F)) (by norm_num))
    rw [show (x - 1) / 2 = (x + -1) * (1 + 1)⁻¹ by ring]; exact this
  have hsq : √x ^ 2 = x := Real.sq_sqrt hx0
  have hapne : apex (M + (-1 : ℝ) • u) (M + u) (√3 / 2) ≠ apex (M + (-1 : ℝ) • u) (M + u) (-(√3 / 2)) := by
    intro h
    have key : det2 (apex (M + (-1 : ℝ) • u) (M + u) (-(√3 / 2)) - apex (M + (-1 : ℝ) • u) (M + u) (√3 / 2)) u
        = 2 * √3 * (u 0 ^ 2 + u 1 ^ 2) := by
      simp [apex, det2]; ring
    rw [h, sub_self] at key
    have h0 : det2 (0 : Pt) u = 0 := by simp [det2]
    have : 0 < 2 * √3 * (u 0 ^ 2 + u 1 ^ 2) := by positivity
    linarith
  have hY : Constructible S (M + √x • (!₂[-u 1, u 0] : Pt)) := by
    refine Constructible.lineCircle e1 e2 hC hx hapne ?_ ?_
    · rw [mem_line_det hapne]; simp [apex, det2]; ring
    · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp
      linear_combination (u 0 ^ 2 + u 1 ^ 2) * hsq
  have hMu : M ≠ M + u := by
    intro h; apply hu0
    calc u = (M + u) - M := by abel
      _ = 0 := by rw [← h, sub_self]
  refine Constructible.lineCircle F.hM F.hu F.hM hY hMu ?_ ?_
  · rw [OldestOpen.Euclid.BookI.Prop43to46Aux.mem_line_iff]; exact ⟨√x, by simp⟩
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp; ring

private lemma fr_quad (F : Fr S M u v) {a b c n : ℝ} (ha : Constructible S (M + a • u))
    (hb : Constructible S (M + b • u)) (hc : Constructible S (M + c • u)) (ha0 : a ≠ 0)
    (h : a * n ^ 2 + b * n + c = 0) : Constructible S (M + n • u) := by
  have hd : Constructible S (M + (b ^ 2 - 4 * a * c) • u) := by
    have := fr_add F (fr_mul F hb hb) (fr_neg F (fr_mul F (fr_add F (fr_add F ha ha) (fr_add F ha ha)) hc))
    rw [show b ^ 2 - 4 * a * c = b * b + -((a + a + (a + a)) * c) by ring]; exact this
  have hdisc : b ^ 2 - 4 * a * c = (2 * a * n + b) ^ 2 := by linear_combination (-4 * a) * h
  have hs := fr_sqrt F hd (by rw [hdisc]; positivity)
  rw [hdisc, Real.sqrt_sq_eq_abs] at hs
  have ht : Constructible S (M + (2 * a * n + b) • u) := by
    rcases abs_cases (2 * a * n + b) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rwa [h1] at hs
    · rw [h1] at hs
      have := fr_neg F hs
      rwa [neg_neg] at this
  have h2a : a + a ≠ 0 := by intro h'; apply ha0; linarith
  have := fr_mul F (fr_add F ht (fr_neg F hb)) (fr_inv F (fr_add F ha ha) h2a)
  rw [show (2 * a * n + b + -b) * (a + a)⁻¹ = n by
    rw [show 2 * a * n + b + -b = n * (a + a) by ring, mul_inv_cancel_right₀ h2a]] at this
  exact this

/-- The two coordinates of a constructible point. -/
private lemma fr_coord (F : Fr S M u v) {h k : ℝ} (hH : Constructible S (M + h • u + k • v)) :
    Constructible S (M + h • u) ∧ Constructible S (M + k • u) := by
  constructor
  · have hd := C_trans F.hM F.hv hH
    refine C_inter F.hM F.hu hH hd ?_ ?_ ?_
    · have : det2 (M + u - M) (M + h • u + k • v + (M + v - M) - (M + h • u + k • v)) = det2 u v := by
        simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; exact F.hD
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · have hd := C_trans F.hM F.hu hH
    have : Constructible S (M + k • v) := by
      refine C_inter F.hM F.hv hH hd ?_ ?_ ?_
      · have : det2 (M + v - M) (M + h • u + k • v + (M + u - M) - (M + h • u + k • v)) = -det2 u v := by
          simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this]; exact neg_ne_zero.mpr F.hD
      · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact fr_tr (fr_symm F) this

/-- A length between constructible points, measured in units of `‖u‖`, is a constructible coordinate. -/
private lemma fr_len (F : Fr S M u v) {a b : Pt} (ha : Constructible S a)
    (hb : Constructible S b) : Constructible S (M + (dist a b / ‖u‖) • u) := by
  have hu0 : u ≠ 0 := fr_u_ne F.hD
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  have hMu : M ≠ M + u := by
    intro h; apply hu0
    calc u = (M + u) - M := by abel
      _ = 0 := by rw [← h, sub_self]
  refine Constructible.lineCircle F.hM F.hu F.hM (C_trans ha hb F.hM) hMu ?_ ?_
  · rw [OldestOpen.Euclid.BookI.Prop43to46Aux.mem_line_iff]; exact ⟨dist a b / ‖u‖, by simp⟩
  · rw [dist_eq_norm (M + (dist a b / ‖u‖) • u) M, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg dist_nonneg (norm_nonneg _)), div_mul_cancel₀ _ hn,
      dist_eq_norm (M + (b - a)) M, add_sub_cancel_left, dist_eq_norm, norm_sub_rev]

/-- `±1` is a constructible coordinate. -/
private lemma fr_sgn (F : Fr S M u v) {s : ℝ} (hs : s = 1 ∨ s = -1) : Constructible S (M + s • u) := by
  rcases hs with rfl | rfl
  · exact fr_one F
  · exact fr_neg F (fr_one F)

end

private lemma sgn_of (t : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |t| = s * t := by
  rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ⟨1, Or.inl rfl, by rw [h1]; ring⟩
  · exact ⟨-1, Or.inr rfl, by rw [h1]; ring⟩

private lemma sgn_ne {s : ℝ} (hs : s = 1 ∨ s = -1) : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num

end Kon

/-- R6: every line of the case `(s, S)` through `H` that cuts off a given ratio `M₁M₂ : N₁N₂` (two segments with
distinct ends) meets `L₁` at a point constructible with straightedge and compass from the given points: `E`, `Z`,
the point `E + v` of `L₂`, `H`, and the ends of the two segments. -/
def ConSol (E u v : Pt) (a b z : ℝ) (s : Set ℝ) (S : ℝ → Prop) : Prop :=
  ∀ M₁ M₂ N₁ N₂ : Pt, M₁ ≠ M₂ → N₁ ≠ N₂ → ∀ x, Sol E u v a b z (dist M₁ M₂ / dist N₁ N₂) s S x →
    Constructible {E, pt E u v z 0, E + v, pt E u v a b, M₁, M₂, N₁, N₂} (pt E u v x 0)

section Kon
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2)

lemma consol {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b z : ℝ} (hz : 0 < z) (hb : 0 < b)
    (ha : a ≠ 0) (s : Set ℝ) (S : ℝ → Prop) : ConSol E u v a b z s S := by
  intro M₁ M₂ N₁ N₂ hM hN x hx
  obtain ⟨X, rfl⟩ : ∃ X, x = z * X := ⟨x / z, by field_simp⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = z * A := ⟨a / z, by field_simp⟩
  set D : Set Pt := {E, pt E u v z 0, E + v, pt E u v (z * A) b, M₁, M₂, N₁, N₂} with hDdef
  have mem : ∀ p, (p = E ∨ p = pt E u v z 0 ∨ p = E + v ∨ p = pt E u v (z * A) b ∨ p = M₁ ∨ p = M₂ ∨ p = N₁ ∨
      p = N₂) → Constructible D p := fun p hp =>
    Constructible.base (by simp only [hDdef, Set.mem_insert_iff, Set.mem_singleton_iff]; exact hp)
  obtain ⟨y, ⟨-, -, hc⟩, hr⟩ := hx
  have hxa : z * X ≠ z * A := by
    intro hxa
    rw [hxa] at hc
    unfold cut at hc
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hc
    obtain ⟨t, ht⟩ := hc
    rw [AffineMap.lineMap_apply_module] at ht
    have key : (z * A) • u + (t * b - y) • v = 0 := by
      rw [← sub_eq_zero.2 ht]; unfold pt; module
    exact ha ((LinearIndependent.pair_iff.1 h) _ _ key).1
  by_cases hxz : z * X = z
  · rw [hxz]; exact mem _ (by simp)
  have hu := nu_pos h
  have hv := nv_pos h
  have d1 : 0 < dist M₁ M₂ := dist_pos.2 hM
  have d2 : 0 < dist N₁ N₂ := dist_pos.2 hN
  rw [(ln_facts h hb hxa hxz hc).2, G] at hr
  have h1 : 0 < |z * X - z * A| := abs_pos.2 (sub_ne_zero.2 hxa)
  have h2 : 0 < |z * X - z| := abs_pos.2 (sub_ne_zero.2 hxz)
  have key : b * |z * X| * ‖v‖ * dist N₁ N₂ = dist M₁ M₂ * ‖u‖ * (|z * X - z * A| * |z * X - z|) := by
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)] at hr
    linear_combination hr
  -- the frame `E, Z = E + z u, E + v`
  have hZ : pt E u v z 0 = E + z • u := by unfold pt; module
  have hDz : det2 (z • u) v ≠ 0 := by
    have : det2 (z • u) v = z * det2 u v := by
      simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_ne_zero hz.ne' (fr_det2 h)
  have F : Fr D E (z • u) v := ⟨mem _ (by simp), by rw [← hZ]; exact mem _ (by simp), mem _ (by simp), hDz⟩
  have hH : pt E u v (z * A) b = E + A • (z • u) + b • v := by unfold pt; module
  obtain ⟨KA, Kb⟩ := fr_coord F (by rw [← hH]; exact mem _ (by simp))
  have K1 := fr_len F (mem M₁ (by simp)) (mem M₂ (by simp))
  have K2 := fr_len F (mem N₁ (by simp)) (mem N₂ (by simp))
  have Kw := fr_len F (mem E (by simp)) (mem (E + v) (by simp))
  have hn : ‖z • u‖ = z * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hz]
  have hEv : dist E (E + v) = ‖v‖ := by rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  rw [hEv, hn] at Kw
  rw [hn] at K1 K2
  obtain ⟨s1, hs1, e1⟩ := sgn_of X
  obtain ⟨s2, hs2, e2⟩ := sgn_of ((X - A) * (X - 1))
  have ex : |z * X| = z * (s1 * X) := by rw [abs_mul, abs_of_pos hz, e1]
  have exa : |z * X - z * A| * |z * X - z| = z * z * (s2 * ((X - A) * (X - 1))) := by
    have e2' : |X - A| * |X - 1| = s2 * ((X - A) * (X - 1)) := by rw [← abs_mul]; exact e2
    rw [show z * X - z = z * (X - 1) by ring, ← mul_sub, abs_mul, abs_mul, abs_of_pos hz]
    linear_combination z * z * e2'
  rw [ex, exa] at key
  have hpt : pt E u v (z * X) 0 = E + X • (z • u) := by unfold pt; module
  rw [hpt]
  set p1 := dist M₁ M₂ / (z * ‖u‖)
  set p2 := dist N₁ N₂ / (z * ‖u‖)
  set w := ‖v‖ / (z * ‖u‖)
  have hp1 : p1 ≠ 0 := by positivity
  refine fr_quad F (a := p1 * s2) (b := -(p1 * s2 * (A + 1)) - b * w * p2 * s1) (c := p1 * s2 * A)
    (fr_mul F K1 (fr_sgn F hs2))
    (fr_add F (fr_neg F (fr_mul F (fr_mul F K1 (fr_sgn F hs2)) (fr_add F KA (fr_one F))))
      (fr_neg F (fr_mul F (fr_mul F (fr_mul F Kb Kw) K2) (fr_sgn F hs1))))
    (fr_mul F (fr_mul F K1 (fr_sgn F hs2)) KA) (mul_ne_zero hp1 (sgn_ne hs2)) ?_
  have hzu : z * ‖u‖ ≠ 0 := by positivity
  have e : p1 * s2 * X ^ 2 + (-(p1 * s2 * (A + 1)) - b * w * p2 * s1) * X + p1 * s2 * A =
      (dist M₁ M₂ * ‖u‖ * (z * z * (s2 * ((X - A) * (X - 1)))) - b * (z * (s1 * X)) * ‖v‖ * dist N₁ N₂) /
        (z * (z * ‖u‖) ^ 2) := by
    simp only [p1, p2, w]; field_simp; ring
  rw [e, key, sub_self, zero_div]

end Kon

end Ha

open Ha

/-! ## Locus 4 (`a < 0`): the given points are `Z` on `L₁` and the intersection `E` itself on `L₂`;
`Λ = pt a 0` is where the parallel through `H` to `L₂` meets `L₁`. -/

/-- apollonius-cutting-off-of-a-ratio-i-4-1 (Lib. I, Loc. 4, Cas. 1): "Let the line `HΘ` be drawn according to the
first case, cutting off from `EΔ`, `ZA` the ratio `EK : ZΘ` equal to the given ratio. Let `HΛ` be drawn parallel to
`ΔE` … and let `ΛH : ZΠ` be made as `EK : ZΘ` … so the rectangle `ΛΘ·ΘΠ` is given. A rectangle equal to a given
rectangle must be applied to the given line `ΛΠ` deficient by a square … Let it be said that the line `ΘH`, and it
alone, solves the problem … It is manifest that the lines nearer to the point `E` cut off greater ratios than those
cut off by lines more remote from it." (`Π = pt (z + p) 0`, beyond `Z`.) -/
def c01 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b r : ℝ, 0 < z → a < 0 → 0 < b → 0 < r →
    ConSol E u v a b z (Set.Ioi z) (0 < ·) ∧
    (∀ p : ℝ, 0 < p →
      dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z + p) 0) →
      ∀ x, Sol E u v a b z r (Set.Ioi z) (0 < ·) x →
        dist (pt E u v a 0) (pt E u v x 0) + dist (pt E u v x 0) (pt E u v (z + p) 0) =
            dist (pt E u v a 0) (pt E u v (z + p) 0) ∧
          dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z + p) 0) =
            dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z + p) 0)) ∧
    (∃! x, Sol E u v a b z r (Set.Ioi z) (0 < ·) x) ∧
    ∀ x₁ y₁ x₂ y₂, Ln E u v a b (Set.Ioi z) (0 < ·) x₁ y₁ → Ln E u v a b (Set.Ioi z) (0 < ·) x₂ y₂ →
      dist E (pt E u v 0 y₁) < dist E (pt E u v 0 y₂) → rat E u v z x₂ y₂ < rat E u v z x₁ y₁

theorem c01_true : c01 := by
  intro E u v h z a b r hz ha hb hr
  refine ⟨consol h hz hb ha.ne _ _, ?_⟩
  obtain ⟨hs, hG, hH, hex⟩ := L4c1 hz ha hb
  have hs' : ∀ x ∈ Set.Ioi z, x ≠ a ∧ x ≠ z := fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩
  refine ⟨?_, uniq_of h hb hr hs (Or.inr hG) hex, ?_⟩
  · intro p hp hd x hx
    obtain ⟨hxs, e⟩ := sol_aux h hb hr hs hx hd
    have hxs : z < x := hxs
    abs_simp_at e
    have hxp : x < z + p := by
      by_contra hc; push Not at hc
      nlinarith [mul_le_mul_of_nonneg_left (show p ≤ x - z by linarith) (show 0 ≤ x by linarith),
        mul_pos (neg_pos.2 ha) (sub_pos.2 hxs)]
    refine ⟨def_pt E u v (by nlinarith), ?_⟩
    simp only [d_xx, d_E]
    abs_simp
    linear_combination (-(‖u‖ * ‖u‖)) * e
  · intro x₁ y₁ x₂ y₂ h1 h2 hd
    exact near h hb hs' (fun x₁ hx1 x₂ hx2 hlt => hG hx1 hx2 ((hH.lt_iff_lt hx1 hx2).1 hlt)) h1 h2 hd

/-- apollonius-cutting-off-of-a-ratio-i-4-1d (Lib. I, Loc. 4, Cas. 1): "It is manifest that this application can
always be made; for in the composition a rectangle equal to the rectangle `ΛE·ZΠ` must be applied to the line `ΛΠ`
deficient by a square. For the rectangle `ΛZ·ZΠ` is greater than the rectangle `ΛE·ZΠ`." -/
def c02 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b r : ℝ, 0 < z → a < 0 → 0 < b → 0 < r →
    ∀ p : ℝ, 0 < p →
      dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z + p) 0) →
      dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z + p) 0) <
          dist (pt E u v a 0) (pt E u v z 0) * dist (pt E u v z 0) (pt E u v (z + p) 0) ∧
        ∃ x, dist (pt E u v a 0) (pt E u v x 0) + dist (pt E u v x 0) (pt E u v (z + p) 0) =
            dist (pt E u v a 0) (pt E u v (z + p) 0) ∧
          dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z + p) 0) =
            dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z + p) 0)

theorem c02_true : c02 := by
  intro E u v h z a b r hz ha hb hr p hp _
  have hu := nu_pos h
  constructor
  · simp only [d_xx, d_E]
    abs_simp
    nlinarith [mul_pos (mul_pos hz hp) (mul_pos hu hu)]
  · obtain ⟨x, h1, h2, e⟩ := ivt (f := fun x => (x - a) * (z + p - x) + a * p) (by fun_prop)
      (show z < z + p by linarith) (by
        have e1 : (z - a) * (z + p - z) + a * p = z * p := by ring
        have e2 : (z + p - a) * (z + p - (z + p)) + a * p = a * p := by ring
        show ((z - a) * (z + p - z) + a * p) * ((z + p - a) * (z + p - (z + p)) + a * p) < 0
        rw [e1, e2]
        nlinarith [mul_pos (mul_pos hz hp) (mul_pos (neg_pos.2 ha) hp)])
    have e : (x - a) * (z + p - x) + a * p = 0 := e
    refine ⟨x, def_pt E u v (by nlinarith), ?_⟩
    simp only [d_xx, d_E]
    abs_simp
    linear_combination (‖u‖ * ‖u‖) * e

/-- apollonius-cutting-off-of-a-ratio-i-4-2 (Lib. I, Loc. 4, Cas. 2): "Let the line be drawn according to the second
case, as `ΘH`, cutting off from `EΔ`, `ZE` segments `ZΘ`, `EK` in the given ratio. Through `H` let `HΛ` be drawn
parallel to `ΔE`, and let `EK : ZΘ = HΛ : ZM` … the rectangle `ZM·EΛ` equals the rectangle `ΛΘ·ΘM`; it is given, to
be applied to the given line `MΛ` exceeding by a square … Since the rectangle `ΛZ·ZM` is greater than `ΛE·ZM`, to
which `ΛΘ·ΘM` is equal, when the application is made the point `Θ` will fall between the points `E`, `Z` … the line
`ΘH` alone solves the problem … It is manifest that lines nearer to the point `E` cut off smaller ratios than those
more remote from it." (`M = pt (z - m) 0`.) -/
def c03 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b r : ℝ, 0 < z → a < 0 → 0 < b → 0 < r →
    ConSol E u v a b z (Set.Ioo 0 z) (0 < ·) ∧
    (∀ m : ℝ, 0 < m →
      dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z - m) 0) →
      (∀ x, Sol E u v a b z r (Set.Ioo 0 z) (0 < ·) x →
        |dist (pt E u v a 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v (z - m) 0)| =
            dist (pt E u v a 0) (pt E u v (z - m) 0) ∧
          dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z - m) 0) =
            dist (pt E u v z 0) (pt E u v (z - m) 0) * dist (pt E u v a 0) E) ∧
      dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z - m) 0) <
          dist (pt E u v a 0) (pt E u v z 0) * dist (pt E u v z 0) (pt E u v (z - m) 0) ∧
      ∃ x, 0 < x ∧ x < z ∧
        |dist (pt E u v a 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v (z - m) 0)| =
            dist (pt E u v a 0) (pt E u v (z - m) 0) ∧
          dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z - m) 0) =
            dist (pt E u v z 0) (pt E u v (z - m) 0) * dist (pt E u v a 0) E) ∧
    (∃! x, Sol E u v a b z r (Set.Ioo 0 z) (0 < ·) x) ∧
    ∀ x₁ y₁ x₂ y₂, Ln E u v a b (Set.Ioo 0 z) (0 < ·) x₁ y₁ → Ln E u v a b (Set.Ioo 0 z) (0 < ·) x₂ y₂ →
      dist E (pt E u v 0 y₁) < dist E (pt E u v 0 y₂) → rat E u v z x₁ y₁ < rat E u v z x₂ y₂

private lemma c03_red {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {z a b r m x : ℝ} (hz : 0 < z) (ha : a < 0)
    (hb : 0 < b) (hr : 0 < r) (hm : 0 < m)
    (hd : dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z - m) 0))
    (hx : Sol E u v a b z r (Set.Ioo 0 z) (0 < ·) x) :
    0 < x ∧ x < z ∧
    |dist (pt E u v a 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v (z - m) 0)| =
        dist (pt E u v a 0) (pt E u v (z - m) 0) ∧
      dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z - m) 0) =
        dist (pt E u v z 0) (pt E u v (z - m) 0) * dist (pt E u v a 0) E := by
  obtain ⟨hs, -, -, -⟩ := L4c2 hz ha hb
  obtain ⟨⟨h0, hxz⟩, e⟩ := sol_aux h hb hr hs hx hd
  abs_simp_at e
  have k : (x - a) * (x - (z - m)) = -a * m := by linear_combination (-1 : ℝ) * e
  have hxm : 0 < x - (z - m) := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x - a by linarith) hc, mul_pos (neg_pos.2 ha) hm]
  refine ⟨h0, hxz, exc_pt E u v (by nlinarith), ?_⟩
  simp only [d_xx, d_E]
  abs_simp
  linear_combination (‖u‖ * ‖u‖) * k

theorem c03_true : c03 := by
  intro E u v h z a b r hz ha hb hr
  refine ⟨consol h hz hb ha.ne _ _, ?_⟩
  obtain ⟨hs, hG, hH, hex⟩ := L4c2 hz ha hb
  have hs' : ∀ x ∈ Set.Ioo 0 z, x ≠ a ∧ x ≠ z := fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩
  have hu := nu_pos h
  have hU := uniq_of h hb hr hs (Or.inl hG) hex (S := (0 < ·)) (E := E)
  refine ⟨?_, hU, ?_⟩
  · intro m hm hd
    refine ⟨fun x hx => (c03_red h hz ha hb hr hm hd hx).2.2, ?_, ?_⟩
    · simp only [d_xx, d_E]
      abs_simp
      nlinarith [mul_pos (mul_pos hz hm) (mul_pos hu hu)]
    · obtain ⟨x, hx, -⟩ := hU
      obtain ⟨h1, h2, h3⟩ := c03_red h hz ha hb hr hm hd hx
      exact ⟨x, h1, h2, h3⟩
  · intro x₁ y₁ x₂ y₂ h1 h2 hd
    exact near' h hb hs' (fun x₁ hx1 x₂ hx2 hlt => hG hx1 hx2 ((hH.lt_iff_lt hx1 hx2).1 hlt)) h1 h2 hd

/-- apollonius-cutting-off-of-a-ratio-i-4-3 (Lib. I, Loc. 4, Cas. 3): "Let the line `ΛH` be drawn according to the
third case, cutting off from `EΓ`, `ZB` the ratio `ΛE : ΘZ` equal to the given ratio. Through `H` let `HK` be drawn
parallel to `ΓΔ` … let `KH : ZM = ΛE : ΘZ` … the rectangle `EK·MZ` equals the rectangle `MΘ·ΘK` … to be applied to
the given line `MK` deficient by a square; and the point `Θ` will be had, which will fall between the points `E` and
`K`, since the rectangle `ME·EK` is greater than the rectangle `MZ·EK`, or `MΘ·ΘK` … the line `HΛ` alone solves the
problem … it is manifest that lines nearer to the point `E` cut off smaller ratios than those more remote from it."
(Here `K = pt a 0` and `M = pt (z + m) 0`.) -/
def c04 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b r : ℝ, 0 < z → a < 0 → 0 < b → 0 < r →
    ConSol E u v a b z (Set.Ioo a 0) (· < 0) ∧
    (∀ m : ℝ, 0 < m →
      dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z + m) 0) →
      (∀ x, Sol E u v a b z r (Set.Ioo a 0) (· < 0) x →
        dist (pt E u v (z + m) 0) (pt E u v x 0) + dist (pt E u v x 0) (pt E u v a 0) =
            dist (pt E u v (z + m) 0) (pt E u v a 0) ∧
          dist (pt E u v (z + m) 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v a 0) =
            dist (pt E u v a 0) E * dist (pt E u v (z + m) 0) (pt E u v z 0)) ∧
      dist (pt E u v (z + m) 0) (pt E u v z 0) * dist (pt E u v a 0) E <
          dist (pt E u v (z + m) 0) E * dist (pt E u v a 0) E ∧
      ∃ x, a < x ∧ x < 0 ∧
        dist (pt E u v (z + m) 0) (pt E u v x 0) + dist (pt E u v x 0) (pt E u v a 0) =
            dist (pt E u v (z + m) 0) (pt E u v a 0) ∧
          dist (pt E u v (z + m) 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v a 0) =
            dist (pt E u v a 0) E * dist (pt E u v (z + m) 0) (pt E u v z 0)) ∧
    (∃! x, Sol E u v a b z r (Set.Ioo a 0) (· < 0) x) ∧
    ∀ x₁ y₁ x₂ y₂, Ln E u v a b (Set.Ioo a 0) (· < 0) x₁ y₁ → Ln E u v a b (Set.Ioo a 0) (· < 0) x₂ y₂ →
      dist E (pt E u v 0 y₁) < dist E (pt E u v 0 y₂) → rat E u v z x₁ y₁ < rat E u v z x₂ y₂

private lemma c04_red {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {z a b r m x : ℝ} (hz : 0 < z) (ha : a < 0)
    (hb : 0 < b) (hr : 0 < r) (hm : 0 < m)
    (hd : dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z + m) 0))
    (hx : Sol E u v a b z r (Set.Ioo a 0) (· < 0) x) :
    a < x ∧ x < 0 ∧
    dist (pt E u v (z + m) 0) (pt E u v x 0) + dist (pt E u v x 0) (pt E u v a 0) =
        dist (pt E u v (z + m) 0) (pt E u v a 0) ∧
      dist (pt E u v (z + m) 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v a 0) =
        dist (pt E u v a 0) E * dist (pt E u v (z + m) 0) (pt E u v z 0) := by
  obtain ⟨hs, -, -, -⟩ := L4c3 hz ha hb
  obtain ⟨⟨h0, hxz⟩, e⟩ := sol_aux h hb hr hs hx hd
  abs_simp_at e
  refine ⟨h0, hxz, def_pt E u v (by nlinarith), ?_⟩
  simp only [d_xx, d_E]
  abs_simp
  linear_combination (‖u‖ * ‖u‖) * e

theorem c04_true : c04 := by
  intro E u v h z a b r hz ha hb hr
  refine ⟨consol h hz hb ha.ne _ _, ?_⟩
  obtain ⟨hs, hG, hH, hex⟩ := L4c3 hz ha hb
  have hs' : ∀ x ∈ Set.Ioo a 0, x ≠ a ∧ x ≠ z := fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩
  have hu := nu_pos h
  have hU := uniq_of h hb hr hs (Or.inr hG) hex (S := (· < 0)) (E := E)
  refine ⟨?_, hU, ?_⟩
  · intro m hm hd
    refine ⟨fun x hx => (c04_red h hz ha hb hr hm hd hx).2.2, ?_, ?_⟩
    · simp only [d_xx, d_E]
      abs_simp
      nlinarith [mul_pos (mul_pos hz (neg_pos.2 ha)) (mul_pos hu hu)]
    · obtain ⟨x, hx, -⟩ := hU
      obtain ⟨h1, h2, h3⟩ := c04_red h hz ha hb hr hm hd hx
      exact ⟨x, h1, h2, h3⟩
  · intro x₁ y₁ x₂ y₂ h1 h2 hd
    exact near' h hb hs' (fun x₁ hx1 x₂ hx2 hlt => hG hx2 hx1 ((hH.lt_iff_gt hx1 hx2).1 hlt)) h1 h2 hd

/-- apollonius-cutting-off-of-a-ratio-i-4-4 (Lib. I, Loc. 4, Cas. 4): "Let the line `KΘ` be drawn according to the
fourth mode, cutting off from `EΔ`, `ZB` a ratio equal to the given one, namely `EΘ : KZ`. Let `HΛ` be drawn parallel
to `ΓΔ` … let `HΛ : ZM` be made equal to it … the rectangle `EΛ·ZM` equals the rectangle `MK·KΛ` … to be applied to
the given line `MΛ` exceeding by a square, so that the point `K` is had … the line `KΘ` alone solves the problem …
Hence it is manifest that lines nearer to the point `E` cut off smaller ratios than those cut off by lines more remote
from it." (`M = pt (z - m) 0`.) -/
def c05 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b r : ℝ, 0 < z → a < 0 → 0 < b → 0 < r →
    ConSol E u v a b z (Set.Iio a) (0 < ·) ∧
    (∀ m : ℝ, 0 < m →
      dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z - m) 0) →
      ∀ x, Sol E u v a b z r (Set.Iio a) (0 < ·) x →
        |dist (pt E u v (z - m) 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v a 0)| =
            dist (pt E u v (z - m) 0) (pt E u v a 0) ∧
          dist (pt E u v (z - m) 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v a 0) =
            dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z - m) 0)) ∧
    (∃! x, Sol E u v a b z r (Set.Iio a) (0 < ·) x) ∧
    ∀ x₁ y₁ x₂ y₂, Ln E u v a b (Set.Iio a) (0 < ·) x₁ y₁ → Ln E u v a b (Set.Iio a) (0 < ·) x₂ y₂ →
      dist E (pt E u v 0 y₁) < dist E (pt E u v 0 y₂) → rat E u v z x₁ y₁ < rat E u v z x₂ y₂

theorem c05_true : c05 := by
  intro E u v h z a b r hz ha hb hr
  refine ⟨consol h hz hb ha.ne _ _, ?_⟩
  obtain ⟨hs, hG, hH, hex⟩ := L4c4 hz ha hb
  have hs' : ∀ x ∈ Set.Iio a, x ≠ a ∧ x ≠ z := fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩
  refine ⟨?_, uniq_of h hb hr hs (Or.inl hG) hex, ?_⟩
  · intro m hm hd x hx
    obtain ⟨hxa, e⟩ := sol_aux h hb hr hs hx hd
    have hxa : x < a := hxa
    abs_simp_at e
    have k : (z - m - x) * (a - x) = -a * m := by linear_combination e
    have hxm : 0 < z - m - x := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (show 0 ≤ a - x by linarith), mul_pos (neg_pos.2 ha) hm]
    refine ⟨exc_pt E u v (by nlinarith), ?_⟩
    simp only [d_xx, d_E]
    abs_simp
    linear_combination (‖u‖ * ‖u‖) * k
  · intro x₁ y₁ x₂ y₂ h1 h2 hd
    exact near' h hb hs' (fun x₁ hx1 x₂ hx2 hlt => hG hx1 hx2 ((hH.lt_iff_lt hx1 hx2).1 hlt)) h1 h2 hd

/-- apollonius-cutting-off-of-a-ratio-i-4-dior (Lib. I, Loc. 4): "This problem is possible however it is proposed,
and can be composed according to all the aforesaid cases, but in one way only: for in all of them there are no
limits." -/
def c06 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b r : ℝ, 0 < z → a < 0 → 0 < b → 0 < r →
    (ConSol E u v a b z (Set.Ioi z) (0 < ·) ∧ ConSol E u v a b z (Set.Ioo 0 z) (0 < ·) ∧
      ConSol E u v a b z (Set.Ioo a 0) (· < 0) ∧ ConSol E u v a b z (Set.Iio a) (0 < ·)) ∧
    (∃! x, Sol E u v a b z r (Set.Ioi z) (0 < ·) x) ∧ (∃! x, Sol E u v a b z r (Set.Ioo 0 z) (0 < ·) x) ∧
    (∃! x, Sol E u v a b z r (Set.Ioo a 0) (· < 0) x) ∧ (∃! x, Sol E u v a b z r (Set.Iio a) (0 < ·) x)

theorem c06_true : c06 := by
  intro E u v h z a b r hz ha hb hr
  refine ⟨⟨consol h hz hb ha.ne _ _, consol h hz hb ha.ne _ _, consol h hz hb ha.ne _ _,
    consol h hz hb ha.ne _ _⟩, ?_⟩
  obtain ⟨hs1, hG1, -, hex1⟩ := L4c1 hz ha hb
  obtain ⟨hs2, hG2, -, hex2⟩ := L4c2 hz ha hb
  obtain ⟨hs3, hG3, -, hex3⟩ := L4c3 hz ha hb
  obtain ⟨hs4, hG4, -, hex4⟩ := L4c4 hz ha hb
  exact ⟨uniq_of h hb hr hs1 (Or.inr hG1) hex1, uniq_of h hb hr hs2 (Or.inl hG2) hex2,
    uniq_of h hb hr hs3 (Or.inr hG3) hex3, uniq_of h hb hr hs4 (Or.inl hG4) hex4⟩

/-! ## Locus 5 (`a = z`): `H` lies on the parallel to `L₂` through `Z`, so `H = pt z b`. -/

/-- apollonius-cutting-off-of-a-ratio-i-5-1 (Lib. I, Loc. 5, Cas. 1): "First let it be drawn according to the first
mode, cutting off from `ΓZ`, `EA` the ratio `EK : ZΘ` equal to the given ratio. Let `ZH : ZΛ` be made as `EK : ZΘ` …
so the rectangle `EZ·ZΛ` equals the rectangle `ΘZ·ΘΛ` … to be applied to the given line `ΛZ` exceeding by a square …
the line `ΘK` alone solves the problem … It is manifest therefore that lines nearer to the point `E` cut off smaller
ratios than those cut off by lines more remote from it." (`Λ = pt (z + l) 0`.) -/
def c07 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z b r : ℝ, 0 < z → 0 < b → 0 < r →
    ConSol E u v z b z (Set.Ioi z) (0 < ·) ∧
    (∀ l : ℝ, 0 < l →
      dist (pt E u v z 0) (pt E u v z b) = r * dist (pt E u v z 0) (pt E u v (z + l) 0) →
      ∀ x, Sol E u v z b z r (Set.Ioi z) (0 < ·) x →
        |dist (pt E u v z 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v (z + l) 0)| =
            dist (pt E u v z 0) (pt E u v (z + l) 0) ∧
          dist (pt E u v z 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z + l) 0) =
            dist (pt E u v z 0) E * dist (pt E u v z 0) (pt E u v (z + l) 0)) ∧
    (∃! x, Sol E u v z b z r (Set.Ioi z) (0 < ·) x) ∧
    ∀ x₁ y₁ x₂ y₂, Ln E u v z b (Set.Ioi z) (0 < ·) x₁ y₁ → Ln E u v z b (Set.Ioi z) (0 < ·) x₂ y₂ →
      dist E (pt E u v 0 y₁) < dist E (pt E u v 0 y₂) → rat E u v z x₁ y₁ < rat E u v z x₂ y₂

theorem c07_true : c07 := by
  intro E u v h z b r hz hb hr
  refine ⟨consol h hz hb hz.ne' _ _, ?_⟩
  obtain ⟨hs, hG, hH, hex⟩ := L5c1 hz hb
  have hs' : ∀ x ∈ Set.Ioi z, x ≠ z ∧ x ≠ z := fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩
  refine ⟨?_, uniq_of h hb hr hs (Or.inr hG) hex, ?_⟩
  · intro l hl hd x hx
    obtain ⟨hxs, e⟩ := sol_aux h hb hr hs hx hd
    have hxs : z < x := hxs
    abs_simp_at e
    have k : (x - z) * (x - (z + l)) = l * z := by linear_combination e
    have hxl : 0 < x - (z + l) := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x - z by linarith) hc, mul_pos hl hz]
    refine ⟨exc_pt E u v (by nlinarith), ?_⟩
    simp only [d_xx, d_E]
    abs_simp
    linear_combination (‖u‖ * ‖u‖) * k
  · intro x₁ y₁ x₂ y₂ h1 h2 hd
    exact near' h hb hs' (fun x₁ hx1 x₂ hx2 hlt => hG hx2 hx1 ((hH.lt_iff_gt hx1 hx2).1 hlt)) h1 h2 hd

/-- apollonius-cutting-off-of-a-ratio-i-5-2 (Lib. I, Loc. 5, Cas. 2): "Let the line `HK` be drawn according to the
second mode, cutting off from `EZ`, `EB` the ratio `KE : ΘZ` equal to the given ratio. Let `HZ : ZΛ` be equal to the
given ratio … so the rectangle `EZ·ΛZ` equals the rectangle `ΛΘ·ΘZ`. Applying this to the given line `ZΛ` exceeding by
a square, the point `Θ` will be had, which always falls between the points `E`, `Z` … the line `HK` alone solves the
problem … Since `EO` is greater than `EK` and `ZΣ` less than `ZΘ`, it is manifest that the line `HK` cuts off a
smaller ratio than the line `OH`." (`Λ = pt (z + l) 0`.) -/
def c08 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z b r : ℝ, 0 < z → 0 < b → 0 < r →
    ConSol E u v z b z (Set.Ioo 0 z) (· < 0) ∧
    (∀ l : ℝ, 0 < l →
      dist (pt E u v z 0) (pt E u v z b) = r * dist (pt E u v z 0) (pt E u v (z + l) 0) →
      (∀ x, Sol E u v z b z r (Set.Ioo 0 z) (· < 0) x →
        |dist (pt E u v (z + l) 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v z 0)| =
            dist (pt E u v (z + l) 0) (pt E u v z 0) ∧
          dist (pt E u v (z + l) 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v z 0) =
            dist (pt E u v z 0) E * dist (pt E u v z 0) (pt E u v (z + l) 0)) ∧
      ∃ x, 0 < x ∧ x < z ∧
        |dist (pt E u v (z + l) 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v z 0)| =
            dist (pt E u v (z + l) 0) (pt E u v z 0) ∧
          dist (pt E u v (z + l) 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v z 0) =
            dist (pt E u v z 0) E * dist (pt E u v z 0) (pt E u v (z + l) 0)) ∧
    (∃! x, Sol E u v z b z r (Set.Ioo 0 z) (· < 0) x) ∧
    ∀ x₁ y₁ x₂ y₂, Ln E u v z b (Set.Ioo 0 z) (· < 0) x₁ y₁ → Ln E u v z b (Set.Ioo 0 z) (· < 0) x₂ y₂ →
      dist E (pt E u v 0 y₁) < dist E (pt E u v 0 y₂) → rat E u v z x₁ y₁ < rat E u v z x₂ y₂

private lemma c08_red {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {z b r l x : ℝ} (hz : 0 < z)
    (hb : 0 < b) (hr : 0 < r) (hl : 0 < l)
    (hd : dist (pt E u v z 0) (pt E u v z b) = r * dist (pt E u v z 0) (pt E u v (z + l) 0))
    (hx : Sol E u v z b z r (Set.Ioo 0 z) (· < 0) x) :
    0 < x ∧ x < z ∧
    |dist (pt E u v (z + l) 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v z 0)| =
        dist (pt E u v (z + l) 0) (pt E u v z 0) ∧
      dist (pt E u v (z + l) 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v z 0) =
        dist (pt E u v z 0) E * dist (pt E u v z 0) (pt E u v (z + l) 0) := by
  obtain ⟨hs, -, -, -⟩ := L5c2 hz hb
  obtain ⟨⟨h0, hxz⟩, e⟩ := sol_aux h hb hr hs hx hd
  abs_simp_at e
  have k : (x - (z + l)) * (x - z) = l * z := by linear_combination e
  refine ⟨h0, hxz, exc_pt E u v (by nlinarith), ?_⟩
  simp only [d_xx, d_E]
  abs_simp
  linear_combination (‖u‖ * ‖u‖) * k

theorem c08_true : c08 := by
  intro E u v h z b r hz hb hr
  refine ⟨consol h hz hb hz.ne' _ _, ?_⟩
  obtain ⟨hs, hG, hH, hex⟩ := L5c2 hz hb
  have hs' : ∀ x ∈ Set.Ioo 0 z, x ≠ z ∧ x ≠ z := fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩
  have hU := uniq_of h hb hr hs (Or.inl hG) hex (S := (· < 0)) (E := E)
  refine ⟨?_, hU, ?_⟩
  · intro l hl hd
    refine ⟨fun x hx => (c08_red h hz hb hr hl hd hx).2.2, ?_⟩
    obtain ⟨x, hx, -⟩ := hU
    exact ⟨x, c08_red h hz hb hr hl hd hx⟩
  · intro x₁ y₁ x₂ y₂ h1 h2 hd
    exact near' h hb hs' (fun x₁ hx1 x₂ hx2 hlt => hG hx1 hx2 ((hH.lt_iff_lt hx1 hx2).1 hlt)) h1 h2 hd

/-- apollonius-cutting-off-of-a-ratio-i-5-3 (Lib. I, Loc. 5, Cas. 3): "Let the line `KH` be drawn according to the
third mode, cutting off from `EA`, `ZΛ` the ratio `EΘ : ZK` equal to the given ratio. Let `HZ : ZΛ` be equal to it …
so the rectangle `ΛZ·ZE` equals the rectangle `KZ·ΛK` … Then applying to the given line `ZΛ` the said rectangle
deficient by a square, the point `K` will be had." (`Λ = pt (z - l) 0`, on the side of `E`.) -/
def c09 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z b r : ℝ, 0 < z → 0 < b → 0 < r →
    ∀ l : ℝ, 0 < l →
      dist (pt E u v z 0) (pt E u v z b) = r * dist (pt E u v z 0) (pt E u v (z - l) 0) →
      ∀ x, Sol E u v z b z r (Set.Iio 0) (0 < ·) x →
        dist (pt E u v z 0) (pt E u v x 0) + dist (pt E u v x 0) (pt E u v (z - l) 0) =
            dist (pt E u v z 0) (pt E u v (z - l) 0) ∧
          dist (pt E u v z 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z - l) 0) =
            dist (pt E u v (z - l) 0) (pt E u v z 0) * dist (pt E u v z 0) E

private lemma c09_red {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {z b r l x : ℝ} (hz : 0 < z)
    (hb : 0 < b) (hr : 0 < r) (hl : 0 < l)
    (hd : dist (pt E u v z 0) (pt E u v z b) = r * dist (pt E u v z 0) (pt E u v (z - l) 0))
    (hx : Sol E u v z b z r (Set.Iio 0) (0 < ·) x) :
    dist (pt E u v z 0) (pt E u v x 0) + dist (pt E u v x 0) (pt E u v (z - l) 0) =
        dist (pt E u v z 0) (pt E u v (z - l) 0) ∧
      dist (pt E u v z 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z - l) 0) =
        dist (pt E u v (z - l) 0) (pt E u v z 0) * dist (pt E u v z 0) E := by
  obtain ⟨hs, -, -, -, -⟩ := L5c3 hz hb
  obtain ⟨hx0, e⟩ := sol_aux h hb hr hs hx hd
  have hx0 : x < 0 := hx0
  abs_simp_at e
  have k : (x - z) * (x - (z - l)) = -(l * z) := by linear_combination e
  have hxl : 0 < x - (z - l) := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show x - z ≤ 0 by linarith) hc, mul_pos hl hz]
  refine ⟨def_pt E u v (by nlinarith), ?_⟩
  simp only [d_xx, d_E]
  abs_simp
  linear_combination (-(‖u‖ * ‖u‖)) * k

theorem c09_true : c09 := by
  intro E u v h z b r hz hb hr l hl hd x hx
  exact c09_red h hz hb hr hl hd hx

/-- apollonius-cutting-off-of-a-ratio-i-5-3d (Lib. I, Loc. 5, Cas. 3): "But it is not always possible to draw such a
line, namely whenever the rectangle `ΛZ·ZE` is greater than the square on half of `ΛZ`: for then the application
cannot be made; and so the construction of the problem is not always possible, nor in every case. But it is done in a
single way, if the line sought meets the line `ZΛ` in its middle at the point `K`, and the rectangle `ΛZ·ZE` equals
the rectangle `ZK·KΛ`, so that it satisfies the problem." -/
def c10 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z b r : ℝ, 0 < z → 0 < b → 0 < r →
    ∀ l : ℝ, 0 < l →
      dist (pt E u v z 0) (pt E u v z b) = r * dist (pt E u v z 0) (pt E u v (z - l) 0) →
      ((dist (pt E u v (z - l) 0) (pt E u v z 0) / 2) ^ 2 <
          dist (pt E u v (z - l) 0) (pt E u v z 0) * dist (pt E u v z 0) E →
        ¬∃ x, Sol E u v z b z r (Set.Iio 0) (0 < ·) x) ∧
      ∀ x, x = z - l / 2 →
        dist (pt E u v z 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z - l) 0) =
          dist (pt E u v (z - l) 0) (pt E u v z 0) * dist (pt E u v z 0) E →
        Sol E u v z b z r (Set.Iio 0) (0 < ·) x ∧ ∀ x', Sol E u v z b z r (Set.Iio 0) (0 < ·) x' → x' = x

theorem c10_true : c10 := by
  intro E u v h z b r hz hb hr l hl hd
  have hu := nu_pos h
  have hv := nv_pos h
  constructor
  · rintro hlt ⟨x, hx⟩
    obtain ⟨e1, e2⟩ := c09_red h hz hb hr hl hd hx
    rw [← e2, ← dist_comm (pt E u v z 0) (pt E u v (z - l) 0), ← e1] at hlt
    nlinarith [sq_nonneg (dist (pt E u v z 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v (z - l) 0))]
  · intro x hx he
    subst hx
    simp only [d_xx, d_E] at he
    abs_simp_at he
    have hl4 : l = 4 * z := by
      have : (l * ‖u‖ * ‖u‖) * (l - 4 * z) = 0 := by linear_combination 4 * he
      rcases mul_eq_zero.1 this with h0 | h0
      · exfalso; have : 0 < l * ‖u‖ * ‖u‖ := by positivity
        linarith
      · linarith
    subst hl4
    have hrr : r * ‖u‖ / ‖v‖ = G z b z (-z) := by
      rw [(L5c3 hz hb).2.2.2.1]
      rw [d_H, d_xx, abs_of_pos hb] at hd
      abs_simp_at hd
      field_simp
      linear_combination (-1 : ℝ) * hd
    have key := (L5c3_class (E := E) h hz hb hr).2.1 hrr
    have hx : z - 4 * z / 2 = -z := by ring
    rw [hx]
    exact ⟨(key (-z)).2 rfl, fun x' hx' => (key x').1 hx'⟩

/-- apollonius-cutting-off-of-a-ratio-i-5-3ext (Lib. I, Loc. 5, Cas. 3): "This ratio is determined by … finding in
the line `EZ` a point `Λ` such that, `ZΛ` being bisected at `K`, the rectangle `ΛZ·ZE` equals the rectangle `KZ·KΛ`
… so `KZ` is double of `ZE`, and `ZE` will be equal to `EK` … I say moreover that if `HK` is joined, `ΘE : ZK` will be
as `HZ : ZΛ` … This extreme ratio is composed if `EK` is made equal to `ZE` and `HK` is joined." (`K = pt (-z) 0`,
`ZΛ = 2 ZK`, so `Λ = pt (-3 z) 0`.) -/
def c11 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z b : ℝ, 0 < z → 0 < b →
    (∀ l : ℝ, 0 < l →
      dist (pt E u v (z - l) 0) (pt E u v z 0) * dist (pt E u v z 0) E =
          dist (pt E u v (z - l / 2) 0) (pt E u v z 0) * dist (pt E u v (z - l / 2) 0) (pt E u v (z - l) 0) →
        dist (pt E u v z 0) E = dist (pt E u v (z - l / 2) 0) E) ∧
    ∀ y, cut E u v z b (-z) y →
      dist E (pt E u v 0 y) / dist (pt E u v z 0) (pt E u v (-z) 0) =
        dist (pt E u v z 0) (pt E u v z b) / dist (pt E u v z 0) (pt E u v (-(3 * z)) 0)

theorem c11_true : c11 := by
  intro E u v h z b hz hb
  have hu := nu_pos h
  have hv := nv_pos h
  constructor
  · intro l hl he
    simp only [d_xx, d_E] at he ⊢
    abs_simp_at he
    have hl4 : l = 4 * z := by
      have : (l * ‖u‖ * ‖u‖) * (l - 4 * z) = 0 := by linear_combination (-4) * he
      rcases mul_eq_zero.1 this with h0 | h0
      · exfalso; have : 0 < l * ‖u‖ * ‖u‖ := by positivity
        linarith
      · linarith
    subst hl4
    abs_simp
    ring
  · intro y hc
    rw [cut_iff h (show -z ≠ z by linarith)] at hc
    subst hc
    simp only [d_Ey, d_xx, d_H]
    rw [show b * -z / (-z - z) = b / 2 by field_simp; ring]
    abs_simp
    field_simp
    ring

/-- apollonius-cutting-off-of-a-ratio-i-5-3max (Lib. I, Loc. 5, Cas. 3): "It must first be inquired whether this line
`HK` cuts off a greater or smaller ratio than any other drawn through the point `H` and meeting the lines `EA`,
`ZΛ` … whence the ratio `EΘ : ZK` is greater than any ratios that can be cut off by any lines drawn through the point
`H` and meeting the lines `EA`, `ZΛ`. I say also that lines nearer to `HK` always cut off greater ratios than those
more remote from it … It is also plain that the greatest ratio `EΘ : ZK` is equal to the ratio of `ZH` to four times
`ZE`." (`K = pt (-z) 0`; a line nearer to `HK` meets `L₁` nearer to `K`, on the same side.) -/
def c12 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z b : ℝ, 0 < z → 0 < b →
    ∀ y₀, cut E u v z b (-z) y₀ →
      (∀ x y, Ln E u v z b (Set.Iio 0) (0 < ·) x y → x ≠ -z → rat E u v z x y < rat E u v z (-z) y₀) ∧
      (∀ x₁ y₁ x₂ y₂, Ln E u v z b (Set.Iio 0) (0 < ·) x₁ y₁ → Ln E u v z b (Set.Iio 0) (0 < ·) x₂ y₂ →
        ((-z ≤ x₁ ∧ x₁ < x₂) ∨ (x₂ < x₁ ∧ x₁ ≤ -z)) → rat E u v z x₂ y₂ < rat E u v z x₁ y₁) ∧
      rat E u v z (-z) y₀ = dist (pt E u v z 0) (pt E u v z b) / (4 * dist (pt E u v z 0) E)

theorem c12_true : c12 := by
  intro E u v h z b hz hb y₀ hc
  have hu := nu_pos h
  have hv := nv_pos h
  obtain ⟨hs, hL, hR, hval, -⟩ := L5c3 hz hb
  have r0 : rat E u v z (-z) y₀ = ‖v‖ / ‖u‖ * G z b z (-z) :=
    (ln_facts h hb (by linarith) (by linarith) hc).2
  have hk : 0 < ‖v‖ / ‖u‖ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro x y hl hne
    rw [rat_G h hb hs hl, r0]
    apply mul_lt_mul_of_pos_left _ hk
    have hx : x < 0 := hl.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hL (show x ≤ -z from hlt.le) (show -z ≤ -z from le_rfl) hlt
    · exact hR (show -z ≤ -z ∧ -z < 0 from ⟨le_rfl, by linarith⟩) (show -z ≤ x ∧ x < 0 from ⟨hgt.le, hx⟩) hgt
  · intro x₁ y₁ x₂ y₂ h1 h2 hc
    rw [rat_G h hb hs h1, rat_G h hb hs h2]
    apply mul_lt_mul_of_pos_left _ hk
    have hx1 : x₁ < 0 := h1.1
    have hx2 : x₂ < 0 := h2.1
    rcases hc with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · exact hR (show -z ≤ x₁ ∧ x₁ < 0 from ⟨hc1, hx1⟩) (show -z ≤ x₂ ∧ x₂ < 0 from ⟨by linarith, hx2⟩) hc2
    · exact hL (show x₂ ≤ -z by linarith) (show x₁ ≤ -z from hc2) hc1
  · rw [r0, hval, d_H, d_E, abs_of_pos hb, abs_of_pos hz]
    field_simp

/-- apollonius-cutting-off-of-a-ratio-i-5-3c (Lib. I, Loc. 5, Cas. 3): "The problem will be composed in this way …
let `EK` be made equal to `ZE` and `HK` joined. This line `HK` will cut off a greater ratio than any other line drawn
through `H` and meeting `EA`, `ZΛ`. The proposed ratio will be either equal to the ratio `EΘ : ZK` … or greater, or
less. If the given ratio is equal to `EΘ : ZK`, the line `HK` solves the problem, and it alone … If it is greater, the
problem will be impossible … If the ratio `M : N` is less than `EΘ : ZK` … it will be possible to apply … in two ways,
namely on either side of the point `K`; and the points `O` and `Π` of the lines sought will be had … each of `HO`,
`HΠ` satisfies what is sought." -/
def c13 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z b r : ℝ, 0 < z → 0 < b → 0 < r →
    ConSol E u v z b z (Set.Iio 0) (0 < ·) ∧
    ∀ y₀, cut E u v z b (-z) y₀ →
      (r = rat E u v z (-z) y₀ → ∀ x, Sol E u v z b z r (Set.Iio 0) (0 < ·) x ↔ x = -z) ∧
      (rat E u v z (-z) y₀ < r → ¬∃ x, Sol E u v z b z r (Set.Iio 0) (0 < ·) x) ∧
      (r < rat E u v z (-z) y₀ → ∃ x₁ x₂, x₁ < -z ∧ -z < x₂ ∧ Sol E u v z b z r (Set.Iio 0) (0 < ·) x₁ ∧
        Sol E u v z b z r (Set.Iio 0) (0 < ·) x₂ ∧
        ∀ x, Sol E u v z b z r (Set.Iio 0) (0 < ·) x → x = x₁ ∨ x = x₂)

theorem c13_true : c13 := by
  intro E u v h z b r hz hb hr
  refine ⟨consol h hz hb hz.ne' _ _, ?_⟩
  intro y₀ hc
  have hu := nu_pos h
  have hv := nv_pos h
  have r0 : rat E u v z (-z) y₀ = ‖v‖ / ‖u‖ * G z b z (-z) :=
    (ln_facts h hb (by linarith) (by linarith) hc).2
  obtain ⟨-, k1, k2, k3⟩ := L5c3_class (E := E) h hz hb hr
  obtain ⟨c1, c2, c3⟩ := conv (r := r) (g := G z b z (-z)) hu hv
  rw [r0]
  exact ⟨fun e => k1 (c1.1 e), fun e => k2 (c3.1 e), fun e => k3 (c2.1 e)⟩

/-- apollonius-cutting-off-of-a-ratio-i-5-dior (Lib. I, Loc. 5): "The parallel being drawn, the given ratio will be
either equal to the ratio of `ZH` to four times `ZE`, or greater, or less. If equal, the problem is composed according
to the first and second case, and in a single way according to the third. If greater, it can be composed in two ways,
namely by the first and second mode. But if the ratio is less, the construction can be made in four ways: by the first
and second, and twice by the third." -/
def c14 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z b r : ℝ, 0 < z → 0 < b → 0 < r →
    (r = dist (pt E u v z 0) (pt E u v z b) / (4 * dist (pt E u v z 0) E) →
      (∃! x, Sol E u v z b z r (Set.Ioi z) (0 < ·) x) ∧ (∃! x, Sol E u v z b z r (Set.Ioo 0 z) (· < 0) x) ∧
      ∃! x, Sol E u v z b z r (Set.Iio 0) (0 < ·) x) ∧
    (dist (pt E u v z 0) (pt E u v z b) / (4 * dist (pt E u v z 0) E) < r →
      (∃! x, Sol E u v z b z r (Set.Ioi z) (0 < ·) x) ∧ (∃! x, Sol E u v z b z r (Set.Ioo 0 z) (· < 0) x) ∧
      ¬∃ x, Sol E u v z b z r (Set.Iio 0) (0 < ·) x) ∧
    (r < dist (pt E u v z 0) (pt E u v z b) / (4 * dist (pt E u v z 0) E) →
      (∃! x, Sol E u v z b z r (Set.Ioi z) (0 < ·) x) ∧ (∃! x, Sol E u v z b z r (Set.Ioo 0 z) (· < 0) x) ∧
      ∃ x₁ x₂, x₁ ≠ x₂ ∧ Sol E u v z b z r (Set.Iio 0) (0 < ·) x₁ ∧ Sol E u v z b z r (Set.Iio 0) (0 < ·) x₂ ∧
        ∀ x, Sol E u v z b z r (Set.Iio 0) (0 < ·) x → x = x₁ ∨ x = x₂)

theorem c14_true : c14 := by
  intro E u v h z b r hz hb hr
  have hu := nu_pos h
  have hv := nv_pos h
  obtain ⟨hs1, hG1, -, hex1⟩ := L5c1 hz hb
  obtain ⟨hs2, hG2, -, hex2⟩ := L5c2 hz hb
  have U1 := uniq_of h hb hr hs1 (Or.inr hG1) hex1 (E := E) (S := (0 < ·))
  have U2 := uniq_of h hb hr hs2 (Or.inl hG2) hex2 (E := E) (S := (· < 0))
  obtain ⟨-, k1, k2, k3⟩ := L5c3_class (E := E) h hz hb hr
  have hval := (L5c3 hz hb).2.2.2.1
  have r0 : dist (pt E u v z 0) (pt E u v z b) / (4 * dist (pt E u v z 0) E) =
      ‖v‖ / ‖u‖ * G z b z (-z) := by
    rw [hval, d_H, d_E, abs_of_pos hb, abs_of_pos hz]; field_simp
  obtain ⟨c1, c2, c3⟩ := conv (r := r) (g := G z b z (-z)) hu hv
  rw [r0]
  refine ⟨fun e => ⟨U1, U2, ⟨-z, (k1 (c1.1 e) _).2 rfl, fun x hx => (k1 (c1.1 e) x).1 hx⟩⟩,
    fun e => ⟨U1, U2, k2 (c3.1 e)⟩, fun e => ⟨U1, U2, ?_⟩⟩
  obtain ⟨x₁, x₂, h1, h2, s1, s2, hall⟩ := k3 (c2.1 e)
  exact ⟨x₁, x₂, by linarith, s1, s2, hall⟩

/-! ## Locus 6 (`a > z`): the parallel through `H` to `L₂` meets `L₁` beyond `Z`, at `Θ = pt a 0` (`K` in case 1). -/

/-- apollonius-cutting-off-of-a-ratio-i-6-1 (Lib. I, Loc. 6, Cas. 1): "First let the line `ΘΛ` be drawn according to
the first case, cutting off from `ΓZ`, `EA` the ratio `EΘ : ZΛ` equal to the given ratio. Let the ratio `KH : ZM` be
made equal to the ratio `EΘ : ΛZ` … so the rectangle `EK·ZM` equals the rectangle `KΛ·ΛM`. The rectangle `MZ·EK` is
given … so the rectangle `KΛ·ΛM` is given, to be applied to the given line `KM` exceeding by a square … the line `ΛΘ`
alone solves the problem … And it is plain that lines nearer to the point `E`, as the line `OP`, cut off smaller
ratios than those cut off by lines more remote from it." (`K = pt a 0`, `M = pt (z + m) 0`.) -/
def c15 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b r : ℝ, 0 < z → z < a → 0 < b → 0 < r →
    ConSol E u v a b z (Set.Ioi a) (0 < ·) ∧
    (∀ m : ℝ, 0 < m →
      dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z + m) 0) →
      ∀ x, Sol E u v a b z r (Set.Ioi a) (0 < ·) x →
        |dist (pt E u v a 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v (z + m) 0)| =
            dist (pt E u v a 0) (pt E u v (z + m) 0) ∧
          dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z + m) 0) =
            dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z + m) 0)) ∧
    (∃! x, Sol E u v a b z r (Set.Ioi a) (0 < ·) x) ∧
    ∀ x₁ y₁ x₂ y₂, Ln E u v a b (Set.Ioi a) (0 < ·) x₁ y₁ → Ln E u v a b (Set.Ioi a) (0 < ·) x₂ y₂ →
      dist E (pt E u v 0 y₁) < dist E (pt E u v 0 y₂) → rat E u v z x₁ y₁ < rat E u v z x₂ y₂

theorem c15_true : c15 := by
  intro E u v h z a b r hz hza hb hr
  refine ⟨consol h hz hb (hz.trans hza).ne' _ _, ?_⟩
  obtain ⟨hs, hG, hH, hex⟩ := L6c1 hz hza hb
  have hs' : ∀ x ∈ Set.Ioi a, x ≠ a ∧ x ≠ z := fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩
  refine ⟨?_, uniq_of h hb hr hs (Or.inr hG) hex, ?_⟩
  · intro m hm hd x hx
    obtain ⟨hxs, e⟩ := sol_aux h hb hr hs hx hd
    have hxs : a < x := hxs
    abs_simp_at e
    have k : (x - a) * (x - (z + m)) = a * m := by linear_combination e
    have hxm : 0 < x - (z + m) := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x - a by linarith) hc,
        mul_pos (show 0 < a by linarith) hm]
    refine ⟨exc_pt E u v (by nlinarith), ?_⟩
    simp only [d_xx, d_E]
    abs_simp
    linear_combination (‖u‖ * ‖u‖) * k
  · intro x₁ y₁ x₂ y₂ h1 h2 hd
    exact near' h hb hs' (fun x₁ hx1 x₂ hx2 hlt => hG hx2 hx1 ((hH.lt_iff_gt hx1 hx2).1 hlt)) h1 h2 hd

/-- apollonius-cutting-off-of-a-ratio-i-6-2 (Lib. I, Loc. 6, Cas. 2): "Let the line `HΛ` now be drawn according to the
second mode, cutting off from `ΓZ`, `EB` the ratio `ΛE : ZK` equal to the given ratio. Let `ΘH : ZM` be made as
`ΛE : ZK` … so the rectangle `EΘ·MZ` equals the rectangle `ΘK·KM`. The rectangle `EΘ·MZ` is given … so the rectangle
`MK·KΘ` is given; and applying it to the line `MΘ` deficient by a square, the point `K` is given."
(`M = pt (z - m) 0`.) -/
def c16 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b r : ℝ, 0 < z → z < a → 0 < b → 0 < r →
    ∀ m : ℝ, 0 < m →
      dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z - m) 0) →
      ∀ x, Sol E u v a b z r (Set.Ioo z a) (· < 0) x →
        dist (pt E u v (z - m) 0) (pt E u v x 0) + dist (pt E u v x 0) (pt E u v a 0) =
            dist (pt E u v (z - m) 0) (pt E u v a 0) ∧
          dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z - m) 0) =
            dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z - m) 0)

theorem c16_true : c16 := by
  intro E u v h z a b r hz hza hb hr m hm hd x hx
  obtain ⟨hs, -, -, -⟩ := L6c3 hz hza hb
  obtain ⟨-, -, -, hs2, -, -, -, -⟩ := L6c2 hz hza hb (Real.sqrt_pos.2 (mul_pos (by linarith) hz))
    (Real.sq_sqrt (mul_pos (by linarith : (0:ℝ) < a) hz).le)
  obtain ⟨⟨h1, h2⟩, e⟩ := sol_aux h hb hr hs2 hx hd
  abs_simp_at e
  have k : (x - (z - m)) * (x - a) = -(a * m) := by linear_combination (-1 : ℝ) * e
  refine ⟨def_pt E u v (by nlinarith), ?_⟩
  simp only [d_xx, d_E]
  abs_simp
  linear_combination (-(‖u‖ * ‖u‖)) * k

/-- apollonius-cutting-off-of-a-ratio-i-6-2d (Lib. I, Loc. 6, Cas. 2): "Since in the composition the ratio `ΘH : ZM`
must be made equal to the given ratio, and a rectangle equal to the rectangle `ΘE·ZM` applied to the line `ΘM`
deficient by a square, the point `K` will fall on the line `ΘZ`. But it is not always possible to draw the line
sought. For if the rectangle `ΘE·ZM` is greater than the square of half of `ΘM`, the application cannot be made …
But it is done in a single way if a line is drawn through the point `K` which is in the middle of `ΘM`, on condition
that the rectangle `ΘK·KM` equals the rectangle `ΘE·ZM`; which will therefore satisfy the problem." -/
def c17 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b r : ℝ, 0 < z → z < a → 0 < b → 0 < r →
    ∀ m : ℝ, 0 < m →
      dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z - m) 0) →
      (∀ x, x ≠ z - m → x ≠ a →
        dist (pt E u v (z - m) 0) (pt E u v x 0) + dist (pt E u v x 0) (pt E u v a 0) =
          dist (pt E u v (z - m) 0) (pt E u v a 0) →
        dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z - m) 0) =
          dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z - m) 0) →
        z < x ∧ x < a) ∧
      ((dist (pt E u v a 0) (pt E u v (z - m) 0) / 2) ^ 2 <
          dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z - m) 0) →
        ¬∃ x, Sol E u v a b z r (Set.Ioo z a) (· < 0) x) ∧
      ∀ x, z < x → x < a → x = (a + (z - m)) / 2 →
        dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z - m) 0) =
          dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z - m) 0) →
        Sol E u v a b z r (Set.Ioo z a) (· < 0) x ∧
          ∀ x', Sol E u v a b z r (Set.Ioo z a) (· < 0) x' → x' = x

/-- The point of the application need not fall on `ΘZ`: with `EZ = 1`, `EΘ = 2`, `ZM = 6` the point `K` with
`EK = 1` on the far side of `E` lies inside `ΘM` and has `ΘK·KM = 3·4 = 12 = ΘE·ZM`. -/
theorem c17_false : ¬ c17 := by
  intro hc
  have hli := indep01
  have hu1 : ‖(EuclideanSpace.single 0 1 : Pt)‖ = 1 := by simp
  have hv1 : ‖(EuclideanSpace.single 1 1 : Pt)‖ = 1 := by simp
  obtain ⟨h1, -, -⟩ := hc 0 _ _ hli 1 2 1 (1 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 6
    (by norm_num) (by rw [d_H, d_xx, hu1, hv1]; norm_num)
  have := h1 (-1) (by norm_num) (by norm_num) (by simp only [d_xx, hu1]; norm_num)
    (by simp only [d_xx, d_E, hu1]; norm_num)
  norm_num at this

/-- apollonius-cutting-off-of-a-ratio-i-6-2ext (Lib. I, Loc. 6, Cas. 2): "That extreme ratio will be obtained … The
point `M` must be sought such that, `ΘM` being bisected at `K`, the rectangle `ΘE·ZM` equals `ΘK·KM` … so the line
`EK` is a mean proportional between `EΘ` and `EZ` … The proposition is composed in this way. Let a mean proportional
between `EΘ`, `EZ` be taken, the line `EK`. It is manifest that `ΘK` is greater than `KZ` … Let `KM` be made equal to
`ΘK`; the point `M` will be the point sought: that is, the rectangle `ΘE·ZM` will equal the rectangle `MK·KΘ` …
`HK` being joined and produced, I say that the line `HΛ` satisfies the proposition, that is that `ΛE : ZK = ΘH : ZM`."
(`M = pt (z - m) 0`; in the composition `K = pt k 0`, `k² = a z`, `M = pt (2 k - a) 0`.) -/
def c18 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b : ℝ, 0 < z → z < a → 0 < b →
    (∀ m : ℝ, 0 < m →
      dist (pt E u v a 0) (pt E u v ((a + (z - m)) / 2) 0) *
          dist (pt E u v ((a + (z - m)) / 2) 0) (pt E u v (z - m) 0) =
        dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z - m) 0) →
      dist (pt E u v ((a + (z - m)) / 2) 0) E ^ 2 = dist (pt E u v a 0) E * dist (pt E u v z 0) E) ∧
    ∀ k : ℝ, 0 < k → dist (pt E u v k 0) E ^ 2 = dist (pt E u v a 0) E * dist (pt E u v z 0) E →
      dist (pt E u v k 0) (pt E u v z 0) < dist (pt E u v a 0) (pt E u v k 0) ∧
      dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (2 * k - a) 0) =
        dist (pt E u v (2 * k - a) 0) (pt E u v k 0) * dist (pt E u v k 0) (pt E u v a 0) ∧
      ∀ y, cut E u v a b k y →
        dist E (pt E u v 0 y) / dist (pt E u v z 0) (pt E u v k 0) =
          dist (pt E u v a 0) (pt E u v a b) / dist (pt E u v z 0) (pt E u v (2 * k - a) 0)

/-- From `EK² = EΘ·EZ` to `k² = a z`. -/
private lemma kk_of {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {k a z : ℝ} (hk : 0 < k) (ha : 0 < a) (hz : 0 < z)
    (he : dist (pt E u v k 0) E ^ 2 = dist (pt E u v a 0) E * dist (pt E u v z 0) E) : k ^ 2 = a * z := by
  have hu := nu_pos h
  simp only [d_E] at he
  rw [abs_of_pos hk, abs_of_pos ha, abs_of_pos hz] at he
  have : ‖u‖ ^ 2 * (k ^ 2 - a * z) = 0 := by linear_combination he
  rcases mul_eq_zero.1 this with h0 | h0
  · exfalso; have : 0 < ‖u‖ ^ 2 := by positivity
    linarith
  · linarith

theorem c18_true : c18 := by
  intro E u v h z a b hz hza hb
  have hu := nu_pos h
  have hv := nv_pos h
  refine ⟨fun m hm he => mid_mean E u v (by linarith) hz hm he, ?_⟩
  intro k hk he
  have hkk := kk_of h hk (by linarith) hz he
  obtain ⟨hzk, hka, hd, hs, -, -, hval, -⟩ := L6c2 hz hza hb hk hkk
  refine ⟨?_, ?_, ?_⟩
  · simp only [d_xx]
    abs_simp
    nlinarith
  · simp only [d_xx, d_E]
    abs_simp
    linear_combination (-(‖u‖ * ‖u‖)) * hkk
  · intro y hc
    have r0 := (ln_facts h hb (by linarith : k ≠ a) (by linarith : k ≠ z) hc).2
    rw [rat] at r0
    rw [r0, hval, d_H, d_xx, abs_of_pos hb]
    abs_simp
    rw [show z - (2 * k - a) = a + z - 2 * k by ring]
    field_simp

/-- apollonius-cutting-off-of-a-ratio-i-6-2min (Lib. I, Loc. 6, Cas. 2): "Now it must be inquired whether the line
`HΛ` cuts off the ratio `ΛE : ZK` greater or smaller than all the lines that can be drawn through the point `H` and
meet the lines `EB`, `ZΓ` … the line `HΣ` cuts off a smaller ratio than that cut off by the line `HΠ`; and the line
`HΣ` is nearer to `HΛ` than the line `HΠ`; whence it is manifest that lines nearer to `HΛ` cut off smaller ratios than
those more remote from it." (`K = pt k 0`, `k² = a z`.) -/
def c19 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b : ℝ, 0 < z → z < a → 0 < b →
    ∀ k : ℝ, 0 < k → dist (pt E u v k 0) E ^ 2 = dist (pt E u v a 0) E * dist (pt E u v z 0) E →
    ∀ y₀, cut E u v a b k y₀ →
      (∀ x y, Ln E u v a b (Set.Ioo z a) (· < 0) x y → x ≠ k → rat E u v z k y₀ < rat E u v z x y) ∧
      ∀ x₁ y₁ x₂ y₂, Ln E u v a b (Set.Ioo z a) (· < 0) x₁ y₁ → Ln E u v a b (Set.Ioo z a) (· < 0) x₂ y₂ →
        ((k ≤ x₁ ∧ x₁ < x₂) ∨ (x₂ < x₁ ∧ x₁ ≤ k)) → rat E u v z x₁ y₁ < rat E u v z x₂ y₂

theorem c19_true : c19 := by
  intro E u v h z a b hz hza hb k hk he y₀ hc
  have hu := nu_pos h
  have hv := nv_pos h
  have hkk := kk_of h hk (by linarith) hz he
  obtain ⟨hzk, hka, -, hs, hL, hR, -, -⟩ := L6c2 hz hza hb hk hkk
  have r0 : rat E u v z k y₀ = ‖v‖ / ‖u‖ * G a b z k :=
    (ln_facts h hb (by linarith) (by linarith) hc).2
  have hκ : 0 < ‖v‖ / ‖u‖ := by positivity
  refine ⟨?_, ?_⟩
  · intro x y hl hne
    rw [rat_G h hb hs hl, r0]
    apply mul_lt_mul_of_pos_left _ hκ
    obtain ⟨hx1, hx2⟩ := hl.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hL (show z < x ∧ x ≤ k from ⟨hx1, hlt.le⟩) (show z < k ∧ k ≤ k from ⟨hzk, le_rfl⟩) hlt
    · exact hR (show k ≤ k ∧ k < a from ⟨le_rfl, hka⟩) (show k ≤ x ∧ x < a from ⟨hgt.le, hx2⟩) hgt
  · intro x₁ y₁ x₂ y₂ h1 h2 hc'
    rw [rat_G h hb hs h1, rat_G h hb hs h2]
    apply mul_lt_mul_of_pos_left _ hκ
    obtain ⟨h11, h12⟩ := h1.1
    obtain ⟨h21, h22⟩ := h2.1
    rcases hc' with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact hR (show k ≤ x₁ ∧ x₁ < a from ⟨c1, h12⟩) (show k ≤ x₂ ∧ x₂ < a from ⟨by linarith, h22⟩) c2
    · exact hL (show z < x₂ ∧ x₂ ≤ k from ⟨h21, by linarith⟩) (show z < x₁ ∧ x₁ ≤ k from ⟨h11, c2⟩) c1

/-- apollonius-cutting-off-of-a-ratio-i-6-2c (Lib. I, Loc. 6, Cas. 2): "The problem will be constructed in this way …
let `EK` be taken a mean proportional between `ΘE` and `EZ`, and `HK` joined and produced to `Λ`; the line `HΛ` will
cut off the ratio `ΛE : ZK`. The given ratio will be either that ratio, or less, or greater. If it is as `ΛE : ZK`,
the line `HΛ` satisfies the problem, and it is plain that it alone does so. If it is less than `ΛE : ZK`, the problem
is impossible. But if the given ratio is greater … on either side of the point the points `Π` and `P` will be had …
each of the lines `HΣ`, `HS` solves the problem." (`K = pt k 0`, `k² = a z`.) -/
def c20 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b r : ℝ, 0 < z → z < a → 0 < b → 0 < r →
    ConSol E u v a b z (Set.Ioo z a) (· < 0) ∧
    ∀ k : ℝ, 0 < k → dist (pt E u v k 0) E ^ 2 = dist (pt E u v a 0) E * dist (pt E u v z 0) E →
    ∀ y₀, cut E u v a b k y₀ →
      (r = rat E u v z k y₀ → ∀ x, Sol E u v a b z r (Set.Ioo z a) (· < 0) x ↔ x = k) ∧
      (r < rat E u v z k y₀ → ¬∃ x, Sol E u v a b z r (Set.Ioo z a) (· < 0) x) ∧
      (rat E u v z k y₀ < r → ∃ x₁ x₂, x₁ < k ∧ k < x₂ ∧ Sol E u v a b z r (Set.Ioo z a) (· < 0) x₁ ∧
        Sol E u v a b z r (Set.Ioo z a) (· < 0) x₂ ∧
        ∀ x, Sol E u v a b z r (Set.Ioo z a) (· < 0) x → x = x₁ ∨ x = x₂)

theorem c20_true : c20 := by
  intro E u v h z a b r hz hza hb hr
  refine ⟨consol h hz hb (hz.trans hza).ne' _ _, ?_⟩
  intro k hk he y₀ hc
  have hu := nu_pos h
  have hv := nv_pos h
  have hkk := kk_of h hk (by linarith) hz he
  obtain ⟨hzk, hka, -⟩ := L6c2 hz hza hb hk hkk
  have r0 : rat E u v z k y₀ = ‖v‖ / ‖u‖ * G a b z k :=
    (ln_facts h hb (by linarith) (by linarith) hc).2
  obtain ⟨-, k1, k2, k3⟩ := L6c2_class (E := E) (r := r) h hz hza hb hk hkk
  obtain ⟨c1, c2, c3⟩ := conv (r := r) (g := G a b z k) hu hv
  rw [r0]
  exact ⟨fun e => k1 (c1.1 e), fun e => k2 (c2.1 e), fun e => k3 (c3.1 e)⟩

/-- apollonius-cutting-off-of-a-ratio-i-6-2val (Lib. I, Loc. 6, Cas. 2): "The limit of the ratio is had in this way.
The ratio `ΛE : ZK` is as `ΘH : ZM`. Now `ZM` is the excess of `ΘE`, `EZ` taken together over `ΘE`, `EM`. But `ΘE`,
`EM` together equal twice `KE`, since `ΘK` equals `KM`. And twice `KE` is in square four times `ΘE·EZ` … Therefore the
ratio `ΛE : ZK` (which is less than any ratio cut off …) is the same as the ratio of `ΘH` to the excess by which
`ΘE`, `EZ` together exceed the line whose square is four times the rectangle under `ΘE`, `EZ`." (`K = pt k 0`,
`k² = a z`, `M = pt (2 k - a) 0`; `ΘE + EM` is taken with `EM` signed, which is the reading under which the first
step holds whichever side of `E` the point `M` falls, so it is stated as `ZM = ΘE + EZ - 2 KE`.) -/
def c21 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b : ℝ, 0 < z → z < a → 0 < b →
    ∀ k : ℝ, 0 < k → dist (pt E u v k 0) E ^ 2 = dist (pt E u v a 0) E * dist (pt E u v z 0) E →
    ∀ y₀, cut E u v a b k y₀ →
      rat E u v z k y₀ = dist (pt E u v a 0) (pt E u v a b) / dist (pt E u v z 0) (pt E u v (2 * k - a) 0) ∧
      dist (pt E u v z 0) (pt E u v (2 * k - a) 0) =
        dist (pt E u v a 0) E + dist (pt E u v z 0) E - 2 * dist (pt E u v k 0) E ∧
      (2 * dist (pt E u v k 0) E) ^ 2 = 4 * (dist (pt E u v a 0) E * dist (pt E u v z 0) E) ∧
      rat E u v z k y₀ = dist (pt E u v a 0) (pt E u v a b) /
        (dist (pt E u v a 0) E + dist (pt E u v z 0) E -
          Real.sqrt (4 * (dist (pt E u v a 0) E * dist (pt E u v z 0) E)))

theorem c21_true : c21 := by
  intro E u v h z a b hz hza hb k hk he y₀ hc
  have hu := nu_pos h
  have hv := nv_pos h
  have hkk := kk_of h hk (by linarith) hz he
  obtain ⟨hzk, hka, hd, -, -, -, hval, -⟩ := L6c2 hz hza hb hk hkk
  have r0 : rat E u v z k y₀ = ‖v‖ / ‖u‖ * G a b z k :=
    (ln_facts h hb (by linarith) (by linarith) hc).2
  have hsq : 4 * (dist (pt E u v a 0) E * dist (pt E u v z 0) E) = (2 * k * ‖u‖) ^ 2 := by
    simp only [d_E]; rw [abs_of_pos (by linarith : (0:ℝ) < a), abs_of_pos hz]
    linear_combination (-4 * ‖u‖ ^ 2) * hkk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [r0, hval, d_H, d_xx, abs_of_pos hb]
    abs_simp
    rw [show z - (2 * k - a) = a + z - 2 * k by ring]
    field_simp
  · simp only [d_xx, d_E]
    abs_simp
    ring
  · rw [hsq]; simp only [d_E]; rw [abs_of_pos hk]; ring
  · rw [hsq, Real.sqrt_sq (by positivity), r0, hval, d_H, abs_of_pos hb]
    simp only [d_E]
    abs_simp
    field_simp

/-- apollonius-cutting-off-of-a-ratio-i-6-3 (Lib. I, Loc. 6, Cas. 3): "Let the line `HΛ` be drawn according to the
third mode, cutting off from `EZ`, `EB` the lines `ΛE`, `KZ` in the given ratio. Let `ΘH : ZM` be made as
`ΛE : KZ` … so the rectangle `EΘ·ZM` equals the rectangle `ΘK·KM` … Applying to the given line `ΘM` that given
rectangle exceeding by a square, the point `K` will be had … It cannot be that the rectangle `ΘE·ZM` is less than the
rectangle `ΘZ·ZM`, since `EΘ` is greater than `ΘZ`, nor greater than `ΘE·EM`, since `EM` is greater than `ZM`.
Whence it is plain that the point `K` falls between the points `E`, `Z` … the line `HKΛ` satisfies the problem … it
alone does … whence it is manifest that the line `HP` cuts off a smaller ratio than that cut off by `HΛ`."
(`M = pt (z + m) 0`; `HP` is a line whose segment `PE` is the shorter.) -/
def c22 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b r : ℝ, 0 < z → z < a → 0 < b → 0 < r →
    ConSol E u v a b z (Set.Ioo 0 z) (· < 0) ∧
    (∀ m : ℝ, 0 < m →
      dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z + m) 0) →
      (∀ x, Sol E u v a b z r (Set.Ioo 0 z) (· < 0) x →
        |dist (pt E u v a 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v (z + m) 0)| =
            dist (pt E u v a 0) (pt E u v (z + m) 0) ∧
          dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z + m) 0) =
            dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z + m) 0)) ∧
      dist (pt E u v a 0) (pt E u v z 0) * dist (pt E u v z 0) (pt E u v (z + m) 0) <
          dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z + m) 0) ∧
      dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z + m) 0) <
          dist (pt E u v a 0) E * dist (pt E u v (z + m) 0) E ∧
      ∃ x, 0 < x ∧ x < z ∧
        |dist (pt E u v a 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v (z + m) 0)| =
            dist (pt E u v a 0) (pt E u v (z + m) 0) ∧
          dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z + m) 0) =
            dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z + m) 0)) ∧
    (∃! x, Sol E u v a b z r (Set.Ioo 0 z) (· < 0) x) ∧
    ∀ x₁ y₁ x₂ y₂, Ln E u v a b (Set.Ioo 0 z) (· < 0) x₁ y₁ → Ln E u v a b (Set.Ioo 0 z) (· < 0) x₂ y₂ →
      dist E (pt E u v 0 y₁) < dist E (pt E u v 0 y₂) → rat E u v z x₁ y₁ < rat E u v z x₂ y₂

private lemma c22_red {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {z a b r m x : ℝ} (hz : 0 < z) (hza : z < a)
    (hb : 0 < b) (hr : 0 < r) (hm : 0 < m)
    (hd : dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z + m) 0))
    (hx : Sol E u v a b z r (Set.Ioo 0 z) (· < 0) x) :
    0 < x ∧ x < z ∧
    |dist (pt E u v a 0) (pt E u v x 0) - dist (pt E u v x 0) (pt E u v (z + m) 0)| =
        dist (pt E u v a 0) (pt E u v (z + m) 0) ∧
      dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z + m) 0) =
        dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z + m) 0) := by
  obtain ⟨hs, -, -, -⟩ := L6c3 hz hza hb
  obtain ⟨⟨h0, hxz⟩, e⟩ := sol_aux h hb hr hs hx hd
  abs_simp_at e
  have k : (x - a) * (x - (z + m)) = a * m := by linear_combination e
  refine ⟨h0, hxz, exc_pt E u v (by nlinarith), ?_⟩
  simp only [d_xx, d_E]
  abs_simp
  linear_combination (‖u‖ * ‖u‖) * k

theorem c22_true : c22 := by
  intro E u v h z a b r hz hza hb hr
  refine ⟨consol h hz hb (hz.trans hza).ne' _ _, ?_⟩
  obtain ⟨hs, hG, hH, hex⟩ := L6c3 hz hza hb
  have hs' : ∀ x ∈ Set.Ioo 0 z, x ≠ a ∧ x ≠ z := fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩
  have hu := nu_pos h
  have hU := uniq_of h hb hr hs (Or.inl hG) hex (S := (· < 0)) (E := E)
  refine ⟨?_, hU, ?_⟩
  · intro m hm hd
    refine ⟨fun x hx => (c22_red h hz hza hb hr hm hd hx).2.2, ?_, ?_, ?_⟩
    · simp only [d_xx, d_E]
      abs_simp
      nlinarith [mul_pos (mul_pos hz hm) (mul_pos hu hu)]
    · simp only [d_xx, d_E]
      abs_simp
      nlinarith [mul_pos (mul_pos (show 0 < a by linarith) hz) (mul_pos hu hu)]
    · obtain ⟨x, hx, -⟩ := hU
      exact ⟨x, c22_red h hz hza hb hr hm hd hx⟩
  · intro x₁ y₁ x₂ y₂ h1 h2 hd
    exact near' h hb hs' (fun x₁ hx1 x₂ hx2 hlt => hG hx1 hx2 ((hH.lt_iff_lt hx1 hx2).1 hlt)) h1 h2 hd

/-- apollonius-cutting-off-of-a-ratio-i-6-4 (Lib. I, Loc. 6, Cas. 4): "Let the line `HΛ` be drawn according to the
fourth mode, cutting off from `EA`, `ZΛ` the ratio `EK : ΛZ` equal to the given ratio. Let `ΘH : ZM` be made in the
same ratio … so the rectangle `ZM·ΘE` equals the rectangle `ΘΛ·ΛM` … Applying therefore to the given line `ΘM` that
rectangle deficient by a square, the point `Λ` will be given." (`M = pt (z - m) 0`.) -/
def c23 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b r : ℝ, 0 < z → z < a → 0 < b → 0 < r →
    ∀ m : ℝ, 0 < m →
      dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z - m) 0) →
      ∀ x, Sol E u v a b z r (Set.Iio 0) (0 < ·) x →
        dist (pt E u v a 0) (pt E u v x 0) + dist (pt E u v x 0) (pt E u v (z - m) 0) =
            dist (pt E u v a 0) (pt E u v (z - m) 0) ∧
          dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z - m) 0) =
            dist (pt E u v z 0) (pt E u v (z - m) 0) * dist (pt E u v a 0) E

private lemma c23_red {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {z a b r m x : ℝ} (hz : 0 < z) (hza : z < a)
    (hb : 0 < b) (hr : 0 < r) (hm : 0 < m)
    (hd : dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z - m) 0))
    (hx : Sol E u v a b z r (Set.Iio 0) (0 < ·) x) :
    dist (pt E u v a 0) (pt E u v x 0) + dist (pt E u v x 0) (pt E u v (z - m) 0) =
        dist (pt E u v a 0) (pt E u v (z - m) 0) ∧
      dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z - m) 0) =
        dist (pt E u v z 0) (pt E u v (z - m) 0) * dist (pt E u v a 0) E := by
  obtain ⟨hs, -, -, -, -⟩ := L6c4 hz hza hb (Real.sqrt_pos.2 (mul_pos (by linarith) hz))
    (Real.sq_sqrt (mul_pos (by linarith : (0:ℝ) < a) hz).le)
  obtain ⟨hx0, e⟩ := sol_aux h hb hr hs hx hd
  have hx0 : x < 0 := hx0
  abs_simp_at e
  have k : (x - a) * (x - (z - m)) = -(a * m) := by linear_combination e
  have hxm : 0 < x - (z - m) := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show x - a ≤ 0 by linarith) hc,
      mul_pos (show 0 < a by linarith) hm]
  refine ⟨def_pt E u v (by nlinarith), ?_⟩
  simp only [d_xx, d_E]
  abs_simp
  linear_combination (-(‖u‖ * ‖u‖)) * k

theorem c23_true : c23 := by
  intro E u v h z a b r hz hza hb hr m hm hd x hx
  exact c23_red h hz hza hb hr hm hd hx

/-- apollonius-cutting-off-of-a-ratio-i-6-4d (Lib. I, Loc. 6, Cas. 4): "Since in the composition `ΘH` must be to `ZM`
in the proposed ratio, and to the line `ΘM` a rectangle equal to the rectangle `ΘE·ZM` applied deficient by a square,
namely the rectangle `ΘΛ·ΛM`, and the line `HΛ` joined: that point `Λ` cannot be had in every case. And so the
construction of the problem is not always possible, nor in every case. But it is done in a single way if the line
`MΘ` is bisected at the point `Λ`." -/
def c24 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b : ℝ, 0 < z → z < a → 0 < b →
    (∃ r, 0 < r ∧ ¬∃ x, Sol E u v a b z r (Set.Iio 0) (0 < ·) x) ∧
    ∀ r m : ℝ, 0 < r → 0 < m →
      dist (pt E u v a 0) (pt E u v a b) = r * dist (pt E u v z 0) (pt E u v (z - m) 0) →
      ∀ x, x < 0 → x = (a + (z - m)) / 2 →
        dist (pt E u v a 0) (pt E u v x 0) * dist (pt E u v x 0) (pt E u v (z - m) 0) =
          dist (pt E u v a 0) E * dist (pt E u v z 0) (pt E u v (z - m) 0) →
        Sol E u v a b z r (Set.Iio 0) (0 < ·) x ∧ ∀ x', Sol E u v a b z r (Set.Iio 0) (0 < ·) x' → x' = x

theorem c24_true : c24 := by
  intro E u v h z a b hz hza hb
  have hu := nu_pos h
  have hv := nv_pos h
  have ha : 0 < a := by linarith
  have hs := (L6c4 hz hza hb (Real.sqrt_pos.2 (mul_pos ha hz)) (Real.sq_sqrt (mul_pos ha hz).le)).1
  constructor
  · refine ⟨b * ‖v‖ / (a * ‖u‖), by positivity, ?_⟩
    rintro ⟨x, hx⟩
    rw [sol_G h hb hs] at hx
    obtain ⟨hx0, e⟩ := hx
    have hx0 : x < 0 := hx0
    have e' : G a b z x = b / a := by rw [e]; field_simp
    have : G a b z x < b / a := by
      simp only [G]; abs_simp
      rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) ha]
      nlinarith [mul_pos hb (mul_pos (neg_pos.2 hx0) (mul_pos ha hz)), mul_pos hb (mul_pos_of_neg_of_neg hx0 hx0)]
    linarith
  · intro r m hr hm hd x hx0 hx he
    subst hx
    simp only [d_xx, d_E] at he
    abs_simp_at he
    have he' : ((a - (z - m)) / 2) ^ 2 = a * m := by
      have : ‖u‖ ^ 2 * (((a - (z - m)) / 2) ^ 2 - a * m) = 0 := by linear_combination he
      rcases mul_eq_zero.1 this with h0 | h0
      · exfalso; have : 0 < ‖u‖ ^ 2 := by positivity
        linarith
      · linarith
    set k := -((a + (z - m)) / 2) with hkdef
    have hk : 0 < k := by linarith
    have hkk : k ^ 2 = a * z := by rw [hkdef]; linear_combination he'
    have hxk : (a + (z - m)) / 2 = -k := by rw [hkdef]; ring
    obtain ⟨-, -, -, hval, -⟩ := L6c4 hz hza hb hk hkk
    have hrr : r * ‖u‖ / ‖v‖ = G a b z (-k) := by
      rw [hval]
      rw [d_H, d_xx, abs_of_pos hb] at hd
      abs_simp_at hd
      have hm' : m = a + z + 2 * k := by rw [hkdef]; ring
      rw [div_eq_div_iff hv.ne' (by positivity)]
      rw [hm'] at hd
      linear_combination (-1 : ℝ) * hd
    have key := (L6c4_class (E := E) h hz hza hb hr hk hkk).2.1 hrr
    rw [hxk]
    exact ⟨(key (-k)).2 rfl, fun x' hx' => (key x').1 hx'⟩

/-- apollonius-cutting-off-of-a-ratio-i-6-4ext (Lib. I, Loc. 6, Cas. 4): "That this extreme ratio may be had, let us
put it as `ΘH : ZM`; and `ΘM` being bisected at `Λ`, the rectangle `ΘΛ·ΛM` must be found equal to the rectangle
`ZM·ΘE` … Therefore `ΛE` is a mean proportional between `ΘE` and `EZ` … The proposition is composed in this way …
let `EΛ` be taken a mean proportional between `ΘE`, `EZ`, and `MΛ` put equal to `ΛΘ`. I say that the point `M` is the
point sought, and that the rectangle `ΘΛ·ΛM` equals the rectangle `ZM·ΘE` … `HΛ` being joined, I say that
`EK : ZΛ = ΘH : ZM` … And it is manifest that the line `HΛ` cuts off the ratio `EK : ZΛ` either smaller or greater
than any other ratio that can be cut off by any line drawn through the point `H` and meeting `EA`, `ZΛ`."
(Analysis: `M = pt (z - m) 0`; composition: `Λ = pt (-k) 0`, `k² = a z`, `M = pt (-2 k - a) 0`.) -/
def c25 : Prop :=
  ∀ (E u v : Pt), LinearIndependent ℝ ![u, v] → ∀ z a b : ℝ, 0 < z → z < a → 0 < b →
    (∀ m : ℝ, 0 < m →
      dist (pt E u v a 0) (pt E u v ((a + (z - m)) / 2) 0) *
          dist (pt E u v ((a + (z - m)) / 2) 0) (pt E u v (z - m) 0) =
        dist (pt E u v z 0) (pt E u v (z - m) 0) * dist (pt E u v a 0) E →
      dist (pt E u v ((a + (z - m)) / 2) 0) E ^ 2 = dist (pt E u v a 0) E * dist (pt E u v z 0) E) ∧
    ∀ k : ℝ, 0 < k → dist (pt E u v (-k) 0) E ^ 2 = dist (pt E u v a 0) E * dist (pt E u v z 0) E →
      dist (pt E u v a 0) (pt E u v (-k) 0) * dist (pt E u v (-k) 0) (pt E u v (-(2 * k) - a) 0) =
        dist (pt E u v z 0) (pt E u v (-(2 * k) - a) 0) * dist (pt E u v a 0) E ∧
      ∀ y₀, cut E u v a b (-k) y₀ →
        dist E (pt E u v 0 y₀) / dist (pt E u v z 0) (pt E u v (-k) 0) =
            dist (pt E u v a 0) (pt E u v a b) / dist (pt E u v z 0) (pt E u v (-(2 * k) - a) 0) ∧
          ((∀ x y, Ln E u v a b (Set.Iio 0) (0 < ·) x y → x ≠ -k → rat E u v z x y < rat E u v z (-k) y₀) ∨
            ∀ x y, Ln E u v a b (Set.Iio 0) (0 < ·) x y → x ≠ -k → rat E u v z (-k) y₀ < rat E u v z x y)

theorem c25_true : c25 := by
  intro E u v h z a b hz hza hb
  have hu := nu_pos h
  have hv := nv_pos h
  have ha : 0 < a := by linarith
  refine ⟨fun m hm he => mid_mean E u v ha hz hm (by rw [he, mul_comm]), ?_⟩
  intro k hk he
  have hkk : k ^ 2 = a * z := by
    simp only [d_E] at he
    rw [abs_of_neg (by linarith : -k < 0), abs_of_pos ha, abs_of_pos hz] at he
    have : ‖u‖ ^ 2 * (k ^ 2 - a * z) = 0 := by linear_combination he
    rcases mul_eq_zero.1 this with h0 | h0
    · exfalso; have : 0 < ‖u‖ ^ 2 := by positivity
      linarith
    · linarith
  obtain ⟨hs, hL, hR, hval, -⟩ := L6c4 hz hza hb hk hkk
  refine ⟨?_, ?_⟩
  · simp only [d_xx, d_E]
    abs_simp
    linear_combination (‖u‖ * ‖u‖) * hkk
  · intro y₀ hc
    have r0 : rat E u v z (-k) y₀ = ‖v‖ / ‖u‖ * G a b z (-k) :=
      (ln_facts h hb (by linarith) (by linarith) hc).2
    refine ⟨?_, Or.inl ?_⟩
    · have r1 := r0
      rw [rat] at r1
      rw [r1, hval, d_H, d_xx, abs_of_pos hb]
      abs_simp
      rw [show z - (-(2 * k) - a) = a + z + 2 * k by ring]
      field_simp
    · intro x y hl hne
      rw [rat_G h hb hs hl, r0]
      apply mul_lt_mul_of_pos_left _ (by positivity)
      have hx : x < 0 := hl.1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hL (show x ≤ -k from hlt.le) (show -k ≤ -k from le_rfl) hlt
      · exact hR (show -k ≤ -k ∧ -k < 0 from ⟨le_rfl, by linarith⟩) (show -k ≤ x ∧ x < 0 from ⟨hgt.le, hx⟩) hgt

end OldestOpen.Listed.r4u02
