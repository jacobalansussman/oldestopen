import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Unit r3u51, half b: *Fragmentum mathematicum Bobiense*, [Ps.-Aristotle] *Problemata* XV, XVI, XIX,
Hero, *De mensuris*

Conventions (beyond the shared rules):
- Parabola (c26, c27): the section of a right-angled cone, by its symptom with respect to the axis
  (Apollonius I.11): with vertex `A`, unit axis direction `u` and parameter ("the line along which the
  ordinates are applied") `p > 0`, a point `P` lies on it when the square on its ordinate,
  `‖P - A‖² - ⟪P - A, u⟫²`, equals the rectangle of `p` and the abscissa `⟪P - A, u⟫`. The point `B` at a
  quarter of the parameter from the vertex is `A + (p/4) u`. A tangent (Apollonius' "touches") is a line
  through the point that meets the section in no other point; the tangent at `E` is taken through its
  meeting point `Δ` with the axis (`Δ ≠ E`). The diameter `AB` of the fragment is read as the axis (R8:
  the focal property holds only there). The opening words of c26 are lost; its points are read from the
  surviving proof and from c27: `H` the foot of the ordinate from `E`, `Z` the meeting point of the
  tangent with the line through the vertex perpendicular to the axis.
- c27: the parallel `EZ` points into the mouth of the section (`Z = E + t u`, `t > 0`), and `Θ` lies on the
  tangent beyond `E` (`Sbtw Δ E Θ`); "reflected at equal angles" is `∠ZEΘ = ∠BEΔ` (the angles with the
  tangent).
- c30, c31: the arc `ABΓ` has centre `Δ` (here `D`), its chord `AΓ` (here `AG`) is the side of the inscribed
  square (`∠ADG` right), `B` is on the circle with `BD ⟂ AG` meeting `AG` at `E` between `D` and `B`, `Θ`
  the midpoint of `BD`. A point `H` of the arc is a point of the circle strictly on `B`'s side of the chord,
  other than `B` (the parallel `ZH` is a line distinct from `BD`). The ray comes in along `ZH`, parallel to
  `BD` and in the direction from `D` to `B`; it is "reflected at equal angles between `E` and `Θ`" when
  some point `K` strictly between `E` and `Θ` makes `∠ZHD = ∠DHK` (equal angles with the radius, the normal
  of the circle). c31's spherical mirror is the surface traced by the arc revolving about `BD`: the
  points of the sphere about `D` through `B` strictly on `B`'s side of the plane through `E` perpendicular
  to `BD`; the same hypotheses are stated in space.
- c33: equal angles at the vertex `O` cut off segments `XY`, `YZ` on a line, with `F` the foot of the
  perpendicular from `O` and `X, Y, Z` in that order going away from `F`; the farther segment is greater.
- c35: a great circle is the sphere cut by a plane through its centre; "the same points" are two
  diametrically opposite points (the horns of the half moon, ends of a diameter of the circle).
- c39: the roll is a right circular cylinder of radius `R` about the vertical axis, a cut is a plane
  `n₀x + n₁y + n₂z = c` meeting every vertical line (`n₂ ≠ 0`); unrolling maps the point of angle
  `θ ∈ [0, 2π)` and height `z` to `(Rθ, z)`. "Parallel to the base" is `n₀ = n₁ = 0`.
- c42, c44: a row of `n` things "has a middle" when some place has as many things before it as after.
- c43: a ratio of numbers `c : a` (`c > a`) is multiple when `c = m a`, `m ≥ 2`, superparticular when
  `n c = (n + 1) a`, `n ≥ 1`. Two ratios "in succession" are `a : b : c` with `b : a = c : b`.
- c45, c46: the surface of a sphere is measured by the 2-dimensional Hausdorff measure of the sphere; a great
  circle's area by the 2-dimensional Hausdorff measure of the disc cut by a plane through the centre (c45
  compares two such measures, so Mathlib's unnormalised `μH[2]` is harmless there; c46 compares an area with
  a length, so it uses the true area `π/4 · μH[2]`), its perimeter is the 1-dimensional Hausdorff measure
  (length) of its circumference.
- c47: the square `ABCD` is `A`, `B`, `C = B + (D - A)`, `D` with `AB = AD` and a right angle at `A`; "take
  half the diagonal from corner to corner" lays off, from each corner along each of the two sides at it, a
  length equal to half the diagonal (`layoff X Y ℓ`, the point at distance `ℓ` from `X` towards `Y`).
- c48: a regular octagon is eight points in convex position with equal sides and equal angles; its area is
  that of their convex hull. The perimeter rule ("three times the diameter of the circle and the
  fourteenth; and you find the side exactly") is too corrupt to have one meaning and is not stated.
- c49, c50: in Hero's land measures the κατατείνουσαι are the two sides standing on the base (ch. 55 names
  the left and right κατατείνουσα, 365 and 310 akainai, beside the base of 200), so in ch. 54 "the length of
  the κατατείνουσα" of the isosceles triangle is its equal side (R7), not the height.
-/

namespace OldestOpen.Listed.r3u51

open OldestOpen.Euclid EuclideanGeometry InnerProductGeometry Real MeasureTheory

namespace Hb

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The parabola with vertex `A`, unit axis direction `u` and parameter `p`. -/
def parab (A u : Pt) (p : ℝ) : Set Pt :=
  {P | ‖P - A‖ ^ 2 - (inner ℝ (P - A) u) ^ 2 = p * inner ℝ (P - A) u}

/-- The great circle of the sphere about `O` of radius `r` cut by the plane through `O` with normal `n`. -/
def greatCircle (O : E3) (r : ℝ) (n : E3) : Set E3 := {p | dist p O = r ∧ inner ℝ (p - O) n = 0}

/-- The point at distance `ℓ` from `X` on the ray towards `Y`. -/
noncomputable def layoff (X Y : Pt) (ℓ : ℝ) : Pt := X + (ℓ / dist X Y) • (Y - X)

section frame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma ip2 {e v : V} (h : inner ℝ e v = 0) (a b c d : ℝ) :
    inner ℝ (a • e + b • v) (c • e + d • v) = a * c * ‖e‖ ^ 2 + b * d * ‖v‖ ^ 2 := by
  have h' : inner ℝ v e = 0 := by rw [real_inner_comm]; exact h
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h, h']
  ring

lemma nsq2 {e v : V} (h : inner ℝ e v = 0) (a b : ℝ) :
    ‖a • e + b • v‖ ^ 2 = a ^ 2 * ‖e‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ip2 h]; ring

lemma nm2 {e v : V} (h : inner ℝ e v = 0) (a b : ℝ) :
    ‖a • e + b • v‖ = √(a ^ 2 * ‖e‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2) := by
  rw [← nsq2 h, Real.sqrt_sq (norm_nonneg _)]

lemma dist2 {e v : V} (h : inner ℝ e v = 0) {P Q : V} (a b : ℝ) (hPQ : P - Q = a • e + b • v) :
    dist P Q = √(a ^ 2 * ‖e‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2) := by
  rw [dist_eq_norm, hPQ, nm2 h]

lemma ang2 {e v : V} (h : inner ℝ e v = 0) (a b c d : ℝ) :
    InnerProductGeometry.angle (a • e + b • v) (c • e + d • v) =
      arccos ((a * c * ‖e‖ ^ 2 + b * d * ‖v‖ ^ 2) /
        (√(a ^ 2 * ‖e‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2) * √(c ^ 2 * ‖e‖ ^ 2 + d ^ 2 * ‖v‖ ^ 2))) := by
  rw [InnerProductGeometry.angle, ip2 h, nm2 h, nm2 h]

/-- A point strictly between `X` and `Z` gives `Z - Y` a positive multiple of `Y - X`. -/
lemma sbtw_ray {X Y Z : V} (h : Sbtw ℝ X Y Z) : ∃ s : ℝ, 0 < s ∧ Z - Y = s • (Y - X) := by
  obtain ⟨⟨μ, ⟨h0, h1⟩, hμ⟩, hYX, hYZ⟩ := h
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hμ
  have hμ0 : μ ≠ 0 := by
    rintro rfl; apply hYX; rw [← hμ]; simp
  have hμ1 : μ ≠ 1 := by
    rintro rfl; apply hYZ; rw [← hμ]; simp
  have hpos : 0 < μ := lt_of_le_of_ne h0 (Ne.symm hμ0)
  have hlt : μ < 1 := lt_of_le_of_ne h1 hμ1
  refine ⟨(1 - μ) / μ, div_pos (by linarith) hpos, ?_⟩
  rw [← hμ, show μ • (Z - X) + X - X = μ • (Z - X) by abel, smul_smul, div_mul_cancel₀ _ hμ0]
  module

/-- Points of a line through `D` in direction `n`: strict betweenness by the coefficients. -/
lemma sbtw_line (D n : V) (hn : n ≠ 0) {a s b : ℝ} (h1 : b < s) (h2 : s < a) :
    Sbtw ℝ (D + a • n) (D + s • n) (D + b • n) := by
  refine ⟨⟨(a - s) / (a - b), ⟨div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩, ?_, ?_⟩
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    have key : (a - s) / (a - b) * (b - a) + a = s := by
      field_simp [show a - b ≠ 0 by intro h; linarith]; ring
    calc ((a - s) / (a - b)) • (D + b • n - (D + a • n)) + (D + a • n)
        = D + ((a - s) / (a - b) * (b - a) + a) • n := by module
      _ = D + s • n := by rw [key]
  · intro h; have := smul_left_injective ℝ hn (add_left_cancel h); linarith
  · intro h; have := smul_left_injective ℝ hn (add_left_cancel h); linarith

/-- Side-side-side: three equal distances give equal angles. -/
lemma sss {A B C A' B' C' : V} (h1 : dist A B = dist A' B') (h2 : dist C B = dist C' B')
    (h3 : dist A C = dist A' C') (hAB : A ≠ B) (hCB : C ≠ B) : ∠ A B C = ∠ A' B' C' := by
  have l1 := EuclideanGeometry.law_cos A B C
  have l2 := EuclideanGeometry.law_cos A' B' C'
  rw [← h1, ← h2, ← h3] at l2
  have hp : 0 < dist A B * dist C B := mul_pos (dist_pos.2 hAB) (dist_pos.2 hCB)
  have hc : Real.cos (∠ A B C) = Real.cos (∠ A' B' C') := by
    have : 2 * dist A B * dist C B * (Real.cos (∠ A B C) - Real.cos (∠ A' B' C')) = 0 := by
      linear_combination l1 - l2
    have h2ne : 2 * dist A B * dist C B ≠ 0 := by
      rw [mul_assoc]; exact mul_ne_zero two_ne_zero hp.ne'
    have := (mul_eq_zero.1 this).resolve_left h2ne
    linarith
  exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ hc

/-- The reflection in a circular arc (c30, c31), in any real inner product space. -/
lemma arc_core (A G D B E Θ H : V) (hAD : A ≠ D) (hG : dist D G = dist D A)
    (hADG : inner ℝ (A - D) (G - D) = 0) (hB : dist D B = dist D A) (hE1 : Wbtw ℝ A E G)
    (hE2 : Wbtw ℝ D E B) (hperp : inner ℝ (B - D) (G - A) = 0) (hΘ : Θ = midpoint ℝ B D)
    (hH : dist D H = dist D A) (hHB : H ≠ B) (hside : 0 < inner ℝ (H - E) (B - E))
    (t : ℝ) (ht : 0 < t) :
    ∃ K, Sbtw ℝ E K Θ ∧ InnerProductGeometry.angle (H + t • (D - B) - H) (D - H) =
      InnerProductGeometry.angle (D - H) (K - H) := by
  obtain ⟨a, rfl⟩ : ∃ a, A = D + a := ⟨A - D, by abel⟩
  obtain ⟨g, rfl⟩ : ∃ g, G = D + g := ⟨G - D, by abel⟩
  obtain ⟨n, rfl⟩ : ∃ n, B = D + n := ⟨B - D, by abel⟩
  obtain ⟨h, rfl⟩ : ∃ h, H = D + h := ⟨H - D, by abel⟩
  have nrm : ∀ X : V, ‖X‖ = dist D (D + X) := fun X => by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  have hr : 0 < dist D (D + a) := dist_pos.2 hAD.symm
  have ha : ‖a‖ = dist D (D + a) := nrm a
  have hg : ‖g‖ = dist D (D + a) := by rw [nrm g, hG]
  have hn : ‖n‖ = dist D (D + a) := by rw [nrm n, hB]
  have hh : ‖h‖ = dist D (D + a) := by rw [nrm h, hH]
  generalize dist D (D + a) = r at hr ha hg hn hh
  simp only [add_sub_cancel_left, add_sub_add_left_eq_sub] at hADG hperp
  obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := hE2
  obtain ⟨μ, -, hμ⟩ := hE1
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left] at hl
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_add_left_eq_sub] at hμ
  subst hl
  have hv : l • n = a + μ • (g - a) := by
    rw [show l • n = (l • n + D) - D by abel, ← hμ]; abel
  have hga : inner ℝ g a = 0 := by rw [real_inner_comm]; exact hADG
  have i1 : inner ℝ (a + μ • (g - a)) (g - a) = 0 := by
    rw [← hv, real_inner_smul_left, hperp, mul_zero]
  have i2 : inner ℝ (a + μ • (g - a)) (g - a) = (2 * μ - 1) * r ^ 2 := by
    simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hADG, hga, ha, hg]
    ring
  have hμ2 : μ = 1 / 2 := by
    rw [i1] at i2
    have : (2 * μ - 1) * r ^ 2 = 0 := i2.symm
    have := (mul_eq_zero.1 this).resolve_right (by positivity)
    linarith
  subst hμ2
  have nE1 : ‖a + (1 / 2 : ℝ) • (g - a)‖ ^ 2 = r ^ 2 / 2 := by
    rw [show a + (1 / 2 : ℝ) • (g - a) = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • g by module, nsq2 hADG, ha, hg]
    ring
  have nE2 : ‖a + (1 / 2 : ℝ) • (g - a)‖ ^ 2 = l ^ 2 * r ^ 2 := by
    rw [← hv, norm_smul, mul_pow, hn, Real.norm_eq_abs, sq_abs]
  have hl2 : l ^ 2 = 1 / 2 := by
    have : (l ^ 2 - 1 / 2) * r ^ 2 = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right (by positivity)
    linarith
  have hk : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlk : l = √2 / 2 :=
    (pow_left_inj₀ hl0 (by positivity : (0 : ℝ) ≤ √2 / 2) two_ne_zero).1 (by rw [hl2, hk])
  set c₀ := inner ℝ h n with hc₀
  have hlt1 : l < 1 := by nlinarith
  have hc1 : l * r ^ 2 < c₀ := by
    rw [show D + h - (l • n + D) = h - l • n by abel, show D + n - (l • n + D) = (1 - l) • n by module]
      at hside
    simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn] at hside
    nlinarith
  have hc2 : c₀ < r ^ 2 := by
    have hne : h - n ≠ 0 := by
      intro e; apply hHB; rw [sub_eq_zero.1 e]
    have hpos : 0 < ‖h - n‖ ^ 2 := by positivity
    rw [norm_sub_sq_real, hh, hn] at hpos
    linarith
  have hc0 : 0 < c₀ := by nlinarith
  have hc0' : c₀ ≠ 0 := hc0.ne'
  have hc₀' : inner ℝ n h = c₀ := real_inner_comm _ _
  have hn0 : n ≠ 0 := by
    intro e; rw [e, norm_zero] at hn; linarith
  set s := r ^ 2 / (2 * c₀) with hs
  refine ⟨D + s • n, ?_, ?_⟩
  · have eE : l • n + D = D + (√2 / 2) • n := by rw [hlk]; abel
    have eΘ : Θ = D + (1 / 2 : ℝ) • n := by
      rw [hΘ, midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [eE, eΘ]
    apply sbtw_line D n hn0
    · rw [hs, lt_div_iff₀ (by positivity)]; linarith
    · rw [hs, div_lt_iff₀ (by positivity)]
      rw [hlk] at hc1
      have h2 : (0 : ℝ) < √2 := by positivity
      have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
  · have hsn : ‖s • n - h‖ = s * r := by
      have hs0 : 0 < s := by positivity
      have hsq : ‖s • n - h‖ ^ 2 = (s * r) ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, abs_of_pos hs0, hn, hh,
          hc₀']
        have : s * c₀ = r ^ 2 / 2 := by rw [hs]; field_simp <;> ring
        nlinarith
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    rw [show D + h + t • (D - (D + n)) - (D + h) = -(t • n) by module, show D - (D + h) = -h by abel,
      show D + s • n - (D + h) = s • n - h by abel]
    unfold InnerProductGeometry.angle
    congr 1
    simp only [inner_neg_neg, norm_neg, inner_neg_left, inner_neg_right, neg_neg, inner_sub_right,
      real_inner_smul_left,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, real_inner_self_eq_norm_sq, abs_of_pos ht, hn, hh,
      hsn, hc₀']
    try rw [← hc₀]
    rw [hs]
    field_simp
    ring

end frame

/-- Parabola points in the frame of the axis. -/
lemma parab_repr {A u : Pt} {p : ℝ} (hu : ‖u‖ = 1) {E : Pt} (hE : E ∈ parab A u p) :
    ∃ x : ℝ, ∃ w : Pt, E = A + x • u + w ∧ inner ℝ u w = 0 ∧ ‖w‖ ^ 2 = p * x := by
  refine ⟨inner ℝ (E - A) u, E - A - (inner ℝ (E - A) u) • u, by abel, ?_, ?_⟩
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, real_inner_comm]; ring
  · have hw : inner ℝ u (E - A - (inner ℝ (E - A) u) • u) = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, real_inner_comm]; ring
    have h1 := nsq2 hw (inner ℝ (E - A) u) 1
    rw [show inner ℝ (E - A) u • u + (1 : ℝ) • (E - A - inner ℝ (E - A) u • u) = E - A by module,
      hu] at h1
    have h2 := hE
    simp only [parab, Set.mem_ofPred_eq] at h2
    nlinarith

lemma mem_parab {A u w : Pt} {p : ℝ} (hu : ‖u‖ = 1) (hw : inner ℝ u w = 0) (a b : ℝ) :
    A + a • u + b • w ∈ parab A u p ↔ b ^ 2 * ‖w‖ ^ 2 = p * a := by
  have e : A + a • u + b • w - A = a • u + b • w := by abel
  have hi : inner ℝ (a • u + b • w) u = a := by
    have := ip2 hw a b 1 0
    simp only [one_smul, zero_smul, add_zero, hu] at this
    rw [this]; ring
  simp only [parab, Set.mem_ofPred_eq, e, nsq2 hw, hi, hu]
  constructor <;> intro h <;> linarith

/-- The tangent through a point `Δ` of the axis meets the axis at `-x` (Apollonius I.35). -/
lemma tangent_pt {A u w : Pt} {p x d : ℝ} (hu : ‖u‖ = 1) (hwu : inner ℝ u w = 0) (hw : ‖w‖ ^ 2 = p * x)
    (hp : 0 < p) (hx : 0 < x)
    (htan : ∀ P ∈ line[ℝ, A + d • u, A + x • u + w], P ∈ parab A u p → P = A + x • u + w) :
    d = -x := by
  have hmem : A + d • u + (-d / x) • (A + x • u + w - (A + d • u)) ∈
      line[ℝ, A + d • u, A + x • u + w] :=
    BookI.Prop43to46Aux.mem_line_iff.2 ⟨-d / x, rfl⟩
  have e1 : A + d • u + (-d / x) • (A + x • u + w - (A + d • u)) =
      A + (d + (-d / x) * (x - d)) • u + (-d / x) • w := by module
  have hpar : A + d • u + (-d / x) • (A + x • u + w - (A + d • u)) ∈ parab A u p := by
    have hx0 : x ≠ 0 := hx.ne'
    rw [e1, mem_parab hu hwu, hw]
    field_simp
    ring
  have heq := htan _ hmem hpar
  rw [e1] at heq
  have := congrArg (fun P => inner ℝ (P - A) w) heq
  try simp only at this
  rw [show A + (d + -d / x * (x - d)) • u + (-d / x) • w - A = (d + -d / x * (x - d)) • u + (-d / x) • w
      by abel, show A + x • u + w - A = x • u + w by abel] at this
  have i1 := ip2 hwu (d + -d / x * (x - d)) (-d / x) 0 1
  have i2 := ip2 hwu x 1 0 1
  simp only [zero_smul, one_smul, zero_add] at i1 i2
  rw [i1, i2] at this
  have hw0 : 0 < ‖w‖ ^ 2 := by rw [hw]; positivity
  have : -d / x = 1 := by
    have h3 : (-d / x - 1) * ‖w‖ ^ 2 = 0 := by linear_combination this
    have := (mul_eq_zero.1 h3).resolve_right hw0.ne'
    linarith
  have hx0 : x ≠ 0 := hx.ne'
  field_simp at this
  linarith

lemma parab_x_pos {A u w : Pt} {p x : ℝ} (hp : 0 < p) (hw : ‖w‖ ^ 2 = p * x)
    (hEA : A + x • u + w ≠ A) (hwu : inner ℝ u w = 0) (hu : ‖u‖ = 1) : 0 < x := by
  have hx0 : 0 ≤ x := by
    by_contra h; push_neg at h
    have : p * x < 0 := mul_neg_of_pos_of_neg hp h
    nlinarith [sq_nonneg ‖w‖]
  rcases hx0.lt_or_eq with h | h
  · exact h
  · exfalso; apply hEA
    subst h
    have : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
    rw [norm_eq_zero] at this
    rw [this]; simp

/-- Two vectors of space perpendicular to a given one and to each other. -/
lemma exists_perp2 (d : E3) :
    ∃ a b : E3, a ≠ 0 ∧ b ≠ 0 ∧ inner ℝ a d = 0 ∧ inner ℝ b d = 0 ∧ inner ℝ a b = 0 := by
  by_cases h : d 0 = 0 ∧ d 1 = 0
  · refine ⟨!₂[1, 0, 0], !₂[0, 1, 0], ?_, ?_, ?_, ?_, ?_⟩
    · intro h'; have := congrArg (fun x : E3 => x 0) h'; simp at this
    · intro h'; have := congrArg (fun x : E3 => x 1) h'; simp at this
    · simp [PiLp.inner_apply, Fin.sum_univ_three, h.1]
    · simp [PiLp.inner_apply, Fin.sum_univ_three, h.2]
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[d 1, -d 0, 0], !₂[d 0 * d 2, d 1 * d 2, -(d 0 ^ 2 + d 1 ^ 2)], ?_, ?_, ?_, ?_, ?_⟩
    · intro h'
      have e0 := congrArg (fun x : E3 => x 0) h'
      have e1 := congrArg (fun x : E3 => x 1) h'
      simp at e0 e1
      exact h ⟨e1, e0⟩
    · intro h'
      have e2 := congrArg (fun x : E3 => x 2) h'
      simp at e2
      apply h
      first
        | exact e2
        | (constructor <;> nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)])
    · simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring
    · simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring
    · simp [PiLp.inner_apply, Fin.sum_univ_three] <;> ring

end Hb

/-! ## *Fragmentum mathematicum Bobiense* -/

/-- **fragmentum-mathematicum-bobiense-f1** (Heiberg 1927, p. 87, 1-14; the beginning is lost). "(For since
the rectangle under ΓA, AH is equal to the square on EH, and ΓA is four times AB, therefore four times the
rectangle under BA, AH, that is four times the rectangle under BA, AΔ, is equal to the square on HE, that is
to four times the square on AZ; therefore also the rectangle under BA, AΔ is equal to the square on AZ;
(therefore the angle) at Z (is right). And ΔZ is equal to ZE; therefore also ΔB is equal to BE." -/
def c26 : Prop :=
  ∀ (A u : Pt) (p : ℝ), ‖u‖ = 1 → 0 < p → ∀ E ∈ Hb.parab A u p, E ≠ A →
    ∀ Δ : Pt, (∃ d : ℝ, Δ = A + d • u) → Δ ≠ E →
    (∀ P ∈ line[ℝ, Δ, E], P ∈ Hb.parab A u p → P = E) →
    ∀ Z : Pt, Z ∈ line[ℝ, Δ, E] → inner ℝ (Z - A) u = 0 →
    ∀ B H : Pt, B = A + (p / 4) • u → H = A + (inner ℝ (E - A) u) • u →
      p * dist A H = dist H E ^ 2 ∧ 4 * (dist B A * dist A H) = dist H E ^ 2 ∧
      dist A H = dist A Δ ∧ dist H E ^ 2 = 4 * dist A Z ^ 2 ∧ dist B A * dist A Δ = dist A Z ^ 2 ∧
      ∠ B Z Δ = π / 2 ∧ dist Δ Z = dist Z E ∧ dist Δ B = dist B E

theorem c26_true : c26 := by
  intro A u p hu hp E hE hEA Δ hΔ hΔE htan Z hZ hZu B H hB hH
  obtain ⟨x, w, rfl, hwu, hw⟩ := Hb.parab_repr hu hE
  obtain ⟨d, rfl⟩ := hΔ
  have hx := Hb.parab_x_pos hp hw hEA hwu hu
  have hd := Hb.tangent_pt hu hwu hw hp hx htan
  subst hd
  have hxH : inner ℝ (A + x • u + w - A) u = x := by
    rw [show A + x • u + w - A = x • u + w by abel, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, real_inner_comm, hwu]; ring
  rw [hxH] at hH
  subst hB hH
  obtain ⟨q, rfl⟩ := BookI.Prop43to46Aux.mem_line_iff.1 hZ
  have hq : q = 1 / 2 := by
    rw [show A + -x • u + q • (A + x • u + w - (A + -x • u)) - A = (-x + q * (2 * x)) • u + q • w
      by module] at hZu
    have := Hb.ip2 hwu (-x + q * (2 * x)) q 1 0
    simp only [one_smul, zero_smul, add_zero, hu] at this
    rw [this] at hZu
    have : x * (2 * q - 1) = 0 := by linear_combination hZu
    have := (mul_eq_zero.1 this).resolve_left hx.ne'
    linarith
  have hZ' : A + -x • u + q • (A + x • u + w - (A + -x • u)) = A + (1 / 2 : ℝ) • w := by
    rw [hq]; module
  rw [hZ']
  have hpx : 0 < p * x := mul_pos hp hx
  have D : ∀ (P Q : Pt) (a b : ℝ), P - Q = a • u + b • w → dist P Q = √(a ^ 2 + b ^ 2 * (p * x)) := by
    intro P Q a b h
    rw [Hb.dist2 hwu a b h, hu, hw, one_pow, mul_one]
  have dAH : dist A (A + x • u) = x := by
    rw [D A (A + x • u) (-x) 0 (by module), show (-x) ^ 2 + (0 : ℝ) ^ 2 * (p * x) = x ^ 2 by ring,
      Real.sqrt_sq hx.le]
  have dHE : dist (A + x • u) (A + x • u + w) ^ 2 = p * x := by
    rw [D (A + x • u) (A + x • u + w) 0 (-1) (by module), Real.sq_sqrt (by nlinarith)]; ring
  have dBA : dist (A + (p / 4) • u) A = p / 4 := by
    rw [D (A + (p / 4) • u) A (p / 4) 0 (by module),
      show (p / 4) ^ 2 + (0 : ℝ) ^ 2 * (p * x) = (p / 4) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have dAD : dist A (A + -x • u) = x := by
    rw [D A (A + -x • u) x 0 (by module), show x ^ 2 + (0 : ℝ) ^ 2 * (p * x) = x ^ 2 by ring,
      Real.sqrt_sq hx.le]
  have dAZ : dist A (A + (1 / 2 : ℝ) • w) ^ 2 = p * x / 4 := by
    rw [D A (A + (1 / 2 : ℝ) • w) 0 (-1 / 2) (by module), Real.sq_sqrt (by nlinarith)]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dAH, dHE]
  · rw [dBA, dAH, dHE]; ring
  · rw [dAH, dAD]
  · rw [dHE, dAZ]; ring
  · rw [dBA, dAD, dAZ]; ring
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      vsub_eq_sub, vsub_eq_sub,
      show A + (p / 4) • u - (A + (1 / 2 : ℝ) • w) = (p / 4) • u + (-1 / 2 : ℝ) • w by module,
      show A + -x • u - (A + (1 / 2 : ℝ) • w) = (-x) • u + (-1 / 2 : ℝ) • w by module, Hb.ip2 hwu, hu, hw]
    ring
  · rw [D (A + -x • u) (A + (1 / 2 : ℝ) • w) (-x) (-1 / 2) (by module),
      D (A + (1 / 2 : ℝ) • w) (A + x • u + w) (-x) (-1 / 2) (by module)]
  · rw [D (A + -x • u) (A + (p / 4) • u) (-x - p / 4) 0 (by module),
      D (A + (p / 4) • u) (A + x • u + w) (p / 4 - x) (-1) (by module)]
    congr 1; ring

/-- **fragmentum-mathematicum-bobiense-f2** (Heiberg 1927, pp. 87-88). "This being shown, let there be again a
section of a cone, a parabola, whose diameter is AB, and the line along which the ordinates are applied AΓ,
and let AB be a fourth of AΓ, and from any point on the section let EZ be drawn parallel to AB, and let EB be
joined. It is to be shown that ZE is reflected at equal angles at the section. For let the tangent ΔEH be
drawn. Then by what was shown before ΔB is equal to BE, so that the angles at the points Δ, E are also
equal ... therefore the remaining angles BEΔ, ΘEZ are equal. Likewise we shall show that all the lines drawn
parallel to AB will be reflected at equal angles to the point B." -/
def c27 : Prop :=
  ∀ (A u : Pt) (p : ℝ), ‖u‖ = 1 → 0 < p → ∀ E ∈ Hb.parab A u p, E ≠ A →
    ∀ Δ : Pt, (∃ d : ℝ, Δ = A + d • u) → Δ ≠ E →
    (∀ P ∈ line[ℝ, Δ, E], P ∈ Hb.parab A u p → P = E) →
    ∀ B Z Θ : Pt, B = A + (p / 4) • u → (∃ t : ℝ, 0 < t ∧ Z = E + t • u) → Sbtw ℝ Δ E Θ →
      ∠ B Δ E = ∠ B E Δ ∧ ∠ Z E Θ = ∠ B E Δ

theorem c27_true : c27 := by
  intro A u p hu hp E hE hEA Δ hΔ hΔE htan B Z Θ hB hZ hΘ
  obtain ⟨x, w, rfl, hwu, hw⟩ := Hb.parab_repr hu hE
  obtain ⟨d, rfl⟩ := hΔ
  have hx := Hb.parab_x_pos hp hw hEA hwu hu
  have hd := Hb.tangent_pt hu hwu hw hp hx htan
  subst hd hB
  obtain ⟨t, ht, rfl⟩ := hZ
  obtain ⟨s, hs, hΘs⟩ := Hb.sbtw_ray hΘ
  have eED : A + x • u + w - (A + -x • u) = (2 * x) • u + (1 : ℝ) • w := by module
  have hN : 0 < 4 * x ^ 2 + p * x := by nlinarith [mul_pos hp hx, sq_nonneg x]
  have key : ∀ a : ℝ, 0 < a → InnerProductGeometry.angle (a • u) ((2 * x) • u + (1 : ℝ) • w) =
      arccos (2 * x / √(4 * x ^ 2 + p * x)) := by
    intro a ha
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ha]
    have e : u = (1 : ℝ) • u + (0 : ℝ) • w := by simp
    calc InnerProductGeometry.angle u ((2 * x) • u + (1 : ℝ) • w)
        = InnerProductGeometry.angle ((1 : ℝ) • u + (0 : ℝ) • w) ((2 * x) • u + (1 : ℝ) • w) := by
          rw [← e]
      _ = arccos (2 * x / √(4 * x ^ 2 + p * x)) := by
          rw [Hb.ang2 hwu, hu, hw]
          congr 1
          rw [show (1 : ℝ) ^ 2 * 1 ^ 2 + 0 ^ 2 * (p * x) = 1 by ring, Real.sqrt_one,
            show (2 * x) ^ 2 * 1 ^ 2 + 1 ^ 2 * (p * x) = 4 * x ^ 2 + p * x by ring]
          ring
  have hBED : ∠ (A + (p / 4) • u) (A + x • u + w) (A + -x • u) =
      arccos (2 * x / √(4 * x ^ 2 + p * x)) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      show A + (p / 4) • u - (A + x • u + w) = (p / 4 - x) • u + (-1 : ℝ) • w by module,
      show A + -x • u - (A + x • u + w) = (-(2 * x)) • u + (-1 : ℝ) • w by module, Hb.ang2 hwu, hu, hw]
    congr 1
    rw [show (p / 4 - x) ^ 2 * 1 ^ 2 + (-1) ^ 2 * (p * x) = (p / 4 + x) ^ 2 by ring,
      Real.sqrt_sq (by linarith),
      show (-(2 * x)) ^ 2 * 1 ^ 2 + (-1) ^ 2 * (p * x) = 4 * x ^ 2 + p * x by ring]
    have : 0 < √(4 * x ^ 2 + p * x) := Real.sqrt_pos.2 hN
    have : 0 < p / 4 + x := by linarith
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [hBED, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, eED,
      show A + (p / 4) • u - (A + -x • u) = (p / 4 + x) • u by module, key (p / 4 + x) (by linarith)]
  · rw [hBED, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hΘs, eED,
      show A + x • u + w + t • u - (A + x • u + w) = t • u by abel,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hs, key t ht]

/-- **fragmentum-mathematicum-bobiense-f5** (Heiberg 1927, pp. 88-89). "Let there be set out an arc of a circle
ABΓ, in which let AΓ be the side of a square, and the centre of the circle Δ, and let ΔEB be drawn
perpendicular to AΓ, and let BΔ be bisected at Θ, and from any point let ZH be drawn parallel to BΔ. I say
that ZH will be reflected at equal angles between E and Θ." -/
def c30 : Prop :=
  ∀ A G D B E Θ H Z : Pt, A ≠ D → dist D G = dist D A → ∠ A D G = π / 2 → dist D B = dist D A →
    Wbtw ℝ A E G → Wbtw ℝ D E B → inner ℝ (B - D) (G - A) = 0 → Θ = midpoint ℝ B D →
    dist D H = dist D A → H ≠ B → 0 < inner ℝ (H - E) (B - E) →
    (∃ t : ℝ, 0 < t ∧ Z = H + t • (D - B)) →
    ∃ K : Pt, Sbtw ℝ E K Θ ∧ ∠ Z H D = ∠ D H K

theorem c30_true : c30 := by
  intro A G D B E Θ H Z hAD hG hADG hB hE1 hE2 hperp hΘ hH hHB hside hZ
  obtain ⟨t, ht, rfl⟩ := hZ
  have hADG' : inner ℝ (A - D) (G - D) = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hADG
  exact Hb.arc_core A G D B E Θ H hAD hG hADG' hB hE1 hE2 hperp hΘ hH hHB hside t ht

/-- **fragmentum-mathematicum-bobiense-f6** (Heiberg 1927, pp. 89-90). "Likewise also the other lines drawn
parallel to BΔ will be reflected at equal angles between E and Θ; and so the parallels to BΔ drawn over the
whole arc ABΓ will be reflected at equal angles between E and Θ. If then, BΔ remaining fixed, the segment ABΓ
be carried round and restored to the same place, there will be a spherical surface, at which the parallels to
BΔ broken at equal angles will make their meeting between E and Θ ..." Stated for the whole arc in the plane
and for the spherical surface in space. -/
def c31 : Prop :=
  c30 ∧
  ∀ A G D B E Θ H Z : Hb.E3, A ≠ D → dist D G = dist D A → ∠ A D G = π / 2 → dist D B = dist D A →
    Wbtw ℝ A E G → Wbtw ℝ D E B → inner ℝ (B - D) (G - A) = 0 → Θ = midpoint ℝ B D →
    dist D H = dist D A → H ≠ B → 0 < inner ℝ (H - E) (B - E) →
    (∃ t : ℝ, 0 < t ∧ Z = H + t • (D - B)) →
    ∃ K : Hb.E3, Sbtw ℝ E K Θ ∧ ∠ Z H D = ∠ D H K

theorem c31_true : c31 := by
  refine ⟨c30_true, ?_⟩
  intro A G D B E Θ H Z hAD hG hADG hB hE1 hE2 hperp hΘ hH hHB hside hZ
  obtain ⟨t, ht, rfl⟩ := hZ
  have hADG' : inner ℝ (A - D) (G - D) = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hADG
  exact Hb.arc_core A G D B E Θ H hAD hG hADG' hB hE1 hE2 hperp hΘ hH hHB hside t ht

/-! ## [Ps.-Aristotle], *Problemata* -/

/-- **ps-aristotle-problemata-mathematical-books-xv-5a** (XV.5, 911a). "If the angles are equal, the line
farther from the object seen must be greater than the nearer; for this we know." The lemma: equal angles
at `O` cut off `XY` and `YZ` on a line whose foot of the perpendicular from `O` is `F`. -/
private theorem c33_core :
  ∀ O F X Y Z : Pt, O ≠ F → inner ℝ (O - F) (Z - X) = 0 → Wbtw ℝ F X Y → Sbtw ℝ X Y Z →
    ∠ X O Y = ∠ Y O Z → dist X Y < dist Y Z := by
  intro O F X Y Z hOF hperp hW hS hang
  obtain ⟨μ, ⟨hμ0, hμ1⟩, hμ⟩ := hW
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hμ
  subst hμ
  obtain ⟨σ, hσ, hZ⟩ := Hb.sbtw_ray hS
  have hXY := hS.2.1
  set e := Y - F with he
  set v := O - F with hv
  have hμlt : μ < 1 := by
    rcases hμ1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hXY; subst h; rw [he]; simp
  have hYX : Y - (μ • e + F) = (1 - μ) • e := by rw [he]; module
  have hZe : Z - F = (1 + σ * (1 - μ)) • e := by
    rw [show Z - F = (Z - Y) + (Y - F) by abel, hZ, hYX, he]; module
  have he0 : e ≠ 0 := by
    intro h; apply hXY
    have h' : Y - F = 0 := by rw [← he]; exact h
    rw [h, smul_zero, zero_add]; exact sub_eq_zero.1 h'
  have hv0 : v ≠ 0 := by rw [hv]; exact sub_ne_zero.2 hOF
  have hve : inner ℝ e v = 0 := by
    have hZX : Z - (μ • e + F) = ((1 - μ) * (1 + σ)) • e := by
      rw [show Z - (μ • e + F) = (Z - Y) + (Y - (μ • e + F)) by abel, hZ, hYX]; module
    rw [hZX, real_inner_smul_right] at hperp
    have h1 : (1 - μ) * (1 + σ) ≠ 0 := by
      have : 0 < (1 - μ) * (1 + σ) := by nlinarith
      exact this.ne'
    have := (mul_eq_zero.1 hperp).resolve_left h1
    rw [real_inner_comm]; exact this
  set z := 1 + σ * (1 - μ) with hz
  have vX : μ • e + F - O = μ • e + (-1 : ℝ) • v := by rw [hv]; module
  have vY : Y - O = (1 : ℝ) • e + (-1 : ℝ) • v := by rw [hv, he]; module
  have vZ : Z - O = z • e + (-1 : ℝ) • v := by
    rw [show Z - O = (Z - F) - v by rw [hv]; abel, hZe]; module
  have dXY : dist (μ • e + F) Y = (1 - μ) * ‖e‖ := by
    rw [dist_comm, dist_eq_norm, hYX, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have dYZ : dist Y Z = σ * (1 - μ) * ‖e‖ := by
    rw [dist_comm, dist_eq_norm, hZ, hYX, smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hσ (by linarith))]
  rw [dXY, dYZ]
  have hen : 0 < ‖e‖ := norm_pos_iff.2 he0
  by_contra hcon
  push_neg at hcon
  have hσ1 : σ ≤ 1 := by
    by_contra h; push_neg at h
    have h0 : 0 < (1 - μ) * ‖e‖ := mul_pos (by linarith) hen
    nlinarith
  have cXY : Real.cos (∠ (μ • e + F) O Y) =
      (μ * ‖e‖ ^ 2 + ‖v‖ ^ 2) / (√(μ ^ 2 * ‖e‖ ^ 2 + ‖v‖ ^ 2) * √(‖e‖ ^ 2 + ‖v‖ ^ 2)) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, vX, vY, InnerProductGeometry.cos_angle,
      Hb.ip2 hve, Hb.nm2 hve, Hb.nm2 hve]
    ring_nf
  have cYZ : Real.cos (∠ Y O Z) =
      (z * ‖e‖ ^ 2 + ‖v‖ ^ 2) / (√(‖e‖ ^ 2 + ‖v‖ ^ 2) * √(z ^ 2 * ‖e‖ ^ 2 + ‖v‖ ^ 2)) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, vY, vZ, InnerProductGeometry.cos_angle,
      Hb.ip2 hve, Hb.nm2 hve, Hb.nm2 hve]
    ring_nf
  have hc := congrArg Real.cos hang
  rw [cXY, cYZ] at hc
  have hL : 0 < ‖e‖ ^ 2 := by positivity
  have hM : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv0; positivity
  have hz1 : 0 < z - 1 := by rw [hz]; nlinarith [mul_pos hσ (sub_pos.2 hμlt)]
  have hzm : z - 1 ≤ 1 - μ := by
    rw [hz]; nlinarith [mul_nonneg (sub_nonneg.2 hσ1) (sub_nonneg.2 hμlt.le)]
  clear_value z e v
  generalize ‖e‖ ^ 2 = L at hc hL
  generalize ‖v‖ ^ 2 = M at hc hM
  have p1 : 0 < μ ^ 2 * L + M := by have := mul_nonneg (sq_nonneg μ) hL.le; linarith
  have p2 : 0 < L + M := by linarith
  have p3 : 0 < z ^ 2 * L + M := by have := mul_nonneg (sq_nonneg z) hL.le; linarith
  have ha0 : 0 < √(μ ^ 2 * L + M) := Real.sqrt_pos.2 p1
  have hb0 : 0 < √(L + M) := Real.sqrt_pos.2 p2
  have hc0 : 0 < √(z ^ 2 * L + M) := Real.sqrt_pos.2 p3
  rw [div_eq_div_iff (mul_pos ha0 hb0).ne' (mul_pos hb0 hc0).ne'] at hc
  have heq : (μ * L + M) * √(z ^ 2 * L + M) = (z * L + M) * √(μ ^ 2 * L + M) := by
    have : ((μ * L + M) * √(z ^ 2 * L + M) - (z * L + M) * √(μ ^ 2 * L + M)) * √(L + M) = 0 := by
      linear_combination hc
    have := (mul_eq_zero.1 this).resolve_right hb0.ne'
    linarith
  have hsq : (μ * L + M) ^ 2 * (z ^ 2 * L + M) = (z * L + M) ^ 2 * (μ ^ 2 * L + M) := by
    have e2 := congrArg (· ^ 2) heq
    try simp only at e2
    rw [mul_pow, mul_pow, Real.sq_sqrt p3.le, Real.sq_sqrt p1.le] at e2
    exact e2
  have iden : (μ * L + M) ^ 2 * (z ^ 2 * L + M) - (z * L + M) ^ 2 * (μ ^ 2 * L + M) =
      -(L * M) * ((1 - μ) ^ 2 * (z ^ 2 * L + M) - (z - 1) ^ 2 * (μ ^ 2 * L + M)) := by ring
  have h1 : (z - 1) ^ 2 ≤ (1 - μ) ^ 2 := pow_le_pow_left₀ hz1.le hzm 2
  have h2 : 0 < (z - 1) ^ 2 * L * (z ^ 2 - μ ^ 2) := by
    have : 0 < z ^ 2 - μ ^ 2 := by
      rw [show z ^ 2 - μ ^ 2 = (z - μ) * (z + μ) by ring]
      exact mul_pos (by linarith) (by linarith)
    exact mul_pos (mul_pos (pow_pos hz1 2) hL) this
  have hbr : 0 < (1 - μ) ^ 2 * (z ^ 2 * L + M) - (z - 1) ^ 2 * (μ ^ 2 * L + M) := by
    rw [show (1 - μ) ^ 2 * (z ^ 2 * L + M) - (z - 1) ^ 2 * (μ ^ 2 * L + M) =
      ((1 - μ) ^ 2 - (z - 1) ^ 2) * (z ^ 2 * L + M) + (z - 1) ^ 2 * L * (z ^ 2 - μ ^ 2) by ring]
    have := mul_nonneg (sub_nonneg.2 h1) p3.le
    linarith
  have := mul_pos (mul_pos hL hM) hbr
  have e3 : -(L * M) * ((1 - μ) ^ 2 * (z ^ 2 * L + M) - (z - 1) ^ 2 * (μ ^ 2 * L + M)) = 0 := by
    rw [← iden, hsq, sub_self]
  linarith

/-- **ps-aristotle-problemata-mathematical-books-xv-5a** (XV.5, 911a). "... the angles are equal towards the
things seen, those from the rays under equal arcs ... Since AB is equal to BΓ, the angles under it at Δ will
also be equal; for they are at the centre. ... If the angles are equal, the line farther from the object
seen must be greater than the nearer." Stated: equal arcs `AB = BΓ` of a circle about `Δ` (here `D`) give
equal angles at `Δ`, and the rays produced through `Δ` cut a line (with `F` the foot of `Δ` on it) in
`P₁, P₂, P₃` going away from `F`, the farther segment being the greater. -/
def c33 : Prop :=
  ∀ (D A B C L₁ L₂ F P₁ P₂ P₃ : Pt) (r : ℝ), 0 < r → dist A D = r → dist B D = r → dist C D = r →
    dist A B = dist B C → L₁ ≠ L₂ → D ∉ line[ℝ, L₁, L₂] →
    F ∈ line[ℝ, L₁, L₂] → inner ℝ (D - F) (L₂ - L₁) = 0 →
    P₁ ∈ line[ℝ, L₁, L₂] → P₂ ∈ line[ℝ, L₁, L₂] → P₃ ∈ line[ℝ, L₁, L₂] →
    Sbtw ℝ A D P₁ → Sbtw ℝ B D P₂ → Sbtw ℝ C D P₃ → Wbtw ℝ F P₁ P₂ → Sbtw ℝ P₁ P₂ P₃ →
    ∠ A D B = ∠ B D C ∧ dist P₁ P₂ < dist P₂ P₃

theorem c33_true : c33 := by
  intro D A B C L₁ L₂ F P₁ P₂ P₃ r hr hA hB hC hAB _ hDl hF hFp _ _ _ hS1 hS2 hS3 hW hS
  have hAD : A ≠ D := by intro h; rw [h, dist_self] at hA; linarith
  have hBD : B ≠ D := by intro h; rw [h, dist_self] at hB; linarith
  have hang : ∠ A D B = ∠ B D C :=
    Hb.sss (by rw [hA, hB]) (by rw [hB, hC]) hAB hAD hBD
  have hDF : D ≠ F := by rintro rfl; exact hDl hF
  have hperp : inner ℝ (D - F) (P₃ - P₁) = 0 := by
    have hv := AffineSubspace.vsub_mem_direction ‹P₃ ∈ line[ℝ, L₁, L₂]› ‹P₁ ∈ line[ℝ, L₁, L₂]›
    rw [direction_affineSpan, mem_vectorSpan_pair_rev] at hv
    obtain ⟨c, hc⟩ := hv
    simp only [vsub_eq_sub] at hc
    rw [← hc, real_inner_smul_right, hFp, mul_zero]
  have hang2 : ∠ P₁ D P₂ = ∠ P₂ D P₃ := by
    rw [← angle_eq_angle_of_angle_eq_pi_of_angle_eq_pi hS1.angle₁₂₃_eq_pi hS2.angle₁₂₃_eq_pi,
      ← angle_eq_angle_of_angle_eq_pi_of_angle_eq_pi hS2.angle₁₂₃_eq_pi hS3.angle₁₂₃_eq_pi]
    exact hang
  exact ⟨hang, c33_core D F P₁ P₂ P₃ hDF hperp hW hS hang2⟩

/-- **ps-aristotle-problemata-mathematical-books-xv-7** (XV.7, 912a). "For infinitely many inclinations are
possible for it, since infinitely many greatest circles can be drawn through the same points." -/
def c35 : Prop :=
  ∀ (O : Hb.E3) (r : ℝ), 0 < r → ∀ P : Hb.E3, dist P O = r →
    {C : Set Hb.E3 | ∃ n : Hb.E3, n ≠ 0 ∧ C = Hb.greatCircle O r n ∧ P ∈ C ∧ (2 : ℝ) • O - P ∈ C}.Infinite

theorem c35_true : c35 := by
  intro O r hr P hP
  obtain ⟨a, b, ha, hb, had, hbd, hab⟩ := Hb.exists_perp2 (P - O)
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact hab
  have had' : inner ℝ (P - O) a = 0 := by rw [real_inner_comm]; exact had
  have hbd' : inner ℝ (P - O) b = 0 := by rw [real_inner_comm]; exact hbd
  have hA : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hB : 0 < ‖b‖ := norm_pos_iff.2 hb
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ => Hb.greatCircle O r (a + t • b)) ?_ ?_
  · intro t s hts
    simp only at hts
    set q := (t * ‖b‖ ^ 2) • a - ‖a‖ ^ 2 • b with hq
    have hqb : inner ℝ q b = -(‖a‖ ^ 2 * ‖b‖ ^ 2) := by
      simp only [hq, inner_sub_left, real_inner_smul_left, hab, real_inner_self_eq_norm_sq]; ring
    have hq0 : q ≠ 0 := by
      intro h; rw [h, inner_zero_left] at hqb
      have : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 := by positivity
      linarith
    have hqn : ∀ s : ℝ, inner ℝ q (a + s • b) = (t - s) * (‖a‖ ^ 2 * ‖b‖ ^ 2) := by
      intro s
      simp only [hq, inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hab, hba]
      ring
    have hqp : 0 < ‖q‖ := norm_pos_iff.2 hq0
    have hmem : O + (r / ‖q‖) • q ∈ Hb.greatCircle O r (a + t • b) := by
      simp only [Hb.greatCircle, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr hqp)]
        field_simp
      · rw [add_sub_cancel_left, real_inner_smul_left, hqn]; ring
    rw [hts] at hmem
    simp only [Hb.greatCircle, Set.mem_ofPred_eq] at hmem
    have h2 := hmem.2
    rw [add_sub_cancel_left, real_inner_smul_left, hqn] at h2
    have h3 : r / ‖q‖ ≠ 0 := (div_pos hr hqp).ne'
    have h4 : ‖a‖ ^ 2 * ‖b‖ ^ 2 ≠ 0 := by positivity
    have := (mul_eq_zero.1 h2).resolve_left h3
    have := (mul_eq_zero.1 this).resolve_right h4
    linarith
  · intro t
    have hn : a + t • b ≠ 0 := by
      intro h
      have := congrArg (fun x => inner ℝ x a) h
      simp only [inner_add_left, real_inner_smul_left, hba, inner_zero_left,
        real_inner_self_eq_norm_sq] at this
      have : 0 < ‖a‖ ^ 2 := by positivity
      linarith
    rw [Set.mem_ofPred_eq]
    refine ⟨a + t • b, hn, rfl, ?_, ?_⟩ <;> simp only [Hb.greatCircle, Set.mem_ofPred_eq]
    · refine ⟨hP, ?_⟩
      simp [inner_add_right, real_inner_smul_right, had', hbd']
    · rw [show (2 : ℝ) • O - P - O = -(P - O) by module]
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm, show (2 : ℝ) • O - P - O = -(P - O) by module, norm_neg, ← dist_eq_norm, hP]
      · simp only [inner_neg_left, inner_add_right, real_inner_smul_right, had', hbd', mul_zero,
          add_zero, neg_zero]

/-- **ps-aristotle-problemata-mathematical-books-xv-9** (XV.9, 912a). "Why does the sun make long shadows when
rising and setting, smaller as it rises, least at noon? Because at rising it will first make the shadow
parallel to the earth and unbounded ...; and always smaller because the straight line from the higher point
always falls inside. Gnomon AB ..." Stated (the geometry of the gnomon `AB` standing on the ground, the line
through `B` perpendicular to `AB`): a ray through `A` making a smaller angle with the gnomon (a higher sun)
meets the ground nearer `B` (a shorter shadow); a ray from `A` parallel to the ground never meets it. -/
def c36 : Prop :=
  ∀ A B : Pt, A ≠ B →
    (∀ E F : Pt, inner ℝ (E - B) (A - B) = 0 → inner ℝ (F - B) (A - B) = 0 → ∠ B A E < ∠ B A F →
      dist B E < dist B F) ∧
    (∀ v : Pt, v ≠ 0 → inner ℝ v (A - B) = 0 → ∀ t : ℝ, 0 < t → inner ℝ ((A + t • v) - B) (A - B) ≠ 0)

theorem c36_true : c36 := by
  intro A B hAB
  refine ⟨fun E F hE hF hlt => ?_, fun v _ hv t _ => ?_⟩
  · have rE : ∠ E B A = π / 2 := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 hE
    have rF : ∠ F B A = π / 2 := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 hF
    have cE := cos_angle_mul_dist_of_angle_eq_pi_div_two rE
    have cF := cos_angle_mul_dist_of_angle_eq_pi_div_two rF
    have pE := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two E B A).2 rE
    have pF := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two F B A).2 rF
    have hc : Real.cos (∠ B A F) < Real.cos (∠ B A E) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _) hlt
    have hAB' : 0 < dist A B := dist_pos.2 hAB
    have hEA := dist_nonneg (x := E) (y := A)
    have hFA := dist_nonneg (x := F) (y := A)
    have hcF : 0 < Real.cos (∠ B A F) := by
      by_contra h; push_neg at h; nlinarith [mul_nonneg hFA (neg_nonneg.2 h)]
    have hcE : 0 < Real.cos (∠ B A E) := by linarith
    have hFA' : 0 < dist F A := by
      by_contra h; push_neg at h
      have : dist F A = 0 := le_antisymm h hFA
      rw [this, mul_zero] at cF; linarith
    have hlt2 : dist E A < dist F A := by
      by_contra h; push_neg at h
      nlinarith [mul_le_mul_of_nonneg_left h hcE.le, mul_lt_mul_of_pos_right hc hFA']
    rw [dist_comm B E, dist_comm B F]
    have h1 := dist_nonneg (x := E) (y := B)
    have h2 := dist_nonneg (x := F) (y := B)
    by_contra h; push_neg at h
    nlinarith [mul_self_lt_mul_self hEA hlt2, mul_self_le_mul_self h2 h]
  · rw [show A + t • v - B = (A - B) + t • v by abel, inner_add_left, real_inner_smul_left,
      real_inner_comm, hv, mul_zero, add_zero, real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hAB))

/-- **ps-aristotle-problemata-mathematical-books-xvi-6** (XVI.6, 913b-914a). "Why is it that the section of
books, being plane and straight, if one cuts parallel to the base, becomes straight when unrolled, but if one
cuts it inclined, crooked? ... the line of the oblique section, unrolled, ... will not be in a plane, and so
not straight either." -/
def c39 : Prop :=
  ∀ R : ℝ, 0 < R → ∀ n₀ n₁ n₂ c : ℝ, n₂ ≠ 0 →
    ((n₀ = 0 ∧ n₁ = 0) → ∃ α β γ : ℝ, (α, β) ≠ (0, 0) ∧
      ∀ θ ∈ Set.Ico 0 (2 * π), α * (R * θ) + β * ((c - R * (n₀ * cos θ + n₁ * sin θ)) / n₂) = γ) ∧
    ((n₀, n₁) ≠ (0, 0) → ¬ ∃ α β γ : ℝ, (α, β) ≠ (0, 0) ∧
      ∀ θ ∈ Set.Ico 0 (2 * π), α * (R * θ) + β * ((c - R * (n₀ * cos θ + n₁ * sin θ)) / n₂) = γ)

theorem c39_true : c39 := by
  intro R hR n₀ n₁ n₂ c hn₂
  refine ⟨?_, ?_⟩
  · rintro ⟨h0, h1⟩
    refine ⟨0, 1, c / n₂, by simp, fun θ _ => ?_⟩
    simp [h0, h1]
  · rintro hn ⟨α, β, γ, hαβ, e⟩
    have hf : ∀ X : ℝ, β * (X / n₂) = (β / n₂) * X := fun X => by ring
    simp only [hf] at e
    have hpi := pi_pos
    have h0 := e 0 ⟨le_refl _, by positivity⟩
    have h1 := e (π / 2) ⟨by positivity, by linarith⟩
    have h2 := e π ⟨hpi.le, by linarith⟩
    have h3 := e (π / 2 + π) ⟨by positivity, by linarith⟩
    simp only [cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two, cos_pi, sin_pi, cos_add_pi,
      sin_add_pi] at h0 h1 h2 h3
    have k1 : β / n₂ * (R * n₁) = 0 := by linear_combination (h0 + h2 - 2 * h1) / 2
    have k2 : β / n₂ * (R * n₀) = 0 := by linear_combination -(h1 + h3 - 2 * h2) / 2
    have hb : β / n₂ = 0 := by
      by_contra hb
      apply hn
      have e1 := (mul_eq_zero.1 ((mul_eq_zero.1 k1).resolve_left hb)).resolve_left hR.ne'
      have e0 := (mul_eq_zero.1 ((mul_eq_zero.1 k2).resolve_left hb)).resolve_left hR.ne'
      rw [e0, e1]
    have hβ : β = 0 := by
      rcases div_eq_zero_iff.1 hb with h | h
      · exact h
      · exact absurd h hn₂
    rw [hb] at h0 h1
    have : α * (R * (π / 2)) = 0 := by linarith
    have hα : α = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exfalso; have : 0 < R * (π / 2) := by positivity
        linarith
    exact hαβ (by rw [hα, hβ])

/-- **ps-aristotle-problemata-mathematical-books-xix-25** (XIX.25, 919b). "Why is one called mese in the
scales, though of eight there is no middle? Or because the scales were anciently seven-stringed, and seven has
a middle." -/
def c42 : Prop :=
  (∃ k : ℕ, k < 7 ∧ k = 7 - 1 - k) ∧ ¬ ∃ k : ℕ, k < 8 ∧ k = 8 - 1 - k

theorem c42_true : c42 := by
  refine ⟨⟨3, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨k, hk, h⟩; omega

/-- **ps-aristotle-problemata-mathematical-books-xix-41a** (XIX.41, 921b). "Since the fifth is in the ratio
three to two and the fourth in four to three, when there are two successive numbers in the ratio three to
two, or in four to three, the extremes will have no ratio to one another; for they will be neither
superparticular nor multiple. But the octave, since it is in the double ratio, being taken twice the extremes
would be in the quadruple ratio to one another." -/
def c43 : Prop :=
  (∀ a b c : ℕ, 0 < a → ((2 * b = 3 * a ∧ 2 * c = 3 * b) ∨ (3 * b = 4 * a ∧ 3 * c = 4 * b)) →
    (¬ ∃ m : ℕ, 2 ≤ m ∧ c = m * a) ∧ ¬ ∃ n : ℕ, 1 ≤ n ∧ n * c = (n + 1) * a) ∧
  (∀ a b c : ℕ, 0 < a → b = 2 * a → c = 2 * b → c = 4 * a)

theorem c43_true : c43 := by
  refine ⟨?_, fun a b c _ h1 h2 => by omega⟩
  rintro a b c ha (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · have h : 4 * c = 9 * a := by omega
    refine ⟨?_, ?_⟩
    · rintro ⟨m, -, rfl⟩
      have h3 : (4 * m) * a = 9 * a := by rw [← h]; ring
      have := Nat.eq_of_mul_eq_mul_right ha h3; omega
    · rintro ⟨n, -, hn⟩
      have h3 : (9 * n) * a = (4 * n + 4) * a := by
        have e1 : n * (4 * c) = n * (9 * a) := by rw [h]
        have e2 : 4 * (n * c) = 4 * ((n + 1) * a) := by rw [hn]
        nlinarith
      have := Nat.eq_of_mul_eq_mul_right ha h3; omega
  · have h : 9 * c = 16 * a := by omega
    refine ⟨?_, ?_⟩
    · rintro ⟨m, -, rfl⟩
      have h3 : (9 * m) * a = 16 * a := by rw [← h]; ring
      have := Nat.eq_of_mul_eq_mul_right ha h3; omega
    · rintro ⟨n, -, hn⟩
      have h3 : (16 * n) * a = (9 * n + 9) * a := by
        have e1 : n * (9 * c) = n * (16 * a) := by rw [h]
        have e2 : 9 * (n * c) = 9 * ((n + 1) * a) := by rw [hn]
        nlinarith
      have := Nat.eq_of_mul_eq_mul_right ha h3; omega

/-- **ps-aristotle-problemata-mathematical-books-xix-44** (XIX.44). "Why is one of the eight called mese,
though of eight there is no middle? Or because the scales were anciently seven-stringed, and seven has a
middle?" -/
def c44 : Prop :=
  (∃ k : ℕ, k < 7 ∧ k = 7 - 1 - k) ∧ ¬ ∃ k : ℕ, k < 8 ∧ k = 8 - 1 - k

theorem c44_true : c44 := c42_true

/-! ## Hero, *De mensuris* -/

/-- **hero-de-mensuris-c36** (ch. 36, p. 192 Heiberg). "... since the surface of the sphere makes the area of
four circles." (the greatest circles of the sphere) -/
def c45 : Prop :=
  ∀ (O : Hb.E3) (r : ℝ), 0 < r → ∀ n : Hb.E3, n ≠ 0 →
    (Measure.hausdorffMeasure 2 (Metric.sphere O r)).toReal =
      4 * (Measure.hausdorffMeasure 2 (Metric.closedBall O r ∩ {x | inner ℝ (x - O) n = 0})).toReal

/-- **hero-de-mensuris-c37** (ch. 37, p. 192 Heiberg). "Another way of measuring. The diameter times the
perimeter; and it is the surface of the sphere." The surface is the true area, `π/4 · μH[2]` (Mathlib's
`μH[2]` carries no normalising constant), the perimeter the length `μH[1]` of a great circle. -/
def c46 : Prop :=
  ∀ (O : Hb.E3) (r : ℝ), 0 < r → ∀ n : Hb.E3, n ≠ 0 →
    π / 4 * (Measure.hausdorffMeasure 2 (Metric.sphere O r)).toReal =
      (2 * r) * (Measure.hausdorffMeasure 1 (Hb.greatCircle O r n)).toReal

private theorem c47_core :
  ∀ A B C D : Pt, A ≠ B → dist A D = dist A B → ∠ B A D = π / 2 → C = B + (D - A) →
    ∀ P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ : Pt,
      P₀ = Hb.layoff B A (dist A C / 2) → P₁ = Hb.layoff A B (dist A C / 2) →
      P₂ = Hb.layoff C B (dist A C / 2) → P₃ = Hb.layoff B C (dist A C / 2) →
      P₄ = Hb.layoff D C (dist A C / 2) → P₅ = Hb.layoff C D (dist A C / 2) →
      P₆ = Hb.layoff A D (dist A C / 2) → P₇ = Hb.layoff D A (dist A C / 2) →
      (dist P₀ P₁ = dist P₁ P₂ ∧ dist P₁ P₂ = dist P₂ P₃ ∧ dist P₂ P₃ = dist P₃ P₄ ∧
        dist P₃ P₄ = dist P₄ P₅ ∧ dist P₄ P₅ = dist P₅ P₆ ∧ dist P₅ P₆ = dist P₆ P₇ ∧
        dist P₆ P₇ = dist P₇ P₀) ∧
      (∠ P₇ P₀ P₁ = ∠ P₀ P₁ P₂ ∧ ∠ P₀ P₁ P₂ = ∠ P₁ P₂ P₃ ∧ ∠ P₁ P₂ P₃ = ∠ P₂ P₃ P₄ ∧
        ∠ P₂ P₃ P₄ = ∠ P₃ P₄ P₅ ∧ ∠ P₃ P₄ P₅ = ∠ P₄ P₅ P₆ ∧ ∠ P₄ P₅ P₆ = ∠ P₅ P₆ P₇ ∧
        ∠ P₅ P₆ P₇ = ∠ P₆ P₇ P₀) := by
  intro A B C D hAB hAD hBAD hC P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ h0 h1 h2 h3 h4 h5 h6 h7
  obtain ⟨u, rfl⟩ : ∃ u, B = A + u := ⟨B - A, by abel⟩
  obtain ⟨v, rfl⟩ : ∃ v, D = A + v := ⟨D - A, by abel⟩
  subst hC
  have huv : inner ℝ u v = 0 := by
    have := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hBAD
    simpa [vsub_eq_sub] using this
  set s := ‖u‖ with hs
  have hu0 : u ≠ 0 := by intro h; apply hAB; rw [h, add_zero]
  have hs0 : 0 < s := norm_pos_iff.2 hu0
  have hsne : s ≠ 0 := hs0.ne'
  have hv : ‖v‖ = s := by
    have := hAD
    rw [dist_eq_norm, dist_eq_norm, show A - (A + v) = -v by abel, show A - (A + u) = -u by abel,
      norm_neg, norm_neg] at this
    exact this
  have Dst : ∀ (P Q : Pt) (a b : ℝ), P - Q = a • u + b • v → dist P Q = √((a ^ 2 + b ^ 2) * s ^ 2) := by
    intro P Q a b h
    rw [Hb.dist2 huv a b h, ← hs, hv]; congr 1; ring
  have side : ∀ (P Q : Pt) (a b : ℝ), P - Q = a • u + b • v → a ^ 2 + b ^ 2 = 1 → dist P Q = s := by
    intro P Q a b h hab
    rw [Dst P Q a b h, hab, one_mul, Real.sqrt_sq hs0.le]
  set k := √2 / 2 with hk
  have hk2 : k ^ 2 = 1 / 2 := by rw [hk, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hAC : dist A (A + u + (A + v - A)) = √2 * s := by
    rw [Dst A (A + u + (A + v - A)) (-1) (-1) (by module),
      show ((-1 : ℝ) ^ 2 + (-1) ^ 2) * s ^ 2 = 2 * s ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hs0.le]
  have lay : ∀ (X Y : Pt) (a b : ℝ), X - Y = a • u + b • v → a ^ 2 + b ^ 2 = 1 →
      Hb.layoff X Y (dist A (A + u + (A + v - A)) / 2) = X + k • (Y - X) := by
    intro X Y a b h hab
    rw [Hb.layoff, side X Y a b h hab, hAC, hk]
    congr 2
    field_simp
  rw [lay (A + u) A 1 0 (by module) (by norm_num)] at h0
  rw [lay A (A + u) (-1) 0 (by module) (by norm_num)] at h1
  rw [lay (A + u + (A + v - A)) (A + u) 0 1 (by module) (by norm_num)] at h2
  rw [lay (A + u) (A + u + (A + v - A)) 0 (-1) (by module) (by norm_num)] at h3
  rw [lay (A + v) (A + u + (A + v - A)) (-1) 0 (by module) (by norm_num)] at h4
  rw [lay (A + u + (A + v - A)) (A + v) 1 0 (by module) (by norm_num)] at h5
  rw [lay A (A + v) 0 (-1) (by module) (by norm_num)] at h6
  rw [lay (A + v) A 0 1 (by module) (by norm_num)] at h7
  have S : ∀ (P Q : Pt) (a b : ℝ), P - Q = a • u + b • v → a ^ 2 + b ^ 2 = 3 - 4 * k →
      dist P Q = √((3 - 4 * k) * s ^ 2) := by
    intro P Q a b h hab; rw [Dst P Q a b h, hab]
  have T : ∀ (P Q : Pt) (a b : ℝ), P - Q = a • u + b • v → a ^ 2 + b ^ 2 = 2 - 2 * k →
      dist P Q = √((2 - 2 * k) * s ^ 2) := by
    intro P Q a b h hab; rw [Dst P Q a b h, hab]
  have hk34 : k < 3 / 4 := by nlinarith
  have s01 := S P₀ P₁ (1 - 2 * k) 0 (by rw [h0, h1]; module) (by linear_combination 4 * hk2)
  have s12 := S P₁ P₂ (k - 1) (k - 1) (by rw [h1, h2]; module) (by linear_combination 2 * hk2)
  have s23 := S P₂ P₃ 0 (1 - 2 * k) (by rw [h2, h3]; module) (by linear_combination 4 * hk2)
  have s34 := S P₃ P₄ (1 - k) (k - 1) (by rw [h3, h4]; module) (by linear_combination 2 * hk2)
  have s45 := S P₄ P₅ (2 * k - 1) 0 (by rw [h4, h5]; module) (by linear_combination 4 * hk2)
  have s56 := S P₅ P₆ (1 - k) (1 - k) (by rw [h5, h6]; module) (by linear_combination 2 * hk2)
  have s67 := S P₆ P₇ 0 (2 * k - 1) (by rw [h6, h7]; module) (by linear_combination 4 * hk2)
  have s70 := S P₇ P₀ (k - 1) (1 - k) (by rw [h7, h0]; module) (by linear_combination 2 * hk2)
  have t0 := T P₇ P₁ (-k) (1 - k) (by rw [h7, h1]; module) (by linear_combination 2 * hk2)
  have t1 := T P₀ P₂ (-k) (k - 1) (by rw [h0, h2]; module) (by linear_combination 2 * hk2)
  have t2 := T P₁ P₃ (k - 1) (-k) (by rw [h1, h3]; module) (by linear_combination 2 * hk2)
  have t3 := T P₂ P₄ (1 - k) (-k) (by rw [h2, h4]; module) (by linear_combination 2 * hk2)
  have t4 := T P₃ P₅ k (k - 1) (by rw [h3, h5]; module) (by linear_combination 2 * hk2)
  have t5 := T P₄ P₆ k (1 - k) (by rw [h4, h6]; module) (by linear_combination 2 * hk2)
  have t6 := T P₅ P₇ (1 - k) k (by rw [h5, h7]; module) (by linear_combination 2 * hk2)
  have t7 := T P₆ P₀ (k - 1) k (by rw [h6, h0]; module) (by linear_combination 2 * hk2)
  have hspos : 0 < √((3 - 4 * k) * s ^ 2) := Real.sqrt_pos.2 (mul_pos (by linarith) (by positivity))
  have ne : ∀ P Q : Pt, dist P Q = √((3 - 4 * k) * s ^ 2) → P ≠ Q := by
    intro P Q h e; rw [e, dist_self] at h; linarith
  refine ⟨⟨by rw [s01, s12], by rw [s12, s23], by rw [s23, s34], by rw [s34, s45], by rw [s45, s56],
    by rw [s56, s67], by rw [s67, s70]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Hb.sss (by rw [s70, s01]) (by rw [dist_comm P₁ P₀, dist_comm P₂ P₁, s01, s12])
      (by rw [t0, t1]) (ne _ _ s70) (ne _ _ s01).symm
  · exact Hb.sss (by rw [s01, s12]) (by rw [dist_comm P₂ P₁, dist_comm P₃ P₂, s12, s23])
      (by rw [t1, t2]) (ne _ _ s01) (ne _ _ s12).symm
  · exact Hb.sss (by rw [s12, s23]) (by rw [dist_comm P₃ P₂, dist_comm P₄ P₃, s23, s34])
      (by rw [t2, t3]) (ne _ _ s12) (ne _ _ s23).symm
  · exact Hb.sss (by rw [s23, s34]) (by rw [dist_comm P₄ P₃, dist_comm P₅ P₄, s34, s45])
      (by rw [t3, t4]) (ne _ _ s23) (ne _ _ s34).symm
  · exact Hb.sss (by rw [s34, s45]) (by rw [dist_comm P₅ P₄, dist_comm P₆ P₅, s45, s56])
      (by rw [t4, t5]) (ne _ _ s34) (ne _ _ s45).symm
  · exact Hb.sss (by rw [s45, s56]) (by rw [dist_comm P₆ P₅, dist_comm P₇ P₆, s56, s67])
      (by rw [t5, t6]) (ne _ _ s45) (ne _ _ s56).symm
  · exact Hb.sss (by rw [s56, s67]) (by rw [dist_comm P₇ P₆, dist_comm P₀ P₇, s67, s70])
      (by rw [t6, t7]) (ne _ _ s56) (ne _ _ s67).symm

/-- **hero-de-mensuris-c52** (ch. 52, p. 206 Heiberg). "Let it be required to draw an equilateral and
equiangular octagon. Make a square figure and look at its diagonal; and when you find the half of the
diagonal, take it from angle to angle, and you find how to set up the sides." Stated: the eight points are
constructible from the square and form an equilateral and equiangular octagon. -/
def c47 : Prop :=
  ∀ A B C D : Pt, A ≠ B → dist A D = dist A B → ∠ B A D = π / 2 → C = B + (D - A) →
    ∀ P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ : Pt,
      P₀ = Hb.layoff B A (dist A C / 2) → P₁ = Hb.layoff A B (dist A C / 2) →
      P₂ = Hb.layoff C B (dist A C / 2) → P₃ = Hb.layoff B C (dist A C / 2) →
      P₄ = Hb.layoff D C (dist A C / 2) → P₅ = Hb.layoff C D (dist A C / 2) →
      P₆ = Hb.layoff A D (dist A C / 2) → P₇ = Hb.layoff D A (dist A C / 2) →
      (∀ P ∈ ({P₀, P₁, P₂, P₃, P₄, P₅, P₆, P₇} : Set Pt), Constructible {A, B, C, D} P) ∧
      (dist P₀ P₁ = dist P₁ P₂ ∧ dist P₁ P₂ = dist P₂ P₃ ∧ dist P₂ P₃ = dist P₃ P₄ ∧
        dist P₃ P₄ = dist P₄ P₅ ∧ dist P₄ P₅ = dist P₅ P₆ ∧ dist P₅ P₆ = dist P₆ P₇ ∧
        dist P₆ P₇ = dist P₇ P₀) ∧
      (∠ P₇ P₀ P₁ = ∠ P₀ P₁ P₂ ∧ ∠ P₀ P₁ P₂ = ∠ P₁ P₂ P₃ ∧ ∠ P₁ P₂ P₃ = ∠ P₂ P₃ P₄ ∧
        ∠ P₂ P₃ P₄ = ∠ P₃ P₄ P₅ ∧ ∠ P₃ P₄ P₅ = ∠ P₄ P₅ P₆ ∧ ∠ P₄ P₅ P₆ = ∠ P₅ P₆ P₇ ∧
        ∠ P₅ P₆ P₇ = ∠ P₆ P₇ P₀)

/-- Laying off from a constructible corner `X` towards `Y` a length equal to `OX`, `O` constructible. -/
private lemma c47_lay {S : Set Pt} {X Y O : Pt} {ℓ : ℝ} (hX : Constructible S X) (hY : Constructible S Y)
    (hO : Constructible S O) (hXY : X ≠ Y) (hOX : dist O X = ℓ) (hℓ : 0 ≤ ℓ) :
    Constructible S (Hb.layoff X Y ℓ) := by
  refine Constructible.lineCircle hX hY hX hO hXY ?_ ?_
  · have := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) (ℓ / dist X Y) X Y
    convert this using 1
    rw [Hb.layoff, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  · rw [Hb.layoff, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hℓ dist_nonneg), ← dist_eq_norm, dist_comm Y X,
      div_mul_cancel₀ _ (dist_pos.2 hXY).ne', hOX]

theorem c47_true : c47 := by
  intro A B C D hAB hAD hBAD hC P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_, c47_core A B C D hAB hAD hBAD hC P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ h0 h1 h2 h3 h4 h5 h6 h7⟩
  obtain ⟨u, rfl⟩ : ∃ u, B = A + u := ⟨B - A, by abel⟩
  obtain ⟨v, rfl⟩ : ∃ v, D = A + v := ⟨D - A, by abel⟩
  subst hC
  have huv : inner ℝ u v = 0 := by
    have := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hBAD
    simpa [vsub_eq_sub] using this
  have hu0 : u ≠ 0 := by intro h; apply hAB; rw [h, add_zero]
  have hs0 : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hv : ‖v‖ = ‖u‖ := by
    have := hAD
    rw [dist_eq_norm, dist_eq_norm, show A - (A + v) = -v by abel, show A - (A + u) = -u by abel,
      norm_neg, norm_neg] at this
    exact this
  have NE : ∀ (X Y : Pt) (a b : ℝ), X - Y = a • u + b • v → a ^ 2 + b ^ 2 ≠ 0 → X ≠ Y := by
    intro X Y a b h hab e
    rw [e, sub_self] at h
    have := Hb.nsq2 huv a b
    rw [← h, norm_zero, hv] at this
    apply hab
    have h2 : (a ^ 2 + b ^ 2) * ‖u‖ ^ 2 = 0 := by linear_combination -this
    exact (mul_eq_zero.1 h2).resolve_right (pow_pos hs0 2).ne'
  set O : Pt := A + (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v with hO
  set C := A + u + (A + v - A) with hCdef
  have hℓ : 0 ≤ dist A C / 2 := by positivity
  have dO : ∀ (X : Pt) (a b : ℝ), O - X = a • u + b • v → a ^ 2 = 1 / 4 → b ^ 2 = 1 / 4 →
      dist O X = dist A C / 2 := by
    intro X a b h ha hb
    rw [Hb.dist2 huv a b h, Hb.dist2 huv (-1) (-1) (by rw [hCdef]; module), ha, hb, hv]
    rw [show 1 / 4 * ‖u‖ ^ 2 + 1 / 4 * ‖u‖ ^ 2 =
        (√((-1) ^ 2 * ‖u‖ ^ 2 + (-1) ^ 2 * ‖u‖ ^ 2) / 2) ^ 2 by
          rw [div_pow, Real.sq_sqrt (by positivity)]; ring,
      Real.sqrt_sq (by positivity)]
  have cA : Constructible {A, A + u, C, A + v} A := .base (by simp)
  have cB : Constructible {A, A + u, C, A + v} (A + u) := .base (by simp)
  have cC : Constructible {A, A + u, C, A + v} C := .base (by simp)
  have cD : Constructible {A, A + u, C, A + v} (A + v) := .base (by simp)
  have nAB : A ≠ A + u := NE _ _ (-1) 0 (by module) (by norm_num)
  have nAD : A ≠ A + v := NE _ _ 0 (-1) (by module) (by norm_num)
  have nAC : A ≠ C := NE _ _ (-1) (-1) (by rw [hCdef]; module) (by norm_num)
  have nBD : A + u ≠ A + v := NE _ _ 1 (-1) (by module) (by norm_num)
  have nBC : A + u ≠ C := NE _ _ 0 (-1) (by rw [hCdef]; module) (by norm_num)
  have nDC : A + v ≠ C := NE _ _ (-1) 0 (by rw [hCdef]; module) (by norm_num)
  have cO : Constructible {A, A + u, C, A + v} O := by
    refine Constructible.lineLine cA cC cB cD nAC nBD ?_ ?_ ?_
    · intro hl
      have hBm : A + u ∈ line[ℝ, A, C] := hl ▸ left_mem_affineSpan_pair ℝ (A + u) (A + v)
      have hvm := AffineSubspace.vsub_mem_direction hBm (left_mem_affineSpan_pair ℝ A C)
      rw [direction_affineSpan, mem_vectorSpan_pair_rev] at hvm
      obtain ⟨c, hc⟩ := hvm
      simp only [vsub_eq_sub] at hc
      rw [hCdef] at hc
      have e : (c - 1) • u + c • v = 0 := by
        calc (c - 1) • u + c • v = c • (A + u + (A + v - A) - A) - (A + u - A) := by module
        _ = 0 := by rw [hc, sub_self]
      exact NE (A + u) (A + u) (c - 1) c (by rw [sub_self, e])
        (by intro h; nlinarith [sq_nonneg (2 * c - 1)]) rfl
    · have := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) (1 / 2 : ℝ) A C
      convert this using 1
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hO, hCdef]; module
    · have := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) (1 / 2 : ℝ) (A + u) (A + v)
      convert this using 1
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hO]; module
  have oA := dO A (1 / 2) (1 / 2) (by rw [hO]; module) (by norm_num) (by norm_num)
  have oB := dO (A + u) (-1 / 2) (1 / 2) (by rw [hO]; module) (by norm_num) (by norm_num)
  have oC := dO C (-1 / 2) (-1 / 2) (by rw [hO, hCdef]; module) (by norm_num) (by norm_num)
  have oD := dO (A + v) (1 / 2) (-1 / 2) (by rw [hO]; module) (by norm_num) (by norm_num)
  intro P hP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h0]; exact c47_lay cB cA cO nAB.symm oB hℓ
  · rw [h1]; exact c47_lay cA cB cO nAB oA hℓ
  · rw [h2]; exact c47_lay cC cB cO nBC.symm oC hℓ
  · rw [h3]; exact c47_lay cB cC cO nBC oB hℓ
  · rw [h4]; exact c47_lay cD cC cO nDC oD hℓ
  · rw [h5]; exact c47_lay cC cD cO nDC.symm oC hℓ
  · rw [h6]; exact c47_lay cA cD cO nAD oA hℓ
  · rw [h7]; exact c47_lay cD cA cO nAD.symm oD hℓ

/-- **hero-de-mensuris-c53** (ch. 53, p. 206 Heiberg). "Let there be an equilateral and equiangular octagon
having the side 24. These by themselves; these times 29; divide these by 6; so much is the area. And the
perimeter: three times the diameter of the circle; and the fourteenth; and you find the side exactly."
The area rule only (the perimeter rule is corrupt). -/
def c48 : Prop :=
  ∀ P : Fin 8 → Pt, Function.Injective P →
    (∀ i, dist (P i) (P (i + 1)) = 24) →
    (∀ i j, ∠ (P (i - 1)) (P i) (P (i + 1)) = ∠ (P (j - 1)) (P j) (P (j + 1))) →
    (∀ i j, j ≠ i → j ≠ i + 1 → (line[ℝ, P i, P (i + 1)]).SSameSide (P j) (P (i + 2))) →
    area (convexHull ℝ (Set.range P)) = 24 ^ 2 * 29 / 6

/-- **hero-de-mensuris-c54** (ch. 54, p. 206 Heiberg). "Let there be an isosceles triangular field. Let us
measure thus: half the base times the length of the side (κατατείνουσα), and you will find the truth." -/
def c49 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist A C →
    area (convexHull ℝ {A, B, C}) = dist B C / 2 * dist A B

theorem c49_false : ¬ c49 := by
  intro h
  have key := h !₂[0, 4] !₂[-3, 0] !₂[3, 0]
  have hdet : BookI.Prop43to46Aux.det2 (!₂[-3, 0] - !₂[0, 4]) (!₂[3, 0] - !₂[0, 4]) = 24 := by
    simp [BookI.Prop43to46Aux.det2] <;> norm_num
  have hind : AffineIndependent ℝ ![(!₂[0, 4] : Pt), !₂[-3, 0], !₂[3, 0]] :=
    BookI.Prop43to46Aux.affInd_iff.2 (by rw [hdet]; norm_num)
  have d : ∀ (P Q : Pt) (m : ℝ), 0 ≤ m → dist P Q ^ 2 = m ^ 2 → dist P Q = m := fun P Q m hm h =>
    (pow_left_inj₀ dist_nonneg hm two_ne_zero).1 h
  have dAB : dist (!₂[0, 4] : Pt) !₂[-3, 0] = 5 :=
    d _ _ 5 (by norm_num) (by rw [BookI.Prop43to46Aux.dist_sq2]; norm_num)
  have dAC : dist (!₂[0, 4] : Pt) !₂[3, 0] = 5 :=
    d _ _ 5 (by norm_num) (by rw [BookI.Prop43to46Aux.dist_sq2]; norm_num)
  have dBC : dist (!₂[-3, 0] : Pt) !₂[3, 0] = 6 :=
    d _ _ 6 (by norm_num) (by rw [BookI.Prop43to46Aux.dist_sq2]; norm_num)
  have := key hind (by rw [dAB, dAC])
  rw [BookI.Prop43to46Aux.area_tri hind, hdet, dBC, dAB] at this
  norm_num at this

/-- **hero-de-mensuris-c55** (ch. 55, pp. 206-208 Heiberg). "Let us measure a scalene triangular field thus:
the left side (κατατείνουσα) having 365 akainai, the right side 310 akainai, the base 200 akainai: add the two
sides, and the half of them times the half of the base; and you will find the truth." -/
def c50 : Prop :=
  ∀ A B C : Pt, dist A B = 365 → dist A C = 310 → dist B C = 200 →
    area (convexHull ℝ {A, B, C}) = (365 + 310) / 2 * (200 / 2)

theorem c50_false : ¬ c50 := by
  intro h
  have hrad : (0 : ℝ) < 133225 - (77125 / 400) ^ 2 := by norm_num
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = √(133225 - (77125 / 400) ^ 2) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact Real.sqrt_pos.2 hrad
  have hy2 : y ^ 2 = 133225 - (77125 / 400) ^ 2 := by rw [hy]; exact Real.sq_sqrt hrad.le
  have d : ∀ (P Q : Pt) (m : ℝ), 0 ≤ m → dist P Q ^ 2 = m ^ 2 → dist P Q = m := fun P Q m hm h =>
    (pow_left_inj₀ dist_nonneg hm two_ne_zero).1 h
  have dAB : dist (!₂[77125 / 400, y] : Pt) !₂[0, 0] = 365 :=
    d _ _ 365 (by norm_num) (by rw [BookI.Prop43to46Aux.dist_sq2]; simp; linarith)
  have dAC : dist (!₂[77125 / 400, y] : Pt) !₂[200, 0] = 310 :=
    d _ _ 310 (by norm_num) (by rw [BookI.Prop43to46Aux.dist_sq2]; simp; linarith)
  have dBC : dist (!₂[0, 0] : Pt) !₂[200, 0] = 200 :=
    d _ _ 200 (by norm_num) (by rw [BookI.Prop43to46Aux.dist_sq2]; norm_num)
  have hdet : BookI.Prop43to46Aux.det2 (!₂[0, 0] - !₂[77125 / 400, y]) (!₂[200, 0] - !₂[77125 / 400, y]) =
      200 * y := by
    simp [BookI.Prop43to46Aux.det2] <;> ring
  have hind : AffineIndependent ℝ ![(!₂[77125 / 400, y] : Pt), !₂[0, 0], !₂[200, 0]] :=
    BookI.Prop43to46Aux.affInd_iff.2 (by rw [hdet]; exact (mul_pos (by norm_num) hy0).ne')
  have := h _ _ _ dAB dAC dBC
  rw [BookI.Prop43to46Aux.area_tri hind, hdet, abs_of_pos (mul_pos (by norm_num) hy0)] at this
  have hy' : y = 675 / 2 := by linarith
  rw [hy'] at hy2
  norm_num at hy2

end OldestOpen.Listed.r3u51
