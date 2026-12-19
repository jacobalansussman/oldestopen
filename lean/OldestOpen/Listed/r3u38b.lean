import Mathlib
import OldestOpen.Euclid.BookI

/-!
# r3u38, half b

Conventions not fixed by the rules:
* Plane figures live in `OldestOpen.Euclid.Pt`.
* The sphere (Pappus, *Collection* VI 1-2, after Menelaus) is the unit sphere of `ℝ³` with centre `0`.
  A great-circle arc less than a semicircle between points `x`, `y` of the sphere has length
  `InnerProductGeometry.angle x y` (the angle at the centre on which it stands, as in Pappus's proof).
  A trilateral (Menelaus's τρίπλευρον) is three points of the sphere joined by such arcs and not lying on one
  great circle, i.e. linearly independent. A point "within" the trilateral `ABC` is a point of the sphere
  `αA + βB + γC` with `α, β, γ > 0`.
* Plutarch's "plane numbers" are products `a * b` of positive whole numbers, with perimeter `2(a + b)`.
-/

namespace OldestOpen.Listed.r3u38

open scoped EuclideanGeometry
open InnerProductGeometry OldestOpen.Euclid

namespace Hb

/-- Three-dimensional space, for the sphere. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma not_mem_span_of_li {A B C : E3} (h : LinearIndependent ℝ ![A, B, C]) :
    B ∉ Submodule.span NNReal {A, C} := by
  intro hm
  rw [Submodule.mem_span_pair] at hm
  obtain ⟨a, c, hac⟩ := hm
  rw [Fintype.linearIndependent_iff] at h
  have := h ![(a : ℝ), -1, (c : ℝ)] (by
    simp [Fin.sum_univ_three, ← hac, NNReal.smul_def]; try abel)
  simpa using this 1

lemma angle_ne_pi_of_li {A B C : E3} (h : LinearIndependent ℝ ![A, B, C]) : angle A C ≠ Real.pi := by
  intro hp
  rw [angle_eq_pi_iff] at hp
  obtain ⟨_, r, _, hr⟩ := hp
  rw [Fintype.linearIndependent_iff] at h
  have := h ![r, 0, -1] (by simp [Fin.sum_univ_three, hr])
  simpa using this 2

lemma strict_tri {A B C : E3} (h : LinearIndependent ℝ ![A, B, C]) :
    angle A C < angle A B + angle B C := by
  have hB : B ≠ 0 := h.ne_zero 1
  refine lt_of_le_of_ne (angle_le_angle_add_angle A B C) ?_
  intro he
  rcases (angle_eq_angle_add_angle_iff hB).1 he with h1 | h1
  · exact angle_ne_pi_of_li h h1
  · exact not_mem_span_of_li h h1

end Hb

/-- `plutarch-de-iside-mathematical-passages-c42-16-18` (*De Iside* 42, 367F). "Of sixteen, a square, and
eighteen, an oblong, which alone of plane numbers have their perimeters equal to the areas contained by them, ..."
Read: 16 = 4·4 is a square, 18 = 3·6 an oblong (unequal sides), each has perimeter equal to area, and these are the
only plane numbers with that property. -/
def c28 : Prop :=
  (2 * (4 + 4) = 4 * 4 ∧ 4 * 4 = 16) ∧ (2 * (3 + 6) = 3 * 6 ∧ 3 * 6 = 18 ∧ 3 ≠ 6) ∧
    ∀ a b : ℕ, 0 < a → 0 < b → 2 * (a + b) = a * b →
      (a * b = 16 ∧ a = b) ∨ (a * b = 18 ∧ a ≠ b)

theorem c28_true : c28 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a b ha hb h
  have key : ∀ x y : ℕ, 0 < y → x ≤ 6 → 2 * (x + y) = x * y →
      (x * y = 16 ∧ x = y) ∨ (x * y = 18 ∧ x ≠ y) := by
    intro x y hy hx hxy
    interval_cases x <;> omega
  by_cases ha6 : a ≤ 6
  · exact key a b hb ha6 h
  · by_cases hb6 : b ≤ 6
    · rcases key b a ha hb6 (by linarith [h]) with h1 | h1
      · left; exact ⟨by linarith [h1.1, mul_comm a b], h1.2.symm⟩
      · right; exact ⟨by linarith [h1.1, mul_comm a b], fun e => h1.2 e.symm⟩
    · exfalso; push Not at ha6 hb6; nlinarith

/-- `plutarch-de-iside-mathematical-passages-c42-17` (*De Iside* 42, 367F). "... seventeen, falling in between,
obstructs and disjoins them from one another, and divides the sesquioctave ratio, being cut into unequal
intervals." -/
def c29 : Prop :=
  (18 : ℚ) / 16 = 9 / 8 ∧ (16 : ℚ) < 17 ∧ (17 : ℚ) < 18 ∧ (17 : ℚ) / 16 ≠ 18 / 17

theorem c29_true : c29 := by unfold c29; norm_num

/-- `plutarch-de-iside-mathematical-passages-c56-345` (*De Iside* 56, 373F-374A). "That triangle has the upright
of three, the base of four, and the hypotenuse of five, equal in square to the sides containing [the right
angle]." Read: in a triangle right-angled at `B` with upright `AB = 3` and base `BC = 4`, the hypotenuse `AC` is 5
and its square equals the squares of `AB` and `BC`. -/
def c30 : Prop :=
  ∀ A B C : Pt, ∠ A B C = Real.pi / 2 → dist A B = 3 → dist B C = 4 →
    dist A C = 5 ∧ dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2

theorem c30_true : c30 := by
  intro A B C hang h1 h2
  have hp := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 hang
  rw [dist_comm C B] at hp
  have h25 : dist A C ^ 2 = 25 := by nlinarith
  have h0 : 0 ≤ dist A C := dist_nonneg
  refine ⟨by nlinarith, by nlinarith⟩

/-- `plutarch-de-iside-mathematical-passages-c75-triangle` (*De Iside* 75, 381F). "They called the equilateral
triangle Athena ... Tritogeneia, because it is divided by three perpendiculars drawn from its three angles."
Read: in an equilateral triangle the perpendicular drawn from an angle to the opposite side falls within that side,
so it divides the triangle. -/
def c31 : Prop :=
  ∀ A B C H : Pt, B ≠ C → dist A B = dist B C → dist B C = dist C A →
    H ∈ line[ℝ, B, C] → inner ℝ (A -ᵥ H) (C -ᵥ B) = 0 → Sbtw ℝ B H C

theorem c31_true : c31 := by
  intro A B C H hBC h1 h2 hH hperp
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, AffineMap.lineMap B C t = H := by
    exact (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hH
  have hd : (C -ᵥ B) ≠ 0 := vsub_ne_zero.2 hBC.symm
  have hn : 0 < ‖C -ᵥ B‖ ^ 2 := by positivity
  -- |AC|² = |AB|² + |BC|² - 2⟪A-B, C-B⟫ and |AC| = |AB|
  have hAC : ‖A -ᵥ C‖ = ‖A -ᵥ B‖ := by
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm A C]; linarith
  have hsplit : A -ᵥ C = (A -ᵥ B) - (C -ᵥ B) := by simp
  have key : inner ℝ (A -ᵥ B) (C -ᵥ B) = ‖C -ᵥ B‖ ^ 2 / 2 := by
    have := congrArg (fun v => ‖v‖ ^ 2) hsplit
    rw [hAC, norm_sub_sq_real] at this
    linarith
  have hlm : A -ᵥ AffineMap.lineMap B C t = (A -ᵥ B) - t • (C -ᵥ B) := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; abel
  rw [hlm, inner_sub_left, inner_smul_left, key, real_inner_self_eq_norm_sq] at hperp
  simp only [RCLike.conj_to_real] at hperp
  have ht : t = 1 / 2 := by
    have : (1 / 2 - t) * ‖C -ᵥ B‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  subst ht
  exact sbtw_lineMap_iff.2 ⟨hBC, by norm_num, by norm_num⟩

/-- `plutarch-de-iside-mathematical-passages-c80-16` (*De Iside* 80, 383E-F). "The number [sixteen], even if it
seems to be a square from a square, and the only one of the numbers made of equals times equals to have its
perimeter equal to its area ..." -/
def c32 : Prop :=
  16 = 4 ^ 2 ∧ 4 = 2 ^ 2 ∧ 4 * 4 = 4 ^ 2 ∧ ∀ n : ℕ, 0 < n → 4 * n = n ^ 2 → n ^ 2 = 16

theorem c32_true : c32 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro n hn h
  have : n = 4 := by
    have h' : n * 4 = n * n := by nlinarith
    exact (Nat.eq_of_mul_eq_mul_left hn h').symm
  subst this; norm_num

/-- `menelaus-elements-of-geometry-i-25-direct` (Proclus, *in Eucl.* 345.14-346.11). Menelaus's direct proof of
*Elements* I.25: "If two triangles have two sides equal to two sides respectively, but have the base `BC` greater
than the base `EF`, they will also have the angle at `A` greater than the angle at `D`." -/
def c47 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    dist A B = dist D E → dist A C = dist D F → dist E F < dist B C → ∠ E D F < ∠ B A C

theorem c47_true : c47 := BookI.Prop25_true

/-- `menelaus-sphaerica-p1` (Pappus, *Collection* VI 1, Hultsch 474.15-476.17). "If on a spherical surface three
arcs of great circles cut one another, each of which is less than a semicircle, any two are greater than the
remaining one, taken in any way. ... Menelaus in the Sphaerica calls such a figure a trilateral." -/
def c48 : Prop :=
  ∀ A B C : Hb.E3, ‖A‖ = 1 → ‖B‖ = 1 → ‖C‖ = 1 → LinearIndependent ℝ ![A, B, C] →
    angle A B < Real.pi → angle B C < Real.pi → angle C A < Real.pi →
    angle A C < angle A B + angle B C ∧ angle A B < angle A C + angle C B ∧
      angle B C < angle B A + angle A C

theorem c48_true : c48 := by
  intro A B C _ _ _ h _ _ _
  refine ⟨Hb.strict_tri h, ?_, ?_⟩
  · have h' : LinearIndependent ℝ ![A, C, B] := by
      have := h.comp (Equiv.swap (1 : Fin 3) 2) (Equiv.injective _)
      convert this using 1
      ext i; fin_cases i <;> rfl
    exact Hb.strict_tri h'
  · have h' : LinearIndependent ℝ ![B, A, C] := by
      have := h.comp (Equiv.swap (0 : Fin 3) 1) (Equiv.injective _)
      convert this using 1
      ext i; fin_cases i <;> rfl
    exact Hb.strict_tri h'

/-- `menelaus-sphaerica-p2` (Pappus, *Collection* VI 2, Hultsch 476.18-20). "If on one side of a trilateral two
arcs of great circles are constructed within, the arcs constructed will be less than the remaining two sides of
the trilateral." Read: on the side `BC` of the trilateral `ABC`, arcs `BD`, `DC` meeting at a point `D` within it
satisfy `BD + DC < BA + AC`. -/
def c49 : Prop :=
  ∀ A B C D : Hb.E3, ‖A‖ = 1 → ‖B‖ = 1 → ‖C‖ = 1 → LinearIndependent ℝ ![A, B, C] →
    ‖D‖ = 1 → (∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ D = α • A + β • B + γ • C) →
    angle B D + angle D C < angle B A + angle A C

theorem c49_true : c49 := by
  intro A B C D _ _ _ h hD ⟨α, β, γ, hα, hβ, hγ, hDe⟩
  have hli := Fintype.linearIndependent_iff.1 h
  set E : Hb.E3 := α • A + γ • C with hE
  have hE0 : E ≠ 0 := by
    intro h0
    have := hli ![α, 0, γ] (by simpa [Fin.sum_univ_three, hE] using h0)
    have := this 0; simp at this; linarith
  have hD0 : D ≠ 0 := by intro h0; simp [h0] at hD
  -- D lies on the arc BE, E on the arc AC
  have h1 : angle B E = angle B D + angle D E := by
    refine angle_eq_angle_add_add_angle_add_of_mem_span hD0 ?_
    rw [Submodule.mem_span_pair]
    refine ⟨⟨β, hβ.le⟩, 1, ?_⟩
    show β • B + (1 : ℝ) • E = D
    rw [hDe, hE]; module
  have h2 : angle A C = angle A E + angle E C := by
    refine angle_eq_angle_add_add_angle_add_of_mem_span hE0 ?_
    rw [Submodule.mem_span_pair]
    exact ⟨⟨α, hα.le⟩, ⟨γ, hγ.le⟩, rfl⟩
  have h3 : angle B E ≤ angle B A + angle A E := angle_le_angle_add_angle B A E
  have h4 : angle D C < angle D E + angle E C := by
    refine lt_of_le_of_ne (angle_le_angle_add_angle D E C) ?_
    intro he
    rcases (angle_eq_angle_add_angle_iff hE0).1 he with hp | hm
    · rw [angle_eq_pi_iff] at hp
      obtain ⟨_, r, _, hr⟩ := hp
      have := hli ![r * α, r * β, r * γ - 1] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        linear_combination (norm := module) (-r) • hDe - hr) 1
      simp at this
      rcases this with h | h <;> linarith
    · rw [Submodule.mem_span_pair] at hm
      obtain ⟨p, q, hpq⟩ := hm
      have hpq' : (p : ℝ) • D + (q : ℝ) • C = α • A + γ • C := hpq
      have := hli ![(p : ℝ) * α - α, (p : ℝ) * β, (p : ℝ) * γ + q - γ] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        linear_combination (norm := module) hpq' - (p : ℝ) • hDe)
      have hb := this 1
      have ha := this 0
      simp at hb ha
      rcases hb with hb | hb
      · rw [hb] at ha; simp at ha; linarith
      · linarith
  linarith

end OldestOpen.Listed.r3u38
