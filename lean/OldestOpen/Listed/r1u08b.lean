import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
Unit r1u08, half b.

Conventions:
* Plane points are `OldestOpen.Euclid.Pt` (the Euclidean plane). "The area produced by a cord"
  is the square on it, i.e. the square of its length.
* Śulbasūtra constructions (1.4, 1.6) are stated as straightedge-and-compass constructions
  from the given pegs and cords; figures (2.3, 2.7, 2.8) are any square `IsSq` or oblong
  `IsRect`, with area the Lebesgue measure `area` of the convex hull. For areas of rectilinear figures in coordinates the shoelace formula
  `triArea`, `quadArea` is used.
* The quadratrix (Pappus IV 45-50): square of side `a`, centre of the arc at the origin, the
  base line along the x-axis. At parameter `t ∈ (0,1]` the rotating radius makes angle
  `t·π/2` with the base and the moving parallel is at height `a·t`; their intersection has
  x-coordinate `quadX a t = a t cos(tπ/2) / sin(tπ/2)`. The end point Θ on the base is the
  limit of the curve as `t → 0⁺` (the curve itself is not defined there).
* The area of a circle of radius `r` is `π r²`.
-/

namespace OldestOpen.Listed.r1u08

open Real Filter Topology EuclideanGeometry
open OldestOpen.Euclid

/-- x-coordinate of the quadratrix point at parameter `t` (square of side `a`). -/
noncomputable def quadX (a t : ℝ) : ℝ := a * t * Real.cos (t * π / 2) / Real.sin (t * π / 2)

/-- Area of the triangle with the given vertices (shoelace formula). -/
noncomputable def triArea (x1 y1 x2 y2 x3 y3 : ℝ) : ℝ :=
  |(x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1)| / 2

/-- Area of the quadrilateral with the given vertices in order (shoelace formula). -/
noncomputable def quadArea (x1 y1 x2 y2 x3 y3 x4 y4 : ℝ) : ℝ :=
  |x1 * y2 - x2 * y1 + (x2 * y3 - x3 * y2) + (x3 * y4 - x4 * y3) + (x4 * y1 - x1 * y4)| / 2

/-- dinostratus-quadrature-by-quadratrix-s45 (Pappus, Collection IV 45):
"Whatever line is drawn to the arc, as AZE, the whole arc will be to the arc EΔ as the line
BA to ZΘ; this is evident from the generation of the line."
Square of side `a`; Z is the curve's point at parameter `t`; the line AZE makes angle `φ`
with AΔ (so arc EΔ = `a φ`), and ZΘ is the height of Z. -/
def c27 : Prop :=
  ∀ a : ℝ, 0 < a → ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 → ∀ φ : ℝ, φ ∈ Set.Ioc (0 : ℝ) (π / 2) →
    (a * t) * Real.cos φ = quadX a t * Real.sin φ →
    (a * (π / 2)) / (a * φ) = a / (a * t)

private lemma quad_lim (a : ℝ) :
    Tendsto (fun t : ℝ => quadX a t) (𝓝[>] 0) (𝓝 (2 * a / π)) := by
  have hp := Real.pi_pos
  have hu : Tendsto (fun t : ℝ => t * π / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun t : ℝ => t * π / 2) (𝓝 0) (𝓝 (0 * π / 2)) :=
        (Continuous.tendsto (by fun_prop) 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      positivity
  have h1 := Real.tendsto_sin_div_nhdsNE_zero.comp hu
  have h2 : Tendsto (fun t : ℝ => Real.cos (t * π / 2)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun t : ℝ => Real.cos (t * π / 2)) (𝓝 0) (𝓝 (Real.cos (0 * π / 2))) :=
      (Continuous.tendsto (by fun_prop) 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  have h3 := (h2.const_mul (2 * a / π)).div h1 one_ne_zero
  simp only [mul_one, div_one] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  show 2 * a / π * Real.cos (t * π / 2) / (Real.sin (t * π / 2) / (t * π / 2)) = quadX a t
  unfold quadX
  rw [div_div_eq_mul_div]
  congr 1
  field_simp

theorem c27_true : c27 := by
  intro a ha t ht φ hφ hline
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨hφ0, hφ1⟩ := hφ
  have hp := Real.pi_pos
  have hu0 : 0 < t * π / 2 := by positivity
  have hu1 : t * π / 2 ≤ π / 2 := by nlinarith
  have hs : 0 < Real.sin (t * π / 2) := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  unfold quadX at hline
  have hc : Real.sin (t * π / 2) * (a * t * Real.cos (t * π / 2) / Real.sin (t * π / 2)
      * Real.sin φ) = a * t * Real.cos (t * π / 2) * Real.sin φ := by
    field_simp
  have hz : (a * t) * Real.sin (t * π / 2 - φ) = 0 := by
    rw [Real.sin_sub]
    have : (a * t) * (Real.sin (t * π / 2) * Real.cos φ - Real.cos (t * π / 2) * Real.sin φ)
        = Real.sin (t * π / 2) * ((a * t) * Real.cos φ)
          - a * t * Real.cos (t * π / 2) * Real.sin φ := by ring
    rw [this, hline, hc, sub_self]
  rcases mul_eq_zero.1 hz with h | h
  · exfalso; have : 0 < a * t := by positivity
    linarith
  · have heq : t * π / 2 - φ = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h
    have : φ = t * π / 2 := by linarith
    subst this
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring

/-- dinostratus-quadrature-by-quadratrix-s47 (Pappus, Collection IV 47-49):
"Square ΑΒΓΔ, arc ΒΕΔ about centre Γ, ΒΗΘ the quadratrix generated as said before; it is
shown that as the arc ΔΕΒ is to the line ΒΓ, so is ΒΓ to the line ΓΘ."
`a` = ΒΓ, `θ` = ΓΘ, the end of the curve on ΓΔ (limit of the curve). -/
def c28 : Prop :=
  ∀ a : ℝ, 0 < a → ∀ θ : ℝ, Tendsto (fun t : ℝ => quadX a t) (𝓝[>] 0) (𝓝 θ) →
    (a * π / 2) / a = a / θ

theorem c28_true : c28 := by
  intro a ha θ hθ
  have := tendsto_nhds_unique hθ (quad_lim a)
  subst this
  have hp := Real.pi_pos
  field_simp
  try ring

/-- dinostratus-quadrature-by-quadratrix-c50 (Pappus, Collection IV 50):
"It is also evident that the third proportional to the lines ΘΓ, ΓΒ will be equal to the arc
ΒΕΔ, and four times it to the circumference of the whole circle. A line equal to the
circumference being found, it is plain that a square equal to the circle itself is easily
constructed; for the rectangle under the perimeter of the circle and the radius is double
the circle, as Archimedes proved."
Stated numerically: the third proportional `a²/θ` equals the quarter arc, four times it the
circumference, circumference × radius = 2 × circle, and the square on the mean proportional
between the circumference and half the radius equals the circle. -/
def c29 : Prop :=
  ∀ a : ℝ, 0 < a → ∀ θ : ℝ, Tendsto (fun t : ℝ => quadX a t) (𝓝[>] 0) (𝓝 θ) →
    a ^ 2 / θ = a * π / 2 ∧ 4 * (a ^ 2 / θ) = 2 * π * a ∧
    (2 * π * a) * a = 2 * (π * a ^ 2) ∧
    (Real.sqrt ((4 * (a ^ 2 / θ)) * (a / 2))) ^ 2 = π * a ^ 2

theorem c29_true : c29 := by
  intro a ha θ hθ
  have := tendsto_nhds_unique hθ (quad_lim a)
  subst this
  have hp := Real.pi_pos
  have h1 : a ^ 2 / (2 * a / π) = a * π / 2 := by
    field_simp
    try ring
  refine ⟨h1, ?_, by ring, ?_⟩
  · rw [h1]; ring
  · rw [h1, Real.sq_sqrt (by positivity)]; ring

/-- Square with corners `a b c d` in order. -/
def IsSq (a b c d : Pt) : Prop :=
  a ≠ b ∧ inner ℝ (b - a) (d - a) = 0 ∧ ‖b - a‖ = ‖d - a‖ ∧ c = b + d - a

/-- Rectangle (oblong) with corners `a b c d` in order. -/
def IsRect (a b c d : Pt) : Prop :=
  a ≠ b ∧ a ≠ d ∧ inner ℝ (b - a) (d - a) = 0 ∧ c = b + d - a

/-- `baudhayana-sulbasutra-1-4`: For distinct points O (central peg) and E (eastern peg) there are points c1..c4, each straightedge-and-compass constructible from O and E, and v perpendicular to E-O with |v| = |E-O|, such that the ci are the corners O ± (E-O) ± v of the square about O. -/
def c31 : Prop :=
  ∀ O E : Pt, O ≠ E →
    ∃ c₁ c₂ c₃ c₄ v : Pt,
      Constructible {O, E} c₁ ∧ Constructible {O, E} c₂ ∧
      Constructible {O, E} c₃ ∧ Constructible {O, E} c₄ ∧
      inner ℝ v (E - O) = 0 ∧ ‖v‖ = ‖E - O‖ ∧
      c₁ = O + (E - O) + v ∧ c₂ = O + (E - O) - v ∧ c₃ = O - (E - O) - v ∧ c₄ = O - (E - O) + v

open OldestOpen.Euclid.BookI.Prop43to46Aux in
theorem c31_true : c31 := by
  intro O E hOE
  obtain ⟨D, F, hD, -, hOD, -, -, hang, -, -, -⟩ := OldestOpen.Euclid.BookI.Prop46_true O E hOE
  have hO : Constructible {O, E} O := .base (by simp)
  have hE : Constructible {O, E} E := .base (by simp)
  have hW := C_trans hE hO hO
  refine ⟨E + (D - O), E + (O - D), O + (O - E) + (O - D), O + (O - E) + (D - O), D - O,
    C_trans hO hD hE, C_trans hD hO hE, C_trans hD hO hW, C_trans hO hD hW, ?_, ?_,
    by abel, by abel, by abel, by abel⟩
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
      at hang
    rw [real_inner_comm]; exact hang
  · rw [← dist_eq_norm, ← dist_eq_norm, dist_comm D O, hOD, dist_comm]

/-- `baudhayana-sulbasutra-1-5`: For m > 0 and points A, B, P with AB = m, AP = m − m/4, BP = 2m − (m − m/4), the angle PAB is right. -/
def c32 : Prop :=
  ∀ m : ℝ, 0 < m → ∀ A B P : Pt, dist A B = m → dist A P = m - m / 4 →
    dist B P = 2 * m - (m - m / 4) → ∠ P A B = π / 2

theorem c32_true : c32 := by
  intro m hm A B P h1 h2 h3
  rw [← EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two,
    dist_comm P B, dist_comm P A, dist_comm B A, h1, h2, h3]
  ring

/-- `baudhayana-sulbasutra-1-6`: For distinct pegs W, E and a breadth cord PQ (P ≠ Q) there are points, each constructible from W, E, P, Q, and v perpendicular to E-W with |v| = PQ/2, such that the points are the oblong's corners E+v, E-v, W-v, W+v. -/
def c33 : Prop :=
  ∀ W E P Q : Pt, W ≠ E → P ≠ Q →
    ∃ c₁ c₂ c₃ c₄ v : Pt,
      Constructible {W, E, P, Q} c₁ ∧ Constructible {W, E, P, Q} c₂ ∧
      Constructible {W, E, P, Q} c₃ ∧ Constructible {W, E, P, Q} c₄ ∧
      inner ℝ v (E - W) = 0 ∧ ‖v‖ = dist P Q / 2 ∧
      c₁ = E + v ∧ c₂ = E - v ∧ c₃ = W - v ∧ c₄ = W + v

open OldestOpen.Euclid.BookI.Prop43to46Aux in
theorem c33_true : c33 := by
  intro W E P Q hWE hPQ
  have hW : Constructible {W, E, P, Q} W := .base (by simp)
  have hE : Constructible {W, E, P, Q} E := .base (by simp)
  have hP : Constructible {W, E, P, Q} P := .base (by simp)
  have hQ : Constructible {W, E, P, Q} Q := .base (by simp)
  obtain ⟨D, F, hD0, -, hED, -, -, hang, -, -, -⟩ := OldestOpen.Euclid.BookI.Prop46_true E W hWE.symm
  have hD : Constructible {W, E, P, Q} D := hD0.mono (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp)
  have hM := OldestOpen.Euclid.BookI.Prop09to12Aux.constructible_midpoint hP hQ hPQ
  have hR := C_trans hM hP hE
  have hEDpos : 0 < dist E D := by rw [hED]; exact dist_pos.2 hWE.symm
  have hk0 : 0 ≤ (dist P Q / 2) / dist E D := div_nonneg (div_nonneg dist_nonneg two_pos.le) dist_nonneg
  have hnv : ‖((dist P Q / 2) / dist E D) • (D - E)‖ = dist P Q / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hk0, ← dist_eq_norm, dist_comm D E,
      div_mul_cancel₀ _ hEDpos.ne']
  have hX : Constructible {W, E, P, Q} (E + ((dist P Q / 2) / dist E D) • (D - E)) := by
    refine Constructible.lineCircle hE hD hE hR (dist_pos.1 hEDpos) (mem_line_iff.2 ⟨_, rfl⟩) ?_
    rw [dist_eq_norm, add_sub_cancel_left, hnv, dist_eq_norm (E + _) E, add_sub_cancel_left,
      ← dist_eq_norm, dist_left_midpoint]
    simp only [Real.norm_eq_abs, abs_two]; ring
  refine ⟨_, _, _, _, ((dist P Q / 2) / dist E D) • (D - E), hX, C_trans hX hE hE,
    C_trans hX hE hW, C_trans hE hX hW, ?_, hnv, rfl, by abel, by abel, by abel⟩
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    at hang
  rw [real_inner_smul_left, show E - W = -(W - E) by abel, inner_neg_right, real_inner_comm]
  have hang' : inner ℝ (W - E) (D - E) = 0 := hang
  rw [hang']; simp

/-- `baudhayana-sulbasutra-1-8`: For m > 0 and points A, B, P with AB = m, AP = (3m/2)/3 − (3m/2)/3/6 (= 5m/12), BP = 3m/2 − AP (= 13m/12), the angle PAB is right. -/
def c35 : Prop :=
  ∀ m : ℝ, 0 < m → ∀ A B P : Pt, dist A B = m →
    dist A P = (3 * m / 2) / 3 - (3 * m / 2) / 3 / 6 →
    dist B P = 3 * m / 2 - ((3 * m / 2) / 3 - (3 * m / 2) / 3 / 6) → ∠ P A B = π / 2

theorem c35_true : c35 := by
  intro m hm A B P h1 h2 h3
  rw [← EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two,
    dist_comm P B, dist_comm P A, dist_comm B A, h1, h2, h3]
  ring

/-- `baudhayana-sulbasutra-1-9`: If angle ABC is right and AB = BC, then AC² = 2·AB². -/
def c36 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist A B = dist B C → dist A C ^ 2 = 2 * dist A B ^ 2

theorem c36_true : c36 := by
  intro A B C h hAB
  have := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
  rw [dist_comm C B, ← hAB] at this
  rw [sq, sq, this]; ring

/-- `baudhayana-sulbasutra-1-10`: If PR is the diagonal of a square of side m (right angle at Q, PQ = QR = m), and ABC has a right angle at B with AB = m and BC = PR, then AC² = 3m². -/
def c37 : Prop :=
  ∀ m : ℝ, 0 < m → ∀ P Q R A B C : Pt, ∠ P Q R = π / 2 → dist P Q = m → dist Q R = m →
    ∠ A B C = π / 2 → dist A B = m → dist B C = dist P R → dist A C ^ 2 = 3 * m ^ 2

theorem c37_true : c37 := by
  intro m hm P Q R A B C h1 hPQ hQR h2 hAB hBC
  have e1 := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two P Q R).2 h1
  have e2 := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h2
  rw [dist_comm R Q, hPQ, hQR] at e1
  rw [dist_comm C B, hAB, hBC, e1] at e2
  rw [sq, e2]; ring

/-- `baudhayana-sulbasutra-1-11`: If T² = 3m² (T the triple-maker), then (T/3)² = T²/9 and (T/3)² = m²/3. -/
def c38 : Prop :=
  ∀ m T : ℝ, 0 < m → 0 < T → T ^ 2 = 3 * m ^ 2 →
    (T / 3) ^ 2 = T ^ 2 / 9 ∧ (T / 3) ^ 2 = m ^ 2 / 3

theorem c38_true : c38 := by
  intro m T _ _ h
  refine ⟨by ring, ?_⟩
  rw [div_pow, h]; ring

/-- `baudhayana-sulbasutra-1-12`: If angle ABC is right, then AC² = AB² + BC². -/
def c39 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2

theorem c39_true : c39 := by
  intro A B C h
  have := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
  rw [dist_comm C B] at this
  rw [sq, sq, sq, this]

/-- `baudhayana-sulbasutra-1-13`: For each pair (3,4), (12,5), (15,8), (7,24), (12,35), (15,36) there is a whole number c with a² + b² = c². -/
def c40 : Prop :=
  ∀ p ∈ ([(3, 4), (12, 5), (15, 8), (7, 24), (12, 35), (15, 36)] : List (ℕ × ℕ)),
    ∃ c : ℕ, p.1 ^ 2 + p.2 ^ 2 = c ^ 2

theorem c40_true : c40 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨5, rfl⟩, ⟨13, rfl⟩, ⟨17, rfl⟩, ⟨25, rfl⟩, ⟨37, rfl⟩, ⟨39, rfl⟩]

/-- `baudhayana-sulbasutra-2-1`: For 0 < b < a and any right angle ABC with AB = a, BC = b: AC^2 = a^2 + b^2. -/
def c41 : Prop :=
  ∀ a b : ℝ, 0 < b → b < a → ∀ A B C : Pt, ∠ A B C = π / 2 → dist A B = a → dist B C = b →
    dist A C ^ 2 = a ^ 2 + b ^ 2

theorem c41_true : c41 := by
  intro a b _ _ A B C h hAB hBC
  have := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
  rw [dist_comm C B, hAB, hBC] at this
  rw [sq, sq, sq, this]

/-- `baudhayana-sulbasutra-2-2`: For 0 < b < a, if angle OXP is right with OX = b and OP = a, then XP² = a² − b². -/
def c42 : Prop :=
  ∀ a b : ℝ, 0 < b → b < a → ∀ O X P : Pt, ∠ O X P = π / 2 → dist O X = b → dist O P = a →
    dist X P ^ 2 = a ^ 2 - b ^ 2

theorem c42_true : c42 := by
  intro a b _ _ O X P h hOX hOP
  have := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two O X P).2 h
  rw [dist_comm P X, hOX, hOP] at this
  rw [sq, sq, sq]; linarith

/-- `baudhayana-sulbasutra-2-3`: For any square abcd with m the middle of the diagonal ac, the oblong a, c, c+(d-m), a+(d-m) on the diagonal has the same area (Lebesgue measure of the convex hull) as the square. -/
def c43 : Prop :=
  ∀ a b c d : Pt, IsSq a b c d →
    let m := midpoint ℝ a c
    area (convexHull ℝ {a, c, c + (d - m), a + (d - m)}) = area (convexHull ℝ {a, b, c, d})

open OldestOpen.Euclid.BookI.Prop43to46Aux in
theorem c43_true : c43 := by
  intro a b c d h
  obtain ⟨-, -, -, hc⟩ := h
  dsimp only
  rw [area_pgram (a := a) (b := c) (c := c + (d - midpoint ℝ a c)) (d := a + (d - midpoint ℝ a c))
    (by abel), area_pgram (a := a) (b := b) (c := c) (d := d) (by rw [hc]; abel)]
  congr 1
  rw [hc, midpoint_eq_smul_add, invOf_eq_inv]
  simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `baudhayana-sulbasutra-2-5`: For 0 < b < a: b^2 + 2*(b*((a-b)/2)) = a*b and (b+(a-b)/2)^2 - ((a-b)/2)^2 = a*b. -/
def c44 : Prop :=
  ∀ a b : ℝ, 0 < b → b < a →
    b ^ 2 + 2 * (b * ((a - b) / 2)) = a * b ∧ (b + (a - b) / 2) ^ 2 - ((a - b) / 2) ^ 2 = a * b

theorem c44_true : c44 := by
  intro a b _ _
  constructor <;> ring

/-- `baudhayana-sulbasutra-2-7`: For any square abcd with side squared 2s^2 (s > 0) and m the middle of side ab, the triangle m c d is isosceles (mc = md) and its area is s^2. -/
def c45 : Prop :=
  ∀ (a b c d : Pt) (s : ℝ), IsSq a b c d → 0 < s → dist a b ^ 2 = 2 * s ^ 2 →
    let m := midpoint ℝ a b
    dist m c = dist m d ∧ area (convexHull ℝ {m, c, d}) = s ^ 2

open OldestOpen.Euclid.BookI.Prop43to46Aux in
theorem c45_true : c45 := by
  intro a b c d s h hs hd
  obtain ⟨-, hI, hN, hc⟩ := h
  dsimp only
  have hI' : (b 0 - a 0) * (d 0 - a 0) + (b 1 - a 1) * (d 1 - a 1) = 0 := by
    rw [inner2] at hI; simpa using hI
  have hN2 : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = (d 0 - a 0) ^ 2 + (d 1 - a 1) ^ 2 := by
    have := congrArg (· ^ 2) hN
    simp only [norm_sq2, PiLp.sub_apply] at this
    exact this
  rw [dist_sq2] at hd
  subst hc
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  have hdet : det2 ((b + d - a) - (2⁻¹ : ℝ) • (a + b)) (d - (2⁻¹ : ℝ) • (a + b))
      = det2 (b - a) (d - a) := by
    simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsq : det2 (b - a) (d - a) ^ 2 = ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) ^ 2 := by
    simp only [det2, PiLp.sub_apply]
    linear_combination (-((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)) * hN2
      + (-((b 0 - a 0) * (d 0 - a 0) + (b 1 - a 1) * (d 1 - a 1))) * hI'
  have habs : |det2 (b - a) (d - a)| = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq (by positivity)]
  have hU : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = 2 * s ^ 2 := by linear_combination hd
  constructor
  · apply dist_eq_of_sq
    rw [dist_sq2, dist_sq2]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination 2 * hI'
  · have hne : det2 ((b + d - a) - (2⁻¹ : ℝ) • (a + b)) (d - (2⁻¹ : ℝ) • (a + b)) ≠ 0 := by
      rw [hdet]; intro h0; rw [h0, abs_zero] at habs; nlinarith [sq_pos_of_pos hs]
    rw [area_tri (affInd_iff.2 hne), hdet, habs, hU]; ring

/-- `baudhayana-sulbasutra-2-8`: For any oblong abcd with ab*ad = 2s^2 (s > 0), the four side-midpoints form a figure with four equal sides whose area is s^2. -/
def c46 : Prop :=
  ∀ (a b c d : Pt) (s : ℝ), IsRect a b c d → 0 < s → dist a b * dist a d = 2 * s ^ 2 →
    let p := midpoint ℝ a b
    let q := midpoint ℝ b c
    let r := midpoint ℝ c d
    let u := midpoint ℝ d a
    dist p q = dist q r ∧ dist q r = dist r u ∧ dist r u = dist u p ∧
      area (convexHull ℝ {p, q, r, u}) = s ^ 2

open OldestOpen.Euclid.BookI.Prop43to46Aux in
theorem c46_true : c46 := by
  intro a b c d s h hs hd
  obtain ⟨-, -, hI, hc⟩ := h
  dsimp only
  have hI' : (b 0 - a 0) * (d 0 - a 0) + (b 1 - a 1) * (d 1 - a 1) = 0 := by
    rw [inner2] at hI; simpa using hI
  rw [dist_comm a b, dist_comm a d, dist_eq_norm, dist_eq_norm] at hd
  subst hc
  simp only [midpoint_eq_smul_add, invOf_eq_inv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply dist_eq_of_sq
    rw [dist_sq2, dist_sq2]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination hI'
  · apply dist_eq_of_sq
    rw [dist_sq2, dist_sq2]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -hI'
  · apply dist_eq_of_sq
    rw [dist_sq2, dist_sq2]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination hI'
  · rw [area_pgram (by apply ext2 <;>
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring)]
    have hdet : det2 ((2⁻¹ : ℝ) • (b + (b + d - a)) - (2⁻¹ : ℝ) • (a + b))
        ((2⁻¹ : ℝ) • (d + a) - (2⁻¹ : ℝ) • (a + b)) = det2 (b - a) (d - a) / 2 := by
      simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have habs : |det2 (b - a) (d - a)| = ‖b - a‖ * ‖d - a‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      congr 1
      rw [mul_pow, norm_sq2, norm_sq2]
      simp only [det2, PiLp.sub_apply]
      linear_combination (-((b 0 - a 0) * (d 0 - a 0) + (b 1 - a 1) * (d 1 - a 1))) * hI'
    rw [hdet, abs_div, habs, hd, abs_two]; ring

/-- `baudhayana-sulbasutra-2-9`: For every s > 0, π·(s/2 + (s√2/2 − s/2)/3)² = s². -/
def c47 : Prop :=
  ∀ s : ℝ, 0 < s → π * (s / 2 + (s * Real.sqrt 2 / 2 - s / 2) / 3) ^ 2 = s ^ 2

theorem c47_false : ¬ c47 := by
  intro h
  have h1 := h 1 one_pos
  have hq : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  set r := (1 : ℝ) / 2 + (1 * Real.sqrt 2 / 2 - 1 / 2) / 3 with hr
  have hr' : (0.569 : ℝ) < r := by rw [hr]; linarith
  have h2 : (0.569 : ℝ) ^ 2 < r ^ 2 := by nlinarith
  have h3 : (3.14 : ℝ) * 0.569 ^ 2 < π * r ^ 2 :=
    mul_lt_mul'' hpi h2 (by norm_num) (by norm_num)
  norm_num at h3
  linarith

/-- `baudhayana-sulbasutra-2-10`: For every d > 0, (d − 28·(d/8/29) − (d/8/29/6 − d/8/29/6/8))² = π·(d/2)²; the side is 9785/11136·d. -/
def c48 : Prop :=
  ∀ d : ℝ, 0 < d →
    (d - 28 * (d / 8 / 29) - (d / 8 / 29 / 6 - d / 8 / 29 / 6 / 8)) ^ 2 = π * (d / 2) ^ 2

theorem c48_false : ¬ c48 := by
  intro h
  have h1 := h 1 one_pos
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  norm_num at h1
  nlinarith

/-- `baudhayana-sulbasutra-2-11`: For every d > 0, (d − 2·(d/15))² ≠ π·(d/2)²: the square on 13/15 of the diameter is not equal to the circle. -/
def c49 : Prop :=
  ∀ d : ℝ, 0 < d → (d - 2 * (d / 15)) ^ 2 ≠ π * (d / 2) ^ 2

theorem c49_true : c49 := by
  intro d hd h
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have e : d ^ 2 * (676 / 225 - π) = 0 := by linear_combination 4 * h
  rcases mul_eq_zero.1 e with h0 | h0
  · have : 0 < d ^ 2 := by positivity
    linarith
  · linarith

/-- `baudhayana-sulbasutra-3-11`: If S^2 = A and T^2 = 3S^2 (all positive), then (T/3)^2 = A/3 and (T/3)^2 = T^2/9. -/
def c50 : Prop :=
  ∀ A S T : ℝ, 0 < A → 0 < S → 0 < T → S ^ 2 = A → T ^ 2 = 3 * S ^ 2 →
    (T / 3) ^ 2 = A / 3 ∧ (T / 3) ^ 2 = T ^ 2 / 9

theorem c50_true : c50 := by
  intro A S T _ _ _ hS hT
  refine ⟨?_, by ring⟩
  rw [div_pow, hT, hS]; ring

end OldestOpen.Listed.r1u08
