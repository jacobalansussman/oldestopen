import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Aristotle: mathematical passages (Analytics, De Caelo, Metaphysics), unit r1u06, half b

Conventions.
- Plane geometry is in `Pt` (the Euclidean plane of `OldestOpen.Euclid.Basic`); `∠ a b c` is the unoriented
  angle in radians, so a right angle is `π / 2`, two right angles `π`, four right angles `2 * π`.
- Magnitudes (lines, solids, times) are positive reals; numbers are positive naturals, their ratios taken in `ℚ`.
- "A ratio alternates": `a : b = c : d` implies `a : c = b : d`.
- The exterior angle of a triangle at a vertex is `π` minus the interior angle there.
- "Shapes that fill a place": copies of one regular figure fill the place around a point (plane) or around an
  edge (solid) exactly, i.e. a whole number of copies of its interior angle (plane) or dihedral angle (solid)
  makes four right angles. For the regular n-gon the interior angle is `(n - 2) * π / n`. The dihedral
  angles of the five regular solids are: pyramid (tetrahedron) `arccos (1/3)`, cube `π / 2`,
  octahedron `arccos (-1/3)`, dodecahedron `arccos (-1/√5)`, icosahedron `arccos (-√5/3)`.
-/

namespace OldestOpen.Listed.r1u06

open EuclideanGeometry Real OldestOpen.Euclid AffineSubspace

/-- aristotle-analytics-mathematical-passages-apr-i-24-isos (Prior Analytics I.24, 41b13-22):
"in diagrams, for instance that the angles at the base of an isosceles triangle are equal". -/
def c26 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist A C → ∠ A B C = ∠ A C B

theorem c26_true : c26 := fun _ _ _ _ h => angle_eq_angle_of_dist_eq h

/-- aristotle-analytics-mathematical-passages-apr-i-24-axiom (Prior Analytics I.24, 41b20-22):
"if equals are taken from equals, equals remain". -/
def c28 : Prop := ∀ a b c d : ℝ, a = b → c = d → a - c = b - d

theorem c28_true : c28 := by rintro _ _ _ _ rfl rfl; rfl

/-- aristotle-analytics-mathematical-passages-apo-i-5-perp (Posterior Analytics I.5, 74a11-16):
"if one proved that lines at right angles [to the same line] do not meet". Stated: two lines standing at
right angles on the line `AB` at `A` and at `B` have no common point. -/
def c30 : Prop :=
  ∀ A B P Q : Pt, A ≠ B → ∠ P A B = π / 2 → ∠ Q B A = π / 2 →
    ¬ ∃ X : Pt, X ∈ line[ℝ, A, P] ∧ X ∈ line[ℝ, B, Q]

private lemma sub_of_mem_line {A P X : Pt} (h : X ∈ line[ℝ, A, P]) : ∃ r : ℝ, X - A = r • (P - A) := by
  obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 h
  refine ⟨r, ?_⟩
  rw [← hr, AffineMap.lineMap_apply]
  simp [vsub_eq_sub, vadd_eq_add]

theorem c30_true : c30 := by
  rintro A B P Q hAB h1 h2 ⟨X, hX1, hX2⟩
  have i1 : inner ℝ (P - A) (B - A) = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 h1
  have i2 : inner ℝ (Q - B) (A - B) = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 h2
  obtain ⟨r, hr⟩ := sub_of_mem_line hX1
  obtain ⟨t, ht⟩ := sub_of_mem_line hX2
  have e1 : inner ℝ (X - A) (B - A) = 0 := by rw [hr, inner_smul_left, i1]; simp
  have e2 : inner ℝ (X - B) (A - B) = 0 := by rw [ht, inner_smul_left, i2]; simp
  have e2' : inner ℝ (X - B) (B - A) = 0 := by rw [← neg_sub A B, inner_neg_right, e2, neg_zero]
  have hs : B - A = (X - A) - (X - B) := by abel
  have key : inner ℝ (B - A) (B - A) = 0 := by
    calc inner ℝ (B - A) (B - A) = inner ℝ ((X - A) - (X - B)) (B - A) := by rw [← hs]
      _ = 0 := by rw [inner_sub_left, e1, e2', sub_zero]
  rw [inner_self_eq_zero, sub_eq_zero] at key
  exact hAB key.symm

private lemma alt {K : Type*} [Field K] {a b c d : K} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : a / b = c / d) : a / c = b / d := by
  rw [div_eq_div_iff hb hd] at h
  rw [div_eq_div_iff hc hd]
  linear_combination h

/-- aristotle-analytics-mathematical-passages-apo-i-5-alternation (Posterior Analytics I.5, 74a17-25):
"that proportionals alternate, qua numbers, lines, solids and times ... is now proved universally".
Stated for magnitudes as positive reals (numbers, lines, solids, times all fall under it). -/
def c31 : Prop := ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d → a / c = b / d

theorem c31_true : c31 := fun _ _ _ _ _ hb hc hd h => alt hb.ne' hc.ne' hd.ne' h

/-- aristotle-analytics-mathematical-passages-apo-i-5-triangle (Posterior Analytics I.5, 74a25-b4):
"the triangle [equilateral, scalene, isosceles] has angles equal to two right angles". -/
def c32 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C + ∠ A B C + ∠ A C B = π

theorem c32_true : c32 := by
  intro A B C hT
  have hBA : B ≠ A := fun h =>
    (show (1 : Fin 3) ≠ 0 by decide) (hT.injective (by simp [h]))
  have := angle_add_angle_add_angle_eq_pi C hBA
  rw [angle_comm B C A, angle_comm C A B] at this
  linarith

/-- aristotle-analytics-mathematical-passages-apo-i-24-universal (Posterior Analytics I.24, 85b5-15): "having
two right angles belongs to the isosceles not qua isosceles but qua triangle". Stated: the angles of an
isosceles triangle make two right angles. -/
def c33 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist A C → ∠ B A C + ∠ A B C + ∠ A C B = π

theorem c33_true : c33 := fun A B C hT _ => c32_true A B C hT

/-- aristotle-analytics-mathematical-passages-apo-i-24-exterior (Posterior Analytics I.24, 85b38-86a3):
"that the exterior [angles] are equal to four [right angles] because it is isosceles; ... because triangle,
and this because rectilinear figure". Stated for every triangle (isosceles ones included). -/
def c34 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    (π - ∠ B A C) + (π - ∠ A B C) + (π - ∠ A C B) = 2 * π

theorem c34_true : c34 := fun A B C hT => by
  have := c32_true A B C hT; linarith

private lemma thales (A B C : Pt) (h : dist C (midpoint ℝ A B) = dist A (midpoint ℝ A B)) :
    ∠ A C B = π / 2 := by
  set M := midpoint ℝ A B with hM
  have hB : B - M = -(A - M) := by
    have h1 : B - M = (⅟2 : ℝ) • (B - A) := by
      rw [hM]; exact right_vsub_midpoint (R := ℝ) A B
    have h2 : A - M = (⅟2 : ℝ) • (A - B) := by
      rw [hM]; exact left_vsub_midpoint (R := ℝ) A B
    rw [h1, h2, ← smul_neg, neg_sub]
  have hn : ‖C - M‖ = ‖A - M‖ := by rw [← dist_eq_norm, ← dist_eq_norm, h]
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  have e1 : A -ᵥ C = (A - M) - (C - M) := by rw [vsub_eq_sub]; abel
  have e2 : B -ᵥ C = -(A - M) - (C - M) := by rw [vsub_eq_sub, ← hB]; abel
  rw [e1, e2]
  generalize A - M = a at hn ⊢
  generalize C - M = c at hn ⊢
  have hca : inner ℝ c a = inner ℝ a c := real_inner_comm a c
  simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
    real_inner_self_eq_norm_sq, hca, hn]
  ring

/-- aristotle-analytics-mathematical-passages-apo-ii-11-semicircle (Posterior Analytics II.11, 94a28-34):
"Why is the angle in a semicircle right? ... because it is half of two right angles". Stated: if `C` lies
on the circle with diameter `AB` (and is neither end), the angle `ACB` is right. -/
def c35 : Prop :=
  ∀ A B C : Pt, C ≠ A → C ≠ B → dist C (midpoint ℝ A B) = dist A (midpoint ℝ A B) → ∠ A C B = π / 2

theorem c35_true : c35 := fun A B C _ _ h => thales A B C h

/-- aristotle-analytics-mathematical-passages-apo-ii-17-alternation (Posterior Analytics II.17, 99a8-10):
"why proportionals alternate: the cause is different in lines and in numbers, and the same". Stated:
alternation holds both for numbers and for magnitudes (lines). -/
def c36 : Prop :=
  (∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      (a : ℚ) / b = (c : ℚ) / d → (a : ℚ) / c = (b : ℚ) / d) ∧
    ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d → a / c = b / d

theorem c36_true : c36 :=
  ⟨fun _ _ _ _ _ hb hc hd h => alt (by positivity) (by positivity) (by positivity) h, c31_true⟩

/-- Rotation by the angle `θ` about the axis through `c` with unit direction `u` (Rodrigues' formula), in
`Fin 3 → ℝ` with the Euclidean dot and cross products. -/
noncomputable def rot3 (c u : Fin 3 → ℝ) (θ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  c + (cos θ • (p - c) + sin θ • crossProduct u (p - c) + ((1 - cos θ) * dotProduct u (p - c)) • u)

/-- aristotle-de-caelo-mathematical-passages-a4 (De Caelo II.4, 287a11-22): "turning in a circle, the
rectilinear [body] will never occupy the same place ... and likewise if it were some other figure not having
the lines from the centre equal, such as lens-shaped or egg-shaped". Stated: a solid figure (bounded, with
interior) that is not a ball about the centre `c`, turned about any axis through `c`, does not keep the same
place, i.e. some angle of turning moves it off itself. -/
def c40 : Prop :=
  ∀ (K : Set (Fin 3 → ℝ)) (c : Fin 3 → ℝ), Bornology.IsBounded K → (interior K).Nonempty →
    (¬ ∃ r : ℝ, K = {p | dotProduct (p - c) (p - c) ≤ r ^ 2}) →
    ∀ u : Fin 3 → ℝ, dotProduct u u = 1 → ∃ θ : ℝ, rot3 c u θ '' K ≠ K

/-- An egg (spheroid) about the third axis. -/
private def egg : Set (Fin 3 → ℝ) := {p | p 0 ^ 2 + p 1 ^ 2 + 4 * p 2 ^ 2 ≤ 1}

private lemma rot_z (θ : ℝ) (p : Fin 3 → ℝ) :
    rot3 0 ![0, 0, 1] θ p = ![cos θ * p 0 - sin θ * p 1, sin θ * p 0 + cos θ * p 1, p 2] := by
  funext i
  fin_cases i <;>
    simp [rot3, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail,
      Pi.smul_apply, smul_eq_mul] <;> ring

private lemma egg_rot (θ : ℝ) : rot3 0 ![0, 0, 1] θ '' egg = egg := by
  have hs := sin_sq_add_cos_sq θ
  ext p
  simp only [Set.mem_image, egg, Set.mem_setOf_eq, rot_z]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have : (cos θ * q 0 - sin θ * q 1) ^ 2 + (sin θ * q 0 + cos θ * q 1) ^ 2 + 4 * q 2 ^ 2 =
        q 0 ^ 2 + q 1 ^ 2 + 4 * q 2 ^ 2 := by linear_combination (q 0 ^ 2 + q 1 ^ 2) * hs
    linarith
  · intro hp
    refine ⟨![cos θ * p 0 + sin θ * p 1, -(sin θ * p 0) + cos θ * p 1, p 2], ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have : (cos θ * p 0 + sin θ * p 1) ^ 2 + (-(sin θ * p 0) + cos θ * p 1) ^ 2 + 4 * p 2 ^ 2 =
          p 0 ^ 2 + p 1 ^ 2 + 4 * p 2 ^ 2 := by linear_combination (p 0 ^ 2 + p 1 ^ 2) * hs
      linarith
    · funext i
      fin_cases i
      · show cos θ * (cos θ * p 0 + sin θ * p 1) - sin θ * (-(sin θ * p 0) + cos θ * p 1) = p 0
        linear_combination p 0 * hs
      · show sin θ * (cos θ * p 0 + sin θ * p 1) + cos θ * (-(sin θ * p 0) + cos θ * p 1) = p 1
        linear_combination p 1 * hs
      · rfl

private lemma egg_bdd : Bornology.IsBounded egg := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun p hp => ?_⟩
  simp only [egg, Set.mem_setOf_eq] at hp
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  have h0 := sq_nonneg (p 0); have h1 := sq_nonneg (p 1); have h2 := sq_nonneg (p 2)
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hi : p i ^ 2 ≤ 1 := by
    fin_cases i
    · show p 0 ^ 2 ≤ 1; nlinarith
    · show p 1 ^ 2 ≤ 1; nlinarith
    · show p 2 ^ 2 ≤ 1; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma egg_int : (interior egg).Nonempty := by
  refine ⟨0, mem_interior.2 ⟨Metric.ball 0 (1 / 3), fun p hp => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  rw [Metric.mem_ball, dist_zero_right] at hp
  have h : ∀ i, |p i| < 1 / 3 := fun i => by
    rw [← Real.norm_eq_abs]; exact lt_of_le_of_lt (norm_le_pi_norm p i) hp
  have e : ∀ i, p i ^ 2 < 1 / 9 := fun i => by
    have := abs_lt.1 (h i); nlinarith
  simp only [egg, Set.mem_setOf_eq]
  linarith [e 0, e 1, e 2]

private lemma egg_not_ball : ¬ ∃ r : ℝ, egg = {p | dotProduct (p - 0) (p - 0) ≤ r ^ 2} := by
  rintro ⟨r, hr⟩
  have h1 : (![1, 0, 0] : Fin 3 → ℝ) ∈ egg := by simp [egg]
  rw [hr] at h1
  simp [dotProduct, Fin.sum_univ_three] at h1
  have h2 : (![0, 0, 1] : Fin 3 → ℝ) ∈ {p : Fin 3 → ℝ | dotProduct (p - 0) (p - 0) ≤ r ^ 2} := by
    simp [dotProduct, Fin.sum_univ_three]; linarith
  rw [← hr] at h2
  simp [egg] at h2

/-- An egg-shaped solid turned about its own axis keeps the same place, so the claim fails. -/
theorem c40_false : ¬ c40 := by
  intro h
  obtain ⟨θ, hθ⟩ := h egg 0 egg_bdd egg_int egg_not_ball ![0, 0, 1]
    (by simp [dotProduct, Fin.sum_univ_three])
  exact hθ (egg_rot θ)

/-- aristotle-de-caelo-mathematical-passages-a6 (De Caelo II.4, 287b4-14): "let AB and AC be drawn from the
centre and BC joined; the line drawn to the base, AD, is less than the [lines] from the centre". Only the
geometric step is stated (the water's flow is physics): `D` strictly between `B` and `C`. -/
def c42 : Prop := ∀ A B C D : Pt, dist A B = dist A C → Sbtw ℝ B D C → dist A D < dist A B

theorem c42_true : c42 := by
  intro A B C D h hs
  have := hs.dist_lt_max_dist A
  rw [dist_comm B A, dist_comm C A, ← h, max_self, dist_comm] at this
  exact this

/-- aristotle-de-caelo-mathematical-passages-a13 (De Caelo III.8, 306b5-6): "in planes three figures are
thought to fill the place: triangle, square and hexagon". Stated: the regular n-gons whose angle, repeated a
whole number of times, makes four right angles are exactly those with 3, 4 and 6 sides. -/
def c45 : Prop :=
  {n : ℕ | 3 ≤ n ∧ ∃ k : ℕ, (k : ℝ) * (((n : ℝ) - 2) * π / n) = 2 * π} = {3, 4, 6}

private lemma fill_iff (n k : ℕ) (hn : 3 ≤ n) :
    (k : ℝ) * (((n : ℝ) - 2) * π / n) = 2 * π ↔ k * (n - 2) = 2 * n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hc : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have : (k : ℝ) * (((n : ℝ) - 2) * π / n) = 2 * π ↔
      ((k : ℝ) * ((n : ℝ) - 2) - 2 * n) * π = 0 := by
    rw [mul_div_assoc', div_eq_iff hn0]; constructor <;> intro h <;> linarith
  rw [this, mul_eq_zero, or_iff_left pi_ne_zero, sub_eq_zero, ← hc]
  exact_mod_cast Iff.rfl

theorem c45_true : c45 := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, k, hk⟩
    rw [fill_iff n k hn] at hk
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hk' : k * m = 2 * (m + 2) := by simpa using hk
    have hm : m ≤ 4 := by
      by_contra hm
      rcases le_or_gt k 2 with h | h <;> nlinarith
    interval_cases m <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨le_rfl, 6, (fill_iff 3 6 le_rfl).2 rfl⟩
    · exact ⟨by norm_num, 4, (fill_iff 4 4 (by norm_num)).2 rfl⟩
    · exact ⟨by norm_num, 3, (fill_iff 6 3 (by norm_num)).2 rfl⟩

/-- Copies of a solid with dihedral angle `θ` close up exactly around an edge. -/
private def FillsAroundEdge (θ : ℝ) : Prop := ∃ k : ℕ, (k : ℝ) * θ = 2 * π

/-- aristotle-de-caelo-mathematical-passages-a14 (De Caelo III.8, 306b7): "among solids only two [fill the
place], the pyramid and the cube". Stated: among the five regular solids, the pyramid and the cube fill,
the other three do not. -/
def c46 : Prop :=
  FillsAroundEdge (arccos (1 / 3)) ∧ FillsAroundEdge (π / 2) ∧ ¬ FillsAroundEdge (arccos (-1 / 3)) ∧
    ¬ FillsAroundEdge (arccos (-1 / √5)) ∧ ¬ FillsAroundEdge (arccos (-(√5 / 3)))

private def u : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | k + 2 => 2 * u (k + 1) - 9 * u k

private lemma cos_mul_eq (k : ℕ) : cos ((k : ℝ) * arccos (1 / 3)) * 3 ^ k = u k := by
  set θ := arccos (1 / 3)
  have hc : cos θ = 1 / 3 := cos_arccos (by norm_num) (by norm_num)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [u]
    | 1 => simp [u, hc]
    | j + 2 =>
      have h1 := ih (j + 1) (by omega)
      have h0 := ih j (by omega)
      push_cast at h1
      have hsum : cos (((j : ℝ) + 2) * θ) = 2 * cos (((j : ℝ) + 1) * θ) * cos θ - cos ((j : ℝ) * θ) := by
        have ea : ((j : ℝ) + 2) * θ = ((j : ℝ) + 1) * θ + θ := by ring
        have eb : (j : ℝ) * θ = ((j : ℝ) + 1) * θ - θ := by ring
        rw [ea, eb, cos_add, cos_sub]; ring
      simp only [u]; push_cast
      rw [← h1, ← h0, hsum, hc]; ring

private lemma u_mod (k : ℕ) : u (k + 1) % 3 ≠ 0 := by
  induction k with
  | zero => simp [u]
  | succ j ih =>
    have : u (j + 2) = 2 * u (j + 1) - 9 * u j := rfl
    show u (j + 2) % 3 ≠ 0
    omega

private lemma tetra_not_fill : ¬ FillsAroundEdge (arccos (1 / 3)) := by
  rintro ⟨k, hk⟩
  have h := cos_mul_eq k
  rw [hk, cos_two_pi, one_mul] at h
  rcases k with _ | j
  · simp at hk
  · have h' : u (j + 1) = 3 ^ (j + 1) := by exact_mod_cast h.symm
    have := u_mod j
    rw [h', pow_succ, Int.mul_emod_left] at this
    exact this rfl

theorem c46_false : ¬ c46 := fun h => tetra_not_fill h.1

/-- aristotle-metaphysics-mathematical-passages-a2-diag (Metaphysics A.2, 983a15-21): "the incommensurability
of the diagonal ... [that it] is not measured by the smallest [unit]; a geometer would wonder at nothing so
much as if the diagonal became commensurable". Stated: no common measure of side and diagonal of a square. -/
def c47 : Prop :=
  ∀ s d : ℝ, 0 < s → d ^ 2 = 2 * s ^ 2 →
    ¬ ∃ (w : ℝ) (m n : ℕ), 0 < w ∧ d = m * w ∧ s = n * w

theorem c47_true : c47 := by
  rintro s d hs hd ⟨w, m, n, hw, rfl, rfl⟩
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h] at hs
    · exact_mod_cast h
  have hmn : ((m : ℝ) ^ 2 - 2 * n ^ 2) * w ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 hmn with h | h
  · have h2 : ((m : ℝ) / n) ^ 2 = 2 := by
      rw [div_pow, div_eq_iff (by positivity)]; linarith
    apply irrational_sqrt_two
    refine ⟨(m : ℚ) / n, ?_⟩
    push_cast
    rw [← h2, Real.sqrt_sq (by positivity)]
  · exact absurd h (by positivity)

/-- aristotle-metaphysics-mathematical-passages-b2-square (Metaphysics B.2, 996b20-21): "what squaring is:
that it is the finding of a mean". Stated: a square equals the rectangle with sides `a`, `b` exactly when
its side is a mean proportional between `a` and `b`. -/
def c48 : Prop := ∀ a b x : ℝ, 0 < a → 0 < b → 0 < x → (x ^ 2 = a * b ↔ a / x = x / b)

theorem c48_true : c48 := by
  intro a b x _ hb hx
  rw [div_eq_div_iff hx.ne' hb.ne']
  constructor <;> intro h <;> nlinarith

/-- aristotle-metaphysics-mathematical-passages-th9-triangle (Metaphysics Θ.9, 1051a24-26): "Why are the
triangle's [angles] two right angles? Because the angles about one point [on a line] are equal to two right
angles." Stated: the angles at a point of a straight line make two right angles, and so do a triangle's. -/
def c49 : Prop :=
  (∀ A B C D : Pt, A ≠ B → C ≠ B → Sbtw ℝ A B D → ∠ A B C + ∠ C B D = π) ∧
    ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C + ∠ A B C + ∠ A C B = π

theorem c49_true : c49 := by
  refine ⟨fun A B C D _ _ h => ?_, c32_true⟩
  rw [angle_comm A B C]
  exact angle_add_angle_eq_pi_of_angle_eq_pi C h.angle₁₂₃_eq_pi

/-- aristotle-metaphysics-mathematical-passages-th9-semicircle (Metaphysics Θ.9, 1051a26-29): "Why is the
angle in a semicircle universally right? If three [lines] are equal, the two of the base and the one set up
from the middle, it is evident at sight." Stated as `c35`. -/
def c50 : Prop :=
  ∀ A B C : Pt, C ≠ A → C ≠ B → dist C (midpoint ℝ A B) = dist A (midpoint ℝ A B) → ∠ A C B = π / 2

theorem c50_true : c50 := fun A B C _ _ h => thales A B C h

end OldestOpen.Listed.r1u06
