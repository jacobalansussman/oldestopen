import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Cleomedes, *Caelestia* II; *Jyotiṣkaraṇḍaka* (unit r3u49, half b)

Conventions.
* Plane geometry is in `OldestOpen.Euclid.Pt`; space is `E3 = EuclideanSpace ℝ (Fin 3)`.
* A visual cone (Cleomedes II.1) is a right cone with vertex at the eye; it is represented by its axial section,
  an isosceles triangle `O A B` (apex `O`, the eye); its "distance" is the distance from `O` to the centre of the
  base (the midpoint of `A B`), its "size" the base diameter `A B`. Two cones of the same visual angle sharing the
  vertex: the second base is the image of the first under a homothety of centre `O`, ratio `s > 0`.
* Shadows (Cleomedes II.2): bodies are closed balls; the shadow of the lit ball is the set of points outside it
  from which every point of the lighting ball is cut off by the lit ball (every segment to the light meets it).
  "Cylindrical" = unbounded and within the cylinder of the lit radius about the line of centres; "basket-shaped,
  ever widening, going to infinity" = contained in no cylinder about that line; "conical" = bounded.
* The circumference of a circle of radius `r` is `2πr`. The arc ("bow") cut off by a chord `A B` on the side of the
  arrow's end `P` has length `r · 2∠AOP`, `O` the centre. The arrow is the part `P M` of the diameter `P Q`
  perpendicular to the chord, `M` the chord's midpoint.
* Jyotiṣkaraṇḍaka 182-183: in the text's model (v.159-160) per muhūrta the nakṣatras go 1835, the moon 1768, the sun
  1830 parts of the circle; a day is 30 muhūrtas; a nakṣatra's extent is `E > 0` parts. Rationals, since the
  rule computes with fractions.
-/

namespace OldestOpen.Listed.r3u49

open OldestOpen.Euclid

/-- Three-dimensional space. -/
abbrev Hb.E3 := EuclideanSpace ℝ (Fin 3)

/-- The shadow (umbra) of the lit ball `closedBall O₂ r₂` lit by the ball `closedBall O₁ r₁`. -/
def Hb.shadow (O₁ O₂ : Hb.E3) (r₁ r₂ : ℝ) : Set Hb.E3 :=
  {P | P ∉ Metric.closedBall O₂ r₂ ∧
    ∀ L ∈ Metric.closedBall O₁ r₁, ∃ X ∈ segment ℝ P L, X ∈ Metric.closedBall O₂ r₂}

/-- Distance of a point from the line through the two centres. -/
noncomputable def Hb.axDist (O₁ O₂ P : Hb.E3) : ℝ := Metric.infDist P (line[ℝ, O₁, O₂] : Set Hb.E3)

/-- **cleomedes-caelestia-ii-1-cones** (II.1): "We can conceive two cones, one falling on it in truth, the other in
appearance, whose vertex is one, at the pupil of the eye, and the bases the true and the apparent ... As the true
distance is to the apparent, so will the true magnitude be to the one appearing to us." -/
def c29 : Prop :=
  ∀ (O A B : Pt) (s : ℝ), ¬ Collinear ℝ {O, A, B} → dist O A = dist O B → 0 < s →
    dist O (midpoint ℝ A B) / dist O (midpoint ℝ (s • (A - O) + O) (s • (B - O) + O)) =
      dist A B / dist (s • (A - O) + O) (s • (B - O) + O)

/-- **cleomedes-caelestia-ii-1-triangle** (II.1): "If an isosceles triangle having a base of, say, a stade, and
there be produced sides equal to those containing the stade-long base, the base of this triangle is double the
stade. And if again we produce [sides] equal to the whole sides, the base will be fourfold the base of the first
triangle supposed; and the same proportion goes on to infinity." -/
def c31 : Prop :=
  ∀ (C A B : Pt), ¬ Collinear ℝ {C, A, B} → dist C A = dist C B →
    ∀ a b : ℕ → Pt, a 0 = A → b 0 = B →
      (∀ n, Wbtw ℝ C (a n) (a (n + 1)) ∧ dist (a n) (a (n + 1)) = dist C (a n)) →
      (∀ n, Wbtw ℝ C (b n) (b (n + 1)) ∧ dist (b n) (b (n + 1)) = dist C (b n)) →
      ∀ n, dist (a n) (b n) = 2 ^ n * dist A B

/-- **cleomedes-caelestia-ii-1-aratus** (II.1): "[Aratus] shows by these verses that the distance from the earth to
it is a sixth of the whole circle; for its whole diameter is a third, and the line reaching from the earth to it a
sixth, since the circle has the earth as centre lying in its very middle." -/
def c33 : Prop :=
  ∀ r : ℝ, 0 < r → 2 * r = (2 * Real.pi * r) / 3 ∧ r = (2 * Real.pi * r) / 6

/-- **cleomedes-caelestia-ii-2-shadows** (II.2): "When a spherical body is lit by a spherical body, if they are equal
to one another the shadow of the lit body is sent out cylinder-shaped; when the lit body is greater, basket-shaped,
ever widening at the legs and going to infinity; and if the lighting body is greater, the shadow of the lit body
must take the shape of a cone." -/
def c36 : Prop :=
  ∀ (O₁ O₂ : Hb.E3) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → r₁ + r₂ < dist O₁ O₂ →
    (r₁ = r₂ → ¬ Bornology.IsBounded (Hb.shadow O₁ O₂ r₁ r₂) ∧
        ∀ P ∈ Hb.shadow O₁ O₂ r₁ r₂, Hb.axDist O₁ O₂ P ≤ r₂) ∧
    (r₁ < r₂ → ¬ ∃ R : ℝ, ∀ P ∈ Hb.shadow O₁ O₂ r₁ r₂, Hb.axDist O₁ O₂ P ≤ R) ∧
    (r₂ < r₁ → Bornology.IsBounded (Hb.shadow O₁ O₂ r₁ r₂))

/-- `jyotiskarandaka-v88`: The circumference π·1 of a circle of diameter 1 exceeds 3·1. -/
def c43 : Prop := 3 * (1 : ℝ) < Real.pi * 1

/-- `jyotiskarandaka-v182-183`: For a nakṣatra of extent E > 0 parts, with the moon's relative speed 1835 - 1768 and the sun's 1835 - 1830 parts per muhūrta: moon's conjunction (E/67 muhūrtas) × 67 / 150 equals the sun's conjunction in days (E/5 muhūrtas ÷ 30), and the sun's conjunction in muhūrtas × 5 / 67 equals the moon's. -/
def c47 : Prop :=
  ∀ E : ℚ, 0 < E →
    (E / (1835 - 1768)) * 67 / 150 = (E / (1835 - 1830)) / 30 ∧
    (E / (1835 - 1830)) * 5 / 67 = E / (1835 - 1768)

/-- `jyotiskarandaka-v191`: In a circle of centre O, radius r > 0, with diameter PQ perpendicular to chord AB (A ≠ B) and passing through its midpoint M: AB = sqrt(4 · PM · (PQ - PM)). -/
def c48 : Prop :=
  ∀ (O P Q A B : Pt) (r : ℝ), 0 < r → O = midpoint ℝ P Q → dist O P = r → dist O A = r → dist O B = r →
    A ≠ B → Wbtw ℝ P (midpoint ℝ A B) Q → inner ℝ (A - B) (Q - P) = 0 →
    dist A B = Real.sqrt (4 * dist P (midpoint ℝ A B) * (dist P Q - dist P (midpoint ℝ A B)))

/-- `jyotiskarandaka-v192`: For every circle with chord AB, arrow PM: the bow 2r * angle AOP equals sqrt(6 PM^2 + AB^2) (refuted). -/
def c49 : Prop :=
  ∀ (O P Q A B : Pt) (r : ℝ), 0 < r → O = midpoint ℝ P Q → dist O P = r → dist O A = r → dist O B = r →
    A ≠ B → Wbtw ℝ P (midpoint ℝ A B) Q → inner ℝ (A - B) (Q - P) = 0 →
    2 * r * EuclideanGeometry.angle A O P =
      Real.sqrt (6 * dist P (midpoint ℝ A B) ^ 2 + dist A B ^ 2)

/-- `jyotiskarandaka-v193`: For every circle with chord AB, arrow PM: PM = sqrt(((2r * angle AOP)^2 - AB^2)/6) (refuted). -/
def c50 : Prop :=
  ∀ (O P Q A B : Pt) (r : ℝ), 0 < r → O = midpoint ℝ P Q → dist O P = r → dist O A = r → dist O B = r →
    A ≠ B → Wbtw ℝ P (midpoint ℝ A B) Q → inner ℝ (A - B) (Q - P) = 0 →
    dist P (midpoint ℝ A B) =
      Real.sqrt (((2 * r * EuclideanGeometry.angle A O P) ^ 2 - dist A B ^ 2) / 6)

namespace Hb

lemma mid (X Y : Pt) : midpoint ℝ X Y = (1 / 2 : ℝ) • (X + Y) := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]

lemma inner_coord (x y : Pt) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma dist_coord (x y : Pt) : dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma dbl {C x y : Pt} (hw : Wbtw ℝ C x y) (hd : dist x y = dist C x) : y - C = (2 : ℝ) • (x - C) := by
  obtain ⟨t, ⟨ht0, ht1⟩, hx⟩ := hw
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hx
  subst hx
  rw [dist_eq_norm, dist_eq_norm] at hd
  have e1 : t • (y - C) + C - y = (t - 1) • (y - C) := by module
  have e2 : C - (t • (y - C) + C) = (-t) • (y - C) := by module
  rw [e1, e2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith)] at hd
  have h3 : (1 - 2 * t) * ‖y - C‖ = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · have : t = 1 / 2 := by linarith
    subst this
    module
  · have : y = C := sub_eq_zero.mp (norm_eq_zero.mp h)
    subst this
    simp

/-- The counterexample circle: centre `0`, radius `1`, diameter `P Q` vertical, chord `A B` horizontal. -/
noncomputable def pP : Pt := !₂[0, 1]
noncomputable def pQ : Pt := !₂[0, -1]
noncomputable def pA : Pt := !₂[1, 0]
noncomputable def pB : Pt := !₂[-1, 0]

lemma setup :
    (0 : Pt) = midpoint ℝ pP pQ ∧ dist (0 : Pt) pP = 1 ∧ dist (0 : Pt) pA = 1 ∧ dist (0 : Pt) pB = 1 ∧
    pA ≠ pB ∧ midpoint ℝ pA pB = 0 ∧ Wbtw ℝ pP (midpoint ℝ pA pB) pQ ∧
    inner ℝ (pA - pB) (pQ - pP) = 0 ∧ dist pA pB = 2 ∧ dist pP (midpoint ℝ pA pB) = 1 ∧
    EuclideanGeometry.angle pA 0 pP = Real.pi / 2 := by
  have hm : midpoint ℝ pA pB = 0 := by
    rw [mid]; ext i; fin_cases i <;> simp [pA, pB]
  refine ⟨?_, ?_, ?_, ?_, ?_, hm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mid]; ext i; fin_cases i <;> simp [pP, pQ]
  · rw [dist_coord]; simp [pP]
  · rw [dist_coord]; simp [pA]
  · rw [dist_coord]; simp [pB]
  · intro h
    have := congrArg (fun x : Pt => x 0) h
    simp [pA, pB] at this
    norm_num at this
  · rw [hm]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [AffineMap.lineMap_apply]
    ext i; fin_cases i <;> simp [pP, pQ] <;> norm_num
  · rw [inner_coord]; simp [pA, pB, pP, pQ]
  · rw [dist_coord]; simp [pA, pB]; norm_num
  · rw [hm, dist_coord]; simp [pP]
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner_coord]
    simp [pA, pP]

lemma pi_sq_ne : Real.pi ^ 2 ≠ 10 := by
  have h1 := Real.pi_lt_d2
  have h2 := Real.pi_gt_three
  intro h
  nlinarith

end Hb

theorem c29_true : c29 := by
  intro O A B s hnc _ hs
  have hAB : A ≠ B := by
    intro h; apply hnc; rw [h]; simp [collinear_pair]
  have hOM : dist O (midpoint ℝ A B) ≠ 0 := by
    intro h
    rw [dist_eq_zero, Hb.mid] at h
    subst h
    apply hnc
    rw [collinear_iff_of_mem (p₀ := (1 / 2 : ℝ) • (A + B)) (by simp)]
    refine ⟨A - (1 / 2 : ℝ) • (A + B), ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by rw [vadd_eq_add]; module⟩
    · exact ⟨-1, by rw [vadd_eq_add]; module⟩
  have hAB' : dist A B ≠ 0 := dist_ne_zero.mpr hAB
  have h1 : dist (s • (A - O) + O) (s • (B - O) + O) = s * dist A B := by
    rw [dist_eq_norm, dist_eq_norm,
      show s • (A - O) + O - (s • (B - O) + O) = s • (A - B) by module, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs]
  have h2 : dist O (midpoint ℝ (s • (A - O) + O) (s • (B - O) + O)) = s * dist O (midpoint ℝ A B) := by
    rw [dist_eq_norm, dist_eq_norm, Hb.mid, Hb.mid,
      show O - (1 / 2 : ℝ) • (s • (A - O) + O + (s • (B - O) + O)) = s • (O - (1 / 2 : ℝ) • (A + B)) by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  rw [h1, h2]
  field_simp

theorem c31_true : c31 := by
  intro C A B _ _ a b ha0 hb0 ha hb n
  induction n with
  | zero => simp [ha0, hb0]
  | succ n ih =>
    have h1 := Hb.dbl (ha n).1 (ha n).2
    have h2 := Hb.dbl (hb n).1 (hb n).2
    have key : a (n + 1) - b (n + 1) = (2 : ℝ) • (a n - b n) := by
      have e : a (n + 1) - b (n + 1) = (a (n + 1) - C) - (b (n + 1) - C) := by abel
      rw [e, h1, h2, ← smul_sub]
      congr 1
      abel
    rw [dist_eq_norm, key, norm_smul, ← dist_eq_norm, ih, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    ring

theorem c33_false : ¬ c33 := by
  intro h
  have := (h 1 one_pos).1
  have := Real.pi_gt_three
  linarith

theorem c43_true : c43 := by
  unfold c43
  have := Real.pi_gt_three
  linarith

theorem c47_true : c47 := by
  intro E _
  constructor <;> ring

theorem c48_true : c48 := by
  intro O P Q A B r _ hO hOP hOA _ _ hW hperp
  obtain ⟨t, ⟨ht0, ht1⟩, hMt⟩ := hW
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hMt
  have hMab : (1 / 2 : ℝ) • (A + B) = t • (Q - P) + P := (Hb.mid A B).symm.trans hMt.symm
  have hOpq : O = (1 / 2 : ℝ) • (P + Q) := hO.trans (Hb.mid P Q)
  have e1 : A - O = (1 / 2 : ℝ) • (A - B) + (t - 1 / 2) • (Q - P) := by
    rw [hOpq]
    calc A - (1 / 2 : ℝ) • (P + Q)
        = (1 / 2 : ℝ) • (A - B) + (1 / 2 : ℝ) • (A + B) - (1 / 2 : ℝ) • (P + Q) := by module
      _ = (1 / 2 : ℝ) • (A - B) + (t • (Q - P) + P) - (1 / 2 : ℝ) • (P + Q) := by rw [hMab]
      _ = _ := by module
  have hn1 : ‖A - O‖ ^ 2 = (1 / 4) * ‖A - B‖ ^ 2 + (t - 1 / 2) ^ 2 * ‖Q - P‖ ^ 2 := by
    rw [e1, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hperp, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hu : ‖Q - P‖ = 2 * r := by
    have e : O - P = (1 / 2 : ℝ) • (Q - P) := by rw [hOpq]; module
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hOP
    linarith
  have hOA' : ‖A - O‖ = r := by rw [dist_comm, dist_eq_norm] at hOA; exact hOA
  have hPM : dist P (midpoint ℝ A B) = t * ‖Q - P‖ := by
    rw [dist_eq_norm, ← hMt, show P - (t • (Q - P) + P) = (-t) • (Q - P) by module, norm_smul,
      Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hPQ : dist P Q = ‖Q - P‖ := by rw [dist_eq_norm, norm_sub_rev]
  rw [hOA', hu] at hn1
  rw [hPM, hPQ, hu, dist_eq_norm]
  have hsq : ‖A - B‖ ^ 2 = 4 * (t * (2 * r)) * (2 * r - t * (2 * r)) := by linear_combination (-4) * hn1
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem c49_false : ¬ c49 := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10, h11⟩ := Hb.setup
  have := h 0 Hb.pP Hb.pQ Hb.pA Hb.pB 1 one_pos h1 h2 h3 h4 h5 h7 h8
  rw [h11, h10, h9] at this
  have e : Real.pi = Real.sqrt 10 := by
    rw [show 6 * (1 : ℝ) ^ 2 + 2 ^ 2 = 10 by norm_num] at this
    linarith
  apply Hb.pi_sq_ne
  rw [e, Real.sq_sqrt (by norm_num)]

theorem c50_false : ¬ c50 := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10, h11⟩ := Hb.setup
  have := h 0 Hb.pP Hb.pQ Hb.pA Hb.pB 1 one_pos h1 h2 h3 h4 h5 h7 h8
  rw [h11, h10, h9] at this
  have e := Real.sqrt_eq_one.mp this.symm
  apply Hb.pi_sq_ne
  have : (2 * 1 * (Real.pi / 2)) = Real.pi := by ring
  rw [this] at e
  linarith

end OldestOpen.Listed.r3u49
