import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Listed claims, unit r1u05, half b (Plato, Speusippus)

Conventions:
* Lengths, areas, volumes, times are positive reals; numbers are naturals.
* Plane geometry (`c26`, `c35`, `c40`, `c43`, the square in `c47`) uses `OldestOpen.Euclid.Pt`; a
  "rectilinear figure" is the convex hull of a finite set of points.
* Solids (`c44`-`c47`) are stated in coordinates in space (`Fin 3 → ℝ`, squared distance `d2b`):
  a solid is a list of distinct vertices and a list of distinct faces (each face a list of vertex indices).
* The "nature" (shape) of a right triangle (`c41`) is the ratio of its smaller leg to its larger
  leg; two right triangles are similar exactly when these ratios agree.
* "Among the numbers 1, ..., n" is written `(Finset.range n).filter (fun i => P (i + 1))`.
-/

namespace OldestOpen.Listed.r1u05

open EuclideanGeometry OldestOpen.Euclid

/-- Squared distance in space. -/
def d2b (p q : Fin 3 → ℝ) : ℝ := ∑ i, (p i - q i) ^ 2

/-- A solid with `n` distinct vertices on a sphere and `m` distinct equilateral triangular faces of a
common side, each vertex lying in exactly `k` faces. -/
def RegTriSolidb (n m k : ℕ) : Prop :=
  ∃ (v : Fin n → Fin 3 → ℝ) (F : Fin m → Fin 3 → Fin n) (O : Fin 3 → ℝ) (R s : ℝ), 0 < s ∧
    Function.Injective v ∧
    (∀ i, d2b (v i) O = R) ∧
    Function.Injective (fun f => Finset.univ.image (F f)) ∧
    (∀ f, d2b (v (F f 0)) (v (F f 1)) = s ∧ d2b (v (F f 1)) (v (F f 2)) = s ∧
      d2b (v (F f 0)) (v (F f 2)) = s) ∧
    ∀ i, (Finset.univ.filter (fun f => ∃ j, F f j = i)).card = k

/-- Plato's arithmetic/harmonic intervals: ratios mean/low, mean/mean, high/mean. -/
def r1b (a b : ℚ) : ℚ := (2 * a * b / (a + b)) / a
def r2b (a b : ℚ) : ℚ := ((a + b) / 2) / (2 * a * b / (a + b))
def r3b (a b : ℚ) : ℚ := b / ((a + b) / 2)

section GeomHelp

private lemma dsqB (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

private lemma ext2B {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

private lemma angB (a b c : Pt) :
    ∠ a b c = Real.pi / 2 ↔ (a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1) = 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring_nf

private lemma dist_eqB {x y u v : Pt} (h : dist x y ^ 2 = dist u v ^ 2) : dist x y = dist u v :=
  (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h

private lemma midB (X Y : Pt) :
    (midpoint ℝ X Y) 0 = (X 0 + Y 0) / 2 ∧ (midpoint ℝ X Y) 1 = (X 1 + Y 1) / 2 := by
  rw [midpoint_eq_smul_add]; simp; constructor <;> ring

private lemma mem_triB {X Y Z x : Pt} (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : p + q + r = 1) (h0 : x 0 = p * X 0 + q * Y 0 + r * Z 0)
    (h1 : x 1 = p * X 1 + q * Y 1 + r * Z 1) :
    x ∈ convexHull ℝ ({X, Y, Z} : Set Pt) := by
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ (![p, q, r] : Fin 3 → ℝ) i := by
    intro i _; fin_cases i <;> simpa
  have hw1 : ∑ i, (![p, q, r] : Fin 3 → ℝ) i = 1 := by simp [Fin.sum_univ_three, hs]
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      (![X, Y, Z] : Fin 3 → Pt) i ∈ convexHull ℝ ({X, Y, Z} : Set Pt) := by
    intro i _; apply subset_convexHull; fin_cases i <;> simp
  have hc := (convex_convexHull ℝ ({X, Y, Z} : Set Pt)).sum_mem hw0 hw1 hz
  convert hc using 1
  apply ext2B <;> simp [Fin.sum_univ_three, h0, h1]

private lemma hull3B {A B C x : Pt} (hx : x ∈ convexHull ℝ ({A, B, C} : Set Pt)) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      x 0 = α * A 0 + β * B 0 + γ * C 0 ∧ x 1 = α * A 1 + β * B 1 + γ * C 1 := by
  refine (convexHull_min (t := {x : Pt | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      x 0 = α * A 0 + β * B 0 + γ * C 0 ∧ x 1 = α * A 1 + β * B 1 + γ * C 1}) ?_ ?_) hx
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by norm_num, le_refl _, le_refl _, by norm_num, by ring, by ring⟩
    · exact ⟨0, 1, 0, le_refl _, by norm_num, le_refl _, by norm_num, by ring, by ring⟩
    · exact ⟨0, 0, 1, le_refl _, le_refl _, by norm_num, by norm_num, by ring, by ring⟩
  · intro y hy z hz a b ha hb hab
    obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6⟩ := hy
    obtain ⟨α', β', γ', h1', h2', h3', h4', h5', h6'⟩ := hz
    refine ⟨a * α + b * α', a * β + b * β', a * γ + b * γ', by positivity, by positivity,
      by positivity, by linear_combination a * h4 + b * h4' + hab, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [h5, h5']; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [h6, h6']; ring

private lemma sbtw_extB {A B D : Pt} (h : Sbtw ℝ A B D) : ∃ t : ℝ, 0 < t ∧ D = B + t • (B - A) := by
  obtain ⟨⟨s, ⟨hs0, hs1⟩, hsB⟩, hBA, hBD⟩ := h
  have hs0' : s ≠ 0 := by rintro rfl; apply hBA; rw [← hsB]; simp
  have hs1' : s ≠ 1 := by rintro rfl; apply hBD; rw [← hsB]; simp
  have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0')
  have hs1 : s < 1 := lt_of_le_of_ne hs1 hs1'
  refine ⟨(1 - s) / s, div_pos (by linarith) hspos, ?_⟩
  rw [← hsB]
  apply ext2B <;> simp [AffineMap.lineMap_apply] <;> field_simp <;> ring

private lemma sbtw_mkB {A B : Pt} (hAB : A ≠ B) {t : ℝ} (ht : 0 < t) :
    Sbtw ℝ A B (B + t • (B - A)) := by
  have hAD : A ≠ B + t • (B - A) := by
    intro h; apply hAB
    have h0 := congrArg (fun p : Pt => p 0) h
    have h1 := congrArg (fun p : Pt => p 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
    have k0 : (1 + t) * (A 0 - B 0) = 0 := by linear_combination h0
    have k1 : (1 + t) * (A 1 - B 1) = 0 := by linear_combination h1
    have ht' : (1 + t) ≠ 0 := by linarith
    apply ext2B
    · have := (mul_eq_zero.1 k0).resolve_left ht'; linarith
    · have := (mul_eq_zero.1 k1).resolve_left ht'; linarith
  have key : AffineMap.lineMap A (B + t • (B - A)) (1 / (1 + t)) = B := by
    have ht' : (1 + t) ≠ 0 := by linarith
    apply ext2B <;> simp [AffineMap.lineMap_apply] <;> field_simp <;> ring
  have h : Sbtw ℝ A (AffineMap.lineMap A (B + t • (B - A)) (1 / (1 + t))) (B + t • (B - A)) :=
    sbtw_lineMap_iff.2 ⟨hAD, by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  rwa [key] at h

end GeomHelp

/-- `plato-other-dialogues-mathematical-passages-pol-266ab` (Statesman 266a-b): the diagonal of the
square of side one foot is "in power two feet", and the diagonal of the square on that diagonal is
"in power four feet". Stated geometrically: in a right isosceles triangle with legs 1 the square on
the hypotenuse is 2; with legs the square root of 2 it is 4. -/
def c26 : Prop :=
  (∀ A B C : Pt, dist A B = 1 → dist B C = 1 → ∠ A B C = Real.pi / 2 → dist A C ^ 2 = 2) ∧
  (∀ A C E : Pt, dist A C ^ 2 = 2 → dist C E = dist A C → ∠ A C E = Real.pi / 2 → dist A E ^ 2 = 4)

theorem c26_true : c26 := by
  refine ⟨fun A B C h1 h2 h3 => ?_, fun A C E h1 h2 h3 => ?_⟩
  · have := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h3
    rw [dist_comm C B, h1, h2] at this; nlinarith
  · have := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C E).2 h3
    rw [dist_comm E C, h2] at this; nlinarith

/-- `plato-other-dialogues-mathematical-passages-prm-143d` (Parmenides 143d-e): "by the addition of
any one to any pair the total becomes three; three is odd and two is even; two is twice one and
three thrice one; so there are twice two, thrice three, twice three and thrice two." -/
def c27 : Prop :=
  2 + 1 = 3 ∧ Odd 3 ∧ Even 2 ∧ 2 = 2 * 1 ∧ 3 = 3 * 1 ∧ 2 * 2 = 4 ∧ 3 * 3 = 9 ∧ 2 * 3 = 3 * 2

theorem c27_true : c27 := by unfold c27; decide

/-- `plato-other-dialogues-mathematical-passages-prm-154b` (Parmenides 154b): "the addition of
equals to unequals, whether in time or anything else, makes the difference always equal to that
which existed at first." Magnitudes are positive reals. -/
def c28 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ≠ b → (a + c) - (b + c) = a - b

theorem c28_true : c28 := by intro a b c _ _ _ _; ring

/-- `plato-other-dialogues-mathematical-passages-prm-154d` (Parmenides 154d): "if we add an equal to
a greater and to a less time, the greater differs from the less by a smaller fraction." -/
def c29 : Prop := ∀ a b c : ℝ, 0 < b → b < a → 0 < c → (a + c) / (b + c) < a / b

theorem c29_true : c29 := by
  intro a b c hb hab hc
  have h : a / b - (a + c) / (b + c) = c * (a - b) / (b * (b + c)) := by
    field_simp; ring
  have : 0 < c * (a - b) / (b * (b + c)) := by
    apply div_pos (mul_pos hc (by linarith)) (mul_pos hb (by linarith))
  linarith

private lemma count_b (n : ℕ) :
    ((Finset.range n).filter (fun i => Odd (i + 1))).card = (n + 1) / 2 ∧
      ((Finset.range n).filter (fun i => Even (i + 1))).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.odd_iff, Nat.even_iff] at ih ⊢
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    split_ifs with ha hb hb <;>
      (try simp only [Finset.card_insert_of_notMem, Finset.mem_filter, Finset.mem_range, lt_irrefl,
        false_and, not_false_eq_true]) <;> omega

/-- `plato-other-dialogues-mathematical-passages-phd-104ab` (Phaedo 104a-b): "the number three and
the number five and half of numbers in general are odd; two and four and all the other series of
numbers are even." Half: among the numbers 1, ..., 2n exactly n are odd. -/
def c30 : Prop :=
  Odd 3 ∧ Odd 5 ∧ Even 2 ∧ Even 4 ∧ (∀ n : ℕ, ¬ Odd n → Even n) ∧
    ∀ n : ℕ, ((Finset.range (2 * n)).filter (fun i => Odd (i + 1))).card = n

theorem c30_true : c30 := by
  refine ⟨by decide, by decide, by decide, by decide, fun n h => Nat.not_odd_iff_even.mp h, ?_⟩
  intro n
  rw [(count_b (2 * n)).1]; omega

/-- `plato-other-dialogues-mathematical-passages-phd-104e` (Phaedo 104c-e): "the number three will
endure destruction rather than become even while remaining three; three has no part in the even." -/
def c31 : Prop := ¬ Even 3

theorem c31_true : c31 := by unfold c31; decide

/-- `plato-other-dialogues-mathematical-passages-phd-105a` (Phaedo 105a): "the number five will not
admit the even, nor will ten, the double of five, admit the odd." -/
def c32 : Prop := ¬ Even 5 ∧ 10 = 2 * 5 ∧ ¬ Odd 10

theorem c32_true : c32 := by unfold c32; decide

/-- `plato-other-dialogues-mathematical-passages-phd-105b` (Phaedo 105b): "one-and-a-half and other
mixed fractions, and one-third and other simple fractions, reject the idea of the whole."
A fraction `n + p/q` with `0 < p < q` is not a whole number. -/
def c33 : Prop := ∀ n p q : ℕ, 0 < p → p < q → ¬ ∃ z : ℤ, (z : ℚ) = n + p / q

theorem c33_true : c33 := by
  rintro n p q hp hpq ⟨z, hz⟩
  have hq : (0 : ℚ) < q := by exact_mod_cast (lt_trans hp hpq)
  have h0 : (0 : ℚ) < p / q := div_pos (by exact_mod_cast hp) hq
  have h1 : (p : ℚ) / q < 1 := (div_lt_one hq).2 (by exact_mod_cast hpq)
  have e : ((z - n : ℤ) : ℚ) = p / q := by push_cast; linarith
  have a0 : (0 : ℤ) < z - n := by exact_mod_cast (e ▸ h0)
  have a1 : z - n < (1 : ℤ) := by exact_mod_cast (e ▸ h1)
  omega

/-- `plato-mathematical-testimonia-triples-rule` (Proclus, In Eucl. 428.21-429.2): "the Platonic
method starts from even numbers: taking the given even number it sets it as one of the sides about
the right angle, halves it and squares the half; adding a unit to the square it makes the
hypotenuse, subtracting a unit from the square it makes the other side about the right angle."
For the even number `2m`: `(2m)² + (m² - 1)² = (m² + 1)²` (the Pythagorean relation of the rule;
for `2m = 2` the other side is 0, a degenerate case the rule's known content does not exclude). -/
def c34 : Prop := ∀ m : ℕ, 0 < m → (2 * m) ^ 2 + (m ^ 2 - 1) ^ 2 = (m ^ 2 + 1) ^ 2

theorem c34_true : c34 := by
  intro m hm
  obtain ⟨k, hk⟩ : ∃ k, m ^ 2 = k + 1 := ⟨m ^ 2 - 1, by have := Nat.one_le_pow 2 m hm; omega⟩
  rw [hk, Nat.add_sub_cancel, mul_pow, hk]
  ring

/-- `plato-mathematical-testimonia-two-means` (Eutocius, In Archim. De sphaera II): Plato's two
means. Given lines `AB`, `BΓ` at right angles, produced beyond `B` to `Δ`, `E`, the instrument finds
`Δ`, `E` with the angles `ΓΔE` and `ΔEA` right; then "as ΓB is to BΔ, so is ΔB to BE and EB to BA".
Stated (mechanical construction): such `Δ`, `E` exist, and for any such the proportion holds. -/
def c35 : Prop :=
  ∀ A B Γ : Pt, A ≠ B → Γ ≠ B → ∠ A B Γ = Real.pi / 2 →
    (∃ Δ E : Pt, Sbtw ℝ A B Δ ∧ Sbtw ℝ Γ B E ∧ ∠ Γ Δ E = Real.pi / 2 ∧ ∠ Δ E A = Real.pi / 2) ∧
    ∀ Δ E : Pt, Sbtw ℝ A B Δ → Sbtw ℝ Γ B E → ∠ Γ Δ E = Real.pi / 2 → ∠ Δ E A = Real.pi / 2 →
      dist Γ B / dist B Δ = dist Δ B / dist B E ∧ dist Δ B / dist B E = dist E B / dist B A

theorem c35_true : c35 := by
  intro A B Γ hAB hΓB hang
  rw [angB] at hang
  have ha2 := dsqB B A
  have hc2 := dsqB Γ B
  have ha : 0 < dist B A := dist_pos.2 (Ne.symm hAB)
  have hc : 0 < dist Γ B := dist_pos.2 hΓB
  have hdist : ∀ (X : Pt) (s : ℝ) (Y : Pt), 0 ≤ s → dist X (X + s • (X - Y)) = s * dist X Y := by
    intro X s Y hs
    rw [dist_eq_norm, dist_eq_norm, show X - (X + s • (X - Y)) = -(s • (X - Y)) by abel, norm_neg,
      norm_smul, Real.norm_of_nonneg hs]
  constructor
  · set a := dist B A with ha_def
    set c := dist Γ B with hc_def
    set k : ℝ := (a / c) ^ (((3 : ℕ) : ℝ)⁻¹) with hk
    have hk0 : 0 < k := by positivity
    have hk3 : k ^ 3 = a / c := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
    have hak : a = k ^ 3 * c := by rw [hk3]; field_simp
    set m := k⁻¹ with hm
    have hkm : k * m = 1 := mul_inv_cancel₀ hk0.ne'
    have hm0 : 0 < m := inv_pos.2 hk0
    refine ⟨B + (m ^ 2) • (B - A), B + (k ^ 2) • (B - Γ), sbtw_mkB hAB (by positivity),
      sbtw_mkB hΓB (by positivity), ?_, ?_⟩
    · rw [angB]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination (m ^ 2 - m ^ 2 * k ^ 2) * hang - (m ^ 2) ^ 2 * ha2 + k ^ 2 * hc2 +
        m ^ 4 * (a + k ^ 3 * c) * hak +
        k ^ 2 * c ^ 2 * ((k * m) ^ 3 + (k * m) ^ 2 + k * m + 1) * hkm
    · rw [angB]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination (k ^ 2 - m ^ 2 * k ^ 2) * hang - (k ^ 2) ^ 2 * hc2 + m ^ 2 * ha2 -
        m ^ 2 * (a + k ^ 3 * c) * hak - k ^ 4 * c ^ 2 * (k * m + 1) * hkm
  · intro Δ E h1 h2 h3 h4
    obtain ⟨t, ht, rfl⟩ := sbtw_extB h1
    obtain ⟨u, hu, rfl⟩ := sbtw_extB h2
    rw [angB] at h3 h4
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h3 h4
    have E1 : t ^ 2 * dist B A ^ 2 = u * dist Γ B ^ 2 := by
      rw [ha2, hc2]; linear_combination h3 - (t - t * u) * hang
    have E2 : t * dist B A ^ 2 = u ^ 2 * dist Γ B ^ 2 := by
      rw [ha2, hc2]; linear_combination -h4 + (u - t * u) * hang
    rw [dist_comm (B + t • (B - A)) B, dist_comm (B + u • (B - Γ)) B, hdist B t A ht.le,
      hdist B u Γ hu.le, dist_comm B Γ]
    have hta : 0 < t * dist B A := by positivity
    have huc : 0 < u * dist Γ B := by positivity
    constructor
    · rw [div_eq_div_iff hta.ne' huc.ne']; linear_combination -E1
    · rw [div_eq_div_iff huc.ne' ha.ne']; linear_combination E2

/-- `plato-timaeus-mathematical-passages-32a` (Timaeus 32a): "whenever of three numbers or masses or
powers the middle is such that as the first is to it, so is it to the last, and again as the last is
to the middle, so is the middle to the first, ..." -/
def c36 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a / b = b / c → c / b = b / a

theorem c36_true : c36 := by
  intro a b c ha hb hc h
  rw [div_eq_div_iff hb.ne' hc.ne'] at h
  rw [div_eq_div_iff hb.ne' ha.ne']
  linarith

/-- `plato-timaeus-mathematical-passages-32b` (Timaeus 32a-b): "if it had to be a plane with no
depth, one mean would suffice to bind itself and its companions; but solids are never joined by one
mean, always by two." Read with plane numbers as squares and solid numbers as cubes (Elements
VIII.11-12): between two squares there is one mean proportional; between two cubes there are two;
and between two cubes there is never a single mean proportional. -/
def c37 : Prop :=
  (∀ m n : ℕ, 0 < m → 0 < n → ∃ x, x * x = m ^ 2 * n ^ 2) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → ∃ x y, x * x = m ^ 3 * y ∧ y * y = x * n ^ 3) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → ¬ ∃ x, x * x = m ^ 3 * n ^ 3)

theorem c37_false : ¬ c37 := by
  rintro ⟨-, -, h⟩
  exact h 1 4 (by decide) (by decide) ⟨8, by norm_num⟩

/-- `plato-timaeus-mathematical-passages-36a-c` (Timaeus 36a): "he filled up the double and triple
intervals ... so that in each interval there were two means, the one exceeding and exceeded by the
same part of the extremes, the other exceeding and exceeded by an equal number." The terms are
portions (magnitudes), so positive reals. -/
def c38 : Prop :=
  ∀ a : ℝ, 0 < a → ∀ k : ℝ, (k = 2 ∨ k = 3) →
    ∃ h m : ℝ, a < h ∧ h < k * a ∧ (h - a) / a = (k * a - h) / (k * a) ∧
      a < m ∧ m < k * a ∧ m - a = k * a - m

theorem c38_true : c38 := by
  intro a ha k hk
  have hk1 : 1 < k := by rcases hk with rfl | rfl <;> norm_num
  have hb0 : 0 < k * a := by positivity
  have hab : a < k * a := by nlinarith
  refine ⟨2 * a * (k * a) / (a + k * a), (a + k * a) / 2, ?_, ?_, ?_, by linarith, by linarith,
    by ring⟩
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith
  · field_simp; ring

/-- `plato-timaeus-mathematical-passages-36a-r` (Timaeus 36a-b): "from these bonds there arose, in the
former intervals, intervals of one-and-a-half (3:2), of one-and-a-third (4:3) and of one-and-an-eighth
(9:8)." The ratios between successive terms `a, h, m, b` (with `h`, `m` the harmonic and arithmetic
means) of the double and the triple interval are exactly `3:2`, `4:3`, `9:8`. -/
def c39 : Prop :=
  ∀ a : ℚ, 0 < a →
    ({r1b a (2 * a), r2b a (2 * a), r3b a (2 * a), r1b a (3 * a), r2b a (3 * a), r3b a (3 * a)} :
      Set ℚ) = {3 / 2, 4 / 3, 9 / 8}

theorem c39_true : c39 := by
  intro a ha
  have h0 : a ≠ 0 := ha.ne'
  have e1 : r1b a (2 * a) = 4 / 3 := by unfold r1b; field_simp; ring
  have e2 : r2b a (2 * a) = 9 / 8 := by unfold r2b; field_simp; ring
  have e3 : r3b a (2 * a) = 4 / 3 := by unfold r3b; field_simp; ring
  have e4 : r1b a (3 * a) = 3 / 2 := by unfold r1b; field_simp; ring
  have e5 : r2b a (3 * a) = 4 / 3 := by unfold r2b; field_simp; ring
  have e6 : r3b a (3 * a) = 3 / 2 := by unfold r3b; field_simp; ring
  rw [e1, e2, e3, e4, e5, e6]
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- `plato-timaeus-mathematical-passages-53c` (Timaeus 53c-d): "the straight plane base is composed of
triangles; all triangles derive from two triangles, each having one right angle and the others
acute." Stated: every rectilinear figure (convex hull of finitely many points) is a union of
triangles on its points, and every triangle is divided by a point on a side into two right
triangles. -/
def c40 : Prop :=
  (∀ P : Finset Pt, ∃ T : Finset (Pt × Pt × Pt),
      convexHull ℝ (P : Set Pt) = ⋃ t ∈ T, convexHull ℝ ({t.1, t.2.1, t.2.2} : Set Pt)) ∧
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∃ D : Pt,
    (Sbtw ℝ B D C ∧ ∠ A D B = Real.pi / 2) ∨ (Sbtw ℝ A D C ∧ ∠ B D A = Real.pi / 2) ∨
    (Sbtw ℝ A D B ∧ ∠ C D A = Real.pi / 2)

theorem c40_true : c40 := by
  classical
  refine ⟨fun P => ⟨P ×ˢ P ×ˢ P, ?_⟩, fun A B C h => ?_⟩
  · apply Set.Subset.antisymm
    · intro x hx
      rw [convexHull_eq_union] at hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨t, htP, hai, hxt⟩ := hx
      have hcard : t.card ≤ 3 := by
        have h1 := hai.card_le_finrank_succ
        have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → Pt)))
        rw [Fintype.card_coe] at h1
        rw [finrank_euclideanSpace_fin] at h2
        omega
      obtain ⟨a, b, c, ha, hb, hc, hsub⟩ :
          ∃ a b c, a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ (t : Set Pt) ⊆ {a, b, c} := by
        interval_cases h : t.card
        · rw [Finset.card_eq_zero] at h; subst h; simp at hxt
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
          have ha : a ∈ P := htP (by simp)
          exact ⟨a, a, a, ha, ha, ha, by simp⟩
        · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
          exact ⟨a, b, b, htP (by simp), htP (by simp), htP (by simp), by simp⟩
        · obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.1 h
          exact ⟨a, b, c, htP (by simp), htP (by simp), htP (by simp), by simp⟩
      exact Set.mem_iUnion₂.2 ⟨(a, b, c), Finset.mem_product.2 ⟨ha, Finset.mem_product.2 ⟨hb, hc⟩⟩,
        convexHull_mono hsub hxt⟩
    · refine Set.iUnion₂_subset fun t ht => convexHull_min ?_ (convex_convexHull ℝ _)
      simp only [Finset.mem_product] at ht
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (Finset.mem_coe.2 ht.1)
      · exact subset_convexHull ℝ _ (Finset.mem_coe.2 ht.2.1)
      · exact subset_convexHull ℝ _ (Finset.mem_coe.2 ht.2.2)
  · have hAB : A ≠ B := by simpa using h.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    have hAC : A ≠ C := by simpa using h.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
    have hBC : B ≠ C := by simpa using h.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
    have nAB : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
      rw [← dsqB]; exact pow_pos (dist_pos.2 hAB.symm) 2
    have nAC : 0 < (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by
      rw [← dsqB]; exact pow_pos (dist_pos.2 hAC.symm) 2
    have nBC : 0 < (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 := by
      rw [← dsqB]; exact pow_pos (dist_pos.2 hBC.symm) 2
    obtain ⟨p, hp⟩ : ∃ p, p = (A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = (A 0 - C 0) * (B 0 - C 0) + (A 1 - C 1) * (B 1 - C 1) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) := ⟨_, rfl⟩
    have hpq : p + q = (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 := by rw [hp, hq]; ring
    have hpr : p + r = (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by rw [hp, hr]; ring
    have hqr : q + r = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by rw [hq, hr]; ring
    by_cases hp0 : 0 < p
    · by_cases hq0 : 0 < q
      · -- foot from A on BC
        obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = p / ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) := ⟨_, rfl⟩
        have hτN : τ * ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) = p := by rw [hτ]; exact div_mul_cancel₀ _ nBC.ne'
        refine ⟨AffineMap.lineMap B C τ, Or.inl ⟨sbtw_lineMap_iff.2 ⟨hBC, by rw [hτ]; exact div_pos hp0 nBC,
          by rw [hτ, div_lt_one nBC]; linarith⟩, ?_⟩⟩
        rw [angB]
        simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination τ * hτN + τ * hp
      · -- angle at C not acute: foot from C on AB
        have hr0 : 0 < r := by linarith
        obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = r / ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) := ⟨_, rfl⟩
        have hτN : τ * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) = r := by rw [hτ]; exact div_mul_cancel₀ _ nAB.ne'
        refine ⟨AffineMap.lineMap A B τ, Or.inr (Or.inr ⟨sbtw_lineMap_iff.2 ⟨hAB, by rw [hτ]; exact div_pos hr0 nAB,
          by rw [hτ, div_lt_one nAB]; linarith⟩, ?_⟩)⟩
        rw [angB]
        simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination τ * hτN + τ * hr
    · -- angle at B not acute: foot from B on AC
      have hq0 : 0 < q := by linarith
      have hr0 : 0 < r := by linarith
      obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = r / ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) := ⟨_, rfl⟩
      have hτN : τ * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) = r := by rw [hτ]; exact div_mul_cancel₀ _ nAC.ne'
      refine ⟨AffineMap.lineMap A C τ, Or.inr (Or.inl ⟨sbtw_lineMap_iff.2 ⟨hAC, by rw [hτ]; exact div_pos hr0 nAC,
        by rw [hτ, div_lt_one nAC]; linarith⟩, ?_⟩)⟩
      rw [angB]
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination τ * hτN + τ * hr

/-- `plato-timaeus-mathematical-passages-54a` (Timaeus 54a): "of the two triangles the isosceles has
received one nature, the oblong (scalene) infinitely many." -/
def c41 : Prop :=
  {r : ℝ | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a = b ∧ r = min a b / max a b}.ncard = 1 ∧
    {r : ℝ | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ r = min a b / max a b}.Infinite

theorem c41_true : c41 := by
  constructor
  · have : {r : ℝ | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a = b ∧ r = min a b / max a b} = {1} := by
      ext r
      simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, b, ha, -, rfl, rfl⟩; simp [ha.ne']
      · rintro rfl; exact ⟨1, 1, by norm_num, by norm_num, rfl, by norm_num⟩
    rw [this, Set.ncard_singleton]
  · apply Set.Infinite.mono _ (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num))
    rintro r ⟨h0, h1⟩
    exact ⟨r, 1, h0, by norm_num, h1.ne, by rw [min_eq_left h1.le, max_eq_right h1.le, div_one]⟩

/-- `plato-timaeus-mathematical-passages-54b` (Timaeus 54a-b): the chosen scalene triangle is "the one
from which the equilateral triangle is composed", "having the greater side always triple in square
of the lesser". The half-equilateral right triangle (hypotenuse twice the lesser leg) has its
greater leg's square three times the lesser leg's square. -/
def c42 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → a ^ 2 + b ^ 2 = c ^ 2 → c = 2 * a → b ^ 2 = 3 * a ^ 2

theorem c42_true : c42 := by
  intro a b c _ _ h hc
  subst hc; linarith

private lemma centroid_auxB (a0 a1 b0 b1 c0 c1 o0 o1 : ℝ)
    (q1 : (a0 - b0) ^ 2 + (a1 - b1) ^ 2 = (b0 - c0) ^ 2 + (b1 - c1) ^ 2)
    (q2 : (b0 - c0) ^ 2 + (b1 - c1) ^ 2 = (c0 - a0) ^ 2 + (c1 - a1) ^ 2)
    (q3 : (o0 - a0) ^ 2 + (o1 - a1) ^ 2 = (o0 - b0) ^ 2 + (o1 - b1) ^ 2)
    (q4 : (o0 - b0) ^ 2 + (o1 - b1) ^ 2 = (o0 - c0) ^ 2 + (o1 - c1) ^ 2)
    (hS : 0 < (a0 - b0) ^ 2 + (a1 - b1) ^ 2) :
    o0 = (a0 + b0 + c0) / 3 ∧ o1 = (a1 + b1 + c1) / 3 := by
  have L1 : (o0 - (a0 + b0 + c0) / 3) * (b0 - a0) + (o1 - (a1 + b1 + c1) / 3) * (b1 - a1) = 0 := by
    linear_combination (1 / 2) * q3 + (1 / 6) * q2
  have L2 : (o0 - (a0 + b0 + c0) / 3) * (c0 - b0) + (o1 - (a1 + b1 + c1) / 3) * (c1 - b1) = 0 := by
    linear_combination (1 / 2) * q4 - (1 / 6) * (q1 + q2)
  have hD : ((b0 - a0) * (c1 - b1) - (b1 - a1) * (c0 - b0)) ^ 2 =
      3 / 4 * ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) ^ 2 := by
    linear_combination (-((a0 - b0) ^ 2 + (a1 - b1) ^ 2)) * q1 -
      (((a0 - b0) ^ 2 + (a1 - b1) ^ 2) / 2 -
        ((b0 - a0) * (c0 - b0) + (b1 - a1) * (c1 - b1))) / 2 * q2
  have hD0 : (b0 - a0) * (c1 - b1) - (b1 - a1) * (c0 - b0) ≠ 0 := by
    intro h0; rw [h0] at hD; nlinarith
  have hx : (o0 - (a0 + b0 + c0) / 3) * ((b0 - a0) * (c1 - b1) - (b1 - a1) * (c0 - b0)) = 0 := by
    linear_combination (c1 - b1) * L1 - (b1 - a1) * L2
  have hy : (o1 - (a1 + b1 + c1) / 3) * ((b0 - a0) * (c1 - b1) - (b1 - a1) * (c0 - b0)) = 0 := by
    linear_combination (b0 - a0) * L2 - (c0 - b0) * L1
  constructor
  · have := (mul_eq_zero.1 hx).resolve_right hD0; linarith
  · have := (mul_eq_zero.1 hy).resolve_right hD0; linarith

private lemma half_auxB (x0 x1 y0 y1 z0 z1 : ℝ)
    (q1 : (x0 - y0) ^ 2 + (x1 - y1) ^ 2 = (y0 - z0) ^ 2 + (y1 - z1) ^ 2)
    (q2 : (y0 - z0) ^ 2 + (y1 - z1) ^ 2 = (z0 - x0) ^ 2 + (z1 - x1) ^ 2) :
    ((x0 + y0 + z0) / 3 - (x0 + y0) / 2) * (x0 - (x0 + y0) / 2) +
      ((x1 + y1 + z1) / 3 - (x1 + y1) / 2) * (x1 - (x1 + y1) / 2) = 0 ∧
    ((x0 + y0 + z0) / 3 - x0) ^ 2 + ((x1 + y1 + z1) / 3 - x1) ^ 2 =
      4 * (((x0 + y0 + z0) / 3 - (x0 + y0) / 2) ^ 2 + ((x1 + y1 + z1) / 3 - (x1 + y1) / 2) ^ 2) := by
  constructor
  · linear_combination (1 / 12) * q2
  · linear_combination (1 / 3) * q1

/-- `plato-timaeus-mathematical-passages-54e` (Timaeus 54d-e): "its element is the triangle having the
hypotenuse twice the lesser side in length; when two such are put together along the diagonal, and
this is done three times, the diagonals and the short sides resting on one point as centre, one
equilateral triangle arises from six of them." In an equilateral triangle with centre `O`, the six
triangles cut off by the lines from the centre to the vertices and to the midpoints of the sides are
right-angled at the midpoints with hypotenuse twice the lesser side, and together they make up the
triangle. -/
def c43 : Prop :=
  ∀ A B C O : Pt, 0 < dist A B → dist A B = dist B C → dist B C = dist C A →
    dist O A = dist O B → dist O B = dist O C →
    let half : Pt → Pt → Prop := fun M V => ∠ O M V = Real.pi / 2 ∧ dist O V = 2 * dist O M
    let Mab := midpoint ℝ A B
    let Mbc := midpoint ℝ B C
    let Mca := midpoint ℝ C A
    half Mab A ∧ half Mab B ∧ half Mbc B ∧ half Mbc C ∧ half Mca C ∧ half Mca A ∧
    convexHull ℝ {A, B, C} =
      convexHull ℝ {O, Mab, A} ∪ convexHull ℝ {O, Mab, B} ∪ convexHull ℝ {O, Mbc, B} ∪
      convexHull ℝ {O, Mbc, C} ∪ convexHull ℝ {O, Mca, C} ∪ convexHull ℝ {O, Mca, A}

theorem c43_true : c43 := by
  intro A B C O h0 h1 h2 h3 h4 half Mab Mbc Mca
  have q1 : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2 := by
    rw [← dsqB, ← dsqB, h1]
  have q2 : (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by
    rw [← dsqB, ← dsqB, h2]
  have q3 : (O 0 - A 0) ^ 2 + (O 1 - A 1) ^ 2 = (O 0 - B 0) ^ 2 + (O 1 - B 1) ^ 2 := by
    rw [← dsqB, ← dsqB, h3]
  have q4 : (O 0 - B 0) ^ 2 + (O 1 - B 1) ^ 2 = (O 0 - C 0) ^ 2 + (O 1 - C 1) ^ 2 := by
    rw [← dsqB, ← dsqB, h4]
  have hS : 0 < (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by rw [← dsqB]; positivity
  obtain ⟨hG0, hG1⟩ := centroid_auxB _ _ _ _ _ _ _ _ q1 q2 q3 q4 hS
  obtain ⟨mab0, mab1⟩ := midB A B
  obtain ⟨mbc0, mbc1⟩ := midB B C
  obtain ⟨mca0, mca1⟩ := midB C A
  have halfP : ∀ X Y Z M : Pt,
      (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 = (Y 0 - Z 0) ^ 2 + (Y 1 - Z 1) ^ 2 →
      (Y 0 - Z 0) ^ 2 + (Y 1 - Z 1) ^ 2 = (Z 0 - X 0) ^ 2 + (Z 1 - X 1) ^ 2 →
      M 0 = (X 0 + Y 0) / 2 → M 1 = (X 1 + Y 1) / 2 →
      O 0 = (X 0 + Y 0 + Z 0) / 3 → O 1 = (X 1 + Y 1 + Z 1) / 3 →
      ∠ O M X = Real.pi / 2 ∧ dist O X = 2 * dist O M := by
    intro X Y Z M e1 e2 hM0 hM1 hO0 hO1
    obtain ⟨k1, k2⟩ := half_auxB (X 0) (X 1) (Y 0) (Y 1) (Z 0) (Z 1) e1 e2
    constructor
    · rw [angB, hM0, hM1, hO0, hO1]; linear_combination k1
    · have : dist O X ^ 2 = (2 * dist O M) ^ 2 := by
        rw [mul_pow, dsqB, dsqB, hM0, hM1, hO0, hO1]; linear_combination k2
      exact (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 this
  refine ⟨halfP A B C Mab q1 q2 mab0 mab1 hG0 hG1,
    halfP B A C Mab (by linear_combination q1 + q2) (by linear_combination -q2)
      (by rw [mab0]; ring) (by rw [mab1]; ring) (by rw [hG0]; ring) (by rw [hG1]; ring),
    halfP B C A Mbc (by linear_combination q2) (by linear_combination -q1 - q2) mbc0 mbc1
      (by rw [hG0]; ring) (by rw [hG1]; ring),
    halfP C B A Mbc (by linear_combination -q1) (by linear_combination q1 + q2)
      (by rw [mbc0]; ring) (by rw [mbc1]; ring) (by rw [hG0]; ring) (by rw [hG1]; ring),
    halfP C A B Mca (by linear_combination -q1 - q2) (by linear_combination q1) mca0 mca1
      (by rw [hG0]; ring) (by rw [hG1]; ring),
    halfP A C B Mca (by linear_combination -q2) (by linear_combination -q1)
      (by rw [mca0]; ring) (by rw [mca1]; ring) (by rw [hG0]; ring) (by rw [hG1]; ring), ?_⟩
  have hsub : ∀ {X Y Z : Pt}, X ∈ convexHull ℝ ({A, B, C} : Set Pt) →
      Y ∈ convexHull ℝ ({A, B, C} : Set Pt) → Z ∈ convexHull ℝ ({A, B, C} : Set Pt) →
      convexHull ℝ {X, Y, Z} ⊆ convexHull ℝ ({A, B, C} : Set Pt) := by
    intro X Y Z hX hY hZ
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hO : O ∈ convexHull ℝ ({A, B, C} : Set Pt) :=
    mem_triB (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hG0]; ring) (by rw [hG1]; ring)
  have hMab : Mab ∈ convexHull ℝ ({A, B, C} : Set Pt) :=
    mem_triB (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (le_refl _) (by norm_num)
      (by rw [mab0]; ring) (by rw [mab1]; ring)
  have hMbc : Mbc ∈ convexHull ℝ ({A, B, C} : Set Pt) :=
    mem_triB 0 (1 / 2) (1 / 2) (le_refl _) (by norm_num) (by norm_num) (by norm_num)
      (by rw [mbc0]; ring) (by rw [mbc1]; ring)
  have hMca : Mca ∈ convexHull ℝ ({A, B, C} : Set Pt) :=
    mem_triB (1 / 2) 0 (1 / 2) (by norm_num) (le_refl _) (by norm_num) (by norm_num)
      (by rw [mca0]; ring) (by rw [mca1]; ring)
  have hA : A ∈ convexHull ℝ ({A, B, C} : Set Pt) := subset_convexHull ℝ _ (by simp)
  have hB : B ∈ convexHull ℝ ({A, B, C} : Set Pt) := subset_convexHull ℝ _ (by simp)
  have hC : C ∈ convexHull ℝ ({A, B, C} : Set Pt) := subset_convexHull ℝ _ (by simp)
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨α, β, γ, hα, hβ, hγ, hs, hx0, hx1⟩ := hull3B hx
    simp only [Set.mem_union]
    rcases le_total β α with k1 | k1 <;> rcases le_total γ β with k2 | k2 <;>
      rcases le_total γ α with k3 | k3
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_triB (3 * γ) (2 * (β - γ)) (α - β)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [hx0, hG0, mab0]; ring) (by rw [hx1, hG1, mab1]; ring))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_triB (3 * γ) (2 * (β - γ)) (α - β)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [hx0, hG0, mab0]; ring) (by rw [hx1, hG1, mab1]; ring))))))
    · exact Or.inr (mem_triB (3 * β) (2 * (γ - β)) (α - γ)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [hx0, hG0, mca0]; ring) (by rw [hx1, hG1, mca1]; ring))
    · exact Or.inl (Or.inr (mem_triB (3 * β) (2 * (α - β)) (γ - α)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [hx0, hG0, mca0]; ring) (by rw [hx1, hG1, mca1]; ring)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_triB (3 * γ) (2 * (α - γ)) (β - α)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [hx0, hG0, mab0]; ring) (by rw [hx1, hG1, mab1]; ring))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_triB (3 * α) (2 * (γ - α)) (β - γ)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [hx0, hG0, mbc0]; ring) (by rw [hx1, hG1, mbc1]; ring)))))
    · exact Or.inl (Or.inl (Or.inr (mem_triB (3 * α) (2 * (β - α)) (γ - β)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [hx0, hG0, mbc0]; ring) (by rw [hx1, hG1, mbc1]; ring))))
    · exact Or.inl (Or.inl (Or.inr (mem_triB (3 * α) (2 * (β - α)) (γ - β)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by rw [hx0, hG0, mbc0]; ring) (by rw [hx1, hG1, mbc1]; ring))))
  · exact Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset
      (Set.union_subset (hsub hO hMab hA) (hsub hO hMab hB)) (hsub hO hMbc hB)) (hsub hO hMbc hC))
      (hsub hO hMca hC)) (hsub hO hMca hA)

/-- `plato-timaeus-mathematical-passages-55a-1` (Timaeus 54e-55a): "four equilateral triangles put
together, three plane angles to each solid angle, making one solid angle next after the most obtuse
of plane angles; four such solid angles make the first solid form, dividing the whole sphere in
which it is inscribed into equal and similar parts." The three plane angles at a vertex (each a
third of two right angles) make up two right angles; and a solid with 4 distinct vertices on a
sphere and 4 equilateral faces, 3 faces at each vertex. -/
def c44 : Prop := 3 * (Real.pi / 3) = Real.pi ∧ RegTriSolidb 4 4 3

theorem c44_true : c44 := by
  refine ⟨by ring, ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]],
    ![![0, 1, 2], ![0, 1, 3], ![0, 2, 3], ![1, 2, 3]], 0, 3, 8, by norm_num, ?_, ?_, by decide, ?_,
    by decide⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso; have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
       simp at h0 h1 h2 <;> linarith)
  · intro i; fin_cases i <;> simp [d2b, Fin.sum_univ_three] <;> norm_num
  · intro f; fin_cases f <;> simp [d2b, Fin.sum_univ_three] <;> norm_num

/-- `plato-timaeus-mathematical-passages-55a-2` (Timaeus 55a): "the second is made of the same
triangles, eight equilateral triangles combined into one solid angle out of four plane angles;
when six such are produced, the second body is complete." -/
def c45 : Prop := RegTriSolidb 6 8 4

theorem c45_true : c45 := by
  refine ⟨![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]],
    ![![0, 2, 4], ![0, 2, 5], ![0, 3, 4], ![0, 3, 5], ![1, 2, 4], ![1, 2, 5], ![1, 3, 4],
      ![1, 3, 5]], 0, 1, 2, by norm_num, ?_, ?_, by decide, ?_, by decide⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso; have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
       simp at h0 h1 h2 <;> linarith)
  · intro i; fin_cases i <;> simp [d2b, Fin.sum_univ_three]
  · intro f; fin_cases f <;> simp [d2b, Fin.sum_univ_three] <;> norm_num

/-- `plato-timaeus-mathematical-passages-55b-1` (Timaeus 55a-b): "the third is made of twice sixty
elements, twelve solid angles, each contained by five plane equilateral triangles, having twenty
equilateral triangular bases." Each base is made of six elements (`c43`). -/
def c46 : Prop := RegTriSolidb 12 20 5 ∧ 20 * 6 = 2 * 60

theorem c46_true : c46 := by
  refine ⟨?_, by norm_num⟩
  obtain ⟨φ, hφ, hφ1⟩ : ∃ φ : ℝ, φ ^ 2 = φ + 1 ∧ 1 < φ := by
    have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have h5' : 1 < Real.sqrt 5 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact ⟨(1 + Real.sqrt 5) / 2, by nlinarith, by linarith⟩
  refine ⟨![![0, 1, φ], ![0, 1, -φ], ![0, -1, φ], ![0, -1, -φ],
      ![1, φ, 0], ![1, -φ, 0], ![-1, φ, 0], ![-1, -φ, 0],
      ![φ, 0, 1], ![φ, 0, -1], ![-φ, 0, 1], ![-φ, 0, -1]],
    ![![0, 2, 8], ![0, 2, 10], ![0, 4, 6], ![0, 4, 8], ![0, 6, 10], ![1, 3, 9], ![1, 3, 11],
      ![1, 4, 6], ![1, 4, 9], ![1, 6, 11], ![2, 5, 7], ![2, 5, 8], ![2, 7, 10], ![3, 5, 7],
      ![3, 5, 9], ![3, 7, 11], ![4, 8, 9], ![5, 8, 9], ![6, 10, 11], ![7, 10, 11]],
    0, 1 + φ ^ 2, 4, by norm_num, ?_, ?_, by decide, ?_, by decide⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso; have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
       simp at h0 h1 h2 <;> linarith)
  · intro i; fin_cases i <;> simp [d2b, Fin.sum_univ_three] <;> linarith
  · intro f
    fin_cases f <;> simp [d2b, Fin.sum_univ_three] <;> (repeat' apply And.intro) <;> nlinarith [hφ]

/-- `ABCD` is a (nondegenerate) square, vertices in order. -/
def IsSqB (A B C D : Pt) : Prop :=
  0 < dist A B ∧ dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A ∧
  ∠ D A B = Real.pi / 2 ∧ ∠ A B C = Real.pi / 2 ∧ ∠ B C D = Real.pi / 2 ∧ ∠ C D A = Real.pi / 2

/-- `plato-timaeus-mathematical-passages-55b-2` (Timaeus 55b-c): "the isosceles triangle generated the
fourth: four of them put together with their right angles meeting at the centre made one
equilateral quadrangle; six such joined produced eight solid angles, each formed by three plane
right angles; the shape of the body so formed is cubic, having six square bases."
Stated: every square is made of the four isosceles right triangles with their right angles at its
centre; and there is a solid with eight distinct vertices and six distinct square faces (four equal
sides, equal diagonals, and a centre at which the four triangles to the sides are isosceles and
right-angled), each vertex lying in three faces. -/
def c47 : Prop :=
  (∀ A B C D : Pt, IsSqB A B C D →
    let O := midpoint ℝ A C
    O = midpoint ℝ B D ∧
    ∠ A O B = Real.pi / 2 ∧ ∠ B O C = Real.pi / 2 ∧ ∠ C O D = Real.pi / 2 ∧ ∠ D O A = Real.pi / 2 ∧
    dist O A = dist O B ∧ dist O B = dist O C ∧ dist O C = dist O D ∧
    convexHull ℝ {A, B, C, D} =
      convexHull ℝ {O, A, B} ∪ convexHull ℝ {O, B, C} ∪ convexHull ℝ {O, C, D} ∪
        convexHull ℝ {O, D, A}) ∧
  ∃ (v : Fin 8 → Fin 3 → ℝ) (F : Fin 6 → Fin 4 → Fin 8) (c : Fin 6 → Fin 3 → ℝ) (s : ℝ), 0 < s ∧
    Function.Injective v ∧
    Function.Injective (fun f => Finset.univ.image (F f)) ∧
    (∀ f, d2b (v (F f 0)) (v (F f 1)) = s ∧ d2b (v (F f 1)) (v (F f 2)) = s ∧
      d2b (v (F f 2)) (v (F f 3)) = s ∧ d2b (v (F f 3)) (v (F f 0)) = s ∧
      d2b (v (F f 0)) (v (F f 2)) = 2 * s ∧ d2b (v (F f 1)) (v (F f 3)) = 2 * s ∧
      ∀ i, d2b (c f) (v (F f i)) = s / 2) ∧
    ∀ i, (Finset.univ.filter (fun f => ∃ j, F f j = i)).card = 3

set_option maxHeartbeats 1000000 in
private theorem c47_square :
    ∀ A B C D : Pt, IsSqB A B C D →
      let O := midpoint ℝ A C
      O = midpoint ℝ B D ∧
      ∠ A O B = Real.pi / 2 ∧ ∠ B O C = Real.pi / 2 ∧ ∠ C O D = Real.pi / 2 ∧ ∠ D O A = Real.pi / 2 ∧
      dist O A = dist O B ∧ dist O B = dist O C ∧ dist O C = dist O D ∧
      convexHull ℝ {A, B, C, D} =
        convexHull ℝ {O, A, B} ∪ convexHull ℝ {O, B, C} ∪ convexHull ℝ {O, C, D} ∪
          convexHull ℝ {O, D, A} := by
  intro A B C D ⟨hpos, h1, h2, h3, hA, hB, hC, hD⟩ O
  rw [angB] at hA hB
  have e1 : dist A B ^ 2 = dist C D ^ 2 := by rw [h1, h2]
  rw [dsqB, dsqB] at e1
  have key : (C 0 - B 0 - D 0 + A 0) ^ 2 + (C 1 - B 1 - D 1 + A 1) ^ 2 = 0 := by
    linear_combination (-1 : ℝ) * e1 + 2 * hB + 2 * hA
  have k0 : C 0 = B 0 + D 0 - A 0 := by
    nlinarith [sq_nonneg (C 0 - B 0 - D 0 + A 0), sq_nonneg (C 1 - B 1 - D 1 + A 1)]
  have k1 : C 1 = B 1 + D 1 - A 1 := by
    nlinarith [sq_nonneg (C 0 - B 0 - D 0 + A 0), sq_nonneg (C 1 - B 1 - D 1 + A 1)]
  have heq : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = (D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2 := by
    rw [← dsqB, ← dsqB, h1, h2, h3]
  obtain ⟨o0, o1⟩ := midB A C
  obtain ⟨p0, p1⟩ := midB B D
  have hO0 : O 0 = (A 0 + B 0 + D 0 - A 0) / 2 := by rw [o0, k0]; ring
  have hO1 : O 1 = (A 1 + B 1 + D 1 - A 1) / 2 := by rw [o1, k1]; ring
  refine ⟨ext2B (by rw [hO0, p0]; ring) (by rw [hO1, p1]; ring), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [angB, hO0, hO1]; linear_combination (-1 / 4) * heq
  · rw [angB, hO0, hO1, k0, k1]; linear_combination (1 / 4) * heq
  · rw [angB, hO0, hO1, k0, k1]; linear_combination (-1 / 4) * heq
  · rw [angB, hO0, hO1]; linear_combination (1 / 4) * heq
  · apply dist_eqB; rw [dsqB, dsqB, hO0, hO1]; linear_combination hA
  · apply dist_eqB; rw [dsqB, dsqB, hO0, hO1, k0, k1]; linear_combination -hA
  · apply dist_eqB; rw [dsqB, dsqB, hO0, hO1, k0, k1]; linear_combination hA
  · -- the four triangles make up the square
    have hS : ∀ x ∈ convexHull ℝ ({A, B, C, D} : Set Pt), ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧
        t ≤ 1 ∧ x 0 = A 0 + s * (B 0 - A 0) + t * (D 0 - A 0) ∧
        x 1 = A 1 + s * (B 1 - A 1) + t * (D 1 - A 1) := by
      intro x hx
      refine (convexHull_min (t := {x : Pt | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        x 0 = A 0 + s * (B 0 - A 0) + t * (D 0 - A 0) ∧
        x 1 = A 1 + s * (B 1 - A 1) + t * (D 1 - A 1)}) ?_ ?_) hx
      · intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact ⟨0, 0, le_refl _, by norm_num, le_refl _, by norm_num, by ring, by ring⟩
        · exact ⟨1, 0, by norm_num, le_refl _, le_refl _, by norm_num, by ring, by ring⟩
        · exact ⟨1, 1, by norm_num, le_refl _, by norm_num, le_refl _, by rw [k0]; ring,
            by rw [k1]; ring⟩
        · exact ⟨0, 1, le_refl _, by norm_num, by norm_num, le_refl _, by ring, by ring⟩
      · intro y hy z hz a b ha hb hab
        obtain ⟨s, t, hs0, hs1, ht0, ht1, hy0, hy1⟩ := hy
        obtain ⟨s', t', hs0', hs1', ht0', ht1', hz0, hz1⟩ := hz
        refine ⟨a * s + b * s', a * t + b * t', by positivity,
          by linarith [mul_le_mul_of_nonneg_left hs1 ha, mul_le_mul_of_nonneg_left hs1' hb],
          by positivity,
          by linarith [mul_le_mul_of_nonneg_left ht1 ha, mul_le_mul_of_nonneg_left ht1' hb], ?_, ?_⟩
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hy0, hz0]
          linear_combination A 0 * hab
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hy1, hz1]
          linear_combination A 1 * hab
    have hsub : ∀ {X Y Z : Pt}, X ∈ convexHull ℝ ({A, B, C, D} : Set Pt) →
        Y ∈ convexHull ℝ ({A, B, C, D} : Set Pt) → Z ∈ convexHull ℝ ({A, B, C, D} : Set Pt) →
        convexHull ℝ {X, Y, Z} ⊆ convexHull ℝ ({A, B, C, D} : Set Pt) := by
      intro X Y Z hX hY hZ
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    have hAin : A ∈ convexHull ℝ ({A, B, C, D} : Set Pt) := subset_convexHull ℝ _ (by simp)
    have hBin : B ∈ convexHull ℝ ({A, B, C, D} : Set Pt) := subset_convexHull ℝ _ (by simp)
    have hCin : C ∈ convexHull ℝ ({A, B, C, D} : Set Pt) := subset_convexHull ℝ _ (by simp)
    have hDin : D ∈ convexHull ℝ ({A, B, C, D} : Set Pt) := subset_convexHull ℝ _ (by simp)
    have hOin : O ∈ convexHull ℝ ({A, B, C, D} : Set Pt) := by
      have := (convex_convexHull ℝ ({A, B, C, D} : Set Pt)) hAin hCin
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1
      apply ext2B
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [o0]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [o1]; ring
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨s, t, hs0, hs1, ht0, ht1, hx0, hx1⟩ := hS x hx
      simp only [Set.mem_union]
      rcases le_total t s with k | k <;> rcases le_total (s + t) 1 with k' | k'
      · exact Or.inl (Or.inl (Or.inl (mem_triB (2 * t) (1 - s - t) (s - t)
          (by linarith) (by linarith) (by linarith) (by ring)
          (by rw [hx0, hO0]; ring) (by rw [hx1, hO1]; ring))))
      · exact Or.inl (Or.inl (Or.inr (mem_triB (2 * (1 - s)) (s - t) (s + t - 1)
          (by linarith) (by linarith) (by linarith) (by ring)
          (by rw [hx0, hO0, k0]; ring) (by rw [hx1, hO1, k1]; ring))))
      · exact Or.inr (mem_triB (2 * s) (t - s) (1 - s - t)
          (by linarith) (by linarith) (by linarith) (by ring)
          (by rw [hx0, hO0]; ring) (by rw [hx1, hO1]; ring))
      · exact Or.inl (Or.inr (mem_triB (2 * (1 - t)) (s + t - 1) (t - s)
          (by linarith) (by linarith) (by linarith) (by ring)
          (by rw [hx0, hO0, k0]; ring) (by rw [hx1, hO1, k1]; ring)))
    · exact Set.union_subset (Set.union_subset (Set.union_subset (hsub hOin hAin hBin)
        (hsub hOin hBin hCin)) (hsub hOin hCin hDin)) (hsub hOin hDin hAin)

theorem c47_true : c47 := by
  refine ⟨c47_square, ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![-1, 1, 1], ![-1, 1, -1],
      ![-1, -1, 1], ![-1, -1, -1]],
    ![![0, 1, 3, 2], ![4, 5, 7, 6], ![0, 1, 5, 4], ![2, 3, 7, 6], ![0, 2, 6, 4], ![1, 3, 7, 5]],
    ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]], 4,
    by norm_num, ?_, by decide, ?_, by decide⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso; have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
       simp at h0 h1 h2 <;> linarith)
  · intro f
    fin_cases f <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩ <;> (try fin_cases i) <;>
      simp [d2b, Fin.sum_univ_three] <;> norm_num

/-- `plato-laws-mathematical-passages-820a-incommensurable` (Laws VII 819d-820c): not all lines,
surfaces and solids are commensurable with one another; some are commensurable and some are not.
Magnitudes are positive reals; `x`, `y` are commensurable when `x = q * y` for a rational `q`. -/
def c49 : Prop :=
  (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ∃ q : ℚ, x = q * y) ∧
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ¬ ∃ q : ℚ, x = q * y)

theorem c49_true : c49 := by
  refine ⟨⟨2, 1, by norm_num, by norm_num, 2, by norm_num⟩,
    ⟨Real.sqrt 2, 1, by positivity, by norm_num, ?_⟩⟩
  rintro ⟨q, hq⟩
  exact irrational_sqrt_two ⟨q, by rw [hq, mul_one]⟩

/-- `speusippus-on-pythagorean-numbers-s03` (Speusippus, 83.11-14): "first, it must be even, so that
the odd and even numbers in it are equal and not unbalanced; for since the odd always comes before
the even, if the closing number were not even, the other (the odd) would exceed."
The odd comes first (1 is odd); among 1, ..., n the odd and even numbers are equal in count exactly
when n is even, and when n is not even the odd exceed. -/
def c50 : Prop :=
  Odd 1 ∧ ∀ n : ℕ, 0 < n →
    (((Finset.range n).filter (fun i => Odd (i + 1))).card =
        ((Finset.range n).filter (fun i => Even (i + 1))).card ↔ Even n) ∧
      (¬ Even n → ((Finset.range n).filter (fun i => Even (i + 1))).card <
        ((Finset.range n).filter (fun i => Odd (i + 1))).card)

theorem c50_true : c50 := by
  refine ⟨by decide, ?_⟩
  intro n _
  obtain ⟨h1, h2⟩ := count_b n
  rw [h1, h2, Nat.even_iff]
  constructor
  · constructor <;> intro h <;> omega
  · intro h; omega

end OldestOpen.Listed.r1u05
