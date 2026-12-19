import Mathlib

/-!
# Unit r3u37, half a (Plutarch, De animae procreatione; De communibus notitiis; De facie)

Conventions:
* Numbers (Greek arithmetical sense, R2) are positive whole numbers; Plutarch in the same line
  (1018c) calls one "the original number", so the unit counts.
* A square ("quadrangular") number is `k * k`, a triangular number is `m * (m + 1) / 2`, with `k, m ≥ 1`.
* Musical intervals are ratios of numbers, computed in `ℚ`; to "add" intervals is to multiply ratios,
  "half" an interval `q` is a ratio whose square is `q`.
* Arithmetic mediety: `m - a = b - m`; sub-contrary (harmonic) mediety: `m` exceeds one extreme and is
  exceeded by the other by the same part of the extremes, `(m - a) / a = (b - m) / b`.
* Space is `EuclideanSpace ℝ (Fin 3)`. A cone (Apollonius' sense, which covers Euclid's right cone):
  the solid swept by segments from an apex `V` to the points of a circular base disk (centre `O`,
  radius `r`, in the plane through `O` normal to `n`), `V` not in that plane. A "circle" is the plane
  disk (the Greek circle is a plane figure).
* Shadow (umbra) of a ball `E` (radius `r`) lit by a ball `S` (radius `R`): the points outside `E`
  such that every segment from a point of the light ball to them meets `E`.
-/

namespace OldestOpen.Listed.r3u37

namespace Ha

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A square ("quadrangular") number. -/
def Square (n : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ n = k * k

/-- A triangular number. -/
def Triangular (n : ℕ) : Prop := ∃ m : ℕ, 0 < m ∧ n = m * (m + 1) / 2

/-- Both the arithmetic and the harmonic mean of `a` and `b` are whole numbers. -/
abbrev Roomy (a b : ℕ) : Prop := 2 ∣ a + b ∧ (a + b) ∣ 2 * a * b

/-- The solid cone with apex `V` over the disk of centre `O`, radius `r`, in the plane through `O`
normal to `n`. -/
def solidCone (V O n : E3) (r : ℝ) : Set E3 :=
  {X | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ B : E3, inner ℝ (B - O) (n) = 0 ∧ dist B O ≤ r ∧ X = V + t • (B - V)}

/-- The umbra of the ball `(E, r)` lit by the ball `(S, R)`. -/
def umbra (S E : E3) (R r : ℝ) : Set E3 :=
  {X | r < dist X E ∧ ∀ P : E3, dist P S ≤ R → ∃ Y ∈ segment ℝ P X, dist Y E ≤ r}

/-- No ratio of numbers is half of the sesquioctave. -/
theorem no_half_sesquioctave : ¬ ∃ q : ℚ, 0 < q ∧ q * q = 9 / 8 := by
  rintro ⟨q, hq, h⟩
  have hr : (4 * q / 3) * (4 * q / 3) = (2 : ℚ) := by
    rw [show (4 * q / 3) * (4 * q / 3) = 16 / 9 * (q * q) by ring, h]; norm_num
  have hpos : (0 : ℝ) ≤ ((4 * q / 3 : ℚ) : ℝ) := by
    exact_mod_cast (by positivity : (0 : ℚ) ≤ 4 * q / 3)
  have h2 : ((4 * q / 3 : ℚ) : ℝ) * ((4 * q / 3 : ℚ) : ℝ) = 2 := by exact_mod_cast hr
  exact irrational_sqrt_two ⟨4 * q / 3, by rw [← h2, Real.sqrt_mul_self hpos]⟩

end Ha

open Ha

/-- plutarch-de-animae-procreatione-in-timaeo-s13-36first (1018c): "Then for 36, it is the first number
which is as well quadrangular as triangular, being quadrangular from 6, and triangular from 8." -/
def c05 : Prop :=
  (36 = 6 * 6 ∧ 36 = 8 * (8 + 1) / 2) ∧
    IsLeast {n : ℕ | 0 < n ∧ Square n ∧ Triangular n} 36

theorem c05_false : ¬ c05 := by
  rintro ⟨_, _, hlow⟩
  have h1 : (1 : ℕ) ∈ {n : ℕ | 0 < n ∧ Square n ∧ Triangular n} :=
    ⟨by norm_num, ⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩⟩
  have := hlow h1
  omega

/-- plutarch-de-animae-procreatione-in-timaeo-s13-216 (1018d): "And the two hundred and sixteen is the
cubical number proceeding from six which is its root, and so equal to its own perimeter."
Read: 216 = 6³, and the surface of the cube on 6 (six faces of 6·6) is also 216. -/
def c06 : Prop := (6 : ℕ) ^ 3 = 216 ∧ 6 * 6 ^ 2 = 216

theorem c06_true : c06 := by norm_num [c06]

/-- plutarch-de-animae-procreatione-in-timaeo-s16-arule (1019d): "if you take the half part of each
[extreme] and add them together, the product shall be the middle, alike in both duple and triple
proportions, in arithmetical mediety." -/
def c07 : Prop :=
  ∀ a b : ℚ, 0 < a → (b = 2 * a ∨ b = 3 * a) →
    (a / 2 + b / 2) - a = b - (a / 2 + b / 2) ∧ ∀ m : ℚ, m - a = b - m → m = a / 2 + b / 2

theorem c07_true : c07 := by
  intro a b _ _
  exact ⟨by ring, fun m hm => by linarith⟩

/-- plutarch-de-animae-procreatione-in-timaeo-s16-hrule (1019d): "as for sub-contrary mediety, in duple
proportion ... take the third part of the lesser and the half of the larger extreme, and the addition of
both together shall be the middle; in triple proportion, the half of the lesser and the third part of the
larger extreme shall be the mean. As for example, in triple proportion, let 6 be the least extreme, and
18 the biggest; ... 3 ... and 6 ... will be 9, exceeding and exceeded by the same proportional parts of
the extremes." -/
def c08 : Prop :=
  (∀ a b : ℚ, 0 < a → b = 2 * a →
      (a / 3 + b / 2 - a) / a = (b - (a / 3 + b / 2)) / b ∧
        ∀ m : ℚ, (m - a) / a = (b - m) / b → m = a / 3 + b / 2) ∧
  (∀ a b : ℚ, 0 < a → b = 3 * a →
      (a / 2 + b / 3 - a) / a = (b - (a / 2 + b / 3)) / b ∧
        ∀ m : ℚ, (m - a) / a = (b - m) / b → m = a / 2 + b / 3) ∧
  ((6 : ℚ) / 2 + 18 / 3 = 9 ∧ ((9 : ℚ) - 6) / 6 = (18 - 9) / 18)

theorem c08_true : c08 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro a b ha hb; subst hb
    refine ⟨by field_simp; ring, fun m hm => ?_⟩
    rw [div_eq_div_iff (by positivity) (by positivity)] at hm
    have h2 : a * (3 * m - 4 * a) = 0 := by linear_combination hm
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · linarith
  · intro a b ha hb; subst hb
    refine ⟨by field_simp; ring, fun m hm => ?_⟩
    rw [div_eq_div_iff (by positivity) (by positivity)] at hm
    have h2 : a * (4 * m - 6 * a) = 0 := by linear_combination hm
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · linarith

/-- plutarch-de-animae-procreatione-in-timaeo-s16-six (1019e): "instead of a unit they choose the six,
as being the first number including in itself a half and third part, and so multiplying all the figures
below it and above it by 6, they make sufficient room to receive the mediums, both in double and triple
distances." (The figures are 1, 2, 4, 8 and 1, 3, 9, 27; the mediums are the arithmetic and harmonic
means.) -/
def c09 : Prop :=
  IsLeast {n : ℕ | 0 < n ∧ 2 ∣ n ∧ 3 ∣ n} 6 ∧
    ∀ i < 3, Roomy (6 * 2 ^ i) (6 * 2 ^ (i + 1)) ∧ Roomy (6 * 3 ^ i) (6 * 3 ^ (i + 1))

theorem c09_true : c09 := by
  refine ⟨⟨by norm_num, fun n hn => ?_⟩, by decide⟩
  obtain ⟨h0, h2, h3⟩ := hn
  omega

/-- plutarch-de-animae-procreatione-in-timaeo-s17-tone (1020f): "that which is called a tone is the full
excess of diapente above diatessaron ... the Pythagoreans, despairing to divide a tone into equal parts,
and therefore perceiving the two divisions to be unequal, called the lesser leimma, as being lesser than
the half." (Diapente 3:2, diatessaron 4:3, as the same passage gives.) -/
def c10 : Prop :=
  (3 / 2 : ℚ) / (4 / 3) = 9 / 8 ∧
  (¬ ∃ q : ℚ, 0 < q ∧ q * q = 9 / 8) ∧
  ∀ x y : ℚ, 1 < x → 1 < y → x * y = 9 / 8 → x < y → x * x < 9 / 8

theorem c10_true : c10 := by
  refine ⟨by norm_num, no_half_sesquioctave, fun x y hx _ hxy hlt => ?_⟩
  calc x * x < x * y := mul_lt_mul_of_pos_left hlt (by linarith)
    _ = 9 / 8 := hxy

/-- plutarch-de-animae-procreatione-in-timaeo-s18-split (1021c): "9 and 8 ... have no middle interval,
but both being doubled, the space that falls between causes two intervals ... the double of 9 is 18,
that of 8 is 16, the intermedium 17; by which means one of the intervals becomes larger, the other lesser;
... 18 to 17, ... 17 to 16. Thus the sesquioctave proportion not being to be otherwise than unequally
divided, consequently neither will the tone admit of an equal division."
The words pair "larger" with the first, 18:17, and "lesser" with the second, 17:16 (R12, R7);
in fact 18:17 < 17:16, so the statement as written is false. -/
def c13 : Prop :=
  (¬ ∃ n : ℕ, 8 < n ∧ n < 9) ∧ 2 * 9 = 18 ∧ 2 * 8 = 16 ∧ (16 < 17 ∧ 17 < 18) ∧
    (17 : ℚ) / 16 < 18 / 17 ∧ ¬ ∃ q : ℚ, 0 < q ∧ q ^ 2 = 9 / 8

theorem c13_false : ¬ c13 := by
  rintro ⟨_, _, _, _, h, _⟩
  norm_num at h

/-- plutarch-de-animae-procreatione-in-timaeo-s19-fourth (1021f): "placing the two extremes of the
diatessaron ... in 288, and ... 216 ... the base, being forced up a whole tone, makes 243; and the upper
note, screwed downward a full tone, begets 256. Moreover 243 carries a sesquioctave proportion to 216, and
288 to 256; ... the residue is that which remains between 243 and 256, which is not a semitone, but
something less. For 288 exceeds 256 by 32, and 243 exceeds 216 by 27; but 256 exceeds 243 by 13. Now this
excess is less than half of the former. So it is plain that the diatessaron consists of two tones and the
residue, not of two tones and a half." -/
def c14 : Prop :=
  (288 : ℚ) / 216 = 4 / 3 ∧ (243 : ℚ) / 216 = 9 / 8 ∧ (288 : ℚ) / 256 = 9 / 8 ∧
  (288 - 256 = 32 ∧ 243 - 216 = 27 ∧ 256 - 243 = 13 ∧ 2 * 13 < 27 ∧ 2 * 13 < 32) ∧
  (256 / 243 : ℚ) * (256 / 243) < 9 / 8 ∧
  (4 / 3 : ℚ) = 9 / 8 * (9 / 8) * (256 / 243) ∧
  (4 / 3 : ℚ) ^ 2 ≠ (9 / 8) ^ 5

theorem c14_true : c14 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩

/-- plutarch-de-communibus-notitiis-geometrical-passages-39-sections-circles (1080b): "for surely the
surfaces of the sections of the cone [cut by a plane parallel to the base] are circles." -/
def c21 : Prop :=
  ∀ (V O n : E3) (r : ℝ), 0 < r → inner ℝ (V - O) (n) ≠ 0 →
    ∀ c : ℝ, 0 < c / inner ℝ (V - O) (n) → c / inner ℝ (V - O) (n) < 1 →
      ∃ C : E3, ∃ ρ : ℝ, 0 < ρ ∧ inner ℝ (C - O) (n) = c ∧
        solidCone V O n r ∩ {X | inner ℝ (X - O) (n) = c} = {X | inner ℝ (X - O) (n) = c ∧ dist X C ≤ ρ}

theorem c21_true : c21 := by
  intro V O n r hr hVO c hc1 hc2
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 - c / inner ℝ (V - O) (n) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  have hc : (1 - τ) * inner ℝ (V - O) (n) = c := by
    rw [hτ, sub_sub_cancel, div_mul_cancel₀ c hVO]
  have hCO : inner ℝ (V + τ • (O - V) - O) (n) = c := by
    have e : V + τ • (O - V) - O = (1 - τ) • (V - O) := by module
    rw [e, real_inner_smul_left, hc]
  refine ⟨V + τ • (O - V), τ * r, by positivity, hCO, ?_⟩
  ext X
  simp only [solidCone, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨t, _, B, hB, hBr, rfl⟩, hX⟩
    refine ⟨hX, ?_⟩
    have e1 : V + t • (B - V) - O = (V - O) + t • ((B - O) - (V - O)) := by module
    rw [e1, inner_add_left, real_inner_smul_left, inner_sub_left (B - O) (V - O) n, hB] at hX
    have hm : (t - τ) * inner ℝ (V - O) (n) = 0 := by linear_combination (-1 : ℝ) * hX + hc
    have htτ : t = τ := by
      rcases mul_eq_zero.mp hm with h | h
      · linarith
      · exact absurd h hVO
    rw [htτ]
    have e2 : V + τ • (B - V) - (V + τ • (O - V)) = τ • (B - O) := by module
    rw [dist_eq_norm, e2, norm_smul, Real.norm_of_nonneg hτ0.le, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hBr hτ0.le
  · rintro ⟨hX, hXd⟩
    refine ⟨⟨τ, ⟨hτ0.le, by rw [hτ]; linarith⟩, O + τ⁻¹ • (X - (V + τ • (O - V))), ?_, ?_, ?_⟩, hX⟩
    · have e : X - (V + τ • (O - V)) = (X - O) - (V + τ • (O - V) - O) := by abel
      rw [add_sub_cancel_left, real_inner_smul_left, e, inner_sub_left, hX, hCO]
      ring
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hτ0).le,
        inv_mul_le_iff₀ hτ0, ← dist_eq_norm]
      exact hXd
    · have e : τ • (O + τ⁻¹ • (X - (V + τ • (O - V))) - V)
          = τ • (O - V) + (X - (V + τ • (O - V))) := by
        rw [show O + τ⁻¹ • (X - (V + τ • (O - V))) - V
            = (O - V) + τ⁻¹ • (X - (V + τ • (O - V))) by abel,
          smul_add, smul_smul, mul_inv_cancel₀ hτ0.ne', one_smul]
      rw [e]; abel

/-- plutarch-de-communibus-notitiis-geometrical-passages-39-axiom (1080c): the axioms the Stoics call
false: "if some things are not equal to one another, they are unequal to one another; and [it is not so
that] these are not equal to one another and not unequal to one another." -/
def c22 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    (a ≠ b → (a < b ∨ b < a)) ∧ ¬ (a ≠ b ∧ ¬ (a < b ∨ b < a))

theorem c22_true : c22 := by
  intro a b _ _
  exact ⟨fun h => lt_or_gt_of_ne h, fun ⟨h1, h2⟩ => h2 (lt_or_gt_of_ne h1)⟩

/-- plutarch-de-facie-mathematical-passages-f03 (923b): "the shadow of the earth, being smaller, stretches
upward from the larger body that illuminates it, and the upper part of the shadow itself is thin and
narrow." Stated: the umbra of a ball lit by a larger, disjoint ball is nonempty (the shadow
stretches out), bounded, and lies strictly within the earth's radius of the line of centres. -/
def c25 : Prop :=
  ∀ (S E : E3) (R r : ℝ), 0 < r → r < R → R + r < dist S E →
    (umbra S E R r).Nonempty ∧ Bornology.IsBounded (umbra S E R r) ∧
      ∀ X ∈ umbra S E R r, Metric.infDist X (line[ℝ, S, E] : Set E3) < r

/-- plutarch-de-facie-mathematical-passages-f24 (932e-f): the shadow of the earth is a cone, "since a
larger spherical light surrounds a smaller spherical body". Stated: the umbra of a ball lit by a larger,
disjoint ball is the part outside the ball of a right circular cone (apex `p`, half-angle `θ`, axis
towards the ball's centre) cut off at distance `L` from the apex. (The clause on round boundaries in
eclipses is a physical observation.) -/
def c38 : Prop :=
  ∀ (S E : E3) (R r : ℝ), 0 < r → r < R → R + r < dist S E →
    ∃ (p : E3) (θ L : ℝ), 0 < θ ∧ θ < Real.pi / 2 ∧ 0 < L ∧
      umbra S E R r =
        {x | r < dist x E ∧ (x = p ∨ EuclideanGeometry.angle x p E ≤ θ) ∧ dist x p ≤ L}

end OldestOpen.Listed.r3u37
