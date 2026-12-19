import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Archimedes, *Construction of the regular heptagon* (Hogendijk 1984); Archimedes / Thābit ibn Qurra,
# *Book of touching circles* (Rasāʾil Ibn Qurra, 1947) (unit r4u01, half a)

Conventions.
* Plane geometry is in `OldestOpen.Euclid.Pt`; areas are `OldestOpen.Euclid.area` (Lebesgue measure).
* "Circle" as a magnitude (when circles are compared) is the area of its disc: `Ha.circ O r` is the area of the
  open ball of centre `O`, radius `r` (it equals `π r²`). `Ha.dcirc X Y` is the circle on the diameter `XY`.
* A straight line *touches* a circle when it meets it and, produced, does not cut it (Euclid III def. 2):
  `Ha.Touches X Y O r` says the line `XY` (`X ≠ Y`) meets the circle `(O, r)` at `Y` and every point of the line is at
  distance `≥ r` from `O`. `Ha.LineTouches ℓ O r` is the same for a line `ℓ` without naming the contact point.
* Two circles touch (meet without cutting, Euclid III def. 3): externally when the distance of the centres is the sum of
  the radii, internally when it is their difference. Consecutive touching circles with centres on one straight line
  are taken with their centres in order on the line (`Sbtw`). "Circles in continued proportion": the ratio of each
  circle to the next is the same.
* "A point on the line of centres produced" is a point of that line outside the segment between the first and last
  centres. A chord of an arc `γ` (radians) in a circle of radius `R` is `2 R sin (γ / 2)`.
* Ratios and rectangles are of lengths (`dist`); the "duplicate" ratio of `x : y` is `(x / y) ^ 2`.
-/

namespace OldestOpen.Listed.r4u01

open OldestOpen.Euclid EuclideanGeometry Real RealInnerProductSpace

namespace Ha

/-- The circle of centre `c`, radius `r`, as a magnitude: the area of its disc. -/
noncomputable def circ (c : Pt) (r : ℝ) : ℝ := area (Metric.ball c r)

/-- The circle on the diameter `XY`. -/
noncomputable def dcirc (X Y : Pt) : ℝ := circ (midpoint ℝ X Y) (dist X Y / 2)

/-- The line `XY` touches the circle `(O, r)` at `Y`: it meets the circle at `Y` and does not cut it. -/
def Touches (X Y O : Pt) (r : ℝ) : Prop :=
  X ≠ Y ∧ dist Y O = r ∧ ∀ Q ∈ line[ℝ, X, Y], r ≤ dist Q O

/-- The line `ℓ` touches the circle `(O, r)`. -/
def LineTouches (ℓ : AffineSubspace ℝ Pt) (O : Pt) (r : ℝ) : Prop :=
  ∃ P ∈ ℓ, dist P O = r ∧ ∀ Q ∈ ℓ, r ≤ dist Q O

/-- The chord of an arc `γ` (in radians) in a circle of radius `R`. -/
noncomputable def chord (R γ : ℝ) : ℝ := 2 * R * Real.sin (γ / 2)

lemma circ_eq (c : Pt) {r : ℝ} (hr : 0 ≤ r) : circ c r = π * r ^ 2 := by
  simp only [circ, area, EuclideanSpace.volume_ball_fin_two]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

lemma circ_div {c d : Pt} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    circ c r / circ d s = r ^ 2 / s ^ 2 := by
  rw [circ_eq c hr, circ_eq d hs, mul_div_mul_left _ _ Real.pi_ne_zero]

lemma dcirc_div (X Y X' Y' : Pt) : dcirc X Y / dcirc X' Y' = dist X Y ^ 2 / dist X' Y' ^ 2 := by
  rw [dcirc, dcirc, circ_div (by positivity) (by positivity)]
  rw [div_pow, div_pow, div_div_div_cancel_right₀ (by norm_num)]

lemma mem_line {p a b : Pt} (h : p ∈ line[ℝ, a, b]) : ∃ t : ℝ, p = a + t • (b - a) := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  exact ⟨t, by rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩

lemma sbtw_param {x y z : Pt} (h : Sbtw ℝ x y z) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ y = x + t • (z - x) := by
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hty⟩, hyx, hyz⟩ := h
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hty
  refine ⟨t, lt_of_le_of_ne ht0 ?_, lt_of_le_of_ne ht1 ?_, by rw [← hty]; abel⟩
  · rintro rfl; apply hyx; rw [← hty]; simp
  · rintro rfl; apply hyz; rw [← hty]; simp

lemma touch_inner {X Y O : Pt} {r : ℝ} (h : Touches X Y O r) : ⟪X - Y, Y - O⟫ = 0 := by
  obtain ⟨hXY, hY, hall⟩ := h
  have hw : X - Y ≠ 0 := sub_ne_zero.mpr hXY
  have hW : 0 < ‖X - Y‖ ^ 2 := by positivity
  have hY' : ‖Y - O‖ = r := by rw [← dist_eq_norm]; exact hY
  have hr0 : 0 ≤ r := by rw [← hY]; exact dist_nonneg
  have key : ∀ t : ℝ, 0 ≤ 2 * t * ⟪Y - O, X - Y⟫ + t ^ 2 * ‖X - Y‖ ^ 2 := by
    intro t
    have hm : Y + t • (X - Y) ∈ line[ℝ, X, Y] := by
      have := AffineMap.lineMap_rev_mem_affineSpan_pair t X Y
      rwa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] at this
    have h1 := hall _ hm
    rw [dist_eq_norm, show Y + t • (X - Y) - O = (Y - O) + t • (X - Y) by abel] at h1
    have h2 := pow_le_pow_left₀ hr0 h1 2
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hY'] at h2
    linarith
  set c := ⟪Y - O, X - Y⟫ with hc
  set W := ‖X - Y‖ ^ 2 with hWdef
  have h3 := key (-c / W)
  have e : 2 * (-c / W) * c + (-c / W) ^ 2 * W = -(c ^ 2 / W) := by
    field_simp
    ring
  rw [e] at h3
  have h4 : c ^ 2 / W ≤ 0 := by linarith
  have h5 : c ^ 2 ≤ 0 := by
    have h6 := mul_le_mul_of_nonneg_right h4 hW.le
    rwa [div_mul_cancel₀ _ hW.ne', zero_mul] at h6
  have h7 : c = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h5 (sq_nonneg c))
  rw [real_inner_comm]
  exact h7

lemma touch_pyth {X Y O : Pt} {r : ℝ} (h : Touches X Y O r) : dist X O ^ 2 = dist X Y ^ 2 + r ^ 2 := by
  have hi := touch_inner h
  rw [← h.2.1, dist_eq_norm, dist_eq_norm, dist_eq_norm, show X - O = (X - Y) + (Y - O) by abel,
    norm_add_sq_real, hi]
  ring

lemma right_mid {X Y P : Pt} (h : ⟪X - P, Y - P⟫ = 0) :
    dist P (midpoint ℝ X Y) = dist X (midpoint ℝ X Y) := by
  have hM : midpoint ℝ X Y = (2:ℝ)⁻¹ • (X + Y) := by rw [midpoint_eq_smul_add, invOf_eq_inv]
  have e1 : P - midpoint ℝ X Y = (-(2:ℝ)⁻¹) • ((X - P) + (Y - P)) := by rw [hM]; module
  have e2 : X - midpoint ℝ X Y = (2:ℝ)⁻¹ • ((X - P) - (Y - P)) := by rw [hM]; module
  have h1 : dist P (midpoint ℝ X Y) ^ 2 = dist X (midpoint ℝ X Y) ^ 2 := by
    have a1 : ‖(X - P) + (Y - P)‖ ^ 2 = ‖X - P‖ ^ 2 + ‖Y - P‖ ^ 2 := by
      rw [norm_add_sq_real (X - P) (Y - P), h]; ring
    have a2 : ‖(X - P) - (Y - P)‖ ^ 2 = ‖X - P‖ ^ 2 + ‖Y - P‖ ^ 2 := by
      rw [norm_sub_sq_real (X - P) (Y - P), h]; ring
    rw [dist_eq_norm, dist_eq_norm, e1, e2, norm_smul, norm_smul, mul_pow, mul_pow, a1, a2, norm_neg]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h1

lemma inner2 (x y : Pt) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma perp2 {a b d : Pt} (ha : ⟪a, d⟫ = 0) (hb : ⟪b, d⟫ = 0) (hd : d ≠ 0) :
    ⟪a, b⟫ ^ 2 = ⟪a, a⟫ * ⟪b, b⟫ := by
  rw [inner2] at ha hb
  rw [inner2, inner2, inner2]
  have hd' : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hd
    ext i
    fin_cases i <;> simp [hc.1, hc.2]
  have hx : a 0 * b 1 - a 1 * b 0 = 0 := by
    rcases hd' with h0 | h1
    · have : (a 0 * b 1 - a 1 * b 0) * d 0 = 0 := by linear_combination (b 1) * ha - (a 1) * hb
      exact (mul_eq_zero.1 this).resolve_right h0
    · have : (a 0 * b 1 - a 1 * b 0) * d 1 = 0 := by linear_combination (a 0) * hb - (b 0) * ha
      exact (mul_eq_zero.1 this).resolve_right h1
  linear_combination (-(a 0 * b 1 - a 1 * b 0)) * hx

lemma dsq (x y : Pt) : dist x y ^ 2 = ⟪x - y, x - y⟫ := by
  rw [dist_eq_norm, real_inner_self_eq_norm_sq]

/-- Prop. 10 of the touching circles, as a lemma. -/
lemma p10 {O A B G D : Pt} {r : ℝ} (hr : 0 < r) (hA : dist A O = r) (hmid : midpoint ℝ A B = O)
    (hT : Touches G A O r) (hD : D ∈ line[ℝ, B, G]) (hDO : dist D O = r) (hDB : D ≠ B) :
    dist G B * dist B D = dist A B ^ 2 := by
  have hB : B = (2:ℝ) • O - A := by
    rw [← hmid, midpoint_eq_smul_add, smul_smul, invOf_eq_inv, mul_inv_cancel₀ two_ne_zero, one_smul]
    abel
  have hin : ⟪G - A, A - O⟫ = 0 := touch_inner hT
  obtain ⟨t, rfl⟩ := mem_line hD
  have ht : t ≠ 0 := by rintro rfl; apply hDB; simp
  have hin' : ⟪A - O, G - A⟫ = 0 := by rw [real_inner_comm]; exact hin
  have hGB : G - B = (G - A) + (2:ℝ) • (A - O) := by rw [hB]; module
  have hDO' : B + t • (G - B) - O = -(A - O) + t • ((G - A) + (2:ℝ) • (A - O)) := by
    rw [← hGB, hB]; module
  have hAB : A - B = (2:ℝ) • (A - O) := by rw [hB]; module
  have ha : ‖A - O‖ = r := by rw [← dist_eq_norm]; exact hA
  have e1 : ‖G - B‖ ^ 2 = ‖G - A‖ ^ 2 + 4 * ‖A - O‖ ^ 2 := by
    rw [hGB, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hin, hin']
    ring
  have e2 : ‖B + t • (G - B) - O‖ ^ 2 = ‖A - O‖ ^ 2 - 4 * t * ‖A - O‖ ^ 2 + t ^ 2 * ‖G - B‖ ^ 2 := by
    rw [e1, hDO', ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, hin, hin']
    ring
  have e3 : ‖B + t • (G - B) - O‖ = r := by rw [← dist_eq_norm]; exact hDO
  rw [e3, ha] at e2
  have key : t * ‖G - B‖ ^ 2 = 4 * r ^ 2 := by
    have : t * (t * ‖G - B‖ ^ 2 - 4 * r ^ 2) = 0 := by linear_combination -e2
    have := (mul_eq_zero.1 this).resolve_left ht
    linarith
  have hN : 0 < ‖G - B‖ ^ 2 := by
    have : 0 < 4 * r ^ 2 := by positivity
    rcases (sq_nonneg ‖G - B‖).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at key; linarith
  have htpos : 0 < t := by
    by_contra hneg; push Not at hneg
    have : t * ‖G - B‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hN.le
    nlinarith
  have d1 : dist B (B + t • (G - B)) = t * ‖G - B‖ := by
    rw [dist_eq_norm, show B - (B + t • (G - B)) = (-t) • (G - B) by module, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos htpos]
  rw [d1, dist_eq_norm G B, dist_eq_norm A B, hAB, norm_smul, ha]
  simp only [Real.norm_eq_abs, abs_two]
  nlinarith [key]

lemma mem_line_of {p a b : Pt} (t : ℝ) (h : p = a + t • (b - a)) : p ∈ line[ℝ, a, b] := by
  have := AffineMap.lineMap_mem_affineSpan_pair t a b
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] at this
  rw [h]; exact this

/-- Props. 11–12 of the touching circles, as a lemma: a line touching at `G` the circle of centre `A`, a point
`D` on it, a second tangent `DE` meeting `AG` produced at `Z`. -/
lemma p11 {A G D E Z : Pt} {r : ℝ} (hr : 0 < r) (hG : dist G A = r) (hT1 : Touches D G A r)
    (hT2 : Touches D E A r) (hEG : E ≠ G) (hZ1 : Z ∈ line[ℝ, D, E]) (hZ2 : Z ∈ line[ℝ, A, G]) :
    dist Z E * dist E D = dist A G * dist G Z ∧ dist E Z * dist Z D = dist A Z * dist Z G := by
  obtain ⟨z, hz⟩ := mem_line hZ2
  obtain ⟨l, hl⟩ := mem_line hZ1
  have i1 : ⟪D - G, G - A⟫ = 0 := touch_inner hT1
  have i2 : ⟪D - E, E - A⟫ = 0 := touch_inner hT2
  have hbb : ⟪G - A, G - A⟫ = r ^ 2 := by rw [← dsq, hG]
  have hee : ⟪E - A, E - A⟫ = r ^ 2 := by rw [← dsq, hT2.2.1]
  obtain ⟨p, hp⟩ : ∃ p, ⟪E - A, G - A⟫ = p := ⟨_, rfl⟩
  have hpc : ⟪G - A, E - A⟫ = p := by rw [real_inner_comm]; exact hp
  have hbu : ⟪G - A, D - G⟫ = 0 := by rw [real_inner_comm]; exact i1
  have hue : ⟪D - G, E - A⟫ = r ^ 2 - p := by
    have h := i2
    rw [show D - E = (D - G) + (G - A) - (E - A) by abel, inner_sub_left, inner_add_left, hpc, hee] at h
    linarith
  have heu : ⟪E - A, D - G⟫ = r ^ 2 - p := by rw [real_inner_comm]; exact hue
  have h0 : A + z • (G - A) = D + l • (E - D) := hz.symm.trans hl
  have hvec : (z - 1 + l) • (G - A) - (1 - l) • (D - G) - l • (E - A) = 0 := by
    calc _ = (A + z • (G - A)) - (D + l • (E - D)) := by module
      _ = 0 := by rw [h0, sub_self]
  have hb := congrArg (fun x => ⟪x, G - A⟫) hvec
  have he := congrArg (fun x => ⟪x, E - A⟫) hvec
  simp only [inner_sub_left, real_inner_smul_left, inner_zero_left, hbb, i1, hp] at hb
  simp only [inner_sub_left, real_inner_smul_left, inner_zero_left, hpc, hue, hee] at he
  have hzp : z * p = r ^ 2 := by linear_combination he
  have hr2 : r ^ 2 ≠ 0 := by positivity
  have hz1 : (z - 1) * (z + l) = 0 := by
    have : r ^ 2 * ((z - 1) * (z + l)) = 0 := by linear_combination z * hb + l * hzp
    exact (mul_eq_zero.1 this).resolve_left hr2
  have dZE : dist Z E ^ 2 = z ^ 2 * r ^ 2 - 2 * z * p + r ^ 2 := by
    rw [dsq, show Z - E = z • (G - A) - (E - A) by rw [hz]; abel, inner_sub_left (z • (G - A)) (E - A),
      inner_sub_right (z • (G - A)), inner_sub_right (E - A)]
    simp only [real_inner_smul_left, real_inner_smul_right, hbb, hee, hp, hpc]
    ring
  have dZE' : dist Z E ^ 2 = (l - 1) ^ 2 * dist E D ^ 2 := by
    rw [dsq, dsq, show Z - E = (l - 1) • (E - D) by rw [hl]; module]
    simp only [real_inner_smul_left, real_inner_smul_right]; ring
  have dZD : dist Z D ^ 2 = l ^ 2 * dist E D ^ 2 := by
    rw [dsq, dsq, show Z - D = l • (E - D) by rw [hl]; abel]
    simp only [real_inner_smul_left, real_inner_smul_right]; ring
  have dAZ : dist A Z ^ 2 = z ^ 2 * r ^ 2 := by
    rw [dsq, show A - Z = (-z) • (G - A) by rw [hz]; module]
    simp only [real_inner_smul_left, real_inner_smul_right, hbb]; ring
  have dGZ : dist G Z ^ 2 = (1 - z) ^ 2 * r ^ 2 := by
    rw [dsq, show G - Z = (1 - z) • (G - A) by rw [hz]; module]
    simp only [real_inner_smul_left, real_inner_smul_right, hbb]; ring
  have dAG : dist A G = r := by rw [dist_comm]; exact hG
  have hzl : l = -z := by
    rcases mul_eq_zero.1 hz1 with h | h
    · exfalso
      have hz1' : z = 1 := by linarith
      subst hz1'
      have hpr : p = r ^ 2 := by linarith
      have : dist Z E ^ 2 = 0 := by rw [dZE, hpr]; ring
      have hZE : Z = E := dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      apply hEG; rw [← hZE, hz]; module
    · linarith
  subst hzl
  have hzm : z + 1 ≠ 0 := by
    intro hz0
    have hz' : z = -1 := by linarith
    subst hz'
    have hpr : p = -r ^ 2 := by linarith
    have hsum : ⟪(E - A) + (G - A), (E - A) + (G - A)⟫ = 0 := by
      simp only [inner_add_left, inner_add_right, hee, hbb, hp, hpc]; rw [hpr]; ring
    have hEA : E - A = -(G - A) := by
      have := inner_self_eq_zero.1 hsum
      rw [eq_neg_iff_add_eq_zero]; exact this
    have := hue
    rw [hEA, inner_neg_right, i1, hpr] at this
    nlinarith
  have key : (z + 1) * dist E D ^ 2 = (z - 1) * r ^ 2 := by
    have h1 : (z + 1) * ((z + 1) * dist E D ^ 2 - (z - 1) * r ^ 2) = 0 := by
      have e1 := dZE.symm.trans dZE'
      linear_combination -e1 - 2 * hzp
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hzm)
  have nn : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → (a * b) ^ 2 = (c * d) ^ 2 →
      a * b = c * d := fun a b ha hb c d hc hd h =>
    (pow_left_inj₀ (mul_nonneg ha hb) (mul_nonneg hc hd) two_ne_zero).1 h
  constructor
  · apply nn _ _ dist_nonneg dist_nonneg _ _ dist_nonneg dist_nonneg
    rw [mul_pow, mul_pow, dZE', dGZ, dAG]
    linear_combination ((z + 1) * dist E D ^ 2 + (z - 1) * r ^ 2) * key
  · apply nn _ _ dist_nonneg dist_nonneg _ _ dist_nonneg dist_nonneg
    rw [mul_pow, mul_pow, dist_comm E Z, dZE', dZD, dAZ, dist_comm Z G, dGZ]
    linear_combination (z ^ 2 * ((z + 1) * dist E D ^ 2 + (z - 1) * r ^ 2)) * key

lemma line_dist_sq {X Y O : Pt} {r : ℝ} (hY : dist Y O = r) (h : ⟪X - Y, Y - O⟫ = 0) (t : ℝ) :
    dist (X + t • (Y - X)) O ^ 2 = (1 - t) ^ 2 * ‖X - Y‖ ^ 2 + r ^ 2 := by
  have e : X + t • (Y - X) - O = (1 - t) • (X - Y) + (Y - O) := by module
  have hY' : ‖Y - O‖ = r := by rw [← dist_eq_norm]; exact hY
  rw [dist_eq_norm, e, norm_add_sq_real, real_inner_smul_left, h, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, hY']
  ring

lemma touch_of_perp {X Y O : Pt} {r : ℝ} (hXY : X ≠ Y) (hY : dist Y O = r) (h : ⟪X - Y, Y - O⟫ = 0) :
    Touches X Y O r := by
  refine ⟨hXY, hY, fun Q hQ => ?_⟩
  obtain ⟨t, rfl⟩ := mem_line hQ
  have h2 := line_dist_sq hY h t
  have hr : 0 ≤ r := hY ▸ dist_nonneg
  have hd : 0 ≤ dist (X + t • (Y - X)) O := dist_nonneg
  nlinarith [sq_nonneg ((1 - t) * ‖X - Y‖)]

lemma touch_unique {X Y O Q : Pt} {r : ℝ} (h : Touches X Y O r) (hQ : Q ∈ line[ℝ, X, Y])
    (hd : dist Q O = r) : Q = Y := by
  obtain ⟨t, rfl⟩ := mem_line hQ
  have h2 := line_dist_sq h.2.1 (touch_inner h) t
  rw [hd] at h2
  have h3 : (1 - t) ^ 2 * ‖X - Y‖ ^ 2 = 0 := by linarith
  have hXY : ‖X - Y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h.1)
  have ht : 1 - t = 0 := by
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact pow_eq_zero_iff two_ne_zero |>.1 h4
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h4) hXY
  have : t = 1 := by linarith
  subst this; simp

lemma touch_sub {X Y O P : Pt} {r : ℝ} (h : Touches X Y O r) (hP : P ∈ line[ℝ, X, Y]) (hPY : P ≠ Y) :
    Touches P Y O r := by
  refine ⟨hPY, h.2.1, fun Q hQ => h.2.2 Q ?_⟩
  exact affineSpan_pair_le_of_mem_of_mem hP (right_mem_affineSpan_pair ℝ X Y) hQ

lemma mem_line_swap {D Z E : Pt} (hD : D ∈ line[ℝ, Z, E]) (hDE : D ≠ E) : Z ∈ line[ℝ, D, E] := by
  obtain ⟨δ, hδ⟩ := mem_line hD
  have h1 : 1 - δ ≠ 0 := by
    intro h0; apply hDE; rw [hδ, show δ = 1 by linarith]; simp
  refine mem_line_of (-δ / (1 - δ)) ?_
  have hc : δ + (-δ / (1 - δ)) * (1 - δ) = 0 := by field_simp; ring
  rw [hδ]
  calc Z = Z + (δ + (-δ / (1 - δ)) * (1 - δ)) • (E - Z) := by rw [hc, zero_smul, add_zero]
    _ = _ := by module

lemma dl (D Z : Pt) (a b : ℝ) : dist (D + a • (Z - D)) (D + b • (Z - D)) = |a - b| * ‖Z - D‖ := by
  rw [dist_eq_norm, show D + a • (Z - D) - (D + b • (Z - D)) = (a - b) • (Z - D) by module, norm_smul,
    Real.norm_eq_abs]

lemma dl0 (D Z : Pt) (a : ℝ) : dist (D + a • (Z - D)) D = |a| * ‖Z - D‖ := by
  rw [dist_eq_norm, show D + a • (Z - D) - D = a • (Z - D) by abel, norm_smul, Real.norm_eq_abs]

lemma dl1 (D Z : Pt) (a : ℝ) : dist (D + a • (Z - D)) Z = |a - 1| * ‖Z - D‖ := by
  rw [dist_eq_norm, show D + a • (Z - D) - Z = (a - 1) • (Z - D) by module, norm_smul, Real.norm_eq_abs]

/-- Prop. 16 of the touching circles, the computation: circle of centre `A`, diameter `GT`, `D` on `GT` produced
beyond `T`, `DZ` touching at `Z`. Points of the line `DZ` are `D + t (Z - D)`. -/
lemma p16 {A G T D Z : Pt} {r : ℝ} (hr : 0 < r) (hG : dist G A = r) (hmid : midpoint ℝ G T = A)
    (hS : Sbtw ℝ G T D) (hT : Touches D Z A r) :
    ∃ δ : ℝ, 1 < δ ∧ 0 < ‖Z - D‖ ∧ dist A T = r ∧ dist T D = (δ - 1) * r ∧
      (∀ t : ℝ, ⟪(D + t • (Z - D)) - G, T - G⟫ = 0 → t * (δ - 1) = δ) ∧
      (∀ t : ℝ, ⟪G - (D + t • (Z - D)), D - Z⟫ = 0 → t * δ = δ + 1) ∧
      (∀ t : ℝ, ⟪(D + t • (Z - D)) - T, T - G⟫ = 0 → t * (δ + 1) = δ) := by
  have hTe : T = (2:ℝ) • A - G := by
    rw [← hmid, midpoint_eq_smul_add, smul_smul, invOf_eq_inv, mul_inv_cancel₀ two_ne_zero, one_smul]
    abel
  obtain ⟨s, hs0, hs1, hsT⟩ := sbtw_param hS
  have hZA : dist Z A = r := hT.2.1
  have hi := touch_inner hT
  obtain ⟨g, rfl⟩ : ∃ g, G = A + g := ⟨G - A, by abel⟩
  obtain ⟨y, rfl⟩ : ∃ y, Z = A + y := ⟨Z - A, by abel⟩
  have hT2 : T = A + (-1:ℝ) • g := by rw [hTe]; module
  subst hT2
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 / s - 1 := ⟨_, rfl⟩
  have hδ1 : 1 < δ := by
    rw [hδ, lt_sub_iff_add_lt, lt_div_iff₀ hs0]; linarith
  have hD : D = A + (-δ) • g := by
    have e : s • (D - (A + g)) = (-2:ℝ) • g := by
      calc s • (D - (A + g)) = (A + g + s • (D - (A + g))) - (A + g) := by abel
        _ = (-2:ℝ) • g := by rw [← hsT]; module
    calc D = (A + g) + s⁻¹ • (s • (D - (A + g))) := by
          rw [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]; abel
      _ = A + (-δ) • g := by rw [e, hδ]; module
  subst hD
  have hgg : ⟪g, g⟫ = r ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← hG, dist_eq_norm, show A + g - A = g by abel]
  have hyy : ⟪y, y⟫ = r ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← hZA, dist_eq_norm, show A + y - A = y by abel]
  obtain ⟨p, hp⟩ : ∃ p, ⟪g, y⟫ = p := ⟨_, rfl⟩
  have hyg : ⟪y, g⟫ = p := by rw [real_inner_comm]; exact hp
  rw [show A + (-δ) • g - (A + y) = (-δ) • g - y by abel, show A + y - A = y by abel,
    inner_sub_left, real_inner_smul_left, hp, hyy] at hi
  have hq : A + y - (A + (-δ) • g) = y + δ • g := by module
  have hqq : ‖y + δ • g‖ ^ 2 = r ^ 2 * (δ ^ 2 - 1) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hgg, hyy, hp, hyg]
    linear_combination (-2) * hi
  have hrr : 0 < r ^ 2 := by positivity
  have hd2 : 0 < δ ^ 2 - 1 := by nlinarith
  have hg' : ‖g‖ = r := by rw [← sq_eq_sq₀ (norm_nonneg _) hr.le, ← real_inner_self_eq_norm_sq, hgg]
  refine ⟨δ, hδ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq]
    have h4 : 0 < ‖y + δ • g‖ ^ 2 := by rw [hqq]; positivity
    rcases (norm_nonneg (y + δ • g)).lt_or_eq with h | h
    · exact h
    · rw [← h] at h4; simp at h4
  · rw [dist_eq_norm, show A - (A + (-1:ℝ) • g) = g by module, hg']
  · rw [dist_eq_norm, show A + (-1:ℝ) • g - (A + (-δ) • g) = (δ - 1) • g by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by linarith), hg']
  · intro t ht
    rw [hq, show A + (-δ) • g + t • (y + δ • g) - (A + g) = (-δ - 1 + t * δ) • g + t • y by module,
      show A + (-1:ℝ) • g - (A + g) = (-2:ℝ) • g by module] at ht
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hgg, hyg] at ht
    have : r ^ 2 * (δ + 1) * (t * (δ - 1) - δ) = 0 := by linear_combination (-δ / 2) * ht + t * hi
    have h3 := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  · intro t ht
    rw [hq, show A + g - (A + (-δ) • g + t • (y + δ • g)) = (1 + δ - t * δ) • g + (-t) • y by module,
      show A + (-δ) • g - (A + y) = (-δ) • g - y by abel] at ht
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hgg, hyy, hp,
      hyg] at ht
    have : r ^ 2 * (δ ^ 2 - 1) * (t * δ - (δ + 1)) = 0 := by linear_combination δ * ht + (2 * t * δ - 1 - δ) * hi
    have h3 := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  · intro t ht
    rw [hq, show A + (-δ) • g + t • (y + δ • g) - (A + (-1:ℝ) • g) = (1 - δ + t * δ) • g + t • y by module,
      show A + (-1:ℝ) • g - (A + g) = (-2:ℝ) • g by module] at ht
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hgg, hyg] at ht
    have : r ^ 2 * (δ - 1) * (t * (δ + 1) - δ) = 0 := by linear_combination (-δ / 2) * ht + t * hi
    have h3 := (mul_eq_zero.1 this).resolve_left (mul_pos hrr (by linarith)).ne'
    linarith

end Ha

/-- `archimedes-construction-of-the-regular-heptagon-p15-16`: For 0 < α < π and R > 0: 2R^2 = R·chord(R, π - α) + chord(R, α/2)^2, chord(R, γ) = 2R sin(γ/2). -/
def c01 : Prop :=
  ∀ R a : ℝ, 0 < R → 0 < a → a < π → 2 * R ^ 2 = R * Ha.chord R (π - a) + Ha.chord R (a / 2) ^ 2

theorem c01_true : c01 := by
  intro R a _ _ _
  have h1 : Real.sin ((π - a) / 2) = Real.cos (a / 2) := by
    rw [show (π - a) / 2 = π / 2 - a / 2 by ring, Real.sin_pi_div_two_sub]
  have h2 : Real.cos (a / 2) = 2 * Real.cos (a / 4) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have hp := Real.sin_sq_add_cos_sq (a / 4)
  simp only [Ha.chord]
  rw [h1, show a / 2 / 2 = a / 4 by ring]
  linear_combination (-2 * R ^ 2) * h2 + (-4 * R ^ 2) * hp

/-- `archimedes-construction-of-the-regular-heptagon-p17`: For any square ABDG (AB, AG sides, BG a diagonal), any Z on BA produced beyond A, H on line AG and T on line BG both on line DZ, with area(triangle ZAH) = area(triangle GTD), and K on line AB, L on line GD with T on KL and KL parallel to AG: AB·KB = ZA², ZK·AK = KB², and AK < ZK, AK < KB, AK < ZA. -/
def c02 : Prop :=
  ∀ A B G D Z H T K L : Pt,
    A ≠ B → ⟪B - A, G - A⟫ = 0 → dist A G = dist A B → D - G = B - A →
    Sbtw ℝ Z A B → H ∈ line[ℝ, A, G] → T ∈ line[ℝ, B, G] → H ∈ line[ℝ, D, Z] → T ∈ line[ℝ, D, Z] →
    area (convexHull ℝ {Z, A, H}) = area (convexHull ℝ {G, T, D}) →
    K ∈ line[ℝ, A, B] → L ∈ line[ℝ, G, D] → T ∈ line[ℝ, K, L] → (∃ c : ℝ, L - K = c • (G - A)) →
    dist A B * dist K B = dist Z A ^ 2 ∧ dist Z K * dist A K = dist K B ^ 2 ∧
      dist A K < dist Z K ∧ dist A K < dist K B ∧ dist A K < dist Z A

theorem c02_true : c02 := by
  intro A B G D Z H T K L hAB hperp hsq hDG hS hH1 hT1 hH2 hT2 harea hK hL hT3 hc
  obtain ⟨c, hc⟩ := hc
  obtain ⟨u, rfl⟩ : ∃ u, B = A + u := ⟨B - A, by abel⟩
  obtain ⟨v, rfl⟩ : ∃ v, G = A + v := ⟨G - A, by abel⟩
  have hD : D = A + u + v := by
    have := sub_eq_iff_eq_add.1 hDG
    rw [this]; abel
  subst hD
  simp only [add_sub_cancel_left] at hperp
  have hu0 : u ≠ 0 := by rintro rfl; exact hAB (by simp)
  have hnv : ‖v‖ = ‖u‖ := by
    rw [dist_eq_norm, dist_eq_norm] at hsq; simpa using hsq
  have huu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu0
  have hvv : ⟪v, v⟫ = ⟪u, u⟫ := by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnv]
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact hperp
  have indep : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have h1 := congrArg (fun w => ⟪w, u⟫) h
    have h2 := congrArg (fun w => ⟪w, v⟫) h
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, hvu, hperp, hvv] at h1 h2
    constructor
    · have : a * ⟪u, u⟫ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right huu.ne'
    · have : b * ⟪u, u⟫ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right huu.ne'
  -- the point Z
  obtain ⟨s, hs0, hs1, hsA⟩ := Ha.sbtw_param hS
  have h1s : (1 - s) ≠ 0 := by intro h; linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s / (1 - s) := ⟨_, rfl⟩
  have hxpos : 0 < x := by rw [hx]; exact div_pos hs0 (by linarith)
  have hZ : Z = A + (-x) • u := by
    have e : (1 - s) • (Z - A) = (-s) • u := by
      have : (1 - s) • (Z - A) - (-s) • u = (Z + s • (A + u - Z)) - A := by module
      rw [← hsA, sub_self] at this; exact sub_eq_zero.1 this
    have : Z - A = (1 - s)⁻¹ • ((-s) • u) := by rw [← e, smul_smul, inv_mul_cancel₀ h1s, one_smul]
    calc Z = A + (Z - A) := by abel
      _ = A + (-x) • u := by rw [this, smul_smul, hx]; congr 2; field_simp
  subst hZ
  -- H
  obtain ⟨h, hh⟩ := Ha.mem_line hH1
  obtain ⟨ρ, hρ⟩ := Ha.mem_line hH2
  have eH := indep (1 - ρ * (1 + x)) (1 - ρ - h) (by
    calc _ = (A + u + v + ρ • (A + (-x) • u - (A + u + v))) - (A + h • (A + v - A)) := by module
      _ = 0 := by rw [← hρ, ← hh, sub_self])
  -- T
  obtain ⟨τ, hτ⟩ := Ha.mem_line hT1
  obtain ⟨σ, hσ⟩ := Ha.mem_line hT2
  have eT := indep ((1 - σ * (1 + x)) - (1 - τ)) ((1 - σ) - τ) (by
    calc _ = (A + u + v + σ • (A + (-x) • u - (A + u + v))) - (A + u + τ • (A + v - (A + u))) := by module
      _ = 0 := by rw [← hσ, ← hτ, sub_self])
  -- K, L
  obtain ⟨k, hk⟩ := Ha.mem_line hK
  obtain ⟨m, hm⟩ := Ha.mem_line hL
  subst hk hm
  have eL := indep (m - k) (1 - c) (by
    calc _ = ((A + v + m • (A + u + v - (A + v))) - (A + k • (A + u - A))) - c • v := by module
      _ = 0 := by rw [hc]; module)
  obtain ⟨μ, hμ⟩ := Ha.mem_line hT3
  have eT2 := indep ((k + μ * (m - k)) - (1 - τ)) (μ - τ) (by
    calc _ = ((A + k • (A + u - A)) + μ • ((A + v + m • (A + u + v - (A + v))) - (A + k • (A + u - A))))
          - (A + u + τ • (A + v - (A + u))) := by module
      _ = 0 := by rw [← hμ, ← hτ, sub_self])
  -- the areas
  have crossLin : ∀ a b c d : ℝ, BookI.Prop39to42Aux.cross (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) * BookI.Prop39to42Aux.cross u v := by
    intro a b c d; simp [BookI.Prop39to42Aux.cross]; ring
  have hX : BookI.Prop39to42Aux.cross u v ≠ 0 := by
    intro h0
    have hl : BookI.Prop39to42Aux.cross u v ^ 2 + ⟪u, v⟫ ^ 2 = ⟪u, u⟫ * ⟪v, v⟫ := by
      rw [Ha.inner2, Ha.inner2, Ha.inner2]; simp [BookI.Prop39to42Aux.cross]; ring
    rw [h0, hperp, hvv] at hl
    nlinarith
  rw [BookI.Prop39to42Aux.area_tri, BookI.Prop39to42Aux.area_tri] at harea
  have harea2 := mul_right_cancel₀ BookI.Prop39to42Aux.area_T0_pos.ne' harea
  rw [show A + (-x) • u - A = (-x) • u + (0:ℝ) • v by module,
    show H - A = (0:ℝ) • u + h • v by rw [hh]; module,
    show A + v - T = (τ - 1) • u + (1 - τ) • v by rw [hτ]; module,
    show A + u + v - T = τ • u + (1 - τ) • v by rw [hτ]; module, crossLin, crossLin, abs_mul, abs_mul]
    at harea2
  have harea3 := mul_right_cancel₀ (abs_ne_zero.2 hX) harea2
  rw [show -x * h - 0 * 0 = -(x * h) by ring, show (τ - 1) * (1 - τ) - (1 - τ) * τ = -(1 - τ) by ring,
    abs_neg, abs_neg] at harea3
  -- the scalars
  have A1 : h * (1 + x) - x = 0 := by linear_combination (-(1 + x)) * eH.2 + eH.1
  have hmk : m = k := by linarith [eL.1]
  have hμτ : μ = τ := by linarith [eT2.2]
  subst m μ
  have hkσ : k = σ := by linarith [eT2.1, eT.2]
  have A3 : σ * (2 + x) - 1 = 0 := by linear_combination -eT.1 - eT.2
  have hσpos : 0 < σ := by nlinarith
  have hρ' : ρ * (1 + x) = 1 := by linarith [eH.1]
  have hhpos : 0 < h := by
    have : h * (1 + x) = x := by linarith [A1]
    nlinarith
  have hτ' : 1 - τ = σ := by linarith [eT.2]
  rw [hτ', abs_of_pos (mul_pos hxpos hhpos), abs_of_pos hσpos] at harea3
  have A2 : x * h - σ = 0 := by linarith
  have hcub : x ^ 2 * (2 + x) = 1 + x := by
    linear_combination (-x * (2 + x)) * A1 + ((1 + x) * (2 + x)) * A2 + (1 + x) * A3
  subst hkσ
  have hk1 : 1 - k = x ^ 2 := by
    have : (2 + x) * ((1 - k) - x ^ 2) = 0 := by linear_combination -A3 - hcub
    have := (mul_eq_zero.1 this).resolve_left (by linarith)
    linarith
  have hk2 : 2 * k < 1 := by nlinarith
  have hkx : k < x := by nlinarith
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have dAB : dist A (A + u) = ‖u‖ := by rw [dist_eq_norm]; simp
  have dKB : dist (A + k • (A + u - A)) (A + u) = (1 - k) * ‖u‖ := by
    rw [dist_eq_norm, show A + k • (A + u - A) - (A + u) = (k - 1) • u by module, norm_smul,
      Real.norm_eq_abs, abs_of_neg (by linarith : k - 1 < 0)]; ring
  have dZA : dist (A + (-x) • u) A = x * ‖u‖ := by
    rw [dist_eq_norm, show A + (-x) • u - A = (-x) • u by abel, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos hxpos]
  have dZK : dist (A + (-x) • u) (A + k • (A + u - A)) = (x + k) * ‖u‖ := by
    rw [dist_eq_norm, show A + (-x) • u - (A + k • (A + u - A)) = (-(x + k)) • u by module, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  have dAK : dist A (A + k • (A + u - A)) = k * ‖u‖ := by
    rw [dist_eq_norm, show A - (A + k • (A + u - A)) = (-k) • u by module, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos hσpos]
  rw [dAB, dKB, dZA, dZK, dAK, hk1]
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · have : (x + k) * k = (1 - k) ^ 2 := by linear_combination A3
    rw [← hk1]; linear_combination ‖u‖ ^ 2 * this
  · exact mul_lt_mul_of_pos_right (by linarith) hn
  · exact mul_lt_mul_of_pos_right (by linarith) hn
  · exact mul_lt_mul_of_pos_right hkx hn

/-- `archimedes-construction-of-the-regular-heptagon-p18`: For any segment AB there exist G, D, E, the circle centre O through A, E, B, and Z, H on EG, ED on that circle with the arcs AZ, ZH, EB of 2π/7 and AE, HB of 4π/7. -/
def c03 : Prop :=
  ∀ A B : Pt, A ≠ B → ∃ G D E O Z H : Pt,
    Sbtw ℝ A G B ∧ Sbtw ℝ G D B ∧ dist A D * dist G D = dist D B ^ 2 ∧
    dist G B * dist D B = dist A G ^ 2 ∧ dist G D < dist A G ∧ dist G D < dist D B ∧
    dist G E = dist A G ∧ dist D E = dist D B ∧ E ∉ line[ℝ, A, B] ∧
    dist O A = dist O E ∧ dist O B = dist O E ∧
    Z ∈ line[ℝ, E, G] ∧ Z ≠ E ∧ dist O Z = dist O E ∧ H ∈ line[ℝ, E, D] ∧ H ≠ E ∧ dist O H = dist O E ∧
    ∠ A O Z = 2 * π / 7 ∧ ∠ Z O H = 2 * π / 7 ∧ ∠ E O B = 2 * π / 7 ∧
    ∠ A O E = 4 * π / 7 ∧ ∠ H O B = 4 * π / 7

/-- `archimedes-on-touching-circles-p01`: For n ≥ 3 circles (O i, r i), consecutive ones touching externally, centres in order on one line, and a line through a point Z of the line of centres outside the segment of centres touching every circle: circle i : circle i+1 = circle i+1 : circle i+2 for every i (circles compared by area). -/
def c04 : Prop :=
  ∀ (n : ℕ) (O : ℕ → Pt) (r : ℕ → ℝ) (Z Y : Pt), 3 ≤ n → (∀ i < n, 0 < r i) →
    (∀ i, i + 1 < n → dist (O i) (O (i + 1)) = r i + r (i + 1)) →
    (∀ i, i + 2 < n → Sbtw ℝ (O i) (O (i + 1)) (O (i + 2))) →
    Z ∈ line[ℝ, O 0, O 1] → ¬ Wbtw ℝ (O 0) Z (O (n - 1)) → Z ≠ Y →
    (∀ i < n, Ha.LineTouches line[ℝ, Z, Y] (O i) (r i)) →
    ∀ i, i + 2 < n → Ha.circ (O i) (r i) / Ha.circ (O (i + 1)) (r (i + 1)) =
      Ha.circ (O (i + 1)) (r (i + 1)) / Ha.circ (O (i + 2)) (r (i + 2))

/-- `archimedes-on-touching-circles-p01b`: For n ≥ 3 circles, consecutive ones touching externally, centres in order on one line, in continued proportion: a line through a point Z of the line of centres outside the segment of centres that touches two consecutive circles touches every circle. -/
def c05 : Prop :=
  ∀ (n : ℕ) (O : ℕ → Pt) (r : ℕ → ℝ) (Z Y : Pt), 3 ≤ n → (∀ i < n, 0 < r i) →
    (∀ i, i + 1 < n → dist (O i) (O (i + 1)) = r i + r (i + 1)) →
    (∀ i, i + 2 < n → Sbtw ℝ (O i) (O (i + 1)) (O (i + 2))) →
    (∀ i, i + 2 < n → Ha.circ (O i) (r i) / Ha.circ (O (i + 1)) (r (i + 1)) =
      Ha.circ (O (i + 1)) (r (i + 1)) / Ha.circ (O (i + 2)) (r (i + 2))) →
    Z ∈ line[ℝ, O 0, O 1] → ¬ Wbtw ℝ (O 0) Z (O (n - 1)) → Z ≠ Y →
    ∀ j, j + 1 < n → Ha.LineTouches line[ℝ, Z, Y] (O j) (r j) →
      Ha.LineTouches line[ℝ, Z, Y] (O (j + 1)) (r (j + 1)) →
      ∀ k < n, Ha.LineTouches line[ℝ, Z, Y] (O k) (r k)

/-- `archimedes-on-touching-circles-p02`: For any number (at least 3) of consecutive externally touching circles with centres in order on one line, if a line from a point of the line of centres produced touches all of them, the circles are in continued proportion. -/
def c06 : Prop :=
  ∀ (n : ℕ) (O : ℕ → Pt) (r : ℕ → ℝ) (Z Y : Pt), 3 ≤ n → (∀ i < n, 0 < r i) →
    (∀ i, i + 1 < n → dist (O i) (O (i + 1)) = r i + r (i + 1)) →
    (∀ i, i + 2 < n → Sbtw ℝ (O i) (O (i + 1)) (O (i + 2))) →
    Z ∈ line[ℝ, O 0, O 1] → ¬ Wbtw ℝ (O 0) Z (O (n - 1)) → Z ≠ Y →
    (∀ i < n, Ha.LineTouches line[ℝ, Z, Y] (O i) (r i)) →
    ∀ i, i + 2 < n → Ha.circ (O i) (r i) / Ha.circ (O (i + 1)) (r (i + 1)) =
      Ha.circ (O (i + 1)) (r (i + 1)) / Ha.circ (O (i + 2)) (r (i + 2))

/-- `archimedes-on-touching-circles-p03`: For any number (at least 3) of consecutive touching circles in continued proportion, centres in order on one line, a line from a point of the line of centres produced touching two consecutive circles touches all the others. -/
def c07 : Prop :=
  ∀ (n : ℕ) (O : ℕ → Pt) (r : ℕ → ℝ) (Z Y : Pt), 3 ≤ n → (∀ i < n, 0 < r i) →
    (∀ i, i + 1 < n → dist (O i) (O (i + 1)) = r i + r (i + 1)) →
    (∀ i, i + 2 < n → Sbtw ℝ (O i) (O (i + 1)) (O (i + 2))) →
    (∀ i, i + 2 < n → Ha.circ (O i) (r i) / Ha.circ (O (i + 1)) (r (i + 1)) =
      Ha.circ (O (i + 1)) (r (i + 1)) / Ha.circ (O (i + 2)) (r (i + 2))) →
    Z ∈ line[ℝ, O 0, O 1] → ¬ Wbtw ℝ (O 0) Z (O (n - 1)) → Z ≠ Y →
    ∀ j, j + 1 < n → Ha.LineTouches line[ℝ, Z, Y] (O j) (r j) →
      Ha.LineTouches line[ℝ, Z, Y] (O (j + 1)) (r (j + 1)) →
      ∀ k < n, Ha.LineTouches line[ℝ, Z, Y] (O k) (r k)

/-- `archimedes-on-touching-circles-p03-cor`: If circles (O₁, r₁), (O₂, r₂) touch externally (O₁O₂ = r₁ + r₂) and a line touches the first at T and the second at K, then 2r₁ : TK = TK : 2r₂. -/
def c08 : Prop :=
  ∀ (O₁ O₂ T K : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → dist O₁ O₂ = r₁ + r₂ →
    Ha.Touches K T O₁ r₁ → Ha.Touches T K O₂ r₂ → (2 * r₁) / dist T K = dist T K / (2 * r₂)

theorem c08_true : c08 := by
  intro O₁ O₂ T K r₁ r₂ h1 h2 hO hT hK
  have i1 := Ha.touch_inner hT
  have i2 := Ha.touch_inner hK
  have ha : ⟪O₁ - T, T - K⟫ = 0 := by
    rw [show O₁ - T = -(T - O₁) by abel, show T - K = -(K - T) by abel, inner_neg_left, inner_neg_right,
      neg_neg, real_inner_comm]
    exact i1
  have hb : ⟪K - O₂, T - K⟫ = 0 := by rw [real_inner_comm]; exact i2
  have hd : T - K ≠ 0 := sub_ne_zero.mpr (Ne.symm hT.1)
  have hP := Ha.perp2 ha hb hd
  have hA2 : ⟪O₁ - T, O₁ - T⟫ = r₁ ^ 2 := by rw [← Ha.dsq, dist_comm, hT.2.1]
  have hB2 : ⟪K - O₂, K - O₂⟫ = r₂ ^ 2 := by rw [← Ha.dsq, hK.2.1]
  have hsum : ⟪O₁ - O₂, O₁ - O₂⟫ = (r₁ + r₂) ^ 2 := by rw [← Ha.dsq, hO]
  have ha' : ⟪T - K, O₁ - T⟫ = 0 := by rw [real_inner_comm]; exact ha
  have hb' : ⟪T - K, K - O₂⟫ = 0 := by rw [real_inner_comm]; exact hb
  have hba : ⟪K - O₂, O₁ - T⟫ = ⟪O₁ - T, K - O₂⟫ := real_inner_comm _ _
  rw [show O₁ - O₂ = (O₁ - T) + (T - K) + (K - O₂) by abel] at hsum
  simp only [inner_add_left, inner_add_right, ha, hb, ha', hb', hba, hA2, hB2] at hsum
  set P := ⟪O₁ - T, K - O₂⟫
  set D2 := ⟪T - K, T - K⟫
  have hD2 : 0 < D2 := by
    rw [show D2 = ‖T - K‖ ^ 2 from real_inner_self_eq_norm_sq _]; exact pow_pos (norm_pos_iff.mpr hd) 2
  rw [hA2, hB2] at hP
  have hP' : P = -(r₁ * r₂) := by
    have : (P - r₁ * r₂) * (P + r₁ * r₂) = 0 := by linear_combination hP
    rcases mul_eq_zero.1 this with h | h
    · exfalso; nlinarith
    · linarith
  have hTK : dist T K ^ 2 = 4 * r₁ * r₂ := by rw [Ha.dsq]; nlinarith
  have hpos : 0 < dist T K := dist_pos.mpr (Ne.symm hT.1)
  rw [div_eq_div_iff hpos.ne' (by positivity)]
  nlinarith

/-- `archimedes-on-touching-circles-p04`: For circles (A, rA), (B, rB) and Z on line AB outside segment AB, if a line from Z touches circle B at E and circle A at H (H on line ZE), then circle A : circle B = ZH² : ZE². -/
def c09 : Prop :=
  ∀ (A B Z E H : Pt) (rA rB : ℝ), 0 < rA → 0 < rB → Z ∈ line[ℝ, A, B] → ¬ Wbtw ℝ A Z B →
    Ha.Touches Z E B rB → Ha.Touches Z H A rA → H ∈ line[ℝ, Z, E] →
    Ha.circ A rA / Ha.circ B rB = dist Z H ^ 2 / dist Z E ^ 2

theorem c09_true : c09 := by
  intro A B Z E H rA rB hA hB hZ _ hTE hTH hH
  obtain ⟨z, hz⟩ := Ha.mem_line hZ
  obtain ⟨s, hs⟩ := Ha.mem_line hH
  have i1 := Ha.touch_inner hTE
  have i2 := Ha.touch_inner hTH
  have p1 := Ha.touch_pyth hTE
  have p2 := Ha.touch_pyth hTH
  set g := B - A with hg
  set e := E - Z with he
  have hs0 : s ≠ 0 := by
    rintro rfl; apply hTH.1; rw [hs]; simp
  have he0 : e ≠ 0 := sub_ne_zero.mpr (Ne.symm hTE.1)
  have q1 : Z - E = -e := by rw [he]; abel
  have q2 : E - B = e + (z - 1) • g := by rw [he, hg, hz]; module
  have q3 : Z - H = -(s • e) := by rw [hs, he]; abel
  have q4 : H - A = z • g + s • e := by rw [hs, he, hg, hz]; module
  have q5 : Z - A = z • g := by rw [hz, hg]; abel
  have q6 : Z - B = (z - 1) • g := by rw [hz, hg]; module
  rw [q1, q2] at i1
  rw [q3, q4] at i2
  have hge : ⟪g, e⟫ = ⟪e, g⟫ := real_inner_comm _ _
  simp only [inner_neg_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hge] at i1 i2
  rw [Ha.dsq, Ha.dsq, q6, q1] at p1
  rw [Ha.dsq, Ha.dsq, q5, q3] at p2
  simp only [inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right, neg_neg] at p1 p2
  set E2 := ⟪e, e⟫
  set G2 := ⟪g, g⟫
  set p := ⟪e, g⟫
  have hE2 : 0 < E2 := by
    simp only [E2]; rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr he0) 2
  have hzp : z * p + s * E2 = 0 := by
    have : s * (z * p + s * E2) = 0 := by linear_combination -i2
    exact (mul_eq_zero.1 this).resolve_left hs0
  have hk : z + s * (1 - z) = 0 := by
    have : E2 * (z + s * (1 - z)) = 0 := by linear_combination (1 - z) * hzp - z * i1 + s * 0
    exact (mul_eq_zero.1 this).resolve_left hE2.ne'
  have dZH : dist Z H ^ 2 = s ^ 2 * E2 := by
    rw [Ha.dsq, q3]; simp only [inner_neg_left, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, neg_neg]; ring
  have dZE : dist Z E ^ 2 = E2 := by rw [Ha.dsq, q1]; simp [E2]
  rw [Ha.circ_div hA.le hB.le, dZH, dZE]
  have hrB : rB ^ 2 = (z - 1) ^ 2 * G2 - E2 := by linarith
  have hrA : rA ^ 2 = z ^ 2 * G2 - s ^ 2 * E2 := by linarith
  rw [div_eq_div_iff (by positivity) hE2.ne', hrA, hrB]
  linear_combination (G2 * E2 * (z - s * (1 - z))) * hk

/-- `archimedes-on-touching-circles-p05`: For any chain of externally touching circles (i = 0..n, n >= 2) with centres in order on one line and in continued proportion, if the line from centre i+1 touches circle i at T i, then circle i : circle i+1 = (O(i+1)T i)^2 : (O(i+2)T(i+1))^2. -/
def c10 : Prop :=
  ∀ (n : ℕ) (O : ℕ → Pt) (r : ℕ → ℝ) (T : ℕ → Pt), 2 ≤ n → (∀ i ≤ n, 0 < r i) →
    (∀ i < n, dist (O i) (O (i + 1)) = r i + r (i + 1)) →
    (∀ i, i + 2 ≤ n → Sbtw ℝ (O i) (O (i + 1)) (O (i + 2))) →
    (∀ i, i + 2 ≤ n → Ha.circ (O i) (r i) / Ha.circ (O (i + 1)) (r (i + 1)) =
      Ha.circ (O (i + 1)) (r (i + 1)) / Ha.circ (O (i + 2)) (r (i + 2))) →
    (∀ i < n, Ha.Touches (O (i + 1)) (T i) (O i) (r i)) →
    ∀ i, i + 2 ≤ n → Ha.circ (O i) (r i) / Ha.circ (O (i + 1)) (r (i + 1)) =
      dist (O (i + 1)) (T i) ^ 2 / dist (O (i + 2)) (T (i + 1)) ^ 2

theorem c10_true : c10 := by
  intro n O r T _ hr hd _ hcp hT i hi
  have hA : 0 < r i := hr i (by omega)
  have hB : 0 < r (i + 1) := hr (i + 1) (by omega)
  have hC : 0 < r (i + 2) := hr (i + 2) (by omega)
  have h1 := hcp i hi
  rw [Ha.circ_div hA.le hB.le, Ha.circ_div hB.le hC.le] at h1
  rw [Ha.circ_div hA.le hB.le]
  have pT : dist (O (i + 1)) (O i) ^ 2 = dist (O (i + 1)) (T i) ^ 2 + r i ^ 2 :=
    Ha.touch_pyth (hT i (by omega))
  have pK : dist (O (i + 2)) (O (i + 1)) ^ 2 = dist (O (i + 2)) (T (i + 1)) ^ 2 + r (i + 1) ^ 2 :=
    Ha.touch_pyth (hT (i + 1) (by omega))
  have dT : dist (O i) (O (i + 1)) = r i + r (i + 1) := hd i (by omega)
  have dK : dist (O (i + 1)) (O (i + 2)) = r (i + 1) + r (i + 2) := hd (i + 1) (by omega)
  rw [dist_comm, dT] at pT
  rw [dist_comm, dK] at pK
  have e1 : r i * r (i + 2) = r (i + 1) ^ 2 := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1
    have : (r i * r (i + 2) - r (i + 1) ^ 2) * (r i * r (i + 2) + r (i + 1) ^ 2) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith [mul_pos hA hC]
  have hBT : dist (O (i + 1)) (T i) ^ 2 = 2 * r i * r (i + 1) + r (i + 1) ^ 2 := by linarith
  have hCK : dist (O (i + 2)) (T (i + 1)) ^ 2 = 2 * r (i + 1) * r (i + 2) + r (i + 2) ^ 2 := by linarith
  rw [hBT, hCK, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 * r i * r (i + 1) + r i * r (i + 2) + r (i + 1) ^ 2) * e1

/-- `archimedes-on-touching-circles-p05-cor`: For the four circles A, B, C, D of Prop. 5's figure, with tangents BT, CK, DL from the centres on one side of the line of centres: BT, CK, DL are in continued proportion and parallel, AT, BK, CL are parallel, the angles at T, K, L are right and the angles TBA, KCB, LDC are equal. -/
def c11 : Prop :=
  ∀ (A B C D T K L : Pt) (rA rB rC rD : ℝ), 0 < rA → 0 < rB → 0 < rC → 0 < rD →
    dist A B = rA + rB → dist B C = rB + rC → dist C D = rC + rD → Sbtw ℝ A B C → Sbtw ℝ B C D →
    Ha.circ A rA / Ha.circ B rB = Ha.circ B rB / Ha.circ C rC →
    Ha.circ B rB / Ha.circ C rC = Ha.circ C rC / Ha.circ D rD →
    Ha.Touches B T A rA → Ha.Touches C K B rB → Ha.Touches D L C rC →
    (line[ℝ, A, B]).SSameSide T K → (line[ℝ, A, B]).SSameSide K L →
    dist B T / dist C K = dist C K / dist D L ∧
      (line[ℝ, B, T]).Parallel (line[ℝ, C, K]) ∧ (line[ℝ, C, K]).Parallel (line[ℝ, D, L]) ∧
      (line[ℝ, A, T]).Parallel (line[ℝ, B, K]) ∧ (line[ℝ, B, K]).Parallel (line[ℝ, C, L]) ∧
      ∠ A T B = π / 2 ∧ ∠ B K C = π / 2 ∧ ∠ C L D = π / 2 ∧
      ∠ T B A = ∠ K C B ∧ ∠ K C B = ∠ L D C

/-- `archimedes-on-touching-circles-p06`: For any chain of circles as in c10, with tangents from the far ends F(i+1) of the diameters to circle i at T i: circle i : circle i+1 = (F(i+1)T i)^2 : (F(i+2)T(i+1))^2; and if all contact points lie on one side of the line of centres, the tangents are parallel and in continued proportion. -/
def c12 : Prop :=
  ∀ (n : ℕ) (O : ℕ → Pt) (r : ℕ → ℝ) (T : ℕ → Pt), 2 ≤ n → (∀ i ≤ n, 0 < r i) →
    (∀ i < n, dist (O i) (O (i + 1)) = r i + r (i + 1)) →
    (∀ i, i + 2 ≤ n → Sbtw ℝ (O i) (O (i + 1)) (O (i + 2))) →
    (∀ i, i + 2 ≤ n → Ha.circ (O i) (r i) / Ha.circ (O (i + 1)) (r (i + 1)) =
      Ha.circ (O (i + 1)) (r (i + 1)) / Ha.circ (O (i + 2)) (r (i + 2))) →
    let F : ℕ → Pt := fun j => O j + (r j / (r (j - 1) + r j)) • (O j - O (j - 1))
    (∀ i < n, Ha.Touches (F (i + 1)) (T i) (O i) (r i)) →
    (∀ i, i + 2 ≤ n → Ha.circ (O i) (r i) / Ha.circ (O (i + 1)) (r (i + 1)) =
      dist (F (i + 1)) (T i) ^ 2 / dist (F (i + 2)) (T (i + 1)) ^ 2) ∧
    ((∀ i < n, (line[ℝ, O 0, O 1]).SSameSide (T i) (T 0)) →
      (∀ i, i + 2 ≤ n → (line[ℝ, F (i + 1), T i]).Parallel (line[ℝ, F (i + 2), T (i + 1)])) ∧
      (∀ i, i + 3 ≤ n → dist (F (i + 1)) (T i) / dist (F (i + 2)) (T (i + 1)) =
        dist (F (i + 2)) (T (i + 1)) / dist (F (i + 3)) (T (i + 2))))

/-- `archimedes-on-touching-circles-p07`: For circles (A + r i u, r i), i = 0..n, n >= 2, u a unit vector, touching internally at A, consecutive radii unequal, in continued proportion, with tangents from A + 2 r(i+1) u to circle i at T i: circle i : circle i+1 = (tangent i)^2 : (tangent i+1)^2. -/
def c13 : Prop :=
  ∀ (n : ℕ) (A u : Pt) (r : ℕ → ℝ) (T : ℕ → Pt), 2 ≤ n → ‖u‖ = 1 →
    (∀ i ≤ n, 0 < r i) → (∀ i < n, r i ≠ r (i + 1)) →
    (∀ i, i + 2 ≤ n → Ha.circ (A + r i • u) (r i) / Ha.circ (A + r (i + 1) • u) (r (i + 1)) =
      Ha.circ (A + r (i + 1) • u) (r (i + 1)) / Ha.circ (A + r (i + 2) • u) (r (i + 2))) →
    (∀ i < n, Ha.Touches (A + (2 * r (i + 1)) • u) (T i) (A + r i • u) (r i)) →
    ∀ i, i + 2 ≤ n → Ha.circ (A + r i • u) (r i) / Ha.circ (A + r (i + 1) • u) (r (i + 1)) =
      dist (A + (2 * r (i + 1)) • u) (T i) ^ 2 / dist (A + (2 * r (i + 2)) • u) (T (i + 1)) ^ 2

theorem c13_true : c13 := by
  intro n A u r T _ hu hr hne hcp hT i hi
  have ha : 0 < r i := hr i (by omega)
  have hb : 0 < r (i + 1) := hr (i + 1) (by omega)
  have hc : 0 < r (i + 2) := hr (i + 2) (by omega)
  have hbc : r (i + 1) ≠ r (i + 2) := hne (i + 1) (by omega)
  have dd : ∀ x y : ℝ, dist (A + x • u) (A + y • u) ^ 2 = (x - y) ^ 2 := by
    intro x y
    rw [dist_eq_norm, show A + x • u - (A + y • u) = (x - y) • u by module, norm_smul, hu, mul_one,
      Real.norm_eq_abs, sq_abs]
  have h1 := hcp i hi
  rw [Ha.circ_div ha.le hb.le, Ha.circ_div hb.le hc.le] at h1
  rw [Ha.circ_div ha.le hb.le]
  have p1 : dist (A + (2 * r (i + 1)) • u) (A + r i • u) ^ 2 =
      dist (A + (2 * r (i + 1)) • u) (T i) ^ 2 + r i ^ 2 := Ha.touch_pyth (hT i (by omega))
  have p2 : dist (A + (2 * r (i + 2)) • u) (A + r (i + 1) • u) ^ 2 =
      dist (A + (2 * r (i + 2)) • u) (T (i + 1)) ^ 2 + r (i + 1) ^ 2 := Ha.touch_pyth (hT (i + 1) (by omega))
  rw [dd] at p1 p2
  have e1 : r i * r (i + 2) = r (i + 1) ^ 2 := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1
    have : (r i * r (i + 2) - r (i + 1) ^ 2) * (r i * r (i + 2) + r (i + 1) ^ 2) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith [mul_pos ha hc]
  have q1 : dist (A + (2 * r (i + 1)) • u) (T i) ^ 2 = 4 * r (i + 1) * (r (i + 1) - r i) := by linarith
  have q2 : dist (A + (2 * r (i + 2)) • u) (T (i + 1)) ^ 2 = 4 * r (i + 2) * (r (i + 2) - r (i + 1)) := by
    linarith
  have hq2 : 4 * r (i + 2) * (r (i + 2) - r (i + 1)) ≠ 0 :=
    mul_ne_zero (by positivity) (sub_ne_zero.2 (Ne.symm hbc))
  rw [q1, q2, div_eq_div_iff (by positivity) hq2]
  linear_combination (4 * r i * r (i + 2) + 4 * r (i + 1) ^ 2 - 4 * r i * r (i + 1)) * e1

/-- `archimedes-on-touching-circles-p08`: If GE touches circle (A, rA) at E, DZ touches circle (B, rB) at Z, and angle AGE = angle BDZ, then circle A : circle B = GE² : DZ². -/
def c14 : Prop :=
  ∀ (A B G D E Z : Pt) (rA rB : ℝ), 0 < rA → 0 < rB → Ha.Touches G E A rA → Ha.Touches D Z B rB →
    ∠ A G E = ∠ B D Z → Ha.circ A rA / Ha.circ B rB = dist G E ^ 2 / dist D Z ^ 2

theorem c14_true : c14 := by
  intro A B G D E Z rA rB hA hB hT1 hT2 hang
  have right : ∀ {X Y O : Pt} {r : ℝ}, Ha.Touches X Y O r → ∠ O Y X = π / 2 := by
    intro X Y O r h
    have i := Ha.touch_inner h
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      vsub_eq_sub, vsub_eq_sub, show O - Y = -(Y - O) by abel, inner_neg_left, real_inner_comm, i, neg_zero]
  have t1 := EuclideanGeometry.tan_angle_mul_dist_of_angle_eq_pi_div_two (right hT1) (Or.inr hT1.1)
  have t2 := EuclideanGeometry.tan_angle_mul_dist_of_angle_eq_pi_div_two (right hT2) (Or.inr hT2.1)
  rw [dist_comm A E, hT1.2.1, angle_comm] at t1
  rw [dist_comm B Z, hT2.2.1, angle_comm, ← hang] at t2
  rw [Ha.circ_div hA.le hB.le, ← t1, ← t2]
  have hDZ : dist D Z ≠ 0 := dist_ne_zero.mpr hT2.1
  have htan : Real.tan (∠ A G E) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at t2; linarith
  field_simp

/-- `archimedes-on-touching-circles-p09`: Two circles (A, rA), (B, rB) touching externally at G; D, E the far ends of the line of centres; if the tangent DH to circle B and the tangent EZ to circle A cross within both segments, then circle A : circle B = (DH^2 / EZ^2)^2. -/
def c15 : Prop :=
  ∀ (A B G D E H Z : Pt) (rA rB : ℝ), 0 < rA → 0 < rB → dist A B = rA + rB → dist G A = rA →
    dist G B = rB → Sbtw ℝ D A B → dist D A = rA → Sbtw ℝ A B E → dist E B = rB →
    Ha.Touches D H B rB → Ha.Touches E Z A rA → (∃ X : Pt, Wbtw ℝ D X H ∧ Wbtw ℝ E X Z) →
    Ha.circ A rA / Ha.circ B rB = (dist D H ^ 2 / dist E Z ^ 2) ^ 2

theorem c15_true : c15 := by
  intro A B G D E H Z rA rB hA hB hAB _ _ hD hDA hE hEB hT1 hT2 _
  have w1 := hD.wbtw.dist_add_dist
  have w2 := hE.wbtw.dist_add_dist
  have p1 := Ha.touch_pyth hT1
  have p2 := Ha.touch_pyth hT2
  rw [← w1, hDA, hAB] at p1
  rw [dist_comm E A, ← w2, dist_comm B E, hEB, hAB] at p2
  have hDH : dist D H ^ 2 = 4 * rA * (rA + rB) := by linarith
  have hEZ : dist E Z ^ 2 = 4 * rB * (rA + rB) := by linarith
  rw [Ha.circ_div hA.le hB.le, hDH, hEZ]
  field_simp

/-- `archimedes-on-touching-circles-p10`: For a circle of centre O with diameter AB, G on the tangent at A, and D the second point where BG meets the circle: GB·BD = AB². -/
def c16 : Prop :=
  ∀ (O A B G D : Pt) (r : ℝ), 0 < r → dist A O = r → midpoint ℝ A B = O → Ha.Touches G A O r →
    D ∈ line[ℝ, B, G] → dist D O = r → D ≠ B → dist G B * dist B D = dist A B ^ 2

theorem c16_true : c16 := by
  intro O A B G D r hr hA hmid hT hD hDO hDB
  exact Ha.p10 hr hA hmid hT hD hDO hDB

/-- `archimedes-on-touching-circles-p10-cor`: In the configuration of c16, for any two lines BG₁, BG₂ to the tangent at A meeting the circle again at D₁, D₂: G₁B·BD₁ = AB², G₂B·BD₂ = AB², and G₁B·BD₁ = G₂B·BD₂. -/
def c17 : Prop :=
  ∀ (O A B G₁ D₁ G₂ D₂ : Pt) (r : ℝ), 0 < r → dist A O = r → midpoint ℝ A B = O →
    Ha.Touches G₁ A O r → D₁ ∈ line[ℝ, B, G₁] → dist D₁ O = r → D₁ ≠ B →
    Ha.Touches G₂ A O r → D₂ ∈ line[ℝ, B, G₂] → dist D₂ O = r → D₂ ≠ B →
    dist G₁ B * dist B D₁ = dist A B ^ 2 ∧ dist G₂ B * dist B D₂ = dist A B ^ 2 ∧
      dist G₁ B * dist B D₁ = dist G₂ B * dist B D₂

theorem c17_true : c17 := by
  intro O A B G₁ D₁ G₂ D₂ r hr hA hmid hT1 hD1 hDO1 hDB1 hT2 hD2 hDO2 hDB2
  have e1 := Ha.p10 hr hA hmid hT1 hD1 hDO1 hDB1
  have e2 := Ha.p10 hr hA hmid hT2 hD2 hDO2 hDB2
  exact ⟨e1, e2, e1.trans e2.symm⟩

/-- `archimedes-on-touching-circles-p11`: For a circle of centre A, radius r, diameter BG, DB touching at B, DE a second tangent touching at E ≠ B and meeting line BG at Z: DE·EZ = ZB·BA and DZ·ZE = BZ·ZA. -/
def c18 : Prop :=
  ∀ (A B G D E Z : Pt) (r : ℝ), 0 < r → dist B A = r → midpoint ℝ B G = A → Ha.Touches D B A r →
    Ha.Touches D E A r → E ≠ B → Z ∈ line[ℝ, D, E] → Z ∈ line[ℝ, B, G] →
    dist D E * dist E Z = dist Z B * dist B A ∧ dist D Z * dist Z E = dist B Z * dist Z A

theorem c18_true : c18 := by
  intro A B G D E Z r hr hB hmid hT1 hT2 hEB hZ1 hZ2
  have hG : G = (2:ℝ) • A - B := by
    rw [← hmid, midpoint_eq_smul_add, smul_smul, invOf_eq_inv, mul_inv_cancel₀ two_ne_zero, one_smul]
    abel
  obtain ⟨t, ht⟩ := Ha.mem_line hZ2
  have hZ3 : Z ∈ line[ℝ, A, B] := Ha.mem_line_of (1 - 2 * t) (by rw [ht, hG]; module)
  obtain ⟨h1, h2⟩ := Ha.p11 hr hB hT1 hT2 hEB hZ1 hZ3
  rw [dist_comm D E, dist_comm E Z, dist_comm Z B, dist_comm B A, dist_comm D Z, dist_comm Z A]
  rw [dist_comm E Z, dist_comm Z B] at h2
  constructor
  · linarith [mul_comm (dist E D) (dist Z E), mul_comm (dist B Z) (dist A B)]
  · linarith [mul_comm (dist Z D) (dist Z E), mul_comm (dist B Z) (dist A Z)]

/-- `archimedes-on-touching-circles-p12`: For a circle of centre A, radius r, DG touching at G, DE a second tangent touching at E ≠ G and meeting line AG at Z: ZE·ED = AG·GZ and EZ·ZD = AZ·ZG. -/
def c19 : Prop :=
  ∀ (A G D E Z : Pt) (r : ℝ), 0 < r → dist G A = r → Ha.Touches D G A r → Ha.Touches D E A r → E ≠ G →
    Z ∈ line[ℝ, D, E] → Z ∈ line[ℝ, A, G] →
    dist Z E * dist E D = dist A G * dist G Z ∧ dist E Z * dist Z D = dist A Z * dist Z G

theorem c19_true : c19 := by
  intro A G D E Z r hr hG hT1 hT2 hEG hZ1 hZ2
  exact Ha.p11 hr hG hT1 hT2 hEG hZ1 hZ2

/-- `archimedes-on-touching-circles-p13`: Circles (A,R) > (B,r) touching internally at G, common tangent at G; from Z on the line of centres tangents ZE, ZE' meeting it at D, D': circle A : circle B = (ZE·ED / (ZE'·E'D'))^2. -/
def c20 : Prop :=
  ∀ (A B G X Z E D E' D' : Pt) (R r : ℝ), 0 < r → r < R → dist A B = R - r → dist G A = R → dist G B = r →
    Ha.Touches X G A R → Z ∈ line[ℝ, A, B] →
    Ha.Touches Z E A R → D ∈ line[ℝ, Z, E] → D ∈ line[ℝ, X, G] →
    Ha.Touches Z E' B r → D' ∈ line[ℝ, Z, E'] → D' ∈ line[ℝ, X, G] →
    Ha.circ A R / Ha.circ B r = (dist Z E * dist E D / (dist Z E' * dist E' D')) ^ 2

theorem c20_true : c20 := by
  intro A B G X Z E D E' D' R r hr hrR hAB hGA hGB hTX hZ hTE hD1 hD2 hTE' hD1' hD2'
  have hR : 0 < R := by linarith
  have hw : Wbtw ℝ A B G :=
    dist_add_dist_eq_iff.1 (by rw [hAB, dist_comm B G, hGB, dist_comm A G, hGA]; ring)
  obtain ⟨t, ⟨ht0, ht1⟩, htB⟩ := hw
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at htB
  have hbb : ⟪G - A, G - A⟫ = R ^ 2 := by rw [← Ha.dsq, hGA]
  have hBA : B - A = t • (G - A) := by rw [← htB]; abel
  have hGB' : G - B = (1 - t) • (G - A) := by rw [← htB]; module
  have ht1' : 1 - t ≠ 0 := by
    intro h0
    have h1 : G - B = 0 := by rw [hGB', h0, zero_smul]
    have h2 : dist G B = 0 := by rw [dist_eq_norm, h1, norm_zero]
    linarith
  obtain ⟨z, hz⟩ := Ha.mem_line hZ
  have hZG : Z - G = (z * t - 1) • (G - A) := by rw [hz, hBA]; module
  have i0 := Ha.touch_inner hTX
  have hTXB : Ha.Touches X G B r :=
    Ha.touch_of_perp hTX.1 hGB (by rw [hGB', real_inner_smul_right, i0, mul_zero])
  have hZneG : Z ≠ G := by
    intro h0
    apply hTE.1
    exact Ha.touch_unique hTE (left_mem_affineSpan_pair ℝ Z E) (by rw [h0]; exact hGA)
  have hzt : z * t - 1 ≠ 0 := by
    intro h0; apply hZneG; rw [← sub_eq_zero, hZG, h0, zero_smul]
  have hEG : E ≠ G := by
    intro h0
    have i1 := Ha.touch_inner hTE
    rw [h0, hZG, real_inner_smul_left, hbb] at i1
    exact mul_ne_zero hzt (by positivity) i1
  have hE'G : E' ≠ G := by
    intro h0
    have i1 := Ha.touch_inner hTE'
    rw [h0, hZG, hGB', real_inner_smul_left, real_inner_smul_right, hbb] at i1
    exact mul_ne_zero hzt (mul_ne_zero ht1' (by positivity)) i1
  have hDG : D ≠ G := by
    intro h0; apply hEG; symm
    exact Ha.touch_unique hTE (h0 ▸ hD1) hGA
  have hD'G : D' ≠ G := by
    intro h0; apply hE'G; symm
    exact Ha.touch_unique hTE' (h0 ▸ hD1') hGB
  have hDE : D ≠ E := by
    intro h0; apply hEG
    exact Ha.touch_unique hTX (h0 ▸ hD2) hTE.2.1
  have hD'E' : D' ≠ E' := by
    intro h0; apply hE'G
    exact Ha.touch_unique hTXB (h0 ▸ hD2') hTE'.2.1
  have hT1 : Ha.Touches D G A R := Ha.touch_sub hTX hD2 hDG
  have hT2 : Ha.Touches D E A R := Ha.touch_sub hTE hD1 hDE
  have hZ1 : Z ∈ line[ℝ, D, E] := Ha.mem_line_swap hD1 hDE
  have hZ2 : Z ∈ line[ℝ, A, G] := Ha.mem_line_of (z * t) (by rw [hz, hBA]; module)
  obtain ⟨b1, -⟩ := Ha.p11 hR hGA hT1 hT2 hEG hZ1 hZ2
  have hT1' : Ha.Touches D' G B r := Ha.touch_sub hTXB hD2' hD'G
  have hT2' : Ha.Touches D' E' B r := Ha.touch_sub hTE' hD1' hD'E'
  have hZ1' : Z ∈ line[ℝ, D', E'] := Ha.mem_line_swap hD1' hD'E'
  have e : Z - B = ((z * t - t) / (1 - t)) • (G - B) := by
    rw [hGB', smul_smul, div_mul_cancel₀ _ ht1', show Z - B = (z - 1) • (B - A) by rw [hz]; module, hBA,
      smul_smul]
    congr 1; ring
  have hZ2' : Z ∈ line[ℝ, B, G] := Ha.mem_line_of _ (by rw [← e]; abel)
  obtain ⟨b2, -⟩ := Ha.p11 hr hGB hT1' hT2' hE'G hZ1' hZ2'
  have hGZ : dist G Z ≠ 0 := dist_ne_zero.2 (Ne.symm hZneG)
  rw [b1, b2, dist_comm A G, hGA, dist_comm B G, hGB, Ha.circ_div hR.le hr.le,
    mul_div_mul_right _ _ hGZ, div_pow]

/-- `archimedes-on-touching-circles-p14`: Two circles with rA + rB < AB; tangents AG to circle B and BD to circle A with E on both segments AG and BD: AE·EG = BE·ED. -/
def c21 : Prop :=
  ∀ (A B G D E : Pt) (rA rB : ℝ), 0 < rA → 0 < rB → rA + rB < dist A B →
    Ha.Touches A G B rB → Ha.Touches B D A rA → Wbtw ℝ A E G → Wbtw ℝ B E D →
    dist A E * dist E G = dist B E * dist E D

theorem c21_true : c21 := by
  intro A B G D E rA rB _ _ _ hT1 hT2 hW1 hW2
  have hE1 : E ∈ line[ℝ, A, G] := hW1.mem_affineSpan
  have hE2 : E ∈ line[ℝ, B, D] := hW2.mem_affineSpan
  have i1 := Ha.touch_inner hT1
  have i2 := Ha.touch_inner hT2
  have hG : ⟪A - G, B - G⟫ = 0 := by
    rw [show B - G = -(G - B) by abel, inner_neg_right, i1, neg_zero]
  have hD : ⟪A - D, B - D⟫ = 0 := by
    rw [show A - D = -(D - A) by abel, inner_neg_left, real_inner_comm, i2, neg_zero]
  have mG := Ha.right_mid hG
  have mD := Ha.right_mid hD
  have mB := dist_left_midpoint_eq_dist_right_midpoint (𝕜 := ℝ) A B
  have k1 := mul_dist_eq_abs_sub_sq_dist hE1 mG.symm
  have k2 := mul_dist_eq_abs_sub_sq_dist hE2 (mB.symm.trans mD.symm)
  rw [dist_comm E G, dist_comm E D, k1, k2, mG, mD]

/-- `archimedes-on-touching-circles-p15`: Tangents at B and G to a circle; D on BG produced; a tangent from D touching at Z meets the tangent at B in E and the tangent at G in H with D-E-H in order: HD : DE = HZ : ZE and ZE < HZ. -/
def c22 : Prop :=
  ∀ (O B G X₁ X₂ D Z E H : Pt) (r : ℝ), 0 < r → B ≠ G → Ha.Touches X₁ B O r → Ha.Touches X₂ G O r →
    D ∈ line[ℝ, B, G] → ¬ Wbtw ℝ B D G → Ha.Touches D Z O r →
    E ∈ line[ℝ, D, Z] → E ∈ line[ℝ, X₁, B] → H ∈ line[ℝ, D, Z] → H ∈ line[ℝ, X₂, G] → Sbtw ℝ D E H →
    dist H D / dist D E = dist H Z / dist Z E ∧ dist Z E < dist H Z

/-- `archimedes-on-touching-circles-p16`: For a circle of centre A, radius r, diameter GT, D on GT produced beyond T, DZ touching at Z, E where DZ meets the tangent at G, H the foot of the perpendicular from G to DZ: ED : DZ = EZ : ZH. -/
def c23 : Prop :=
  ∀ (A G T D Z E H : Pt) (r : ℝ), 0 < r → dist G A = r → midpoint ℝ G T = A → Sbtw ℝ G T D →
    Ha.Touches D Z A r → ⟪E - G, T - G⟫ = 0 → E ∈ line[ℝ, D, Z] →
    H ∈ line[ℝ, D, Z] → ⟪G - H, D - Z⟫ = 0 →
    dist E D / dist D Z = dist E Z / dist Z H

theorem c23_true : c23 := by
  intro A G T D Z E H r hr hG hmid hS hT hE1 hE2 hH1 hH2
  obtain ⟨δ, hδ, hq, -, -, cE, cH, -⟩ := Ha.p16 hr hG hmid hS hT
  obtain ⟨ε, rfl⟩ := Ha.mem_line hE2
  obtain ⟨η, rfl⟩ := Ha.mem_line hH1
  have hε := cE ε hE1
  have hη := cH η hH2
  have hδ0 : δ - 1 ≠ 0 := by linarith
  have hε' : ε = δ / (δ - 1) := by field_simp; linarith
  have hη' : η = (δ + 1) / δ := by field_simp; linarith
  have hq0 := hq.ne'
  rw [Ha.dl0, Ha.dl1, dist_comm Z (D + η • (Z - D)), Ha.dl1, dist_comm D Z, dist_eq_norm Z D, hε', hη']
  rw [show δ / (δ - 1) - 1 = 1 / (δ - 1) by field_simp; ring, show (δ + 1) / δ - 1 = 1 / δ by field_simp; ring,
    abs_of_pos (by positivity : (0:ℝ) < δ / (δ - 1)), abs_of_pos (by positivity : (0:ℝ) < 1 / (δ - 1)),
    abs_of_pos (by positivity : (0:ℝ) < 1 / δ)]
  field_simp

/-- `archimedes-on-touching-circles-p16b`: In the configuration of c23: EZ : ZD = EH : HZ and EZ : ZD = AT : TD. -/
def c24 : Prop :=
  ∀ (A G T D Z E H : Pt) (r : ℝ), 0 < r → dist G A = r → midpoint ℝ G T = A → Sbtw ℝ G T D →
    Ha.Touches D Z A r → ⟪E - G, T - G⟫ = 0 → E ∈ line[ℝ, D, Z] →
    H ∈ line[ℝ, D, Z] → ⟪G - H, D - Z⟫ = 0 →
    dist E Z / dist Z D = dist E H / dist H Z ∧ dist E Z / dist Z D = dist A T / dist T D

theorem c24_true : c24 := by
  intro A G T D Z E H r hr hG hmid hS hT hE1 hE2 hH1 hH2
  obtain ⟨δ, hδ, hq, hAT, hTD, cE, cH, -⟩ := Ha.p16 hr hG hmid hS hT
  obtain ⟨ε, rfl⟩ := Ha.mem_line hE2
  obtain ⟨η, rfl⟩ := Ha.mem_line hH1
  have hε := cE ε hE1
  have hη := cH η hH2
  have hδ0 : δ - 1 ≠ 0 := by linarith
  have hε' : ε = δ / (δ - 1) := by field_simp; linarith
  have hη' : η = (δ + 1) / δ := by field_simp; linarith
  have hq0 := hq.ne'
  rw [Ha.dl1, dist_eq_norm Z D, Ha.dl, Ha.dl1, hAT, hTD, hε', hη']
  rw [show δ / (δ - 1) - 1 = 1 / (δ - 1) by field_simp; ring, show (δ + 1) / δ - 1 = 1 / δ by field_simp; ring,
    show δ / (δ - 1) - (δ + 1) / δ = 1 / (δ * (δ - 1)) by field_simp; ring,
    abs_of_pos (by positivity : (0:ℝ) < 1 / (δ - 1)), abs_of_pos (by positivity : (0:ℝ) < 1 / δ),
    abs_of_pos (by positivity : (0:ℝ) < 1 / (δ * (δ - 1)))]
  constructor
  · field_simp
  · field_simp

/-- `archimedes-on-touching-circles-p16c`: In the configuration of c23, with K where the tangent at T meets DZ: HZ : ZD = ZK : KD. -/
def c25 : Prop :=
  ∀ (A G T D Z H K : Pt) (r : ℝ), 0 < r → dist G A = r → midpoint ℝ G T = A → Sbtw ℝ G T D →
    Ha.Touches D Z A r → H ∈ line[ℝ, D, Z] → ⟪G - H, D - Z⟫ = 0 →
    K ∈ line[ℝ, D, Z] → ⟪K - T, T - G⟫ = 0 →
    dist H Z / dist Z D = dist Z K / dist K D

theorem c25_true : c25 := by
  intro A G T D Z H K r hr hG hmid hS hT hH1 hH2 hK1 hK2
  obtain ⟨δ, hδ, hq, -, -, -, cH, cK⟩ := Ha.p16 hr hG hmid hS hT
  obtain ⟨η, rfl⟩ := Ha.mem_line hH1
  obtain ⟨κ, rfl⟩ := Ha.mem_line hK1
  have hη := cH η hH2
  have hκ := cK κ hK2
  have hη' : η = (δ + 1) / δ := by field_simp; linarith
  have hκ' : κ = δ / (δ + 1) := by field_simp; linarith
  have hq0 := hq.ne'
  rw [Ha.dl1, dist_eq_norm Z D, dist_comm Z (D + κ • (Z - D)), Ha.dl1, Ha.dl0, hη', hκ']
  rw [show (δ + 1) / δ - 1 = 1 / δ by field_simp; ring, show δ / (δ + 1) - 1 = -(1 / (δ + 1)) by field_simp; ring,
    abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / δ), abs_of_pos (by positivity : (0:ℝ) < 1 / (δ + 1)),
    abs_of_pos (by positivity : (0:ℝ) < δ / (δ + 1))]
  field_simp

end OldestOpen.Listed.r4u01
