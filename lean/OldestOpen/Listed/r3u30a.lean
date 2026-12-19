import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Listed claims, unit r3u30, half a (San tong li; Strabo; Dercyllides; Thrasyllus; Timaeus Locrus; Manilius)

Conventions:
* San tong li (Hanshu 21 下): the system's constants are 元法 4617, 中法 140530 (a zhong is 140530/4617 days),
  日法 81, 月法 2392 (a month is 2392/81 days). A planet's appearances recur uniformly, `k` (見復數) in every
  `y` (歲數) years, the `i`-th falling at time `i y / k` years after the epoch; the sought year is the interval
  `(N - 1, N]` when `N` years are counted from the epoch through it. Intercalations accrue uniformly at 7 in 19 years
  (the text's leap remainder rule), so the `k`-th leap falls in the year `n` with `7 (n - 1) < 19 k ≤ 7 n`.
  A zhong (month) is "big" when the next one begins 31 (30) whole days later.
* Harmonics (Thrasyllus in Theon): notes are string lengths on the canon of length `L`; an interval is the ratio of
  the longer length to the shorter: fourth 4:3, fifth 3:2, octave 2:1, octave and fifth 3:1, octave and fourth 8:3,
  double octave 4:1, tone 9:8, leimma 256:243 (Theon's values). The mese stands at the half of the canon.
* Plane geometry uses `OldestOpen.Euclid.Pt`; a triangle is three affinely independent points; areas are
  `OldestOpen.Euclid.area`. Solids (Timaeus Locrus 98C-D) are all similar copies of standard models in
  `EuclideanSpace ℝ (Fin 3)`; a base (face) is a 2-dimensional exposed face, an angle a vertex (extreme point).
-/

namespace OldestOpen.Listed.r3u30

open OldestOpen.Euclid
open EuclideanGeometry Real

namespace Ha

/-- Space of three dimensions. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Lengthening a string by an eighth of itself. -/
noncomputable def lower (x : ℝ) : ℝ := x + x / 8

end Ha

/-- **san-tong-li-e-planet-appear** (Hanshu 21 下, 統術). "Set the years from the Great Pole Upper Origin through
the year sought, multiply by the great-unity appearance number; each full year number gives one: this is the fixed
appearance count. What does not fill is the appearance remainder. If the appearance remainder fills the appearance
number once or more, the appearance was in the past year; twice or more, in the year before that; if it does not
fill, it is in this year." Stated for the five planets' own (見復數, 歲數) pairs (Jupiter, Venus, Saturn, Mars,
Mercury); for these the remainder is below three appearance numbers, so "twice or more" is exactly the year before
last. -/
def c01 : Prop :=
  ∀ p ∈ ([(1583, 1728), (2161, 3456), (4175, 4320), (6469, 13824), (29041, 9216)] : List (ℕ × ℕ)),
    ∀ Y : ℕ,
    ((Finset.Icc 1 (Y * p.1)).filter (fun k => k * p.2 ≤ Y * p.1)).card = Y * p.1 / p.2 ∧
    (Y * p.1 % p.2 < p.1 →
      (Y : ℚ) - 1 < ((Y * p.1 / p.2 : ℕ) : ℚ) * p.2 / p.1 ∧
        ((Y * p.1 / p.2 : ℕ) : ℚ) * p.2 / p.1 ≤ Y) ∧
    (p.1 ≤ Y * p.1 % p.2 ∧ Y * p.1 % p.2 < 2 * p.1 →
      (Y : ℚ) - 2 < ((Y * p.1 / p.2 : ℕ) : ℚ) * p.2 / p.1 ∧
        ((Y * p.1 / p.2 : ℕ) : ℚ) * p.2 / p.1 ≤ Y - 1) ∧
    (2 * p.1 ≤ Y * p.1 % p.2 →
      (Y : ℚ) - 3 < ((Y * p.1 / p.2 : ℕ) : ℚ) * p.2 / p.1 ∧
        ((Y * p.1 / p.2 : ℕ) : ℚ) * p.2 / p.1 ≤ Y - 2)

private lemma c01_gen (k y Y : ℕ) (hk : 0 < k) (hy : 0 < y) (h3 : y ≤ 3 * k) :
    ((Finset.Icc 1 (Y * k)).filter (fun j => j * y ≤ Y * k)).card = Y * k / y ∧
    (Y * k % y < k →
      (Y : ℚ) - 1 < ((Y * k / y : ℕ) : ℚ) * y / k ∧ ((Y * k / y : ℕ) : ℚ) * y / k ≤ Y) ∧
    (k ≤ Y * k % y ∧ Y * k % y < 2 * k →
      (Y : ℚ) - 2 < ((Y * k / y : ℕ) : ℚ) * y / k ∧ ((Y * k / y : ℕ) : ℚ) * y / k ≤ Y - 1) ∧
    (2 * k ≤ Y * k % y →
      (Y : ℚ) - 3 < ((Y * k / y : ℕ) : ℚ) * y / k ∧ ((Y * k / y : ℕ) : ℚ) * y / k ≤ Y - 2) := by
  have hF : (Finset.Icc 1 (Y * k)).filter (fun j => j * y ≤ Y * k) = Finset.Icc 1 (Y * k / y) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, (Nat.le_div_iff_mul_le hy).2 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.trans (Nat.div_le_self _ _)⟩, (Nat.le_div_iff_mul_le hy).1 h2⟩
  have h1 : Y * k / y * y + Y * k % y = Y * k := Nat.div_add_mod' (Y * k) y
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hq : ((Y * k / y : ℕ) : ℚ) * y + ((Y * k % y : ℕ) : ℚ) = Y * k := by exact_mod_cast h1
  have ht : ((Y * k / y : ℕ) : ℚ) * y / k = Y - ((Y * k % y : ℕ) : ℚ) / k := by
    field_simp; linarith
  have hr0 : (0 : ℚ) ≤ ((Y * k % y : ℕ) : ℚ) / k := by positivity
  have hr3 : ((Y * k % y : ℕ) : ℚ) / k < 3 := by
    rw [div_lt_iff₀ hkq]
    have := Nat.mod_lt (Y * k) hy
    exact_mod_cast (show Y * k % y < 3 * k by omega)
  refine ⟨by rw [hF]; simp, ?_, ?_, ?_⟩
  · intro hr; rw [ht]
    have : ((Y * k % y : ℕ) : ℚ) / k < 1 := by rw [div_lt_one hkq]; exact_mod_cast hr
    constructor <;> linarith
  · rintro ⟨hr1, hr2⟩; rw [ht]
    have a : ((Y * k % y : ℕ) : ℚ) / k < 2 := by
      rw [div_lt_iff₀ hkq]; exact_mod_cast hr2
    have b : 1 ≤ ((Y * k % y : ℕ) : ℚ) / k := by
      rw [le_div_iff₀ hkq, one_mul]; exact_mod_cast hr1
    constructor <;> linarith
  · intro hr; rw [ht]
    have : 2 ≤ ((Y * k % y : ℕ) : ℚ) / k := by rw [le_div_iff₀ hkq]; exact_mod_cast hr
    constructor <;> linarith

theorem c01_true : c01 := by
  intro p hp Y
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    exact c01_gen _ _ Y (by norm_num) (by norm_num) (by norm_num)

/-- **san-tong-li-e-leap-years** (Hanshu 21 下, 統術). "In three years one intercalation, in six years two, in nine
years three, in eleven years four, in fourteen years five, in seventeen years six, in nineteen years seven." -/
def c02 : Prop :=
  ∀ p ∈ ([(1, 3), (2, 6), (3, 9), (4, 11), (5, 14), (6, 17), (7, 19)] : List (ℕ × ℕ)),
    7 * (p.2 - 1) < 19 * p.1 ∧ 19 * p.1 ≤ 7 * p.2

theorem c02_true : c02 := by unfold c02; decide

/-- **san-tong-li-e-zhong-long** (Hanshu 21 下, 統術). "If the small remainder is 2,597 or more, the zhong is big ...
if the small remainder is 38 or more, the month is big." -/
def c03 : Prop :=
  (∀ r : ℕ, r < 4617 → 2597 ≤ r → (r + 140530) / 4617 = 31) ∧
  (∀ r : ℕ, r < 81 → 38 ≤ r → (r + 2392) / 81 = 30)

theorem c03_true : c03 := ⟨fun r h1 h2 => by omega, fun r h1 h2 => by omega⟩

/-- **san-tong-li-e-frac-mult** (Hanshu 21 下, 統術). "If the star or the sun has a fraction, the numerator multiplies
the whole for the dividend, the denominator is the divisor. If both have fractions, the denominators multiply the
wholes and the numerators are added; multiply these together for the dividend, multiply the denominators for the
divisor; the dividend divided by the divisor gives the accumulated degrees." -/
def c04 : Prop :=
  (∀ n b c : ℕ, 0 < c → (n : ℚ) * ((b : ℚ) / c) = ((b * n : ℕ) : ℚ) / (c : ℚ)) ∧
  (∀ a b c d e f : ℕ, 0 < c → 0 < f →
    ((a : ℚ) + (b : ℚ) / c) * ((d : ℚ) + (e : ℚ) / f) =
      (((c * a + b) * (f * d + e) : ℕ) : ℚ) / ((c * f : ℕ) : ℚ))

theorem c04_true : c04 := by
  refine ⟨fun n b c hc => ?_, fun a b c d e f hc hf => ?_⟩
  · have : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast; field_simp
  · have : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    have : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
    push_cast; field_simp

/-- **strabo-geography-mathematical-passages-2-1-34-hyp** (Strabo 2.1.34). "Thus, according to his plan, we should
have a right-angled triangle, with the right angle next to the frontiers of Carmania, and its hypotenuse less than one
of the sides about the right angle!" The reductio asserts only that this cannot be: in a right-angled triangle the
hypotenuse is not less than either side about the right angle. -/
def c08 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 →
    ¬ (dist A B < dist A C ∨ dist A B < dist B C)

theorem c08_true : c08 := by
  intro A B C hT hC
  have hAC : A ≠ C := by intro h; exact hT.injective.ne (show (0 : Fin 3) ≠ 2 by decide) (by simp [h])
  have hBC : B ≠ C := by intro h; exact hT.injective.ne (show (1 : Fin 3) ≠ 2 by decide) (by simp [h])
  have hp := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C B).2 hC
  have a := dist_pos.2 hAC
  have b := dist_pos.2 hBC
  have c := dist_nonneg (x := A) (y := B)
  rintro (h | h)
  · nlinarith [mul_lt_mul'' h h c c]
  · nlinarith [mul_lt_mul'' h h c c]

/-- **thrasyllus-harmonic-fragments-t7** (Theon, Expositio p. 88.1-89.7 Hiller). "When the division is made in three,
the hypate meson and the nete diezeugmenon arise. The nete diezeugmenon is to the mese in the fifth, to the hypate in
the octave, to the proslambanomenos in the octave and fifth; the mese to the hypate in the fourth, to the
proslambanomenos in the octave; the hypate to the proslambanomenos in the fifth. The magnitude from hypate to mese of
the fourth is equal to that from mese to nete of the fifth. When the division is made in four, the hyperhypate and
the nete hyperbolaion arise. The nete hyperbolaion is to the nete diezeugmenon in the fourth, to the mese in the
octave, to the hypate in the octave and fourth, to the hyperhypate in the octave and fifth, to the proslambanomenos
in the double octave. The hyperhypate is to the proslambanomenos in the fourth, to the mese in the fifth, and exceeds
the hypate by a tone; the tonal magnitude of hyperhypate to hypate equals the fourth of nete diezeugmenon to nete
hyperbolaion." -/
def c14 : Prop :=
  ∀ L : ℝ, 0 < L →
    -- proslambanomenos L, mese L/2, hypate 2L/3, nete diezeugmenon L/3, hyperhypate 3L/4, nete hyperbolaion L/4
    (L / 2) / (L / 3) = 3 / 2 ∧ (2 * L / 3) / (L / 3) = 2 ∧ L / (L / 3) = 3 ∧
    (2 * L / 3) / (L / 2) = 4 / 3 ∧ L / (L / 2) = 2 ∧ L / (2 * L / 3) = 3 / 2 ∧
    2 * L / 3 - L / 2 = L / 2 - L / 3 ∧
    (L / 3) / (L / 4) = 4 / 3 ∧ (L / 2) / (L / 4) = 2 ∧ (2 * L / 3) / (L / 4) = 8 / 3 ∧
    (3 * L / 4) / (L / 4) = 3 ∧ L / (L / 4) = 4 ∧
    L / (3 * L / 4) = 4 / 3 ∧ (3 * L / 4) / (L / 2) = 3 / 2 ∧ (3 * L / 4) / (2 * L / 3) = 9 / 8 ∧
    3 * L / 4 - 2 * L / 3 = L / 3 - L / 4

theorem c14_true : c14 := by
  intro L hL
  have := hL.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **thrasyllus-harmonic-fragments-t10** (Theon, Expositio p. 91.10-93.1 Hiller). "Taking the eighth of the interval
to the end and going beyond it, we shall have the diatonos a tone lower; ... the rest up to the nete diezeugmenon will
be the leimma, completing the fourth to the nete hyperbolaion. Taking the ninth of the interval from the nete
diezeugmenon to the end and going below, we shall have a note a tone higher ... [three tones lower] the rest up to the
mese will be the leimma." -/
def c15 : Prop :=
  ∀ l : ℝ, 0 < l →
    Ha.lower l / l = 9 / 8 ∧ l / (l - l / 9) = 9 / 8 ∧
    (4 / 3 * l) / Ha.lower (Ha.lower l) = 256 / 243 ∧
    (3 / 2 * l) / Ha.lower (Ha.lower (Ha.lower l)) = 256 / 243

theorem c15_true : c15 := by
  intro l hl
  have := hl.ne'
  simp only [Ha.lower]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **timaeus-locrus-on-the-nature-of-the-world-and-the-soul-prop** (Timaeus Locrus 95C). "For whenever of any three
terms the intervals stand in the same ratio to one another, then we see the middle to be to the first as the third is
to it, and conversely and alternately." -/
def c16 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a / b = b / c →
    b / a = c / b ∧ a / b = b / c ∧ b / c = a / b

theorem c16_true : c16 := by
  intro a b c ha hb hc h
  have h' : a * c = b * b := by rw [div_eq_div_iff hb.ne' hc.ne'] at h; exact h
  refine ⟨?_, h, h.symm⟩
  rw [div_eq_div_iff ha.ne' hb.ne']; linear_combination -h'

/-- **timaeus-locrus-on-the-nature-of-the-world-and-the-soul-tri** (Timaeus Locrus 98A). "Every body is of planes,
and this of triangles, of which one is right-angled isosceles, a half-square, the other scalene, having the greater
[side] in square triple the lesser. The least angle in it is a third of a right." -/
def c17 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 →
    dist B C ^ 2 = 3 * dist A C ^ 2 → ∠ A B C = (π / 2) / 3

theorem c17_true : c17 := by
  intro A B C hT hC h3
  have hAC : A ≠ C := by intro h; exact hT.injective.ne (show (0 : Fin 3) ≠ 2 by decide) (by simp [h])
  have hp := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C B).2 hC
  have hcos := cos_angle_mul_dist_of_angle_eq_pi_div_two hC
  have ha := dist_pos.2 hAC
  have hb := dist_nonneg (x := B) (y := C)
  have hc := dist_nonneg (x := A) (y := B)
  have hc2 : dist A B = 2 * dist A C := by
    have : (dist A B - 2 * dist A C) * (dist A B + 2 * dist A C) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have hb2 : dist B C = √3 * dist A C := by
    have h3' : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have : (dist B C - √3 * dist A C) * (dist B C + √3 * dist A C) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · have : 0 < √3 * dist A C := by positivity
      linarith
  have hcv : Real.cos (∠ C B A) = √3 / 2 := by
    rw [hc2, hb2] at hcos
    have : (Real.cos (∠ C B A) - √3 / 2) * (2 * dist A C) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have : ∠ C B A = π / 6 := by
    apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [hcv, Real.cos_pi_div_six]
  rw [angle_comm, this]; ring

/-- **timaeus-locrus-on-the-nature-of-the-world-and-the-soul-half** (Timaeus Locrus 98B). "This triangle is the
half-triangle of an equilateral triangle cut in two into two equal parts by the perpendicular from the vertex to the
base." For every right triangle `PQR` (right angle at `Q`, `PQ² = 3 QR²`) there is an equilateral triangle `PRS`
whose perpendicular `PQ` from the vertex cuts the base `RS` into two equal parts, `PQR` and `PQS` being equal halves. -/
def c18 : Prop :=
  ∀ P Q R : Pt, Q ≠ R → ∠ P Q R = π / 2 → dist P Q ^ 2 = 3 * dist Q R ^ 2 →
    ∃ S : Pt, dist P R = dist R S ∧ dist R S = dist S P ∧ Q ∈ line[ℝ, R, S] ∧ ∠ P Q S = π / 2 ∧
      dist R Q = dist Q S ∧ area (convexHull ℝ {P, Q, R}) = area (convexHull ℝ {P, Q, S})

private lemma c18_area (L : Pt ≃ₗᵢ[ℝ] Pt) (c : Pt) (S : Set Pt) :
    area ((fun x => L x + c) '' S) = area S := by
  have himg : (fun x => L x + c) '' S = (fun y => y + c) '' (L '' S) := by
    rw [Set.image_image]
  have hL : MeasureTheory.volume (L '' S) = MeasureTheory.volume S := by
    have hpre : L '' S = L.symm ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨L.symm x, hx, by simp⟩
    rw [hpre]
    have hmp : MeasureTheory.MeasurePreserving L.symm.toHomeomorph.toMeasurableEquiv
        MeasureTheory.volume MeasureTheory.volume := L.symm.measurePreserving
    exact hmp.measure_preimage_equiv S
  unfold area
  rw [himg, Set.image_add_right, MeasureTheory.measure_preimage_add_right, hL]

theorem c18_true : c18 := by
  intro P Q R hQR hA h3
  set a : Pt := P - Q with ha
  set b : Pt := R - Q with hb
  have hab : inner ℝ a b = 0 := by
    have := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (P -ᵥ Q) (R -ᵥ Q)).2 hA
    simpa [vsub_eq_sub] using this
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hQR))
  have hPQ : ‖a‖ ^ 2 = 3 * ‖b‖ ^ 2 := by
    have : dist P Q = ‖a‖ := dist_eq_norm P Q
    have h' : dist Q R = ‖b‖ := by rw [dist_comm, dist_eq_norm]
    rw [← this, ← h']; exact h3
  refine ⟨(2 : ℝ) • Q - R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- PR = RS
    rw [dist_eq_norm, dist_eq_norm]
    have e1 : P - R = a - b := by rw [ha, hb]; abel
    have e2 : R - ((2 : ℝ) • Q - R) = (2 : ℝ) • b := by rw [hb, two_smul, two_smul]; abel
    rw [e1, e2]
    have hs : ‖a - b‖ ^ 2 = ‖(2 : ℝ) • b‖ ^ 2 := by
      rw [norm_sub_sq_real, hab, norm_smul, mul_pow, hPQ]; norm_num; ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hs
  · -- RS = SP
    rw [dist_eq_norm, dist_eq_norm]
    have e2 : R - ((2 : ℝ) • Q - R) = (2 : ℝ) • b := by rw [hb, two_smul, two_smul]; abel
    have e3 : (2 : ℝ) • Q - R - P = -(a + b) := by rw [ha, hb, two_smul]; abel
    rw [e2, e3, norm_neg]
    have hs : ‖(2 : ℝ) • b‖ ^ 2 = ‖a + b‖ ^ 2 := by
      rw [norm_add_sq_real, hab, norm_smul, mul_pow, hPQ]; norm_num; ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hs
  · have : Q = AffineMap.lineMap R ((2 : ℝ) • Q - R) (1 / 2 : ℝ) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
    have hmem := AffineMap.lineMap_mem_affineSpan_pair (1 / 2 : ℝ) R ((2 : ℝ) • Q - R)
    rwa [← this] at hmem
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      vsub_eq_sub, vsub_eq_sub]
    have e : (2 : ℝ) • Q - R - Q = -b := by rw [hb, two_smul]; abel
    rw [e, inner_neg_right, ← ha, hab, neg_zero]
  · rw [dist_eq_norm, dist_eq_norm]
    have e1 : R - Q = b := rfl
    have e2 : Q - ((2 : ℝ) • Q - R) = b := by rw [hb, two_smul]; abel
    rw [e1, e2]
  · set K : Submodule ℝ Pt := ℝ ∙ a
    set L : Pt ≃ₗᵢ[ℝ] Pt := K.reflection
    have hLa : L a = a := Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self a)
    have hLb : L b = -b := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      ((Submodule.mem_orthogonal_singleton_iff_inner_right).2 hab)
    set g : Pt →ᵃ[ℝ] Pt := L.toLinearIsometry.toLinearMap.toAffineMap + AffineMap.const ℝ Pt (Q - L Q)
    have hg : ∀ x, g x = L x + (Q - L Q) := fun x => rfl
    have gP : g P = P := by
      rw [hg]
      have : L P = L a + L Q := by rw [← map_add, ha, sub_add_cancel]
      rw [this, hLa, ha]; abel
    have gQ : g Q = Q := by rw [hg]; abel
    have gR : g R = (2 : ℝ) • Q - R := by
      rw [hg]
      have : L R = L b + L Q := by rw [← map_add, hb, sub_add_cancel]
      rw [this, hLb, hb, two_smul]; abel
    have himg : (fun x => L x + (Q - L Q)) '' convexHull ℝ {P, Q, R} =
        convexHull ℝ {P, Q, (2 : ℝ) • Q - R} := by
      have := g.image_convexHull {P, Q, R}
      simp only [Set.image_insert_eq, Set.image_singleton, gP, gQ, gR] at this
      rw [← this]
      rfl
    rw [← himg, c18_area]

namespace Ha

/-- A point of space by coordinates. -/
private noncomputable def p3 (a b c : ℝ) : E3 := !₂[a, b, c]

/-- `K` is a similar copy of `M`. -/
private def IsSimilarCopy (K M : Set E3) : Prop :=
  ∃ (f : E3 ≃ᵃⁱ[ℝ] E3) (s : ℝ), 0 < s ∧ K = (fun x => f (s • x)) '' M

/-- Faces (bases): the 2-dimensional exposed faces. -/
private def faces (K : Set E3) : Set (Set E3) :=
  {F | IsExposed ℝ K F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2}

/-- Every face is an equilateral triangle. -/
private def EquilateralFaces (K : Set E3) : Prop :=
  ∀ F ∈ faces K, ∃ a b c : E3, F = convexHull ℝ {a, b, c} ∧ dist a b = dist b c ∧
    dist b c = dist c a ∧ 0 < dist a b

private noncomputable def cubeModel : Set E3 :=
  convexHull ℝ {x | ∃ a b c : ℝ, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ (c = 0 ∨ c = 1) ∧ x = p3 a b c}

private noncomputable def tetraModel : Set E3 :=
  convexHull ℝ {p3 1 1 1, p3 1 (-1) (-1), p3 (-1) 1 (-1), p3 (-1) (-1) 1}

private noncomputable def octaModel : Set E3 :=
  convexHull ℝ {p3 1 0 0, p3 (-1) 0 0, p3 0 1 0, p3 0 (-1) 0, p3 0 0 1, p3 0 0 (-1)}

private noncomputable def icosaModel : Set E3 :=
  convexHull ℝ {x | ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧ (b = goldenRatio ∨ b = -goldenRatio) ∧
    (x = p3 0 a b ∨ x = p3 a b 0 ∨ x = p3 b 0 a)}

/-- `ABCD` is a square (vertices in order, positive side). -/
private def IsSquare' (A B C D : Pt) : Prop :=
  0 < dist A B ∧ dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A ∧
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

end Ha

/-- **timaeus-locrus-on-the-nature-of-the-world-and-the-soul-cube** (Timaeus Locrus 98B-C). "For the square is from
these, put together from four half-squares, and from the square the cube is generated, the most stable and steady
body on every side, having six sides and eight angles." Every square is the union of the four half-squares cut off
by its diagonals, which do not overlap; every cube (any similar copy of the unit cube) has six faces and eight
vertices. -/
def c19 : Prop :=
  (∀ A B C D : Pt, Ha.IsSquare' A B C D →
    let O := midpoint ℝ A C
    let V : Fin 4 → Pt := ![A, B, C, D]
    let T : Fin 4 → Set Pt := fun i => convexHull ℝ {O, V i, V (i + 1)}
    (∀ i, ∠ (V i) O (V (i + 1)) = π / 2 ∧ dist O (V i) = dist O (V (i + 1))) ∧
    (⋃ i, T i) = convexHull ℝ {A, B, C, D} ∧ ∀ i j, i ≠ j → area (T i ∩ T j) = 0) ∧
  ∀ K, Ha.IsSimilarCopy K Ha.cubeModel → (Ha.faces K).ncard = 6 ∧ (Set.extremePoints ℝ K).ncard = 8

/-- **timaeus-locrus-on-the-nature-of-the-world-and-the-soul-solids** (Timaeus Locrus 98C-D). "For when the
half-triangle is put together six times, an equilateral triangle comes from it, from which the pyramid is composed,
having four bases and equal angles, ... then the octahedron, having eight bases and six angles, ... and third the
icosahedron, of twenty bases and twelve angles." "The equal angles" is read as an equal number (four) of angles;
every solid (any similar copy) has equilateral triangular faces. -/
def c20 : Prop :=
  (∀ A B C : Pt, 0 < dist A B → dist A B = dist B C → dist B C = dist C A →
    let G := Finset.univ.centroid ℝ ![A, B, C]
    let V : Fin 6 → Pt := ![A, B, B, C, C, A]
    let M : Fin 6 → Pt := ![midpoint ℝ A B, midpoint ℝ A B, midpoint ℝ B C, midpoint ℝ B C,
      midpoint ℝ C A, midpoint ℝ C A]
    let T : Fin 6 → Set Pt := fun i => convexHull ℝ {G, V i, M i}
    (∀ i, ∠ G (M i) (V i) = π / 2 ∧ dist (V i) (M i) ^ 2 = 3 * dist G (M i) ^ 2) ∧
    (⋃ i, T i) = convexHull ℝ {A, B, C} ∧ ∀ i j, i ≠ j → area (T i ∩ T j) = 0) ∧
  (∀ K, Ha.IsSimilarCopy K Ha.tetraModel →
    Ha.EquilateralFaces K ∧ (Ha.faces K).ncard = 4 ∧ (Set.extremePoints ℝ K).ncard = 4) ∧
  (∀ K, Ha.IsSimilarCopy K Ha.octaModel →
    Ha.EquilateralFaces K ∧ (Ha.faces K).ncard = 8 ∧ (Set.extremePoints ℝ K).ncard = 6) ∧
  (∀ K, Ha.IsSimilarCopy K Ha.icosaModel →
    Ha.EquilateralFaces K ∧ (Ha.faces K).ncard = 20 ∧ (Set.extremePoints ℝ K).ncard = 12)

end OldestOpen.Listed.r3u30
