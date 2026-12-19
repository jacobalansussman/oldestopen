import Mathlib
import OldestOpen.Euclid.Basic

/-!
Unit r3u50, half a (Jyotiskarandaka, Suryaprajnapti, Bhagavati 25.3, Jambudvipaprajnapti,
Jivajivabhigama, Sthananga, Uttaradhyayana).

Conventions:
* Lengths are positive reals. The circumference of a circle of diameter `d` is its true length
  `π d`; the area of a disc is the Lebesgue measure `area` of `Metric.closedBall O r` in `Pt`.
* A circular arc: radius `r > 0`, half the central angle `θ` with `0 < θ < π`. Its length is
  `2 r θ`, its chord `2 r sin θ`, its arrow (sagitta) `r (1 - cos θ)`. Two chords perpendicular to
  the same diameter, on the same side of the centre, have half-angles `θ₂ < θ₁`; the arc on one
  side between their ends ("bahu") has length `r (θ₁ - θ₂)`.
* Jain length units: 1 yojana = 4 krosa (gavyuta), 1 krosa = 2000 dhanus, 1 dhanus = 96 angulas
  (Jambudvipaprajnapti 2.6). "and somewhat more" after an amount reckoned down to half an angula
  is read as: more than the amount, by less than half an angula (the smallest unit named).
* Yugma classes of a positive whole number by its remainder on division by 4 (Sthananga 4.364):
  krtayugma 0 (it "leaves four"), tryoja 3, dvaparayugma 2, kalyoja 1.
* The shapes of Bhagavati 25.3 are taken with the point counts the same section gives for them
  (the least numbers of space-points of each form): round 5, 12, 7, 32; triangle 3, 6, 35, 4;
  square 9, 4, 27, 8; long 3, 2, 15, 6, 45, 12; ring 20, 40. A row of points ("linear long
  shape") has at least two points.
-/

namespace OldestOpen.Listed.r3u50

open Real OldestOpen.Euclid

namespace Ha

/-- Krtayugma: leaves four (remainder 0) when diminished by fours. -/
def krta (n : ℕ) : Prop := n % 4 = 0
/-- Tryoja: leaves three. -/
def tryoja (n : ℕ) : Prop := n % 4 = 3
/-- Dvaparayugma: leaves two. -/
def dvapara (n : ℕ) : Prop := n % 4 = 2
/-- Kalyoja: leaves one. -/
def kalyoja (n : ℕ) : Prop := n % 4 = 1

instance (n : ℕ) : Decidable (krta n) := by unfold krta; infer_instance
instance (n : ℕ) : Decidable (tryoja n) := by unfold tryoja; infer_instance
instance (n : ℕ) : Decidable (dvapara n) := by unfold dvapara; infer_instance
instance (n : ℕ) : Decidable (kalyoja n) := by unfold kalyoja; infer_instance

/-- A length in yojanas, krosas, dhanus and angulas, expressed in yojanas. -/
noncomputable def lenY (y k dh a : ℝ) : ℝ := y + k / 4 + dh / 8000 + a / 768000

/-- One angula in yojanas. -/
noncomputable def angula : ℝ := 1 / 768000

lemma area_cball (O : Pt) {r : ℝ} (hr : 0 ≤ r) :
    area (Metric.closedBall O r) = π * r ^ 2 := by
  unfold area
  rw [MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball,
    InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) O r]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Real.pi_nonneg]
  try ring

lemma pi_sq_lt_ten : π ^ 2 < 10 := by
  have h1 := Real.pi_lt_d2; have h2 := Real.pi_gt_three; nlinarith

end Ha

/-- `jyotiskarandaka-v194`: For every circular arc (radius r>0, half central angle 0<θ<π), the chord 2r sin θ equals sqrt((2rθ)^2 - 6 (r(1-cos θ))^2). -/
def c01 : Prop :=
  ∀ r θ : ℝ, 0 < r → 0 < θ → θ < π →
    2 * r * Real.sin θ = Real.sqrt ((2 * r * θ) ^ 2 - 6 * (r * (1 - Real.cos θ)) ^ 2)

theorem c01_false : ¬ c01 := by
  intro h
  have := h 1 (π / 2) one_pos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two] at this
  have h3 := Real.pi_gt_three
  have hnn : (0:ℝ) ≤ (2 * 1 * (π / 2)) ^ 2 - 6 * (1 * (1 - 0)) ^ 2 := by nlinarith
  have := congrArg (· ^ 2) this
  simp only [Real.sq_sqrt hnn] at this
  nlinarith [Ha.pi_sq_lt_ten]

/-- `jyotiskarandaka-v195`: For two chords perpendicular to the same diameter on one side of the centre (half-angles θ2<θ1<π, radius r), the arc between their ends on one side, r(θ1-θ2), is half of (2rθ1 - 2rθ2). -/
def c02 : Prop :=
  ∀ r θ₁ θ₂ : ℝ, 0 < r → 0 < θ₂ → θ₂ < θ₁ → θ₁ < π →
    r * (θ₁ - θ₂) = (2 * r * θ₁ - 2 * r * θ₂) / 2

theorem c02_true : c02 := by
  intro r a b _ _ _ _; ring

/-- `jyotiskarandaka-v196a`: For every diameter d>0, the circumference π d equals sqrt(10 d^2). -/
def c03 : Prop := ∀ d : ℝ, 0 < d → π * d = Real.sqrt (10 * d ^ 2)

theorem c03_false : ¬ c03 := by
  intro h
  have := congrArg (· ^ 2) (h 1 one_pos)
  simp only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10 * 1 ^ 2)] at this
  nlinarith [Ha.pi_sq_lt_ten]

/-- `jyotiskarandaka-v196b`: For every disc of radius r>0, its area (Lebesgue measure) equals (π·2r)·(2r/4). -/
def c04 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (π * (2 * r)) * ((2 * r) / 4)

theorem c04_true : c04 := by
  intro O r hr; rw [Ha.area_cball O hr.le]; ring

/-- `jyotiskarandaka-v199`: For a width a + b*x that is 1000 at the summit and 10000 at 99000 below it, the width at any descent x >= 0 is x/11 + 1000. -/
def c05 : Prop :=
  ∀ a b : ℝ, a + b * 0 = 1000 → a + b * 99000 = 10000 →
    ∀ x : ℝ, 0 ≤ x → a + b * x = x / 11 + 1000

theorem c05_true : c05 := by
  intro a b h0 h1 x _
  have ha : a = 1000 := by linarith
  have hb : b = 1 / 11 := by linarith
  subst ha hb; ring

/-- `jyotiskarandaka-v200`: For base, top, height h > 0, if the width grows from the top linearly by k per unit so that top + k·h = base, then k = (base - top)/h. -/
def c06 : Prop :=
  ∀ (base top h k : ℝ), 0 < base → 0 < top → 0 < h →
    top + k * h = base → k = (base - top) / h

theorem c06_true : c06 := by
  intro base top h k _ _ hh e
  field_simp; linarith

/-- `jyotiskarandaka-v201`: In a symmetric trapezoid with base b, top t < b and height h (placed by an orthonormal frame anywhere in the plane), the slant side is sqrt(((b-t)/2)^2 + h^2). -/
def c07 : Prop :=
  ∀ (M u n : Pt) (b t h : ℝ), ‖u‖ = 1 → ‖n‖ = 1 → inner ℝ u n = 0 →
    0 < t → t < b → 0 < h →
    dist (M + (b / 2) • u) (M + h • n + (t / 2) • u) = Real.sqrt (((b - t) / 2) ^ 2 + h ^ 2)

theorem c07_true : c07 := by
  intro M u n b t h hu hn hun _ _ _
  rw [dist_eq_norm]
  have e : M + (b / 2) • u - (M + h • n + (t / 2) • u) = ((b - t) / 2) • u - h • n := by
    rw [sub_div, sub_smul]; abel
  rw [e, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [@norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hun, hu, hn]
  simp [div_pow, sq_abs]

/-- `jyotiskarandaka-v229`: For any sequence D of diameters increasing by a constant δ from each circle to the next, D n = D 1 + (n-1)δ for every n ≥ 1. -/
def c08 : Prop :=
  ∀ (D : ℕ → ℝ) (δ : ℝ), (∀ k, 1 ≤ k → D (k + 1) = D k + δ) →
    ∀ n, 1 ≤ n → D n = D 1 + ((n : ℝ) - 1) * δ

theorem c08_true : c08 := by
  intro D δ h n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [h m hm, ih hm]; push_cast; ring

/-- `suryaprajnapti-jambu-circ-1-1`: The circumference π·100000 of a circle 100000 yojanas across exceeds 300227 yojanas 3 krosas 128 dhanus 13 1/2 angulas by less than half an angula. Ha.lenY y k dh a = y + k/4 + dh/8000 + a/768000 yojanas (1 yojana = 4 krosa, 1 krosa = 2000 dhanus, 1 dhanus = 96 angulas). -/
def c11 : Prop :=
  Ha.lenY 300227 3 128 (27 / 2) < π * 100000 ∧
    π * 100000 < Ha.lenY 300227 3 128 (27 / 2) + Ha.angula / 2

theorem c11_false : ¬ c11 := by
  rintro ⟨-, h⟩
  unfold Ha.lenY Ha.angula at h
  linarith [Real.pi_gt_d2]

/-- bhagavati-sutra-pradesa-figures-f08 (Bh 25.3): "The linear long shape is of two kinds, of odd
points and of even points. That of odd points is at the least of three points, occupying three
points; that of even points is at the least of two points, occupying two points." -/
def c13 : Prop :=
  IsLeast {n : ℕ | 2 ≤ n ∧ Odd n} 3 ∧ IsLeast {n : ℕ | 2 ≤ n ∧ Even n} 2

theorem c13_true : c13 := by
  refine ⟨⟨⟨by norm_num, by decide⟩, ?_⟩, ⟨⟨le_rfl, by decide⟩, fun n hn => hn.1⟩⟩
  rintro n ⟨h2, ho⟩
  by_contra hlt
  have : n = 2 := by omega
  subst this; exact (by decide : ¬ Odd 2) ho

/-- bhagavati-sutra-pradesa-figures-f12 (Bh 25.3): "Is the ring shape, taken as a substance, a
krtayugma, a tryoja, a dvaparayugma or a kalyoja? Not krtayugma, not tryoja, not dvaparayugma;
it is kalyoja." (One object.) -/
def c14 : Prop := ¬ Ha.krta 1 ∧ ¬ Ha.tryoja 1 ∧ ¬ Ha.dvapara 1 ∧ Ha.kalyoja 1

theorem c14_true : c14 := by
  unfold c14 Ha.krta Ha.tryoja Ha.dvapara Ha.kalyoja; decide

/-- bhagavati-sutra-pradesa-figures-f13 (Bh 25.3): "The round shape occupies sometimes a krtayugma
of points, sometimes a tryoja, not a dvaparayugma, sometimes a kalyoja." (Point counts 5, 12,
7, 32.) -/
def c15 : Prop :=
  let S : List ℕ := [5, 12, 7, 32]
  (∃ n ∈ S, Ha.krta n) ∧ (∃ n ∈ S, Ha.tryoja n) ∧ (∀ n ∈ S, ¬ Ha.dvapara n) ∧
    (∃ n ∈ S, Ha.kalyoja n)

theorem c15_true : c15 := by
  unfold c15 Ha.krta Ha.tryoja Ha.dvapara Ha.kalyoja; decide

/-- bhagavati-sutra-pradesa-figures-f14 (Bh 25.3): "The triangle shape: sometimes it occupies a
krtayugma of points, sometimes a tryoja, sometimes a dvaparayugma, not a kalyoja." (Point
counts 3, 6, 35, 4.) -/
def c16 : Prop :=
  let S : List ℕ := [3, 6, 35, 4]
  (∃ n ∈ S, Ha.krta n) ∧ (∃ n ∈ S, Ha.tryoja n) ∧ (∃ n ∈ S, Ha.dvapara n) ∧
    (∀ n ∈ S, ¬ Ha.kalyoja n)

theorem c16_true : c16 := by
  unfold c16 Ha.krta Ha.tryoja Ha.dvapara Ha.kalyoja; decide

/-- bhagavati-sutra-pradesa-figures-f15 (Bh 25.3): "As the round, so also the square." (Point
counts 9, 4, 27, 8: sometimes krtayugma, tryoja, kalyoja, never dvaparayugma.) -/
def c17 : Prop :=
  let S : List ℕ := [9, 4, 27, 8]
  (∃ n ∈ S, Ha.krta n) ∧ (∃ n ∈ S, Ha.tryoja n) ∧ (∀ n ∈ S, ¬ Ha.dvapara n) ∧
    (∃ n ∈ S, Ha.kalyoja n)

theorem c17_true : c17 := by
  unfold c17 Ha.krta Ha.tryoja Ha.dvapara Ha.kalyoja; decide

/-- bhagavati-sutra-pradesa-figures-f16 (Bh 25.3): "The long shape: sometimes it occupies a
krtayugma of points ... up to sometimes a kalyoja." (Point counts 3, 2, 15, 6, 45, 12.) -/
def c18 : Prop :=
  let S : List ℕ := [3, 2, 15, 6, 45, 12]
  (∃ n ∈ S, Ha.krta n) ∧ (∃ n ∈ S, Ha.tryoja n) ∧ (∃ n ∈ S, Ha.dvapara n) ∧
    (∃ n ∈ S, Ha.kalyoja n)

theorem c18_true : c18 := by
  unfold c18 Ha.krta Ha.tryoja Ha.dvapara Ha.kalyoja; decide

/-- bhagavati-sutra-pradesa-figures-f17 (Bh 25.3): "The ring shapes, taken all together, occupy a
krtayugma of points, not tryoja, not dvaparayugma, not kalyoja." (Point counts 20, 40.) -/
def c19 : Prop :=
  ∀ n ∈ ([20, 40] : List ℕ), Ha.krta n ∧ ¬ Ha.tryoja n ∧ ¬ Ha.dvapara n ∧ ¬ Ha.kalyoja n

theorem c19_true : c19 := by
  unfold c19 Ha.krta Ha.tryoja Ha.dvapara Ha.kalyoja; decide

/-- `jambudvipaprajnapti-j01`: The circumference π·100000 of a circle 100000 yojanas across exceeds 316227 yojanas 3 krosas 128 dhanus 13 1/2 angulas by less than half an angula. Ha.lenY y k dh a = y + k/4 + dh/8000 + a/768000 yojanas (1 yojana = 4 krosa, 1 krosa = 2000 dhanus, 1 dhanus = 96 angulas). -/
def c20 : Prop :=
  Ha.lenY 316227 3 128 (27 / 2) < π * 100000 ∧
    π * 100000 < Ha.lenY 316227 3 128 (27 / 2) + Ha.angula / 2

theorem c20_false : ¬ c20 := by
  rintro ⟨h, -⟩
  unfold Ha.lenY at h
  linarith [Real.pi_lt_d2]

/-- `jambudvipaprajnapti-j10`: The circumference of a circle one yojana across, pi*1, lies strictly between 3 and 4. -/
def c21 : Prop := 3 < π * 1 ∧ π * 1 < 3 + 1

theorem c21_true : c21 := by
  constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_d2]

/-- `jambudvipaprajnapti-j54`: pi*100000 exceeds 316227 yojanas 3 krosas 128 dhanus 13.5 angulas by less than half an angula, and any height between 99000 and 100000 plus the depth 1000 gives a total between 100000 and 101000. -/
def c22 : Prop :=
  (Ha.lenY 316227 3 128 (27 / 2) < π * 100000 ∧
    π * 100000 < Ha.lenY 316227 3 128 (27 / 2) + Ha.angula / 2) ∧
  ∀ h : ℝ, (99000 < h ∧ h < 99000 + 1000) → (100000 < 1000 + h ∧ 1000 + h < 100000 + 1000)

theorem c22_false : ¬ c22 := by
  rintro ⟨⟨h, -⟩, -⟩
  unfold Ha.lenY at h
  linarith [Real.pi_lt_d2]

/-- `jivajivabhigama-sutra-circumferences-s112-add316`: For round islands 300, 400, ..., 900 yojanas across, each circumference π(300+100(k+1)) equals the previous one π(300+100k) plus 316 (k<6). -/
def c23 : Prop :=
  ∀ k : ℕ, k < 6 → π * (400 + 100 * k) = π * (300 + 100 * k) + 316

theorem c23_false : ¬ c23 := by
  intro h
  have := h 0 (by norm_num)
  simp at this
  nlinarith [Real.pi_lt_d2]

/-- `sthananga-sutra-number-classes-and-bhanga-4-364-jumma`: Every positive whole number is of exactly one of the four kinds by its remainder on division by 4: krtayugma (0, 'leaves four'), tryoja (3), dvaparayugma (2), kalyoja (1). -/
def c24 : Prop :=
  ∀ n : ℕ, 0 < n →
    (Ha.krta n ∨ Ha.tryoja n ∨ Ha.dvapara n ∨ Ha.kalyoja n) ∧
    ¬ (Ha.krta n ∧ Ha.tryoja n) ∧ ¬ (Ha.krta n ∧ Ha.dvapara n) ∧
    ¬ (Ha.krta n ∧ Ha.kalyoja n) ∧ ¬ (Ha.tryoja n ∧ Ha.dvapara n) ∧
    ¬ (Ha.tryoja n ∧ Ha.kalyoja n) ∧ ¬ (Ha.dvapara n ∧ Ha.kalyoja n)

theorem c24_true : c24 := by
  intro n _
  unfold Ha.krta Ha.tryoja Ha.dvapara Ha.kalyoja
  omega

/-- `uttaradhyayana-sutra-mathematical-passages-xxxvi-59`: A circle 4,500,000 yojanas across has circumference π·4500000 equal to 3·4500000. -/
def c25 : Prop := π * 4500000 = 3 * 4500000

theorem c25_false : ¬ c25 := by
  intro h; unfold c25 at h; nlinarith [Real.pi_gt_three]

end OldestOpen.Listed.r3u50
