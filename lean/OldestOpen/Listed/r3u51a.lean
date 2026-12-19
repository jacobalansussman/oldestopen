import Mathlib
import OldestOpen.Euclid.Basic

/-!
Unit r3u51, half a (Archimedes, *Book of Lemmas* in Thabit's translation, Props. 5-15; Natyasastra 14
on prosody; Umasvati, *Tattvarthadhigama-bhasya* 3.11 circle rules).

Conventions:
* Plane geometry is in `Pt`; `∠` is the unoriented angle in `[0, π]`; area is `area` (Lebesgue measure).
  A point "on line PQ" is a point of `line[ℝ, P, Q]`; "PQ perpendicular to RS" is
  `inner ℝ (Q - P) (S - R) = 0`.
* An arc of a circle cut off by two points, when it is less than a semicircle, is measured by the central
  angle `∠ P O Q` (Prop. 9: the four arcs cut off by two perpendicular chords are each less than a
  semicircle, since opposite arcs add up to a semicircle).
* Prop. 6 (arbelos): `K` strictly between `R` and `U` (any arbelos); the inscribed circle (centre `C`, radius `ρ`)
  touches the large semicircle from inside and the two small ones from outside, stated by the distances
  of `C` from the three centres (`R/2 - ρ`, `r₁ + ρ`, `r₂ + ρ`); which side of `RU` it lies on is not
  needed (the circle exists in every arbelos). `RK = (3/2) KU` is `dist R K = 3/2 * dist K U`.
* Prop. 7: a square with centre `c` has vertices `c ± v`, `c ± J v` (`J` the quarter turn). The circle
  "about" it passes through the four vertices; the circle "in" it touches the four sides: for each side
  `XY` there is a point `T` of the segment with `dist T O' = r'` and `O' T ⊥ XY`.
* Prop. 8: `K` is on `RU` produced beyond `U` with `UK` equal to the radius,
  `K = U + (r / RU) (U - R)`; the line `KQ` meets the circle at `I` (between `Q` and `K`) and at `A`
  (beyond `Q`). "Other than the diameter": `RU ≠ 2r`.
* Prop. 14 (salinon): `K = R + κ (U - R)`, `Q = R + (1 - κ)(U - R)` with `0 < κ < 1/2`; the semicircles on
  `RU`, `RK`, `QU` are on the side `side R U P ≥ 0`, the one on `KQ` on the other side.
* Natyasastra: a metre (line) of `n` syllables is a `List Bool` of length `n` read from the first
  syllable, `true` = heavy (guru), `false` = light (laghu). The trikas are `Fin 3 → Bool`.
  Prastara step (14.114, 116): under the first heavy put a light, copy the syllables after it, fill
  those before it with heavies. Serial numbers in the nasta rule start at 1.
* Umasvati (as in unit r3u50): the circumference of a circle of diameter `d` is its true length `π d`;
  a circular segment has radius `r > 0` and half central angle `θ`, `0 < θ < π`: chord `2 r sin θ`,
  arrow (depth, isu) `r (1 - cos θ)`, arc `2 r θ`, diameter `2 r`. The arrow-from-chord rule gives the
  smaller of the two arrows, so it is stated for segments not greater than a semicircle (`θ ≤ π/2`).
-/

namespace OldestOpen.Listed.r3u51

open Real OldestOpen.Euclid EuclideanGeometry

namespace Ha

/-- Squared distance in coordinates. -/
def d2 (P Q : Pt) : ℝ := (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2

lemma d2_nonneg (P Q : Pt) : 0 ≤ d2 P Q := by unfold d2; positivity

lemma dist_eq (P Q : Pt) : dist P Q = Real.sqrt (d2 P Q) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]; rfl

lemma dist_sq (P Q : Pt) : dist P Q ^ 2 = d2 P Q := by
  rw [dist_eq, Real.sq_sqrt (d2_nonneg P Q)]

lemma inner_eq (x y : Pt) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma mid_apply (P Q : Pt) (i : Fin 2) : (midpoint ℝ P Q) i = (P i + Q i) / 2 := by
  rw [midpoint_eq_smul_add]; simp; ring

lemma lmap_apply (P Q : Pt) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t : Pt) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]; simp; ring

lemma sqrt_eq' {x y : ℝ} (hy : 0 ≤ y) (h : x = y ^ 2) : Real.sqrt x = y := by
  rw [h, Real.sqrt_sq hy]

lemma pos_of_ne (e : Pt) (h : e ≠ 0) : 0 < e 0 ^ 2 + e 1 ^ 2 := by
  by_contra hc
  apply h
  have h0 : e 0 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
  have h1 : e 1 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
  ext i; fin_cases i <;> simp [h0, h1]

/-- Quarter turn. -/
noncomputable def J (v : Pt) : Pt := !₂[-(v 1), v 0]

/-- Which side of the line `RU` the point `P` is on (sign of a cross product). -/
def side (R U P : Pt) : ℝ := (U 0 - R 0) * (P 1 - R 1) - (U 1 - R 1) * (P 0 - R 0)

/-- Arbelos of Prop. 6 with `RK = k · KU` and an inscribed circle (centre `C`, radius `ρ`). -/
def Arb (R K U C : Pt) (ρ k : ℝ) : Prop :=
  (∃ t : ℝ, 0 < t ∧ t < 1 ∧ K 0 = R 0 + t * (U 0 - R 0) ∧ K 1 = R 1 + t * (U 1 - R 1)) ∧
  dist R K = k * dist K U ∧ 0 < ρ ∧ ρ < dist R U / 2 ∧
  dist C (midpoint ℝ R U) = dist R U / 2 - ρ ∧
  dist C (midpoint ℝ R K) = dist R K / 2 + ρ ∧
  dist C (midpoint ℝ K U) = dist K U / 2 + ρ

lemma arb_core {R K U C : Pt} {ρ k : ℝ} (h : Arb R K U C ρ k) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t = k * (1 - t) ∧ 0 < dist R U ∧
      dist R U * t * (1 - t) = 2 * ρ * (t ^ 2 - t + 1) := by
  obtain ⟨⟨t, ht0, ht1, hK0, hK1⟩, hk, hρ, hρL, h0, h1, h2⟩ := h
  have hL : 0 < dist R U := by linarith
  have hRK : dist R K = t * dist R U := by
    rw [dist_eq, dist_eq]
    have : d2 R K = t ^ 2 * d2 R U := by unfold d2; rw [hK0, hK1]; ring
    rw [this, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le]
  have hKU : dist K U = (1 - t) * dist R U := by
    rw [dist_eq, dist_eq]
    have : d2 K U = (1 - t) ^ 2 * d2 R U := by unfold d2; rw [hK0, hK1]; ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  refine ⟨t, ht0, ht1, ?_, hL, ?_⟩
  · rw [hRK, hKU] at hk
    have := mul_right_cancel₀ hL.ne' (show t * dist R U = (k * (1 - t)) * dist R U by linarith)
    exact this
  · rw [hRK] at h1; rw [hKU] at h2
    have e0 := congrArg (· ^ 2) h0; have e1 := congrArg (· ^ 2) h1; have e2 := congrArg (· ^ 2) h2
    simp only [dist_sq, d2, mid_apply] at e0 e1 e2
    rw [hK0, hK1] at e1 e2
    have hs := dist_sq R U
    unfold d2 at hs
    have key : dist R U * (dist R U * t * (1 - t) - 2 * ρ * (t ^ 2 - t + 1)) = 0 := by
      linear_combination (-1) * e0 + t * e1 + (1 - t) * e2 + (t * (1 - t) / 4) * hs
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hL.ne'
    · linarith

/-- Two perpendicular chords through a common point (coordinates relative to the centre). -/
lemma chords (y0 y1 d0 d1 e0 e1 s t ρ : ℝ)
    (hR : (y0 - s * d0) ^ 2 + (y1 - s * d1) ^ 2 = ρ ^ 2)
    (hU : (y0 + (1 - s) * d0) ^ 2 + (y1 + (1 - s) * d1) ^ 2 = ρ ^ 2)
    (hQ : (y0 - t * e0) ^ 2 + (y1 - t * e1) ^ 2 = ρ ^ 2)
    (hK : (y0 + (1 - t) * e0) ^ 2 + (y1 + (1 - t) * e1) ^ 2 = ρ ^ 2)
    (hDE : d0 * e0 + d1 * e1 = 0) (ha : 0 < d0 ^ 2 + d1 ^ 2) (hb : 0 < e0 ^ 2 + e1 ^ 2) :
    (s ^ 2 + (1 - s) ^ 2) * (d0 ^ 2 + d1 ^ 2) + (t ^ 2 + (1 - t) ^ 2) * (e0 ^ 2 + e1 ^ 2) = 4 * ρ ^ 2 ∧
    (y0 - s * d0) * (y0 + (1 - t) * e0) + (y1 - s * d1) * (y1 + (1 - t) * e1) +
      ((y0 - t * e0) * (y0 + (1 - s) * d0) + (y1 - t * e1) * (y1 + (1 - s) * d1)) = 0 := by
  have hp : 2 * (y0 * d0 + y1 * d1) = (2 * s - 1) * (d0 ^ 2 + d1 ^ 2) := by linear_combination hU - hR
  have hq : 2 * (y0 * e0 + y1 * e1) = (2 * t - 1) * (e0 ^ 2 + e1 ^ 2) := by linear_combination hK - hQ
  have hrs : ρ ^ 2 = (y0 ^ 2 + y1 ^ 2) + s * (1 - s) * (d0 ^ 2 + d1 ^ 2) := by
    linear_combination (-1) * hR - s * hp
  have hrt : ρ ^ 2 = (y0 ^ 2 + y1 ^ 2) + t * (1 - t) * (e0 ^ 2 + e1 ^ 2) := by
    linear_combination (-1) * hQ - t * hq
  have hP : (y0 * d0 + y1 * d1) ^ 2 * (e0 ^ 2 + e1 ^ 2) + (y0 * e0 + y1 * e1) ^ 2 * (d0 ^ 2 + d1 ^ 2)
      - (y0 ^ 2 + y1 ^ 2) * (d0 ^ 2 + d1 ^ 2) * (e0 ^ 2 + e1 ^ 2) = 0 := by
    linear_combination (2 * (y0 * d0 + y1 * d1) * (y0 * e0 + y1 * e1)
      - (d0 * e0 + d1 * e1) * (y0 ^ 2 + y1 ^ 2)) * hDE
  have hp2 : 4 * (y0 * d0 + y1 * d1) ^ 2 = (d0 ^ 2 + d1 ^ 2) ^ 2
      - 4 * (d0 ^ 2 + d1 ^ 2) * (ρ ^ 2 - (y0 ^ 2 + y1 ^ 2)) := by
    linear_combination (2 * (y0 * d0 + y1 * d1) + (2 * s - 1) * (d0 ^ 2 + d1 ^ 2)) * hp
      + 4 * (d0 ^ 2 + d1 ^ 2) * hrs
  have hq2 : 4 * (y0 * e0 + y1 * e1) ^ 2 = (e0 ^ 2 + e1 ^ 2) ^ 2
      - 4 * (e0 ^ 2 + e1 ^ 2) * (ρ ^ 2 - (y0 ^ 2 + y1 ^ 2)) := by
    linear_combination (2 * (y0 * e0 + y1 * e1) + (2 * t - 1) * (e0 ^ 2 + e1 ^ 2)) * hq
      + 4 * (e0 ^ 2 + e1 ^ 2) * hrt
  have key : (d0 ^ 2 + d1 ^ 2) * (e0 ^ 2 + e1 ^ 2) *
      ((d0 ^ 2 + d1 ^ 2) + (e0 ^ 2 + e1 ^ 2) - 8 * ρ ^ 2 + 4 * (y0 ^ 2 + y1 ^ 2)) = 0 := by
    linear_combination 4 * hP - (e0 ^ 2 + e1 ^ 2) * hp2 - (d0 ^ 2 + d1 ^ 2) * hq2
  have hsum : (d0 ^ 2 + d1 ^ 2) + (e0 ^ 2 + e1 ^ 2) = 8 * ρ ^ 2 - 4 * (y0 ^ 2 + y1 ^ 2) := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h (mul_pos ha hb).ne'
    · linarith
  constructor
  · linear_combination hsum + 2 * hrs + 2 * hrt
  · linear_combination (1 - 2 * s) / 2 * hp + (1 - 2 * t) / 2 * hq - 2 * hrs - 2 * hrt
      - (1 / 2) * hsum - (s * (1 - t) + t * (1 - s)) * hDE

lemma angle_sum_pi (O R K Q U : Pt) (ρ : ℝ) (hρ : 0 < ρ) (hR : dist R O = ρ) (hK : dist K O = ρ)
    (hQ : dist Q O = ρ) (hU : dist U O = ρ)
    (h : inner ℝ (R - O) (K - O) + inner ℝ (Q - O) (U - O) = 0) : ∠ R O K + ∠ Q O U = π := by
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  simp only [vsub_eq_sub, ← dist_eq_norm, hR, hK, hQ, hU]
  have : inner ℝ (Q - O) (U - O) = -inner ℝ (R - O) (K - O) := by linarith
  rw [this, neg_div, Real.arccos_neg]; ring

lemma area_cball (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.closedBall O r) = π * r ^ 2 := by
  unfold area
  rw [MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball,
    InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) O r]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Real.pi_nonneg]
  try ring

lemma pi_sq_lt_ten : π ^ 2 < 10 := by
  have h1 := Real.pi_lt_d2; have h2 := Real.pi_gt_three; nlinarith

/-! Trikas: `true` = heavy. -/
def bha : Fin 3 → Bool := ![true, false, false]
def ma : Fin 3 → Bool := ![true, true, true]
def ja : Fin 3 → Bool := ![false, true, false]
def sa : Fin 3 → Bool := ![false, false, true]
def ra : Fin 3 → Bool := ![true, false, true]
def ta : Fin 3 → Bool := ![true, true, false]
def ya : Fin 3 → Bool := ![false, true, true]
def na : Fin 3 → Bool := ![false, false, false]

/-- One step of the prastara: the first heavy becomes light, the syllables after it are copied, those
before it become heavy. -/
def step : List Bool → List Bool
  | [] => []
  | true :: xs => false :: xs
  | false :: xs => true :: step xs

/-- The `k`-th line (from 0) of the prastara of `n`-syllable metres. -/
def row (n k : ℕ) : List Bool := step^[k] (List.replicate n true)

/-- Position of a line in the prastara (lights are binary ones, least significant first). -/
def val : List Bool → ℕ
  | [] => 0
  | b :: xs => (if b then 0 else 1) + 2 * val xs

/-- The nasta rule: halve the serial number; when it halves exactly set a light, otherwise add one,
halve, and set a heavy. -/
def nasta : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, k => if k % 2 = 0 then false :: nasta n (k / 2) else true :: nasta n ((k + 1) / 2)

lemma length_step : ∀ l : List Bool, (step l).length = l.length
  | [] => rfl
  | true :: _ => rfl
  | false :: xs => by simp [step, length_step xs]

lemma val_lt : ∀ l : List Bool, val l < 2 ^ l.length
  | [] => by simp [val]
  | b :: xs => by
    have := val_lt xs
    cases b <;> simp [val, pow_succ] <;> omega

lemma val_rep_true (n : ℕ) : val (List.replicate n true) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, val, ih]

lemma val_rep_false (n : ℕ) : val (List.replicate n false) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, val, ih]
    have := Nat.one_le_two_pow (n := n)
    simp [pow_succ]; omega

lemma val_step : ∀ l : List Bool, l ≠ List.replicate l.length false → val (step l) = val l + 1
  | [], h => absurd rfl h
  | true :: xs, _ => by simp [step, val]; omega
  | false :: xs, h => by
    have h' : xs ≠ List.replicate xs.length false := by
      intro hx; apply h; simp only [List.length_cons, List.replicate_succ]; rw [← hx]
    simp [step, val, val_step xs h']; omega

lemma val_inj : ∀ l m : List Bool, l.length = m.length → val l = val m → l = m
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: m, h, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [val] at hv
    have hab : a = b := by cases a <;> cases b <;> simp at hv ⊢ <;> omega
    subst hab
    have : val l = val m := by cases a <;> simp at hv <;> omega
    rw [val_inj l m h this]

lemma row_spec (n : ℕ) : ∀ k, k < 2 ^ n → (row n k).length = n ∧ val (row n k) = k
  | 0, _ => by simp [row, val_rep_true]
  | k + 1, hk => by
    obtain ⟨hl, hv⟩ := row_spec n k (by omega)
    have hne : row n k ≠ List.replicate (row n k).length false := by
      intro h; rw [hl] at h
      have := congrArg val h; rw [hv, val_rep_false] at this; omega
    have hs : row n (k + 1) = step (row n k) := by
      simp only [row]; rw [Function.iterate_succ_apply']
    rw [hs, length_step, val_step _ hne, hl, hv]; exact ⟨rfl, rfl⟩

lemma row_eq_of_val (n : ℕ) (l : List Bool) (hl : l.length = n) : row n (val l) = l := by
  have h := val_lt l; rw [hl] at h
  obtain ⟨h1, h2⟩ := row_spec n (val l) h
  exact val_inj _ _ (by rw [h1, hl]) h2

lemma row_last (n : ℕ) : row n (2 ^ n - 1) = List.replicate n false := by
  have := row_eq_of_val n (List.replicate n false) (by simp)
  rwa [val_rep_false] at this

lemma nasta_spec : ∀ n k : ℕ, 1 ≤ k → k ≤ 2 ^ n → (nasta n k).length = n ∧ val (nasta n k) = k - 1
  | 0, k, h1, h2 => by simp at h2; simp [nasta, val]; omega
  | n + 1, k, h1, h2 => by
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    by_cases he : k % 2 = 0
    · obtain ⟨hl, hv⟩ := nasta_spec n (k / 2) (by omega) (by omega)
      simp only [nasta, he, ite_true, List.length_cons, hl, val, hv]
      refine ⟨trivial, ?_⟩
      simp; omega
    · obtain ⟨hl, hv⟩ := nasta_spec n ((k + 1) / 2) (by omega) (by omega)
      simp only [nasta, he, ite_false, List.length_cons, hl, val, hv]
      refine ⟨trivial, ?_⟩
      simp; omega

/-- Distance between a point given in the frame `(U - R, J (U - R))` at `R` and a point of `RU`. -/
private lemma frame_dist (R U : Pt) (a b g : ℝ) (P Q : Pt)
    (hP0 : P 0 = R 0 + a * (U 0 - R 0) - b * (U 1 - R 1))
    (hP1 : P 1 = R 1 + a * (U 1 - R 1) + b * (U 0 - R 0))
    (hQ0 : Q 0 = R 0 + g * (U 0 - R 0)) (hQ1 : Q 1 = R 1 + g * (U 1 - R 1))
    (c : ℝ) (hc : 0 ≤ c) (hcc : (a - g) ^ 2 + b ^ 2 = c ^ 2) : dist P Q = c * dist R U := by
  rw [dist_eq, dist_eq]
  have : d2 P Q = c ^ 2 * d2 R U := by
    unfold d2; rw [hP0, hP1, hQ0, hQ1]
    linear_combination ((U 0 - R 0) ^ 2 + (U 1 - R 1) ^ 2) * hcc
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

end Ha

/-! ## Archimedes, *Book of Lemmas* (Thabit's translation) -/

/-- `archimedes-book-of-lemmas-p05-lem`: For any triangle QRU, if X lies on the perpendicular from Q to RU and on the perpendicular from U to QR, X differs from R, and I is the point of line RX with UI perpendicular to RX, then U, I, Q are collinear. -/
def c01 : Prop :=
  ∀ Q R U X I : Pt, AffineIndependent ℝ ![Q, R, U] →
    inner ℝ (X - Q) (U - R) = 0 → inner ℝ (X - U) (R - Q) = 0 →
    X ≠ R → I ∈ line[ℝ, R, X] → inner ℝ (U - I) (X - R) = 0 →
    Collinear ℝ {U, I, Q}

theorem c01_true : c01 := by
  intro Q R U X I hT h1 h2 hXR _ h3
  have hQU : Q ≠ U := by
    intro h
    have := hT.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
    simp [h] at this
  rw [Ha.inner_eq] at h1 h2 h3
  simp only [PiLp.sub_apply] at h1 h2 h3
  have hb : (Q 0 - U 0) * (X 0 - R 0) + (Q 1 - U 1) * (X 1 - R 1) = 0 := by
    linear_combination -h1 - h2
  have ha : (I 0 - U 0) * (X 0 - R 0) + (I 1 - U 1) * (X 1 - R 1) = 0 := by
    linear_combination -h3
  have hc0 : (X 0 - R 0) * ((I 0 - U 0) * (Q 1 - U 1) - (I 1 - U 1) * (Q 0 - U 0)) = 0 := by
    linear_combination (Q 1 - U 1) * ha - (I 1 - U 1) * hb
  have hc1 : (X 1 - R 1) * ((I 0 - U 0) * (Q 1 - U 1) - (I 1 - U 1) * (Q 0 - U 0)) = 0 := by
    linear_combination -(Q 0 - U 0) * ha + (I 0 - U 0) * hb
  have hcr : (I 0 - U 0) * (Q 1 - U 1) - (I 1 - U 1) * (Q 0 - U 0) = 0 := by
    by_cases hn : X 0 - R 0 = 0
    · have hn1 : X 1 - R 1 ≠ 0 := by
        intro hn1; apply hXR; ext i; fin_cases i <;> simp <;> linarith
      exact (mul_eq_zero.mp hc1).resolve_left hn1
    · exact (mul_eq_zero.mp hc0).resolve_left hn
  have hB : 0 < (Q - U) 0 ^ 2 + (Q - U) 1 ^ 2 := Ha.pos_of_ne _ (sub_ne_zero.mpr hQU)
  simp only [PiLp.sub_apply] at hB
  set B := (Q 0 - U 0) ^ 2 + (Q 1 - U 1) ^ 2 with hBdef
  set ab := (I 0 - U 0) * (Q 0 - U 0) + (I 1 - U 1) * (Q 1 - U 1) with habdef
  have e0 : (I 0 - U 0) * B = ab * (Q 0 - U 0) := by
    rw [hBdef, habdef]; linear_combination (Q 1 - U 1) * hcr
  have e1 : (I 1 - U 1) * B = ab * (Q 1 - U 1) := by
    rw [hBdef, habdef]; linear_combination -(Q 0 - U 0) * hcr
  rw [collinear_iff_of_mem (p₀ := U) (by simp)]
  refine ⟨Q - U, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with h | h | h <;> rw [h]
  · exact ⟨0, by simp⟩
  · refine ⟨ab / B, ?_⟩
    have f0 : ab / B * (Q 0 - U 0) = I 0 - U 0 := by
      rw [div_mul_eq_mul_div, ← e0, mul_div_cancel_right₀ _ hB.ne']
    have f1 : ab / B * (Q 1 - U 1) = I 1 - U 1 := by
      rw [div_mul_eq_mul_div, ← e1, mul_div_cancel_right₀ _ hB.ne']
    ext i; fin_cases i <;> simp <;> linarith
  · exact ⟨1, by simp⟩

/-- `archimedes-book-of-lemmas-p06-gen`: For every k > 0 and every arbelos with RK = k KU the touching circle exists, and for every such circle RU/(2 rho) = (k^2+k+1)/k. -/
def c03 : Prop :=
  ∀ k : ℝ, 0 < k → ∀ R K U : Pt, Sbtw ℝ R K U → dist R K = k * dist K U →
    (∃ (C : Pt) (ρ : ℝ), 0 < ρ ∧ dist C (midpoint ℝ R U) = dist R U / 2 - ρ ∧
      dist C (midpoint ℝ R K) = dist R K / 2 + ρ ∧ dist C (midpoint ℝ K U) = dist K U / 2 + ρ) ∧
    ∀ (C : Pt) (ρ : ℝ), (0 < ρ ∧ dist C (midpoint ℝ R U) = dist R U / 2 - ρ ∧
      dist C (midpoint ℝ R K) = dist R K / 2 + ρ ∧ dist C (midpoint ℝ K U) = dist K U / 2 + ρ) →
      dist R U / (2 * ρ) = (k ^ 2 + k + 1) / k

theorem c03_true : c03 := by
  intro k hk R K U hS hk'
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hKt⟩, hKR, hKU⟩ := hS
  have hK0 : K 0 = R 0 + t * (U 0 - R 0) := by rw [← hKt, Ha.lmap_apply]
  have hK1 : K 1 = R 1 + t * (U 1 - R 1) := by rw [← hKt, Ha.lmap_apply]
  have ht0' : t ≠ 0 := by rintro rfl; apply hKR; rw [← hKt]; simp
  have ht1' : t ≠ 1 := by rintro rfl; apply hKU; rw [← hKt]; simp
  have hRU : R ≠ U := by rintro rfl; apply hKR; rw [← hKt]; simp
  have ht0 : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
  have ht1 : t < 1 := lt_of_le_of_ne ht1 ht1'
  have h1t : (1 - t) ≠ 0 := by intro h; apply ht1'; linarith
  have hL : 0 < dist R U := dist_pos.mpr hRU
  have hRK : dist R K = t * dist R U := by
    rw [dist_comm]
    exact Ha.frame_dist R U t 0 0 K R (by rw [hK0]; ring) (by rw [hK1]; ring) (by ring) (by ring)
      t ht0.le (by ring)
  have hKU' : dist K U = (1 - t) * dist R U :=
    Ha.frame_dist R U t 0 1 K U (by rw [hK0]; ring) (by rw [hK1]; ring) (by ring) (by ring)
      (1 - t) (by linarith) (by ring)
  have htk : t = k * (1 - t) := by
    rw [hRK, hKU'] at hk'
    exact mul_right_cancel₀ hL.ne' (by linear_combination hk')
  have hk_eq : k = t / (1 - t) := by field_simp; linarith
  have hD : 0 < t ^ 2 - t + 1 := by nlinarith
  have hDne : t ^ 2 - t + 1 ≠ 0 := hD.ne'
  have hval : (k ^ 2 + k + 1) / k = (t ^ 2 - t + 1) / (t * (1 - t)) := by
    rw [hk_eq]; field_simp; ring
  constructor
  · obtain ⟨E, hE⟩ : ∃ E : ℝ, E = t ^ 2 - t + 1 := ⟨_, rfl⟩
    have hE0 : 0 < E := hE ▸ hD
    have hEne : E ≠ 0 := hE0.ne'
    set a := t * (1 + t) / (2 * E) with ha
    set b := t * (1 - t) / E with hb
    set q := t * (1 - t) / (2 * E) with hq
    have hq0 : 0 < q := by rw [hq]; exact div_pos (mul_pos ht0 (by linarith)) (by positivity)
    have hq1 : q ≤ 1 / 2 := by
      rw [hq, div_le_iff₀ (by positivity), hE]; nlinarith
    refine ⟨!₂[R 0 + a * (U 0 - R 0) - b * (U 1 - R 1), R 1 + a * (U 1 - R 1) + b * (U 0 - R 0)],
      q * dist R U, mul_pos hq0 hL, ?_, ?_, ?_⟩
    · rw [Ha.frame_dist R U a b (1 / 2) _ _ (by simp) (by simp) (by rw [Ha.mid_apply]; ring)
        (by rw [Ha.mid_apply]; ring) (1 / 2 - q) (by linarith)
        (by rw [ha, hb, hq]; field_simp; rw [hE]; ring)]
      ring
    · rw [Ha.frame_dist R U a b (t / 2) _ _ (by simp) (by simp) (by rw [Ha.mid_apply, hK0]; ring)
        (by rw [Ha.mid_apply, hK1]; ring) (t / 2 + q) (by linarith)
        (by rw [ha, hb, hq]; field_simp; rw [hE]; ring), hRK]
      ring
    · rw [Ha.frame_dist R U a b ((1 + t) / 2) _ _ (by simp) (by simp) (by rw [Ha.mid_apply, hK0]; ring)
        (by rw [Ha.mid_apply, hK1]; ring) ((1 - t) / 2 + q) (by linarith)
        (by rw [ha, hb, hq]; field_simp; rw [hE]; ring), hKU']
      ring
  · rintro C ρ ⟨hρ, h0, h1, h2⟩
    rw [hRK] at h1; rw [hKU'] at h2
    have e0 := congrArg (· ^ 2) h0; have e1 := congrArg (· ^ 2) h1; have e2 := congrArg (· ^ 2) h2
    simp only [Ha.dist_sq, Ha.d2, Ha.mid_apply] at e0 e1 e2
    rw [hK0, hK1] at e1 e2
    have hs := Ha.dist_sq R U
    unfold Ha.d2 at hs
    have key : dist R U * (dist R U * t * (1 - t) - 2 * ρ * (t ^ 2 - t + 1)) = 0 := by
      linear_combination (-1) * e0 + t * e1 + (1 - t) * e2 + (t * (1 - t) / 4) * hs
    have hkey := (mul_eq_zero.mp key).resolve_left hL.ne'
    rw [hval, div_eq_div_iff (by positivity) (mul_pos ht0 (by linarith)).ne']
    linear_combination hkey

/-- `archimedes-book-of-lemmas-p06`: In every arbelos whose K divides RU with RK = 3/2 KU, a circle touching the large semicircle from inside and the two small ones from outside exists, and for every such circle RU/(2 rho) = 19/6. -/
def c02 : Prop :=
  ∀ R K U : Pt, Sbtw ℝ R K U → dist R K = 3 / 2 * dist K U →
    (∃ (C : Pt) (ρ : ℝ), 0 < ρ ∧ dist C (midpoint ℝ R U) = dist R U / 2 - ρ ∧
      dist C (midpoint ℝ R K) = dist R K / 2 + ρ ∧ dist C (midpoint ℝ K U) = dist K U / 2 + ρ) ∧
    ∀ (C : Pt) (ρ : ℝ), (0 < ρ ∧ dist C (midpoint ℝ R U) = dist R U / 2 - ρ ∧
      dist C (midpoint ℝ R K) = dist R K / 2 + ρ ∧ dist C (midpoint ℝ K U) = dist K U / 2 + ρ) →
      dist R U / (2 * ρ) = 19 / 6

theorem c02_true : c02 := by
  intro R K U hS hk
  have h := c03_true (3 / 2) (by norm_num) R K U hS hk
  have e : ((3 / 2 : ℝ) ^ 2 + 3 / 2 + 1) / (3 / 2) = 19 / 6 := by norm_num
  rw [e] at h
  exact h

/-- `archimedes-book-of-lemmas-p06-lem`: For any triangle RQK, if W lies on the perpendicular from R to QK and on the perpendicular from K to QR, and W differs from Q, then QW is perpendicular to RK. -/
def c04 : Prop :=
  ∀ R Q K W : Pt, AffineIndependent ℝ ![R, Q, K] →
    inner ℝ (W - R) (K - Q) = 0 → inner ℝ (W - K) (Q - R) = 0 → W ≠ Q →
    inner ℝ (W - Q) (K - R) = 0

theorem c04_true : c04 := by
  intro R Q K W _ h1 h2 _
  rw [Ha.inner_eq] at h1 h2 ⊢
  simp only [PiLp.sub_apply] at h1 h2 ⊢
  linear_combination h1 + h2

/-- `archimedes-book-of-lemmas-p07`: The circle through the four vertices of a square has twice the area of the circle touching its four sides. -/
def c05 : Prop :=
  ∀ (c v A B C D : Pt), v ≠ 0 → A = c + v → B = c + Ha.J v → C = c - v → D = c - Ha.J v →
    ∀ (O : Pt) (r : ℝ), dist A O = r → dist B O = r → dist C O = r → dist D O = r →
    ∀ (O' : Pt) (r' : ℝ), 0 < r' →
      (∃ T ∈ segment ℝ A B, dist T O' = r' ∧ inner ℝ (O' - T) (B - A) = 0) →
      (∃ T ∈ segment ℝ B C, dist T O' = r' ∧ inner ℝ (O' - T) (C - B) = 0) →
      (∃ T ∈ segment ℝ C D, dist T O' = r' ∧ inner ℝ (O' - T) (D - C) = 0) →
      (∃ T ∈ segment ℝ D A, dist T O' = r' ∧ inner ℝ (O' - T) (A - D) = 0) →
      area (Metric.closedBall O r) = 2 * area (Metric.closedBall O' r')

theorem c05_true : c05 := by
  intro c v A B C D hv hA hB hC hD O r hAO hBO hCO hDO O' r' hr' h1 _ h3 _
  subst hA hB hC hD
  have hV := Ha.pos_of_ne v hv
  have hr0 : 0 ≤ r := by rw [← hAO]; exact dist_nonneg
  -- circumscribed circle: r ^ 2 = |v| ^ 2
  have eA := Ha.dist_sq (c + v) O; rw [hAO] at eA
  have eB := Ha.dist_sq (c + Ha.J v) O; rw [hBO] at eB
  have eC := Ha.dist_sq (c - v) O; rw [hCO] at eC
  have eD := Ha.dist_sq (c - Ha.J v) O; rw [hDO] at eD
  simp only [Ha.d2, Ha.J, PiLp.add_apply, PiLp.sub_apply] at eA eB eC eD
  simp at eB eD
  have hv1 : v 0 * (c 0 - O 0) + v 1 * (c 1 - O 1) = 0 := by linear_combination (eC - eA) / 4
  have hv2 : -(v 1) * (c 0 - O 0) + v 0 * (c 1 - O 1) = 0 := by linear_combination (eD - eB) / 4
  have hy : ((c 0 - O 0) ^ 2 + (c 1 - O 1) ^ 2) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
    linear_combination (v 0 * (c 0 - O 0) + v 1 * (c 1 - O 1)) * hv1
      + (-(v 1) * (c 0 - O 0) + v 0 * (c 1 - O 1)) * hv2
  have hy0 := (mul_eq_zero.mp hy).resolve_right hV.ne'
  have hr2 : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by linear_combination (eA + eC) / 2 + hy0
  -- inscribed circle: r' ^ 2 = |v| ^ 2 / 2
  obtain ⟨T1, ⟨a1, b1, -, -, hab1, rfl⟩, hd1, hp1⟩ := h1
  obtain ⟨T3, ⟨a3, b3, -, -, hab3, rfl⟩, hd3, hp3⟩ := h3
  obtain rfl : b1 = 1 - a1 := by linarith
  obtain rfl : b3 = 1 - a3 := by linarith
  have f1 := Ha.dist_sq (a1 • (c + v) + (1 - a1) • (c + Ha.J v)) O'; rw [hd1] at f1
  have f3 := Ha.dist_sq (a3 • (c - v) + (1 - a3) • (c - Ha.J v)) O'; rw [hd3] at f3
  rw [Ha.inner_eq] at hp1 hp3
  simp only [Ha.d2, Ha.J, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at f1 f3 hp1 hp3
  simp at f1 f3 hp1 hp3
  set z0 := O' 0 - c 0
  set z1 := O' 1 - c 1
  set V := v 0 ^ 2 + v 1 ^ 2
  set zn := z0 * (v 0 - v 1) + z1 * (v 1 + v 0)
  have g1 : r' ^ 2 * (2 * V) = (zn - V) ^ 2 := by
    linear_combination (2 * V) * f1
      + ((O' 0 - (a1 * (c 0 + v 0) + (1 - a1) * (c 0 + -v 1))) * (-(v 1) - v 0)
        + (O' 1 - (a1 * (c 1 + v 1) + (1 - a1) * (c 1 + v 0))) * (v 0 - v 1)) * hp1
  have g3 : r' ^ 2 * (2 * V) = (zn + V) ^ 2 := by
    linear_combination (2 * V) * f3
      + ((O' 0 - (a3 * (c 0 - v 0) + (1 - a3) * (c 0 - -v 1))) * (v 1 + v 0)
        + (O' 1 - (a3 * (c 1 - v 1) + (1 - a3) * (c 1 - v 0))) * (v 1 - v 0)) * hp3
  have hzn : zn * V = 0 := by linear_combination (g1 - g3) / 4
  have hzn0 := (mul_eq_zero.mp hzn).resolve_right hV.ne'
  have hr'2 : r' ^ 2 = V / 2 := by
    rw [hzn0] at g1
    have h' : V * (2 * r' ^ 2 - V) = 0 := by linear_combination g1
    have := (mul_eq_zero.mp h').resolve_left hV.ne'
    linarith
  rw [Ha.area_cball O hr0, Ha.area_cball O' hr'.le, hr2, hr'2]; ring

/-- `archimedes-book-of-lemmas-p08`: For a chord RU (not a diameter) produced to K with UK the radius, and the line KQ meeting the circle at I and A, arc RA is three times arc IU (central angles). -/
def c06 : Prop :=
  ∀ (Q R U K I A : Pt) (r : ℝ), 0 < r → dist R Q = r → dist U Q = r → R ≠ U → dist R U ≠ 2 * r →
    K = U + (r / dist R U) • (U - R) →
    I = Q + (r / dist K Q) • (K - Q) → A = Q - (r / dist K Q) • (K - Q) →
    ∠ R Q A = 3 * ∠ I Q U

theorem c06_true : c06 := by
  intro Q R U K I A r hr hRQ hUQ hRU hdia hK hI hA
  set u := U - Q with hu
  set p := R - Q with hp
  set d := dist R U with hd
  have hnu : ‖u‖ = r := by rw [hu, ← dist_eq_norm, hUQ]
  have hnp : ‖p‖ = r := by rw [hp, ← dist_eq_norm, hRQ]
  have hnd : ‖u - p‖ = d := by
    rw [hd, dist_eq_norm, hu, hp, norm_sub_rev]; congr 1; abel
  have hd0 : 0 < d := dist_pos.mpr hRU
  have hd2 : d < 2 * r := by
    have := norm_sub_le u p; rw [hnu, hnp, hnd] at this
    exact lt_of_le_of_ne (by linarith) hdia
  set k := K - Q with hk
  have hkv : k = u + (r / d) • (u - p) := by
    rw [hk, hK, hu, hp]; module
  have hup : inner ℝ u p = r ^ 2 - d ^ 2 / 2 := by
    have := norm_sub_sq_real u p; rw [hnu, hnp, hnd] at this; linarith
  have hku : inner ℝ k u = r ^ 2 + r * d / 2 := by
    rw [hkv, inner_add_left, real_inner_smul_left, inner_sub_left u p u, real_inner_self_eq_norm_sq u,
      real_inner_comm u p, hup, hnu]
    field_simp; ring
  have hpk : inner ℝ p k = r ^ 2 - d ^ 2 / 2 - r * d / 2 := by
    rw [hkv, inner_add_right, real_inner_smul_right, inner_sub_right p u p, real_inner_self_eq_norm_sq p,
      real_inner_comm u p, hup, hnp]
    field_simp; ring
  have hkk : ‖k‖ ^ 2 = 2 * r ^ 2 + r * d := by
    rw [hkv, norm_add_sq_real, norm_smul, real_inner_smul_right, inner_sub_right u u p,
      real_inner_self_eq_norm_sq u, hup, hnu, hnd, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp; ring
  set N := ‖k‖ with hN
  have hN0 : 0 < N := by
    have h2 : 0 < N ^ 2 := by rw [hkk]; positivity
    rcases (norm_nonneg k).lt_or_eq with h | h
    · rw [hN]; exact h
    · rw [hN, ← h] at h2; simp at h2
  have hKQ : dist K Q = N := by rw [dist_eq_norm]
  rw [hKQ] at hI hA
  have hIQ : I - Q = (r / N) • k := by rw [hI]; abel
  have hAQ : A - Q = -((r / N) • k) := by rw [hA]; abel
  have hpos : 0 < r / N := div_pos hr hN0
  have e1 : ∠ R Q A = π - InnerProductGeometry.angle p k := by
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub, hAQ, InnerProductGeometry.angle_neg_right,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hpos]
  have e2 : ∠ I Q U = InnerProductGeometry.angle k u := by
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub, hIQ, InnerProductGeometry.angle_smul_left_of_pos _ _ hpos]
  rw [e1, e2]
  set θ := InnerProductGeometry.angle k u
  set c := (r + d / 2) / N with hc
  have hcos : Real.cos θ = c := by
    rw [InnerProductGeometry.cos_angle, hku, hnu, hc, ← hN]; field_simp; try ring
  have hc2 : c ^ 2 = (r + d / 2) / (2 * r) := by
    rw [hc, div_pow, hkk]; field_simp; try ring
  have hcpos : 0 < c := by positivity
  have hchalf : 1 / 2 < c := by
    have : 1 / 4 < c ^ 2 := by
      rw [hc2, lt_div_iff₀ (by positivity)]; linarith
    nlinarith
  have hθ3 : θ < π / 3 := by
    by_contra h; push_neg at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (InnerProductGeometry.angle_le_pi k u) h
    rw [Real.cos_pi_div_three, hcos] at this; linarith
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg k u
  have hcp : Real.cos (InnerProductGeometry.angle p k) = Real.cos (π - 3 * θ) := by
    rw [Real.cos_pi_sub, Real.cos_three_mul, hcos, InnerProductGeometry.cos_angle, hpk, hnp, ← hN]
    have : 4 * c ^ 3 - 3 * c = c * (4 * c ^ 2 - 3) := by ring
    rw [this, hc2, hc]; field_simp; ring
  have := Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg p k, InnerProductGeometry.angle_le_pi p k⟩
    ⟨by linarith, by linarith⟩ hcp
  rw [this]; ring

/-- `archimedes-book-of-lemmas-p09`: For perpendicular chords RU, QK of a circle crossing at a point X strictly inside both and not the centre, angle ROK + angle QOU = angle ROQ + angle KOU (arcs by central angles). -/
def c07 : Prop :=
  ∀ (O R U Q K X : Pt) (ρ : ℝ), 0 < ρ → dist R O = ρ → dist U O = ρ → dist Q O = ρ → dist K O = ρ →
    R ≠ U → Q ≠ K → Sbtw ℝ R X U → Sbtw ℝ Q X K → X ≠ O → inner ℝ (U - R) (K - Q) = 0 →
    ∠ R O K + ∠ Q O U = ∠ R O Q + ∠ K O U

theorem c07_true : c07 := by
  intro O R U Q K X ρ hρ hR hU hQ hK hRU hQK hX1 hX2 _ hDE
  replace hX1 := hX1.wbtw; replace hX2 := hX2.wbtw
  obtain ⟨s, -, rfl⟩ := hX1
  obtain ⟨t, -, hX⟩ := hX2
  obtain ⟨e, he⟩ : ∃ e, K - Q = e := ⟨_, rfl⟩
  have he0 : e ≠ 0 := by rw [← he]; exact sub_ne_zero.mpr hQK.symm
  have hQ' : Q = AffineMap.lineMap R U s - t • e := by
    rw [← hX, ← he, AffineMap.lineMap_apply_module]; module
  have hK' : K = AffineMap.lineMap R U s + (1 - t) • e := by
    rw [← hX, ← he, AffineMap.lineMap_apply_module]; module
  clear hX he
  subst hQ' hK'
  have ha := Ha.pos_of_ne (U - R) (sub_ne_zero.mpr hRU.symm)
  have hb := Ha.pos_of_ne e he0
  have eR := Ha.dist_sq R O; have eU := Ha.dist_sq U O
  have eQ := Ha.dist_sq (AffineMap.lineMap R U s - t • e) O
  have eK := Ha.dist_sq (AffineMap.lineMap R U s + (1 - t) • e) O
  rw [hR] at eR; rw [hU] at eU; rw [hQ] at eQ; rw [hK] at eK
  rw [Ha.inner_eq] at hDE
  simp only [Ha.d2, Ha.lmap_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    at eR eU eQ eK hDE ha
  have hc := Ha.chords (R 0 + s * (U 0 - R 0) - O 0) (R 1 + s * (U 1 - R 1) - O 1)
    (U 0 - R 0) (U 1 - R 1) (e 0) (e 1) s t ρ
    (by linear_combination -eR) (by linear_combination -eU) (by linear_combination -eQ)
    (by linear_combination -eK) (by linear_combination hDE) ha hb
  have h1 : ∠ R O (AffineMap.lineMap R U s + (1 - t) • e) + ∠ (AffineMap.lineMap R U s - t • e) O U = π := by
    apply Ha.angle_sum_pi _ _ _ _ _ ρ hρ hR hK hQ hU
    rw [Ha.inner_eq, Ha.inner_eq]
    simp only [Ha.lmap_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination hc.2
  have h2 : ∠ R O (AffineMap.lineMap R U s - t • e) + ∠ (AffineMap.lineMap R U s + (1 - t) • e) O U = π := by
    apply Ha.angle_sum_pi _ _ _ _ _ ρ hρ hR hQ hK hU
    rw [Ha.inner_eq, Ha.inner_eq]
    simp only [Ha.lmap_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination hc.2 + hDE
  rw [h1, h2]

/-- `archimedes-book-of-lemmas-p10`: For a circle (centre O, radius rho), tangency points R != Q of the tangents from U, a secant from U meeting the circle at K and V != K, A != Q on the circle with QA parallel to UK, A != R, X on lines AR and UK, H the foot of the perpendicular from X on line AQ: AH = HQ. -/
def c08 : Prop :=
  ∀ (O R K Q U V A X H : Pt) (ρ : ℝ), 0 < ρ →
    dist R O = ρ → dist K O = ρ → dist Q O = ρ → dist V O = ρ → dist A O = ρ →
    R ≠ Q → inner ℝ (U - R) (R - O) = 0 → inner ℝ (U - Q) (Q - O) = 0 →
    V ≠ K → V ∈ line[ℝ, U, K] →
    A ≠ Q → (∃ c : ℝ, A - Q = c • (K - U)) →
    A ≠ R → X ∈ line[ℝ, A, R] → X ∈ line[ℝ, U, K] →
    H ∈ line[ℝ, A, Q] → inner ℝ (X - H) (Q - A) = 0 →
    dist A H = dist H Q

/-- `archimedes-book-of-lemmas-p11`: For perpendicular chords RU, KQ of a circle of radius rho crossing at X strictly inside both and not the centre, RX^2 + XU^2 + KX^2 + XQ^2 = (2 rho)^2. -/
def c09 : Prop :=
  ∀ (O R U K Q X : Pt) (ρ : ℝ), 0 < ρ → dist R O = ρ → dist U O = ρ → dist K O = ρ → dist Q O = ρ →
    R ≠ U → K ≠ Q → Sbtw ℝ R X U → Sbtw ℝ K X Q → X ≠ O → inner ℝ (U - R) (Q - K) = 0 →
    dist R X ^ 2 + dist X U ^ 2 + dist K X ^ 2 + dist X Q ^ 2 = (2 * ρ) ^ 2

theorem c09_true : c09 := by
  intro O R U K Q X ρ hρ hR hU hK hQ hRU hKQ hX1 hX2 _ hDE
  replace hX1 := hX1.wbtw; replace hX2 := hX2.wbtw
  obtain ⟨s, -, rfl⟩ := hX1
  obtain ⟨t, -, hX⟩ := hX2
  obtain ⟨e, he⟩ : ∃ e, Q - K = e := ⟨_, rfl⟩
  have he0 : e ≠ 0 := by rw [← he]; exact sub_ne_zero.mpr hKQ.symm
  have hK' : K = AffineMap.lineMap R U s - t • e := by
    rw [← hX, ← he, AffineMap.lineMap_apply_module]; module
  have hQ' : Q = AffineMap.lineMap R U s + (1 - t) • e := by
    rw [← hX, ← he, AffineMap.lineMap_apply_module]; module
  clear hX he
  subst hQ' hK'
  have ha := Ha.pos_of_ne (U - R) (sub_ne_zero.mpr hRU.symm)
  have hb := Ha.pos_of_ne e he0
  have eR := Ha.dist_sq R O; have eU := Ha.dist_sq U O
  have eK := Ha.dist_sq (AffineMap.lineMap R U s - t • e) O
  have eQ := Ha.dist_sq (AffineMap.lineMap R U s + (1 - t) • e) O
  rw [hR] at eR; rw [hU] at eU; rw [hQ] at eQ; rw [hK] at eK
  rw [Ha.inner_eq] at hDE
  simp only [Ha.d2, Ha.lmap_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    at eR eU eQ eK hDE ha
  have hc := Ha.chords (R 0 + s * (U 0 - R 0) - O 0) (R 1 + s * (U 1 - R 1) - O 1)
    (U 0 - R 0) (U 1 - R 1) (e 0) (e 1) s t ρ
    (by linear_combination -eR) (by linear_combination -eU) (by linear_combination -eK)
    (by linear_combination -eQ) (by linear_combination hDE) ha hb
  simp only [Ha.dist_sq, Ha.d2, Ha.lmap_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  linear_combination hc.1

/-- `archimedes-book-of-lemmas-p12`: For a semicircle on diameter RK (centre O), Q and A distinct points of it on the same side of RK (not R or K), U on the tangents at Q and A, B the meeting point of lines QK and AR, U != B: UB is perpendicular to RK. -/
def c10 : Prop :=
  ∀ (O R K U Q A B : Pt) (ρ : ℝ), 0 < ρ → O = midpoint ℝ R K → dist R O = ρ →
    dist Q O = ρ → dist A O = ρ → Q ≠ A → Q ≠ R → Q ≠ K → A ≠ R → A ≠ K →
    line[ℝ, R, K].SSameSide Q A →
    inner ℝ (U - Q) (Q - O) = 0 → inner ℝ (U - A) (A - O) = 0 →
    B ∈ line[ℝ, Q, K] → B ∈ line[ℝ, A, R] → U ≠ B →
    inner ℝ (U - B) (K - R) = 0

/-- `archimedes-book-of-lemmas-p12-lem`: If UQ = UA and B inside the angle QUA satisfies angle QBA = angle UQB + angle UAB, then QU = BU. -/
def c11 : Prop :=
  ∀ U Q A B : Pt, AffineIndependent ℝ ![U, Q, A] → dist U Q = dist U A →
    (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ B = U + α • (Q - U) + β • (A - U)) → B ≠ Q → B ≠ A →
    ∠ Q B A = ∠ U Q B + ∠ U A B → dist Q U = dist B U

/-- `archimedes-book-of-lemmas-p13`: For a circle with centre O the midpoint of diameter RU, a chord KQ whose line misses O, A and X the feet on line KQ of the perpendiculars from R and U: KA = XQ. -/
def c12 : Prop :=
  ∀ (O R U K Q A X : Pt) (ρ : ℝ), 0 < ρ → O = midpoint ℝ R U → dist R O = ρ → dist U O = ρ →
    dist K O = ρ → dist Q O = ρ → K ≠ Q → O ∉ line[ℝ, K, Q] →
    A ∈ line[ℝ, K, Q] → inner ℝ (R - A) (Q - K) = 0 →
    X ∈ line[ℝ, K, Q] → inner ℝ (U - X) (Q - K) = 0 →
    dist K A = dist X Q

theorem c12_true : c12 := by
  intro O R U K Q A X ρ _ hO _ _ hK hQ _ _ hA hRA hX hUX
  obtain ⟨α, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ)).mp hA
  obtain ⟨ξ, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ)).mp hX
  have eK := Ha.dist_sq K O; have eQ := Ha.dist_sq Q O
  rw [hK] at eK; rw [hQ] at eQ
  rw [Ha.inner_eq] at hRA hUX
  subst hO
  simp only [Ha.d2, Ha.lmap_apply, Ha.mid_apply, PiLp.sub_apply] at eK eQ hRA hUX
  have hB := Ha.pos_of_ne (Q - K) (sub_ne_zero.mpr ‹K ≠ Q›.symm)
  simp only [PiLp.sub_apply] at hB
  have key : (α + ξ - 1) * ((Q 0 - K 0) ^ 2 + (Q 1 - K 1) ^ 2) = 0 := by
    linear_combination -hRA - hUX + eQ - eK
  have hαξ : α = 1 - ξ := by
    rcases mul_eq_zero.mp key with h | h
    · linarith
    · exact absurd h hB.ne'
  subst hαξ
  rw [Ha.dist_eq, Ha.dist_eq]
  congr 1
  simp only [Ha.d2, Ha.lmap_apply]
  ring

/-- `archimedes-book-of-lemmas-p14`: The salinon (as Lebesgue area) equals the area of the circle on XH. -/
def c13 : Prop :=
  ∀ (R U : Pt) (κ : ℝ), R ≠ U → 0 < κ → κ < 1 / 2 →
    let K := AffineMap.lineMap R U κ
    let Q := AffineMap.lineMap R U (1 - κ)
    let A := midpoint ℝ R U
    let salinon : Set Pt :=
      ({P | dist P A ≤ dist R U / 2 ∧ 0 ≤ Ha.side R U P} \
        ({P | dist P (midpoint ℝ R K) < dist R K / 2} ∪ {P | dist P (midpoint ℝ Q U) < dist Q U / 2})) ∪
      {P | dist P A ≤ dist K Q / 2 ∧ Ha.side R U P ≤ 0}
    ∀ X H : Pt, inner ℝ (X - A) (U - R) = 0 → dist X A = dist R U / 2 → 0 ≤ Ha.side R U X →
      inner ℝ (H - A) (U - R) = 0 → dist H A = dist K Q / 2 → Ha.side R U H ≤ 0 →
      area salinon = area (Metric.closedBall A (dist X H / 2))

/-- `archimedes-book-of-lemmas-p15`: With RK the side of the inscribed pentagon and Q the midpoint of arc RK, the constructed AH equals the radius. -/
def c14 : Prop :=
  ∀ (O R U K Q A X H : Pt) (ρ : ℝ), 0 < ρ → O = midpoint ℝ R U → dist R O = ρ →
    dist K O = ρ → dist Q O = ρ →
    ∠ R O K = 2 * π / 5 → ∠ R O Q = π / 5 → ∠ Q O K = π / 5 →
    A ∈ line[ℝ, K, Q] → A ∈ line[ℝ, R, U] →
    X ∈ line[ℝ, Q, U] → X ∈ line[ℝ, K, R] →
    H ∈ line[ℝ, R, U] → inner ℝ (X - H) (U - R) = 0 →
    dist A H = ρ

/-! ## Natyasastra 14, prosody -/

/-- `natyasastra-prosody-metre-counts-14-84-88`: The eight described trikas (bha GLL, ma GGG, ja LGL, sa LLG, ra GLG, ta GGL, ya LGG, na LLL) are distinct and are all the patterns of three heavy-or-light syllables. -/
def c15 : Prop :=
  (Finset.univ : Finset (Fin 3 → Bool)) =
      {Ha.bha, Ha.ma, Ha.ja, Ha.sa, Ha.ra, Ha.ta, Ha.ya, Ha.na} ∧
    ({Ha.bha, Ha.ma, Ha.ja, Ha.sa, Ha.ra, Ha.ta, Ha.ya, Ha.na} : Finset (Fin 3 → Bool)).card = 8

theorem c15_true : c15 := by
  unfold c15 Ha.bha Ha.ma Ha.ja Ha.sa Ha.ra Ha.ta Ha.ya Ha.na
  decide

/-- `natyasastra-prosody-metre-counts-prastara`: For n-syllable metres, the prastara (start all heavy; each line from the last by making its first heavy light, copying what follows and making what precedes heavy) starts all heavy, gives every pattern exactly once among its first 2^n lines, and line 2^n - 1 is all light. -/
def c16 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Ha.row n 0 = List.replicate n true ∧
    (∀ l : List Bool, l.length = n → ∃! k, k < 2 ^ n ∧ Ha.row n k = l) ∧
    Ha.row n (2 ^ n - 1) = List.replicate n false

theorem c16_true : c16 := by
  intro n _
  refine ⟨rfl, ?_, Ha.row_last n⟩
  intro l hl
  refine ⟨Ha.val l, ⟨by have := Ha.val_lt l; rwa [hl] at this, Ha.row_eq_of_val n l hl⟩, ?_⟩
  rintro k ⟨hk, rfl⟩
  exact ((Ha.row_spec n k hk).2).symm

/-- `natyasastra-prosody-metre-counts-14-122`: For n-syllable metres, line 0 of the prastara is all heavy, line 2^n - 1 all light, and every line strictly between contains both a heavy and a light syllable. -/
def c17 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Ha.row n 0 = List.replicate n true ∧ Ha.row n (2 ^ n - 1) = List.replicate n false ∧
    ∀ k, 0 < k → k < 2 ^ n - 1 → true ∈ Ha.row n k ∧ false ∈ Ha.row n k

theorem c17_true : c17 := by
  intro n _
  refine ⟨rfl, Ha.row_last n, ?_⟩
  intro k hk0 hk
  obtain ⟨hl, hv⟩ := Ha.row_spec n k (by omega)
  constructor
  · by_contra h
    have : Ha.row n k = List.replicate n false := by
      rw [List.eq_replicate_iff]
      refine ⟨hl, fun b hb => ?_⟩
      cases b
      · rfl
      · exact absurd hb h
    have := congrArg Ha.val this; rw [hv, Ha.val_rep_false] at this; omega
  · by_contra h
    have : Ha.row n k = List.replicate n true := by
      rw [List.eq_replicate_iff]
      refine ⟨hl, fun b hb => ?_⟩
      cases b
      · exact absurd hb h
      · rfl
    have := congrArg Ha.val this; rw [hv, Ha.val_rep_true] at this; omega

/-- `natyasastra-prosody-metre-counts-ardhasama`: For n-syllable quarters, the ordered pairs of distinct patterns (odd quarters, even quarters) number s^2 - s, where s = 2^n is the number of sama metres. -/
def c18 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Finset.univ : Finset (Fin n → Bool)).offDiag).card =
      (Fintype.card (Fin n → Bool)) ^ 2 - Fintype.card (Fin n → Bool)

theorem c18_true : c18 := by
  intro n _
  rw [Finset.offDiag_card, Finset.card_univ, sq]

/-- `natyasastra-prosody-metre-counts-nasta`: For n-syllable metres and serial number k with 1 <= k <= 2^n, the nasta rule produces exactly line k - 1 (from 0) of the prastara. -/
def c19 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ 2 ^ n → Ha.nasta n k = Ha.row n (k - 1)

theorem c19_true : c19 := by
  intro n k _ hk1 hk2
  obtain ⟨hl, hv⟩ := Ha.nasta_spec n k hk1 hk2
  obtain ⟨hl', hv'⟩ := Ha.row_spec n (k - 1) (by omega)
  exact Ha.val_inj _ _ (by rw [hl, hl']) (by rw [hv, hv'])

/-! ## Umasvati, *Tattvarthadhigama-bhasya* 3.11 -/

/-- umasvati-tattvarthadhigama-bhasya-circle-rules-circ (3.11 bhasya): "The square root of the square of the
diameter multiplied by ten is the circumference of the circle." -/
def c20 : Prop := ∀ d : ℝ, 0 < d → π * d = Real.sqrt (10 * d ^ 2)

theorem c20_false : ¬ c20 := by
  intro h
  have := congrArg (· ^ 2) (h 1 one_pos)
  simp only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10 * 1 ^ 2)] at this
  nlinarith [Ha.pi_sq_lt_ten]

/-- umasvati-tattvarthadhigama-bhasya-circle-rules-area (3.11 bhasya): "That [circumference] multiplied by
a quarter of the diameter is the area (ganita)." -/
def c21 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (π * (2 * r)) * ((2 * r) / 4)

theorem c21_true : c21 := by
  intro O r hr; rw [Ha.area_cball O hr.le]; ring

/-- umasvati-tattvarthadhigama-bhasya-circle-rules-chord (3.11 bhasya): "Of the diameter diminished by the
depth (avagaha), multiplied by the depth, multiplied by four, the square root is the chord." -/
def c22 : Prop :=
  ∀ r θ : ℝ, 0 < r → 0 < θ → θ < π →
    2 * r * Real.sin θ =
      Real.sqrt (4 * ((2 * r - r * (1 - Real.cos θ)) * (r * (1 - Real.cos θ))))

theorem c22_true : c22 := by
  intro r θ hr h0 h1
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  symm
  apply Ha.sqrt_eq' (by positivity)
  linear_combination (-4 * r ^ 2) * Real.sin_sq_add_cos_sq θ

/-- umasvati-tattvarthadhigama-bhasya-circle-rules-arrow (3.11 bhasya): "The square root of the difference
of the squares of the chord and the diameter, subtracted from the diameter: half the remainder is the
arrow (isu)." (For segments not greater than a semicircle.) -/
def c23 : Prop :=
  ∀ r θ : ℝ, 0 < r → 0 < θ → θ ≤ π / 2 →
    r * (1 - Real.cos θ) = (2 * r - Real.sqrt ((2 * r) ^ 2 - (2 * r * Real.sin θ) ^ 2)) / 2

theorem c23_true : c23 := by
  intro r θ hr h0 h1
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
  rw [Ha.sqrt_eq' (y := 2 * r * Real.cos θ) (by positivity)
    (by linear_combination (-4 * r ^ 2) * Real.sin_sq_add_cos_sq θ)]
  ring

/-- umasvati-tattvarthadhigama-bhasya-circle-rules-arc (3.11 bhasya): "The square root of the square of the
arrow multiplied by six, joined with the square of the chord, is the arc (dhanuhkastha)." -/
def c24 : Prop :=
  ∀ r θ : ℝ, 0 < r → 0 < θ → θ < π →
    2 * r * θ = Real.sqrt (6 * (r * (1 - Real.cos θ)) ^ 2 + (2 * r * Real.sin θ) ^ 2)

theorem c24_false : ¬ c24 := by
  intro h
  have := h 1 (π / 2) one_pos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two] at this
  have := congrArg (· ^ 2) this
  simp only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6 * (1 * (1 - 0)) ^ 2 + (2 * 1 * 1) ^ 2)] at this
  nlinarith [Ha.pi_sq_lt_ten]

/-- umasvati-tattvarthadhigama-bhasya-circle-rules-diameter (3.11 bhasya): "The square of the arrow joined
with a quarter of the square of the chord, divided by the arrow: that is the diameter there." -/
def c25 : Prop :=
  ∀ r θ : ℝ, 0 < r → 0 < θ → θ < π →
    2 * r = ((r * (1 - Real.cos θ)) ^ 2 + (2 * r * Real.sin θ) ^ 2 / 4) / (r * (1 - Real.cos θ))

theorem c25_true : c25 := by
  intro r θ hr h0 h1
  have hc : Real.cos θ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h1.le h0
    rwa [Real.cos_zero] at this
  have hpos : 0 < r * (1 - Real.cos θ) := mul_pos hr (by linarith)
  rw [eq_div_iff hpos.ne']
  linear_combination (-r ^ 2) * Real.sin_sq_add_cos_sq θ

end OldestOpen.Listed.r3u51
