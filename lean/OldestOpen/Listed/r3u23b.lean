import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u23, half b: Apollonius (Plane Loci, Tangencies, planetary stations, mean proportionals),
Dionysodorus, Diocles

Conventions (beyond the rules):
- Plane geometry is in `Pt` (Euclid/Basic). Coordinates `P 0`, `P 1` are used only inside proofs.
- Plane Loci II: "the point touches a circle given in position" (R14): the data are a set `S` of points, and one
  circle with constructible centre and given radius contains every point satisfying the condition. A "figure given
  in form" on a line has area a given ratio times the square on it. A cut-off along a line is measured from the given
  point in the sense of a second given point on the line (R8).
- Tangencies: a given object is a point, a straight line (through two distinct points) or a circle (centre and a
  point on it). A circle `(O, ρ)` passes through a point, touches a line when the distance from `O` to the line is
  `ρ`, touches a circle `(c, s)` when `dist O c = ρ + s` or (`dist O c = |ρ - s|` and the centres differ).
- Almagest XII.1 (planetary stations). The kinematic model is written in coordinates of a frame turning with the
  line from the observer to the centre of the epicycle (resp. eccentre); apparent motion is invariant under that
  rotation. Observer at the origin, centre of the epicycle at `(R, 0)`, epicycle radius `r < R`; the apogee is the
  direction `+x` from the centre, and a point of the epicycle is `onCirc (R,0) r φ` (`φ` measured at the centre from
  the apogee). The epicycle's centre turns about the observer with angular speed `Ω` (the epicycle's speed) and the
  star turns about the centre with speed `ω` (the star's speed, anomaly) relative to the line observer-centre, in the
  same sense at apogee. When the star is at `H` its velocity is `Ω J H + ω J (H - E)` (`J` the quarter turn), so its
  apparent angular velocity seen from `Z` is `(H×V)/|H|² = Ω + ω ⟪H - Z, H - E⟫ / |H - Z|²` (`epiRate`).
  Eccentric hypothesis: the eccentre (centre `D`) turns forward about the observer `Θ` with speed `Ω'`, the star
  turns backward on it with speed `ω` relative to the apsidal line; apparent angular velocity
  `Ω' - ω ⟪H - Θ, H - D⟫ / |H - Θ|²` (`eccRate`). Ptolemy's equivalent eccentre (Alm. XII.1) is the same circle with
  the observer at `Θ = (R - r²/R, 0)` (so `AΘ:ΘΓ = AZ:ZΓ`), eccentre speed `Ω + ω`, star speed `ω`.
  "Stationary" = apparent angular velocity zero. The apparent displacement while the star passes over an arc is the
  integral of the apparent angular velocity over the time taken (`epiArc`, `eccArc`): positive = direct
  ("lagging", ὑπόλειψις), negative = retrograde. Ratios "half the chord : segment from the observer" use the
  Euclidean length `len`.
- Solids (Dionysodorus) live in `P3 = EuclideanSpace ℝ (Fin 3)` with Lebesgue measure; a right circular cone is the
  convex hull of its apex and its base disc (perpendicular to the axis at the base centre).
-/

open EuclideanGeometry Real MeasureTheory Set
open OldestOpen.Euclid (Pt area Constructible)

namespace OldestOpen.Listed.r3u23

namespace Hb

/-! ## Helpers (plane coordinates) -/

lemma dsq (P Q : Pt) : dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

lemma inner2 (P Q : Pt) : inner ℝ P Q = P 0 * Q 0 + P 1 * Q 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two] <;> ring

lemma dist_of_sq {P Q : Pt} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 = ρ ^ 2) :
    dist P Q = ρ := by
  rw [← pow_left_inj₀ dist_nonneg hρ two_ne_zero, dsq, h]

/-- A quadratic equation `L(x²+y²) + αx + βy + γ = 0` with `L ≠ 0` has its solutions on one circle. -/
lemma quad_circle (L α β γ : ℝ) (hL : L ≠ 0) :
    ∃ O : Pt, ∃ ρ : ℝ, 0 < ρ ∧ ∀ P : Pt,
      L * (P 0 ^ 2 + P 1 ^ 2) + α * P 0 + β * P 1 + γ = 0 → dist P O = ρ := by
  have key : ∀ P : Pt, L * (P 0 ^ 2 + P 1 ^ 2) + α * P 0 + β * P 1 + γ = 0 →
      (P 0 - (-α / (2 * L))) ^ 2 + (P 1 - (-β / (2 * L))) ^ 2
        = (-α / (2 * L)) ^ 2 + (-β / (2 * L)) ^ 2 - γ / L := by
    intro P h
    have iden : L * ((P 0 - (-α / (2 * L))) ^ 2 + (P 1 - (-β / (2 * L))) ^ 2
        - ((-α / (2 * L)) ^ 2 + (-β / (2 * L)) ^ 2 - γ / L))
        = L * (P 0 ^ 2 + P 1 ^ 2) + α * P 0 + β * P 1 + γ := by
      field_simp; ring
    rw [h] at iden
    have := (mul_eq_zero.1 iden).resolve_left hL
    linarith
  by_cases hκ : 0 < (-α / (2 * L)) ^ 2 + (-β / (2 * L)) ^ 2 - γ / L
  · refine ⟨!₂[-α / (2 * L), -β / (2 * L)], _, Real.sqrt_pos.2 hκ, fun P h => ?_⟩
    apply dist_of_sq (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hκ.le]
    simpa using key P h
  · refine ⟨!₂[-α / (2 * L) + 1, -β / (2 * L)], 1, one_pos, fun P h => ?_⟩
    have hk := key P h
    have h1 : P 0 = -α / (2 * L) := by
      nlinarith [sq_nonneg (P 0 - (-α / (2 * L))), sq_nonneg (P 1 - (-β / (2 * L)))]
    have h2 : P 1 = -β / (2 * L) := by
      nlinarith [sq_nonneg (P 0 - (-α / (2 * L))), sq_nonneg (P 1 - (-β / (2 * L)))]
    apply dist_of_sq zero_le_one
    simp [h1, h2]

/-- Two lines that are not parallel have non-proportional directions. -/
lemma cross_ne {C C' D₁ D₂ : Pt} (hC : C ≠ C') (hD : D₁ ≠ D₂)
    (h : ¬ (line[ℝ, C, C']).Parallel (line[ℝ, D₁, D₂])) :
    (C' 0 - C 0) * (D₂ 1 - D₁ 1) - (C' 1 - C 1) * (D₂ 0 - D₁ 0) ≠ 0 := by
  intro h0
  apply h
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair]
  have hn : (C' 0 - C 0) ^ 2 + (C' 1 - C 1) ^ 2 ≠ 0 := by
    intro hz
    apply hC
    have a0 : C' 0 - C 0 = 0 := by nlinarith [sq_nonneg (C' 0 - C 0), sq_nonneg (C' 1 - C 1)]
    have a1 : C' 1 - C 1 = 0 := by nlinarith [sq_nonneg (C' 0 - C 0), sq_nonneg (C' 1 - C 1)]
    ext i; fin_cases i <;> simp <;> linarith
  set μ := ((C' 0 - C 0) * (D₂ 0 - D₁ 0) + (C' 1 - C 1) * (D₂ 1 - D₁ 1)) /
    ((C' 0 - C 0) ^ 2 + (C' 1 - C 1) ^ 2) with hμ
  have hv : D₁ -ᵥ D₂ = μ • (C -ᵥ C') := by
    ext i; fin_cases i
    · simp [hμ]; field_simp; linear_combination (C' 1 - C 1) * h0
    · simp [hμ]; field_simp; linear_combination (-(C' 0 - C 0)) * h0
  have hμ0 : μ ≠ 0 := by
    intro h; apply hD; rw [h, zero_smul] at hv; exact vsub_eq_zero_iff_eq.1 hv
  rw [hv, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hμ0)]

/-! ## Helpers (Almagest XII.1 kinematics) -/

/-- Euclidean dot product in coordinates. -/
def dot (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

/-- Euclidean length. -/
noncomputable def len (p : ℝ × ℝ) : ℝ := √(dot p p)

/-- Apparent angular velocity, seen from `Z`, of a star at `H` on an epicycle with centre `E`, the epicycle's
speed being `Ω` and the star's speed `ω`. -/
noncomputable def epiRate (Z E H : ℝ × ℝ) (Ω ω : ℝ) : ℝ :=
  Ω + ω * dot (H - Z) (H - E) / dot (H - Z) (H - Z)

/-- Apparent angular velocity, seen from `Θ`, of a star at `H` on an eccentre with centre `D`, the eccentre's speed
being `Ω'` and the star's (backward) speed `ω`. -/
noncomputable def eccRate (Θ D H : ℝ × ℝ) (Ω' ω : ℝ) : ℝ :=
  Ω' - ω * dot (H - Θ) (H - D) / dot (H - Θ) (H - Θ)

/-- The point of the circle with centre `E` and radius `r` at angle `φ` from the `+x` direction. -/
noncomputable def onCirc (E : ℝ × ℝ) (r φ : ℝ) : ℝ × ℝ := (E.1 + r * cos φ, E.2 + r * sin φ)

/-- The observer of Ptolemy's equivalent eccentric hypothesis (on the diameter, `EΘ = r²/R`). -/
noncomputable def eccObs (R r : ℝ) : ℝ × ℝ := (R - r ^ 2 / R, 0)

/-- A line from the observer (origin) cuts the epicycle (centre `(R,0)`, radius `r`) at the near point `H` and the
far point `t • H`, half the chord being to the segment from the observer to `H` as `k`. -/
def epiLine (R r k : ℝ) (H : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 1 < t ∧ dot (t • H - (R, 0)) (t • H - (R, 0)) = r ^ 2 ∧ len (t • H - H) / 2 / len H = k

/-- Apparent displacement (epicycle hypothesis) while the star passes from angle `φ₁` to `φ₂ > φ₁`. -/
noncomputable def epiArc (R r Ω ω φ₁ φ₂ : ℝ) : ℝ :=
  ∫ t in φ₁ / ω..φ₂ / ω, epiRate 0 (R, 0) (onCirc (R, 0) r (ω * t)) Ω ω

/-- Apparent displacement (Ptolemy's equivalent eccentric hypothesis) while the star passes backward from angle
`φ₁` to `φ₂ < φ₁`. -/
noncomputable def eccArc (R r Ω ω φ₁ φ₂ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(φ₁ - φ₂) / ω, eccRate (eccObs R r) (R, 0) (onCirc (R, 0) r (φ₁ - ω * t)) (Ω + ω) ω

noncomputable def rN (R r Ω ω φ : ℝ) : ℝ := Ω * R ^ 2 + (Ω + ω) * r ^ 2 + (2 * Ω + ω) * R * r * cos φ
noncomputable def rD (R r φ : ℝ) : ℝ := R ^ 2 + r ^ 2 + 2 * R * r * cos φ

lemma rD_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (φ : ℝ) : 0 < rD a b φ := by
  unfold rD
  have h1 : 0 ≤ 2 * a * b * (1 + cos φ) := by
    have := neg_one_le_cos φ
    have : 0 ≤ 1 + cos φ := by linarith
    positivity
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hab)]

lemma rN_sub (R r Ω ω x φ : ℝ) :
    rN R r Ω ω x = rN R r Ω ω φ + (2 * Ω + ω) * R * r * (cos x - cos φ) := by
  unfold rN; ring

lemma epi_eq {R r : ℝ} (Ω ω : ℝ) (hr : 0 < r) (hR : r < R) (φ : ℝ) :
    epiRate 0 (R, 0) (onCirc (R, 0) r φ) Ω ω = rN R r Ω ω φ / rD R r φ := by
  have hs := sin_sq_add_cos_sq φ
  have hD := rD_pos (hr.trans hR) hr hR.ne' φ
  have e1 : dot (onCirc (R, 0) r φ - 0) (onCirc (R, 0) r φ - 0) = rD R r φ := by
    simp only [dot, onCirc, rD, sub_zero]; linear_combination r ^ 2 * hs
  have e2 : dot (onCirc (R, 0) r φ - 0) (onCirc (R, 0) r φ - (R, 0)) = R * r * cos φ + r ^ 2 := by
    simp only [dot, onCirc, sub_zero, Prod.mk_sub_mk]; linear_combination r ^ 2 * hs
  rw [epiRate, e1, e2, rN]; field_simp; unfold rD; ring

lemma ecc_eq {R r : ℝ} (Ω ω : ℝ) (hr : 0 < r) (hR : r < R) (φ : ℝ) :
    eccRate (eccObs R r) (R, 0) (onCirc (R, 0) r φ) (Ω + ω) ω = rN R r Ω ω φ / rD R r φ := by
  have hs := sin_sq_add_cos_sq φ
  have hR0 : 0 < R := hr.trans hR
  have hD := rD_pos hR0 hr hR.ne' φ
  have e1 : dot (onCirc (R, 0) r φ - eccObs R r) (onCirc (R, 0) r φ - eccObs R r)
      = r ^ 2 / R ^ 2 * rD R r φ := by
    simp only [dot, onCirc, eccObs, rD, Prod.mk_sub_mk]
    field_simp
    linear_combination (r ^ 2 * R ^ 2) * hs
  have e2 : dot (onCirc (R, 0) r φ - eccObs R r) (onCirc (R, 0) r φ - (R, 0))
      = r ^ 2 / R * (R + r * cos φ) := by
    simp only [dot, onCirc, eccObs, Prod.mk_sub_mk]
    field_simp
    linear_combination (r ^ 2 * R) * hs
  rw [eccRate, e1, e2, rN]; field_simp; unfold rD; ring

lemma int_pos {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b) (h : ∀ t ∈ Ioo a b, 0 < g t) :
    0 < ∫ t in a..b, g t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable a b) h hab

lemma int_neg {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b) (h : ∀ t ∈ Ioo a b, g t < 0) :
    ∫ t in a..b, g t < 0 := by
  have := int_pos hg.neg hab (fun t ht => neg_pos.2 (h t ht))
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at this
  linarith

lemma int_pos_of_nonneg {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t) {a b x : ℝ}
    (hx : x ∈ Ioo a b) (hx0 : 0 < g x) : 0 < ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall h0)
    (hg.intervalIntegrable a b)]
  refine ⟨hx.1.trans hx.2, ?_⟩
  have hopen : IsOpen (Function.support g ∩ Ioo a b) := (isOpen_ne_fun hg continuous_const).inter isOpen_Ioo
  have hne : (Function.support g ∩ Ioo a b).Nonempty := ⟨x, hx0.ne', hx⟩
  calc (0 : ENNReal) < volume (Function.support g ∩ Ioo a b) := hopen.measure_pos volume hne
    _ ≤ volume (Function.support g ∩ Ioc a b) :=
      measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self)

lemma contEpi {R r : ℝ} (Ω ω : ℝ) (hr : 0 < r) (hR : r < R) (u : ℝ → ℝ) (hu : Continuous u) :
    Continuous (fun t => rN R r Ω ω (u t) / rD R r (u t)) :=
  Continuous.div (show Continuous (fun t => rN R r Ω ω (u t)) by simp only [rN]; fun_prop)
    (show Continuous (fun t => rD R r (u t)) by simp only [rD]; fun_prop)
    (fun t => (rD_pos (hr.trans hR) hr hR.ne' _).ne')

lemma epiArc_eq {R r : ℝ} (Ω ω : ℝ) (hr : 0 < r) (hR : r < R) (φ₁ φ₂ : ℝ) :
    epiArc R r Ω ω φ₁ φ₂ = ∫ t in φ₁ / ω..φ₂ / ω, rN R r Ω ω (ω * t) / rD R r (ω * t) := by
  simp only [epiArc, epi_eq Ω ω hr hR]

lemma eccArc_eq {R r : ℝ} (Ω ω : ℝ) (hr : 0 < r) (hR : r < R) (φ₁ φ₂ : ℝ) :
    eccArc R r Ω ω φ₁ φ₂ = ∫ t in (0 : ℝ)..(φ₁ - φ₂) / ω, rN R r Ω ω (φ₁ - ω * t) / rD R r (φ₁ - ω * t) := by
  simp only [eccArc, ecc_eq Ω ω hr hR]

lemma epi_mem {ω φ₁ φ₂ t : ℝ} (hω : 0 < ω) (ht : t ∈ Ioo (φ₁ / ω) (φ₂ / ω)) : ω * t ∈ Ioo φ₁ φ₂ := by
  obtain ⟨h1, h2⟩ := ht
  rw [div_lt_iff₀ hω] at h1; rw [lt_div_iff₀ hω] at h2
  exact ⟨by linarith, by linarith⟩

lemma ecc_mem {ω φ₁ φ₂ t : ℝ} (hω : 0 < ω) (ht : t ∈ Ioo 0 ((φ₁ - φ₂) / ω)) : φ₁ - ω * t ∈ Ioo φ₂ φ₁ := by
  obtain ⟨h1, h2⟩ := ht
  rw [lt_div_iff₀ hω] at h2
  exact ⟨by nlinarith, by nlinarith⟩

lemma epiArc_pos {R r Ω ω φ₁ φ₂ : ℝ} (hr : 0 < r) (hR : r < R) (hω : 0 < ω) (h12 : φ₁ < φ₂)
    (hN : ∀ x ∈ Ioo φ₁ φ₂, 0 < rN R r Ω ω x) : 0 < epiArc R r Ω ω φ₁ φ₂ := by
  rw [epiArc_eq Ω ω hr hR]
  exact int_pos (contEpi Ω ω hr hR _ (by fun_prop)) (div_lt_div_of_pos_right h12 hω)
    (fun t ht => div_pos (hN _ (epi_mem hω ht)) (rD_pos (hr.trans hR) hr hR.ne' _))

lemma epiArc_neg {R r Ω ω φ₁ φ₂ : ℝ} (hr : 0 < r) (hR : r < R) (hω : 0 < ω) (h12 : φ₁ < φ₂)
    (hN : ∀ x ∈ Ioo φ₁ φ₂, rN R r Ω ω x < 0) : epiArc R r Ω ω φ₁ φ₂ < 0 := by
  rw [epiArc_eq Ω ω hr hR]
  exact int_neg (contEpi Ω ω hr hR _ (by fun_prop)) (div_lt_div_of_pos_right h12 hω)
    (fun t ht => div_neg_of_neg_of_pos (hN _ (epi_mem hω ht)) (rD_pos (hr.trans hR) hr hR.ne' _))

lemma eccArc_pos {R r Ω ω φ₁ φ₂ : ℝ} (hr : 0 < r) (hR : r < R) (hω : 0 < ω) (h12 : φ₂ < φ₁)
    (hN : ∀ x ∈ Ioo φ₂ φ₁, 0 < rN R r Ω ω x) : 0 < eccArc R r Ω ω φ₁ φ₂ := by
  rw [eccArc_eq Ω ω hr hR]
  exact int_pos (contEpi Ω ω hr hR _ (by fun_prop)) (div_pos (by linarith) hω)
    (fun t ht => div_pos (hN _ (ecc_mem hω ht)) (rD_pos (hr.trans hR) hr hR.ne' _))

lemma eccArc_neg {R r Ω ω φ₁ φ₂ : ℝ} (hr : 0 < r) (hR : r < R) (hω : 0 < ω) (h12 : φ₂ < φ₁)
    (hN : ∀ x ∈ Ioo φ₂ φ₁, rN R r Ω ω x < 0) : eccArc R r Ω ω φ₁ φ₂ < 0 := by
  rw [eccArc_eq Ω ω hr hR]
  exact int_neg (contEpi Ω ω hr hR _ (by fun_prop)) (div_pos (by linarith) hω)
    (fun t ht => div_neg_of_neg_of_pos (hN _ (ecc_mem hω ht)) (rD_pos (hr.trans hR) hr hR.ne' _))

lemma len_smul_sub (t : ℝ) (H : ℝ × ℝ) (ht : 0 ≤ t) : len (t • H) = t * len H := by
  unfold len dot
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show t * H.1 * (t * H.1) + t * H.2 * (t * H.2) = t ^ 2 * (H.1 * H.1 + H.2 * H.2) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

lemma len_onCirc {R r : ℝ} (hr : 0 < r) (hR : r < R) (φ : ℝ) :
    len (onCirc (R, 0) r φ) = √(rD R r φ) := by
  unfold len
  congr 1
  have hs := sin_sq_add_cos_sq φ
  simp only [dot, onCirc, rD]; linear_combination r ^ 2 * hs

lemma len_neg (v : ℝ × ℝ) : len (-v) = len v := by
  unfold len dot; simp only [Prod.fst_neg, Prod.snd_neg]; ring_nf

lemma cos_ne_or (x d : ℝ) (hd : 0 < d) (hdπ : d ≤ π) : cos x ≠ -1 ∨ cos (x + d) ≠ -1 := by
  by_cases h : cos x = -1
  · right
    have h2 : sin x ^ 2 = 0 := by have := sin_sq_add_cos_sq x; rw [h] at this; linarith
    have hs : sin x = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
    have hcd : cos d < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hdπ hd; rwa [cos_zero] at this
    rw [cos_add, h, hs]; intro h'; linarith
  · exact Or.inl h

lemma epiLine_aux {R r Ω ω φ : ℝ} (hr : 0 < r) (hR : r < R) (hω : 0 < ω)
    (h : epiLine R r (Ω / ω) (onCirc (R, 0) r φ)) :
    ∃ t : ℝ, 1 < t ∧ (t + 1) * rD R r φ = 2 * R * (R + r * cos φ) ∧ ω * (t - 1) = 2 * Ω := by
  obtain ⟨t, ht, hB, hk⟩ := h
  have hs := sin_sq_add_cos_sq φ
  have hR0 : 0 < R := hr.trans hR
  have hD := rD_pos hR0 hr hR.ne' φ
  have h1 : (t - 1) * ((t + 1) * rD R r φ - 2 * R * (R + r * cos φ)) = 0 := by
    simp only [dot, onCirc, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk] at hB
    unfold rD
    linear_combination hB - t ^ 2 * r ^ 2 * hs
  have h2 : (t + 1) * rD R r φ = 2 * R * (R + r * cos φ) := by
    have := (mul_eq_zero.1 h1).resolve_left (by linarith)
    linarith
  have hsub : t • onCirc (R, 0) r φ - onCirc (R, 0) r φ = (t - 1) • onCirc (R, 0) r φ := by
    rw [sub_smul, one_smul]
  rw [hsub, len_smul_sub _ _ (by linarith), len_onCirc hr hR] at hk
  have hsq : 0 < √(rD R r φ) := Real.sqrt_pos.2 hD
  have h3 : ω * (t - 1) = 2 * Ω := by
    field_simp at hk
    linarith
  exact ⟨t, ht, h2, h3⟩

/-- The core of the station theorem: a station line at `H` forces `rN = 0` there. -/
lemma station {R r Ω ω φ : ℝ} (hr : 0 < r) (hR : r < R) (hω : 0 < ω)
    (h : epiLine R r (Ω / ω) (onCirc (R, 0) r φ)) : rN R r Ω ω φ = 0 := by
  obtain ⟨t, -, h2, h3⟩ := epiLine_aux hr hR hω h
  unfold rN
  unfold rD at h2
  linear_combination (ω / 2) * h2 - ((R ^ 2 + r ^ 2 + 2 * R * r * cos φ) / 2) * h3

end Hb

/-! ## Records -/

/-! "Given" (R14), as the Plane Loci records use it: a given length is the distance of two constructible points, a
given ratio the ratio of two positive given lengths, a given area the product of two given lengths; a locus lies on a
circle given in position when one circle with constructible centre and given radius contains every point of it. -/

private def pbGLen (S : Set Pt) (d : ℝ) : Prop := ∃ p q, Constructible S p ∧ Constructible S q ∧ dist p q = d
private def pbGRatio (S : Set Pt) (k : ℝ) : Prop := ∃ a b, pbGLen S a ∧ pbGLen S b ∧ 0 < a ∧ 0 < b ∧ k = a / b
private def pbGArea (S : Set Pt) (K : ℝ) : Prop := ∃ a b, pbGLen S a ∧ pbGLen S b ∧ K = a * b
private def pbOnCircle (S : Set Pt) (P : Pt → Prop) : Prop :=
  ∃ c r, Constructible S c ∧ pbGLen S r ∧ ∀ X, P X → dist X c = r

/-- `apollonius-plane-loci-ii-3` (Pappus VII 666.20-26). "If there is a straight line given in position and a given
point on it, and from this some finite straight line is drawn through, and from its end a perpendicular is drawn to
the line given in position, and the square on the drawn line is equal to the rectangle contained by a given line and
the line it cuts off, either towards the given point or towards another given point on the line given in position,
the end of this line will touch a circumference given in position." Given line `AD`, given point `A`; the cut-off
`BF` (`F` the foot) is measured from the given point `B` on the line (possibly `A`) in the sense of the given point
`E` (R8); the circle is given in position (R14). -/
def c26 : Prop :=
  ∀ (S : Set Pt) (A D B E : Pt) (g : ℝ), Constructible S A → Constructible S D → Constructible S B →
    Constructible S E → A ≠ D → B ∈ line[ℝ, A, D] → E ∈ line[ℝ, A, D] → B ≠ E → pbGLen S g → 0 < g →
    pbOnCircle S (fun X => ∃ F ∈ line[ℝ, A, D], inner ℝ (X - F) (D - A) = 0 ∧
      (∃ t : ℝ, 0 ≤ t ∧ F = B + t • (E - B)) ∧ dist A X ^ 2 = g * dist B F)

/-- `apollonius-plane-loci-ii-4` (Pappus VII 668.1-3). "If from two given points straight lines are inflected, and
the square on one is greater than in a given ratio to the square on the other by a given area, the point will touch
a circumference given in position." The ratio is taken different from equality (with ratio 1 the locus is the
straight line of c24); the circle is given in position (R14). -/
def c27 : Prop :=
  ∀ (S : Set Pt) (A B : Pt) (k K : ℝ), Constructible S A → Constructible S B → A ≠ B → pbGRatio S k → k ≠ 1 →
    pbGArea S K → 0 < K → pbOnCircle S (fun X => dist X A ^ 2 = k * dist X B ^ 2 + K)

/-- `apollonius-plane-loci-ii-5` (Pappus VII 668.4-6). "If from any number of given points straight lines are
inflected to one point, and the figures (given in form) on all of them are together equal to a given area, the point
will touch a circumference given in position." A figure given in form on a line has area a given ratio times the
square on it; the circle is given in position (R14). -/
def c28 : Prop :=
  ∀ (S : Set Pt) (n : ℕ) (A : Fin n → Pt) (c : Fin n → ℝ) (K : ℝ), 1 ≤ n →
    (∀ i, Constructible S (A i)) → (∀ i, pbGRatio S (c i)) → pbGArea S K → 0 < K →
    pbOnCircle S (fun X => ∑ i, c i * dist X (A i) ^ 2 = K)

/-- `apollonius-plane-loci-ii-6` (Pappus VII 668.7-12). "If from two given points straight lines are inflected, and
from the point a straight line drawn parallel to one given in position cuts off from a straight line given in
position a part towards a given point, and the figures on the inflected lines are together equal to the rectangle
contained by a given line and the cut-off line, the point at the inflection will touch a circumference given in
position." The line from `X` parallel to `P₁Q₁` meets `P₂Q₂` at `F`; the cut-off `DF` from the given point `D` in
the sense of `E` (R8); the circle is given in position (R14). -/
def c29 : Prop :=
  ∀ (S : Set Pt) (A B P₁ Q₁ P₂ Q₂ D E : Pt) (c₁ c₂ g : ℝ),
    Constructible S A → Constructible S B → Constructible S P₁ → Constructible S Q₁ → Constructible S P₂ →
    Constructible S Q₂ → Constructible S D → Constructible S E → A ≠ B → P₁ ≠ Q₁ → P₂ ≠ Q₂ →
    (line[ℝ, P₁, Q₁]).direction ≠ (line[ℝ, P₂, Q₂]).direction → D ∈ line[ℝ, P₂, Q₂] → E ∈ line[ℝ, P₂, Q₂] →
    D ≠ E → pbGRatio S c₁ → pbGRatio S c₂ → pbGLen S g → 0 < g →
    pbOnCircle S (fun X => ∃ F ∈ line[ℝ, P₂, Q₂], (∃ s : ℝ, F = X + s • (Q₁ - P₁)) ∧
      (∃ t : ℝ, 0 ≤ t ∧ F = D + t • (E - D)) ∧ c₁ * dist X A ^ 2 + c₂ * dist X B ^ 2 = g * dist D F)

/-- `apollonius-plane-loci-eut-circle` (Eutocius, In Conica, p. 180.13-17). "Given two points in a plane and a ratio
of unequal straight lines, it is possible to draw in the plane a circle such that the straight lines inflected from
the given points to the circumference of the circle have the same ratio as the given one." Ratio `Γ : Δ` with `Γ`
the greater, the lines given as segments `G₁G₂`, `D₁D₂`; the circle is drawn with straightedge and compass. -/
def c30 : Prop :=
  ∀ A B G₁ G₂ D₁ D₂ : Pt, A ≠ B → 0 < dist D₁ D₂ → dist D₁ D₂ < dist G₁ G₂ →
    ∃ O X : Pt, Constructible {A, B, G₁, G₂, D₁, D₂} O ∧ Constructible {A, B, G₁, G₂, D₁, D₂} X ∧ X ≠ O ∧
      ∀ P : Pt, dist P O = dist X O → dist P A / dist P B = dist G₁ G₂ / dist D₁ D₂

/-- `apollonius-plane-loci-eut-unique` (Eutocius, In Conica, p. 184.3-6). "I say that at no other point not on the
circumference does the ratio of the straight lines joined from the points A, B to it become the same as that of Γ
to Δ." Stated for any circle all of whose points have the ratio. -/
def c31 : Prop :=
  ∀ (A B : Pt) (γ δ : ℝ), A ≠ B → 0 < δ → δ < γ → ∀ (O : Pt) (ρ : ℝ), 0 < ρ →
    (∀ P : Pt, dist P O = ρ → dist P A / dist P B = γ / δ) →
    ∀ P : Pt, dist P A / dist P B = γ / δ → dist P O = ρ

theorem c31_true : c31 := by
  intro A B γ δ hAB hδ hγ O ρ hρ hcirc
  have key : ∀ P : Pt, dist P A / dist P B = γ / δ →
      δ ^ 2 * ((P 0 - A 0) ^ 2 + (P 1 - A 1) ^ 2) - γ ^ 2 * ((P 0 - B 0) ^ 2 + (P 1 - B 1) ^ 2) = 0 := by
    intro P h
    have hB : dist P B ≠ 0 := by
      intro h0; rw [h0, div_zero] at h
      exact (div_pos (hδ.trans hγ) hδ).ne' h.symm
    rw [div_eq_div_iff hB hδ.ne'] at h
    rw [← Hb.dsq, ← Hb.dsq]
    linear_combination (dist P A * δ + γ * dist P B) * h
  have pt : ∀ x y : ℝ, x ^ 2 + y ^ 2 = ρ ^ 2 →
      δ ^ 2 * ((O 0 + x - A 0) ^ 2 + (O 1 + y - A 1) ^ 2) - γ ^ 2 * ((O 0 + x - B 0) ^ 2 + (O 1 + y - B 1) ^ 2)
        = 0 := by
    intro x y hxy
    have := key !₂[O 0 + x, O 1 + y] (hcirc _ (Hb.dist_of_sq hρ.le (by simpa using hxy)))
    simpa using this
  have h1 := pt ρ 0 (by ring)
  have h2 := pt (-ρ) 0 (by ring)
  have h3 := pt 0 ρ (by ring)
  have h4 := pt 0 (-ρ) (by ring)
  intro P hP
  have hq := key P hP
  apply Hb.dist_of_sq hρ.le
  have hk : (δ ^ 2 - γ ^ 2) * (2 * ρ) ≠ 0 := by
    apply mul_ne_zero _ (by positivity); nlinarith
  apply (mul_left_cancel₀ hk)
  linear_combination 2 * ρ * hq - (P 0 - O 0) * (h1 - h2) - (P 1 - O 1) * (h3 - h4) - ρ * (h1 + h2)

namespace Hb

/-- A datum of the Tangencies: a point, a straight line through two distinct points, or a circle (centre and a
point of it). -/
inductive Given
  | pt (p : Pt)
  | ln (a b : Pt)
  | circ (c q : Pt)

def Given.ok : Given → Prop
  | .pt _ => True
  | .ln a b => a ≠ b
  | .circ c q => c ≠ q

def Given.pts : Given → Set Pt
  | .pt p => {p}
  | .ln a b => {a, b}
  | .circ c q => {c, q}

/-- The circle with centre `O` and radius `ρ` passes through the given point, touches the given line, or touches the
given circle. -/
def Given.fits (O : Pt) (ρ : ℝ) : Given → Prop
  | .pt p => dist p O = ρ
  | .ln a b => Metric.infDist O (line[ℝ, a, b] : Set Pt) = ρ
  | .circ c q => dist O c = ρ + dist q c ∨ (dist O c = |ρ - dist q c| ∧ 0 < dist O c)

/-- The three kinds of data. -/
inductive Kind
  | point
  | line
  | circle
  deriving DecidableEq, Fintype

/-- Pappus's list of the ten problems. -/
def tenCases : List (Multiset Kind) :=
  [{.point, .point, .point}, {.line, .line, .line}, {.point, .point, .line}, {.line, .line, .point},
   {.point, .point, .circle}, {.circle, .circle, .point}, {.line, .line, .circle}, {.circle, .circle, .line},
   {.point, .line, .circle}, {.circle, .circle, .circle}]

end Hb

/-- `apollonius-tangencies-general` (Pappus VII.11, Hultsch 644.25-28). "Given in position any three of points,
straight lines and circles, to draw a circle through each of the given points (if given) touching each of the given
lines." Read (R8, diorisms left to the books) as: whenever such a circle exists, one can be drawn with straightedge
and compass from the data. -/
def c32 : Prop :=
  ∀ g₁ g₂ g₃ : Hb.Given, g₁.ok → g₂.ok → g₃.ok →
    (∃ (O : Pt) (ρ : ℝ), 0 < ρ ∧ g₁.fits O ρ ∧ g₂.fits O ρ ∧ g₃.fits O ρ) →
    ∃ O X : Pt, Constructible (g₁.pts ∪ g₂.pts ∪ g₃.pts) O ∧ Constructible (g₁.pts ∪ g₂.pts ∪ g₃.pts) X ∧
      0 < dist X O ∧ g₁.fits O (dist X O) ∧ g₂.fits O (dist X O) ∧ g₃.fits O (dist X O)

/-- `apollonius-tangencies-ten-cases` (Hultsch 644.28-646.6). "From this, according to the number of like or unlike
data in the hypotheses, ten different problems necessarily arise; for from the three unlike kinds ten different
unordered triads arise: three points, or three lines, or two points and a line, or two lines and a point, or two
points and a circle, or two circles and a point, or two lines and a circle, or two circles and a line, or a point, a
line and a circle, or three circles." -/
def c33 : Prop :=
  Fintype.card (Sym Hb.Kind 3) = 10 ∧ Hb.tenCases.Nodup ∧ Hb.tenCases.length = 10 ∧
    ∀ m ∈ Hb.tenCases, Multiset.card m = 3

theorem c33_true : c33 := by
  refine ⟨?_, by decide, rfl, by decide⟩
  have hk : Fintype.card Hb.Kind = 3 := by
    first | rfl | decide | simp [Fintype.card, Finset.univ, Fintype.elems] | exact Fintype.card_eq_nat_card
  rw [Sym.card_sym_eq_multichoose, hk, Nat.multichoose_eq]
  decide

/-- `apollonius-tangencies-elements-cases` (Hultsch 646.6-13). "Of these the first two are shown in the fourth book of
the Elements: for three given points not on a straight line it is the same as circumscribing a circle about the given
triangle, and for three given straight lines not parallel (but the three meeting) it is the same as inscribing a
circle in the given triangle." -/
def c34 : Prop :=
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∃ O : Pt, Constructible {A, B, C} O ∧ dist A O = dist B O ∧ dist B O = dist C O) ∧
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∃ O : Pt, Constructible {A, B, C} O ∧ O ∈ interior (convexHull ℝ {A, B, C}) ∧
      Metric.infDist O (line[ℝ, A, B] : Set Pt) = Metric.infDist O (line[ℝ, B, C] : Set Pt) ∧
      Metric.infDist O (line[ℝ, B, C] : Set Pt) = Metric.infDist O (line[ℝ, C, A] : Set Pt))

/-- `apollonius-tangencies-given-size` (Pappus VII.12, Hultsch 648.3-13). "Given any two of points, straight lines and
circles, to draw a circle given in magnitude passing through the given point or points (if given) and touching each
of the given lines. This contains six problems; for from three different things six different unordered pairs
arise ... these are to be analysed, synthesised and given their diorisms case by case." The radius is given as a
segment `uv`; as in `c32`, whenever such a circle exists one can be constructed. -/
def c35 : Prop :=
  Fintype.card (Sym Hb.Kind 2) = 6 ∧
  ∀ (g₁ g₂ : Hb.Given) (u v : Pt), g₁.ok → g₂.ok → u ≠ v →
    (∃ O : Pt, g₁.fits O (dist u v) ∧ g₂.fits O (dist u v)) →
    ∃ O : Pt, Constructible (g₁.pts ∪ g₂.pts ∪ {u, v}) O ∧ g₁.fits O (dist u v) ∧ g₂.fits O (dist u v)

/-- `apollonius-theorem-on-planetary-stations-epicycle` (Alm. XII.1, p. 450.9-451.5). "If ... a straight line is drawn
from our eye cutting the epicycle so that half of the segment of it intercepted in the epicycle has to the segment
from our eye to the intersection at the perigee of the epicycle the ratio of the speed of the epicycle to the speed of
the star, the point produced by the line so drawn on the perigee arc of the epicycle divides the lagging motions
from the retrogradations, so that the star, when there, makes the appearance of a station." -/
def c36 : Prop :=
  ∀ R r Ω ω φ : ℝ, 0 < r → r < R → 0 < Ω → 0 < ω →
    Hb.epiLine R r (Ω / ω) (Hb.onCirc (R, 0) r φ) →
    Hb.epiRate 0 (R, 0) (Hb.onCirc (R, 0) r φ) Ω ω = 0 ∧
    ∀ ψ : ℝ, (0 < Hb.epiRate 0 (R, 0) (Hb.onCirc (R, 0) r ψ) Ω ω ↔ cos φ < cos ψ) ∧
      (Hb.epiRate 0 (R, 0) (Hb.onCirc (R, 0) r ψ) Ω ω < 0 ↔ cos ψ < cos φ)

theorem c36_true : c36 := by
  intro R r Ω ω φ hr hR hΩ hω h
  have hN := Hb.station hr hR hω h
  have hc : 0 < (2 * Ω + ω) * R * r := by have := hr.trans hR; positivity
  refine ⟨by rw [Hb.epi_eq Ω ω hr hR, hN, zero_div], fun ψ => ?_⟩
  have hD := Hb.rD_pos (hr.trans hR) hr hR.ne' ψ
  rw [Hb.epi_eq Ω ω hr hR, Hb.rN_sub R r Ω ω ψ φ, hN, zero_add]
  constructor
  · rw [div_pos_iff_of_pos_right hD]
    constructor
    · intro h; by_contra h'; push_neg at h'; nlinarith
    · intro h; nlinarith
  · rw [div_neg_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · by_contra h'; push_neg at h'; nlinarith
    · intro h; right; exact ⟨by nlinarith, hD⟩

/-- `apollonius-theorem-on-planetary-stations-eccentric` (Alm. XII.1, p. 451.6-21). "If the anomaly comes about through
the eccentric hypothesis, the centre of the eccentre moving about the centre of the zodiac towards the following signs
with the Sun's speed, and the star moving on the eccentre about its centre towards the preceding signs with the speed
of the anomaly, and a straight line is drawn through the eccentric circle through the centre of the zodiac, that is
our eye, such that half of the whole of it has to the lesser of the segments made by the eye the ratio of the speed
of the eccentre to the speed of the star, the star, when at the point where the line cuts the perigee arc of the
eccentre, will make the appearance of a station." Observer at the origin, eccentre centre `(e, 0)`, radius `ρ > e`;
the line meets the eccentre at `H` and `-s • H`, `|OH|` the lesser segment. -/
def c37 : Prop :=
  ∀ e ρ Ω' ω s φ : ℝ, 0 < e → e < ρ → 0 < Ω' → 0 < ω → 1 < s →
    Hb.dot ((-s) • Hb.onCirc (e, 0) ρ φ - (e, 0)) ((-s) • Hb.onCirc (e, 0) ρ φ - (e, 0)) = ρ ^ 2 →
    Hb.len (Hb.onCirc (e, 0) ρ φ - (-s) • Hb.onCirc (e, 0) ρ φ) / 2 / Hb.len (Hb.onCirc (e, 0) ρ φ) = Ω' / ω →
    Hb.eccRate 0 (e, 0) (Hb.onCirc (e, 0) ρ φ) Ω' ω = 0

theorem c37_true : c37 := by
  intro e ρ Ω' ω s φ he hρ hΩ hω hs hQ hk
  have hcs := sin_sq_add_cos_sq φ
  have hD := Hb.rD_pos he (he.trans hρ) hρ.ne φ
  have e1 : Hb.dot (Hb.onCirc (e, 0) ρ φ - 0) (Hb.onCirc (e, 0) ρ φ - 0) = Hb.rD e ρ φ := by
    simp only [Hb.dot, Hb.onCirc, Hb.rD, sub_zero]; linear_combination ρ ^ 2 * hcs
  have e2 : Hb.dot (Hb.onCirc (e, 0) ρ φ - 0) (Hb.onCirc (e, 0) ρ φ - (e, 0))
      = Hb.rD e ρ φ - e * (e + ρ * cos φ) := by
    simp only [Hb.dot, Hb.onCirc, Hb.rD, sub_zero, Prod.mk_sub_mk]; linear_combination ρ ^ 2 * hcs
  have h1 : (s + 1) * ((s - 1) * Hb.rD e ρ φ + 2 * e * (e + ρ * cos φ)) = 0 := by
    simp only [Hb.dot, Hb.onCirc, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk] at hQ
    unfold Hb.rD
    linear_combination hQ - s ^ 2 * ρ ^ 2 * hcs
  have h2 : (s - 1) * Hb.rD e ρ φ + 2 * e * (e + ρ * cos φ) = 0 :=
    (mul_eq_zero.1 h1).resolve_left (by linarith)
  have hsub : Hb.onCirc (e, 0) ρ φ - (-s) • Hb.onCirc (e, 0) ρ φ = (1 + s) • Hb.onCirc (e, 0) ρ φ := by
    rw [add_smul, one_smul, neg_smul, sub_neg_eq_add]
  have hlen : Hb.len (Hb.onCirc (e, 0) ρ φ) = √(Hb.rD e ρ φ) := by
    unfold Hb.len; congr 1; simpa using e1
  rw [hsub, Hb.len_smul_sub _ _ (by linarith), hlen] at hk
  have hsq : 0 < √(Hb.rD e ρ φ) := Real.sqrt_pos.2 hD
  have h3 : ω * (1 + s) = 2 * Ω' := by
    field_simp at hk
    linarith
  rw [Hb.eccRate, e1, e2, sub_eq_zero, eq_div_iff hD.ne']
  linear_combination (-(Hb.rD e ρ φ / 2)) * h3 + (ω / 2) * h2

/-- `apollonius-theorem-on-planetary-stations-eq-ratio1` (Alm. XII.1, p. 452.5-453.18). "Let ABΓΔ be an epicycle about
centre E, and its diameter AEΓ produced to Z, the centre of the ecliptic, that is our eye; and taking equal arcs ΓH,
ΓΘ on either side of the perigee Γ, let ZHB and ZΘΔ be drawn through H and Θ, and let ΔH and BΘ be joined, cutting one
another at K, which will clearly fall on the diameter AΓ. We say first that as AZ is to ZΓ, so is AK to KΓ." `H`, `Θ`
are the near intersections (`Z, H, B` and `Z, Θ, Δ` in this order), as in the figure. -/
def c38 : Prop :=
  ∀ (E Z A Γ H Θ B Δ K : Pt) (r : ℝ), 0 < r → dist A E = r → dist Γ E = r → Sbtw ℝ A E Γ → Sbtw ℝ E Γ Z →
    dist H E = r → dist Θ E = r → dist B E = r → dist Δ E = r → dist Γ H = dist Γ Θ → H ≠ Θ →
    Sbtw ℝ Z H B → Sbtw ℝ Z Θ Δ → K ∈ line[ℝ, Δ, H] → K ∈ line[ℝ, B, Θ] →
    K ∈ line[ℝ, A, Γ] ∧ dist A Z / dist Z Γ = dist A K / dist K Γ

/-- `apollonius-theorem-on-planetary-stations-eq-ratio2` (Alm. XII.1, p. 453.19-455.2). In the same figure: "as ΔZ is
to ZΘ, so is BK to KΘ ... and, perpendiculars EO and EΠ being drawn [to ΔΘ and BΘ], as OΘ is to ZΘ, so is ΠK to
KΘ." Every step the text asserts (R10): `ΔZ : ZΘ = BK : KΘ`; componendo `(ΔZ + ZΘ) : ZΘ = BΘ : ΘK`; with `O`, `Π`
the feet of the perpendiculars from `E` on `ZΔ`, `BΘ`: `OZ : ZΘ = ΠΘ : KΘ`; dividendo `OΘ : ZΘ = ΠK : KΘ`. `H` is
the near intersection (`Z, H, B` in this order). -/
def c39 : Prop :=
  ∀ (E Z A Γ H Θ B Δ K O Pi₀ : Pt) (r : ℝ), 0 < r → dist A E = r → dist Γ E = r → Sbtw ℝ A E Γ →
    Sbtw ℝ E Γ Z → dist H E = r → dist Θ E = r → dist B E = r → dist Δ E = r → dist Γ H = dist Γ Θ →
    H ≠ Θ → Sbtw ℝ Z H B → Sbtw ℝ Z Θ Δ → K ∈ line[ℝ, Δ, H] → K ∈ line[ℝ, B, Θ] →
    O ∈ line[ℝ, Z, Δ] → inner ℝ (E - O) (Δ - Z) = 0 → Pi₀ ∈ line[ℝ, B, Θ] → inner ℝ (E - Pi₀) (Θ - B) = 0 →
    dist Δ Z / dist Z Θ = dist B K / dist K Θ ∧
    (dist Δ Z + dist Z Θ) / dist Z Θ = dist B Θ / dist Θ K ∧
    dist O Z / dist Z Θ = dist Pi₀ Θ / dist K Θ ∧
    dist O Θ / dist Z Θ = dist Pi₀ K / dist K Θ

/-- `apollonius-theorem-on-planetary-stations-lemma` (Alm. XII.1, p. 456.9-458.2). "If in a triangle ABΓ having BΓ
greater than AΓ, ΓΔ not less than AΓ is cut off, ΓΔ will have to ΔB a greater ratio than the angle ABΓ to the angle
BΓA ... and it is clear that the ratio will be much greater if ΓΔ is supposed not equal to AΓ but greater." The
second clause: then the ratio `ΓΔ : ΔB` exceeds the ratio for `ΓΔ = AΓ`. -/
def c40 : Prop :=
  ∀ A B Γ Δ : Pt, AffineIndependent ℝ ![A, B, Γ] → dist A Γ < dist B Γ → Sbtw ℝ B Δ Γ → dist A Γ ≤ dist Γ Δ →
    ∠ A B Γ / ∠ B Γ A < dist Γ Δ / dist B Δ ∧
      (dist A Γ < dist Γ Δ → dist A Γ / (dist B Γ - dist A Γ) < dist Γ Δ / dist B Δ)

theorem c40_true : c40 := by
  intro A B Γ Δ hind hlt hsb hle
  have hnc : ¬ Collinear ℝ ({A, B, Γ} : Set Pt) := affineIndependent_iff_not_collinear_set.1 hind
  have hperm1 : ({B, Γ, A} : Set Pt) = {A, B, Γ} := by ext x; simp; tauto
  have hperm2 : ({Γ, A, B} : Set Pt) = {A, B, Γ} := by ext x; simp; tauto
  have hAB : A ≠ B := by
    rintro rfl; apply hnc; simp [collinear_pair]
  have hβ : 0 < ∠ A B Γ := angle_pos_of_not_collinear hnc
  have hγ : 0 < ∠ B Γ A := angle_pos_of_not_collinear (by rw [hperm1]; exact hnc)
  have hα : 0 < ∠ Γ A B := angle_pos_of_not_collinear (by rw [hperm2]; exact hnc)
  have hsum : ∠ A B Γ + ∠ B Γ A + ∠ Γ A B = π := angle_add_angle_add_angle_eq_pi Γ hAB.symm
  have hlaw := sin_angle_mul_dist_eq_sin_angle_mul_dist A B Γ
  set β := ∠ A B Γ
  set γ := ∠ B Γ A
  rw [show ∠ Γ A B = π - (β + γ) by linarith, Real.sin_pi_sub, dist_comm Γ A] at hlaw
  have hsinβ : 0 < sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have key : β * sin (β + γ) < (β + γ) * sin β := by
    have h := strictConcaveOn_sin_Icc.2 (show β + γ ∈ Icc 0 π from ⟨by linarith, by linarith⟩)
      (show (0 : ℝ) ∈ Icc 0 π from ⟨le_refl 0, pi_pos.le⟩) (by linarith : β + γ ≠ 0)
      (show 0 < β / (β + γ) from div_pos hβ (by linarith)) (show 0 < γ / (β + γ) from div_pos hγ (by linarith))
      (by field_simp)
    simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] at h
    rw [show β / (β + γ) * (β + γ) = β by field_simp, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)] at h
    linarith
  have hsplit : dist B Δ + dist Δ Γ = dist B Γ := dist_add_dist_eq_iff.2 hsb.wbtw
  have hBΔ : 0 < dist B Δ := dist_pos.2 (hsb.ne_left).symm
  have hb : 0 < dist A Γ := dist_pos.2 (fun h => hnc (by rw [h]; simp [collinear_pair]))
  rw [dist_comm Δ Γ] at hsplit
  have h1 : β * dist B Γ * sin β < dist A Γ * (β + γ) * sin β := by
    calc β * dist B Γ * sin β = dist A Γ * (β * sin (β + γ)) := by linear_combination β * hlaw
      _ < dist A Γ * ((β + γ) * sin β) := mul_lt_mul_of_pos_left key hb
      _ = dist A Γ * (β + γ) * sin β := by ring
  have h2 : β * dist B Γ < dist A Γ * (β + γ) := lt_of_mul_lt_mul_right h1 hsinβ.le
  have h3 : β * dist A Γ ≤ β * dist Γ Δ := mul_le_mul_of_nonneg_left hle hβ.le
  have h4 : dist A Γ * γ ≤ dist Γ Δ * γ := mul_le_mul_of_nonneg_right hle hγ.le
  refine ⟨?_, fun hlt' => ?_⟩
  · rw [div_lt_div_iff₀ hγ hBΔ]; nlinarith
  · rw [div_lt_div_iff₀ (by linarith) hBΔ]; nlinarith

/-- `apollonius-theorem-on-planetary-stations-main` (Alm. XII.1, p. 458.3-460.14). "Let EΓ have to ΓZ a greater ratio
than the speed of the epicycle to the speed of the star. It is then possible to draw the line ZHB so that half of BH
has to HZ the ratio of the speed of the epicycle to the speed of the star. And if we take the arc AΔ equal to the arc
AB and join ΔΘH, the point Θ will be thought of as our eye in the eccentric hypothesis, and half of ΔH will have to
HΘ the ratio of the speed of the eccentre to the speed of the star. We say that when the star is at H it will make
the appearance of a station under either hypothesis, and whatever arc we take on either side of H, the one taken
towards the apogee we shall find to be one of lagging, the one towards the perigee one of retrogradation." The arcs
are taken on the semicircle of `H` (angles in `[0, π]`). -/
def c41 : Prop :=
  ∀ R r Ω ω : ℝ, 0 < r → r < R → 0 < Ω → 0 < ω → Ω / ω < r / (R - r) →
    ∃ φ t : ℝ, 0 < φ ∧ φ < π ∧ 1 < t ∧
      (let H := Hb.onCirc (R, 0) r φ
       let B := t • H
       let Δ : ℝ × ℝ := (B.1, -B.2)
       Hb.dot (B - (R, 0)) (B - (R, 0)) = r ^ 2 ∧ Hb.len (B - H) / 2 / Hb.len H = Ω / ω ∧
       (∃ μ : ℝ, Hb.eccObs R r = H + μ • (Δ - H)) ∧
       Hb.len (Δ - H) / 2 / Hb.len (H - Hb.eccObs R r) = (Ω + ω) / ω ∧
       Hb.epiRate 0 (R, 0) H Ω ω = 0 ∧ Hb.eccRate (Hb.eccObs R r) (R, 0) H (Ω + ω) ω = 0 ∧
       (∀ φK, 0 ≤ φK → φK < φ → 0 < Hb.epiArc R r Ω ω φK φ ∧ 0 < Hb.eccArc R r Ω ω φ φK) ∧
       (∀ φK, φ < φK → φK ≤ π → Hb.epiArc R r Ω ω φ φK < 0 ∧ Hb.eccArc R r Ω ω φK φ < 0))

/-- `apollonius-theorem-on-planetary-stations-main-eccentric` (Alm. XII.1, p. 460.15-461.22). "Likewise if we reckon
on the eccentric circle ... since in the same time the star itself, moving over the arc KH, has passed towards the
preceding signs by the angle KEH, but by the motion of the eccentre itself has been carried towards the following
signs by the angle HΘN, greater than KΘH, it is clear that in this way too the star will appear to have lagged by the
angle KΘN." `H` the station point of `c41`, `K` any point of the arc from `H` towards the apogee. -/
def c42 : Prop :=
  ∀ R r Ω ω φ : ℝ, 0 < r → r < R → 0 < Ω → 0 < ω → 0 < φ → φ < π →
    Hb.epiLine R r (Ω / ω) (Hb.onCirc (R, 0) r φ) →
    ∀ φK, 0 ≤ φK → φK < φ → 0 < Hb.eccArc R r Ω ω φ φK

/-- `apollonius-theorem-on-planetary-stations-converse` (Alm. XII.1, p. 461.23-463.5). "By the same means the opposite
will be shown if, on the same figure, we suppose half of ΛK to have to KZ the ratio of the speed of the epicycle to
the speed of the star, and half of MK to ΘK the ratio of the speed of the eccentre to that of the star, and take the
arc KH towards the perigee ... so that, the angle having the same ratio becoming greater than KEH, the retrograde
displacement is made greater than the lagging one." Station at `K` (angle `φ`), `H` on the arc towards the perigee;
both hypotheses. -/
def c43 : Prop :=
  ∀ R r Ω ω φ : ℝ, 0 < r → r < R → 0 < Ω → 0 < ω → 0 < φ → φ < π →
    Hb.epiLine R r (Ω / ω) (Hb.onCirc (R, 0) r φ) →
    ∀ φH, φ < φH → φH ≤ π → Hb.epiArc R r Ω ω φ φH < 0 ∧ Hb.eccArc R r Ω ω φH φ < 0

/-- `apollonius-theorem-on-planetary-stations-no-station` (Alm. XII.1, p. 463.6-464.3). "It is clear also that at
those distances where EΓ has to ΓZ a ratio not greater than that of the speed of the epicycle to the speed of the
star, it will not be possible to draw another straight line in the equal ratio, nor will the star appear stationary
or retrograding ... we shall find no arc of the epicycle and of the eccentre on which it will appear retrograding."
"Another line" = a line through the eye other than the diameter line (`sin φ ≠ 0`). "Not stationary": the apparent
angular velocity is positive everywhere, except at the perigee in the boundary case of equal ratios, where it is
momentarily zero without any reversal (the natural reading, R8: no station, i.e. no turning point). -/
def c44 : Prop :=
  ∀ R r Ω ω : ℝ, 0 < r → r < R → 0 < Ω → 0 < ω → r / (R - r) ≤ Ω / ω →
    (∀ φ, sin φ ≠ 0 → ¬ Hb.epiLine R r (Ω / ω) (Hb.onCirc (R, 0) r φ)) ∧
    (∀ φ, 0 < Hb.epiRate 0 (R, 0) (Hb.onCirc (R, 0) r φ) Ω ω ∨ (cos φ = -1 ∧ r / (R - r) = Ω / ω)) ∧
    (∀ φ, 0 < Hb.eccRate (Hb.eccObs R r) (R, 0) (Hb.onCirc (R, 0) r φ) (Ω + ω) ω ∨
      (cos φ = -1 ∧ r / (R - r) = Ω / ω)) ∧
    (∀ φ₁ φ₂, φ₁ < φ₂ → 0 < Hb.epiArc R r Ω ω φ₁ φ₂) ∧
    (∀ φ₁ φ₂, φ₂ < φ₁ → 0 < Hb.eccArc R r Ω ω φ₁ φ₂)

theorem c42_true : c42 := by
  intro R r Ω ω φ hr hR hΩ hω hφ0 hφπ h φK hK0 hKφ
  have hN := Hb.station hr hR hω h
  have hc : 0 < (2 * Ω + ω) * R * r := by have := hr.trans hR; positivity
  refine Hb.eccArc_pos hr hR hω hKφ (fun x hx => ?_)
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hx.1]) hφπ.le hx.2
  rw [Hb.rN_sub R r Ω ω x φ, hN]; nlinarith

theorem c43_true : c43 := by
  intro R r Ω ω φ hr hR hΩ hω hφ0 hφπ h φH hφH hHπ
  have hN := Hb.station hr hR hω h
  have hc : 0 < (2 * Ω + ω) * R * r := by have := hr.trans hR; positivity
  have hneg : ∀ x ∈ Ioo φ φH, Hb.rN R r Ω ω x < 0 := by
    intro x hx
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hφ0.le (by linarith [hx.2]) hx.1
    rw [Hb.rN_sub R r Ω ω x φ, hN]; nlinarith
  exact ⟨Hb.epiArc_neg hr hR hω hφH hneg, Hb.eccArc_neg hr hR hω hφH hneg⟩

theorem c41_true : c41 := by
  intro R r Ω ω hr hR hΩ hω hlt
  have hR0 : 0 < R := hr.trans hR
  have hRr : 0 < R - r := by linarith
  have hlt' : Ω * (R - r) < r * ω := by rwa [div_lt_div_iff₀ hω hRr] at hlt
  have hden : 0 < (2 * Ω + ω) * R * r := by positivity
  set c := -(Ω * R ^ 2 + (Ω + ω) * r ^ 2) / ((2 * Ω + ω) * R * r) with hcdef
  have hc1 : -1 < c := by rw [hcdef, lt_div_iff₀ hden]; nlinarith
  have hc2 : c < 1 := by
    rw [hcdef, div_lt_iff₀ hden]; nlinarith [mul_pos hΩ (mul_pos hR0 hR0), mul_pos (add_pos hΩ hω) (mul_pos hr hr)]
  set φ := Real.arccos c with hφdef
  have hcos : cos φ = c := Real.cos_arccos hc1.le hc2.le
  have hφ0 : 0 < φ := Real.arccos_pos.2 hc2
  have hφπ : φ < π := lt_of_le_of_ne (Real.arccos_le_pi c) (fun h => by rw [Real.arccos_eq_pi] at h; linarith)
  have hsin : 0 < sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hN : Hb.rN R r Ω ω φ = 0 := by
    unfold Hb.rN; rw [hcos, hcdef]; field_simp; ring
  set t := 1 + 2 * Ω / ω with htdef
  have ht : 1 < t := by have : 0 < 2 * Ω / ω := by positivity
                        linarith
  clear_value t
  have hs := sin_sq_add_cos_sq φ
  have hD := Hb.rD_pos hR0 hr hR.ne' φ
  have h2 : (t + 1) * Hb.rD R r φ = 2 * R * (R + r * cos φ) := by
    have : ω * ((t + 1) * Hb.rD R r φ - 2 * R * (R + r * cos φ)) = 2 * Hb.rN R r Ω ω φ := by
      rw [htdef]; unfold Hb.rD Hb.rN; field_simp; ring
    rw [hN, mul_zero] at this
    have := (mul_eq_zero.1 this).resolve_left hω.ne'
    linarith
  have hc : 0 < (2 * Ω + ω) * R * r := hden
  refine ⟨φ, t, hφ0, hφπ, ht, ?_⟩
  dsimp only
  set H := Hb.onCirc (R, 0) r φ with hH
  have hB : Hb.dot (t • H - (R, 0)) (t • H - (R, 0)) = r ^ 2 := by
    simp only [hH, Hb.dot, Hb.onCirc, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk]
    unfold Hb.rD at h2
    linear_combination (t - 1) * h2 + t ^ 2 * r ^ 2 * hs
  have hsq : 0 < √(Hb.rD R r φ) := Real.sqrt_pos.2 hD
  have hk : Hb.len (t • H - H) / 2 / Hb.len H = Ω / ω := by
    rw [show t • H - H = (t - 1) • H by rw [sub_smul, one_smul], Hb.len_smul_sub _ _ (by linarith), hH,
      Hb.len_onCirc hr hR, htdef]
    field_simp; ring
  have hμ : Hb.eccObs R r = H + (1 / (t + 1)) • ((t • H).1, -(t • H).2) - (1 / (t + 1)) • H := by
    have hx : (Hb.eccObs R r).1 = (H + (1 / (t + 1)) • ((t • H).1, -(t • H).2) - (1 / (t + 1)) • H).1 := by
      simp only [hH, Hb.eccObs, Hb.onCirc, Prod.smul_mk, smul_eq_mul, Prod.fst_sub, Prod.fst_add,
        Prod.smul_fst]
      unfold Hb.rD at h2
      field_simp
      first | linear_combination h2 | linear_combination -h2 | linear_combination R * h2 | linear_combination -R * h2 | linear_combination (t + 1) * h2 | linear_combination -(t + 1) * h2
    have hy : (Hb.eccObs R r).2 = (H + (1 / (t + 1)) • ((t • H).1, -(t • H).2) - (1 / (t + 1)) • H).2 := by
      simp only [hH, Hb.eccObs, Hb.onCirc, Prod.smul_mk, smul_eq_mul, Prod.snd_sub, Prod.snd_add,
        Prod.smul_snd]
      field_simp; ring
    exact Prod.ext hx hy
  have hΔ : ((t • H).1, -(t • H).2) - H = (t + 1) • -(H - Hb.eccObs R r) := by
    rw [hμ]
    have : (t + 1) ≠ 0 := by linarith
    ext <;> simp <;> field_simp <;> ring
  have hHΘ : 0 < Hb.len (H - Hb.eccObs R r) := by
    unfold Hb.len; apply Real.sqrt_pos.2
    simp only [hH, Hb.dot, Hb.onCirc, Hb.eccObs, Prod.mk_sub_mk]
    nlinarith [mul_pos hr hsin, sq_nonneg (R + r * cos φ - (R - r ^ 2 / R))]
  refine ⟨hB, hk, ⟨1 / (t + 1), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hμ]; rw [smul_sub]; abel
  · rw [hΔ, Hb.len_smul_sub _ _ (by linarith), Hb.len_neg, htdef]
    field_simp; ring
  · rw [hH, Hb.epi_eq Ω ω hr hR, hN, zero_div]
  · rw [hH, Hb.ecc_eq Ω ω hr hR, hN, zero_div]
  · intro φK hK0 hKφ
    have hpos : ∀ x ∈ Ioo φK φ, 0 < Hb.rN R r Ω ω x := by
      intro x hx
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hx.1]) hφπ.le hx.2
      rw [Hb.rN_sub R r Ω ω x φ, hN]; nlinarith
    exact ⟨Hb.epiArc_pos hr hR hω hKφ hpos, Hb.eccArc_pos hr hR hω hKφ hpos⟩
  · intro φK hφK hKπ
    have hneg : ∀ x ∈ Ioo φ φK, Hb.rN R r Ω ω x < 0 := by
      intro x hx
      have := Real.cos_lt_cos_of_nonneg_of_le_pi hφ0.le (by linarith [hx.2]) hx.1
      rw [Hb.rN_sub R r Ω ω x φ, hN]; nlinarith
    exact ⟨Hb.epiArc_neg hr hR hω hφK hneg, Hb.eccArc_neg hr hR hω hφK hneg⟩

theorem c44_true : c44 := by
  intro R r Ω ω hr hR hΩ hω hle
  have hR0 : 0 < R := hr.trans hR
  have hRr : 0 < R - r := by linarith
  have hle' : r * ω ≤ Ω * (R - r) := by rwa [div_le_div_iff₀ hRr hω] at hle
  have hc : 0 < (2 * Ω + ω) * R * r := by positivity
  have hN0 : ∀ x, 0 ≤ Hb.rN R r Ω ω x := by
    intro x
    have h1 := mul_nonneg hRr.le (sub_nonneg.2 hle')
    have h2 := mul_nonneg hc.le (by linarith [neg_one_le_cos x] : 0 ≤ 1 + cos x)
    unfold Hb.rN; nlinarith
  have hNpos : ∀ x, cos x ≠ -1 → 0 < Hb.rN R r Ω ω x := by
    intro x hx
    have hx' : -1 < cos x := lt_of_le_of_ne (neg_one_le_cos x) (Ne.symm hx)
    have h1 := mul_nonneg hRr.le (sub_nonneg.2 hle')
    have h2 := mul_pos hc (by linarith : 0 < 1 + cos x)
    unfold Hb.rN; nlinarith
  have hg0 : ∀ u : ℝ, 0 ≤ Hb.rN R r Ω ω u / Hb.rD R r u :=
    fun u => div_nonneg (hN0 u) (Hb.rD_pos hR0 hr hR.ne' u).le
  have hgpos : ∀ u : ℝ, cos u ≠ -1 → 0 < Hb.rN R r Ω ω u / Hb.rD R r u :=
    fun u hu => div_pos (hNpos u hu) (Hb.rD_pos hR0 hr hR.ne' u)
  have hstat : ∀ u : ℝ, 0 < Hb.rN R r Ω ω u / Hb.rD R r u ∨ (cos u = -1 ∧ r / (R - r) = Ω / ω) := by
    intro u
    by_cases hc : cos u = -1
    · rcases hle.lt_or_eq with hlt | heq
      · left
        have hlt' : r * ω < Ω * (R - r) := by rwa [div_lt_div_iff₀ hRr hω] at hlt
        refine div_pos ?_ (Hb.rD_pos hR0 hr hR.ne' u)
        have := mul_pos hRr (sub_pos.2 hlt')
        unfold Hb.rN; rw [hc]; nlinarith
      · exact Or.inr ⟨hc, heq⟩
    · exact Or.inl (hgpos u hc)
  refine ⟨?_, fun u => by rw [Hb.epi_eq Ω ω hr hR]; exact hstat u,
    fun u => by rw [Hb.ecc_eq Ω ω hr hR]; exact hstat u, ?_, ?_⟩
  · intro φ hsin hline
    obtain ⟨t, ht, h2, h3⟩ := Hb.epiLine_aux hr hR hω hline
    have hcos : -1 < cos φ := by
      refine lt_of_le_of_ne (neg_one_le_cos φ) (fun h => hsin ?_)
      have h2' : sin φ ^ 2 = 0 := by have := sin_sq_add_cos_sq φ; rw [← h] at this; linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 h2'
    have hD := Hb.rD_pos hR0 hr hR.ne' φ
    have e1 : 2 * r ≤ (t - 1) * (R - r) := by
      have : ω * (2 * r) ≤ ω * ((t - 1) * (R - r)) := by nlinarith
      exact le_of_mul_le_mul_left this hω
    have e2 : 2 * r * Hb.rD R r φ ≤ (t - 1) * (R - r) * Hb.rD R r φ := mul_le_mul_of_nonneg_right e1 hD.le
    have e3 := congrArg (fun z => (R - r) * z) h2
    have e4 : 0 < R * (r * (R + r) * (1 + cos φ)) := by
      have : 0 < 1 + cos φ := by linarith
      positivity
    unfold Hb.rD at e2 e3
    nlinarith
  · intro φ₁ φ₂ h12
    rw [Hb.epiArc_eq Ω ω hr hR]
    set a := φ₁ / ω
    set b := φ₂ / ω
    have hab : a < b := div_lt_div_of_pos_right h12 hω
    set δ := min ((b - a) / 4) (π / (2 * ω))
    have hδ : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ1 : δ ≤ (b - a) / 4 := min_le_left _ _
    have hδ2 : ω * δ ≤ π := by
      have := min_le_right ((b - a) / 4) (π / (2 * ω))
      have h' : ω * (π / (2 * ω)) = π / 2 := by field_simp
      nlinarith [pi_pos]
    have hcont := Hb.contEpi Ω ω hr hR (fun t => ω * t) (by fun_prop)
    rcases Hb.cos_ne_or (ω * ((a + b) / 2)) (ω * δ) (by positivity) hδ2 with h | h
    · exact Hb.int_pos_of_nonneg hcont (fun t => hg0 _) ⟨by linarith, by linarith⟩ (hgpos _ h)
    · refine Hb.int_pos_of_nonneg hcont (fun t => hg0 _) (x := (a + b) / 2 + δ)
        ⟨by linarith, by linarith⟩ (hgpos _ (by rwa [mul_add]))
  · intro φ₁ φ₂ h12
    rw [Hb.eccArc_eq Ω ω hr hR]
    set b := (φ₁ - φ₂) / ω
    have hab : 0 < b := div_pos (by linarith) hω
    set δ := min (b / 4) (π / (2 * ω))
    have hδ : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ1 : δ ≤ b / 4 := min_le_left _ _
    have hδ2 : ω * δ ≤ π := by
      have := min_le_right (b / 4) (π / (2 * ω))
      have h' : ω * (π / (2 * ω)) = π / 2 := by field_simp
      nlinarith [pi_pos]
    have hcont := Hb.contEpi Ω ω hr hR (fun t => φ₁ - ω * t) (by fun_prop)
    rcases Hb.cos_ne_or (φ₁ - ω * (b / 2 + δ)) (ω * δ) (by positivity) hδ2 with h | h
    · exact Hb.int_pos_of_nonneg hcont (fun t => hg0 _) (x := b / 2 + δ) ⟨by linarith, by linarith⟩ (hgpos _ h)
    · refine Hb.int_pos_of_nonneg hcont (fun t => hg0 _) (x := b / 2) ⟨by linarith, by linarith⟩
        (hgpos _ (by convert h using 2; ring))

/-- `apollonius-two-mean-proportionals-c1` (Eutocius, Comm. in Sph. Cyl. II.1, Heiberg III 64.15-66.3). "Let the two
given straight lines, between which two mean proportionals are to be found, be BA, AΓ, containing a right angle at
A; with centre B and radius AΓ let a circle be described, and again with centre Γ and radius AB, and let it cut the
first at Θ; BΓ is then a parallelogram with diagonal ΘA. Let ΘA be bisected at E, and with centre E let a circle be
described cutting AB, AΓ produced at Δ, E, but so that Δ, E are on one straight line with Θ; which will happen if a
ruler moved about Θ ... is moved until the lines from the centre to Δ, E are equal." A mechanical construction:
the points exist. -/
def c45 : Prop :=
  ∀ A B Γ : Pt, A ≠ B → A ≠ Γ → ∠ B A Γ = π / 2 →
    ∃ Θ Δ E : Pt, dist Θ B = dist A Γ ∧ dist Θ Γ = dist A B ∧ Θ -ᵥ B = Γ -ᵥ A ∧
      Sbtw ℝ A B Δ ∧ Sbtw ℝ A Γ E ∧ Collinear ℝ {Δ, Θ, E} ∧
      dist (midpoint ℝ Θ A) Δ = dist (midpoint ℝ Θ A) E

/-- `apollonius-two-mean-proportionals-c1-claim` (Eutocius, Heiberg III 66.3-6). "For when this is done, what is sought
will have been effected: the construction is the same as that of Heron and Philon, and the same proof clearly
applies" — i.e. (as in Heron's proof) the intercepts BΔ, ΓE are the two mean proportionals between AΓ and AB:
`AΓ : BΔ = BΔ : ΓE = ΓE : AB`. -/
def c46 : Prop :=
  ∀ A B Γ Θ Δ E : Pt, A ≠ B → A ≠ Γ → ∠ B A Γ = π / 2 → Θ -ᵥ B = Γ -ᵥ A →
    Sbtw ℝ A B Δ → Sbtw ℝ A Γ E → Collinear ℝ {Δ, Θ, E} →
    dist (midpoint ℝ Θ A) Δ = dist (midpoint ℝ Θ A) E →
    dist A Γ / dist B Δ = dist B Δ / dist Γ E ∧ dist B Δ / dist Γ E = dist Γ E / dist A B

namespace Hb

lemma nsq_comb (u v : Pt) (h : inner ℝ u v = 0) (α β : ℝ) :
    ‖α • u + β • v‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 + β ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h, norm_smul, norm_smul,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring

lemma ray_param {A B Δ : Pt} (h : Sbtw ℝ A B Δ) : ∃ l : ℝ, 1 < l ∧ Δ = A + l • (B - A) := by
  obtain ⟨⟨τ, ⟨h0, h1⟩, hτ⟩, hBA, hBΔ⟩ := h
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hτ
  have hτ0 : τ ≠ 0 := by rintro rfl; apply hBA; rw [← hτ]; simp
  have hτ1 : τ ≠ 1 := by rintro rfl; apply hBΔ; rw [← hτ]; simp
  refine ⟨τ⁻¹, ?_, ?_⟩
  · rw [lt_inv_comm₀ one_pos (lt_of_le_of_ne h0 (Ne.symm hτ0))]; simpa using lt_of_le_of_ne h1 hτ1
  · rw [← hτ, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hτ0, one_smul, add_sub_cancel]

lemma ray_sbtw {A B : Pt} (hAB : A ≠ B) {l : ℝ} (hl : 1 < l) : Sbtw ℝ A B (A + l • (B - A)) := by
  have hl0 : l ≠ 0 := by linarith
  refine ⟨⟨l⁻¹, ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ hl.le⟩, ?_⟩, Ne.symm hAB, ?_⟩
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hl0, one_smul, sub_add_cancel]
  · intro h
    have : (l - 1) • (B - A) = 0 := by
      rw [sub_smul, one_smul]; nth_rewrite 2 [h]; abel
    rcases smul_eq_zero.1 this with h' | h'
    · linarith
    · exact hAB (sub_eq_zero.1 h').symm

lemma orth_of_angle {A B Γ : Pt} (h : ∠ B A Γ = π / 2) : inner ℝ (B - A) (Γ - A) = 0 := by
  have := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (B -ᵥ A) (Γ -ᵥ A)).2 h
  simpa using this

end Hb

theorem c45_true : c45 := by
  intro A B Γ hAB hAΓ hang
  have horth := Hb.orth_of_angle hang
  set u := B - A with hu
  set v := Γ - A with hv
  have ha : 0 < ‖u‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB.symm)
  have hb : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hAΓ.symm)
  set s := (‖v‖ ^ 2 / ‖u‖ ^ 2) ^ ((1 : ℝ) / 3) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hs3 : s ^ 3 * ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    field_simp
  refine ⟨A + u + v, A + (1 + s) • u, A + (1 + 1 / s) • v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, norm_sub_rev A Γ]; congr 1; rw [hu, hv]; abel
  · rw [dist_eq_norm, dist_eq_norm, norm_sub_rev A B]; congr 1; rw [hu, hv]; abel
  · rw [vsub_eq_sub, vsub_eq_sub, hu, hv]; abel
  · exact Hb.ray_sbtw hAB (by linarith)
  · have : 0 < 1 / s := by positivity
    exact Hb.ray_sbtw hAΓ (by linarith)
  · have hmem : A + u + v ∈ line[ℝ, A + (1 + s) • u, A + (1 + 1 / s) • v] := by
      refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨s / (s + 1), ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      have h1 : (1 - s / (s + 1)) * (1 + s) = 1 := by field_simp; ring
      have h2 : s / (s + 1) * (1 + 1 / s) = 1 := by field_simp
      calc (s / (s + 1)) • (A + (1 + 1 / s) • v - (A + (1 + s) • u)) + (A + (1 + s) • u)
          = A + ((1 - s / (s + 1)) * (1 + s)) • u + (s / (s + 1) * (1 + 1 / s)) • v := by module
        _ = A + u + v := by rw [h1, h2, one_smul, one_smul]
    have : ({A + (1 + s) • u, A + u + v, A + (1 + 1 / s) • v} : Set Pt)
        = insert (A + u + v) {A + (1 + s) • u, A + (1 + 1 / s) • v} := Set.insert_comm _ _ _
    rw [this, collinear_insert_iff_of_mem_affineSpan hmem]
    exact collinear_pair ℝ _ _
  · rw [dist_eq_norm, dist_eq_norm]
    have e1 : midpoint ℝ (A + u + v) A - (A + (1 + s) • u) = (-(1 / 2) - s) • u + (1 / 2 : ℝ) • v := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    have e2 : midpoint ℝ (A + u + v) A - (A + (1 + 1 / s) • v) = (1 / 2 : ℝ) • u + (-(1 / 2) - 1 / s) • v := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [e1, e2, ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Hb.nsq_comb u v horth,
      Hb.nsq_comb u v horth]
    field_simp
    linear_combination (4 * s + 4) * hs3

theorem c46_true : c46 := by
  intro A B Γ Θ Δ E hAB hAΓ hang hpar hΔ hE hcol hmid
  have horth := Hb.orth_of_angle hang
  have horth' : inner ℝ (Γ - A) (B - A) = 0 := by rw [real_inner_comm]; exact horth
  obtain ⟨l, hl, rfl⟩ := Hb.ray_param hΔ
  obtain ⟨m, hm, rfl⟩ := Hb.ray_param hE
  have hΘ : Θ = A + (B - A) + (Γ - A) := by
    rw [vsub_eq_sub, vsub_eq_sub] at hpar
    rw [← sub_add_cancel Θ B, hpar]; abel
  subst hΘ
  set u := B - A with hu
  set v := Γ - A with hv
  have ha : 0 < ‖u‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB.symm)
  have hb : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hAΓ.symm)
  have hne : A + l • u ≠ A + m • v := by
    intro h
    have h' := congrArg (fun w => inner ℝ (w - A) u) h
    simp only [add_sub_cancel_left, real_inner_smul_left, horth', real_inner_self_eq_norm_sq] at h'
    have : l * ‖u‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact ha.ne' (pow_eq_zero_iff two_ne_zero |>.1 h0)
  have hmem := hcol.mem_affineSpan_of_mem_of_ne (p₁ := A + l • u) (p₂ := A + m • v) (p₃ := A + u + v)
    (by simp) (by simp) (by simp) hne
  obtain ⟨c, hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hmem
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hc
  have hvec : ((1 - c) * l - 1) • u + (c * m - 1) • v = 0 := by
    have : c • (A + m • v - (A + l • u)) + (A + l • u) - (A + u + v) = 0 := sub_eq_zero.2 hc
    rw [← this]; module
  have e1 : (1 - c) * l = 1 := by
    have h' := congrArg (fun w => inner ℝ w u) hvec
    simp only [inner_add_left, real_inner_smul_left, horth', real_inner_self_eq_norm_sq, inner_zero_left,
      mul_zero, add_zero] at h'
    rcases mul_eq_zero.1 h' with h0 | h0
    · linarith
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h0) ha.ne'
  have e2 : c * m = 1 := by
    have h' := congrArg (fun w => inner ℝ w v) hvec
    simp only [inner_add_left, real_inner_smul_left, horth, real_inner_self_eq_norm_sq, inner_zero_left,
      mul_zero, zero_add] at h'
    rcases mul_eq_zero.1 h' with h0 | h0
    · linarith
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h0) hb.ne'
  have hmid2 : (1 / 2 - l) ^ 2 * ‖u‖ ^ 2 + (1 / 2) ^ 2 * ‖v‖ ^ 2
      = (1 / 2) ^ 2 * ‖u‖ ^ 2 + (1 / 2 - m) ^ 2 * ‖v‖ ^ 2 := by
    have e3 : midpoint ℝ (A + u + v) A - (A + l • u) = (1 / 2 - l) • u + (1 / 2 : ℝ) • v := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    have e4 : midpoint ℝ (A + u + v) A - (A + m • v) = (1 / 2 : ℝ) • u + (1 / 2 - m) • v := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [dist_eq_norm, dist_eq_norm, e3, e4] at hmid
    rw [← Hb.nsq_comb u v horth, ← Hb.nsq_comb u v horth, hmid]
  have dAΓ : dist A Γ = ‖v‖ := by rw [dist_eq_norm, norm_sub_rev]
  have dAB : dist A B = ‖u‖ := by rw [dist_eq_norm, norm_sub_rev]
  have dBΔ : dist B (A + l • u) = (l - 1) * ‖u‖ := by
    rw [dist_eq_norm, show B - (A + l • u) = (1 - l) • u by rw [hu]; module, norm_smul, Real.norm_eq_abs,
      abs_of_neg (by linarith), neg_sub]
  have dΓE : dist Γ (A + m • v) = (m - 1) * ‖v‖ := by
    rw [dist_eq_norm, show Γ - (A + m • v) = (1 - m) • v by rw [hv]; module, norm_smul, Real.norm_eq_abs,
      abs_of_neg (by linarith), neg_sub]
  rw [dAΓ, dAB, dBΔ, dΓE]
  have hml : (m - 1) * (l - 1) = 1 := by linear_combination m * e1 + l * e2
  have hcube : (l - 1) ^ 3 * ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
    have hl0 : l ≠ 0 := by linarith
    apply mul_left_cancel₀ hl0
    linear_combination (l - 1) ^ 2 * hmid2 + ‖v‖ ^ 2 * ((l - 1) * m + 1) * hml
  have hl1 : 0 < l - 1 := by linarith
  have hm1 : 0 < m - 1 := by linarith
  constructor
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(m - 1)) * hcube + ((l - 1) ^ 2 * ‖u‖ ^ 2) * hml
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (m - 1) ^ 2 * hcube - ((l - 1) * ‖u‖ ^ 2 * ((m - 1) * (l - 1) + 1)) * hml

namespace Hb

lemma frame {u w : Pt} {ρ : ℝ} (hρ : 0 < ρ) (hu : ‖u‖ = ρ) (hw : ‖w‖ = ρ) (h : inner ℝ u w = 0) (X : Pt) :
    X = (inner ℝ X u / ρ ^ 2) • u + (inner ℝ X w / ρ ^ 2) • w := by
  have nsq : ∀ y : Pt, ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := fun y => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = ρ ^ 2 := by rw [← nsq, hu]
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = ρ ^ 2 := by rw [← nsq, hw]
  have h2 : u 0 * w 0 + u 1 * w 1 = 0 := by rw [← inner2]; exact h
  have hρ2 : ρ ^ 2 ≠ 0 := by positivity
  have k1 : w 0 ^ 2 = u 1 ^ 2 := mul_left_cancel₀ hρ2
    (by linear_combination (u 0 * w 0 - u 1 * w 1) * h2 - w 0 ^ 2 * hu2 + u 1 ^ 2 * hw2)
  have k2 : w 1 ^ 2 = u 0 ^ 2 := mul_left_cancel₀ hρ2
    (by linear_combination (u 1 * w 1 - u 0 * w 0) * h2 - w 1 ^ 2 * hu2 + u 0 ^ 2 * hw2)
  have k3 : w 0 * w 1 + u 0 * u 1 = 0 := by
    have : ρ ^ 2 * (w 0 * w 1 + u 0 * u 1) = ρ ^ 2 * 0 := by
      linear_combination (u 0 * w 1 + u 1 * w 0) * h2 - w 0 * w 1 * hu2 - u 0 * u 1 * hw2
    exact mul_left_cancel₀ hρ2 this
  ext i; fin_cases i
  · simp only [inner2, Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    first | linear_combination (-X 0) * hu2 - X 0 * k1 - X 1 * k3 | linear_combination X 0 * hu2 + X 0 * k1 + X 1 * k3
  · simp only [inner2, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    first | linear_combination (-X 1) * hu2 - X 1 * k2 - X 0 * k3 | linear_combination X 1 * hu2 + X 1 * k2 + X 0 * k3

lemma inner_w_zero {u w : Pt} {ρ : ℝ} (hρ : 0 < ρ) (hw : ‖w‖ = ρ) (h : inner ℝ u w = 0) {a b : ℝ}
    (hv : a • u + b • w = 0) : b = 0 := by
  have h' := congrArg (fun z => inner ℝ z w) hv
  simp only [inner_add_left, real_inner_smul_left, h, real_inner_self_eq_norm_sq, inner_zero_left, hw,
    mul_zero, zero_add] at h'
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact h0
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h0) hρ.ne'

end Hb

namespace Hb

abbrev P3 := EuclideanSpace ℝ (Fin 3)

/-- Volume (Lebesgue measure) of a solid. -/
noncomputable def vol (s : Set P3) : ℝ := (volume s).toReal

/-- The segment of the solid sphere (centre `c`, radius `ρ`) cut off by the plane through `M` perpendicular to `MW`,
on the side of `W`. -/
def seg (c : P3) (ρ : ℝ) (M W : P3) : Set P3 := {X | dist X c ≤ ρ ∧ 0 ≤ inner ℝ (X - M) (W - M)}

/-- The right cone with apex `V` whose base is the disc of radius `b` about `M` perpendicular to `VM`. -/
def cone (V M : P3) (b : ℝ) : Set P3 :=
  convexHull ℝ (insert V {Y | inner ℝ (Y - M) (V - M) = 0 ∧ dist Y M ≤ b})

end Hb

-- `mawangdui-wuxing-zhan-w10` (Wuxing zhan §54): not statable (a claim about the sky).

/-- `dionysodorus-solution-of-sphere-section-problem-c38`: Dionysodorus: the parabola and hyperbola of the construction meet, and the plane through the foot of the meeting point perpendicular to the axis cuts the sphere into segments in the given ratio. -/
def c48 : Prop :=
  ∀ (A B Z : Hb.P3) (p q : ℝ), A ≠ B → Sbtw ℝ Z A B → dist Z A = dist A B / 2 → 0 < p → 0 < q →
    (∃ (M : Hb.P3) (ℓ : ℝ), Sbtw ℝ A M B ∧ 0 < ℓ ∧ ℓ ^ 2 = dist Z M * (dist Z A * q / (p + q)) ∧
      ℓ * dist M B = dist Z A * q / (p + q) * dist A B) ∧
    ∀ (M : Hb.P3) (ℓ : ℝ), Sbtw ℝ A M B → 0 < ℓ → ℓ ^ 2 = dist Z M * (dist Z A * q / (p + q)) →
      ℓ * dist M B = dist Z A * q / (p + q) * dist A B →
      Hb.vol (Hb.seg (midpoint ℝ A B) (dist A B / 2) M A) / Hb.vol (Hb.seg (midpoint ℝ A B) (dist A B / 2) M B)
        = p / q

/-- `dionysodorus-solution-of-sphere-section-problem-l38`: The cone with base radius BM and height ZM (ZA = AB/2) has the same volume as the segment of the sphere with vertex B and height BM. -/
def c49 : Prop :=
  ∀ (A B Z M : Hb.P3), A ≠ B → Sbtw ℝ Z A B → dist Z A = dist A B / 2 → Sbtw ℝ A M B →
    ∀ V W : Hb.P3, dist V W = dist Z M →
      Hb.vol (Hb.cone V W (dist B M)) = Hb.vol (Hb.seg (midpoint ℝ A B) (dist A B / 2) M B)

/-- `diocles-on-burning-mirrors-cissoid-lemma`: In a circle with perpendicular diameters AB, ΓΔ, equal arcs EB, BZ, ZH parallel to AB meeting ΓΔ at H and ΔE meeting ZH at Θ: ΓH:HZ = ZH:HΔ = ΔH:HΘ. -/
def c50 : Prop :=
  ∀ (Λ A B Γ Δ E Z H Θ : Pt) (ρ : ℝ), 0 < ρ →
    dist A Λ = ρ → dist B Λ = ρ → dist Γ Λ = ρ → dist Δ Λ = ρ →
    Λ = midpoint ℝ A B → Λ = midpoint ℝ Γ Δ → inner ℝ (B -ᵥ A) (Δ -ᵥ Γ) = 0 →
    dist E Λ = ρ → dist Z Λ = ρ → dist E B = dist B Z → E ≠ Z → Z ≠ Γ → Z ≠ Δ →
    H ∈ line[ℝ, Γ, Δ] → (∃ c : ℝ, Z -ᵥ H = c • (B -ᵥ A)) →
    Θ ∈ line[ℝ, Δ, E] → (∃ c : ℝ, Θ -ᵥ H = c • (B -ᵥ A)) →
    dist Γ H / dist H Z = dist Z H / dist H Δ ∧ dist Z H / dist H Δ = dist Δ H / dist H Θ

theorem c50_true : c50 := by
  intro Λ A B Γ Δ E Z H Θ ρ hρ _ hB hΓ _ hmAB hmΓΔ horth hE hZ hEB hEZ hZΓ hZΔ hH hZH hΘ hΘH
  obtain ⟨c1, hc1⟩ := hZH
  obtain ⟨c2, hc2⟩ := hΘH
  have hAe : A = (2 : ℝ) • Λ - B := by rw [hmAB, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hΔe : Δ = (2 : ℝ) • Λ - Γ := by rw [hmΓΔ, midpoint_eq_smul_add, invOf_eq_inv]; module
  set u := B - Λ with hu
  set w := Γ - Λ with hw
  have hBA : B -ᵥ A = (2 : ℝ) • u := by rw [vsub_eq_sub, hAe, hu]; module
  have hΔΓ : Δ -ᵥ Γ = (-2 : ℝ) • w := by rw [vsub_eq_sub, hΔe, hw]; module
  have huw : inner ℝ u w = 0 := by
    rw [hBA, hΔΓ, real_inner_smul_left, real_inner_smul_right] at horth
    nlinarith [horth]
  have hun : ‖u‖ = ρ := by rw [hu, ← dist_eq_norm, hB]
  have hwn : ‖w‖ = ρ := by rw [hw, ← dist_eq_norm, hΓ]
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hρ2 : ρ ^ 2 ≠ 0 := by positivity
  set α := inner ℝ (Z - Λ) u / ρ ^ 2
  set β := inner ℝ (Z - Λ) w / ρ ^ 2
  set αE := inner ℝ (E - Λ) u / ρ ^ 2
  set βE := inner ℝ (E - Λ) w / ρ ^ 2
  have hZf : Z - Λ = α • u + β • w := Hb.frame hρ hun hwn huw (Z - Λ)
  have hEf : E - Λ = αE • u + βE • w := Hb.frame hρ hun hwn huw (E - Λ)
  have nrm : ∀ a b : ℝ, ‖a • u + b • w‖ ^ 2 = (a ^ 2 + b ^ 2) * ρ ^ 2 := fun a b => by
    rw [Hb.nsq_comb u w huw, hun, hwn]; ring
  have hZn : α ^ 2 + β ^ 2 = 1 := by
    have := nrm α β; rw [← hZf, ← dist_eq_norm, hZ] at this
    exact (mul_eq_right₀ hρ2).1 this.symm
  have hEn : αE ^ 2 + βE ^ 2 = 1 := by
    have := nrm αE βE; rw [← hEf, ← dist_eq_norm, hE] at this
    exact (mul_eq_right₀ hρ2).1 this.symm
  have hαE : αE = α := by
    have h1 : E - B = (αE - 1) • u + βE • w := by
      rw [show E - B = (E - Λ) - u by rw [hu]; abel, hEf]; module
    have h2 : B - Z = (1 - α) • u + (-β) • w := by
      rw [show B - Z = u - (Z - Λ) by rw [hu]; abel, hZf]; module
    have h3 := congrArg (· ^ 2) hEB
    simp only [dist_eq_norm, h1, h2, nrm] at h3
    have h4 := mul_right_cancel₀ hρ2 h3
    nlinarith [h4, hZn, hEn]
  have hβE : βE = -β := by
    have h1 : (βE - β) * (βE + β) = 0 := by rw [hαE] at hEn; linear_combination hEn - hZn
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exfalso; apply hEZ
      have : E - Λ = Z - Λ := by rw [hEf, hZf, hαE, show βE = β by linarith]
      exact sub_left_injective this
    · linarith
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hH
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hΔe] at ht
  have hHe : H - Λ = (1 - 2 * t) • w := by rw [← ht, hw]; module
  rw [hBA, vsub_eq_sub] at hc1 hc2
  have hη : 1 - 2 * t = β := by
    have hv : (α - c1 * 2) • u + (β - (1 - 2 * t)) • w = 0 := by
      have : Z - H = (Z - Λ) - (H - Λ) := by abel
      rw [hZf, hHe] at this
      rw [← sub_eq_zero.2 (this.symm.trans hc1)]; module
    linarith [Hb.inner_w_zero hρ hwn huw hv]
  rw [hη] at hHe
  obtain ⟨sΘ, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hΘ
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hs
  have hΘe : Θ - Λ = (sΘ * α) • u + (sΘ * (1 - β) - 1) • w := by
    rw [← hs, show E = (E - Λ) + Λ by abel, hEf, hαE, hβE, hΔe, hw]; module
  have hsβ : sΘ * (1 - β) - 1 - β = 0 := by
    have hv : (sΘ * α - c2 * 2) • u + (sΘ * (1 - β) - 1 - β) • w = 0 := by
      have : Θ - H = (Θ - Λ) - (H - Λ) := by abel
      rw [hΘe, hHe] at this
      rw [← sub_eq_zero.2 (this.symm.trans hc2)]; module
    exact Hb.inner_w_zero hρ hwn huw hv
  -- the distances
  have eH : H = (H - Λ) + Λ := by abel
  have eZ : Z = (Z - Λ) + Λ := by abel
  have eΘ : Θ = (Θ - Λ) + Λ := by abel
  have eΓ : Γ = w + Λ := by rw [hw]; abel
  have v1 : Γ - H = (1 - β) • w := by rw [eΓ, eH, hHe]; module
  have v2 : H - Z = (-α) • u := by rw [eH, eZ, hHe, hZf]; module
  have v3 : H - Δ = (β + 1) • w := by rw [eH, hHe, hΔe, eΓ]; module
  have v4 : H - Θ = (-(sΘ * α)) • u + (-(sΘ * (1 - β) - 1 - β)) • w := by rw [eH, eΘ, hHe, hΘe]; module
  rw [hsβ, neg_zero, zero_smul, add_zero] at v4
  have dΓH : dist Γ H = |1 - β| * ρ := by rw [dist_eq_norm, v1, norm_smul, Real.norm_eq_abs, hwn]
  have dHZ : dist H Z = |α| * ρ := by rw [dist_eq_norm, v2, norm_smul, Real.norm_eq_abs, abs_neg, hun]
  have dHΔ : dist H Δ = |β + 1| * ρ := by rw [dist_eq_norm, v3, norm_smul, Real.norm_eq_abs, hwn]
  have dHΘ : dist H Θ = |sΘ * α| * ρ := by rw [dist_eq_norm, v4, norm_smul, Real.norm_eq_abs, abs_neg, hun]
  rw [dist_comm Z H, dist_comm Δ H, dΓH, dHZ, dHΔ, dHΘ]
  -- bounds on β
  have hβ1 : β ≠ 1 := by
    intro h1; apply hZΓ
    have h0 : α ^ 2 = 0 := by rw [h1] at hZn; linarith
    have hα0 : α = 0 := pow_eq_zero_iff two_ne_zero |>.1 h0
    rw [eZ, hZf, hα0, h1, eΓ]; module
  have hβm1 : β ≠ -1 := by
    intro h1; apply hZΔ
    have h0 : α ^ 2 = 0 := by rw [h1] at hZn; linarith
    have hα0 : α = 0 := pow_eq_zero_iff two_ne_zero |>.1 h0
    rw [eZ, hZf, hα0, h1, hΔe, eΓ]; module
  have hb2 : β ^ 2 ≤ 1 := by linarith [sq_nonneg α]
  obtain ⟨hb3, hb4⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one β).1 hb2)
  have hβlt : β < 1 := lt_of_le_of_ne hb4 hβ1
  have hβgt : -1 < β := lt_of_le_of_ne hb3 (Ne.symm hβm1)
  have hα : 0 < |α| := by
    refine abs_pos.2 (fun h0 => ?_)
    rw [h0] at hZn
    have : (β - 1) * (β + 1) = 0 := by linear_combination hZn
    rcases mul_eq_zero.1 this with h | h
    · exact hβ1 (by linarith)
    · exact hβm1 (by linarith)
  have hsΘ : 0 < sΘ := by
    by_contra hneg
    push_neg at hneg
    have := mul_le_mul_of_nonneg_right hneg (by linarith : (0:ℝ) ≤ 1 - β)
    linarith
  rw [abs_of_pos (by linarith : (0:ℝ) < 1 - β), abs_of_pos (by linarith : (0:ℝ) < β + 1), abs_mul,
    abs_of_pos hsΘ]
  have hα2 : |α| ^ 2 = α ^ 2 := sq_abs α
  have p1 : (1 : ℝ) - β > 0 := by linarith
  have p2 : β + 1 > 0 := by linarith
  constructor
  · rw [div_eq_div_iff (mul_pos hα hρ).ne' (mul_pos p2 hρ).ne']
    linear_combination (-(ρ ^ 2)) * hZn - ρ ^ 2 * hα2
  · rw [div_eq_div_iff (mul_pos p2 hρ).ne' (mul_pos (mul_pos hsΘ hα) hρ).ne']
    linear_combination (sΘ * ρ ^ 2) * hα2 + (sΘ * ρ ^ 2) * hZn + ((1 + β) * ρ ^ 2) * hsβ

end OldestOpen.Listed.r3u23
