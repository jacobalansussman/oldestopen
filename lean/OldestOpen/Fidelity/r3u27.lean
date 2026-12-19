import OldestOpen.Listed.r3u27a
import OldestOpen.Listed.r3u27b
import OldestOpen.Fidelity.r3u27Blind

/-!
# Fidelity check for unit r3u27

Equivalences between the main statements (`OldestOpen.Listed.r3u27`) and the independently
written ones (`OldestOpen.Listed.r3u27.Blind`). Each proof translates one encoding into the other:
the year/recurrence model (c26-c29), stars given by declination and right ascension against unit
vectors, rising as "on the horizon on the eastern side" against a sign change of the altitude
(c31, c32, c34, c36), and planes as 2-dimensional affine subspaces against "point and normal"
(c42-c50).
-/

namespace OldestOpen.Listed.r3u27.Fid

open Real MeasureTheory

/-! ## Recurrence of the Sun's position (c26-c29) -/

lemma lon_shift (S : Blind.Sky) (hμ : S.μ ≠ 0) (k : ℤ) (t : ℝ) :
    S.lon (t + k * S.year) = S.lon t + k * (2 * π) := by
  have : S.μ * (k * (2 * π / S.μ)) = k * (2 * π) := by field_simp
  simp only [Blind.Sky.lon, Blind.Sky.year]; rw [mul_add, this]; ring

lemma ecl_shift (ε l : ℝ) (k : ℤ) : Blind.ecl ε (l + k * (2 * π)) = Blind.ecl ε l := by
  simp only [Blind.ecl, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma spin_shift (t : ℝ) (n : ℤ) (p : Blind.V3) :
    Blind.spin (t + n * (2 * π)) p = Blind.spin t p := by
  simp only [Blind.spin, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma pos_period (S : Blind.Sky) (hμ : S.μ ≠ 0) (k n : ℤ) (h : (n : ℝ) * (2 * π) = k * S.year)
    (t : ℝ) : S.pos (t + k * S.year) = S.pos t := by
  simp only [Blind.Sky.pos]
  rw [lon_shift S hμ, ecl_shift, ← h, spin_shift]

lemma pos_eq_imp (S : Blind.Sky) (hμ : S.μ ≠ 0) (hε : 0 < cos S.ε) (k : ℤ) (t : ℝ)
    (h : S.pos (t + k * S.year) = S.pos t) : ∃ n : ℤ, (n : ℝ) * (2 * π) = k * S.year := by
  simp only [Blind.Sky.pos] at h
  rw [lon_shift S hμ, ecl_shift] at h
  obtain ⟨K, hK⟩ : ∃ K, K = (k : ℝ) * S.year := ⟨_, rfl⟩
  rw [← hK] at h ⊢
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Blind.spin, Blind.ecl] at h0 h1
  rw [← cos_eq_one_iff]
  have key : ((cos (t + K) - cos t) ^ 2 + (sin (t + K) - sin t) ^ 2) *
      (cos (S.lon t) ^ 2 + (sin (S.lon t) * cos S.ε) ^ 2) = 0 := by
    have e : ((cos (t + K) - cos t) ^ 2 + (sin (t + K) - sin t) ^ 2) *
        (cos (S.lon t) ^ 2 + (sin (S.lon t) * cos S.ε) ^ 2)
        = ((cos (t + K) - cos t) * cos (S.lon t) + (sin (t + K) - sin t) * (sin (S.lon t) * cos S.ε)) ^ 2
          + ((cos (t + K) - cos t) * (sin (S.lon t) * cos S.ε) - (sin (t + K) - sin t) * cos (S.lon t)) ^ 2 := by
      ring
    have a1 : (cos (t + K) - cos t) * cos (S.lon t) + (sin (t + K) - sin t) * (sin (S.lon t) * cos S.ε) = 0 := by
      linear_combination h0
    have a2 : (cos (t + K) - cos t) * (sin (S.lon t) * cos S.ε) - (sin (t + K) - sin t) * cos (S.lon t) = 0 := by
      linear_combination h1
    rw [e, a1, a2]; ring
  have hP : 0 < cos (S.lon t) ^ 2 + (sin (S.lon t) * cos S.ε) ^ 2 := by
    have h2 : cos S.ε ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq S.ε, sq_nonneg (sin S.ε)]
    nlinarith [sin_sq_add_cos_sq (S.lon t), mul_pos hε hε,
      mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (cos (S.lon t)))]
  have hD : (cos (t + K) - cos t) ^ 2 + (sin (t + K) - sin t) ^ 2 = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · exact h
    · linarith
  have hc : cos K = cos (t + K) * cos t + sin (t + K) * sin t := by
    have := cos_sub (t + K) t; rw [add_sub_cancel_left] at this; exact this
  rw [hc]
  nlinarith [sin_sq_add_cos_sq (t + K), sin_sq_add_cos_sq t]

lemma recurs_iff (S : Blind.Sky) (hμ : S.μ ≠ 0) (hε : 0 < cos S.ε) (k : ℕ) :
    S.Recurs k ↔ ∃ n : ℤ, (n : ℝ) * (2 * π) = k * S.year := by
  constructor
  · intro h
    have := pos_eq_imp S hμ hε (k : ℤ) 0 (by push_cast; exact h 0)
    push_cast at this; exact this
  · rintro ⟨n, hn⟩ t
    have := pos_period S hμ k n (by push_cast; exact hn) t
    push_cast at this; exact this

lemma recurs_RA (S : Blind.Sky) (hμ : S.μ ≠ 0) (hε : 0 < cos S.ε) (y : ℝ)
    (hy : S.year = 2 * π * y) (k : ℕ) : S.Recurs k ↔ Hb.RecursAfter y k := by
  rw [recurs_iff S hμ hε, hy]
  have h2 : (2 * π) ≠ 0 := by positivity
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, mul_right_cancel₀ h2 (by rw [hn]; ring)⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [← hn]; ring⟩

lemma ra_shift (y : ℝ) (m k : ℕ) : Hb.RecursAfter ((m : ℝ) + y) k ↔ Hb.RecursAfter y k := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n - k * m, by push_cast; rw [← hn]; ring⟩
  · rintro ⟨n, hn⟩; exact ⟨n + k * m, by push_cast; rw [← hn]; ring⟩

lemma cosε_pos {S : Blind.Sky} (hO : S.Oblique) : 0 < cos S.ε := by
  unfold Blind.Sky.Oblique at hO
  exact cos_pos_of_mem_Ioo ⟨by linarith [hO.1, pi_pos], by linarith [hO.2.1, hO.2.2.1]⟩

lemma mu_ne {S : Blind.Sky} (hO : S.Oblique) : S.μ ≠ 0 := by
  unfold Blind.Sky.Oblique at hO; exact hO.2.2.2.1.ne'

/-- A sky with a year of `y` revolutions. -/
noncomputable def mkS (y : ℝ) : Blind.Sky := ⟨1 / 2, 1 / 2, 0, 1 / y⟩

lemma mkS_year (y : ℝ) : (mkS y).year = 2 * π * y := by
  show 2 * π / (1 / y) = 2 * π * y
  rw [div_div_eq_mul_div, div_one]

lemma mkS_obl {y : ℝ} (hy : 1 < y) : (mkS y).Oblique := by
  unfold Blind.Sky.Oblique
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (0 : ℝ) < 1 / 2; norm_num
  · show (0 : ℝ) < 1 / 2; norm_num
  · show (1 : ℝ) / 2 + 1 / 2 < π / 2; linarith [pi_gt_three]
  · show (0 : ℝ) < 1 / y; exact one_div_pos.2 (by linarith)
  · show 1 / y < 1; rw [div_lt_one (by linarith)]; exact hy

theorem c26_equiv : c26 ↔ Blind.c26 := by
  constructor
  · rintro h S hO ⟨n, f, hf0, hf1, hy⟩
    have hRA := fun k => recurs_RA S (mu_ne hO) (cosε_pos hO) _ hy k
    obtain ⟨h1, k, hk, hk'⟩ := h n f (by exact_mod_cast hf0) (by exact_mod_cast hf1) ⟨f, rfl⟩
    refine ⟨fun hr => h1 ((hRA 1).1 hr), k, ?_, (hRA k).2 hk'⟩
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · exfalso
      have : k = 1 := by omega
      subst this; exact h1 hk'
    · exact hk2
  · rintro h N x hx0 hx1 ⟨q, hq⟩
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hy1 : (1 : ℝ) < ((N + 1 : ℕ) : ℝ) + x := by push_cast; linarith
    have hRA := fun k => recurs_RA (mkS _) (mu_ne (mkS_obl hy1)) (cosε_pos (mkS_obl hy1)) _
      (mkS_year _) k
    have hq0 : (0 : ℚ) < q := by
      have : (0 : ℝ) < q := hq.symm ▸ hx0
      exact_mod_cast this
    have hq1 : q < 1 := by
      have : (q : ℝ) < 1 := hq.symm ▸ hx1
      exact_mod_cast this
    obtain ⟨h1, k, hk, hk'⟩ := h (mkS _) (mkS_obl hy1) ⟨N + 1, q, hq0, hq1, by rw [mkS_year, hq]⟩
    refine ⟨fun hr => h1 ((hRA 1).2 ((ra_shift x (N + 1) 1).2 ((ra_shift x N 1).1 hr))), k,
      by omega, (ra_shift x N k).2 ((ra_shift x (N + 1) k).1 ((hRA k).1 hk'))⟩

theorem c27_equiv : c27 ↔ Blind.c27 := by
  constructor
  · intro h S hO hy
    exact (recurs_RA S (mu_ne hO) (cosε_pos hO) _ hy 4).2 h
  · intro h
    have hy1 : (1 : ℝ) < 365 + 1 / 4 := by norm_num
    exact (recurs_RA (mkS _) (mu_ne (mkS_obl hy1)) (cosε_pos (mkS_obl hy1)) _ (mkS_year _) 4).1
      (h _ (mkS_obl hy1) (mkS_year _))

theorem c28_equiv : c28 ↔ Blind.c28 := by
  constructor
  · intro h S hO hy
    exact (recurs_RA S (mu_ne hO) (cosε_pos hO) _ hy 19).2 h
  · intro h
    have hy1 : (1 : ℝ) < 365 + 5 / 19 := by norm_num
    exact (recurs_RA (mkS _) (mu_ne (mkS_obl hy1)) (cosε_pos (mkS_obl hy1)) _ (mkS_year _) 19).1
      (h _ (mkS_obl hy1) (mkS_year _))

theorem c29_equiv : c29 ↔ Blind.c29 := by
  have h2 : (2 * π) ≠ 0 := by positivity
  constructor
  · rintro h S hO ⟨n, f, hirr, hf0, hf1, hy⟩ t k hk heq
    obtain ⟨m, hm⟩ := pos_eq_imp S (mu_ne hO) (cosε_pos hO) k t heq
    have hky : (k : ℝ) * (n + f) = m := mul_right_cancel₀ h2 (by rw [hm, hy]; ring)
    apply h n f hf0 hf1 hirr k.natAbs (Int.natAbs_pos.2 hk)
    have hK : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by simp
    rcases abs_choice (k : ℝ) with ha | ha
    · exact ⟨m, by rw [hK, ha]; exact hky⟩
    · exact ⟨-m, by rw [hK, ha]; push_cast; linarith⟩
  · rintro h N x hx0 hx1 hirr k hk ⟨n, hn⟩
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hy1 : (1 : ℝ) < ((N + 1 : ℕ) : ℝ) + x := by push_cast; linarith
    apply h (mkS _) (mkS_obl hy1) ⟨N + 1, x, hirr, hx0, hx1, mkS_year _⟩ 0 k (by exact_mod_cast hk.ne')
    apply pos_period (mkS _) (mu_ne (mkS_obl hy1)) k (n + k)
    rw [mkS_year]; push_cast; rw [← hn]; ring

/-! ## Rising and setting as a sign change (c31, c32, c34, c36) -/

lemma bound_pos (A E u : ℝ) (hE : 0 < E) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (huE : u < E / (|A| + 1)) :
    0 < A * (cos u - 1) + E * sin u ∧ A * (cos u - 1) - E * sin u < 0 := by
  have hc : 1 - u ^ 2 / 2 ≤ cos u := one_sub_sq_div_two_le_cos
  have hc' : cos u ≤ 1 := cos_le_one u
  have hs : 2 / π * u ≤ sin u := mul_le_sin hu0.le (by linarith [pi_gt_three])
  have hπ : (1 : ℝ) / 2 ≤ 2 / π := by
    rw [div_le_div_iff₀ two_pos pi_pos]; linarith [pi_le_four]
  have hs' : u / 2 ≤ sin u := by nlinarith [mul_le_mul_of_nonneg_right hπ hu0.le]
  have hA : |A| * u < E := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < |A| + 1)).1 huE
    nlinarith [abs_nonneg A]
  have h1 : |A * (cos u - 1)| ≤ |A| * (u ^ 2 / 2) := by
    rw [abs_mul]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg A)
    rw [abs_of_nonpos (by linarith)]; linarith
  have h2 := neg_abs_le (A * (cos u - 1))
  have h3 := le_abs_self (A * (cos u - 1))
  have h4 := mul_le_mul_of_nonneg_left hs' hE.le
  have h5 := mul_pos hu0 (sub_pos.2 hA)
  constructor <;> nlinarith [abs_nonneg A]

lemma up_core (g : ℝ → ℝ) (c A E t : ℝ) (hc : 0 < c)
    (hg : ∀ u, g (t + u) = g t + c * (A * (cos u - 1) + E * sin u)) :
    Blind.UpAt g t ↔ g t = 0 ∧ 0 < E := by
  constructor
  · rintro ⟨h0, δ, hδ, hl, hr⟩
    refine ⟨h0, ?_⟩
    have hu0 : 0 < min (δ / 2) 1 := lt_min (by linarith) one_pos
    have huδ : min (δ / 2) 1 < δ := by have := min_le_left (δ / 2) 1; linarith
    have hu1 : min (δ / 2) 1 ≤ 1 := min_le_right _ _
    have hs : 0 < sin (min (δ / 2) 1) :=
      sin_pos_of_pos_of_lt_pi hu0 (by linarith [pi_gt_three])
    have h1 := hr (t + min (δ / 2) 1) ⟨by linarith, by linarith⟩
    have h2 := hl (t + -min (δ / 2) 1) ⟨by linarith, by linarith⟩
    rw [hg, h0] at h1 h2
    rw [cos_neg, sin_neg] at h2
    by_contra hE; push_neg at hE
    nlinarith [mul_nonneg hc.le (mul_nonneg (neg_nonneg.2 hE) hs.le)]
  · rintro ⟨h0, hE⟩
    have hd : 0 < E / (|A| + 1) := by positivity
    refine ⟨h0, min 1 (E / (|A| + 1)), lt_min one_pos hd, ?_, ?_⟩
    · rintro s ⟨hs1, hs2⟩
      have hb := bound_pos A E (t - s) hE (by linarith)
        (by linarith [min_le_left 1 (E / (|A| + 1))])
        (by linarith [min_le_right 1 (E / (|A| + 1))])
      have key := hg (-(t - s))
      rw [show t + -(t - s) = s by ring, h0, cos_neg, sin_neg] at key
      rw [key]; nlinarith [mul_pos hc (neg_pos.2 hb.2)]
    · rintro s ⟨hs1, hs2⟩
      have hb := bound_pos A E (s - t) hE (by linarith)
        (by linarith [min_le_left 1 (E / (|A| + 1))])
        (by linarith [min_le_right 1 (E / (|A| + 1))])
      have key := hg (s - t)
      rw [show t + (s - t) = s by ring, h0] at key
      rw [key]; nlinarith [mul_pos hc hb.1]

lemma down_core (g : ℝ → ℝ) (c A E t : ℝ) (hc : 0 < c)
    (hg : ∀ u, g (t + u) = g t + c * (A * (cos u - 1) + E * sin u)) :
    Blind.DownAt g t ↔ g t = 0 ∧ E < 0 := by
  have := up_core (fun s => - g s) c (-A) (-E) t hc (fun u => by rw [hg u]; ring)
  simp only [Blind.UpAt, Blind.DownAt, neg_eq_zero, neg_pos, neg_lt_zero] at this ⊢
  exact this

lemma alt_add (φ ℓ x y z t u : ℝ) : Hb.alt φ ℓ x y z (t + u) = Hb.alt φ ℓ x y z t
    + cos φ * ((x * cos (t + ℓ) + y * sin (t + ℓ)) * (cos u - 1) + Hb.east ℓ x y t * sin u) := by
  simp only [Hb.alt, Hb.east]
  rw [show t + u + ℓ = (t + ℓ) + u by ring, cos_add (t + ℓ) u, sin_add (t + ℓ) u]; ring

lemma upAt_iff {φ ℓ x y z t : ℝ} (hφ : 0 < cos φ) :
    Blind.UpAt (fun s => Hb.alt φ ℓ x y z s) t ↔ Hb.Rises φ ℓ x y z t :=
  up_core _ _ _ _ t hφ (fun u => alt_add φ ℓ x y z t u)

lemma downAt_iff {φ ℓ x y z t : ℝ} (hφ : 0 < cos φ) :
    Blind.DownAt (fun s => Hb.alt φ ℓ x y z s) t ↔ Hb.Sets φ ℓ x y z t :=
  down_core _ _ _ _ t hφ (fun u => alt_add φ ℓ x y z t u)

lemma rises_congr {φ ℓ ℓ' x y z θ θ' : ℝ} (h : θ + ℓ = θ' + ℓ') :
    Hb.Rises φ ℓ x y z θ ↔ Hb.Rises φ ℓ' x y z θ' := by
  simp only [Hb.Rises, Hb.alt, Hb.east, h]

lemma sets_congr {φ ℓ ℓ' x y z θ θ' : ℝ} (h : θ + ℓ = θ' + ℓ') :
    Hb.Sets φ ℓ x y z θ ↔ Hb.Sets φ ℓ' x y z θ' := by
  simp only [Hb.Sets, Hb.alt, Hb.east, h]

lemma alt_spin_eq (φ t : ℝ) (p : Blind.V3) :
    Blind.alt φ (Blind.spin t p) = Hb.alt φ 0 (p 0) (p 1) (p 2) t := by
  show cos φ * (cos t * p 0 + sin t * p 1) + sin φ * p 2
    = cos φ * (p 0 * cos (t + 0) + p 1 * sin (t + 0)) + sin φ * p 2
  rw [add_zero]; ring

lemma starH_eq (φ θ : ℝ) (p : Blind.V3) (s : ℝ) :
    Blind.starH φ θ p s = Hb.alt φ θ (p 0) (p 1) (p 2) s := by
  show cos φ * (cos (s + θ) * p 0 + sin (s + θ) * p 1) + sin φ * p 2
    = cos φ * (p 0 * cos (s + θ) + p 1 * sin (s + θ)) + sin φ * p 2
  ring

lemma starH_fun (φ θ : ℝ) (p : Blind.V3) :
    Blind.starH φ θ p = fun s => Hb.alt φ θ (p 0) (p 1) (p 2) s := funext (starH_eq φ θ p)

/-- The star of declination `δ` and right ascension `α` as a unit vector. -/
noncomputable def sv (δ α : ℝ) : Blind.V3 := ![cos δ * cos α, cos δ * sin α, sin δ]

lemma sv0 (δ α : ℝ) : sv δ α 0 = cos δ * cos α := rfl
lemma sv1 (δ α : ℝ) : sv δ α 1 = cos δ * sin α := rfl
lemma sv2 (δ α : ℝ) : sv δ α 2 = sin δ := rfl

lemma sv_unit (δ α : ℝ) : Blind.Unit3 (sv δ α) := by
  unfold Blind.Unit3; rw [sv0, sv1, sv2]
  linear_combination cos δ ^ 2 * sin_sq_add_cos_sq α + sin_sq_add_cos_sq δ

lemma star_of_unit (p : Blind.V3) (hp : Blind.Unit3 p) :
    ∃ δ α, -(π / 2) ≤ δ ∧ δ ≤ π / 2 ∧ (p 2 ^ 2 < 1 → -(π / 2) < δ ∧ δ < π / 2) ∧
      p 0 = cos δ * cos α ∧ p 1 = cos δ * sin α ∧ p 2 = sin δ := by
  unfold Blind.Unit3 at hp
  have hp2 : -1 ≤ p 2 ∧ p 2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2 + 1),
      sq_nonneg (p 2 - 1)]
  have hz : ‖(⟨p 0, p 1⟩ : ℂ)‖ = cos (arcsin (p 2)) := by
    rw [cos_arcsin, Complex.norm_def, Complex.normSq_mk]
    congr 1; nlinarith
  refine ⟨arcsin (p 2), Complex.arg ⟨p 0, p 1⟩, neg_pi_div_two_le_arcsin _,
    arcsin_le_pi_div_two _, ?_, ?_, ?_, (sin_arcsin hp2.1 hp2.2).symm⟩
  · intro h; constructor
    · rw [neg_pi_div_two_lt_arcsin]; nlinarith
    · rw [arcsin_lt_pi_div_two]; nlinarith
  · rw [← hz, Complex.norm_mul_cos_arg]
  · rw [← hz, Complex.norm_mul_sin_arg]

lemma alt_star_shift (φ ℓ δ α θ : ℝ) : Hb.alt φ ℓ (cos δ * cos α) (cos δ * sin α) (sin δ) θ
    = Hb.alt φ 0 (cos δ * cos (α - ℓ)) (cos δ * sin (α - ℓ)) (sin δ) θ := by
  rw [Hb.starAlt, Hb.starAlt, show θ + (0 - (α - ℓ)) = θ + (ℓ - α) by ring]

lemma east_star_shift (ℓ δ α θ : ℝ) : Hb.east ℓ (cos δ * cos α) (cos δ * sin α) θ
    = Hb.east 0 (cos δ * cos (α - ℓ)) (cos δ * sin (α - ℓ)) θ := by
  rw [Hb.starEast, Hb.starEast, show θ + (0 - (α - ℓ)) = θ + (ℓ - α) by ring]

lemma sr_shift {φ ℓ δ α θ : ℝ} : Hb.StarRises φ ℓ δ α θ ↔ Hb.StarRises φ 0 δ (α - ℓ) θ := by
  unfold Hb.StarRises Hb.Rises; rw [alt_star_shift, east_star_shift]

lemma ss_shift {φ ℓ δ α θ : ℝ} : Hb.StarSets φ ℓ δ α θ ↔ Hb.StarSets φ 0 δ (α - ℓ) θ := by
  unfold Hb.StarSets Hb.Sets; rw [alt_star_shift, east_star_shift]

lemma day_shift (φ ℓ δ α : ℝ) : Hb.dayTime φ ℓ δ α = Hb.dayTime φ 0 δ (α - ℓ) := by
  have e := fun θ => alt_star_shift φ ℓ δ α θ
  unfold Hb.dayTime; simp only [e]

lemma night_shift (φ ℓ δ α : ℝ) : Hb.nightTime φ ℓ δ α = Hb.nightTime φ 0 δ (α - ℓ) := by
  have e := fun θ => alt_star_shift φ ℓ δ α θ
  unfold Hb.nightTime; simp only [e]

lemma fin_meas (P : ℝ → Prop) : volume {θ : ℝ | θ ∈ Set.Ico 0 (2 * π) ∧ P θ} ≠ ⊤ :=
  ((measure_mono (fun x (hx : x ∈ {θ : ℝ | θ ∈ Set.Ico 0 (2 * π) ∧ P θ}) => hx.1)).trans_lt
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne

theorem c31_equiv : c31 ↔ Blind.c31 := by
  have hc0 : (0 : ℝ) < cos 0 := by rw [cos_zero]; norm_num
  constructor
  · intro h p hp hp2
    obtain ⟨δ, α, -, -, hδ, h0, h1, h2⟩ := star_of_unit p hp
    obtain ⟨hδ1, hδ2⟩ := hδ hp2
    obtain ⟨⟨θ, hr⟩, ⟨θ', hs⟩, hm⟩ := h 0 δ α hδ1 hδ2
    unfold Blind.visT Blind.invT
    unfold Hb.dayTime Hb.nightTime at hm
    simp only [starH_fun, alt_spin_eq, h0, h1, h2]
    exact ⟨⟨θ, (upAt_iff hc0).2 hr⟩, ⟨θ', (downAt_iff hc0).2 hs⟩, congrArg ENNReal.toReal hm⟩
  · intro h ℓ δ α hδ1 hδ2
    have hcδ : 0 < cos δ := cos_pos_of_mem_Ioo ⟨hδ1, hδ2⟩
    have hp2 : sv δ (α - ℓ) 2 ^ 2 < 1 := by
      rw [sv2]; nlinarith [sin_sq_add_cos_sq δ, mul_pos hcδ hcδ]
    obtain ⟨⟨t, hr⟩, ⟨t', hs⟩, hm⟩ := h _ (sv_unit δ (α - ℓ)) hp2
    simp only [starH_fun, sv0, sv1, sv2] at hr hs
    unfold Blind.visT Blind.invT at hm
    simp only [alt_spin_eq, sv0, sv1, sv2] at hm
    refine ⟨⟨t, sr_shift.2 ((upAt_iff hc0).1 hr)⟩, ⟨t', ss_shift.2 ((downAt_iff hc0).1 hs)⟩, ?_⟩
    rw [day_shift, night_shift]
    unfold Hb.dayTime Hb.nightTime
    exact (ENNReal.toReal_eq_toReal_iff' (fin_meas _) (fin_meas _)).1 hm

theorem c32_equiv : c32 ↔ Blind.c32 := by
  have e : ∀ φ ε t, Blind.alt φ (Blind.spin t (Blind.nrm ε)) = Hb.alt φ 0 0 (-sin ε) (cos ε) t :=
    fun φ ε t => by rw [alt_spin_eq]; rfl
  constructor
  · intro h ε φ h1 h2 h3
    obtain ⟨θ, hθ⟩ := h ε φ 0 h1 h2 h3
    exact ⟨θ, by rw [e]; exact hθ⟩
  · intro h ε φ ℓ h1 h2 h3
    obtain ⟨t, ht⟩ := h ε φ h1 h2 h3
    refine ⟨t - ℓ, ?_⟩
    rw [e] at ht
    simp only [Hb.alt, sub_add_cancel, add_zero] at ht ⊢
    exact ht

section c34
variable (ε ℓ θ t : ℝ)

lemma mh : Hb.alt 0 ℓ (cos (π / 2)) (cos ε * sin (π / 2)) (sin ε * sin (π / 2)) θ
    = cos ε * sin (θ + ℓ) := by
  simp only [Hb.alt, cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two]; ring
lemma mp : Hb.alt 0 ℓ 0 (-sin ε) (cos ε) θ = -(sin ε * sin (θ + ℓ)) := by
  simp only [Hb.alt, cos_zero, sin_zero]; ring
lemma me0 : Hb.east ℓ (cos 0) (cos ε * sin 0) θ = -sin (θ + ℓ) := by
  simp only [Hb.east, cos_zero, sin_zero]; ring
lemma mepi : Hb.east ℓ (cos π) (cos ε * sin π) θ = sin (θ + ℓ) := by
  simp only [Hb.east, cos_pi, sin_pi]; ring
lemma bh : Blind.alt 0 (Blind.spin t (Blind.ecl ε (π / 2))) = cos ε * sin t := by
  rw [alt_spin_eq]; simp only [Blind.ecl, Hb.alt]; simp
lemma bp : Blind.alt 0 (Blind.spin t (Blind.nrm ε)) = -(sin ε * sin t) := by
  rw [alt_spin_eq]; simp only [Blind.nrm, Hb.alt]; simp
lemma b0a : Blind.alt 0 (Blind.spin t (Blind.ecl ε 0)) = cos t := by
  rw [alt_spin_eq]; simp [Blind.ecl, Hb.alt]
lemma b0m : Blind.spin t (Blind.ecl ε 0) 1 = -sin t := by
  simp [Blind.ecl, Blind.spin]
lemma bpa : Blind.alt 0 (Blind.spin t (Blind.ecl ε π)) = -cos t := by
  rw [alt_spin_eq]; simp [Blind.ecl, Hb.alt]
lemma bpm : Blind.spin t (Blind.ecl ε π) 1 = sin t := by
  simp [Blind.ecl, Blind.spin]
end c34

theorem c34_equiv : c34 ↔ Blind.c34 := by
  constructor
  · intro h ε h1 h2 t ht
    rw [bh] at ht
    obtain ⟨a, b, c⟩ := h ε 0 t h1 h2 (by rw [mh, add_zero]; exact ht)
    rw [mp, add_zero] at a; rw [me0, add_zero] at b; rw [mepi, add_zero] at c
    refine ⟨?_, by rw [bp]; exact a⟩
    rintro l (rfl | rfl) -
    · rw [b0m]; exact b
    · rw [bpm]; exact c
  · intro h ε ℓ θ h1 h2 ht
    rw [mh] at ht
    obtain ⟨hm, hp⟩ := h ε h1 h2 (θ + ℓ) (by rw [bh]; exact ht)
    rw [bp] at hp
    have hs : sin (θ + ℓ) = 0 := by
      rcases lt_trichotomy (cos (θ + ℓ)) 0 with hc | hc | hc
      · have := hm π (Or.inr rfl) (by rw [bpa]; linarith); rwa [bpm] at this
      · have hce : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩
        rcases mul_eq_zero.1 ht with h' | h'
        · linarith
        · exact h'
      · have := hm 0 (Or.inl rfl) (by rw [b0a]; exact hc); rw [b0m] at this; linarith
    refine ⟨by rw [mp]; exact hp, by rw [me0, hs, neg_zero], by rw [mepi, hs]⟩

theorem c36_equiv : c36 ↔ Blind.c36 := by
  constructor
  · intro h φ θ hφ hθ0 hθπ p hp
    obtain ⟨δ, α, -, -, -, h0, h1, h2⟩ := star_of_unit p hp
    have hφ' := abs_lt.1 hφ
    have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨hφ'.1, hφ'.2⟩
    obtain ⟨c1, c2, c3, -⟩ := h φ 0 θ δ α hφ'.1 hφ'.2 (by linarith) (by linarith)
    simp only [Hb.StarRises, Hb.StarSets, sub_zero] at c1 c2 c3
    refine ⟨fun t ht ht' => ?_, fun t ht ht' => ?_, fun r s hd => ?_⟩
    · simp only [starH_fun, h0, h1, h2] at ht ht'
      exact c1 t ((upAt_iff hc).1 ht) ((upAt_iff hc).1 ht')
    · simp only [starH_fun, h0, h1, h2] at ht ht'
      exact c2 t ((downAt_iff hc).1 ht) ((downAt_iff hc).1 ht')
    · obtain ⟨-, hr, hs, -⟩ := hd
      simp only [starH_fun, h0, h1, h2] at hr hs ⊢
      refine ⟨(upAt_iff hc).2 ((c3 r).1 ((upAt_iff hc).1 hr)), (downAt_iff hc).2 ?_⟩
      exact (sets_congr (by ring)).1 ((downAt_iff hc).1 hs)
  · intro h φ ℓ ℓ' δ α hφ1 hφ2 hd0 hdπ
    have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨hφ1, hφ2⟩
    obtain ⟨c1, c2, -⟩ := h φ (ℓ' - ℓ) (abs_lt.2 ⟨hφ1, hφ2⟩) hd0 hdπ (sv δ α) (sv_unit δ α)
    simp only [starH_fun, sv0, sv1, sv2] at c1 c2
    refine ⟨fun t ht ht' => ?_, fun t ht ht' => ?_, fun t => ?_, fun t => ?_⟩
    · exact c1 (t + ℓ) ((upAt_iff hc).2 ((rises_congr (by ring)).1 ht))
        ((upAt_iff hc).2 ((rises_congr (by ring)).1 ht'))
    · exact c2 (t + ℓ) ((downAt_iff hc).2 ((sets_congr (by ring)).1 ht))
        ((downAt_iff hc).2 ((sets_congr (by ring)).1 ht'))
    · unfold Hb.StarRises; exact rises_congr (by ring)
    · unfold Hb.StarSets; exact sets_congr (by ring)

/-! ## Spherics I.1-6 (c42-c50): planes as affine subspaces and as point-and-normal -/

/-- The plane through `A` with normal `n`, as an affine subspace. -/
noncomputable def pl (A n : Hb.Sp) : AffineSubspace ℝ Hb.Sp := AffineSubspace.mk' A (Submodule.span ℝ {n})ᗮ

lemma mem_pl {A n x : Hb.Sp} : x ∈ pl A n ↔ x ∈ Blind.plane A n := by
  rw [pl, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]; rfl

lemma coe_pl {A n : Hb.Sp} : ((pl A n : AffineSubspace ℝ Hb.Sp) : Set Hb.Sp) = Blind.plane A n :=
  Set.ext fun _ => mem_pl

lemma dir_pl {A n : Hb.Sp} : (pl A n).direction = (Submodule.span ℝ {n})ᗮ :=
  AffineSubspace.direction_mk' _ _

lemma isPlane_pl {A n : Hb.Sp} (hn : n ≠ 0) : Hb.IsPlane (pl A n) := by
  unfold Hb.IsPlane; rw [dir_pl]
  haveI : Fact (Module.finrank ℝ Hb.Sp = 2 + 1) := ⟨by simp⟩
  exact Submodule.finrank_orthogonal_span_singleton hn

lemma plane_rep {P : AffineSubspace ℝ Hb.Sp} (hP : Hb.IsPlane P) :
    ∃ A n, n ≠ 0 ∧ P = pl A n := by
  have hne : P.direction ≠ ⊥ := by
    intro h; unfold Hb.IsPlane at hP; rw [h, finrank_bot] at hP; norm_num at hP
  have hPne : P ≠ ⊥ := by intro h; apply hne; rw [h, AffineSubspace.direction_bot]
  obtain ⟨A, hA⟩ := (AffineSubspace.nonempty_iff_ne_bot P).2 hPne
  have h3 : Module.finrank ℝ Hb.Sp = 3 := by simp
  have hdim : Module.finrank ℝ (P.direction)ᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal P.direction
    rw [h3] at this; unfold Hb.IsPlane at hP; omega
  have hQ : (P.direction)ᗮ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdim; norm_num at hdim
  obtain ⟨n, hnQ, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  have hspan : Submodule.span ℝ {n} = (P.direction)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem n _).2 hnQ)
      (by rw [finrank_span_singleton hn, hdim])
  refine ⟨A, n, hn, ?_⟩
  rw [pl, hspan, Submodule.orthogonal_orthogonal, AffineSubspace.mk'_eq hA]

lemma perp_iff {n w : Hb.Sp} :
    (∀ v ∈ (Submodule.span ℝ {n})ᗮ, inner ℝ w v = 0) ↔ ∃ k : ℝ, k • n = w := by
  rw [← Submodule.mem_orthogonal', Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton]

lemma foot_pl {c A n f : Hb.Sp} :
    Hb.IsFoot c (pl A n) f ↔ f ∈ Blind.plane A n ∧ ∃ k : ℝ, k • n = c - f := by
  unfold Hb.IsFoot; rw [dir_pl, perp_iff, mem_pl]

lemma sec_pl {c A n o : Hb.Sp} {r ρ : ℝ} :
    Hb.IsSection c r (pl A n) o ρ ↔ Blind.SectionCircle c r A n o ρ := by
  unfold Hb.IsSection Blind.SectionCircle
  rw [mem_pl]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hs, hp⟩; exact ⟨hp, (h3 x (mem_pl.2 hp)).1 hs⟩
    · rintro ⟨hp, hd⟩; exact ⟨(h3 x (mem_pl.2 hp)).2 hd, hp⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    have := Set.ext_iff.1 h3 x
    simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_setOf_eq] at this
    have hx' := mem_pl.1 hx
    constructor
    · intro hd; exact (this.1 ⟨hd, hx'⟩).2
    · intro hd; exact (this.2 ⟨hx', hd⟩).1

lemma cuts_pl {c A n : Hb.Sp} {r : ℝ} : (∃ x ∈ pl A n, dist x c < r) ↔ Blind.Cuts c r A n := by
  unfold Blind.Cuts; simp only [mem_pl]

lemma nc_pl {c A n : Hb.Sp} {r : ℝ} : ¬ Blind.Cuts c r A n ↔ ∀ x ∈ pl A n, r ≤ dist x c := by
  rw [← cuts_pl]; push_neg; rfl

lemma cuts_of_sec {c o : Hb.Sp} {r ρ : ℝ} {P : AffineSubspace ℝ Hb.Sp} (hP : Hb.IsPlane P)
    (hr : 0 < r) (hs : Hb.IsSection c r P o ρ) : ∃ x ∈ P, dist x c < r := by
  obtain ⟨f, hf⟩ := Hb.foot_exists c hs.1
  have h := Hb.radius_sq hP hs hf
  refine ⟨f, hf.1, ?_⟩
  rw [dist_comm]
  by_contra hcon; push_neg at hcon
  nlinarith [mul_le_mul hcon hcon hr.le dist_nonneg, mul_pos hs.2.1 hs.2.1]

lemma foot_dist {c A n f : Hb.Sp} (hn : n ≠ 0) (hf : Hb.IsFoot c (pl A n) f) :
    dist c f = Blind.pdist c A n := by
  obtain ⟨hfp, k, hk⟩ := foot_pl.1 hf
  have hfp' : inner ℝ (f - A) n = 0 := hfp
  have hnn : 0 < ‖n‖ := norm_pos_iff.2 hn
  have e : inner ℝ (c - A) n = k * ‖n‖ ^ 2 := by
    rw [show c - A = (c - f) + (f - A) by abel, inner_add_left, hfp', add_zero, ← hk,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  unfold Blind.pdist
  rw [e, dist_eq_norm, ← hk, norm_smul, abs_mul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖n‖), eq_div_iff hnn.ne']
  ring

theorem c42_equiv : c42 ↔ Blind.c42 := by
  constructor
  · intro h O r hr A n hn hc
    obtain ⟨o, ρ, hs⟩ := h O r (pl A n) hr (isPlane_pl hn) (cuts_pl.2 hc)
    exact ⟨o, ρ, sec_pl.1 hs⟩
  · intro h c r P hr hP hc
    obtain ⟨A, n, hn, rfl⟩ := plane_rep hP
    obtain ⟨o, ρ, hs⟩ := h c r hr A n hn (cuts_pl.1 hc)
    exact ⟨o, ρ, sec_pl.2 hs⟩

theorem c43_equiv : c43 ↔ Blind.c43 := by
  constructor
  · intro h O r hr A n hn hO C ρ hs
    exact h O r (pl A n) C ρ hr (isPlane_pl hn) (mem_pl.2 hO) (sec_pl.2 hs)
  · intro h c r P o ρ hr hP hc hs
    obtain ⟨A, n, hn, rfl⟩ := plane_rep hP
    exact h c r hr A n hn (mem_pl.1 hc) o ρ (sec_pl.1 hs)

theorem c44_equiv : c44 ↔ Blind.c44 := by
  constructor
  · intro h O r hr A n hn _ C ρ hs E hE k hk
    exact h O r (pl A n) C ρ E hr (isPlane_pl hn) (sec_pl.2 hs) (foot_pl.2 ⟨hE, k, hk.symm⟩)
  · intro h c r P o ρ f hr hP hs hf
    obtain ⟨A, n, hn, rfl⟩ := plane_rep hP
    obtain ⟨hfp, k, hk⟩ := foot_pl.1 hf
    exact h c r hr A n hn (cuts_pl.1 (cuts_of_sec (isPlane_pl hn) hr hs)) o ρ (sec_pl.1 hs) f hfp
      k hk.symm

theorem c45_equiv : c45 ↔ Blind.c45 := by
  constructor
  · intro h O r hr A n hn _ D ρ hs e z hez he hz
    refine h O r (pl A n) D ρ _ _ hr (isPlane_pl hn) (sec_pl.2 hs) (Metric.mem_sphere.1 he)
      (Metric.mem_sphere.1 hz) ?_ ?_ ?_
    · intro heq; exact hez (smul_left_injective ℝ hn (add_left_cancel heq))
    · rw [dir_pl, perp_iff]; exact ⟨e, by rw [add_sub_cancel_left]⟩
    · rw [dir_pl, perp_iff]; exact ⟨z, by rw [add_sub_cancel_left]⟩
  · intro h c r P o ρ e z hr hP hs he hz hez hpe hpz
    obtain ⟨A, n, hn, rfl⟩ := plane_rep hP
    rw [dir_pl, perp_iff] at hpe hpz
    obtain ⟨k₁, hk₁⟩ := hpe
    obtain ⟨k₂, hk₂⟩ := hpz
    have he' : e = o + k₁ • n := by rw [hk₁]; abel
    have hz' : z = o + k₂ • n := by rw [hk₂]; abel
    have := h c r hr A n hn (cuts_pl.1 (cuts_of_sec (isPlane_pl hn) hr hs)) o ρ (sec_pl.1 hs) k₁ k₂
      (by rintro rfl; exact hez (he'.trans hz'.symm))
      (by rw [← he']; exact Metric.mem_sphere.2 he) (by rw [← hz']; exact Metric.mem_sphere.2 hz)
    rw [← he', ← hz'] at this; exact this

theorem c46_equiv : c46 ↔ Blind.c46 := by
  constructor
  · intro h O r hr A n hn _ C ρ hs
    have hL := h O r (pl A n) C ρ (AffineSubspace.mk' C (Submodule.span ℝ {n})) hr (isPlane_pl hn)
      (sec_pl.2 hs) (AffineSubspace.self_mem_mk' _ _)
      (by rw [AffineSubspace.direction_mk', dir_pl, Submodule.orthogonal_orthogonal])
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hL
    obtain ⟨k, hk⟩ := hL
    exact ⟨k, by rw [hk]; abel⟩
  · intro h c r P o ρ L hr hP hs hoL hL
    obtain ⟨A, n, hn, rfl⟩ := plane_rep hP
    obtain ⟨k, hk⟩ := h c r hr A n hn (cuts_pl.1 (cuts_of_sec (isPlane_pl hn) hr hs)) o ρ
      (sec_pl.1 hs)
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hoL, hL, dir_pl,
      Submodule.orthogonal_orthogonal, vsub_eq_sub, Submodule.mem_span_singleton]
    exact ⟨k, by rw [hk]; abel⟩

theorem c47_equiv : c47 ↔ Blind.c47 := by
  constructor
  · intro h O r hr A n hn hc
    have := h O r (pl A n) hr (isPlane_pl hn) (nc_pl.1 hc)
    rwa [coe_pl, Set.inter_comm] at this
  · intro h c r P hr hP hc
    obtain ⟨A, n, hn, rfl⟩ := plane_rep hP
    have := h c r hr A n hn (nc_pl.2 hc)
    rwa [coe_pl, Set.inter_comm]

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · rintro h O r hr A n hn hc P ⟨hPs, hPp⟩ x hx
    have := h O r (pl A n) P hr (isPlane_pl hn) (nc_pl.1 hc) (mem_pl.2 hPp)
      (Metric.mem_sphere.1 hPs) (x -ᵥ P)
      (AffineSubspace.vsub_mem_direction (mem_pl.2 hx) (mem_pl.2 hPp))
    rw [vsub_eq_sub] at this
    rw [real_inner_comm, show O - P = -(P - O) by abel, inner_neg_left, this, neg_zero]
  · intro h c r P A hr hP hc hA hAr v hv
    obtain ⟨B, n, hn, rfl⟩ := plane_rep hP
    have := h c r hr B n hn (nc_pl.2 hc) A ⟨Metric.mem_sphere.2 hAr, mem_pl.1 hA⟩ (v +ᵥ A)
      (mem_pl.1 (AffineSubspace.vadd_mem_of_mem_direction hv hA))
    rw [vadd_eq_add, add_sub_cancel_right] at this
    rw [show A - c = -(c - A) by abel, inner_neg_left, real_inner_comm, this, neg_zero]

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · rintro h O r hr A n hn hc P ⟨hPs, hPp⟩
    have hL := h O r (pl A n) P (AffineSubspace.mk' P (Submodule.span ℝ {n})) hr (isPlane_pl hn)
      (nc_pl.1 hc) (mem_pl.2 hPp) (Metric.mem_sphere.1 hPs) (AffineSubspace.self_mem_mk' _ _)
      (by rw [AffineSubspace.direction_mk', dir_pl, Submodule.orthogonal_orthogonal])
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hL
    obtain ⟨k, hk⟩ := hL
    exact ⟨k, by rw [hk]; abel⟩
  · intro h c r P A L hr hP hc hA hAr hAL hL
    obtain ⟨B, n, hn, rfl⟩ := plane_rep hP
    obtain ⟨k, hk⟩ := h c r hr B n hn (nc_pl.2 hc) A ⟨Metric.mem_sphere.2 hAr, mem_pl.1 hA⟩
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hAL, hL, dir_pl,
      Submodule.orthogonal_orthogonal, vsub_eq_sub, Submodule.mem_span_singleton]
    exact ⟨k, by rw [hk]; abel⟩

theorem c50_equiv : c50 ↔ Blind.c50 := by
  constructor
  · intro h O r hr A₁ n₁ C₁ A₂ n₂ C₂ ρ₁ ρ₂ hn₁ hn₂ _ _ hs₁ hs₂
    obtain ⟨f₁, hf₁⟩ := Hb.foot_exists O (sec_pl.2 hs₁).1
    obtain ⟨f₂, hf₂⟩ := Hb.foot_exists O (sec_pl.2 hs₂).1
    have := h O r (pl A₁ n₁) (pl A₂ n₂) C₁ C₂ ρ₁ ρ₂ f₁ f₂ hr (isPlane_pl hn₁) (isPlane_pl hn₂)
      (sec_pl.2 hs₁) (sec_pl.2 hs₂) hf₁ hf₂
    rw [foot_dist hn₁ hf₁, foot_dist hn₂ hf₂] at this
    exact ⟨fun hO => this.1 (mem_pl.2 hO), this.2⟩
  · intro h c r P₁ P₂ o₁ o₂ ρ₁ ρ₂ f₁ f₂ hr hP₁ hP₂ hs₁ hs₂ hf₁ hf₂
    obtain ⟨A₁, n₁, hn₁, rfl⟩ := plane_rep hP₁
    obtain ⟨A₂, n₂, hn₂, rfl⟩ := plane_rep hP₂
    have := h c r hr A₁ n₁ o₁ A₂ n₂ o₂ ρ₁ ρ₂ hn₁ hn₂
      (cuts_pl.1 (cuts_of_sec (isPlane_pl hn₁) hr hs₁))
      (cuts_pl.1 (cuts_of_sec (isPlane_pl hn₂) hr hs₂)) (sec_pl.1 hs₁) (sec_pl.1 hs₂)
    rw [foot_dist hn₁ hf₁, foot_dist hn₂ hf₂]
    exact ⟨fun hc => this.1 (mem_pl.1 hc), this.2⟩


/-! ## The moving Sun (c01-c10, c14-c25, c40)

Both sides use the same model; the main side quantifies over the four parameters, the independent
side over a `Sky` record holding them. -/

theorem c01_equiv : c01 ↔ Blind.c01 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c02_equiv : c02 ↔ Blind.c02 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c03_equiv : c03 ↔ Blind.c03 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c04_equiv : c04 ↔ Blind.c04 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c05_equiv : c05 ↔ Blind.c05 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c06_equiv : c06 ↔ Blind.c06 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c07_equiv : c07 ↔ Blind.c07 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c08_equiv : c08 ↔ Blind.c08 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c09_equiv : c09 ↔ Blind.c09 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c10_equiv : c10 ↔ Blind.c10 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c14_equiv : c14 ↔ Blind.c14 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c15_equiv : c15 ↔ Blind.c15 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c16_equiv : c16 ↔ Blind.c16 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c17_equiv : c17 ↔ Blind.c17 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c18_equiv : c18 ↔ Blind.c18 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c19_equiv : c19 ↔ Blind.c19 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c20_equiv : c20 ↔ Blind.c20 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c21_equiv : c21 ↔ Blind.c21 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c22_equiv : c22 ↔ Blind.c22 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c23_equiv : c23 ↔ Blind.c23 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c24_equiv : c24 ↔ Blind.c24 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c25_equiv : c25 ↔ Blind.c25 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

theorem c40_equiv : c40 ↔ Blind.c40 :=
  ⟨fun h S => h S.ε S.φ S.l0 S.μ, fun h ε φ l0 μ => h ⟨ε, φ, l0, μ⟩⟩

/-! ## Under the pole (c30) -/

theorem c30_equiv : c30 ↔ Blind.c30 := by
  have hb : ∀ (p : Blind.V3) t, Blind.alt (π / 2) (Blind.spin t p) = p 2 := by
    intro p t; simp [Blind.alt, Blind.spin]
  have hm : ∀ ℓ x y z θ, Hb.alt (π / 2) ℓ x y z θ = z := by
    intro ℓ x y z θ; simp [Hb.alt]
  constructor
  · intro h p hp
    obtain ⟨h1, h2⟩ := h 0 (p 0) (p 1) (p 2) hp
    have e : Blind.starH (π / 2) 0 p = Hb.alt (π / 2) 0 (p 0) (p 1) (p 2) := starH_fun _ _ _
    refine ⟨fun hz t => ?_, fun hz t => ?_, fun t => ?_⟩
    · have := (h1 0 t).1 (by rw [hm]; exact hz); rwa [hm, ← hb p t] at this
    · have := (h1 0 t).2 (by rw [hm]; exact hz); rwa [hm, ← hb p t] at this
    · rw [e]; exact h2 t
  · intro h ℓ x y z hu
    obtain ⟨h1, h2, h3⟩ := h ![x, y, z] (by simpa [Blind.Unit3] using hu)
    have e : Hb.alt (π / 2) ℓ x y z = Blind.starH (π / 2) 0 ![x, y, z] := by
      funext s; simp [Blind.starH, hb, hm]
    refine ⟨fun θ θ' => ⟨fun hθ => ?_, fun hθ => ?_⟩, fun θ => ?_⟩
    · rw [hm] at hθ ⊢; have := h1 (by simpa using hθ) 0; simpa [hb] using this
    · rw [hm] at hθ ⊢; have := h2 (by simpa using hθ) 0; simpa [hb] using this
    · rw [e]; exact h3 θ

end OldestOpen.Listed.r3u27.Fid
