import Mathlib

/-!
# r3u09, half b: Archimedes, On Floating Bodies

Conventions (not fixed by the rules):
* Space is `EuclideanSpace ℝ (Fin 3)` (`Hb.E3`). A plane through `O` is `{p | ⟪p - O, n⟫ = 0}` with `n ≠ 0`.
* Spheres "cutting one another" (c34): centres at distance `d` with `|r₁ - r₂| < d < r₁ + r₂`.
* A magnitude (c41) is a bounded measurable set of positive Lebesgue measure in `ℝⁿ`; its centre of gravity
  is the barycentre `(vol A)⁻¹ • ∫_A x` (uniform density).
* The parabola (c39) is in plane coordinates `ℝ × ℝ`, in arbitrary position: vertex `(v₀, v₁)`, unit vector
  `u = (c, d)` perpendicular to the axis, axis direction `w = (-d, c)`, points `V + s u + k s² w` (`k > 0`).
  A diameter is a line parallel to the axis. A tangent at `T` is a line through `T`, not parallel to the axis,
  meeting the parabola only at `T` (Apollonius' tangent).
* A right-angled conoid (paraboloid of revolution, c40, c44) has vertex `V`, unit axis `e`, parameter `ℓ > 0`:
  the solid is `{p | ‖(p-V) - ⟪p-V,e⟫ e‖² ≤ ℓ ⟪p-V,e⟫}`. A segment cut off by a plane `⟪p, n⟫ = c`
  (`⟪n, e⟫ > 0`) is the solid part with `⟪p, n⟫ ≤ c`. Its vertex `T` is the surface point where the tangent plane
  is parallel to the base (the surface point minimising `⟪·, n⟫`), and its axis is the segment from `T` parallel
  to `e` up to the base: `T + t e` with `⟪T + t e, n⟫ = c`, of length `t`.
-/

open MeasureTheory

namespace OldestOpen.Listed.r3u09

namespace Hb

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Centre of gravity (barycentre) of a region of uniform density. -/
noncomputable def centroid {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
  (volume A).toReal⁻¹ • ∫ x in A, x

/-- A magnitude: bounded, measurable, positive measure. -/
def IsMagnitude {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  MeasurableSet A ∧ Bornology.IsBounded A ∧ 0 < volume A

/-- Point of the parabola with parameter `s`. -/
def par (v₀ v₁ c d k s : ℝ) : ℝ × ℝ := (v₀ + s * c - k * s ^ 2 * d, v₁ + s * d + k * s ^ 2 * c)

/-- Solid right-angled conoid (paraboloid of revolution). -/
def solidParab (V e : E3) (ℓ : ℝ) : Set E3 :=
  {p | ‖(p - V) - (inner ℝ (p - V) e) • e‖ ^ 2 ≤ ℓ * inner ℝ (p - V) e}

/-- Surface of the right-angled conoid. -/
def surfParab (V e : E3) (ℓ : ℝ) : Set E3 :=
  {p | ‖(p - V) - (inner ℝ (p - V) e) • e‖ ^ 2 = ℓ * inner ℝ (p - V) e}

/-- Segment of the conoid cut off by the plane `⟪p, n⟫ = c`. -/
def segParab (V e : E3) (ℓ : ℝ) (n : E3) (c : ℝ) : Set E3 :=
  solidParab V e ℓ ∩ {p | inner ℝ p n ≤ c}

/-- Vertex and axis of a segment: `T` is on the surface, minimises `⟪·, n⟫` there, and `T + t e` lies on the base. -/
def SegAxis (V e : E3) (ℓ : ℝ) (n : E3) (c : ℝ) (T : E3) (t : ℝ) : Prop :=
  T ∈ surfParab V e ℓ ∧ (∀ p ∈ surfParab V e ℓ, inner ℝ T n ≤ inner ℝ p n) ∧ 0 < t ∧
    inner ℝ (T + t • e) n = c

lemma exists_normal (a b : E3) : ∃ n : E3, n ≠ 0 ∧ inner ℝ a n = 0 ∧ inner ℝ b n = 0 := by
  set K : Submodule ℝ E3 := Submodule.span ℝ (Set.range ![a, b])
  have h1 : Module.finrank ℝ K ≤ 2 := (finrank_range_le_card _).trans (by simp)
  have h2 := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h2
  have hK : Kᗮ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at h2; omega
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  exact ⟨n, hn0, K.inner_right_of_mem_orthogonal (Submodule.subset_span ⟨0, rfl⟩) hn,
    K.inner_right_of_mem_orthogonal (Submodule.subset_span ⟨1, rfl⟩) hn⟩

end Hb

open Hb

/-- `archimedes-on-floating-bodies-i-1`: In space, if a set S and a point O are such that for every plane through O there is r>0 with S meeting that plane exactly in the circle of centre O and radius r, then S is a sphere of centre O with some positive radius. -/
def c26 : Prop :=
  ∀ (S : Set E3) (O : E3),
    (∀ n : E3, n ≠ 0 → ∃ r > 0,
      S ∩ {p | inner ℝ (p - O) n = 0} = Metric.sphere O r ∩ {p | inner ℝ (p - O) n = 0}) →
    ∃ r > 0, S = Metric.sphere O r

theorem c26_true : c26 := by
  intro S O h
  obtain ⟨n0, hn0, -, -⟩ := exists_normal 0 0
  obtain ⟨v, hv, hvn, -⟩ := exists_normal n0 n0
  obtain ⟨r0, hr0, hS0⟩ := h n0 hn0
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set x0 : E3 := O + (r0 / ‖v‖) • v
  have hx0O : x0 - O = (r0 / ‖v‖) • v := add_sub_cancel_left _ _
  have hdx0 : dist x0 O = r0 := by
    rw [dist_eq_norm, hx0O, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr0 hvpos),
      div_mul_cancel₀ _ hvpos.ne']
  have hx0 : x0 ∈ S := by
    have : x0 ∈ Metric.sphere O r0 ∩ {p | inner ℝ (p - O) n0 = 0} := by
      refine ⟨hdx0, ?_⟩
      show inner ℝ (x0 - O) n0 = 0
      rw [hx0O, real_inner_smul_left, real_inner_comm, hvn, mul_zero]
    rw [← hS0] at this; exact this.1
  refine ⟨r0, hr0, ?_⟩
  ext y
  obtain ⟨n, hn, hx, hy⟩ := exists_normal (x0 - O) (y - O)
  obtain ⟨r, hr, hS⟩ := h n hn
  have hx0' : x0 ∈ S ∩ {p | inner ℝ (p - O) n = 0} := ⟨hx0, hx⟩
  rw [hS] at hx0'
  have hrr : r = r0 := by rw [← hdx0]; exact hx0'.1.symm
  subst hrr
  constructor
  · intro hyS
    have : y ∈ S ∩ {p | inner ℝ (p - O) n = 0} := ⟨hyS, hy⟩
    rw [hS] at this; exact this.1
  · intro hyr
    have : y ∈ Metric.sphere O r ∩ {p | inner ℝ (p - O) n = 0} := ⟨hyr, hy⟩
    rw [← hS] at this; exact this.1

/-- `archimedes-on-floating-bodies-i-8-lem`: For spheres of centres c1, c2 and radii r1, r2>0 with |r1-r2| < |c1c2| < r1+r2, there are a point m on the line c1c2 and rho>0 such that the intersection of the two spheres is exactly the set of points p with p-m perpendicular to c2-c1 and |pm| = rho (a circle with centre m in the plane through m perpendicular to the line of centres). -/
def c34 : Prop :=
  ∀ (c₁ c₂ : E3) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → dist c₁ c₂ < r₁ + r₂ → |r₁ - r₂| < dist c₁ c₂ →
    ∃ (m : E3) (t ρ : ℝ), m = c₁ + t • (c₂ - c₁) ∧ 0 < ρ ∧
      Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ = {p | inner ℝ (p - m) (c₂ - c₁) = 0 ∧ dist p m = ρ}

theorem c34_true : c34 := by
  intro c₁ c₂ r₁ r₂ hr₁ hr₂ hlt hgt
  set u := c₂ - c₁ with hu
  have hd : dist c₁ c₂ = ‖u‖ := by rw [dist_comm, dist_eq_norm]
  rw [hd] at hlt hgt
  set d := ‖u‖ with hdd
  have hd0 : 0 < d := lt_of_le_of_lt (abs_nonneg _) hgt
  obtain ⟨hg1, hg2⟩ := abs_lt.1 hgt
  set s := (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / 2 with hs
  set t := s / d ^ 2 with ht
  have htd : t * d ^ 2 = s := by rw [ht]; field_simp
  have key : 0 < 4 * r₁ ^ 2 * d ^ 2 - (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) ^ 2 := by
    have e : 4 * r₁ ^ 2 * d ^ 2 - (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) ^ 2 =
        (r₂ - d + r₁) * (r₂ + d - r₁) * (d + r₁ - r₂) * (d + r₁ + r₂) := by ring
    rw [e]
    have : 0 < r₂ - d + r₁ := by linarith
    have : 0 < r₂ + d - r₁ := by linarith
    have : 0 < d + r₁ - r₂ := by linarith
    positivity
  have hX : 0 < r₁ ^ 2 - t ^ 2 * d ^ 2 := by
    have : t ^ 2 * d ^ 2 = s ^ 2 / d ^ 2 := by rw [ht]; field_simp
    rw [this, sub_pos, div_lt_iff₀ (by positivity), hs]
    nlinarith [key]
  refine ⟨c₁ + t • u, t, Real.sqrt (r₁ ^ 2 - t ^ 2 * d ^ 2), rfl, Real.sqrt_pos.2 hX, ?_⟩
  ext p
  set a := p - c₁ with ha
  have hpm : p - (c₁ + t • u) = a - t • u := by rw [ha]; abel
  have hp2 : p - c₂ = a - u := by rw [ha, hu]; abel
  have h1 : ‖a - u‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a u + d ^ 2 := norm_sub_sq_real a u
  have h2 : ‖a - t • u‖ ^ 2 = ‖a‖ ^ 2 - 2 * t * inner ℝ a u + t ^ 2 * d ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have h3 : inner ℝ (a - t • u) u = inner ℝ a u - t * d ^ 2 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_ofPred_eq, dist_eq_norm, hpm, hp2, h3]
  rw [← ha]
  constructor
  · rintro ⟨e1, e2⟩
    have hau : inner ℝ a u = s := by
      rw [hs]; nlinarith [h1, e1, e2]
    refine ⟨by rw [hau, htd]; ring, ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg (a - t • u)), h2, hau, e1, ← htd]; ring_nf
  · rintro ⟨e1, e2⟩
    have hau : inner ℝ a u = s := by linarith
    have e2' : ‖a - t • u‖ ^ 2 = r₁ ^ 2 - t ^ 2 * d ^ 2 := by rw [e2, Real.sq_sqrt hX.le]
    rw [h2, hau, ← htd] at e2'
    have hna : ‖a‖ ^ 2 = r₁ ^ 2 := by linarith
    have hna' : ‖a‖ = r₁ := by nlinarith [norm_nonneg a]
    refine ⟨hna', ?_⟩
    have : ‖a - u‖ ^ 2 = r₂ ^ 2 := by rw [h1, hna, hau, hs]; ring
    nlinarith [norm_nonneg (a - u)]

/-- `archimedes-on-floating-bodies-ii-2-con`: For a parabola in arbitrary position in the plane, if a line through a point P of it, not parallel to the axis, meets the parabola only at P, then the midpoint of any chord parallel to that line lies on the diameter through P (the line through P parallel to the axis). -/
def c39 : Prop :=
  ∀ (v₀ v₁ c d k : ℝ), c ^ 2 + d ^ 2 = 1 → 0 < k →
    ∀ (s₀ s₁ s₂ : ℝ) (v : ℝ × ℝ), s₁ ≠ s₂ →
      v.1 * c + v.2 * d ≠ 0 →
      (∀ s l : ℝ, par v₀ v₁ c d k s = par v₀ v₁ c d k s₀ + l • v → s = s₀) →
      (∃ μ : ℝ, par v₀ v₁ c d k s₂ - par v₀ v₁ c d k s₁ = μ • v) →
      ∃ l : ℝ, ((par v₀ v₁ c d k s₁).1 + (par v₀ v₁ c d k s₂).1) / 2 = (par v₀ v₁ c d k s₀).1 + l * (-d) ∧
        ((par v₀ v₁ c d k s₁).2 + (par v₀ v₁ c d k s₂).2) / 2 = (par v₀ v₁ c d k s₀).2 + l * c

theorem c39_true : c39 := by
  intro v₀ v₁ c d k hcd hk s₀ s₁ s₂ v hs12 hv0 htan ⟨μ, hμ⟩
  obtain ⟨a, ha⟩ : ∃ a, a = v.1 * c + v.2 * d := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -v.1 * d + v.2 * c := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := ha ▸ hv0
  have hv1 : v.1 = a * c - b * d := by rw [ha, hb]; linear_combination (-v.1) * hcd
  have hv2 : v.2 = a * d + b * c := by rw [ha, hb]; linear_combination (-v.2) * hcd
  have hbk : b = 2 * k * s₀ * a := by
    by_contra hne
    have hka : k * a ≠ 0 := mul_ne_zero hk.ne' ha0
    have := htan (b / (k * a) - s₀) ((b / (k * a) - s₀ - s₀) / a) (by
      refine Prod.ext ?_ ?_
      · simp only [par, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [hv1]; field_simp; ring
      · simp only [par, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [hv2]; field_simp; ring)
    have h' : b / (k * a) = 2 * s₀ := by linarith
    rw [div_eq_iff hka] at h'
    exact hne (by linear_combination h')
  have h1 := congrArg Prod.fst hμ
  have h2 := congrArg Prod.snd hμ
  simp only [par, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  have e1 : s₂ - s₁ = μ * a := by
    rw [ha]; linear_combination c * h1 + d * h2 - (s₂ - s₁) * hcd
  have e2 : k * (s₂ ^ 2 - s₁ ^ 2) = μ * b := by
    rw [hb]; linear_combination (-d) * h1 + c * h2 - (k * (s₂ ^ 2 - s₁ ^ 2)) * hcd
  have e3 : k * (s₂ - s₁) * (s₁ + s₂) = k * (s₂ - s₁) * (2 * s₀) := by
    linear_combination e2 + μ * hbk - 2 * k * s₀ * e1
  have hne : k * (s₂ - s₁) ≠ 0 := mul_ne_zero hk.ne' (sub_ne_zero.2 hs12.symm)
  have hsum := mul_left_cancel₀ hne e3
  refine ⟨k * ((s₁ ^ 2 + s₂ ^ 2) / 2 - s₀ ^ 2), ?_, ?_⟩ <;> simp only [par]
  · linear_combination (c / 2) * hsum
  · linear_combination (d / 2) * hsum

/-- `archimedes-on-floating-bodies-ii-2-cg`: For a paraboloid of revolution and any segment cut off by a plane (oblique or not), with vertex T (where the tangent plane is parallel to the base) and axis T to T+t e on the base, the barycentre of the solid segment is T + (2t/3) e. -/
def c40 : Prop :=
  ∀ (V e : E3) (ℓ : ℝ) (n : E3) (c : ℝ) (T : E3) (t : ℝ), ‖e‖ = 1 → 0 < ℓ → 0 < inner ℝ n e →
    SegAxis V e ℓ n c T t → centroid (segParab V e ℓ n c) = T + (2 * t / 3) • e

/-- `archimedes-on-floating-bodies-ii-2-rem`: In any dimension n, if B is a bounded measurable set of positive measure inside another such set A and their centroids differ, the centroid of A minus B lies on the line from B's centroid through A's, beyond A's centroid. -/
def c41 : Prop :=
  ∀ (n : ℕ) (A B : Set (EuclideanSpace ℝ (Fin n))), IsMagnitude A → IsMagnitude B → B ⊆ A →
    centroid B ≠ centroid A →
    ∃ t : ℝ, 0 < t ∧ centroid (A \ B) = centroid A + t • (centroid A - centroid B)

theorem c41_true : c41 := by
  intro n A B ⟨hAm, hAb, hA0⟩ ⟨hBm, hBb, hB0⟩ hBA hne
  obtain ⟨R, hR⟩ : ∃ R, R = A \ B := ⟨_, rfl⟩
  rw [← hR]
  have hAfin : volume A ≠ ⊤ := hAb.measure_lt_top.ne
  have hBfin : volume B ≠ ⊤ := hBb.measure_lt_top.ne
  have hRA : R ⊆ A := hR ▸ Set.diff_subset
  have hRfin : volume R ≠ ⊤ := ((measure_mono hRA).trans_lt hAb.measure_lt_top).ne
  have hRm : MeasurableSet R := hR ▸ hAm.diff hBm
  have hint : ∀ s ⊆ A, IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => x) s volume := fun s hs =>
    (continuous_id.continuousOn.integrableOn_compact hAb.isCompact_closure).mono_set (hs.trans subset_closure)
  have hU : B ∪ R = A := hR ▸ Set.union_diff_cancel hBA
  have hdis : Disjoint B R := hR ▸ Set.disjoint_sdiff_right
  have hI : (∫ x in A, x) = (∫ x in B, x) + ∫ x in R, x := by
    rw [← hU]; exact setIntegral_union hdis hRm (hint B hBA) (hint R hRA)
  have hμ : (volume A).toReal = (volume B).toReal + (volume R).toReal := by
    rw [← hU, measure_union hdis hRm, ENNReal.toReal_add hBfin hRfin]
  have hb : 0 < (volume B).toReal := ENNReal.toReal_pos hB0.ne' hBfin
  have hr : 0 < (volume R).toReal := by
    rcases (ENNReal.toReal_nonneg (a := volume R)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : volume R = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).1 h.symm with h0 | h0
        · exact h0
        · exact absurd h0 hRfin
      have hz : (∫ x in R, x) = 0 := by rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure]
      apply hne
      unfold centroid
      rw [hI, hμ, hz, ← h, add_zero, add_zero]
  refine ⟨(volume B).toReal / (volume R).toReal, div_pos hb hr, ?_⟩
  unfold centroid
  have hIR : (∫ x in R, x) = (∫ x in A, x) - ∫ x in B, x := by rw [hI]; abel
  rw [hIR, hμ]
  generalize (∫ x in A, x) = IA
  generalize (∫ x in B, x) = IB
  generalize (volume B).toReal = b at hb ⊢
  generalize (volume R).toReal = r at hr ⊢
  have : b + r ≠ 0 := by positivity
  match_scalars <;> field_simp <;> ring

/-- `archimedes-on-floating-bodies-ii-4-con`: For a paraboloid of revolution and two segments cut off by any planes, with axes of lengths t1, t2 (from the vertex of each segment, parallel to the axis of the conoid, to its base), vol1/vol2 = t1^2/t2^2. -/
def c44 : Prop :=
  ∀ (V e : E3) (ℓ : ℝ) (n₁ n₂ : E3) (c₁ c₂ : ℝ) (T₁ T₂ : E3) (t₁ t₂ : ℝ), ‖e‖ = 1 → 0 < ℓ →
    0 < inner ℝ n₁ e → 0 < inner ℝ n₂ e →
    SegAxis V e ℓ n₁ c₁ T₁ t₁ → SegAxis V e ℓ n₂ c₂ T₂ t₂ →
    (volume (segParab V e ℓ n₁ c₁)).toReal / (volume (segParab V e ℓ n₂ c₂)).toReal = t₁ ^ 2 / t₂ ^ 2

end OldestOpen.Listed.r3u09
