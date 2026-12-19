import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# r3u42, half b: Theon of Smyrna, Expositio (astronomy), and Adrastus' fragments in Theon

Conventions (not fixed by the rules):
* Plane kinematics (c30, c31, c36) is stated in `ℂ`; `Hb.cis x = e^{ix}`. Uniform circular motion is
  `centre + radius * cis (phase + ω t)`. Following Theon's proofs, the sun's position on an epicycle is
  measured from the radius drawn from the centre of the universe through the epicycle's centre.
* Plane geometry (c38, c49, c50) uses `Pt` from `OldestOpen.Euclid.Basic`.
* Space is `Hb.E3 = EuclideanSpace ℝ (Fin 3)` for volumes and rotations (c40, c41, c43, c44). For c42 space is
  `ℂ × ℝ` (horizontal plane × height) with its product Lebesgue measure, the cylinder standing upright on its base
  circle and the cube's sides parallel to the coordinate axes.
* The celestial sphere (c45-c48) is `{p | (p - c) ⬝ᵥ (p - c) = R ^ 2}` in `Hb.V3 = Fin 3 → ℝ` with the dot product;
  a great circle is its section by a plane through `c` with normal `n`; two great circles are distinct when their
  normals are not parallel (`n ⨯₃ m ≠ 0`). A great circle "bisects" another when they meet in exactly two
  diametrically opposite points `c ± q`.
* Surface area (c41) is the 2-dimensional Hausdorff measure normalised by `π/4`, so that it agrees with area on
  planes (Mathlib's `μH[2]` carries no normalising constant).
-/

namespace OldestOpen.Listed.r3u42

open Real MeasureTheory Metric EuclideanGeometry OldestOpen.Euclid
open scoped RealInnerProductSpace Matrix Pointwise

namespace Hb

/-- The unit complex number at angle `x`. -/
noncomputable def cis (x : ℝ) : ℂ := Complex.exp (↑x * Complex.I)

lemma norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinate 3-space with the dot product. -/
abbrev V3 := Fin 3 → ℝ

/-- `p` lies on the sphere with centre `c` and radius `R`. -/
def OnSphere (c : V3) (R : ℝ) (p : V3) : Prop := (p - c) ⬝ᵥ (p - c) = R ^ 2

/-- `p` lies on the great circle of that sphere whose plane has normal `n`. -/
def OnGC (c : V3) (R : ℝ) (n p : V3) : Prop := OnSphere c R p ∧ (p - c) ⬝ᵥ n = 0

/-- The great circles with normals `n`, `m` meet in exactly two diametrically opposite points,
so each cuts the other in half. -/
def Bisect (c : V3) (R : ℝ) (n m : V3) : Prop :=
  ∃ q : V3, q ≠ 0 ∧ ∀ p, (OnGC c R n p ∧ OnGC c R m p) ↔ (p = c + q ∨ p = c - q)

/-- The great circle with normal `n` touches the two parallels (circles perpendicular to the axis `u`) at heights
`h` and `-h`, each at exactly one point, and lies between them; these parallels are genuine circles. -/
def Touches (c : V3) (R : ℝ) (u n : V3) : Prop :=
  ∃ h : ℝ, 0 < h ∧ h ^ 2 < R ^ 2 * (u ⬝ᵥ u) ∧ (∀ p, OnGC c R n p → |(p - c) ⬝ᵥ u| ≤ h) ∧
    (∃! p, OnGC c R n p ∧ (p - c) ⬝ᵥ u = h) ∧ (∃! p, OnGC c R n p ∧ (p - c) ⬝ᵥ u = -h)

/-- Surface area: the 2-dimensional Hausdorff measure, normalised to agree with area on planes. -/
noncomputable def surfaceArea (S : Set E3) : ℝ := π / 4 * (μH[2] S).toReal

lemma dot_self_nonneg (v : V3) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]

lemma dot_self_pos {v : V3} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  rcases (dot_self_nonneg v).lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hv

lemma dot_comb (a b : ℝ) (x y : V3) :
    (a • x - b • y) ⬝ᵥ (a • x - b • y) = a ^ 2 * (x ⬝ᵥ x) - 2 * a * b * (x ⬝ᵥ y) + b ^ 2 * (y ⬝ᵥ y) := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm y x]; ring

lemma gc_bisect (c n m : V3) (R : ℝ) (hR : 0 < R) (hw : n ⨯₃ m ≠ 0) : Bisect c R n m := by
  set w := n ⨯₃ m with hwdef
  have hW : 0 < w ⬝ᵥ w := dot_self_pos hw
  have hσ : 0 < Real.sqrt (w ⬝ᵥ w) := Real.sqrt_pos.mpr hW
  have hsq : Real.sqrt (w ⬝ᵥ w) ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hW.le
  set s := R / Real.sqrt (w ⬝ᵥ w) with hsdef
  have hs2 : s * (s * (w ⬝ᵥ w)) = R ^ 2 := by
    rw [← hsq, hsdef]; field_simp
  have hsne : s ≠ 0 := div_ne_zero hR.ne' hσ.ne'
  have hwn : w ⬝ᵥ n = 0 := by rw [dotProduct_comm]; exact dot_self_cross n m
  have hwm : w ⬝ᵥ m = 0 := by rw [dotProduct_comm]; exact dot_cross_self n m
  have e1 : (s • w) ⬝ᵥ (s • w) = R ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; exact hs2
  have e2 : (s • w) ⬝ᵥ n = 0 := by rw [smul_dotProduct, hwn, smul_zero]
  have e3 : (s • w) ⬝ᵥ m = 0 := by rw [smul_dotProduct, hwm, smul_zero]
  refine ⟨s • w, smul_ne_zero hsne hw, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨hp, hpn⟩, -, hpm⟩
    have hx : (p - c) ⨯₃ w = 0 := by
      rw [hwdef, cross_cross_eq_smul_sub_smul', hpm, dotProduct_comm n, hpn]; simp
    have hk : (w ⬝ᵥ w) • (p - c) = ((p - c) ⬝ᵥ w) • w := by
      have := cross_cross_eq_smul_sub_smul' w (p - c) w
      rw [hx, map_zero] at this
      exact sub_eq_zero.mp this.symm
    have hvk : p - c = ((w ⬝ᵥ w)⁻¹ * ((p - c) ⬝ᵥ w)) • w := by
      rw [← smul_smul, ← hk, smul_smul, inv_mul_cancel₀ hW.ne', one_smul]
    set k := (w ⬝ᵥ w)⁻¹ * ((p - c) ⬝ᵥ w)
    unfold OnSphere at hp
    rw [hvk, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hp
    have hk2 : k ^ 2 = s ^ 2 := by
      have : k ^ 2 * (w ⬝ᵥ w) = s ^ 2 * (w ⬝ᵥ w) := by linear_combination hp - hs2
      exact mul_right_cancel₀ hW.ne' this
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hk2 with h | h
    · left; rw [← h]; exact (sub_eq_iff_eq_add'.mp hvk)
    · right; rw [sub_eq_add_neg, ← neg_smul, ← h]; exact (sub_eq_iff_eq_add'.mp hvk)
  · rintro (rfl | rfl)
    · simp only [OnGC, OnSphere, add_sub_cancel_left]; exact ⟨⟨e1, e2⟩, e1, e3⟩
    · simp only [OnGC, OnSphere, sub_sub_cancel_left, neg_dotProduct, dotProduct_neg, neg_neg, e1, e2, e3,
        neg_zero]
      exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩

lemma touches (c u n : V3) (R : ℝ) (hR : 0 < R) (hnu : n ⨯₃ u ≠ 0) (hd : n ⬝ᵥ u ≠ 0) :
    Touches c R u n := by
  have hLag : (n ⨯₃ u) ⬝ᵥ (n ⨯₃ u) = (n ⬝ᵥ n) * (u ⬝ᵥ u) - (n ⬝ᵥ u) * (u ⬝ᵥ n) := cross_dot_cross n u n u
  have hpos := dot_self_pos hnu
  rw [dotProduct_comm u n] at hLag
  have hN0 := dot_self_nonneg n
  have hU0 := dot_self_nonneg u
  have hN : 0 < n ⬝ᵥ n := by
    rcases hN0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hLag; nlinarith [sq_nonneg (n ⬝ᵥ u)]
  set N := n ⬝ᵥ n
  set U := u ⬝ᵥ u
  set D := n ⬝ᵥ u
  set u' := u - (D / N) • n with hu'
  have hu'n : u' ⬝ᵥ n = 0 := by
    rw [hu', sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm u n]
    field_simp; ring
  have hLdef : u' ⬝ᵥ u' = U - D ^ 2 / N := by
    have := dot_comb 1 (D / N) u n
    simp only [one_smul, one_pow, one_mul] at this
    rw [hu', this, dotProduct_comm u n]; field_simp; ring
  set L := u' ⬝ᵥ u'
  have hLpos : 0 < L := by
    rw [hLdef]
    have : D ^ 2 / N < U := by rw [div_lt_iff₀ hN]; nlinarith
    linarith
  have hLlt : L < U := by
    rw [hLdef]; have : 0 < D ^ 2 / N := div_pos (by positivity) hN
    linarith
  have conv : ∀ v : V3, v ⬝ᵥ n = 0 → v ⬝ᵥ u = v ⬝ᵥ u' := by
    intro v hv
    rw [hu', dotProduct_sub, dotProduct_smul, hv, smul_zero, sub_zero]
  set σ := Real.sqrt L
  have hσ : 0 < σ := Real.sqrt_pos.mpr hLpos
  have hσ2 : σ ^ 2 = L := Real.sq_sqrt hLpos.le
  -- the touching point in direction `w`
  have key : ∀ w : V3, w ⬝ᵥ w = L → w ⬝ᵥ n = 0 → ∃! p, OnGC c R n p ∧ (p - c) ⬝ᵥ w = R * σ := by
    intro w hww hwn
    refine ⟨c + (R / σ) • w, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [OnSphere, add_sub_cancel_left, smul_dotProduct, dotProduct_smul, smul_eq_mul, hww]
      rw [← hσ2]; field_simp
    · simp only [add_sub_cancel_left, smul_dotProduct, hwn, smul_zero]
    · simp only [add_sub_cancel_left, smul_dotProduct, hww, smul_eq_mul]
      rw [← hσ2]; field_simp
    · rintro p ⟨⟨hp, hpn⟩, hpw⟩
      unfold OnSphere at hp
      have h0 := dot_comb σ R (p - c) w
      rw [hp, hpw, hww, ← hσ2] at h0
      have h1 : (σ • (p - c) - R • w) ⬝ᵥ (σ • (p - c) - R • w) = 0 := by rw [h0]; ring
      have h2 := sub_eq_zero.mp (dotProduct_self_eq_zero.mp h1)
      have h3 : p - c = (R / σ) • w := by
        rw [div_eq_inv_mul, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
      exact sub_eq_iff_eq_add'.mp h3
  refine ⟨R * σ, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, hσ2]; exact mul_lt_mul_of_pos_left hLlt (by positivity)
  · rintro p ⟨hp, hpn⟩
    unfold OnSphere at hp
    rw [conv _ hpn]
    set x := (p - c) ⬝ᵥ u'
    have h0 := dot_comb L x (p - c) u'
    rw [hp] at h0
    have h1 := dot_self_nonneg (L • (p - c) - x • u')
    rw [h0] at h1
    have h2 : x ^ 2 ≤ (R * σ) ^ 2 := by
      rw [mul_pow, hσ2]
      have : 0 ≤ L * (L * R ^ 2 - x ^ 2) := by nlinarith
      nlinarith [(mul_nonneg_iff_of_pos_left hLpos).mp this]
    exact abs_le_of_sq_le_sq' h2 (by positivity) |> fun h => abs_le.mpr h
  · obtain ⟨p0, hp0, hu⟩ := key u' rfl hu'n
    refine ⟨p0, ⟨hp0.1, by rw [conv _ hp0.1.2]; exact hp0.2⟩, fun p hp => hu p ⟨hp.1, ?_⟩⟩
    rw [← conv _ hp.1.2]; exact hp.2
  · have hww : (-u') ⬝ᵥ (-u') = L := by rw [neg_dotProduct, dotProduct_neg, neg_neg]
    have hwn : (-u') ⬝ᵥ n = 0 := by rw [neg_dotProduct, hu'n, neg_zero]
    obtain ⟨p0, hp0, hu⟩ := key (-u') hww hwn
    refine ⟨p0, ⟨hp0.1, ?_⟩, fun p hp => hu p ⟨hp.1, ?_⟩⟩
    · rw [conv _ hp0.1.2]; have := hp0.2; rw [dotProduct_neg] at this; linarith
    · rw [dotProduct_neg, ← conv _ hp.1.2, hp.2, neg_neg]

lemma far_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (o c : E) (s : ℝ) (hs : 0 < s)
    (hd : 0 < dist o c) :
    IsGreatest ((dist o ·) '' sphere c s) (dist o c + s) ∧
      IsLeast ((dist o ·) '' sphere c s) |dist o c - s| := by
  set D := dist o c
  have hD : ‖c - o‖ = D := by rw [← dist_eq_norm, dist_comm]
  refine ⟨⟨⟨c + (s / D) • (c - o), ?_, ?_⟩, ?_⟩, ⟨⟨c - (s / D) • (c - o), ?_, ?_⟩, ?_⟩⟩
  · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, hD, Real.norm_eq_abs,
      abs_of_pos (div_pos hs hd)]; field_simp
  · show dist o _ = _
    rw [dist_comm, dist_eq_norm, show c + (s / D) • (c - o) - o = (1 + s / D) • (c - o) by
      rw [add_smul, one_smul]; abel, norm_smul, hD, Real.norm_eq_abs,
      abs_of_pos (by positivity)]; field_simp
  · rintro _ ⟨p, hp, rfl⟩
    rw [Metric.mem_sphere] at hp
    show dist o p ≤ D + s
    have := dist_triangle o c p
    rw [dist_comm c p, hp] at this; exact this
  · rw [Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hD, Real.norm_eq_abs,
      abs_of_pos (div_pos hs hd)]; field_simp
  · show dist o _ = _
    rw [dist_comm, dist_eq_norm, show c - (s / D) • (c - o) - o = (1 - s / D) • (c - o) by
      rw [sub_smul, one_smul]; abel, norm_smul, hD, Real.norm_eq_abs]
    rw [show D - s = (1 - s / D) * D by field_simp, abs_mul, abs_of_pos hd]
  · rintro _ ⟨p, hp, rfl⟩
    rw [Metric.mem_sphere] at hp
    show |D - s| ≤ dist o p
    have := abs_dist_sub_le o p c
    rw [hp] at this; exact this

lemma far_of_perp (k b x : Pt) (h0 : inner ℝ (k - b) (b - x) = 0) (hne : b ≠ x) : dist k b < dist k x := by
  rw [dist_eq_norm, dist_eq_norm]
  have e : k - x = (k - b) + (b - x) := by abel
  have h := norm_add_sq_real (k - b) (b - x)
  rw [← e, h0] at h
  have hp : 0 < ‖b - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith [norm_nonneg (k - b), norm_nonneg (k - x)]

lemma vol_ratio_smul (K : Set E3) (h0 : 0 < volume K) (h1 : volume K ≠ ⊤) (a b : ℝ) (ha : 0 < a)
    (hb : 0 < b) : (volume (a • K)).toReal / (volume (b • K)).toReal = (a / b) ^ 3 := by
  have hK : 0 < (volume K).toReal := ENNReal.toReal_pos h0.ne' h1
  rw [Measure.addHaar_smul, Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (by positivity), abs_of_pos (by positivity)]
  field_simp

lemma vol_ball (x : E3) (r : ℝ) (hr : 0 ≤ r) :
    (volume (ball x r)).toReal = r ^ 3 * (volume (ball (0 : E3) 1)).toReal := by
  rw [Measure.addHaar_ball _ _ hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

lemma vol_ball_one_pos : 0 < (volume (ball (0 : E3) 1)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

end Hb

open Hb

/-! ## Theon of Smyrna, Expositio, astronomy -/

/-- theon-of-smyrna-expositio-e33 (p. 166-170 H.). Adrastus: "with the centre `μ` moving uniformly on the
concentric circle `μονξ`, contrary to the universe, and carrying the epicycle with it, the sun, traversing the
epicycle `εκηζ` uniformly in equal time, in the same direction as the universe, will also describe the eccentric
equal to the concentric `μονξ`." -/
def c30 : Prop :=
  ∀ (θ : ℂ) (ρ r ω φ₀ ψ₀ : ℝ), 0 < r → r < ρ → ω ≠ 0 →
    ∃ K : ℂ, dist K θ = r ∧
      Set.range (fun t : ℝ => θ + ρ * cis (φ₀ + ω * t) + r * cis ((φ₀ + ω * t) + (ψ₀ - ω * t))) =
        sphere K ρ

theorem c30_true : c30 := by
  intro θ ρ r ω φ₀ ψ₀ hr _ hω
  refine ⟨θ + r * cis (φ₀ + ψ₀), ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_cis, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, mul_one]
  · ext z
    simp only [Set.mem_range, Metric.mem_sphere]
    have hS : ∀ t : ℝ, θ + ρ * cis (φ₀ + ω * t) + r * cis ((φ₀ + ω * t) + (ψ₀ - ω * t)) =
        (θ + r * cis (φ₀ + ψ₀)) + ρ * cis (φ₀ + ω * t) := by
      intro t; rw [show (φ₀ + ω * t) + (ψ₀ - ω * t) = φ₀ + ψ₀ by ring]; ring
    simp only [hS]
    constructor
    · rintro ⟨t, rfl⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_cis, Complex.norm_real, Real.norm_eq_abs,
        mul_one, abs_of_pos (by linarith)]
    · intro hz
      rw [dist_eq_norm] at hz
      refine ⟨(Complex.arg (z - (θ + r * cis (φ₀ + ψ₀))) - φ₀) / ω, ?_⟩
      rw [show φ₀ + ω * ((Complex.arg (z - (θ + r * cis (φ₀ + ψ₀))) - φ₀) / ω) =
        Complex.arg (z - (θ + r * cis (φ₀ + ψ₀))) by field_simp; ring]
      have hc : ∀ w : ℂ, (‖w‖ : ℂ) * cis (Complex.arg w) = w := fun w => by
        unfold cis; exact Complex.norm_mul_exp_arg_mul_I w
      rw [← hz, hc]; ring

/-- theon-of-smyrna-expositio-e34 (p. 171-172 H.). "The sun moving uniformly on the eccentric `ελυξ` will describe
by accident also the epicycle `εζηκ`, carried uniformly on the concentric `μονξ` and in equal time with the sun"
(the concentric drawn about `θ` with radius equal to the eccentric's, the epicycle's radius equal to the distance
between the centres). -/
def c31 : Prop :=
  ∀ (θ η : ℂ) (ρ ω φ₀ : ℝ), 0 < ρ → η ≠ θ → dist η θ < ρ → ω ≠ 0 →
    ∃ φ₁ ψ₁ : ℝ, ∀ t : ℝ, η + ρ * cis (φ₀ + ω * t) =
      θ + ρ * cis (φ₁ + ω * t) + (dist η θ : ℂ) * cis ((φ₁ + ω * t) + (ψ₁ - ω * t))

theorem c31_true : c31 := by
  intro θ η ρ ω φ₀ _ _ _ _
  refine ⟨φ₀, Complex.arg (η - θ) - φ₀, fun t => ?_⟩
  rw [show (φ₀ + ω * t) + (Complex.arg (η - θ) - φ₀ - ω * t) = Complex.arg (η - θ) by ring]
  unfold cis
  rw [dist_eq_norm, Complex.norm_mul_exp_arg_mul_I]; ring

/-- theon-of-smyrna-expositio-e40 (p. 181-184 H.). The planet fixed on a solid sphere turning uniformly about its own
axis, carried by the hollow sphere about the centre of the universe in the same time, describes an epicycle and,
by accident, the eccentric equal to the concentric: the mathematics is that of e33 (`c30`). -/
def c33 : Prop := c30

theorem c33_true : c33 := c30_true

/-- theon-of-smyrna-expositio-e44 (p. 190-191 H.). Seen from the centre `0`, a body moving on an epicycle (centre
`d`, radius `r`, the eye outside it) seems to advance on the far arc, to go back on the near arc, and to stand still
at the points where the tangents from the eye touch the epicycle (`‖P‖² = d² - r²`). Apparent position = `arg`. -/
def c35 : Prop :=
  ∀ d r : ℝ, 0 < r → r < d → ∀ t : ℝ,
    let P : ℝ → ℂ := fun s => (d : ℂ) + (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)
    let f : ℝ → ℝ := fun s => Complex.arg (P s)
    (d ^ 2 - r ^ 2 < ‖P t‖ ^ 2 → 0 < deriv f t) ∧ (‖P t‖ ^ 2 < d ^ 2 - r ^ 2 → deriv f t < 0) ∧
    (‖P t‖ ^ 2 = d ^ 2 - r ^ 2 → deriv f t = 0)

theorem c35_true : c35 := by
  intro d r hr hrd t
  dsimp only
  set P : ℝ → ℂ := fun s => (d : ℂ) + (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I) with hP
  have hre : ∀ s, (P s).re = d + r * Real.cos s := fun s => by
    simp [P, Complex.exp_ofReal_mul_I_re]
  have him : ∀ s, (P s).im = r * Real.sin s := fun s => by
    simp [P, Complex.exp_ofReal_mul_I_im]
  have hpos : ∀ s, 0 < (P s).re := fun s => by
    rw [hre]; nlinarith [Real.neg_one_le_cos s]
  have hd : ∀ s : ℝ, HasDerivAt P ((r : ℂ) * (Complex.exp ((s : ℂ) * Complex.I) * Complex.I)) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) (1 * Complex.I) s :=
      ((hasDerivAt_id s).ofReal_comp).mul_const Complex.I
    have h2 := (h1.cexp).const_mul (r : ℂ)
    simpa [P, one_mul] using h2.const_add (d : ℂ)
  have hlog := (hd t).clog_real (Or.inl (hpos t))
  have him' := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog)
  have hf : deriv (fun s => Complex.arg (P s)) t =
      (((r : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)) / P t).im := by
    have := him'.deriv
    simp only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] at this
    exact this
  have hN : ‖P t‖ ^ 2 = (d + r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hNpos : 0 < ‖P t‖ ^ 2 := by
    have := hpos t
    rw [hN, ← hre]; positivity
  have hval : deriv (fun s => Complex.arg (P s)) t = (‖P t‖ ^ 2 - (d ^ 2 - r ^ 2)) / (2 * ‖P t‖ ^ 2) := by
    rw [hf, Complex.div_im, ← Complex.sq_norm]
    have e1 : ((r : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)).im = r * Real.cos t := by
      simp [Complex.exp_ofReal_mul_I_re]
    have e2 : ((r : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)).re = - (r * Real.sin t) := by
      simp [Complex.exp_ofReal_mul_I_im]
    have hs := Real.sin_sq_add_cos_sq t
    have hNp : 0 < (d + r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 := hN ▸ hNpos
    rw [e1, e2, hre, him, hN, div_sub_div_same, div_eq_div_iff hNp.ne' (by positivity)]
    linear_combination ((d + r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2) * r ^ 2 * hs
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [hval]
  · apply div_pos <;> linarith
  · apply div_neg_of_neg_of_pos <;> linarith
  · rw [h]; simp

/-- Greatest and least distance from `θ` of the points of the circle with centre `X` and radius `a`, both attained. -/
private def Extremes (θ X : Pt) (a gr le : ℝ) : Prop :=
  (∀ P : Pt, dist P X = a → le ≤ dist θ P ∧ dist θ P ≤ gr) ∧
  (∃ P : Pt, dist P X = a ∧ dist θ P = gr) ∧ (∃ P : Pt, dist P X = a ∧ dist θ P = le)

private lemma ext_of (θ X : Pt) (a : ℝ) (ha : 0 < a) (hd : 0 < dist θ X) :
    Extremes θ X a (dist θ X + a) |dist θ X - a| := by
  obtain ⟨⟨⟨P, hP, e1⟩, u1⟩, ⟨⟨Q, hQ, e2⟩, u2⟩⟩ := far_near θ X a ha hd
  exact ⟨fun Y hY => ⟨u2 ⟨Y, hY, rfl⟩, u1 ⟨Y, hY, rfl⟩⟩, ⟨P, hP, e1⟩, ⟨Q, hQ, e2⟩⟩

private lemma pt_aux (A B : Pt) (α β : ℝ) : ∃ Q : Pt,
    dist Q A ^ 2 = (α ^ 2 + β ^ 2) * dist A B ^ 2 ∧ dist Q B ^ 2 = ((1 - α) ^ 2 + β ^ 2) * dist A B ^ 2 := by
  refine ⟨!₂[A 0 + α * (B 0 - A 0) - β * (B 1 - A 1), A 1 + α * (B 1 - A 1) + β * (B 0 - A 0)], ?_, ?_⟩ <;>
    rw [BookI.Prop43to46Aux.dist_sq2, BookI.Prop43to46Aux.dist_sq2] <;> simp <;> ring

/-- theon-of-smyrna-expositio-e45 (p. 191-192 H.). "On the epicycle hypothesis, taking the greatest distance `θε`
and the least `θν` and bisecting their difference `εν` at `μ`, `θμ` is the mean distance ... the star on the
epicycle will be at greatest distance at `ε`, least at `ν`, and at the mean at each of `ζ`, `η` where the epicycle
is cut by the concentric ... On the eccentric hypothesis, with eccentric `ελυξ` about `κ` and the concentric
`μλνξ` about `θ` equal to it, the planet will be farthest at `ε`, nearest at `υ`, at the mean at the
intersections `λ`, `ξ` with the concentric; and on either hypothesis the same greatest, least and mean
distances result." Concentric radius `R`, epicycle radius `r` = distance `θK` between the centres. -/
def c36 : Prop :=
  ∀ (θ M K : Pt) (R r : ℝ), 0 < r → r < R → dist θ M = R → dist θ K = r →
    Extremes θ M r (R + r) (R - r) ∧ Extremes θ K R (R + r) (R - r) ∧
    (∃ P : Pt, dist P M = r ∧ dist θ P = ((R + r) + (R - r)) / 2) ∧
    (∀ P : Pt, dist P M = r → dist θ P = R → dist θ P = ((R + r) + (R - r)) / 2) ∧
    (∃ P : Pt, dist P K = R ∧ dist θ P = ((R + r) + (R - r)) / 2) ∧
    (∀ P : Pt, dist P K = R → dist θ P = R → dist θ P = ((R + r) + (R - r)) / 2)

theorem c36_true : c36 := by
  intro θ M K R r hr hrR hM hK
  have hR : 0 < R := by linarith
  have h1 := ext_of θ M r hr (by rw [hM]; exact hR)
  have h2 := ext_of θ K R hR (by rw [hK]; exact hr)
  rw [hM, abs_of_pos (by linarith)] at h1
  rw [hK, abs_sub_comm, abs_of_pos (by linarith), add_comm] at h2
  have emid : ((R + r) + (R - r)) / 2 = R := by ring
  refine ⟨h1, h2, ?_, fun P _ h => by rw [h, emid], ?_, fun P _ h => by rw [h, emid]⟩
  · -- the epicycle meets the concentric
    set α := 1 - r ^ 2 / (2 * R ^ 2)
    have hα : α ^ 2 ≤ 1 := by
      have : 0 < r ^ 2 / (2 * R ^ 2) := by positivity
      have : r ^ 2 / (2 * R ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      nlinarith
    obtain ⟨Q, hQ1, hQ2⟩ := pt_aux θ M α (Real.sqrt (1 - α ^ 2))
    rw [Real.sq_sqrt (by linarith), hM] at hQ1 hQ2
    refine ⟨Q, ?_, ?_⟩
    · apply (sq_eq_sq₀ dist_nonneg hr.le).1
      rw [hQ2, show α = 1 - r ^ 2 / (2 * R ^ 2) from rfl]; field_simp; ring
    · rw [emid, dist_comm]
      apply (sq_eq_sq₀ dist_nonneg hR.le).1
      rw [hQ1]; ring
  · -- the eccentric meets the concentric
    obtain ⟨Q, hQ1, hQ2⟩ := pt_aux θ K (1 / 2) (Real.sqrt (R ^ 2 / r ^ 2 - 1 / 4))
    have hq : 0 ≤ R ^ 2 / r ^ 2 - 1 / 4 := by
      rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith
    rw [Real.sq_sqrt hq, hK] at hQ1 hQ2
    refine ⟨Q, ?_, ?_⟩
    · apply (sq_eq_sq₀ dist_nonneg hR.le).1
      rw [hQ2]; field_simp; ring
    · rw [emid, dist_comm]
      apply (sq_eq_sq₀ dist_nonneg hR.le).1
      rw [hQ1]; field_simp; ring

/-- Shadow (umbra) of the opaque ball `(O, r)` lit by the ball `(L, R)`: the points outside the opaque ball hidden
by it from every point of the light. -/
private def shadow (L : E3) (R : ℝ) (O : E3) (r : ℝ) : Set E3 :=
  {P | P ∉ closedBall O r ∧ ∀ X ∈ closedBall L R, ∃ Y ∈ segment ℝ X P, Y ∈ closedBall O r}

/-- theon-of-smyrna-expositio-e48 (p. 195-197 H.). "When the illuminating and the shadow-casting bodies are equal,
both spherical, the shadow is cylindrical and falls to infinity ... if the illuminating one is smaller ... the
shadow is basket-shaped, likewise falling to infinity ... if the illuminating one is greater ... the shadow is
cone-shaped and finite." Equal: the shadow is unbounded and lies within the cylinder of radius `r` about the line of
centres; smaller light: unbounded and widening without limit; greater light: a bounded set. -/
def c37 : Prop :=
  ∀ (L O : E3) (R r : ℝ), 0 < R → 0 < r → R + r < dist L O →
    (R = r → (shadow L R O r).Nonempty ∧ ¬ Bornology.IsBounded (shadow L R O r) ∧
      ∀ P ∈ shadow L R O r, infDist P (line[ℝ, L, O] : Set E3) ≤ r) ∧
    (R < r → ¬ Bornology.IsBounded (shadow L R O r) ∧
      ∀ M : ℝ, ∃ P ∈ shadow L R O r, M < infDist P (line[ℝ, L, O] : Set E3)) ∧
    (r < R → (shadow L R O r).Nonempty ∧ Bornology.IsBounded (shadow L R O r))

/-! ## Adrastus, in Theon, Expositio -/

/-- adrastus-of-aphrodisias-mathematical-fragments-a06 (Theon p. 123-124 H.). "If we suppose the surface of the
water straight and plane, as `αβγ`, and from the centre of the earth `κ` draw the perpendicular `κβ` to the
middle, and join the straight lines `κα`, `κγ` to the ends of the surface, it is clear that each of `κα`, `κγ` is
greater than `κβ`." -/
def c38 : Prop :=
  ∀ a g k : Pt, a ≠ g → k ≠ midpoint ℝ a g → inner ℝ (k - midpoint ℝ a g) (g - a) = 0 →
    dist k a > dist k (midpoint ℝ a g) ∧ dist k g > dist k (midpoint ℝ a g)

theorem c38_true : c38 := by
  intro a g k hag _ hperp
  have hl : midpoint ℝ a g - a = (⅟2 : ℝ) • (g - a) := by
    simp
  have hr : midpoint ℝ a g - g = (⅟2 : ℝ) • (a - g) := by
    simp
  refine ⟨far_of_perp _ _ _ ?_ ?_, far_of_perp _ _ _ ?_ ?_⟩
  · rw [hl, real_inner_smul_right, hperp, mul_zero]
  · intro h
    rw [h, sub_self] at hl
    rcases smul_eq_zero.mp hl.symm with h' | h'
    · norm_num at h'
    · exact hag (sub_eq_zero.mp h').symm
  · rw [hr, real_inner_smul_right, show a - g = -(g - a) by abel, inner_neg_right, hperp, neg_zero,
      mul_zero]
  · intro h
    rw [h, sub_self] at hr
    rcases smul_eq_zero.mp hr.symm with h' | h'
    · norm_num at h'
    · exact hag (sub_eq_zero.mp h')

/-- adrastus-of-aphrodisias-mathematical-fragments-a08 (Theon p. 124 H.). "Archimedes shows the circumference of
the circle, stretched out into a straight line, to be three times the diameter and greater by about the seventh
part of it." Read as Archimedes' theorem (Measurement of a Circle 3): the circumference `π d` exceeds three
diameters, by less than a seventh of the diameter. -/
def c39 : Prop := ∀ d : ℝ, 0 < d → 3 * d < π * d ∧ π * d < 3 * d + d / 7

theorem c39_true : c39 := by
  intro d hd
  have h1 := Real.pi_gt_three
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-- adrastus-of-aphrodisias-mathematical-fragments-a14 (Theon p. 125 H.). "The highest mountain was shown to be
about the eight-thousandth part of the earth's diameter [10 stadia of about 80182]; so the fortieth part of the
diameter of a millet grain will have a greater ratio to the foot-diameter of the sphere [a foot is 16 digits, a
digit 12 grain-diameters]. And therefore the solid constructed on the fortieth part of the grain-diameter will have
to the similar solid on the foot-diameter a greater ratio than the solid on the 10-stadia perpendicular to the
similar solid on the earth's diameter." Similar solids are homothetic copies `a • K` of one shape `K`. -/
def c40 : Prop :=
  ∀ (K K' : Set E3), 0 < volume K → volume K ≠ ⊤ → 0 < volume K' → volume K' ≠ ⊤ → ∀ g : ℝ, 0 < g →
    (g / 40) / (16 * 12 * g) > 10 / 80182 ∧
    (volume ((g / 40) • K)).toReal / (volume ((16 * 12 * g) • K)).toReal >
      (volume ((10 : ℝ) • K')).toReal / (volume ((80182 : ℝ) • K')).toReal

theorem c40_true : c40 := by
  intro K K' h0 h1 h0' h1' g hg
  have e : (g / 40) / (16 * 12 * g) = 1 / 7680 := by field_simp; ring
  rw [vol_ratio_smul K h0 h1 _ _ (by positivity) (by positivity),
    vol_ratio_smul K' h0' h1' _ _ (by norm_num) (by norm_num), e]
  refine ⟨by norm_num, ?_⟩
  exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)

/-- adrastus-of-aphrodisias-mathematical-fragments-a18 (Theon p. 126 H.). "It is shown that the rectangle
contained by the diameter and the circumference of the circle unrolled into a straight line is four times the area
of the fourth part of the sphere, which is equal to the area of the circle." -/
def c41 : Prop :=
  ∀ (x : E3) (o : Pt) (r : ℝ), 0 < r →
    (2 * r) * (π * (2 * r)) = 4 * (surfaceArea (sphere x r) / 4) ∧
      surfaceArea (sphere x r) / 4 = area (closedBall o r)

/-- adrastus-of-aphrodisias-mathematical-fragments-a20 (Theon p. 126-127 H.). "So the cube on the diameter has to
the cylinder on the circle the ratio of 14 to 11; and Archimedes shows the cylinder on the circle is one and a half
times the sphere in it; so where the cube on the diameter of the circle is 14, the cylinder is 11 and the sphere
7 1/3." -/
def c42 : Prop :=
  ∀ (c : ℂ) (a x y r : ℝ), 0 < r →
    11 * (volume {p : ℂ × ℝ | p.1.re ∈ Set.Icc x (x + 2 * r) ∧ p.1.im ∈ Set.Icc y (y + 2 * r) ∧
        p.2 ∈ Set.Icc a (a + 2 * r)}).toReal =
      14 * (volume (closedBall c r ×ˢ Set.Icc a (a + 2 * r))).toReal ∧
    2 * (volume (closedBall c r ×ˢ Set.Icc a (a + 2 * r))).toReal =
      3 * (volume {p : ℂ × ℝ | ‖p.1 - c‖ ^ 2 + (p.2 - (a + r)) ^ 2 ≤ r ^ 2}).toReal

theorem c42_false : ¬ c42 := by
  intro h
  have h1 := (h 0 0 0 0 1 one_pos).1
  have hcube : {p : ℂ × ℝ | p.1.re ∈ Set.Icc (0:ℝ) (0 + 2 * 1) ∧ p.1.im ∈ Set.Icc (0:ℝ) (0 + 2 * 1) ∧
      p.2 ∈ Set.Icc (0:ℝ) (0 + 2 * 1)} =
      (Complex.measurableEquivRealProd ⁻¹' (Set.Icc (0:ℝ) 2 ×ˢ Set.Icc (0:ℝ) 2)) ×ˢ Set.Icc (0:ℝ) 2 := by
    ext p; simp [Complex.measurableEquivRealProd]; tauto
  have hsq : volume (Complex.measurableEquivRealProd ⁻¹' (Set.Icc (0:ℝ) 2 ×ˢ Set.Icc (0:ℝ) 2)) =
      volume (Set.Icc (0:ℝ) 2 ×ˢ Set.Icc (0:ℝ) 2) :=
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
  rw [hcube, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, hsq, Measure.volume_eq_prod,
    Measure.prod_prod, Complex.volume_closedBall] at h1
  simp only [Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2 - 0),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 0 + 2 * 1 - 0), ENNReal.toReal_pow,
    ENNReal.toReal_ofReal zero_le_one, ENNReal.coe_toReal, NNReal.coe_real_pi] at h1
  norm_num at h1
  have := Real.pi_lt_d4
  nlinarith

/-- adrastus-of-aphrodisias-mathematical-fragments-a22 (Theon p. 127 H.). "Therefore the spherical mountain having
a perpendicular of ten stadia has to the whole earth a much smaller ratio than the 64000th part of the millet
grain to the sphere on the foot-diameter." (Mountain: sphere of diameter 10 stadia; earth: sphere of diameter
80182 stadia; grain: sphere of diameter `g`; foot = 16 digits of 12 grain-diameters.) -/
def c43 : Prop :=
  ∀ (x y z w : E3) (g : ℝ), 0 < g →
    (volume (ball x (10 / 2))).toReal / (volume (ball y (80182 / 2))).toReal <
      ((1 / 64000) * (volume (ball z (g / 2))).toReal) / (volume (ball w (16 * 12 * g / 2))).toReal

theorem c43_true : c43 := by
  intro x y z w g hg
  have hV := vol_ball_one_pos
  rw [vol_ball x _ (by norm_num), vol_ball y _ (by norm_num), vol_ball z _ (by positivity),
    vol_ball w _ (by positivity)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hg3 : 0 < g ^ 3 := by positivity
  have hV2 : 0 < (volume (ball (0 : E3) 1)).toReal ^ 2 := by positivity
  nlinarith [mul_pos hg3 hV2]

/-- adrastus-of-aphrodisias-mathematical-fragments-a26 (Theon p. 129 H.). "As the heavenly sphere is carried about
its own poles, which stay fixed, and the axis joining them, all the stars carried with it, and simply all points of
the heaven, describe parallel circles, that is, equidistant from one another and at right angles to the axis,
being described about the poles of the universe." Every position of a point under a motion fixing the poles `A`,
`B` lies in the plane through it perpendicular to the axis and at its distance from the pole `A`, i.e. on the
circle of that plane centred on the axis. -/
def c44 : Prop :=
  ∀ (A B : E3), A ≠ B → ∀ f : ℝ → E3 → E3, (∀ t, Isometry (f t)) → (∀ t, f t A = A) → (∀ t, f t B = B) →
    ∀ (p : E3) (t : ℝ), inner ℝ (f t p - p) (B - A) = 0 ∧ dist (f t p) A = dist p A

theorem c44_true : c44 := by
  intro A B _ f hiso hA hB p t
  have h1 : dist (f t p) A = dist p A := by
    have := (hiso t).dist_eq p A; rwa [hA t] at this
  have h2 : dist (f t p) B = dist p B := by
    have := (hiso t).dist_eq p B; rwa [hB t] at this
  refine ⟨?_, h1⟩
  rw [dist_eq_norm, dist_eq_norm] at h1 h2
  have key : ∀ x : E3, ‖x - A‖ ^ 2 - ‖x - B‖ ^ 2 = 2 * inner ℝ (x) (B - A) + ‖A‖ ^ 2 - ‖B‖ ^ 2 := by
    intro x; rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]; ring
  have k1 := key (f t p)
  have k2 := key p
  rw [h1, h2] at k1
  rw [inner_sub_left]; linarith

/-- adrastus-of-aphrodisias-mathematical-fragments-a28 (Theon p. 130 H.). "Obliquely to these lies the zodiac,
itself also a greatest circle, touching the tropics at one point of each, the summer one at Cancer, the other at
Capricorn, and bisecting the equator and itself bisected by it at the Claws and Aries." Equator: great circle with
axis `u`; zodiac: great circle with normal `n`, oblique (neither the equator nor through the poles); tropics: the
parallels bounding the sun's course. -/
def c45 : Prop :=
  ∀ (c u n : V3) (R : ℝ), 0 < R → n ⨯₃ u ≠ 0 → n ⬝ᵥ u ≠ 0 → Touches c R u n ∧ Bisect c R n u

theorem c45_true : c45 := fun c u n R hR h1 h2 => ⟨touches c u n R hR h1 h2, gc_bisect c n u R hR h1⟩

/-- adrastus-of-aphrodisias-mathematical-fragments-a29 (Theon p. 131 H.). "The horizon ... divides the whole heaven
in half, ... being likewise a greatest circle and bisecting the greatest circles, the equator and the zodiac; hence
of stars diametrically opposite, always one is seen rising when the other is setting." The motion of the heaven is
a family of linear isometries `L t` about the centre; height is measured along the horizon's normal `h`. -/
def c46 : Prop :=
  (∀ (c h n : V3) (R : ℝ), 0 < R → h ⨯₃ n ≠ 0 → Bisect c R h n) ∧
  (∀ (h : V3) (L : ℝ → V3 →ₗ[ℝ] V3), (∀ s x, L s x ⬝ᵥ L s x = x ⬝ᵥ x) →
    ∀ (v : V3) (t d : ℝ), L t v ⬝ᵥ h = 0 → HasDerivAt (fun s => L s v ⬝ᵥ h) d t → 0 < d →
      L t (-v) ⬝ᵥ h = 0 ∧ HasDerivAt (fun s => L s (-v) ⬝ᵥ h) (-d) t ∧ -d < 0)

theorem c46_true : c46 := by
  refine ⟨fun c h n R hR hw => gc_bisect c h n R hR hw, ?_⟩
  intro h L _ v t d h0 hd hpos
  refine ⟨by rw [map_neg, neg_dotProduct, h0, neg_zero], ?_, by linarith⟩
  have : (fun s => L s (-v) ⬝ᵥ h) = fun s => -(L s v ⬝ᵥ h) := by
    funext s; rw [map_neg, neg_dotProduct]
  rw [this]; exact hd.neg

/-- adrastus-of-aphrodisias-mathematical-fragments-a30 (Theon p. 131-132 H.). "The horizon also divides the
meridian in half. For there is also a greatest circle called the meridian, drawn through both poles of the
universe, and conceived at right angles to the horizon." Poles `c ± R u/|u|`; meridian normal `m` with
`m ⬝ u = 0` (through the poles) and `m ⬝ h = 0` (perpendicular to the horizon). -/
def c47 : Prop :=
  ∀ (c u h m : V3) (R : ℝ), 0 < R → u ≠ 0 → h ≠ 0 → m ≠ 0 → m ⬝ᵥ u = 0 → m ⬝ᵥ h = 0 → Bisect c R h m

theorem c47_true : c47 := by
  intro c u h m R hR _ hh hm _ hmh
  apply gc_bisect c h m R hR
  intro h0
  have := cross_dot_cross h m h m
  rw [h0, zero_dotProduct, dotProduct_comm h m, hmh, mul_zero, sub_zero] at this
  have := mul_pos (dot_self_pos hh) (dot_self_pos hm)
  linarith

/-- adrastus-of-aphrodisias-mathematical-fragments-a32 (Theon p. 133 H.). "Of this [the zodiac, seen with a
breadth], the one called through the middle of the signs is both greatest and touches the tropics at one point of
each and bisects the equator; those on either side bounding the breadth of the zodiac are smaller than the one
through the middle." The bounding circles are the sections of the sphere by planes parallel to the middle
circle's (`(p - c) ⬝ n = k`, `k ≠ 0`). -/
def c48 : Prop :=
  ∀ (c u n : V3) (R : ℝ), 0 < R → n ⨯₃ u ≠ 0 → n ⬝ᵥ u ≠ 0 →
    Touches c R u n ∧ Bisect c R n u ∧
    ∀ k : ℝ, k ≠ 0 → k ^ 2 < R ^ 2 * (n ⬝ᵥ n) →
      ∃ (c' : V3) (ρ : ℝ), 0 < ρ ∧ ρ < R ∧ ∀ p, (OnSphere c R p ∧ (p - c) ⬝ᵥ n = k) ↔
        ((p - c') ⬝ᵥ n = 0 ∧ (p - c') ⬝ᵥ (p - c') = ρ ^ 2)

theorem c48_true : c48 := by
  intro c u n R hR h1 h2
  refine ⟨touches c u n R hR h1 h2, gc_bisect c n u R hR h1, ?_⟩
  intro k hk hkR
  have hn : n ≠ 0 := by
    rintro rfl; simp at h2
  have hN := dot_self_pos hn
  have hq : 0 < k ^ 2 / (n ⬝ᵥ n) := div_pos (by positivity) hN
  have hq2 : k ^ 2 / (n ⬝ᵥ n) < R ^ 2 := by rw [div_lt_iff₀ hN]; linarith
  refine ⟨c + (k / (n ⬝ᵥ n)) • n, Real.sqrt (R ^ 2 - k ^ 2 / (n ⬝ᵥ n)), Real.sqrt_pos.mpr (by linarith), ?_, ?_⟩
  · rw [Real.sqrt_lt' hR]; linarith
  · intro p
    rw [Real.sq_sqrt (by linarith)]
    have e : p - c = (p - (c + (k / (n ⬝ᵥ n)) • n)) + (k / (n ⬝ᵥ n)) • n := by abel
    set y := p - (c + (k / (n ⬝ᵥ n)) • n)
    have hyn : (p - c) ⬝ᵥ n = y ⬝ᵥ n + k := by
      rw [e, add_dotProduct, smul_dotProduct, smul_eq_mul]; field_simp
    have hyy : (p - c) ⬝ᵥ (p - c) = y ⬝ᵥ y + 2 * (k / (n ⬝ᵥ n)) * (y ⬝ᵥ n) + k ^ 2 / (n ⬝ᵥ n) := by
      rw [e]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm n y]; field_simp; ring
    unfold OnSphere
    rw [hyn, hyy]
    constructor
    · rintro ⟨ha, hb⟩
      have : y ⬝ᵥ n = 0 := by linarith
      refine ⟨this, ?_⟩; rw [this] at ha; linarith
    · rintro ⟨ha, hb⟩
      refine ⟨?_, by linarith⟩; rw [ha, hb]; ring

/-- adrastus-of-aphrodisias-mathematical-fragments-a48 (Theon p. 153-154 H.). "If his circle were about the same
centre as the universe, I mean about `θ`, divided in the same ratios by the diameters `αγ`, `βδ` [at right angles],
because of the equality of the angles about the centre and the similarity of the arcs it would present the same
difficulty" (equal quadrants crossed in equal times). The mathematical content: perpendicular diameters cut the
circle into four arcs with equal central angles. -/
def c49 : Prop :=
  (∀ (θ a b c d : Pt) (r : ℝ), 0 < r → dist a θ = r → dist b θ = r → θ = midpoint ℝ a c →
    θ = midpoint ℝ b d → ∠ a θ b = π / 2 →
      ∠ a θ b = ∠ b θ c ∧ ∠ b θ c = ∠ c θ d ∧ ∠ c θ d = ∠ d θ a) ∧
  (∀ (θ : ℂ) (R ω α : ℝ), 0 < R → 0 < ω → ∀ t : ℝ,
    (θ + (R : ℂ) * Complex.exp (((α + ω * (t + π / (2 * ω)) : ℝ) : ℂ) * Complex.I)) - θ =
      Complex.I * ((θ + (R : ℂ) * Complex.exp (((α + ω * t : ℝ) : ℂ) * Complex.I)) - θ))

theorem c49_true : c49 := by
  refine ⟨?_, ?_⟩
  · intro θ a b c d r hr ha hb h1 h2 hab
    have hac : a ≠ c := by
      rintro rfl; rw [midpoint_self] at h1; rw [h1, dist_self] at ha; linarith
    have hbd : b ≠ d := by
      rintro rfl; rw [midpoint_self] at h2; rw [h2, dist_self] at hb; linarith
    have pac : ∠ a θ c = π := by rw [h1]; exact angle_midpoint_eq_pi a c hac
    have pbd : ∠ b θ d = π := by rw [h2]; exact angle_midpoint_eq_pi b d hbd
    have s1 := angle_add_angle_eq_pi_of_angle_eq_pi b pac
    have s2 := angle_add_angle_eq_pi_of_angle_eq_pi c pbd
    have s3 := angle_add_angle_eq_pi_of_angle_eq_pi a pbd
    rw [angle_comm b θ a, hab] at s1
    rw [angle_comm c θ b] at s2
    rw [hab] at s3
    rw [angle_comm d θ a]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro θ R ω α _ hω t
    have h2 : Complex.exp (((π : ℂ) / 2) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
    have h3 : ∀ x : ℝ, Complex.exp (((x + π / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.I * Complex.exp ((x : ℂ) * Complex.I) := by
      intro x
      rw [show ((x + π / 2 : ℝ) : ℂ) * Complex.I = (x : ℂ) * Complex.I + ((π : ℂ) / 2) * Complex.I by
        push_cast; ring, Complex.exp_add, h2]
      ring
    have e : α + ω * (t + π / (2 * ω)) = (α + ω * t) + π / 2 := by field_simp; ring
    rw [e, add_sub_cancel_left, add_sub_cancel_left, h3]
    ring

/-- adrastus-of-aphrodisias-mathematical-fragments-a49 (Theon p. 155-157 H.). "Let the sun's circle `εζηκ` be
eccentric, with its centre `μ` ... If we join `θμ` between the centres and produce it both ways, since `μ` is the
centre of the circle, `μν` will equal `μξ`; so at `ν` the sun will be farthest from the earth ... and at `ξ`
nearest." (`θ` inside the eccentric; `ν` beyond `μ`, `ξ` beyond `θ`.) -/
def c50 : Prop :=
  ∀ (θ μ ν ξ : Pt) (R : ℝ), 0 < R → θ ≠ μ → dist θ μ < R → dist ν μ = R → dist ξ μ = R →
    Sbtw ℝ θ μ ν → Sbtw ℝ ξ θ μ →
      dist μ ν = dist μ ξ ∧ ∀ p : Pt, dist p μ = R → dist θ p ≤ dist θ ν ∧ dist θ ξ ≤ dist θ p

theorem c50_true : c50 := by
  intro θ μ ν ξ R _ _ _ hν hξ h1 h2
  have e1 := h1.wbtw.dist_add_dist
  have e2 := h2.wbtw.dist_add_dist
  refine ⟨by rw [dist_comm, hν, dist_comm, hξ], fun p hp => ⟨?_, ?_⟩⟩
  · have := dist_triangle θ μ p
    rw [dist_comm μ p, hp] at this
    rw [← e1, dist_comm μ ν, hν]; exact this
  · have := dist_triangle p θ μ
    rw [hp, dist_comm p θ] at this
    rw [hξ] at e2
    rw [dist_comm θ ξ]; linarith

end OldestOpen.Listed.r3u42
