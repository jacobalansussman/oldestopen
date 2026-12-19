import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Unit r3u16, half a

Conventions (beyond `OldestOpen.Euclid.Basic`):
- Solids live in `ℝ × Pt` (height, then position in the horizontal plane) with Lebesgue measure `volume` (R11).
  `Ha.RSol Q q u v h l₀ l₁ w₀ w₁` is the solid of height `h` whose horizontal section at height `z` is the
  rectangle with corner `Q + z • q` and sides `l(z) • u`, `w(z) • v` (`u`, `v` orthonormal, `Ha.Orth`), the side
  lengths `l(z)`, `w(z)` passing linearly from `l₀, w₀` (bottom) to `l₁, w₁` (top). With `l`, `w` varying
  independently this is the general embankment (chutong) with parallel rectangular top and bottom; with the
  bottom and top squares it is the general square frustum (the corner path `q` is arbitrary, so oblique frusta
  are included); with `l₁ = w₁ = 0` it is the pyramid on a rectangle; with only one side going to `0` it is the
  wedge (ramp, half-box).
- `Ha.DSol O q h r₀ r₁` is the circular frustum of height `h` whose section at height `z` is the disc of centre
  `O + z • q` and radius passing linearly from `r₀` (bottom) to `r₁` (top). The circumference of a circle of
  radius `r` is `2πr`.
- Yuelu rules of proportion (rule of three) are stated over positive reals: the rule's quotient is the unique
  amount satisfying the proportion it computes.
- Regular polygon sides in a circle of radius `ρ` are chords: `Ha.chord ρ θ = ρ √(2 - 2 cos θ)`, the distance of
  two points of the circle with central angle `θ` (pentagon `2π/5`, hexagon `π/3`, decagon `π/5`).
- The icosahedron construction of P. 12609 (Elements XIII.16) is placed in `ℝ³` (`Ha.E3`) in standard position:
  the lower pentagon circle has centre `Λ = 0` in the plane `z = 0`, the upper one has centre `X = (0,0,ρ)`,
  radius `ρ` both, the upper pentagon turned by `π/5` (its vertices above the midpoints of the lower arcs, i.e. the
  decagon points); `Ψ` is on the axis above `X` at the decagon side, `Ω` below `Λ` at the decagon side. All claims
  are distances, hence hold for every congruent copy.
- The regular icosahedron and dodecahedron (c20) are the standard models (vertices the cyclic permutations of
  `(0, ±1, ±φ)`, resp. `(±1, ±1, ±1)` and the cyclic permutations of `(0, ±1/φ, ±φ)`, `1/φ = φ - 1`) scaled by
  any factor that puts all vertices on the sphere of radius `R` about the origin; the circle circumscribing a face
  is the circle about the face centre (mean of its vertices) through its vertices.
- The Philo/Eutocius neusis (c22, c23) is a mechanical construction: only the existence of the points is
  asserted (R6). `E` is the second point where the ruler line meets the circle on `AC` (it is `B` itself when the
  line is tangent, which happens only when the two given lines are equal).
-/

namespace OldestOpen.Listed.r3u16

open OldestOpen.Euclid MeasureTheory Real EuclideanGeometry

namespace Ha

/-- Linear interpolation from `a` (height `0`) to `b` (height `h`). -/
noncomputable def lin (a b h z : ℝ) : ℝ := a + (b - a) * z / h

/-- `u`, `v` orthonormal. -/
def Orth (u v : Pt) : Prop := ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0

/-- Solid with rectangular horizontal sections (see the conventions). -/
noncomputable def RSol (Q q u v : Pt) (h l0 l1 w0 w1 : ℝ) : Set (ℝ × Pt) :=
  {x | x.1 ∈ Set.Icc 0 h ∧
    x.2 - (Q + x.1 • q) ∈ parallelepiped ℝ ![lin l0 l1 h x.1 • u, lin w0 w1 h x.1 • v]}

/-- Circular frustum (see the conventions). -/
noncomputable def DSol (O q : Pt) (h r0 r1 : ℝ) : Set (ℝ × Pt) :=
  {x | x.1 ∈ Set.Icc 0 h ∧ dist x.2 (O + x.1 • q) ≤ lin r0 r1 h x.1}

lemma lin_nonneg {a b h z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) (hz : z ∈ Set.Icc 0 h) :
    0 ≤ lin a b h z := by
  unfold lin
  have h1 : 0 ≤ z / h := div_nonneg hz.1 hh.le
  have h2 : z / h ≤ 1 := (div_le_one hh).2 hz.2
  rw [show a + (b - a) * z / h = a * (1 - z / h) + b * (z / h) by ring]
  have := mul_nonneg ha (sub_nonneg.2 h2)
  have := mul_nonneg hb h1
  linarith

lemma slab (S : Set (ℝ × Pt)) (hS : MeasurableSet S) (h : ℝ) (hh : 0 ≤ h)
    (hsub : ∀ x ∈ S, x.1 ∈ Set.Icc 0 h) (f : ℝ → ℝ) (hfc : Continuous f)
    (hf0 : ∀ z ∈ Set.Icc 0 h, 0 ≤ f z)
    (hsec : ∀ z ∈ Set.Icc 0 h, volume (Prod.mk z ⁻¹' S) = ENNReal.ofReal (f z)) :
    volume S = ENNReal.ofReal (∫ z in (0:ℝ)..h, f z) := by
  have hsec' : ∀ z, volume (Prod.mk z ⁻¹' S) =
      (Set.Icc 0 h).indicator (fun z => ENNReal.ofReal (f z)) z := by
    intro z
    by_cases hz : z ∈ Set.Icc 0 h
    · rw [Set.indicator_of_mem hz, hsec z hz]
    · rw [Set.indicator_of_notMem hz]
      have : Prod.mk z ⁻¹' S = ∅ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        exact fun hp => hz (hsub _ hp)
      rw [this, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  simp_rw [hsec']
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal,
    intervalIntegral.integral_of_le hh, integral_Icc_eq_integral_Ioc]
  · exact hfc.integrableOn_Icc
  · exact ae_restrict_of_forall_mem measurableSet_Icc hf0

lemma int_lin (h l0 l1 w0 w1 : ℝ) (hh : 0 < h) :
    ∫ z in (0:ℝ)..h, lin l0 l1 h z * lin w0 w1 h z =
      h / 6 * (2 * l0 * w0 + l0 * w1 + l1 * w0 + 2 * l1 * w1) := by
  have hd : ∀ x ∈ Set.uIcc 0 h, HasDerivAt
      (fun z => l0 * w0 * z + (l0 * (w1 - w0) + w0 * (l1 - l0)) / h * z ^ 2 / 2 +
        (l1 - l0) * (w1 - w0) / h ^ 2 * z ^ 3 / 3)
      (lin l0 l1 h x * lin w0 w1 h x) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).const_mul (l0 * w0)).add
      ((((hasDerivAt_pow 2 x).const_mul ((l0 * (w1 - w0) + w0 * (l1 - l0)) / h)).div_const 2).add
        (((hasDerivAt_pow 3 x).const_mul ((l1 - l0) * (w1 - w0) / h ^ 2)).div_const 3))
    convert h1 using 1
    · funext z; simp only [Pi.add_apply, id]; ring
    · simp only [lin, id]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; unfold lin; fun_prop)]
  field_simp; ring

lemma nsq2 (u : Pt) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]

lemma inn2 (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

lemma det_one {u v : Pt} (h : Orth u v) : |u 0 * v 1 - u 1 * v 0| = 1 := by
  obtain ⟨hu, hv, hi⟩ := h
  have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← nsq2, hu, one_pow]
  have hv' : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← nsq2, hv, one_pow]
  have hi' : u 0 * v 0 + u 1 * v 1 = 0 := by rw [← inn2, hi]
  have hsq : (u 0 * v 1 - u 1 * v 0) ^ 2 = 1 := by
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu' + hv' - (u 0 * v 0 + u 1 * v 1) * hi'
  exact (pow_left_inj₀ (abs_nonneg _) zero_le_one two_ne_zero).1 (by rw [sq_abs, hsq, one_pow])

lemma RSol_eq (Q q u v : Pt) (h l0 l1 w0 w1 : ℝ) :
    RSol Q q u v h l0 l1 w0 w1 =
      (fun y : ℝ × (Fin 2 → ℝ) => (y.1, Q + y.1 • q + y.2 0 • (lin l0 l1 h y.1 • u) +
        y.2 1 • (lin w0 w1 h y.1 • v))) '' (Set.Icc 0 h ×ˢ Set.Icc 0 1) := by
  ext ⟨z, p⟩
  simp only [RSol, Set.mem_setOf_eq, mem_parallelepiped_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Set.mem_image, Set.mem_prod, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨hz, t, ht, hp⟩
    refine ⟨z, t, ⟨hz, ht⟩, rfl, ?_⟩
    rw [sub_eq_iff_eq_add] at hp
    rw [hp]; abel
  · rintro ⟨z', t, ⟨hz, ht⟩, rfl, rfl⟩
    exact ⟨hz, t, ht, by abel⟩

lemma RSol_meas (Q q u v : Pt) (h l0 l1 w0 w1 : ℝ) : MeasurableSet (RSol Q q u v h l0 l1 w0 w1) := by
  rw [RSol_eq]
  exact ((isCompact_Icc.prod isCompact_Icc).image (by unfold lin; fun_prop)).isClosed.measurableSet

lemma RSol_vol (Q q u v : Pt) (huv : Orth u v) (h l0 l1 w0 w1 : ℝ) (hh : 0 < h)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) :
    volume (RSol Q q u v h l0 l1 w0 w1) =
      ENNReal.ofReal (h / 6 * (2 * l0 * w0 + l0 * w1 + l1 * w0 + 2 * l1 * w1)) := by
  rw [← int_lin h l0 l1 w0 w1 hh]
  refine slab _ (RSol_meas Q q u v h l0 l1 w0 w1) h hh.le (fun x hx => hx.1)
    (fun z => lin l0 l1 h z * lin w0 w1 h z) (by unfold lin; fun_prop) (fun z hz => mul_nonneg (lin_nonneg hl0 hl1 hh hz) (lin_nonneg hw0 hw1 hh hz)) ?_
  intro z hz
  beta_reduce
  have hsec : Prod.mk z ⁻¹' RSol Q q u v h l0 l1 w0 w1 =
      (fun p => p + -(Q + z • q)) ⁻¹' parallelepiped ℝ ![lin l0 l1 h z • u, lin w0 w1 h z • v] := by
    ext p
    simp only [RSol, Set.mem_preimage, Set.mem_setOf_eq, ← sub_eq_add_neg]
    exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  rw [hsec, measure_preimage_add_right, BookI.Prop47to48Aux.volume_parallelepiped_two]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, PiLp.smul_apply, smul_eq_mul]
  rw [show ∀ a b c d e f : ℝ, a * c * (b * d) - a * e * (b * f) = (a * b) * (c * d - e * f) from
    fun a b c d e f => by ring, abs_mul, det_one huv, mul_one,
    abs_of_nonneg (mul_nonneg (lin_nonneg hl0 hl1 hh hz) (lin_nonneg hw0 hw1 hh hz))]

lemma vol_cb (x : Pt) (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (π * (r * r)) := by
  rw [InnerProductSpace.volume_closedBall_of_dim_even (k := 1) (by simp), finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]; ring

lemma DSol_vol (O q : Pt) (h r0 r1 : ℝ) (hh : 0 < h) (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) :
    volume (DSol O q h r0 r1) =
      ENNReal.ofReal (π * (h / 6 * (2 * r0 * r0 + r0 * r1 + r1 * r0 + 2 * r1 * r1))) := by
  rw [← int_lin h r0 r1 r0 r1 hh, ← intervalIntegral.integral_const_mul]
  have hm : MeasurableSet (DSol O q h r0 r1) := by
    unfold DSol lin
    exact (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_le (f := fun x : ℝ × Pt => dist x.2 (O + x.1 • q))
        (g := fun x : ℝ × Pt => r0 + (r1 - r0) * x.1 / h)
        (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop)))
  refine slab _ hm h hh.le (fun x hx => hx.1) (fun z => π * (lin r0 r1 h z * lin r0 r1 h z))
    (by unfold lin; fun_prop)
    (fun z hz => mul_nonneg pi_pos.le (mul_nonneg (lin_nonneg hr0 hr1 hh hz) (lin_nonneg hr0 hr1 hh hz))) ?_
  intro z hz
  beta_reduce
  have hsec : Prod.mk z ⁻¹' DSol O q h r0 r1 = Metric.closedBall (O + z • q) (lin r0 r1 h z) := by
    ext p
    simp only [DSol, Set.mem_preimage, Set.mem_setOf_eq, Metric.mem_closedBall]
    exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  rw [hsec, vol_cb _ _ (lin_nonneg hr0 hr1 hh hz)]

/-- The standard unit vectors of the plane. -/
noncomputable def e0 : Pt := WithLp.toLp 2 ![1, 0]
noncomputable def e1 : Pt := WithLp.toLp 2 ![0, 1]

lemma orth_e : Orth e0 e1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, nsq2]; simp [e0]
  · rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, nsq2]; simp [e1]
  · rw [inn2]; simp [e0, e1]

lemma r3 {x p q y : ℝ} (hp : 0 < p) (hq : 0 < q) : x * (p / q) = y ↔ x = y * q / p := by
  rw [mul_div_assoc', div_eq_iff hq.ne', eq_div_iff hp.ne']

lemma area_cb (r : ℝ) (hr : 0 ≤ r) : area (Metric.closedBall (0 : Pt) r) = π * r ^ 2 := by
  unfold area
  rw [vol_cb _ _ hr, ENNReal.toReal_ofReal (by positivity)]; ring

/-! ### Space, polygon sides, the icosahedron construction -/

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point `(x, y, z)`. -/
noncomputable def P3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

/-- The point at distance `r` from the axis, at angle `a`, height `z`. -/
noncomputable def cyl (r a z : ℝ) : E3 := P3 (r * cos a) (r * sin a) z

/-- The chord of central angle `θ` in a circle of radius `ρ`. -/
noncomputable def chord (ρ θ : ℝ) : ℝ := ρ * √(2 - 2 * cos θ)

/-- Lower pentagon vertices (`Z, H, Θ, I, K`). -/
noncomputable def Zv (ρ : ℝ) (k : ℕ) : E3 := cyl ρ (2 * π * k / 5) 0
/-- Upper pentagon vertices (`P, Σ, T, Y, Φ`), above the decagon points of the lower circle. -/
noncomputable def Rv (ρ : ℝ) (k : ℕ) : E3 := cyl ρ (2 * π * k / 5 + π / 5) ρ
/-- The apex `Ψ`. -/
noncomputable def Psi (ρ : ℝ) : E3 := cyl 0 0 (ρ + chord ρ (π / 5))
/-- The apex `Ω`. -/
noncomputable def Om (ρ : ℝ) : E3 := cyl 0 0 (-chord ρ (π / 5))
/-- The twelve vertices. -/
noncomputable def verts (ρ : ℝ) : Set E3 := {Psi ρ, Om ρ} ∪ Set.range (Zv ρ) ∪ Set.range (Rv ρ)

lemma d3 (a b c d e f : ℝ) : dist (P3 a b c) (P3 d e f) ^ 2 = (a - d) ^ 2 + (b - e) ^ 2 + (c - f) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [P3, Real.dist_eq, sq_abs]

lemma n3 (a b c : ℝ) : ‖P3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [P3, sq_abs]

lemma smulP3 (k a b c : ℝ) : k • P3 a b c = P3 (k * a) (k * b) (k * c) := by
  ext i; fin_cases i <;> simp [P3]

lemma dcyl (r1 a z1 r2 b z2 : ℝ) :
    dist (cyl r1 a z1) (cyl r2 b z2) ^ 2 = r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * cos (a - b) + (z1 - z2) ^ 2 := by
  rw [cyl, cyl, d3, cos_sub]
  linear_combination r1 ^ 2 * sin_sq_add_cos_sq a + r2 ^ 2 * sin_sq_add_cos_sq b

lemma deq {X : Type*} [MetricSpace X] {P Q : X} {x : ℝ} (hx : 0 ≤ x) (h : dist P Q ^ 2 = x ^ 2) :
    dist P Q = x := (pow_left_inj₀ dist_nonneg hx two_ne_zero).1 h

lemma hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma one_le_s5 : (1 : ℝ) ≤ √5 := by
  rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)

lemma cos72 : cos (2 * π / 5) = (√5 - 1) / 4 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
  linear_combination (1 / 8) * hs5

lemma chord_sq (ρ θ : ℝ) : chord ρ θ ^ 2 = ρ ^ 2 * (2 - 2 * cos θ) := by
  rw [chord, mul_pow, Real.sq_sqrt (by linarith [cos_le_one θ])]

lemma chord_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) : 0 ≤ chord ρ θ := mul_nonneg hρ (Real.sqrt_nonneg _)

lemma pent_sq (ρ : ℝ) : chord ρ (2 * π / 5) ^ 2 = ρ ^ 2 * (5 - √5) / 2 := by
  rw [chord_sq, cos72]; ring

lemma dec_eq (ρ : ℝ) : chord ρ (π / 5) = ρ * (√5 - 1) / 2 := by
  rw [chord, cos_pi_div_five, show 2 - 2 * ((1 + √5) / 4) = ((√5 - 1) / 2) ^ 2 by
    linear_combination (-1 / 4) * hs5, Real.sqrt_sq (by linarith [one_le_s5])]
  ring

lemma hex_eq (ρ : ℝ) : chord ρ (π / 3) = ρ := by
  rw [chord, cos_pi_div_three]; norm_num

lemma sphere (ρ : ℝ) (hρ : 0 < ρ) :
    dist (Psi ρ) (Om ρ) = ρ * √5 ∧ ∀ V ∈ verts ρ, dist (midpoint ℝ (Psi ρ) (Om ρ)) V = ρ * √5 / 2 := by
  have hM : midpoint ℝ (Psi ρ) (Om ρ) = cyl 0 0 (ρ / 2) := by
    ext i; fin_cases i <;> simp [midpoint_eq_smul_add, Psi, Om, cyl, P3] <;> ring
  have hpos : 0 ≤ ρ * √5 := by positivity
  refine ⟨deq hpos ?_, ?_⟩
  · rw [Psi, Om, dcyl, dec_eq]; ring
  intro V hV
  rw [hM]
  simp only [verts, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hV
  rcases hV with ((rfl | rfl) | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · refine deq (by positivity) ?_; rw [Psi, dcyl, dec_eq]; ring
  · refine deq (by positivity) ?_; rw [Om, dcyl, dec_eq]; ring
  · refine deq (by positivity) ?_; rw [Zv, dcyl]; linear_combination (-ρ ^ 2 / 4) * hs5
  · refine deq (by positivity) ?_; rw [Rv, dcyl]; linear_combination (-ρ ^ 2 / 4) * hs5

/-! ### The regular icosahedron and dodecahedron -/

/-- The golden ratio. -/
noncomputable def phi : ℝ := (1 + √5) / 2

lemma hphi : phi ^ 2 = phi + 1 := by unfold phi; linear_combination (1 / 4) * hs5

/-- Vertices of the standard regular icosahedron. -/
noncomputable def icosaV : Set E3 :=
  {P3 0 1 phi, P3 0 1 (-phi), P3 0 (-1) phi, P3 0 (-1) (-phi), P3 1 phi 0, P3 1 (-phi) 0, P3 (-1) phi 0,
    P3 (-1) (-phi) 0, P3 phi 0 1, P3 phi 0 (-1), P3 (-phi) 0 1, P3 (-phi) 0 (-1)}

/-- Vertices of the standard regular dodecahedron (`1/φ = φ - 1`). -/
noncomputable def dodecaV : Set E3 :=
  {P3 1 1 1, P3 1 1 (-1), P3 1 (-1) 1, P3 1 (-1) (-1), P3 (-1) 1 1, P3 (-1) 1 (-1), P3 (-1) (-1) 1,
    P3 (-1) (-1) (-1), P3 0 (phi - 1) phi, P3 0 (phi - 1) (-phi), P3 0 (-(phi - 1)) phi,
    P3 0 (-(phi - 1)) (-phi), P3 (phi - 1) phi 0, P3 (phi - 1) (-phi) 0, P3 (-(phi - 1)) phi 0,
    P3 (-(phi - 1)) (-phi) 0, P3 phi 0 (phi - 1), P3 phi 0 (-(phi - 1)), P3 (-phi) 0 (phi - 1),
    P3 (-phi) 0 (-(phi - 1))}

/-- Centre of a triangle (mean of the vertices). -/
noncomputable def ctr3 (a b c : E3) : E3 := (3 : ℝ)⁻¹ • (a + b + c)
/-- Centre of a pentagon (mean of the vertices). -/
noncomputable def ctr5 (a b c d e : E3) : E3 := (5 : ℝ)⁻¹ • (a + b + c + d + e)

/-! ### Philo's neusis -/

/-- The ruler configuration of Philo / Eutocius on the lines `AB ⊥ BC`: `D` on the perpendicular to `BA` at `A`,
`Z` on the perpendicular to `BC` at `C`, the ruler line `DZ` passing through `B` (between `D` and `Z`), `E` the
other point where it meets the circle on the diameter `AC` (which passes through `B`), and `DB = EZ`. -/
def ruler (A B C D Z E : Pt) : Prop :=
  inner ℝ (D - A) (B - A) = 0 ∧ inner ℝ (Z - C) (B - C) = 0 ∧ Sbtw ℝ D B Z ∧
  (∃ t : ℝ, E = B + t • (Z - B)) ∧ dist E (midpoint ℝ A C) = dist A C / 2 ∧
  (∀ s : ℝ, dist (B + s • (Z - B)) (midpoint ℝ A C) = dist A C / 2 →
    B + s • (Z - B) = B ∨ B + s • (Z - B) = E) ∧
  dist D B = dist E Z

lemma nsq (u v : Pt) (h : inner ℝ u v = 0) (x y : ℝ) :
    ‖x • u + y • v‖ ^ 2 = x ^ 2 * ‖u‖ ^ 2 + y ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h, norm_smul, norm_smul, mul_pow,
    mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

lemma philo (B u v : Pt) (hu : u ≠ 0) (hv : v ≠ 0) (huv : inner ℝ u v = 0) :
    ∃ (D Z E : Pt) (ρ : ℝ), ruler (B + u) B (B + v) D Z E ∧ 0 < ρ ∧ ρ ^ 3 * ‖u‖ ^ 2 = ‖v‖ ^ 2 ∧
      dist (B + v) Z = ρ * ‖u‖ ∧ dist D (B + u) = ‖v‖ / ρ := by
  have ha : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hc : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  obtain ⟨ρ, hρ, hρ3⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 3 * ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
    refine ⟨(‖v‖ ^ 2 / ‖u‖ ^ 2) ^ ((3 : ℕ) : ℝ)⁻¹,
      Real.rpow_pos_of_pos (div_pos (pow_pos hc 2) (pow_pos ha 2)) _, ?_⟩
    rw [Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have h1ρ : 1 + ρ ≠ 0 := by positivity
  have hAC : dist (B + u) (B + v) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [dist_eq_norm, show B + u - (B + v) = (1 : ℝ) • u + (-1 : ℝ) • v by module, nsq u v huv]; ring
  have hM : ∀ s : ℝ, B + s • ((B + v - ρ • u) - B) - midpoint ℝ (B + u) (B + v) =
      (-s * ρ - 1 / 2) • u + (s - 1 / 2) • v := by
    intro s; simp only [midpoint_eq_smul_add, invOf_eq_inv]; module
  have hcirc : ∀ s : ℝ, dist (B + s • ((B + v - ρ • u) - B)) (midpoint ℝ (B + u) (B + v)) =
      dist (B + u) (B + v) / 2 ↔ ρ * ‖u‖ ^ 2 * (s * (s * ρ * (1 + ρ) - (ρ ^ 2 - 1))) = 0 := by
    intro s
    rw [← pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero, div_pow, hAC, dist_eq_norm, hM,
      nsq u v huv, ← hρ3]
    constructor <;> intro h <;> linear_combination h
  refine ⟨B + u - ρ⁻¹ • v, B + v - ρ • u, B + (1 - ρ⁻¹) • (v - ρ • u), ρ,
    ⟨?_, ?_, ⟨⟨1 / (1 + ρ), ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩, ?_⟩, ?_, ?_⟩,
      ⟨1 - ρ⁻¹, by module⟩, ?_, ?_, ?_⟩, hρ, hρ3, ?_, ?_⟩
  · rw [show B + u - ρ⁻¹ • v - (B + u) = (-ρ⁻¹) • v by module, show B - (B + u) = (-1 : ℝ) • u by module,
      real_inner_smul_left, real_inner_smul_right, hvu]; ring
  · rw [show B + v - ρ • u - (B + v) = (-ρ) • u by module, show B - (B + v) = (-1 : ℝ) • v by module,
      real_inner_smul_left, real_inner_smul_right, huv]; ring
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp; ring
  · intro h
    have h0 : (1 : ℝ) • u + (-ρ⁻¹) • v = (B + u - ρ⁻¹ • v) - B := by module
    rw [← h, sub_self] at h0
    have := nsq u v huv 1 (-ρ⁻¹)
    rw [h0, norm_zero] at this
    have : 0 < (1 : ℝ) ^ 2 * ‖u‖ ^ 2 + (-ρ⁻¹) ^ 2 * ‖v‖ ^ 2 :=
      add_pos_of_pos_of_nonneg (by rw [one_pow, one_mul]; exact pow_pos ha 2) (by positivity)
    linarith
  · intro h
    have h0 : (-ρ) • u + (1 : ℝ) • v = (B + v - ρ • u) - B := by module
    rw [← h, sub_self] at h0
    have := nsq u v huv (-ρ) 1
    rw [h0, norm_zero] at this
    have : 0 < (-ρ) ^ 2 * ‖u‖ ^ 2 + (1 : ℝ) ^ 2 * ‖v‖ ^ 2 :=
      add_pos_of_nonneg_of_pos (by positivity) (by rw [one_pow, one_mul]; exact pow_pos hc 2)
    linarith
  · have e : B + (1 - ρ⁻¹) • (v - ρ • u) = B + (1 - ρ⁻¹) • ((B + v - ρ • u) - B) := by module
    rw [e, hcirc, show (1 - ρ⁻¹) * ρ * (1 + ρ) - (ρ ^ 2 - 1) = 0 by
      rw [sub_mul, inv_mul_cancel₀ hρ0]; ring]
    ring
  · intro s hs
    rw [hcirc] at hs
    rcases mul_eq_zero.1 hs with h | h
    · exact absurd h (mul_ne_zero hρ0 (pow_ne_zero 2 ha.ne'))
    rcases mul_eq_zero.1 h with h | h
    · left; rw [h, zero_smul, add_zero]
    · right
      have h3 : (1 + ρ) * (s * ρ - (ρ - 1)) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      have : s = 1 - ρ⁻¹ := by field_simp; linarith
      rw [this]; module
  · rw [dist_eq_norm, dist_eq_norm]
    congr 1
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp; ring
  · rw [dist_eq_norm, show B + v - (B + v - ρ • u) = ρ • u by module, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ]
  · rw [dist_eq_norm, show B + u - ρ⁻¹ • v - (B + u) = (-ρ⁻¹) • v by module, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos (inv_pos.2 hρ)]
    ring

end Ha

/-! ## The records -/

/-- `yuelu-qin-shu-p8-9` (Shu, Problem 8.9, slips 184+185). "For an embankment whose widths and lengths are
unequal: add the lengths and halve, also add the widths and halve, then multiply the remaining width and length
together, multiply by the height, and it is done. Where widths and lengths are equal, simply multiply width,
length and height." Stated for the general embankment `Ha.RSol` with bottom `l₀ × w₀` and top `l₁ × w₁`: when
the two ends are not equal, the volume is `((l₀+l₁)/2)((w₀+w₁)/2)h`; when they are equal, it is `lwh`. -/
def c01 : Prop :=
  (∀ (Q q u v : Pt) (h l0 l1 w0 w1 : ℝ), Ha.Orth u v → 0 < h → 0 < l0 → 0 < l1 → 0 < w0 → 0 < w1 →
    (l0 ≠ l1 ∨ w0 ≠ w1) →
    (volume (Ha.RSol Q q u v h l0 l1 w0 w1)).toReal = (l0 + l1) / 2 * ((w0 + w1) / 2) * h) ∧
  (∀ (Q q u v : Pt) (h l w : ℝ), Ha.Orth u v → 0 < h → 0 < l → 0 < w →
    (volume (Ha.RSol Q q u v h l l w w)).toReal = l * w * h)

theorem c01_false : ¬ c01 := by
  rintro ⟨h1, -⟩
  have e := h1 0 0 Ha.e0 Ha.e1 1 1 3 1 3 Ha.orth_e one_pos one_pos (by norm_num) one_pos (by norm_num)
    (Or.inl (by norm_num))
  rw [Ha.RSol_vol _ _ _ _ Ha.orth_e _ _ _ _ _ one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)] at e
  norm_num at e

/-- `yuelu-qin-shu-p8-10` (Problem 8.10, slip 186). "Square frustum (fang ting), its volume: the top multiplied by
itself, the bottom multiplied by itself, the bottom multiplied once by the top, add them, multiply by the height,
and divide by 3." Top side `a`, bottom side `b`: volume `(a² + b² + ba)h/3`. -/
def c02 : Prop :=
  ∀ (Q q u v : Pt) (h a b : ℝ), Ha.Orth u v → 0 < h → 0 < a → 0 < b →
    (volume (Ha.RSol Q q u v h b a b a)).toReal = (a ^ 2 + b ^ 2 + b * a) * h / 3

theorem c02_true : c02 := by
  intro Q q u v h a b huv hh ha hb
  rw [Ha.RSol_vol _ _ _ _ huv _ _ _ _ _ hh hb.le ha.le hb.le ha.le, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- `yuelu-qin-shu-p8-11` (Problem 8.11, slip 187). "Method for the volume of a square frustum: lay out the top
side and the bottom side, multiply each by itself and add them; let the top side and bottom side be joined and
again multiplied [by itself]; add it in, multiply by the height, divide by 6." Volume
`(a² + b² + (a+b)²)h/6`. -/
def c03 : Prop :=
  ∀ (Q q u v : Pt) (h a b : ℝ), Ha.Orth u v → 0 < h → 0 < a → 0 < b →
    (volume (Ha.RSol Q q u v h b a b a)).toReal = (a ^ 2 + b ^ 2 + (a + b) ^ 2) * h / 6

theorem c03_true : c03 := by
  intro Q q u v h a b huv hh ha hb
  rw [Ha.RSol_vol _ _ _ _ huv _ _ _ _ _ hh hb.le ha.le hb.le ha.le, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- `yuelu-qin-shu-p8-15` (Problem 8.15, slip 191). "Method for the volume of a circular frustum: lay out the
bottom circumference and the top circumference, multiply each by itself, multiply the bottom circumference once
by the top circumference, add all, multiply by the height, divide by 36." With bottom radius `r₀`, top radius `r₁`
(circumferences `2πr₀`, `2πr₁`). -/
def c04 : Prop :=
  ∀ (O q : Pt) (h r0 r1 : ℝ), 0 < h → 0 < r0 → 0 < r1 →
    (volume (Ha.DSol O q h r0 r1)).toReal =
      ((2 * π * r0) ^ 2 + (2 * π * r1) ^ 2 + (2 * π * r1) * (2 * π * r0)) * h / 36

theorem c04_false : ¬ c04 := by
  intro hc
  have e := hc 0 0 1 2 1 one_pos (by norm_num) one_pos
  rw [Ha.DSol_vol _ _ _ _ _ one_pos (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by positivity)] at e
  nlinarith [pi_gt_three, pi_pos]

/-- `yuelu-qin-shu-p8-17` (Problem 8.17, slip 193). "Method for the ramp (chu): halve its length, multiply by the
width and the height, and that is the number of chi." The ramp: base `l × w`, height `h`, its horizontal sections
`l(1 - z/h) × w`. -/
def c05 : Prop :=
  ∀ (Q q u v : Pt) (h l w : ℝ), Ha.Orth u v → 0 < h → 0 < l → 0 < w →
    (volume (Ha.RSol Q q u v h l 0 w w)).toReal = l / 2 * w * h

theorem c05_true : c05 := by
  intro Q q u v h l w huv hh hl hw
  rw [Ha.RSol_vol _ _ _ _ huv _ _ _ _ _ hh hl.le le_rfl hw.le hw.le, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- `yuelu-qin-shu-p8-18` (Problem 8.18, slip 196). "Width and length multiplied together, multiplied by the
height, divided by 2, [gives the] chi." The half-box (qiandu): base `l × w`, height `h`, horizontal sections
`l × w(1 - z/h)`. -/
def c06 : Prop :=
  ∀ (Q q u v : Pt) (h l w : ℝ), Ha.Orth u v → 0 < h → 0 < l → 0 < w →
    (volume (Ha.RSol Q q u v h l l w 0)).toReal = w * l * h / 2

theorem c06_true : c06 := by
  intro Q q u v h l w huv hh hl hw
  rw [Ha.RSol_vol _ _ _ _ huv _ _ _ _ _ hh hl.le hl.le hw.le le_rfl, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- `yuelu-qin-shu-p8-19` (Problem 8.19, slip 194). "For the volume of a pyramid (zhui): the two widths multiplied
together, multiplied by the height, divided by 3 gives the chi." Pyramid on an `a × b` rectangle, apex anywhere
at height `h`. -/
def c07 : Prop :=
  ∀ (Q q u v : Pt) (h a b : ℝ), Ha.Orth u v → 0 < h → 0 < a → 0 < b →
    (volume (Ha.RSol Q q u v h a 0 b 0)).toReal = a * b * h / 3

theorem c07_true : c07 := by
  intro Q q u v h a b huv hh ha hb
  rw [Ha.RSol_vol _ _ _ _ huv _ _ _ _ _ hh ha.le le_rfl hb.le le_rfl, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- `yuelu-qin-shu-p10-1` (Problem 10.1, slips 213+214). "There is a round log buried in the ground; its size is
not known. Cutting into it, one goes 1 cun into the log and gets a flat [cut] of 1 chi. How large is the log? Say:
halve the flat, getting 5 cun; multiply it by itself; take the depth 1 cun as divisor; dividing gives the cun; add
the depth to it: that is the diameter of the log." The source computes only with the given numbers (R5): the
diameters `d > 0` of a circle (centre `O`, radius `d/2`) with a chord `AB` of 10 cun cut 1 cun deep (radius minus
the distance from the centre to the midpoint of the chord) are exactly the rule's value `(10/2)²/1 + 1` (= 26). -/
def c08 : Prop :=
  {d : ℝ | 0 < d ∧ ∃ O A B : Pt, dist O A = d / 2 ∧ dist O B = d / 2 ∧ dist A B = 10 ∧
      d / 2 - dist O (midpoint ℝ A B) = 1} = {(10 / 2) ^ 2 / 1 + 1}

private lemma c08_dist (A B : Pt) (y : ℝ) (hy : 0 < y) (h : y * y = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) :
    dist A B = y := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq_of_pos hy, Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs, h]

theorem c08_true : c08 := by
  ext d
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hd, O, A, B, hA, hB, hAB, hdep⟩
    have hOM : O - midpoint ℝ A B = (-(1 / 2 : ℝ)) • ((A - O) + (B - O)) := by
      simp only [midpoint_eq_smul_add, invOf_eq_inv]; module
    have key' : ∀ a b : Pt, ‖a‖ = d / 2 → ‖b‖ = d / 2 →
        ‖(-(1 / 2 : ℝ)) • (a + b)‖ ^ 2 + (‖a - b‖ / 2) ^ 2 = (d / 2) ^ 2 := by
      intro a b ha hb
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, norm_add_sq_real, norm_sub_sq_real, ha, hb]
      ring
    have hA' : ‖A - O‖ = d / 2 := by rw [← dist_eq_norm, dist_comm]; exact hA
    have hB' : ‖B - O‖ = d / 2 := by rw [← dist_eq_norm, dist_comm]; exact hB
    have key : dist O (midpoint ℝ A B) ^ 2 + (dist A B / 2) ^ 2 = (d / 2) ^ 2 := by
      rw [dist_eq_norm, hOM, dist_eq_norm, show A - B = (A - O) - (B - O) by abel]
      exact key' _ _ hA' hB'
    rw [show dist O (midpoint ℝ A B) = d / 2 - 1 by linarith, hAB] at key
    linear_combination (-1 : ℝ) * key
  · intro hd
    subst hd
    have hM : midpoint ℝ (!₂[-5, 12] : Pt) !₂[5, 12] = !₂[0, 12] := by
      ext i; fin_cases i <;> simp [midpoint_eq_smul_add] <;> norm_num
    refine ⟨by norm_num, 0, !₂[-5, 12], !₂[5, 12], ?_, ?_, ?_, ?_⟩
    · exact c08_dist _ _ _ (by norm_num) (by simp; norm_num)
    · exact c08_dist _ _ _ (by norm_num) (by simp; norm_num)
    · exact c08_dist _ _ _ (by norm_num) (by simp; norm_num)
    · rw [hM, c08_dist (0 : Pt) !₂[0, 12] 12 (by norm_num) (by simp; norm_num)]; norm_num

/-- `yuelu-qin-shu-p11-1a` (Problem 11.1, slip 02). "Method for taking the norm of grain: take what has been dried
as divisor; multiply the field bu by the fresh [amount] as dividend; dividing the dividend by the divisor gives the
bu." Norm `N` bu for a fresh amount `F`, which dried gives `D`: the field `x` that gives the amount `F` dried
satisfies `x · (D/N) = F` exactly when `x = F·N/D`. -/
def c09 : Prop :=
  ∀ N F D x : ℝ, 0 < N → 0 < F → 0 < D → 0 < x → (x * (D / N) = F ↔ x = F * N / D)

theorem c09_true : c09 := fun _ _ _ _ hN _ hD _ => Ha.r3 hD hN

/-- `yuelu-qin-shu-p11-3` (Problem 11.3, slips 07+08). "Method: take the rice received as divisor; multiply the
norm bu by the number of sheng in one dou as dividend; dividing gives one bu; what does not fill a bu, name it by
the divisor." Norm `N` bu yielding `R` sheng of rice: the field `x` yielding one dou (10 sheng) satisfies
`x · (R/N) = 10` exactly when `x = 10·N/R`. -/
def c10 : Prop :=
  ∀ N R x : ℝ, 0 < N → 0 < R → 0 < x → (x * (R / N) = 10 ↔ x = 10 * N / R)

theorem c10_true : c10 := fun _ _ _ hN hR _ => Ha.r3 hR hN

/-- `yuelu-qin-shu-p11-24` (Problem 11.24, slip 35 + C020311). "[The cun of one bundle['s circumference]]
multiplied by itself, multiplied also by the bu of one bundle, as dividend; the cun obtained multiplied by itself as
divisor; the dividend divided by the divisor gives one bu. Large hemp, multiply by 5; medium hemp, by 6; fine hemp,
by 7." Stated: the field `x` for a standard bundle (circumference `2πr`), when a field of `B` bu gives a bundle of
circumference `2πr'`, is in the ratio of the bundles' cross-sections (discs), `x / B = area(r) / area(r')`,
exactly when `x = (2πr)²·B/(2πr')²`. -/
def c11 : Prop :=
  ∀ B r r' x : ℝ, 0 < B → 0 < r → 0 < r' → 0 < x →
    (x / B = area (Metric.closedBall (0 : Pt) r) / area (Metric.closedBall (0 : Pt) r') ↔
      x = (2 * π * r) ^ 2 * B / (2 * π * r') ^ 2)

theorem c11_true : c11 := by
  intro B r r' x hB hr hr' _
  have hp := pi_pos.ne'
  have hr0 := hr'.ne'
  rw [Ha.area_cb r hr.le, Ha.area_cb r' hr'.le, div_eq_iff hB.ne',
    show (2 * π * r) ^ 2 * B / (2 * π * r') ^ 2 = π * r ^ 2 / (π * r' ^ 2) * B by field_simp]

/-- `yuelu-qin-shu-p11-28a` (Problem 11.28, slip 38). "To make the hemp field: the liang of one bundle as divisor;
the bu of one bundle multiplied by 15, multiplied by the liang, as dividend; dividing gives one bu." A bundle of
`W` liang grows on `B` bu; the field `x` that gives `15·T` liang (`T` the tax liang) satisfies `x·(W/B) = 15·T`
exactly when `x = B·15·T/W`. -/
def c12 : Prop :=
  ∀ B W T x : ℝ, 0 < B → 0 < W → 0 < T → 0 < x → (x * (W / B) = 15 * T ↔ x = B * 15 * T / W)

theorem c12_true : c12 := by
  intro B W T x hB hW _ _
  rw [Ha.r3 hW hB]
  constructor <;> intro h <;> rw [h] <;> ring

/-- `yuelu-qin-shu-p11-28b` (Problem 11.28, slips 38+39). "Method for the bu of reduced hemp: the tax field
multiplied by the liang of one bundle as dividend, the liang of the tax as divisor; dividing gives one bu." A tax
field of `F` bu yields `T` liang; the field `x` for a bundle of `W` liang satisfies `x·(T/F) = W` exactly when
`x = F·W/T`. -/
def c13 : Prop :=
  ∀ F W T x : ℝ, 0 < F → 0 < W → 0 < T → 0 < x → (x * (T / F) = W ↔ x = F * W / T)

theorem c13_true : c13 := by
  intro F W T x hF _ hT _
  rw [Ha.r3 hT hF, mul_comm W F]

/-- `elephantine-geometrical-ostraca-p12609-triangles` (P. 12609, ll. 1-5). "So the triangle ZPH is equilateral;
for the same reasons also HΣΘ, ΘTI, IYK, KΦZ. And ΡΣ is equal to HΘ, and we showed PH, ΣΘ equal; so each of the
triangles between [the circles] is equilateral ... So XP is a side of the hexagon, and ΨX of the decagon, so that
ΨP, ΨΣ are sides of the pentagon. So ΦP is equal to PΣ, and the triangles ΨΦP, ΨPΣ are equilateral; for these
reasons each of those having Ψ as apex is equilateral." Stated in the construction (conventions): every side of
the triangles between the circles and of the triangles with apex `Ψ` is the side of the pentagon in the circle. -/
def c14 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ k : ℕ,
    dist (Ha.Zv ρ k) (Ha.Zv ρ (k + 1)) = Ha.chord ρ (2 * π / 5) ∧
    dist (Ha.Zv ρ k) (Ha.Rv ρ k) = Ha.chord ρ (2 * π / 5) ∧
    dist (Ha.Rv ρ k) (Ha.Zv ρ (k + 1)) = Ha.chord ρ (2 * π / 5) ∧
    dist (Ha.Rv ρ k) (Ha.Rv ρ (k + 1)) = Ha.chord ρ (2 * π / 5) ∧
    dist (Ha.Psi ρ) (Ha.Rv ρ k) = Ha.chord ρ (2 * π / 5)

theorem c14_true : c14 := by
  intro ρ hρ k
  have hp := Ha.chord_nonneg hρ.le (2 * π / 5)
  refine ⟨Ha.deq hp ?_, Ha.deq hp ?_, Ha.deq hp ?_, Ha.deq hp ?_, Ha.deq hp ?_⟩ <;> rw [Ha.pent_sq]
  · rw [Ha.Zv, Ha.Zv, Ha.dcyl, show 2 * π * (k : ℝ) / 5 - 2 * π * ((k + 1 : ℕ) : ℝ) / 5 = -(2 * π / 5) by
      push_cast; ring, cos_neg, Ha.cos72]; ring
  · rw [Ha.Zv, Ha.Rv, Ha.dcyl, show 2 * π * (k : ℝ) / 5 - (2 * π * (k : ℝ) / 5 + π / 5) = -(π / 5) by ring,
      cos_neg, cos_pi_div_five]; ring
  · rw [Ha.Zv, Ha.Rv, Ha.dcyl, show 2 * π * (k : ℝ) / 5 + π / 5 - 2 * π * ((k + 1 : ℕ) : ℝ) / 5 = -(π / 5) by
      push_cast; ring, cos_neg, cos_pi_div_five]; ring
  · rw [Ha.Rv, Ha.Rv, Ha.dcyl, show 2 * π * (k : ℝ) / 5 + π / 5 - (2 * π * ((k + 1 : ℕ) : ℝ) / 5 + π / 5) =
      -(2 * π / 5) by push_cast; ring, cos_neg, Ha.cos72]; ring
  · rw [Ha.Psi, Ha.Rv, Ha.dcyl, Ha.dec_eq]; linear_combination (ρ ^ 2 / 4) * Ha.hs5

/-- `elephantine-geometrical-ostraca-p12609-apex` (P. 12609, ll. 6-11). "Again let ΛΩ be produced in a straight line
with ΛΨ, equal to the side of the decagon. Let ΛZ be drawn from the centre Λ, [a side] of the hexagon; and ΛΩ was
of the decagon, so ZΩ is of the pentagon; for these reasons the triangle ΩZH is equilateral, and for the same
reasons the solid figure ZHΘIKΩ is made of five equilateral triangles having their apex at Ω." Stated: `ΩZ` is the
pentagon side for every lower vertex, and each of the five triangles `ΩZH` at `Ω` (two consecutive lower vertices)
is equilateral with side the pentagon side (R10). -/
def c15 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ k : ℕ, dist (Ha.Om ρ) (Ha.Zv ρ k) = Ha.chord ρ (2 * π / 5) ∧
    dist (Ha.Zv ρ k) (Ha.Zv ρ (k + 1)) = Ha.chord ρ (2 * π / 5) ∧
    dist (Ha.Zv ρ (k + 1)) (Ha.Om ρ) = Ha.chord ρ (2 * π / 5)

theorem c15_true : c15 := by
  have h : ∀ ρ : ℝ, 0 < ρ → ∀ k : ℕ, dist (Ha.Om ρ) (Ha.Zv ρ k) = Ha.chord ρ (2 * π / 5) := by
    intro ρ hρ k
    refine Ha.deq (Ha.chord_nonneg hρ.le _) ?_
    rw [Ha.pent_sq, Ha.Om, Ha.Zv, Ha.dcyl, Ha.dec_eq]; linear_combination (ρ ^ 2 / 4) * Ha.hs5
  intro ρ hρ k
  exact ⟨h ρ hρ k, (c14_true ρ hρ k).1, (dist_comm _ _).trans (h ρ hρ (k + 1))⟩

/-- `elephantine-geometrical-ostraca-p12609-diameter` (P. 12609, ll. 12-14). "Two sides of the decagon and one of
the hexagon make up the diameter of the given sphere." Stated: `ΨΩ` is two decagon sides and a hexagon side, and
the sphere on the diameter `ΨΩ` passes through all twelve vertices. -/
def c16 : Prop :=
  ∀ ρ : ℝ, 0 < ρ →
    dist (Ha.Psi ρ) (Ha.Om ρ) = 2 * Ha.chord ρ (π / 5) + Ha.chord ρ (π / 3) ∧
    ∀ V ∈ Ha.verts ρ, dist (midpoint ℝ (Ha.Psi ρ) (Ha.Om ρ)) V = dist (Ha.Psi ρ) (Ha.Om ρ) / 2

theorem c16_true : c16 := by
  intro ρ hρ
  obtain ⟨h1, h2⟩ := Ha.sphere ρ hρ
  refine ⟨?_, fun V hV => by rw [h2 V hV, h1]⟩
  rw [h1, Ha.dec_eq, Ha.hex_eq]; ring

/-- `elephantine-geometrical-ostraca-p12609-square` (P. 12609, ll. 15-19). "And the diameter of the given sphere
is in square five times the radius of the circle containing the pentagon from which the icosahedron was
described." Stated outright (R16): the square on `ΨΩ`, the diameter of the sphere through the twelve vertices
(c16), is five times the square on the radius `ρ` of the pentagon's circle. -/
def c17 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → dist (Ha.Psi ρ) (Ha.Om ρ) ^ 2 = 5 * ρ ^ 2

theorem c17_true : c17 := by
  intro ρ hρ
  rw [(Ha.sphere ρ hρ).1, mul_pow, Ha.hs5]; ring

/-- `elephantine-geometrical-ostraca-p12002-pentagon` (P. 12002, ll. 1-14). "The proposition is proved, that the
side of the pentagon is in square [equal to] both the side of the hexagon in the circle AB and that of the
decagon." Stated: in any circle, a chord of central angle `2π/5` has square equal to the squares of chords of
central angles `π/3` and `π/5`. -/
def c18 : Prop :=
  ∀ (O P Q H H' D D' : Pt) (r : ℝ), 0 < r →
    dist P O = r → dist Q O = r → dist H O = r → dist H' O = r → dist D O = r → dist D' O = r →
    ∠ P O Q = 2 * π / 5 → ∠ H O H' = π / 3 → ∠ D O D' = π / 5 →
    dist P Q ^ 2 = dist H H' ^ 2 + dist D D' ^ 2

theorem c18_true : c18 := by
  intro O P Q H H' D D' r _ hP hQ hH hH' hD hD' a1 a2 a3
  have e1 := law_cos P O Q
  have e2 := law_cos H O H'
  have e3 := law_cos D O D'
  rw [hP, hQ, a1, Ha.cos72] at e1
  rw [hH, hH', a2, cos_pi_div_three] at e2
  rw [hD, hD', a3, cos_pi_div_five] at e3
  rw [sq, sq, sq, e1, e2, e3]; ring

/-- `aristaeus-comparison-of-five-figures-p1` (Hypsicles, [Elements XIV] prop. 2). "The same circle circumscribes
both the pentagon of the dodecahedron and the triangle of the icosahedron inscribed in the same sphere. This is
written by Aristaeus in the book entitled Comparison of the Five Figures ..." Stated (the mathematical claim): for
a regular icosahedron and a regular dodecahedron both inscribed in the sphere of radius `R`, the circle about the
centre of a triangular face through its vertices and the circle about the centre of a pentagonal face through its
vertices have the same radius. -/
def c20 : Prop :=
  ∀ R kI kD : ℝ, 0 < kI → 0 < kD →
    (∀ v ∈ Ha.icosaV, ‖kI • v‖ = R) → (∀ w ∈ Ha.dodecaV, ‖kD • w‖ = R) →
    ∃ r : ℝ,
      (∀ v ∈ ({Ha.P3 0 1 Ha.phi, Ha.P3 0 (-1) Ha.phi, Ha.P3 Ha.phi 0 1} : Set Ha.E3),
        dist (kI • Ha.ctr3 (Ha.P3 0 1 Ha.phi) (Ha.P3 0 (-1) Ha.phi) (Ha.P3 Ha.phi 0 1)) (kI • v) = r) ∧
      (∀ w ∈ ({Ha.P3 0 (Ha.phi - 1) Ha.phi, Ha.P3 0 (-(Ha.phi - 1)) Ha.phi, Ha.P3 1 (-1) 1,
          Ha.P3 Ha.phi 0 (Ha.phi - 1), Ha.P3 1 1 1} : Set Ha.E3),
        dist (kD • Ha.ctr5 (Ha.P3 0 (Ha.phi - 1) Ha.phi) (Ha.P3 0 (-(Ha.phi - 1)) Ha.phi) (Ha.P3 1 (-1) 1)
          (Ha.P3 Ha.phi 0 (Ha.phi - 1)) (Ha.P3 1 1 1)) (kD • w) = r)

theorem c20_true : c20 := by
  intro R kI kD hkI hkD hI hD
  have hφ := Ha.hphi
  have e1 := hI (Ha.P3 0 1 Ha.phi) (Set.mem_insert _ _)
  have e2 := hD (Ha.P3 1 1 1) (Set.mem_insert _ _)
  have s1 := Ha.n3 (kI * 0) (kI * 1) (kI * Ha.phi)
  have s2 := Ha.n3 (kD * 1) (kD * 1) (kD * 1)
  rw [← Ha.smulP3, e1] at s1
  rw [← Ha.smulP3, e2] at s2
  have hrel : kI ^ 2 * (Ha.phi ^ 2 + 1) = 3 * kD ^ 2 := by linear_combination s2 - s1
  have hcI : Ha.ctr3 (Ha.P3 0 1 Ha.phi) (Ha.P3 0 (-1) Ha.phi) (Ha.P3 Ha.phi 0 1) =
      Ha.P3 (Ha.phi / 3) 0 ((2 * Ha.phi + 1) / 3) := by
    ext i; fin_cases i <;> simp [Ha.ctr3, Ha.P3] <;> ring
  have hcD : Ha.ctr5 (Ha.P3 0 (Ha.phi - 1) Ha.phi) (Ha.P3 0 (-(Ha.phi - 1)) Ha.phi) (Ha.P3 1 (-1) 1)
      (Ha.P3 Ha.phi 0 (Ha.phi - 1)) (Ha.P3 1 1 1) = Ha.P3 ((2 + Ha.phi) / 5) 0 ((3 * Ha.phi + 1) / 5) := by
    ext i; fin_cases i <;> simp [Ha.ctr5, Ha.P3] <;> ring
  have hIv : ∀ v ∈ ({Ha.P3 0 1 Ha.phi, Ha.P3 0 (-1) Ha.phi, Ha.P3 Ha.phi 0 1} : Set Ha.E3),
      dist (Ha.P3 (Ha.phi / 3) 0 ((2 * Ha.phi + 1) / 3)) v ^ 2 = 4 / 3 := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> rw [Ha.d3]
    · linear_combination (2 / 9) * hφ
    · linear_combination (2 / 9) * hφ
    · linear_combination (8 / 9) * hφ
  have hDw : ∀ w ∈ ({Ha.P3 0 (Ha.phi - 1) Ha.phi, Ha.P3 0 (-(Ha.phi - 1)) Ha.phi, Ha.P3 1 (-1) 1,
      Ha.P3 Ha.phi 0 (Ha.phi - 1), Ha.P3 1 1 1} : Set Ha.E3),
      dist (Ha.P3 ((2 + Ha.phi) / 5) 0 ((3 * Ha.phi + 1) / 5)) w ^ 2 = (12 - 4 * Ha.phi) / 5 := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> rw [Ha.d3]
    · linear_combination (6 / 5) * hφ
    · linear_combination (6 / 5) * hφ
    · linear_combination (2 / 5) * hφ
    · linear_combination (4 / 5) * hφ
    · linear_combination (2 / 5) * hφ
  have v1 : Ha.P3 0 1 Ha.phi ∈ ({Ha.P3 0 1 Ha.phi, Ha.P3 0 (-1) Ha.phi, Ha.P3 Ha.phi 0 1} : Set Ha.E3) :=
    Set.mem_insert _ _
  refine ⟨kI * dist (Ha.P3 (Ha.phi / 3) 0 ((2 * Ha.phi + 1) / 3)) (Ha.P3 0 1 Ha.phi), ?_, ?_⟩
  · intro v hv
    rw [dist_smul₀, Real.norm_of_nonneg hkI.le, hcI]
    congr 1
    exact Ha.deq dist_nonneg (by rw [hIv v hv, hIv _ v1])
  · intro w hw
    rw [dist_smul₀, Real.norm_of_nonneg hkD.le, hcD]
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, hDw w hw, hIv _ v1]
    linear_combination (-(12 - 4 * Ha.phi) / 15) * hrel + (kI ^ 2 * (8 - 4 * Ha.phi) / 15) * hφ

/-- `philo-of-byzantium-belopoeica-c7-cube` (Philo, Bel. 7, p. 52). "Let there be given a straight line A, the
diameter, to which, for example, one must find another whose cube is double that of A. We set the double of it,
B, at right angles to it ... we draw a semicircle ... and take a straight ruler, and turn it about the angle until
the part of the ruler from the point where it cuts the line to the circumference is equal to the part from the
other cut to the angle ... then the cube on [the found line] is double." Read by Eutocius' report of the same
construction (c23): for a given line `AB` and `BC = 2·AB` at right angles, the ruler configuration exists, and the
found line `DA` (the mean next to `AB`) has cube double the cube of `AB`. -/
def c22 : Prop :=
  ∀ A B C : Pt, A ≠ B → inner ℝ (A - B) (C - B) = 0 → dist B C = 2 * dist A B →
    ∃ D Z E : Pt, Ha.ruler A B C D Z E ∧ dist D A ^ 3 = 2 * dist A B ^ 3

/-- `philo-of-byzantium-belopoeica-eut-26`: For A, B, C with AB perpendicular to BC, Philo's ruler configuration exists with BC:CZ = CZ:DA = DA:AB. -/
def c23 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ≠ B → inner ℝ (A - B) (C - B) = 0 →
    ∃ D Z E : Pt, Ha.ruler A B C D Z E ∧
      dist B C / dist C Z = dist C Z / dist D A ∧ dist C Z / dist D A = dist D A / dist A B

theorem c23_true : c23 := by
  intro A B C hAB hCB hperp
  obtain ⟨D, Z, E, ρ, hr, hρ, h3, hCZ, hDA⟩ :=
    Ha.philo B (A - B) (C - B) (sub_ne_zero.2 hAB) (sub_ne_zero.2 hCB) hperp
  have eA : B + (A - B) = A := by abel
  have eC : B + (C - B) = C := by abel
  rw [eA, eC] at hr
  rw [eC] at hCZ
  rw [eA] at hDA
  refine ⟨D, Z, E, hr, ?_⟩
  have ha : 0 < ‖A - B‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB)
  have hc : 0 < ‖C - B‖ := norm_pos_iff.2 (sub_ne_zero.2 hCB)
  rw [hCZ, hDA, dist_comm B C, dist_eq_norm C B, dist_eq_norm A B]
  constructor
  · rw [div_eq_div_iff (mul_pos hρ ha).ne' (div_pos hc hρ).ne', mul_div_assoc', div_eq_iff hρ.ne']
    linear_combination -h3
  · rw [div_eq_div_iff (div_pos hc hρ).ne' ha.ne', div_mul_div_comm, eq_div_iff (mul_ne_zero hρ.ne' hρ.ne')]
    linear_combination h3

theorem c22_true : c22 := by
  intro A B C hAB hperp h2
  have hCB : C ≠ B := by
    intro h; rw [h, dist_self] at h2; have := dist_pos.2 hAB; linarith
  obtain ⟨D, Z, E, ρ, hr, hρ, h3, -, hDA⟩ :=
    Ha.philo B (A - B) (C - B) (sub_ne_zero.2 hAB) (sub_ne_zero.2 hCB) hperp
  have eA : B + (A - B) = A := by abel
  have eC : B + (C - B) = C := by abel
  rw [eA, eC] at hr
  rw [eA] at hDA
  refine ⟨D, Z, E, hr, ?_⟩
  have ha : 0 < ‖A - B‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB)
  rw [dist_comm B C, dist_eq_norm C B, dist_eq_norm A B] at h2
  rw [hDA, dist_eq_norm A B, div_pow, div_eq_iff (pow_ne_zero 3 hρ.ne')]
  linear_combination (-‖C - B‖) * h3 + ρ ^ 3 * ‖A - B‖ ^ 2 * h2

/-- `philo-of-byzantium-belopoeica-c7-claim` (Philo, Bel. 7, p. 51). "It is possible from one only of the said
numbers, I mean the diameter of the 10-mina engine, to construct the diameters of the others by instrument, by the
multiplication of the cube, as we explained in the first book." The mathematics (R9): from a given diameter `d`,
for any ratio of weights `w' : w` there is a line `x` whose cube stands to the cube of `d` in that ratio (found
mechanically, so only its existence is asserted, R6). -/
def c21 : Prop := ∀ d w w' : ℝ, 0 < d → 0 < w → 0 < w' → ∃ x : ℝ, 0 < x ∧ x ^ 3 / d ^ 3 = w' / w

theorem c21_true : c21 := by
  intro d w w' hd hw hw'
  refine ⟨d * (w' / w) ^ ((1 : ℝ) / 3), by positivity, ?_⟩
  have h : ((w' / w) ^ ((1 : ℝ) / 3)) ^ 3 = w' / w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [mul_pow, h, mul_div_cancel_left₀ _ (pow_ne_zero 3 hd.ne')]

/-- `philo-of-byzantium-belopoeica-c13-14` (Philo, Bel. 13-14, pp. 54-55). "If we wish to make a full-size engine
from a small model ... one must make a ruler exactly equal in length to the missile of the model, divide it into 6
equal parts, one of these into 4, and one of those again into 4 ... " and transfer every part measured on it to a
like ruler for the full missile, so that all corresponding parts are in proportion. The mathematics (R9): measuring
each part `x` of the model in units of its missile `L` and laying off the same measure in units of the full missile
`L'` keeps every ratio of parts, and each part keeps its ratio to the missile. -/
def c24 : Prop :=
  ∀ L L' : ℝ, 0 < L → 0 < L' → ∀ x y : ℝ, 0 < x → 0 < y →
    (x / L * L') / (y / L * L') = x / y ∧ (x / L * L') / L' = x / L

theorem c24_true : c24 := by
  intro L L' hL hL' x y hx hy
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div_div_cancel_right₀ hL.ne', mul_div_mul_right _ _ hL'.ne']
  · rw [mul_div_assoc, div_self hL'.ne', mul_one]

end OldestOpen.Listed.r3u16
