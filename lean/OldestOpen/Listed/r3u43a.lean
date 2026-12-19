import Mathlib

/-!
# Listed claims, unit r3u43, half a (Adrastus of Aphrodisias, fragments in Theon of Smyrna, *Expositio*)

Conventions (stated once here):
* Planetary kinematics (c03-c06, c08-c10) is plane geometry in `ℂ`. The centre of the universe (the observer, θ) is
  `0`. Motion "against the universe" (eastward, from Aries toward Taurus) is the positive sense (increasing
  argument). Uniform motion has angular speed `1`, so a full turn takes time `2π`; "in the same time" means the same
  angular speed. `u` (with `‖u‖ = 1`) is the direction of the apogee (Theon's point α); the epicycle's centre starts
  at `d • u` on the concentric circle of radius `d`, and the epicycle has radius `r`.
  c03-c05 write the same model with concentric radius `R`, epicycle radius `r`, the epicycle's centre at angle
  `θ₀ + t` (apogee direction `u = e^{iθ₀}`); the apparent angular speed seen from θ is `Im (z' / z)`.
* As in the author's proofs, the planet's arc on the epicycle is measured from the epicycle's apogee, the point on
  the line from θ through the epicycle's centre: a planet moving on the epicycle "in the same sense as the carrier"
  has angle `+t` from that line, one moving "in the sense of the universe" angle `-t`.
* Where the planet "appears" is the direction from θ; the apparent arc on the zodiac between two moments is the
  difference of the arguments of the position relative to `u` (`arg (S t / u)`). Statements about which hypothesis
  "saves the phenomena", where the apogee lies in the zodiac (Gemini 5 1/2), or what is observed are physical and are
  not stated.
* Apparent angular motion (c09): a planet at `z` moving with velocity `v` turns, as seen from θ, at the rate
  `Im (conj z * v) / ‖z‖²`; its sign is the sign of `Im (conj z * v)`.
* Shadows (c12-c14) are taken in the plane through the centres of the two spheres (the text's figures; "this
  happening on every side" turns the figure about the line of centres). The light source has centre `a` and radius
  `R`, the lit body centre `b` and radius `r`, the bodies apart (`R + r < ‖b - a‖`). A bounding ray of the shadow is
  an external common tangent: a line `{X | Re (conj ν * X) = h}` with unit normal `ν` touching both circles with both
  on the same side, i.e. `Re (conj ν * a) - h = R` and `Re (conj ν * b) - h = r` (`Ha.ExtTangent`). The axis point
  `a + t (b - a)` lies at signed distance `Re (conj ν * (a + t (b - a))) - h` from that line.
  Each shadow record also states its conclusion in space (`EuclideanSpace ℝ (Fin 3)`): the umbra `Ha.umbra A a B b`
  of the lit ball (centre `B`, radius `b`) lit by the ball of centre `A`, radius `a`, is the set of points outside the
  lit ball that every segment from a luminous point meets the lit ball on the way to.
* Planes of circles (c11) live in `EuclideanSpace ℝ (Fin 3)` as affine subspaces with 2-dimensional direction.
* Musical intervals (c16-c21) are ratios of numbers, in `ℚ`: fourth `4 : 3`, fifth `3 : 2`, octave `2 : 1`, tone
  `9 : 8`, leimma `256 : 243`; composing intervals multiplies ratios, the difference of two intervals divides them.
  "Dividing an interval into two equal parts" means a ratio whose square is the given ratio.
* "Numbers" (c22, c24, c25) are positive naturals. Three terms are "in proportion" when `a : b = b : c`, i.e.
  `a * c = b * b`. Adrastus' resolution step is `Ha.resolve`: from the least extreme `m`, the middle `y` and the
  greatest extreme `M` it gives `(m, y - m, M - m - 2 (y - m))`.
-/

namespace OldestOpen.Listed.r3u43

open scoped Real ComplexConjugate

namespace Ha

lemma expI_half_pi : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

lemma expI_three_half_pi : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  have : ((3 * π / 2 : ℝ) : ℂ) * Complex.I = (π : ℂ) * Complex.I + ((π / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I, expI_half_pi]
  ring

lemma exp_mul_exp_neg (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add]
  push_cast
  ring_nf
  simp

/-- The motion of c04 and c08 (epicycle carried against the universe, planet on it in the sense of the universe,
same period) is the eccentric circle `u * (r + d e^{it})`. -/
lemma ecc_eq (d r : ℝ) (u : ℂ) (t : ℝ) :
    (d : ℂ) * u * Complex.exp ((t : ℂ) * Complex.I) +
        (r : ℂ) * (u * Complex.exp ((t : ℂ) * Complex.I)) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) =
      u * ((r : ℂ) + d * Complex.exp ((t : ℂ) * Complex.I)) := by
  linear_combination ((r : ℂ) * u) * exp_mul_exp_neg t

lemma norm_ofReal_nonneg (x : ℝ) (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  simp [abs_of_nonneg hx]

/-- A point moving uniformly round a circle covers the whole circle. -/
lemma range_circ (c w : ℂ) (D : ℝ) (hw : ‖w‖ = 1) (hD : 0 < D) :
    Set.range (fun t : ℝ => c + (D : ℂ) * w * Complex.exp ((t : ℂ) * Complex.I)) = Metric.sphere c D := by
  ext z
  simp only [Set.mem_range, Metric.mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨t, rfl⟩
    rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, hw,
      norm_ofReal_nonneg D hD.le]
    ring
  · intro hz
    have hw0 : w ≠ 0 := by intro h; simp [h] at hw
    have hDw : (D : ℂ) * w ≠ 0 := mul_ne_zero (by exact_mod_cast hD.ne') hw0
    set x := (z - c) / ((D : ℂ) * w) with hx
    have hn : ‖x‖ = 1 := by
      rw [hx, norm_div, norm_mul, hz, hw, norm_ofReal_nonneg D hD.le, mul_one, div_self hD.ne']
    have h := Complex.norm_mul_exp_arg_mul_I x
    rw [hn, Complex.ofReal_one, one_mul] at h
    refine ⟨Complex.arg x, ?_⟩
    rw [h, hx]
    field_simp
    ring

/-- Distances of a point on the circle `r + d e` (`‖e‖ = 1`) from the centre `0`. -/
lemma bnd (d r : ℝ) (e : ℂ) (hr : 0 < r) (hrd : r < d) (he : ‖e‖ = 1) :
    ‖(r : ℂ) + d * e‖ ≤ d + r ∧ d - r ≤ ‖(r : ℂ) + d * e‖ ∧
      (‖(r : ℂ) + d * e‖ = d + r → e = 1) ∧ (‖(r : ℂ) + d * e‖ = d - r → e = -1) := by
  have hd : 0 < d := lt_trans hr hrd
  have h1 : ‖e‖ ^ 2 = e.re ^ 2 + e.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hxy : e.re ^ 2 + e.im ^ 2 = 1 := by rw [← h1, he]; norm_num
  have h2 : ‖(r : ℂ) + d * e‖ ^ 2 = r ^ 2 + d ^ 2 + 2 * r * d * e.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    linear_combination d ^ 2 * hxy
  have hN0 := norm_nonneg ((r : ℂ) + d * e)
  generalize ‖(r : ℂ) + d * e‖ = N at h2 hN0 ⊢
  have hx1 : e.re ≤ 1 := by nlinarith [sq_nonneg e.im, sq_nonneg (e.re - 1)]
  have hx2 : -1 ≤ e.re := by nlinarith [sq_nonneg e.im, sq_nonneg (e.re + 1)]
  have hrd0 : 0 < r * d := mul_pos hr hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hrd0.le (by linarith : (0 : ℝ) ≤ 1 - e.re), (by linarith : (0 : ℝ) < d + r)]
  · nlinarith [mul_nonneg hrd0.le (by linarith : (0 : ℝ) ≤ e.re + 1), (by linarith : (0 : ℝ) < d - r)]
  · intro hEq
    have h3 : (r * d) * (e.re - 1) = 0 := by
      linear_combination (-1 / 2 : ℝ) * h2 + (1 / 2 : ℝ) * (N + d + r) * hEq
    have hx : e.re = 1 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hrd0.ne'
      · linarith
    have hy : e.im = 0 := by nlinarith [sq_nonneg e.im]
    exact Complex.ext (by simp [hx]) (by simp [hy])
  · intro hEq
    have h3 : (r * d) * (e.re + 1) = 0 := by
      linear_combination (-1 / 2 : ℝ) * h2 + (1 / 2 : ℝ) * (N + d - r) * hEq
    have hx : e.re = -1 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hrd0.ne'
      · linarith
    have hy : e.im = 0 := by nlinarith [sq_nonneg e.im]
    exact Complex.ext (by simp [hx]) (by simp [hy])

/-- Greatest and least distance from `0` of a circle with centre `p` (`‖p‖ = a`) and radius `s`. -/
lemma extremes (p : ℂ) (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (hp : ‖p‖ = a) :
    IsGreatest ((‖·‖) '' Metric.sphere p s) (a + s) ∧ IsLeast ((‖·‖) '' Metric.sphere p s) |a - s| := by
  have hq : ‖((s / a : ℝ) : ℂ) * p‖ = s := by
    rw [norm_mul, norm_ofReal_nonneg _ (div_pos hs ha).le, hp]; field_simp
  refine ⟨⟨⟨p + ((s / a : ℝ) : ℂ) * p, ?_, ?_⟩, ?_⟩, ⟨⟨p - ((s / a : ℝ) : ℂ) * p, ?_, ?_⟩, ?_⟩⟩
  · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, hq]
  · show ‖p + ((s / a : ℝ) : ℂ) * p‖ = a + s
    rw [show p + ((s / a : ℝ) : ℂ) * p = ((1 + s / a : ℝ) : ℂ) * p by push_cast; ring, norm_mul,
      norm_ofReal_nonneg _ (by positivity), hp]
    field_simp
  · rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have := norm_sub_norm_le z p
    simp only
    linarith
  · rw [Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, hq]
  · show ‖p - ((s / a : ℝ) : ℂ) * p‖ = |a - s|
    rw [show p - ((s / a : ℝ) : ℂ) * p = ((1 - s / a : ℝ) : ℂ) * p by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, hp, ← abs_of_pos ha, ← abs_mul, abs_of_pos ha]
    congr 1
    field_simp
  · rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have h1 := norm_sub_norm_le p z
    have h2 := norm_sub_le z p
    rw [norm_sub_rev] at h1
    simp only
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- External common tangent line `{X | Re (conj ν * X) = h}` of the circles `(a, R)` and `(b, r)`, both circles on
the same side of it. -/
def ExtTangent (a b : ℂ) (R r : ℝ) (ν : ℂ) (h : ℝ) : Prop :=
  ‖ν‖ = 1 ∧ (conj ν * a).re - h = R ∧ (conj ν * b).re - h = r

lemma lin (ν a b : ℂ) (t : ℝ) :
    (conj ν * (a + (t : ℂ) * (b - a))).re = (conj ν * a).re + t * ((conj ν * b).re - (conj ν * a).re) := by
  rw [mul_add, Complex.add_re, mul_left_comm, Complex.re_ofReal_mul, mul_sub, Complex.sub_re]

/-- Adrastus' resolution step: least extreme `m`, middle `y`, greatest extreme `M` give
`(m, y - m, M - m - 2 (y - m))`. -/
def resolve (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (min x.1 x.2.2, x.2.1 - min x.1 x.2.2, max x.1 x.2.2 - min x.1 x.2.2 - 2 * (x.2.1 - min x.1 x.2.2))

lemma core (m b M : ℕ) (hm : 0 < m) (hlt : m < M) (h : m * M = b * b) :
    m < b ∧ b < M ∧ 2 * b < M + m := by
  have hZ : (m : ℤ) * M = b * b := by exact_mod_cast h
  have hlt' : (m : ℤ) < M := by exact_mod_cast hlt
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_⟩
  · have : (m : ℤ) < b := by nlinarith
    exact_mod_cast this
  · have : (b : ℤ) < M := by nlinarith
    exact_mod_cast this
  · have : 2 * (b : ℤ) < M + m := by nlinarith [mul_pos (sub_pos.2 hlt') (sub_pos.2 hlt')]
    exact_mod_cast this

lemma step (a b c : ℕ) (ha : 0 < a) (hc : 0 < c) (h : a * c = b * b) (hne : a ≠ c) :
    0 < (resolve (a, b, c)).1 ∧ 0 < (resolve (a, b, c)).2.1 ∧ 0 < (resolve (a, b, c)).2.2 ∧
      (resolve (a, b, c)).1 * (resolve (a, b, c)).2.2 = (resolve (a, b, c)).2.1 * (resolve (a, b, c)).2.1 ∧
      ((resolve (a, b, c)).1, (resolve (a, b, c)).1 + (resolve (a, b, c)).2.1,
        (resolve (a, b, c)).1 + 2 * (resolve (a, b, c)).2.1 + (resolve (a, b, c)).2.2) = (min a c, b, max a c) ∧
      (resolve (a, b, c)).1 + (resolve (a, b, c)).2.1 + (resolve (a, b, c)).2.2 < a + b + c := by
  have hmM : min a c * max a c = b * b ∧ min a c + max a c = a + c ∧ min a c < max a c ∧ 0 < min a c := by
    rcases le_total a c with hac | hca
    · rw [min_eq_left hac, max_eq_right hac]; exact ⟨h, rfl, lt_of_le_of_ne hac hne, ha⟩
    · rw [min_eq_right hca, max_eq_left hca]
      exact ⟨by rw [mul_comm]; exact h, add_comm _ _, lt_of_le_of_ne hca (Ne.symm hne), hc⟩
  obtain ⟨hprod, hsum, hlt, hm⟩ := hmM
  obtain ⟨h1, h2, h3⟩ := core _ _ _ hm hlt hprod
  simp only [resolve]
  generalize min a c = m at *
  generalize max a c = M at *
  refine ⟨hm, by omega, by omega, ?_, ?_, by omega⟩
  · have hZ : (m : ℤ) * M = b * b := by exact_mod_cast hprod
    have e1 : ((b - m : ℕ) : ℤ) = b - m := by push_cast [h1.le]; ring
    have e2 : ((M - m - 2 * (b - m) : ℕ) : ℤ) = M + m - 2 * b := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hlt.le]; push_cast [h1.le]; ring
    have : (m : ℤ) * ((M - m - 2 * (b - m) : ℕ) : ℤ) = ((b - m : ℕ) : ℤ) * ((b - m : ℕ) : ℤ) := by
      rw [e1, e2]; linear_combination hZ
    exact_mod_cast this
  · rw [show m + (b - m) = b by omega, show m + 2 * (b - m) + (M - m - 2 * (b - m)) = M by omega]

lemma terminates : ∀ s a b c : ℕ, a + b + c ≤ s → 0 < a → 0 < b → 0 < c → a * c = b * b →
    ∃ n, (resolve^[n] (a, b, c)).1 = (resolve^[n] (a, b, c)).2.1 ∧
      (resolve^[n] (a, b, c)).2.1 = (resolve^[n] (a, b, c)).2.2 := by
  intro s
  induction s with
  | zero => intro a b c hs ha; omega
  | succ s ih =>
    intro a b c hs ha hb hc h
    by_cases hac : a = c
    · subst hac
      have hba : b = a := (Nat.mul_self_inj.mp h.symm)
      exact ⟨0, by simp [hba]⟩
    · obtain ⟨p1, p2, p3, pr, -, lt⟩ := step a b c ha hc h hac
      obtain ⟨n, hn⟩ := ih (resolve (a, b, c)).1 (resolve (a, b, c)).2.1 (resolve (a, b, c)).2.2
        (by omega) p1 p2 p3 pr
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hn

lemma no_sqrt_superparticular (n : ℕ) (hn : 1 ≤ n) : ¬ ∃ q : ℚ, q * q = ((n : ℚ) + 1) / n := by
  rintro ⟨q, hq⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq' : (q : ℝ) * q = ((n : ℝ) + 1) / n := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at this
    exact this
  have hx : ((q : ℝ) * n) ^ 2 = (((n : ℤ) * (n + 1) : ℤ) : ℝ) := by
    rw [show ((q : ℝ) * n) ^ 2 = ((q : ℝ) * q) * n * n by ring, hq']
    push_cast
    field_simp
  have hirr := irrational_nrt_of_notint_nrt 2 _ hx ?_ two_pos
  · exact hirr ⟨q * n, by push_cast; ring⟩
  · rintro ⟨y, hy⟩
    rw [hy] at hx
    have hy2 : y ^ 2 = (n : ℤ) * (n + 1) := by exact_mod_cast hx
    have hk : |y| ^ 2 = y ^ 2 := sq_abs y
    have hk0 : 0 ≤ |y| := abs_nonneg y
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℤ) < |y| := by nlinarith
    have h2 : |y| < (n : ℤ) + 1 := by nlinarith
    omega

private lemma hasDerivAt_expI_add (θ t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (((θ : ℂ) + (s : ℂ)) * Complex.I))
      (Complex.exp (((θ : ℂ) + t) * Complex.I) * Complex.I) t := by
  have h1 : HasDerivAt (fun s : ℂ => ((θ : ℂ) + s) * Complex.I) Complex.I (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_add (θ : ℂ)).mul_const Complex.I
  exact h1.cexp.comp_ofReal

private lemma hasDerivAt_expI_sub (θ t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (((θ : ℂ) - (s : ℂ)) * Complex.I))
      (Complex.exp (((θ : ℂ) - t) * Complex.I) * (-Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℂ => ((θ : ℂ) - s) * Complex.I) (-Complex.I) (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_sub (θ : ℂ)).mul_const Complex.I
  exact h1.cexp.comp_ofReal

private lemma expI_two_pi : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
  push_cast; exact Complex.exp_two_pi_mul_I

private lemma arg_gt_half {a : ℂ} (h1 : a.re < 0) (h2 : 0 ≤ a.im) : π / 2 < Complex.arg a := by
  have hne : Complex.arg a ≠ π / 2 := by
    intro h; rw [Complex.arg_eq_pi_div_two_iff] at h; linarith [h.1]
  have hge : ¬ Complex.arg a < π / 2 := by
    rw [Complex.arg_lt_pi_div_two_iff]
    rintro (h | h | h)
    · linarith
    · linarith
    · rw [h] at h1; simp at h1
  exact lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hne)

private lemma arg_lt_half {a : ℂ} (h : 0 < a.re) : Complex.arg a < π / 2 :=
  Complex.arg_lt_pi_div_two_iff.mpr (Or.inl h)

private lemma re_div' (a b : ℂ) : (a / b).re = (a.re * b.re + a.im * b.im) / Complex.normSq b := by
  rw [Complex.div_re, add_div]

private lemma im_div' (a b : ℂ) : (a / b).im = (a.im * b.re - a.re * b.im) / Complex.normSq b := by
  rw [Complex.div_im, sub_div]

private lemma ne_zero_of_re {b : ℂ} (h : b.re ≠ 0) : b ≠ 0 := by
  rintro rfl; simp at h

/-- A point moves uniformly; `‖r e^{it}‖ < R` keeps `R + r e^{it}` away from `0`. -/
private lemma add_expI_ne (R r t : ℝ) (hr : 0 ≤ r) (hrR : r < R) :
    (R : ℂ) + r * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have h' := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_ofReal_nonneg _ (hr.trans hrR.le),
    norm_ofReal_nonneg _ hr] at h'
  linarith

private lemma expI_add_ne (R r t : ℝ) (hr : 0 ≤ r) (hrR : r < R) :
    (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) + r ≠ 0 := by
  intro h
  have h' := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_ofReal_nonneg _ (hr.trans hrR.le),
    norm_ofReal_nonneg _ hr] at h'
  linarith

/-- A circle about `p` (`‖p‖ = a`, radius `s`) meets the circle about `0` of any radius between `|a - s|` and
`a + s`. -/
private lemma meets (p : ℂ) (a s ρ : ℝ) (ha : 0 < a) (hs : 0 < s) (hp : ‖p‖ = a) (h1 : |a - s| ≤ ρ)
    (h2 : ρ ≤ a + s) : (Metric.sphere p s ∩ Metric.sphere 0 ρ).Nonempty := by
  obtain ⟨⟨⟨x, hx, hxn⟩, -⟩, ⟨⟨y, hy, hyn⟩, -⟩⟩ := extremes p a s ha hs hp
  have hxn' : ‖x‖ = a + s := hxn
  have hyn' : ‖y‖ = |a - s| := hyn
  have hconn : IsPreconnected (Metric.sphere p s) :=
    (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) p hs.le).isPreconnected
  have hmem : ρ ∈ Set.Icc ‖y‖ ‖x‖ := ⟨by rw [hyn']; exact h1, by rw [hxn']; exact h2⟩
  obtain ⟨z, hz, hzn⟩ := hconn.intermediate_value hy hx continuous_norm.continuousOn hmem
  exact ⟨z, hz, by rw [mem_sphere_zero_iff_norm]; exact hzn⟩

/-- The umbra cast by the ball of centre `B`, radius `b`, lit by the ball of centre `A`, radius `a`: the points
outside the lit ball that no ray from the luminous ball reaches (every segment from a luminous point to the point
meets the lit ball). -/
private def umbra (A : EuclideanSpace ℝ (Fin 3)) (a : ℝ) (B : EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {X | X ∉ Metric.closedBall B b ∧
    ∀ L ∈ Metric.closedBall A a, ∃ Y ∈ Metric.closedBall B b, Y ∈ segment ℝ L X}

/-- A ratio's base (pythmen): the least pair of numbers in that ratio. -/
private def IsBase (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ c d : ℕ, 0 < c → 0 < d → c * b = d * a → a ≤ c ∧ b ≤ d

end Ha

open Ha

/-! adrastus-of-aphrodisias-mathematical-fragments-a51 (Theon, Expositio p. 158 H.). "And θμ is the distance between
the centres of the universe and of the sun's circle. So the circle εζηκ is given in position and magnitude; and the
ratio of θμ to μν is found, through the treatise on distances and sizes, to be very nearly as 1 to 24."
Not statable: an observed astronomical parameter (the sun's eccentricity), taken from Hipparchus' treatise. -/

/-- adrastus-of-aphrodisias-mathematical-fragments-a53 (Theon, Expositio p. 161-162 H.). "Let it be carried first
contrary to the universe but in the same sense as its own circle [the epicycle's carrier] … the centre μ is carried
uniformly a quarter arc μο … and the sun, carried in the same sense, likewise a quarter arc εζ of εζηκ; it will be at
π and will appear to us at σ, and will seem to have traversed the arc αβσ of the zodiac, greater than a quadrant …
then σγ less than a quadrant … γω less than a quadrant … ωδα greater … So carried thus it will seem to move fastest
about Gemini [the apogee] and slowest about Sagittarius [the perigee]; but the contrary appears."
Stated: the epicycle's centre on the concentric of radius `R` at angle `θ₀ + t`, the sun on the epicycle of radius
`r < R` at angle `t` from the epicycle's apogee (same sense, same period), starting at the apogee: the apparent arcs
of the four quarter-periods are greater, less, less, greater than a quadrant, and the apparent angular speed seen
from θ (`Im (z' / z)`) is greatest at the apogee (`t = 0`) and least at the perigee (`t = π`). -/
def c03 : Prop :=
  ∀ R r θ₀ : ℝ, 0 < r → r < R →
    let z : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp (((θ₀ : ℂ) + t) * Complex.I) +
      (r : ℂ) * Complex.exp (((θ₀ : ℂ) + t) * Complex.I) * Complex.exp ((((0 : ℝ) : ℂ) + t) * Complex.I)
    π / 2 < Complex.arg (z (π / 2) / z 0) ∧ Complex.arg (z π / z (π / 2)) < π / 2 ∧
    Complex.arg (z (3 * π / 2) / z π) < π / 2 ∧ π / 2 < Complex.arg (z (2 * π) / z (3 * π / 2)) ∧
    ∀ t, (deriv z t / z t).im ≤ (deriv z 0 / z 0).im ∧ (deriv z π / z π).im ≤ (deriv z t / z t).im

theorem c03_true : c03 := by
  intro R r θ₀ hr hrR z
  have hR : 0 < R := hr.trans hrR
  have hG0 : Complex.exp ((θ₀ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hE : ∀ t : ℝ, Complex.exp (((θ₀ : ℂ) + t) * Complex.I) =
      Complex.exp ((θ₀ : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) := by
    intro t; rw [add_mul, Complex.exp_add]
  have hz : ∀ t : ℝ, z t = Complex.exp ((θ₀ : ℂ) * Complex.I) *
      (Complex.exp ((t : ℂ) * Complex.I) * ((R : ℂ) + r * Complex.exp ((t : ℂ) * Complex.I))) := by
    intro t; simp only [z, hE, Complex.ofReal_zero, zero_add]; ring
  have hw := fun t => add_expI_ne R r t hr.le hrR
  have hratio : ∀ t : ℝ, deriv z t / z t = Complex.I *
      (((R : ℂ) + 2 * r * Complex.exp ((t : ℂ) * Complex.I)) / ((R : ℂ) + r * Complex.exp ((t : ℂ) * Complex.I))) := by
    intro t
    have hd : HasDerivAt z _ t :=
      ((hasDerivAt_expI_add θ₀ t).const_mul (R : ℂ)).add
        (((hasDerivAt_expI_add θ₀ t).const_mul (r : ℂ)).mul (hasDerivAt_expI_add 0 t))
    rw [hd.deriv, hz t, mul_div_assoc', div_eq_div_iff
      (mul_ne_zero hG0 (mul_ne_zero (Complex.exp_ne_zero _) (hw t))) (hw t)]
    simp only [hE, Complex.ofReal_zero, zero_add]
    ring
  have hsp : ∀ t : ℝ, (deriv z t / z t).im =
      (R ^ 2 + 3 * R * r * Real.cos t + 2 * r ^ 2) / (R ^ 2 + 2 * R * r * Real.cos t + r ^ 2) := by
    intro t
    rw [hratio t, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, re_div']
    congr 1
    · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      linear_combination (2 * r ^ 2) * Real.sin_sq_add_cos_sq t
    · rw [Complex.normSq_apply]
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
  have hden : ∀ t : ℝ, 0 < R ^ 2 + 2 * R * r * Real.cos t + r ^ 2 := by
    intro t
    nlinarith [Real.neg_one_le_cos t, mul_pos hR hr, sq_nonneg (R - r), sub_pos.2 hrR]
  have hRr : 0 ≤ R * r * (R ^ 2 - r ^ 2) := by
    have : 0 ≤ R ^ 2 - r ^ 2 := by nlinarith
    positivity
  refine ⟨?_, ?_, ?_, ?_, fun t => ⟨?_, ?_⟩⟩
  · rw [hz, hz, mul_div_mul_left _ _ hG0, expI_half_pi, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    apply arg_gt_half
    · rw [re_div']
      refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.2 (ne_zero_of_re (ne_of_gt ?_)))
      · (simp; nlinarith)
      · simp; linarith
    · rw [im_div']
      refine div_nonneg ?_ (Complex.normSq_nonneg _)
      (simp; nlinarith)
  · rw [hz, hz, mul_div_mul_left _ _ hG0, expI_half_pi, Complex.exp_pi_mul_I]
    apply arg_lt_half
    rw [re_div']
    refine div_pos ?_ (Complex.normSq_pos.2 (ne_zero_of_re (ne_of_lt ?_)))
    · (simp; nlinarith)
    · simp; linarith
  · rw [hz, hz, mul_div_mul_left _ _ hG0, expI_three_half_pi, Complex.exp_pi_mul_I]
    apply arg_lt_half
    rw [re_div']
    refine div_pos ?_ (Complex.normSq_pos.2 (ne_zero_of_re (ne_of_lt ?_)))
    · (simp; nlinarith)
    · simp; linarith
  · rw [hz, hz, mul_div_mul_left _ _ hG0, expI_three_half_pi, expI_two_pi]
    apply arg_gt_half
    · rw [re_div']
      refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.2 (ne_zero_of_re (ne_of_lt ?_)))
      · (simp; nlinarith)
      · simp; linarith
    · rw [im_div']
      refine div_nonneg ?_ (Complex.normSq_nonneg _)
      (simp; nlinarith)
  · rw [hsp, hsp, Real.cos_zero, div_le_div_iff₀ (hden t) (by nlinarith)]
    nlinarith [mul_nonneg hRr (sub_nonneg.2 (Real.cos_le_one t))]
  · rw [hsp, hsp, Real.cos_pi, div_le_div_iff₀ (by nlinarith) (hden t)]
    nlinarith [mul_nonneg hRr (by linarith [Real.neg_one_le_cos t] : (0 : ℝ) ≤ Real.cos t + 1)]

/-- adrastus-of-aphrodisias-mathematical-fragments-a54 (Theon, Expositio p. 163-165 H.). "It remains, the epicycle
being carried contrary to the universe, that the sun is carried on the epicycle in the same sense as the fixed stars
… the centre carried a quarter arc μο … the sun the similar arc εκ; it will be at λ and appear at σ … it will seem to
have traversed the arc ασ of the zodiac, less [than a quadrant] … then σβγ, greater than a quadrant … γδω greater …
ωα less … it will seem to move slowest and to be least in size about Gemini 5 1/2, and to move fastest and be
greatest about the same degree of Sagittarius."
Stated: the epicycle's centre on the concentric of radius `R` at angle `θ₀ + t`, the sun on the epicycle of radius
`r < R` at angle `-t` from the epicycle's apogee (sense of the universe, same period), starting at the apogee: the
four apparent quarter-arcs are less, greater, greater, less than a quadrant; the apparent angular speed seen from θ
(`Im (z' / z)`) is least at the apogee and greatest at the perigee; and the sun is farthest (appears least) at the
apogee and nearest (appears greatest) at the perigee. -/
def c04 : Prop :=
  ∀ R r θ₀ : ℝ, 0 < r → r < R →
    let z : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp (((θ₀ : ℂ) + t) * Complex.I) +
      (r : ℂ) * Complex.exp (((θ₀ : ℂ) + t) * Complex.I) * Complex.exp ((((0 : ℝ) : ℂ) - t) * Complex.I)
    Complex.arg (z (π / 2) / z 0) < π / 2 ∧ π / 2 < Complex.arg (z π / z (π / 2)) ∧
    π / 2 < Complex.arg (z (3 * π / 2) / z π) ∧ Complex.arg (z (2 * π) / z (3 * π / 2)) < π / 2 ∧
    (∀ t, (deriv z 0 / z 0).im ≤ (deriv z t / z t).im ∧ (deriv z t / z t).im ≤ (deriv z π / z π).im) ∧
    (∀ t, ‖z π‖ ≤ ‖z t‖ ∧ ‖z t‖ ≤ ‖z 0‖)

theorem c04_true : c04 := by
  intro R r θ₀ hr hrR z
  have hR : 0 < R := hr.trans hrR
  have hG0 : Complex.exp ((θ₀ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hE : ∀ t : ℝ, Complex.exp (((θ₀ : ℂ) + t) * Complex.I) =
      Complex.exp ((θ₀ : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) := by
    intro t; rw [add_mul, Complex.exp_add]
  have heF : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I) = 1 := by
    intro t
    rw [← Complex.exp_add, show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
  have hz : ∀ t : ℝ, z t = Complex.exp ((θ₀ : ℂ) * Complex.I) *
      ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) + r) := by
    intro t; simp only [z, hE, Complex.ofReal_zero, zero_sub]
    linear_combination ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) * heF t
  have hw := fun t => expI_add_ne R r t hr.le hrR
  have hratio : ∀ t : ℝ, deriv z t / z t = Complex.I *
      (((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) / ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) + r)) := by
    intro t
    have hd : HasDerivAt z _ t :=
      ((hasDerivAt_expI_add θ₀ t).const_mul (R : ℂ)).add
        (((hasDerivAt_expI_add θ₀ t).const_mul (r : ℂ)).mul (hasDerivAt_expI_sub 0 t))
    rw [hd.deriv, hz t, mul_div_assoc', div_eq_div_iff (mul_ne_zero hG0 (hw t)) (hw t)]
    simp only [hE, Complex.ofReal_zero, zero_sub]
    ring
  have hsp : ∀ t : ℝ, (deriv z t / z t).im =
      (R ^ 2 + R * r * Real.cos t) / (R ^ 2 + 2 * R * r * Real.cos t + r ^ 2) := by
    intro t
    rw [hratio t, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, re_div']
    congr 1
    · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      linear_combination R ^ 2 * Real.sin_sq_add_cos_sq t
    · rw [Complex.normSq_apply]
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      linear_combination R ^ 2 * Real.sin_sq_add_cos_sq t
  have hden : ∀ t : ℝ, 0 < R ^ 2 + 2 * R * r * Real.cos t + r ^ 2 := by
    intro t
    nlinarith [Real.neg_one_le_cos t, mul_pos hR hr, sq_nonneg (R - r), sub_pos.2 hrR]
  have hRr : 0 ≤ R * r * (R ^ 2 - r ^ 2) := by
    have : 0 ≤ R ^ 2 - r ^ 2 := by nlinarith
    positivity
  have hN : ∀ t : ℝ, ‖z t‖ ^ 2 = R ^ 2 + 2 * R * r * Real.cos t + r ^ 2 := by
    intro t
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination R ^ 2 * Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_, ?_, ?_, fun t => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩⟩
  · rw [hz, hz, mul_div_mul_left _ _ hG0, expI_half_pi, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    apply arg_lt_half
    rw [re_div']
    refine div_pos ?_ (Complex.normSq_pos.2 (ne_zero_of_re (ne_of_gt ?_)))
    · (simp <;> nlinarith)
    · simp <;> linarith
  · rw [hz, hz, mul_div_mul_left _ _ hG0, expI_half_pi, Complex.exp_pi_mul_I]
    apply arg_gt_half
    · rw [re_div']
      refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.2 (ne_zero_of_re (ne_of_gt ?_)))
      · (simp <;> nlinarith)
      · simp <;> linarith
    · rw [im_div']
      refine div_nonneg ?_ (Complex.normSq_nonneg _)
      (simp <;> nlinarith)
  · rw [hz, hz, mul_div_mul_left _ _ hG0, expI_three_half_pi, Complex.exp_pi_mul_I]
    apply arg_gt_half
    · rw [re_div']
      refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.2 (ne_zero_of_re (ne_of_lt ?_)))
      · (simp <;> nlinarith)
      · simp <;> linarith
    · rw [im_div']
      refine div_nonneg ?_ (Complex.normSq_nonneg _)
      (simp <;> nlinarith)
  · rw [hz, hz, mul_div_mul_left _ _ hG0, expI_three_half_pi, expI_two_pi]
    apply arg_lt_half
    rw [re_div']
    refine div_pos ?_ (Complex.normSq_pos.2 (ne_zero_of_re (ne_of_gt ?_)))
    · (simp <;> nlinarith)
    · simp <;> linarith
  · rw [hsp, hsp, Real.cos_zero, div_le_div_iff₀ (by nlinarith) (hden t)]
    nlinarith [mul_nonneg hRr (sub_nonneg.2 (Real.cos_le_one t))]
  · rw [hsp, hsp, Real.cos_pi, div_le_div_iff₀ (hden t) (by nlinarith)]
    nlinarith [mul_nonneg hRr (by linarith [Real.neg_one_le_cos t] : (0 : ℝ) ≤ Real.cos t + 1)]
  · have hge : ‖z π‖ ^ 2 ≤ ‖z t‖ ^ 2 := by
      rw [hN, hN, Real.cos_pi]
      nlinarith [mul_nonneg (mul_pos hR hr).le (by linarith [Real.neg_one_le_cos t] : (0 : ℝ) ≤ Real.cos t + 1)]
    nlinarith [hge, norm_nonneg (z t), norm_nonneg (z π)]
  · have hge : ‖z t‖ ^ 2 ≤ ‖z 0‖ ^ 2 := by
      rw [hN, hN, Real.cos_zero]
      nlinarith [mul_nonneg (mul_pos hR hr).le (sub_nonneg.2 (Real.cos_le_one t))]
    nlinarith [hge, norm_nonneg (z t), norm_nonneg (z 0)]

/-- adrastus-of-aphrodisias-mathematical-fragments-a56 (Theon, Expositio p. 166-171 H.). "I say that, the centre μ
being moved round the concentric circle μονξ uniformly, contrary to the universe, and carrying the epicycle with it,
the sun, traversing the epicycle εκηζ uniformly in equal time, in the same sense as the universe, will describe also
the eccentric circle, equal to the concentric μονξ."
Stated: the epicycle's centre at angle `θ₀ + t` on the concentric of radius `R`, the sun on the epicycle of radius
`r < R` at angle `φ₀ - t` from the epicycle's apogee; then the sun moves uniformly, in the same time, on a circle of
radius `R` (equal to the concentric) whose centre `c` lies at distance `r` from θ, as the author's proof constructs
it (θη equal to the epicycle's radius). -/
def c05 : Prop :=
  ∀ R r θ₀ φ₀ : ℝ, 0 < r → r < R →
    ∃ (c : ℂ) (α : ℝ), ‖c‖ = r ∧ ∀ t : ℝ,
      (R : ℂ) * Complex.exp (((θ₀ : ℂ) + t) * Complex.I) +
          (r : ℂ) * Complex.exp (((θ₀ : ℂ) + t) * Complex.I) * Complex.exp (((φ₀ : ℂ) - t) * Complex.I) =
        c + (R : ℂ) * Complex.exp (((α : ℂ) + t) * Complex.I)

theorem c05_true : c05 := by
  intro R r θ₀ φ₀ hr _
  refine ⟨(r : ℂ) * Complex.exp (((θ₀ + φ₀ : ℝ) : ℂ) * Complex.I), θ₀, ?_, fun t => ?_⟩
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_ofReal_nonneg r hr.le]
  · have h : Complex.exp (((θ₀ : ℂ) + t) * Complex.I) * Complex.exp (((φ₀ : ℂ) - t) * Complex.I) =
        Complex.exp (((θ₀ + φ₀ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (r : ℂ) * h

/-- adrastus-of-aphrodisias-mathematical-fragments-a57 (Theon, Expositio p. 171-172 H.). "Let the converse also be
shown … the sun's eccentric circle ελυξ, its apogee ε, its centre η on αθ; with centre θ and radius ηε draw the
circle μονξ, and with centre μ and radius με the circle εζηκ, which will be the same as the epicycle. I say that the
sun, moving uniformly on the eccentric ελυξ, will incidentally describe the epicycle εζηκ carried uniformly on μονξ
in the same time as the sun."
Stated: the sun at `r u + D u e^{it}` on the eccentric (centre at distance `r` from θ, radius `D`, starting at the
apogee); the epicycle's centre `D u e^{it}` on the concentric of radius `D`, same period; then at every time the sun
is on the epicycle of radius `r` about that centre, at the arc `t` from the epicycle's apogee, in the opposite
sense. -/
def c06 : Prop :=
  ∀ (D r : ℝ) (u : ℂ), 0 < D → 0 < r → ‖u‖ = 1 →
    let S : ℝ → ℂ := fun t => (r : ℂ) * u + (D : ℂ) * u * Complex.exp ((t : ℂ) * Complex.I)
    let C : ℝ → ℂ := fun t => (D : ℂ) * u * Complex.exp ((t : ℂ) * Complex.I)
    ∀ t : ℝ, ‖S t - C t‖ = r ∧
      S t = C t + (r : ℂ) * (u * Complex.exp ((t : ℂ) * Complex.I)) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)

theorem c06_true : c06 := by
  intro D r u hD hr hu1 S C t
  simp only [S, C]
  constructor
  · rw [add_sub_cancel_right, norm_mul, hu1, norm_ofReal_nonneg r hr.le, mul_one]
  · linear_combination (-(r : ℂ) * u) * exp_mul_exp_neg t

/-! adrastus-of-aphrodisias-mathematical-fragments-a61 (Theon, Expositio p. 175-177 H.). "If we conceive a circle
κπρ drawn with centre θ and radius θκ, equal to the epicycle of the other hypothesis, carried about θ and carrying
the eccentric's centre κ contrary to the universe in some time, and the eccentric ελυξ moving about its own centre
κ in another time, carrying the planet fixed in it at ε, the times being taken proper to each planet, the phenomena
will be saved."
Not statable: the claim is that this arrangement agrees with what is observed (saves the phenomena). -/

/-- adrastus-of-aphrodisias-mathematical-fragments-a64 (Theon, Expositio p. 181-184 H.). Hollow sphere of the planet
carrying a solid sphere in its depth; when both return in the same time: "the centre μ of the solid sphere will go
round the concentric μλνξ … the planet at ε will describe in the solid sphere the circle εηπζ, an epicycle of the
concentric μλνξ, carried in the same sense as the universe; and incidentally it will describe also the eccentric
ελυξ equal to the concentric … and it will always make the greatest distance at the same place, as at the point α of
the zodiac … and on the contrary always the least distance, as at the point γ."
Stated (plane of the circles): the planet `S t = d u e^{it} + r u e^{it} e^{-it}` is always on the epicycle of
radius `r` about `d u e^{it}`, traces exactly the circle of radius `d` about `r u`, is never farther than `d + r` nor
nearer than `d - r`, and is at distance `d + r` only at `(d + r) u` and at `d - r` only at `(r - d) u`. -/
def c08 : Prop :=
  ∀ (d r : ℝ) (u : ℂ), 0 < r → r < d → ‖u‖ = 1 →
    let S : ℝ → ℂ := fun t =>
      (d : ℂ) * u * Complex.exp ((t : ℂ) * Complex.I) +
        (r : ℂ) * (u * Complex.exp ((t : ℂ) * Complex.I)) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)
    (∀ t : ℝ, ‖S t - (d : ℂ) * u * Complex.exp ((t : ℂ) * Complex.I)‖ = r) ∧
      Set.range S = Metric.sphere ((r : ℂ) * u) d ∧
      (∀ t : ℝ, ‖S t‖ ≤ d + r ∧ d - r ≤ ‖S t‖) ∧
      (∀ t : ℝ, ‖S t‖ = d + r → S t = ((d + r : ℝ) : ℂ) * u) ∧
      (∀ t : ℝ, ‖S t‖ = d - r → S t = ((r - d : ℝ) : ℂ) * u)

theorem c08_true : c08 := by
  intro d r u hr hrd hu1 S
  have hd : 0 < d := lt_trans hr hrd
  have hSf : ∀ t : ℝ, S t = u * ((r : ℂ) + d * Complex.exp ((t : ℂ) * Complex.I)) :=
    fun t => ecc_eq d r u t
  have hN : ∀ t : ℝ, ‖S t‖ = ‖(r : ℂ) + d * Complex.exp ((t : ℂ) * Complex.I)‖ := by
    intro t; rw [hSf, norm_mul, hu1, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [hSf, show u * ((r : ℂ) + d * Complex.exp ((t : ℂ) * Complex.I)) -
        (d : ℂ) * u * Complex.exp ((t : ℂ) * Complex.I) = (r : ℂ) * u by ring, norm_mul, hu1,
      norm_ofReal_nonneg r hr.le, mul_one]
  · rw [← range_circ _ u d hu1 hd]
    congr 1
    funext t
    rw [hSf]; ring
  · intro t
    obtain ⟨b1, b2, -, -⟩ := bnd d r _ hr hrd (Complex.norm_exp_ofReal_mul_I t)
    rw [hN]; exact ⟨b1, b2⟩
  · intro t h
    obtain ⟨-, -, b3, -⟩ := bnd d r _ hr hrd (Complex.norm_exp_ofReal_mul_I t)
    rw [hSf, b3 (by rw [← hN]; exact h)]; push_cast; ring
  · intro t h
    obtain ⟨-, -, -, b4⟩ := bnd d r _ hr hrd (Complex.norm_exp_ofReal_mul_I t)
    rw [hSf, b4 (by rw [← hN]; exact h)]; push_cast; ring

/-- adrastus-of-aphrodisias-mathematical-fragments-a68 (Theon, Expositio p. 190-191 H.). "Let the planet's epicycle
be εζη, and from our sight θ let θζκ, θνλ be drawn touching the epicycle … Since we see along straight lines, the
star at ζ will appear to us at κ; carried along the arc ζε it will seem to have advanced the arc κα of the zodiac
toward the preceding signs; likewise traversing εν it will seem to have advanced αλ. Again passing through νζ it will
seem to have gone back λακ toward the following signs; and approaching ζ and first leaving it, it will appear at κ
for a longer time, standing still …"
Stated: a planet at `z` on the epicycle (centre `m`, radius `ρ < ‖m‖`) moving round it in the positive sense
(velocity `I (z - m)`); as seen from θ its direction turns in the same sense when it is beyond the points of contact
(`‖z‖² > ‖m‖² - ρ²`, the arc ζεν), in the opposite sense on the near arc νζ, and stands still exactly at the points
of contact (where `θz` is perpendicular to the radius `mz`). -/
def c09 : Prop :=
  ∀ (m z : ℂ) (ρ : ℝ), 0 < ρ → ρ < ‖m‖ → ‖z - m‖ = ρ →
    let ω := (conj z * (Complex.I * (z - m))).im
    (‖m‖ ^ 2 - ρ ^ 2 < ‖z‖ ^ 2 → 0 < ω) ∧ (‖z‖ ^ 2 < ‖m‖ ^ 2 - ρ ^ 2 → ω < 0) ∧
      (ω = 0 ↔ ‖z‖ ^ 2 = ‖m‖ ^ 2 - ρ ^ 2) ∧ (‖z‖ ^ 2 = ‖m‖ ^ 2 - ρ ^ 2 ↔ (conj z * (z - m)).re = 0)

theorem c09_true : c09 := by
  intro m z ρ hρ hρm hz ω
  subst hz
  have e1 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have e2 : ‖m‖ ^ 2 = m.re * m.re + m.im * m.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have e3 : ‖z - m‖ ^ 2 = (z.re - m.re) * (z.re - m.re) + (z.im - m.im) * (z.im - m.im) := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp
  have hω : ω = z.re * (z.re - m.re) + z.im * (z.im - m.im) := by
    simp only [ω, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.sub_re, Complex.sub_im]
    ring
  have hτ : (conj z * (z - m)).re = z.re * (z.re - m.re) + z.im * (z.im - m.im) := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  have key : 2 * ω = ‖z‖ ^ 2 - ‖m‖ ^ 2 + ‖z - m‖ ^ 2 := by
    rw [hω]; linear_combination (-1 : ℝ) * e1 + e2 - e3
  refine ⟨fun h => by linarith, fun h => by linarith, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by rw [hτ, ← hω]; linarith, fun h => by rw [hτ, ← hω] at h; linarith⟩⟩

/-- adrastus-of-aphrodisias-mathematical-fragments-a69 (Theon, Expositio p. 191-192 H.). "If we take the greatest
distance of the star from us, θε, and the least, θν, and the excess of the greatest over the least, εν, and bisect
it at μ, θμ will be its mean distance. If with centre θ and radius θμ we draw the concentric μλνξ, and with centre μ
and radius με the epicycle εζνη, the star on the epicycle at ε will be farthest from us, at ν nearest, and at each
of ζ, η, where the epicycle is cut by the concentric, wherever the epicycle has moved, at the mean. On the hypothesis
of eccentrics, the eccentric ελυξ about κ … drawing about θ the circle μλνξ equal to the eccentric … the planet on
the eccentric at ε will be farthest, at υ nearest, and at the intersections λ, ξ with the concentric at the mean.
And on each hypothesis the same greatest, least and mean distances will result."
Stated: for an epicycle of radius `r` about any point at distance `d > r` from θ, and an eccentric of radius `d`
about any point at distance `r`, the greatest distance from θ is `d + r` and the least `d - r` in both, every
point where either circle meets the concentric of radius `d` is at the mean distance (least plus half the excess),
and each circle does meet the concentric ("where the epicycle is cut by the concentric"). -/
def c10 : Prop :=
  ∀ (d r : ℝ) (m k : ℂ), 0 < r → r < d → ‖m‖ = d → ‖k‖ = r →
    IsGreatest ((‖·‖) '' Metric.sphere m r) (d + r) ∧ IsLeast ((‖·‖) '' Metric.sphere m r) (d - r) ∧
      IsGreatest ((‖·‖) '' Metric.sphere k d) (d + r) ∧ IsLeast ((‖·‖) '' Metric.sphere k d) (d - r) ∧
      (∀ z ∈ Metric.sphere m r ∩ Metric.sphere 0 d, ‖z‖ = (d - r) + ((d + r) - (d - r)) / 2) ∧
      (∀ z ∈ Metric.sphere k d ∩ Metric.sphere 0 d, ‖z‖ = (d - r) + ((d + r) - (d - r)) / 2) ∧
      (Metric.sphere m r ∩ Metric.sphere 0 d).Nonempty ∧ (Metric.sphere k d ∩ Metric.sphere 0 d).Nonempty

theorem c10_true : c10 := by
  intro d r m k hr hrd hm hk
  have hd : 0 < d := lt_trans hr hrd
  obtain ⟨g1, l1⟩ := extremes m d r hd hr hm
  obtain ⟨g2, l2⟩ := extremes k r d hr hd hk
  rw [abs_of_pos (by linarith : (0 : ℝ) < d - r)] at l1
  rw [abs_of_neg (by linarith : r - d < 0), neg_sub] at l2
  rw [add_comm r d] at g2
  have hmean : ∀ z ∈ Metric.sphere (0 : ℂ) d, ‖z‖ = (d - r) + ((d + r) - (d - r)) / 2 := by
    intro z hz; rw [mem_sphere_zero_iff_norm] at hz; rw [hz]; ring
  refine ⟨g1, l1, g2, l2, fun z hz => hmean z hz.2, fun z hz => hmean z hz.2, ?_, ?_⟩
  · exact meets m d r d hd hr hm (by rw [abs_of_pos (by linarith : (0 : ℝ) < d - r)]; linarith)
      (by linarith)
  · exact meets k r d d hr hd hk (by rw [abs_of_neg (by linarith : r - d < 0)]; linarith) (by linarith)

/-- adrastus-of-aphrodisias-mathematical-fragments-a72 (Theon, Expositio p. 194 H.). "If we conceive the planes
through each of the circles, the sun's and the moon's, produced, their common section will be a straight line, on
which the centres of both lie; this line will be in a way a common diameter of both, whose ends, where the circles
seem to cut one another, are called nodes, the ascending and the descending, and these too shift toward the
following signs."
Stated: two distinct planes through a common centre `O` meet in a straight line (a 1-dimensional affine subspace)
through `O`. The shift of the nodes is observational and not stated. -/
def c11 : Prop :=
  ∀ (P Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) (O : EuclideanSpace ℝ (Fin 3)),
    Module.finrank ℝ P.direction = 2 → Module.finrank ℝ Q.direction = 2 → P ≠ Q → O ∈ P → O ∈ Q →
      O ∈ P ⊓ Q ∧ Module.finrank ℝ (P ⊓ Q).direction = 1

theorem c11_true : c11 := by
  intro P Q O hP hQ hPQ hOP hOQ
  refine ⟨⟨hOP, hOQ⟩, ?_⟩
  rw [AffineSubspace.direction_inf_of_mem hOP hOQ]
  have hne : P.direction ≠ Q.direction := fun h =>
    hPQ (AffineSubspace.ext_of_direction_eq h ⟨O, hOP, hOQ⟩)
  have hlt : P.direction < P.direction ⊔ Q.direction := by
    refine lt_of_le_of_ne le_sup_left (fun h => hne ?_)
    have hle : Q.direction ≤ P.direction := by rw [h]; exact le_sup_right
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hP, hQ])).symm
  have h3 := Submodule.finrank_lt_finrank_of_lt hlt
  have h4 := Submodule.finrank_le (P.direction ⊔ Q.direction)
  rw [finrank_euclideanSpace_fin] at h4
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq P.direction Q.direction
  omega

/-- adrastus-of-aphrodisias-mathematical-fragments-a74 (Theon, Expositio p. 195-196 H.). "When the illuminating and
the shadow-casting body are equal, and both spherical, the shadow becomes cylindrical and falls to infinity. Let αβ
illuminate and γδ be lit, equal and spherical; the rays αγ and βδ being produced in straight lines, since the
diameters αβ, γδ are equal and perpendicular to the tangents αγ, βδζ, they will be parallel, and γε, δζ produced to
infinity will not meet; and this happening on every side, the shadow of the sphere γδ will be cylindrical and fall
to infinity."
Stated: the source's premise, in the plane of the figure (if `R = r`, every external common tangent keeps the same
distance `r` from every point of the line of centres: the rays are parallel and never meet), and its conclusion in
space: the umbra of the lit ball lies within distance `b` of the line of centres, contains every point beyond the lit
ball nearer than `b` to that line (it is the cylinder), and is unbounded (it falls to infinity). -/
def c12 : Prop :=
  (∀ (a b : ℂ) (R r : ℝ), 0 < R → 0 < r → R + r < ‖b - a‖ → R = r →
    ∀ (ν : ℂ) (h : ℝ), Ha.ExtTangent a b R r ν h →
      ∀ t : ℝ, (conj ν * (a + (t : ℂ) * (b - a))).re - h = r) ∧
  ∀ (A B : EuclideanSpace ℝ (Fin 3)) (a b : ℝ), 0 < a → a = b → a + b < dist A B →
    (∀ X ∈ Ha.umbra A a B b, Metric.infDist X (line[ℝ, A, B] : Set (EuclideanSpace ℝ (Fin 3))) ≤ b) ∧
    (∀ X : EuclideanSpace ℝ (Fin 3), X ∉ Metric.closedBall B b → 0 < inner ℝ (X - B) (B - A) →
      Metric.infDist X (line[ℝ, A, B] : Set (EuclideanSpace ℝ (Fin 3))) < b → X ∈ Ha.umbra A a B b) ∧
    ¬ Bornology.IsBounded (Ha.umbra A a B b)

/-- The premise of c12 (plane part), proved; the spatial part is not proved. -/
private theorem c12_plane :
  ∀ (a b : ℂ) (R r : ℝ), 0 < R → 0 < r → R + r < ‖b - a‖ → R = r →
    ∀ (ν : ℂ) (h : ℝ), Ha.ExtTangent a b R r ν h →
      ∀ t : ℝ, (conj ν * (a + (t : ℂ) * (b - a))).re - h = r := by
  intro a b R r _ _ _ hRr ν h ⟨_, h1, h2⟩ t
  have ha' : (conj ν * a).re = h + R := by linarith
  have hb' : (conj ν * b).re = h + r := by linarith
  rw [Ha.lin, ha', hb']; subst hRr; ring

/-- adrastus-of-aphrodisias-mathematical-fragments-a75 (Theon, Expositio p. 196 H.). "If the illuminating body is
smaller, as ηθ, and the lit one greater, as κλ, the shadow κμλν will be in shape like a basket, falling likewise to
infinity: since the diameter κλ is greater than ηθ, the rays κμ, λν produced to infinity will always be at a greater
distance apart; and this will be so on every side."
Stated: the source's premise, in the plane of the figure (if `R < r`, along the line of centres beyond the lit
body's centre the distance to each external common tangent is at least `r`, grows strictly, and exceeds every
bound), and its conclusion in space: the umbra of the lit ball is unbounded and contains points arbitrarily far from
the line of centres (it widens like a basket and falls to infinity). -/
def c13 : Prop :=
  (∀ (a b : ℂ) (R r : ℝ), 0 < R → 0 < r → R + r < ‖b - a‖ → R < r →
    ∀ (ν : ℂ) (h : ℝ), Ha.ExtTangent a b R r ν h →
      let f : ℝ → ℝ := fun t => (conj ν * (a + (t : ℂ) * (b - a))).re - h
      (∀ t, 1 ≤ t → r ≤ f t) ∧ (∀ t₁ t₂, t₁ < t₂ → f t₁ < f t₂) ∧ ∀ M : ℝ, ∃ t, 1 ≤ t ∧ M < f t) ∧
  ∀ (A B : EuclideanSpace ℝ (Fin 3)) (a b : ℝ), 0 < a → a < b → a + b < dist A B →
    ¬ Bornology.IsBounded (Ha.umbra A a B b) ∧
    ∀ ρ : ℝ, ∃ X ∈ Ha.umbra A a B b, ρ < Metric.infDist X (line[ℝ, A, B] : Set (EuclideanSpace ℝ (Fin 3)))

/-- The premise of c13 (plane part), proved; the spatial part is not proved. -/
private theorem c13_plane :
  ∀ (a b : ℂ) (R r : ℝ), 0 < R → 0 < r → R + r < ‖b - a‖ → R < r →
    ∀ (ν : ℂ) (h : ℝ), Ha.ExtTangent a b R r ν h →
      let f : ℝ → ℝ := fun t => (conj ν * (a + (t : ℂ) * (b - a))).re - h
      (∀ t, 1 ≤ t → r ≤ f t) ∧ (∀ t₁ t₂, t₁ < t₂ → f t₁ < f t₂) ∧ ∀ M : ℝ, ∃ t, 1 ≤ t ∧ M < f t := by
  intro a b R r _ _ _ hRr ν h ⟨_, h1, h2⟩ f
  have hf : ∀ t, f t = R + t * (r - R) := by
    have ha' : (conj ν * a).re = h + R := by linarith
    have hb' : (conj ν * b).re = h + r := by linarith
    intro t; simp only [f]; rw [Ha.lin, ha', hb']; ring
  refine ⟨fun t ht => ?_, fun t₁ t₂ ht => ?_, fun M => ?_⟩
  · rw [hf]; nlinarith
  · rw [hf, hf]; nlinarith
  · refine ⟨max 1 ((M - R) / (r - R) + 1), le_max_left _ _, ?_⟩
    rw [hf]
    have hpos : 0 < r - R := by linarith
    have hm := le_max_right 1 ((M - R) / (r - R) + 1)
    have e : ((M - R) / (r - R) + 1) * (r - R) = M - R + (r - R) := by field_simp
    nlinarith

/-- adrastus-of-aphrodisias-mathematical-fragments-a76 (Theon, Expositio p. 197 H.). "If on the contrary the
illuminating body is greater, as ξο, and the lit one smaller, as πρ, both spherical, the shadow of πρ, that is πρσ,
will be conical and finite, the rays ξπ, ορ produced in straight lines meeting one another at the point σ, since the
diameter πρ is less than ξο; and this happening on every side."
Stated: the source's premise, in the plane of the figure (if `R > r`, every external common tangent passes through
one point `σ` on the line of centres beyond the lit body: the rays meet), and its conclusion in space: the umbra of
the lit ball is bounded, and there is a point `S` beyond the lit ball, in the umbra, such that the umbra lies in the
cone joining `S` to the lit ball (it is a finite cone). -/
def c14 : Prop :=
  (∀ (a b : ℂ) (R r : ℝ), 0 < R → 0 < r → R + r < ‖b - a‖ → r < R →
    ∃ (σ : ℂ) (k : ℝ), 1 < k ∧ σ = a + (k : ℂ) * (b - a) ∧ r < ‖σ - b‖ ∧
      ∀ (ν : ℂ) (h : ℝ), Ha.ExtTangent a b R r ν h → (conj ν * σ).re = h) ∧
  ∀ (A B : EuclideanSpace ℝ (Fin 3)) (a b : ℝ), 0 < b → b < a → a + b < dist A B →
    Bornology.IsBounded (Ha.umbra A a B b) ∧
    ∃ S : EuclideanSpace ℝ (Fin 3), Sbtw ℝ A B S ∧ S ∈ Ha.umbra A a B b ∧
      Ha.umbra A a B b ⊆ convexHull ℝ (insert S (Metric.closedBall B b))

/-- The premise of c14 (plane part), proved; the spatial part is not proved. -/
private theorem c14_plane :
  ∀ (a b : ℂ) (R r : ℝ), 0 < R → 0 < r → R + r < ‖b - a‖ → r < R →
    ∃ (σ : ℂ) (k : ℝ), 1 < k ∧ σ = a + (k : ℂ) * (b - a) ∧ r < ‖σ - b‖ ∧
      ∀ (ν : ℂ) (h : ℝ), Ha.ExtTangent a b R r ν h → (conj ν * σ).re = h := by
  intro a b R r hR hr hd hrR
  have hpos : 0 < R - r := by linarith
  refine ⟨a + ((R / (R - r) : ℝ) : ℂ) * (b - a), R / (R - r), ?_, rfl, ?_, ?_⟩
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [show a + ((R / (R - r) : ℝ) : ℂ) * (b - a) - b = ((r / (R - r) : ℝ) : ℂ) * (b - a) by
        have hne : (R : ℂ) - r ≠ 0 := by rw [← Complex.ofReal_sub]; exact_mod_cast hpos.ne'
        push_cast; field_simp; ring,
      norm_mul, norm_ofReal_nonneg _ (div_pos hr hpos).le, div_mul_eq_mul_div, lt_div_iff₀ hpos]
    nlinarith
  · intro ν h ⟨_, h1, h2⟩
    have ha' : (conj ν * a).re = h + R := by linarith
    have hb' : (conj ν * b).re = h + r := by linarith
    rw [Ha.lin, ha', hb']
    field_simp <;> ring

/-! adrastus-of-aphrodisias-mathematical-fragments-a77 (Theon, Expositio p. 197 H.). "Since through the treatise on
the distances and sizes of the sun and moon Hipparchus shows the sun to be about 1880 times the earth, the earth
about 27 times the moon, and the sun much higher than the moon …"
Not statable: a report of measured sizes of physical bodies. -/

/-- adrastus-of-aphrodisias-mathematical-fragments-h04 (Theon, Expositio p. 53 H.). "The tonal interval is most
known, since it is the difference of the first and most known concords: for the fifth exceeds the fourth by a tone.
The semitone, however, is not so called as being half the tone, as Aristoxenus holds … but as a melodic interval
smaller than the tone."
Stated: the fifth `3 : 2` exceeds the fourth `4 : 3` by the tone `9 : 8`. The remark on the name "semitone" is about
the use of a word and is not stated. -/
def c16 : Prop := (3 / 2 : ℚ) / (4 / 3) = 9 / 8

theorem c16_true : c16 := by norm_num [c16]

/-- adrastus-of-aphrodisias-mathematical-fragments-h05 (Theon, Expositio p. 53 H.). "For the tone, regarded in the
sesquioctave ratio, is shown to be in no way capable of being divided into two equal parts, just as no other
superparticular interval: for 9 cannot be divided into equals."
Stated: no ratio of numbers (no rational) squared gives `9 : 8`, nor any superparticular `(n + 1) : n`. -/
def c17 : Prop :=
  (¬ ∃ q : ℚ, q * q = 9 / 8) ∧ ∀ n : ℕ, 1 ≤ n → ¬ ∃ q : ℚ, q * q = ((n : ℚ) + 1) / n

theorem c17_true : c17 := by
  refine ⟨fun ⟨q, hq⟩ => Ha.no_sqrt_superparticular 8 (by norm_num) ⟨q, by rw [hq]; norm_num⟩,
    Ha.no_sqrt_superparticular⟩

/-- adrastus-of-aphrodisias-mathematical-fragments-h06 (Theon, Expositio p. 53-56 H.). The tetrachord bounded by the
fourth: diatonic "semitone, tone and tone … the fourth, which we said is of two tones and a semitone"; chromatic
"semitone and semitone and the uncompounded trihemitone"; enharmonic "diesis and diesis and ditone; the diesis the
Aristoxenians call the quarter of the tone, half of the semitone."
Stated, with "semitone" read by the text's own definition (p. 53: "a melodic interval smaller than the tone"): the
fourth `4 : 3` is two tones `9 : 8` and an interval greater than unison and smaller than the tone. The chromatic
trihemitone is defined as the remainder of the fourth, and the enharmonic diesis is an Aristoxenian report, so
neither adds a further claim. -/
def c18 : Prop := ∃ s : ℚ, 1 < s ∧ s < 9 / 8 ∧ (9 / 8 : ℚ) ^ 2 * s = 4 / 3

theorem c18_true : c18 := ⟨256 / 243, by norm_num, by norm_num, by norm_num⟩

/-- adrastus-of-aphrodisias-mathematical-fragments-h12 (Theon, Expositio p. 66 H.). "The most fundamental of all,
he says, is the concord of the fourth, for from it the rest are found. The fifth differs from the fourth by a tone
… The octave is found from the fourth and the fifth, for it is composed of the fourth and the fifth."
Stated: `(3 : 2) / (4 : 3) = 9 : 8` and `(4 : 3) · (3 : 2) = 2 : 1`. "Most fundamental" is not a mathematical
claim. -/
def c19 : Prop := (3 / 2 : ℚ) / (4 / 3) = 9 / 8 ∧ (4 / 3 : ℚ) * (3 / 2) = 2

theorem c19_true : c19 := by norm_num [c19]

/-- adrastus-of-aphrodisias-mathematical-fragments-h14 (Theon, Expositio p. 67 H.). "The fourth, which is
sesquitertian, is filled out by the tone, the sesquioctave interval, thus: all agree that the fourth is greater
than two tones and less than three. Aristoxenus says it is composed of two and a half perfect tones, Plato of two
tones and the so-called leimma … in the ratio of number to number that 256 has to 243; this is the interval, and the
excess is 13."
Stated: `(9/8)² < 4/3 < (9/8)³`, `4/3 = (9/8)² · (256/243)`, and `256 - 243 = 13`. Aristoxenus' and Plato's views are
reports; Plato's is the identity stated. -/
def c20 : Prop :=
  (9 / 8 : ℚ) ^ 2 < 4 / 3 ∧ (4 / 3 : ℚ) < (9 / 8) ^ 3 ∧ (4 / 3 : ℚ) = (9 / 8) ^ 2 * (256 / 243) ∧
    (256 : ℕ) - 243 = 13

theorem c20_true : c20 := by norm_num [c20]

/-- adrastus-of-aphrodisias-mathematical-fragments-h18 (Theon, Expositio p. 69-70 H.). "That this interval of 256 to
243, that is the 13, is less than a semitone is clear. For the tone being sesquioctave, the semitone will be
twice-sesquioctave, that is, sesquisextadecimal [17 : 16]. But 13 of 243 is in a ratio greater than an eighteenth
[243 exceeds 18 times 13], which is a smaller part than a sixteenth. For the epogdoon cannot admit division … the unit
of the base of the epogdoon, 9 to 8, is not cut. If one asks of what the leimma is the leimma, it is of the fourth:
for the fourth falls short of becoming two and a half perfect tones."
Stated (the semitone is the author's `17 : 16`): `18 · 13 < 243`, `1/18 < 1/16`, the leimma `256/243 < 17/16`; the
epogdoon `9 : 8` has no rational half (no rational squared gives it); the leimma is what the fourth has beyond two
tones, `4/3 = (9/8)² · (256/243)`; and the fourth falls short of two and a half tones, `4/3 < (9/8)² · (17/16)`. -/
def c21 : Prop :=
  (18 : ℕ) * 13 < 243 ∧ (1 / 18 : ℚ) < 1 / 16 ∧ (256 / 243 : ℚ) < 17 / 16 ∧
    (¬ ∃ q : ℚ, 0 < q ∧ q * q = 9 / 8) ∧ (4 / 3 : ℚ) = (9 / 8) ^ 2 * (256 / 243) ∧
    (4 / 3 : ℚ) < (9 / 8) ^ 2 * (17 / 16)

theorem c21_true : c21 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  rintro ⟨q, -, hq⟩
  exact Ha.no_sqrt_superparticular 8 (by norm_num) ⟨q, by rw [hq]; norm_num⟩

/-- adrastus-of-aphrodisias-mathematical-fragments-h25 (Theon, Expositio p. 80-81 H.). "Of all the ratios named by
kind, those in least numbers, prime to one another, are called first of those having the same ratio and bases
(pythmenes) of those of the same kind. Thus of double ratios the first and base is 2 to 1; after it, in greater and
composite numbers, are double ratios 4 to 2, 6 to 3, and so on to infinity. Of triple ratios the first and base is
3 to 1 … and likewise for the other multiples. And similarly in the superparticulars: of sesquialters the first and
base is 3 to 2, of sesquitertians 4 to 3, of sesquiquartans 5 to 4; those in greater terms are again infinite in
multitude. The same is seen in the others too."
Stated for every ratio (the closing "the same is seen in the others too"): every ratio of numbers has a base, a pair
in least numbers (`Ha.IsBase`: no pair in that ratio has a smaller term), and its terms are prime to one another;
every pair prime to one another is a base; every ratio has infinitely many pairs of numbers; and 2 : 1, 3 : 1, 3 : 2,
4 : 3, 5 : 4 are bases. -/
def c22 : Prop :=
  (∀ c d : ℕ, 0 < c → 0 < d → ∃ a b, Ha.IsBase a b ∧ Nat.Coprime a b ∧ c * b = d * a) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → Ha.IsBase a b) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 * b = p.2 * a}.Infinite) ∧
  Ha.IsBase 2 1 ∧ Ha.IsBase 3 1 ∧ Ha.IsBase 3 2 ∧ Ha.IsBase 4 3 ∧ Ha.IsBase 5 4

theorem c22_true : c22 := by
  have base : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → Ha.IsBase a b := by
    intro a b ha hb hcop
    refine ⟨ha, hb, fun c d hc hd h => ⟨?_, ?_⟩⟩
    · exact Nat.le_of_dvd hc (hcop.dvd_of_dvd_mul_right ⟨d, by rw [h]; ring⟩)
    · exact Nat.le_of_dvd hd (hcop.symm.dvd_of_dvd_mul_right ⟨c, by rw [← h]; ring⟩)
  refine ⟨fun c d hc hd => ?_, base, fun a b ha hb => ?_, base 2 1 (by norm_num) (by norm_num) (by decide),
    base 3 1 (by norm_num) (by norm_num) (by decide), base 3 2 (by norm_num) (by norm_num) (by decide),
    base 4 3 (by norm_num) (by norm_num) (by decide), base 5 4 (by norm_num) (by norm_num) (by decide)⟩
  · have hg : 0 < Nat.gcd c d := Nat.gcd_pos_of_pos_left _ hc
    refine ⟨c / Nat.gcd c d, d / Nat.gcd c d, base _ _ ?_ ?_ (Nat.coprime_div_gcd_div_gcd hg),
      Nat.coprime_div_gcd_div_gcd hg, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_left c d)) hg
    · exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right c d)) hg
    · rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right c d), ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left c d),
        mul_comm]
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((k + 1) * a, (k + 1) * b)) ?_ ?_
    · intro x y hxy
      have h2 : (x + 1) * b = (y + 1) * b := congrArg Prod.snd hxy
      have := Nat.eq_of_mul_eq_mul_right hb h2
      omega
    · intro k
      exact ⟨Nat.mul_pos (Nat.succ_pos k) ha, Nat.mul_pos (Nat.succ_pos k) hb, by dsimp only; ring⟩

/-! adrastus-of-aphrodisias-mathematical-fragments-h27 (Theon, Expositio p. 107 H.). "He shows that the ratio of
equality is the leader, the first and the element of all the ratios mentioned and of the proportions according to
them; for from it first all are composed and into it they are resolved."
Not statable as a separate claim: "leader and element" is a general characterisation; its mathematical content is
the composition and resolution rules stated in c24 and c25. -/

/-- adrastus-of-aphrodisias-mathematical-fragments-h28 (Theon, Expositio p. 107-108 H.). "Adrastus shows more
clearly that, three terms being set out in any proportion whatever, if three others are taken formed from them, one
equal to the first, one composed of the first and second, one of one first, two seconds and the third, the terms so
taken will again be in proportion."
Stated: if `a : b = b : c` then `a : (a + b) = (a + b) : (a + 2b + c)`. -/
def c24 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a * c = b * b → a * (a + 2 * b + c) = (a + b) * (a + b)

theorem c24_true : c24 := by
  intro a b c _ _ _ h
  calc a * (a + 2 * b + c) = a * a + 2 * a * b + a * c := by ring
    _ = (a + b) * (a + b) := by rw [h]; ring

/-- adrastus-of-aphrodisias-mathematical-fragments-h32 (Theon, Expositio p. 110-111 H.). "All such proportions and
all the ratios in them, as they are composed from the ratio of equality first, so are they resolved into it last.
For if from any proportion in three unequal terms we take away from the middle the least, and from the greatest the
least and two of what was left of the middle, and set the results in order — first the least itself, then what was
left of the middle, last what was left of the greatest — the proportion so resolved will be resolved into the one
before it from which it was composed. This being done always, the resolution will come at last to the proportion of
equality."
Stated: for three numbers in proportion with unequal extremes, the resolved terms are numbers, again in proportion,
and composing them by the rule of c24 gives back the least, the middle and the greatest; and repeating the
resolution on any three numbers in proportion reaches three equal terms. -/
def c25 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a * c = b * b →
    (a ≠ c →
      0 < (Ha.resolve (a, b, c)).1 ∧ 0 < (Ha.resolve (a, b, c)).2.1 ∧ 0 < (Ha.resolve (a, b, c)).2.2 ∧
        (Ha.resolve (a, b, c)).1 * (Ha.resolve (a, b, c)).2.2 =
          (Ha.resolve (a, b, c)).2.1 * (Ha.resolve (a, b, c)).2.1 ∧
        ((Ha.resolve (a, b, c)).1, (Ha.resolve (a, b, c)).1 + (Ha.resolve (a, b, c)).2.1,
          (Ha.resolve (a, b, c)).1 + 2 * (Ha.resolve (a, b, c)).2.1 + (Ha.resolve (a, b, c)).2.2) =
          (min a c, b, max a c)) ∧
      ∃ n : ℕ, (Ha.resolve^[n] (a, b, c)).1 = (Ha.resolve^[n] (a, b, c)).2.1 ∧
        (Ha.resolve^[n] (a, b, c)).2.1 = (Ha.resolve^[n] (a, b, c)).2.2

theorem c25_true : c25 := by
  intro a b c ha hb hc h
  refine ⟨fun hne => ?_, Ha.terminates _ a b c le_rfl ha hb hc h⟩
  obtain ⟨p1, p2, p3, pr, comp, -⟩ := Ha.step a b c ha hc h hne
  exact ⟨p1, p2, p3, pr, comp⟩

end OldestOpen.Listed.r3u43
