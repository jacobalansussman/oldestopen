import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
Unit r1u05, half a.

Conventions:
* Lengths, areas and ratios are positive reals; "a : b = b : c" is `a / b = b / c`.
* A circle of radius `r` has area `π r²`; the square inscribed in it has area `2 r²`, the
  circumscribed square `4 r²`; the regular `n`-gon inscribed in it has area
  `(n/2) r² sin (2π/n)` and the circumscribed one `n r² tan (π/n)`.
  (c16 only.) In c18-c21 a polygon (rectilinear figure) is the convex hull of a finite set of points of
  the plane `Pt`, inscribed when its vertices lie on the circle, circumscribed when it contains the closed
  disk; areas are Lebesgue measure (`area`).
* A "rectilinear figure" of area `A` exists for every `A > 0` (a square of side `√A`), so
  claims about figures between others are stated about their areas.
* Archytas (c07) is stated in coordinates `(x, y, z)` of space with `A` at the origin,
  `AΔ` along the x-axis of length `a`, the base circle on `AΔ` in the plane `z = 0`.
  Half-cylinder: `x² + y² = a x`; torus (semicircle on `AΔ` upright, turned about the
  vertical through `A`): `x² + y² + z² = a √(x² + y²)`; cone (line `AΠ` turned about `AΔ`
  so that the chord `AM` of the base circle equals `Γ = c`): `c √(x²+y²+z²) = a x`.
  For a point `K = (x,y,z)`, `AK = √(x²+y²+z²)` and `AI = √(x²+y²)` (`I` the foot of `K`
  on the base plane).
* Superparticular ratio `a : b`: `n a = (n+1) b` for some `n ≥ 1`. `a, b` least in their
  ratio: every `c, d` with `a : b = c : d` has `a ≤ c`.
-/

namespace OldestOpen.Listed.r1u05

open Real

/-- plato-theaetetus-irrationals-passage-148b. "And another such [result] about solids":
the sides of cubes equal to non-cube numbers are incommensurable in length with those of
cube numbers. -/
def c01 : Prop :=
  ∀ n : ℕ, (¬ ∃ m : ℕ, m ^ 3 = n) → ∀ x : ℝ, 0 < x → x ^ 3 = n →
    ∀ k : ℕ, 0 < k → Irrational (x / k)

theorem c01_true : c01 := by
  intro n hn x hx hx3 k hk
  have hirr : Irrational x := by
    refine irrational_nrt_of_notint_nrt 3 (n : ℤ) (by push_cast; exact hx3) ?_ (by norm_num)
    rintro ⟨y, rfl⟩
    have hy0 : 0 ≤ y := by exact_mod_cast hx.le
    have hy3 : y ^ 3 = (n : ℤ) := by exact_mod_cast hx3
    apply hn ⟨y.toNat, ?_⟩
    have : ((y.toNat : ℤ)) ^ 3 = (n : ℤ) := by rw [Int.toNat_of_nonneg hy0]; exact hy3
    exact_mod_cast this
  exact hirr.div_natCast (by omega)

/-- delian-problem-duplication-of-the-cube-two-means. "It is the work of an understanding
trained in lines to take two mean proportionals; only so is the figure of a cubic body
doubled, increased alike in every dimension." Stated: the cube on `x` is double the cube
on `a` exactly when `x` is the first of two mean proportionals between `a` and `2a`. -/
def c03 : Prop :=
  ∀ a x : ℝ, 0 < a → 0 < x →
    (x ^ 3 = 2 * a ^ 3 ↔ ∃ y : ℝ, 0 < y ∧ a / x = x / y ∧ x / y = y / (2 * a))

theorem c03_true : c03 := by
  intro a x ha hx
  constructor
  · intro h
    refine ⟨x ^ 2 / a, by positivity, ?_, ?_⟩
    · field_simp
    · field_simp
      linarith
  · rintro ⟨y, hy, h1, h2⟩
    rw [div_eq_div_iff hx.ne' hy.ne'] at h1
    rw [div_eq_div_iff hy.ne' (by positivity)] at h2
    have key : x * (x ^ 3 - 2 * a ^ 3) = 0 := by
      linear_combination (-(a * y + x * x)) * h1 + (-a ^ 2) * h2
    rcases mul_eq_zero.1 key with h | h
    · exact absurd h hx.ne'
    · linarith

/-- archytas-duplication-of-the-cube-c1. Given `AΔ` and `Γ`, to find two mean
proportionals: the half-cylinder on circle `ABΔ`, the surface swept by the semicircle on
`AΔ` turned about `A`, and the cone from the turned triangle `AΠΔ` meet at a point `K`, and
`AΔ : AK = AK : AI = AI : AM`, with `AM = Γ`. -/
def c07 : Prop :=
  ∀ a c : ℝ, 0 < c → c < a →
    (∃ x y z : ℝ, 0 < z ∧ x ^ 2 + y ^ 2 = a * x ∧
        x ^ 2 + y ^ 2 + z ^ 2 = a * √(x ^ 2 + y ^ 2) ∧
        c * √(x ^ 2 + y ^ 2 + z ^ 2) = a * x) ∧
    ∀ x y z : ℝ, (x, y, z) ≠ (0, 0, 0) → x ^ 2 + y ^ 2 = a * x →
      x ^ 2 + y ^ 2 + z ^ 2 = a * √(x ^ 2 + y ^ 2) →
      c * √(x ^ 2 + y ^ 2 + z ^ 2) = a * x →
      a / √(x ^ 2 + y ^ 2 + z ^ 2) = √(x ^ 2 + y ^ 2 + z ^ 2) / √(x ^ 2 + y ^ 2) ∧
      √(x ^ 2 + y ^ 2 + z ^ 2) / √(x ^ 2 + y ^ 2) = √(x ^ 2 + y ^ 2) / c

theorem c07_true : c07 := by
  intro a c hc hca
  have ha : 0 < a := hc.trans hca
  refine ⟨?_, ?_⟩
  · set u : ℝ := (c / a) ^ (((3 : ℕ) : ℝ)⁻¹) with hu_def
    have hu0 : 0 < u := by positivity
    have hu3 : u ^ 3 = c / a := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
    have hca' : c = a * u ^ 3 := by rw [hu3]; field_simp
    have hu1 : u < 1 := by
      by_contra h
      push Not at h
      have : 1 ≤ u ^ 3 := one_le_pow₀ h
      rw [hu3, le_div_iff₀ ha] at this
      linarith
    have hy2 : 0 ≤ a * (a * u ^ 4) - (a * u ^ 4) ^ 2 := by
      have : 0 ≤ 1 - u ^ 4 := by
        have : u ^ 4 ≤ 1 := pow_le_one₀ hu0.le hu1.le
        linarith
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ a ^ 2 * u ^ 4) this]
    have hz2 : 0 < (a * u) ^ 2 - (a * u ^ 2) ^ 2 := by
      have : 0 < 1 - u ^ 2 := by nlinarith
      nlinarith [mul_pos (by positivity : (0:ℝ) < a ^ 2 * u ^ 2) this]
    refine ⟨a * u ^ 4, √(a * (a * u ^ 4) - (a * u ^ 4) ^ 2),
      √((a * u) ^ 2 - (a * u ^ 2) ^ 2), Real.sqrt_pos.2 hz2, ?_, ?_, ?_⟩
    · rw [Real.sq_sqrt hy2]; ring
    · rw [Real.sq_sqrt hy2, Real.sq_sqrt hz2.le]
      have : (a * u ^ 4) ^ 2 + (a * (a * u ^ 4) - (a * u ^ 4) ^ 2) = (a * u ^ 2) ^ 2 := by
        ring
      rw [this, Real.sqrt_sq (by positivity)]
      ring
    · rw [Real.sq_sqrt hy2, Real.sq_sqrt hz2.le]
      have : (a * u ^ 4) ^ 2 + (a * (a * u ^ 4) - (a * u ^ 4) ^ 2) +
          ((a * u) ^ 2 - (a * u ^ 2) ^ 2) = (a * u) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity), hca']
      ring
  · intro x y z hne hcyl htor hcone
    set r := √(x ^ 2 + y ^ 2 + z ^ 2) with hr
    set ρ := √(x ^ 2 + y ^ 2) with hρ
    have hr2 : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
    have hρ2 : ρ ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hρ0 : 0 < ρ := by
      have hρnn : 0 ≤ ρ := Real.sqrt_nonneg _
      rcases hρnn.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h, mul_zero] at htor
        have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
        have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
        have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
        exact hne (by rw [hx, hy, hz])
    have hr0 : 0 < r := by
      have : 0 < r ^ 2 := by rw [hr2, htor]; positivity
      have hrnn : 0 ≤ r := Real.sqrt_nonneg _
      rcases hrnn.lt_or_eq with h | h
      · exact h
      · rw [← h] at this; norm_num at this
    constructor
    · rw [div_eq_div_iff hr0.ne' hρ0.ne']
      nlinarith [hr2, htor]
    · rw [div_eq_div_iff hρ0.ne' hc.ne']
      linear_combination hcone - hcyl - hρ2

/-- archytas-harmonics-and-means-fragments-b2-arith. "Arithmetic, when three terms are in
proportion by such an excess: by what the first exceeds the second, by that the second
exceeds the third. In this proportion it turns out that the interval of the greater terms
is less, that of the lesser terms greater." -/
def c08 : Prop :=
  ∀ a b c : ℝ, 0 < c → c < b → b < a → a - b = b - c → a / b < b / c

theorem c08_true : c08 := by
  intro a b c hc hcb hba h
  have hb : 0 < b := hc.trans hcb
  rw [div_lt_div_iff₀ hb hc]
  nlinarith [mul_pos (sub_pos.2 hcb) (sub_pos.2 hcb)]

/-- archytas-harmonics-and-means-fragments-b2-geom. "Geometric, when as the first is to
the second, so the second to the third. Of these the greater terms and the lesser make the
interval equal." -/
def c09 : Prop :=
  ∀ a b c : ℝ, 0 < c → c < b → b < a → a / b = b / c → a / b = b / c

theorem c09_true : c09 := fun _ _ _ _ _ _ h => h

/-- archytas-harmonics-and-means-fragments-b2-harm. "The subcontrary, which we call
harmonic, when by whatever part of itself the first term exceeds the second, by that part
of the third the middle exceeds the third. In this proportion the interval of the greater
terms is greater, that of the lesser terms less." -/
def c10 : Prop :=
  ∀ a b c : ℝ, 0 < c → c < b → b < a → (a - b) / a = (b - c) / c → b / c < a / b

theorem c10_true : c10 := by
  intro a b c hc hcb hba h
  have hb : 0 < b := hc.trans hcb
  have ha : 0 < a := hb.trans hba
  rw [div_eq_div_iff ha.ne' hc.ne'] at h
  have e : b * (a + c) = 2 * a * c := by linear_combination -h
  rw [div_lt_div_iff₀ hc hb]
  have h1 : (b * (a + c)) ^ 2 = (2 * a * c) ^ 2 := by rw [e]
  have h2 : 0 < a * c * (a - c) ^ 2 := mul_pos (mul_pos ha hc) (pow_pos (by linarith) 2)
  have h3 : b * b * (a + c) ^ 2 < a * c * (a + c) ^ 2 := by nlinarith [h1, h2]
  exact lt_of_mul_lt_mul_right h3 (sq_nonneg _)

/-- archytas-harmonics-and-means-fragments-a14. "Therefore the four AΔ, AK, AI, AM are in
continued proportion ... Therefore of the two given AΔ, Γ two means in proportion have been
found, AK, AI." -/
def c11 : Prop :=
  ∀ a c : ℝ, 0 < a → 0 < c → ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ a / x = x / y ∧ x / y = y / c

theorem c11_true : c11 := by
  intro a c ha hc
  set r : ℝ := (a / c) ^ (((3 : ℕ) : ℝ)⁻¹)
  have hr0 : 0 < r := by positivity
  have hr3 : r ^ 3 = a / c := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have ha' : a = c * r ^ 3 := by rw [hr3]; field_simp
  refine ⟨c * r ^ 2, c * r, by positivity, by positivity, ?_, ?_⟩
  · rw [ha', div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [div_eq_div_iff (by positivity) hc.ne']; ring

/-- archytas-harmonics-and-means-fragments-a17-unequal. "If equals are taken from unequals,
the remainders will be unequal." (The application to the consonances is not stated.) -/
def c12 : Prop := ∀ a b c : ℝ, a ≠ b → a - c ≠ b - c

theorem c12_true : c12 := fun _ _ _ h e => h (by linarith)

/-- archytas-harmonics-and-means-fragments-a19. A superparticular ratio cannot be divided
into equal parts by a number inserted as a mean proportional: "no mean number falls between
them". -/
def c13 : Prop :=
  ∀ n a b : ℕ, 1 ≤ n → 0 < b → n * a = (n + 1) * b → ¬ ∃ m : ℕ, a * b = m * m

theorem c13_true : c13 := by
  rintro n a b hn hb h ⟨m, hm⟩
  have hab : b ≤ a := by nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hbk : b = n * k := by nlinarith
  subst hbk
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0] at hb
    · exact h0
  have hm2 : m ^ 2 = k ^ 2 * (n * (n + 1)) := by rw [sq, ← hm]; ring
  have hdvd : k ∣ m := (Nat.pow_dvd_pow_iff (by norm_num : (2:ℕ) ≠ 0)).1 ⟨_, hm2⟩
  obtain ⟨j, rfl⟩ := hdvd
  have hj : j ^ 2 = n * (n + 1) := by
    have : k ^ 2 * j ^ 2 = k ^ 2 * (n * (n + 1)) := by rw [← hm2]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have h1 : n < j := by nlinarith
  have h2 : j < n + 1 := by nlinarith
  omega

/-- archytas-harmonics-and-means-fragments-a19-lemma. "Those that are least in the same
proportion as any other numbers are prime to each other, and retain unity alone as their
difference" (the latter said of the least terms of a superparticular ratio). -/
def c14 : Prop :=
  ∀ a b : ℕ, 0 < a → (∀ c d : ℕ, 0 < c → a * d = b * c → a ≤ c) →
    Nat.Coprime a b ∧ (∀ n : ℕ, 1 ≤ n → n * a = (n + 1) * b → a = b + 1)

theorem c14_true : c14 := by
  intro a b ha hleast
  have hcop : Nat.Coprime a b := by
    have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_left a b
    obtain ⟨d, hd⟩ := Nat.gcd_dvd_right a b
    have e : a * d = b * c := by
      conv_lhs => rw [hc]
      conv_rhs => rw [hd]
      ring
    set g := Nat.gcd a b with hg
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hc; omega
      · exact h
    have hle := hleast c d hc0 e
    have : g ≤ 1 := by
      by_contra h'
      push Not at h'
      nlinarith
    show Nat.gcd a b = 1
    omega
  refine ⟨hcop, ?_⟩
  intro n hn h
  have hab : b ≤ a := by nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hbk : b = n * k := by nlinarith
  have hkb : k ∣ b := ⟨n, by rw [hbk]; ring⟩
  have hka : k ∣ b + k := dvd_add hkb (dvd_refl k)
  have : k ∣ 1 := by
    have := Nat.dvd_gcd hka hkb
    rwa [hcop] at this
  have hk1 : k = 1 := Nat.dvd_one.1 this
  rw [hk1]

/-- archytas-harmonics-and-means-fragments-a21. "The one shares in the nature of both: added
to an even it makes an odd, added to an odd an even." (Only the parity facts are stated.) -/
def c15 : Prop := ∀ n : ℕ, (Even n → Odd (n + 1)) ∧ (Odd n → Even (n + 1))

theorem c15_true : c15 := fun _ => ⟨fun h => h.add_one, fun h => h.add_one⟩

/-- bryson-quadrature-of-the-circle-b1. Bryson circumscribes a square about the circle,
inscribes another, and draws a square between the two; circle and middle square are each
less than the outer and greater than the inner square, "and things greater and less than
the same things are equal; therefore the circle and the square are equal". -/
def c16 : Prop :=
  ∀ r s : ℝ, 0 < r → 0 < s → 2 * r ^ 2 < s ^ 2 → s ^ 2 < 4 * r ^ 2 → s ^ 2 = π * r ^ 2

theorem c16_false : ¬ c16 := by
  intro h
  have := h 1 (√3) one_pos (by positivity)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  rw [Real.sq_sqrt (by norm_num)] at this
  linarith [Real.pi_gt_three]

/-- bryson-quadrature-of-the-circle-b2. Bryson's axiom: "things than which the same things
are greater and less are equal to one another." -/
def c17 : Prop := ∀ a b x y : ℝ, a < x → x < b → a < y → y < b → x = y

theorem c17_false : ¬ c17 := by
  intro h
  have := h 0 3 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

section Bryson

open MeasureTheory EuclideanGeometry OldestOpen.Euclid

/-- Polygon (rectilinear figure) = convex hull of a finite set of points of the plane. -/
def polyA (P : Finset Pt) : Set Pt := convexHull ℝ (P : Set Pt)

/-- `ABCD` is a (nondegenerate) square, vertices in order. -/
def IsSqA (A B C D : Pt) : Prop :=
  0 < dist A B ∧ dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A ∧
  ∠ D A B = Real.pi / 2 ∧ ∠ A B C = Real.pi / 2 ∧ ∠ B C D = Real.pi / 2 ∧ ∠ C D A = Real.pi / 2

/-- A point of the plane from its coordinates. -/
noncomputable def ptA (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

@[simp] lemma ptA_zero (x y : ℝ) : ptA x y 0 = x := rfl
@[simp] lemma ptA_one (x y : ℝ) : ptA x y 1 = y := rfl

private lemma dsqA (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

private lemma ext2A {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

private lemma area_cballA (O : Pt) {r : ℝ} (hr : 0 ≤ r) :
    area (Metric.closedBall O r) = π * r ^ 2 := by
  unfold area
  rw [Measure.addHaar_closedBall_eq_addHaar_ball,
    InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) O r]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Real.pi_nonneg]
  try ring

private lemma polyA_finite (P : Finset Pt) : volume (polyA P) < ⊤ :=
  (Set.Finite.isCompact_convexHull (𝕜 := ℝ) P.finite_toSet).measure_lt_top

/-- A polygon with all its vertices in a closed disk has smaller area than the disk. -/
private lemma hull_lt_ball (O : Pt) {r : ℝ} (hr : 0 < r) (P : Finset Pt)
    (hP : (P : Set Pt) ⊆ Metric.closedBall O r) :
    area (polyA P) < area (Metric.closedBall O r) := by
  obtain ⟨t, ⟨ht1, ht2⟩, htP⟩ : ∃ t ∈ Set.Ioo (O 0 - r) (O 0 + r),
      t ∉ ((P.image (fun p : Pt => p 0) : Finset ℝ) : Set ℝ) :=
    ((Set.Ioo_infinite (by linarith)).sdiff (Finset.finite_toSet _)).nonempty
  have hs2 : √(r ^ 2 - (t - O 0) ^ 2) ^ 2 = r ^ 2 - (t - O 0) ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  set s := √(r ^ 2 - (t - O 0) ^ 2) with hs
  set g : Pt → ℝ := fun x => (x 0 - O 0) * (t - O 0) + (x 1 - O 1) * s with hg
  have hlt : ∀ p ∈ P, g p < r ^ 2 := by
    intro p hp
    have hpd : dist p O ≤ r := Metric.mem_closedBall.1 (hP (Finset.mem_coe.2 hp))
    have hpd2 : dist p O ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hpd 2
    rw [dsqA] at hpd2
    have hne : p 0 ≠ t := by
      intro e; apply htP
      rw [Finset.mem_coe, Finset.mem_image]; exact ⟨p, hp, e⟩
    have hpos : 0 < (p 0 - t) ^ 2 := by
      have : p 0 - t ≠ 0 := sub_ne_zero.2 hne
      positivity
    simp only [hg]
    nlinarith [sq_nonneg (p 1 - O 1 - s)]
  obtain ⟨c, hc, hcP⟩ : ∃ c, c < r ^ 2 ∧ ∀ p ∈ P, g p ≤ c := by
    rcases P.eq_empty_or_nonempty with h | h
    · exact ⟨0, by positivity, by simp [h]⟩
    · obtain ⟨p0, hp0, hmax⟩ := P.exists_max_image g h
      exact ⟨g p0, hlt p0 hp0, hmax⟩
  have hHconv : Convex ℝ {x : Pt | g x ≤ c} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, hg] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have e : (a * x 0 + b * y 0 - O 0) * (t - O 0) + (a * x 1 + b * y 1 - O 1) * s =
        a * ((x 0 - O 0) * (t - O 0) + (x 1 - O 1) * s) +
          b * ((y 0 - O 0) * (t - O 0) + (y 1 - O 1) * s) := by
      linear_combination (O 0 * (t - O 0) + O 1 * s) * hab
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hhull : polyA P ⊆ Metric.closedBall O r ∩ {x : Pt | g x ≤ c} :=
    convexHull_min (fun p hp => ⟨hP hp, hcP p (Finset.mem_coe.1 hp)⟩)
      ((convex_closedBall O r).inter hHconv)
  set U : Set Pt := Metric.ball O r ∩ {x : Pt | c < g x} with hU
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hUopen : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const hgc)
  have hUne : U.Nonempty := by
    set c' := max c 0
    have hc' : c' < r ^ 2 := max_lt hc (by positivity)
    have hc0 : 0 ≤ c' := le_max_right _ _
    have hr2 : 0 < r ^ 2 := by positivity
    set σ := (c' / r ^ 2 + 1) / 2 with hσ
    have hσ1 : σ < 1 := by
      have : c' / r ^ 2 < 1 := (div_lt_one hr2).2 hc'
      rw [hσ]; linarith
    have hσ0 : 0 < σ := by rw [hσ]; positivity
    have hσr : σ * r ^ 2 = (c' + r ^ 2) / 2 := by rw [hσ]; field_simp
    refine ⟨ptA (O 0 + σ * (t - O 0)) (O 1 + σ * s), ?_, ?_⟩
    · rw [Metric.mem_ball]
      have h2 : dist (ptA (O 0 + σ * (t - O 0)) (O 1 + σ * s)) O ^ 2 < r ^ 2 := by
        rw [dsqA]; simp only [ptA_zero, ptA_one]
        have : (O 0 + σ * (t - O 0) - O 0) ^ 2 + (O 1 + σ * s - O 1) ^ 2 = σ ^ 2 * r ^ 2 := by
          linear_combination σ ^ 2 * hs2
        rw [this]
        have : σ ^ 2 < 1 := by nlinarith
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hr.le h2
    · simp only [Set.mem_setOf_eq, hg, ptA_zero, ptA_one]
      have : (O 0 + σ * (t - O 0) - O 0) * (t - O 0) + (O 1 + σ * s - O 1) * s = σ * r ^ 2 := by
        linear_combination σ * hs2
      rw [this, hσr]
      have : c ≤ c' := le_max_left _ _
      linarith
  have hsub : polyA P ⊆ Metric.closedBall O r \ U := by
    intro x hx
    obtain ⟨h1, h2⟩ := hhull hx
    exact ⟨h1, fun hxU => (not_lt.2 (show g x ≤ c from h2)) (show c < g x from hxU.2)⟩
  have hUsub : U ⊆ Metric.closedBall O r := fun x hx => Metric.ball_subset_closedBall hx.1
  have hUpos : 0 < volume U := hUopen.measure_pos volume hUne
  have hcb : volume (Metric.closedBall O r) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hUfin : volume U ≠ ⊤ := ((measure_mono hUsub).trans_lt measure_closedBall_lt_top).ne
  have hdiff := measure_sdiff hUsub hUopen.measurableSet.nullMeasurableSet hUfin
  unfold area
  calc (volume (polyA P)).toReal ≤ (volume (Metric.closedBall O r \ U)).toReal :=
        ENNReal.toReal_mono (by rw [hdiff]; exact ENNReal.sub_ne_top hcb) (measure_mono hsub)
    _ = (volume (Metric.closedBall O r)).toReal - (volume U).toReal := by
        rw [hdiff, ENNReal.toReal_sub_of_le (measure_mono hUsub) hcb]
    _ < _ := by linarith [ENNReal.toReal_pos hUpos.ne' hUfin]

/-- A polygon containing a closed disk has greater area than the disk. -/
private lemma ball_lt_hull (O : Pt) {r : ℝ} (hr : 0 < r) (P : Finset Pt)
    (hP : Metric.closedBall O r ⊆ polyA P) :
    area (Metric.closedBall O r) < area (polyA P) := by
  have hfin := polyA_finite P
  obtain ⟨p, hp, hpd⟩ : ∃ p ∈ P, r < dist p O := by
    by_contra h
    push_neg at h
    have h1 := hull_lt_ball O hr P (fun x hx => Metric.mem_closedBall.2 (h x hx))
    have h2 : area (Metric.closedBall O r) ≤ area (polyA P) :=
      ENNReal.toReal_mono hfin.ne (measure_mono hP)
    linarith
  set d := dist p O with hd_def
  have hd : 0 < d := hr.trans hpd
  set t : ℝ := (2 * r / (d + r) + 1) / 2 with ht
  have hq1 : 2 * r / (d + r) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have ht1 : t < 1 := by rw [ht]; linarith
  have ht0 : 2 * r / (d + r) < t := by rw [ht]; linarith
  have ht0' : 0 < t := lt_of_le_of_lt (by positivity) ht0
  have h3 : 2 * r < t * (d + r) := by rwa [div_lt_iff₀ (by linarith)] at ht0
  set ρ := (1 - t) * r with hρ_def
  have hρ : 0 < ρ := mul_pos (by linarith) hr
  set q : Pt := O + t • (p - O) with hq
  have hball : Metric.ball q ρ ⊆ polyA P := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    set x : Pt := O + (1 - t)⁻¹ • (y - q) with hx_def
    have hx : x ∈ polyA P := by
      apply hP
      rw [Metric.mem_closedBall, dist_eq_norm, hx_def, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith : (0 : ℝ) < 1 - t),
        inv_mul_le_iff₀ (by linarith)]
      exact hy.le
    have hpP : p ∈ polyA P := subset_convexHull ℝ _ (Finset.mem_coe.2 hp)
    have hcomb : t • p + (1 - t) • x ∈ polyA P := (convex_convexHull ℝ (P : Set Pt)) hpP hx ht0'.le
      (by linarith : (0 : ℝ) ≤ 1 - t) (by ring)
    convert hcomb using 1
    have h1t : (1 - t) ≠ 0 := by linarith
    apply ext2A <;>
      (simp only [hx_def, hq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
       field_simp
       ring)
  have hqO : dist q O = t * d := by
    rw [dist_eq_norm, hq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0',
      hd_def, dist_eq_norm]
  have hdisj : Disjoint (Metric.closedBall O r) (Metric.ball q ρ) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rw [Metric.mem_closedBall] at hy1
    rw [Metric.mem_ball, dist_comm] at hy2
    have h2 := dist_triangle q y O
    rw [hqO] at h2
    have : ρ = r - t * r := by rw [hρ_def]; ring
    nlinarith
  have hmeas : volume (Metric.closedBall O r) + volume (Metric.ball q ρ) ≤ volume (polyA P) := by
    rw [← measure_union hdisj measurableSet_ball]
    exact measure_mono (Set.union_subset hP hball)
  have hbpos : 0 < volume (Metric.ball q ρ) := Metric.measure_ball_pos _ _ hρ
  have hlt : volume (Metric.closedBall O r) < volume (polyA P) :=
    lt_of_lt_of_le (ENNReal.lt_add_right measure_closedBall_lt_top.ne hbpos.ne') hmeas
  exact ENNReal.toReal_strict_mono hfin.ne hlt

/-- The axis-parallel square with corners `(a, b)`, `(c, d)` has area `(c - a)²`. -/
private lemma area_boxA (a b c d : ℝ) (h : c - a = d - b) :
    area (convexHull ℝ {ptA a b, ptA c b, ptA c d, ptA a d}) = (c - a) ^ 2 := by
  have hd : ∀ x y u v : Pt, dist x y ^ 2 = dist u v ^ 2 → dist x y = dist u v := fun x y u v e =>
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 e
  rw [OldestOpen.Euclid.BookI.Prop47to48Aux.area_square_on]
  · rw [dsqA]; simp only [ptA_zero, ptA_one]; rw [h]; ring
  · refine ⟨hd _ _ _ _ ?_, hd _ _ _ _ ?_, hd _ _ _ _ ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | (rw [dsqA, dsqA]; simp only [ptA_zero, ptA_one]; rw [show d = b + (c - a) by linarith]; ring)
      | (rw [OldestOpen.Euclid.BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord];
         simp only [ptA_zero, ptA_one]; ring)

/-- Every point of the box `[a, c] × [b, d]` lies in the convex hull of its four corners. -/
private lemma box_subA {a b c d : ℝ} (hac : a < c) (hbd : b < d) (x : Pt)
    (h0 : a ≤ x 0) (h0' : x 0 ≤ c) (h1 : b ≤ x 1) (h1' : x 1 ≤ d) :
    x ∈ convexHull ℝ ({ptA a b, ptA c b, ptA c d, ptA a d} : Set Pt) := by
  obtain ⟨l, hl0, hl1, hlx⟩ : ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ x 0 = a + l * (c - a) :=
    ⟨(x 0 - a) / (c - a), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith), by field_simp; ring⟩
  obtain ⟨m, hm0, hm1, hmx⟩ : ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 ∧ x 1 = b + m * (d - b) :=
    ⟨(x 1 - b) / (d - b), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith), by field_simp; ring⟩
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      0 ≤ (![(1 - l) * (1 - m), l * (1 - m), l * m, (1 - l) * m] : Fin 4 → ℝ) i := by
    have : 0 ≤ 1 - l := by linarith
    have : 0 ≤ 1 - m := by linarith
    intro i _; fin_cases i <;> simp <;> positivity
  have hw1 : ∑ i, (![(1 - l) * (1 - m), l * (1 - m), l * m, (1 - l) * m] : Fin 4 → ℝ) i = 1 := by
    simp [Fin.sum_univ_four]; ring
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (![ptA a b, ptA c b, ptA c d, ptA a d] : Fin 4 → Pt) i ∈
        convexHull ℝ ({ptA a b, ptA c b, ptA c d, ptA a d} : Set Pt) := by
    intro i _; apply subset_convexHull; fin_cases i <;> simp
  have hc := (convex_convexHull ℝ _).sum_mem hw0 hw1 hz
  convert hc using 1
  apply ext2A
  · simp [Fin.sum_univ_four]; linear_combination hlx
  · simp [Fin.sum_univ_four]; linear_combination hmx

/-- bryson-quadrature-of-the-circle-b3. "The circle is greater than all the inscribed
polygons and less than the circumscribed." -/
def c18 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r →
    (∀ P : Finset Pt, (P : Set Pt) ⊆ Metric.sphere O r → area (polyA P) < area (Metric.closedBall O r)) ∧
    (∀ P : Finset Pt, Metric.closedBall O r ⊆ polyA P → area (Metric.closedBall O r) < area (polyA P))

theorem c18_true : c18 := fun O r hr =>
  ⟨fun P hP => hull_lt_ball O hr P (hP.trans Metric.sphere_subset_closedBall),
    fun P hP => ball_lt_hull O hr P hP⟩

/-- bryson-quadrature-of-the-circle-b4. "Likewise the polygon drawn between the inscribed
and the circumscribed polygons; so the circle and this polygon are greater and less than
the same things, and therefore equal to one another." -/
def c19 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → ∀ P Q R : Finset Pt,
    (P : Set Pt) ⊆ Metric.sphere O r → Metric.closedBall O r ⊆ polyA R →
    area (polyA P) < area (polyA Q) → area (polyA Q) < area (polyA R) →
    area (polyA Q) = area (Metric.closedBall O r)

/-- Refuted with the unit circle, the inscribed square (area 2), a square of area 3 and the
circumscribed (tangent) square, whose area exceeds `π`. -/
theorem c19_false : ¬ c19 := by
  classical
  intro h
  have hh2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hh2pos : 0 < √2 / 2 := by positivity
  set k := √2 / 2 with hk
  have hP : area (polyA {ptA (-k) (-k), ptA k (-k), ptA k k, ptA (-k) k}) = 2 := by
    simp only [polyA, Finset.coe_insert, Finset.coe_singleton]
    rw [area_boxA _ _ _ _ (by ring)]; nlinarith
  have hQ : area (polyA {ptA 0 0, ptA (√3) 0, ptA (√3) (√3), ptA 0 (√3)}) = 3 := by
    simp only [polyA, Finset.coe_insert, Finset.coe_singleton]
    rw [area_boxA _ _ _ _ (by ring), sub_zero, Real.sq_sqrt (by norm_num)]
  have hsph : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → ptA u v ∈ Metric.sphere (0 : Pt) 1 := by
    intro u v huv
    rw [Metric.mem_sphere]
    have e := dsqA (ptA u v) 0
    simp only [ptA_zero, ptA_one, PiLp.zero_apply, sub_zero] at e
    exact (pow_left_inj₀ dist_nonneg zero_le_one two_ne_zero).1 (by rw [e, huv, one_pow])
  have hPs : (({ptA (-k) (-k), ptA k (-k), ptA k k, ptA (-k) k} : Finset Pt) : Set Pt) ⊆
      Metric.sphere (0 : Pt) 1 := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hsph _ _ (by nlinarith)
  have hR : Metric.closedBall (0 : Pt) 1 ⊆
      polyA {ptA (-1) (-1), ptA 1 (-1), ptA 1 1, ptA (-1) 1} := by
    intro x hx
    simp only [polyA, Finset.coe_insert, Finset.coe_singleton]
    have hx1 : dist x 0 ≤ 1 := Metric.mem_closedBall.1 hx
    have e := dsqA x 0
    simp only [PiLp.zero_apply, sub_zero] at e
    have h2 : dist x 0 ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := x) (y := 0)]
    apply box_subA (by norm_num) (by norm_num) <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hcb := area_cballA (0 : Pt) zero_le_one
  have hRge : area (Metric.closedBall (0 : Pt) 1) ≤
      area (polyA {ptA (-1) (-1), ptA 1 (-1), ptA 1 1, ptA (-1) 1}) :=
    ENNReal.toReal_mono (polyA_finite _).ne (measure_mono hR)
  have := h 0 1 one_pos {ptA (-k) (-k), ptA k (-k), ptA k k, ptA (-k) k}
    {ptA 0 0, ptA (√3) 0, ptA (√3) (√3), ptA 0 (√3)} _ hPs hR (by rw [hP, hQ]; norm_num)
    (by rw [hQ]; linarith [Real.pi_gt_three])
  rw [hQ, hcb] at this
  linarith [Real.pi_gt_three]

/-- bryson-quadrature-of-the-circle-b5. "The circle is greater than every inscribed
rectilinear figure and less than every circumscribed one; the rectilinear figure drawn
between the inscribed and circumscribed is likewise; things greater and less than the same
are equal; so the circle equals the rectilinear figure drawn between", and "we can [make a
square equal] to every given rectilinear figure". -/
def c20 : Prop :=
  c19 ∧ ∀ Q : Finset Pt, ∃ A B C D : Pt, IsSqA A B C D ∧
    area (convexHull ℝ {A, B, C, D}) = area (polyA Q)

theorem c20_false : ¬ c20 := fun h => c19_false h.1

/-- bryson-quadrature-of-the-circle-b6. "Of what there is a greater and a less, there is
also an equal; there is a rectilinear figure greater and one less than the circle;
therefore there is also one equal to it." -/
def c21 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r →
    (∃ P : Finset Pt, area (polyA P) < area (Metric.closedBall O r)) ∧
    (∃ P : Finset Pt, area (Metric.closedBall O r) < area (polyA P)) ∧
    ∃ P : Finset Pt, area (polyA P) = area (Metric.closedBall O r)

theorem c21_true : c21 := by
  classical
  intro O r hr
  have hcb := area_cballA O hr.le
  have sq : ∀ s : ℝ, ∃ P : Finset Pt, area (polyA P) = s ^ 2 := by
    intro s
    refine ⟨{ptA 0 0, ptA s 0, ptA s s, ptA 0 s}, ?_⟩
    simp only [polyA, Finset.coe_insert, Finset.coe_singleton]
    rw [area_boxA _ _ _ _ (by ring)]; ring
  obtain ⟨P1, h1⟩ := sq r
  obtain ⟨P2, h2⟩ := sq (3 * r)
  obtain ⟨P3, h3⟩ := sq (√π * r)
  have hr2 : 0 < r ^ 2 := by positivity
  refine ⟨⟨P1, ?_⟩, ⟨P2, ?_⟩, ⟨P3, ?_⟩⟩ <;> rw [hcb]
  · rw [h1]; nlinarith [Real.pi_gt_three]
  · rw [h2]; nlinarith [Real.pi_le_four]
  · rw [h3, mul_pow, Real.sq_sqrt Real.pi_pos.le]

end Bryson

/-- plato-further-dialogues-mathematical-passages-euthphr-12c. "The odd is a part of number,
so that it is not the case that where number is, there is the odd too, but where the odd
is, there is number." -/
def c22 : Prop := {n : ℕ | Odd n} ⊂ Set.univ

theorem c22_true : c22 := by
  refine Set.ssubset_univ_iff.2 fun h => ?_
  have : (0 : ℕ) ∈ {n : ℕ | Odd n} := h ▸ Set.mem_univ 0
  exact absurd this (by decide)

/-- plato-other-dialogues-mathematical-passages-hma-303b-odd. "Things that are both
together even may perhaps each be odd, or perhaps each even." -/
def c24 : Prop :=
  (∃ a b : ℕ, Odd a ∧ Odd b ∧ Even (a + b)) ∧ (∃ a b : ℕ, Even a ∧ Even b ∧ Even (a + b))

theorem c24_true : c24 :=
  ⟨⟨1, 1, by decide, by decide, by decide⟩, ⟨2, 2, by decide, by decide, by decide⟩⟩

/-- plato-other-dialogues-mathematical-passages-hma-303b-irr. "Things that are each
irrational may perhaps both together be rational, or perhaps irrational." -/
def c25 : Prop :=
  (∃ x y : ℝ, Irrational x ∧ Irrational y ∧ ¬ Irrational (x + y)) ∧
    (∃ x y : ℝ, Irrational x ∧ Irrational y ∧ Irrational (x + y))

theorem c25_true : c25 := by
  refine ⟨⟨√2, -√2, irrational_sqrt_two, irrational_sqrt_two.neg, ?_⟩,
    ⟨√2, √2, irrational_sqrt_two, irrational_sqrt_two, ?_⟩⟩
  · rw [add_neg_cancel]; exact not_irrational_zero
  · rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q / 2, by push_cast; linarith⟩

end OldestOpen.Listed.r1u05
