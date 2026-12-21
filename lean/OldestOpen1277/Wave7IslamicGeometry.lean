import Mathlib
import OldestOpen1277.ThabitAmicable

/-!
# Wave 7B: Classical Islamic Geometry, Infinitesimal Calculus, & Indeterminate Algebra

Formal statements and proofs for six classical Islamic mathematical treatises (9th–11th c. CE):

1. **Banū Mūsā** (Muḥammad, Aḥmad, al-Ḥasan ibn Mūsā ibn Shākir, c. 835–870 CE),
   *Kitāb maʿrifat misāḥat al-ashkāl al-basīṭa wa-al-kuriyya* (*Verba Filiorum*, ed. Curtze 1885):
   Propositions IV, V, VI (Archimedes's $\pi$ bounds), VII (Heron's formula), IX–X (cone & frustum
   lateral area), XIV (sphere surface area & telescoping frustum-band lemma), XV (sphere volume),
   XVI–XVII (two mean proportionals & cube root), XVIII (angle trisection via neusis).
2. **Abū Sahl al-Qūhī** (fl. c. 970–1000 CE), *Filling a Lacuna in Book II of Archimedes*
   (ed. Berggren 1996), *Measurement of the Paraboloid*, *Centers of Gravity*, and *Ratio of
   Circumference to Diameter*:
   Sphere-segment cubics, exact diorismos $c \ge \sqrt{2}$ & hemisphere extremality,
   two-segment vs. one-segment classification at $c = 2$, paraboloid volume $\frac{1}{2}\pi r^2 h$,
   paraboloid center of gravity at $\frac{2}{3}$ of the axis, and al-Qūhī's famous **false** claim
   $\pi = 3 + \frac{1}{9}$.
3. **Abū Sahl al-Qūhī**, *Treatises on the Regular Heptagon* (`Ku1` & `Ku2`, ed. Hogendijk 1984):
   The $(1:2:4)$ heptagon triangle & Archimedean segment division, the regular heptagon cubics
   $u^3 - u^2 - 2u + 1 = 0$ ($u = 2\cos(\pi/7)$) and $t^3 + t^2 - 2t - 1 = 0$ ($t = 2\cos(2\pi/7)$),
   conic-intersection equivalences for `Ku1` (parabola + hyperbola) and `Ku2` (two hyperbolas),
   and segment ordering / triangle inequalities.
4. **Ibn al-Haytham** (c. 1010–1038 CE), *Fī misāḥat al-mujassam al-mukāfiʾ* (*Measurement of the
   Paraboloid*, trans. Suter 1912):
   General power-sum recurrence, Lemmas 2–4 (sums of squares, cubes, and fourth powers),
   axial paraboloid ($\frac{1}{2}$ cylinder), and ordinate-rotated paraboloid ($\frac{8}{15}$
   cylinder via Ibn al-Haytham's exact discrete *manshūr* squeeze).
5. **Ibn al-Haytham**, *Maqāla fī tarbīʿ al-dāʾira* (*Quadrature of the Circle / Lunes*,
   ed. Suter 1899):
   General right-triangle quadrature of lunes, isosceles right-triangle lune quadrature,
   and inscribed circle inside the isosceles lune.
6. **Abū Bakr al-Karajī** (c. 1010 CE), *al-Badīʿ fī al-ḥisāb* (ed. Anbouba 1964):
   Sums of consecutive odd numbers (squares and cubes), conditional Euclid IX.36 even perfect
   numbers (with example $496$), Thābit's amicable-number rule, fourth-power binomial expansion
   and fourth-root radical sum, nested radical square roots (including the four-term irrational
   square root), polynomial square-root extraction (coefficient-sum criterion & degree-8 example),
   indeterminate quadratics with non-square coefficients ($Ax^2 + C = y^2$ with $-C/A = \square$,
   $3x^2 + 13 = y^2$, impossibility of $2x^4 = y^2$), and double equalities
   ($x + 4 = \square, x + 5 = \square$ and $x^2 \pm x = \square$).

All proofs use standard Lean 4 (`v4.37.0-rc2`) + Mathlib axioms only and are fully complete.
-/

namespace OldestOpen1277.Wave7IslamicGeometry

/-! ## Shared helper lemmas -/

private lemma heptagon_cos_cubic_aux :
    let u := 2 * Real.cos (Real.pi / 7)
    u ^ 3 - u ^ 2 - 2 * u + 1 = 0 := by
  intro u
  set α : ℝ := Real.pi / 7
  set s : ℝ := Real.sin α
  set c : ℝ := Real.cos α
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt : α < Real.pi := by dsimp [α]; linarith
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have h2s : Real.sin (2 * α) = 2 * s * c := by
    have h : 2 * α = α + α := by ring
    rw [h, Real.sin_add]
    ring
  have h2c : Real.cos (2 * α) = 2 * c ^ 2 - 1 := by
    have h : 2 * α = α + α := by ring
    rw [h, Real.cos_add]
    linear_combination -hsc
  have h3s : Real.sin (3 * α) = s * (4 * c ^ 2 - 1) := by
    have h : 3 * α = 2 * α + α := by ring
    rw [h, Real.sin_add, h2s, h2c]
    ring
  have h4s : Real.sin (4 * α) = 4 * s * c * (2 * c ^ 2 - 1) := by
    have h : 4 * α = 2 * α + 2 * α := by ring
    rw [h, Real.sin_add, h2s, h2c]
    ring
  have h34 : Real.sin (3 * α) = Real.sin (4 * α) := by
    have h : 3 * α = Real.pi - 4 * α := by dsimp [α]; ring
    rw [h, Real.sin_pi_sub]
  have hprod : s * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) = 0 := by
    linear_combination h4s.symm - h34 + h3s
  have hcubic : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hs_pos.ne'
  dsimp [u]
  linear_combination hcubic

private lemma heptagon_u_gt_one :
    1 < 2 * Real.cos (Real.pi / 7) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc1_pos : 0 < Real.cos (Real.pi / 7) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc2_pos : 0 < Real.cos (2 * Real.pi / 7) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2c : Real.cos (2 * Real.pi / 7) = 2 * Real.cos (Real.pi / 7) ^ 2 - 1 := by
    have h : 2 * Real.pi / 7 = Real.pi / 7 + Real.pi / 7 := by ring
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 7)
    rw [h, Real.cos_add]
    linear_combination -hsc
  nlinarith

private lemma sum_range_div_const (n : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    ∑ k ∈ Finset.range n, (f k / c) = (∑ k ∈ Finset.range n, f k) / c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, add_div]

private lemma sum_range_cast_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_succ_cast_real (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_cast_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_succ_sq_cast_real (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma not_sq_eq_two_rat (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have hden_pos : 0 < q.den := q.pos
  have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hnum_eq : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 2 := by
    rw [Rat.num_div_den q]; exact hq
  have hq_int : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at hnum_eq
    exact hnum_eq
  have hz : (q.num : ℤ) ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hq_int
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = (q.num : ℤ) ^ 2 := by
      push_cast; exact sq_abs q.num
    have h2 : ((2 * q.den ^ 2 : ℕ) : ℤ) = 2 * (q.den : ℤ) ^ 2 := by push_cast; rfl
    have h3 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * q.den ^ 2 : ℕ) : ℤ) := by
      rw [h1, h2]; exact hz
    exact_mod_cast h3
  have hdvd_num2 : 2 ∣ q.num.natAbs ^ 2 := ⟨q.den ^ 2, hnat⟩
  have hdvd_num : 2 ∣ q.num.natAbs := Nat.prime_two.dvd_of_dvd_pow hdvd_num2
  rcases hdvd_num with ⟨k, hk⟩
  have hden2 : q.den ^ 2 = 2 * k ^ 2 := by
    rw [hk] at hnat
    have h4 : 2 * (2 * k ^ 2) = 2 * q.den ^ 2 := by linear_combination hnat
    exact (mul_left_cancel₀ (by norm_num : (2 : ℕ) ≠ 0) h4).symm
  have hdvd_den2 : 2 ∣ q.den ^ 2 := ⟨k ^ 2, hden2⟩
  have hdvd_den : 2 ∣ q.den := Nat.prime_two.dvd_of_dvd_pow hdvd_den2
  have hdvd_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
  have hgcd : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
  rw [hgcd] at hdvd_gcd
  omega

/-! ============================================================================
# Section 1: Banū Mūsā, *Verba Filiorum* (c. 835–870 CE)
Catalog work: `islamic-classical/banu-musa-measurement-figures`
============================================================================ -/

/-- **banu-musa-prop4-circle-area** (Props. I–IV, Curtze 1885 pp. 113–122).
The area of a circle of radius `r` equals half the radius times the circumference, and lies
strictly between the corresponding products for any shorter (inscribed) and longer
(circumscribed) polygon perimeter. -/
def BanuMusaProp4CircleArea : Prop :=
  ∀ r : ℝ, 0 < r →
    Real.pi * r ^ 2 = (1 / 2) * r * (2 * Real.pi * r) ∧
    (∀ P : ℝ, 2 * Real.pi * r < P → Real.pi * r ^ 2 < (1 / 2) * r * P) ∧
    (∀ p : ℝ, p < 2 * Real.pi * r → (1 / 2) * r * p < Real.pi * r ^ 2)

theorem BanuMusaProp4CircleArea_true : BanuMusaProp4CircleArea := by
  intro r hr
  refine ⟨by ring, ?_, ?_⟩
  · intro P hP
    have h1 : 0 < (1 / 2 : ℝ) * r := by positivity
    have h2 : (1 / 2) * r * (2 * Real.pi * r) < (1 / 2) * r * P :=
      mul_lt_mul_of_pos_left hP h1
    have heq : Real.pi * r ^ 2 = (1 / 2) * r * (2 * Real.pi * r) := by ring
    linarith
  · intro p hp
    have h1 : 0 < (1 / 2 : ℝ) * r := by positivity
    have h2 : (1 / 2) * r * p < (1 / 2) * r * (2 * Real.pi * r) :=
      mul_lt_mul_of_pos_left hp h1
    have heq : Real.pi * r ^ 2 = (1 / 2) * r * (2 * Real.pi * r) := by ring
    linarith

/-- **banu-musa-prop5-circle-ratio** (Prop. V, Curtze 1885 pp. 122–125).
The ratio of circumference to diameter is the same constant for all circles, and the ratio of
the areas of two circles equals the ratio of the squares of their radii (or diameters). -/
def BanuMusaProp5CircleRatio : Prop :=
  ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
    (2 * Real.pi * r₁) / (2 * r₁) = (2 * Real.pi * r₂) / (2 * r₂) ∧
    (Real.pi * r₁ ^ 2) / (Real.pi * r₂ ^ 2) = r₁ ^ 2 / r₂ ^ 2

theorem BanuMusaProp5CircleRatio_true : BanuMusaProp5CircleRatio := by
  intro r₁ r₂ hr₁ hr₂
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  constructor
  · field_simp [hr₁.ne', hr₂.ne'] <;> ring
  · field_simp [hpi, hr₂.ne'] <;> ring

/-- **banu-musa-prop6-pi-bounds** (Prop. VI, Curtze 1885 pp. 125–133).
Archimedes's bounds for the ratio of circumference to diameter, reproduced and explained by the
Banū Mūsā: `3 + 10/71 < π < 3 + 1/7`. -/
def BanuMusaProp6PiBounds : Prop :=
  (3 : ℝ) + 10 / 71 < Real.pi ∧ Real.pi < (3 : ℝ) + 1 / 7

theorem BanuMusaProp6PiBounds_true : BanuMusaProp6PiBounds := by
  exact ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4]⟩

/-- **banu-musa-prop7-heron-formula** (Prop. VII, Curtze 1885 pp. 133–138).
The Banū Mūsā's proof of Heron's formula: for any triangle with sides `a, b, c`, altitude `h`
to side `c` dividing `c` into `p` and `c - p`, and semiperimeter `s = (a + b + c) / 2`,
the squared area `((1/2) * c * h)^2` equals `s * (s - a) * (s - b) * (s - c)`. -/
def BanuMusaProp7HeronFormula : Prop :=
  ∀ a b c p h : ℝ,
    a ^ 2 = p ^ 2 + h ^ 2 →
    b ^ 2 = (c - p) ^ 2 + h ^ 2 →
    let s := (a + b + c) / 2
    ((1 / 2) * c * h) ^ 2 = s * (s - a) * (s - b) * (s - c)

theorem BanuMusaProp7HeronFormula_true : BanuMusaProp7HeronFormula := by
  intro a b c p h ha hb s
  have h1 : ((1 / 2) * c * h) ^ 2 = (4 * a ^ 2 * c ^ 2 - (a ^ 2 - b ^ 2 + c ^ 2) ^ 2) / 16 := by
    rw [ha, hb]; ring
  rw [h1]
  dsimp [s]
  ring

/-- **banu-musa-prop9-cone-lateral-area** (Prop. IX, Curtze 1885 pp. 142–145).
The lateral surface area of a right circular cone of base radius `r`, height `h`, and slant
height `l` (`l^2 = r^2 + h^2`) equals half the slant height times the base circumference
(`π r l`), and strictly exceeds the area of its circular base (`π r^2`). -/
def BanuMusaProp9ConeLateralArea : Prop :=
  ∀ r h l : ℝ, 0 < r → 0 < h → 0 < l → l ^ 2 = r ^ 2 + h ^ 2 →
    Real.pi * r * l = (1 / 2) * l * (2 * Real.pi * r) ∧
    Real.pi * r ^ 2 < Real.pi * r * l

theorem BanuMusaProp9ConeLateralArea_true : BanuMusaProp9ConeLateralArea := by
  intro r h l hr hh hl hpyth
  refine ⟨by ring, ?_⟩
  have hrl : r < l := by nlinarith
  have hpr : 0 < Real.pi * r := mul_pos Real.pi_pos hr
  have hmul : Real.pi * r * r < Real.pi * r * l := mul_lt_mul_of_pos_left hrl hpr
  have heq : Real.pi * r ^ 2 = Real.pi * r * r := by ring
  linarith

/-- **banu-musa-prop10-frustum-lateral-area** (Prop. X, Curtze 1885 pp. 145–147).
The lateral surface area of a right conical frustum with base radii `r₁ > r₂ > 0` obtained as
the difference of two similar right cones of slant heights `l₁ > l₂ > 0` (`r₁ / l₁ = r₂ / l₂`)
equals the slant height `l₁ - l₂` times the average of the two base circumferences. -/
def BanuMusaProp10FrustumLateralArea : Prop :=
  ∀ r₁ r₂ l₁ l₂ : ℝ, 0 < r₂ → r₂ < r₁ → 0 < l₂ → l₂ < l₁ → r₁ * l₂ = r₂ * l₁ →
    Real.pi * r₁ * l₁ - Real.pi * r₂ * l₂ =
      (l₁ - l₂) * ((2 * Real.pi * r₁ + 2 * Real.pi * r₂) / 2)

theorem BanuMusaProp10FrustumLateralArea_true : BanuMusaProp10FrustumLateralArea := by
  intro r₁ r₂ l₁ l₂ _ _ _ _ hsim
  linear_combination Real.pi * hsim

/-- **banu-musa-prop14-sphere-surface** (Props. XI–XIV, Curtze 1885 pp. 147–160).
(1) Telescoping frustum-band lemma (Props. XI–XII): if `n` frustum bands of common slant height
`s` satisfy `s * (r_k + r_{k+1}) = 2 * a * (h_{k+1} - h_k)`, then the total lateral area equals
`2 π a (h_n - h_0)`.
(2) Surface area of a hemisphere (`2 π r^2`) and full sphere (`4 π r^2`), four times the area
of a great circle and equal to the diameter times the great-circle circumference. -/
def BanuMusaProp14SphereSurface : Prop :=
  (∀ (n : ℕ) (s a : ℝ) (r h : ℕ → ℝ),
    (∀ k < n, s * (r k + r (k + 1)) = 2 * a * (h (k + 1) - h k)) →
    ∑ k ∈ Finset.range n, Real.pi * s * (r k + r (k + 1)) =
      2 * Real.pi * a * (h n - h 0)) ∧
  (∀ R : ℝ, 0 < R →
    2 * Real.pi * R ^ 2 = 2 * (Real.pi * R ^ 2) ∧
    4 * Real.pi * R ^ 2 = 4 * (Real.pi * R ^ 2) ∧
    4 * Real.pi * R ^ 2 = (2 * R) * (2 * Real.pi * R))

theorem BanuMusaProp14SphereSurface_true : BanuMusaProp14SphereSurface := by
  constructor
  · intro n s a r h hrel
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (fun k hk => hrel k (by omega))]
      have hlast : s * (r n + r (n + 1)) = 2 * a * (h (n + 1) - h n) :=
        hrel n (by omega)
      linear_combination Real.pi * hlast
  · intro R _
    exact ⟨by ring, by ring, by ring⟩

/-- **banu-musa-prop15-sphere-volume** (Prop. XV, Curtze 1885 pp. 160–162).
The volume of a sphere of radius `r` equals one-third of its radius times its surface area
(`(4/3) π r^3 = (1/3) r · 4 π r^2`), and equals two-thirds of its circumscribing cylinder
(`π r^2 · 2r`). -/
def BanuMusaProp15SphereVolume : Prop :=
  ∀ r : ℝ, 0 < r →
    (4 / 3 : ℝ) * Real.pi * r ^ 3 = (1 / 3) * r * (4 * Real.pi * r ^ 2) ∧
    (4 / 3 : ℝ) * Real.pi * r ^ 3 = (2 / 3) * (Real.pi * r ^ 2 * (2 * r))

theorem BanuMusaProp15SphereVolume_true : BanuMusaProp15SphereVolume := by
  intro r _
  exact ⟨by ring, by ring⟩

/-- **banu-musa-prop16-two-mean-proportionals** (Props. XVI–XVII, Curtze 1885 pp. 162–169).
For any positive real magnitudes `a, b > 0`, there exist unique positive `x, y > 0` in continued
proportion `a : x = x : y = y : b` (`a * y = x^2` and `x * b = y^2`), which satisfy
`x^3 = a^2 * b` and `y^3 = a * b^2` (providing cube-root extraction when `a = 1`). -/
def BanuMusaProp16TwoMeanProportionals : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ a * y = x ^ 2 ∧ x * b = y ^ 2 ∧
      x ^ 3 = a ^ 2 * b ∧ y ^ 3 = a * b ^ 2 ∧
      (∀ x' y' : ℝ, 0 < x' → 0 < y' → a * y' = x' ^ 2 → x' * b = y' ^ 2 →
        x' = x ∧ y' = y)

theorem BanuMusaProp16TwoMeanProportionals_true : BanuMusaProp16TwoMeanProportionals := by
  intro a b ha hb
  let f : ℝ → ℝ := fun t => t ^ 3 - a ^ 2 * b
  have hcont : ContinuousOn f (Set.Icc 0 (a ^ 2 * b + 1)) := by
    dsimp [f]; fun_prop
  have hM_pos : 0 < a ^ 2 * b := mul_pos (sq_pos_of_pos ha) hb
  have h0 : f 0 ≤ 0 := by
    dsimp [f]; linarith
  have h1 : 0 ≤ f (a ^ 2 * b + 1) := by
    dsimp [f]
    set M := a ^ 2 * b
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM_pos.le 3
    have hexp : (M + 1) ^ 3 - M = M ^ 3 + 3 * M ^ 2 + 2 * M + 1 := by ring
    linarith
  have hle : (0 : ℝ) ≤ a ^ 2 * b + 1 := by linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f (a ^ 2 * b + 1)) := ⟨h0, h1⟩
  rcases intermediate_value_Icc hle hcont hmem with ⟨x, ⟨hx0, _⟩, hfx⟩
  have hx3 : x ^ 3 = a ^ 2 * b := by dsimp [f] at hfx; linarith
  have hx_pos : 0 < x := by
    rcases lt_or_eq_of_le hx0 with hlt | hEq
    · exact hlt
    · exfalso
      rw [← hEq] at hx3
      linarith
  let y : ℝ := x ^ 2 / a
  have hy_pos : 0 < y := div_pos (sq_pos_of_pos hx_pos) ha
  have hay : a * y = x ^ 2 := by
    dsimp [y]; field_simp [ha.ne'] <;> ring
  have hxb : x * b = y ^ 2 := by
    have ha2 : a ^ 2 * (x * b - y ^ 2) = 0 := by
      linear_combination -x * hx3 - (x ^ 2 + a * y) * hay
    have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    have := (mul_eq_zero.mp ha2).resolve_left ha2_ne
    linarith
  have hy3 : y ^ 3 = a * b ^ 2 := by
    have ha3 : a ^ 3 * (y ^ 3 - a * b ^ 2) = 0 := by
      have h1 : (a * y) ^ 3 = x ^ 6 := by rw [hay]; ring
      have h2 : x ^ 6 = (a ^ 2 * b) ^ 2 := by
        calc x ^ 6 = (x ^ 3) ^ 2 := by ring
          _ = (a ^ 2 * b) ^ 2 := by rw [hx3]
      linear_combination h1 + h2
    have ha3_ne : a ^ 3 ≠ 0 := pow_ne_zero 3 ha.ne'
    have := (mul_eq_zero.mp ha3).resolve_left ha3_ne
    linarith
  refine ⟨x, y, hx_pos, hy_pos, hay, hxb, hx3, hy3, ?_⟩
  intro x' y' hx' hy' hay' hxb'
  have hx'3 : x' ^ 3 = a ^ 2 * b := by
    have h1 : x' ^ 4 = a ^ 2 * y' ^ 2 := by
      calc x' ^ 4 = (x' ^ 2) ^ 2 := by ring
        _ = (a * y') ^ 2 := by rw [← hay']
        _ = a ^ 2 * y' ^ 2 := by ring
    have h2 : x' * (x' ^ 3 - a ^ 2 * b) = 0 := by
      linear_combination h1 - a ^ 2 * hxb'
    have h3 := (mul_eq_zero.mp h2).resolve_left hx'.ne'
    linarith
  have hdiff : (x' - x) * (x' ^ 2 + x' * x + x ^ 2) = 0 := by
    linear_combination hx'3 - hx3
  have hquad_pos : 0 < x' ^ 2 + x' * x + x ^ 2 := by
    have h1 : 0 < x' ^ 2 := sq_pos_of_pos hx'
    have h2 : 0 < x' * x := mul_pos hx' hx_pos
    have h3 : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    linarith
  have hxx : x' = x := by
    have := (mul_eq_zero.mp hdiff).resolve_right hquad_pos.ne'
    linarith
  have hyy : y' = y := by
    have h : a * (y' - y) = 0 := by
      rw [hxx] at hay'
      linear_combination hay' - hay
    have := (mul_eq_zero.mp h).resolve_left ha.ne'
    linarith
  exact ⟨hxx, hyy⟩

/-- **banu-musa-prop18-angle-trisection** (Prop. XVIII, Curtze 1885 pp. 170–176).
The Banū Mūsā's neusis/conchoid angle trisection: given a circle of radius `r > 0` centered at
`O = (0, 0)` and angle `3φ`, setting `A = (r cos(3φ), r sin(3φ))`, `C = (-r cos φ, r sin φ)`,
and `D = (-2r cos φ, 0)` on the extended diameter `OB` yields:
(1) `A` and `C` lie on the circle of radius `r`,
(2) the inserted chord segment has length `|CD| = r`,
(3) `A, C, D` are collinear, and
(4) `cos(3φ) = 4 cos^3 φ - 3 cos φ` (the trisection cubic). -/
def BanuMusaProp18AngleTrisection : Prop :=
  ∀ r φ : ℝ, 0 < r →
    let Ax := r * Real.cos (3 * φ)
    let Ay := r * Real.sin (3 * φ)
    let Cx := -(r * Real.cos φ)
    let Cy := r * Real.sin φ
    let Dx := -(2 * r * Real.cos φ)
    let Dy := (0 : ℝ)
    Ax ^ 2 + Ay ^ 2 = r ^ 2 ∧
    Cx ^ 2 + Cy ^ 2 = r ^ 2 ∧
    (Cx - Dx) ^ 2 + (Cy - Dy) ^ 2 = r ^ 2 ∧
    (Ax - Dx) * (Cy - Dy) - (Ay - Dy) * (Cx - Dx) = 0 ∧
    Real.cos (3 * φ) = 4 * Real.cos φ ^ 3 - 3 * Real.cos φ

theorem BanuMusaProp18AngleTrisection_true : BanuMusaProp18AngleTrisection := by
  intro r φ _ Ax Ay Cx Cy Dx Dy
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hsc3 : Real.sin (3 * φ) ^ 2 + Real.cos (3 * φ) ^ 2 = 1 := Real.sin_sq_add_cos_sq (3 * φ)
  have h2s : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := by
    have h : 2 * φ = φ + φ := by ring
    rw [h, Real.sin_add]; ring
  have h2c : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := by
    have h : 2 * φ = φ + φ := by ring
    rw [h, Real.cos_add]; linear_combination -hsc
  have h3c : Real.cos (3 * φ) = 4 * Real.cos φ ^ 3 - 3 * Real.cos φ := by
    have h : 3 * φ = 2 * φ + φ := by ring
    rw [h, Real.cos_add, h2c, h2s]
    linear_combination -2 * Real.cos φ * hsc
  have h3s : Real.sin (3 * φ) = 3 * Real.sin φ - 4 * Real.sin φ ^ 3 := by
    have h : 3 * φ = 2 * φ + φ := by ring
    rw [h, Real.sin_add, h2s, h2c]
    linear_combination 4 * Real.sin φ * hsc
  refine ⟨?_, ?_, ?_, ?_, h3c⟩
  · dsimp [Ax, Ay]; linear_combination r ^ 2 * hsc3
  · dsimp [Cx, Cy]; linear_combination r ^ 2 * hsc
  · dsimp [Cx, Cy, Dx, Dy]; linear_combination r ^ 2 * hsc
  · dsimp [Ax, Ay, Cx, Cy, Dx, Dy]
    rw [h3c, h3s]
    linear_combination 4 * r ^ 2 * Real.sin φ * Real.cos φ * hsc

/-! ============================================================================
# Section 2: Abū Sahl al-Qūhī — Archimedes Lacuna, Paraboloid, & `π = 3 + 1/9`
Catalog work: `islamic-classical/al-quhi-paraboloid-archimedes`
============================================================================ -/

/-- **al-quhi-sphere-segment-height-cubic** (Berggren 1996, *Centaurus* 38, pp. 149–150).
For a spherical segment of sphere radius `r > 0`, height `h > 0`, curved surface area
`a = 2 π r h`, and volume `v = (π / 3) h^2 (3r - h) > 0`, eliminating `r` yields the depressed
cubic `h^3 - (3a / (2π)) h + 3v / π = 0`, and eliminating `h` yields
`r^3 - (a^2 / (4π v)) r^2 + a^3 / (24 π^2 v) = 0`. -/
def AlQuhiSphereSegmentCubic : Prop :=
  ∀ r h a v : ℝ, 0 < r → 0 < h → 0 < v →
    a = 2 * Real.pi * r * h →
    v = (Real.pi / 3) * h ^ 2 * (3 * r - h) →
    h ^ 3 - (3 * a / (2 * Real.pi)) * h + 3 * v / Real.pi = 0 ∧
    r ^ 3 - (a ^ 2 / (4 * Real.pi * v)) * r ^ 2 + a ^ 3 / (24 * Real.pi ^ 2 * v) = 0

theorem AlQuhiSphereSegmentCubic_true : AlQuhiSphereSegmentCubic := by
  intro r h a v _ hh hv ha hv_eq
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  constructor
  · rw [ha, hv_eq]
    field_simp [hpi] <;> ring
  · rw [ha, hv_eq]
    have hv_ne : (Real.pi / 3) * h ^ 2 * (3 * r - h) ≠ 0 := by rw [← hv_eq]; exact hv.ne'
    have h3r : 3 * r - h ≠ 0 := by
      intro h0
      apply hv_ne
      rw [h0]; ring
    set D := 3 * r - h with hD
    have hD_ne : D ≠ 0 := h3r
    have hh_ne : h ≠ 0 := hh.ne'
    field_simp [hpi, hh_ne, hD_ne]
    rw [hD]
    ring

/-- **al-quhi-sphere-segment-diorismos-bound** (Berggren 1996, pp. 151–152, 165–176).
For every spherical segment `0 < h ≤ 2r` with cap area `a = 2 π r h` and volume
`v = (π / 3) h^2 (3r - h)`, al-Qūhī's squared cone-ratio `c^2 = 8 r^3 / (h (3r - h)^2)`
satisfies `c^2 ≥ 2` with equality if and only if `h = r` (a hemisphere). Equivalently,
`18 π v^2 ≤ a^3`, with maximum volume for fixed cap area uniquely attained at the hemisphere. -/
def AlQuhiSphereSegmentDiorismos : Prop :=
  ∀ r h : ℝ, 0 < r → 0 < h → h ≤ 2 * r →
    let a := 2 * Real.pi * r * h
    let v := (Real.pi / 3) * h ^ 2 * (3 * r - h)
    2 ≤ (8 * r ^ 3) / (h * (3 * r - h) ^ 2) ∧
    ((8 * r ^ 3) / (h * (3 * r - h) ^ 2) = 2 ↔ h = r) ∧
    18 * Real.pi * v ^ 2 ≤ a ^ 3

theorem AlQuhiSphereSegmentDiorismos_true : AlQuhiSphereSegmentDiorismos := by
  intro r h hr hh hle a v
  have h3rh : 0 < 3 * r - h := by linarith
  have hden : 0 < h * (3 * r - h) ^ 2 := mul_pos hh (sq_pos_of_pos h3rh)
  have h4rh : 0 < 4 * r - h := by linarith
  have hfact : 8 * r ^ 3 - 2 * (h * (3 * r - h) ^ 2) = 2 * (h - r) ^ 2 * (4 * r - h) := by ring
  have hdiff_nn : 0 ≤ 8 * r ^ 3 - 2 * (h * (3 * r - h) ^ 2) := by
    rw [hfact]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (h - r))) h4rh.le
  refine ⟨?_, ?_, ?_⟩
  · have hsub : (8 * r ^ 3) / (h * (3 * r - h) ^ 2) - 2 =
        (8 * r ^ 3 - 2 * (h * (3 * r - h) ^ 2)) / (h * (3 * r - h) ^ 2) := by
      rw [sub_div, mul_div_cancel_right₀ 2 hden.ne']
    have hnn : 0 ≤ (8 * r ^ 3 - 2 * (h * (3 * r - h) ^ 2)) / (h * (3 * r - h) ^ 2) :=
      div_nonneg hdiff_nn hden.le
    linarith
  · rw [div_eq_iff hden.ne']
    constructor
    · intro heq
      have h0 : 2 * (h - r) ^ 2 * (4 * r - h) = 0 := by linear_combination -hfact + heq
      have h0' : (h - r) ^ 2 = 0 := by
        have h1 := (mul_eq_zero.mp h0).resolve_right h4rh.ne'
        exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
      have hhr : h - r = 0 := sq_eq_zero_iff.mp h0'
      linarith
    · intro hr_eq
      rw [hr_eq]; ring
  · dsimp [a, v]
    have hdiff2 :
        (2 * Real.pi * r * h) ^ 3 - 18 * Real.pi * ((Real.pi / 3) * h ^ 2 * (3 * r - h)) ^ 2 =
          2 * Real.pi ^ 3 * h ^ 3 * (h - r) ^ 2 * (4 * r - h) := by ring
    have hrhs : 0 ≤ 2 * Real.pi ^ 3 * h ^ 3 * (h - r) ^ 2 * (4 * r - h) := by
      have hpi3 : 0 < Real.pi ^ 3 := pow_pos Real.pi_pos 3
      have hh3 : 0 < h ^ 3 := pow_pos hh 3
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpi3.le) hh3.le) (sq_nonneg (h - r)))
        h4rh.le
    linarith

/-- **al-quhi-sphere-segment-two-solutions** (Berggren 1996, pp. 151–154, 176–185).
Al-Qūhī's complete classification by the squared ratio `K = c^2 = 8 / (t (3 - t)^2)` where
`t = h / r ∈ (0, 2]`:
(1) At the full sphere `t = 2`, `K = 4`, and among all segments larger than a hemisphere
`1 ≤ t ≤ 2`, `2 ≤ t (3 - t)^2 ≤ 4` (so the full sphere minimizes volume for fixed cap area).
(2) For `2 < K ≤ 4` (`√2 < c ≤ 2`), there exist TWO solutions `t₁ ∈ (0, 1)` and `t₂ ∈ (1, 2]`.
(3) For `K > 4` (`c > 2`), there is NO solution in `[1, 2]` and a UNIQUE solution in `(0, 1)`. -/
def AlQuhiSphereSegmentClassification : Prop :=
  (∀ t : ℝ, 1 ≤ t → t ≤ 2 → 2 ≤ t * (3 - t) ^ 2 ∧ t * (3 - t) ^ 2 ≤ 4) ∧
  (∀ K : ℝ, 2 < K → K ≤ 4 →
    (∃ t₁ : ℝ, 0 < t₁ ∧ t₁ < 1 ∧ 8 / (t₁ * (3 - t₁) ^ 2) = K) ∧
    (∃ t₂ : ℝ, 1 < t₂ ∧ t₂ ≤ 2 ∧ 8 / (t₂ * (3 - t₂) ^ 2) = K)) ∧
  (∀ K : ℝ, 4 < K →
    (∀ t : ℝ, 1 ≤ t → t ≤ 2 → 8 / (t * (3 - t) ^ 2) ≠ K) ∧
    (∃! t : ℝ, 0 < t ∧ t < 1 ∧ 8 / (t * (3 - t) ^ 2) = K))

theorem AlQuhiSphereSegmentClassification_true : AlQuhiSphereSegmentClassification := by
  let g : ℝ → ℝ := fun t => t * (3 - t) ^ 2
  have hg_cont : Continuous g :=
    continuous_id.mul ((continuous_const.sub continuous_id).pow 2)
  have hg_mono_01 : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → g x < g y := by
    intro x y hx hxy hy
    dsimp [g]
    have hfact : y * (3 - y) ^ 2 - x * (3 - x) ^ 2 =
        (y - x) * (9 - 6 * (x + y) + (x ^ 2 + x * y + y ^ 2)) := by ring
    have hpos1 : 0 < y - x := by linarith
    have hident : 9 - 6 * (x + y) + (x ^ 2 + x * y + y ^ 2) =
        3 * (1 - x) + 3 * (1 - y) + (1 - x) ^ 2 + (1 - x) * (1 - y) + (1 - y) ^ 2 := by ring
    have ha : 0 < 1 - x := by linarith
    have hb : 0 ≤ 1 - y := by linarith
    have hpos2 : 0 < 9 - 6 * (x + y) + (x ^ 2 + x * y + y ^ 2) := by
      rw [hident]
      have h1 : 0 ≤ (1 - x) ^ 2 := sq_nonneg (1 - x)
      have h2 : 0 ≤ (1 - x) * (1 - y) := mul_nonneg ha.le hb
      have h3 : 0 ≤ (1 - y) ^ 2 := sq_nonneg (1 - y)
      linarith
    have hmul : 0 < (y - x) * (9 - 6 * (x + y) + (x ^ 2 + x * y + y ^ 2)) := mul_pos hpos1 hpos2
    linarith
  have hg_bounds_12 : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → 2 ≤ g t ∧ g t ≤ 4 := by
    intro t ht1 ht2
    dsimp [g]
    constructor
    · have hfact2 : t * (3 - t) ^ 2 - 2 = (2 - t) * (3 - (t - 2) ^ 2) := by ring
      have h1 : 0 ≤ 2 - t := by linarith
      have h2 : (t - 2) ^ 2 ≤ 1 := by nlinarith
      have h3 : 0 ≤ 3 - (t - 2) ^ 2 := by linarith
      have hmul : 0 ≤ (2 - t) * (3 - (t - 2) ^ 2) := mul_nonneg h1 h3
      linarith
    · have hfact : 4 - t * (3 - t) ^ 2 = (t - 1) ^ 2 * (4 - t) := by ring
      have h1 : 0 ≤ (t - 1) ^ 2 := sq_nonneg (t - 1)
      have h2 : 0 ≤ 4 - t := by linarith
      have hmul : 0 ≤ (t - 1) ^ 2 * (4 - t) := mul_nonneg h1 h2
      linarith
  refine ⟨hg_bounds_12, ?_, ?_⟩
  · intro K hK2 hK4
    have hKpos : 0 < K := by linarith
    have hval_pos : 0 < 8 / K := div_pos (by norm_num) hKpos
    have hval_ge2 : 2 ≤ 8 / K := by
      have hsub : 8 / K - 2 = (8 - 2 * K) / K := by field_simp [hKpos.ne'] <;> ring
      have hnn : 0 ≤ (8 - 2 * K) / K := div_nonneg (by linarith) hKpos.le
      linarith
    have hval_lt4 : 8 / K < 4 := by
      have hsub : 4 - 8 / K = (4 * K - 8) / K := by field_simp [hKpos.ne'] <;> ring
      have hpos : 0 < (4 * K - 8) / K := div_pos (by linarith) hKpos
      linarith
    constructor
    · have hcont : ContinuousOn g (Set.Icc 0 1) := hg_cont.continuousOn
      have hmem : 8 / K ∈ Set.Icc (g 0) (g 1) := by
        dsimp [g]; constructor <;> linarith
      rcases intermediate_value_Icc (by norm_num) hcont hmem with ⟨t₁, ⟨ht10, ht11⟩, hgt1⟩
      have ht1_pos : 0 < t₁ := by
        rcases lt_or_eq_of_le ht10 with hlt | hEq
        · exact hlt
        · exfalso; rw [← hEq] at hgt1; dsimp [g] at hgt1; linarith
      have ht1_lt1 : t₁ < 1 := by
        rcases lt_or_eq_of_le ht11 with hlt | hEq
        · exact hlt
        · exfalso; rw [hEq] at hgt1; dsimp [g] at hgt1; linarith
      refine ⟨t₁, ht1_pos, ht1_lt1, ?_⟩
      dsimp [g] at hgt1
      rw [hgt1]; field_simp [hKpos.ne'] <;> ring
    · have hcont : ContinuousOn (fun t => -g t) (Set.Icc 1 2) := hg_cont.neg.continuousOn
      have hmem : -(8 / K) ∈ Set.Icc (-g 1) (-g 2) := by
        dsimp [g]; constructor <;> linarith
      rcases intermediate_value_Icc (by norm_num) hcont hmem with ⟨t₂, ⟨ht21, ht22⟩, hgt2⟩
      have hgt2' : g t₂ = 8 / K := by linarith
      have ht2_gt1 : 1 < t₂ := by
        rcases lt_or_eq_of_le ht21 with hlt | hEq
        · exact hlt
        · exfalso; rw [← hEq] at hgt2'; dsimp [g] at hgt2'; linarith
      refine ⟨t₂, ht2_gt1, ht22, ?_⟩
      dsimp [g] at hgt2'
      rw [hgt2']; field_simp [hKpos.ne'] <;> ring
  · intro K hK4
    have hKpos : 0 < K := by linarith
    constructor
    · intro t ht1 ht2 heq
      have hgt := (hg_bounds_12 t ht1 ht2).1
      have hgt_pos : 0 < t * (3 - t) ^ 2 := by dsimp [g] at hgt; linarith
      have hmul : 8 = K * (t * (3 - t) ^ 2) := by
        rw [div_eq_iff hgt_pos.ne'] at heq; exact heq
      have hgt' : 2 ≤ t * (3 - t) ^ 2 := hgt
      nlinarith
    · have hval_pos : 0 < 8 / K := div_pos (by norm_num) hKpos
      have hval_lt2 : 8 / K < 2 := by
        have hsub : 2 - 8 / K = (2 * K - 8) / K := by field_simp [hKpos.ne'] <;> ring
        have hpos : 0 < (2 * K - 8) / K := div_pos (by linarith) hKpos
        linarith
      have hcont : ContinuousOn g (Set.Icc 0 1) := hg_cont.continuousOn
      have hmem : 8 / K ∈ Set.Icc (g 0) (g 1) := by
        dsimp [g]; constructor <;> linarith
      rcases intermediate_value_Icc (by norm_num) hcont hmem with ⟨t, ⟨ht0, ht1⟩, hgt⟩
      have ht_pos : 0 < t := by
        rcases lt_or_eq_of_le ht0 with hlt | hEq
        · exact hlt
        · exfalso; rw [← hEq] at hgt; dsimp [g] at hgt; linarith
      have ht_lt1 : t < 1 := by
        rcases lt_or_eq_of_le ht1 with hlt | hEq
        · exact hlt
        · exfalso; rw [hEq] at hgt; dsimp [g] at hgt; linarith
      refine ⟨t, ⟨ht_pos, ht_lt1, ?_⟩, ?_⟩
      · dsimp [g] at hgt
        rw [hgt]; field_simp [hKpos.ne'] <;> ring
      · rintro t' ⟨ht'0, ht'1, hK'⟩
        have hgt'_pos : 0 < g t' := by
          dsimp [g]; exact mul_pos ht'0 (sq_pos_of_pos (by linarith))
        have hgt' : g t' = 8 / K := by
          dsimp [g] at hgt'_pos ⊢
          rw [div_eq_iff hgt'_pos.ne'] at hK'
          rw [eq_div_iff hKpos.ne']
          linear_combination -hK'
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt_lt
        · have := hg_mono_01 t' t ht'0.le hlt ht_lt1.le
          linarith
        · have := hg_mono_01 t t' ht_pos.le hgt_lt ht'1.le
          linarith

/-- **al-quhi-paraboloid-volume** (al-Qūhī, *Measurement of the Paraboloid*, c. 975 CE).
By inscribing and circumscribing `n` equal-height cylinders inside the paraboloid of revolution
(`r(x)^2 ∝ x`), the inscribed and circumscribed cylinder-volume ratios are `(n-1)/(2n)` and
`(n+1)/(2n)`, squeezing `1/2` uniquely; hence the paraboloid volume is `(1/2) π r^2 h`. -/
def AlQuhiParaboloidVolume : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    (∑ k ∈ Finset.range n, ((k : ℝ) / n)) / n = ((n : ℝ) - 1) / (2 * n) ∧
    (∑ k ∈ Finset.range n, (((k : ℝ) + 1) / n)) / n = ((n : ℝ) + 1) / (2 * n) ∧
    (∑ k ∈ Finset.range n, ((k : ℝ) / n)) / n < 1 / 2 ∧
    (1 / 2 : ℝ) < (∑ k ∈ Finset.range n, (((k : ℝ) + 1) / n)) / n) ∧
  (∀ V : ℝ,
    (∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.range n, ((k : ℝ) / n)) / n ≤ V ∧
      V ≤ (∑ k ∈ Finset.range n, (((k : ℝ) + 1) / n)) / n) →
    V = 1 / 2)

theorem AlQuhiParaboloidVolume_true : AlQuhiParaboloidVolume := by
  have h1 : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.range n, ((k : ℝ) / n)) / n = ((n : ℝ) - 1) / (2 * n) ∧
      (∑ k ∈ Finset.range n, (((k : ℝ) + 1) / n)) / n = ((n : ℝ) + 1) / (2 * n) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : (∑ k ∈ Finset.range n, ((k : ℝ) / n)) / n = ((n : ℝ) - 1) / (2 * n) := by
      rw [sum_range_div_const, sum_range_cast_real]
      field_simp [hn_pos.ne'] <;> ring
    have hU : (∑ k ∈ Finset.range n, (((k : ℝ) + 1) / n)) / n = ((n : ℝ) + 1) / (2 * n) := by
      rw [sum_range_div_const, sum_range_succ_cast_real]
      field_simp [hn_pos.ne'] <;> ring
    exact ⟨hL, hU⟩
  constructor
  · intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rcases h1 n hn with ⟨hL, hU⟩
    refine ⟨hL, hU, ?_, ?_⟩
    · rw [hL]
      have hsub : (1 / 2 : ℝ) - ((n : ℝ) - 1) / (2 * n) = 1 / (2 * n) := by
        field_simp [hn_pos.ne'] <;> ring
      have hpos : (0 : ℝ) < 1 / (2 * n) := by positivity
      linarith
    · rw [hU]
      have hsub : ((n : ℝ) + 1) / (2 * n) - 1 / 2 = 1 / (2 * n) := by
        field_simp [hn_pos.ne'] <;> ring
      have hpos : (0 : ℝ) < 1 / (2 * n) := by positivity
      linarith
  · intro V hV
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set d : ℝ := 1 / 2 - V
      have hd_pos : 0 < d := by dsimp [d]; linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
      have hn_pos_nat : 0 < n := by
        have hpos : (0 : ℝ) < 1 / d := div_pos (by norm_num) hd_pos
        exact_mod_cast lt_trans hpos hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hbound := (hV n hn1).1
      rw [(h1 n hn1).1] at hbound
      have h2 : ((n : ℝ) - 1) / (2 * n) = 1 / 2 - 1 / (2 * n) := by
        field_simp [hn_pos.ne'] <;> ring
      rw [h2] at hbound
      have hd_le : d ≤ 1 / (2 * (n : ℝ)) := by dsimp [d]; linarith
      have hmul1 : (1 / d) * d < (n : ℝ) * d := mul_lt_mul_of_pos_right hn hd_pos
      have hcan1 : (1 / d) * d = 1 := by field_simp [hd_pos.ne'] <;> ring
      have hnd_gt1 : 1 < (n : ℝ) * d := by linarith
      have hmul2 : (2 * (n : ℝ)) * d ≤ (2 * (n : ℝ)) * (1 / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hd_le (by positivity)
      have hcan2 : (2 * (n : ℝ)) * (1 / (2 * (n : ℝ))) = 1 := by
        field_simp [hn_pos.ne'] <;> ring
      have hcomm : (2 * (n : ℝ)) * d = 2 * ((n : ℝ) * d) := by ring
      linarith
    · set d : ℝ := V - 1 / 2
      have hd_pos : 0 < d := by dsimp [d]; linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
      have hn_pos_nat : 0 < n := by
        have hpos : (0 : ℝ) < 1 / d := div_pos (by norm_num) hd_pos
        exact_mod_cast lt_trans hpos hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hbound := (hV n hn1).2
      rw [(h1 n hn1).2] at hbound
      have h2 : ((n : ℝ) + 1) / (2 * n) = 1 / 2 + 1 / (2 * n) := by
        field_simp [hn_pos.ne'] <;> ring
      rw [h2] at hbound
      have hd_le : d ≤ 1 / (2 * (n : ℝ)) := by dsimp [d]; linarith
      have hmul1 : (1 / d) * d < (n : ℝ) * d := mul_lt_mul_of_pos_right hn hd_pos
      have hcan1 : (1 / d) * d = 1 := by field_simp [hd_pos.ne'] <;> ring
      have hnd_gt1 : 1 < (n : ℝ) * d := by linarith
      have hmul2 : (2 * (n : ℝ)) * d ≤ (2 * (n : ℝ)) * (1 / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hd_le (by positivity)
      have hcan2 : (2 * (n : ℝ)) * (1 / (2 * (n : ℝ))) = 1 := by
        field_simp [hn_pos.ne'] <;> ring
      have hcomm : (2 * (n : ℝ)) * d = 2 * ((n : ℝ) * d) := by ring
      linarith

/-- **al-quhi-center-of-gravity-paraboloid** (al-Qūhī, *On Centers of Gravity*, c. 975–995 CE).
For a paraboloid of revolution subdivided into `n ≥ 2` equal axial slabs, the discrete axial
center-of-gravity moments satisfy the exact rational squeeze
`(∑_{k=0}^{n-1} k^2) / (n ∑_{k=0}^{n-1} k) = (2n - 1)/(3n) < 2/3 < (2n + 1)/(3n) = (∑_{k=1}^n k^2) / (n ∑_{k=1}^n k)`,
uniquely fixing the center of gravity at `2/3` of the axis from the vertex. -/
def AlQuhiParaboloidCenterOfGravity : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) / ((n : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ)) =
      (2 * (n : ℝ) - 1) / (3 * n) ∧
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2) / ((n : ℝ) * ∑ k ∈ Finset.range n, ((k : ℝ) + 1)) =
      (2 * (n : ℝ) + 1) / (3 * n) ∧
    (2 * (n : ℝ) - 1) / (3 * n) < 2 / 3 ∧
    (2 / 3 : ℝ) < (2 * (n : ℝ) + 1) / (3 * n)

theorem AlQuhiParaboloidCenterOfGravity_true : AlQuhiParaboloidCenterOfGravity := by
  intro n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnp1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_range_sq_cast_real, sum_range_cast_real]
    field_simp [hn_pos.ne', hnm1_ne] <;> ring
  · rw [sum_range_succ_sq_cast_real, sum_range_succ_cast_real]
    field_simp [hn_pos.ne', hnp1_ne] <;> ring
  · have hsub : (2 / 3 : ℝ) - (2 * (n : ℝ) - 1) / (3 * n) = 1 / (3 * n) := by
      field_simp [hn_pos.ne'] <;> ring
    have hpos : (0 : ℝ) < 1 / (3 * n) := by positivity
    linarith
  · have hsub : (2 * (n : ℝ) + 1) / (3 * n) - 2 / 3 = 1 / (3 * n) := by
      field_simp [hn_pos.ne'] <;> ring
    have hpos : (0 : ℝ) < 1 / (3 * n) := by positivity
    linarith

/-- **al-quhi-pi-three-and-one-ninth-false** (al-Qūhī, *On the Ratio of Circumference to
Diameter*, c. 990 CE; **settled false**).
Al-Qūhī famously claimed `π = 3 + 1/9 = 28/9` via a flawed center-of-gravity analogy.
This contradicts Archimedes's lower bound (`π > 3.1415 > 3.111... = 28/9`). -/
def AlQuhiPiThreeAndOneNinth : Prop :=
  Real.pi = (3 : ℝ) + 1 / 9

theorem AlQuhiPiThreeAndOneNinth_false : ¬ AlQuhiPiThreeAndOneNinth := by
  intro h
  unfold AlQuhiPiThreeAndOneNinth at h
  have hgt := Real.pi_gt_d4
  linarith

/-! ============================================================================
# Section 3: Abū Sahl al-Qūhī — Regular Heptagon & Conic Constructions (`Ku1`, `Ku2`)
Catalog work: `islamic-classical/al-quhi-heptagon-conics`
============================================================================ -/

/-- **al-quhi-heptagon-124-triangle** (Hogendijk 1984 §2.3, pp. 209–211).
In the regular heptagon `(1:2:4)` triangle with angles `α = π/7`, `2α`, `4α`, the angles sum to
`π`, and its sides proportional to `x = sin(π/7)`, `y = sin(2π/7)`, `z = sin(4π/7)` satisfy
al-Qūhī's two Archimedean division relations `y^2 = (z + x) * x` (`DB^2 = AD · GD`) and
`z^2 = (x + y) * y` (`AG^2 = GB · DB`). -/
def AlQuhiHeptagon124Triangle : Prop :=
  let α := Real.pi / 7
  let x := Real.sin α
  let y := Real.sin (2 * α)
  let z := Real.sin (4 * α)
  α + 2 * α + 4 * α = Real.pi ∧
  0 < x ∧ 0 < y ∧ 0 < z ∧
  y ^ 2 = (z + x) * x ∧
  z ^ 2 = (x + y) * y

theorem AlQuhiHeptagon124Triangle_true : AlQuhiHeptagon124Triangle := by
  unfold AlQuhiHeptagon124Triangle
  intro α x y z
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  set c : ℝ := Real.cos α
  set u : ℝ := 2 * c
  have hcubic : u ^ 3 - u ^ 2 - 2 * u + 1 = 0 := heptagon_cos_cubic_aux
  have hy_eq : y = x * u := by
    dsimp [y, x, u, c]
    have h : 2 * α = α + α := by ring
    rw [h, Real.sin_add]; ring
  have hz_eq : z = x * (u ^ 2 - 1) := by
    have h43 : Real.sin (4 * α) = Real.sin (3 * α) := by
      have h : 4 * α = Real.pi - 3 * α := by dsimp [α]; ring
      rw [h, Real.sin_pi_sub]
    have h2s : Real.sin (2 * α) = 2 * x * c := by
      dsimp [x, c]
      have h : 2 * α = α + α := by ring
      rw [h, Real.sin_add]; ring
    have h2c : Real.cos (2 * α) = 2 * c ^ 2 - 1 := by
      dsimp [c]
      have h : 2 * α = α + α := by ring
      rw [h, Real.cos_add]; linear_combination -hsc
    have h3s : Real.sin (3 * α) = x * (4 * c ^ 2 - 1) := by
      dsimp [x, c]; have h : 3 * α = 2 * α + α := by ring
      rw [h, Real.sin_add, h2s, h2c]; ring
    dsimp [z, u]
    rw [h43, h3s]; ring
  refine ⟨by dsimp [α]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.sin_pos_of_pos_of_lt_pi (by dsimp [α]; linarith) (by dsimp [α]; linarith)
  · exact Real.sin_pos_of_pos_of_lt_pi (by dsimp [α]; linarith) (by dsimp [α]; linarith)
  · exact Real.sin_pos_of_pos_of_lt_pi (by dsimp [α]; linarith) (by dsimp [α]; linarith)
  · rw [hy_eq, hz_eq]; ring
  · rw [hy_eq, hz_eq]
    linear_combination x ^ 2 * (u + 1) * hcubic

/-- **al-quhi-heptagon-cubic** (Hogendijk 1984 §2.3 & §4.7, pp. 240–241).
The algebraic heptagon cubics: `u = 2 cos(π/7)` satisfies `u^3 - u^2 - 2u + 1 = 0`
(equivalently `x^3 + a^3 = 2 a^2 x + a x^2` for `x = a u`), and `t = 2 cos(2π/7)` satisfies
`t^3 + t^2 - 2t - 1 = 0`. -/
def AlQuhiHeptagonCubic : Prop :=
  let u := 2 * Real.cos (Real.pi / 7)
  let t := 2 * Real.cos (2 * Real.pi / 7)
  u ^ 3 - u ^ 2 - 2 * u + 1 = 0 ∧
  t ^ 3 + t ^ 2 - 2 * t - 1 = 0 ∧
  (∀ a : ℝ, (a * u) ^ 3 + a ^ 3 = 2 * a ^ 2 * (a * u) + a * (a * u) ^ 2)

theorem AlQuhiHeptagonCubic_true : AlQuhiHeptagonCubic := by
  unfold AlQuhiHeptagonCubic
  intro u t
  have hu : u ^ 3 - u ^ 2 - 2 * u + 1 = 0 := heptagon_cos_cubic_aux
  have htu : t = u ^ 2 - 2 := by
    dsimp [t, u]
    have h2 : 2 * Real.pi / 7 = Real.pi / 7 + Real.pi / 7 := by ring
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 7)
    rw [h2, Real.cos_add]
    linear_combination -2 * hsc
  refine ⟨hu, ?_, ?_⟩
  · rw [htu]
    linear_combination (u ^ 3 + u ^ 2 - 2 * u - 1) * hu
  · intro a
    linear_combination a ^ 3 * hu

/-- **al-quhi-heptagon-ku1-conics** (Hogendijk 1984 §4.4.1, `Ku1`, p. 232 & n. 13).
In al-Qūhī's *Derivation* (`Ku1`), fixing `|GD| = c > 0` and setting `X = |DB| > 0`,
`Y = |AG| > 0`, the Archimedean division conditions `AD · GD = DB^2` and `GB · DB = AG^2`
are equivalent to intersecting the parabola `X^2 = c (Y + c)` with the equilateral hyperbola
`Y^2 = X (X + c)`. Every positive intersection satisfies `X^3 - c X^2 - 2 c^2 X + c^3 = 0`,
and a positive intersection exists (`X = 2c cos(π/7)`). -/
def AlQuhiHeptagonKu1Conics : Prop :=
  ∀ c : ℝ, 0 < c →
    (∀ X Y : ℝ, 0 < X → 0 < Y →
      X ^ 2 = c * (Y + c) → Y ^ 2 = X * (X + c) →
      X ^ 3 - c * X ^ 2 - 2 * c ^ 2 * X + c ^ 3 = 0) ∧
    (∃ X Y : ℝ, 0 < X ∧ 0 < Y ∧ X ^ 2 = c * (Y + c) ∧ Y ^ 2 = X * (X + c))

theorem AlQuhiHeptagonKu1Conics_true : AlQuhiHeptagonKu1Conics := by
  intro c hc
  constructor
  · intro X Y hX _ hpar hhyp
    have hXc : 0 < X + c := by linarith
    have hfact : (X + c) * (X ^ 3 - c * X ^ 2 - 2 * c ^ 2 * X + c ^ 3) = 0 := by
      have h1 : X ^ 2 - c ^ 2 = c * Y := by linear_combination hpar
      have h2 : (X ^ 2 - c ^ 2) ^ 2 = c ^ 2 * Y ^ 2 := by rw [h1]; ring
      linear_combination h2 + c ^ 2 * hhyp
    exact (mul_eq_zero.mp hfact).resolve_left hXc.ne'
  · set u := 2 * Real.cos (Real.pi / 7)
    have hu_cubic : u ^ 3 - u ^ 2 - 2 * u + 1 = 0 := heptagon_cos_cubic_aux
    have hu_gt1 : 1 < u := heptagon_u_gt_one
    refine ⟨c * u, c * (u ^ 2 - 1), mul_pos hc (by linarith),
      mul_pos hc (by nlinarith), by ring, ?_⟩
    linear_combination c ^ 2 * (u + 1) * hu_cubic

/-- **al-quhi-heptagon-ku2-conics** (Hogendijk 1984 §4.4.2, `Ku2`, p. 233 & n. 14).
In al-Qūhī's *Construction* (`Ku2`), fixing `|AG| = c > 0` and setting `X = |GD| > 0`,
`Y = |DB| > 0`, the Archimedean division conditions become the intersection of two hyperbolas
`Y^2 = X (X + c)` and `Y (Y + X) = c^2`. Every positive intersection satisfies
`Y^3 + 2 c Y^2 - c^2 Y - c^3 = 0`, and a positive intersection exists. -/
def AlQuhiHeptagonKu2Conics : Prop :=
  ∀ c : ℝ, 0 < c →
    (∀ X Y : ℝ, 0 < X → 0 < Y →
      Y ^ 2 = X * (X + c) → Y * (Y + X) = c ^ 2 →
      Y ^ 3 + 2 * c * Y ^ 2 - c ^ 2 * Y - c ^ 3 = 0) ∧
    (∃ X Y : ℝ, 0 < X ∧ 0 < Y ∧ Y ^ 2 = X * (X + c) ∧ Y * (Y + X) = c ^ 2)

theorem AlQuhiHeptagonKu2Conics_true : AlQuhiHeptagonKu2Conics := by
  intro c hc
  constructor
  · intro X Y _ hY hh1 hh2
    have hYX : Y * X = c ^ 2 - Y ^ 2 := by linear_combination hh2
    have hfact : c * (Y ^ 3 + 2 * c * Y ^ 2 - c ^ 2 * Y - c ^ 3) = 0 := by
      have h1 : Y ^ 4 = Y ^ 2 * (X ^ 2 + c * X) := by
        linear_combination Y ^ 2 * hh1
      have h2 : (Y * X) ^ 2 = (c ^ 2 - Y ^ 2) ^ 2 := by rw [hYX]
      have h3 : c * Y * (Y * X) = c * Y * (c ^ 2 - Y ^ 2) := by rw [hYX]
      linear_combination h1 + h2 + h3
    exact (mul_eq_zero.mp hfact).resolve_left hc.ne'
  · set u := 2 * Real.cos (Real.pi / 7)
    have hu_cubic : u ^ 3 - u ^ 2 - 2 * u + 1 = 0 := heptagon_cos_cubic_aux
    have hu_gt1 : 1 < u := heptagon_u_gt_one
    have hd_pos : 0 < u ^ 2 - 1 := by nlinarith
    refine ⟨c / (u ^ 2 - 1), c * u / (u ^ 2 - 1),
      div_pos hc hd_pos, div_pos (mul_pos hc (by linarith)) hd_pos, ?_, ?_⟩
    · field_simp [hd_pos.ne'] <;> ring
    · have h1 : (c * u / (u ^ 2 - 1)) * (c * u / (u ^ 2 - 1) + c / (u ^ 2 - 1)) =
          (c ^ 2 * u * (u + 1)) / (u ^ 2 - 1) ^ 2 := by
        field_simp [hd_pos.ne'] <;> ring
      rw [h1, div_eq_iff (pow_ne_zero 2 hd_pos.ne')]
      linear_combination -(c ^ 2 * (u + 1) * hu_cubic)

/-- **al-quhi-heptagon-side-order** (Hogendijk 1984 §2.3, p. 210 n. 9).
From al-Qūhī's Archimedean division relations `DB^2 = (AG + GD) * GD` and
`AG^2 = (GD + DB) * DB` on positive segments `AG, GD, DB > 0`, it follows unconditionally that
`AG > DB > GD` and that `AG, DB, GD` satisfy all three triangle inequalities (as well as
`2 * AG > DB + GD`), guaranteeing constructibility of the `(1:2:4)` heptagon triangle. -/
def AlQuhiHeptagonSideOrder : Prop :=
  ∀ AG GD DB : ℝ, 0 < AG → 0 < GD → 0 < DB →
    DB ^ 2 = (AG + GD) * GD →
    AG ^ 2 = (GD + DB) * DB →
    GD < DB ∧ DB < AG ∧
    AG + GD > DB ∧ AG + DB > GD ∧ DB + GD > AG ∧ 2 * AG > DB + GD

theorem AlQuhiHeptagonSideOrder_true : AlQuhiHeptagonSideOrder := by
  intro AG GD DB hAG hGD hDB h1 h2
  have hGD_lt_DB : GD < DB := by
    have : GD ^ 2 < DB ^ 2 := by nlinarith
    nlinarith
  have hDB_lt_AG : DB < AG := by
    have : DB ^ 2 < AG ^ 2 := by nlinarith
    nlinarith
  have htri3 : AG < DB + GD := by
    have : AG ^ 2 < (DB + GD) ^ 2 := by nlinarith
    nlinarith
  exact ⟨hGD_lt_DB, hDB_lt_AG, by linarith, by linarith, htri3, by linarith⟩

/-! ============================================================================
# Section 4: Ibn al-Haytham — *Measurement of the Paraboloid* (c. 1010–1038 CE)
Catalog work: `islamic-classical/ibn-al-haytham-paraboloid`
============================================================================ -/

/-- **ibn-al-haytham-power-sum-recurrence** (Suter 1912, pp. 291–297).
Ibn al-Haytham's master power-sum recurrence valid for all exponents `p` and integers `n`:
`(n + 1) ∑_{k=1}^n k^p = ∑_{k=1}^n k^(p+1) + ∑_{m=1}^n ∑_{k=1}^m k^p`. -/
def IbnAlHaythamPowerSumRecurrence : Prop :=
  ∀ p n : ℕ,
    (n + 1) * (∑ k ∈ Finset.range n, (k + 1) ^ p) =
      (∑ k ∈ Finset.range n, (k + 1) ^ (p + 1)) +
      ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1), (k + 1) ^ p

theorem IbnAlHaythamPowerSumRecurrence_true : IbnAlHaythamPowerSumRecurrence := by
  intro p n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast : ∑ k ∈ Finset.range (n + 1), (k + 1) ^ p =
        (∑ k ∈ Finset.range n, (k + 1) ^ p) + (n + 1) ^ p :=
      Finset.sum_range_succ (fun k => (k + 1) ^ p) n
    have hsplit :
        (n + 1 + 1) * ((∑ k ∈ Finset.range n, (k + 1) ^ p) + (n + 1) ^ p) =
          (n + 1) * (∑ k ∈ Finset.range n, (k + 1) ^ p) +
          (∑ k ∈ Finset.range n, (k + 1) ^ p) +
          (n + 1) * (n + 1) ^ p + (n + 1) ^ p := by ring
    have hpow : (n + 1) ^ (p + 1) = (n + 1) * (n + 1) ^ p := by rw [pow_succ']
    rw [hsplit, ih, hlast, hpow]
    ring

/-- **ibn-al-haytham-sum-of-squares** (Lemma 2, Suter 1912 p. 291).
`6 ∑_{k=1}^n k^2 = n (n + 1) (2n + 1)`. -/
def IbnAlHaythamSumOfSquares : Prop :=
  ∀ n : ℕ, 6 * (∑ k ∈ Finset.range n, (k + 1) ^ 2) = n * (n + 1) * (2 * n + 1)

theorem IbnAlHaythamSumOfSquares_true : IbnAlHaythamSumOfSquares := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih

/-- **ibn-al-haytham-sum-of-cubes** (Lemma 3, Suter 1912 pp. 291, 295).
`4 ∑_{k=1}^n k^3 = n^2 (n + 1)^2 = (2 ∑_{k=1}^n k)^2`. -/
def IbnAlHaythamSumOfCubes : Prop :=
  ∀ n : ℕ, 4 * (∑ k ∈ Finset.range n, (k + 1) ^ 3) = n ^ 2 * (n + 1) ^ 2

theorem IbnAlHaythamSumOfCubes_true : IbnAlHaythamSumOfCubes := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih

/-- **ibn-al-haytham-sum-of-fourth-powers** (Lemma 4, Suter 1912 pp. 291–297).
Ibn al-Haytham's celebrated fourth-power sum formula (the earliest extant proof in history):
`30 ∑_{k=1}^n k^4 = n (n + 1) (2n + 1) (3n^2 + 3n - 1)`. -/
def IbnAlHaythamSumOfFourthPowers : Prop :=
  ∀ n : ℕ,
    30 * (∑ k ∈ Finset.range n, ((k : ℤ) + 1) ^ 4) =
      (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1)

theorem IbnAlHaythamSumOfFourthPowers_true : IbnAlHaythamSumOfFourthPowers := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

/-- **ibn-al-haytham-paraboloid-axis-half** (Part I, Suter 1912 pp. 301–308).
When a parabolic segment rotates about its axis, the inscribed and circumscribed stepped
cylindrical solids (*manshūrs*) of `n` slabs satisfy
`L_n < 1/2 < U_n` with `U_n - L_n = 1/n`, proving by exhaustion that the paraboloid volume
equals `1/2` of the circumscribing cylinder. -/
def IbnAlHaythamParaboloidAxisHalf : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let L := (∑ k ∈ Finset.range n, ((k : ℝ) / n)) / n
    let U := (∑ k ∈ Finset.range n, (((k : ℝ) + 1) / n)) / n
    L < 1 / 2 ∧ (1 / 2 : ℝ) < U ∧ U - L = 1 / n

theorem IbnAlHaythamParaboloidAxisHalf_true : IbnAlHaythamParaboloidAxisHalf := by
  intro n hn L U
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases AlQuhiParaboloidVolume_true.1 n hn with ⟨hL, hU, hLt, hGt⟩
  refine ⟨hLt, hGt, ?_⟩
  dsimp [L, U]
  rw [hL, hU]
  field_simp [hn_pos.ne'] <;> ring

/-- **ibn-al-haytham-paraboloid-ordinate-8-15** (Part II, Suter 1912 pp. 311–319).
Ibn al-Haytham's masterwork: when a parabolic segment rotates about its bounding ordinate,
its inscribed and circumscribed *manshūrs* of `n` slabs have cylinder-volume ratios
`L_n = (1/n) ∑_{k=1}^n (1 - k^2/n^2)^2 = 8/15 - (15 n^3 + 1) / (30 n^4)` and
`U_n = (1/n) ∑_{k=0}^{n-1} (1 - k^2/n^2)^2 = 8/15 + (15 n^3 - 1) / (30 n^4)`,
satisfying `L_n < 8/15 < U_n` and `U_n - L_n = 1/n` for all `n ≥ 1`; hence `8/15` is the
unique volume ratio squeezed between all inscribed and circumscribed *manshūrs* (matching
Suter 1912 p. 331's explicit `n = 4` ratio `959 : 961` and `n = 8` ratio `7679 : 7681`). -/
def IbnAlHaythamParaboloidOrdinate815 : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    let L : ℝ := (∑ k ∈ Finset.range n, (1 - (((k : ℝ) + 1) / (n : ℝ)) ^ 2) ^ 2) / (n : ℝ)
    let U : ℝ := (∑ k ∈ Finset.range n, (1 - ((k : ℝ) / (n : ℝ)) ^ 2) ^ 2) / (n : ℝ)
    L = 8 / 15 - (15 * (n : ℝ) ^ 3 + 1) / (30 * (n : ℝ) ^ 4) ∧
    U = 8 / 15 + (15 * (n : ℝ) ^ 3 - 1) / (30 * (n : ℝ) ^ 4) ∧
    L < 8 / 15 ∧ (8 / 15 : ℝ) < U ∧ U - L = 1 / n) ∧
  (∀ V : ℝ,
    (∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.range n, (1 - (((k : ℝ) + 1) / n) ^ 2) ^ 2) / n ≤ V ∧
      V ≤ (∑ k ∈ Finset.range n, (1 - ((k : ℝ) / n) ^ 2) ^ 2) / n) →
    V = 8 / 15)

private lemma sum_range_succ_fourth_real (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 4 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 30 := by
  have hz := IbnAlHaythamSumOfFourthPowers_true n
  have hr : 30 * (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 4) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) := by
    exact_mod_cast hz
  linarith

private lemma sum_range_telescope (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range m, (f k - f (k + 1)) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem IbnAlHaythamParaboloidOrdinate815_true : IbnAlHaythamParaboloidOrdinate815 := by
  have hclosed : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.range n, (1 - (((k : ℝ) + 1) / n) ^ 2) ^ 2) / n =
        8 / 15 - (15 * (n : ℝ) ^ 3 + 1) / (30 * (n : ℝ) ^ 4) ∧
      (∑ k ∈ Finset.range n, (1 - ((k : ℝ) / n) ^ 2) ^ 2) / n =
        8 / 15 + (15 * (n : ℝ) ^ 3 - 1) / (30 * (n : ℝ) ^ 4) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : (∑ k ∈ Finset.range n, (1 - (((k : ℝ) + 1) / n) ^ 2) ^ 2) / n =
        8 / 15 - (15 * (n : ℝ) ^ 3 + 1) / (30 * (n : ℝ) ^ 4) := by
      have hexp : ∑ k ∈ Finset.range n, (1 - (((k : ℝ) + 1) / n) ^ 2) ^ 2 =
          (∑ _k ∈ Finset.range n, (1 : ℝ)) -
          (2 / (n : ℝ) ^ 2) * (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2) +
          (1 / (n : ℝ) ^ 4) * (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 4) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp [hn_pos.ne'] <;> ring
      rw [hexp, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        sum_range_succ_sq_cast_real, sum_range_succ_fourth_real]
      field_simp [hn_pos.ne'] <;> ring
    have hdiff :
        (∑ k ∈ Finset.range n, (1 - ((k : ℝ) / n) ^ 2) ^ 2) -
        (∑ k ∈ Finset.range n, (1 - (((k : ℝ) + 1) / n) ^ 2) ^ 2) = 1 := by
      let f : ℕ → ℝ := fun k => (1 - ((k : ℝ) / n) ^ 2) ^ 2
      have ht : ∑ k ∈ Finset.range n, (f k - f (k + 1)) = f 0 - f n :=
        sum_range_telescope n f
      have hsub :
          (∑ k ∈ Finset.range n, f k) - (∑ k ∈ Finset.range n, f (k + 1)) = f 0 - f n := by
        rw [← Finset.sum_sub_distrib]; exact ht
      have hf0 : f 0 = 1 := by dsimp [f]; simp
      have hfn : f n = 0 := by
        dsimp [f]; field_simp [hn_pos.ne'] <;> ring
      have hcast : ∀ k : ℕ, f (k + 1) = (1 - (((k : ℝ) + 1) / n) ^ 2) ^ 2 := by
        intro k; dsimp [f]; push_cast; rfl
      have heq1 : ∑ k ∈ Finset.range n, (1 - (((k : ℝ) + 1) / n) ^ 2) ^ 2 =
          ∑ k ∈ Finset.range n, f (k + 1) :=
        Finset.sum_congr rfl fun k _ => (hcast k).symm
      rw [heq1]
      calc (∑ k ∈ Finset.range n, (1 - ((k : ℝ) / n) ^ 2) ^ 2) - ∑ k ∈ Finset.range n, f (k + 1)
          = (∑ k ∈ Finset.range n, f k) - ∑ k ∈ Finset.range n, f (k + 1) := rfl
        _ = f 0 - f n := hsub
        _ = 1 - 0 := by rw [hf0, hfn]
        _ = 1 := by ring
    have hU : (∑ k ∈ Finset.range n, (1 - ((k : ℝ) / n) ^ 2) ^ 2) / n =
        8 / 15 + (15 * (n : ℝ) ^ 3 - 1) / (30 * (n : ℝ) ^ 4) := by
      have hU_eq : (∑ k ∈ Finset.range n, (1 - ((k : ℝ) / (n : ℝ)) ^ 2) ^ 2) / (n : ℝ) =
          (∑ k ∈ Finset.range n, (1 - (((k : ℝ) + 1) / (n : ℝ)) ^ 2) ^ 2) / (n : ℝ) + 1 / (n : ℝ) := by
        rw [← add_div]; congr 1; linarith
      rw [hU_eq, hL]
      field_simp [hn_pos.ne'] <;> ring
    exact ⟨hL, hU⟩
  unfold IbnAlHaythamParaboloidOrdinate815
  constructor
  · intro n hn L U
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn3_nat : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
    have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast hn3_nat
    rcases hclosed n hn with ⟨hL, hU⟩
    refine ⟨hL, hU, ?_, ?_, ?_⟩
    · dsimp [L]; rw [hL]
      have hpos : 0 < (15 * (n : ℝ) ^ 3 + 1) / (30 * (n : ℝ) ^ 4) := by positivity
      linarith
    · dsimp [U]; rw [hU]
      have hnum : 0 < 15 * (n : ℝ) ^ 3 - 1 := by linarith
      have hpos : 0 < (15 * (n : ℝ) ^ 3 - 1) / (30 * (n : ℝ) ^ 4) :=
        div_pos hnum (by positivity)
      linarith
    · dsimp [L, U]
      rw [hL, hU]
      field_simp [hn_pos.ne'] <;> ring
  · intro V hV
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set d : ℝ := 8 / 15 - V
      have hd_pos : 0 < d := by dsimp [d]; linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
      have hn_pos_nat : 0 < n := by
        have hpos : (0 : ℝ) < 1 / d := div_pos (by norm_num) hd_pos
        exact_mod_cast lt_trans hpos hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hn3_nat : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn1
      have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast hn3_nat
      have hbound := (hV n hn1).1
      rw [(hclosed n hn1).1] at hbound
      have hle_1n : (15 * (n : ℝ) ^ 3 + 1) / (30 * (n : ℝ) ^ 4) ≤ 1 / n := by
        have hsub : 1 / (n : ℝ) - (15 * (n : ℝ) ^ 3 + 1) / (30 * (n : ℝ) ^ 4) =
            (15 * (n : ℝ) ^ 3 - 1) / (30 * (n : ℝ) ^ 4) := by
          field_simp [hn_pos.ne'] <;> ring
        have hnn : 0 ≤ (15 * (n : ℝ) ^ 3 - 1) / (30 * (n : ℝ) ^ 4) :=
          div_nonneg (by linarith) (by positivity)
        linarith
      have hd_le : d ≤ 1 / (n : ℝ) := by dsimp [d]; linarith
      have hmul1 : (1 / d) * d < (n : ℝ) * d := mul_lt_mul_of_pos_right hn hd_pos
      have hcan1 : (1 / d) * d = 1 := by field_simp [hd_pos.ne'] <;> ring
      have hnd_gt1 : 1 < (n : ℝ) * d := by linarith
      have hmul2 : (n : ℝ) * d ≤ (n : ℝ) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hd_le hn_pos.le
      have hcan2 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne'] <;> ring
      linarith
    · set d : ℝ := V - 8 / 15
      have hd_pos : 0 < d := by dsimp [d]; linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
      have hn_pos_nat : 0 < n := by
        have hpos : (0 : ℝ) < 1 / d := div_pos (by norm_num) hd_pos
        exact_mod_cast lt_trans hpos hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hbound := (hV n hn1).2
      rw [(hclosed n hn1).2] at hbound
      have hle_1n : (15 * (n : ℝ) ^ 3 - 1) / (30 * (n : ℝ) ^ 4) ≤ 1 / n := by
        have hsub : 1 / (n : ℝ) - (15 * (n : ℝ) ^ 3 - 1) / (30 * (n : ℝ) ^ 4) =
            (15 * (n : ℝ) ^ 3 + 1) / (30 * (n : ℝ) ^ 4) := by
          field_simp [hn_pos.ne'] <;> ring
        have hnn : 0 ≤ (15 * (n : ℝ) ^ 3 + 1) / (30 * (n : ℝ) ^ 4) := by positivity
        linarith
      have hd_le : d ≤ 1 / (n : ℝ) := by dsimp [d]; linarith
      have hmul1 : (1 / d) * d < (n : ℝ) * d := mul_lt_mul_of_pos_right hn hd_pos
      have hcan1 : (1 / d) * d = 1 := by field_simp [hd_pos.ne'] <;> ring
      have hnd_gt1 : 1 < (n : ℝ) * d := by linarith
      have hmul2 : (n : ℝ) * d ≤ (n : ℝ) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hd_le hn_pos.le
      have hcan2 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne'] <;> ring
      linarith

/-! ============================================================================
# Section 5: Ibn al-Haytham — *Quadrature of the Circle / Lunes* (c. 1020–1038 CE)
Catalog work: `islamic-classical/ibn-al-haytham-quadrature-lunes`
============================================================================ -/

/-- **ibn-al-haytham-lunes-right-triangle** (Suter 1899, p. 37).
Ibn al-Haytham's general quadrature of lunes on any right triangle: for a right triangle with
legs `a, b > 0` and hypotenuse `c > 0` (`a^2 + b^2 = c^2`), the sum of the two lunes bounded
externally by the semicircles on `a` and `b` and internally by the circumscribing semicircle on
`c` equals the area `(1/2) a b` of the right triangle. -/
def IbnAlHaythamLunesRightTriangle : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 →
    (Real.pi * (a / 2) ^ 2 / 2 + Real.pi * (b / 2) ^ 2 / 2) -
      (Real.pi * (c / 2) ^ 2 / 2 - (1 / 2) * a * b) =
    (1 / 2) * a * b

theorem IbnAlHaythamLunesRightTriangle_true : IbnAlHaythamLunesRightTriangle := by
  intro a b c _ _ _ hpyth
  linear_combination (Real.pi / 8) * hpyth

/-- **ibn-al-haytham-lune-isosceles** (Suter 1899, pp. 38–39).
In the isosceles right-triangle case (`a = b`, `c = 2r`, `a^2 = 2 r^2`), the two lunes are
equal, and each individual lune equals half the right triangle (`(1/2) r^2`). -/
def IbnAlHaythamLuneIsosceles : Prop :=
  ∀ r a : ℝ, 0 < r → 0 < a → a ^ 2 = 2 * r ^ 2 →
    Real.pi * (a / 2) ^ 2 / 2 - (Real.pi * r ^ 2 / 4 - (1 / 2) * r ^ 2) =
      (1 / 2) * r ^ 2

theorem IbnAlHaythamLuneIsosceles_true : IbnAlHaythamLuneIsosceles := by
  intro r a _ _ ha
  linear_combination (Real.pi / 8) * ha

/-- **ibn-al-haytham-lune-inscribed-circle** (Suter 1899, pp. 39–40).
Inside the isosceles lune on a quarter-circle of radius `r > 0` (lune area `(1/2) r^2`),
Ibn al-Haytham constructs the inscribed circle tangent to both arcs along the symmetry axis;
its diameter is `d = r (√2 - 1)`, radius `r₀ = d / 2`, and its area `π r₀^2` satisfies
`0 < π r₀^2 < (1/2) r^2`. -/
def IbnAlHaythamLuneInscribedCircle : Prop :=
  ∀ r : ℝ, 0 < r →
    let d := r * (Real.sqrt 2 - 1)
    let r₀ := d / 2
    0 < d ∧
    Real.pi * r₀ ^ 2 = Real.pi * (3 - 2 * Real.sqrt 2) / 4 * r ^ 2 ∧
    0 < Real.pi * r₀ ^ 2 ∧
    Real.pi * r₀ ^ 2 < (1 / 2) * r ^ 2

theorem IbnAlHaythamLuneInscribedCircle_true : IbnAlHaythamLuneInscribedCircle := by
  intro r hr d r₀
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt : (14 / 10 : ℝ) < Real.sqrt 2 := by
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hd_pos : 0 < d := mul_pos hr (by linarith)
  have hr0_pos : 0 < r₀ := div_pos hd_pos (by norm_num)
  have harea : Real.pi * r₀ ^ 2 = Real.pi * (3 - 2 * Real.sqrt 2) / 4 * r ^ 2 := by
    dsimp [r₀, d]
    linear_combination (Real.pi * r ^ 2 / 4) * hs2_sq
  refine ⟨hd_pos, harea, mul_pos Real.pi_pos (sq_pos_of_pos hr0_pos), ?_⟩
  rw [harea]
  have hcoef : Real.pi * (3 - 2 * Real.sqrt 2) / 4 < 1 / 2 := by
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have h1 : 3 - 2 * Real.sqrt 2 < 2 / 10 := by linarith
    have h2 : 0 < 3 - 2 * Real.sqrt 2 := by
      have hsq : (Real.sqrt 2 - 1) ^ 2 = 3 - 2 * Real.sqrt 2 := by linear_combination hs2_sq
      rw [← hsq]
      exact sq_pos_of_pos (by linarith)
    nlinarith
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  exact mul_lt_mul_of_pos_right hcoef hr2

/-! ============================================================================
# Section 6: Abū Bakr al-Karajī — *al-Badīʿ fī al-ḥisāb* (c. 1010 CE)
Catalog work: `islamic-classical/al-karaji-badi`
============================================================================ -/

/-- **al-karaji-badi-odd-sums-squares-cubes** (Book I Ch. III, fol. 21r–22v; Anbouba 1964 p. 34).
(1) The sum of the first `n` odd integers equals `n^2`.
(2) The `n`-th block of `n` consecutive odd integers sums to `n^3`:
`∑_{k=0}^{n-1} (n (n - 1) + 2k + 1) = n^3` (e.g., `1 = 1^3`, `3 + 5 = 2^3`, `7 + 9 + 11 = 3^3`). -/
def AlKarajiBadiOddSumsSquaresCubes : Prop :=
  (∀ n : ℕ, ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2) ∧
  (∀ n : ℕ, ∑ k ∈ Finset.range n, (n * (n - 1) + 2 * k + 1) = n ^ 3)

theorem AlKarajiBadiOddSumsSquaresCubes_true : AlKarajiBadiOddSumsSquaresCubes := by
  have hodd : ∀ n : ℕ, ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  refine ⟨hodd, ?_⟩
  intro n
  cases n with
  | zero => simp
  | succ m =>
    have hsplit :
        ∑ k ∈ Finset.range (m + 1), ((m + 1) * m + 2 * k + 1) =
          (∑ _k ∈ Finset.range (m + 1), (m + 1) * m) +
          (∑ k ∈ Finset.range (m + 1), (2 * k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    change ∑ k ∈ Finset.range (m + 1), ((m + 1) * m + 2 * k + 1) = (m + 1) ^ 3
    rw [hsplit, Finset.sum_const, Finset.card_range, smul_eq_mul, hodd (m + 1)]
    ring

/-- **al-karaji-badi-euclid-ix36-perfect** (Book I Ch. IV, fol. 35v–36r; Anbouba 1964 pp. 24–25).
Al-Karajī's conditional Euclid IX.36 even perfect number theorem (without any claim of
infinitude): if `2^(k+1) - 1` is prime, then `2^k * (2^(k+1) - 1)` is perfect; in particular,
al-Karajī's worked example `16 * 31 = 496` is perfect. -/
def AlKarajiBadiEuclidIX36Perfect : Prop :=
  (∀ k : ℕ, (2 ^ (k + 1) - 1).Prime → (2 ^ k * (2 ^ (k + 1) - 1)).Perfect) ∧
  (496 : ℕ).Perfect

theorem AlKarajiBadiEuclidIX36Perfect_true : AlKarajiBadiEuclidIX36Perfect := by
  have hgen : ∀ k : ℕ, (2 ^ (k + 1) - 1).Prime → (2 ^ k * (2 ^ (k + 1) - 1)).Perfect := by
    intro k hp
    rw [OldestOpen1277.ThabitAmicable.perfect_iff_divisorsSum]
    have hpos : 0 < 2 ^ k * (2 ^ (k + 1) - 1) := mul_pos (pow_pos (by norm_num) k) hp.pos
    have hodd : ¬ 2 ∣ (2 ^ (k + 1) - 1) := by
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      have heven : 2 ∣ 2 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 2 _
      intro hdvd
      have : 2 ∣ 1 := by
        have hsub : 2 ^ (k + 1) - (2 ^ (k + 1) - 1) = 1 := by omega
        rw [← hsub]
        exact Nat.dvd_sub heven hdvd
      omega
    have hcop : Nat.Coprime (2 ^ k) (2 ^ (k + 1) - 1) :=
      ((Nat.prime_two.coprime_iff_not_dvd).mpr hodd).pow_left k
    refine ⟨hpos, ?_⟩
    rw [OldestOpen1277.ThabitAmicable.divisorsSum_mul_of_coprime hcop,
      OldestOpen1277.ThabitAmicable.divisorsSum_two_pow k,
      OldestOpen1277.ThabitAmicable.divisorsSum_prime hp]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hadd : 2 ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) := by omega
    rw [hadd]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    rw [hpow]
    ring
  refine ⟨hgen, ?_⟩
  have h4 := hgen 4 (by norm_num)
  norm_num at h4
  exact h4

/-- **al-karaji-badi-thabit-amicable** (Book I Ch. V, fol. 36v–41r; Anbouba 1964 pp. 26–28, 35).
Al-Karajī's derivation of Thābit's amicable-number rule (conditional, without infinitude claim):
for `n ≥ 2`, if `p = 3·2^(n-1) - 1`, `q = 3·2^n - 1`, and `r = 9·2^(2n-1) - 1` are all prime,
then `2^n · p · q` and `2^n · r` are amicable. -/
def AlKarajiBadiThabitAmicable : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let p := 3 * 2 ^ (n - 1) - 1
    let q := 3 * 2 ^ n - 1
    let r := 9 * 2 ^ (2 * n - 1) - 1
    p.Prime → q.Prime → r.Prime →
      OldestOpen1277.ThabitAmicable.AreAmicable (2 ^ n * (p * q)) (2 ^ n * r)

theorem AlKarajiBadiThabitAmicable_true : AlKarajiBadiThabitAmicable :=
  OldestOpen1277.ThabitAmicable.Prop10Conditional_true

/-- **al-karaji-badi-binomial-fourth-power** (Book I Ch. XI, fol. 48v–52v; Anbouba 1964 p. 36).
Al-Karajī's explicit expansion `(u + v)^4 = u^4 + 4 u^3 v + 6 u^2 v^2 + 4 u v^3 + v^4` and his
fourth-root radical addition rule: for `u, v ≥ 0`, setting `x = 4 u^2 v^2` and
`y = 2 u^2 v^2 + u^4 + v^4` yields `x + y + 2 √(x y) = (u + v)^4`. -/
def AlKarajiBadiBinomialFourthPower : Prop :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
    (u + v) ^ 4 = u ^ 4 + 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 + 4 * u * v ^ 3 + v ^ 4 ∧
    let x := 4 * u ^ 2 * v ^ 2
    let y := 2 * u ^ 2 * v ^ 2 + u ^ 4 + v ^ 4
    x + y + 2 * Real.sqrt (x * y) = (u + v) ^ 4

theorem AlKarajiBadiBinomialFourthPower_true : AlKarajiBadiBinomialFourthPower := by
  intro u v hu hv
  refine ⟨by ring, ?_⟩
  dsimp only
  have hprod : (4 * u ^ 2 * v ^ 2) * (2 * u ^ 2 * v ^ 2 + u ^ 4 + v ^ 4) =
      (2 * u * v * (u ^ 2 + v ^ 2)) ^ 2 := by ring
  have hnn : 0 ≤ 2 * u * v * (u ^ 2 + v ^ 2) := by positivity
  rw [hprod, Real.sqrt_sq hnn]
  ring

/-- **al-karaji-badi-nested-radical-sqrt** (Book I Ch. XVII–XVIII, fol. 60v–68r; Anbouba 1964 pp. 38–39).
Al-Karajī's square-root extraction of Euclid's binomials and multi-term irrational polynomials:
(1) `√(3 + √8) = 1 + √2`, and
(2) `(√2 + √3 + √5 + √6)^2 = 16 + √24 + √40 + √48 + √60 + √72 + √120`. -/
def AlKarajiBadiNestedRadicalSqrt : Prop :=
  Real.sqrt (3 + Real.sqrt 8) = 1 + Real.sqrt 2 ∧
  (Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 5 + Real.sqrt 6) ^ 2 =
    16 + Real.sqrt 24 + Real.sqrt 40 + Real.sqrt 48 +
      Real.sqrt 60 + Real.sqrt 72 + Real.sqrt 120

theorem AlKarajiBadiNestedRadicalSqrt_true : AlKarajiBadiNestedRadicalSqrt := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  constructor
  · have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      have h : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
      rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq : 3 + Real.sqrt 8 = (1 + Real.sqrt 2) ^ 2 := by
      rw [h8]; linear_combination -hs2
    rw [hsq, Real.sqrt_sq (by positivity)]
  · have h24 : Real.sqrt 24 = 2 * Real.sqrt 2 * Real.sqrt 3 := by
      have h : (24 : ℝ) = (2 ^ 2 * 2) * 3 := by norm_num
      rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h40 : Real.sqrt 40 = 2 * Real.sqrt 2 * Real.sqrt 5 := by
      have h : (40 : ℝ) = (2 ^ 2 * 2) * 5 := by norm_num
      rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h48 : Real.sqrt 48 = 2 * Real.sqrt 2 * Real.sqrt 6 := by
      have h : (48 : ℝ) = (2 ^ 2 * 2) * 6 := by norm_num
      rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h60 : Real.sqrt 60 = 2 * Real.sqrt 3 * Real.sqrt 5 := by
      have h : (60 : ℝ) = (2 ^ 2 * 3) * 5 := by norm_num
      rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h72 : Real.sqrt 72 = 2 * Real.sqrt 3 * Real.sqrt 6 := by
      have h : (72 : ℝ) = (2 ^ 2 * 3) * 6 := by norm_num
      rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h120 : Real.sqrt 120 = 2 * Real.sqrt 5 * Real.sqrt 6 := by
      have h : (120 : ℝ) = (2 ^ 2 * 5) * 6 := by norm_num
      rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h24, h40, h48, h60, h72, h120]
    linear_combination hs2 + hs3 + hs5 + hs6

/-- **al-karaji-badi-poly-sqrt-degree8** (Book II Ch. II–IV, fol. 70v–81v; Anbouba 1964 pp. 40–41).
(1) Al-Karajī's coefficient-sum criterion: if a polynomial `∑ a_k x^k` equals the square of
`∑ b_k x^k` for all `x ∈ ℚ`, then the sum of its coefficients `∑ a_k` equals `(∑ b_k)^2`.
(2) Al-Karajī's flagship degree-8 polynomial square-root example (fol. 76v–78r):
`4x^8 + 12x^7 + 9x^6 + 20x^5 + 42x^4 + 18x^3 + 25x^2 + 30x + 9 = (2x^4 + 3x^3 + 5x + 3)^2`. -/
def AlKarajiBadiPolySqrtDegree8 : Prop :=
  (∀ (d : ℕ) (a b : ℕ → ℚ),
    (∀ x : ℚ, (∑ k ∈ Finset.range (2 * d + 1), a k * x ^ k) =
      (∑ k ∈ Finset.range (d + 1), b k * x ^ k) ^ 2) →
    (∑ k ∈ Finset.range (2 * d + 1), a k) = (∑ k ∈ Finset.range (d + 1), b k) ^ 2) ∧
  (∀ x : ℚ,
    4 * x ^ 8 + 12 * x ^ 7 + 9 * x ^ 6 + 20 * x ^ 5 + 42 * x ^ 4 +
      18 * x ^ 3 + 25 * x ^ 2 + 30 * x + 9 =
    (2 * x ^ 4 + 3 * x ^ 3 + 5 * x + 3) ^ 2)

theorem AlKarajiBadiPolySqrtDegree8_true : AlKarajiBadiPolySqrtDegree8 := by
  constructor
  · intro d a b h
    have h1 := h 1
    simpa only [one_pow, mul_one] using h1
  · intro x
    ring

/-- **al-karaji-badi-istiqra-3x2-plus-13** (Book III Ch. V–VI, fol. 101r–104r; Anbouba 1964 pp. 44–45).
Three results from al-Karajī's *istiqrāʾ* on non-square-coefficient binomials:
(1) Ch. V (original to al-Karajī): if `C = -A k^2` (`-C / A` is a rational square), then
`A x^2 + C = y^2` has rational solutions parameterized by `x = k (m^2 + A) / (m^2 - A)` for
any `m` with `m^2 ≠ A`.
(2) Ch. VI: `3 x^2 + 13 = y^2` has the positive rational solution `x = 2, y = 5`.
(3) Ch. VI: `2 x^4 = y^2` has no nonzero rational solution (`x = 0`). -/
def AlKarajiBadiIstiqraNonSquare : Prop :=
  (∀ A k m : ℚ, m ^ 2 ≠ A →
    let x := k * (m ^ 2 + A) / (m ^ 2 - A)
    let y := 2 * k * A * m / (m ^ 2 - A)
    A * x ^ 2 + (-A * k ^ 2) = y ^ 2) ∧
  (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ 3 * x ^ 2 + 13 = y ^ 2) ∧
  (∀ x y : ℚ, 2 * x ^ 4 = y ^ 2 → x = 0)

theorem AlKarajiBadiIstiqraNonSquare_true : AlKarajiBadiIstiqraNonSquare := by
  refine ⟨?_, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  · intro A k m hne x y
    have hden : m ^ 2 - A ≠ 0 := sub_ne_zero.mpr hne
    dsimp [x, y]
    field_simp [hden] <;> ring
  · intro x y h
    by_contra hx
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have hq : (y / x ^ 2) ^ 2 = 2 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hx2)]
      linear_combination -h
    exact not_sq_eq_two_rat (y / x ^ 2) hq

/-- **al-karaji-badi-double-equality-x2-pm-x** (Book III Ch. VIII–IX, fol. 115v–124r; Anbouba 1964 pp. 47–49).
Al-Karajī's double-equality systems:
(1) `x + 4 = y^2` and `x + 5 = z^2` has the positive rational solution `x = 44/25`
(`y = 12/5`, `z = 13/5`, from al-Karajī's parameter `s = 5`).
(2) `x^2 + x = y^2` and `x^2 - x = z^2` is solved parametrically for all `m > n > 0` by
`x = (m^2 + n^2)^2 / (4 m n (m^2 - n^2))` (in particular `x = 25/24` for `m = 2, n = 1`). -/
def AlKarajiBadiDoubleEquality : Prop :=
  (∃ x y z : ℚ, 0 < x ∧ x + 4 = y ^ 2 ∧ x + 5 = z ^ 2) ∧
  (∀ m n : ℚ, 0 < n → n < m →
    let x := (m ^ 2 + n ^ 2) ^ 2 / (4 * m * n * (m ^ 2 - n ^ 2))
    0 < x ∧
    (∃ y : ℚ, x ^ 2 + x = y ^ 2) ∧
    (∃ z : ℚ, x ^ 2 - x = z ^ 2))

theorem AlKarajiBadiDoubleEquality_true : AlKarajiBadiDoubleEquality := by
  refine ⟨⟨44 / 25, 12 / 5, 13 / 5, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro m n hn hnm x
  have hm : 0 < m := lt_trans hn hnm
  have hdiff : 0 < m ^ 2 - n ^ 2 := by nlinarith
  have hden : 0 < 4 * m * n * (m ^ 2 - n ^ 2) := by positivity
  have hnum : 0 < (m ^ 2 + n ^ 2) ^ 2 := by positivity
  refine ⟨div_pos hnum hden, ?_, ?_⟩
  · refine ⟨(m ^ 2 + n ^ 2) * (m ^ 2 + 2 * m * n - n ^ 2) / (4 * m * n * (m ^ 2 - n ^ 2)), ?_⟩
    dsimp [x]
    field_simp [hden.ne'] <;> ring
  · refine ⟨(m ^ 2 + n ^ 2) * (m ^ 2 - 2 * m * n - n ^ 2) / (4 * m * n * (m ^ 2 - n ^ 2)), ?_⟩
    dsimp [x]
    field_simp [hden.ne'] <;> ring

end OldestOpen1277.Wave7IslamicGeometry
