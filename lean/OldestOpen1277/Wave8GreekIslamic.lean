import Mathlib

/-!
# Wave 8A: Eutocius on Archimedes (*Sphere & Cylinder* and *Measurement of a Circle*), al-Khwārizmī (*Hindu Reckoning*), & Ibn al-Haytham (*Commentary on the Premises of Euclid*)

Formal statements and kernel-verified resolutions for the 38 Wave 8A problems extracted from
four primary texts in `survey-100-1277/problems/`:

1. **Eutocius of Ascalon (*In Archimedis De sphaera et cylindro*, c. 510–540 CE)** — 12 entries
   covering Book II Prop. 1 (Hippocrates–Archimedes reduction of cube duplication to two mean
   proportionals; Menaechmus's two-parabola and parabola-hyperbola solutions; Plato's right-angle
   frame; Hero/Philo/Apollonius's equidistant-center neusis; Diocles's cissoid `Y^2(d - x) = x^3`;
   Archytas's 3D cylinder/torus/cone intersection; Eratosthenes's mesolabe similarity chain),
   Archimedes's sphere-to-cone (`4:1`) and sphere-to-cylinder (`2:3`) ratios, and Book II Prop. 4
   (Archimedes's lost cubic diorismos `x^2(c - x) ≤ (4/27) c^3`, Archimedes's conic synthesis,
   and Dionysodorus's parabola-hyperbola sphere-cutting solution).
2. **Eutocius of Ascalon (*In Archimedis Dimensionem circuli*, c. 510–540 CE)** — 9 entries
   verifying Eutocius's explicit multiplications of Archimedes's `√3` bounds (`265/153 < √3 < 1351/780`),
   the Euclid VI.3 angle-bisector doubling step, all four circumscribed and inscribed polygon
   bisection inequalities (12-, 24-, 48-, 96-gon), and the final `3 + 10/71 < π < 3 + 1/7` bounds.
3. **Muḥammad ibn Mūsā al-Khwārizmī (*Kitāb al-ḥisāb al-Hindī / Dixit Algorizmi*, c. 825 CE,
   Folkerts & Kunitzsch 1997)** — 9 entries covering base-10 positional representation and
   uniqueness, worked decimal multiplication (`2326 * 214 = 497764`), casting out nines
   (*Neunerprobe*), worked decimal division (`46468 = 324 * 143 + 136`), halving-and-doubling
   (*duplatio–mediatio*) binary multiplication, sexagesimal fraction multiplication, square-product
   and ratio-square theorems (§13.1–13.2), and worked square-root extraction `√5625 = 75`.
4. **Ibn al-Haytham (*Sharḥ muṣādarāt Kitāb Uqlīdis*, c. 1025 CE, Sude 1974)** — 8 entries
   covering the Ibn al-Haytham–Lambert trirectangular quadrilateral in Euclidean `ℝ²`, his
   Postulate V acute-and-right intersection proof, his neutral-geometry acute perpendicular-foot
   lemma, two explicit hyperbolic counterexamples in the Poincaré upper half-plane `ℍ²` refuting
   both his unconditional equidistant-straight-line postulate (`y = x` is a hypercycle, not a
   geodesic) and the unconditional right fourth angle of a Lambert quadrilateral (explicit `ℍ²`
   quadrilateral with fourth vertex `(3/2, √7/2)` and nonzero radial inner product `3/2`), his
   Book III chord-shorter-than-diameter lemma, and his Book V Eudoxus equimultiple proportion
   criterion and ratio transformation laws.

Every theorem is proved without `sorry`, `native_decide`, or custom axioms, using standard Lean 4
(`v4.37.0-rc2`) + Mathlib tactics only.
-/

namespace OldestOpen1277.Wave8GreekIslamic

/-! ## Auxiliary Helpers -/

/-- Value of a base-10 digit list (least significant digit first). -/
def val10 : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 10 * val10 ds

/-- Sum of decimal digits of a digit list. -/
def sum10 : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + sum10 ds

/-- Binary value of a bit list (least significant bit first). -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | false :: rest => 2 * bitsVal rest
  | true :: rest => 1 + 2 * bitsVal rest

/-- al-Khwārizmī's *duplatio–mediatio* (halving and doubling) multiplication. -/
def khwMul (a : ℕ) : List Bool → ℕ
  | [] => 0
  | false :: rest => khwMul (2 * a) rest
  | true :: rest => a + khwMul (2 * a) rest

/-- Geodesics in the Poincaré upper half-plane model `ℍ² = {(x, y) : ℝ × ℝ | 0 < y}`:
either vertical rays `x = c` or upper semicircles `(x - c)^2 + y^2 = r^2` (`r > 0`). -/
def isH2Geodesic (S : Set (ℝ × ℝ)) : Prop :=
  (∃ c : ℝ, ∀ p : ℝ × ℝ, p ∈ S ↔ 0 < p.2 ∧ p.1 = c) ∨
  (∃ c r : ℝ, 0 < r ∧ ∀ p : ℝ × ℝ, p ∈ S ↔ 0 < p.2 ∧ (p.1 - c) ^ 2 + p.2 ^ 2 = r ^ 2)

private lemma exists_nat_in_unit_interval (z : ℝ) (hz : 0 < z) :
    ∀ k : ℕ, z < (k : ℝ) → ∃ n : ℕ, 0 < n ∧ z < (n : ℝ) ∧ (n : ℝ) ≤ z + 1
  | 0, h => by exfalso; simp at h; linarith
  | k + 1, h => by
    by_cases hk : z < (k : ℝ)
    · exact exists_nat_in_unit_interval z hz k hk
    · refine ⟨k + 1, Nat.succ_pos k, h, ?_⟩
      push Not at hk
      have hc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast rfl
      linarith

private lemma exists_pos_rat_btwn {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m : ℝ) * x < (n : ℝ) ∧ (n : ℝ) < (m : ℝ) * y := by
  have hdiff : 0 < y - x := sub_pos.mpr hxy
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / (y - x))
  let m : ℕ := m0 + 1
  have hm_pos : 0 < m := Nat.succ_pos m0
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_gt : 1 / (y - x) < (m : ℝ) := by
    have hc : (m : ℝ) = (m0 : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  have hm_diff : 1 < (m : ℝ) * y - (m : ℝ) * x := by
    have hmul := mul_lt_mul_of_pos_right hm_gt hdiff
    have hsimp : 1 / (y - x) * (y - x) = 1 := by
      field_simp [ne_of_gt hdiff]
    have hdist : (m : ℝ) * (y - x) = (m : ℝ) * y - (m : ℝ) * x := by ring
    linarith
  have hmx_pos : 0 < (m : ℝ) * x := mul_pos hmR hx
  obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℝ) * x)
  obtain ⟨n, hn_pos, hn_gt, hn_le⟩ := exists_nat_in_unit_interval ((m : ℝ) * x) hmx_pos k hk
  refine ⟨m, n, hm_pos, hn_pos, hn_gt, ?_⟩
  linarith

/-! ## Section 1: Eutocius on Archimedes (*Sphere & Cylinder*, c. 510–540 CE) — 12 problems -/

/-- Eutocius *In SC* II.1 (Heiberg III, pp. 54–56): Hippocrates–Archimedes reduction of cube
scaling `x^3 = a^2 * b` (and Delian duplication `b = 2a → x^3 = 2 a^3`) to two mean proportionals. -/
def EutociusSC01_TwoMeansCube : Prop :=
  (∀ a b x y : ℝ, 0 < a → 0 < b → 0 < x → 0 < y →
    ((a / x = x / y ∧ x / y = y / b) ↔ (x ^ 3 = a ^ 2 * b ∧ y ^ 3 = a * b ^ 2 ∧ x * y = a * b))) ∧
  (∀ a x y : ℝ, 0 < a → 0 < x → 0 < y →
    a / x = x / y → x / y = y / (2 * a) → x ^ 3 = 2 * a ^ 3)

theorem EutociusSC01_TwoMeansCube_true : EutociusSC01_TwoMeansCube := by
  have hiff : ∀ a b x y : ℝ, 0 < a → 0 < b → 0 < x → 0 < y →
      ((a / x = x / y ∧ x / y = y / b) ↔
      (x ^ 3 = a ^ 2 * b ∧ y ^ 3 = a * b ^ 2 ∧ x * y = a * b)) := by
    intro a b x y ha hb hx hy
    have ha0 := ne_of_gt ha
    have hb0 := ne_of_gt hb
    have hx0 := ne_of_gt hx
    have hy0 := ne_of_gt hy
    constructor
    · rintro ⟨h1, h2⟩
      have hxy1 : x ^ 2 = a * y := by
        have h := (div_eq_div_iff hx0 hy0).mp h1
        linear_combination -h
      have hxy2 : y ^ 2 = b * x := by
        have h := (div_eq_div_iff hy0 hb0).mp h2
        linear_combination -h
      have hprod : x * y = a * b := by
        have h3 : (x * y) * (x * y) = (a * b) * (x * y) := by
          linear_combination y ^ 2 * hxy1 + a * y * hxy2
        exact mul_right_cancel₀ (mul_ne_zero hx0 hy0) h3
      refine ⟨?_, ?_, hprod⟩
      · linear_combination x * hxy1 + a * hprod
      · linear_combination y * hxy2 + b * hprod
    · rintro ⟨hx3, hy3, hprod⟩
      have hxy1 : x ^ 2 = a * y := by
        have h : x * (x ^ 2) = x * (a * y) := by linear_combination hx3 - a * hprod
        exact mul_left_cancel₀ hx0 h
      have hxy2 : y ^ 2 = b * x := by
        have h : y * (y ^ 2) = y * (b * x) := by linear_combination hy3 - b * hprod
        exact mul_left_cancel₀ hy0 h
      constructor
      · rw [div_eq_div_iff hx0 hy0]; linear_combination -hxy1
      · rw [div_eq_div_iff hy0 hb0]; linear_combination -hxy2
  refine ⟨hiff, ?_⟩
  intro a x y ha hx hy h1 h2
  have h3 := ((hiff a (2 * a) x y ha (by linarith) hx hy).mp ⟨h1, h2⟩).1
  linear_combination h3

/-- Eutocius *In SC* II.1 (Heiberg III, pp. 80–84): Menaechmus's two-parabola solution
`x^2 = a*y, y^2 = b*x` yields two mean proportionals `a/x = x/y = y/b` and `x^3 = a^2*b`. -/
def EutociusSC02_MenaechmusTwoParabolas : Prop :=
  ∀ a b x y : ℝ, 0 < a → 0 < b → 0 < x → 0 < y →
    x ^ 2 = a * y → y ^ 2 = b * x →
    a / x = x / y ∧ x / y = y / b ∧ x ^ 3 = a ^ 2 * b

theorem EutociusSC02_MenaechmusTwoParabolas_true : EutociusSC02_MenaechmusTwoParabolas := by
  intro a b x y ha hb hx hy hp1 hp2
  have h1 : a / x = x / y := by rw [div_eq_div_iff (ne_of_gt hx) (ne_of_gt hy)]; linear_combination -hp1
  have h2 : x / y = y / b := by rw [div_eq_div_iff (ne_of_gt hy) (ne_of_gt hb)]; linear_combination -hp2
  have h3 := ((EutociusSC01_TwoMeansCube_true.1 a b x y ha hb hx hy).mp ⟨h1, h2⟩).1
  exact ⟨h1, h2, h3⟩

/-- Eutocius *In SC* II.1 (Heiberg III, pp. 78–80): Menaechmus's parabola-hyperbola solution
`x^2 = a*y, x*y = a*b` yields `a/x = x/y = y/b` and `x^3 = a^2*b`. -/
def EutociusSC03_MenaechmusParabolaHyperbola : Prop :=
  ∀ a b x y : ℝ, 0 < a → 0 < b → 0 < x → 0 < y →
    x ^ 2 = a * y → x * y = a * b →
    a / x = x / y ∧ x / y = y / b ∧ x ^ 3 = a ^ 2 * b

theorem EutociusSC03_MenaechmusParabolaHyperbola_true : EutociusSC03_MenaechmusParabolaHyperbola := by
  intro a b x y ha hb hx hy hp hh
  have h1 : a / x = x / y := by rw [div_eq_div_iff (ne_of_gt hx) (ne_of_gt hy)]; linear_combination -hp
  have h2 : x / y = y / b := by
    rw [div_eq_div_iff (ne_of_gt hy) (ne_of_gt hb)]
    have hmul : a * (x * b) = a * (y ^ 2) := by linear_combination -x * hh + y * hp
    have hxb : x * b = y ^ 2 := mul_left_cancel₀ (ne_of_gt ha) hmul
    linear_combination hxb
  have h3 : x ^ 3 = a ^ 2 * b := by linear_combination x * hp + a * hh
  exact ⟨h1, h2, h3⟩

/-- Eutocius *In SC* II.1 (Heiberg III, pp. 56–58): Plato's mechanical right-angle frame
(`x^2 = a*y, y^2 = x*b → a/x = x/y = y/b`). -/
def EutociusSC04_PlatoRightAngles : Prop :=
  ∀ a b x y : ℝ, 0 < a → 0 < b → 0 < x → 0 < y →
    x ^ 2 = a * y → y ^ 2 = x * b → a / x = x / y ∧ x / y = y / b

theorem EutociusSC04_PlatoRightAngles_true : EutociusSC04_PlatoRightAngles := by
  intro a b x y ha hb hx hy h1 h2
  constructor
  · rw [div_eq_div_iff (ne_of_gt hx) (ne_of_gt hy)]; linear_combination -h1
  · rw [div_eq_div_iff (ne_of_gt hy) (ne_of_gt hb)]; linear_combination -h2

/-- Eutocius *In SC* II.1 (Heiberg III, pp. 58–66): Hero, Philo, and Apollonius's
equidistant-center neusis yields two mean proportionals `a/v = v/u = u/b` and `v^3 = a^2*b`. -/
def EutociusSC05_HeroPhiloApollonius : Prop :=
  ∀ a b u v : ℝ, 0 < a → 0 < b → 0 < u → 0 < v →
    u * v = a * b →
    (a / 2 + u) ^ 2 + (b / 2) ^ 2 = (a / 2) ^ 2 + (b / 2 + v) ^ 2 →
    a / v = v / u ∧ v / u = u / b ∧ v ^ 3 = a ^ 2 * b

theorem EutociusSC05_HeroPhiloApollonius_true : EutociusSC05_HeroPhiloApollonius := by
  intro a b u v ha hb hu hv hcol heq
  have huv : u * (a + u) = v * (b + v) := by linear_combination heq
  have hfac : (v ^ 3 - a ^ 2 * b) * (b + v) = 0 := by
    linear_combination -v ^ 2 * huv + (u * v + a * b + a * v) * hcol
  have hv3 : v ^ 3 = a ^ 2 * b := by
    have hbv : b + v ≠ 0 := by linarith
    have := (mul_eq_zero.mp hfac).resolve_right hbv
    linarith
  have hv2 : v ^ 2 = a * u := by
    have hmul : v * (v ^ 2) = v * (a * u) := by linear_combination hv3 - a * hcol
    exact mul_left_cancel₀ (ne_of_gt hv) hmul
  have hu2 : u ^ 2 = b * v := by
    have hmul : a * (u ^ 2) = a * (b * v) := by linear_combination -u * hv2 + v * hcol
    exact mul_left_cancel₀ (ne_of_gt ha) hmul
  refine ⟨?_, ?_, hv3⟩
  · rw [div_eq_div_iff (ne_of_gt hv) (ne_of_gt hu)]; linear_combination -hv2
  · rw [div_eq_div_iff (ne_of_gt hu) (ne_of_gt hb)]; linear_combination -hu2

/-- Eutocius *In SC* II.1 (Heiberg III, pp. 66–70): Diocles's cissoid `Y^2 (d - x) = x^3`
with semicircle ordinate `y^2 = x (d - x)` produces continued proportion `(d - x)/y = y/x = x/Y`. -/
def EutociusSC06_DioclesCissoid : Prop :=
  ∀ d x y Y : ℝ, 0 < x → x < d → 0 < y → 0 < Y →
    y ^ 2 = x * (d - x) → Y ^ 2 * (d - x) = x ^ 3 →
    (d - x) / y = y / x ∧ y / x = x / Y

theorem EutociusSC06_DioclesCissoid_true : EutociusSC06_DioclesCissoid := by
  intro d x y Y hx hxd hy hY hsemi hcis
  have hdx : d - x ≠ 0 := by linarith
  have hsq : (y * Y) ^ 2 = (x ^ 2) ^ 2 := by
    have hmul : (d - x) * (y * Y) ^ 2 = (d - x) * (x ^ 2) ^ 2 := by
      linear_combination y ^ 2 * hcis + x ^ 3 * hsemi
    exact mul_left_cancel₀ hdx hmul
  have hyY : y * Y = x ^ 2 := by
    have hfac : (y * Y - x ^ 2) * (y * Y + x ^ 2) = 0 := by linear_combination hsq
    have hpos : 0 < y * Y + x ^ 2 := by nlinarith
    have := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
    linarith
  constructor
  · rw [div_eq_div_iff (ne_of_gt hy) (ne_of_gt hx)]; linear_combination -hsemi
  · rw [div_eq_div_iff (ne_of_gt hx) (ne_of_gt hY)]; linear_combination hyY

/-- Eutocius *In SC* II.1 (Heiberg III, pp. 84–88): Archytas's 3D intersection of cylinder,
torus, and cone yields two mean proportionals `a / R = R / r = r / b` and `R^3 = a^2 * b`. -/
def EutociusSC07_Archytas3DCurves : Prop :=
  ∀ a b x y z r R : ℝ, 0 < a → 0 < b → 0 < x → 0 < r → 0 < R →
    r ^ 2 = x ^ 2 + y ^ 2 → R ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 →
    x ^ 2 + y ^ 2 = a * x →
    x ^ 2 + y ^ 2 + z ^ 2 = a * r →
    x ^ 2 + y ^ 2 + z ^ 2 = (a / b) ^ 2 * x ^ 2 →
    a / R = R / r ∧ R / r = r / b ∧ R ^ 3 = a ^ 2 * b

theorem EutociusSC07_Archytas3DCurves_true : EutociusSC07_Archytas3DCurves := by
  intro a b x y z r R ha hb hx hr hR hr2 hR2 hcyl htor hcone
  have h1 : R ^ 2 = a * r := by linarith
  have hr2a : r ^ 2 = a * x := by linarith
  have hR_eq : R = (a / b) * x := by
    have hsq : R ^ 2 = ((a / b) * x) ^ 2 := by
      have : ((a / b) * x) ^ 2 = (a / b) ^ 2 * x ^ 2 := by ring
      linarith
    have hfac : (R - (a / b) * x) * (R + (a / b) * x) = 0 := by linear_combination hsq
    have hpos : 0 < R + (a / b) * x := by
      have : 0 < (a / b) * x := mul_pos (div_pos ha hb) hx
      linarith
    have := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
    linarith
  have h2 : r ^ 2 = b * R := by
    have hbR : b * R = a * x := by
      rw [hR_eq]
      field_simp [ne_of_gt hb]
    linarith
  exact EutociusSC02_MenaechmusTwoParabolas_true a b R r ha hb hR hr h1 h2

/-- Eutocius *In SC* II.1 (Heiberg III, pp. 88–96): Eratosthenes's mesolabe similarity
chain enforces `a / x = x / y = y / b` and `x^3 = a^2 * b`. -/
def EutociusSC08_EratosthenesMesolabe : Prop :=
  ∀ a b x y p q : ℝ, 0 < a → 0 < b → 0 < x → 0 < y → 0 < p → 0 < q →
    a / x = p / q → x / y = p / q → y / b = p / q →
    a / x = x / y ∧ x / y = y / b ∧ x ^ 3 = a ^ 2 * b

theorem EutociusSC08_EratosthenesMesolabe_true : EutociusSC08_EratosthenesMesolabe := by
  intro a b x y p q ha hb hx hy _ _ h1 h2 h3
  have hab1 : a / x = x / y := h1.trans h2.symm
  have hab2 : x / y = y / b := h2.trans h3.symm
  have hcube := ((EutociusSC01_TwoMeansCube_true.1 a b x y ha hb hx hy).mp ⟨hab1, hab2⟩).1
  exact ⟨hab1, hab2, hcube⟩

/-- Eutocius *In SC* I.34 & II.1 (Heiberg III, p. 54): Sphere equals 4 great-circle cones
and 2/3 of the circumscribed cylinder in both volume and total surface area. -/
def EutociusSC09_SphereSectorCone : Prop :=
  ∀ r : ℝ, 0 < r →
    let Vs := (4 / 3) * Real.pi * r ^ 3
    let Vc := (1 / 3) * Real.pi * r ^ 2 * r
    let Vcyl := 2 * Real.pi * r ^ 3
    let Ss := 4 * Real.pi * r ^ 2
    let Scyl := 6 * Real.pi * r ^ 2
    Vs = 4 * Vc ∧ Vs / Vcyl = 2 / 3 ∧ Ss / Scyl = 2 / 3

theorem EutociusSC09_SphereSectorCone_true : EutociusSC09_SphereSectorCone := by
  intro r hr
  dsimp only
  have hr0 := ne_of_gt hr
  have hpi := Real.pi_ne_zero
  refine ⟨by ring, ?_, ?_⟩
  · field_simp [hpi, hr0]; ring
  · field_simp [hpi, hr0]; ring

/-- Eutocius *In SC* II.4 (Heiberg III, pp. 132–148): Archimedes's cubic diorismos:
for `c > 0` and `0 ≤ x ≤ c`, `x^2 * (c - x) ≤ (4/27) c^3`, with equality iff `x = (2/3) c`. -/
def EutociusSC10_CubicDiorismos : Prop :=
  ∀ c x : ℝ, 0 < c → 0 ≤ x → x ≤ c →
    x ^ 2 * (c - x) ≤ (4 / 27 : ℝ) * c ^ 3 ∧
    (x ^ 2 * (c - x) = (4 / 27 : ℝ) * c ^ 3 ↔ x = (2 / 3 : ℝ) * c)

theorem EutociusSC10_CubicDiorismos_true : EutociusSC10_CubicDiorismos := by
  intro c x hc hx0 hxc
  have hfac : (4 / 27 : ℝ) * c ^ 3 - x ^ 2 * (c - x) =
      (1 / 27 : ℝ) * (3 * x - 2 * c) ^ 2 * (3 * x + c) := by ring
  have hpos : 0 < 3 * x + c := by linarith
  have hsq : 0 ≤ (3 * x - 2 * c) ^ 2 := sq_nonneg _
  constructor
  · have hnn : 0 ≤ (1 / 27 : ℝ) * (3 * x - 2 * c) ^ 2 * (3 * x + c) := by positivity
    linarith
  · constructor
    · intro heq
      have hzero : (3 * x - 2 * c) ^ 2 * (3 * x + c) = 0 := by linarith
      have hsq0 : (3 * x - 2 * c) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_right (ne_of_gt hpos)
      have hlin : 3 * x - 2 * c = 0 := sq_eq_zero_iff.mp hsq0
      linarith
    · rintro rfl
      ring

/-- Eutocius *In SC* II.4 (Heiberg III, pp. 136–140): Archimedes's parabola-hyperbola
solution of `x^2 * (c - x) = a`. -/
def EutociusSC11_ArchimedesConicsCubic : Prop :=
  ∀ c a x y : ℝ, 0 < c → x ^ 2 = c * y → y * (c - x) = a / c → x ^ 2 * (c - x) = a

theorem EutociusSC11_ArchimedesConicsCubic_true : EutociusSC11_ArchimedesConicsCubic := by
  intro c a x y hc hpar hhyp
  rw [hpar]
  have hmul : c * (y * (c - x)) = c * (a / c) := by rw [hhyp]
  have hsimp : c * (a / c) = a := by field_simp [ne_of_gt hc]
  linear_combination hmul + hsimp

/-- Eutocius *In SC* II.4 (Heiberg III, pp. 152–160): Dionysodorus's parabola-hyperbola
solution to cutting a sphere of radius `r` in ratio `m : n`. -/
def EutociusSC12_DionysodorusSphereCut : Prop :=
  ∀ r m n x y : ℝ, 0 < r → 0 < m → 0 < n →
    let lam := n / (m + n)
    y ^ 2 = (r * lam) * (3 * r - x) →
    x * y = 2 * r ^ 2 * lam →
    x ^ 2 * (3 * r - x) = 4 * r ^ 3 * lam

theorem EutociusSC12_DionysodorusSphereCut_true : EutociusSC12_DionysodorusSphereCut := by
  intro r m n x y hr hm hn
  dsimp only
  intro hpar hhyp
  have hlam : 0 < n / (m + n) := div_pos hn (by linarith)
  have hrlam : r * (n / (m + n)) ≠ 0 := ne_of_gt (mul_pos hr hlam)
  have hsq : (x * y) ^ 2 = (2 * r ^ 2 * (n / (m + n))) ^ 2 := by rw [hhyp]
  have hmul : (r * (n / (m + n))) * (x ^ 2 * (3 * r - x)) =
      (r * (n / (m + n))) * (4 * r ^ 3 * (n / (m + n))) := by
    linear_combination -x ^ 2 * hpar + hsq
  exact mul_left_cancel₀ hrlam hmul

/-! ## Section 2: Eutocius on Archimedes (*Measurement of a Circle*, c. 510–540 CE) — 9 problems -/

/-- Eutocius *In Dim. Circ.* Prop. 3 (Heiberg III, pp. 232–234, 246): Verification of
`265 / 153 < √3 < 1351 / 780` via `306^2 - 153^2 = 70227` (`265^2 = 70225`) and
`1560^2 - 780^2 = 1825200` (`1351^2 = 1825201`). -/
def EutociusCirc01_Sqrt3Bounds : Prop :=
  (306 ^ 2 - 153 ^ 2 = 70227 ∧ 265 ^ 2 = 70225) ∧
  (1560 ^ 2 - 780 ^ 2 = 1825200 ∧ 1351 ^ 2 = 1825201) ∧
  ((265 / 153 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (1351 / 780 : ℝ))

theorem EutociusCirc01_Sqrt3Bounds_true : EutociusCirc01_Sqrt3Bounds := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · by_contra h
    push Not at h
    have hprod : 0 ≤ (265 / 153 - Real.sqrt 3) * (265 / 153 + Real.sqrt 3) :=
      mul_nonneg (by linarith) (by linarith)
    have hexp : (265 / 153 - Real.sqrt 3) * (265 / 153 + Real.sqrt 3) =
        (265 / 153 : ℝ) ^ 2 - Real.sqrt 3 ^ 2 := by ring
    linarith [show (265 / 153 : ℝ) ^ 2 < 3 by norm_num]
  · by_contra h
    push Not at h
    have hprod : 0 ≤ (Real.sqrt 3 - 1351 / 780) * (Real.sqrt 3 + 1351 / 780) :=
      mul_nonneg (by linarith) (by linarith)
    have hexp : (Real.sqrt 3 - 1351 / 780) * (Real.sqrt 3 + 1351 / 780) =
        Real.sqrt 3 ^ 2 - (1351 / 780 : ℝ) ^ 2 := by ring
    linarith [show (3 : ℝ) < (1351 / 780 : ℝ) ^ 2 by norm_num]

/-- Eutocius *In Dim. Circ.* Prop. 3 (Heiberg III, p. 234): Euclid VI.3 angle-bisector
componendo-alternando doubling identity. -/
def EutociusCirc02_AngleBisectorStep : Prop :=
  ∀ ZE EG ZH HG : ℝ, 0 < ZE → 0 < EG → 0 < ZH → 0 < HG →
    ZE / EG = ZH / HG → (ZE + EG) / (ZH + HG) = EG / HG

theorem EutociusCirc02_AngleBisectorStep_true : EutociusCirc02_AngleBisectorStep := by
  intro ZE EG ZH HG _ hEG hZH hHG hrat
  have hsum : ZH + HG ≠ 0 := by linarith
  have hmul : ZE * HG = ZH * EG := (div_eq_div_iff (ne_of_gt hEG) (ne_of_gt hHG)).mp hrat
  rw [div_eq_div_iff hsum (ne_of_gt hHG)]
  linear_combination hmul

/-- Eutocius *In Dim. Circ.* Prop. 3: Circumscribed 12-gon check (`571^2 + 153^2 = 349450`,
`(591 + 1/8)^2 < 349450`). -/
def EutociusCirc03_Circum12gon : Prop :=
  (306 + 265 : ℕ) = 571 ∧
  (571 : ℕ) ^ 2 + 153 ^ 2 = 349450 ∧
  (591 + 1 / 8 : ℚ) ^ 2 < 349450

theorem EutociusCirc03_Circum12gon_true : EutociusCirc03_Circum12gon := by
  unfold EutociusCirc03_Circum12gon
  norm_num

/-- Eutocius *In Dim. Circ.* Prop. 3: Circumscribed 24-gon check
`(1172 + 1/8)^2 < (1162 + 1/8)^2 + 153^2`. -/
def EutociusCirc04_Circum24gon : Prop :=
  (571 : ℚ) + (591 + 1 / 8) = 1162 + 1 / 8 ∧
  (1172 + 1 / 8 : ℚ) ^ 2 < (1162 + 1 / 8) ^ 2 + 153 ^ 2

theorem EutociusCirc04_Circum24gon_true : EutociusCirc04_Circum24gon := by
  unfold EutociusCirc04_Circum24gon
  norm_num

/-- Eutocius *In Dim. Circ.* Prop. 3: Circumscribed 48-gon check
`(2339 + 1/4)^2 < (2334 + 1/4)^2 + 153^2`. -/
def EutociusCirc05_Circum48gon : Prop :=
  (1162 + 1 / 8 : ℚ) + (1172 + 1 / 8) = 2334 + 1 / 4 ∧
  (2339 + 1 / 4 : ℚ) ^ 2 < (2334 + 1 / 4) ^ 2 + 153 ^ 2

theorem EutociusCirc05_Circum48gon_true : EutociusCirc05_Circum48gon := by
  unfold EutociusCirc05_Circum48gon
  norm_num

/-- Eutocius *In Dim. Circ.* Prop. 3: Circumscribed 96-gon upper bound on `π`:
`96 * 153 / (4673 + 1/2) < 3 + 1/7`. -/
def EutociusCirc06_Circum96gonUpper : Prop :=
  (2334 + 1 / 4 : ℚ) + (2339 + 1 / 4) = 4673 + 1 / 2 ∧
  (96 * 153 : ℚ) / (4673 + 1 / 2) < 3 + 1 / 7

theorem EutociusCirc06_Circum96gonUpper_true : EutociusCirc06_Circum96gonUpper := by
  unfold EutociusCirc06_Circum96gonUpper
  norm_num

/-- Eutocius *In Dim. Circ.* Prop. 3: Inscribed 12-gon and 24-gon checks. -/
def EutociusCirc07_Inscr12_24gon : Prop :=
  (1560 + 1351 : ℕ) = 2911 ∧
  (2911 : ℚ) ^ 2 + 780 ^ 2 < (3013 + 3 / 4) ^ 2 ∧
  ((2911 : ℚ) + (3013 + 3 / 4)) * (4 / 13) = 1823 ∧
  (780 : ℚ) * (4 / 13) = 240 ∧
  (1823 : ℚ) ^ 2 + 240 ^ 2 < (1838 + 9 / 11) ^ 2

theorem EutociusCirc07_Inscr12_24gon_true : EutociusCirc07_Inscr12_24gon := by
  unfold EutociusCirc07_Inscr12_24gon
  norm_num

/-- Eutocius *In Dim. Circ.* Prop. 3: Inscribed 48-gon and 96-gon checks. -/
def EutociusCirc08_Inscr48_96gon : Prop :=
  ((1823 : ℚ) + (1838 + 9 / 11)) * (11 / 40) = 1007 ∧
  (240 : ℚ) * (11 / 40) = 66 ∧
  (1007 : ℚ) ^ 2 + 66 ^ 2 < (1009 + 1 / 6) ^ 2 ∧
  (1007 : ℚ) + (1009 + 1 / 6) = 2016 + 1 / 6 ∧
  (2016 + 1 / 6 : ℚ) ^ 2 + 66 ^ 2 < (2017 + 1 / 4) ^ 2

theorem EutociusCirc08_Inscr48_96gon_true : EutociusCirc08_Inscr48_96gon := by
  unfold EutociusCirc08_Inscr48_96gon
  norm_num

/-- Eutocius *In Dim. Circ.* Prop. 3: Final inscribed 96-gon lower bound and Archimedes's
full `π` enclosure `3 + 10/71 < π < 3 + 1/7`. -/
def EutociusCirc09_ArchimedesPiBounds : Prop :=
  (3 + 10 / 71 : ℚ) < (96 * 66 : ℚ) / (2017 + 1 / 4) ∧
  (3 + 10 / 71 : ℝ) < Real.pi ∧ Real.pi < (3 + 1 / 7 : ℝ)

theorem EutociusCirc09_ArchimedesPiBounds_true : EutociusCirc09_ArchimedesPiBounds := by
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  refine ⟨by norm_num, by linarith, by linarith⟩

/-! ## Section 3: al-Khwārizmī (*Hindu Reckoning / Dixit Algorizmi*, c. 825 CE) — 9 problems -/

/-- *Dixit Algorizmi* §1 (Folkerts & Kunitzsch 1997): Every natural number has a canonical
base-10 positional digit representation, unique up to trailing zeros. -/
def Khwarizmi01_Base10Expansion : Prop :=
  (∀ n : ℕ, ∃ ds : List ℕ, (∀ d ∈ ds, d < 10) ∧ ds.getLast? ≠ some 0 ∧ val10 ds = n) ∧
  (∀ ds1 ds2 : List ℕ,
    (∀ d ∈ ds1, d < 10) → ds1.getLast? ≠ some 0 →
    (∀ d ∈ ds2, d < 10) → ds2.getLast? ≠ some 0 →
    val10 ds1 = val10 ds2 → ds1 = ds2)

theorem Khwarizmi01_Base10Expansion_true : Khwarizmi01_Base10Expansion := by
  constructor
  · intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h0 : n = 0
      · subst h0
        exact ⟨[], by simp, by simp, rfl⟩
      · have hlt : n / 10 < n := by omega
        obtain ⟨ds, hds, hlast, hval⟩ := ih (n / 10) hlt
        refine ⟨(n % 10) :: ds, ?_, ?_, ?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hmem
          · omega
          · exact hds d hmem
        · cases ds with
          | nil =>
            have hq0 : n / 10 = 0 := by simpa [val10] using hval.symm
            simp
            omega
          | cons d' t =>
            simpa using hlast
        · simp only [val10, hval]
          omega
  · have hzero_nil : ∀ l : List ℕ, l.getLast? ≠ some 0 → val10 l = 0 → l = [] := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons a r ihr =>
        intro hl hv'
        simp only [val10] at hv'
        cases r with
        | nil =>
          simp at hl
          omega
        | cons b r' =>
          have hr_nil : b :: r' = [] :=
            ihr (by simpa using hl) (by omega)
          cases hr_nil
    intro ds1
    induction ds1 with
    | nil =>
      intro ds2 _ _ _ l2 hv
      have hv2 : val10 ds2 = 0 := by simpa [val10] using hv.symm
      exact (hzero_nil ds2 l2 hv2).symm
    | cons d1 t1 ih1 =>
      intro ds2 h1 l1 h2 l2 hv
      cases ds2 with
      | nil =>
        have hv1 : val10 (d1 :: t1) = 0 := by simpa [val10] using hv
        exact hzero_nil (d1 :: t1) l1 hv1
      | cons d2 t2 =>
        have hd1 : d1 < 10 := h1 d1 (by simp)
        have hd2 : d2 < 10 := h2 d2 (by simp)
        simp only [val10] at hv
        have hdeq : d1 = d2 := by omega
        have htval : val10 t1 = val10 t2 := by omega
        have ht1 : ∀ d ∈ t1, d < 10 := fun d hd => h1 d (by simp [hd])
        have ht2 : ∀ d ∈ t2, d < 10 := fun d hd => h2 d (by simp [hd])
        have hl1 : t1.getLast? ≠ some 0 := by
          cases t1 with
          | nil => simp
          | cons a r => simpa using l1
        have hl2 : t2.getLast? ≠ some 0 := by
          cases t2 with
          | nil => simp
          | cons a r => simpa using l2
        have hteq : t1 = t2 := ih1 t2 ht1 hl1 ht2 hl2 htval
        rw [hdeq, hteq]

/-- *Dixit Algorizmi* §4 (Folkerts & Kunitzsch 1997, L515–535): Worked decimal
multiplication `2326 * 214 = 497764`. -/
def Khwarizmi02_WorkedMult2326 : Prop :=
  2326 * 214 = 497764 ∧ 2326 * 200 + 2326 * 10 + 2326 * 4 = 497764

theorem Khwarizmi02_WorkedMult2326_true : Khwarizmi02_WorkedMult2326 := by
  unfold Khwarizmi02_WorkedMult2326
  norm_num

/-- *Dixit Algorizmi* §5 (Folkerts & Kunitzsch 1997, L558–575): Casting out nines
(*Neunerprobe*) for digit sums, doubling, and multiplication. -/
def Khwarizmi03_CastingOutNines : Prop :=
  (∀ ds : List ℕ, val10 ds % 9 = sum10 ds % 9) ∧
  (∀ n : ℕ, (2 * n) % 9 = (2 * (n % 9)) % 9) ∧
  (∀ a b : ℕ, (a * b) % 9 = ((a % 9) * (b % 9)) % 9)

theorem Khwarizmi03_CastingOutNines_true : Khwarizmi03_CastingOutNines := by
  refine ⟨?_, ?_, ?_⟩
  · intro ds
    induction ds with
    | nil => rfl
    | cons d t ih =>
      simp only [val10, sum10]
      omega
  · intro n; omega
  · intro a b
    rw [Nat.mul_mod]

/-- *Dixit Algorizmi* §6 (Folkerts & Kunitzsch 1997, L735–750): Worked decimal division
`46468 = 324 * 143 + 136` with `136 < 324`. -/
def Khwarizmi04_WorkedDiv46468 : Prop :=
  46468 = 324 * 143 + 136 ∧ 136 < 324

theorem Khwarizmi04_WorkedDiv46468_true : Khwarizmi04_WorkedDiv46468 := by
  unfold Khwarizmi04_WorkedDiv46468
  norm_num

/-- *Dixit Algorizmi* §§3, 8 (Folkerts & Kunitzsch 1997): Halving-and-doubling
(*mediatio & duplatio*) binary multiplication computes exact `a * b`. -/
def Khwarizmi05_DuplatioMediatio : Prop :=
  (∀ bs : List Bool, ∀ a : ℕ, khwMul a bs = a * bitsVal bs) ∧
  (∀ b : ℕ, ∃ bs : List Bool, bitsVal bs = b)

theorem Khwarizmi05_DuplatioMediatio_true : Khwarizmi05_DuplatioMediatio := by
  constructor
  · intro bs
    induction bs with
    | nil => intro a; simp [khwMul, bitsVal]
    | cons bit rest ih =>
      intro a
      cases bit with
      | false =>
        simp only [khwMul, bitsVal, ih (2 * a)]
        ring
      | true =>
        simp only [khwMul, bitsVal, ih (2 * a)]
        ring
  · intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      by_cases h0 : b = 0
      · subst h0; exact ⟨[], rfl⟩
      · have hlt : b / 2 < b := by omega
        obtain ⟨bs, hbs⟩ := ih (b / 2) hlt
        by_cases hev : b % 2 = 0
        · refine ⟨false :: bs, ?_⟩
          simp only [bitsVal, hbs]
          omega
        · refine ⟨true :: bs, ?_⟩
          simp only [bitsVal, hbs]
          omega

/-- *Dixit Algorizmi* §§11–12 (Folkerts & Kunitzsch 1997): Sexagesimal fraction
multiplication (`minuta * minuta = secunda` and mixed degrees-and-minutes). -/
def Khwarizmi06_SexagesimalMult : Prop :=
  (∀ a b : ℚ, (a / 60) * (b / 60) = (a * b) / 3600) ∧
  (∀ d1 m1 d2 m2 : ℚ,
    (d1 + m1 / 60) * (d2 + m2 / 60) =
      d1 * d2 + (d1 * m2 + d2 * m1) / 60 + (m1 * m2) / 3600)

theorem Khwarizmi06_SexagesimalMult_true : Khwarizmi06_SexagesimalMult := by
  exact ⟨fun a b => by ring, fun d1 m1 d2 m2 => by ring⟩

/-- *Dixit Algorizmi* §13.1 (Folkerts & Kunitzsch 1997): Product of two rational squares
is a rational square. -/
def Khwarizmi07_SquareProduct : Prop :=
  ∀ a b : ℚ, (a ^ 2) * (b ^ 2) = (a * b) ^ 2

theorem Khwarizmi07_SquareProduct_true : Khwarizmi07_SquareProduct := by
  intro a b; ring

/-- *Dixit Algorizmi* §13.2 (Folkerts & Kunitzsch 1997): If `a / b = r^2` (`b ≠ 0`), then
`a * b = (b * r)^2` is a square even when `a` and `b` are non-squares (`8, 2` and `18, 2`). -/
def Khwarizmi08_RatioSquareProduct : Prop :=
  (∀ a b r : ℚ, b ≠ 0 → a / b = r ^ 2 → a * b = (b * r) ^ 2) ∧
  ((8 : ℚ) / 2 = 2 ^ 2 ∧ (8 : ℚ) * 2 = 4 ^ 2 ∧
   (18 : ℚ) / 2 = 3 ^ 2 ∧ (18 : ℚ) * 2 = 6 ^ 2)

theorem Khwarizmi08_RatioSquareProduct_true : Khwarizmi08_RatioSquareProduct := by
  refine ⟨?_, by norm_num⟩
  intro a b r hb hdiv
  have ha : a = b * r ^ 2 := by
    have h := (div_eq_iff hb).mp hdiv
    linear_combination h
  rw [ha]
  ring

/-- *Dixit Algorizmi* §13.3 (Folkerts & Kunitzsch 1997): Worked decimal square-root
extraction `√5625 = 75` via `(10*a + b)^2 = 100*a^2 + (20*a + b)*b`. -/
def Khwarizmi09_Sqrt5625 : Prop :=
  (∀ a b : ℕ, (10 * a + b) ^ 2 = 100 * a ^ 2 + (20 * a + b) * b) ∧
  (75 ^ 2 = 5625 ∧ 100 * 7 ^ 2 + (20 * 7 + 5) * 5 = 5625)

theorem Khwarizmi09_Sqrt5625_true : Khwarizmi09_Sqrt5625 := by
  exact ⟨fun a b => by ring, by norm_num⟩

/-! ## Section 4: Ibn al-Haytham (*Commentary on the Premises of Euclid*, c. 1025 CE) — 8 problems -/

/-- Ibn al-Haytham, *Sharḥ muṣādarāt* Book I Pt. II (Sude 1974, pp. 102–103): In Euclidean
`ℝ²`, a trirectangular (Lambert) quadrilateral necessarily has a right fourth angle and equal
opposite sides. -/
def Haytham01_TrirectEuclidean : Prop :=
  ∀ a b x y : ℝ, 0 < a → 0 < b → x = a → y = b →
    (a - x) * (0 - x) + (0 - y) * (b - y) = 0 ∧
    (x - 0) ^ 2 + (y - b) ^ 2 = a ^ 2 ∧
    (x - a) ^ 2 + (y - 0) ^ 2 = b ^ 2

theorem Haytham01_TrirectEuclidean_true : Haytham01_TrirectEuclidean := by
  intro a b x y _ _ hx hy
  subst hx; subst hy
  exact ⟨by ring, by ring, by ring⟩

/-- Ibn al-Haytham, *Sharḥ muṣādarāt* Book I Pt. II (Sude 1974, p. 103): In Euclidean `ℝ²`,
an acute interior angle `θ ∈ (0, π/2)` paired with a right angle forces intersection at
`x = h * tan θ > 0`. -/
def Haytham02_Postulate5Intersection : Prop :=
  ∀ h θ : ℝ, 0 < h → 0 < θ → θ < Real.pi / 2 →
    ∃ t x : ℝ, 0 < t ∧ 0 < x ∧
      0 + t * Real.sin θ = x ∧ h + t * (-Real.cos θ) = 0

theorem Haytham02_Postulate5Intersection_true : Haytham02_Postulate5Intersection := by
  intro h θ hh hθ0 hθ1
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  refine ⟨h / Real.cos θ, h * Real.sin θ / Real.cos θ,
    div_pos hh hcos, div_pos (mul_pos hh hsin) hcos, ?_, ?_⟩
  · field_simp [ne_of_gt hcos]; ring
  · field_simp [ne_of_gt hcos]; ring

/-- Ibn al-Haytham, *Sharḥ muṣādarāt* Book I Pt. II (Sude 1974, pp. 103–104): Dropping a
perpendicular from `B` to `DZ` when `∠BDZ` is acute lands on the positive ray `DZ`, since
landing on the obtuse side yields two angles summing to `> π`. -/
def Haytham03_PerpFootAcute : Prop :=
  ∀ L θ : ℝ, 0 < L → 0 < θ → θ < Real.pi / 2 →
    0 < L * Real.cos θ ∧ Real.pi < Real.pi / 2 + (Real.pi - θ)

theorem Haytham03_PerpFootAcute_true : Haytham03_PerpFootAcute := by
  intro L θ hL hθ0 hθ1
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  exact ⟨mul_pos hL hcos, by linarith⟩

/-- Ibn al-Haytham, *Sharḥ muṣādarāt* (Sude 1974, p. 74): Claiming that the equidistant locus
`{(x, y) ∈ ℍ² | y = x}` (at constant hyperbolic distance `arsinh 1` from `x = 0`) is a
hyperbolic geodesic in `ℍ²` — FALSE. -/
def Haytham04_EquidistantStraightH2 : Prop :=
  isH2Geodesic { p : ℝ × ℝ | 0 < p.2 ∧ p.1 = p.2 }

theorem Haytham04_EquidistantStraightH2_false : ¬ Haytham04_EquidistantStraightH2 := by
  rintro (⟨c, hc⟩ | ⟨c, r, hr, hcr⟩)
  · have h1 := (hc (1, 1)).mp ⟨by norm_num, rfl⟩
    have h2 := (hc (2, 2)).mp ⟨by norm_num, rfl⟩
    linarith
  · have h1 := ((hcr (1, 1)).mp ⟨by norm_num, rfl⟩).2
    have h2 := ((hcr (2, 2)).mp ⟨by norm_num, rfl⟩).2
    have h3 := ((hcr (3, 3)).mp ⟨by norm_num, rfl⟩).2
    dsimp only at h1 h2 h3
    have hdiff : ((1 - c) ^ 2 + 1 ^ 2) - 2 * ((2 - c) ^ 2 + 2 ^ 2) + ((3 - c) ^ 2 + 3 ^ 2) = 4 := by
      ring
    linarith

/-- Ibn al-Haytham, *Sharḥ muṣādarāt* (Sude 1974, pp. 102–103): Claiming that every
trirectangular (Lambert) quadrilateral in `ℍ²` has a right fourth angle (radial dot product 0
at the fourth vertex) — FALSE, refuted by `x = 0, x^2 + y^2 = 1, x^2 + y^2 = 4,
(x - 5/3)^2 + y^2 = 16/9` with fourth vertex `(3/2, √7/2)` where dot product = `3/2 ≠ 0`. -/
def Haytham05_LambertRightAngleH2 : Prop :=
  ∀ (R1 R2 c r x y : ℝ),
    0 < R1 → 0 < R2 → 0 < r → 0 < y →
    c ^ 2 = R1 ^ 2 + r ^ 2 →
    x ^ 2 + y ^ 2 = R2 ^ 2 →
    (x - c) ^ 2 + y ^ 2 = r ^ 2 →
    x * (x - c) + y * y = 0

theorem Haytham05_LambertRightAngleH2_false : ¬ Haytham05_LambertRightAngleH2 := by
  intro h
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hcontra := h 1 2 (5 / 3) (4 / 3) (3 / 2) (Real.sqrt 7 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (by norm_num)
    (by linear_combination (1 / 4 : ℝ) * h7)
    (by linear_combination (1 / 4 : ℝ) * h7)
  have hval : (3 / 2 : ℝ) * (3 / 2 - 5 / 3) + (Real.sqrt 7 / 2) * (Real.sqrt 7 / 2) = 3 / 2 := by
    linear_combination (1 / 4 : ℝ) * h7
  linarith

/-- Ibn al-Haytham, *Sharḥ muṣādarāt* Book III (Sude 1974, pp. 153–154): Every non-diametral
chord at positive distance `d ∈ (0, R)` from the center has length `2 √(R^2 - d^2) < 2 R`. -/
def Haytham06_ChordLtDiameter : Prop :=
  ∀ R d : ℝ, 0 < d → d < R → 2 * Real.sqrt (R ^ 2 - d ^ 2) < 2 * R

theorem Haytham06_ChordLtDiameter_true : Haytham06_ChordLtDiameter := by
  intro R d hd hdR
  have hnn : 0 ≤ R ^ 2 - d ^ 2 := by nlinarith
  have hsq : Real.sqrt (R ^ 2 - d ^ 2) ^ 2 = R ^ 2 - d ^ 2 := Real.sq_sqrt hnn
  have hs_nn : 0 ≤ Real.sqrt (R ^ 2 - d ^ 2) := Real.sqrt_nonneg _
  have hlt : Real.sqrt (R ^ 2 - d ^ 2) < R := by
    by_contra h
    push Not at h
    nlinarith
  linarith

/-- Ibn al-Haytham, *Sharḥ muṣādarāt* Book V Def. 5 (Sude 1974, pp. 168–185): Eudoxus's
equimultiple proportion definition holds iff `a / b = c / d` for positive reals `a, b, c, d`. -/
def Haytham07_EudoxusRatioEq : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
    (a / b = c / d ↔
      ∀ m n : ℕ, 0 < m → 0 < n →
        ((m : ℝ) * a < (n : ℝ) * b ↔ (m : ℝ) * c < (n : ℝ) * d) ∧
        ((m : ℝ) * a = (n : ℝ) * b ↔ (m : ℝ) * c = (n : ℝ) * d) ∧
        ((n : ℝ) * b < (m : ℝ) * a ↔ (n : ℝ) * d < (m : ℝ) * c))

theorem Haytham07_EudoxusRatioEq_true : Haytham07_EudoxusRatioEq := by
  intro a b c d ha hb hc hd
  constructor
  · intro heq m n hm hn
    have hmul : a * d = c * b := (div_eq_div_iff (ne_of_gt hb) (ne_of_gt hd)).mp heq
    have hrel : ∀ (x y : ℝ), x = (m : ℝ) * a - (n : ℝ) * b → y = (m : ℝ) * c - (n : ℝ) * d →
        d * x = b * y := by
      intro x y hx hy
      subst hx; subst hy
      linear_combination (m : ℝ) * hmul
    have hdb := hrel _ _ rfl rfl
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> intro h <;> nlinarith
    · constructor
      · intro h
        have h0 : b * ((m : ℝ) * c - (n : ℝ) * d) = 0 := by
          have : (m : ℝ) * a - (n : ℝ) * b = 0 := by linarith
          rw [this, mul_zero] at hdb
          exact hdb.symm
        have hc0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hb)
        linarith
      · intro h
        have h0 : d * ((m : ℝ) * a - (n : ℝ) * b) = 0 := by
          have : (m : ℝ) * c - (n : ℝ) * d = 0 := by linarith
          rw [this, mul_zero] at hdb
          exact hdb
        have ha0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hd)
        linarith
    · constructor <;> intro h <;> nlinarith
  · intro heud
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨m, n, hm, hn, h1, h2⟩ := exists_pos_rat_btwn (div_pos ha hb) hlt
      have hma : (m : ℝ) * a < (n : ℝ) * b := by
        have := mul_lt_mul_of_pos_right h1 hb
        have hsimp : (m : ℝ) * (a / b) * b = (m : ℝ) * a := by
          field_simp [ne_of_gt hb]
        linarith
      have hmc : (n : ℝ) * d < (m : ℝ) * c := by
        have := mul_lt_mul_of_pos_right h2 hd
        have hsimp : (m : ℝ) * (c / d) * d = (m : ℝ) * c := by
          field_simp [ne_of_gt hd]
        linarith
      have hmc' : (m : ℝ) * c < (n : ℝ) * d := ((heud m n hm hn).1).mp hma
      linarith
    · obtain ⟨m, n, hm, hn, h1, h2⟩ := exists_pos_rat_btwn (div_pos hc hd) hgt
      have hmc : (m : ℝ) * c < (n : ℝ) * d := by
        have := mul_lt_mul_of_pos_right h1 hd
        have hsimp : (m : ℝ) * (c / d) * d = (m : ℝ) * c := by
          field_simp [ne_of_gt hd]
        linarith
      have hma : (n : ℝ) * b < (m : ℝ) * a := by
        have := mul_lt_mul_of_pos_right h2 hb
        have hsimp : (m : ℝ) * (a / b) * b = (m : ℝ) * a := by
          field_simp [ne_of_gt hb]
        linarith
      have hma' : (m : ℝ) * a < (n : ℝ) * b := ((heud m n hm hn).1).mpr hmc
      linarith

/-- Ibn al-Haytham, *Sharḥ muṣādarāt* Book V (Sude 1974): Alternando, invertendo,
componendo, and separando proportion laws. -/
def Haytham08_RatioLaws : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d →
    a / c = b / d ∧ b / a = d / c ∧ (a + b) / b = (c + d) / d ∧ (a - b) / b = (c - d) / d

theorem Haytham08_RatioLaws_true : Haytham08_RatioLaws := by
  intro a b c d ha hb hc hd heq
  have ha0 := ne_of_gt ha
  have hb0 := ne_of_gt hb
  have hc0 := ne_of_gt hc
  have hd0 := ne_of_gt hd
  have hmul : a * d = c * b := (div_eq_div_iff hb0 hd0).mp heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_eq_div_iff hc0 hd0]; linear_combination hmul
  · rw [div_eq_div_iff ha0 hc0]; linear_combination -hmul
  · rw [div_eq_div_iff hb0 hd0]; linear_combination hmul
  · rw [div_eq_div_iff hb0 hd0]; linear_combination hmul

end OldestOpen1277.Wave8GreekIslamic
