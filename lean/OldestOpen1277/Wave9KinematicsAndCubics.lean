import Mathlib

/-!
# Wave 9A: Cubic Maxima, Medieval Kinematics, Sphere Projection, & Conic/Cylinder Sections

Formal statements and proofs for five classical and medieval mathematical works:

1. **Sharaf al-Dīn al-Ṭūsī** (c. 1170–1200 CE), *Kitāb fī al-muʿādalāt* (*Treatise on Equations*,
   analyzed in Hogendijk 1989, *Historia Mathematica* 16):
   Algebraic maxima and shift identities for all five non-always-soluble cubic equations
   (`x^3 + c = ax^2`, `x^3 + c = bx`, `x^3 + ax^2 + c = bx`, `x^3 + bx + c = ax^2`,
   `x^3 + c = ax^2 + bx`), exact positive root-count classifications (`0, 1, 2`), the quadratic
   for the second root of `x^3 + c = ax^2`, universal reduction of all five types to
   `y^3 + p y^2 = d` and `z^3 + d = p z^2`, and the Ruffini–Horner shift identity.
2. **Gerard of Brussels** (c. 1187–1260 CE), *Liber de motu* (ed. Clagett 1956, *Osiris* 12):
   Prop. I.1 (rotating radius equals midpoint speed), Prop. I.2 (cone/frustum slant height),
   Prop. I.3 (rotating inscribed square), Prop. I.4 (arithmetic progression of speeds of
   inscribed square, inscribed octagon, and circumscribed square), Prop. II.1 true part
   (rotating right triangle `4/3` ratio), Prop. II.1 **false** claim (rotating circle `4/3`
   ratio — true ratio is `4/(3π)`), Prop. II.1 Cor. / II.3 (areas scale as squared speeds),
   Prop. III.1–2 (volumes scale as cubed speeds), and exact discrete rotating-disk mean speed
   `(2/3) ω R`.
3. **Abū Ḥāmid al-Ṣāghānī** (c. 970–990 CE), *Treatise on Projecting the Sphere* (Lorch 1987)
   and *Construction of the Regular Heptagon* (`SA`, Hogendijk 1984 §4.3.1):
   Stereographic circle-to-circle baseline, general conic projection equation from an eccentric
   axial pole `(0, 0, -p)`, Section 1 interior/exterior pole axis-ratio inversion, Sections 3–4
   exact parabola criterion and conic trichotomy, Section 2 parallels and meridians, Section 10
   pointwise ordinate construction of conics, and `SA` heptagon hyperbola intersection.
4. **Serenus of Antinoöpolis** (c. 250–350 CE), *De sectione cylindri* (ed. Heiberg 1896):
   Oblique plane section of a circular cylinder is an ellipse (Props. IX, XVI–XIX), conjugate
   diameters and Apollonius's symptoma (Props. XVII–XVIII), parallel sections (Props. V, XIV),
   realizing any conic ellipse on a right cylinder (Props. XXI–XXII), and equal opposite
   inclinations producing similar ellipses (Prop. XXIV).
5. **Serenus of Antinoöpolis**, *De sectione coni* (ed. Heiberg 1896):
   Axial triangle maximum when `h ≥ r` (Prop. V), off-axis equality to axial triangle iff
   `h < r` at `d^2 = r^2 - h^2` (Props. X, XII), maximum off-axis right-isosceles section when
   `h < r` with area `(r^2 + h^2)/2` (Props. XIII–XIV), Apollonius's median theorem (Prop. XVII),
   equal axial triangles from duplicate base-to-cone ratio (Prop. LX), and duplicate cone-to-base
   vs. triplicate axial-triangle-to-base ratio equivalence (Props. LXVIII–LXIX).

All proofs use standard Lean 4 (`v4.37.0-rc2`) + Mathlib axioms only and are fully complete.
-/

namespace OldestOpen1277.Wave9KinematicsAndCubics

/-! ## Shared helper lemmas -/

/-- Master cubic shift identity underlying Sharaf al-Dīn al-Ṭūsī's entire Part II:
if `f(x) = A x^2 + B x - x^3` and `3 m^2 - 2 A m - B = 0`, then
`f(m) - f(x) = (m - x)^2 * (2 m - A + x)` for all `x : ℝ`. -/
private lemma tusi_master_shift (A B m x : ℝ) (hcrit : 3 * m ^ 2 - 2 * A * m - B = 0) :
    (A * m ^ 2 + B * m - m ^ 3) - (A * x ^ 2 + B * x - x ^ 3) =
      (m - x) ^ 2 * (2 * m - A + x) := by
  linear_combination -(m - x) * hcrit

/-- Every equation `y^3 + p y^2 = d` with `p ≥ 0` and `d > 0` has a unique positive root. -/
private lemma exists_unique_pos_y3_add_py2 (p d : ℝ) (hp : 0 ≤ p) (hd : 0 < d) :
    ∃! y : ℝ, 0 < y ∧ y ^ 3 + p * y ^ 2 = d := by
  let g : ℝ → ℝ := fun y => y ^ 3 + p * y ^ 2 - d
  have hcont : ContinuousOn g (Set.Icc 0 (d + 1)) := by dsimp [g]; fun_prop
  have h0 : g 0 ≤ 0 := by dsimp [g]; linarith
  have h1 : 0 ≤ g (d + 1) := by
    dsimp [g]
    have hp_term : 0 ≤ p * (d + 1) ^ 2 := mul_nonneg hp (sq_nonneg (d + 1))
    have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
    have hd3 : 0 ≤ d ^ 3 := pow_nonneg hd.le 3
    have hexp : (d + 1) ^ 3 - d = d ^ 3 + 3 * d ^ 2 + 2 * d + 1 := by ring
    linarith
  have hle : (0 : ℝ) ≤ d + 1 := by linarith
  rcases intermediate_value_Icc hle hcont ⟨h0, h1⟩ with ⟨y, ⟨hy0, _⟩, hgy⟩
  have hyeq : y ^ 3 + p * y ^ 2 = d := by dsimp [g] at hgy; linarith
  have hy_pos : 0 < y := by
    rcases lt_or_eq_of_le hy0 with hlt | hEq
    · exact hlt
    · exfalso; rw [← hEq] at hyeq; norm_num at hyeq; linarith
  refine ⟨y, ⟨hy_pos, hyeq⟩, ?_⟩
  rintro y' ⟨hy'_pos, hy'eq⟩
  have hdiff : (y' - y) * ((y' ^ 2 + y' * y + y ^ 2) + p * (y' + y)) = 0 := by
    linear_combination hy'eq - hyeq
  have hpos_fac : 0 < (y' ^ 2 + y' * y + y ^ 2) + p * (y' + y) := by
    have h1 : 0 < y' ^ 2 := sq_pos_of_pos hy'_pos
    have h2 : 0 < y' * y := mul_pos hy'_pos hy_pos
    have h3 : 0 < y ^ 2 := sq_pos_of_pos hy_pos
    have h4 : 0 ≤ p * (y' + y) := mul_nonneg hp (by linarith)
    linarith
  have hsub0 : y' - y = 0 := (mul_eq_zero.mp hdiff).resolve_right hpos_fac.ne'
  linarith

/-- Strict monotonicity of `f(x) = A x^2 + B x - x^3` on `(0, m]` when `B ≥ 0` and
`3 m^2 - 2 A m - B = 0` (`m > 0`). -/
private lemma tusi_strict_inc_0m (A B m x₁ x₂ : ℝ)
    (hm : 0 < m) (hB_nn : 0 ≤ B)
    (hcrit : 3 * m ^ 2 - 2 * A * m - B = 0)
    (hx1 : 0 < x₁) (h12 : x₁ < x₂) (hx2 : x₂ ≤ m) :
    A * x₁ ^ 2 + B * x₁ - x₁ ^ 3 < A * x₂ ^ 2 + B * x₂ - x₂ ^ 3 := by
  have h2m : 2 * m * ((A * x₂ ^ 2 + B * x₂ - x₂ ^ 3) - (A * x₁ ^ 2 + B * x₁ - x₁ ^ 3)) =
      (x₂ - x₁) *
        (B * ((m - x₁) + (m - x₂)) +
          m * (2 * x₁ * (m - x₁) + 2 * x₂ * (m - x₂) + x₁ * (m - x₂) + x₂ * (m - x₁))) := by
    linear_combination -(x₂ - x₁) * (x₁ + x₂) * hcrit
  have hmx1 : 0 < m - x₁ := by linarith
  have hmx2 : 0 ≤ m - x₂ := by linarith
  have hx2_pos : 0 < x₂ := lt_trans hx1 h12
  have hterm1 : 0 ≤ B * ((m - x₁) + (m - x₂)) := mul_nonneg hB_nn (by linarith)
  have hterm2 : 0 < 2 * x₁ * (m - x₁) := mul_pos (by linarith) hmx1
  have hterm3 : 0 ≤ 2 * x₂ * (m - x₂) := mul_nonneg (by linarith) hmx2
  have hterm4 : 0 ≤ x₁ * (m - x₂) := mul_nonneg hx1.le hmx2
  have hterm5 : 0 < x₂ * (m - x₁) := mul_pos hx2_pos hmx1
  have hinner : 0 < B * ((m - x₁) + (m - x₂)) +
      m * (2 * x₁ * (m - x₁) + 2 * x₂ * (m - x₂) + x₁ * (m - x₂) + x₂ * (m - x₁)) := by
    have hm_mul : 0 < m * (2 * x₁ * (m - x₁) + 2 * x₂ * (m - x₂) + x₁ * (m - x₂) + x₂ * (m - x₁)) :=
      mul_pos hm (by linarith)
    linarith
  have hrhs : 0 < (x₂ - x₁) *
      (B * ((m - x₁) + (m - x₂)) +
        m * (2 * x₁ * (m - x₁) + 2 * x₂ * (m - x₂) + x₁ * (m - x₂) + x₂ * (m - x₁))) :=
    mul_pos (by linarith) hinner
  have hprod : 0 < 2 * m * ((A * x₂ ^ 2 + B * x₂ - x₂ ^ 3) - (A * x₁ ^ 2 + B * x₁ - x₁ ^ 3)) := by
    linarith
  have hdiff : 0 < (A * x₂ ^ 2 + B * x₂ - x₂ ^ 3) - (A * x₁ ^ 2 + B * x₁ - x₁ ^ 3) := by
    by_contra hle
    have hle0 : 0 ≤ -((A * x₂ ^ 2 + B * x₂ - x₂ ^ 3) - (A * x₁ ^ 2 + B * x₁ - x₁ ^ 3)) := by
      have := le_of_not_gt hle; linarith
    have hnn : 0 ≤ (2 * m) * (-((A * x₂ ^ 2 + B * x₂ - x₂ ^ 3) - (A * x₁ ^ 2 + B * x₁ - x₁ ^ 3))) :=
      mul_nonneg (by linarith) hle0
    have hneg : (2 * m) * (-((A * x₂ ^ 2 + B * x₂ - x₂ ^ 3) - (A * x₁ ^ 2 + B * x₁ - x₁ ^ 3))) =
        -(2 * m * ((A * x₂ ^ 2 + B * x₂ - x₂ ^ 3) - (A * x₁ ^ 2 + B * x₁ - x₁ ^ 3))) := by ring
    linarith
  linarith

private lemma heptagon_cos_cubic_9 :
    let u := 2 * Real.cos (Real.pi / 7)
    u ^ 3 - u ^ 2 - 2 * u + 1 = 0 := by
  intro u
  set α : ℝ := Real.pi / 7
  set s : ℝ := Real.sin α
  set c : ℝ := Real.cos α
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by dsimp [α]; linarith) (by dsimp [α]; linarith)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have h2s : Real.sin (2 * α) = 2 * s * c := by
    have h : 2 * α = α + α := by ring
    rw [h, Real.sin_add]; ring
  have h2c : Real.cos (2 * α) = 2 * c ^ 2 - 1 := by
    have h : 2 * α = α + α := by ring
    rw [h, Real.cos_add]; linear_combination -hsc
  have h3s : Real.sin (3 * α) = s * (4 * c ^ 2 - 1) := by
    have h : 3 * α = 2 * α + α := by ring
    rw [h, Real.sin_add, h2s, h2c]; ring
  have h4s : Real.sin (4 * α) = 4 * s * c * (2 * c ^ 2 - 1) := by
    have h : 4 * α = 2 * α + 2 * α := by ring
    rw [h, Real.sin_add, h2s, h2c]; ring
  have h34 : Real.sin (3 * α) = Real.sin (4 * α) := by
    have h : 3 * α = Real.pi - 4 * α := by dsimp [α]; ring
    rw [h, Real.sin_pi_sub]
  have hprod : s * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) = 0 := by
    linear_combination h4s.symm - h34 + h3s
  have hcubic : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hs_pos.ne'
  dsimp [u]
  linear_combination hcubic

private lemma heptagon_u_gt_one_9 :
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

/-! ============================================================================
# Section 1: Sharaf al-Dīn al-Ṭūsī — *Kitāb fī al-muʿādalāt* (c. 1170–1200 CE)
Catalog work: `islamic-postclassical/sharaf-al-din-al-tusi-al-muadalat`
============================================================================ -/

/-- **sharaf-tusi-eq1-max-and-shift** (Eq. (1): `x^3 + c = a x^2`, Hogendijk 1989 pp. 72, 78).
For `a > 0`, `f(x) = a x^2 - x^3` attains its strict maximum on `(0, ∞)` at `m = 2a/3` with
maximum value `4 a^3 / 27`, proved algebraically by al-Ṭūsī's shifts
`f(m) - f(m + y) = y^2 (a + y)` and `f(m) - f(m - z) = z^2 (a - z)`. -/
def SharafTusiEq1MaxShift : Prop :=
  ∀ a : ℝ, 0 < a →
    let m := 2 * a / 3
    let f : ℝ → ℝ := fun x => a * x ^ 2 - x ^ 3
    f m = 4 * a ^ 3 / 27 ∧
    (∀ y : ℝ, f m - f (m + y) = y ^ 2 * (a + y)) ∧
    (∀ z : ℝ, f m - f (m - z) = z ^ 2 * (a - z)) ∧
    (∀ x : ℝ, 0 < x → x ≠ m → f x < f m)

theorem SharafTusiEq1MaxShift_true : SharafTusiEq1MaxShift := by
  intro a ha m f
  refine ⟨by dsimp [f, m]; ring, fun y => by dsimp [f, m]; ring, fun z => by dsimp [f, m]; ring, ?_⟩
  intro x hx hne
  have hdiff : f m - f x = (m - x) ^ 2 * (a / 3 + x) := by dsimp [f, m]; ring
  have hpos : 0 < f m - f x := by
    rw [hdiff]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)) (by linarith)
  linarith

/-- **sharaf-tusi-eq1-root-count** (Eq. (1): `x^3 + c = a x^2`, Hogendijk 1989 pp. 72, 78).
Complete positive root-count classification for `a, c > 0`:
(1) `c > 4 a^3 / 27`: no positive root;
(2) `c = 4 a^3 / 27`: unique positive root `x = 2a/3`;
(3) `c < 4 a^3 / 27`: exactly one root in `(0, 2a/3)` and one root in `(2a/3, a)`. -/
def SharafTusiEq1RootCount : Prop :=
  ∀ a c : ℝ, 0 < a → 0 < c →
    (4 * a ^ 3 / 27 < c → ∀ x : ℝ, 0 < x → x ^ 3 + c ≠ a * x ^ 2) ∧
    (c = 4 * a ^ 3 / 27 → ∃! x : ℝ, 0 < x ∧ x ^ 3 + c = a * x ^ 2) ∧
    (c < 4 * a ^ 3 / 27 →
      (∃! x₂ : ℝ, 0 < x₂ ∧ x₂ < 2 * a / 3 ∧ x₂ ^ 3 + c = a * x₂ ^ 2) ∧
      (∃! x₁ : ℝ, 2 * a / 3 < x₁ ∧ x₁ < a ∧ x₁ ^ 3 + c = a * x₁ ^ 2))

theorem SharafTusiEq1RootCount_true : SharafTusiEq1RootCount := by
  intro a c ha hc
  set m : ℝ := 2 * a / 3
  have hm : 0 < m := by dsimp [m]; linarith
  have hcrit : 3 * m ^ 2 - 2 * a * m - 0 = 0 := by dsimp [m]; ring
  have hfm : a * m ^ 2 - m ^ 3 = 4 * a ^ 3 / 27 := by dsimp [m]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hgt x hx heq
    have hval : a * x ^ 2 - x ^ 3 = c := by linarith
    have hle : a * x ^ 2 - x ^ 3 ≤ 4 * a ^ 3 / 27 := by
      have hdiff : 4 * a ^ 3 / 27 - (a * x ^ 2 - x ^ 3) = (m - x) ^ 2 * (a / 3 + x) := by
        dsimp [m]; ring
      have hnn : 0 ≤ (m - x) ^ 2 * (a / 3 + x) := mul_nonneg (sq_nonneg (m - x)) (by linarith)
      linarith
    linarith
  · intro heqc
    refine ⟨m, ⟨hm, by rw [heqc]; dsimp [m]; ring⟩, ?_⟩
    rintro x ⟨hx, hxeq⟩
    by_contra hne
    have hlt := (SharafTusiEq1MaxShift_true a ha).2.2.2 x hx hne
    dsimp only at hlt
    linarith
  · intro hltc
    constructor
    · -- Unique root x₂ in (0, m) via IVT + strict monotonicity
      let f : ℝ → ℝ := fun x => a * x ^ 2 - x ^ 3
      have hcont : ContinuousOn f (Set.Icc 0 m) := by dsimp [f]; fun_prop
      have hmem : c ∈ Set.Icc (f 0) (f m) := by
        dsimp [f]; constructor <;> linarith
      rcases intermediate_value_Icc hm.le hcont hmem with ⟨x₂, ⟨hx20, hx2m⟩, hfx2⟩
      have hx2_pos : 0 < x₂ := by
        rcases lt_or_eq_of_le hx20 with h | h
        · exact h
        · exfalso; rw [← h] at hfx2; dsimp [f] at hfx2; norm_num at hfx2; linarith
      have hx2_lt : x₂ < m := by
        rcases lt_or_eq_of_le hx2m with h | h
        · exact h
        · exfalso; rw [h] at hfx2; dsimp [f] at hfx2; linarith
      refine ⟨x₂, ⟨hx2_pos, hx2_lt, by dsimp [f] at hfx2; linarith⟩, ?_⟩
      rintro x' ⟨hx'0, hx'm, hx'eq⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hinc := tusi_strict_inc_0m a 0 m x' x₂ hm (by norm_num) hcrit hx'0 hlt hx2_lt.le
        dsimp [f] at hfx2; linarith
      · have hinc := tusi_strict_inc_0m a 0 m x₂ x' hm (by norm_num) hcrit hx2_pos hgt hx'm.le
        dsimp [f] at hfx2; linarith
    · -- Unique root x₁ in (m, a) via y = x₁ - m solving y^3 + a y^2 = 4a^3/27 - c
      set d : ℝ := 4 * a ^ 3 / 27 - c
      have hd : 0 < d := by dsimp [d]; linarith
      rcases exists_unique_pos_y3_add_py2 a d ha.le hd with ⟨y₁, ⟨hy1_pos, hy1_eq⟩, hy1_uniq⟩
      have hx1_eq : (m + y₁) ^ 3 + c = a * (m + y₁) ^ 2 := by
        have hshift := (SharafTusiEq1MaxShift_true a ha).2.1 y₁
        dsimp only at hshift
        linear_combination hshift + hy1_eq - hfm
      have hx1_lt_a : m + y₁ < a := by
        by_contra hge
        have hge_a : a ≤ m + y₁ := le_of_not_gt hge
        have h1 : a * (m + y₁) ^ 2 ≤ (m + y₁) ^ 3 := by
          have : 0 ≤ (m + y₁) ^ 2 * ((m + y₁) - a) :=
            mul_nonneg (sq_nonneg (m + y₁)) (by linarith)
          linarith
        linarith
      refine ⟨m + y₁, ⟨by linarith, hx1_lt_a, hx1_eq⟩, ?_⟩
      rintro x' ⟨hx'm, _, hx'eq⟩
      have hy'eq : (x' - m) ^ 3 + a * (x' - m) ^ 2 = d := by
        have hshift := (SharafTusiEq1MaxShift_true a ha).2.1 (x' - m)
        dsimp only at hshift
        have hsub : m + (x' - m) = x' := by ring
        rw [hsub] at hshift
        dsimp [d]
        linear_combination -hshift + hfm + hx'eq
      have hy'_eq : x' - m = y₁ := hy1_uniq (x' - m) ⟨by linarith, hy'eq⟩
      linarith

/-- **sharaf-tusi-eq1-quadratic-second-root** (Hogendijk 1989 p. 72 eq. (7) & p. 78 eqs. (26)–(28)).
Given `x₁ ∈ (2a/3, a)` solving `x₁^3 + c = a x₁^2`, al-Ṭūsī's quadratic
`q^2 + q (a - x₁) = x₁ (a - x₁)` has a unique positive root `q`, and `x₂ = a - x₁ + q` is the
second positive root of `x^3 + c = a x^2` with `0 < x₂ < 2a/3`. -/
def SharafTusiEq1SecondRootQuadratic : Prop :=
  ∀ a c x₁ : ℝ, 0 < a → 0 < c → 2 * a / 3 < x₁ → x₁ < a → x₁ ^ 3 + c = a * x₁ ^ 2 →
    ∃ q : ℝ, 0 < q ∧ q ^ 2 + q * (a - x₁) = x₁ * (a - x₁) ∧
      let x₂ := a - x₁ + q
      0 < x₂ ∧ x₂ < 2 * a / 3 ∧ x₂ ^ 3 + c = a * x₂ ^ 2

theorem SharafTusiEq1SecondRootQuadratic_true : SharafTusiEq1SecondRootQuadratic := by
  intro a c x₁ ha hc hx1_lo hx1_hi hx1_eq
  set D : ℝ := (a - x₁) ^ 2 + 4 * x₁ * (a - x₁)
  have hD_pos : 0 < D := by
    dsimp [D]
    have h1 : 0 < a - x₁ := by linarith
    have h2 : 0 < x₁ := by linarith
    have h3 : 0 < 4 * x₁ * (a - x₁) := mul_pos (by linarith) h1
    have h4 : 0 ≤ (a - x₁) ^ 2 := sq_nonneg (a - x₁)
    linarith
  have hrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  set q : ℝ := (Real.sqrt D - (a - x₁)) / 2
  have hrt_gt : a - x₁ < Real.sqrt D := by
    have hnn : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
    have h1 : (a - x₁) ^ 2 < D := by
      dsimp [D]
      have : 0 < 4 * x₁ * (a - x₁) := mul_pos (by linarith) (by linarith)
      linarith
    nlinarith
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_eq : q ^ 2 + q * (a - x₁) = x₁ * (a - x₁) := by
    dsimp [q]
    have h1 : ((Real.sqrt D - (a - x₁)) / 2) ^ 2 + ((Real.sqrt D - (a - x₁)) / 2) * (a - x₁) -
        x₁ * (a - x₁) = (Real.sqrt D ^ 2 - D) / 4 := by
      dsimp [D]; ring
    linear_combination h1 + (1 / 4 : ℝ) * hrt_sq
  refine ⟨q, hq_pos, hq_eq, ?_, ?_, ?_⟩
  · linarith
  · -- Show a - x₁ + q < 2a/3, i.e., Real.sqrt D < x₁ + a/3
    have h2x1 : 0 < x₁ + a / 3 := by linarith
    have hlt_sq : D < (x₁ + a / 3) ^ 2 := by
      have hdiff2 : (x₁ + a / 3) ^ 2 - D = 4 * (3 * x₁ - 2 * a) * (3 * x₁ + a) / 9 := by
        dsimp [D]; ring
      have hpos : 0 < 4 * (3 * x₁ - 2 * a) * (3 * x₁ + a) / 9 :=
        div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by norm_num)
      linarith
    have hrt_lt : Real.sqrt D < x₁ + a / 3 := by
      have hnn : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
      nlinarith
    dsimp [q]; linarith
  · -- (a - x₁ + q)^3 - a (a - x₁ + q)^2 + c = (q + a - 2 x₁) * (q^2 + q(a - x₁) - x₁(a - x₁)) + (x₁^3 + c - a x₁^2) = 0!
    linear_combination (q + a - 2 * x₁) * hq_eq + hx1_eq

/-- **sharaf-tusi-eq2-max-and-shift** (Eq. (2): `x^3 + c = b x`, Hogendijk 1989 pp. 72, 77).
For `b > 0` and `m = √(b/3)`, `f(x) = b x - x^3` attains its strict maximum on `(0, ∞)` at `m`
with value `2 m^3` (`27 f(m)^2 = 4 b^3`), proved by the shifts
`f(m) - f(m + y) = y^2 (3 m + y)` and `f(m) - f(m - z) = z^2 (3 m - z)`. -/
def SharafTusiEq2MaxShift : Prop :=
  ∀ b : ℝ, 0 < b →
    let m := Real.sqrt (b / 3)
    let f : ℝ → ℝ := fun x => b * x - x ^ 3
    3 * m ^ 2 = b ∧
    f m = 2 * m ^ 3 ∧
    27 * (f m) ^ 2 = 4 * b ^ 3 ∧
    (∀ y : ℝ, f m - f (m + y) = y ^ 2 * (3 * m + y)) ∧
    (∀ z : ℝ, f m - f (m - z) = z ^ 2 * (3 * m - z)) ∧
    (∀ x : ℝ, 0 < x → x ≠ m → f x < f m)

theorem SharafTusiEq2MaxShift_true : SharafTusiEq2MaxShift := by
  intro b hb m f
  have hm_sq : m ^ 2 = b / 3 := Real.sq_sqrt (by linarith)
  have h3m2 : 3 * m ^ 2 = b := by linarith
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (by linarith)
  have hfm : f m = 2 * m ^ 3 := by
    dsimp [f]; linear_combination -m * h3m2
  refine ⟨h3m2, hfm, ?_, ?_, ?_, ?_⟩
  · rw [hfm]
    have h6 : 27 * (2 * m ^ 3) ^ 2 = 4 * (3 * m ^ 2) ^ 3 := by ring
    rw [h6, h3m2]
  · intro y; dsimp [f]; linear_combination y * h3m2
  · intro z; dsimp [f]; linear_combination -z * h3m2
  · intro x hx hne
    have hdiff : f m - f x = (m - x) ^ 2 * (2 * m + x) := by
      dsimp [f]; linear_combination -(m - x) * h3m2
    have hpos : 0 < f m - f x := by
      rw [hdiff]
      exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)) (by linarith)
    linarith

/-- **sharaf-tusi-eq2-root-count** (Eq. (2): `x^3 + c = b x`, Hogendijk 1989 p. 72).
Exact positive root-count classification for `b, c > 0` with `m = √(b/3)`:
(1) `c > 2 m^3` (`27 c^2 > 4 b^3`): no positive root;
(2) `c = 2 m^3`: unique positive root `x = m`;
(3) `c < 2 m^3`: unique root in `(0, m)` and unique root in `(m, √b)`. -/
def SharafTusiEq2RootCount : Prop :=
  ∀ b c : ℝ, 0 < b → 0 < c →
    let m := Real.sqrt (b / 3)
    (2 * m ^ 3 < c → ∀ x : ℝ, 0 < x → x ^ 3 + c ≠ b * x) ∧
    (c = 2 * m ^ 3 → ∃! x : ℝ, 0 < x ∧ x ^ 3 + c = b * x) ∧
    (c < 2 * m ^ 3 →
      (∃! x₂ : ℝ, 0 < x₂ ∧ x₂ < m ∧ x₂ ^ 3 + c = b * x₂) ∧
      (∃! x₁ : ℝ, m < x₁ ∧ x₁ < Real.sqrt b ∧ x₁ ^ 3 + c = b * x₁))

theorem SharafTusiEq2RootCount_true : SharafTusiEq2RootCount := by
  intro b c hb hc m
  have hmax := SharafTusiEq2MaxShift_true b hb
  rcases hmax with ⟨h3m2, hfm, _, hshift_p, _, hstrict⟩
  dsimp only at h3m2 hfm hshift_p hstrict
  have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
  have hcrit : 3 * m ^ 2 - 2 * 0 * m - b = 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hgt x hx heq
    by_cases hxm : x = m
    · rw [hxm] at heq; linarith
    · have hlt := hstrict x hx hxm; linarith
  · intro heqc
    refine ⟨m, ⟨hm, by linarith⟩, ?_⟩
    rintro x ⟨hx, hxeq⟩
    by_contra hne
    have hlt := hstrict x hx hne
    linarith
  · intro hltc
    constructor
    · let f : ℝ → ℝ := fun x => b * x - x ^ 3
      have hcont : ContinuousOn f (Set.Icc 0 m) := by dsimp [f]; fun_prop
      have hmem : c ∈ Set.Icc (f 0) (f m) := by
        dsimp [f]; constructor <;> linarith
      rcases intermediate_value_Icc hm.le hcont hmem with ⟨x₂, ⟨hx20, hx2m⟩, hfx2⟩
      have hx2_pos : 0 < x₂ := by
        rcases lt_or_eq_of_le hx20 with h | h
        · exact h
        · exfalso; rw [← h] at hfx2; dsimp [f] at hfx2; norm_num at hfx2; linarith
      have hx2_lt : x₂ < m := by
        rcases lt_or_eq_of_le hx2m with h | h
        · exact h
        · exfalso; rw [h] at hfx2; dsimp [f] at hfx2; linarith
      refine ⟨x₂, ⟨hx2_pos, hx2_lt, by dsimp [f] at hfx2; linarith⟩, ?_⟩
      rintro x' ⟨hx'0, hx'm, hx'eq⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hinc := tusi_strict_inc_0m 0 b m x' x₂ hm hb.le hcrit hx'0 hlt hx2_lt.le
        dsimp [f] at hfx2; linarith
      · have hinc := tusi_strict_inc_0m 0 b m x₂ x' hm hb.le hcrit hx2_pos hgt hx'm.le
        dsimp [f] at hfx2; linarith
    · set d : ℝ := 2 * m ^ 3 - c
      have hd : 0 < d := by dsimp [d]; linarith
      rcases exists_unique_pos_y3_add_py2 (3 * m) d (by linarith) hd with ⟨y₁, ⟨hy1_pos, hy1_eq⟩, hy1_uniq⟩
      have hx1_eq : (m + y₁) ^ 3 + c = b * (m + y₁) := by
        have hs := hshift_p y₁
        linear_combination hs + hy1_eq - hfm
      have hx1_lt_sq : m + y₁ < Real.sqrt b := by
        have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
        have hsb_nn : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
        have hprod : (m + y₁) * (b - (m + y₁) ^ 2) = c := by linear_combination -hx1_eq
        have hgt0 : 0 < b - (m + y₁) ^ 2 := by
          by_contra hle
          have hle0 : 0 ≤ (m + y₁) ^ 2 - b := by have := le_of_not_gt hle; linarith
          have hnn : 0 ≤ (m + y₁) * ((m + y₁) ^ 2 - b) := mul_nonneg (by linarith) hle0
          have hneg : (m + y₁) * ((m + y₁) ^ 2 - b) = -((m + y₁) * (b - (m + y₁) ^ 2)) := by ring
          linarith
        nlinarith
      refine ⟨m + y₁, ⟨by linarith, hx1_lt_sq, hx1_eq⟩, ?_⟩
      rintro x' ⟨hx'm, _, hx'eq⟩
      have hy'eq : (x' - m) ^ 3 + 3 * m * (x' - m) ^ 2 = d := by
        have hs := hshift_p (x' - m)
        have hsub : m + (x' - m) = x' := by ring
        rw [hsub] at hs
        dsimp [d]
        linear_combination -hs + hfm + hx'eq
      have hy'_eq : x' - m = y₁ := hy1_uniq (x' - m) ⟨by linarith, hy'eq⟩
      linarith

/-- **sharaf-tusi-eq3-max-and-shift** (Eq. (3): `x^3 + a x^2 + c = b x`, Hogendijk 1989 pp. 72, 77).
For `a, b > 0` and the unique positive root `m = (-a + √(a^2 + 3b)) / 3` of `3 m^2 + 2 a m = b`,
`f(x) = b x - a x^2 - x^3` attains its strict positive maximum at `m` with `f(m) = 2 m^3 + a m^2 > 0`,
and satisfies `f(m) - f(m + y) = y^2 (3 m + a + y)` and `f(m) - f(m - z) = z^2 (3 m + a - z)`. -/
def SharafTusiEq3MaxShift : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    let m := (Real.sqrt (a ^ 2 + 3 * b) - a) / 3
    let f : ℝ → ℝ := fun x => b * x - a * x ^ 2 - x ^ 3
    0 < m ∧ 3 * m ^ 2 + 2 * a * m = b ∧
    f m = 2 * m ^ 3 + a * m ^ 2 ∧ 0 < f m ∧
    (∀ y : ℝ, f m - f (m + y) = y ^ 2 * (3 * m + a + y)) ∧
    (∀ z : ℝ, f m - f (m - z) = z ^ 2 * (3 * m + a - z)) ∧
    (∀ x : ℝ, 0 < x → x ≠ m → f x < f m)

theorem SharafTusiEq3MaxShift_true : SharafTusiEq3MaxShift := by
  intro a b ha hb m f
  have hD : 0 < a ^ 2 + 3 * b := by nlinarith
  have hrt : Real.sqrt (a ^ 2 + 3 * b) ^ 2 = a ^ 2 + 3 * b := Real.sq_sqrt hD.le
  have hrt_gt : a < Real.sqrt (a ^ 2 + 3 * b) := by
    have hnn : 0 ≤ Real.sqrt (a ^ 2 + 3 * b) := Real.sqrt_nonneg _
    nlinarith
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hcrit : 3 * m ^ 2 + 2 * a * m = b := by
    dsimp [m]
    linear_combination (1 / 3 : ℝ) * hrt
  have hcrit' : 3 * m ^ 2 - 2 * (-a) * m - b = 0 := by linear_combination hcrit
  have hfm : f m = 2 * m ^ 3 + a * m ^ 2 := by
    dsimp [f]; linear_combination -m * hcrit
  have hfm_pos : 0 < f m := by
    rw [hfm]
    have h1 : 0 < 2 * m ^ 3 := mul_pos (by norm_num) (pow_pos hm_pos 3)
    have h2 : 0 < a * m ^ 2 := mul_pos ha (sq_pos_of_pos hm_pos)
    linarith
  refine ⟨hm_pos, hcrit, hfm, hfm_pos, ?_, ?_, ?_⟩
  · intro y
    have h := tusi_master_shift (-a) b m (m + y) hcrit'
    dsimp [f]; linear_combination h
  · intro z
    have h := tusi_master_shift (-a) b m (m - z) hcrit'
    dsimp [f]; linear_combination h
  · intro x hx hne
    have h := tusi_master_shift (-a) b m x hcrit'
    have hpos : 0 < (m - x) ^ 2 * (2 * m - (-a) + x) :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)) (by linarith)
    dsimp [f]; linarith

/-- **sharaf-tusi-eq4-max-and-shift** (Eq. (4): `x^3 + b x + c = a x^2`, Hogendijk 1989 pp. 72, 77–78).
For `a, b > 0` with `a^2 > 4 b`, the larger critical root `m = (a + √(a^2 - 3b)) / 3` satisfies
`3 m^2 + b = 2 a m`, `2 m > a`, `f(m) = m^2 (2 m - a) > 0`, and for all `x > 0` with `x ≠ m`,
`f(m) - f(x) = (m - x)^2 (2 m - a + x) > 0`, where `f(x) = a x^2 - b x - x^3`!
Moreover, if `a^2 ≤ 4 b`, then `f(x) ≤ 0` for all `x > 0` (so `x^3 + b x + c = a x^2` has NO
positive root for any `c > 0`). -/
def SharafTusiEq4MaxShift : Prop :=
  (∀ a b : ℝ, 0 < a → 0 < b → 4 * b < a ^ 2 →
    let m := (a + Real.sqrt (a ^ 2 - 3 * b)) / 3
    let f : ℝ → ℝ := fun x => a * x ^ 2 - b * x - x ^ 3
    0 < m ∧ 3 * m ^ 2 + b = 2 * a * m ∧
    a < 2 * m ∧ f m = m ^ 2 * (2 * m - a) ∧ 0 < f m ∧
    (∀ y : ℝ, f m - f (m + y) = y ^ 2 * (3 * m - a + y)) ∧
    (∀ z : ℝ, f m - f (m - z) = z ^ 2 * (3 * m - a - z)) ∧
    (∀ x : ℝ, 0 < x → x ≠ m → f x < f m)) ∧
  (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ^ 2 ≤ 4 * b →
    ∀ x : ℝ, 0 < x → x ^ 3 + b * x + c ≠ a * x ^ 2)

theorem SharafTusiEq4MaxShift_true : SharafTusiEq4MaxShift := by
  constructor
  · intro a b ha hb hdisc m f
    have hD : 0 < a ^ 2 - 3 * b := by linarith
    have hrt : Real.sqrt (a ^ 2 - 3 * b) ^ 2 = a ^ 2 - 3 * b := Real.sq_sqrt hD.le
    have hrt_gt : a / 2 < Real.sqrt (a ^ 2 - 3 * b) := by
      have hnn : 0 ≤ Real.sqrt (a ^ 2 - 3 * b) := Real.sqrt_nonneg _
      nlinarith
    have hm_pos : 0 < m := by dsimp [m]; linarith
    have h2m_gt_a : a < 2 * m := by dsimp [m]; linarith
    have hcrit : 3 * m ^ 2 + b = 2 * a * m := by
      dsimp [m]; linear_combination (1 / 3 : ℝ) * hrt
    have hcrit' : 3 * m ^ 2 - 2 * a * m - (-b) = 0 := by linear_combination hcrit
    have hfm : f m = m ^ 2 * (2 * m - a) := by
      dsimp [f]; linear_combination -m * hcrit
    have hfm_pos : 0 < f m := by
      rw [hfm]; exact mul_pos (sq_pos_of_pos hm_pos) (by linarith)
    refine ⟨hm_pos, hcrit, h2m_gt_a, hfm, hfm_pos, ?_, ?_, ?_⟩
    · intro y
      have h := tusi_master_shift a (-b) m (m + y) hcrit'
      dsimp [f]; linear_combination h
    · intro z
      have h := tusi_master_shift a (-b) m (m - z) hcrit'
      dsimp [f]; linear_combination h
    · intro x hx hne
      have h := tusi_master_shift a (-b) m x hcrit'
      have hpos : 0 < (m - x) ^ 2 * (2 * m - a + x) :=
        mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)) (by linarith)
      dsimp [f]; linarith
  · intro a b c _ _ hc hle x hx heq
    have hquad : 0 ≤ x ^ 2 - a * x + b := by
      have hsq : 4 * (x ^ 2 - a * x + b) = (2 * x - a) ^ 2 + (4 * b - a ^ 2) := by ring
      have h1 : 0 ≤ (2 * x - a) ^ 2 := sq_nonneg (2 * x - a)
      linarith
    have hmul : 0 ≤ x * (x ^ 2 - a * x + b) := mul_nonneg hx.le hquad
    have hval : x * (x ^ 2 - a * x + b) = -c := by linear_combination heq
    linarith

/-- **sharaf-tusi-eq5-max-and-shift** (Eq. (5): `x^3 + c = a x^2 + b x`, Hogendijk 1989 pp. 72, 74–77).
For `a, b > 0` and `m = (a + √(a^2 + 3b)) / 3`, we have `3 m^2 = 2 a m + b`, `a < 2 m`,
`f(m) = m^2 (2 m - a) > 0`, and for all `x > 0` with `x ≠ m`,
`f(m) - f(x) = (m - x)^2 (2 m - a + x) > 0`, where `f(x) = a x^2 + b x - x^3`. -/
def SharafTusiEq5MaxShift : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    let m := (a + Real.sqrt (a ^ 2 + 3 * b)) / 3
    let f : ℝ → ℝ := fun x => a * x ^ 2 + b * x - x ^ 3
    0 < m ∧ 3 * m ^ 2 = 2 * a * m + b ∧
    a < 2 * m ∧ f m = m ^ 2 * (2 * m - a) ∧ 0 < f m ∧
    (∀ y : ℝ, f m - f (m + y) = y ^ 2 * (3 * m - a + y)) ∧
    (∀ z : ℝ, f m - f (m - z) = z ^ 2 * (3 * m - a - z)) ∧
    (∀ x : ℝ, 0 < x → x ≠ m → f x < f m)

theorem SharafTusiEq5MaxShift_true : SharafTusiEq5MaxShift := by
  intro a b ha hb m f
  have hD : 0 < a ^ 2 + 3 * b := by nlinarith
  have hrt : Real.sqrt (a ^ 2 + 3 * b) ^ 2 = a ^ 2 + 3 * b := Real.sq_sqrt hD.le
  have hrt_gt : a < Real.sqrt (a ^ 2 + 3 * b) := by
    have hnn : 0 ≤ Real.sqrt (a ^ 2 + 3 * b) := Real.sqrt_nonneg _
    nlinarith
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have h2m_gt_a : a < 2 * m := by dsimp [m]; linarith
  have hcrit : 3 * m ^ 2 = 2 * a * m + b := by
    dsimp [m]; linear_combination (1 / 3 : ℝ) * hrt
  have hcrit' : 3 * m ^ 2 - 2 * a * m - b = 0 := by linear_combination hcrit
  have hfm : f m = m ^ 2 * (2 * m - a) := by
    dsimp [f]; linear_combination -m * hcrit'
  have hfm_pos : 0 < f m := by
    rw [hfm]; exact mul_pos (sq_pos_of_pos hm_pos) (by linarith)
  refine ⟨hm_pos, hcrit, h2m_gt_a, hfm, hfm_pos, ?_, ?_, ?_⟩
  · intro y
    have h := tusi_master_shift a b m (m + y) hcrit'
    dsimp [f]; linear_combination h
  · intro z
    have h := tusi_master_shift a b m (m - z) hcrit'
    dsimp [f]; linear_combination h
  · intro x hx hne
    have h := tusi_master_shift a b m x hcrit'
    have hpos : 0 < (m - x) ^ 2 * (2 * m - a + x) :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)) (by linarith)
    dsimp [f]; linarith

/-- **sharaf-tusi-eq5-root-count** (Eq. (5): `x^3 + c = a x^2 + b x`, Hogendijk 1989 pp. 72–76).
Complete positive root-count classification for `a, b, c > 0` with `m = (a + √(a^2 + 3b)) / 3`
and `M = m^2 (2 m - a)`:
(1) `c > M`: no positive root;
(2) `c = M`: unique positive root `x = m`;
(3) `c < M`: unique root in `(0, m)` and unique root in `(m, ∞)`. -/
def SharafTusiEq5RootCount : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    let m := (a + Real.sqrt (a ^ 2 + 3 * b)) / 3
    let M := m ^ 2 * (2 * m - a)
    (M < c → ∀ x : ℝ, 0 < x → x ^ 3 + c ≠ a * x ^ 2 + b * x) ∧
    (c = M → ∃! x : ℝ, 0 < x ∧ x ^ 3 + c = a * x ^ 2 + b * x) ∧
    (c < M →
      (∃! x₂ : ℝ, 0 < x₂ ∧ x₂ < m ∧ x₂ ^ 3 + c = a * x₂ ^ 2 + b * x₂) ∧
      (∃! x₁ : ℝ, m < x₁ ∧ x₁ ^ 3 + c = a * x₁ ^ 2 + b * x₁))

theorem SharafTusiEq5RootCount_true : SharafTusiEq5RootCount := by
  intro a b c ha hb hc m M
  have hmax := SharafTusiEq5MaxShift_true a b ha hb
  rcases hmax with ⟨hm, hcrit, h2m, hfm, _, hshift_p, _, hstrict⟩
  change 0 < m at hm
  change 3 * m ^ 2 = 2 * a * m + b at hcrit
  change a < 2 * m at h2m
  change a * m ^ 2 + b * m - m ^ 3 = M at hfm
  change ∀ y : ℝ, a * m ^ 2 + b * m - m ^ 3 - (a * (m + y) ^ 2 + b * (m + y) - (m + y) ^ 3) =
    y ^ 2 * (3 * m - a + y) at hshift_p
  change ∀ x : ℝ, 0 < x → x ≠ m → a * x ^ 2 + b * x - x ^ 3 < a * m ^ 2 + b * m - m ^ 3 at hstrict
  have hcrit' : 3 * m ^ 2 - 2 * a * m - b = 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hgt x hx heq
    by_cases hxm : x = m
    · rw [hxm] at heq; linarith
    · have hlt := hstrict x hx hxm; linarith
  · intro heqc
    refine ⟨m, ⟨hm, by linarith⟩, ?_⟩
    rintro x ⟨hx, hxeq⟩
    by_contra hne
    have hlt := hstrict x hx hne
    linarith
  · intro hltc
    constructor
    · let f : ℝ → ℝ := fun x => a * x ^ 2 + b * x - x ^ 3
      have hcont : ContinuousOn f (Set.Icc 0 m) := by dsimp [f]; fun_prop
      have hmem : c ∈ Set.Icc (f 0) (f m) := by
        dsimp [f]; constructor <;> linarith
      rcases intermediate_value_Icc hm.le hcont hmem with ⟨x₂, ⟨hx20, hx2m⟩, hfx2⟩
      have hx2_pos : 0 < x₂ := by
        rcases lt_or_eq_of_le hx20 with h | h
        · exact h
        · exfalso; rw [← h] at hfx2; dsimp [f] at hfx2; norm_num at hfx2; linarith
      have hx2_lt : x₂ < m := by
        rcases lt_or_eq_of_le hx2m with h | h
        · exact h
        · exfalso; rw [h] at hfx2; dsimp [f] at hfx2; linarith
      refine ⟨x₂, ⟨hx2_pos, hx2_lt, by dsimp [f] at hfx2; linarith⟩, ?_⟩
      rintro x' ⟨hx'0, hx'm, hx'eq⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hinc := tusi_strict_inc_0m a b m x' x₂ hm hb.le hcrit' hx'0 hlt hx2_lt.le
        dsimp [f] at hfx2; linarith
      · have hinc := tusi_strict_inc_0m a b m x₂ x' hm hb.le hcrit' hx2_pos hgt hx'm.le
        dsimp [f] at hfx2; linarith
    · set d : ℝ := M - c
      have hd : 0 < d := by dsimp [d]; linarith
      have hp : 0 ≤ 3 * m - a := by linarith
      rcases exists_unique_pos_y3_add_py2 (3 * m - a) d hp hd with ⟨y₁, ⟨hy1_pos, hy1_eq⟩, hy1_uniq⟩
      have hx1_eq : (m + y₁) ^ 3 + c = a * (m + y₁) ^ 2 + b * (m + y₁) := by
        have hs := hshift_p y₁
        linear_combination hs + hy1_eq - hfm
      refine ⟨m + y₁, ⟨by linarith, hx1_eq⟩, ?_⟩
      rintro x' ⟨hx'm, hx'eq⟩
      have hy'eq : (x' - m) ^ 3 + (3 * m - a) * (x' - m) ^ 2 = d := by
        have hs := hshift_p (x' - m)
        have hsub : m + (x' - m) = x' := by ring
        rw [hsub] at hs
        dsimp [d]
        linear_combination -hs + hfm + hx'eq
      have hy'_eq : x' - m = y₁ := hy1_uniq (x' - m) ⟨by linarith, hy'eq⟩
      linarith

/-- **sharaf-tusi-universal-reduction** (Hogendijk 1989 pp. 72–73, eqs. (6) & (9)).
Sharaf al-Dīn al-Ṭūsī's unifying architectural theorem: for ANY cubic `f(x) = A x^2 + B x - x^3`
with critical point `m > 0` (`3 m^2 - 2 A m - B = 0`), setting `p = 3 m - A` and `d = f(m) - c`:
(1) `x₁ = m + y₁` (`y₁ > 0`) solves `f(x₁) = c` iff `y₁^3 + p y₁^2 = d`;
(2) `x₂ = m - z₂` (`0 < z₂ < m`) solves `f(x₂) = c` iff `z₂^3 + d = p z₂^2` (Equation (1)!). -/
def SharafTusiUniversalReduction : Prop :=
  ∀ A B c m : ℝ, 3 * m ^ 2 - 2 * A * m - B = 0 →
    let f : ℝ → ℝ := fun x => A * x ^ 2 + B * x - x ^ 3
    let p := 3 * m - A
    let d := f m - c
    (∀ y : ℝ, f (m + y) = c ↔ y ^ 3 + p * y ^ 2 = d) ∧
    (∀ z : ℝ, f (m - z) = c ↔ z ^ 3 + d = p * z ^ 2)

theorem SharafTusiUniversalReduction_true : SharafTusiUniversalReduction := by
  intro A B c m hcrit f p d
  constructor
  · intro y
    have hs := tusi_master_shift A B m (m + y) hcrit
    constructor
    · intro h; dsimp [f, p, d] at h ⊢; linear_combination -hs - h
    · intro h; dsimp [f, p, d] at h ⊢; linear_combination -hs - h
  · intro z
    have hs := tusi_master_shift A B m (m - z) hcrit
    constructor
    · intro h; dsimp [f, p, d] at h ⊢; linear_combination hs + h
    · intro h; dsimp [f, p, d] at h ⊢; linear_combination -hs + h

/-- **sharaf-tusi-eq1-horner-shift** (Hogendijk 1989 p. 72 part D1 & §3, pp. 79–81).
Ruffini–Horner shift identity for `x^3 + c = a x^2`: setting `x = x₀ + u` yields
`u^3 + (3 x₀ - a) u^2 + (3 x₀^2 - 2 a x₀) u = a x₀^2 - x₀^3 - c`, and for `0 < c < 4 a^3 / 27`,
either `c ≤ 2 a^3 / 27` or `d = 4 a^3 / 27 - c < 2 a^3 / 27` (al-Ṭūsī's half-range reduction). -/
def SharafTusiHornerShift : Prop :=
  (∀ a c x₀ u : ℝ,
    (x₀ + u) ^ 3 + c = a * (x₀ + u) ^ 2 ↔
      u ^ 3 + (3 * x₀ - a) * u ^ 2 + (3 * x₀ ^ 2 - 2 * a * x₀) * u = a * x₀ ^ 2 - x₀ ^ 3 - c) ∧
  (∀ a c : ℝ, 0 < c → c < 4 * a ^ 3 / 27 →
    c ≤ 2 * a ^ 3 / 27 ∨ 4 * a ^ 3 / 27 - c < 2 * a ^ 3 / 27)

theorem SharafTusiHornerShift_true : SharafTusiHornerShift := by
  constructor
  · intro a c x₀ u
    constructor <;> intro h <;> linear_combination h
  · intro a c _ _
    rcases le_or_gt c (2 * a ^ 3 / 27) with hle | hgt
    · exact Or.inl hle
    · exact Or.inr (by linarith)

/-! ============================================================================
# Section 2: Gerard of Brussels — *Liber de motu* (c. 1187–1260 CE)
Catalog work: `europe-latin/gerard-of-brussels-liber-de-motu`
============================================================================ -/

/-- **gerard-brussels-prop-1-1-rotating-radius** (Book I, Prop. 1, Clagett 1956 pp. 151–154).
Any segment `[r₁, r₂]` (`0 ≤ r₁ < r₂`) of a rotating radius sweeps an annulus of area
`π (r₂^2 - r₁^2)`, so its uniform-making punctual speed (area swept divided by length) equals
`2 π · ((r₁ + r₂) / 2)`, the circumference traversed by its midpoint; for the full radius `[0, R]`,
it equals `π R = (1/2) (2 π R)`. -/
def GerardProp1_1RotatingRadius : Prop :=
  (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ < r₂ →
    (Real.pi * r₂ ^ 2 - Real.pi * r₁ ^ 2) / (r₂ - r₁) = 2 * Real.pi * ((r₁ + r₂) / 2)) ∧
  (∀ R : ℝ, 0 < R → (Real.pi * R ^ 2) / R = (1 / 2) * (2 * Real.pi * R))

theorem GerardProp1_1RotatingRadius_true : GerardProp1_1RotatingRadius := by
  constructor
  · intro r₁ r₂ _ hlt
    have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp [hne] <;> ring
  · intro R hR
    field_simp [hR.ne'] <;> ring

/-- **gerard-brussels-prop-1-2-cone-slant-height** (Book I, Prop. 2 & Cor., Clagett 1956 pp. 156–157).
A segment of a rotating slant height of a right cone between radii `r₁ > r₂ ≥ 0` (slant length
`l > 0`) sweeps a conical frustum of area `π l (r₁ + r₂)`, so its uniform-making punctual speed
equals `2 π · ((r₁ + r₂) / 2)` (its midpoint's speed). In particular, all right cones of equal
base radius `r` have the same slant-height speed `π r`, independent of slant height `l₁, l₂`. -/
def GerardProp1_2ConeSlantHeight : Prop :=
  (∀ l r₁ r₂ : ℝ, 0 < l → 0 ≤ r₂ → r₂ < r₁ →
    (Real.pi * l * (r₁ + r₂)) / l = 2 * Real.pi * ((r₁ + r₂) / 2)) ∧
  (∀ r l₁ l₂ : ℝ, 0 < r → 0 < l₁ → 0 < l₂ →
    (Real.pi * r * l₁) / l₁ = (Real.pi * r * l₂) / l₂)

theorem GerardProp1_2ConeSlantHeight_true : GerardProp1_2ConeSlantHeight := by
  constructor
  · intro l r₁ r₂ hl _ _
    field_simp [hl.ne'] <;> ring
  · intro r l₁ l₂ _ hl1 hl2
    field_simp [hl1.ne', hl2.ne'] <;> ring

/-- **gerard-brussels-prop-1-3-rotating-polygon** (Book I, Prop. 3, Clagett 1956 pp. 157–159).
When a regular square inscribed in a circle of radius `R > 0` rotates about a diagonal, its four
equal sides of length `s = R √2` each have midpoint at axial distance `R / 2`, so the total swept
surface area divided by the perimeter `4 s` equals `2 π (R / 2) = π R`. -/
def GerardProp1_3RotatingSquare : Prop :=
  ∀ R : ℝ, 0 < R →
    let s := R * Real.sqrt 2
    (4 * (Real.pi * s * R)) / (4 * s) = 2 * Real.pi * (R / 2)

theorem GerardProp1_3RotatingSquare_true : GerardProp1_3RotatingSquare := by
  intro R hR s
  have hs_pos : 0 < s := mul_pos hR (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hs_pos.ne'] <;> ring

/-- **gerard-brussels-prop-1-4-polygon-progression** (Book I, Prop. 4, Clagett 1956 pp. 160–161).
When rotated about a diagonal of a circle of radius `R > 0`, the uniform-making punctual speed
radii of the inscribed square (`d_in4 = R / 2`), inscribed regular octagon
(`d_in8 = R (1 + √2) / 4`), and circumscribed square (`d_out4 = R √2 / 2`) form an exact
arithmetic progression: `d_out4 - d_in8 = d_in8 - d_in4 = R (√2 - 1) / 4 > 0`. -/
def GerardProp1_4PolygonProgression : Prop :=
  ∀ R : ℝ, 0 < R →
    let d_in4 := R / 2
    let d_in8 := R * (1 + Real.sqrt 2) / 4
    let d_out4 := R * Real.sqrt 2 / 2
    d_out4 - d_in8 = d_in8 - d_in4 ∧
    d_in4 < d_in8 ∧ d_in8 < d_out4

theorem GerardProp1_4PolygonProgression_true : GerardProp1_4PolygonProgression := by
  intro R hR d_in4 d_in8 d_out4
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hstep : 0 < R * (Real.sqrt 2 - 1) / 4 := div_pos (mul_pos hR (by linarith)) (by norm_num)
  have h1 : d_in8 - d_in4 = R * (Real.sqrt 2 - 1) / 4 := by dsimp [d_in8, d_in4]; ring
  have h2 : d_out4 - d_in8 = R * (Real.sqrt 2 - 1) / 4 := by dsimp [d_out4, d_in8]; ring
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **gerard-brussels-prop-2-1-rotating-triangle** (Book II, Prop. 1 true lemma, Clagett 1956 pp. 162–164).
A right triangle of base `R > 0` and altitude `h > 0` (area `(1/2) R h`) rotating about the
parallel axis through the vertex sweeps a volume `(2/3) π R^2 h` (two-thirds of the cylinder),
giving uniform-making punctual speed `((2/3) π R^2 h) / ((1/2) R h) = (4/3) π R`, which is
exactly `4/3` of the rotating radius's speed `π R` (and `2/3` of the outer rim's speed `2 π R`). -/
def GerardProp2_1RotatingTriangle : Prop :=
  ∀ R h : ℝ, 0 < R → 0 < h →
    let v_tri := ((2 / 3 : ℝ) * Real.pi * R ^ 2 * h) / ((1 / 2) * R * h)
    let v_rad := (Real.pi * R ^ 2) / R
    v_tri = (4 / 3) * v_rad ∧ v_tri = (2 / 3) * (2 * Real.pi * R)

theorem GerardProp2_1RotatingTriangle_true : GerardProp2_1RotatingTriangle := by
  intro R h hR hh v_tri v_rad
  constructor
  · dsimp [v_tri, v_rad]; field_simp [hR.ne', hh.ne'] <;> ring
  · dsimp [v_tri]; field_simp [hR.ne', hh.ne'] <;> ring

/-- **gerard-brussels-prop-2-1-circle-ratio-false** (Book II, Prop. 1, Clagett 1956 pp. 163–164;
**settled false**).
Gerard erroneously claimed that a circle of radius `R` rotating about a diameter (sweeping a
sphere of volume `(4/3) π R^3` from area `π R^2`, hence UMPS distance `(4/3) R`) has UMPS equal
to `4/3` the UMPS of its rotating radius (`π R`). As Clagett (1956, p. 164) proves, the true
ratio is `4 / (3 π) ≠ 4 / 3`. -/
def GerardProp2_1CircleRatio : Prop :=
  ∀ R : ℝ, 0 < R →
    let v_circ := ((4 / 3 : ℝ) * Real.pi * R ^ 3) / (Real.pi * R ^ 2)
    let v_rad := (Real.pi * R ^ 2) / R
    v_circ / v_rad = 4 / 3

theorem GerardProp2_1CircleRatio_false : ¬ GerardProp2_1CircleRatio := by
  intro h
  have h1 := h 1 (by norm_num)
  dsimp only at h1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsimp : (((4 / 3 : ℝ) * Real.pi * 1 ^ 3) / (Real.pi * 1 ^ 2)) / ((Real.pi * 1 ^ 2) / 1) =
      4 / (3 * Real.pi) := by
    field_simp [hpi] <;> ring
  rw [hsimp] at h1
  have hpi_eq : Real.pi = 1 := by
    have hmul : (4 : ℝ) = (4 / 3 : ℝ) * (3 * Real.pi) :=
      (div_eq_iff (show (3 : ℝ) * Real.pi ≠ 0 by positivity)).mp h1
    have hsimp2 : (4 / 3 : ℝ) * (3 * Real.pi) = 4 * Real.pi := by ring
    linarith
  linarith [Real.pi_gt_three]

/-- **gerard-brussels-prop-2-1-cor-area-speed-sq** (Book II, Prop. 1 Cor. & Prop. 3, Clagett 1956
pp. 164–167; Bradwardine Theorem 4).
For any two circles of radii `R₁, R₂ > 0` (or similar figures with scale ratio `R₁ / R₂`), the
ratio of their areas equals the square of the ratio of their uniform-making punctual speeds. -/
def GerardProp2_3AreaSpeedSq : Prop :=
  ∀ R₁ R₂ c : ℝ, 0 < R₁ → 0 < R₂ → 0 < c →
    (Real.pi * R₁ ^ 2) / (Real.pi * R₂ ^ 2) = ((c * R₁) / (c * R₂)) ^ 2

theorem GerardProp2_3AreaSpeedSq_true : GerardProp2_3AreaSpeedSq := by
  intro R₁ R₂ c _ hR2 hc
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hR2.ne', hc.ne'] <;> ring

/-- **gerard-brussels-prop-3-1-volume-speed-cube** (Book III, Props. 1–2, Clagett 1956 pp. 172–173;
Bradwardine Theorem 6).
For any two similar rotating solids (cylinders, cones, or spheres) of linear scale `R₁, R₂ > 0`,
the ratio of their volumes equals the cube of the ratio of their uniform-making punctual speeds. -/
def GerardProp3_2VolumeSpeedCube : Prop :=
  ∀ R₁ R₂ c : ℝ, 0 < R₁ → 0 < R₂ → 0 < c →
    (((4 / 3 : ℝ) * Real.pi * R₁ ^ 3) / ((4 / 3 : ℝ) * Real.pi * R₂ ^ 3)) =
      ((c * R₁) / (c * R₂)) ^ 3

theorem GerardProp3_2VolumeSpeedCube_true : GerardProp3_2VolumeSpeedCube := by
  intro R₁ R₂ c _ hR2 hc
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, hR2.ne', hc.ne'] <;> ring

/-- **gerard-brussels-disk-and-sphere-mean-speed** (Clagett 1956, pp. 163–164).
(1) Rotating disk mean speed `(2/3) ω R`: partitioning the unit disk into `n ≥ 1` equal-width
concentric annuli of area fraction `(2k + 1) / n^2` yields exact lower and upper area-weighted
mean speed ratios `L_n = 2/3 - (3n + 1)/(6n^2) < 2/3 < 2/3 + (3n - 1)/(6n^2) = U_n` with
`U_n - L_n = 1/n`, uniquely pinning `2/3`.
(2) Rotating circle sweeping a sphere: the true UMPS-to-radius-UMPS ratio is `4 / (3 π)`. -/
def GerardDiskAndSphereMeanSpeed : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    let L := ∑ k ∈ Finset.range n, ((k : ℝ) / n) * ((2 * (k : ℝ) + 1) / (n : ℝ) ^ 2)
    let U := ∑ k ∈ Finset.range n, (((k : ℝ) + 1) / n) * ((2 * (k : ℝ) + 1) / (n : ℝ) ^ 2)
    L = 2 / 3 - (3 * (n : ℝ) + 1) / (6 * (n : ℝ) ^ 2) ∧
    U = 2 / 3 + (3 * (n : ℝ) - 1) / (6 * (n : ℝ) ^ 2) ∧
    L < 2 / 3 ∧ (2 / 3 : ℝ) < U ∧ U - L = 1 / n) ∧
  (∀ R : ℝ, 0 < R →
    (((4 / 3 : ℝ) * Real.pi * R ^ 3) / (Real.pi * R ^ 2)) / ((Real.pi * R ^ 2) / R) =
      4 / (3 * Real.pi))

private lemma sum_range_2k2_add_k_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) * (2 * (k : ℝ) + 1) =
      (n : ℝ) * ((n : ℝ) - 1) * (4 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_kp1_2k1_real (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) =
      (n : ℝ) * ((n : ℝ) + 1) * (4 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_div_const_9 (n : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    ∑ k ∈ Finset.range n, (f k / c) = (∑ k ∈ Finset.range n, f k) / c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, add_div]

theorem GerardDiskAndSphereMeanSpeed_true : GerardDiskAndSphereMeanSpeed := by
  constructor
  · intro n hn L U
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hL : L = 2 / 3 - (3 * (n : ℝ) + 1) / (6 * (n : ℝ) ^ 2) := by
      dsimp [L]
      have hrewrite :
          ∑ k ∈ Finset.range n, ((k : ℝ) / n) * ((2 * (k : ℝ) + 1) / (n : ℝ) ^ 2) =
            ∑ k ∈ Finset.range n, ((k : ℝ) * (2 * (k : ℝ) + 1)) / (n : ℝ) ^ 3 :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hrewrite, sum_range_div_const_9, sum_range_2k2_add_k_real]
      field_simp [hn_pos.ne'] <;> ring
    have hU : U = 2 / 3 + (3 * (n : ℝ) - 1) / (6 * (n : ℝ) ^ 2) := by
      dsimp [U]
      have hrewrite :
          ∑ k ∈ Finset.range n, (((k : ℝ) + 1) / n) * ((2 * (k : ℝ) + 1) / (n : ℝ) ^ 2) =
            ∑ k ∈ Finset.range n, (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) / (n : ℝ) ^ 3 :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hrewrite, sum_range_div_const_9, sum_range_kp1_2k1_real]
      field_simp [hn_pos.ne'] <;> ring
    refine ⟨hL, hU, ?_, ?_, ?_⟩
    · rw [hL]
      have hpos : 0 < (3 * (n : ℝ) + 1) / (6 * (n : ℝ) ^ 2) := by positivity
      linarith
    · rw [hU]
      have hpos : 0 < (3 * (n : ℝ) - 1) / (6 * (n : ℝ) ^ 2) := div_pos (by linarith) (by positivity)
      linarith
    · rw [hL, hU]
      field_simp [hn_pos.ne'] <;> ring
  · intro R hR
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hR.ne', hpi] <;> ring

/-! ============================================================================
# Section 3: Abū Ḥāmid al-Ṣāghānī — *Projecting the Sphere* & *Heptagon* (`SA`)
Catalog work: `islamic-classical/al-saghani-trisection-heptagon`
============================================================================ -/

/-- **al-saghani-projection-stereographic-circle** (Lorch 1987, p. 237).
Stereographic projection from the south pole `(0, 0, -1)` onto the equatorial plane `z = 0`,
mapping `(x, y, z)` on `x^2 + y^2 + z^2 = 1` (`z ≠ -1`) to `(X, Y) = (x/(1+z), y/(1+z))`, sends
every circle cut by a plane `a x + c z = d` (`c ≠ d`) to a circle in the plane:
`(d + c) (X^2 + Y^2) - 2 a X + (d - c) = 0`. -/
def AlSaghaniStereographicCircle : Prop :=
  ∀ a c d x y z : ℝ,
    x ^ 2 + y ^ 2 + z ^ 2 = 1 →
    a * x + c * z = d →
    z + 1 ≠ 0 →
    let X := x / (1 + z)
    let Y := y / (1 + z)
    (d + c) * (X ^ 2 + Y ^ 2) - 2 * a * X + (d - c) = 0

theorem AlSaghaniStereographicCircle_true : AlSaghaniStereographicCircle := by
  intro a c d x y z hsph hpl hz X Y
  have h1z : 1 + z ≠ 0 := by intro h; apply hz; linarith
  dsimp [X, Y]
  have hnum : (d + c) * (x ^ 2 + y ^ 2) - 2 * a * x * (1 + z) + (d - c) * (1 + z) ^ 2 = 0 := by
    linear_combination (d + c) * hsph - 2 * (1 + z) * hpl
  have hrewrite :
      (d + c) * ((x / (1 + z)) ^ 2 + (y / (1 + z)) ^ 2) - 2 * a * (x / (1 + z)) + (d - c) =
        ((d + c) * (x ^ 2 + y ^ 2) - 2 * a * x * (1 + z) + (d - c) * (1 + z) ^ 2) / (1 + z) ^ 2 := by
    field_simp [h1z] <;> ring
  rw [hrewrite, hnum, zero_div]

/-- **al-saghani-projection-conic-equation** (Lorch 1987, pp. 238–243).
Al-Ṣāghānī's general axial projection from an eccentric pole `(0, 0, -p)` (`p > 0`) onto `z = 0`
maps any point `(x, y, z)` on the unit sphere `x^2 + y^2 + z^2 = 1` lying in the tilted plane
`a x + c z = d` (`z + p ≠ 0`) to `(X, Y) = (p x / (z + p), p y / (z + p))`, which satisfies the
exact conic equation
`(d + c p)^2 (X^2 + Y^2 + p^2) - 2 p^2 (d + c p) (a X + c p) + (p^2 - 1) (a X + c p)^2 = 0`. -/
def AlSaghaniEccentricProjectionConic : Prop :=
  ∀ p a c d x y z : ℝ,
    x ^ 2 + y ^ 2 + z ^ 2 = 1 →
    a * x + c * z = d →
    z + p ≠ 0 →
    let X := p * x / (z + p)
    let Y := p * y / (z + p)
    (d + c * p) ^ 2 * (X ^ 2 + Y ^ 2 + p ^ 2) -
      2 * p ^ 2 * (d + c * p) * (a * X + c * p) +
      (p ^ 2 - 1) * (a * X + c * p) ^ 2 = 0

theorem AlSaghaniEccentricProjectionConic_true : AlSaghaniEccentricProjectionConic := by
  intro p a c d x y z hsph hpl hzp X Y
  dsimp [X, Y]
  have hax : a * (p * x) + c * p * (z + p) = p * (d + c * p) := by
    linear_combination p * hpl
  have h1 : a * (p * x / (z + p)) + c * p = p * (d + c * p) / (z + p) := by
    rw [eq_div_iff hzp]
    have hmul : (a * (p * x / (z + p)) + c * p) * (z + p) = a * (p * x) + c * p * (z + p) := by
      field_simp [hzp] <;> ring
    rw [hmul, hax]
  rw [h1]
  have h2 :
      (d + c * p) ^ 2 * ((p * x / (z + p)) ^ 2 + (p * y / (z + p)) ^ 2 + p ^ 2) -
        2 * p ^ 2 * (d + c * p) * (p * (d + c * p) / (z + p)) +
        (p ^ 2 - 1) * (p * (d + c * p) / (z + p)) ^ 2 =
      (p ^ 2 * (d + c * p) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 - 1)) / (z + p) ^ 2 := by
    field_simp [hzp] <;> ring
  rw [h2]
  have hzero : x ^ 2 + y ^ 2 + z ^ 2 - 1 = 0 := by linarith
  rw [hzero]; ring

/-- **al-saghani-projection-inside-outside-axes** (Section 1 lemma, Lorch 1987 p. 238).
In al-Ṣāghānī's projected conic `A X^2 + B Y^2 + ... = 0` with `A = (d + c p)^2 + (p^2 - 1) a^2`
and `B = (d + c p)^2` (`a ≠ 0`, `d + c p ≠ 0`, `p > 0`):
(1) `p = 1` (pole on sphere): `A = B` (circle);
(2) `p > 1` (pole outside sphere): `A > B > 0` (ellipse with north-south diameter shorter than
east-west diameter);
(3) `0 < p < 1` (pole inside sphere) with `A > 0`: `0 < A < B` (ellipse with north-south diameter
longer than east-west diameter). -/
def AlSaghaniAxisRatioInversion : Prop :=
  ∀ p a c d : ℝ, 0 < p → a ≠ 0 → d + c * p ≠ 0 →
    let A := (d + c * p) ^ 2 + (p ^ 2 - 1) * a ^ 2
    let B := (d + c * p) ^ 2
    (p = 1 → A = B) ∧
    (1 < p → 0 < B ∧ B < A) ∧
    (p < 1 → 0 < A → A < B)

theorem AlSaghaniAxisRatioInversion_true : AlSaghaniAxisRatioInversion := by
  intro p a c d hp ha hdcp A B
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hB : 0 < B := sq_pos_of_ne_zero hdcp
  refine ⟨fun hp1 => by dsimp [A, B]; rw [hp1]; ring, ?_, ?_⟩
  · intro hpgt1
    have hdiff : 0 < (p ^ 2 - 1) * a ^ 2 := mul_pos (by nlinarith) ha2
    exact ⟨hB, by dsimp [A, B]; linarith⟩
  · intro hplt1 _
    have hdiff : 0 < (1 - p ^ 2) * a ^ 2 := mul_pos (by nlinarith) ha2
    have hneg : (p ^ 2 - 1) * a ^ 2 = -((1 - p ^ 2) * a ^ 2) := by ring
    dsimp [A, B]; linarith

/-- **al-saghani-projection-parabola-criterion** (Sections 3–4, Lorch 1987 pp. 242–243).
For an interior axial pole `0 < p < 1` and tilted circle `a x + c z = d` (`a^2 + c^2 = 1`, `a > 0`),
the coefficient `A = (d + c p)^2 + (p^2 - 1) a^2` vanishes (yielding a parabola) iff
`(d + c p)^2 = (1 - p^2) a^2`, and when `A = 0` the projected conic simplifies to the exact
parabolic form `(d + c p)^2 Y^2 = 2 a (d + c p) X + C_0`. -/
def AlSaghaniParabolaCriterion : Prop :=
  ∀ p a c d X Y : ℝ,
    (d + c * p) ^ 2 + (p ^ 2 - 1) * a ^ 2 = 0 →
    (d + c * p) ^ 2 * (X ^ 2 + Y ^ 2 + p ^ 2) -
      2 * p ^ 2 * (d + c * p) * (a * X + c * p) +
      (p ^ 2 - 1) * (a * X + c * p) ^ 2 = 0 →
    (d + c * p) ^ 2 * Y ^ 2 =
      2 * a * (p ^ 2 * (d + c * p) - (p ^ 2 - 1) * c * p) * X +
        (2 * p ^ 2 * (d + c * p) * c * p - (d + c * p) ^ 2 * p ^ 2 - (p ^ 2 - 1) * (c * p) ^ 2)

theorem AlSaghaniParabolaCriterion_true : AlSaghaniParabolaCriterion := by
  intro p a c d X Y hA hconic
  linear_combination hconic - X ^ 2 * hA

/-- **al-saghani-projection-parallels-equator** (Section 2, Lorch 1987 p. 242, Fig. 5).
Every parallel circle `z = z₀` (`-1 < z₀ < 1`) on the unit sphere projected from `(0, 0, -p)`
(`z₀ + p ≠ 0`) maps to a concentric circle `X^2 + Y^2 = p^2 (1 - z₀^2) / (z₀ + p)^2`, and every
meridian plane `u x = v y` projects to the straight line `u X = v Y`. -/
def AlSaghaniParallelsAndMeridians : Prop :=
  ∀ p z₀ x y u v : ℝ,
    x ^ 2 + y ^ 2 + z₀ ^ 2 = 1 →
    z₀ + p ≠ 0 →
    let X := p * x / (z₀ + p)
    let Y := p * y / (z₀ + p)
    X ^ 2 + Y ^ 2 = p ^ 2 * (1 - z₀ ^ 2) / (z₀ + p) ^ 2 ∧
    (u * x = v * y → u * X = v * Y)

theorem AlSaghaniParallelsAndMeridians_true : AlSaghaniParallelsAndMeridians := by
  intro p z₀ x y u v hsph hzp X Y
  constructor
  · dsimp [X, Y]
    have hxy : x ^ 2 + y ^ 2 = 1 - z₀ ^ 2 := by linarith
    have h1 : (p * x / (z₀ + p)) ^ 2 + (p * y / (z₀ + p)) ^ 2 =
        p ^ 2 * (x ^ 2 + y ^ 2) / (z₀ + p) ^ 2 := by
      field_simp [hzp] <;> ring
    rw [h1, hxy]
  · intro hmer
    dsimp [X, Y]
    have h1 : u * (p * x / (z₀ + p)) = p * (u * x) / (z₀ + p) := by field_simp [hzp] <;> ring
    have h2 : v * (p * y / (z₀ + p)) = p * (v * y) / (z₀ + p) := by field_simp [hzp] <;> ring
    rw [h1, h2, hmer]

/-- **al-saghani-projection-pointwise-conic** (Section 10, Lorch 1987 p. 241, Fig. 4).
Given the latus transversum `2a > 0` and one ordinate `y₀ > 0` at abscissa `x₀ ∈ (0, 2a)`,
al-Ṣāghānī computes the latus rectum `L = 2 a y₀^2 / (x₀ (2a - x₀))` and constructs arbitrary
ellipse points `(x, y)` via the semicircle mean-proportional relation
`y^2 = (L / (2a)) * x * (2a - x)`, recovering `y₀^2` at `x = x₀` and satisfying the canonical
ellipse equation `((x - a)/a)^2 + y^2 / b^2 = 1` with `b^2 = a L / 2`. -/
def AlSaghaniPointwiseConic : Prop :=
  ∀ a x₀ y₀ x y : ℝ, 0 < a → 0 < x₀ → x₀ < 2 * a → 0 < y₀ →
    let L := 2 * a * y₀ ^ 2 / (x₀ * (2 * a - x₀))
    let b2 := a * L / 2
    0 < L ∧ 0 < b2 ∧
    (L / (2 * a)) * x₀ * (2 * a - x₀) = y₀ ^ 2 ∧
    (y ^ 2 = (L / (2 * a)) * x * (2 * a - x) ↔ ((x - a) / a) ^ 2 + y ^ 2 / b2 = 1)

theorem AlSaghaniPointwiseConic_true : AlSaghaniPointwiseConic := by
  intro a x₀ y₀ x y ha hx0 hx0lt hy0 L b2
  have hden : 0 < x₀ * (2 * a - x₀) := mul_pos hx0 (by linarith)
  have hL : 0 < L := div_pos (mul_pos (by linarith) (sq_pos_of_pos hy0)) hden
  have hb2 : 0 < b2 := div_pos (mul_pos ha hL) (by norm_num)
  refine ⟨hL, hb2, ?_, ?_⟩
  · dsimp [L]; field_simp [ha.ne', hden.ne'] <;> ring
  · dsimp [b2]
    constructor
    · intro hy2
      rw [hy2]; field_simp [ha.ne', hL.ne'] <;> ring
    · intro hell
      have h1 : y ^ 2 / (a * L / 2) = 1 - ((x - a) / a) ^ 2 := by linarith
      rw [div_eq_iff hb2.ne'] at h1
      rw [h1]
      field_simp [ha.ne'] <;> ring

/-- **al-saghani-heptagon-three-hyperbolas** (`SA`, Hogendijk 1984 §4.3.1, pp. 222–223 & n. 5).
In al-Ṣāghānī's regular heptagon construction on a square of side `a > 0`, intersecting his two
hyperbolas `(x - a)(y + x - a) = a^2` and `x (a - y) = a^2` (`x > a`) forces `x` to satisfy the
regular heptagon cubic `x^3 - a x^2 - 2 a^2 x + a^3 = 0`, and a solution with `x > a` exists
(`x = 2 a cos(π/7)`, `y = a (1 - 1 / (2 cos(π/7)))`). -/
def AlSaghaniHeptagonHyperbolas : Prop :=
  ∀ a : ℝ, 0 < a →
    (∀ x y : ℝ, a < x → (x - a) * (y + x - a) = a ^ 2 → x * (a - y) = a ^ 2 →
      x ^ 3 - a * x ^ 2 - 2 * a ^ 2 * x + a ^ 3 = 0) ∧
    (∃ x y : ℝ, a < x ∧ (x - a) * (y + x - a) = a ^ 2 ∧ x * (a - y) = a ^ 2)

theorem AlSaghaniHeptagonHyperbolas_true : AlSaghaniHeptagonHyperbolas := by
  intro a ha
  constructor
  · intro x y hxa hh1 hh2
    linear_combination x * hh1 + (x - a) * hh2
  · set u : ℝ := 2 * Real.cos (Real.pi / 7)
    have hcub : u ^ 3 - u ^ 2 - 2 * u + 1 = 0 := heptagon_cos_cubic_9
    have hu1 : 1 < u := heptagon_u_gt_one_9
    have hu_pos : 0 < u := by linarith
    refine ⟨a * u, a * (1 - 1 / u), ?_, ?_, ?_⟩
    · have : a * 1 < a * u := mul_lt_mul_of_pos_left hu1 ha
      linarith
    · have h1 : (a * u - a) * (a * (1 - 1 / u) + a * u - a) =
          a ^ 2 * (u - 1) * (u ^ 2 - 1) / u := by
        field_simp [hu_pos.ne'] <;> ring
      rw [h1, div_eq_iff hu_pos.ne']
      linear_combination a ^ 2 * hcub
    · field_simp [hu_pos.ne'] <;> ring

/-! ============================================================================
# Section 4: Serenus of Antinoöpolis — *De sectione cylindri* (c. 250–350 CE)
Catalog work: `greek-byzantine/serenus-section-of-cylinder`
============================================================================ -/

/-- **serenus-cylinder-oblique-ellipse** (Props. IX, XVI–XIX, Heiberg 1896 pp. 28–56).
Cutting the right circular cylinder `x^2 + y^2 = r^2` (`r > 0`) by an oblique plane through the
origin inclined at angle `α` (`0 < cos α < 1`), with in-plane abscissa `u = x / cos α` along the
major axis, produces an exact ellipse `u^2 / a^2 + y^2 / b^2 = 1` with semi-axes `a = r / cos α > b = r`,
latus rectum `L = 2 b^2 / a = 2 r cos α`, and Apollonius's symptoma `y^2 = (L / (2a)) (a + u) (a - u)`. -/
def SerenusCylinderObliqueEllipse : Prop :=
  ∀ r c x y : ℝ, 0 < r → 0 < c → c < 1 → x ^ 2 + y ^ 2 = r ^ 2 →
    let a := r / c
    let b := r
    let L := 2 * b ^ 2 / a
    let u := x / c
    b < a ∧
    u ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = 1 ∧
    y ^ 2 = (L / (2 * a)) * (a + u) * (a - u)

theorem SerenusCylinderObliqueEllipse_true : SerenusCylinderObliqueEllipse := by
  intro r c x y hr hc hc1 hcyl a b L u
  have ha_pos : 0 < a := div_pos hr hc
  refine ⟨?_, ?_, ?_⟩
  · have hsub : a - b = r * (1 - c) / c := by dsimp [a, b]; field_simp [hc.ne'] <;> ring
    have hpos : 0 < r * (1 - c) / c := div_pos (mul_pos hr (by linarith)) hc
    linarith
  · dsimp [a, b, u]
    have h1 : (x / c) ^ 2 / (r / c) ^ 2 + y ^ 2 / r ^ 2 = (x ^ 2 + y ^ 2) / r ^ 2 := by
      field_simp [hc.ne', hr.ne'] <;> ring
    rw [h1, hcyl]; field_simp [hr.ne'] <;> ring
  · dsimp [a, b, L, u]
    have h1 : (2 * r ^ 2 / (r / c) / (2 * (r / c))) * (r / c + x / c) * (r / c - x / c) =
        r ^ 2 - x ^ 2 := by
      field_simp [hc.ne', hr.ne'] <;> ring
    rw [h1]; linarith

/-- **serenus-cylinder-conjugate-diameters** (Props. XVII–XVIII, Heiberg 1896 pp. 48–56).
For any ellipse `u^2 / a^2 + y^2 / b^2 = 1` (`a, b > 0`) and any angle `θ`, the conjugate
semi-diameters `v₁ = (a cos θ, b sin θ)` and `v₂ = (-a sin θ, b cos θ)` satisfy:
(1) for `(u, y) = ξ v₁ + η v₂`, `u^2 / a^2 + y^2 / b^2 = ξ^2 + η^2` (Apollonius I.15 symptoma
`η^2 = (1 + ξ)(1 - ξ)` along conjugate diameters),
(2) `|v₁|^2 + |v₂|^2 = a^2 + b^2` (Apollonius VII.12), and
(3) parallelogram area `v₁.1 * v₂.2 - v₁.2 * v₂.1 = a * b` (Apollonius VII.31). -/
def SerenusCylinderConjugateDiameters : Prop :=
  ∀ a b θ ξ η : ℝ, 0 < a → 0 < b →
    let v1x := a * Real.cos θ
    let v1y := b * Real.sin θ
    let v2x := -(a * Real.sin θ)
    let v2y := b * Real.cos θ
    let u := ξ * v1x + η * v2x
    let y := ξ * v1y + η * v2y
    u ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = ξ ^ 2 + η ^ 2 ∧
    (v1x ^ 2 + v1y ^ 2) + (v2x ^ 2 + v2y ^ 2) = a ^ 2 + b ^ 2 ∧
    v1x * v2y - v1y * v2x = a * b

theorem SerenusCylinderConjugateDiameters_true : SerenusCylinderConjugateDiameters := by
  intro a b θ ξ η ha hb v1x v1y v2x v2y u y
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_⟩
  · dsimp [u, y, v1x, v1y, v2x, v2y]
    have h1 : (ξ * (a * Real.cos θ) + η * -(a * Real.sin θ)) ^ 2 / a ^ 2 +
        (ξ * (b * Real.sin θ) + η * (b * Real.cos θ)) ^ 2 / b ^ 2 =
        (ξ ^ 2 + η ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      field_simp [ha.ne', hb.ne'] <;> ring
    rw [h1, hsc]; ring
  · dsimp [v1x, v1y, v2x, v2y]
    linear_combination (a ^ 2 + b ^ 2) * hsc
  · dsimp [v1x, v1y, v2x, v2y]
    linear_combination a * b * hsc

/-- **serenus-cylinder-parallel-sections** (Props. V & XIV, Heiberg 1896 pp. 18–20, 42–44).
Any two parallel planes `z = x tan α + z₁` and `z = x tan α + z₂` cut a right circular cylinder
`x^2 + y^2 = r^2` in congruent ellipses with identical semi-axes `(r / cos α, r)`, independent
of the axial translation `z₁, z₂`. -/
def SerenusCylinderParallelSections : Prop :=
  ∀ r c z₁ z₂ x y : ℝ, 0 < r → 0 < c → x ^ 2 + y ^ 2 = r ^ 2 →
    let a := r / c
    let u := x / c
    (u ^ 2 / a ^ 2 + y ^ 2 / r ^ 2 = 1) ∧
    ((z₁ + (x * Real.sqrt (1 - c ^ 2) / c)) - z₁ = (z₂ + (x * Real.sqrt (1 - c ^ 2) / c)) - z₂)

theorem SerenusCylinderParallelSections_true : SerenusCylinderParallelSections := by
  intro r c z₁ z₂ x y hr hc hcyl a u
  refine ⟨?_, by ring⟩
  dsimp [a, u]
  have h1 : (x / c) ^ 2 / (r / c) ^ 2 + y ^ 2 / r ^ 2 = (x ^ 2 + y ^ 2) / r ^ 2 := by
    field_simp [hc.ne', hr.ne'] <;> ring
  rw [h1, hcyl]; field_simp [hr.ne'] <;> ring

/-- **serenus-cylinder-cone-same-ellipse** (Props. XXI–XXII, Heiberg 1896 pp. 62–68).
Every ellipse `u^2 / a^2 + y^2 / b^2 = 1` with semi-axes `a > b > 0` (arising from any cone) is
realized as an exact oblique section of a right circular cylinder of radius `r = b` cut at
inclination `cos α = b / a ∈ (0, 1)`. -/
def SerenusCylinderRealizesEveryEllipse : Prop :=
  ∀ a b : ℝ, 0 < b → b < a →
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ c < 1 ∧ r / c = a ∧ r = b ∧
      ∀ u y : ℝ, (u ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = 1 ↔ (c * u) ^ 2 + y ^ 2 = r ^ 2)

theorem SerenusCylinderRealizesEveryEllipse_true : SerenusCylinderRealizesEveryEllipse := by
  intro a b hb hba
  have ha : 0 < a := lt_trans hb hba
  refine ⟨b, b / a, hb, div_pos hb ha, ?_, ?_, rfl, ?_⟩
  · have hsub : 1 - b / a = (a - b) / a := by field_simp [ha.ne'] <;> ring
    have hpos : 0 < (a - b) / a := div_pos (by linarith) ha
    linarith
  · field_simp [hb.ne', ha.ne'] <;> ring
  · intro u y
    have h1 : u ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = ((b / a * u) ^ 2 + y ^ 2) / b ^ 2 := by
      field_simp [ha.ne', hb.ne'] <;> ring
    rw [h1, div_eq_iff (pow_ne_zero 2 hb.ne')]
    constructor <;> intro h <;> linarith

/-- **serenus-cylinder-similar-ellipses** (Prop. XXIV, Heiberg 1896 pp. 70–74).
Two planes cutting right circular cylinders of radii `r₁, r₂ > 0` at equal inclinations
(`cos α = c ∈ (0, 1)`) produce similar ellipses with identical axis ratio `a₁ / b₁ = a₂ / b₂ = 1 / c`. -/
def SerenusCylinderSimilarEllipses : Prop :=
  ∀ r₁ r₂ c : ℝ, 0 < r₁ → 0 < r₂ → 0 < c → c < 1 →
    (r₁ / c) / r₁ = (r₂ / c) / r₂ ∧ (r₁ / c) / r₁ = 1 / c

theorem SerenusCylinderSimilarEllipses_true : SerenusCylinderSimilarEllipses := by
  intro r₁ r₂ c hr1 hr2 hc _
  constructor
  · field_simp [hr1.ne', hr2.ne', hc.ne'] <;> ring
  · field_simp [hr1.ne', hc.ne'] <;> ring

/-! ============================================================================
# Section 5: Serenus of Antinoöpolis — *De sectione coni* (c. 250–350 CE)
Catalog work: `greek-byzantine/serenus-section-of-cone`
============================================================================ -/

/-- **serenus-cone-prop5-axial-maximum** (Prop. V, Heiberg 1896 p. 128).
For a right circular cone of base radius `r > 0` and axis height `h ≥ r`, every plane section
through the vertex cutting a base chord at distance `d ∈ [0, r]` from the center yields a
triangle of squared area `T(d)^2 = (r^2 - d^2)(h^2 + d^2) ≤ r^2 h^2 = T(0)^2`, with equality
if and only if `d = 0` (the axial triangle is strictly maximal). -/
def SerenusConeProp5AxialMaximum : Prop :=
  ∀ r h d : ℝ, 0 < r → r ≤ h → 0 ≤ d → d ≤ r →
    (r ^ 2 - d ^ 2) * (h ^ 2 + d ^ 2) ≤ r ^ 2 * h ^ 2 ∧
    ((r ^ 2 - d ^ 2) * (h ^ 2 + d ^ 2) = r ^ 2 * h ^ 2 ↔ d = 0)

theorem SerenusConeProp5AxialMaximum_true : SerenusConeProp5AxialMaximum := by
  intro r h d hr hrh hd _
  have hdiff : r ^ 2 * h ^ 2 - (r ^ 2 - d ^ 2) * (h ^ 2 + d ^ 2) =
      d ^ 2 * ((h ^ 2 - r ^ 2) + d ^ 2) := by ring
  have hhr : 0 ≤ h ^ 2 - r ^ 2 := by nlinarith
  have hnn : 0 ≤ d ^ 2 * ((h ^ 2 - r ^ 2) + d ^ 2) :=
    mul_nonneg (sq_nonneg d) (by linarith [sq_nonneg d])
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have h0 : d ^ 2 * ((h ^ 2 - r ^ 2) + d ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hd2 | hsum
    · exact sq_eq_zero_iff.mp hd2
    · have hd2 : d ^ 2 = 0 := by linarith [sq_nonneg d]
      exact sq_eq_zero_iff.mp hd2
  · intro hd0; rw [hd0]; ring

/-- **serenus-cone-prop10-12-equal-axial** (Props. X & XII, Heiberg 1896 pp. 140–144).
In a right circular cone of radius `r > 0` and height `h > 0`, an off-axis triangular section
(`0 < d < r`) has area equal to the axial triangle (`(r^2 - d^2)(h^2 + d^2) = r^2 h^2`) if and
only if `d^2 = r^2 - h^2` — which is possible if and only if `h < r`. -/
def SerenusConeProp10EqualAxial : Prop :=
  ∀ r h : ℝ, 0 < r → 0 < h →
    (∀ d : ℝ, 0 < d → d < r →
      ((r ^ 2 - d ^ 2) * (h ^ 2 + d ^ 2) = r ^ 2 * h ^ 2 ↔ d ^ 2 = r ^ 2 - h ^ 2)) ∧
    ((∃ d : ℝ, 0 < d ∧ d < r ∧ (r ^ 2 - d ^ 2) * (h ^ 2 + d ^ 2) = r ^ 2 * h ^ 2) ↔ h < r)

theorem SerenusConeProp10EqualAxial_true : SerenusConeProp10EqualAxial := by
  intro r h hr hh
  have hiff : ∀ d : ℝ, 0 < d → d < r →
      ((r ^ 2 - d ^ 2) * (h ^ 2 + d ^ 2) = r ^ 2 * h ^ 2 ↔ d ^ 2 = r ^ 2 - h ^ 2) := by
    intro d hd _
    have hfact : (r ^ 2 - d ^ 2) * (h ^ 2 + d ^ 2) - r ^ 2 * h ^ 2 =
        d ^ 2 * (r ^ 2 - h ^ 2 - d ^ 2) := by ring
    constructor
    · intro heq
      have h0 : d ^ 2 * (r ^ 2 - h ^ 2 - d ^ 2) = 0 := by linarith
      have := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hd.ne')
      linarith
    · intro hd2
      have h0 : r ^ 2 - h ^ 2 - d ^ 2 = 0 := by linarith
      rw [h0, mul_zero] at hfact
      linarith
  refine ⟨hiff, ?_⟩
  constructor
  · rintro ⟨d, hd, hdr, heq⟩
    have hd2 : d ^ 2 = r ^ 2 - h ^ 2 := (hiff d hd hdr).mp heq
    have hpos : 0 < d ^ 2 := sq_pos_of_pos hd
    nlinarith
  · intro hhr
    have hpos : 0 < r ^ 2 - h ^ 2 := by nlinarith
    set d := Real.sqrt (r ^ 2 - h ^ 2)
    have hd_sq : d ^ 2 = r ^ 2 - h ^ 2 := Real.sq_sqrt hpos.le
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hpos
    have hd_lt : d < r := by
      have hnn : 0 ≤ d := hd_pos.le
      nlinarith
    exact ⟨d, hd_pos, hd_lt, (hiff d hd_pos hd_lt).mpr hd_sq⟩

/-- **serenus-cone-prop13-14-max-off-axis** (Props. XIII–XIV, Heiberg 1896 pp. 146–150).
When a right circular cone has `h < r`, the maximum triangular section through the vertex is
attained uniquely at `d^2 = (r^2 - h^2) / 2` (equivalently, where the half-base `√(r^2 - d^2)`
equals the slant altitude `√(h^2 + d^2)`, i.e. a right-angled isosceles triangle!), with
squared area `((r^2 + h^2) / 2)^2 > r^2 h^2`. -/
def SerenusConeProp14MaxOffAxis : Prop :=
  ∀ r h : ℝ, 0 < h → h < r →
    (∀ d : ℝ, (r ^ 2 - d ^ 2) * (h ^ 2 + d ^ 2) ≤ ((r ^ 2 + h ^ 2) / 2) ^ 2) ∧
    (∃ d : ℝ, 0 < d ∧ d < r ∧
      r ^ 2 - d ^ 2 = h ^ 2 + d ^ 2 ∧
      (r ^ 2 - d ^ 2) * (h ^ 2 + d ^ 2) = ((r ^ 2 + h ^ 2) / 2) ^ 2 ∧
      r ^ 2 * h ^ 2 < ((r ^ 2 + h ^ 2) / 2) ^ 2)

theorem SerenusConeProp14MaxOffAxis_true : SerenusConeProp14MaxOffAxis := by
  intro r h hh hhr
  constructor
  · intro d
    have hdiff : ((r ^ 2 + h ^ 2) / 2) ^ 2 - (r ^ 2 - d ^ 2) * (h ^ 2 + d ^ 2) =
        (d ^ 2 - (r ^ 2 - h ^ 2) / 2) ^ 2 := by ring
    have hnn : 0 ≤ (d ^ 2 - (r ^ 2 - h ^ 2) / 2) ^ 2 := sq_nonneg _
    linarith
  · have hpos : 0 < (r ^ 2 - h ^ 2) / 2 := by nlinarith
    set d := Real.sqrt ((r ^ 2 - h ^ 2) / 2)
    have hd_sq : d ^ 2 = (r ^ 2 - h ^ 2) / 2 := Real.sq_sqrt hpos.le
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hpos
    have hd_lt : d < r := by
      have hnn : 0 ≤ d := hd_pos.le
      nlinarith
    have hstrict : r ^ 2 * h ^ 2 < ((r ^ 2 + h ^ 2) / 2) ^ 2 := by
      have hdiff : ((r ^ 2 + h ^ 2) / 2) ^ 2 - r ^ 2 * h ^ 2 = ((r ^ 2 - h ^ 2) / 2) ^ 2 := by ring
      have hsq : 0 < ((r ^ 2 - h ^ 2) / 2) ^ 2 := sq_pos_of_pos hpos
      linarith
    refine ⟨d, hd_pos, hd_lt, by linarith, ?_, hstrict⟩
    rw [hd_sq]
    ring

/-- **serenus-cone-prop17-apollonius-median** (Prop. XVII, Heiberg 1896 p. 154).
Apollonius's median theorem, proved by Serenus for scalene cone sections: in any triangle with
sides `a, b`, base `2 m`, and median `d` to the midpoint of the base (with altitude `h` and foot
offset `p`, so `a^2 = (m + p)^2 + h^2`, `b^2 = (m - p)^2 + h^2`, `d^2 = p^2 + h^2`), we have
`a^2 + b^2 = 2 m^2 + 2 d^2`. -/
def SerenusConeProp17ApolloniusMedian : Prop :=
  ∀ a b m d p h : ℝ,
    a ^ 2 = (m + p) ^ 2 + h ^ 2 →
    b ^ 2 = (m - p) ^ 2 + h ^ 2 →
    d ^ 2 = p ^ 2 + h ^ 2 →
    a ^ 2 + b ^ 2 = 2 * m ^ 2 + 2 * d ^ 2

theorem SerenusConeProp17ApolloniusMedian_true : SerenusConeProp17ApolloniusMedian := by
  intro a b m d p h ha hb hd
  linear_combination ha + hb - 2 * hd

/-- **serenus-cone-prop60-equal-axial-triangles** (Prop. LX, Heiberg 1896 p. 266).
If two right circular cones have bases in the duplicate ratio of their volumes
(`(π r₁^2)/(π r₂^2) = (V₁ / V₂)^2`), then their axial triangles have equal area (`r₁ h₁ = r₂ h₂`). -/
def SerenusConeProp60EqualAxialTriangles : Prop :=
  ∀ r₁ r₂ h₁ h₂ : ℝ, 0 < r₁ → 0 < r₂ → 0 < h₁ → 0 < h₂ →
    let B₁ := Real.pi * r₁ ^ 2
    let B₂ := Real.pi * r₂ ^ 2
    let V₁ := (1 / 3 : ℝ) * Real.pi * r₁ ^ 2 * h₁
    let V₂ := (1 / 3 : ℝ) * Real.pi * r₂ ^ 2 * h₂
    B₁ / B₂ = (V₁ / V₂) ^ 2 → r₁ * h₁ = r₂ * h₂

theorem SerenusConeProp60EqualAxialTriangles_true : SerenusConeProp60EqualAxialTriangles := by
  intro r₁ r₂ h₁ h₂ hr1 hr2 hh1 hh2 B₁ B₂ V₁ V₂ hrat
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  dsimp [B₁, B₂, V₁, V₂] at hrat
  have hL : Real.pi * r₁ ^ 2 / (Real.pi * r₂ ^ 2) = r₁ ^ 2 / r₂ ^ 2 := by
    field_simp [hpi, hr2.ne'] <;> ring
  have hR : ((1 / 3 : ℝ) * Real.pi * r₁ ^ 2 * h₁ / ((1 / 3 : ℝ) * Real.pi * r₂ ^ 2 * h₂)) ^ 2 =
      (r₁ ^ 2 * h₁) ^ 2 / (r₂ ^ 2 * h₂) ^ 2 := by
    field_simp [hpi, hr2.ne', hh2.ne'] <;> ring
  rw [hL, hR] at hrat
  have hcross : r₁ ^ 2 * (r₂ ^ 2 * h₂) ^ 2 = (r₁ ^ 2 * h₁) ^ 2 * r₂ ^ 2 := by
    have hden1 : r₂ ^ 2 ≠ 0 := pow_ne_zero 2 hr2.ne'
    have hden2 : (r₂ ^ 2 * h₂) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hden1 hh2.ne')
    have hmul : (r₁ ^ 2 / r₂ ^ 2) * (r₂ ^ 2 * (r₂ ^ 2 * h₂) ^ 2) =
        ((r₁ ^ 2 * h₁) ^ 2 / (r₂ ^ 2 * h₂) ^ 2) * (r₂ ^ 2 * (r₂ ^ 2 * h₂) ^ 2) := by
      rw [hrat]
    have hA : (r₁ ^ 2 / r₂ ^ 2) * (r₂ ^ 2 * (r₂ ^ 2 * h₂) ^ 2) = r₁ ^ 2 * (r₂ ^ 2 * h₂) ^ 2 := by
      field_simp [hden1] <;> ring
    have hB : ((r₁ ^ 2 * h₁) ^ 2 / (r₂ ^ 2 * h₂) ^ 2) * (r₂ ^ 2 * (r₂ ^ 2 * h₂) ^ 2) =
        (r₁ ^ 2 * h₁) ^ 2 * r₂ ^ 2 := by
      field_simp [hden2] <;> ring
    linarith
  have hfact : r₁ ^ 2 * r₂ ^ 2 * ((r₁ * h₁) ^ 2 - (r₂ * h₂) ^ 2) = 0 := by
    linear_combination -hcross
  have hr12 : r₁ ^ 2 * r₂ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr1.ne') (pow_ne_zero 2 hr2.ne')
  have hsq : (r₁ * h₁) ^ 2 = (r₂ * h₂) ^ 2 := by
    have := (mul_eq_zero.mp hfact).resolve_left hr12
    linarith
  have hp1 : 0 < r₁ * h₁ := mul_pos hr1 hh1
  have hp2 : 0 < r₂ * h₂ := mul_pos hr2 hh2
  nlinarith

/-- **serenus-cone-prop68-69-triplicate-ratio** (Props. LXVIII–LXIX, Heiberg 1896 pp. 286–294).
For two right circular cones of radii `r₁, r₂ > 0` and heights `h₁, h₂ > 0`, the ratio of their
volumes equals the duplicate ratio of their bases (`V₁ / V₂ = (B₁ / B₂)^2`) if and only if the
ratio of their axial triangles equals the triplicate ratio of their base diameters
(`T₁ / T₂ = (2 r₁ / (2 r₂))^3`). -/
def SerenusConeProp68TriplicateRatio : Prop :=
  ∀ r₁ r₂ h₁ h₂ : ℝ, 0 < r₁ → 0 < r₂ → 0 < h₁ → 0 < h₂ →
    let B₁ := Real.pi * r₁ ^ 2
    let B₂ := Real.pi * r₂ ^ 2
    let V₁ := (1 / 3 : ℝ) * Real.pi * r₁ ^ 2 * h₁
    let V₂ := (1 / 3 : ℝ) * Real.pi * r₂ ^ 2 * h₂
    let T₁ := r₁ * h₁
    let T₂ := r₂ * h₂
    V₁ / V₂ = (B₁ / B₂) ^ 2 ↔ T₁ / T₂ = (2 * r₁ / (2 * r₂)) ^ 3

theorem SerenusConeProp68TriplicateRatio_true : SerenusConeProp68TriplicateRatio := by
  intro r₁ r₂ h₁ h₂ hr1 hr2 hh1 hh2 B₁ B₂ V₁ V₂ T₁ T₂
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  dsimp [B₁, B₂, V₁, V₂, T₁, T₂]
  have hV : ((1 / 3 : ℝ) * Real.pi * r₁ ^ 2 * h₁) / ((1 / 3 : ℝ) * Real.pi * r₂ ^ 2 * h₂) =
      (r₁ ^ 2 * h₁) / (r₂ ^ 2 * h₂) := by field_simp [hpi, hr2.ne', hh2.ne'] <;> ring
  have hB : (Real.pi * r₁ ^ 2 / (Real.pi * r₂ ^ 2)) ^ 2 = r₁ ^ 4 / r₂ ^ 4 := by
    field_simp [hpi, hr2.ne'] <;> ring
  have hD : (2 * r₁ / (2 * r₂)) ^ 3 = r₁ ^ 3 / r₂ ^ 3 := by
    field_simp [hr2.ne'] <;> ring
  rw [hV, hB, hD]
  have hden_v : r₂ ^ 2 * h₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr2.ne') hh2.ne'
  have hden_b : r₂ ^ 4 ≠ 0 := pow_ne_zero 4 hr2.ne'
  have hden_t : r₂ * h₂ ≠ 0 := mul_ne_zero hr2.ne' hh2.ne'
  have hden_d : r₂ ^ 3 ≠ 0 := pow_ne_zero 3 hr2.ne'
  constructor
  · intro h
    have hc : (r₁ ^ 2 * h₁) * r₂ ^ 4 = r₁ ^ 4 * (r₂ ^ 2 * h₂) := by
      have hmul : ((r₁ ^ 2 * h₁) / (r₂ ^ 2 * h₂)) * ((r₂ ^ 2 * h₂) * r₂ ^ 4) =
          (r₁ ^ 4 / r₂ ^ 4) * ((r₂ ^ 2 * h₂) * r₂ ^ 4) := by rw [h]
      have h1 : ((r₁ ^ 2 * h₁) / (r₂ ^ 2 * h₂)) * ((r₂ ^ 2 * h₂) * r₂ ^ 4) =
          (r₁ ^ 2 * h₁) * r₂ ^ 4 := by field_simp [hden_v] <;> ring
      have h2 : (r₁ ^ 4 / r₂ ^ 4) * ((r₂ ^ 2 * h₂) * r₂ ^ 4) =
          r₁ ^ 4 * (r₂ ^ 2 * h₂) := by field_simp [hden_b] <;> ring
      linarith
    have hstep : r₁ * r₂ * ((r₁ * h₁) * r₂ ^ 3 - r₁ ^ 3 * (r₂ * h₂)) = 0 := by
      linear_combination hc
    have h0 : (r₁ * h₁) * r₂ ^ 3 = r₁ ^ 3 * (r₂ * h₂) := by
      have := (mul_eq_zero.mp hstep).resolve_left (mul_ne_zero hr1.ne' hr2.ne')
      linarith
    rw [div_eq_iff hden_t]
    have h2 : (r₁ ^ 3 / r₂ ^ 3) * (r₂ * h₂) = (r₁ ^ 3 * (r₂ * h₂)) / r₂ ^ 3 := by
      field_simp [hden_d] <;> ring
    rw [h2, eq_div_iff hden_d]; exact h0
  · intro h
    have hc : (r₁ * h₁) * r₂ ^ 3 = r₁ ^ 3 * (r₂ * h₂) := by
      have hmul : ((r₁ * h₁) / (r₂ * h₂)) * ((r₂ * h₂) * r₂ ^ 3) =
          (r₁ ^ 3 / r₂ ^ 3) * ((r₂ * h₂) * r₂ ^ 3) := by rw [h]
      have h1 : ((r₁ * h₁) / (r₂ * h₂)) * ((r₂ * h₂) * r₂ ^ 3) =
          (r₁ * h₁) * r₂ ^ 3 := by field_simp [hden_t] <;> ring
      have h2 : (r₁ ^ 3 / r₂ ^ 3) * ((r₂ * h₂) * r₂ ^ 3) =
          r₁ ^ 3 * (r₂ * h₂) := by field_simp [hden_d] <;> ring
      linarith
    have h0 : (r₁ ^ 2 * h₁) * r₂ ^ 4 = r₁ ^ 4 * (r₂ ^ 2 * h₂) := by
      linear_combination r₁ * r₂ * hc
    rw [div_eq_iff hden_v]
    have h2 : (r₁ ^ 4 / r₂ ^ 4) * (r₂ ^ 2 * h₂) = (r₁ ^ 4 * (r₂ ^ 2 * h₂)) / r₂ ^ 4 := by
      field_simp [hden_b] <;> ring
    rw [h2, eq_div_iff hden_b]; exact h0

end OldestOpen1277.Wave9KinematicsAndCubics
