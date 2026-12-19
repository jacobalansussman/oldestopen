import Mathlib
import OldestOpen.Euclid.BookI

/-!
Unit r3u25, half b.

Conventions:
* Plane geometry in `OldestOpen.Euclid.Pt`; area is Lebesgue measure (`OldestOpen.Euclid.area`).
  Space is `EuclideanSpace ℝ (Fin 3)`; solid volume is Lebesgue measure, the area of a set lying in a
  plane of space is its 2-dimensional Hausdorff measure `μH[2]`.
* A line cut in extreme and mean ratio (Elements VI def. 3): whole `a`, greater segment `x`, lesser
  `a - x`, with `a : x = x : (a - x)`.
* Regular solids (Elements XI defs. 27-28; a regular dodecahedron, resp. icosahedron, is determined up to
  similarity): the one inscribed in the sphere with centre `c` and radius `r` is the image of the convex
  hull of the standard vertex set, scaled to circumradius `r`, under a linear isometry about `c` followed by
  translation to `c`. Standard vertices (`g` the golden ratio): dodecahedron `(±1,±1,±1)` and the cyclic
  shifts of `(0, ±1/g, ±g)` (circumradius `√3`); icosahedron the cyclic shifts of `(0, ±1, ±g)`
  (circumradius `√(1+g²)`).
* Sphere model for risings (Euclid, Phaenomena): equatorial coordinates fixed to the stars, the ecliptic
  point of longitude `l` (from the spring equinox) is `(cos l, cos ε sin l, sin ε sin l)` (obliquity
  `ε`); at sidereal rotation angle `t` the observer's zenith (latitude `φ`) is
  `(cos φ cos t, cos φ sin t, sin φ)`. `Hb.alt ε φ l t` is the sine of the altitude of the point, and
  `Hb.altDot` its derivative in `t`. The point rises at `t` when it is on the horizon with increasing
  altitude, and sets when on the horizon with decreasing altitude. The sun is held at a fixed ecliptic
  point during one night (as the sources do). A sign is an arc of `π/6` of the ecliptic.
* Compound propositions (Plutarch): the count is read, with Stanley (1997), as the number of ways of
  bracketing a row of ten simple propositions into nested groups each of at least two members (the little
  Schröder number).
* Polybius' cities and camps of given perimeter are taken to be rectangles, perimeter `2 (PQ + PS)`.
* Maitrayaniya Sulbasutra: 1 angula = 6 yavas (Maitr. 4.12); the drawing cord (parilekha) of the circular
  and half-moon fire-altars is the radius, and each altar is to have the area of the square of one aratni
  (24 angulas) prescribed for the eastern fire (1.2).
-/

namespace OldestOpen.Listed.r3u25

open EuclideanGeometry MeasureTheory OldestOpen.Euclid OldestOpen.Euclid.BookI.Prop47to48Aux
open scoped Real Pointwise

namespace Hb

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Vertices of the standard regular dodecahedron (circumradius `√3`). -/
def dodecaV : Set E3 :=
  {v | (|v 0| = 1 ∧ |v 1| = 1 ∧ |v 2| = 1) ∨
    (v 0 = 0 ∧ |v 1| = Real.goldenRatio⁻¹ ∧ |v 2| = Real.goldenRatio) ∨
    (v 1 = 0 ∧ |v 2| = Real.goldenRatio⁻¹ ∧ |v 0| = Real.goldenRatio) ∨
    (v 2 = 0 ∧ |v 0| = Real.goldenRatio⁻¹ ∧ |v 1| = Real.goldenRatio)}

/-- Vertices of the standard regular icosahedron (circumradius `√(1 + g²)`). -/
def icosaV : Set E3 :=
  {v | (v 0 = 0 ∧ |v 1| = 1 ∧ |v 2| = Real.goldenRatio) ∨
    (v 1 = 0 ∧ |v 2| = 1 ∧ |v 0| = Real.goldenRatio) ∨
    (v 2 = 0 ∧ |v 0| = 1 ∧ |v 1| = Real.goldenRatio)}

/-- The solid with standard vertices `V` (circumradius `ρ`) inscribed in the sphere with centre `c`,
radius `r`, placed by the linear isometry `A`. -/
noncomputable def solid (V : Set E3) (ρ : ℝ) (c : E3) (r : ℝ) (A : E3 ≃ₗᵢ[ℝ] E3) : Set E3 :=
  (fun v => c + (r / ρ) • A v) '' convexHull ℝ V

/-- Sine of the altitude of the ecliptic point of longitude `l` at rotation angle `t`. -/
noncomputable def alt (ε φ l t : ℝ) : ℝ :=
  Real.cos φ * Real.cos t * Real.cos l + Real.cos φ * Real.sin t * (Real.cos ε * Real.sin l) +
    Real.sin φ * (Real.sin ε * Real.sin l)

/-- Its derivative in `t`. -/
noncomputable def altDot (ε φ l t : ℝ) : ℝ :=
  -(Real.cos φ * Real.sin t * Real.cos l) + Real.cos φ * Real.cos t * (Real.cos ε * Real.sin l)

/-- The ecliptic point `l` rises at `t`. -/
def Rises (ε φ l t : ℝ) : Prop := alt ε φ l t = 0 ∧ 0 < altDot ε φ l t

/-- The ecliptic point `l` sets at `t`. -/
def Sets (ε φ l t : ℝ) : Prop := alt ε φ l t = 0 ∧ altDot ε φ l t < 0

lemma alt_add_pi (ε φ l t : ℝ) : alt ε φ (l + π) t = -alt ε φ l t := by
  simp only [alt, Real.cos_add_pi, Real.sin_add_pi]; ring

lemma altDot_add_pi (ε φ l t : ℝ) : altDot ε φ (l + π) t = -altDot ε φ l t := by
  simp only [altDot, Real.cos_add_pi, Real.sin_add_pi]; ring

lemma alt_add_two_pi (ε φ l t : ℝ) : alt ε φ (l + 2 * π) t = alt ε φ l t := by
  simp only [alt, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma altDot_add_two_pi (ε φ l t : ℝ) : altDot ε φ (l + 2 * π) t = altDot ε φ l t := by
  simp only [altDot, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `build n = ([T 1, …, T n], [F 0, …, F n])`, where `T m` is the number of bracketings of a row of
`m` letters (a single letter, or a group of at least two consecutive bracketed blocks) and `F m` the number
of sequences of bracketed blocks covering `m` letters. -/
def build : ℕ → List ℕ × List ℕ
  | 0 => ([], [1])
  | n + 1 =>
    let p := build n
    let s := ((List.range n).map (fun i => p.1.getD i 0 * p.2.getD (n - i) 0)).sum
    let t := if n = 0 then 1 else s
    (p.1 ++ [t], p.2 ++ [t + s])

/-- Number of bracketings of a row of `n` letters (little Schröder number). -/
def brackets (n : ℕ) : ℕ := (build n).1.getD (n - 1) 0

/-- Similar plane figures: `B` is the image of `A` under a similarity. -/
def Similar (A B : Set Pt) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ L : Pt ≃ₗᵢ[ℝ] Pt, ∃ v : Pt, B = (fun p => c • L p + v) '' A

lemma area_dil (c : ℝ) (hc : 0 < c) (A : Set Pt) :
    area ((fun p => c • (LinearIsometryEquiv.refl ℝ Pt) p + 0) '' A) = c ^ 2 * area A := by
  have h : (fun p => c • (LinearIsometryEquiv.refl ℝ Pt) p + 0) '' A = c • A := by
    simp [Set.image_smul]
  rw [h, area, area, Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]

/-- A rectangle `PQRS` (non-degenerate, right angles at `P` and `Q`, `PQ = RS`). -/
def IsRect (P Q R S : Pt) : Prop :=
  P ≠ Q ∧ P ≠ S ∧ dist P Q = dist R S ∧ ∠ S P Q = π / 2 ∧ ∠ P Q R = π / 2

/-- A point by coordinates. -/
def pt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

lemma pt0 (x y : ℝ) : pt x y 0 = x := rfl
lemma pt1 (x y : ℝ) : pt x y 1 = y := rfl

lemma dist_pt {x y x' y' a : ℝ} (ha : 0 ≤ a) (h : (x - x') ^ 2 + (y - y') ^ 2 = a ^ 2) :
    dist (pt x y) (pt x' y') = a := by
  have h2 := dist_sq_coord (pt x y) (pt x' y')
  rw [pt0, pt0, pt1, pt1, h] at h2
  exact (pow_left_inj₀ dist_nonneg ha two_ne_zero).1 h2

lemma axis_rect {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsRect (pt 0 0) (pt a 0) (pt a b) (pt 0 b) ∧ dist (pt 0 0) (pt a 0) = a ∧
      dist (pt 0 0) (pt 0 b) = b := by
  have d1 : dist (pt 0 0) (pt a 0) = a := dist_pt ha.le (by ring)
  have d2 : dist (pt 0 0) (pt 0 b) = b := dist_pt hb.le (by ring)
  have d3 : dist (pt a b) (pt 0 b) = a := dist_pt ha.le (by ring)
  refine ⟨⟨?_, ?_, by rw [d1, d3], ?_, ?_⟩, d1, d2⟩
  · intro h; have := congrArg (fun p : Pt => p 0) h; simp only [pt0] at this; linarith
  · intro h; have := congrArg (fun p : Pt => p 1) h; simp only [pt1] at this; linarith
  · rw [angle_eq_pi_div_two_iff_coord]; simp only [pt0, pt1]; ring
  · rw [angle_eq_pi_div_two_iff_coord]; simp only [pt0, pt1]; ring

/-- A night: the sun's point `s` sets at `t₁` and next rises at `t₂`. -/
def Night (ε φ s t₁ t₂ : ℝ) : Prop :=
  t₁ < t₂ ∧ Sets ε φ s t₁ ∧ Rises ε φ s t₂ ∧ ∀ t ∈ Set.Ioo t₁ t₂, alt ε φ s t ≠ 0

/-- Longitudes (in `[0, 2π)`) of the ecliptic points rising during `(t₁, t₂]`. -/
def RisenIn (ε φ t₁ t₂ : ℝ) : Set ℝ :=
  {μ ∈ Set.Ico 0 (2 * π) | ∃ t ∈ Set.Ioc t₁ t₂, Rises ε φ μ t}

end Hb

/-- hypsicles-elements-book-xiv-7 (Hypsicles, "Elements XIV", Heiberg V p. 32.10-18):
"That, if two straight lines are cut in extreme and mean ratio, they are in the same proportion, we shall
show thus: let AB be cut in extreme and mean ratio at Γ, its greater segment AΓ; and likewise let ΔE be
cut in extreme and mean ratio at Z, its greater segment ΔZ. I say that as the whole AB is to AΓ, so is the
whole ΔE to the greater segment ΔZ." -/
def c26 : Prop :=
  ∀ a x b y : ℝ, 0 < x → x < a → a - x < x → a / x = x / (a - x) →
    0 < y → y < b → b - y < y → b / y = y / (b - y) → a / x = b / y

theorem c26_true : c26 := by
  intro a x b y hx hxa hgx h1 hy hyb hgy h2
  have hax : a - x ≠ 0 := by linarith
  have hby : b - y ≠ 0 := by linarith
  rw [div_eq_div_iff hx.ne' hax] at h1
  rw [div_eq_div_iff hy.ne' hby] at h2
  rw [div_eq_div_iff hx.ne' hy.ne']
  have key : (a * y - b * x) * (a * y + b * x - x * y) = 0 := by
    linear_combination y ^ 2 * h1 - x ^ 2 * h2
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · nlinarith [mul_pos hx hy, mul_lt_mul_of_pos_right hxa hy]

/-- hypsicles-elements-book-xiv-8 (Hypsicles, "Elements XIV", Heiberg V p. 36.6-12):
"All this being known to us, it is clear that, if a dodecahedron and an icosahedron are inscribed in the
same sphere, the dodecahedron will have to the icosahedron the ratio which, for any straight line cut in
extreme and mean ratio, the square root of the square on the whole and the square on the greater segment
has to the square root of the square on the whole and the square on the lesser segment." -/
def c27 : Prop :=
  ∀ (c : Hb.E3) (r : ℝ), 0 < r → ∀ A B : Hb.E3 ≃ₗᵢ[ℝ] Hb.E3, ∀ a x : ℝ,
    0 < x → x < a → a - x < x → a / x = x / (a - x) →
      (volume (Hb.solid Hb.dodecaV (√3) c r A)).toReal /
          (volume (Hb.solid Hb.icosaV (√(1 + Real.goldenRatio ^ 2)) c r B)).toReal =
        √(a ^ 2 + x ^ 2) / √(a ^ 2 + (a - x) ^ 2)

/-- hipparchus-against-eratosthenes-geography-f8 (Strabo 2.1.34):
"He says that Eratosthenes puts the distance from Babylon to the Caspian Gates at 6700 stades, and to the
borders of Carmania and Persis at more than 9000, on a line drawn straight towards the equinoctial
sunrise, and this line is perpendicular to the common side of the second and third sections, so that by
him a right-angled triangle is formed with its right angle at the borders of Carmania, and the hypotenuse
is less than one of the sides about the right angle." Stated: no triangle (Babylon `B`, Caspian Gates `C`,
Carmanian border `K`) has a right angle at `K`, `BC = 6700` and `BK > 9000`. -/
def c29 : Prop :=
  ¬ ∃ B C K : Pt, AffineIndependent ℝ ![B, C, K] ∧ ∠ B K C = π / 2 ∧ dist B C = 6700 ∧
    9000 < dist B K

theorem c29_true : c29 := by
  rintro ⟨B, C, K, -, h, h1, h2⟩
  have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B K C).2 h
  rw [h1] at this
  nlinarith [mul_self_nonneg (dist C K), dist_nonneg (x := B) (y := K)]

/-- hipparchus-chord-table-and-trigonometric-works-unequal (Hipparchus, in Arat. 2.1.12):
"It is clear that, apart from the twelve signs rising in unequal times, ..." Stated: for an observer
at latitude `0 ≤ φ` and obliquity `0 < ε` with `φ + ε < π/2` (every point of the ecliptic rises), there is
no common time `T` such that, for each of the twelve signs, its end rises `T` after its beginning. -/
def c30 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → 0 ≤ φ → φ + ε < π / 2 →
    ¬ ∃ T : ℝ, ∀ k : ℕ, k < 12 → ∀ t : ℝ,
      Hb.Rises ε φ ((k : ℝ) * (π / 6)) t → Hb.Rises ε φ (((k : ℝ) + 1) * (π / 6)) (t + T)

private lemma Hb.c30_core (s c e : ℝ) (hsc : s ^ 2 + c ^ 2 = 1)
    (h3 : 3 * s - 4 * s ^ 3 = 1) (he0 : 0 < e) (he1 : e < 1) (h : √3 * s = e * c) : False := by
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (s + 1) * (2 * s - 1) ^ 2 = 0 := by linear_combination -h3
  rcases mul_eq_zero.1 h3' with h1 | h1
  · have hs : s = -1 := by linarith
    subst hs
    have hc : c ^ 2 = 0 := by nlinarith
    have hc0 : c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hc
    rw [hc0, mul_zero] at h
    nlinarith [Real.sqrt_nonneg 3]
  · have hs : s = 1 / 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1; linarith
    subst hs
    have h2 := congrArg (· ^ 2) h
    simp only [mul_pow, hs3] at h2
    have hc : c ^ 2 = 3 / 4 := by linarith
    rw [hc] at h2
    nlinarith

private lemma Hb.c30_zero (ε : ℝ) (hε : 0 < ε) (hε' : ε < π / 2) :
    ¬ ∃ T : ℝ, ∀ k : ℕ, k < 12 → ∀ t : ℝ,
      Hb.Rises ε 0 ((k : ℝ) * (π / 6)) t → Hb.Rises ε 0 (((k : ℝ) + 1) * (π / 6)) (t + T) := by
  rintro ⟨T, hT⟩
  have hp := Real.pi_pos
  have cε : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε'⟩
  have cε1 : Real.cos ε < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith) hε
    rwa [Real.cos_zero] at this
  have step : ∀ k : ℕ, k < 12 → ∀ t, Hb.Rises ε 0 ((k : ℝ) * (π / 6)) t →
      Hb.Rises ε 0 (((k + 1 : ℕ) : ℝ) * (π / 6)) (t + T) := by
    intro k hk t h; exact_mod_cast hT k hk t h
  have r0 : Hb.Rises ε 0 (((0 : ℕ) : ℝ) * (π / 6)) (-(π / 2)) :=
    ⟨by simp [Hb.alt], by simp [Hb.altDot]⟩
  have r1 := step 0 (by norm_num) _ r0
  have r3 := step 2 (by norm_num) _ (step 1 (by norm_num) _ r1)
  rw [show (((0 + 1 : ℕ)) : ℝ) * (π / 6) = π / 6 by push_cast; ring,
    show -(π / 2) + T = T - π / 2 by ring] at r1
  rw [show (((2 + 1 : ℕ)) : ℝ) * (π / 6) = π / 2 by push_cast; ring,
    show -(π / 2) + T + T + T = 3 * T - π / 2 by ring] at r3
  obtain ⟨a0, -⟩ := r1
  obtain ⟨a2, v2⟩ := r3
  simp only [Hb.alt, Hb.altDot, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
    Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_six,
    Real.sin_pi_div_six, one_mul, zero_mul, mul_zero, add_zero, zero_add, mul_one] at a0 a2 v2
  have c3 : Real.cos (3 * T) = 0 := by
    rcases mul_eq_zero.1 (show Real.cos ε * Real.cos (3 * T) = 0 by linarith) with h | h
    · linarith
    · exact h
  have s3pos : 0 < Real.sin (3 * T) := by nlinarith
  have s3 : Real.sin (3 * T) = 1 := by
    have := Real.sin_sq_add_cos_sq (3 * T)
    rw [c3] at this; nlinarith
  rw [Real.sin_three_mul] at s3
  exact Hb.c30_core (Real.sin T) (Real.cos T) (Real.cos ε) (Real.sin_sq_add_cos_sq T) s3 cε cε1
    (by linarith)

private lemma Hb.c30_pos (ε φ : ℝ) (hε : 0 < ε) (hε' : ε < π / 2) (hφ : 0 < φ) (hφ' : φ < π / 2) :
    ¬ ∃ T : ℝ, ∀ k : ℕ, k < 12 → ∀ t : ℝ,
      Hb.Rises ε φ ((k : ℝ) * (π / 6)) t → Hb.Rises ε φ (((k : ℝ) + 1) * (π / 6)) (t + T) := by
  rintro ⟨T, hT⟩
  have hcφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ'⟩
  have hcε : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε'⟩
  have hsφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hsε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have step : ∀ k : ℕ, k < 12 → ∀ t, Hb.Rises ε φ ((k : ℝ) * (π / 6)) t →
      Hb.Rises ε φ (((k + 1 : ℕ) : ℝ) * (π / 6)) (t + T) := by
    intro k hk t h; exact_mod_cast hT k hk t h
  have r0 : Hb.Rises ε φ (((0 : ℕ) : ℝ) * (π / 6)) (-(π / 2)) :=
    ⟨by simp [Hb.alt], by simp [Hb.altDot, hcφ]⟩
  have r3 := step 2 (by norm_num) _ (step 1 (by norm_num) _ (step 0 (by norm_num) _ r0))
  have r6 := step 5 (by norm_num) _ (step 4 (by norm_num) _ (step 3 (by norm_num) _ r3))
  have l3 : (((2 + 1 : ℕ)) : ℝ) * (π / 6) = π / 2 := by push_cast; ring
  have l6 : (((5 + 1 : ℕ)) : ℝ) * (π / 6) = π := by push_cast; ring
  rw [l3] at r3
  rw [l6] at r6
  obtain ⟨h3a, h3b⟩ := r3
  obtain ⟨h6a, -⟩ := r6
  have hy : -(π / 2) + T + T + T + T + T + T = 2 * (-(π / 2) + T + T + T) + π / 2 := by ring
  simp only [Hb.alt, Hb.altDot, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi,
    Real.sin_pi] at h3a h3b h6a
  rw [hy, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_two_mul] at h6a
  set x := -(π / 2) + T + T + T
  have e3b : 0 < Real.cos φ * Real.cos ε * Real.cos x := by nlinarith
  have hcx : 0 < Real.cos x := by
    by_contra hn; push Not at hn
    nlinarith [mul_pos hcφ hcε]
  have e6 : Real.sin x * (Real.cos φ * Real.cos x) = 0 := by linear_combination (1 / 2) * h6a
  rcases mul_eq_zero.1 e6 with hsx | hz
  · have : Real.sin φ * Real.sin ε = 0 := by rw [hsx] at h3a; linear_combination h3a
    nlinarith [mul_pos hsφ hsε]
  · nlinarith [mul_pos hcφ hcx]

theorem c30_true : c30 := by
  intro ε φ hε hφ hφε
  have hp := Real.pi_pos
  rcases hφ.lt_or_eq with hφ | rfl
  · exact Hb.c30_pos ε φ hε (by linarith) hφ (by linarith)
  · exact Hb.c30_zero ε hε (by linarith)

/-- hipparchus-combinatorics-compound-propositions-hipp-aff-qc (Plutarch, Quaest. conv. 8.9.3, 732f):
"Hipparchus refuted this, showing that the affirmative contains ten myriads and besides these one
thousand and forty-nine compound propositions" (101,049). -/
def c32 : Prop := Hb.brackets 10 = 101049

theorem c32_false : ¬ c32 := by unfold c32; decide

/-- hipparchus-combinatorics-compound-propositions-hipp-aff-sr (Plutarch, De Stoic. repugn. 29, 1047d):
"... Hipparchus, demonstrating that the error of his reckoning was enormous, if indeed the affirmative
makes ten myriads of compound propositions and besides these three thousand and forty-nine" (103,049). -/
def c34 : Prop := Hb.brackets 10 = 103049

theorem c34_true : c34 := by unfold c34; decide

/-- polybius-histories-mathematical-passages-ix-15-8-six-signs (Polybius IX.15.8):
"Although the nights are unequal, in every night six of the twelve signs rise." Stated: for latitude
`0 ≤ φ`, obliquity `0 < ε`, `φ + ε < π/2` (every point of the ecliptic rises and sets each turn), in every
night (the sun's point `s` sets at `t₁` and next rises at `t₂`) the longitudes of the ecliptic points rising
during the night have measure `π` (six signs). -/
def c38 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → 0 ≤ φ → φ + ε < π / 2 → ∀ s t₁ t₂ : ℝ, Hb.Night ε φ s t₁ t₂ →
    volume (Hb.RisenIn ε φ t₁ t₂) = ENNReal.ofReal π

/-- polybius-histories-mathematical-passages-ix-15-8-equal-parts (Polybius IX.15.8):
"... it is clear that necessarily in the same parts of every night equal parts of the twelve signs rise."
Stated (same sky as `c38`): for any two nights and any part `[a, b]` (`0 ≤ a ≤ b ≤ 1`) of a night, the
longitudes rising during that part of the one night and during the same part of the other have equal
measure. -/
def c39 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → 0 ≤ φ → φ + ε < π / 2 → ∀ s t₁ t₂ s' u₁ u₂ : ℝ,
    Hb.Night ε φ s t₁ t₂ → Hb.Night ε φ s' u₁ u₂ → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      volume (Hb.RisenIn ε φ (t₁ + a * (t₂ - t₁)) (t₁ + b * (t₂ - t₁))) =
        volume (Hb.RisenIn ε φ (u₁ + a * (u₂ - u₁)) (u₁ + b * (u₂ - u₁)))

/-- polybius-histories-mathematical-passages-ix-15-9-opposite (Polybius IX.15.9):
"The sun being known each day, which degree it occupies, necessarily the diametrically opposite degree
rises as it sets." -/
def c40 : Prop :=
  ∀ ε φ ls t : ℝ, Hb.Sets ε φ ls t → Hb.Rises ε φ (ls + π) t

theorem c40_true : c40 := by
  intro ε φ ls t h
  refine ⟨?_, ?_⟩
  · rw [Hb.alt_add_pi, h.1, neg_zero]
  · rw [Hb.altDot_add_pi]; linarith [h.2]

/-- polybius-histories-mathematical-passages-ix-20-2-camp (Polybius IX.20.1-3):
"... to have a notion of proportion and of the theory of similar figures ... so as to be able sometimes,
changing every shape, to keep the same proportion of what is contained in the camp, and sometimes,
keeping the same shapes, to increase or decrease the area enclosed by the camp, always in proportion to
those added to or removed from it." Stated: (1) for any figure `F` and any shape `G` (both of positive
area) there is a figure similar to `G` with the area of `F`; (2) for any figure `F` and ratio `k > 0`
there is a figure similar to `F` with `k` times its area. -/
def c42 : Prop :=
  (∀ F G : Set Pt, 0 < area F → 0 < area G → ∃ G', Hb.Similar G G' ∧ area G' = area F) ∧
    (∀ F : Set Pt, 0 < area F → ∀ k : ℝ, 0 < k → ∃ F', Hb.Similar F F' ∧ area F' = k * area F)

theorem c42_true : c42 := by
  have sim : ∀ (c : ℝ), 0 < c → ∀ A : Set Pt,
      Hb.Similar A ((fun p => c • (LinearIsometryEquiv.refl ℝ Pt) p + 0) '' A) :=
    fun c hc A => ⟨c, hc, LinearIsometryEquiv.refl ℝ Pt, 0, rfl⟩
  refine ⟨fun F G hF hG => ?_, fun F hF k hk => ?_⟩
  · have hq : 0 < area F / area G := div_pos hF hG
    refine ⟨_, sim _ (Real.sqrt_pos.2 hq) G, ?_⟩
    rw [Hb.area_dil _ (Real.sqrt_pos.2 hq), Real.sq_sqrt hq.le]
    field_simp
  · refine ⟨_, sim _ (Real.sqrt_pos.2 hk) F, ?_⟩
    rw [Hb.area_dil _ (Real.sqrt_pos.2 hk), Real.sq_sqrt hk.le]

/-- polybius-histories-mathematical-passages-ix-26a-3-isoperimetry (Polybius IX.26a.3):
"If one, wishing to increase the puzzle, says that it is possible for a city or camp of forty stades
perimeter to have twice the area of one of a hundred stades perimeter, what is said seems wholly amazing
to them." Stated: there are rectangles of perimeter 40 and 100 with the first of twice the area. -/
def c43 : Prop :=
  ∃ P Q R S P' Q' R' S' : Pt, Hb.IsRect P Q R S ∧ Hb.IsRect P' Q' R' S' ∧
    2 * (dist P Q + dist P S) = 40 ∧ 2 * (dist P' Q' + dist P' S') = 100 ∧
    area (convexHull ℝ {P, Q, R, S}) = 2 * area (convexHull ℝ {P', Q', R', S'})

theorem c43_true : c43 := by
  have h23 : √23 < 5 := by
    rw [show (5 : ℝ) = √25 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h0 : 0 ≤ √23 := Real.sqrt_nonneg _
  have hc : 0 < 25 - 5 * √23 := by linarith
  have hd : 0 < 25 + 5 * √23 := by linarith
  obtain ⟨r1, d1, d2⟩ := Hb.axis_rect (a := 10) (b := 10) (by norm_num) (by norm_num)
  obtain ⟨r2, d3, d4⟩ := Hb.axis_rect hc hd
  refine ⟨_, _, _, _, _, _, _, _, r1, r2, ?_, ?_, ?_⟩
  · rw [d1, d2]; norm_num
  · rw [d3, d4]; ring
  · rw [area_rectangle r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2, area_rectangle r2.2.2.1 r2.2.2.2.1 r2.2.2.2.2,
      d1, d2, d3, d4]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 23 by norm_num)]

/-- polybius-histories-mathematical-passages-ix-26a-7-hills (Polybius IX.26a.7-10):
"Most people suppose that broken and hilly cities hold more houses than flat ones. This is not so,
because the walls of buildings are built at right angles not to the slopes of the ground but to the
underlying planes on which the hills themselves stand ... If one imagines the houses on the slopes raised
so that all are of equal height, it is clear that, the plane along the roofs of the houses becoming one,
it will be equal and parallel to the plane underlying the hills and the foundations of the walls."
Stated: the plane is `ℝ × ℝ`, the hill over the base region `D` a height function `f`; a house on the
footprint `F ⊆ D` with height `h > 0` is the vertical solid `{(p, z) | p ∈ F, f p ≤ z ≤ f p + h}`. (1) Houses
that do not overlap have footprints of total area at most the area of `D` (a hilly city holds no more
houses than the flat base); (2) the plane of the roofs at one height `H` over `D` is the base over `D`
moved parallel to itself, hence equal and parallel to it. -/
def c44 : Prop :=
  ∀ (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (n : ℕ) (F : Fin n → Set (ℝ × ℝ)) (h : Fin n → ℝ),
    MeasurableSet D → (∀ i, MeasurableSet (F i) ∧ F i ⊆ D ∧ 0 < h i) →
    Pairwise (fun i j => Disjoint
      {q : (ℝ × ℝ) × ℝ | q.1 ∈ F i ∧ f q.1 ≤ q.2 ∧ q.2 ≤ f q.1 + h i}
      {q : (ℝ × ℝ) × ℝ | q.1 ∈ F j ∧ f q.1 ≤ q.2 ∧ q.2 ≤ f q.1 + h j}) →
    (∑ i, MeasureTheory.volume (F i) ≤ MeasureTheory.volume D) ∧
    ∀ H : ℝ, {q : (ℝ × ℝ) × ℝ | q.1 ∈ D ∧ q.2 = H} =
      (fun q => (q.1, q.2 + H)) '' {q : (ℝ × ℝ) × ℝ | q.1 ∈ D ∧ q.2 = 0}

theorem c44_true : c44 := by
  intro D f n F h _ hF hdis
  refine ⟨?_, ?_⟩
  · have hd : Pairwise (Function.onFun Disjoint F) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro p hpi hpj
      have hi := (hF i).2.2
      have hj := (hF j).2.2
      exact Set.disjoint_left.1 (hdis hij)
        (show (p, f p) ∈ {q : (ℝ × ℝ) × ℝ | q.1 ∈ F i ∧ f q.1 ≤ q.2 ∧ q.2 ≤ f q.1 + h i} from
          ⟨hpi, le_rfl, show f p ≤ f p + h i by linarith⟩)
        (show (p, f p) ∈ {q : (ℝ × ℝ) × ℝ | q.1 ∈ F j ∧ f q.1 ≤ q.2 ∧ q.2 ≤ f q.1 + h j} from
          ⟨hpj, le_rfl, show f p ≤ f p + h j by linarith⟩)
    calc ∑ i, MeasureTheory.volume (F i) = MeasureTheory.volume (⋃ i, F i) := by
          rw [measure_iUnion hd (fun i => (hF i).1), tsum_fintype]
      _ ≤ MeasureTheory.volume D := measure_mono (Set.iUnion_subset fun i => (hF i).2.1)
  · intro H
    ext ⟨p, z⟩
    constructor
    · rintro ⟨hp, hz⟩
      simp only at hz
      subst hz
      exact ⟨(p, 0), ⟨hp, rfl⟩, by simp⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, he⟩
      simp only [Prod.mk.injEq] at he hb
      obtain ⟨rfl, rfl⟩ := he
      subst hb
      exact ⟨ha, by simp⟩

/-- `maitrayaniya-sulbasutra-1-13p-14`: For poles W, E with WE = 6: a point P with WP = 5/2 and EP = 13/2 makes a right angle PWE; a point Q with EQ = 5/2 and WQ = 13/2 makes a right angle QEW. -/
def c46 : Prop :=
  ∀ W E P Q : Pt, dist W E = 6 →
    (dist W P = 5 / 2 → dist E P = 13 / 2 → ∠ P W E = π / 2) ∧
      (dist E Q = 5 / 2 → dist W Q = 13 / 2 → ∠ Q E W = π / 2)

theorem c46_true : c46 := by
  intro W E P Q hWE
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · apply (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two P W E).1
    rw [dist_comm P E, dist_comm P W, dist_comm E W, h1, h2, hWE]; norm_num
  · apply (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two Q E W).1
    rw [dist_comm Q W, dist_comm Q E, h1, h2, hWE]; norm_num

/-- `maitrayaniya-sulbasutra-2-13`: In any right angle at B with AB = 3, BC = 1, every square on the diagonal AC has area 10. -/
def c47 : Prop :=
  ∀ A B C X' Y' : Pt, ∠ A B C = π / 2 → dist A B = 3 → dist B C = 1 →
    (dist A X' = dist X' Y' ∧ dist X' Y' = dist Y' C ∧ dist Y' C = dist C A ∧
      ∠ C A X' = π / 2 ∧ ∠ A X' Y' = π / 2 ∧ ∠ X' Y' C = π / 2 ∧ ∠ Y' C A = π / 2) →
    area (convexHull ℝ {A, X', Y', C}) = 10

theorem c47_true : c47 := by
  intro A B C X' Y' hB h1 h2 hsq
  rw [area_square_on hsq]
  have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 hB
  rw [h1, dist_comm C B, h2] at this
  nlinarith

end OldestOpen.Listed.r3u25
