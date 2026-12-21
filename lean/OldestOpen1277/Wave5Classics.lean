import Mathlib

/-!
# Wave 5A: Li Ye (*Ceyuan haijing*), Yang Hui (*Xiangjie jiuzhang* & *Riyong suanfa*), al-Bīrūnī (*Istikhrāj al-awtār*), & Abraham bar Ḥiyya (*Ḥibbur ha-Meshiḥah / Liber Embadorum*)

Formal statements and kernel-verified resolutions for the 46 Wave 5A problems extracted from
five primary texts in `survey-100-1277/problems/`:

1. **Li Ye / Li Zhi (*Ceyuan haijing*, 1248 CE)** — 16 entries covering *Juan* 1 (*Jinwen zhengshu*
   and *Shibie zaji*: inscribed-circle diameter `d = 2ab/(a+b+c) = a + b - c`, product of
   hypotenuse-leg differences `2(c-a)(c-b) = d^2`, all thirteen canonical circular-town triangles
   proportional to `(8, 15, 17)`, Huangguang–Huangchang, Gao–Ping, Bian–Zhuan / Ming–Di, and
   Ming–Zhuan sum-product identities, plus Taixu hypotenuse-excircle) and *Juan* 2–3 flagship
   problems (NW corner, West/North gates, town center, half-trapezoid square-root rules, the first
   explicit *tianyuan* quadratic `r^2 + 680r = 96000`, Juan 3 Bian-altitude quadratics, the
   *tianyuan* cubic `d^3 + 16d^2 = 14745600`, and the *tianyuan* quartic for Ming base `x = 72`).
2. **Yang Hui (*Xiangjie jiuzhang suanfa*, 1261 CE)** — 7 entries covering the Jia Xian–Yang Hui
   binomial triangle (*Kaifang zuofa benyuan* up to row 6), Horner–Jia Xian fourth-root extraction
   of `1,336,336` (`34^4 = 1156^2`), 3D geometric-dissection cube root of `1,860,867` (`123^3`),
   refutation of the classical Nine Chapters sphere formula `V = (9/16) d^3`, and Yang Hui's three
   stacked-pile (*duoji*) series: triangular pyramid (*sanjiao duo*), square pyramid (*siyu duo*),
   and rectangular frustum (*fangduo / chutong*).
3. **Yang Hui (*Riyong suanfa*, 1262 CE)** — 5 entries covering Lam Lay Yong (1972) Probs. 1–2
   (80% tare nominal weight factor `5/4`), Probs. 4–5 (inverse factor `8/10`), Prob. 6 (fourfold
   halving division by `16`), Probs. 7–8 (compound *jin–liang* pricing), and Prob. 10 (verbatim
   *Yongle dadian* two-price pulse-and-wheat mixture rule).
4. **Abū Rayḥān al-Bīrūnī (*Kitāb istikhrāj al-awtār*, c. 1020–1030 CE)** — 9 entries covering
   Archimedes's Broken-Chord Theorem (*al-Daʿwā al-ūlā*), the Second Claim chord-product identity,
   Heron–Archimedes triangle area, Brahmagupta–al-Shannī cyclic quadrilateral area, supplementary
   chord, half-arc chord, Ptolemy's sum/difference chord laws, sum-times-difference chord product,
   and exact regular hexagon/decagon/pentagon chords.
5. **Abraham bar Ḥiyya / Savasorda (*Ḥibbur ha-Meshiḥah / Liber Embadorum*, 1116/1145 CE)** — 9
   entries covering the three canonical quadratic normal forms (`x^2 - 4x = 21`, `x^2 + 4x = 77`,
   `4x - x^2 = 3` with both positive roots), discriminant impossibility `(S/2)^2 < A`, rectangle
   from diagonal and area (`d = 10, A = 48`), rhombus from diagonals (`16, 12 -> s = 10, A = 96`),
   the `13–14–15` acute scalene triangle, refutation of exact `π = 22/7`, and circular-segment
   diameter from chord and sagitta (`c = 8, h = 2 -> d = 10`).

Every theorem is proved without `sorry`, `native_decide`, or custom axioms, using standard Lean 4
(`v4.37.0-rc2`) + Mathlib tactics only.
-/

namespace OldestOpen1277.Wave5Classics

/-! ## Auxiliary Helpers -/

/-- Chord of a central angle `θ` in a circle of radius `R`: `crd(R, θ) = 2 R sin(θ / 2)`. -/
noncomputable def crd (R θ : ℝ) : ℝ := 2 * R * Real.sin (θ / 2)

private lemma sin_half_pi_sub (α : ℝ) : Real.sin ((Real.pi - α) / 2) = Real.cos (α / 2) := by
  have h : (Real.pi - α) / 2 = Real.pi / 2 - α / 2 := by ring
  rw [h, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

private lemma crd_supp (R α : ℝ) : crd R (Real.pi - α) = 2 * R * Real.cos (α / 2) := by
  unfold crd
  rw [sin_half_pi_sub]

private lemma sin_add_mul_sin_sub (u v : ℝ) :
    Real.sin (u + v) * Real.sin (u - v) = Real.sin u ^ 2 - Real.sin v ^ 2 := by
  rw [Real.sin_add, Real.sin_sub]
  have hu := Real.sin_sq_add_cos_sq u
  have hv := Real.sin_sq_add_cos_sq v
  linear_combination (Real.sin u ^ 2) * hv - (Real.sin v ^ 2) * hu

private lemma two_dvd_mul_succ : ∀ m : ℕ, ∃ q : ℕ, m * (m + 1) = 2 * q
  | 0 => ⟨0, rfl⟩
  | m + 1 => by
    obtain ⟨q, hq⟩ := two_dvd_mul_succ m
    refine ⟨q + m + 1, ?_⟩
    have h1 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    omega

private lemma two_mul_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  obtain ⟨q, hq⟩ := two_dvd_mul_succ m
  rw [hq]
  omega

/-! ## Section 1: Li Ye (*Ceyuan haijing*, 1248 CE) — 16 problems -/

/-- *Ceyuan haijing* Juan 1 & II.1: Inscribed-circle diameter `d = 2ab/(a+b+c) = a + b - c`
for any right triangle, and `d = 240` on the master triangle `(320, 600, 680)`. -/
def LiYe01_InscribedDiameter : Prop :=
  (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 →
    2 * a * b / (a + b + c) = a + b - c) ∧
  ((320 : ℚ) ^ 2 + 600 ^ 2 = 680 ^ 2 ∧
    2 * (320 : ℚ) * 600 / (320 + 600 + 680) = 240 ∧
    (320 : ℚ) + 600 - 680 = 240)

theorem LiYe01_InscribedDiameter_true : LiYe01_InscribedDiameter := by
  refine ⟨?_, by norm_num⟩
  intro a b c ha hb hc hpyth
  have hsum : a + b + c ≠ 0 := by linarith
  rw [div_eq_iff hsum]
  linear_combination -hpyth

/-- *Ceyuan haijing* Juan 1 (*Shibie zaji*, L259): `2 (c - b) (c - a) = (a + b - c)^2`,
and concretely `2 * 80 * 360 = 240^2`. -/
def LiYe01_TwoDiffsProduct : Prop :=
  (∀ a b c : ℝ, a ^ 2 + b ^ 2 = c ^ 2 →
    2 * (c - b) * (c - a) = (a + b - c) ^ 2) ∧
  (2 * (680 - 600 : ℕ) * (680 - 320) = 240 ^ 2)

theorem LiYe01_TwoDiffsProduct_true : LiYe01_TwoDiffsProduct := by
  refine ⟨?_, by norm_num⟩
  intro a b c hpyth
  linear_combination -hpyth

/-- *Ceyuan haijing* Juan 1 (*Jinwen zhengshu*, L89–245): All thirteen canonical circular-town
right triangles are Pythagorean triples proportional to `(8, 15, 17)`. -/
def LiYe01_AllTenTriangles : Prop :=
  let triples : List (ℕ × ℕ × ℕ) :=
    [(320, 600, 680), (256, 480, 544), (200, 375, 425), (240, 450, 510),
     (128, 240, 272), (120, 225, 255), (64, 120, 136), (192, 360, 408),
     (80, 150, 170), (136, 255, 289), (48, 90, 102), (72, 135, 153), (16, 30, 34)]
  ∀ t ∈ triples,
    t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2 ∧
    15 * t.1 = 8 * t.2.1 ∧
    17 * t.1 = 8 * t.2.2

theorem LiYe01_AllTenTriangles_true : LiYe01_AllTenTriangles := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

/-- *Ceyuan haijing* Juan 1 (*Shibie zaji*, L259): Huangguang altitude (`d*b/a`) times
Huangchang base (`d*a/b`) equals `d^2`; concretely `450 * 128 = 240^2`. -/
def LiYe01_HuangguangHuangchang : Prop :=
  (∀ a b d : ℝ, a ≠ 0 → b ≠ 0 → (d * b / a) * (d * a / b) = d ^ 2) ∧
  ((450 : ℕ) * 128 = 240 ^ 2)

theorem LiYe01_HuangguangHuangchang_true : LiYe01_HuangguangHuangchang := by
  refine ⟨?_, by norm_num⟩
  intro a b d ha hb
  field_simp [ha, hb]

/-- *Ceyuan haijing* Juan 1 (*Shibie zaji*, L259): Gao altitude (`r*b/a`) times
Ping base (`r*a/b`) equals `r^2`; concretely `225 * 64 = 120^2`. -/
def LiYe01_GaoguPinggou : Prop :=
  (∀ a b r : ℝ, a ≠ 0 → b ≠ 0 → (r * b / a) * (r * a / b) = r ^ 2) ∧
  ((225 : ℕ) * 64 = 120 ^ 2)

theorem LiYe01_GaoguPinggou_true : LiYe01_GaoguPinggou := by
  refine ⟨?_, by norm_num⟩
  intro a b r ha hb
  field_simp [ha, hb]

/-- *Ceyuan haijing* Juan 1 (*Shibie zaji*, L259): Bian altitude times Zhuan altitude
and Di base times Ming base both equal `r^2`; concretely `480 * 30 = 72 * 200 = 120^2`. -/
def LiYe01_BianguZhuangu : Prop :=
  (∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → a ^ 2 + b ^ 2 = c ^ 2 →
    let r := (a + b - c) / 2
    (b - r) * (r * (c - b) / a) = r ^ 2 ∧
    (a - r) * (r * (c - a) / b) = r ^ 2) ∧
  ((480 : ℕ) * 30 = 120 ^ 2 ∧ (72 : ℕ) * 200 = 120 ^ 2)

theorem LiYe01_BianguZhuangu_true : LiYe01_BianguZhuangu := by
  refine ⟨?_, by norm_num⟩
  intro a b c ha hb hpyth
  dsimp only
  constructor
  · have h1 : (b - (a + b - c) / 2) * ((a + b - c) / 2 * (c - b)) = ((a + b - c) / 2) ^ 2 * a := by
      linear_combination -((a + b - c) / 4) * hpyth
    have h2 : (b - (a + b - c) / 2) * ((a + b - c) / 2 * (c - b) / a) =
        (b - (a + b - c) / 2) * ((a + b - c) / 2 * (c - b)) / a := by ring
    rw [h2, h1]
    field_simp [ha]
  · have h1 : (a - (a + b - c) / 2) * ((a + b - c) / 2 * (c - a)) = ((a + b - c) / 2) ^ 2 * b := by
      linear_combination -((a + b - c) / 4) * hpyth
    have h2 : (a - (a + b - c) / 2) * ((a + b - c) / 2 * (c - a) / b) =
        (a - (a + b - c) / 2) * ((a + b - c) / 2 * (c - a)) / b := by ring
    rw [h2, h1]
    field_simp [hb]

/-- *Ceyuan haijing* Juan 1 (*Shibie zaji*, L259): Products of Ming and Zhuan
hypotenuse-plus-leg sums equal `r^2`; concretely `(153 + 135) * (34 + 16) = 120^2` and
`(153 + 72) * (34 + 30) = 120^2`. -/
def LiYe01_MingZhuanSum : Prop :=
  (∀ a b c r : ℝ, a ≠ 0 → b ≠ 0 → a ^ 2 + b ^ 2 = c ^ 2 →
    let am := r * (c - a) / b
    let bm := r * (c - a) / a
    let cm := r * c * (c - a) / (a * b)
    let az := r * (c - b) / b
    let bz := r * (c - b) / a
    let cz := r * c * (c - b) / (a * b)
    (cm + bm) * (cz + az) = r ^ 2 ∧
    (cm + am) * (cz + bz) = r ^ 2) ∧
  (((153 : ℕ) + 135) * (34 + 16) = 120 ^ 2 ∧
    ((153 : ℕ) + 72) * (34 + 30) = 120 ^ 2)

theorem LiYe01_MingZhuanSum_true : LiYe01_MingZhuanSum := by
  refine ⟨?_, by norm_num⟩
  intro a b c r ha hb hpyth
  dsimp only
  have hca : (c - a) * (c + a) = b ^ 2 := by linear_combination -hpyth
  have hcb : (c - b) * (c + b) = a ^ 2 := by linear_combination -hpyth
  constructor
  · have hstep :
        (r * c * (c - a) / (a * b) + r * (c - a) / a) *
          (r * c * (c - b) / (a * b) + r * (c - b) / b) =
        r ^ 2 * ((c - a) * (c + a)) * ((c - b) * (c + b)) / (a ^ 2 * b ^ 2) := by
      field_simp [ha, hb]
    rw [hstep, hca, hcb]
    field_simp [ha, hb]
  · have hstep :
        (r * c * (c - a) / (a * b) + r * (c - a) / b) *
          (r * c * (c - b) / (a * b) + r * (c - b) / a) =
        r ^ 2 * ((c - a) * (c + a)) * ((c - b) * (c + b)) / (a ^ 2 * b ^ 2) := by
      field_simp [ha, hb]
    rw [hstep, hca, hcb]
    field_simp [ha, hb]

/-- *Ceyuan haijing* Juan 2 Prob. 8 (*xianwai rongyuan*, L465–467): Excircle outside the
hypotenuse has diameter `2ab / (a + b - c) = a + b + c`; on Taixu `(48, 90, 102)` gives `240`. -/
def LiYe01_TaixuExcircle : Prop :=
  (∀ a b c : ℝ, a + b - c ≠ 0 → a ^ 2 + b ^ 2 = c ^ 2 →
    2 * a * b / (a + b - c) = a + b + c) ∧
  ((48 : ℚ) ^ 2 + 90 ^ 2 = 102 ^ 2 ∧
    2 * (48 : ℚ) * 90 / (48 + 90 - 102) = 240 ∧
    (48 : ℚ) + 90 + 102 = 240)

theorem LiYe01_TaixuExcircle_true : LiYe01_TaixuExcircle := by
  refine ⟨?_, by norm_num⟩
  intro a b c hne hpyth
  rw [div_eq_iff hne]
  linear_combination -hpyth

/-- *Ceyuan haijing* Juan 2 Prob. 1 (L423–427): Walking `320` east and `600` south from the
NW corner (*Gandi*) yields hypotenuse `680` and town diameter `240`. -/
def LiYe02_01_GanCorner : Prop :=
  (320 : ℚ) ^ 2 + 600 ^ 2 = 680 ^ 2 ∧
  2 * (320 : ℚ) * 600 / (320 + 600 + 680) = 240

theorem LiYe02_01_GanCorner_true : LiYe02_01_GanCorner := by
  unfold LiYe02_01_GanCorner
  norm_num

/-- *Ceyuan haijing* Juan 2 Probs. 2–3 (L429–439): Circle centered on a leg (`gou-shang` /
`gu-shang rongyuan`) has diameter `2ab/(b+c)` or `2ab/(a+c)`, giving `240` on West gate
`(256, 480, 544)` and North gate `(200, 375, 425)`. -/
def LiYe02_02_WestNorthGates : Prop :=
  (∀ a b c r : ℝ, 0 < a → 0 < b → 0 < c → a * b = (b + c) * r →
    2 * r = 2 * a * b / (b + c)) ∧
  (∀ a b c r : ℝ, 0 < a → 0 < b → 0 < c → a * b = (a + c) * r →
    2 * r = 2 * a * b / (a + c)) ∧
  ((256 : ℚ) ^ 2 + 480 ^ 2 = 544 ^ 2 ∧
    2 * (256 : ℚ) * 480 / (480 + 544) = 240 ∧
    (200 : ℚ) ^ 2 + 375 ^ 2 = 425 ^ 2 ∧
    2 * (200 : ℚ) * 375 / (200 + 425) = 240)

theorem LiYe02_02_WestNorthGates_true : LiYe02_02_WestNorthGates := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro a b c r _ hb hc harea
    have hbc : b + c ≠ 0 := by linarith
    rw [eq_div_iff hbc]
    linear_combination -2 * harea
  · intro a b c r ha _ hc harea
    have hac : a + c ≠ 0 := by linarith
    rw [eq_div_iff hac]
    linear_combination -2 * harea

/-- *Ceyuan haijing* Juan 2 Prob. 4 (L441–443): Walking `136` east and `255` south from the
town center gives hypotenuse `289` and diameter `2 * 136 * 255 / 289 = 240`. -/
def LiYe02_04_CenterWalk : Prop :=
  (∀ a b c r : ℝ, c ≠ 0 → c * r = a * b → 2 * r = 2 * a * b / c) ∧
  ((136 : ℚ) ^ 2 + 255 ^ 2 = 289 ^ 2 ∧
    2 * (136 : ℚ) * 255 / 289 = 240)

theorem LiYe02_04_CenterWalk_true : LiYe02_04_CenterWalk := by
  refine ⟨?_, by norm_num⟩
  intro a b c r hc hcr
  rw [eq_div_iff hc]
  linear_combination 2 * hcr

/-- *Ceyuan haijing* Juan 2 Probs. 11–13 (L481–495): Half-trapezoid square-root formulas
`r = √(480 * 30) = 120`, `d = √(4 * 72 * 200) = 240`, and `d = √(2 * 80 * 360) = 240`. -/
def LiYe02_11_HalfTrapezoid : Prop :=
  (480 : ℕ) * 30 = 120 ^ 2 ∧
  4 * (72 : ℕ) * 200 = 240 ^ 2 ∧
  2 * (80 : ℕ) * 360 = 240 ^ 2

theorem LiYe02_11_HalfTrapezoid_true : LiYe02_11_HalfTrapezoid := by
  unfold LiYe02_11_HalfTrapezoid
  norm_num

/-- *Ceyuan haijing* Juan 2 Prob. 14 (L503–507): First explicit *tianyuan* quadratic
`(B - r)(A - r) = 2r^2 ↔ r^2 + (A + B)r = AB`; for `B = 480, A = 200`, unique positive
root `r = 120` (`d = 240`). -/
def LiYe02_14_WestNorthTree : Prop :=
  (∀ A B r : ℝ, (B - r) * (A - r) = 2 * r ^ 2 ↔ r ^ 2 + (A + B) * r = A * B) ∧
  (∀ r : ℝ, 0 < r → (r ^ 2 + 680 * r = 96000 ↔ r = 120))

theorem LiYe02_14_WestNorthTree_true : LiYe02_14_WestNorthTree := by
  refine ⟨?_, ?_⟩
  · intro A B r
    constructor <;> intro h <;> linear_combination -h
  · intro r hr
    constructor
    · intro h
      have hfac : (r - 120) * (r + 800) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    · rintro rfl
      norm_num

/-- *Ceyuan haijing* Juan 3 Probs. 1–3 (L515–532): Bian-altitude (`B = 480`) quadratic
equations giving unique positive roots `d = 240` and `r = 120`. -/
def LiYe03_01_BianguQuadratics : Prop :=
  (2 * ((510 : ℕ) - 480) * (2 * 480) = 240 ^ 2) ∧
  (∀ d : ℝ, 0 < d → (d ^ 2 + 80 * d = 2 * 480 * 80 ↔ d = 240)) ∧
  (∀ r : ℝ, 0 < r → (r ^ 2 + 480 * r = 480 * 150 ↔ r = 120))

theorem LiYe03_01_BianguQuadratics_true : LiYe03_01_BianguQuadratics := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro d hd
    constructor
    · intro h
      have hfac : (d - 240) * (d + 320) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    · rintro rfl
      norm_num
  · intro r hr
    constructor
    · intro h
      have hfac : (r - 120) * (r + 600) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    · rintro rfl
      norm_num

/-- *Ceyuan haijing* Juan 3 Prob. 4 (L533–537): *Tianyuan* cubic `d^3 + 16 d^2 = 14745600`
(`4 * 16 * 480^2`) has unique positive real root `d = 240`. -/
def LiYe03_04_CubicTianyuan : Prop :=
  ∀ d : ℝ, 0 < d → (d ^ 3 + 16 * d ^ 2 = 4 * 16 * 480 ^ 2 ↔ d = 240)

theorem LiYe03_04_CubicTianyuan_true : LiYe03_04_CubicTianyuan := by
  intro d hd
  constructor
  · intro h
    have hfac : (d - 240) * (d ^ 2 + 256 * d + 61440) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · have hpos : 0 < d ^ 2 + 256 * d + 61440 := by nlinarith
      linarith
  · rintro rfl
    norm_num

/-- *Ceyuan haijing* Juan 3 Prob. 13 (L603–609): *Tianyuan* quartic (`kai sanchengfang`)
identity for Ming base `x` given Bian altitude `B` and Ming hypotenuse `M`, satisfied by
`x = 72` when `B = 480, M = 153`. -/
def LiYe03_13_QuarticTianyuan : Prop :=
  (∀ B M x : ℝ,
    let D := B - M
    ((D - x) ^ 2 - (x + M) ^ 2) * (M ^ 2 - x ^ 2) - (x + M) ^ 2 * x ^ 2 =
      -(x ^ 4 - 2 * D * x ^ 3 + D ^ 2 * x ^ 2 + 2 * B * M ^ 2 * x - (2 * D - B) * B * M ^ 2)) ∧
  ((72 : ℤ) ^ 4 - 654 * 72 ^ 3 + 106929 * 72 ^ 2 + 22472640 * 72 - 1955119680 = 0)

theorem LiYe03_13_QuarticTianyuan_true : LiYe03_13_QuarticTianyuan := by
  refine ⟨?_, by norm_num⟩
  intro B M x
  dsimp only
  ring

/-! ## Section 2: Yang Hui (*Xiangjie jiuzhang suanfa*, 1261 CE) — 7 problems -/

/-- *Xiangjie jiuzhang suanfa* (*Kaifang zuofa benyuan*, YLD j.16344 L901–921): Jia Xian–Yang Hui
binomial triangle recurrence, row 6 `[1, 6, 15, 20, 15, 6, 1]`, and `(a + b)^6` expansion. -/
def YangHuiXJ_KaifangPascal : Prop :=
  (∀ n k : ℕ, Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1)) ∧
  (Nat.choose 6 0 = 1 ∧ Nat.choose 6 1 = 6 ∧ Nat.choose 6 2 = 15 ∧
   Nat.choose 6 3 = 20 ∧ Nat.choose 6 4 = 15 ∧ Nat.choose 6 5 = 6 ∧ Nat.choose 6 6 = 1) ∧
  (∀ a b : ℤ, (a + b) ^ 6 =
    a ^ 6 + 6 * a ^ 5 * b + 15 * a ^ 4 * b ^ 2 + 20 * a ^ 3 * b ^ 3 +
    15 * a ^ 2 * b ^ 4 + 6 * a * b ^ 5 + b ^ 6)

theorem YangHuiXJ_KaifangPascal_true : YangHuiXJ_KaifangPascal := by
  refine ⟨fun n k => Nat.choose_succ_succ n k, ?_, ?_⟩
  · decide
  · intro a b; ring

/-- *Xiangjie jiuzhang suanfa* (YLD j.16344 L1541–1555): Fourth root of `1,336,336` is `34`,
matching both two successive square roots (`1156^2`) and the Horner/binomial `(30 + 4)^4` sum. -/
def YangHuiXJ_FourthRoot1336336 : Prop :=
  (34 : ℕ) ^ 4 = 1336336 ∧
  (34 : ℕ) ^ 2 = 1156 ∧
  (1156 : ℕ) ^ 2 = 1336336 ∧
  (30 : ℕ) ^ 4 + 4 * 30 ^ 3 * 4 + 6 * 30 ^ 2 * 4 ^ 2 + 4 * 30 * 4 ^ 3 + 4 ^ 4 = 1336336

theorem YangHuiXJ_FourthRoot1336336_true : YangHuiXJ_FourthRoot1336336 := by
  unfold YangHuiXJ_FourthRoot1336336
  norm_num

/-- *Xiangjie jiuzhang suanfa* (YLD j.16344 L1217–1223): Cube root of `1,860,867` is `123`,
matching Yang Hui's three-digit geometric dissection `(100 + 20 + 3)^3`. -/
def YangHuiXJ_CubeRoot1860867 : Prop :=
  (123 : ℕ) ^ 3 = 1860867 ∧
  (100 : ℕ) ^ 3 + (3 * 100 ^ 2 * 20 + 3 * 100 * 20 ^ 2 + 20 ^ 3) +
    (3 * 120 ^ 2 * 3 + 3 * 120 * 3 ^ 2 + 3 ^ 3) = 1860867

theorem YangHuiXJ_CubeRoot1860867_true : YangHuiXJ_CubeRoot1860867 := by
  unfold YangHuiXJ_CubeRoot1860867
  norm_num

/-- *Xiangjie jiuzhang suanfa* (YLD j.16344 L1407–1425): Classical Nine Chapters sphere
volume formula `V = (9/16) d^3` equals exact Euclidean volume `(π/6) d^3` — FALSE. -/
def YangHuiXJ_SphereNineSixteenths : Prop :=
  ∀ d : ℝ, 0 < d → (9 / 16 : ℝ) * d ^ 3 = (Real.pi / 6) * d ^ 3

theorem YangHuiXJ_SphereNineSixteenths_false : ¬ YangHuiXJ_SphereNineSixteenths := by
  intro h
  have h1 := h 1 (by norm_num)
  norm_num at h1
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  linarith

/-- *Xiangjie jiuzhang suanfa* (*Shanggong duoji*): Triangular pyramid pile (*sanjiao duo*)
`6 * ∑_{k=1}^n k(k+1)/2 = n(n+1)(n+2)`. -/
def YangHuiXJ_DuojiTriangular : Prop :=
  ∀ n : ℕ, 6 * (∑ k ∈ Finset.range n, (k + 1) * (k + 2) / 2) = n * (n + 1) * (n + 2)

theorem YangHuiXJ_DuojiTriangular_true : YangHuiXJ_DuojiTriangular := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have ht : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := two_mul_tri (m + 1)
    have h6 : 6 * ((m + 1) * (m + 2) / 2) = 3 * (2 * ((m + 1) * (m + 2) / 2)) := by ring
    rw [h6, ht]
    ring

/-- *Xiangjie jiuzhang suanfa* (*Shanggong duoji*): Square pyramid pile (*siyu duo*)
`6 * ∑_{k=1}^n k^2 = n(n+1)(2n+1)`. -/
def YangHuiXJ_DuojiSquare : Prop :=
  ∀ n : ℕ, 6 * (∑ k ∈ Finset.range n, (k + 1) ^ 2) = n * (n + 1) * (2 * n + 1)

theorem YangHuiXJ_DuojiSquare_true : YangHuiXJ_DuojiSquare := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- *Xiangjie jiuzhang suanfa* (*Shanggong duoji*): Rectangular frustum pile (*fangduo / chutong*)
of height `h = m + 1` with top `a × b` and bottom `(a + m) × (b + m)`. -/
def YangHuiXJ_DuojiFrustum : Prop :=
  ∀ a b h : ℕ, 1 ≤ h →
    let c := a + (h - 1)
    let d := b + (h - 1)
    6 * (∑ k ∈ Finset.range h, (a + k) * (b + k)) =
      h * ((2 * a + c) * b + (2 * c + a) * d + (d - b))

theorem YangHuiXJ_DuojiFrustum_true : YangHuiXJ_DuojiFrustum := by
  intro a b h hh
  cases h with
  | zero => omega
  | succ m =>
    clear hh
    dsimp only
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    induction m with
    | zero =>
      simp
      ring
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

/-! ## Section 3: Yang Hui (*Riyong suanfa*, 1262 CE) — 5 problems -/

/-- *Riyong suanfa* Probs. 1–2 (Lam 1972, p. 373): Nominal weight at 80% tare (`w * 5/4 = 10w / 8`),
giving `112 → 140` and `313 → 391 + 4/16`. -/
def YangHuiRY01_NominalWeight : Prop :=
  (∀ w : ℚ, w * (5 / 4) = 10 * w / 8) ∧
  ((112 : ℚ) * (5 / 4) = 140) ∧
  ((313 : ℚ) * (5 / 4) = 391 + 4 / 16)

theorem YangHuiRY01_NominalWeight_true : YangHuiRY01_NominalWeight := by
  refine ⟨fun w => by ring, by norm_num, by norm_num⟩

/-- *Riyong suanfa* Probs. 4–5 (Lam 1972, p. 375): Inverse nominal-to-actual conversion (`8/10`),
giving `140 → 112` and `391 + 4/16 → 313`. -/
def YangHuiRY04_InverseWeight : Prop :=
  (∀ w : ℚ, (w * (5 / 4)) * (8 / 10) = w) ∧
  ((140 : ℚ) * (8 / 10) = 112) ∧
  (((391 : ℚ) + 4 / 16) * (8 / 10) = 313)

theorem YangHuiRY04_InverseWeight_true : YangHuiRY04_InverseWeight := by
  refine ⟨fun w => by ring, by norm_num, by norm_num⟩

/-- *Riyong suanfa* Prob. 6 (Lam 1972, pp. 376–379): Division by 16 via four repeated halvings,
with worked value `6800 / 16 = 3400 / 8 = 425`. -/
def YangHuiRY06_HalvingDiv16 : Prop :=
  (∀ p : ℚ, (((p / 2) / 2) / 2) / 2 = p / 16) ∧
  ((6800 : ℚ) / 16 = 425 ∧ (3400 : ℚ) / 8 = 425)

theorem YangHuiRY06_HalvingDiv16_true : YangHuiRY06_HalvingDiv16 := by
  refine ⟨fun p => by ring, by norm_num⟩

/-- *Riyong suanfa* Probs. 7–8 (Lam 1972, p. 379): Compound *jin–liang* unit pricing for
`37 jin 9 liang` at `1120 wen/jin` = `42,070 wen`. -/
def YangHuiRY07_UnitPricing : Prop :=
  (37 : ℕ) * 16 + 9 = 601 ∧
  (601 : ℚ) * 1120 / 16 = 42070

theorem YangHuiRY07_UnitPricing_true : YangHuiRY07_UnitPricing := by
  unfold YangHuiRY07_UnitPricing
  norm_num

/-- *Riyong suanfa* Prob. 10 (YLD j.16343 L531–537; Lam 1972, p. 380): Two-price mixture rule
and worked pulse (`785 wen/shi`) + wheat (`1160 wen/shi`) purchase of `300 shi` for `297,000 wen`
giving `136 shi` pulse and `164 shi` wheat. -/
def YangHuiRY10_PulseWheatMixture : Prop :=
  (∀ N M p1 p2 x y : ℚ, p1 ≠ p2 → x + y = N → p1 * x + p2 * y = M →
    y = (M - p1 * N) / (p2 - p1) ∧ x = N - y) ∧
  ((136 : ℕ) + 164 = 300 ∧ 785 * 136 + 1160 * 164 = 297000)

theorem YangHuiRY10_PulseWheatMixture_true : YangHuiRY10_PulseWheatMixture := by
  refine ⟨?_, by norm_num⟩
  intro N M p1 p2 x y hne hsum hcost
  have hsub : p2 - p1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  constructor
  · rw [eq_div_iff hsub]
    linear_combination hcost - p1 * hsum
  · linear_combination hsum

/-! ## Section 4: al-Bīrūnī (*Istikhrāj al-awtār*, c. 1020–1030 CE) — 9 problems -/

/-- *Istikhrāj al-awtār*, First Claim (Hyderabad 1948, pp. 3–22): Archimedes's Broken-Chord
Theorem `2 * crd(R, γ) * cos(δ/2) = crd(R, γ + δ) + crd(R, γ - δ)`. -/
def Biruni01_BrokenChord : Prop :=
  ∀ R γ δ : ℝ,
    2 * (crd R γ * Real.cos (δ / 2)) = crd R (γ + δ) + crd R (γ - δ)

theorem Biruni01_BrokenChord_true : Biruni01_BrokenChord := by
  intro R γ δ
  unfold crd
  have h1 : (γ + δ) / 2 = γ / 2 + δ / 2 := by ring
  have h2 : (γ - δ) / 2 = γ / 2 - δ / 2 := by ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

/-- *Istikhrāj al-awtār*, Second Claim (Hyderabad 1948, pp. 23–40): Chord-product identity
`crd(R, α) * crd(R, β) + crd(R, (α - β)/2)^2 = crd(R, (α + β)/2)^2` and sine form. -/
def Biruni02_ChordProduct : Prop :=
  (∀ R α β : ℝ,
    crd R α * crd R β + crd R ((α - β) / 2) ^ 2 = crd R ((α + β) / 2) ^ 2) ∧
  (∀ x y : ℝ,
    Real.sin x * Real.sin y + Real.sin ((x - y) / 2) ^ 2 = Real.sin ((x + y) / 2) ^ 2)

theorem Biruni02_ChordProduct_true : Biruni02_ChordProduct := by
  have hsine : ∀ x y : ℝ,
      Real.sin x * Real.sin y + Real.sin ((x - y) / 2) ^ 2 = Real.sin ((x + y) / 2) ^ 2 := by
    intro x y
    have hx : x = (x + y) / 2 + (x - y) / 2 := by ring
    have hy : y = (x + y) / 2 - (x - y) / 2 := by ring
    have hmul := sin_add_mul_sin_sub ((x + y) / 2) ((x - y) / 2)
    rw [← hx, ← hy] at hmul
    linear_combination hmul
  refine ⟨?_, hsine⟩
  intro R α β
  unfold crd
  have h := hsine (α / 2) (β / 2)
  have h1 : (α - β) / 2 / 2 = (α / 2 - β / 2) / 2 := by ring
  have h2 : (α + β) / 2 / 2 = (α / 2 + β / 2) / 2 := by ring
  rw [h1, h2]
  linear_combination (4 * R ^ 2) * h

/-- *Istikhrāj al-awtār* (Hyderabad 1948, pp. 58–61): Heron–Archimedes triangle area formula
`A^2 = s (s - a) (s - b) (s - c)` derived from Law of Cosines and `A = (1/2) ab sin γ`. -/
def Biruni03_HeronArea : Prop :=
  ∀ a b c γ A : ℝ,
    c ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos γ →
    A = (1 / 2) * a * b * Real.sin γ →
    let s := (a + b + c) / 2
    A ^ 2 = s * (s - a) * (s - b) * (s - c)

theorem Biruni03_HeronArea_true : Biruni03_HeronArea := by
  intro a b c γ A hcos hA
  dsimp only
  rw [hA]
  have hs := Real.sin_sq_add_cos_sq γ
  linear_combination
    (a ^ 2 * b ^ 2 / 4) * hs -
    ((a ^ 2 + b ^ 2 - c ^ 2 + 2 * a * b * Real.cos γ) / 16) * hcos

/-- *Istikhrāj al-awtār* (Hyderabad 1948, pp. 62–64, al-Shannī's proof): Brahmagupta's cyclic
quadrilateral area formula `A^2 = (s - a)(s - b)(s - c)(s - d)`. -/
def Biruni04_BrahmaguptaCyclic : Prop :=
  ∀ a b c d e α A : ℝ,
    e ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos α →
    e ^ 2 = c ^ 2 + d ^ 2 - 2 * c * d * Real.cos (Real.pi - α) →
    A = (1 / 2) * a * b * Real.sin α + (1 / 2) * c * d * Real.sin (Real.pi - α) →
    let s := (a + b + c + d) / 2
    A ^ 2 = (s - a) * (s - b) * (s - c) * (s - d)

theorem Biruni04_BrahmaguptaCyclic_true : Biruni04_BrahmaguptaCyclic := by
  intro a b c d e α A he1 he2 hA
  dsimp only
  have hcp : Real.cos (Real.pi - α) = -Real.cos α := by
    rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]
    ring
  have hsp : Real.sin (Real.pi - α) = Real.sin α := by
    rw [Real.sin_sub, Real.sin_pi, Real.cos_pi]
    ring
  rw [hcp] at he2
  rw [hsp] at hA
  have hdiff : 2 * (a * b + c * d) * Real.cos α = a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 := by
    linear_combination he1 - he2
  rw [hA]
  have hs := Real.sin_sq_add_cos_sq α
  linear_combination
    ((a * b + c * d) ^ 2 / 4) * hs -
    ((2 * (a * b + c * d) * Real.cos α + (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2)) / 16) * hdiff

/-- *Istikhrāj al-awtār* (Hyderabad 1948, p. 86): Supplementary chord Pythagorean identity
`crd(R, α)^2 + crd(R, π - α)^2 = (2R)^2` and factored half-chord form. -/
def Biruni05_ChordSupplement : Prop :=
  ∀ R α : ℝ,
    crd R α ^ 2 + crd R (Real.pi - α) ^ 2 = (2 * R) ^ 2 ∧
    (crd R (Real.pi - α) / 2) ^ 2 =
      ((2 * R + crd R α) / 2) * ((2 * R - crd R α) / 2)

theorem Biruni05_ChordSupplement_true : Biruni05_ChordSupplement := by
  intro R α
  have hpyth : crd R α ^ 2 + crd R (Real.pi - α) ^ 2 = (2 * R) ^ 2 := by
    rw [crd_supp]
    unfold crd
    have hs := Real.sin_sq_add_cos_sq (α / 2)
    linear_combination (4 * R ^ 2) * hs
  refine ⟨hpyth, ?_⟩
  linear_combination (1 / 4 : ℝ) * hpyth

/-- *Istikhrāj al-awtār* (Hyderabad 1948, p. 88): Chord of the half-arc
`crd(R, α/2)^2 = R * (2R - crd(R, π - α))`. -/
def Biruni06_ChordHalfArc : Prop :=
  ∀ R α : ℝ, crd R (α / 2) ^ 2 = R * (2 * R - crd R (Real.pi - α))

theorem Biruni06_ChordHalfArc_true : Biruni06_ChordHalfArc := by
  intro R α
  rw [crd_supp]
  unfold crd
  have h1 : α / 2 = α / 4 + α / 4 := by ring
  have h2 : α / 2 / 2 = α / 4 := by ring
  rw [h2, h1, Real.cos_add]
  have hs := Real.sin_sq_add_cos_sq (α / 4)
  linear_combination (2 * R ^ 2) * hs

/-- *Istikhrāj al-awtār* (Hyderabad 1948, pp. 96–98): Ptolemy's chord addition and subtraction
theorems. -/
def Biruni07_PtolemySumDiff : Prop :=
  ∀ R α β : ℝ,
    2 * R * crd R (α + β) =
      crd R α * crd R (Real.pi - β) + crd R β * crd R (Real.pi - α) ∧
    2 * R * crd R (α - β) =
      crd R α * crd R (Real.pi - β) - crd R β * crd R (Real.pi - α)

theorem Biruni07_PtolemySumDiff_true : Biruni07_PtolemySumDiff := by
  intro R α β
  rw [crd_supp R β, crd_supp R α]
  unfold crd
  have h1 : (α + β) / 2 = α / 2 + β / 2 := by ring
  have h2 : (α - β) / 2 = α / 2 - β / 2 := by ring
  constructor
  · rw [h1, Real.sin_add]; ring
  · rw [h2, Real.sin_sub]; ring

/-- *Istikhrāj al-awtār* (Hyderabad 1948, pp. 98–99): Product of chords of sum and difference
of two arcs equals the difference of squared chords. -/
def Biruni08_SumDiffProduct : Prop :=
  ∀ R α β : ℝ, crd R (α + β) * crd R (α - β) = crd R α ^ 2 - crd R β ^ 2

theorem Biruni08_SumDiffProduct_true : Biruni08_SumDiffProduct := by
  intro R α β
  unfold crd
  have h1 : (α + β) / 2 = α / 2 + β / 2 := by ring
  have h2 : (α - β) / 2 = α / 2 - β / 2 := by ring
  rw [h1, h2]
  have hmul := sin_add_mul_sin_sub (α / 2) (β / 2)
  linear_combination (4 * R ^ 2) * hmul

/-- *Istikhrāj al-awtār* (Hyderabad 1948, pp. 86, 103): Regular hexagon, decagon, and pentagon
chord identities (`s10^2 + R*s10 = R^2` and `s5^2 = s6^2 + s10^2`). -/
def Biruni09_DecagonPentagonChords : Prop :=
  ∀ R : ℝ, 0 < R →
    let s6 := R
    let s10 := R * (Real.sqrt 5 - 1) / 2
    s10 ^ 2 + R * s10 = R ^ 2 ∧
    s6 ^ 2 + s10 ^ 2 = R ^ 2 * (5 - Real.sqrt 5) / 2

theorem Biruni09_DecagonPentagonChords_true : Biruni09_DecagonPentagonChords := by
  intro R _
  dsimp only
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · linear_combination (R ^ 2 / 4) * h5
  · linear_combination (R ^ 2 / 4) * h5

/-! ## Section 5: Abraham bar Ḥiyya (*Liber Embadorum*, 1116/1145 CE) — 9 problems -/

/-- *Liber Embadorum* Ch. II Pt. 1 §10 (Curtze 1902, pp. 34–36): First canonical quadratic
`x^2 - bx = c ↔ (x - b/2)^2 = c + (b/2)^2`; worked `x^2 - 4x = 21 → x = 7, x^2 = 49`. -/
def BarHiyya_2_1_10_QuadSub : Prop :=
  (∀ x b c : ℝ, x ^ 2 - b * x = c ↔ (x - b / 2) ^ 2 = c + (b / 2) ^ 2) ∧
  (∀ x : ℝ, 0 < x → (x ^ 2 - 4 * x = 21 ↔ x = 7)) ∧
  ((7 : ℕ) ^ 2 = 49)

theorem BarHiyya_2_1_10_QuadSub_true : BarHiyya_2_1_10_QuadSub := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x b c
    constructor <;> intro h <;> linear_combination h
  · intro x hx
    constructor
    · intro h
      have hfac : (x - 7) * (x + 3) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    · rintro rfl
      norm_num

/-- *Liber Embadorum* Ch. II Pt. 1 §11 (Curtze 1902, pp. 36–39): Second canonical quadratic
`x^2 + bx = c ↔ (x + b/2)^2 = c + (b/2)^2`; worked `x^2 + 4x = 77 → x = 7, x^2 = 49`. -/
def BarHiyya_2_1_11_QuadAdd : Prop :=
  (∀ x b c : ℝ, x ^ 2 + b * x = c ↔ (x + b / 2) ^ 2 = c + (b / 2) ^ 2) ∧
  (∀ x : ℝ, 0 < x → (x ^ 2 + 4 * x = 77 ↔ x = 7)) ∧
  ((7 : ℕ) ^ 2 = 49)

theorem BarHiyya_2_1_11_QuadAdd_true : BarHiyya_2_1_11_QuadAdd := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x b c
    constructor <;> intro h <;> linear_combination h
  · intro x hx
    constructor
    · intro h
      have hfac : (x - 7) * (x + 11) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    · rintro rfl
      norm_num

/-- *Liber Embadorum* Ch. II Pt. 1 §12 (Curtze 1902, pp. 38–41): Third canonical quadratic
`4x - x^2 = 3` has both roots `x = 1` and `x = 3`, and general `x^2 + c = bx` (`c < (b/2)^2`)
has two distinct real roots `b/2 ± √((b/2)^2 - c)`. -/
def BarHiyya_2_1_12_QuadTwoRoots : Prop :=
  (4 * (1 : ℚ) - 1 ^ 2 = 3 ∧ 4 * (3 : ℚ) - 3 ^ 2 = 3) ∧
  (∀ b c : ℝ, c < (b / 2) ^ 2 →
    let r := Real.sqrt ((b / 2) ^ 2 - c)
    let x1 := b / 2 - r
    let x2 := b / 2 + r
    x1 ^ 2 + c = b * x1 ∧ x2 ^ 2 + c = b * x2 ∧ x1 < x2)

theorem BarHiyya_2_1_12_QuadTwoRoots_true : BarHiyya_2_1_12_QuadTwoRoots := by
  refine ⟨by norm_num, ?_⟩
  intro b c hlt
  dsimp only
  have hpos : 0 < (b / 2) ^ 2 - c := sub_pos.mpr hlt
  have hsq : Real.sqrt ((b / 2) ^ 2 - c) ^ 2 = (b / 2) ^ 2 - c := Real.sq_sqrt (le_of_lt hpos)
  have hrpos : 0 < Real.sqrt ((b / 2) ^ 2 - c) := Real.sqrt_pos.mpr hpos
  refine ⟨?_, ?_, by linarith⟩
  · linear_combination hsq
  · linear_combination hsq

/-- *Liber Embadorum* Ch. II Pt. 1 §§12, 16–17 (Curtze 1902, pp. 40–48): Rectangle with
`x + y = 14, xy = 48` solved by `(8, 6)`, and discriminant impossibility `(S/2)^2 < A → ¬ ∃ x y,
x + y = S ∧ x * y = A` (specifically `S = 13, A = 48`). -/
def BarHiyya_2_1_16_RectSumImposs : Prop :=
  ((8 : ℚ) + 6 = 14 ∧ (8 : ℚ) * 6 = 48) ∧
  (∀ S A : ℝ, (S / 2) ^ 2 < A → ¬ ∃ x y : ℝ, x + y = S ∧ x * y = A) ∧
  (¬ ∃ x y : ℝ, x + y = 13 ∧ x * y = 48)

theorem BarHiyya_2_1_16_RectSumImposs_true : BarHiyya_2_1_16_RectSumImposs := by
  have himp : ∀ S A : ℝ, (S / 2) ^ 2 < A → ¬ ∃ x y : ℝ, x + y = S ∧ x * y = A := by
    intro S A hlt ⟨x, y, hsum, hprod⟩
    have hsq : (x - y) ^ 2 = S ^ 2 - 4 * A := by
      linear_combination (x + y + S) * hsum - 4 * hprod
    have hnn : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
    have hq : (S / 2) ^ 2 = S ^ 2 / 4 := by ring
    linarith
  refine ⟨by norm_num, himp, himp 13 48 (by norm_num)⟩

/-- *Liber Embadorum* Ch. II Pt. 1 §§14–18 (Curtze 1902, pp. 42–49): Rectangle from diagonal
and area: `(x - y)^2 = d^2 - 2A` and `(x + y)^2 = d^2 + 2A`; worked `d = 10, A = 48 → (8, 6)`. -/
def BarHiyya_2_1_18_RectDiagArea : Prop :=
  (∀ x y d A : ℝ, x ^ 2 + y ^ 2 = d ^ 2 → x * y = A →
    (x - y) ^ 2 = d ^ 2 - 2 * A ∧ (x + y) ^ 2 = d ^ 2 + 2 * A) ∧
  ((8 : ℚ) ^ 2 + 6 ^ 2 = 10 ^ 2 ∧ (8 : ℚ) * 6 = 48)

theorem BarHiyya_2_1_18_RectDiagArea_true : BarHiyya_2_1_18_RectDiagArea := by
  refine ⟨?_, by norm_num⟩
  intro x y d A hdiag harea
  constructor
  · linear_combination hdiag - 2 * harea
  · linear_combination hdiag + 2 * harea

/-- *Liber Embadorum* Ch. II Pt. 1 §19 (Curtze 1902, pp. 48–49): Rhombus from diagonals
`s^2 = (d1/2)^2 + (d2/2)^2`, area `d1 * d2 / 2`; worked `d1 = 16, d2 = 12 → s = 10, A = 96`. -/
def BarHiyya_2_1_19_RhombusDiags : Prop :=
  (∀ d1 d2 : ℝ, 4 * ((d1 / 2) * (d2 / 2) / 2) = d1 * d2 / 2) ∧
  (((16 : ℚ) / 2) ^ 2 + (12 / 2) ^ 2 = 10 ^ 2 ∧ (16 : ℚ) * 12 / 2 = 96)

theorem BarHiyya_2_1_19_RhombusDiags_true : BarHiyya_2_1_19_RhombusDiags := by
  refine ⟨fun d1 d2 => by ring, by norm_num⟩

/-- *Liber Embadorum* Ch. II Pt. 2 §§13–16 (Curtze 1902, pp. 64–68): Acute triangle altitude
projection `x = (a^2 + b^2 - c^2)/(2b)` and worked `(13, 14, 15)` triangle (`x = 5, h = 12, A = 84`). -/
def BarHiyya_2_2_14_Scalene13_14_15 : Prop :=
  (∀ a b c x h : ℝ, b ≠ 0 → x ^ 2 + h ^ 2 = a ^ 2 → (b - x) ^ 2 + h ^ 2 = c ^ 2 →
    x = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * b)) ∧
  ((5 : ℚ) ^ 2 + 12 ^ 2 = 13 ^ 2 ∧ ((14 : ℚ) - 5) ^ 2 + 12 ^ 2 = 15 ^ 2 ∧
    (1 / 2 : ℚ) * 14 * 12 = 84)

theorem BarHiyya_2_2_14_Scalene13_14_15_true : BarHiyya_2_2_14_Scalene13_14_15 := by
  refine ⟨?_, by norm_num⟩
  intro a b c x h hb h1 h2
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  rw [eq_div_iff h2b]
  linear_combination h1 - h2

/-- *Liber Embadorum* Ch. II Pt. 4 §§1–2 (Curtze 1902, pp. 96–98): Exact circle circumference
`C = (22/7) d` and area `A = (11/14) d^2` (equivalent to `π = 22/7`) — FALSE. -/
def BarHiyya_2_4_01_Pi22_7 : Prop :=
  ∀ d : ℝ, 0 < d → Real.pi * d = (22 / 7 : ℝ) * d

theorem BarHiyya_2_4_01_Pi22_7_false : ¬ BarHiyya_2_4_01_Pi22_7 := by
  intro h
  have h1 := h 1 (by norm_num)
  norm_num at h1
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  linarith

/-- *Liber Embadorum* Ch. II Pt. 4 §11 (Curtze 1902, pp. 102–103): Circle diameter from
segment chord `c` and sagitta `h`: `h (d - h) = (c/2)^2 → d = (c/2)^2 / h + h`; worked
`c = 8, h = 2 → d = 10`. -/
def BarHiyya_2_4_11_SegmentDiameter : Prop :=
  (∀ c h d : ℝ, h ≠ 0 → h * (d - h) = (c / 2) ^ 2 → d = (c / 2) ^ 2 / h + h) ∧
  (((8 : ℚ) / 2) ^ 2 / 2 + 2 = 10)

theorem BarHiyya_2_4_11_SegmentDiameter_true : BarHiyya_2_4_11_SegmentDiameter := by
  refine ⟨?_, by norm_num⟩
  intro c h d hh hch
  have h1 : (c / 2) ^ 2 + h * h = d * h := by linear_combination -hch
  have h2 : (c / 2) ^ 2 / h + h = ((c / 2) ^ 2 + h * h) / h := by
    field_simp [hh]
  rw [h2, h1]
  field_simp [hh]

end OldestOpen1277.Wave5Classics
