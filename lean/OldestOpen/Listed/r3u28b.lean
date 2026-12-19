import Mathlib

/-!
# Theodosius, *Sphaerica* II.7 – III.8 (unit r3u28, half b)

Conventions (definitions of Theodosius' objects, R15):
* Space is `E3 := EuclideanSpace ℝ (Fin 3)`. A sphere has centre `O` and radius `r > 0`.
* A circle on the sphere is the section of the sphere by a plane `{P | ⟪P - O, n⟫ = d}` with
  `n` a unit vector and `|d| < r` (non-degenerate, R1): `OnC O r n d P`. Its centre is
  `ctr O n d = O + d • n`, its radius `√(r² - d²)`; its poles are `O + r • n` and `O - r • n`.
  A great circle is one with `d = 0`. Parallel circles are written with the same normal `n`
  (every plane parallel to `{⟪x, n⟫ = d}` is `{⟪x, n⟫ = d'}`); equal circles have equal `|d|`,
  and the greater circle has the smaller `|d|`. The greatest of the parallels is `d = 0`.
  When a visible pole is spoken of, it is `O + r • n`.
* Two circles on the sphere touch when they have exactly one common point (`Touch`); a great
  circle cuts a circle when they have two distinct common points (`Cuts`).
* A great circle is oblique to (inclined to) circles of axis `n` when it neither passes through
  their poles nor is parallel to them (`Oblq`; for II.8 the text glosses oblique as "not through
  the poles"; the parallel case is excluded as the natural reading, R8).
* Arcs: similar arcs are arcs with equal central angles (`InnerProductGeometry.angle` at the
  circle's centre); equal arcs of equal circles are compared by their chords. `arcM C A B M` is
  the angular measure of the arc `AB` of the circle with centre `C` that contains `M`.
  An open segment of a circle is greater than a semicircle when it contains two diametrically
  opposite points of the circle (`GtSemi`); it is less than a semicircle when the complementary
  segment is greater.
* The inclination of two planes through `O` with unit normals `k, m` (Euclid XI def. 6, the
  acute dihedral angle) is `incl k m = arccos |⟪k, m⟫|`; "more inclined" means a smaller
  inclination. The height of a point `P` above the plane through `O` with unit normal `m` is
  `|⟪P - O, m⟫|`.
* Orientation in space (needed to say "in the same sense", "on the same side of a plane through
  two given directions") is the sign of the triple product `trip u v w = det [u; v; w]`;
  `rot n θ` is the rotation by `θ` about the axis `n`.
* Plane figures in space (III.1, III.2, II.11, II.12): a circle with centre `C`, radius `R`,
  unit normal `g`. A segment of a circle set up on a chord `PQ` (or a diameter) lies in a plane
  through `PQ` containing a unit direction `w ⟂ PQ` (upright: `w = g`); its circle has centre
  `M + κ • w` (`M` the midpoint), and the segment is the part on the side `⟪· - M, w⟫ > 0`;
  `κ ≤ 0` says it is not greater than a semicircle. Equal segments on equal chords have equal
  `κ`. A point dividing its arc unequally is nearer (in chord) to one end.
* Constructions on the sphere (II.14, II.15): no notion of constructibility in space is
  available, so the construction claims assert only that the required great circle exists.
-/

noncomputable section

namespace OldestOpen.Listed.r3u28

open Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace Hb

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `P` lies on the circle cut from the sphere (centre `O`, radius `r`) by `⟪P - O, n⟫ = d`. -/
def OnC (O : E3) (r : ℝ) (n : E3) (d : ℝ) (P : E3) : Prop :=
  ‖P - O‖ = r ∧ ⟪P - O, n⟫ = d

/-- Centre of the circle `⟪P - O, n⟫ = d`. -/
def ctr (O n : E3) (d : ℝ) : E3 := O + d • n

/-- Two circles on the sphere touch: exactly one common point. -/
def Touch (O : E3) (r : ℝ) (n₁ : E3) (d₁ : ℝ) (n₂ : E3) (d₂ : ℝ) : Prop :=
  ∃! P, OnC O r n₁ d₁ P ∧ OnC O r n₂ d₂ P

/-- Two circles on the sphere cut one another: two distinct common points. -/
def Cuts (O : E3) (r : ℝ) (n₁ : E3) (d₁ : ℝ) (n₂ : E3) (d₂ : ℝ) : Prop :=
  ∃ P Q, P ≠ Q ∧ OnC O r n₁ d₁ P ∧ OnC O r n₂ d₂ P ∧ OnC O r n₁ d₁ Q ∧ OnC O r n₂ d₂ Q

/-- The great circle with unit normal `m` is oblique to the circles with axis `n`. -/
def Oblq (m n : E3) : Prop := ⟪m, n⟫ ≠ 0 ∧ m ≠ n ∧ m ≠ -n

/-- `y` and `x` lie on the same half of a great circle through the poles `±n`. -/
def SameHalf (n x y : E3) : Prop :=
  ∃ t : ℝ, 0 < t ∧ y - ⟪y, n⟫ • n = t • (x - ⟪x, n⟫ • n)

/-- Triple product `det [u; v; w]`. -/
def trip (u v w : E3) : ℝ :=
  u.ofLp 0 * (v.ofLp 1 * w.ofLp 2 - v.ofLp 2 * w.ofLp 1)
    - u.ofLp 1 * (v.ofLp 0 * w.ofLp 2 - v.ofLp 2 * w.ofLp 0)
    + u.ofLp 2 * (v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0)

/-- Cross product. -/
def cross (u v : E3) : E3 :=
  WithLp.toLp 2 ![u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1,
    u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2, u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0]

/-- Rotation by `θ` about the unit axis `n` (Rodrigues). -/
def rot (n : E3) (θ : ℝ) (x : E3) : E3 :=
  Real.cos θ • x + Real.sin θ • cross n x + ((1 - Real.cos θ) * ⟪n, x⟫) • n

/-- Inclination (acute dihedral angle) of the planes through the centre with unit normals
`k`, `m`. -/
def incl (k m : E3) : ℝ := Real.arccos |⟪k, m⟫|

/-- The open segment of the circle `(n, d)` lying on the side `⟪P - O, m⟫ > 0`. -/
def Seg (O : E3) (r : ℝ) (n : E3) (d : ℝ) (m : E3) : Set E3 :=
  {P | OnC O r n d P ∧ 0 < ⟪P - O, m⟫}

/-- A segment of a circle with centre `C` is greater than a semicircle. -/
def GtSemi (S : Set E3) (C : E3) : Prop := ∃ P ∈ S, C + (C - P) ∈ S

/-- The open semicircle of the great circle `m` on the side `⟪P - O, w⟫ > 0`. -/
def Semi (O : E3) (r : ℝ) (m w : E3) : Set E3 := {P | OnC O r m 0 P ∧ 0 < ⟪P - O, w⟫}

/-- Angular measure of the arc `AB` (circle centre `C`) that contains `M`. -/
def arcM (C A B M : E3) : ℝ :=
  if 0 < ⟪M - midpoint ℝ A B, C - midpoint ℝ A B⟫ then 2 * π - angle (A - C) (B - C)
  else angle (A - C) (B - C)

/-- Point of the plane through the diameter `E E'` (centre `C`) perpendicular to the circle
with unit normal `g`. -/
def upX (C E g : E3) (a b : ℝ) : E3 := C + a • (E - C) + b • g

/-- `upX C E g a b` lies on the upright segment set up on the diameter through `E`, whose circle
has centre `C + κ • g`. -/
def UpPt (C E g : E3) (κ a b : ℝ) : Prop :=
  ‖upX C E g a b - (C + κ • g)‖ = ‖E - (C + κ • g)‖ ∧ 0 < ⟪upX C E g a b - C, g⟫

/-- `Y` lies on the circle with centre `C`, radius `R`, unit normal `g`. -/
def OnCirc (C g : E3) (R : ℝ) (Y : E3) : Prop := ‖Y - C‖ = R ∧ ⟪Y - C, g⟫ = 0

/-- `Y` lies on the arc `PD` (not greater than a semicircle) of that circle. -/
def OnArc (C g : E3) (R : ℝ) (P D Y : E3) : Prop :=
  OnCirc C g R Y ∧ angle (P - C) (Y - C) + angle (Y - C) (D - C) = angle (P - C) (D - C)

/-- Point of the plane through the chord `PQ` containing the direction `w`. -/
def stX (P Q w : E3) (a b : ℝ) : E3 := midpoint ℝ P Q + a • (Q - P) + b • w

/-- `P` lies on the oblique great circle `q`, not below the greatest parallel, on the side
`trip n q (P - O) ≥ 0` of the plane through the axis and `q` (a quadrant). -/
def Quad (O : E3) (r : ℝ) (n q P : E3) : Prop :=
  OnC O r q 0 P ∧ 0 ≤ ⟪P - O, n⟫ ∧ 0 ≤ trip n q (P - O)

/-- `P₀P₁`, `P₁P₂` are equal successive arcs of a great circle with centre `O`. -/
def Succ (O P₀ P₁ P₂ : E3) : Prop :=
  P₀ ≠ P₁ ∧ dist P₀ P₁ = dist P₁ P₂ ∧
    angle (P₀ - O) (P₁ - O) + angle (P₁ - O) (P₂ - O) = angle (P₀ - O) (P₂ - O)

lemma onC_refl (O P m : E3) (r e : ℝ) : OnC O r m e (O - (P - O)) ↔ OnC O r m (-e) P := by
  have h : O - (P - O) - O = -(P - O) := by abel
  simp only [OnC, h, norm_neg, inner_neg_left]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

lemma touch_neg {O m n : E3} {r d : ℝ} (h : Touch O r m 0 n d) : Touch O r m 0 n (-d) := by
  obtain ⟨P, ⟨h1, h2⟩, hu⟩ := h
  refine ⟨O - (P - O), ⟨?_, ?_⟩, ?_⟩
  · rw [onC_refl]; simpa using h1
  · rw [onC_refl, neg_neg]; exact h2
  · rintro Q ⟨q1, q2⟩
    have : O - (Q - O) = P :=
      hu _ ⟨by rw [onC_refl]; simpa using q1, by rw [onC_refl]; exact q2⟩
    rw [← this]; abel

lemma touch_of (O m n w : E3) (r : ℝ) (hr : 0 < r) (hw : 0 < ‖w‖) (hwm : ⟪w, m⟫ = 0)
    (hn : ∀ q : E3, ⟪q, m⟫ = 0 → ⟪q, n⟫ = ⟪q, w⟫) : Touch O r m 0 n (r * ‖w‖) := by
  have hnorm : ‖O + (r / ‖w‖) • w - O‖ = r := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hw),
      div_mul_cancel₀ _ hw.ne']
  have h0 : ⟪(r / ‖w‖) • w, m⟫ = 0 := by rw [real_inner_smul_left, hwm, mul_zero]
  refine ⟨O + (r / ‖w‖) • w, ⟨⟨hnorm, ?_⟩, ⟨hnorm, ?_⟩⟩, ?_⟩
  · rw [add_sub_cancel_left]; exact h0
  · rw [add_sub_cancel_left, hn _ h0, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  · rintro Q ⟨⟨q1, q2⟩, ⟨_, q3⟩⟩
    have hqw : ⟪Q - O, w⟫ = ‖Q - O‖ * ‖w‖ := by rw [← hn _ q2, q3, q1]
    have h4 := inner_eq_norm_mul_iff_real.mp hqw
    rw [q1] at h4
    have h5 : Q - O = (r / ‖w‖) • w := by
      rw [div_eq_inv_mul, mul_smul, ← h4, smul_smul, inv_mul_cancel₀ hw.ne', one_smul]
    rw [← h5]; abel

lemma inner_decomp (x y n : E3) (a b : ℝ) (hn : ‖n‖ = 1) (hx : ⟪x, n⟫ = a)
    (hy : ⟪y, n⟫ = b) : ⟪x, y⟫ = ⟪x - a • n, y - b • n⟫ + a * b := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hy' : ⟪n, y⟫ = b := by rw [real_inner_comm]; exact hy
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hx,
    hy', hnn]
  ring

lemma nsq (u g y : E3) (α β : ℝ) : ‖α • u + β • g - y‖ ^ 2 =
    α ^ 2 * ‖u‖ ^ 2 + β ^ 2 * ‖g‖ ^ 2 + 2 * α * β * ⟪u, g⟫ - 2 * α * ⟪u, y⟫
      - 2 * β * ⟪g, y⟫ + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq u,
    ← real_inner_self_eq_norm_sq g, ← real_inner_self_eq_norm_sq y]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u g, real_inner_comm u y, real_inner_comm g y]
  ring

lemma above (R κ a b : ℝ) (hR : 0 < R) (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 * R ^ 2 + (b - κ) ^ 2 = R ^ 2 + κ ^ 2) : κ < κ * a + b := by
  by_contra hc
  push_neg at hc
  have hR2 : 0 < R ^ 2 := by positivity
  rcases le_or_gt 1 a with h1 | h1
  · have h2 : κ * (a - 1) < 0 := by nlinarith
    have hκ : κ < 0 := by
      by_contra hk; push_neg at hk; nlinarith [mul_nonneg hk (sub_nonneg.2 h1)]
    have h3 : κ * b < 0 := mul_neg_of_neg_of_pos hκ hb
    have h4 : a ^ 2 * R ^ 2 < R ^ 2 := by nlinarith
    have h5 : 1 ≤ a ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h5 hR2.le]
  · have hκ : 0 < κ := by
      by_contra hk; push_neg at hk
      nlinarith [mul_nonneg (neg_nonneg.2 hk) (sub_nonneg.2 h1.le)]
    have hbk : b < κ := by nlinarith [mul_pos hκ ha]
    have h4 : R ^ 2 < a ^ 2 * R ^ 2 := by nlinarith [mul_pos hb (by linarith : (0:ℝ) < 2 * κ - b)]
    have h5 : a ^ 2 < 1 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right h5 hR2]

lemma uniq (R κ a b a' b' : ℝ) (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') (h1 : a ^ 2 * R ^ 2 + (b - κ) ^ 2 = R ^ 2 + κ ^ 2)
    (h1' : a' ^ 2 * R ^ 2 + (b' - κ) ^ 2 = R ^ 2 + κ ^ 2)
    (h2 : (a - 1) ^ 2 * R ^ 2 + b ^ 2 = (a' - 1) ^ 2 * R ^ 2 + b' ^ 2) : a = a' ∧ b = b' := by
  have hlin : R ^ 2 * (a - a') = κ * (b - b') := by
    linear_combination (-1/2 : ℝ) * h2 + (1/2 : ℝ) * h1 - (1/2 : ℝ) * h1'
  have hc : (b - b') * (κ * (a + a') + b + b' - 2 * κ) = 0 := by
    linear_combination h1 - h1' - (a + a') * hlin
  rcases mul_eq_zero.mp hc with h | h
  · have h3 : R ^ 2 * (a - a') = 0 := by rw [hlin, h, mul_zero]
    refine ⟨?_, by linarith⟩
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 (by positivity)
    · linarith
  · exfalso
    have := above R κ a b hR ha hb h1
    have := above R κ a' b' hR ha' hb' h1'
    linarith

lemma upfacts (C E g Y : E3) (R κ a b : ℝ) (hg : ‖g‖ = 1) (hu : ‖E - C‖ = R)
    (hug : ⟪E - C, g⟫ = 0) (hY : ‖Y - C‖ = R) (hYg : ⟪Y - C, g⟫ = 0) :
    ‖upX C E g a b - (C + κ • g)‖ ^ 2 = a ^ 2 * R ^ 2 + (b - κ) ^ 2 ∧
    ‖E - (C + κ • g)‖ ^ 2 = R ^ 2 + κ ^ 2 ∧
    ⟪upX C E g a b - C, g⟫ = b ∧
    dist (upX C E g a b) E ^ 2 = (a - 1) ^ 2 * R ^ 2 + b ^ 2 ∧
    dist (upX C E g a b) (C - (E - C)) ^ 2 = (a + 1) ^ 2 * R ^ 2 + b ^ 2 ∧
    dist (upX C E g a b) Y ^ 2 = a ^ 2 * R ^ 2 + b ^ 2 + R ^ 2 - 2 * a * ⟪E - C, Y - C⟫ ∧
    dist E Y ^ 2 = 2 * R ^ 2 - 2 * ⟪E - C, Y - C⟫ := by
  have hgu : ⟪g, E - C⟫ = 0 := by rw [real_inner_comm]; exact hug
  have hgY : ⟪g, Y - C⟫ = 0 := by rw [real_inner_comm]; exact hYg
  have hgg : ⟪g, g⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hg]; norm_num
  have huu : ⟪E - C, E - C⟫ = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hu]
  have e1 : upX C E g a b - (C + κ • g) = a • (E - C) + b • g - κ • g := by unfold upX; abel
  have e1' : E - (C + κ • g) = (E - C) - κ • g := by abel
  have e2 : upX C E g a b - C = a • (E - C) + b • g := by unfold upX; abel
  have e3 : upX C E g a b - E = a • (E - C) + b • g - (E - C) := by unfold upX; abel
  have e4 : upX C E g a b - (C - (E - C)) = a • (E - C) + b • g - -(E - C) := by
    unfold upX; abel
  have e5 : upX C E g a b - Y = a • (E - C) + b • g - (Y - C) := by unfold upX; abel
  have e6 : E - Y = (E - C) - (Y - C) := by abel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, nsq]
    simp only [real_inner_smul_right, hug, hgg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hu, hg]
    ring
  · rw [e1', norm_sub_sq_real]
    simp only [real_inner_smul_right, hug, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, hg]
    ring
  · rw [e2]
    simp only [inner_add_left, real_inner_smul_left, hug, hgg]
    ring
  · rw [dist_eq_norm, e3, nsq]
    simp only [hug, hgu, huu, hu, hg]
    ring
  · rw [dist_eq_norm, e4, nsq]
    simp only [inner_neg_right, norm_neg, hug, hgu, huu, hu, hg]
    ring
  · rw [dist_eq_norm, e5, nsq]
    simp only [hug, hgY, hu, hg, hY]
    ring
  · rw [dist_eq_norm, e6, norm_sub_sq_real, hu, hY]
    ring

end Hb

open Hb

/-- theodosius-spherics-ii-7 (Sphaerica II.7): "If on a sphere there are two circles equal and
parallel, the great circle touching one of them will touch the other too." -/
def c26 : Prop :=
  ∀ (O n m : E3) (r d d' : ℝ), 0 < r → ‖n‖ = 1 → ‖m‖ = 1 → |d| < r → |d'| < r → d ≠ d' →
    |d| = |d'| → Touch O r m 0 n d → Touch O r m 0 n d'

theorem c26_true : c26 := by
  intro O n m r d d' _ _ _ _ _ hne habs h
  have : d' = -d := by
    rcases abs_eq_abs.mp habs with h1 | h1
    · exact absurd h1 hne
    · linarith
  subst this
  exact touch_neg h

/-- theodosius-spherics-ii-8 (Sphaerica II.8): "If on a sphere a great circle is oblique to some
circle on the sphere, it will touch two circles equal to each other and parallel to the
aforesaid one." -/
def c27 : Prop :=
  ∀ (O n m : E3) (r d : ℝ), 0 < r → ‖n‖ = 1 → |d| < r → ‖m‖ = 1 → Oblq m n →
    ∃ d₁ d₂ : ℝ, |d₁| < r ∧ |d₂| < r ∧ d₁ ≠ d₂ ∧ |d₁| = |d₂| ∧
      Touch O r m 0 n d₁ ∧ Touch O r m 0 n d₂

theorem c27_true : c27 := by
  intro O n m r _ hr hn _ hm hob
  obtain ⟨hc, hmn, hmn'⟩ := hob
  have hmm : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm]; norm_num
  have hnm : ⟪n, m⟫ = ⟪m, n⟫ := real_inner_comm _ _
  have hvm : ⟪n - ⟪m, n⟫ • m, m⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hmm, hnm]; ring
  have hq : ∀ q : E3, ⟪q, m⟫ = 0 → ⟪q, n⟫ = ⟪q, n - ⟪m, n⟫ • m⟫ := by
    intro q hq; rw [inner_sub_right, real_inner_smul_right, hq]; ring
  have hv2 : ‖n - ⟪m, n⟫ • m‖ ^ 2 = 1 - ⟪m, n⟫ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hnm, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hn, hm]
    ring
  have hle : |⟪m, n⟫| ≤ 1 := by
    have := abs_real_inner_le_norm m n
    rwa [hm, hn, one_mul] at this
  have hlt : ⟪m, n⟫ ^ 2 < 1 := by
    rcases lt_or_eq_of_le hle with h | h
    · nlinarith [abs_nonneg ⟪m, n⟫, sq_abs ⟪m, n⟫]
    · exfalso
      rcases (abs_eq zero_le_one).mp h with h1 | h1
      · apply hmn
        have : ‖m - n‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hm, hn, h1]; norm_num
        exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this))
      · apply hmn'
        have : ‖m + n‖ ^ 2 = 0 := by rw [norm_add_sq_real, hm, hn, h1]; norm_num
        exact eq_neg_of_add_eq_zero_left
          (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this))
  have hs0 : 0 < ‖n - ⟪m, n⟫ • m‖ := by
    by_contra h
    push_neg at h
    have h0 : ‖n - ⟪m, n⟫ • m‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h0] at hv2
    nlinarith
  have hc2 : 0 < ⟪m, n⟫ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))
  have hs1 : ‖n - ⟪m, n⟫ • m‖ < 1 := by nlinarith [norm_nonneg (n - ⟪m, n⟫ • m)]
  have hpos : 0 < r * ‖n - ⟪m, n⟫ • m‖ := mul_pos hr hs0
  have hlt1 : r * ‖n - ⟪m, n⟫ • m‖ < r := by nlinarith [mul_lt_mul_of_pos_left hs1 hr]
  have ht := touch_of O m n _ r hr hs0 hvm hq
  refine ⟨r * ‖n - ⟪m, n⟫ • m‖, -(r * ‖n - ⟪m, n⟫ • m‖), ?_, ?_, ?_, ?_, ht, touch_neg ht⟩
  · rw [abs_of_pos hpos]; exact hlt1
  · rw [abs_neg, abs_of_pos hpos]; exact hlt1
  · intro h; linarith
  · rw [abs_neg]

/-- theodosius-spherics-ii-9 (Sphaerica II.9): "If on a sphere two circles cut one another, and a
great circle is drawn through their poles, it will bisect the segments of the circles cut off."
(The great circle through both circles' poles meets each circle exactly in the points of it
equidistant from the two common points, i.e. in the midpoints of the cut-off arcs.) -/
def c28 : Prop :=
  ∀ (O n₁ n₂ k A B : E3) (r d₁ d₂ : ℝ), 0 < r → ‖n₁‖ = 1 → ‖n₂‖ = 1 → |d₁| < r → |d₂| < r →
    ¬ (n₂ = n₁ ∧ d₂ = d₁) → ¬ (n₂ = -n₁ ∧ d₂ = -d₁) →
    A ≠ B → OnC O r n₁ d₁ A → OnC O r n₂ d₂ A → OnC O r n₁ d₁ B → OnC O r n₂ d₂ B →
    ‖k‖ = 1 → ⟪k, n₁⟫ = 0 → ⟪k, n₂⟫ = 0 →
    ∀ M : E3, (OnC O r n₁ d₁ M ∨ OnC O r n₂ d₂ M) →
      (⟪M - O, k⟫ = 0 ↔ dist M A = dist M B)

/-- theodosius-spherics-ii-10 (Sphaerica II.10): "If on a sphere there are parallel circles, and
great circles are drawn through their poles, the arcs of the parallel circles between the great
circles are similar, and the arcs of the great circles between the parallel circles are
equal." -/
def c29 : Prop :=
  ∀ (O n k₁ k₂ A₁ A₂ B₁ B₂ : E3) (r d₁ d₂ : ℝ), 0 < r → ‖n‖ = 1 → |d₁| < r → |d₂| < r →
    d₁ ≠ d₂ → ‖k₁‖ = 1 → ‖k₂‖ = 1 → ⟪k₁, n⟫ = 0 → ⟪k₂, n⟫ = 0 → k₁ ≠ k₂ → k₁ ≠ -k₂ →
    OnC O r n d₁ A₁ → OnC O r k₁ 0 A₁ → OnC O r n d₂ A₂ → OnC O r k₁ 0 A₂ →
    OnC O r n d₁ B₁ → OnC O r k₂ 0 B₁ → OnC O r n d₂ B₂ → OnC O r k₂ 0 B₂ →
    SameHalf n (A₁ - O) (A₂ - O) → SameHalf n (B₁ - O) (B₂ - O) →
    angle (A₁ - ctr O n d₁) (B₁ - ctr O n d₁) = angle (A₂ - ctr O n d₂) (B₂ - ctr O n d₂) ∧
      dist A₁ A₂ = dist B₁ B₂

theorem c29_true : c29 := by
  intro O n k₁ k₂ A₁ A₂ B₁ B₂ r d₁ d₂ _ hn hd₁ _ _ _ _ _ _ _ _ hA₁ _ hA₂ _ hB₁ _ hB₂ _ hSA hSB
  obtain ⟨t, ht, hte⟩ := hSA
  obtain ⟨t', ht', hte'⟩ := hSB
  rw [hA₁.2, hA₂.2] at hte
  rw [hB₁.2, hB₂.2] at hte'
  have ectr : ∀ (P : E3) (d : ℝ), P - ctr O n d = P - O - d • n := fun P d => by
    unfold ctr; abel
  have hor : ∀ (P : E3) (d : ℝ), OnC O r n d P → ‖P - O - d • n‖ ^ 2 = r ^ 2 - d ^ 2 := by
    intro P d hP
    have := inner_decomp (P - O) (P - O) n d d hn hP.2 hP.2
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hP.1] at this
    linarith
  have ρ1 : 0 < r ^ 2 - d₁ ^ 2 := by have := abs_lt.mp hd₁; nlinarith
  refine ⟨?_, ?_⟩
  · simp only [ectr]
    rw [hte, hte', angle_smul_left_of_pos _ _ ht, angle_smul_right_of_pos _ _ ht']
  · have nA2 := hor A₂ d₂ hA₂
    have nB2 := hor B₂ d₂ hB₂
    rw [hte, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hor A₁ d₁ hA₁] at nA2
    rw [hte', norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hor B₁ d₁ hB₁] at nB2
    have htt : t = t' := by
      have h1 : t ^ 2 = t' ^ 2 := mul_right_cancel₀ ρ1.ne' (nA2.trans nB2.symm)
      exact (pow_left_inj₀ ht.le ht'.le two_ne_zero).1 h1
    have iA := inner_decomp (A₁ - O) (A₂ - O) n d₁ d₂ hn hA₁.2 hA₂.2
    rw [hte, real_inner_smul_right, real_inner_self_eq_norm_sq, hor A₁ d₁ hA₁] at iA
    have iB := inner_decomp (B₁ - O) (B₂ - O) n d₁ d₂ hn hB₁.2 hB₂.2
    rw [hte', real_inner_smul_right, real_inner_self_eq_norm_sq, hor B₁ d₁ hB₁, ← htt] at iB
    have eA : ‖A₁ - A₂‖ ^ 2 = ‖A₁ - O‖ ^ 2 - 2 * ⟪A₁ - O, A₂ - O⟫ + ‖A₂ - O‖ ^ 2 := by
      rw [← norm_sub_sq_real, sub_sub_sub_cancel_right]
    have eB : ‖B₁ - B₂‖ ^ 2 = ‖B₁ - O‖ ^ 2 - 2 * ⟪B₁ - O, B₂ - O⟫ + ‖B₂ - O‖ ^ 2 := by
      rw [← norm_sub_sq_real, sub_sub_sub_cancel_right]
    apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
    rw [dist_eq_norm, dist_eq_norm, eA, eB, hA₁.1, hA₂.1, hB₁.1, hB₂.1, iA, iB]

/-- theodosius-spherics-ii-11 (Sphaerica II.11): "If in equal circles equal and upright segments
of circles are set up on diameters, and from them equal arcs are cut off at the ends of the
segments, being less than halves of the wholes, and from the resulting points equal straight
lines are drawn to the circumferences of the original circles, they will cut off equal arcs of
the original circles at the ends of the diameters." -/
def c30 : Prop :=
  ∀ (C₁ C₂ E₁ E₂ g₁ g₂ Y₁ Y₂ : E3) (R κ a₁ b₁ a₂ b₂ : ℝ), 0 < R →
    ‖g₁‖ = 1 → ‖g₂‖ = 1 → ‖E₁ - C₁‖ = R → ‖E₂ - C₂‖ = R →
    ⟪E₁ - C₁, g₁⟫ = 0 → ⟪E₂ - C₂, g₂⟫ = 0 →
    UpPt C₁ E₁ g₁ κ a₁ b₁ → UpPt C₂ E₂ g₂ κ a₂ b₂ →
    dist E₁ (upX C₁ E₁ g₁ a₁ b₁) = dist E₂ (upX C₂ E₂ g₂ a₂ b₂) →
    dist (upX C₁ E₁ g₁ a₁ b₁) E₁ < dist (upX C₁ E₁ g₁ a₁ b₁) (C₁ - (E₁ - C₁)) →
    dist (upX C₂ E₂ g₂ a₂ b₂) E₂ < dist (upX C₂ E₂ g₂ a₂ b₂) (C₂ - (E₂ - C₂)) →
    ‖Y₁ - C₁‖ = R → ⟪Y₁ - C₁, g₁⟫ = 0 → ‖Y₂ - C₂‖ = R → ⟪Y₂ - C₂, g₂⟫ = 0 →
    dist (upX C₁ E₁ g₁ a₁ b₁) Y₁ = dist (upX C₂ E₂ g₂ a₂ b₂) Y₂ →
    dist E₁ Y₁ = dist E₂ Y₂

/-- Common part of II.11 and II.12: the two points on the upright segments coincide in their
coordinates. -/
lemma Hb.up_same {C₁ C₂ E₁ E₂ g₁ g₂ Y₁ Y₂ : E3} {R κ a₁ b₁ a₂ b₂ : ℝ} (hR : 0 < R)
    (hg₁ : ‖g₁‖ = 1) (hg₂ : ‖g₂‖ = 1) (hu₁ : ‖E₁ - C₁‖ = R) (hu₂ : ‖E₂ - C₂‖ = R)
    (hug₁ : ⟪E₁ - C₁, g₁⟫ = 0) (hug₂ : ⟪E₂ - C₂, g₂⟫ = 0)
    (hX₁ : UpPt C₁ E₁ g₁ κ a₁ b₁) (hX₂ : UpPt C₂ E₂ g₂ κ a₂ b₂)
    (hEX : dist E₁ (upX C₁ E₁ g₁ a₁ b₁) = dist E₂ (upX C₂ E₂ g₂ a₂ b₂))
    (hl₁ : dist (upX C₁ E₁ g₁ a₁ b₁) E₁ < dist (upX C₁ E₁ g₁ a₁ b₁) (C₁ - (E₁ - C₁)))
    (hl₂ : dist (upX C₂ E₂ g₂ a₂ b₂) E₂ < dist (upX C₂ E₂ g₂ a₂ b₂) (C₂ - (E₂ - C₂)))
    (hY₁ : ‖Y₁ - C₁‖ = R) (hYg₁ : ⟪Y₁ - C₁, g₁⟫ = 0)
    (hY₂ : ‖Y₂ - C₂‖ = R) (hYg₂ : ⟪Y₂ - C₂, g₂⟫ = 0) :
    0 < a₁ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨f1, f1', f2, f3, f4, -, -⟩ := upfacts C₁ E₁ g₁ Y₁ R κ a₁ b₁ hg₁ hu₁ hug₁ hY₁ hYg₁
  obtain ⟨k1, k1', k2, k3, k4, -, -⟩ := upfacts C₂ E₂ g₂ Y₂ R κ a₂ b₂ hg₂ hu₂ hug₂ hY₂ hYg₂
  obtain ⟨c₁, p₁⟩ := hX₁
  obtain ⟨c₂, p₂⟩ := hX₂
  have hc₁ : a₁ ^ 2 * R ^ 2 + (b₁ - κ) ^ 2 = R ^ 2 + κ ^ 2 := by rw [← f1, ← f1', c₁]
  have hc₂ : a₂ ^ 2 * R ^ 2 + (b₂ - κ) ^ 2 = R ^ 2 + κ ^ 2 := by rw [← k1, ← k1', c₂]
  rw [f2] at p₁
  rw [k2] at p₂
  have hR2 : 0 < R ^ 2 := by positivity
  have ha₁ : 0 < a₁ := by
    have hsq := mul_self_lt_mul_self dist_nonneg hl₁
    rw [← sq, ← sq, f3, f4] at hsq
    have h4 : 0 < a₁ * R ^ 2 := by linarith
    by_contra h; push_neg at h; nlinarith only [h4, h, hR2]
  have ha₂ : 0 < a₂ := by
    have hsq := mul_self_lt_mul_self dist_nonneg hl₂
    rw [← sq, ← sq, k3, k4] at hsq
    have h4 : 0 < a₂ * R ^ 2 := by linarith
    by_contra h; push_neg at h; nlinarith only [h4, h, hR2]
  rw [dist_comm E₁, dist_comm E₂] at hEX
  have h2 : (a₁ - 1) ^ 2 * R ^ 2 + b₁ ^ 2 = (a₂ - 1) ^ 2 * R ^ 2 + b₂ ^ 2 := by
    rw [← f3, ← k3, hEX]
  obtain ⟨hA, hB⟩ := uniq R κ a₁ b₁ a₂ b₂ hR ha₁ p₁ ha₂ p₂ hc₁ hc₂ h2
  exact ⟨ha₁, hA, hB⟩

theorem c30_true : c30 := by
  intro C₁ C₂ E₁ E₂ g₁ g₂ Y₁ Y₂ R κ a₁ b₁ a₂ b₂ hR hg₁ hg₂ hu₁ hu₂ hug₁ hug₂ hX₁ hX₂ hEX hl₁ hl₂
    hY₁ hYg₁ hY₂ hYg₂ hXY
  obtain ⟨ha₁, hA, hB⟩ := Hb.up_same hR hg₁ hg₂ hu₁ hu₂ hug₁ hug₂ hX₁ hX₂ hEX hl₁ hl₂ hY₁ hYg₁
    hY₂ hYg₂
  obtain ⟨-, -, -, -, -, f5, f6⟩ := upfacts C₁ E₁ g₁ Y₁ R κ a₁ b₁ hg₁ hu₁ hug₁ hY₁ hYg₁
  obtain ⟨-, -, -, -, -, k5, k6⟩ := upfacts C₂ E₂ g₂ Y₂ R κ a₂ b₂ hg₂ hu₂ hug₂ hY₂ hYg₂
  have hXY2 : dist (upX C₁ E₁ g₁ a₁ b₁) Y₁ ^ 2 = dist (upX C₂ E₂ g₂ a₂ b₂) Y₂ ^ 2 := by
    rw [hXY]
  rw [f5, k5, ← hA, ← hB] at hXY2
  have h3 : a₁ * (⟪E₁ - C₁, Y₁ - C₁⟫ - ⟪E₂ - C₂, Y₂ - C₂⟫) = 0 := by
    linear_combination (-1/2 : ℝ) * hXY2
  have hin : ⟪E₁ - C₁, Y₁ - C₁⟫ = ⟪E₂ - C₂, Y₂ - C₂⟫ := by
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · linarith
  apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
  rw [f6, k6, hin]

/-- theodosius-spherics-ii-12 (Sphaerica II.12): "If in equal circles equal and upright segments
of circles are set up on diameters, and from them equal arcs are cut off at the ends, being less
than halves of the whole segments, and from the circles equal arcs are cut off on the same side
at the ends of the diameters, the straight lines joining the resulting points will be equal to
one another." -/
def c31 : Prop :=
  ∀ (C₁ C₂ E₁ E₂ g₁ g₂ Y₁ Y₂ : E3) (R κ a₁ b₁ a₂ b₂ : ℝ), 0 < R →
    ‖g₁‖ = 1 → ‖g₂‖ = 1 → ‖E₁ - C₁‖ = R → ‖E₂ - C₂‖ = R →
    ⟪E₁ - C₁, g₁⟫ = 0 → ⟪E₂ - C₂, g₂⟫ = 0 →
    UpPt C₁ E₁ g₁ κ a₁ b₁ → UpPt C₂ E₂ g₂ κ a₂ b₂ →
    dist E₁ (upX C₁ E₁ g₁ a₁ b₁) = dist E₂ (upX C₂ E₂ g₂ a₂ b₂) →
    dist (upX C₁ E₁ g₁ a₁ b₁) E₁ < dist (upX C₁ E₁ g₁ a₁ b₁) (C₁ - (E₁ - C₁)) →
    dist (upX C₂ E₂ g₂ a₂ b₂) E₂ < dist (upX C₂ E₂ g₂ a₂ b₂) (C₂ - (E₂ - C₂)) →
    ‖Y₁ - C₁‖ = R → ⟪Y₁ - C₁, g₁⟫ = 0 → ‖Y₂ - C₂‖ = R → ⟪Y₂ - C₂, g₂⟫ = 0 →
    dist E₁ Y₁ = dist E₂ Y₂ →
    dist (upX C₁ E₁ g₁ a₁ b₁) Y₁ = dist (upX C₂ E₂ g₂ a₂ b₂) Y₂

theorem c31_true : c31 := by
  intro C₁ C₂ E₁ E₂ g₁ g₂ Y₁ Y₂ R κ a₁ b₁ a₂ b₂ hR hg₁ hg₂ hu₁ hu₂ hug₁ hug₂ hX₁ hX₂ hEX hl₁ hl₂
    hY₁ hYg₁ hY₂ hYg₂ hEY
  obtain ⟨-, hA, hB⟩ := Hb.up_same hR hg₁ hg₂ hu₁ hu₂ hug₁ hug₂ hX₁ hX₂ hEX hl₁ hl₂ hY₁ hYg₁
    hY₂ hYg₂
  obtain ⟨-, -, -, -, -, f5, f6⟩ := upfacts C₁ E₁ g₁ Y₁ R κ a₁ b₁ hg₁ hu₁ hug₁ hY₁ hYg₁
  obtain ⟨-, -, -, -, -, k5, k6⟩ := upfacts C₂ E₂ g₂ Y₂ R κ a₂ b₂ hg₂ hu₂ hug₂ hY₂ hYg₂
  have hEY2 : dist E₁ Y₁ ^ 2 = dist E₂ Y₂ ^ 2 := by rw [hEY]
  rw [f6, k6] at hEY2
  have hin : ⟪E₁ - C₁, Y₁ - C₁⟫ = ⟪E₂ - C₂, Y₂ - C₂⟫ := by linarith
  apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
  rw [f5, k5, hin, ← hA, ← hB]

/-- theodosius-spherics-ii-13 (Sphaerica II.13): "If on a sphere there are parallel circles, and
great circles are drawn touching one of them and cutting the rest, the arcs of the parallel
circles between the non-meeting semicircles of the great circles are similar, and the arcs of
the great circles between the parallels are equal." (The semicircles are those bounded by the
points of contact `T₁`, `T₂` and their antipodes.) -/
def c32 : Prop :=
  ∀ (O n m₁ m₂ w₁ w₂ T₁ T₂ P₁ P₂ Q₁ Q₂ : E3) (r d₀ e₁ e₂ : ℝ), 0 < r → ‖n‖ = 1 → ‖m₁‖ = 1 →
    ‖m₂‖ = 1 → m₁ ≠ m₂ → m₁ ≠ -m₂ → |d₀| < r → |e₁| < r → |e₂| < r → e₁ ≠ e₂ →
    OnC O r m₁ 0 T₁ → OnC O r n d₀ T₁ → Touch O r m₁ 0 n d₀ →
    OnC O r m₂ 0 T₂ → OnC O r n d₀ T₂ → Touch O r m₂ 0 n d₀ →
    Cuts O r m₁ 0 n e₁ → Cuts O r m₁ 0 n e₂ → Cuts O r m₂ 0 n e₁ → Cuts O r m₂ 0 n e₂ →
    ‖w₁‖ = 1 → ⟪w₁, m₁⟫ = 0 → ⟪w₁, T₁ - O⟫ = 0 →
    ‖w₂‖ = 1 → ⟪w₂, m₂⟫ = 0 → ⟪w₂, T₂ - O⟫ = 0 →
    Semi O r m₁ w₁ ∩ Semi O r m₂ w₂ = ∅ →
    P₁ ∈ Semi O r m₁ w₁ → OnC O r n e₁ P₁ → P₂ ∈ Semi O r m₁ w₁ → OnC O r n e₂ P₂ →
    Q₁ ∈ Semi O r m₂ w₂ → OnC O r n e₁ Q₁ → Q₂ ∈ Semi O r m₂ w₂ → OnC O r n e₂ Q₂ →
    angle (P₁ - ctr O n e₁) (Q₁ - ctr O n e₁) = angle (P₂ - ctr O n e₂) (Q₂ - ctr O n e₂) ∧
      dist P₁ P₂ = dist Q₁ Q₂

/-- theodosius-spherics-ii-14 (Sphaerica II.14): "Given a circle on a sphere less than the
greatest, and some point on its circumference, to draw through the point a great circle touching
the given one." -/
def c33 : Prop :=
  ∀ (O n A : E3) (r d : ℝ), 0 < r → ‖n‖ = 1 → |d| < r → d ≠ 0 → OnC O r n d A →
    ∃ m : E3, ‖m‖ = 1 ∧ OnC O r m 0 A ∧ Touch O r m 0 n d

theorem c33_true : c33 := by
  intro O n A r d hr hn hd hd0 hA
  obtain ⟨hA1, hA2⟩ := hA
  have hr2 : r ^ 2 ≠ 0 := by positivity
  have hdr : d ^ 2 < r ^ 2 := by have := abs_lt.mp hd; nlinarith
  have haa : ⟪A - O, A - O⟫ = r ^ 2 := by rw [real_inner_self_eq_norm_sq, hA1]
  have hna : ⟪n, A - O⟫ = d := by rw [real_inner_comm]; exact hA2
  have haw : ⟪A - O, n - (d / r ^ 2) • (A - O)⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, haa, hA2]; field_simp; ring
  have hw2 : ‖n - (d / r ^ 2) • (A - O)‖ ^ 2 = 1 - d ^ 2 / r ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hna, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hA1, hn]
    field_simp; ring
  have hwpos : 0 < ‖n - (d / r ^ 2) • (A - O)‖ := by
    have h1 : d ^ 2 / r ^ 2 < 1 := (div_lt_one (by positivity)).mpr hdr
    by_contra h; push_neg at h
    have h0 : ‖n - (d / r ^ 2) • (A - O)‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h0] at hw2; linarith
  refine ⟨‖n - (d / r ^ 2) • (A - O)‖⁻¹ • (n - (d / r ^ 2) • (A - O)), ?_, ⟨hA1, ?_⟩,
    A, ⟨⟨hA1, ?_⟩, hA1, hA2⟩, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
  · rw [real_inner_smul_right, haw, mul_zero]
  · rw [real_inner_smul_right, haw, mul_zero]
  · rintro Q ⟨⟨q1, q2⟩, ⟨_, q3⟩⟩
    rw [real_inner_smul_right] at q2
    have q4 := (mul_eq_zero.mp q2).resolve_left (inv_ne_zero hwpos.ne')
    rw [inner_sub_right, real_inner_smul_right, q3] at q4
    have key : d / r ^ 2 * (r ^ 2 - ⟪Q - O, A - O⟫) = 0 := by
      rw [mul_sub, div_mul_cancel₀ _ hr2]; linarith
    have hqa : ⟪Q - O, A - O⟫ = r ^ 2 := by
      rcases mul_eq_zero.mp key with h | h
      · exact absurd h (div_ne_zero hd0 hr2)
      · linarith
    have h0 : ‖(Q - O) - (A - O)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, q1, hA1, hqa]; ring
    have h5 := sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0))
    exact sub_left_inj.mp h5

/-- theodosius-spherics-ii-15 (Sphaerica II.15): "Given a circle on a sphere less than the
greatest, and some point on the surface of the sphere which is between it and the circle equal
and parallel to it, to draw through the point a great circle touching the given circle." -/
def c34 : Prop :=
  ∀ (O n A : E3) (r d : ℝ), 0 < r → ‖n‖ = 1 → |d| < r → d ≠ 0 → ‖A - O‖ = r →
    |⟪A - O, n⟫| < |d| → ∃ m : E3, ‖m‖ = 1 ∧ OnC O r m 0 A ∧ Touch O r m 0 n d

/-- theodosius-spherics-ii-16 (Sphaerica II.16): "The great circles on a sphere which cut off
similar arcs of some parallel circles either pass through the poles of the parallels or touch
the same one of the parallels." (Similar arcs `A₁B₁`, `A₂B₂` between the great circles, taken in
the same sense; `A₁A₂` is an arc of the first great circle between the parallels, so `A₁`, `A₂`
are not antipodal.) -/
def c35 : Prop :=
  ∀ (O n m₁ m₂ A₁ A₂ B₁ B₂ : E3) (r d₁ d₂ : ℝ), 0 < r → ‖n‖ = 1 → ‖m₁‖ = 1 → ‖m₂‖ = 1 →
    m₁ ≠ m₂ → m₁ ≠ -m₂ → |d₁| < r → |d₂| < r → d₁ ≠ d₂ →
    OnC O r m₁ 0 A₁ → OnC O r n d₁ A₁ → OnC O r m₁ 0 A₂ → OnC O r n d₂ A₂ →
    OnC O r m₂ 0 B₁ → OnC O r n d₁ B₁ → OnC O r m₂ 0 B₂ → OnC O r n d₂ B₂ →
    A₂ - O ≠ -(A₁ - O) →
    angle (A₁ - ctr O n d₁) (B₁ - ctr O n d₁) = angle (A₂ - ctr O n d₂) (B₂ - ctr O n d₂) →
    SignType.sign (trip n (A₁ - O) (B₁ - O)) = SignType.sign (trip n (A₂ - O) (B₂ - O)) →
    (⟪m₁, n⟫ = 0 ∧ ⟪m₂, n⟫ = 0) ∨
      ∃ d : ℝ, |d| < r ∧ Touch O r m₁ 0 n d ∧ Touch O r m₂ 0 n d

/-- theodosius-spherics-ii-17 (Sphaerica II.17): "Parallel circles on a sphere which cut off equal
arcs of some great circle, toward the greatest of the parallels, are equal; and those cutting
off greater arcs are less." (`Qᵢ` is the point where the great circle meets the greatest
parallel nearest to `Pᵢ`.) -/
def c36 : Prop :=
  ∀ (O n m P₁ P₂ Q₁ Q₂ : E3) (r d₁ d₂ : ℝ), 0 < r → ‖n‖ = 1 → ‖m‖ = 1 → m ≠ n → m ≠ -n →
    |d₁| < r → |d₂| < r → d₁ ≠ d₂ →
    OnC O r m 0 P₁ → OnC O r n d₁ P₁ → OnC O r m 0 P₂ → OnC O r n d₂ P₂ →
    OnC O r m 0 Q₁ → OnC O r n 0 Q₁ → OnC O r m 0 Q₂ → OnC O r n 0 Q₂ →
    (∀ Q, OnC O r m 0 Q → OnC O r n 0 Q → dist P₁ Q₁ ≤ dist P₁ Q) →
    (∀ Q, OnC O r m 0 Q → OnC O r n 0 Q → dist P₂ Q₂ ≤ dist P₂ Q) →
    (dist P₁ Q₁ = dist P₂ Q₂ → |d₁| = |d₂|) ∧ (dist P₂ Q₂ < dist P₁ Q₁ → |d₂| < |d₁|)

/-- theodosius-spherics-ii-18 (Sphaerica II.18): "On a sphere equal and parallel circles cut off
equal arcs of some great circle toward the greatest of the parallels, and the greater ones
less." -/
def c37 : Prop :=
  ∀ (O n m P₁ P₂ Q₁ Q₂ : E3) (r d₁ d₂ : ℝ), 0 < r → ‖n‖ = 1 → ‖m‖ = 1 → m ≠ n → m ≠ -n →
    |d₁| < r → |d₂| < r → d₁ ≠ d₂ →
    OnC O r m 0 P₁ → OnC O r n d₁ P₁ → OnC O r m 0 P₂ → OnC O r n d₂ P₂ →
    OnC O r m 0 Q₁ → OnC O r n 0 Q₁ → OnC O r m 0 Q₂ → OnC O r n 0 Q₂ →
    (∀ Q, OnC O r m 0 Q → OnC O r n 0 Q → dist P₁ Q₁ ≤ dist P₁ Q) →
    (∀ Q, OnC O r m 0 Q → OnC O r n 0 Q → dist P₂ Q₂ ≤ dist P₂ Q) →
    (|d₁| = |d₂| → dist P₁ Q₁ = dist P₂ Q₂) ∧ (|d₁| < |d₂| → dist P₁ Q₁ < dist P₂ Q₂)

/-- theodosius-spherics-ii-19 (Sphaerica II.19): "If on a sphere a great circle cuts some parallel
circles on the sphere not through the poles, it will cut them into unequal parts, except the
greatest of the parallels. And of the segments cut off in one of the hemispheres, those between
the greatest of the parallels and the visible pole will be greater than semicircles, and the
rest, those between the greatest of the parallels and the invisible pole, less. And of equal and
parallel circles the alternate segments are equal to one another." (The hemisphere is
`⟪P - O, m⟫ > 0`, the one containing the visible pole `O + r • n`.) -/
def c38 : Prop :=
  ∀ (O n m : E3) (r : ℝ), 0 < r → ‖n‖ = 1 → ‖m‖ = 1 → 0 < ⟪n, m⟫ → m ≠ n →
    (∀ d : ℝ, |d| < r → Cuts O r m 0 n d → d ≠ 0 →
      GtSemi (Seg O r n d m) (ctr O n d) ∨ GtSemi (Seg O r n d (-m)) (ctr O n d)) ∧
    (∀ d : ℝ, |d| < r → Cuts O r m 0 n d → 0 < d → GtSemi (Seg O r n d m) (ctr O n d)) ∧
    (∀ d : ℝ, |d| < r → Cuts O r m 0 n d → d < 0 → GtSemi (Seg O r n d (-m)) (ctr O n d)) ∧
    (∀ d : ℝ, |d| < r → Cuts O r m 0 n d →
      ∃ f : E3 ≃ᵢ E3, f '' Seg O r n d m = Seg O r n (-d) (-m))

/-- theodosius-spherics-ii-20 (Sphaerica II.20): "If on a sphere a great circle cuts some parallel
circles on the sphere not through the poles, of the arcs cut off in one of the hemispheres those
nearer the visible pole will be greater than similar to those farther away." (The hemisphere is
the one containing the visible pole, as in II.19.) -/
def c39 : Prop :=
  ∀ (O n m A₁ B₁ M₁ A₂ B₂ M₂ : E3) (r d₁ d₂ : ℝ), 0 < r → ‖n‖ = 1 → ‖m‖ = 1 →
    0 < ⟪n, m⟫ → m ≠ n → |d₁| < r → |d₂| < r → d₂ < d₁ →
    A₁ ≠ B₁ → OnC O r n d₁ A₁ → OnC O r m 0 A₁ → OnC O r n d₁ B₁ → OnC O r m 0 B₁ →
    OnC O r n d₁ M₁ → 0 < ⟪M₁ - O, m⟫ →
    A₂ ≠ B₂ → OnC O r n d₂ A₂ → OnC O r m 0 A₂ → OnC O r n d₂ B₂ → OnC O r m 0 B₂ →
    OnC O r n d₂ M₂ → 0 < ⟪M₂ - O, m⟫ →
    arcM (ctr O n d₂) A₂ B₂ M₂ < arcM (ctr O n d₁) A₁ B₁ M₁

/-- theodosius-spherics-ii-21 (Sphaerica II.21): "If in equal spheres great circles are inclined
on great circles, whichever of them has its pole higher will be more inclined; and the circles
whose poles are equally distant from the planes are similarly inclined." -/
def c40 : Prop :=
  ∀ (O₁ O₂ m₁ m₂ k₁ k₂ : E3) (r : ℝ), 0 < r → ‖m₁‖ = 1 → ‖m₂‖ = 1 → ‖k₁‖ = 1 → ‖k₂‖ = 1 →
    Oblq k₁ m₁ → Oblq k₂ m₂ →
    (|⟪(O₂ + r • k₂) - O₂, m₂⟫| < |⟪(O₁ + r • k₁) - O₁, m₁⟫| → incl k₁ m₁ < incl k₂ m₂) ∧
    (|⟪(O₁ + r • k₁) - O₁, m₁⟫| = |⟪(O₂ + r • k₂) - O₂, m₂⟫| → incl k₁ m₁ = incl k₂ m₂)

theorem c40_true : c40 := by
  intro O₁ O₂ m₁ m₂ k₁ k₂ r hr hm₁ hm₂ hk₁ hk₂ _ _
  simp only [add_sub_cancel_left, real_inner_smul_left, abs_mul, abs_of_pos hr]
  have b₁ : |⟪k₁, m₁⟫| ≤ 1 := by
    have := abs_real_inner_le_norm k₁ m₁; rwa [hk₁, hm₁, one_mul] at this
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := lt_of_mul_lt_mul_left h hr.le
    exact Real.arccos_lt_arccos (by linarith [abs_nonneg ⟪k₂, m₂⟫]) h2 b₁
  · unfold incl; rw [mul_left_cancel₀ hr.ne' h]

/-- theodosius-spherics-ii-22 (Sphaerica II.22): "If on a sphere a great circle touches some
circle on the sphere, and cuts another parallel to it lying between the centre of the sphere and
the one the great circle touches, and further the pole of the great circle is between the
parallels, and great circles are drawn touching the greater of the parallels, they will be
inclined to the great circle; most upright will be the one having its contact at the bisection
of the greater segment, lowest the one having its contact at the bisection of the less segment;
of the others, those equally distant from either bisection are similarly inclined, and always
the one having its contact farther from the bisection of the greater segment is more inclined
than the nearer. Further, the poles of the great circles will be on one parallel circle, less
than the one the original great circle touches." -/
def c41 : Prop :=
  ∀ (O n m₀ A B G G' : E3) (r d₀ d₁ : ℝ), 0 < r → ‖n‖ = 1 → ‖m₀‖ = 1 →
    0 < d₁ → d₁ < d₀ → d₀ < r → Touch O r m₀ 0 n d₀ →
    d₁ < r * ⟪m₀, n⟫ → r * ⟪m₀, n⟫ < d₀ →
    A ≠ B → OnC O r n d₁ A → OnC O r m₀ 0 A → OnC O r n d₁ B → OnC O r m₀ 0 B →
    OnC O r n d₁ G → dist G A = dist G B → 0 < ⟪G - O, m₀⟫ →
    OnC O r n d₁ G' → dist G' A = dist G' B → ⟪G' - O, m₀⟫ < 0 →
    (∀ (k k' T T' : E3), ‖k‖ = 1 → ‖k'‖ = 1 →
      OnC O r k 0 T → OnC O r n d₁ T → Touch O r k 0 n d₁ →
      OnC O r k' 0 T' → OnC O r n d₁ T' → Touch O r k' 0 n d₁ →
      (0 < incl k m₀ ∧ incl k m₀ < π / 2) ∧
      (T = G → incl k' m₀ ≤ incl k m₀) ∧ (T = G' → incl k m₀ ≤ incl k' m₀) ∧
      (dist T G = dist T' G → incl k m₀ = incl k' m₀) ∧
      (dist T G' = dist T' G' → incl k m₀ = incl k' m₀) ∧
      (dist T G < dist T' G → incl k' m₀ < incl k m₀)) ∧
    ∃ h : ℝ, d₀ < h ∧ h < r ∧ ∀ k : E3, ‖k‖ = 1 → Touch O r k 0 n d₁ →
      OnC O r n h (O + r • k) ∨ OnC O r n h (O - r • k)

/-- theodosius-spherics-ii-23 (Sphaerica II.23): "With the same assumptions, if the arcs from the
intersections to the contacts are equal, the aforesaid great circles will be similarly
inclined." (Equal arcs `AT`, `BT'` from the two intersections taken within the same segment,
so that also the remainders `BT`, `AT'` are equal.) -/
def c42 : Prop :=
  ∀ (O n m₀ A B : E3) (r d₀ d₁ : ℝ), 0 < r → ‖n‖ = 1 → ‖m₀‖ = 1 →
    0 < d₁ → d₁ < d₀ → d₀ < r → Touch O r m₀ 0 n d₀ →
    d₁ < r * ⟪m₀, n⟫ → r * ⟪m₀, n⟫ < d₀ →
    A ≠ B → OnC O r n d₁ A → OnC O r m₀ 0 A → OnC O r n d₁ B → OnC O r m₀ 0 B →
    ∀ (k k' T T' : E3), ‖k‖ = 1 → ‖k'‖ = 1 →
      OnC O r k 0 T → OnC O r n d₁ T → Touch O r k 0 n d₁ →
      OnC O r k' 0 T' → OnC O r n d₁ T' → Touch O r k' 0 n d₁ →
      dist A T = dist B T' → dist B T = dist A T' → incl k m₀ = incl k' m₀

/-- theodosius-spherics-iii-1 (Sphaerica III.1): "If in a circle a straight line is drawn cutting
the circle unequally, and on it a segment of a circle not greater than a semicircle is set up
upright, and the arc of the segment set up is divided unequally, the straight line subtending the
less arc is least of all straight lines falling from the same point on the greater arc of the
original circle, and always the nearer to it is less than the farther, of those drawn from the
same point between the least and the diameter on which the perpendicular from the point falls;
and greatest of all is the one from the same point to the end of the same diameter; further the
line subtending the greater arc of the segment set up is least of all those falling between it
and the diameter, and always the nearer to it is less than the farther. If the line drawn is a
diameter of the circle, and the rest is the same, the added straight line will be less than all
the straight lines falling from the same point on the circumference of the original circle, and
greatest the straight line subtending the greater arc." (Circle: centre `C`, radius `R`, unit
normal `g`; chord `PQ`, midpoint `M`; the point `X = stX P Q g a b` of the upright segment, with
`XP` subtending the less arc; `F = M + a • (Q - P)` the foot of the perpendicular; `D` the end of
the diameter through `F` beyond the centre.) -/
def c43 : Prop :=
  ∀ (C g P Q : E3) (R κ a b : ℝ), 0 < R → ‖g‖ = 1 → OnCirc C g R P → OnCirc C g R Q → P ≠ Q →
    κ ≤ 0 →
    ‖stX P Q g a b - (midpoint ℝ P Q + κ • g)‖ = ‖P - (midpoint ℝ P Q + κ • g)‖ → 0 < b →
    dist (stX P Q g a b) P < dist (stX P Q g a b) Q →
    (C ≠ midpoint ℝ P Q →
      ∀ D : E3, D = C + (R / ‖C - (midpoint ℝ P Q + a • (Q - P))‖) •
          (C - (midpoint ℝ P Q + a • (Q - P))) →
        (∀ Y, OnCirc C g R Y → 0 ≤ ⟪Y - midpoint ℝ P Q, C - midpoint ℝ P Q⟫ → Y ≠ P →
          dist (stX P Q g a b) P < dist (stX P Q g a b) Y) ∧
        (∀ Y Y', OnArc C g R P D Y → OnArc C g R P D Y' →
          angle (P - C) (Y - C) < angle (P - C) (Y' - C) →
          dist (stX P Q g a b) Y < dist (stX P Q g a b) Y') ∧
        (∀ Y, OnCirc C g R Y → Y ≠ D → dist (stX P Q g a b) Y < dist (stX P Q g a b) D) ∧
        (∀ Y, OnArc C g R Q D Y → Y ≠ Q → dist (stX P Q g a b) Q < dist (stX P Q g a b) Y) ∧
        (∀ Y Y', OnArc C g R Q D Y → OnArc C g R Q D Y' →
          angle (Q - C) (Y - C) < angle (Q - C) (Y' - C) →
          dist (stX P Q g a b) Y < dist (stX P Q g a b) Y')) ∧
    (C = midpoint ℝ P Q →
      (∀ Y, OnCirc C g R Y → Y ≠ P → dist (stX P Q g a b) P < dist (stX P Q g a b) Y) ∧
      (∀ Y, OnCirc C g R Y → Y ≠ Q → dist (stX P Q g a b) Y < dist (stX P Q g a b) Q))

/-- theodosius-spherics-iii-2 (Sphaerica III.2): "If in a circle a straight line is drawn cutting
off a segment not less than a semicircle, and on it a segment of a circle not greater than a
semicircle is set up, and the arc of the segment set up is divided unequally, the straight line
subtending the less arc is less than all the straight lines falling from the same point on the
arc not less than a semicircle." (By the proof, the segment set up is inclined toward the segment
not greater than a semicircle: its plane contains the unit direction `w` with `⟪w, g⟫ > 0`,
`⟪w, u⟫ < 0`, where `u` points into the segment not less than a semicircle.) -/
def c44 : Prop :=
  ∀ (C g P Q u w : E3) (R κ a b : ℝ), 0 < R → ‖g‖ = 1 → OnCirc C g R P → OnCirc C g R Q →
    P ≠ Q → ‖u‖ = 1 → ⟪u, g⟫ = 0 → ⟪u, Q - P⟫ = 0 →
    0 ≤ ⟪C - midpoint ℝ P Q, u⟫ →
    ‖w‖ = 1 → ⟪w, Q - P⟫ = 0 → 0 < ⟪w, g⟫ → ⟪w, u⟫ < 0 → κ ≤ 0 →
    ‖stX P Q w a b - (midpoint ℝ P Q + κ • w)‖ = ‖P - (midpoint ℝ P Q + κ • w)‖ → 0 < b →
    dist (stX P Q w a b) P < dist (stX P Q w a b) Q →
    ∀ Y, OnCirc C g R Y → 0 ≤ ⟪Y - midpoint ℝ P Q, u⟫ → Y ≠ P →
      dist (stX P Q w a b) P < dist (stX P Q w a b) Y

/-- theodosius-spherics-iii-3 (Sphaerica III.3): "If on a sphere two great circles cut one
another, and from each of them equal arcs are cut off successively on either side of the point
at which they cut one another, the straight lines joining the ends of the arcs on the same side
are equal to one another." (`EA = EB` on the first, `EC = ED` on the second; the equality holds
for either pairing of the ends.) -/
def c45 : Prop :=
  ∀ (O m₁ m₂ E A B C D : E3) (r : ℝ), 0 < r → ‖m₁‖ = 1 → ‖m₂‖ = 1 → m₁ ≠ m₂ → m₁ ≠ -m₂ →
    OnC O r m₁ 0 E → OnC O r m₂ 0 E →
    OnC O r m₁ 0 A → OnC O r m₁ 0 B → A ≠ B → dist E A = dist E B →
    OnC O r m₂ 0 C → OnC O r m₂ 0 D → C ≠ D → dist E C = dist E D →
    dist C A = dist B D

/-- theodosius-spherics-iii-4 (Sphaerica III.4): "If on a sphere two great circles cut one
another, and from one of them equal arcs are cut off successively on either side of the point at
which they cut one another, and through the resulting points parallel planes are produced, of
which one meets the common section of the circles outside the surface of the sphere, as at the
said point, and one of the equal arcs is greater than each of the arcs cut off by the planes
drawn at the same point, the arc of the same circle between the point and the non-meeting plane
is greater than the one between the point and the meeting plane." (Planes through `A`, `B` with
common unit normal `p`; the common section is the line `OE`.) -/
def c46 : Prop :=
  ∀ (O m₁ m₂ E A B p Pa Pb : E3) (r : ℝ), 0 < r → ‖m₁‖ = 1 → ‖m₂‖ = 1 → m₁ ≠ m₂ → m₁ ≠ -m₂ →
    OnC O r m₁ 0 E → OnC O r m₂ 0 E →
    OnC O r m₁ 0 A → OnC O r m₁ 0 B → A ≠ B → dist E A = dist E B →
    ‖p‖ = 1 → ⟪B - A, p⟫ ≠ 0 →
    (∃ t : ℝ, r < t ∧ ⟪(O + t • (r⁻¹ • (E - O))) - A, p⟫ = 0) →
    (∀ t : ℝ, ⟪(O + t • (r⁻¹ • (E - O))) - B, p⟫ = 0 → |t| ≤ r) →
    OnC O r m₂ 0 Pa → ⟪Pa - A, p⟫ = 0 → OnC O r m₂ 0 Pb → ⟪Pb - B, p⟫ = 0 →
    dist E Pa < dist E A → dist E Pb < dist E A →
    dist E Pa < dist E Pb

/-- theodosius-spherics-iii-5 (Sphaerica III.5): "If the pole of the parallels is on the
circumference of a great circle, and two great circles cut it at right angles, of which one is
one of the parallels and the other oblique to the parallels, and from the oblique circle equal
arcs are cut off successively on the same side of the greatest of the parallels, and through the
resulting points parallel circles are drawn, they will cut off unequal arcs of the original great
circle between them, and always the one nearer the greatest of the parallels greater than the
farther." (The original great circle has normal `μ`, the oblique one `q`; the points lie in one
quadrant of the oblique circle between the greatest parallel and the original circle; `P₀` is the
end nearer the greatest parallel.) -/
def c47 : Prop :=
  ∀ (O n μ q P₀ P₁ P₂ Q₀ Q₁ Q₂ : E3) (r : ℝ), 0 < r → ‖n‖ = 1 → ‖μ‖ = 1 → ‖q‖ = 1 →
    ⟪μ, n⟫ = 0 → ⟪q, μ⟫ = 0 → Oblq q n →
    Quad O r n q P₀ → Quad O r n q P₁ → Quad O r n q P₂ → Succ O P₀ P₁ P₂ →
    ⟪P₀ - O, n⟫ < ⟪P₂ - O, n⟫ →
    OnC O r μ 0 Q₀ → OnC O r μ 0 Q₁ → OnC O r μ 0 Q₂ →
    ⟪Q₀ - O, n⟫ = ⟪P₀ - O, n⟫ → ⟪Q₁ - O, n⟫ = ⟪P₁ - O, n⟫ →
    ⟪Q₂ - O, n⟫ = ⟪P₂ - O, n⟫ →
    SameHalf n (Q₀ - O) (Q₁ - O) → SameHalf n (Q₀ - O) (Q₂ - O) →
    dist Q₁ Q₂ < dist Q₀ Q₁

/-- theodosius-spherics-iii-6 (Sphaerica III.6): "If the pole of the parallels is on the
circumference of a great circle, and two great circles cut it at right angles, of which one is
one of the parallels and the other oblique to the parallels, and from the oblique circle equal
arcs are cut off successively on the same side of the greatest of the parallels, and through the
resulting points and the pole great circles are drawn, they will cut off unequal arcs of the
greatest of the parallels between them, and always the one nearer the original great circle
greater than the farther." -/
def c48 : Prop :=
  ∀ (O n μ q P₀ P₁ P₂ R₀ R₁ R₂ : E3) (r : ℝ), 0 < r → ‖n‖ = 1 → ‖μ‖ = 1 → ‖q‖ = 1 →
    ⟪μ, n⟫ = 0 → ⟪q, μ⟫ = 0 → Oblq q n →
    Quad O r n q P₀ → Quad O r n q P₁ → Quad O r n q P₂ → Succ O P₀ P₁ P₂ →
    ⟪P₀ - O, n⟫ < ⟪P₂ - O, n⟫ →
    OnC O r n 0 R₀ → OnC O r n 0 R₁ → OnC O r n 0 R₂ →
    SameHalf n (P₀ - O) (R₀ - O) → SameHalf n (P₁ - O) (R₁ - O) → SameHalf n (P₂ - O) (R₂ - O) →
    dist R₀ R₁ < dist R₁ R₂

/-- theodosius-spherics-iii-7 (Sphaerica III.7): "If on a sphere a great circle touches some
circle on the sphere, and another great circle, oblique to the parallels, touches greater ones
than those the original one touched, and further the contacts are on the original great circle,
and from the oblique circle equal arcs are cut off successively on the same side of the greatest
of the parallels, and through the resulting points parallel circles are drawn, they will cut off
unequal arcs of the original great circle between them, and always the one nearer the greatest
of the parallels greater than the farther." (Original great circle `μ` touching the parallel
`h₀`; oblique `q` touching the parallel `h₁` at `T` on `μ`; `Qᵢ` on the semicircle of `μ`
containing `T` bounded by its contacts.) -/
def c49 : Prop :=
  ∀ (O n μ q T P₀ P₁ P₂ Q₀ Q₁ Q₂ : E3) (r h₀ h₁ : ℝ), 0 < r → ‖n‖ = 1 → ‖μ‖ = 1 → ‖q‖ = 1 →
    0 < h₁ → h₁ < h₀ → h₀ < r → Touch O r μ 0 n h₀ → Touch O r q 0 n h₁ → Oblq q n →
    OnC O r q 0 T → OnC O r n h₁ T → OnC O r μ 0 T →
    Quad O r n q P₀ → Quad O r n q P₁ → Quad O r n q P₂ → Succ O P₀ P₁ P₂ →
    ⟪P₀ - O, n⟫ < ⟪P₂ - O, n⟫ →
    OnC O r μ 0 Q₀ → OnC O r μ 0 Q₁ → OnC O r μ 0 Q₂ →
    ⟪Q₀ - O, n⟫ = ⟪P₀ - O, n⟫ → ⟪Q₁ - O, n⟫ = ⟪P₁ - O, n⟫ →
    ⟪Q₂ - O, n⟫ = ⟪P₂ - O, n⟫ →
    0 < trip n μ (Q₀ - O) * trip n μ (T - O) → 0 < trip n μ (Q₁ - O) * trip n μ (T - O) →
    0 < trip n μ (Q₂ - O) * trip n μ (T - O) →
    dist Q₁ Q₂ < dist Q₀ Q₁

/-- theodosius-spherics-iii-8 (Sphaerica III.8): "If on a sphere a great circle touches some
circle on the sphere, and another great circle, oblique to the parallels, touches greater ones
than those the original one touched, and further the contacts are on the original great circle,
and from the oblique circle equal arcs are cut off successively on the same side of the greatest
of the parallels, and through the resulting points great circles are drawn touching the circle
the original one touched, cutting off similar arcs of the parallel circles between them, making
the semicircles from the contacts, toward the points through which they were drawn,
non-meeting with the semicircle of the original great circle on which is the contact of the
oblique circle, between the visible pole and the greatest of the parallels, they will cut off
unequal arcs of the greatest of the parallels between them, and always the one nearer the
original great circle greater than the farther." (The great circles so drawn are the turns
`rot n θᵢ` of the original one carrying its semicircle containing `T` through `Pᵢ`; `N` is a
point of the original circle on the greatest parallel.) -/
def c50 : Prop :=
  ∀ (O n μ q T N P₀ P₁ P₂ Y₀ Y₁ Y₂ : E3) (r h₀ h₁ θ₀ θ₁ θ₂ : ℝ), 0 < r → ‖n‖ = 1 → ‖μ‖ = 1 →
    ‖q‖ = 1 → 0 < h₁ → h₁ < h₀ → h₀ < r → Touch O r μ 0 n h₀ → Touch O r q 0 n h₁ → Oblq q n →
    OnC O r q 0 T → OnC O r n h₁ T → OnC O r μ 0 T →
    Quad O r n q P₀ → Quad O r n q P₁ → Quad O r n q P₂ → Succ O P₀ P₁ P₂ →
    ⟪P₀ - O, n⟫ < ⟪P₂ - O, n⟫ →
    OnC O r μ 0 N → OnC O r n 0 N →
    OnC O r μ 0 Y₀ → OnC O r μ 0 Y₁ → OnC O r μ 0 Y₂ →
    0 < trip n μ (Y₀ - O) * trip n μ (T - O) → 0 < trip n μ (Y₁ - O) * trip n μ (T - O) →
    0 < trip n μ (Y₂ - O) * trip n μ (T - O) →
    P₀ - O = rot n θ₀ (Y₀ - O) → P₁ - O = rot n θ₁ (Y₁ - O) → P₂ - O = rot n θ₂ (Y₂ - O) →
    dist (O + rot n θ₀ (N - O)) (O + rot n θ₁ (N - O)) <
      dist (O + rot n θ₁ (N - O)) (O + rot n θ₂ (N - O))

end OldestOpen.Listed.r3u28

end
