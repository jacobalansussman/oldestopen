import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Unit r3u23, half a: Apollonius, fragments (Neuseis, burning mirror, cochlias, unordered irrationals,
Plane Loci) - claims c01 - c25

Conventions (beyond the shared rules):
* Plane geometry is in `Pt` (`OldestOpen.Euclid.Basic`); space is `EuclideanSpace ℝ (Fin 3)`.
* "Given" (R14, used for the Plane Loci and the Neuseis): the data are a set `S` of points. A length is given when it is
  the distance of two distinct constructible points; a ratio when it is the ratio of two given lengths; an area when it
  is the rectangle (product) of two given lengths; an angle when it is the angle of three constructible points. A
  straight line is given in position when it passes through two distinct constructible points; a circle when its
  centre is constructible and its radius a given length.
* Plane Loci (c17 - c25): "the point touches a line / circumference given in position" means one line (circle) given
  in position contains every point with the property. Where the unsigned reading gives two branches (either side of
  the base, either sense of a distance), the natural reading is taken (R8): a given side, a given sense, signed
  distances. c17 (images of a given locus) is stated as: one given locus contains all the images.
* A line drawn from a point to a line given in position "at a given angle" `φ` has length `infDist / sin φ`.
* c22 and c23 exclude the degenerate case in which every point satisfies the condition.
* Neuseis (c02, c03, c05): Apollonius solved these as plane problems, with diorismi; they are stated as: whenever the
  required line can be placed, it can be placed with straightedge and compass (`Constructible` from the data). The
  rhombus problem (c04) always has a solution and is stated for all data.
* Semicircle on the base `AB` on the side of `C₀` (c02, c03): the open semicircle, ends excluded (R1).
* Reflection (c06, c07): a ray with direction `w` meeting a curve at a point with normal `n` leaves with direction
  `w - (2⟪w,n⟫/‖n‖²) n` (equal angles). The mirror of c06 is taken in a plane section through its axis (a circle);
  the sun's rays are parallel. In c07 the parabola has vertex `V`, axis direction `e₁` and latus rectum `p`
  (`y² = p x`); "the point shown before" is the focus, at `p/4` from the vertex on the axis.
* Helices (c09, c10): a curve is homoeomeric when any two of its parts of equal parameter length can be made to
  coincide by a distance-preserving map of space. Cylindrical helix `O + r cos t e₁ + r sin t e₂ + c t e₃`; plane
  (Archimedean) spiral `O + k t (cos t e₁ + sin t e₂)`, `t ≥ 0`; conical helix `O + k t (cos t e₁ + sin t e₂) + m t e₃`,
  `t ≥ 0`; spherical helix (Pappus IV.30): `O + R sin(wt)(cos t e₁ + sin t e₂) + R cos(wt) e₃` for `0 ≤ t ≤ π/(2w)`
  (a quadrant traversed while the circle turns).
* Book X notions (c12 - c14): `ρ` is the rational line set out; a line `x` is rational when `x² = q ρ²` with `q`
  rational, irrational otherwise; commensurable in square only: `x² = q y²` with `q` rational, `x / y` irrational.
-/

namespace OldestOpen.Listed.r3u23

open OldestOpen.Euclid EuclideanGeometry Real

namespace Ha

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A given length. -/
def GLen (S : Set Pt) (d : ℝ) : Prop :=
  ∃ U V : Pt, Constructible S U ∧ Constructible S V ∧ U ≠ V ∧ d = dist U V

/-- A given ratio. -/
def GRatio (S : Set Pt) (k : ℝ) : Prop := ∃ a b : ℝ, GLen S a ∧ GLen S b ∧ k = a / b

/-- A given area (the rectangle on two given lengths). -/
def GArea (S : Set Pt) (k : ℝ) : Prop := ∃ a b : ℝ, GLen S a ∧ GLen S b ∧ k = a * b

/-- A given angle. -/
def GAngle (S : Set Pt) (α : ℝ) : Prop :=
  ∃ P Q R : Pt, Constructible S P ∧ Constructible S Q ∧ Constructible S R ∧ P ≠ Q ∧ R ≠ Q ∧ α = ∠ P Q R

/-- `X` lies on a straight line given in position. -/
def OnGLine (S : Set Pt) (X : Pt) : Prop :=
  ∃ U V : Pt, Constructible S U ∧ Constructible S V ∧ U ≠ V ∧ X ∈ line[ℝ, U, V]

/-- `X` lies on a circle given in position and magnitude. -/
def OnGCircle (S : Set Pt) (X : Pt) : Prop :=
  ∃ c u v : Pt, Constructible S c ∧ Constructible S u ∧ Constructible S v ∧ u ≠ v ∧ dist X c = dist u v

/-- A plane locus (straight line or circle) given in position. -/
def GLoc (S : Set Pt) (L : Set Pt) : Prop :=
  (∃ U V : Pt, Constructible S U ∧ Constructible S V ∧ U ≠ V ∧ L = (line[ℝ, U, V] : Set Pt)) ∨
  (∃ c u v : Pt, Constructible S c ∧ Constructible S u ∧ Constructible S v ∧ u ≠ v ∧ L = Metric.sphere c (dist u v))

/-- The rotation of the plane taking the direction of `u` to the direction of `w`, applied to `v`. -/
noncomputable def rot (u w v : Pt) : Pt :=
  !₂[(u 0 * w 0 + u 1 * w 1) / (‖u‖ * ‖w‖) * v 0 - (u 0 * w 1 - u 1 * w 0) / (‖u‖ * ‖w‖) * v 1,
    (u 0 * w 1 - u 1 * w 0) / (‖u‖ * ‖w‖) * v 0 + (u 0 * w 0 + u 1 * w 1) / (‖u‖ * ‖w‖) * v 1]

/-- The semicircle on the base `AB`, on the side of `E`. -/
def Semi (A B E P : Pt) : Prop :=
  dist P (midpoint ℝ A B) = dist A (midpoint ℝ A B) ∧ ¬ (line[ℝ, A, B]).SOppSide P E

/-- Reflection of the direction `w` at a surface with normal `n` (equal angles). -/
noncomputable def refl (w n : Pt) : Pt := w - (2 * inner ℝ w n / ‖n‖ ^ 2) • n

/-- Three orthonormal directions in space. -/
def Orth3 (e₁ e₂ e₃ : E3) : Prop :=
  ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖e₃‖ = 1 ∧ inner ℝ e₁ e₂ = (0 : ℝ) ∧ inner ℝ e₁ e₃ = (0 : ℝ) ∧ inner ℝ e₂ e₃ = (0 : ℝ)

/-- The cylindrical helix. -/
noncomputable def cyl (O e₁ e₂ e₃ : E3) (r c t : ℝ) : E3 :=
  O + ((r * cos t) • e₁ + (r * sin t) • e₂ + (c * t) • e₃)

/-- The plane (Archimedean) spiral. -/
noncomputable def spiral (O e₁ e₂ : E3) (k t : ℝ) : E3 := O + (k * t) • (cos t • e₁ + sin t • e₂)

/-- The conical helix. -/
noncomputable def conical (O e₁ e₂ e₃ : E3) (k m t : ℝ) : E3 :=
  O + (k * t) • (cos t • e₁ + sin t • e₂) + (m * t) • e₃

/-- The spherical helix. -/
noncomputable def spherical (O e₁ e₂ e₃ : E3) (R w t : ℝ) : E3 :=
  O + (R * sin (w * t)) • (cos t • e₁ + sin t • e₂) + (R * cos (w * t)) • e₃

/-- Homoeomeric: any two parts of equal length can be made to coincide. -/
def Homoeo (γ : ℝ → E3) (D : Set ℝ) : Prop :=
  ∀ a b L : ℝ, 0 < L → Set.Icc a (a + L) ⊆ D → Set.Icc b (b + L) ⊆ D →
    ∃ g : E3 → E3, (∀ u v, dist (g u) (g v) = dist u v) ∧ g '' (γ '' Set.Icc a (a + L)) = γ '' Set.Icc b (b + L)

/-- A rational line (relative to `ρ`). -/
def RatL (ρ x : ℝ) : Prop := 0 < x ∧ ∃ q : ℚ, x ^ 2 = q * ρ ^ 2

/-- Commensurable in square only. -/
def CSqOnly (x y : ℝ) : Prop := (∃ q : ℚ, x ^ 2 = q * y ^ 2) ∧ ¬ ∃ q : ℚ, x = q * y

/-- `x 0 = a, x 1, ..., x n, x (n+1) = b` in continued proportion (`n` means). -/
def Cont (a b : ℝ) (n : ℕ) (x : ℕ → ℝ) : Prop :=
  x 0 = a ∧ x (n + 1) = b ∧ (∀ i, 0 < x i) ∧ ∀ i, i < n → x i / x (i + 1) = x (i + 1) / x (i + 2)

lemma dsq (a b : Pt) : dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma sqd (a b c d : Pt) :
    dist a b = dist c d ↔ (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = (c 0 - d 0) ^ 2 + (c 1 - d 1) ^ 2 := by
  have h1 := dsq a b
  have h2 := dsq c d
  constructor
  · intro h; rw [← h1, ← h2, h]
  · intro h
    rw [h, ← h2] at h1
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 h1

lemma x73 {ρ a b : ℝ} (hρ : 0 < ρ) (ha : RatL ρ a) (hb : RatL ρ b) (_hba : b < a) (hab : CSqOnly a b) :
    ¬ RatL ρ (a - b) := by
  obtain ⟨_, qa, hqa⟩ := ha
  obtain ⟨hb0, qb, hqb⟩ := hb
  obtain ⟨_, hno⟩ := hab
  rintro ⟨_, q, hq⟩
  apply hno
  have hqb0 : (qb : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hqb
    have : 0 < b ^ 2 := by positivity
    linarith
  have hρ2 : (2 * (qb : ℝ) * ρ ^ 2) ≠ 0 := by positivity
  refine ⟨(qa + qb - q) / (2 * qb), ?_⟩
  push_cast
  have key : a * (2 * (qb : ℝ) * ρ ^ 2) = ((qa + qb - q) / (2 * qb) * b) * (2 * (qb : ℝ) * ρ ^ 2) := by
    calc a * (2 * (qb : ℝ) * ρ ^ 2) = 2 * a * b ^ 2 := by rw [hqb]; ring
      _ = (a ^ 2 + b ^ 2 - (a - b) ^ 2) * b := by ring
      _ = (qa + qb - q) * ρ ^ 2 * b := by rw [hqa, hqb, hq]; ring
      _ = ((qa + qb - q) / (2 * qb) * b) * (2 * (qb : ℝ) * ρ ^ 2) := by field_simp
  exact mul_right_cancel₀ hρ2 key

lemma means (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) : ∃ x : ℕ → ℝ, Cont a b n x := by
  have hq : 0 < b / a := div_pos hb ha
  have hr : 0 < (b / a) ^ ((1 : ℝ) / (n + 1)) := Real.rpow_pos_of_pos hq _
  refine ⟨fun i => a * ((b / a) ^ ((1 : ℝ) / (n + 1))) ^ i, by simp, ?_, fun i => by positivity, fun i _ => ?_⟩
  · show a * ((b / a) ^ ((1 : ℝ) / (n + 1))) ^ (n + 1) = b
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    push_cast
    rw [one_div_mul_cancel hn, Real.rpow_one]
    field_simp
  · show a * _ ^ i / (a * _ ^ (i + 1)) = a * _ ^ (i + 1) / (a * _ ^ (i + 2))
    field_simp
    ring

/-- A rotation about the axis `e₃` (acting on the `e₁ e₂` components). -/
noncomputable def rot3 (e₁ e₂ : E3) (θ : ℝ) (v : E3) : E3 :=
  v + (inner ℝ v e₁ * (cos θ - 1) - inner ℝ v e₂ * sin θ) • e₁ +
    (inner ℝ v e₁ * sin θ + inner ℝ v e₂ * (cos θ - 1)) • e₂

lemma rot3_sub (e₁ e₂ : E3) (θ : ℝ) (u v : E3) :
    rot3 e₁ e₂ θ u - rot3 e₁ e₂ θ v = rot3 e₁ e₂ θ (u - v) := by
  simp only [rot3, inner_sub_left]
  module

lemma rot3_norm {e₁ e₂ : E3} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = (0 : ℝ)) (θ : ℝ) (v : E3) :
    ‖rot3 e₁ e₂ θ v‖ = ‖v‖ := by
  have he1 : inner ℝ e₁ e₁ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have he2 : inner ℝ e₂ e₂ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have key : ‖rot3 e₁ e₂ θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [rot3, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, he1, he2, h12,
      real_inner_comm v e₁, real_inner_comm v e₂, real_inner_comm e₁ e₂]
    linear_combination (inner ℝ v e₁ ^ 2 + inner ℝ v e₂ ^ 2) * sin_sq_add_cos_sq θ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key

lemma cyl_homoeo (O e₁ e₂ e₃ : E3) (r c : ℝ) (h : Orth3 e₁ e₂ e₃) : Homoeo (cyl O e₁ e₂ e₃ r c) Set.univ := by
  obtain ⟨h1, h2, _, h12, h13, h23⟩ := h
  have he1 : inner ℝ e₁ e₁ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have he2 : inner ℝ e₂ e₂ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h21 : inner ℝ e₂ e₁ = (0 : ℝ) := by rw [real_inner_comm]; exact h12
  have h31 : inner ℝ e₃ e₁ = (0 : ℝ) := by rw [real_inner_comm]; exact h13
  have h32 : inner ℝ e₃ e₂ = (0 : ℝ) := by rw [real_inner_comm]; exact h23
  intro a b L _ _ _
  refine ⟨fun u => O + rot3 e₁ e₂ (b - a) (u - O) + (c * (b - a)) • e₃, ?_, ?_⟩
  · intro u v
    rw [dist_eq_norm, dist_eq_norm]
    have : O + rot3 e₁ e₂ (b - a) (u - O) + (c * (b - a)) • e₃ -
        (O + rot3 e₁ e₂ (b - a) (v - O) + (c * (b - a)) • e₃) =
        rot3 e₁ e₂ (b - a) (u - O) - rot3 e₁ e₂ (b - a) (v - O) := by abel
    rw [this, rot3_sub, rot3_norm h1 h2 h12]
    congr 1
    abel
  · have hg : ∀ t, O + rot3 e₁ e₂ (b - a) (cyl O e₁ e₂ e₃ r c t - O) + (c * (b - a)) • e₃ =
        cyl O e₁ e₂ e₃ r c (t + (b - a)) := by
      intro t
      have i1 : inner ℝ (cyl O e₁ e₂ e₃ r c t - O) e₁ = r * cos t := by
        simp only [cyl, add_sub_cancel_left, inner_add_left, real_inner_smul_left, he1, h21, h31]; ring
      have i2 : inner ℝ (cyl O e₁ e₂ e₃ r c t - O) e₂ = r * sin t := by
        simp only [cyl, add_sub_cancel_left, inner_add_left, real_inner_smul_left, he2, h12, h32]; ring
      simp only [rot3]
      rw [i1, i2]
      simp only [cyl, add_sub_cancel_left, cos_add, sin_add]
      module
    rw [Set.image_image,
      show Set.Icc b (b + L) = (fun t => t + (b - a)) '' Set.Icc a (a + L) by
        rw [Set.image_add_const_Icc]; congr 1 <;> ring,
      Set.image_image]
    exact Set.image_congr (fun t _ => hg t)

end Ha

/-! Helpers for the "given" notions as the records below use them (R14): a given length is the distance of two
constructible points, a given ratio the ratio of two positive given lengths, a given area the product of two given
lengths; a locus lies on a given line (circle) when one line through two distinct constructible points (one circle
with constructible centre and given radius) contains every point with the property. -/

private def paGLen (S : Set Pt) (d : ℝ) : Prop := ∃ p q, Constructible S p ∧ Constructible S q ∧ dist p q = d
private def paGRatio (S : Set Pt) (k : ℝ) : Prop := ∃ a b, paGLen S a ∧ paGLen S b ∧ 0 < a ∧ 0 < b ∧ k = a / b
private def paGArea (S : Set Pt) (K : ℝ) : Prop := ∃ a b, paGLen S a ∧ paGLen S b ∧ K = a * b
private def paGLine (S : Set Pt) (L : Set Pt) : Prop :=
  ∃ p q, Constructible S p ∧ Constructible S q ∧ p ≠ q ∧ L = (line[ℝ, p, q] : Set Pt)
private def paOnLine (S : Set Pt) (P : Pt → Prop) : Prop := ∃ L, paGLine S L ∧ ∀ X, P X → X ∈ L
private def paOnCircle (S : Set Pt) (P : Pt → Prop) : Prop :=
  ∃ c r, Constructible S c ∧ paGLen S r ∧ ∀ X, P X → dist X c = r
open Classical in
/-- Signed distance from `X` to the line `PQ`, positive on the side of `C`. -/
private noncomputable def paSdist (P Q C X : Pt) : ℝ :=
  if (line[ℝ, P, Q]).SOppSide X C then -Metric.infDist X (line[ℝ, P, Q] : Set Pt)
  else Metric.infDist X (line[ℝ, P, Q] : Set Pt)
/-- Signed length of the line drawn from `X` to the line `PQ` at the angle `θ`. -/
private noncomputable def paObl (P Q C : Pt) (θ : ℝ) (X : Pt) : ℝ := paSdist P Q C X / Real.sin θ
/-- The open semicircle on the base `AB`, on the side of `C₀` (its ends are not on it, R1). -/
private def paSemi (A B C₀ : Pt) : Set Pt :=
  {X | dist X (midpoint ℝ A B) = dist A B / 2 ∧ (line[ℝ, A, B]).SSameSide X C₀}

/-! ### Apollonius, *Neuseis* (Pappus, Collection VII) -/

/- c01 `apollonius-neuseis-general`. "This problem being general: two lines being given in position, to place between
them a straight line given in magnitude verging to a given point." Not statable: a general problem posed, not a claim
(the lines are any curves; its particular cases are plane, solid or linear). -/

/-- `apollonius-neuseis-semicircle-line`. "A semicircle and a straight line at right angles to the base being given in
position, ... to place between the two lines a straight line given in magnitude, verging to an angle of the
semicircle." Open semicircle on `AB` on the side of `C₀` (its ends excluded, R1), the line `FG` perpendicular to
`AB` at `F`, the length `P₀Q₀`; the segment `XY` (`X` on the semicircle, `Y` on the line) verges to the end `A`. Stated as a plane problem:
whenever it can be placed, it can be placed with straightedge and compass. -/
def c02 : Prop :=
  ∀ A B C₀ F G P₀ Q₀ : Pt, A ≠ B → C₀ ∉ line[ℝ, A, B] → F ∈ line[ℝ, A, B] → G ≠ F →
    inner ℝ (G - F) (B - A) = 0 → P₀ ≠ Q₀ →
    let S : Set Pt := {A, B, C₀, F, G, P₀, Q₀}
    let sol := fun X Y : Pt => X ∈ paSemi A B C₀ ∧ Y ∈ line[ℝ, F, G] ∧ X ≠ Y ∧
      dist X Y = dist P₀ Q₀ ∧ A ∈ line[ℝ, X, Y]
    (∃ X Y, sol X Y) → ∃ X Y, Constructible S X ∧ Constructible S Y ∧ sol X Y

/-- `apollonius-neuseis-two-semicircles`. "... or two semicircles having their bases on a straight line, to place
between the two lines a straight line given in magnitude, verging to an angle of a semicircle." Open semicircles on
`A₁B₁` (side of `C₁`) and on `A₂B₂` (side of `C₂`), `A₂, B₂` on the line `A₁B₁`; the line verges to any of the four
ends `V` ("an angle of a semicircle"). Plane problem: whenever possible, possible with straightedge and compass. -/
def c03 : Prop :=
  ∀ A₁ B₁ C₁ A₂ B₂ C₂ V P₀ Q₀ : Pt, A₁ ≠ B₁ → A₂ ≠ B₂ → A₂ ∈ line[ℝ, A₁, B₁] → B₂ ∈ line[ℝ, A₁, B₁] →
    C₁ ∉ line[ℝ, A₁, B₁] → C₂ ∉ line[ℝ, A₁, B₁] → V ∈ ({A₁, B₁, A₂, B₂} : Set Pt) → P₀ ≠ Q₀ →
    let S : Set Pt := {A₁, B₁, C₁, A₂, B₂, C₂, P₀, Q₀}
    let sol := fun X Y : Pt => X ∈ paSemi A₁ B₁ C₁ ∧ Y ∈ paSemi A₂ B₂ C₂ ∧ X ≠ Y ∧
      dist X Y = dist P₀ Q₀ ∧ V ∈ line[ℝ, X, Y]
    (∃ X Y, sol X Y) → ∃ X Y, Constructible S X ∧ Constructible S Y ∧ sol X Y

/-- `apollonius-neuseis-rhombus`. "A rhombus being given and one side produced, to fit under the exterior angle a
straight line given in magnitude verging to the opposite angle." Rhombus `ABCD`, `BC` produced beyond `C`; the
segment `FE` with `F` on `CD`, `E` on `BC` produced, verging to `A`. -/
def c04 : Prop :=
  ∀ A B C D U V : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist B C → D - A = C - B → U ≠ V →
    ∃ F E : Pt, Constructible {A, B, C, D, U, V} F ∧ Constructible {A, B, C, D, U, V} E ∧
      Sbtw ℝ C F D ∧ Sbtw ℝ B C E ∧ A ∈ line[ℝ, F, E] ∧ dist F E = dist U V

/-- `apollonius-neuseis-circle`. "A circle being given in position, to fit into it a straight line given in magnitude
verging to a given point." Circle with centre `O` through `R`, length `UV`, point `P`. Plane problem: whenever such a
chord exists, one exists with straightedge and compass. -/
def c05 : Prop :=
  ∀ O R P U V : Pt, O ≠ R → U ≠ V →
    (∃ X Y : Pt, dist X O = dist R O ∧ dist Y O = dist R O ∧ X ≠ Y ∧ dist X Y = dist U V ∧ P ∈ line[ℝ, X, Y]) →
    ∃ X Y : Pt, Constructible {O, R, P, U, V} X ∧ Constructible {O, R, P, U, V} Y ∧ dist X O = dist R O ∧
      dist Y O = dist R O ∧ X ≠ Y ∧ dist X Y = dist U V ∧ P ∈ line[ℝ, X, Y]

theorem c05_true : c05 := by
  intro O R P U V hOR _ ⟨X, Y, hX, hY, hXY, hd, hP⟩
  have cO : Constructible {O, R, P, U, V} O := .base (by simp)
  have cR : Constructible {O, R, P, U, V} R := .base (by simp)
  have cP : Constructible {O, R, P, U, V} P := .base (by simp)
  have cU : Constructible {O, R, P, U, V} U := .base (by simp)
  have cV : Constructible {O, R, P, U, V} V := .base (by simp)
  obtain ⟨s, hs⟩ := (BookI.Prop43to46Aux.mem_line_iff).1 hP
  have hP0 : P 0 = X 0 + s * (Y 0 - X 0) := by
    rw [hs]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hP1 : P 1 = X 1 + s * (Y 1 - X 1) := by
    rw [hs]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have eX := (Ha.sqd _ _ _ _).1 hX
  have eY := (Ha.sqd _ _ _ _).1 hY
  have ed := (Ha.sqd _ _ _ _).1 hd
  have hDD : 0 < (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
    rw [← Ha.dsq]; exact pow_pos (dist_pos.2 hXY) 2
  by_cases hMO : (1 / 2 : ℝ) • (X + Y) = O
  · have hO0 : O 0 = (X 0 + Y 0) / 2 := by
      rw [← hMO]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hO1 : O 1 = (X 1 + Y 1) / 2 := by
      rw [← hMO]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    by_cases hPO : P = O
    · have cW : Constructible {O, R, P, U, V} (O + (-1 : ℝ) • (R - O)) :=
        .lineCircle cO cR cO cR hOR ((BookI.Prop43to46Aux.mem_line_iff).2 ⟨-1, rfl⟩)
          ((Ha.sqd _ _ _ _).2 (by
            simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring))
      refine ⟨R, O + (-1 : ℝ) • (R - O), cR, cW, rfl, ?_, ?_, ?_, ?_⟩
      · exact (Ha.sqd _ _ _ _).2 (by
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
      · intro h
        apply hOR
        have h0 : R 0 = (O + (-1 : ℝ) • (R - O)) 0 := by rw [← h]
        have h1 : R 1 = (O + (-1 : ℝ) • (R - O)) 1 := by rw [← h]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
        ext i; fin_cases i <;> simp <;> linarith
      · refine (Ha.sqd _ _ _ _).2 ?_
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [hO0, hO1] at eX ⊢
        linear_combination ed - 4 * eX
      · rw [hPO]
        refine (BookI.Prop43to46Aux.mem_line_iff).2 ⟨1 / 2, ?_⟩
        ext i; fin_cases i <;> simp <;> ring
    · have hs2 : (1 / 2 : ℝ) - s ≠ 0 := by
        intro h
        apply hPO
        rw [hs, ← hMO, show s = 1 / 2 by linarith]
        module
      have mX : X ∈ line[ℝ, P, O] := by
        refine (BookI.Prop43to46Aux.mem_line_iff).2 ⟨-s / (1 / 2 - s), ?_⟩
        rw [hs, ← hMO]
        have hu : s + -s / (1 / 2 - s) * (1 / 2 - s) = 0 := by rw [div_mul_cancel₀ _ hs2]; ring
        calc X = X + (s + -s / (1 / 2 - s) * (1 / 2 - s)) • (Y - X) := by rw [hu, zero_smul, add_zero]
          _ = _ := by module
      have mY : Y ∈ line[ℝ, P, O] := by
        refine (BookI.Prop43to46Aux.mem_line_iff).2 ⟨(1 - s) / (1 / 2 - s), ?_⟩
        rw [hs, ← hMO]
        have hu : s + (1 - s) / (1 / 2 - s) * (1 / 2 - s) = 1 := by rw [div_mul_cancel₀ _ hs2]; ring
        calc Y = X + (s + (1 - s) / (1 / 2 - s) * (1 / 2 - s)) • (Y - X) := by rw [hu, one_smul]; abel
          _ = _ := by module
      exact ⟨X, Y, .lineCircle cP cO cO cR hPO mX hX, .lineCircle cP cO cO cR hPO mY hY, hX, hY, hXY, hd, hP⟩
  · have hPO : P ≠ O := by
      intro hPO
      apply hMO
      have hO0 : O 0 = X 0 + s * (Y 0 - X 0) := by rw [← hPO, hP0]
      have hO1 : O 1 = X 1 + s * (Y 1 - X 1) := by rw [← hPO, hP1]
      have h' : (1 - 2 * s) * ((X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2) = 0 := by
        rw [hO0, hO1] at eX eY
        linear_combination eY - eX
      have hs' : s = 1 / 2 := by
        rcases mul_eq_zero.1 h' with h | h
        · linarith
        · linarith
      rw [← hPO, hs, hs']
      module
    have hOP : O ≠ (1 / 2 : ℝ) • (O + P) := by
      intro h
      apply hPO
      have h0 : O 0 = ((1 / 2 : ℝ) • (O + P)) 0 := by rw [← h]
      have h1 : O 1 = ((1 / 2 : ℝ) • (O + P)) 1 := by rw [← h]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
      ext i; fin_cases i <;> simp <;> linarith
    have h4 : dist U V ^ 2 + 4 * dist ((1 / 2 : ℝ) • (X + Y)) O ^ 2 = 4 * dist O R ^ 2 := by
      rw [Ha.dsq, Ha.dsq, Ha.dsq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination 2 * eX + 2 * eY - ed
    have hpos := pow_pos (dist_pos.2 hMO) 2
    have hlt : dist U V < dist O R + dist O R := by
      nlinarith [dist_nonneg (x := U) (y := V), dist_nonneg (x := O) (y := R)]
    have hd0 : 0 < dist U V := by rw [← hd]; exact dist_pos.2 hXY
    obtain ⟨K, cK, hKO, hKR⟩ := BookI.Prop20to23Aux.constructible_third_vertex cO cR cO cR cU cV hOR
      (by linarith) (by linarith) hlt
    have eKO := (Ha.sqd _ _ _ _).1 hKO
    have eKR := (Ha.sqd _ _ _ _).1 hKR
    have cM0 := BookI.Prop39to42Aux.constructible_midpoint cR cK
    have cQ := BookI.Prop39to42Aux.constructible_midpoint cO cP
    have cM : Constructible {O, R, P, U, V} ((1 / 2 : ℝ) • (X + Y)) := by
      refine .circleCircle cO cM0 cQ cO hOP ?_ ?_
      · refine (Ha.sqd _ _ _ _).2 ?_
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (1 / 2) * eX + (1 / 2) * eY - (1 / 4) * ed - (1 / 2) * eKO + (1 / 4) * eKR
      · refine (Ha.sqd _ _ _ _).2 ?_
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hP0, hP1]
        linear_combination ((1 / 2 - s) / 2) * (eY - eX)
    obtain ⟨L, cL, hML⟩ := BookI.Prop20to23Aux.constructible_transfer cM cR cM0
    have hOM : O ≠ (1 / 2 : ℝ) • (X + Y) := fun h => hMO h.symm
    have hXM : dist X ((1 / 2 : ℝ) • (X + Y)) = dist L ((1 / 2 : ℝ) • (X + Y)) := by
      rw [dist_comm L, hML]
      refine (Ha.sqd _ _ _ _).2 ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (1 / 4) * ed - (1 / 4) * eKR
    have hYM : dist Y ((1 / 2 : ℝ) • (X + Y)) = dist L ((1 / 2 : ℝ) • (X + Y)) := by
      rw [dist_comm L, hML]
      refine (Ha.sqd _ _ _ _).2 ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (1 / 4) * ed - (1 / 4) * eKR
    exact ⟨X, Y, .circleCircle cO cR cM cL hOM hX hXM, .circleCircle cO cR cM cL hOM hY hYM,
      hX, hY, hXY, hd, hP⟩

/-! ### Apollonius, *On the burning mirror* (Fragmentum mathematicum Bobiense; Diocles) -/

/-- `apollonius-on-the-burning-mirror-not-centre`. "The ancients supposed that the kindling takes place about the
centre of the mirror; this Apollonius very properly showed to be false." Mirror: a circle with centre `O`; a ray with
direction `w` (the sun's rays, parallel) strikes it at `P`, not along the radius; the reflected ray does not pass
through the centre. -/
def c06 : Prop :=
  ∀ O P w : Pt, P ≠ O → (∀ t : ℝ, w ≠ t • (P - O)) → O ∉ line[ℝ, P, P + Ha.refl w (P - O)]

theorem c06_true : c06 := by
  intro O P w hPO hw hmem
  obtain ⟨s, hs⟩ := (BookI.Prop43to46Aux.mem_line_iff).1 hmem
  rw [add_sub_cancel_left] at hs
  have h2 : O - P = s • Ha.refl w (P - O) := by nth_rewrite 1 [hs]; abel
  by_cases hs0 : s = 0
  · rw [hs0, zero_smul, sub_eq_zero] at h2
    exact hPO h2.symm
  · apply hw (2 * inner ℝ w (P - O) / ‖P - O‖ ^ 2 - s⁻¹)
    have h3 : Ha.refl w (P - O) = s⁻¹ • (O - P) := by rw [h2, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    unfold Ha.refl at h3
    calc w = (w - (2 * inner ℝ w (P - O) / ‖P - O‖ ^ 2) • (P - O)) +
          (2 * inner ℝ w (P - O) / ‖P - O‖ ^ 2) • (P - O) := by abel
      _ = s⁻¹ • (O - P) + (2 * inner ℝ w (P - O) / ‖P - O‖ ^ 2) • (P - O) := by rw [h3]
      _ = _ := by module

/-- `apollonius-on-the-burning-mirror-parabolic`. "Burning mirrors constructed on sections of the right-angled cone
would easily kindle, in the manner shown before, at the point shown." Parabola with vertex `V`, axis `e₁`, latus
rectum `p` (`y² = p x`); a ray parallel to the axis, travelling towards the vertex, reflected at the point `X` of the
parabola passes through the point `V + (p/4) e₁`. -/
def c07 : Prop :=
  ∀ (V e₁ e₂ : Pt) (p x y : ℝ) (X : Pt), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = (0 : ℝ) → 0 < p →
    y ^ 2 = p * x → X = V + x • e₁ + y • e₂ →
    V + (p / 4) • e₁ ∈ line[ℝ, X, X + Ha.refl (-e₁) ((-p) • e₁ + (2 * y) • e₂)]

theorem c07_true : c07 := by
  intro V e₁ e₂ p x y X h1 h2 h12 hp hxy hX
  have he1 : inner ℝ e₁ e₁ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have he2 : inner ℝ e₂ e₂ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h21 : inner ℝ e₂ e₁ = (0 : ℝ) := by rw [real_inner_comm]; exact h12
  have hin : inner ℝ (-e₁) ((-p) • e₁ + (2 * y) • e₂) = p := by
    simp only [inner_neg_left, inner_add_right, real_inner_smul_right, he1, h12]; ring
  have hnn : ‖(-p) • e₁ + (2 * y) • e₂‖ ^ 2 = p ^ 2 + 4 * y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, he1, he2, h12, h21]
    ring
  have hD : p ^ 2 + 4 * y ^ 2 ≠ 0 := by positivity
  have hx : x = y ^ 2 / p := by rw [hxy, mul_div_cancel_left₀ x hp.ne']
  rw [BookI.Prop43to46Aux.mem_line_iff]
  refine ⟨(p ^ 2 + 4 * y ^ 2) / (4 * p), ?_⟩
  rw [add_sub_cancel_left]
  simp only [Ha.refl]
  rw [hin, hnn, hX, hx]
  have k1 : p / 4 = y ^ 2 / p + (p ^ 2 + 4 * y ^ 2) / (4 * p) * (-1 - 2 * p / (p ^ 2 + 4 * y ^ 2) * (-p)) := by
    field_simp; ring
  have k2 : (0 : ℝ) = y + (p ^ 2 + 4 * y ^ 2) / (4 * p) * (-(2 * p / (p ^ 2 + 4 * y ^ 2) * (2 * y))) := by
    field_simp; ring
  calc V + (p / 4) • e₁ = V + (y ^ 2 / p + (p ^ 2 + 4 * y ^ 2) / (4 * p) *
          (-1 - 2 * p / (p ^ 2 + 4 * y ^ 2) * (-p))) • e₁ +
        (y + (p ^ 2 + 4 * y ^ 2) / (4 * p) * (-(2 * p / (p ^ 2 + 4 * y ^ 2) * (2 * y)))) • e₂ := by
        rw [← k1, ← k2, zero_smul, add_zero]
    _ = _ := by module

/-! ### Apollonius, *On the cochlias* (Proclus, in Eucl. 105; Pappus VIII) -/

/- c08 `apollonius-on-the-cochlias-c1`. "The helix described about the cylinder, when a straight line moves round the
surface of the cylinder and a point moves uniformly along it." Not statable: a definition by generation. -/

/-- `apollonius-on-the-cochlias-a1`. "For a helix arises all of whose parts fit on all homoeomerically, as Apollonius
shows in his writing on the cochlias." Any cylindrical helix is homoeomeric. -/
def c09 : Prop :=
  ∀ (O e₁ e₂ e₃ : Ha.E3) (r c : ℝ), Ha.Orth3 e₁ e₂ e₃ → 0 < r → c ≠ 0 → Ha.Homoeo (Ha.cyl O e₁ e₂ e₃ r c) Set.univ

theorem c09_true : c09 := fun O e₁ e₂ e₃ r c h _ _ => Ha.cyl_homoeo O e₁ e₂ e₃ r c h

/-- `apollonius-on-the-cochlias-a2`. "And this property this alone of the helices has. For the parts of the plane one
are unlike one another, and of the one described about the cone and of the one about the sphere; only the cylindrical
is homoeomeric." -/
def c10 : Prop :=
  (∀ (O e₁ e₂ e₃ : Ha.E3) (r c : ℝ), Ha.Orth3 e₁ e₂ e₃ → 0 < r → c ≠ 0 →
      Ha.Homoeo (Ha.cyl O e₁ e₂ e₃ r c) Set.univ) ∧
  (∀ (O e₁ e₂ e₃ : Ha.E3) (k : ℝ), Ha.Orth3 e₁ e₂ e₃ → 0 < k → ¬ Ha.Homoeo (Ha.spiral O e₁ e₂ k) (Set.Ici 0)) ∧
  (∀ (O e₁ e₂ e₃ : Ha.E3) (k m : ℝ), Ha.Orth3 e₁ e₂ e₃ → 0 < k → m ≠ 0 →
      ¬ Ha.Homoeo (Ha.conical O e₁ e₂ e₃ k m) (Set.Ici 0)) ∧
  (∀ (O e₁ e₂ e₃ : Ha.E3) (R w : ℝ), Ha.Orth3 e₁ e₂ e₃ → 0 < R → 0 < w →
      ¬ Ha.Homoeo (Ha.spherical O e₁ e₂ e₃ R w) (Set.Icc 0 (π / (2 * w))))

/- c11 `apollonius-on-the-cochlias-c2`. "In the time in which A arrives at B moving uniformly, in this AB also, moved
along the surface of the cylinder, is restored to the same place, and the point said to be carried along AB will
describe the single-turn helix; for this Apollonius of Perga proved." Not statable: the generation of the helix (a
definition by motion), with a report of who proved it. -/

/-! ### Apollonius, *On unordered irrationals* (Pappus, comm. on Elements X, Woepcke) -/

/-- `apollonius-on-unordered-irrationals-a02`. "Not only when two rational lines commensurable in square are joined
do we obtain the line of two names, but three or four lines produce likewise the same: the line of three names, ...
four names, and so on to infinity." Two or more rational lines (the two-line case is asserted too, R10), each two
commensurable in square only: their sum is irrational. -/
def c12 : Prop :=
  ∀ (ρ : ℝ) (n : ℕ) (a : Fin n → ℝ), 0 < ρ → 2 ≤ n → (∀ i, Ha.RatL ρ (a i)) →
    (∀ i j, i ≠ j → Ha.CSqOnly (a i) (a j)) → ¬ Ha.RatL ρ (∑ i, a i)

/-- `apollonius-on-unordered-irrationals-a03`. "We can take, not only one mean line between two lines commensurable in
square, but three or four, and so on to infinity, since we can take between two given lines as many lines as we wish
in continued proportion." -/
def c13 : Prop :=
  (∀ a b : ℝ, 0 < a → 0 < b → ∀ n : ℕ, 1 ≤ n → ∃ x : ℕ → ℝ, Ha.Cont a b n x) ∧
  (∀ a b : ℝ, 0 < a → 0 < b → (∃ q : ℚ, a ^ 2 = q * b ^ 2) → ∀ n : ℕ, 1 ≤ n → ∃ x : ℕ → ℝ, Ha.Cont a b n x)

theorem c13_true : c13 :=
  ⟨fun a b ha hb n _ => Ha.means a b ha hb n, fun a b ha hb _ n _ => Ha.means a b ha hb n⟩

/-- `apollonius-on-unordered-irrationals-a06`. "We can make two, three or four subtractions ... the remaining lines are
irrational ...: if from a rational line we subtract another rational line commensurable with the whole in square, we
obtain as remainder an apotome; and if from this subtracted rational line, the annex, we subtract another rational
line commensurable with it in square, we obtain as remainder an apotome." -/
def c14 : Prop :=
  ∀ ρ a b c : ℝ, 0 < ρ → Ha.RatL ρ a → Ha.RatL ρ b → Ha.RatL ρ c → b < a → c < b → Ha.CSqOnly a b →
    Ha.CSqOnly b c → ¬ Ha.RatL ρ (a - b) ∧ ¬ Ha.RatL ρ (b - c)

theorem c14_true : c14 := fun _ _ _ _ hρ ha hb hc hba hcb hab hbc =>
  ⟨Ha.x73 hρ ha hb hba hab, Ha.x73 hρ hb hc hcb hbc⟩

/- c15 `apollonius-on-unordered-irrationals-a07`. "It is impossible to stop ...; the infinity of the irrationals shows
itself, since the continued proportion does not stop, the addition has no end, nor the subtraction." Not statable:
too vague (an infinity of kinds of irrationals). -/

/- c16 `apollonius-on-unordered-irrationals-a09`. "If from the medial line infinitely many lines follow, ... from the other
irrationals, in order or not, follows a number of lines infinitely many times infinite." Not statable: too vague. -/

/-! ### Apollonius, *Plane Loci* (Pappus, Collection VII) -/

/-- `apollonius-plane-loci-i-main`. "If two straight lines are drawn, from one given point or from two, either in a
straight line or parallel or containing a given angle, and either having a ratio to one another or containing a given
area, and the end of one touches a plane locus given in position, the end of the other will also touch a plane locus
given in position." From `P` and `Q` (possibly equal); `QY` makes with `PX` the given angle `BAC` (straight line or
parallel when `A, B, C` are collinear); `QY : PX` a given ratio, or `PX · QY` a given area. -/
def c17 : Prop :=
  ∀ (S : Set Pt) (P Q A B C : Pt), Constructible S P → Constructible S Q → Constructible S A → Constructible S B →
    Constructible S C → B ≠ A → C ≠ A → ∀ L : Set Pt, Ha.GLoc S L →
    (∀ k, Ha.GRatio S k → ∃ L', Ha.GLoc S L' ∧
      ∀ X ∈ L, X ≠ P → Q + k • Ha.rot (B - A) (C - A) (X - P) ∈ L') ∧
    (∀ k, Ha.GArea S k → ∃ L', Ha.GLoc S L' ∧
      ∀ X ∈ L, X ≠ P → Q + (k / ‖X - P‖ ^ 2) • Ha.rot (B - A) (C - A) (X - P) ∈ L')

/-- `apollonius-plane-loci-i-1`. "If of a straight line given in magnitude one end is given, the other will touch a
concave circumference given in position." One given circle contains the locus (R14). -/
def c18 : Prop :=
  ∀ (S : Set Pt) (A : Pt) (d : ℝ), Constructible S A → paGLen S d → 0 < d →
    paOnCircle S (fun X => dist A X = d)

theorem c18_true : c18 := by
  rintro S A d cA hd _
  exact ⟨A, d, cA, hd, fun X hX => by rw [dist_comm]; exact hX⟩

/-- `apollonius-plane-loci-i-2`. "If from two given points straight lines are inflected containing a given angle,
their common point will touch a concave circumference given in position." The common point on a given side of the
base (one arc, R8). -/
def c19 : Prop :=
  ∀ (S : Set Pt) (A B C₀ : Pt) (θ : ℝ), Constructible S A → Constructible S B → Constructible S C₀ → A ≠ B →
    C₀ ∉ line[ℝ, A, B] → Ha.GAngle S θ → 0 < θ → θ < π →
    paOnCircle S (fun X => (line[ℝ, A, B]).SSameSide X C₀ ∧ ∠ A X B = θ)

/-- `apollonius-plane-loci-i-3`. "If of a triangular area given in magnitude the base is given in position and
magnitude, its vertex will touch a straight line given in position." Vertex on a given side of the base (R8). -/
def c20 : Prop :=
  ∀ (S : Set Pt) (B₁ B₂ C₀ : Pt) (K : ℝ), Constructible S B₁ → Constructible S B₂ → Constructible S C₀ →
    B₁ ≠ B₂ → C₀ ∉ line[ℝ, B₁, B₂] → paGArea S K → 0 < K →
    paOnLine S (fun V => (line[ℝ, B₁, B₂]).SSameSide V C₀ ∧ area (convexHull ℝ {B₁, B₂, V}) = K)

/-- `apollonius-plane-loci-i-4`. "If of a straight line given in magnitude and drawn parallel to some straight line
given in position one end touches a straight line given in position, the other will also touch a straight line given
in position." The line drawn in the sense `P₂ → Q₂` of the given line (R8). -/
def c21 : Prop :=
  ∀ (S : Set Pt) (P₁ Q₁ P₂ Q₂ : Pt) (d : ℝ), Constructible S P₁ → Constructible S Q₁ → Constructible S P₂ →
    Constructible S Q₂ → P₁ ≠ Q₁ → P₂ ≠ Q₂ → paGLen S d → 0 < d →
    paOnLine S (fun Y => ∃ X ∈ line[ℝ, P₁, Q₁], ∃ t : ℝ, 0 < t ∧ Y - X = t • (Q₂ - P₂) ∧ dist X Y = d)

theorem c21_true : c21 := by
  rintro S P₁ Q₁ P₂ Q₂ d c1 c2 c3 c4 h1 h2 ⟨p, q, cp, cq, hpq⟩ hd
  obtain ⟨L, cL, hL⟩ := BookI.Prop20to23Aux.constructible_transfer c3 cp cq
  have hn : 0 < ‖Q₂ - P₂‖ := norm_pos_iff.2 (sub_ne_zero.2 h2.symm)
  set t0 := d / ‖Q₂ - P₂‖ with ht0
  have ht0n : t0 * ‖Q₂ - P₂‖ = d := by rw [ht0]; field_simp
  have hT : dist (P₂ + t0 • (Q₂ - P₂)) P₂ = dist L P₂ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hd hn), ht0n, dist_comm, hL, hpq]
  have cT : Constructible S (P₂ + t0 • (Q₂ - P₂)) :=
    .lineCircle c3 c4 c3 cL h2 ((BookI.Prop43to46Aux.mem_line_iff).2 ⟨t0, rfl⟩) hT
  refine ⟨line[ℝ, P₁ + (P₂ + t0 • (Q₂ - P₂)) - P₂, Q₁ + (P₂ + t0 • (Q₂ - P₂)) - P₂],
    ⟨_, _, BookI.Prop39to42Aux.constructible_translate c1 cT c3,
      BookI.Prop39to42Aux.constructible_translate c2 cT c3, fun h => h1 (add_right_cancel (sub_left_inj.mp h)), rfl⟩, ?_⟩
  rintro Y ⟨X, hX, t, ht, hY, hXY⟩
  have htt : t = t0 := by
    rw [dist_comm, dist_eq_norm, hY, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hXY
    rw [ht0, ← hXY]; field_simp
  subst htt
  obtain ⟨r, hr⟩ := (BookI.Prop43to46Aux.mem_line_iff).1 hX
  show Y ∈ line[ℝ, _, _]
  refine (BookI.Prop43to46Aux.mem_line_iff).2 ⟨r, ?_⟩
  rw [show Y = X + t0 • (Q₂ - P₂) by rw [← hY]; abel, hr]
  module

/-- `apollonius-plane-loci-i-5`. "If from some point straight lines are drawn at given angles to two straight lines
given in position, parallel or meeting, either having a given ratio to one another, or such that one together with
the line to which the other has a given ratio is given, the point will touch a straight line given in position."
Signed lengths (positive on the side of a given point, R8); the degenerate case in which every point satisfies the
condition is excluded. -/
def c22 : Prop :=
  ∀ (S : Set Pt) (P₁ Q₁ C₁ P₂ Q₂ C₂ : Pt) (θ₁ θ₂ : ℝ),
    Constructible S P₁ → Constructible S Q₁ → Constructible S C₁ →
    Constructible S P₂ → Constructible S Q₂ → Constructible S C₂ → P₁ ≠ Q₁ → P₂ ≠ Q₂ →
    line[ℝ, P₁, Q₁] ≠ line[ℝ, P₂, Q₂] → C₁ ∉ line[ℝ, P₁, Q₁] → C₂ ∉ line[ℝ, P₂, Q₂] →
    Ha.GAngle S θ₁ → Ha.GAngle S θ₂ → 0 < θ₁ → θ₁ < π → 0 < θ₂ → θ₂ < π →
    (∀ k : ℝ, paGRatio S k →
      let cond := fun X => paObl P₁ Q₁ C₁ θ₁ X = k * paObl P₂ Q₂ C₂ θ₂ X
      (∃ Y, ¬ cond Y) → paOnLine S cond) ∧
    (∀ k d : ℝ, paGRatio S k → paGLen S d →
      let cond := fun X => paObl P₁ Q₁ C₁ θ₁ X + paObl P₂ Q₂ C₂ θ₂ X / k = d
      (∃ Y, ¬ cond Y) → paOnLine S cond)

/-- `apollonius-plane-loci-i-6`. "If there are any number of straight lines given in position, and straight lines are
drawn to them from some point at given angles, and the rectangle under a given line and one drawn together with the
rectangle under a given line and another drawn is equal to the rectangle under a given line and another drawn, and
the rest likewise, the point will touch a straight line given in position." The lines `P i Q i`, angles `θ i`, given
lines `g i`; the drawn lines (signed, R8) indexed by `I` on one side, the rest on the other; the degenerate case in
which every point satisfies the condition is excluded. -/
def c23 : Prop :=
  ∀ (S : Set Pt) (n : ℕ) (P Q C : Fin n → Pt) (θ g : Fin n → ℝ) (I : Finset (Fin n)),
    (∀ i, Constructible S (P i) ∧ Constructible S (Q i) ∧ Constructible S (C i)) →
    (∀ i, P i ≠ Q i ∧ C i ∉ line[ℝ, P i, Q i]) →
    (∀ i, Ha.GAngle S (θ i) ∧ 0 < θ i ∧ θ i < π) → (∀ i, paGLen S (g i) ∧ 0 < g i) →
    let cond := fun X => ∑ i ∈ I, g i * paObl (P i) (Q i) (C i) (θ i) X =
      ∑ i ∈ Iᶜ, g i * paObl (P i) (Q i) (C i) (θ i) X
    (∃ Y, ¬ cond Y) → paOnLine S cond

/-- `apollonius-plane-loci-ii-1`. "If from two given points straight lines are inflected, and the squares on them
differ by a given area, the point will touch a straight line given in position." The square on the line from `A`
exceeds that on the line from `B` (R8). -/
def c24 : Prop :=
  ∀ (S : Set Pt) (A B : Pt) (K : ℝ), Constructible S A → Constructible S B → A ≠ B → paGArea S K → 0 < K →
    paOnLine S (fun X => dist X A ^ 2 - dist X B ^ 2 = K)

/-- `apollonius-plane-loci-ii-2`. "And if they are in a given ratio, either a straight line or a circumference." -/
def c25 : Prop :=
  ∀ (S : Set Pt) (A B : Pt) (k : ℝ), Constructible S A → Constructible S B → A ≠ B → paGRatio S k →
    paOnLine S (fun X => dist X A = k * dist X B) ∨ paOnCircle S (fun X => dist X A = k * dist X B)

end OldestOpen.Listed.r3u23
