import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u18, half a: Apollonius, *Conics* I.3–I.26

Definitions used (Apollonius I, defs. 1–6, and the naming in I.11–I.14), and conventions beyond the shared rules.

* Space is `E3 := EuclideanSpace ℝ (Fin 3)`, the plane is `OldestOpen.Euclid.Pt`.
* A **cone** (I def. 1–3) is given by its vertex `V`, the centre `O` and radius `ρ > 0` of its base circle, and an
  orthonormal pair `u1, u2` spanning the plane of the base; `V` is not in that plane (`ConeOK`). The base circle is
  `circ O u1 u2 ρ = {O + a u1 + b u2 | a² + b² = ρ²}`, the base disk `disk` (`≤`). The **conical surface** (the two
  vertical surfaces) is traced by the line through `V` and a point of the circle: `surf = {V + l (Q - V)}`, `l ∈ ℝ`;
  the surface on the side of the base is `nappe … 1` (`l ≥ 0`), the vertically opposite one `nappe … (-1)`
  (`l ≤ 0`). The **cone** (solid figure) is `coneSolid` (`Q` in the disk, `0 ≤ l ≤ 1`), its lateral surface
  `lateral`. The **axis** is the line `VO`; the cone is **right** when the axis is perpendicular to the base
  (`Right`), otherwise **oblique**.
* Because the frame `u1, u2` is arbitrary, the **axial triangle** of each statement is `V B Γ` with
  `B = O + ρ u1`, `Γ = O - ρ u1`; `u2` is then the direction, in the base, perpendicular to `BΓ`.
* A plane is `plane P g1 g2 = {P + x g1 + y g2}` (`g1, g2` independent). A plane meeting the plane of the base in a
  line perpendicular to `BΓ` (or `BΓ` produced) at `M = O + m u1` is `cutPlane m α = {M + x u2 + y g}` with
  `g = α u1 + (V - O)` (every such plane other than the base plane is one of these); its common section with the
  axial plane, the **diameter of the section**, is `diam m α = {M + y g}`. A plane parallel to the base at the ratio
  `κ` along the axis is `plane (V + κ (O - V)) u1 u2`.
* **Subcontrary** (I.5): a plane perpendicular to an axial plane that is itself perpendicular to the base, cutting
  the two sides (as rays from the vertex) at `K, H` with `∠VKH = ∠VΓB`.
* "Inside" a solid nappe is `insideNappe` (open disk, `l > 0`).
* After I.11–I.14 the sections are used by their symptom, in the plane of the section, as Apollonius names them there:
  with vertex `A`, diameter direction `d`, ordinate direction `e` (unit, independent), latus rectum `p > 0` and
  transverse side `a > 0`, `curve A d e p c = {A + s d + t e | s ≥ 0, t² = p s + c s²}`; `c = 0` is the parabola,
  `c = p/a` the hyperbola, `c = -p/a` the ellipse (the circle is the ellipse with `p = a`, `e ⟂ d`). The region
  **within** the section is `inside` (`s > 0`, `t² < p s + c s²`); **outside** means neither on nor within. The
  opposite sections (I.14) are `curve A d e p (p/a)` and `curve (A - a d) (-d) e p (p/a)`.
* "Square on the ordinate" is `t²` (`‖e‖ = 1`), "abscissa" is `s` (`‖d‖ = 1`); in I.11–I.13 these are distances.
-/

namespace OldestOpen.Listed.r3u18

open OldestOpen.Euclid EuclideanGeometry

namespace Ha

abbrev E3 := EuclideanSpace ℝ (Fin 3)

section generic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A conic by its symptom (see the header). -/
def curve (A d e : E) (p c : ℝ) : Set E :=
  {X | ∃ s t : ℝ, X = A + s • d + t • e ∧ 0 ≤ s ∧ t ^ 2 = p * s + c * s ^ 2}

/-- The region within the section. -/
def inside (A d e : E) (p c : ℝ) : Set E :=
  {X | ∃ s t : ℝ, X = A + s • d + t • e ∧ 0 < s ∧ t ^ 2 < p * s + c * s ^ 2}

/-- Outside the section: neither on it nor within it. -/
def outside (A d e : E) (p c : ℝ) : Set E := {X | X ∉ curve A d e p c ∧ X ∉ inside A d e p c}

theorem mem_outside {A d e X : E} {p c : ℝ} :
    X ∈ outside A d e p c ↔ X ∉ curve A d e p c ∧ X ∉ inside A d e p c := Iff.rfl

theorem coord_eq {d e : E} (h : LinearIndependent ℝ ![d, e]) {A : E} {s t s' t' : ℝ}
    (hx : A + s • d + t • e = A + s' • d + t' • e) : s = s' ∧ t = t' := by
  have h0 : (s - s') • d + (t - t') • e = 0 := by
    have : (s - s') • d + (t - t') • e = (A + s • d + t • e) - (A + s' • d + t' • e) := by module
    rw [this, hx, sub_self]
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h _ _ h0
  exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩

theorem mem_curve_iff {d e : E} (h : LinearIndependent ℝ ![d, e]) {A : E} {p c s t : ℝ} :
    A + s • d + t • e ∈ curve A d e p c ↔ 0 ≤ s ∧ t ^ 2 = p * s + c * s ^ 2 := by
  constructor
  · rintro ⟨s', t', hx, hs, ht⟩
    obtain ⟨h1, h2⟩ := coord_eq h hx
    subst h1 h2
    exact ⟨hs, ht⟩
  · rintro ⟨hs, ht⟩
    exact ⟨s, t, rfl, hs, ht⟩

theorem mem_inside_iff {d e : E} (h : LinearIndependent ℝ ![d, e]) {A : E} {p c s t : ℝ} :
    A + s • d + t • e ∈ inside A d e p c ↔ 0 < s ∧ t ^ 2 < p * s + c * s ^ 2 := by
  constructor
  · rintro ⟨s', t', hx, hs, ht⟩
    obtain ⟨h1, h2⟩ := coord_eq h hx
    subst h1 h2
    exact ⟨hs, ht⟩
  · rintro ⟨hs, ht⟩
    exact ⟨s, t, rfl, hs, ht⟩

theorem mono_eq {p c s s' : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h : p * s + c * s ^ 2 = p * s' + c * s' ^ 2) : s = s' := by
  have h1 : (s - s') * (p + c * (s + s')) = 0 := by linear_combination h
  have h2 : 0 < p + c * (s + s') := by positivity
  rcases mul_eq_zero.1 h1 with h3 | h3
  · linarith
  · linarith

theorem bisect {d e : E} (h : LinearIndependent ℝ ![d, e]) {A₀ X Y : E} {p c κ : ℝ}
    (hX : X ∈ curve A₀ d e p c) (hY : Y ∈ curve A₀ d e p c) (hne : X ≠ Y) (hκ : Y - X = κ • e) :
    ∃ s : ℝ, midpoint ℝ X Y = A₀ + s • d := by
  obtain ⟨s₁, t₁, rfl, -, h1⟩ := hX
  obtain ⟨s₂, t₂, rfl, -, h2⟩ := hY
  have h3 : A₀ + s₂ • d + t₂ • e = A₀ + s₁ • d + (t₁ + κ) • e := by
    rw [show A₀ + s₁ • d + (t₁ + κ) • e = (A₀ + s₁ • d + t₁ • e) + κ • e by module, ← hκ]; abel
  obtain ⟨hs, -⟩ := coord_eq h h3
  have ht : t₂ = -t₁ := by
    have hsq : t₂ ^ 2 = t₁ ^ 2 := by rw [h2, h1, hs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h' | h'
    · exact (hne (by rw [hs, h'])).elim
    · exact h'
  refine ⟨s₁, ?_⟩
  rw [midpoint_eq_smul_add, invOf_eq_inv, hs, ht]
  module

end generic

/-- A plane conic's data: unit diameter and ordinate directions, independent; positive latus rectum. -/
def PConic (d e : Pt) (p : ℝ) : Prop := ‖d‖ = 1 ∧ ‖e‖ = 1 ∧ LinearIndependent ℝ ![d, e] ∧ 0 < p

/-- Any conic section: parabola, hyperbola or ellipse (circle included). -/
def ConicCoef (p c : ℝ) : Prop := c = 0 ∨ ∃ a : ℝ, 0 < a ∧ (c = p / a ∨ c = -(p / a))

/-- Parabola or hyperbola. -/
def ParHypCoef (p c : ℝ) : Prop := c = 0 ∨ ∃ a : ℝ, 0 < a ∧ c = p / a

theorem ParHypCoef.nonneg {p c : ℝ} (hp : 0 < p) (h : ParHypCoef p c) : 0 ≤ c := by
  rcases h with rfl | ⟨a, ha, rfl⟩
  · exact le_rfl
  · positivity

theorem span2 {d e : Pt} (h : LinearIndependent ℝ ![d, e]) (v : Pt) : ∃ α β : ℝ, v = α • d + β • e := by
  have hs := h.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hv : v ∈ Submodule.span ℝ (Set.range ![d, e]) := hs ▸ Submodule.mem_top
  have hr : Set.range ![d, e] = {d, e} := by ext x; simp [eq_comm, or_comm]
  rw [hr, Submodule.mem_span_pair] at hv
  obtain ⟨α, β, hαβ⟩ := hv
  exact ⟨α, β, hαβ.symm⟩

theorem circ_aux {O u X : Pt} {r : ℝ} (hu : ‖u‖ = 1) (hX : dist X O = r)
    (hA : X ≠ O + r • u) (hB : X ≠ O - r • u) :
    dist X (O + inner ℝ (X - O) u • u) ^ 2 = r ^ 2 - (inner ℝ (X - O) u) ^ 2 ∧
    dist (O + r • u) (O + inner ℝ (X - O) u • u) * dist (O + inner ℝ (X - O) u • u) (O - r • u) =
      r ^ 2 - (inner ℝ (X - O) u) ^ 2 ∧
    0 < r ^ 2 - (inner ℝ (X - O) u) ^ 2 := by
  set w := inner ℝ (X - O) u with hw
  have hXO : ‖X - O‖ = r := by rw [← dist_eq_norm]; exact hX
  have h1 : dist X (O + w • u) ^ 2 = r ^ 2 - w ^ 2 := by
    rw [dist_eq_norm, show X - (O + w • u) = (X - O) - w • u by abel, norm_sub_sq_real, inner_smul_right,
      ← hw, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, hXO]
    ring
  have h2 : dist (O + r • u) (O + w • u) = |r - w| := by
    rw [dist_eq_norm, show (O + r • u) - (O + w • u) = (r - w) • u by module, norm_smul, Real.norm_eq_abs,
      hu, mul_one]
  have h3 : dist (O + w • u) (O - r • u) = |w + r| := by
    rw [dist_eq_norm, show (O + w • u) - (O - r • u) = (w + r) • u by module, norm_smul, Real.norm_eq_abs,
      hu, mul_one]
  have hpos : 0 < r ^ 2 - w ^ 2 := by
    have h0 : 0 ≤ r ^ 2 - w ^ 2 := h1 ▸ sq_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hd : dist X (O + w • u) = 0 := by
        have : dist X (O + w • u) ^ 2 = 0 := by rw [h1, ← h]
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have hXe : X = O + w • u := dist_eq_zero.1 hd
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : w ^ 2 = r ^ 2) with h' | h'
      · exact hA (by rw [hXe, h'])
      · exact hB (by rw [hXe, h']; module)
  refine ⟨h1, ?_, hpos⟩
  rw [h2, h3, ← abs_mul, show (r - w) * (w + r) = r ^ 2 - w ^ 2 by ring, abs_of_pos hpos]

/-! ### Cones in space -/

/-- An orthonormal pair. -/
def Frame (u1 u2 : E3) : Prop := ‖u1‖ = 1 ∧ ‖u2‖ = 1 ∧ inner ℝ u1 u2 = 0

/-- A cone: base circle centre `O`, radius `ρ > 0`, in the plane through `O` spanned by the frame; vertex off it. -/
def ConeOK (V O u1 u2 : E3) (ρ : ℝ) : Prop :=
  Frame u1 u2 ∧ 0 < ρ ∧ ¬ ∃ x y : ℝ, V = O + x • u1 + y • u2

def circ (O u1 u2 : E3) (ρ : ℝ) : Set E3 :=
  {Q | ∃ a b : ℝ, Q = O + a • u1 + b • u2 ∧ a ^ 2 + b ^ 2 = ρ ^ 2}

def disk (O u1 u2 : E3) (ρ : ℝ) : Set E3 :=
  {Q | ∃ a b : ℝ, Q = O + a • u1 + b • u2 ∧ a ^ 2 + b ^ 2 ≤ ρ ^ 2}

def openDisk (O u1 u2 : E3) (ρ : ℝ) : Set E3 :=
  {Q | ∃ a b : ℝ, Q = O + a • u1 + b • u2 ∧ a ^ 2 + b ^ 2 < ρ ^ 2}

/-- The conical surface (both vertical surfaces), I def. 1. -/
def surf (V O u1 u2 : E3) (ρ : ℝ) : Set E3 :=
  {X | ∃ Q ∈ circ O u1 u2 ρ, ∃ l : ℝ, X = V + l • (Q - V)}

/-- One of the two vertical surfaces: `σ = 1` the side of the base, `σ = -1` the opposite one. -/
def nappe (V O u1 u2 : E3) (ρ σ : ℝ) : Set E3 :=
  {X | ∃ Q ∈ circ O u1 u2 ρ, ∃ l : ℝ, 0 ≤ σ * l ∧ X = V + l • (Q - V)}

/-- The lateral surface of the cone (between vertex and base circle). -/
def lateral (V O u1 u2 : E3) (ρ : ℝ) : Set E3 :=
  {X | ∃ Q ∈ circ O u1 u2 ρ, ∃ l ∈ Set.Icc (0 : ℝ) 1, X = V + l • (Q - V)}

/-- The cone, I def. 3: the figure bounded by the circle and the conical surface between vertex and circle. -/
def coneSolid (V O u1 u2 : E3) (ρ : ℝ) : Set E3 :=
  {X | ∃ Q ∈ disk O u1 u2 ρ, ∃ l ∈ Set.Icc (0 : ℝ) 1, X = V + l • (Q - V)}

/-- The solid enclosed by both vertical surfaces. -/
def solidDouble (V O u1 u2 : E3) (ρ : ℝ) : Set E3 :=
  {X | ∃ Q ∈ disk O u1 u2 ρ, ∃ l : ℝ, X = V + l • (Q - V)}

/-- The solid enclosed by the surface on the side of the base. -/
def solidNappe (V O u1 u2 : E3) (ρ : ℝ) : Set E3 :=
  {X | ∃ Q ∈ disk O u1 u2 ρ, ∃ l : ℝ, 0 ≤ l ∧ X = V + l • (Q - V)}

/-- Strictly inside that surface. -/
def insideNappe (V O u1 u2 : E3) (ρ : ℝ) : Set E3 :=
  {X | ∃ Q ∈ openDisk O u1 u2 ρ, ∃ l : ℝ, 0 < l ∧ X = V + l • (Q - V)}

/-- Right cone: the axis is perpendicular to the base (I def. 3). -/
def Right (V O u1 u2 : E3) : Prop := inner ℝ (V - O) u1 = 0 ∧ inner ℝ (V - O) u2 = 0

def plane (P g1 g2 : E3) : Set E3 := {X | ∃ x y : ℝ, X = P + x • g1 + y • g2}

/-- A plane meeting the base plane in the line through `O + m u1` perpendicular to `BΓ`. -/
def cutPlane (V O u1 u2 : E3) (m α : ℝ) : Set E3 :=
  {X | ∃ x y : ℝ, X = O + m • u1 + x • u2 + y • (α • u1 + (V - O))}

/-- Its common section with the axial triangle's plane (the diameter of the section). -/
def diam (V O u1 : E3) (m α : ℝ) : Set E3 :=
  {X | ∃ y : ℝ, X = O + m • u1 + y • (α • u1 + (V - O))}

def IsCircle (S : Set E3) : Prop :=
  ∃ (Z v1 v2 : E3) (r : ℝ), Frame v1 v2 ∧ 0 < r ∧ S = circ Z v1 v2 r

/-- Subcontrary position (I.5). -/
def Subcontrary (V O u1 u2 : E3) (ρ : ℝ) (S : Set E3) : Prop :=
  ∃ v1 v2 : E3, Frame v1 v2 ∧ circ O v1 v2 ρ = circ O u1 u2 ρ ∧ inner ℝ (V - O) v2 = 0 ∧
    ∃ K H : E3, (∃ τ : ℝ, 0 < τ ∧ K = V + τ • (O + ρ • v1 - V)) ∧
      (∃ τ : ℝ, 0 < τ ∧ H = V + τ • (O - ρ • v1 - V)) ∧
      ∠ V K H = ∠ V (O - ρ • v1) (O + ρ • v1) ∧ S = plane K (H - K) v2

theorem indep3 {V O u1 u2 : E3} (hF : Frame u1 u2) (hV : ¬ ∃ x y : ℝ, V = O + x • u1 + y • u2)
    {c0 c1 c2 : ℝ} (h : c0 • (V - O) + c1 • u1 + c2 • u2 = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  obtain ⟨h1, h2, h12⟩ := hF
  have hc0 : c0 = 0 := by
    by_contra hc
    apply hV
    refine ⟨-(c0⁻¹ * c1), -(c0⁻¹ * c2), ?_⟩
    have e1 : V - O = c0⁻¹ • (c0 • (V - O)) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    have e2 : c0 • (V - O) = -(c1 • u1 + c2 • u2) := by
      rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact h
    rw [e2] at e1
    calc V = O + (V - O) := by abel
      _ = _ := by rw [e1]; module
  subst hc0
  have h' : c1 • u1 + c2 • u2 = 0 := by simpa using h
  have h21 : inner ℝ u2 u1 = 0 := by rw [real_inner_comm]; exact h12
  have i1 := congrArg (fun z => inner ℝ u1 z) h'
  have i2 := congrArg (fun z => inner ℝ u2 z) h'
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, h1, h2, h12, h21,
    inner_zero_right] at i1 i2
  norm_num at i1 i2
  exact ⟨rfl, i1, i2⟩

/-- Unit coordinate vectors of space. -/
noncomputable def ee (i : Fin 3) : E3 := EuclideanSpace.single i 1

end Ha

/-! ### The cone (I.3–I.14) -/

/-- apollonius-conics-books-i-iv-i-3 (I.3): "If a cone is cut by a plane through the vertex, the section is a
triangle." (The plane cuts the base.) -/
def c01 : Prop :=
  ∀ (V O u1 u2 : Ha.E3) (ρ : ℝ), Ha.ConeOK V O u1 u2 ρ →
    ∀ g1 g2 : Ha.E3, LinearIndependent ℝ ![g1, g2] →
      (∃ Q ∈ Ha.openDisk O u1 u2 ρ, Q ∈ Ha.plane V g1 g2) →
      ∃ B ∈ Ha.circ O u1 u2 ρ, ∃ Γ ∈ Ha.circ O u1 u2 ρ, B ≠ Γ ∧
        Ha.plane V g1 g2 ∩ Ha.coneSolid V O u1 u2 ρ = convexHull ℝ {V, B, Γ}

/-- apollonius-conics-books-i-iv-i-4 (I.4): "If either of the vertically opposite surfaces is cut by some plane
parallel to the circle along which the line describing the surface is carried, the plane enclosed within the
surface will be a circle having its centre on the axis, and the figure enclosed by the circle and the conic surface
cut off by the plane on the side of the vertex will be a cone." The figure cut off is the part of the solid
within the surface that is cut (axial parameter `l` of the same sign as `κ`) lying between the vertex and the
cutting plane (`|l| ≤ |κ|`). -/
def c02 : Prop :=
  ∀ (V O u1 u2 : Ha.E3) (ρ : ℝ), Ha.ConeOK V O u1 u2 ρ → ∀ κ : ℝ, κ ≠ 0 →
    ∃ (K : Ha.E3) (r : ℝ), (∃ μ : ℝ, K = V + μ • (O - V)) ∧ 0 < r ∧
      Ha.plane (V + κ • (O - V)) u1 u2 ∩ Ha.solidDouble V O u1 u2 ρ = Ha.disk K u1 u2 r ∧
      Ha.ConeOK V K u1 u2 r ∧
      {X | X ∈ Ha.solidDouble V O u1 u2 ρ ∧ ∃ l x y : ℝ, X = V + l • (O - V) + x • u1 + y • u2 ∧
          0 ≤ l * κ ∧ l * κ ≤ κ ^ 2} = Ha.coneSolid V K u1 u2 r

/-- apollonius-conics-books-i-iv-i-5 (I.5): "If an oblique cone is cut by a plane through the axis perpendicular to
the base, and is also cut by another plane perpendicular to the axial triangle, which cuts off on the side of the
vertex a triangle similar to the axial triangle but placed subcontrariwise, the section is a circle; let such a
section be called subcontrary." -/
def c03 : Prop :=
  ∀ (V O u1 u2 : Ha.E3) (ρ : ℝ), Ha.ConeOK V O u1 u2 ρ → ¬ Ha.Right V O u1 u2 →
    inner ℝ (V - O) u2 = 0 →
    ∀ K H : Ha.E3, K ∈ openSegment ℝ V (O + ρ • u1) → H ∈ openSegment ℝ V (O - ρ • u1) →
      ∠ V K H = ∠ V (O - ρ • u1) (O + ρ • u1) →
      Ha.IsCircle (Ha.plane K (H - K) u2 ∩ Ha.surf V O u1 u2 ρ)

/-- apollonius-conics-books-i-iv-i-6 (I.6): "If a cone is cut by a plane through the axis, and a point is taken on
the surface of the cone not on a side of the axial triangle, and from it a line is drawn parallel to a line drawn
from the circumference of the circle perpendicular to the base of the triangle, it will meet the axial triangle and,
produced to the other part of the surface, will be bisected by the triangle." -/
def c04 : Prop :=
  ∀ (V O u1 u2 : Ha.E3) (ρ : ℝ), Ha.ConeOK V O u1 u2 ρ →
    ∀ X ∈ Ha.lateral V O u1 u2 ρ, X ∉ segment ℝ V (O + ρ • u1) → X ∉ segment ℝ V (O - ρ • u1) →
      ∃ μ : ℝ, μ ≠ 0 ∧ X + μ • u2 ∈ convexHull ℝ {V, O + ρ • u1, O - ρ • u1} ∧
        X + (2 * μ) • u2 ∈ Ha.lateral V O u1 u2 ρ

/-- apollonius-conics-books-i-iv-i-7 (I.7): "If a cone is cut by a plane through the axis and also by another plane
cutting the plane of the base in a straight line perpendicular to the base of the axial triangle or to it produced,
the lines drawn from the section on the surface made by the cutting plane parallel to the line perpendicular to the
base of the triangle will fall on the common section of the cutting plane and the axial triangle and, produced to
the other part of the section, will be bisected by it; and if the cone is right, the line in the base will be
perpendicular to the common section of the cutting plane and the axial triangle; but if it is oblique, it will not
always be perpendicular, but only when the plane through the axis is perpendicular to the base." -/
def c05 : Prop :=
  ∀ (V O u1 u2 : Ha.E3) (ρ : ℝ), Ha.ConeOK V O u1 u2 ρ → ∀ m α : ℝ,
    (∀ X, X ∈ Ha.cutPlane V O u1 u2 m α → X ∈ Ha.nappe V O u1 u2 ρ 1 →
      ∃ μ : ℝ, X + μ • u2 ∈ Ha.diam V O u1 m α ∧ X + (2 * μ) • u2 ∈ Ha.cutPlane V O u1 u2 m α ∧
        X + (2 * μ) • u2 ∈ Ha.nappe V O u1 u2 ρ 1) ∧
    (Ha.Right V O u1 u2 → inner ℝ u2 (α • u1 + (V - O)) = 0) ∧
    (¬ Ha.Right V O u1 u2 → (inner ℝ u2 (α • u1 + (V - O)) = 0 ↔ inner ℝ (V - O) u2 = 0))

/-- apollonius-conics-books-i-iv-i-7c (I.7, corollary): "From this it is clear that ZH is a diameter of the section,
since it bisects the lines drawn parallel to some line ΔE, and that it can happen that parallels are bisected by the
diameter ZH even if they are not at right angles to it." -/
def c06 : Prop :=
  (∀ (V O u1 u2 : Ha.E3) (ρ : ℝ), Ha.ConeOK V O u1 u2 ρ → ∀ m α : ℝ, ∀ X Y : Ha.E3,
      X ∈ Ha.cutPlane V O u1 u2 m α → X ∈ Ha.nappe V O u1 u2 ρ 1 →
      Y ∈ Ha.cutPlane V O u1 u2 m α → Y ∈ Ha.nappe V O u1 u2 ρ 1 → X ≠ Y →
      (∃ κ : ℝ, Y - X = κ • u2) → midpoint ℝ X Y ∈ Ha.diam V O u1 m α) ∧
  (∃ (V O u1 u2 : Ha.E3) (ρ m α : ℝ), Ha.ConeOK V O u1 u2 ρ ∧ inner ℝ u2 (α • u1 + (V - O)) ≠ 0 ∧
      ∃ X Y : Ha.E3, X ∈ Ha.cutPlane V O u1 u2 m α ∧ X ∈ Ha.nappe V O u1 u2 ρ 1 ∧
        Y ∈ Ha.cutPlane V O u1 u2 m α ∧ Y ∈ Ha.nappe V O u1 u2 ρ 1 ∧ X ≠ Y ∧ ∃ κ : ℝ, Y - X = κ • u2)

/-- apollonius-conics-books-i-iv-i-8 (I.8): "If a cone is cut by a plane through the axis and also by another plane
cutting the base of the cone in a straight line perpendicular to the base of the axial triangle, and the diameter of
the section is either parallel to one side of the triangle or meets it beyond the vertex of the cone, and the
surface of the cone and the cutting plane are produced indefinitely, the section also will increase indefinitely,
and some line drawn from the section of the cone parallel to the line in the base of the cone will cut off from the
diameter of the section, towards its vertex, a line equal to any given line." -/
def c07 : Prop :=
  ∀ (V O u1 u2 : Ha.E3) (ρ : ℝ), Ha.ConeOK V O u1 u2 ρ → ∀ m α : ℝ, |m| < ρ →
    ((∃ κ : ℝ, α • u1 + (V - O) = κ • (O + ρ • u1 - V)) ∨
      (∃ κ : ℝ, α • u1 + (V - O) = κ • (O - ρ • u1 - V)) ∨
      (∃ τ : ℝ, τ < 0 ∧ V + τ • (O + ρ • u1 - V) ∈ Ha.diam V O u1 m α) ∨
      (∃ τ : ℝ, τ < 0 ∧ V + τ • (O - ρ • u1 - V) ∈ Ha.diam V O u1 m α)) →
    ∀ Z : Ha.E3, Z ∈ Ha.diam V O u1 m α → (Z ∈ segment ℝ V (O + ρ • u1) ∨ Z ∈ segment ℝ V (O - ρ • u1)) →
      ¬ Bornology.IsBounded (Ha.cutPlane V O u1 u2 m α ∩ Ha.nappe V O u1 u2 ρ 1) ∧
      ∀ L : ℝ, 0 < L → ∃ X ∈ Ha.cutPlane V O u1 u2 m α ∩ Ha.nappe V O u1 u2 ρ 1, ∃ μ : ℝ,
        X + μ • u2 ∈ Ha.diam V O u1 m α ∧ dist (X + μ • u2) Z = L

/-- apollonius-conics-books-i-iv-i-9 (I.9): "If a cone is cut by a plane meeting both sides of the axial triangle,
and neither parallel to the base nor placed subcontrariwise, the section will not be a circle." -/
def c08 : Prop :=
  ∀ (V O u1 u2 : Ha.E3) (ρ : ℝ), Ha.ConeOK V O u1 u2 ρ →
    ∀ P g1 g2 : Ha.E3, LinearIndependent ℝ ![g1, g2] →
      (∃ τ : ℝ, 0 < τ ∧ V + τ • (O + ρ • u1 - V) ∈ Ha.plane P g1 g2) →
      (∃ τ : ℝ, 0 < τ ∧ V + τ • (O - ρ • u1 - V) ∈ Ha.plane P g1 g2) →
      ¬ ((∃ a b : ℝ, g1 = a • u1 + b • u2) ∧ (∃ a b : ℝ, g2 = a • u1 + b • u2)) →
      ¬ Ha.Subcontrary V O u1 u2 ρ (Ha.plane P g1 g2) →
      ¬ Ha.IsCircle (Ha.plane P g1 g2 ∩ Ha.surf V O u1 u2 ρ)

/-- apollonius-conics-books-i-iv-i-10 (I.10): "If two points are taken on a section of a cone, the straight line
joining the points falls within the section, and produced in a straight line it falls outside." -/
def c09 : Prop :=
  ∀ (V O u1 u2 : Ha.E3) (ρ : ℝ), Ha.ConeOK V O u1 u2 ρ →
    ∀ P g1 g2 : Ha.E3, LinearIndependent ℝ ![g1, g2] → V ∉ Ha.plane P g1 g2 →
    ∀ X₁ X₂ : Ha.E3, X₁ ∈ Ha.plane P g1 g2 ∩ Ha.nappe V O u1 u2 ρ 1 →
      X₂ ∈ Ha.plane P g1 g2 ∩ Ha.nappe V O u1 u2 ρ 1 → X₁ ≠ X₂ →
      (∀ μ : ℝ, 0 < μ → μ < 1 → X₁ + μ • (X₂ - X₁) ∈ Ha.insideNappe V O u1 u2 ρ) ∧
      (∀ μ : ℝ, (μ < 0 ∨ 1 < μ) → X₁ + μ • (X₂ - X₁) ∉ Ha.solidNappe V O u1 u2 ρ)

/-- apollonius-conics-books-i-iv-i-11 (I.11): "If a cone is cut by a plane through the axis, and also by another
plane cutting the base of the cone in a line perpendicular to the base of the axial triangle, and if further the
diameter of the section is parallel to one side of the axial triangle, then any line drawn from the section of the
cone parallel to the common section of the cutting plane and the base, as far as the diameter, will equal in square
the rectangle contained by the line cut off from the diameter by it towards the vertex of the section and a certain
other line, which has to the line between the angle of the cone and the vertex of the section the ratio that the
square on the base of the axial triangle has to the rectangle contained by the remaining two sides of the triangle;
let such a section be called a parabola." -/
def c10 : Prop :=
  ∀ (V O u1 u2 : Ha.E3) (ρ : ℝ), Ha.ConeOK V O u1 u2 ρ → ∀ m α : ℝ, |m| < ρ →
    ((∃ κ : ℝ, α • u1 + (V - O) = κ • (O + ρ • u1 - V)) ∨
      (∃ κ : ℝ, α • u1 + (V - O) = κ • (O - ρ • u1 - V))) →
    ∀ Z : Ha.E3, Z ∈ Ha.diam V O u1 m α →
      ((∃ τ : ℝ, Z = V + τ • (O + ρ • u1 - V)) ∨ (∃ τ : ℝ, Z = V + τ • (O - ρ • u1 - V))) →
    ∀ p : ℝ, p / dist V Z = dist (O + ρ • u1) (O - ρ • u1) ^ 2 /
        (dist V (O + ρ • u1) * dist V (O - ρ • u1)) →
    ∀ X ∈ Ha.cutPlane V O u1 u2 m α ∩ Ha.nappe V O u1 u2 ρ 1, ∀ Y ∈ Ha.diam V O u1 m α, ∀ t : ℝ,
      X = Y + t • u2 → dist X Y ^ 2 = p * dist Y Z

/-- apollonius-conics-books-i-iv-i-12 (I.12): "If a cone is cut by a plane through the axis, and also by another
plane cutting the base in a line perpendicular to the base of the axial triangle, and the diameter of the section
produced meets one side of the axial triangle beyond the vertex of the cone, any line drawn from the section parallel
to the common section of the cutting plane and the base, as far as the diameter, will equal in square an area
applied to a certain line, to which the line on the diameter produced, subtending the exterior angle of the
triangle, has the ratio that the square on the line drawn from the vertex of the cone parallel to the diameter of
the section as far as the base of the triangle has to the rectangle contained by the segments of the base it makes,
having as breadth the line cut off from the diameter by it towards the vertex of the section, and exceeding by a
figure similar and similarly placed to the rectangle contained by the line subtending the exterior angle and the
parameter; let such a section be called a hyperbola." -/
def c11 : Prop :=
  ∀ (V O u1 u2 : Ha.E3) (ρ : ℝ), Ha.ConeOK V O u1 u2 ρ → ∀ m α : ℝ, |m| < ρ →
    ∀ Z Θ : Ha.E3, Z ∈ Ha.diam V O u1 m α → Θ ∈ Ha.diam V O u1 m α →
      (((∃ τ : ℝ, Z = V + τ • (O + ρ • u1 - V)) ∧ ∃ τ : ℝ, τ < 0 ∧ Θ = V + τ • (O - ρ • u1 - V)) ∨
        ((∃ τ : ℝ, Z = V + τ • (O - ρ • u1 - V)) ∧ ∃ τ : ℝ, τ < 0 ∧ Θ = V + τ • (O + ρ • u1 - V))) →
    ∀ K : Ha.E3, (∃ k : ℝ, K = O + k • u1) → (∃ κ : ℝ, K - V = κ • (α • u1 + (V - O))) →
    ∀ p : ℝ, 0 < p → dist Z Θ / p = dist V K ^ 2 / (dist (O + ρ • u1) K * dist K (O - ρ • u1)) →
    ∀ X ∈ Ha.cutPlane V O u1 u2 m α ∩ Ha.nappe V O u1 u2 ρ 1, ∀ Y ∈ Ha.diam V O u1 m α, ∀ t : ℝ,
      X = Y + t • u2 → dist X Y ^ 2 = p * dist Y Z + p / dist Z Θ * dist Y Z ^ 2

/-- apollonius-conics-books-i-iv-i-13 (I.13): "If a cone is cut by a plane through the axis, and also by another
plane meeting both sides of the axial triangle, neither parallel to the base nor subcontrary, and if the plane of the
base and the cutting plane meet in a line perpendicular either to the base of the axial triangle or to it produced,
any line drawn from the section parallel to the common section of the planes, as far as the diameter, will equal in
square an area applied to a certain line, to which the diameter of the section has the ratio that the square on the
line drawn from the vertex of the cone parallel to the diameter as far as the base of the triangle has to the
rectangle contained by the lines it cuts off on the sides of the triangle, having as breadth the line cut off from
the diameter by it towards the vertex of the section, and deficient by a figure similar and similarly placed to the
rectangle contained by the diameter and the parameter; let such a section be called an ellipse." -/
def c12 : Prop :=
  ∀ (V O u1 u2 : Ha.E3) (ρ : ℝ), Ha.ConeOK V O u1 u2 ρ → ∀ m α : ℝ,
    ∀ Z Θ : Ha.E3, Z ∈ Ha.diam V O u1 m α → Θ ∈ Ha.diam V O u1 m α →
      (∃ τ : ℝ, 0 < τ ∧ Z = V + τ • (O + ρ • u1 - V)) → (∃ τ : ℝ, 0 < τ ∧ Θ = V + τ • (O - ρ • u1 - V)) →
      ¬ Ha.Subcontrary V O u1 u2 ρ (Ha.cutPlane V O u1 u2 m α) →
    ∀ K : Ha.E3, (∃ k : ℝ, K = O + k • u1) → (∃ κ : ℝ, K - V = κ • (α • u1 + (V - O))) →
    ∀ p : ℝ, 0 < p → dist Z Θ / p = dist V K ^ 2 / (dist (O + ρ • u1) K * dist K (O - ρ • u1)) →
    ∀ X ∈ Ha.cutPlane V O u1 u2 m α ∩ Ha.nappe V O u1 u2 ρ 1, ∀ Y ∈ Ha.diam V O u1 m α, ∀ t : ℝ,
      X = Y + t • u2 → dist X Y ^ 2 = p * dist Y Z - p / dist Z Θ * dist Y Z ^ 2

/-- apollonius-conics-books-i-iv-i-14 (I.14): "If the vertically opposite surfaces are cut by a plane not through the
vertex, the section on each of the surfaces will be the so-called hyperbola; the diameter of both sections will be
the same, the parameters of the lines drawn to the diameter parallel to the line in the base of the cone will be
equal, and the transverse side of the figure common, namely the line between the vertices of the sections; let such
sections be called opposite." -/
def c13 : Prop :=
  ∀ (V O u1 u2 : Ha.E3) (ρ : ℝ), Ha.ConeOK V O u1 u2 ρ →
    ∀ P g1 g2 : Ha.E3, LinearIndependent ℝ ![g1, g2] → V ∉ Ha.plane P g1 g2 →
      (Ha.plane P g1 g2 ∩ Ha.nappe V O u1 u2 ρ 1).Nonempty →
      (Ha.plane P g1 g2 ∩ Ha.nappe V O u1 u2 ρ (-1)).Nonempty →
      ∃ (Z d e : Ha.E3) (p a : ℝ), ‖d‖ = 1 ∧ ‖e‖ = 1 ∧ LinearIndependent ℝ ![d, e] ∧ 0 < p ∧ 0 < a ∧
        (∃ x y : ℝ, e = x • u1 + y • u2) ∧
        Ha.plane P g1 g2 ∩ Ha.nappe V O u1 u2 ρ 1 = Ha.curve Z d e p (p / a) ∧
        Ha.plane P g1 g2 ∩ Ha.nappe V O u1 u2 ρ (-1) = Ha.curve (Z - a • d) (-d) e p (p / a)

/-! ### The sections by their symptoms (I.15–I.26) -/

/-- apollonius-conics-books-i-iv-i-15 (I.15): "If in an ellipse a line is drawn ordinatewise from the midpoint of the
diameter and produced both ways to the section, and as the produced line is to the diameter so the diameter is made
to some line, then any line drawn from the section to the produced line parallel to the diameter will equal in square
the area applied to that third proportional, having as breadth the line cut off by it towards the section, and
deficient by a figure similar to the rectangle contained by the line to which it is drawn and the parameter; and
produced to the other part of the section it will be bisected by the line to which it is drawn." -/
def c14 : Prop :=
  ∀ (A d e : Pt) (p a : ℝ), Ha.PConic d e p → 0 < a →
  ∀ β₁ β₂ q : ℝ, A + (a / 2) • d + β₁ • e ∈ Ha.curve A d e p (-(p / a)) →
    A + (a / 2) • d + β₂ • e ∈ Ha.curve A d e p (-(p / a)) → β₁ < β₂ → 0 < q →
    dist (A + (a / 2) • d + β₁ • e) (A + (a / 2) • d + β₂ • e) / dist A (A + a • d) =
      dist A (A + a • d) / q →
    Ha.curve A d e p (-(p / a)) ⊆
        Ha.curve (A + (a / 2) • d + β₁ • e) e d q
          (-(q / dist (A + (a / 2) • d + β₁ • e) (A + (a / 2) • d + β₂ • e))) ∧
    ∀ σ u : ℝ, A + (a / 2) • d + β₁ • e + σ • e + u • d ∈ Ha.curve A d e p (-(p / a)) →
      A + (a / 2) • d + β₁ • e + σ • e + (-u) • d ∈ Ha.curve A d e p (-(p / a))

/-- apollonius-conics-books-i-iv-i-16 (I.16): "If through the midpoint of the transverse side of the opposite
sections a line is drawn parallel to an ordinate, it will be a diameter of the opposite sections conjugate to the
given diameter." -/
def c15 : Prop :=
  ∀ (A d e : Pt) (p a : ℝ), Ha.PConic d e p → 0 < a →
    (∀ X Y : Pt, X ∈ Ha.curve A d e p (p / a) → Y ∈ Ha.curve (A - a • d) (-d) e p (p / a) →
      (∃ κ : ℝ, Y - X = κ • d) → ∃ l : ℝ, midpoint ℝ X Y = A - (a / 2) • d + l • e) ∧
    (∀ X Y : Pt, ((X ∈ Ha.curve A d e p (p / a) ∧ Y ∈ Ha.curve A d e p (p / a)) ∨
        (X ∈ Ha.curve (A - a • d) (-d) e p (p / a) ∧ Y ∈ Ha.curve (A - a • d) (-d) e p (p / a))) →
      X ≠ Y → (∃ κ : ℝ, Y - X = κ • e) → ∃ s : ℝ, midpoint ℝ X Y = A + s • d)

/-- apollonius-conics-books-i-iv-i-17 (I.17): "If in a section of a cone a straight line is drawn from the vertex of
the line parallel to an ordinate, it will fall outside the section." -/
def c16 : Prop :=
  ∀ (A d e : Pt) (p c : ℝ), Ha.PConic d e p → Ha.ConicCoef p c →
    ∀ t : ℝ, t ≠ 0 → A + t • e ∈ Ha.outside A d e p c

/-- apollonius-conics-books-i-iv-i-18 (I.18): "If a straight line meeting a section of a cone and produced both ways
falls outside the section, and some point is taken within the section, and through it a parallel to the meeting line
is drawn, the line so drawn, produced both ways, will meet the section." -/
def c17 : Prop :=
  ∀ (A d e : Pt) (p c : ℝ), Ha.PConic d e p → Ha.ConicCoef p c →
    ∀ X₀ v : Pt, X₀ ∈ Ha.curve A d e p c → v ≠ 0 →
      (∀ l : ℝ, l ≠ 0 → X₀ + l • v ∈ Ha.outside A d e p c) →
      ∀ P ∈ Ha.inside A d e p c, (∃ l : ℝ, 0 < l ∧ P + l • v ∈ Ha.curve A d e p c) ∧
        (∃ l : ℝ, l < 0 ∧ P + l • v ∈ Ha.curve A d e p c)

/-- apollonius-conics-books-i-iv-i-19 (I.19): "In every section of a cone, any straight line drawn from the diameter
parallel to an ordinate will meet the section." (From a point of the diameter within the section, as in the
proof.) -/
def c18 : Prop :=
  ∀ (A d e : Pt) (p c : ℝ), Ha.PConic d e p → Ha.ConicCoef p c →
    ∀ s₀ : ℝ, A + s₀ • d ∈ Ha.inside A d e p c → ∃ t : ℝ, A + s₀ • d + t • e ∈ Ha.curve A d e p c

/-- apollonius-conics-books-i-iv-i-20 (I.20): "If in a parabola two lines are dropped from the section ordinatewise to
the diameter, then as the squares on them are to each other, so will the lines cut off by them from the diameter on
the side of the vertex of the section be to each other." -/
def c19 : Prop :=
  ∀ (A d e : Pt) (p : ℝ), Ha.PConic d e p → ∀ s₁ t₁ s₂ t₂ : ℝ,
    A + s₁ • d + t₁ • e ∈ Ha.curve A d e p 0 → A + s₂ • d + t₂ • e ∈ Ha.curve A d e p 0 → 0 < s₂ →
    t₁ ^ 2 / t₂ ^ 2 = s₁ / s₂

/-- apollonius-conics-books-i-iv-i-21 (I.21): "If in a hyperbola or ellipse or circumference of a circle lines are
dropped ordinatewise to the diameter, the squares on them will have to the areas contained by the lines cut off by
them towards the ends of the transverse side of the figure the ratio that the upright side of the figure has to the
transverse side, and to each other the ratio of the areas contained by the lines cut off, as we said." (For the
circle the upright side is the diameter.) -/
def c20 : Prop :=
  (∀ (A d e : Pt) (p a σ : ℝ), Ha.PConic d e p → 0 < a → (σ = 1 ∨ σ = -1) →
    ∀ s₁ t₁ s₂ t₂ : ℝ, A + s₁ • d + t₁ • e ∈ Ha.curve A d e p (σ * p / a) →
      A + s₂ • d + t₂ • e ∈ Ha.curve A d e p (σ * p / a) →
      0 < s₁ → 0 < a + σ * s₁ → 0 < s₂ → 0 < a + σ * s₂ →
      t₁ ^ 2 / (s₁ * (a + σ * s₁)) = p / a ∧
      t₁ ^ 2 / t₂ ^ 2 = (s₁ * (a + σ * s₁)) / (s₂ * (a + σ * s₂))) ∧
  (∀ (O u : Pt) (r : ℝ), 0 < r → ‖u‖ = 1 → ∀ X₁ X₂ : Pt, dist X₁ O = r → dist X₂ O = r →
    X₁ ≠ O + r • u → X₁ ≠ O - r • u → X₂ ≠ O + r • u → X₂ ≠ O - r • u →
    dist X₁ (O + inner ℝ (X₁ - O) u • u) ^ 2 /
        (dist (O + r • u) (O + inner ℝ (X₁ - O) u • u) * dist (O + inner ℝ (X₁ - O) u • u) (O - r • u)) =
      (2 * r) / (2 * r) ∧
    dist X₁ (O + inner ℝ (X₁ - O) u • u) ^ 2 / dist X₂ (O + inner ℝ (X₂ - O) u • u) ^ 2 =
      (dist (O + r • u) (O + inner ℝ (X₁ - O) u • u) * dist (O + inner ℝ (X₁ - O) u • u) (O - r • u)) /
      (dist (O + r • u) (O + inner ℝ (X₂ - O) u • u) * dist (O + inner ℝ (X₂ - O) u • u) (O - r • u)))

/-- apollonius-conics-books-i-iv-i-22 (I.22): "If a straight line not meeting the diameter within the section cuts a
parabola or hyperbola in two points, produced it will meet the diameter of the section outside the section." -/
def c21 : Prop :=
  ∀ (A d e : Pt) (p c : ℝ), Ha.PConic d e p → Ha.ParHypCoef p c →
    ∀ X₁ X₂ : Pt, X₁ ∈ Ha.curve A d e p c → X₂ ∈ Ha.curve A d e p c → X₁ ≠ X₂ →
      (∀ l s : ℝ, X₁ + l • (X₂ - X₁) = A + s • d → A + s • d ∈ Ha.outside A d e p c) →
      ∃ l s : ℝ, X₁ + l • (X₂ - X₁) = A + s • d ∧ A + s • d ∈ Ha.outside A d e p c

/-- apollonius-conics-books-i-iv-i-23 (I.23): "If a straight line lying between both diameters cuts an ellipse,
produced it will meet each of the diameters outside the section." (The second diameter is the conjugate one of I.15,
through the centre parallel to the ordinates.) -/
def c22 : Prop :=
  ∀ (A d e : Pt) (p a : ℝ), Ha.PConic d e p → 0 < a →
  ∀ s₁ t₁ s₂ t₂ : ℝ, A + s₁ • d + t₁ • e ∈ Ha.curve A d e p (-(p / a)) →
    A + s₂ • d + t₂ • e ∈ Ha.curve A d e p (-(p / a)) →
    A + s₁ • d + t₁ • e ≠ A + s₂ • d + t₂ • e → 0 < (s₁ - a / 2) * (s₂ - a / 2) → 0 < t₁ * t₂ →
    (∃ l s : ℝ, A + s₁ • d + t₁ • e + l • ((A + s₂ • d + t₂ • e) - (A + s₁ • d + t₁ • e)) = A + s • d ∧
        A + s • d ∈ Ha.outside A d e p (-(p / a))) ∧
    (∃ l t : ℝ, A + s₁ • d + t₁ • e + l • ((A + s₂ • d + t₂ • e) - (A + s₁ • d + t₁ • e)) =
        A + (a / 2) • d + t • e ∧ A + (a / 2) • d + t • e ∈ Ha.outside A d e p (-(p / a)))

/-- apollonius-conics-books-i-iv-i-24 (I.24): "If a straight line meeting a parabola or hyperbola in one point and
produced both ways falls outside the section, it will meet the diameter." -/
def c23 : Prop :=
  ∀ (A d e : Pt) (p c : ℝ), Ha.PConic d e p → Ha.ParHypCoef p c →
    ∀ X₀ v : Pt, X₀ ∈ Ha.curve A d e p c → v ≠ 0 →
      (∀ l : ℝ, l ≠ 0 → X₀ + l • v ∈ Ha.outside A d e p c) → ∃ l s : ℝ, X₀ + l • v = A + s • d

/-- apollonius-conics-books-i-iv-i-25 (I.25): "If a straight line meeting an ellipse between both diameters and
produced both ways falls outside the section, it will meet each of the diameters." -/
def c24 : Prop :=
  ∀ (A d e : Pt) (p a : ℝ), Ha.PConic d e p → 0 < a →
    ∀ (s₀ t₀ : ℝ) (v : Pt), A + s₀ • d + t₀ • e ∈ Ha.curve A d e p (-(p / a)) → s₀ ≠ a / 2 → t₀ ≠ 0 →
      v ≠ 0 → (∀ l : ℝ, l ≠ 0 → A + s₀ • d + t₀ • e + l • v ∈ Ha.outside A d e p (-(p / a))) →
      (∃ l s : ℝ, A + s₀ • d + t₀ • e + l • v = A + s • d) ∧
      (∃ l t : ℝ, A + s₀ • d + t₀ • e + l • v = A + (a / 2) • d + t • e)

/-- apollonius-conics-books-i-iv-i-26 (I.26): "If in a parabola or hyperbola a straight line is drawn parallel to the
diameter of the section, it will meet the section in one point only." -/
def c25 : Prop :=
  ∀ (A d e : Pt) (p c : ℝ), Ha.PConic d e p → Ha.ParHypCoef p c →
    ∀ P : Pt, (¬ ∃ s : ℝ, P = A + s • d) → ∃! X : Pt, X ∈ Ha.curve A d e p c ∧ ∃ l : ℝ, X = P + l • d

/-! ### Proofs -/

theorem c02_true : c02 := by
  intro V O u1 u2 ρ hC κ hκ
  obtain ⟨hF, hρ, hV⟩ := hC
  have hk2 : 0 < κ ^ 2 := lt_of_le_of_ne (sq_nonneg κ) (Ne.symm (pow_ne_zero 2 hκ))
  have h1 : Ha.plane (V + κ • (O - V)) u1 u2 ∩ Ha.solidDouble V O u1 u2 ρ =
      Ha.disk (V + κ • (O - V)) u1 u2 (|κ| * ρ) := by
    ext X
    constructor
    · rintro ⟨⟨x, y, rfl⟩, ⟨Q, ⟨a, b, rfl, hab⟩, l, hl⟩⟩
      have hz : (l - κ) • (V - O) + (x - l * a) • u1 + (y - l * b) • u2 = 0 := by
        have : (l - κ) • (V - O) + (x - l * a) • u1 + (y - l * b) • u2 =
            (V + κ • (O - V) + x • u1 + y • u2) - (V + l • (O + a • u1 + b • u2 - V)) := by module
        rw [this, hl, sub_self]
      obtain ⟨e0, e1, e2⟩ := Ha.indep3 hF hV hz
      refine ⟨x, y, rfl, ?_⟩
      have hx : x = κ * a := by rw [show l = κ by linarith] at e1; linarith
      have hy : y = κ * b := by rw [show l = κ by linarith] at e2; linarith
      rw [hx, hy, show (|κ| * ρ) ^ 2 = κ ^ 2 * ρ ^ 2 by rw [mul_pow, sq_abs]]
      calc (κ * a) ^ 2 + (κ * b) ^ 2 = κ ^ 2 * (a ^ 2 + b ^ 2) := by ring
        _ ≤ κ ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left hab hk2.le
    · rintro ⟨x, y, rfl, hxy⟩
      refine ⟨⟨x, y, rfl⟩, O + (x / κ) • u1 + (y / κ) • u2, ⟨x / κ, y / κ, rfl, ?_⟩, κ, ?_⟩
      · rw [div_pow, div_pow, ← add_div, div_le_iff₀ hk2]
        rw [mul_pow, sq_abs] at hxy
        linarith
      · have : κ • (O + (x / κ) • u1 + (y / κ) • u2 - V) =
            κ • (O - V) + (κ * (x / κ)) • u1 + (κ * (y / κ)) • u2 := by module
        rw [this, mul_div_cancel₀ _ hκ, mul_div_cancel₀ _ hκ]
        abel
  refine ⟨V + κ • (O - V), |κ| * ρ, ⟨κ, rfl⟩, mul_pos (abs_pos.2 hκ) hρ, h1,
    ⟨hF, mul_pos (abs_pos.2 hκ) hρ, ?_⟩, ?_⟩
  · rintro ⟨x, y, hxy⟩
    apply hκ
    have hz : κ • (V - O) + (-x) • u1 + (-y) • u2 = 0 := by
      have : κ • (V - O) + (-x) • u1 + (-y) • u2 = V - (V + κ • (O - V) + x • u1 + y • u2) := by module
      rw [this, ← hxy, sub_self]
    exact (Ha.indep3 hF hV hz).1
  · ext X
    constructor
    · rintro ⟨⟨Q, ⟨a, b, rfl, hab⟩, l', rfl⟩, l, x, y, hX, h0, h1'⟩
      have hz : (l - l') • (V - O) + (l' * a - x) • u1 + (l' * b - y) • u2 = 0 := by
        have : (l - l') • (V - O) + (l' * a - x) • u1 + (l' * b - y) • u2 =
            (V + l' • (O + a • u1 + b • u2 - V)) - (V + l • (O - V) + x • u1 + y • u2) := by module
        rw [this, hX, sub_self]
      have hll : l' = l := by linarith [(Ha.indep3 hF hV hz).1]
      subst hll
      refine ⟨V + κ • (O - V) + (κ * a) • u1 + (κ * b) • u2, ⟨κ * a, κ * b, rfl, ?_⟩, l' / κ, ⟨?_, ?_⟩, ?_⟩
      · have e : (|κ| * ρ) ^ 2 = κ ^ 2 * ρ ^ 2 := by rw [mul_pow, sq_abs]
        rw [e]; nlinarith [mul_le_mul_of_nonneg_left hab hk2.le]
      · rw [show l' / κ = l' * κ / κ ^ 2 by rw [sq, mul_div_mul_right _ _ hκ]]; exact div_nonneg h0 hk2.le
      · rw [show l' / κ = l' * κ / κ ^ 2 by rw [sq, mul_div_mul_right _ _ hκ], div_le_one hk2]; exact h1'
      · have : (l' / κ) • (V + κ • (O - V) + (κ * a) • u1 + (κ * b) • u2 - V) =
            (l' / κ * κ) • (O - V) + (l' / κ * κ * a) • u1 + (l' / κ * κ * b) • u2 := by module
        rw [this, div_mul_cancel₀ _ hκ]
        module
    · rintro ⟨Q, ⟨a, b, rfl, hab⟩, m, ⟨hm0, hm1⟩, rfl⟩
      refine ⟨⟨O + (a / κ) • u1 + (b / κ) • u2, ⟨a / κ, b / κ, rfl, ?_⟩, m * κ, ?_⟩,
        m * κ, m * a, m * b, by module, ?_, ?_⟩
      · rw [div_pow, div_pow, ← add_div, div_le_iff₀ hk2]
        rw [mul_pow, sq_abs] at hab
        linarith
      · have : (m * κ) • (O + (a / κ) • u1 + (b / κ) • u2 - V) =
            (m * κ) • (O - V) + (m * (κ * (a / κ))) • u1 + (m * (κ * (b / κ))) • u2 := by module
        rw [this, mul_div_cancel₀ _ hκ, mul_div_cancel₀ _ hκ]
        module
      · rw [show m * κ * κ = m * κ ^ 2 by ring]; positivity
      · rw [show m * κ * κ = m * κ ^ 2 by ring]; nlinarith [mul_nonneg (sub_nonneg.2 hm1) hk2.le]

theorem c04_true : c04 := by
  intro V O u1 u2 ρ hC X hX hB hΓ
  obtain ⟨hF, hρ, hV⟩ := hC
  obtain ⟨Q, ⟨a, b, rfl, hab⟩, l, ⟨hl0, hl1⟩, rfl⟩ := hX
  have hb : b ≠ 0 := by
    rintro rfl
    have ha2 : a ^ 2 = ρ ^ 2 := by linarith [hab, show (0 : ℝ) ^ 2 = 0 by norm_num]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ha2 with rfl | rfl
    · exact hB ⟨1 - l, l, by linarith, hl0, by ring, by module⟩
    · exact hΓ ⟨1 - l, l, by linarith, hl0, by ring, by module⟩
  have hl : l ≠ 0 := by
    rintro rfl
    exact hB ⟨1, 0, by norm_num, le_rfl, by norm_num, by module⟩
  have ha1 : a ≤ ρ := by nlinarith [sq_nonneg b]
  have ha2 : -ρ ≤ a := by nlinarith [sq_nonneg b]
  have hρ0 : ρ ≠ 0 := hρ.ne'
  refine ⟨-(l * b), neg_ne_zero.2 (mul_ne_zero hl hb), ?_, ?_⟩
  · have hS := convex_convexHull ℝ ({V, O + ρ • u1, O - ρ • u1} : Set Ha.E3)
    have hV' : V ∈ convexHull ℝ ({V, O + ρ • u1, O - ρ • u1} : Set Ha.E3) :=
      subset_convexHull ℝ _ (by simp)
    have hB' : O + ρ • u1 ∈ convexHull ℝ ({V, O + ρ • u1, O - ρ • u1} : Set Ha.E3) :=
      subset_convexHull ℝ _ (by simp)
    have hΓ' : O - ρ • u1 ∈ convexHull ℝ ({V, O + ρ • u1, O - ρ • u1} : Set Ha.E3) :=
      subset_convexHull ℝ _ (by simp)
    have hw1 : 0 ≤ (ρ + a) / (2 * ρ) := div_nonneg (by linarith) (by linarith)
    have hw2 : 0 ≤ (ρ - a) / (2 * ρ) := div_nonneg (by linarith) (by linarith)
    have k1 : (ρ + a) / (2 * ρ) + (ρ - a) / (2 * ρ) = 1 := by
      rw [← add_div, div_eq_iff (by positivity)]; ring
    have k2 : (ρ + a) / (2 * ρ) * ρ - (ρ - a) / (2 * ρ) * ρ = a := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff (by positivity)]; ring
    have hM := hS hB' hΓ' hw1 hw2 k1
    have hP := hS hV' hM (by linarith : (0 : ℝ) ≤ 1 - l) hl0 (by ring : (1 - l) + l = 1)
    convert hP using 1
    have e : ((ρ + a) / (2 * ρ)) • (O + ρ • u1) + ((ρ - a) / (2 * ρ)) • (O - ρ • u1) = O + a • u1 := by
      calc _ = ((ρ + a) / (2 * ρ) + (ρ - a) / (2 * ρ)) • O +
            ((ρ + a) / (2 * ρ) * ρ - (ρ - a) / (2 * ρ) * ρ) • u1 := by module
        _ = O + a • u1 := by rw [k1, k2, one_smul]
    rw [e]
    module
  · exact ⟨O + a • u1 + (-b) • u2, ⟨a, -b, rfl, by rw [neg_sq]; exact hab⟩, l, ⟨hl0, hl1⟩, by module⟩

theorem c05_true : c05 := by
  intro V O u1 u2 ρ hC m α
  obtain ⟨hF, hρ, hV⟩ := hC
  have hin : inner ℝ u2 (α • u1 + (V - O)) = inner ℝ (V - O) u2 := by
    rw [inner_add_right, inner_smul_right, real_inner_comm u1 u2, hF.2.2, mul_zero, zero_add,
      real_inner_comm (V - O) u2]
  refine ⟨?_, fun hR => by rw [hin]; exact hR.2, fun _ => by rw [hin]⟩
  rintro X ⟨x, y, hX⟩ ⟨Q, ⟨a, b, rfl, hab⟩, l, hl, hXn⟩
  have hz : (1 - l - y) • (V - O) + (l * a - m - y * α) • u1 + (l * b - x) • u2 = 0 := by
    have : (1 - l - y) • (V - O) + (l * a - m - y * α) • u1 + (l * b - x) • u2 =
        (V + l • (O + a • u1 + b • u2 - V)) - (O + m • u1 + x • u2 + y • (α • u1 + (V - O))) := by module
    rw [this, ← hX, ← hXn, sub_self]
  obtain ⟨-, -, e2⟩ := Ha.indep3 hF hV hz
  refine ⟨-x, ⟨y, ?_⟩, ⟨-x, y, ?_⟩, ⟨O + a • u1 + (-b) • u2, ⟨a, -b, rfl, by rw [neg_sq]; exact hab⟩, l, hl, ?_⟩⟩
  · rw [hX]; module
  · rw [hX]; module
  · have hx : x = l * b := by linarith
    rw [hXn, hx]; module

theorem c06_true : c06 := by
  refine ⟨?_, ?_⟩
  · rintro V O u1 u2 ρ ⟨hF, hρ, hV⟩ m α X Y ⟨x, y, hX⟩ ⟨Q, ⟨a, b, rfl, hab⟩, l, hl, hXn⟩ _
      ⟨Q', ⟨a', b', rfl, hab'⟩, l', hl', hYn⟩ hXY ⟨κ, hκ⟩
    have hz : (1 - l - y) • (V - O) + (l * a - m - y * α) • u1 + (l * b - x) • u2 = 0 := by
      have : (1 - l - y) • (V - O) + (l * a - m - y * α) • u1 + (l * b - x) • u2 =
          (V + l • (O + a • u1 + b • u2 - V)) - (O + m • u1 + x • u2 + y • (α • u1 + (V - O))) := by module
      rw [this, ← hX, ← hXn, sub_self]
    obtain ⟨-, -, e2⟩ := Ha.indep3 hF hV hz
    have hz2 : (l - l') • (V - O) + (l' * a' - l * a) • u1 + (l' * b' - l * b - κ) • u2 = 0 := by
      have : (l - l') • (V - O) + (l' * a' - l * a) • u1 + (l' * b' - l * b - κ) • u2 =
          (V + l' • (O + a' • u1 + b' • u2 - V)) - (V + l • (O + a • u1 + b • u2 - V)) - κ • u2 := by
        module
      rw [this, ← hXn, ← hYn, hκ, sub_self]
    obtain ⟨f0, f1, f2⟩ := Ha.indep3 hF hV hz2
    have hll : l' = l := by linarith
    rw [hll] at hYn f1 f2
    have hl0 : l ≠ 0 := by
      rintro h0; apply hXY; rw [hXn, hYn, h0, zero_smul, zero_smul]
    have haa : a' = a := mul_left_cancel₀ hl0 (by linarith)
    have hbb : b' = -b := by
      have hsq : b' ^ 2 = b ^ 2 := by rw [haa] at hab'; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
      · exact (hXY (by rw [hXn, hYn, haa, h])).elim
      · exact h
    have hκv : κ = -(2 * x) := by rw [hbb] at f2; linarith
    have hYX : Y = X + κ • u2 := by rw [← hκ]; abel
    refine ⟨y, ?_⟩
    rw [midpoint_eq_smul_add, invOf_eq_inv, hYX, hκv, hX]
    module
  · have n0 : ‖Ha.ee 0‖ = 1 := by simp [Ha.ee]
    have n1 : ‖Ha.ee 1‖ = 1 := by simp [Ha.ee]
    have i01 : inner ℝ (Ha.ee 0) (Ha.ee 1) = 0 := by
      simp only [Ha.ee]; rw [EuclideanSpace.inner_single_left]; simp
    have i11 : inner ℝ (Ha.ee 1) (Ha.ee 1) = 1 := by simp [Ha.ee, EuclideanSpace.inner_single_left]
    have i12 : inner ℝ (Ha.ee 1) (Ha.ee 2) = 0 := by simp [Ha.ee, EuclideanSpace.inner_single_left]
    refine ⟨Ha.ee 2 + Ha.ee 1, 0, Ha.ee 0, Ha.ee 1, 1, 0, 0, ⟨⟨n0, n1, i01⟩, one_pos, ?_⟩, ?_,
      Ha.ee 2 + Ha.ee 1 + (1 / 2 : ℝ) • (0 + (0 : ℝ) • Ha.ee 0 + (1 : ℝ) • Ha.ee 1 - (Ha.ee 2 + Ha.ee 1)),
      Ha.ee 2 + Ha.ee 1 + (1 / 2 : ℝ) • (0 + (0 : ℝ) • Ha.ee 0 + (-1 : ℝ) • Ha.ee 1 - (Ha.ee 2 + Ha.ee 1)),
      ⟨1 / 2, 1 / 2, by module⟩, ⟨_, ⟨0, 1, rfl, by norm_num⟩, 1 / 2, by norm_num, rfl⟩,
      ⟨-(1 / 2), 1 / 2, by module⟩, ⟨_, ⟨0, -1, rfl, by norm_num⟩, 1 / 2, by norm_num, rfl⟩, ?_, -1, by module⟩
    · rintro ⟨x, y, h⟩
      have := congrArg (fun v : Ha.E3 => v 2) h
      simp [Ha.ee] at this
    · rw [inner_add_right, inner_smul_right, real_inner_comm (Ha.ee 0) (Ha.ee 1), i01, sub_zero,
        inner_add_right, i11, i12]
      norm_num
    · intro h
      have := congrArg (fun v : Ha.E3 => v 1) h
      simp [Ha.ee] at this
      norm_num at this

theorem c14_true : c14 := by
  rintro A d e p a ⟨hd, he, hli, hp⟩ ha β₁ β₂ q h1 h2 hlt hq hprop
  rw [Ha.mem_curve_iff hli] at h1 h2
  have hb : ∀ β : ℝ, β ^ 2 = p * (a / 2) + -(p / a) * (a / 2) ^ 2 → β ^ 2 = p * a / 4 := by
    intro β h; rw [h]; field_simp; ring
  have e1 := hb _ h1.2
  have e2 := hb _ h2.2
  have hβ : β₁ = -β₂ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (e1.trans e2.symm) with h | h
    · exact absurd h hlt.ne
    · exact h
  have hb0 : 0 < β₂ := by linarith
  have hDE : dist (A + (a / 2) • d + β₁ • e) (A + (a / 2) • d + β₂ • e) = 2 * β₂ := by
    rw [dist_eq_norm, show (A + (a / 2) • d + β₁ • e) - (A + (a / 2) • d + β₂ • e) = (β₁ - β₂) • e by module,
      norm_smul, he, mul_one, Real.norm_eq_abs, hβ, abs_of_neg (by linarith)]
    ring
  have hAB : dist A (A + a • d) = a := by
    rw [dist_eq_norm, show A - (A + a • d) = (-a) • d by module, norm_smul, hd, mul_one, Real.norm_eq_abs,
      abs_neg, abs_of_pos ha]
  rw [hDE, hAB] at hprop
  rw [hDE]
  have hqv : q = a ^ 2 / (2 * β₂) := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at hprop
    rw [eq_div_iff (by positivity)]
    nlinarith [hprop]
  refine ⟨?_, ?_⟩
  · rintro X ⟨s, t, rfl, hs, ht⟩
    have hbt : β₂ ^ 2 - t ^ 2 = p / a * (s - a / 2) ^ 2 := by rw [ht, e2]; field_simp; ring
    refine ⟨t + β₂, s - a / 2, by rw [hβ]; module, ?_, ?_⟩
    · have : t ^ 2 ≤ β₂ ^ 2 := by
        have : 0 ≤ p / a * (s - a / 2) ^ 2 := by positivity
        linarith
      nlinarith
    · have h4 : 4 * β₂ ^ 2 = p * a := by linarith [e2]
      rw [hqv]
      symm
      calc a ^ 2 / (2 * β₂) * (t + β₂) + -(a ^ 2 / (2 * β₂) / (2 * β₂)) * (t + β₂) ^ 2
          = a ^ 2 / (4 * β₂ ^ 2) * (β₂ ^ 2 - t ^ 2) := by field_simp; ring
        _ = a ^ 2 / (4 * β₂ ^ 2) * (p / a * (s - a / 2) ^ 2) := by rw [hbt]
        _ = (s - a / 2) ^ 2 := by rw [h4]; field_simp
  · intro σ u h
    rw [show A + (a / 2) • d + β₁ • e + σ • e + u • d = A + (a / 2 + u) • d + (β₁ + σ) • e by module,
      Ha.mem_curve_iff hli] at h
    rw [show A + (a / 2) • d + β₁ • e + σ • e + (-u) • d = A + (a / 2 + -u) • d + (β₁ + σ) • e by module,
      Ha.mem_curve_iff hli]
    have k : p * (a / 2 + u) + -(p / a) * (a / 2 + u) ^ 2 = p * (a / 2 + -u) + -(p / a) * (a / 2 + -u) ^ 2 := by
      field_simp; ring
    have k2 : p * (a / 2 + u) + -(p / a) * (a / 2 + u) ^ 2 = p / a * ((a / 2 + u) * (a / 2 - u)) := by
      field_simp; ring
    refine ⟨?_, h.2.trans k⟩
    have h3 : 0 ≤ p / a * ((a / 2 + u) * (a / 2 - u)) := by rw [← k2, ← h.2]; positivity
    have h5 : 0 ≤ (a / 2 + u) * (a / 2 - u) := (mul_nonneg_iff_of_pos_left (div_pos hp ha)).1 h3
    nlinarith [h.1]

theorem c15_true : c15 := by
  rintro A d e p a ⟨-, -, hli, hp⟩ ha
  have hli' : LinearIndependent ℝ ![-d, e] := by
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro s t hst
    have := hli (-s) t (by rw [neg_smul, ← smul_neg]; exact hst)
    exact ⟨neg_eq_zero.1 this.1, this.2⟩
  refine ⟨?_, ?_⟩
  · rintro X Y ⟨s₁, t₁, rfl, hs₁, h1⟩ ⟨s₂, t₂, rfl, hs₂, h2⟩ ⟨κ, hκ⟩
    have hY : A - a • d + s₂ • -d + t₂ • e = A + (-a - s₂) • d + t₂ • e := by module
    rw [hY] at hκ ⊢
    have h3 : A + (-a - s₂) • d + t₂ • e = A + (s₁ + κ) • d + t₁ • e := by
      rw [show A + (s₁ + κ) • d + t₁ • e = (A + s₁ • d + t₁ • e) + κ • d by module, ← hκ]; abel
    obtain ⟨-, ht⟩ := Ha.coord_eq hli h3
    have hss : s₁ = s₂ := Ha.mono_eq hp (by positivity) hs₁ hs₂ (h1.symm.trans (by rw [← ht]; exact h2))
    refine ⟨t₁, ?_⟩
    rw [midpoint_eq_smul_add, invOf_eq_inv, ht, ← hss]
    module
  · rintro X Y hXY hne ⟨κ, hκ⟩
    rcases hXY with ⟨hX, hY⟩ | ⟨hX, hY⟩
    · exact Ha.bisect hli hX hY hne hκ
    · obtain ⟨s, hs⟩ := Ha.bisect hli' hX hY hne hκ
      exact ⟨-a - s, by rw [hs]; module⟩

theorem c16_true : c16 := by
  rintro A d e p c ⟨-, -, hli, hp⟩ - t ht
  rw [show A + t • e = A + (0 : ℝ) • d + t • e by simp, Ha.mem_outside, Ha.mem_curve_iff hli,
    Ha.mem_inside_iff hli]
  refine ⟨fun h => ht ?_, fun h => lt_irrefl _ h.1⟩
  have := h.2
  simp at this
  exact this

theorem c18_true : c18 := by
  rintro A d e p c ⟨-, -, hli, hp⟩ - s₀ h
  rw [show A + s₀ • d = A + s₀ • d + (0 : ℝ) • e by simp, Ha.mem_inside_iff hli] at h
  refine ⟨Real.sqrt (p * s₀ + c * s₀ ^ 2), ?_⟩
  rw [Ha.mem_curve_iff hli]
  exact ⟨h.1.le, (Real.sq_sqrt (show 0 ≤ p * s₀ + c * s₀ ^ 2 by linarith [h.2, show (0 : ℝ) ^ 2 = 0 by norm_num]))⟩

theorem c19_true : c19 := by
  rintro A d e p ⟨-, -, hli, hp⟩ s₁ t₁ s₂ t₂ h1 h2 hs
  rw [Ha.mem_curve_iff hli] at h1 h2
  rw [h1.2, h2.2]
  simp only [zero_mul, add_zero]
  rw [mul_div_mul_left _ _ hp.ne']

theorem c20_true : c20 := by
  refine ⟨?_, ?_⟩
  · rintro A d e p a σ ⟨-, -, hli, hp⟩ ha - s₁ t₁ s₂ t₂ h1 h2 hs₁ ha₁ hs₂ ha₂
    rw [Ha.mem_curve_iff hli] at h1 h2
    have k1 : t₁ ^ 2 = p / a * (s₁ * (a + σ * s₁)) := by rw [h1.2]; field_simp
    have k2 : t₂ ^ 2 = p / a * (s₂ * (a + σ * s₂)) := by rw [h2.2]; field_simp
    refine ⟨?_, ?_⟩
    · rw [k1, mul_div_assoc, div_self (mul_pos hs₁ ha₁).ne', mul_one]
    · rw [k1, k2, mul_div_mul_left _ _ (div_pos hp ha).ne']
  · intro O u r hr hu X₁ X₂ hX₁ hX₂ hA₁ hB₁ hA₂ hB₂
    obtain ⟨a1, b1, c1⟩ := Ha.circ_aux hu hX₁ hA₁ hB₁
    obtain ⟨a2, b2, c2⟩ := Ha.circ_aux hu hX₂ hA₂ hB₂
    refine ⟨?_, ?_⟩
    · rw [a1, b1, div_self c1.ne', div_self (by positivity)]
    · rw [a1, b1, a2, b2]

theorem c21_true : c21 := by
  rintro A d e p c ⟨-, -, hli, hp⟩ hc X₁ X₂ ⟨s₁, t₁, rfl, hs₁, ht₁⟩ ⟨s₂, t₂, rfl, hs₂, ht₂⟩ hne hout
  have ht : t₁ ≠ t₂ := by
    rintro rfl
    have := Ha.mono_eq hp (hc.nonneg hp) hs₁ hs₂ (ht₁.symm.trans ht₂)
    exact hne (by rw [this])
  have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.2 ht
  have hl : t₁ + t₁ / (t₁ - t₂) * (t₂ - t₁) = 0 := by field_simp; ring
  have heq : A + s₁ • d + t₁ • e + (t₁ / (t₁ - t₂)) • (A + s₂ • d + t₂ • e - (A + s₁ • d + t₁ • e)) =
      A + (s₁ + t₁ / (t₁ - t₂) * (s₂ - s₁)) • d := by
    calc _ = A + (s₁ + t₁ / (t₁ - t₂) * (s₂ - s₁)) • d + (t₁ + t₁ / (t₁ - t₂) * (t₂ - t₁)) • e := by module
      _ = _ := by rw [hl, zero_smul, add_zero]
  exact ⟨_, _, heq, hout _ _ heq⟩

theorem c22_true : c22 := by
  rintro A d e p a ⟨-, -, hli, hp⟩ ha s₁ t₁ s₂ t₂ h1 h2 hne hq ht
  rw [Ha.mem_curve_iff hli] at h1 h2
  have hpa : 0 < p / a := div_pos hp ha
  have k1 : p / a * (s₁ - a / 2) ^ 2 + t₁ ^ 2 = p * a / 4 := by rw [h1.2]; field_simp; ring
  have k2 : p / a * (s₂ - a / 2) ^ 2 + t₂ ^ 2 = p * a / 4 := by rw [h2.2]; field_simp; ring
  have key : ∀ l : ℝ, p / a * (s₁ + l * (s₂ - s₁) - a / 2) ^ 2 + (t₁ + l * (t₂ - t₁)) ^ 2 - p * a / 4 =
      l * (l - 1) * (p / a * (s₂ - s₁) ^ 2 + (t₂ - t₁) ^ 2) := by
    intro l; linear_combination (1 - l) * k1 + l * k2
  have hts : t₁ ≠ t₂ := by
    intro htt
    have hsq : (s₁ - a / 2) ^ 2 = (s₂ - a / 2) ^ 2 := by
      rw [htt] at k1
      exact mul_left_cancel₀ hpa.ne' (by linarith)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact hne (by rw [show s₁ = s₂ by linarith, htt])
    · rw [h] at hq; nlinarith [sq_nonneg (s₂ - a / 2)]
  have hss : s₁ ≠ s₂ := by
    intro hs
    have hsq : t₁ ^ 2 = t₂ ^ 2 := by rw [hs] at k1; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact hts h
    · rw [h] at ht; nlinarith [sq_nonneg t₂]
  have hK : 0 < p / a * (s₂ - s₁) ^ 2 + (t₂ - t₁) ^ 2 := by
    have : 0 < (t₂ - t₁) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hts.symm)))
    have : 0 ≤ p / a * (s₂ - s₁) ^ 2 := by positivity
    linarith
  have hgen : ∀ l : ℝ, A + s₁ • d + t₁ • e + l • ((A + s₂ • d + t₂ • e) - (A + s₁ • d + t₁ • e)) =
      A + (s₁ + l * (s₂ - s₁)) • d + (t₁ + l * (t₂ - t₁)) • e := fun l => by module
  refine ⟨?_, ?_⟩
  · have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.2 hts
    set l := t₁ / (t₁ - t₂) with hldef
    have hl : t₁ + l * (t₂ - t₁) = 0 := by rw [hldef]; field_simp; ring
    have hll : 0 < l * (l - 1) := by
      have : l * (l - 1) = t₁ * t₂ / (t₁ - t₂) ^ 2 := by rw [hldef]; field_simp; ring
      rw [this]; exact div_pos ht (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hsub)))
    have hval := key l
    rw [hl] at hval
    set S := s₁ + l * (s₂ - s₁) with hS
    have hgt : p * a / 4 < p / a * (S - a / 2) ^ 2 := by nlinarith [mul_pos hll hK]
    have hid : p / a * (S - a / 2) ^ 2 = p * a / 4 - (p * S + -(p / a) * S ^ 2) := by field_simp; ring
    refine ⟨l, S, by rw [hgen, hl, zero_smul, add_zero], ?_⟩
    rw [show A + S • d = A + S • d + (0 : ℝ) • e by simp, Ha.mem_outside, Ha.mem_curve_iff hli,
      Ha.mem_inside_iff hli]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h.2; simp at this; linarith
    · have := h.2; simp at this; linarith
  · have hsub : s₁ - s₂ ≠ 0 := sub_ne_zero.2 hss
    set l := (s₁ - a / 2) / (s₁ - s₂) with hldef
    have hl : s₁ + l * (s₂ - s₁) - a / 2 = 0 := by rw [hldef]; field_simp; ring
    have hl' : s₁ + l * (s₂ - s₁) = a / 2 := by linarith
    have hll : 0 < l * (l - 1) := by
      have : l * (l - 1) = (s₁ - a / 2) * (s₂ - a / 2) / (s₁ - s₂) ^ 2 := by rw [hldef]; field_simp; ring
      rw [this]; exact div_pos hq (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hsub)))
    have hval := key l
    rw [hl] at hval
    set T := t₁ + l * (t₂ - t₁) with hT
    have hgt : p * a / 4 < T ^ 2 := by nlinarith [mul_pos hll hK]
    have hid : p * (a / 2) + -(p / a) * (a / 2) ^ 2 = p * a / 4 := by field_simp; ring
    refine ⟨l, T, by rw [hgen, hl'], ?_⟩
    rw [Ha.mem_outside, Ha.mem_curve_iff hli, Ha.mem_inside_iff hli]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · linarith [h.2]
    · linarith [h.2]

theorem c23_true : c23 := by
  rintro A d e p c ⟨-, -, hli, hp⟩ hc X₀ v ⟨s₀, t₀, rfl, hs₀, ht₀⟩ hv hout
  have hc0 := hc.nonneg hp
  obtain ⟨α, β, rfl⟩ := Ha.span2 hli v
  by_cases hβ : β = 0
  · subst hβ
    have hα : α ≠ 0 := by rintro rfl; apply hv; simp
    exfalso
    have hα2 : 0 < α ^ 2 := lt_of_le_of_ne (sq_nonneg α) (Ne.symm (pow_ne_zero 2 hα))
    apply (Ha.mem_outside.1 (hout α hα)).2
    rw [show A + s₀ • d + t₀ • e + α • (α • d + (0 : ℝ) • e) = A + (s₀ + α ^ 2) • d + t₀ • e by module,
      Ha.mem_inside_iff hli]
    refine ⟨by linarith, ?_⟩
    rw [ht₀]
    nlinarith [mul_pos hp hα2, mul_nonneg hc0 (mul_nonneg hs₀ hα2.le), mul_nonneg hc0 (sq_nonneg (α ^ 2))]
  · refine ⟨-(t₀ / β), s₀ + -(t₀ / β) * α, ?_⟩
    have h0 : t₀ + -(t₀ / β) * β = 0 := by field_simp; ring
    calc _ = A + (s₀ + -(t₀ / β) * α) • d + (t₀ + -(t₀ / β) * β) • e := by module
      _ = _ := by rw [h0, zero_smul, add_zero]

theorem c24_true : c24 := by
  rintro A d e p a ⟨-, -, hli, hp⟩ ha s₀ t₀ v h0 hs ht hv hout
  rw [Ha.mem_curve_iff hli] at h0
  obtain ⟨α, β, rfl⟩ := Ha.span2 hli v
  have hβ : β ≠ 0 := by
    rintro rfl
    have hα : α ≠ 0 := by rintro rfl; apply hv; simp
    have hl : (a / 2 - s₀) / α ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm hs)) hα
    apply (Ha.mem_outside.1 (hout _ hl)).2
    rw [show A + s₀ • d + t₀ • e + ((a / 2 - s₀) / α) • (α • d + (0 : ℝ) • e) =
        A + (s₀ + (a / 2 - s₀) / α * α) • d + t₀ • e by module, div_mul_cancel₀ _ hα, Ha.mem_inside_iff hli]
    refine ⟨by linarith, ?_⟩
    have e1 : p * s₀ + -(p / a) * s₀ ^ 2 = p * a / 4 - p / a * (s₀ - a / 2) ^ 2 := by field_simp; ring
    have e2 : p * (s₀ + (a / 2 - s₀)) + -(p / a) * (s₀ + (a / 2 - s₀)) ^ 2 = p * a / 4 := by field_simp; ring
    have hpos : 0 < p / a * (s₀ - a / 2) ^ 2 :=
      mul_pos (div_pos hp ha) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hs))))
    rw [h0.2, e1, e2]
    linarith
  have hα : α ≠ 0 := by
    rintro rfl
    have hl : -(2 * t₀ / β) ≠ 0 := neg_ne_zero.2 (div_ne_zero (mul_ne_zero two_ne_zero ht) hβ)
    apply (Ha.mem_outside.1 (hout _ hl)).1
    rw [show A + s₀ • d + t₀ • e + (-(2 * t₀ / β)) • ((0 : ℝ) • d + β • e) =
        A + s₀ • d + (t₀ + -(2 * t₀ / β) * β) • e by module, Ha.mem_curve_iff hli]
    refine ⟨h0.1, ?_⟩
    rw [← h0.2]
    field_simp
    ring
  refine ⟨⟨-(t₀ / β), s₀ + -(t₀ / β) * α, ?_⟩, ⟨(a / 2 - s₀) / α, t₀ + (a / 2 - s₀) / α * β, ?_⟩⟩
  · have h1 : t₀ + -(t₀ / β) * β = 0 := by field_simp; ring
    calc _ = A + (s₀ + -(t₀ / β) * α) • d + (t₀ + -(t₀ / β) * β) • e := by module
      _ = _ := by rw [h1, zero_smul, add_zero]
  · have h1 : s₀ + (a / 2 - s₀) / α * α = a / 2 := by field_simp; ring
    calc _ = A + (s₀ + (a / 2 - s₀) / α * α) • d + (t₀ + (a / 2 - s₀) / α * β) • e := by module
      _ = _ := by rw [h1]

theorem c25_true : c25 := by
  rintro A d e p c ⟨-, -, hli, hp⟩ hc P hP
  have hc0 := hc.nonneg hp
  obtain ⟨α, β, hαβ⟩ := Ha.span2 hli (P - A)
  have hPe : P = A + α • d + β • e := by rw [add_assoc, ← hαβ]; abel
  have hβ : β ≠ 0 := by rintro rfl; exact hP ⟨α, by rw [hPe]; simp⟩
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ β ^ 2 = p * s + c * s ^ 2 := by
    rcases hc with rfl | ⟨a, ha, rfl⟩
    · exact ⟨β ^ 2 / p, by positivity, by field_simp; ring⟩
    · have hq0 : 0 ≤ 1 + 4 * β ^ 2 / (p * a) := by positivity
      set q := Real.sqrt (1 + 4 * β ^ 2 / (p * a)) with hq
      have hq2 : q ^ 2 = 1 + 4 * β ^ 2 / (p * a) := Real.sq_sqrt hq0
      have hqn : 0 ≤ q := Real.sqrt_nonneg _
      have hq1 : 1 ≤ q := by
        have : 0 ≤ 4 * β ^ 2 / (p * a) := by positivity
        nlinarith
      refine ⟨a * (q - 1) / 2, by have : 0 ≤ q - 1 := by linarith
                                  positivity, ?_⟩
      have e1 : p * (a * (q - 1) / 2) + p / a * (a * (q - 1) / 2) ^ 2 = p * a / 4 * (q ^ 2 - 1) := by
        field_simp; ring
      rw [e1, hq2]
      field_simp
      ring
  refine ⟨P + (s - α) • d, ⟨?_, s - α, rfl⟩, ?_⟩
  · rw [show P + (s - α) • d = A + s • d + β • e by rw [hPe]; module, Ha.mem_curve_iff hli]
    exact ⟨hs0, hs⟩
  · rintro Y ⟨hY, l, rfl⟩
    rw [show P + l • d = A + (α + l) • d + β • e by rw [hPe]; module, Ha.mem_curve_iff hli] at hY
    have := Ha.mono_eq hp hc0 hY.1 hs0 (hY.2.symm.trans hs)
    rw [show l = s - α by linarith]

end OldestOpen.Listed.r3u18
