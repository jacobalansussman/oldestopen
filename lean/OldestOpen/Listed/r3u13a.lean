import Mathlib

/-!
# r3u13, half a: Archimedes, *On Conoids and Spheroids*, Props. 11–27 (Mugler numbering)

Definitions (the treatise's preface, R15). Space is `EuclideanSpace ℝ (Fin 3)` (`Ha.E3`).
For an axis through `V` with unit direction `e`, `ax V e p = ⟪p - V, e⟫` is the height of `p` along the axis and
`rad2 V e p` the squared distance of `p` from the axis line.
* Right-angled conoid (paraboloid of revolution, the parabola turned about its diameter-axis): vertex `V`,
  parameter `ℓ > 0`; solid `rad2 ≤ ℓ·ax`, surface `rad2 = ℓ·ax`.
* Obtuse-angled conoid (one sheet of a hyperboloid of revolution, the hyperbola turned about its axis): vertex `V`,
  `a > 0` the "line adjacent to the axis" (from the vertex of the conoid to the vertex of the enveloping cone, i.e.
  the semi-transverse axis), `k > 0` (square of the ratio of the semi-axes); solid `0 ≤ ax ∧ rad2 ≤ k(ax² + 2a·ax)`,
  surface with equality. The enveloping cone has vertex `V - a e`; its sides are the rays `V - a e + s d`
  (`s > 0`, `⟪d,e⟫ > 0`, `rad2 0 e d = k ⟪d,e⟫²`).
* Spheroids (an ellipse turned about one of its diameters): centre `C`, semi-axis `α` along the axis, equatorial
  radius `β`; solid `ax²/α² + rad2/β² ≤ 1`, surface with equality. Prolate ("oblong"): turned about the greater
  diameter (`β < α`); oblate ("flat"): about the lesser (`α < β`).
Conventions (not fixed by the rules):
* A plane is `{p | ⟪p, n⟫ = c}`, `n ≠ 0`. A plane *cuts* a figure when the solid has points strictly on both sides,
  *touches* it when it meets the solid without cutting it.
* "Ellipse (section of an acute-angled cone) with diameter `AB` and the other diameter `2b`": `EllDiam`, the other
  diameter perpendicular to `AB` (the axes). "Greater/lesser diameter" fixes the order of `‖AB‖` and `2b`.
* The section of a figure by a plane is the plane section of its surface (a curve); the base of a segment is the plane
  section of the solid (a region). A segment cut off by the plane `⟪p,n⟫ = c` is the bounded part `⟪p,n⟫ ≤ c` (for a
  spheroid, `⟪p,n⟫ ≤ c` with `c ≤ ⟪C,n⟫` is the part not more than half); its vertex `T` is the point of the solid
  where the tangent plane parallel to the base touches (minimises `⟪·,n⟫`). Its axis: for the paraboloid the line
  from `T` parallel to the axis, for the hyperboloid the line through `T` and the vertex of the cone, for the
  spheroid the line through `T` and the centre, each up to the base. A cone (or "segment of a cone") with the same
  base and axis is the cone with apex `T` over the base region (`Cone T B`). Volumes are Lebesgue measure; surface
  measure is the 2-dimensional Hausdorff measure.
* "Lines fall outside": their points other than the starting point lie outside the solid; "fall inside": the points
  near the start lie in the solid and off its surface.
* A figure "made of cylinders of equal height": finitely many right circular cylinders on the axis, of one height,
  stacked on consecutive slabs; "of frusta of cylinders": finitely many oblique cylinders on filled ellipses in
  equally spaced planes parallel to the base, sides parallel to the segment's axis, each reaching the next plane.
-/

open MeasureTheory
open scoped Pointwise

namespace OldestOpen.Listed.r3u13

namespace Ha

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Height of `p` along the axis through `V` with direction `e`. -/
noncomputable def ax (V e p : E3) : ℝ := inner ℝ (p - V) e

/-- Squared distance of `p` from the axis line through `V` with unit direction `e`. -/
noncomputable def rad2 (V e p : E3) : ℝ := ‖(p - V) - ax V e p • e‖ ^ 2

/-- The plane `⟪p, n⟫ = c`. -/
def Plane (n : E3) (c : ℝ) : Set E3 := {p | inner ℝ p n = c}

/-- The plane cuts the solid `S`: points of `S` lie strictly on both sides. -/
def Cuts (S : Set E3) (n : E3) (c : ℝ) : Prop :=
  (∃ p ∈ S, inner ℝ p n < c) ∧ ∃ q ∈ S, c < inner ℝ q n

/-- The plane touches the solid `S`: it meets it without cutting it. -/
def Touches (S : Set E3) (n : E3) (c : ℝ) : Prop :=
  (∃ p ∈ S, inner ℝ p n = c) ∧ ¬ Cuts S n c

def solidPar (V e : E3) (ℓ : ℝ) : Set E3 := {p | rad2 V e p ≤ ℓ * ax V e p}
def surfPar (V e : E3) (ℓ : ℝ) : Set E3 := {p | rad2 V e p = ℓ * ax V e p}
def solidHyp (V e : E3) (a k : ℝ) : Set E3 :=
  {p | 0 ≤ ax V e p ∧ rad2 V e p ≤ k * (ax V e p ^ 2 + 2 * a * ax V e p)}
def surfHyp (V e : E3) (a k : ℝ) : Set E3 :=
  {p | 0 ≤ ax V e p ∧ rad2 V e p = k * (ax V e p ^ 2 + 2 * a * ax V e p)}
def solidSph (C e : E3) (α β : ℝ) : Set E3 := {p | ax C e p ^ 2 / α ^ 2 + rad2 C e p / β ^ 2 ≤ 1}
def surfSph (C e : E3) (α β : ℝ) : Set E3 := {p | ax C e p ^ 2 / α ^ 2 + rad2 C e p / β ^ 2 = 1}

/-- Right-angled conoid with vertex `V`, axis direction `e`: solid `S`, surface `F`. -/
def IsPar (V e : E3) (S F : Set E3) : Prop :=
  ‖e‖ = 1 ∧ ∃ ℓ > 0, S = solidPar V e ℓ ∧ F = surfPar V e ℓ

/-- Obtuse-angled conoid with vertex `V`, axis direction `e`, adjacent line `a`; cone vertex `V - a e`. -/
def IsHyp (V e : E3) (a k : ℝ) (S F : Set E3) : Prop :=
  ‖e‖ = 1 ∧ 0 < a ∧ 0 < k ∧ S = solidHyp V e a k ∧ F = surfHyp V e a k

def IsConoid (V e : E3) (S F : Set E3) : Prop := IsPar V e S F ∨ ∃ a k, IsHyp V e a k S F

/-- Prolate spheroid with centre `C`, axis direction `e`. -/
def IsProlate (C e : E3) (S F : Set E3) : Prop :=
  ‖e‖ = 1 ∧ ∃ α β : ℝ, 0 < β ∧ β < α ∧ S = solidSph C e α β ∧ F = surfSph C e α β

/-- Oblate spheroid with centre `C`, axis direction `e`. -/
def IsOblate (C e : E3) (S F : Set E3) : Prop :=
  ‖e‖ = 1 ∧ ∃ α β : ℝ, 0 < α ∧ α < β ∧ S = solidSph C e α β ∧ F = surfSph C e α β

def IsSpheroid (C e : E3) (S F : Set E3) : Prop := IsProlate C e S F ∨ IsOblate C e S F

/-- Any of the four figures (`V` the vertex of a conoid or the centre of a spheroid). -/
def IsFig (V e : E3) (S F : Set E3) : Prop := IsConoid V e S F ∨ IsSpheroid V e S F

/-- `E` is an ellipse with diameter `AB` and, perpendicular to it, the other diameter `2b`. -/
def EllDiam (E : Set E3) (A B : E3) (b : ℝ) : Prop :=
  A ≠ B ∧ 0 < b ∧ ∃ w : E3, ‖w‖ = 1 ∧ inner ℝ (B - A) w = 0 ∧
    E = {p | ∃ x y : ℝ, p = midpoint ℝ A B + x • ((1 / 2 : ℝ) • (B - A)) + y • w ∧
      x ^ 2 + y ^ 2 / b ^ 2 = 1}

/-- `E` is an ellipse (a circle allowed). -/
def IsEll (E : Set E3) : Prop := ∃ A B b, EllDiam E A B b

/-- Similar figures. -/
def Similar (E₁ E₂ : Set E3) : Prop :=
  ∃ (f : E3 → E3) (r : ℝ), 0 < r ∧ (∀ x y, dist (f x) (f y) = r * dist x y) ∧ f '' E₁ = E₂

/-- The cone (or segment of a cone) with apex `T` over the base region `B`. -/
def Cone (T : E3) (B : Set E3) : Set E3 :=
  {x | ∃ q ∈ B, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = T + s • (q - T)}

/-- Right circular cylinder on the axis `(V, e)`, between heights `t` and `t + h`, radius `r`. -/
def RCyl (V e : E3) (t r h : ℝ) : Set E3 :=
  {p | t ≤ ax V e p ∧ ax V e p ≤ t + h ∧ rad2 V e p ≤ r ^ 2}

/-- Solid figure made of `N` cylinders of equal height `h` stacked on the axis from height `t`. -/
def CylFig (V e : E3) (t h : ℝ) {N : ℕ} (r : Fin N → ℝ) : Set E3 :=
  ⋃ i : Fin N, RCyl V e (t + i * h) (r i) h

/-- `B` is a filled ellipse lying in the plane `⟪p,n⟫ = c`. -/
def FilledEll (B : Set E3) (n : E3) (c : ℝ) : Prop :=
  ∃ (O u w : E3) (a b : ℝ), ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ inner ℝ u w = 0 ∧ inner ℝ u n = 0 ∧
    inner ℝ w n = 0 ∧ inner ℝ O n = c ∧ 0 < a ∧ 0 < b ∧
    B = {p | ∃ x y : ℝ, p = O + x • u + y • w ∧ x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 ≤ 1}

/-- Frustum of a cylinder: base `B`, sides parallel to `v`, top `B + v`. -/
def Frustum (B : Set E3) (v : E3) : Set E3 :=
  {x | ∃ q ∈ B, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = q + s • v}

/-- Figure of `N` frusta with sides along `d`, bases the filled ellipses `B i` in the planes
`⟪p,n⟫ = c₀ + i δ`, each reaching the next plane. -/
noncomputable def FrFig (n d : E3) (δ : ℝ) {N : ℕ} (B : Fin N → Set E3) : Set E3 :=
  ⋃ i : Fin N, Frustum (B i) ((δ / inner ℝ d n) • d)

def FrFamily (n : E3) (c₀ δ : ℝ) {N : ℕ} (B : Fin N → Set E3) : Prop :=
  ∀ i : Fin N, FilledEll (B i) n (c₀ + i * δ)

/-- `K` is the segment cut off from the solid `S` by the plane `⟪p,n⟫ = c` on the side `⟪p,n⟫ ≤ c`,
bounded, with vertex `T`. -/
def LowSeg (S : Set E3) (n : E3) (c : ℝ) (K : Set E3) (T : E3) : Prop :=
  Cuts S n c ∧ Bornology.IsBounded K ∧ K = S ∩ {p | inner ℝ p n ≤ c} ∧ T ∈ S ∧
    ∀ p ∈ S, inner ℝ T n ≤ inner ℝ p n

lemma ax_add_smul {V e : E3} (he : ‖e‖ = 1) (p : E3) (s : ℝ) :
    ax V e (p + s • e) = ax V e p + s := by
  unfold ax
  rw [show p + s • e - V = (p - V) + s • e by abel, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, he]
  ring

lemma rad2_add_smul {V e : E3} (he : ‖e‖ = 1) (p : E3) (s : ℝ) :
    rad2 V e (p + s • e) = rad2 V e p := by
  unfold rad2
  rw [ax_add_smul he, add_smul]
  congr 2
  abel

lemma foot {V e n p f : E3} {c r : ℝ} (hVn : inner ℝ V n = c) (hen : inner ℝ e n = 0)
    (hp : inner ℝ p n ≠ c) (hf : inner ℝ f n = c) (hr : p - f = r • n) :
    ax V e f = ax V e p ∧ rad2 V e f < rad2 V e p := by
  have hfe : f = p - r • n := by rw [← hr]; abel
  subst hfe
  have hne : inner ℝ n e = 0 := by rw [real_inner_comm]; exact hen
  have hax : ax V e (p - r • n) = ax V e p := by
    unfold ax
    rw [show p - r • n - V = (p - V) - r • n by abel, inner_sub_left, real_inner_smul_left, hne]
    ring
  refine ⟨hax, ?_⟩
  unfold rad2
  rw [hax, show p - r • n - V - ax V e p • e = ((p - V) - ax V e p • e) - r • n by abel,
    norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hw : inner ℝ ((p - V) - ax V e p • e) n = inner ℝ p n - c := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, hen, hVn]; ring
  have hf' : inner ℝ p n - r * ‖n‖ ^ 2 = c := by
    rw [← hf, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hw, show inner ℝ p n - c = r * ‖n‖ ^ 2 by linarith]
  have h1 : r * ‖n‖ ^ 2 ≠ 0 := by intro h; apply hp; linarith
  have hr0 : r ≠ 0 := by rintro rfl; simp at h1
  have hn0 : ‖n‖ ^ 2 ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact h1 rfl
  have : 0 < r ^ 2 * ‖n‖ ^ 2 := mul_pos (by positivity) (lt_of_le_of_ne (by positivity) (Ne.symm hn0))
  nlinarith

lemma ax_refl (C e x : E3) : ax C e ((2 : ℝ) • C - x) = - ax C e x := by
  unfold ax
  rw [show (2 : ℝ) • C - x - C = -(x - C) by rw [two_smul]; abel, inner_neg_left]

lemma rad2_refl (C e x : E3) : rad2 C e ((2 : ℝ) • C - x) = rad2 C e x := by
  unfold rad2
  rw [ax_refl, show (2 : ℝ) • C - x - C - (-ax C e x) • e = -((x - C) - ax C e x • e) by
    rw [two_smul, neg_smul]; abel, norm_neg]

lemma ax_add' (V e Q d : E3) (s : ℝ) : ax V e (Q + s • d) = ax V e Q + s * inner ℝ d e := by
  unfold ax
  rw [show Q + s • d - V = (Q - V) + s • d by abel, inner_add_left, real_inner_smul_left]

lemma rad2_add' (V e Q d : E3) (s : ℝ) : rad2 V e (Q + s • d) =
    ‖(Q - V - ax V e Q • e) + s • (d - inner ℝ d e • e)‖ ^ 2 := by
  unfold rad2
  rw [ax_add', add_smul, mul_smul, smul_sub]
  congr 2
  abel

lemma ax_cone {V e : E3} (he : ‖e‖ = 1) (a : ℝ) : ax V e (V - a • e) = -a := by
  unfold ax
  rw [show V - a • e - V = -(a • e) by abel, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, he]
  ring

lemma perp_cone {V e : E3} (he : ‖e‖ = 1) (a : ℝ) : V - a • e - V - ax V e (V - a • e) • e = 0 := by
  rw [ax_cone he, neg_smul]; abel

end Ha

open Ha

/-- `archimedes-on-conoids-and-spheroids-11d`: For any right-angled or obtuse-angled conoid or prolate or oblate spheroid and any plane through its axis: for every point of the surface not on the plane, the foot of the perpendicular from it to the plane lies in the solid and not on its surface. -/
def c01 : Prop :=
  ∀ (V e : E3) (S F : Set E3), IsFig V e S F → ∀ (n : E3) (c : ℝ), n ≠ 0 → inner ℝ V n = c →
    inner ℝ e n = 0 → ∀ p ∈ F, inner ℝ p n ≠ c → ∀ (f : E3) (r : ℝ), inner ℝ f n = c → p - f = r • n →
      f ∈ S ∧ f ∉ F

theorem c01_true : c01 := by
  intro V e S F hfig n c _ hVn hen p hpF hpc f r hf hr
  obtain ⟨hax, hrad⟩ := foot hVn hen hpc hf hr
  rcases hfig with (⟨_, ℓ, _, rfl, rfl⟩ | ⟨a, k, _, _, _, rfl, rfl⟩) |
      (⟨_, α, β, hβ, _, rfl, rfl⟩ | ⟨_, α, β, _, hαβ, rfl, rfl⟩)
  · simp only [solidPar, surfPar, Set.mem_ofPred_eq, hax] at hpF ⊢
    exact ⟨by linarith, by intro h; linarith⟩
  · simp only [solidHyp, surfHyp, Set.mem_ofPred_eq, hax] at hpF ⊢
    exact ⟨⟨hpF.1, by linarith [hpF.2]⟩, by intro h; linarith [h.2, hpF.2]⟩
  · simp only [solidSph, surfSph, Set.mem_ofPred_eq, hax] at hpF ⊢
    have := div_lt_div_of_pos_right hrad (by positivity : (0 : ℝ) < β ^ 2)
    exact ⟨by linarith, by intro h; linarith⟩
  · have hβ : 0 < β := by linarith
    simp only [solidSph, surfSph, Set.mem_ofPred_eq, hax] at hpF ⊢
    have := div_lt_div_of_pos_right hrad (by positivity : (0 : ℝ) < β ^ 2)
    exact ⟨by linarith, by intro h; linarith⟩

/-- `archimedes-on-conoids-and-spheroids-12`: For a paraboloid of revolution cut by a plane neither parallel nor perpendicular to the axis, the section is an ellipse whose greater diameter lies in the plane through the axis perpendicular to the cutting plane and whose lesser diameter equals the projection of that diameter perpendicular to the axis. -/
def c02 : Prop :=
  ∀ (V e : E3) (S F : Set E3), IsPar V e S F → ∀ (n : E3) (c : ℝ), n ≠ 0 → Cuts S n c →
    inner ℝ e n ≠ 0 → (∀ r : ℝ, n ≠ r • e) →
    ∀ m : E3, m ≠ 0 → inner ℝ m e = 0 → inner ℝ m n = 0 →
      ∃ (A B : E3) (b : ℝ), A ∈ F ∩ Plane n c ∩ {p | inner ℝ (p - V) m = 0} ∧
        B ∈ F ∩ Plane n c ∩ {p | inner ℝ (p - V) m = 0} ∧ EllDiam (F ∩ Plane n c) A B b ∧
        b < dist A B / 2 ∧ 2 * b = ‖(B - A) - inner ℝ (B - A) e • e‖

/-- `archimedes-on-conoids-and-spheroids-13`: For one sheet of a hyperboloid of revolution cut by a plane (not perpendicular to the axis) that meets every side of the enveloping cone, the section is an ellipse whose greater diameter lies in the axial plane perpendicular to the cutting plane. -/
def c03 : Prop :=
  ∀ (V e : E3) (a k : ℝ) (S F : Set E3), IsHyp V e a k S F → ∀ (n : E3) (c : ℝ), n ≠ 0 →
    Cuts S n c →
    (∀ d : E3, 0 < inner ℝ d e → rad2 0 e d = k * inner ℝ d e ^ 2 →
      ∃ s > 0, (V - a • e) + s • d ∈ Plane n c) →
    (∀ r : ℝ, n ≠ r • e) →
    ∀ m : E3, m ≠ 0 → inner ℝ m e = 0 → inner ℝ m n = 0 →
      ∃ (A B : E3) (b : ℝ), A ∈ F ∩ Plane n c ∩ {p | inner ℝ (p - V) m = 0} ∧
        B ∈ F ∩ Plane n c ∩ {p | inner ℝ (p - V) m = 0} ∧ EllDiam (F ∩ Plane n c) A B b ∧
        b < dist A B / 2

/-- `archimedes-on-conoids-and-spheroids-14a`: A prolate spheroid cut by a plane not perpendicular to the axis has an ellipse as section, whose greater diameter lies in the axial plane perpendicular to the cutting plane. -/
def c04 : Prop :=
  ∀ (C e : E3) (S F : Set E3), IsProlate C e S F → ∀ (n : E3) (c : ℝ), n ≠ 0 → Cuts S n c →
    (∀ r : ℝ, n ≠ r • e) →
    ∀ m : E3, m ≠ 0 → inner ℝ m e = 0 → inner ℝ m n = 0 →
      ∃ (A B : E3) (b : ℝ), A ∈ F ∩ Plane n c ∩ {p | inner ℝ (p - C) m = 0} ∧
        B ∈ F ∩ Plane n c ∩ {p | inner ℝ (p - C) m = 0} ∧ EllDiam (F ∩ Plane n c) A B b ∧
        b < dist A B / 2

/-- `archimedes-on-conoids-and-spheroids-14b`: An oblate spheroid cut by a plane not perpendicular to the axis has an ellipse as section, whose lesser diameter lies in the axial plane perpendicular to the cutting plane. -/
def c05 : Prop :=
  ∀ (C e : E3) (S F : Set E3), IsOblate C e S F → ∀ (n : E3) (c : ℝ), n ≠ 0 → Cuts S n c →
    (∀ r : ℝ, n ≠ r • e) →
    ∀ m : E3, m ≠ 0 → inner ℝ m e = 0 → inner ℝ m n = 0 →
      ∃ (A B : E3) (b : ℝ), A ∈ F ∩ Plane n c ∩ {p | inner ℝ (p - C) m = 0} ∧
        B ∈ F ∩ Plane n c ∩ {p | inner ℝ (p - C) m = 0} ∧ EllDiam (F ∩ Plane n c) A B b ∧
        dist A B / 2 < b

/-- `archimedes-on-conoids-and-spheroids-14c`: If one of the four figures is cut by two parallel planes in ellipses (or circles), the two sections have parallel diameters with equal ratios of the squared other semi-diameter to the squared semi-diameter, and the sections are similar. -/
def c06 : Prop :=
  ∀ (V e : E3) (S F : Set E3), IsFig V e S F → ∀ (n : E3) (c₁ c₂ : ℝ), n ≠ 0 → c₁ ≠ c₂ →
    IsEll (F ∩ Plane n c₁) → IsEll (F ∩ Plane n c₂) →
      (∃ (A₁ B₁ A₂ B₂ : E3) (b₁ b₂ : ℝ) (t : ℝ), EllDiam (F ∩ Plane n c₁) A₁ B₁ b₁ ∧
        EllDiam (F ∩ Plane n c₂) A₂ B₂ b₂ ∧ B₂ - A₂ = t • (B₁ - A₁) ∧
        b₁ ^ 2 / (dist A₁ B₁ / 2) ^ 2 = b₂ ^ 2 / (dist A₂ B₂ / 2) ^ 2) ∧
      Similar (F ∩ Plane n c₁) (F ∩ Plane n c₂)

/-- `archimedes-on-conoids-and-spheroids-15a`: For a paraboloid of revolution and any point P on its surface, the points P - s e (s > 0, toward the vertex, the convex side) lie outside the solid and the points P + s e lie inside the solid, off its surface. -/
def c07 : Prop :=
  ∀ (V e : E3) (S F : Set E3), IsPar V e S F → ∀ P ∈ F, ∀ s : ℝ, 0 < s →
    P - s • e ∉ S ∧ P + s • e ∈ S \ F

theorem c07_true : c07 := by
  intro V e S F ⟨he, ℓ, hℓ, hS, hF⟩ P hP s hs
  subst hS hF
  simp only [surfPar, Set.mem_ofPred_eq] at hP
  have hm : P - s • e = P + (-s) • e := by rw [neg_smul, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]
    simp only [solidPar, Set.mem_ofPred_eq, rad2_add_smul he, ax_add_smul he]
    nlinarith
  · simp only [solidPar, Set.mem_ofPred_eq, rad2_add_smul he, ax_add_smul he]
    nlinarith
  · simp only [surfPar, Set.mem_ofPred_eq, rad2_add_smul he, ax_add_smul he]
    intro h; nlinarith

/-- `archimedes-on-conoids-and-spheroids-15b`: For a hyperboloid of revolution and a direction d such that some point of the ray from the cone vertex along d lies in the solid, from any surface point the line along d falls outside the solid backwards and strictly inside it forwards. -/
def c08 : Prop :=
  ∀ (V e : E3) (a k : ℝ) (S F : Set E3), IsHyp V e a k S F → ∀ d : E3,
    (∃ s : ℝ, 0 < s ∧ (V - a • e) + s • d ∈ S) → ∀ P ∈ F, ∀ s : ℝ, 0 < s →
      P - s • d ∉ S ∧ P + s • d ∈ S \ F

theorem c08_true : c08 := by
  intro V e a k S F ⟨he, ha, hk, hS, hF⟩ d ⟨s0, hs0, hA⟩
  subst hS hF
  set de := inner ℝ d e with hde_def
  set δ := d - de • e with hδ
  have hexp : ∀ (ρ : E3) (s : ℝ), ‖ρ + s • δ‖ ^ 2 = ‖ρ‖ ^ 2 + 2 * s * inner ℝ ρ δ + s ^ 2 * ‖δ‖ ^ 2 := by
    intro ρ s
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  simp only [solidHyp, Set.mem_ofPred_eq, ax_add', rad2_add', ax_cone he] at hA
  obtain ⟨hA1, hA2⟩ := hA
  rw [← hde_def] at hA1 hA2
  rw [show V - a • e - V - -a • e + s0 • (d - de • e) = s0 • δ by rw [hδ, neg_smul]; abel,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hA2
  have hde : 0 < de := by
    by_contra h; push Not at h; nlinarith
  have hD : ‖δ‖ ^ 2 < k * de ^ 2 := by
    by_contra h; push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg s0), mul_pos ha ha, mul_pos hk (mul_pos ha ha)]
  have key : ∀ Q ∈ solidHyp V e a k, ∀ s : ℝ, 0 < s →
      0 ≤ ax V e (Q + s • d) ∧
        rad2 V e (Q + s • d) < k * (ax V e (Q + s • d) ^ 2 + 2 * a * ax V e (Q + s • d)) := by
    intro Q hQ s hs
    simp only [solidHyp, Set.mem_ofPred_eq] at hQ
    obtain ⟨hx, hR⟩ := hQ
    rw [ax_add', rad2_add', ← hδ, hexp]
    set x := ax V e Q
    set ρ := Q - V - x • e
    have hR' : ‖ρ‖ ^ 2 ≤ k * (x ^ 2 + 2 * a * x) := hR
    have hcs := real_inner_le_norm ρ δ
    have hRD : (‖ρ‖ * ‖δ‖) ^ 2 ≤ (k * (x + a) * de) ^ 2 := by
      have h1 : ‖ρ‖ ^ 2 ≤ k * (x + a) ^ 2 := by nlinarith [mul_pos hk (mul_pos ha ha)]
      have h2 := mul_le_mul h1 hD.le (by positivity) (by positivity)
      nlinarith
    have hpos : 0 ≤ k * (x + a) * de := by positivity
    have hle : ‖ρ‖ * ‖δ‖ ≤ k * (x + a) * de := by
      by_contra h; push Not at h
      nlinarith [mul_nonneg (norm_nonneg ρ) (norm_nonneg δ)]
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_lt_mul_of_pos_left hD (pow_pos hs 2)]
  intro P hP s hs
  have hPS : P ∈ solidHyp V e a k := by
    simp only [solidHyp, surfHyp, Set.mem_ofPred_eq] at hP ⊢; exact ⟨hP.1, hP.2.le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hQ
    obtain ⟨_, h2⟩ := key _ hQ s hs
    rw [show P - s • d + s • d = P by abel] at h2
    simp only [surfHyp, Set.mem_ofPred_eq] at hP
    linarith [hP.2]
  · obtain ⟨h1, h2⟩ := key P hPS s hs
    simp only [solidHyp, Set.mem_ofPred_eq]; exact ⟨h1, h2.le⟩
  · obtain ⟨_, h2⟩ := key P hPS s hs
    simp only [surfHyp, Set.mem_ofPred_eq]; intro h; linarith [h.2]

/-- `archimedes-on-conoids-and-spheroids-15c`: If a plane touches a paraboloid or hyperboloid sheet of revolution (meets the solid without cutting it), it meets the solid in exactly one point T, and every plane containing the axis and T is perpendicular to it. -/
def c09 : Prop :=
  ∀ (V e : E3) (S F : Set E3), IsConoid V e S F → ∀ (n : E3) (c : ℝ), n ≠ 0 → Touches S n c →
    ∃ T : E3, S ∩ Plane n c = {T} ∧
      ∀ m : E3, m ≠ 0 → inner ℝ m e = 0 → inner ℝ (T - V) m = 0 → inner ℝ m n = 0

/-- `archimedes-on-conoids-and-spheroids-16a`: If a plane touches a prolate or oblate spheroid without cutting it, it meets the solid in exactly one point T, and every plane containing the axis and T is perpendicular to it. -/
def c10 : Prop :=
  ∀ (C e : E3) (S F : Set E3), IsSpheroid C e S F → ∀ (n : E3) (c : ℝ), n ≠ 0 → Touches S n c →
    ∃ T : E3, S ∩ Plane n c = {T} ∧
      ∀ m : E3, m ≠ 0 → inner ℝ m e = 0 → inner ℝ (T - C) m = 0 → inner ℝ m n = 0

/-- `archimedes-on-conoids-and-spheroids-16b`: If an axial plane section of any of the four figures has a line touching it at a surface point T, the plane through that line perpendicular to the axial plane touches the solid and meets it only at T. -/
def c11 : Prop :=
  ∀ (V e : E3) (S F : Set E3), IsFig V e S F → ∀ m : E3, m ≠ 0 → inner ℝ m e = 0 →
    ∀ (T u : E3), T ∈ F → inner ℝ (T - V) m = 0 → u ≠ 0 → inner ℝ u m = 0 →
      (∀ s : ℝ, T + s • u ∈ S → s = 0) →
      ∀ n : E3, n ≠ 0 → inner ℝ n u = 0 → inner ℝ n m = 0 →
        Touches S n (inner ℝ T n) ∧ S ∩ Plane n (inner ℝ T n) = {T}

/-- `archimedes-on-conoids-and-spheroids-16c`: If two distinct parallel planes touch a spheroid at P and Q, the centre lies on the line PQ. -/
def c12 : Prop :=
  ∀ (C e : E3) (S F : Set E3), IsSpheroid C e S F → ∀ (n : E3) (c₁ c₂ : ℝ) (P Q : E3), n ≠ 0 →
    c₁ ≠ c₂ → Touches S n c₁ → Touches S n c₂ → P ∈ S ∩ Plane n c₁ → Q ∈ S ∩ Plane n c₂ →
      ∃ t : ℝ, C = P + t • (Q - P)

/-- `archimedes-on-conoids-and-spheroids-17a`: If two distinct parallel planes touch a spheroid at P and Q, then for every point X of the surface on the parallel plane through the centre, every other point of the line through X parallel to PQ lies outside the solid. -/
def c13 : Prop :=
  ∀ (C e : E3) (S F : Set E3), IsSpheroid C e S F → ∀ (n : E3) (c₁ c₂ : ℝ) (P Q : E3), n ≠ 0 →
    c₁ ≠ c₂ → Touches S n c₁ → Touches S n c₂ → P ∈ S ∩ Plane n c₁ → Q ∈ S ∩ Plane n c₂ →
      ∀ X ∈ F ∩ Plane n (inner ℝ C n), ∀ s : ℝ, s ≠ 0 → X + s • (Q - P) ∉ S

/-- `archimedes-on-conoids-and-spheroids-17b`: For a spheroid with two parallel tangent planes touching at P and Q, and a parallel plane cutting it not through the centre, the lines from points of the section parallel to PQ fall outside on the side of the lesser segment (by volume) and inside on the side of the greater. -/
def c14 : Prop :=
  ∀ (C e : E3) (S F : Set E3), IsSpheroid C e S F → ∀ (n : E3) (c₁ c₂ : ℝ) (P Q : E3), n ≠ 0 →
    c₁ ≠ c₂ → Touches S n c₁ → Touches S n c₂ → P ∈ S ∩ Plane n c₁ → Q ∈ S ∩ Plane n c₂ →
    ∀ c : ℝ, c ≠ inner ℝ C n → Cuts S n c → ∀ X ∈ F ∩ Plane n c, ∀ v : E3, (v = Q - P ∨ v = P - Q) →
      (volume (S ∩ {p | 0 ≤ inner ℝ v n * (inner ℝ p n - c)}) <
          volume (S ∩ {p | inner ℝ v n * (inner ℝ p n - c) ≤ 0}) →
        ∀ s : ℝ, 0 < s → X + s • v ∉ S) ∧
      (volume (S ∩ {p | inner ℝ v n * (inner ℝ p n - c) ≤ 0}) <
          volume (S ∩ {p | 0 ≤ inner ℝ v n * (inner ℝ p n - c)}) →
        ∃ ε > 0, ∀ s : ℝ, 0 < s → s < ε → X + s • v ∈ S \ F)

/-- `archimedes-on-conoids-and-spheroids-18`: A plane through the centre of a spheroid divides both its volume and its surface (2-dimensional Hausdorff measure) into equal halves. -/
def c15 : Prop :=
  ∀ (C e : E3) (S F : Set E3), IsSpheroid C e S F → ∀ (n : E3) (c : ℝ), n ≠ 0 → inner ℝ C n = c →
    volume (S ∩ {p | inner ℝ p n ≤ c}) = volume (S ∩ {p | c ≤ inner ℝ p n}) ∧
      μH[2] (F ∩ {p | inner ℝ p n ≤ c}) = μH[2] (F ∩ {p | c ≤ inner ℝ p n})

theorem c15_true : c15 := by
  intro C e S F hsph n c _ hc
  have key : ∀ α β : ℝ, ∀ A : Set E3, (A = solidSph C e α β ∨ A = surfSph C e α β) →
      A ∩ {p | c ≤ inner ℝ p n} = (fun x => (2 : ℝ) • C - x) ⁻¹' (A ∩ {p | inner ℝ p n ≤ c}) := by
    intro α β A hA
    ext x
    have hi : inner ℝ ((2 : ℝ) • C - x) n = 2 * c - inner ℝ x n := by
      rw [inner_sub_left, real_inner_smul_left, hc]
    rcases hA with rfl | rfl <;>
    · simp only [solidSph, surfSph, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, ax_refl,
        rad2_refl, neg_sq, hi]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hvol : ∀ A : Set E3, volume ((fun x => (2 : ℝ) • C - x) ⁻¹' A) = volume A := by
    intro A
    have : (fun x => (2 : ℝ) • C - x) ⁻¹' A = -((fun h => (2 : ℝ) • C + h) ⁻¹' A) := by
      ext x; simp [sub_eq_add_neg]
    rw [this, Measure.measure_neg, measure_preimage_add]
  have hH : ∀ A : Set E3, μH[2] ((fun x => (2 : ℝ) • C - x) ⁻¹' A) = μH[2] A := by
    intro A
    exact (IsometryEquiv.subLeft ((2 : ℝ) • C)).hausdorffMeasure_preimage 2 A
  obtain ⟨_, α, β, _, _, hS, hF⟩ | ⟨_, α, β, _, _, hS, hF⟩ := hsph <;>
  · rw [key α β S (Or.inl hS), key α β F (Or.inr hF), hvol, hH]
    exact ⟨rfl, rfl⟩

/-- `archimedes-on-conoids-and-spheroids-19`: For a segment of a conoid cut perpendicular to the axis, or of a spheroid not more than half, and any epsilon > 0, there are stacked figures of right circular cylinders of one height on the axis, one inside and one containing the segment, with volumes differing by less than epsilon. -/
def c16 : Prop :=
  ∀ (V e : E3) (S F : Set E3) (c : ℝ) (K : Set E3) (T : E3),
    ((IsConoid V e S F ∧ LowSeg S e c K T) ∨
      (IsSpheroid V e S F ∧ c ≤ inner ℝ V e ∧ LowSeg S e c K T)) →
    ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ ∃ (N : ℕ) (t : ℝ) (r : Fin N → ℝ) (M : ℕ) (t' : ℝ) (r' : Fin M → ℝ),
      (∀ i, 0 < r i) ∧ (∀ i, 0 < r' i) ∧ CylFig V e t h r ⊆ K ∧ K ⊆ CylFig V e t' h r' ∧
      volume (CylFig V e t' h r') < volume (CylFig V e t h r) + ENNReal.ofReal ε

/-- `archimedes-on-conoids-and-spheroids-20`: For a segment of a conoid or spheroid (not more than half) cut by a plane oblique to the axis and any epsilon > 0, there are figures of frusta of elliptic cylinders with bases in equally spaced planes parallel to the base and sides along the segment's axis, one inside and one containing the segment, with volumes differing by less than epsilon. -/
def c17 : Prop :=
  ∀ (V e : E3) (S F : Set E3) (n : E3) (c : ℝ) (K : Set E3) (T d : E3),
    (∀ r : ℝ, n ≠ r • e) → LowSeg S n c K T →
    ((IsPar V e S F ∧ d = e) ∨ (∃ a k, IsHyp V e a k S F ∧ d = T - (V - a • e)) ∨
      (IsSpheroid V e S F ∧ c ≤ inner ℝ V n ∧ d = V - T)) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∃ (N : ℕ) (c₀ : ℝ) (B : Fin N → Set E3) (M : ℕ) (c₀' : ℝ) (B' : Fin M → Set E3),
        FrFamily n c₀ δ B ∧ FrFamily n c₀' δ B' ∧ FrFig n d δ B ⊆ K ∧ K ⊆ FrFig n d δ B' ∧
        volume (FrFig n d δ B') < volume (FrFig n d δ B) + ENNReal.ofReal ε

/-- `archimedes-on-conoids-and-spheroids-21`: A segment of a paraboloid of revolution cut off perpendicular to the axis has volume 3/2 of the cone with the same base and vertex. -/
def c18 : Prop :=
  ∀ (V e : E3) (S F : Set E3) (c : ℝ) (K : Set E3) (T : E3), IsPar V e S F → LowSeg S e c K T →
    2 * volume K = 3 * volume (Cone T (S ∩ Plane e c))

/-- `archimedes-on-conoids-and-spheroids-22`: A segment of a paraboloid of revolution cut off by an oblique plane has volume 3/2 of the cone with the same base and vertex. -/
def c19 : Prop :=
  ∀ (V e : E3) (S F : Set E3) (n : E3) (c : ℝ) (K : Set E3) (T : E3), IsPar V e S F →
    (∀ r : ℝ, n ≠ r • e) → LowSeg S n c K T →
    2 * volume K = 3 * volume (Cone T (S ∩ Plane n c))

/-- `archimedes-on-conoids-and-spheroids-22b`: Two segments of a paraboloid of revolution, one cut perpendicular to the axis and one oblique, with equal axes, have equal volumes. -/
def c20 : Prop :=
  ∀ (V e : E3) (S F : Set E3) (c₁ c₂ : ℝ) (n : E3) (K₁ K₂ : Set E3) (T₁ T₂ : E3) (t : ℝ),
    IsPar V e S F → (∀ r : ℝ, n ≠ r • e) → LowSeg S e c₁ K₁ T₁ → LowSeg S n c₂ K₂ T₂ →
    inner ℝ (T₁ + t • e) e = c₁ → inner ℝ (T₂ + t • e) n = c₂ → volume K₁ = volume K₂

/-- `archimedes-on-conoids-and-spheroids-23`: Two segments of a paraboloid of revolution have volumes in the ratio of the squares of their axes. -/
def c21 : Prop :=
  ∀ (V e : E3) (S F : Set E3) (n₁ n₂ : E3) (c₁ c₂ : ℝ) (K₁ K₂ : Set E3) (T₁ T₂ : E3) (t₁ t₂ : ℝ),
    IsPar V e S F → LowSeg S n₁ c₁ K₁ T₁ → LowSeg S n₂ c₂ K₂ T₂ →
    inner ℝ (T₁ + t₁ • e) n₁ = c₁ → inner ℝ (T₂ + t₂ • e) n₂ = c₂ →
    ENNReal.ofReal (t₂ ^ 2) * volume K₁ = ENNReal.ofReal (t₁ ^ 2) * volume K₂

/-- `archimedes-on-conoids-and-spheroids-24`: A segment of a hyperboloid of revolution cut perpendicular to the axis, with axis h and adjacent line a, has volume (h+3a)/(h+2a) times the cone with the same base and vertex. -/
def c22 : Prop :=
  ∀ (V e : E3) (a k : ℝ) (S F : Set E3) (c : ℝ) (K : Set E3) (T : E3) (h : ℝ),
    IsHyp V e a k S F → LowSeg S e c K T → inner ℝ (T + h • e) e = c →
    ENNReal.ofReal (h + 2 * a) * volume K = ENNReal.ofReal (h + 3 * a) * volume (Cone T (S ∩ Plane e c))

/-- `archimedes-on-conoids-and-spheroids-25`: The same ratio (h+3a)/(h+2a) holds for a hyperboloid segment cut by an oblique plane, with a the distance from the segment's vertex to the cone vertex and h its axis. -/
def c23 : Prop :=
  ∀ (V e : E3) (a k : ℝ) (S F : Set E3) (n : E3) (c : ℝ) (K : Set E3) (T : E3) (h : ℝ),
    IsHyp V e a k S F → (∀ r : ℝ, n ≠ r • e) → LowSeg S n c K T → 0 < h →
    inner ℝ (T + (h / ‖T - (V - a • e)‖) • (T - (V - a • e))) n = c →
    ENNReal.ofReal (h + 2 * ‖T - (V - a • e)‖) * volume K =
      ENNReal.ofReal (h + 3 * ‖T - (V - a • e)‖) * volume (Cone T (S ∩ Plane n c))

/-- `archimedes-on-conoids-and-spheroids-26`: A plane through the centre perpendicular to the axis cuts off half a spheroid equal to twice the cone with the same base and vertex. -/
def c24 : Prop :=
  ∀ (C e : E3) (S F : Set E3) (K : Set E3) (T : E3), IsSpheroid C e S F →
    LowSeg S e (inner ℝ C e) K T → volume K = 2 * volume (Cone T (S ∩ Plane e (inner ℝ C e)))

/-- `archimedes-on-conoids-and-spheroids-27`: An oblique plane through the centre cuts off half a spheroid equal to twice the cone with the same base and vertex. -/
def c25 : Prop :=
  ∀ (C e : E3) (S F : Set E3) (n : E3) (K : Set E3) (T : E3), IsSpheroid C e S F →
    (∀ r : ℝ, n ≠ r • e) → LowSeg S n (inner ℝ C n) K T →
    volume K = 2 * volume (Cone T (S ∩ Plane n (inner ℝ C n)))

end OldestOpen.Listed.r3u13
