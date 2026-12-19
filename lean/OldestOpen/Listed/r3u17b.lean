import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Nicomedes (Pappus IV, Eutocius), Apollonius on large numbers (Pappus II), Apollonius on the
# dodecahedron and icosahedron (Hypsicles), Apollonius *Conics* I.1–2 (unit r3u17, half b)

Conventions.
* Plane geometry is in `OldestOpen.Euclid.Pt`; space is `Hb.E3 = EuclideanSpace ℝ (Fin 3)`.
* The first conchoid (Pappus IV.26) with pole `E`, ruler the line `AB` (`E` not on it) and distance `k > 0` is
  `Hb.conchoid E A B k`: for every point `D` of the ruler, the point `C` on the ray `ED` beyond `D` with `DC = k`
  (the ruler `CDEZ` is drawn through `E` while `D` slides along `AB`). The text's `ΓΔ` is the position of the
  moving ruler at the perpendicular from the pole (the setup lines before p. 244 are lost; this is the standard
  figure). The perpendicular from a point `P` to the ruler is `PG` with `G` on `AB` and `PG ⊥ AB`.
* A mechanical construction (conchoid, neusis) asserts only that the points exist.
* Quadratrix (Pappus IV.30): square `ABΓΔ`, `u = Δ - A`, `v = B - A`. At time `τ ∈ [0, 1]` the radius `AB` has
  turned uniformly to the angle `θ(τ) = π/2 · (1 - τ)` from `AΔ` (the line `A + ρ(cos θ u + sin θ v)`), and the
  line `BΓ` has moved parallel to `AΔ` to pass through `A + (1 - τ) v`. The curve is the set of their intersections
  for `τ ∈ [0, 1)`. Arcs of the circle about `A` with radius `AB` are measured by radius times angle.
* Greek "numbers" are positive whole numbers. A number "less than a thousand and measured by a hundred" is `100 b`
  with base (πυθμήν) `b ∈ [1, 9]`; likewise tens-numbers `10 a`, and units `u ∈ [1, 9]`. "`n` myriads of order `K`"
  (`K`-fold myriads) is `n · 10000 ^ K`. A letter of a verse is a pair (digit `d ∈ [1,9]`, exponent `e ≤ 2`) with
  value `d · 10 ^ e`; `Σ e` is twice the number of hundreds plus the number of tens.
* Regular solids follow Euclid XI defs. 25–28 (as in unit r3u03): a solid contained by `m` equal regular `k`-gons
  (`Hb.Contained`), inscribed in a sphere when all its vertices lie on it. The circle circumscribing a regular
  `k`-gon of side `s` has radius `s / (2 sin (π / k))`, so "the same circle circumscribes" the two faces means these
  radii are equal. Volume is Lebesgue measure; surface is the 2-dimensional Hausdorff measure of the boundary; the
  perpendicular from the centre to a face is the distance from the centre to the face.
* Conic surface (Apollonius I def. 1): vertex `A`, circle with centre `c`, radius `r > 0`, in the plane through `c`
  spanned by orthonormal `e₁, e₂`, `A` not in that plane; the surface is the union of the whole lines from `A`
  through the points of the circle (both vertical surfaces). A point is inside the surface when it lies, other than
  `A`, on a line from `A` through a point strictly inside the circle; outside when it is neither on nor inside.
-/

namespace OldestOpen.Listed.r3u17

open OldestOpen.Euclid EuclideanGeometry Real MeasureTheory

namespace Hb

/-- Points of the line through `a`, `b`. -/
lemma memL {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p a b : V} :
    p ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, p = a + t • (b - a) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩

/-- The first conchoid with pole `E`, ruler `AB`, distance `k`. -/
def conchoid (E A B : Pt) (k : ℝ) : Set Pt :=
  {C | ∃ D ∈ line[ℝ, A, B], C = D + (k / dist D E) • (D - E)}

/-- The perpendicular from a conchoid point to the ruler, computed. -/
lemma cfoot {E A B F G P : Pt} {k t0 t g : ℝ} (hk : 0 < k) (hF : F = A + t0 • (B - A))
    (hn : inner ℝ (B - A) (F - E) = 0) (hBA : B - A ≠ 0) (hG : G = A + g • (B - A))
    (hP : P = (A + t • (B - A)) + (k / dist (A + t • (B - A)) E) • (A + t • (B - A) - E))
    (hperp : inner ℝ (P - G) (B - A) = 0) :
    dist (A + t • (B - A)) E ^ 2 = (|t - t0| * ‖B - A‖) ^ 2 + ‖F - E‖ ^ 2 ∧
    dist P G = k / dist (A + t • (B - A)) E * ‖F - E‖ ∧
    dist G F = |t - t0| * ‖B - A‖ * (1 + k / dist (A + t • (B - A)) E) := by
  have hDE : A + t • (B - A) - E = (t - t0) • (B - A) + (F - E) := by rw [hF]; module
  have hρ : dist (A + t • (B - A)) E ^ 2 = (|t - t0| * ‖B - A‖) ^ 2 + ‖F - E‖ ^ 2 := by
    rw [dist_eq_norm, hDE, norm_add_sq_real, real_inner_smul_left, hn, norm_smul, Real.norm_eq_abs]; ring
  have hs : 0 ≤ k / dist (A + t • (B - A)) E := div_nonneg hk.le dist_nonneg
  generalize k / dist (A + t • (B - A)) E = s at hP hs ⊢
  have hPG : P - G = (t - g + s * (t - t0)) • (B - A) + s • (F - E) := by rw [hP, hG, hDE]; module
  have hc : t - g + s * (t - t0) = 0 := by
    have h := hperp
    rw [hPG, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm, hn, mul_zero, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hBA))
  have hPG' : P - G = s • (F - E) := by rw [hPG, hc, zero_smul, zero_add]
  have hGF : G - F = ((t - t0) * (1 + s)) • (B - A) := by
    have : g = t + s * (t - t0) := by linarith
    rw [hG, hF, this]; module
  refine ⟨hρ, ?_, ?_⟩
  · rw [dist_eq_norm, hPG', norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  · rw [dist_eq_norm, hGF, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + s)]
    ring

/-- Monotonicity behind IV.27. -/
lemma mono {k a w1 w2 ρ1 ρ2 : ℝ} (hk : 0 < k) (ha : 0 < a) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hρ1 : 0 < ρ1)
    (hρ2 : 0 < ρ2) (e1 : ρ1 ^ 2 = w1 ^ 2 + a ^ 2) (e2 : ρ2 ^ 2 = w2 ^ 2 + a ^ 2)
    (h : w1 * (1 + k / ρ1) < w2 * (1 + k / ρ2)) : k / ρ2 * a < k / ρ1 * a := by
  have hlt : ρ1 < ρ2 := by
    by_contra hc
    push_neg at hc
    have hsq : w2 ^ 2 ≤ w1 ^ 2 := by nlinarith [mul_le_mul hc hc hρ2.le hρ1.le]
    have hw : w2 ≤ w1 := by nlinarith
    have key : w2 * ρ1 ≤ w1 * ρ2 := by
      have h4 : (w2 * ρ1) ^ 2 ≤ (w1 * ρ2) ^ 2 := by
        rw [mul_pow, mul_pow, e1, e2]; nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg a)]
      nlinarith [mul_nonneg hw1 hρ2.le, mul_nonneg hw2 hρ1.le]
    have h1 : w2 / ρ2 ≤ w1 / ρ1 := by rw [div_le_div_iff₀ hρ2 hρ1]; linarith
    have h2 : w2 * (1 + k / ρ2) = w2 + k * (w2 / ρ2) := by ring
    have h3 : w1 * (1 + k / ρ1) = w1 + k * (w1 / ρ1) := by ring
    linarith [mul_le_mul_of_nonneg_left h1 hk.le]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hk hρ1 hlt) ha

/-- Product of the letters' numbers. -/
lemma foldl_mul (L : List ℕ) (a : ℕ) : L.foldl (· * ·) a = a * L.prod := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => simp [List.foldl_cons, ih, List.prod_cons, mul_assoc]

lemma prod_letters (L : List (ℕ × ℕ)) :
    (L.map fun p => p.1 * 10 ^ p.2).prod = (L.map Prod.fst).prod * 10 ^ (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]; ring

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Data of a conic surface (Apollonius I def. 1). -/
def ConeData (A c e₁ e₂ : E3) (r : ℝ) : Prop :=
  0 < r ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧ ∀ x y : ℝ, A ≠ c + x • e₁ + y • e₂

/-- The conic surface: the whole lines from the vertex through the circle. -/
def surf (A c e₁ e₂ : E3) (r : ℝ) : Set E3 :=
  {P | ∃ x y t : ℝ, x ^ 2 + y ^ 2 = r ^ 2 ∧ P = A + t • (c + x • e₁ + y • e₂ - A)}

/-- Points inside the conic surface. -/
def inside (A c e₁ e₂ : E3) (r : ℝ) : Set E3 :=
  {P | ∃ x y t : ℝ, x ^ 2 + y ^ 2 < r ^ 2 ∧ t ≠ 0 ∧ P = A + t • (c + x • e₁ + y • e₂ - A)}

/-- Points outside the conic surface. -/
def outside (A c e₁ e₂ : E3) (r : ℝ) : Set E3 := {P | P ∉ surf A c e₁ e₂ r ∧ P ∉ inside A c e₁ e₂ r}

/-- Coordinates with respect to `c - A, e₁, e₂` are unique (the vertex is not in the plane of the circle). -/
lemma coef {A c e₁ e₂ : E3} {r : ℝ} (h : ConeData A c e₁ e₂ r) {a p q a' p' q' : ℝ}
    (hv : a • (c - A) + p • e₁ + q • e₂ = a' • (c - A) + p' • e₁ + q' • e₂) : a = a' ∧ p = p' ∧ q = q' := by
  obtain ⟨-, h1, h2, h12, hA⟩ := h
  by_cases ha : a = a'
  · subst ha
    have h3 : p • e₁ + q • e₂ = p' • e₁ + q' • e₂ := by
      calc p • e₁ + q • e₂ = (a • (c - A) + p • e₁ + q • e₂) - a • (c - A) := by abel
        _ = (a • (c - A) + p' • e₁ + q' • e₂) - a • (c - A) := by rw [hv]
        _ = _ := by abel
    have i1 := congrArg (fun v => inner ℝ v e₁) h3
    have i2 := congrArg (fun v => inner ℝ v e₂) h3
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h1, h2, h12,
      real_inner_comm e₁ e₂, one_pow, mul_one, mul_zero, add_zero, zero_add] at i1 i2
    exact ⟨rfl, i1, i2⟩
  · exfalso
    have h4 : (a - a') • (c - A) = (p' - p) • e₁ + (q' - q) • e₂ := by
      calc (a - a') • (c - A) = (a • (c - A) + p • e₁ + q • e₂) - (a' • (c - A) + p • e₁ + q • e₂) := by
            module
        _ = (a' • (c - A) + p' • e₁ + q' • e₂) - (a' • (c - A) + p • e₁ + q • e₂) := by rw [hv]
        _ = _ := by module
    have hne : a - a' ≠ 0 := sub_ne_zero.2 ha
    apply hA ((p - p') / (a - a')) ((q - q') / (a - a'))
    have h5 : c - A = (a - a')⁻¹ • ((p' - p) • e₁ + (q' - q) • e₂) := by
      rw [← h4, smul_smul, inv_mul_cancel₀ hne, one_smul]
    calc A = c - (c - A) := by abel
      _ = _ := by rw [h5]; module

lemma ident (a b x₁ y₁ x₂ y₂ r : ℝ) (h1 : x₁ ^ 2 + y₁ ^ 2 = r ^ 2) (h2 : x₂ ^ 2 + y₂ ^ 2 = r ^ 2) :
    (a * x₁ + b * x₂) ^ 2 + (a * y₁ + b * y₂) ^ 2 =
      (a + b) ^ 2 * r ^ 2 - a * b * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  linear_combination (a ^ 2 + a * b) * h1 + (b ^ 2 + a * b) * h2

/-- A face of the convex solid `K`: its section by a supporting plane, spanning a plane. -/
def IsFace (K F : Set E3) : Prop :=
  ∃ (u : E3) (b : ℝ), u ≠ 0 ∧ (∀ x ∈ K, inner ℝ u x ≤ b) ∧ F = {x ∈ K | inner ℝ u x = b} ∧
    Module.finrank ℝ (vectorSpan ℝ F) = 2

/-- The standard convex regular `k`-gon of side `s` in the plane `z = 0`. -/
noncomputable def stdPoly (k : ℕ) (s : ℝ) : Set E3 :=
  convexHull ℝ (Set.range fun j : Fin k =>
    !₂[s / (2 * Real.sin (π / k)) * Real.cos (2 * π * j / k),
      s / (2 * Real.sin (π / k)) * Real.sin (2 * π * j / k), 0])

/-- `F` is an equilateral and equiangular `k`-gon of side `s`. -/
def IsRegPoly (k : ℕ) (s : ℝ) (F : Set E3) : Prop := ∃ e : E3 ≃ᵢ E3, F = e '' stdPoly k s

/-- `K` is a solid contained by `m` equal regular `k`-gons of side `s`. -/
def Contained (K : Set E3) (m k : ℕ) (s : ℝ) : Prop :=
  0 < s ∧ (∃ V : Finset E3, K = convexHull ℝ (V : Set E3)) ∧ (interior K).Nonempty ∧
    ∃ Fs : Finset (Set E3), Fs.card = m ∧ (∀ F, F ∈ Fs ↔ IsFace K F) ∧ ∀ F ∈ Fs, IsRegPoly k s F

/-- Def. XI.27: icosahedron. -/
def Icosa (K : Set E3) (s : ℝ) : Prop := Contained K 20 3 s
/-- Def. XI.28: dodecahedron. -/
def Dodeca (K : Set E3) (s : ℝ) : Prop := Contained K 12 5 s

/-- `K` is inscribed in the sphere of centre `c`, radius `R`. -/
def InSphere (K : Set E3) (c : E3) (R : ℝ) : Prop :=
  0 < R ∧ ∀ x ∈ Set.extremePoints ℝ K, dist x c = R

/-- Coordinates of the inner product in the plane. -/
lemma ic (x y : Pt) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  ring

lemma inn2 {u v : Pt} (huv : inner ℝ u v = 0) (α β α' β' : ℝ) :
    inner ℝ (α • u + β • v) (α' • u + β' • v) = α * α' * ‖u‖ ^ 2 + β * β' * ‖v‖ ^ 2 := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, huv, real_inner_comm u v]
  ring

lemma n2 {u v : Pt} (huv : inner ℝ u v = 0) (α β : ℝ) :
    ‖α • u + β • v‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 + β ^ 2 * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inn2 huv]; ring

lemma cf2 {u v : Pt} (huv : inner ℝ u v = 0) (hu : u ≠ 0) (hv : v ≠ 0) {α β α' β' : ℝ}
    (h : α • u + β • v = α' • u + β' • v) : α = α' ∧ β = β' := by
  have i1 := congrArg (fun w => inner ℝ w ((1 : ℝ) • u + (0 : ℝ) • v)) h
  have i2 := congrArg (fun w => inner ℝ w ((0 : ℝ) • u + (1 : ℝ) • v)) h
  simp only [inn2 huv] at i1 i2
  have hu2 : ‖u‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.2 hu) 2).ne'
  have hv2 : ‖v‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.2 hv) 2).ne'
  constructor
  · have : (α - α') * ‖u‖ ^ 2 = 0 := by linear_combination i1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hu2)
  · have : (β - β') * ‖v‖ ^ 2 = 0 := by linear_combination i2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hv2)

lemma sub_eq {Λ X Y p q : Pt} (h : X = Y) (hp : X - Λ = p) (hq : Y - Λ = q) : p = q := by
  rw [← hp, ← hq, h]

/-- In the plane, two orthogonal nonzero vectors give coordinates. -/
lemma frame {u v : Pt} (huv : inner ℝ u v = 0) (hu : u ≠ 0) (hv : v ≠ 0) (X : Pt) :
    X = (inner ℝ X u / ‖u‖ ^ 2) • u + (inner ℝ X v / ‖v‖ ^ 2) • v := by
  have hU : 0 < u 0 * u 0 + u 1 * u 1 := by
    rw [← ic, real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 hu) 2
  have hV : 0 < v 0 * v 0 + v 1 * v 1 := by
    rw [← ic, real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 hv) 2
  have h' : u 0 * v 0 + u 1 * v 1 = 0 := by rw [← ic]; exact huv
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ic X u, ic X v, ic u u, ic v v]
  ext i
  fin_cases i
  · show X 0 = ((X 0 * u 0 + X 1 * u 1) / (u 0 * u 0 + u 1 * u 1) * u 0 +
      (X 0 * v 0 + X 1 * v 1) / (v 0 * v 0 + v 1 * v 1) * v 0)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ hU.ne' hV.ne', eq_div_iff (mul_ne_zero hU.ne' hV.ne')]
    linear_combination (-(X 0 * (u 0 * v 0 - u 1 * v 1) + X 1 * (u 1 * v 0 + u 0 * v 1))) * h'
  · show X 1 = ((X 0 * u 0 + X 1 * u 1) / (u 0 * u 0 + u 1 * u 1) * u 1 +
      (X 0 * v 0 + X 1 * v 1) / (v 0 * v 0 + v 1 * v 1) * v 1)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ hU.ne' hV.ne', eq_div_iff (mul_ne_zero hU.ne' hV.ne')]
    linear_combination (-(X 1 * (u 1 * v 1 - u 0 * v 0) + X 0 * (u 0 * v 1 + u 1 * v 0))) * h'

lemma mean_alg {a2 b2 w k ν : ℝ} (hk : 0 < k) (hZ : w ^ 2 * a2 + (1 / 2) ^ 2 * b2 = (1 / 2) ^ 2 * a2)
    (hν : ν * (k + 2) = 2) (hΘ : ((1 - ν) * w) ^ 2 * a2 + ((1 - ν) * (1 / 2 + k)) ^ 2 * b2 = (1 / 2) ^ 2 * a2) :
    k ^ 3 * b2 = a2 := by
  have q : (1 - ν) * (k + 2) = k := by linear_combination -hν
  have E2 : k ^ 2 * (w ^ 2 * a2 + (1 / 2 + k) ^ 2 * b2) = (k + 2) ^ 2 * ((1 / 2) ^ 2 * a2) := by
    have : ((1 - ν) * (k + 2)) ^ 2 * (w ^ 2 * a2 + (1 / 2 + k) ^ 2 * b2) = (k + 2) ^ 2 * ((1 / 2) ^ 2 * a2) := by
      linear_combination (k + 2) ^ 2 * hΘ
    rw [q] at this; exact this
  have E4 : (k + 1) * (k ^ 3 * b2 - a2) = 0 := by linear_combination E2 - k ^ 2 * hZ
  have := (mul_eq_zero.1 E4).resolve_left (by linarith)
  linarith

end Hb

/-! ### Nicomedes, *On conchoid lines* (Pappus IV.26–30, Eutocius) -/

/-- `nicomedes-on-conchoid-lines-iv-26-conchoid-property` (Pappus, *Coll.* IV.26): "with such a motion made in both
directions the point Γ will describe a line such as ΛΓΜ, and its property is this: whenever a straight line falls
from the point E to the line, the part cut off between the straight line AB and the line ΛΓΜ is equal to the
straight line ΓΔ." Stated: for every point `C` of the conchoid and every point `Q` where the line `EC` meets the
ruler, `QC = k` (= `ΓΔ`). -/
def c26 : Prop :=
  ∀ (E A B : Pt) (k : ℝ), A ≠ B → E ∉ line[ℝ, A, B] → 0 < k →
    ∀ C ∈ Hb.conchoid E A B k, ∀ Q ∈ line[ℝ, A, B], Q ∈ line[ℝ, E, C] → dist Q C = k

theorem c26_true : c26 := by
  intro E A B k _ hE hk C hC Q hQ hQEC
  obtain ⟨D, hD, rfl⟩ := hC
  have hDE : D ≠ E := fun h => hE (h ▸ hD)
  have hd : 0 < dist D E := dist_pos.2 hDE
  have hs : 0 < k / dist D E := div_pos hk hd
  obtain ⟨r, hr⟩ := Hb.memL.1 hQEC
  have hQD : Q - D = (r * (1 + k / dist D E) - 1) • (D - E) := by rw [hr]; module
  by_cases hc : r * (1 + k / dist D E) - 1 = 0
  · have hQ' : Q = D := by rw [hc, zero_smul] at hQD; exact sub_eq_zero.1 hQD
    rw [hQ', dist_eq_norm, show D - (D + (k / dist D E) • (D - E)) = -((k / dist D E) • (D - E)) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs, ← dist_eq_norm, div_mul_cancel₀ _ hd.ne']
  · exfalso
    apply hE
    have hE' : E = D + (-(1 / (r * (1 + k / dist D E) - 1))) • (Q - D) := by
      rw [hQD, smul_smul, show -(1 / (r * (1 + k / dist D E) - 1)) * (r * (1 + k / dist D E) - 1) = -1 by
        rw [neg_mul, one_div_mul_cancel hc]]
      module
    have hm := AffineMap.lineMap_mem (-(1 / (r * (1 + k / dist D E) - 1))) hD hQ
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] at hm
    rw [hE']; exact hm

/- `nicomedes-on-conchoid-lines-eut-instrument` (Eutocius, *In Archim. Sph. Cyl.* II): description of Nicomedes'
instrument (two rulers at right angles, a dovetail groove with a slider, a peg, a third slotted ruler) whose stylus
at `K` draws "a line such as ΛΜΝ, which Nicomedes calls the first conchoid line". Not statable: a physical
instrument, and the curve it draws is named the first conchoid by definition. -/

/-- `nicomedes-on-conchoid-lines-iv-27-approaches-ruler` (Pappus, *Coll.* IV.27): "that the line can be drawn by an
instrument and always approaches the ruler more closely, that is, that of all the perpendiculars from points of the
line ΛΓΘ to the straight line AB the greatest is the perpendicular ΓΔ, and always the perpendicular drawn nearer to
ΓΔ is greater than the one farther off ... Nicomedes himself proved." Stated (the instrument clause is mechanical):
with `F` (= Δ) the foot of the perpendicular from the pole and `C₀` (= Γ) the conchoid point on it, `C₀` is on the
curve, every other perpendicular `PG` is less than `C₀F`, and of two perpendiculars the one whose foot is nearer to
`F` is the greater. -/
def c28 : Prop :=
  ∀ (E A B F : Pt) (k : ℝ), A ≠ B → E ∉ line[ℝ, A, B] → 0 < k → F ∈ line[ℝ, A, B] →
    inner ℝ (B - A) (F - E) = 0 →
    (F + (k / dist F E) • (F - E)) ∈ Hb.conchoid E A B k ∧
    (∀ P ∈ Hb.conchoid E A B k, ∀ G ∈ line[ℝ, A, B], inner ℝ (P - G) (B - A) = 0 →
        P ≠ F + (k / dist F E) • (F - E) → dist P G < dist (F + (k / dist F E) • (F - E)) F) ∧
    (∀ P ∈ Hb.conchoid E A B k, ∀ Q ∈ Hb.conchoid E A B k, ∀ G ∈ line[ℝ, A, B], ∀ H ∈ line[ℝ, A, B],
        inner ℝ (P - G) (B - A) = 0 → inner ℝ (Q - H) (B - A) = 0 → dist G F < dist H F →
        dist Q H < dist P G)

theorem c28_true : c28 := by
  intro E A B F k hAB hE hk hF hn
  have hBA : B - A ≠ 0 := sub_ne_zero.2 hAB.symm
  obtain ⟨t0, ht0⟩ := Hb.memL.1 hF
  have hEF : E ≠ F := fun h => hE (h ▸ hF)
  have ha : 0 < ‖F - E‖ := norm_pos_iff.2 (sub_ne_zero.2 hEF.symm)
  have hFE : dist F E = ‖F - E‖ := dist_eq_norm F E
  have hC0 : dist (F + (k / dist F E) • (F - E)) F = k := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hk (by rw [hFE]; exact ha)), hFE, div_mul_cancel₀ _ ha.ne']
  have key : ∀ P ∈ Hb.conchoid E A B k, ∀ G ∈ line[ℝ, A, B], inner ℝ (P - G) (B - A) = 0 →
      ∃ t ρ : ℝ, 0 < ρ ∧ ρ ^ 2 = (|t - t0| * ‖B - A‖) ^ 2 + ‖F - E‖ ^ 2 ∧
        dist P G = k / ρ * ‖F - E‖ ∧ dist G F = |t - t0| * ‖B - A‖ * (1 + k / ρ) ∧
        (t = t0 → P = F + (k / dist F E) • (F - E)) := by
    intro P hP G hG hPG
    obtain ⟨D, hD, rfl⟩ := hP
    obtain ⟨t, rfl⟩ := Hb.memL.1 hD
    obtain ⟨g, rfl⟩ := Hb.memL.1 hG
    have hDE : A + t • (B - A) ≠ E := fun h => hE (h ▸ hD)
    obtain ⟨h1, h2, h3⟩ := Hb.cfoot hk ht0 hn hBA rfl rfl hPG
    refine ⟨t, _, dist_pos.2 hDE, h1, h2, h3, fun h => ?_⟩
    subst h
    rw [← ht0]
  refine ⟨⟨F, hF, rfl⟩, ?_, ?_⟩
  · intro P hP G hG hPG hne
    obtain ⟨t, ρ, hρ, e1, e2, -, e4⟩ := key P hP G hG hPG
    have htt : t ≠ t0 := fun h => hne (e4 h)
    have hw : 0 < |t - t0| * ‖B - A‖ := mul_pos (abs_pos.2 (sub_ne_zero.2 htt)) (norm_pos_iff.2 hBA)
    have hρa : ‖F - E‖ < ρ := by nlinarith
    rw [e2, hC0, div_mul_eq_mul_div, div_lt_iff₀ hρ]
    exact mul_lt_mul_of_pos_left hρa hk
  · intro P hP Q hQ G hG H hH hPG hQH hlt
    obtain ⟨t, ρ, hρ, e1, e2, e3, -⟩ := key P hP G hG hPG
    obtain ⟨t', ρ', hρ', e1', e2', e3', -⟩ := key Q hQ H hH hQH
    rw [e2, e2']
    rw [e3, e3'] at hlt
    exact Hb.mono hk ha (by positivity) (by positivity) hρ hρ' e1 e1' hlt

/-- `nicomedes-on-conchoid-lines-iv-27-line-cuts-curve` (Pappus, *Coll.* IV.27): "and that if any straight line is
in the space between the ruler and the conchoid, when produced it will be cut by the conchoid, Nicomedes himself
proved." Stated: if a line `XY` passes through a point `P` strictly between the ruler and the curve (on the
perpendicular `GQ` from a curve point `Q` to the ruler), the line meets the conchoid. -/
def c29 : Prop :=
  ∀ (E A B : Pt) (k : ℝ), A ≠ B → E ∉ line[ℝ, A, B] → 0 < k →
    ∀ X Y : Pt, X ≠ Y →
      (∃ P ∈ line[ℝ, X, Y], ∃ G ∈ line[ℝ, A, B], ∃ Q ∈ Hb.conchoid E A B k,
          inner ℝ (Q - G) (B - A) = 0 ∧ Sbtw ℝ G P Q) →
      ∃ C ∈ Hb.conchoid E A B k, C ∈ line[ℝ, X, Y]

/- `nicomedes-on-conchoid-lines-iv-27-trisection` (Pappus, *Coll.* IV.27): "and we too, in the commentary on the
Analemma of Diodorus, wishing to trisect the angle, used the aforesaid line." Not statable: a report of what Pappus
did in another work. -/

/-- `nicomedes-on-conchoid-lines-iv-28-neusis` (Pappus, *Coll.* IV.28): "Through what has been said it is clear that
it is possible, given an angle such as ΗΑΒ and a point Γ outside it, to draw ΓΗ and to make ΚΗ, between the line
[ΑΗ] and ΑΒ, equal to the given [straight line]." Stated (mechanical construction: existence): for a proper angle
`HAB`, a point `C` not on `AB` and not inside the angle, and a length `d > 0`, there are `H'` on the line `AH` and
`K` on `AB` with `K` strictly between `C` and `H'` and `KH' = d`. -/
def c31 : Prop :=
  ∀ (A H B C : Pt) (d : ℝ), AffineIndependent ℝ ![H, A, B] → C ∉ line[ℝ, A, B] →
    ¬ ((line[ℝ, A, B]).SSameSide C H ∧ (line[ℝ, A, H]).SSameSide C B) → 0 < d →
    ∃ H' ∈ line[ℝ, A, H], ∃ K ∈ line[ℝ, A, B], Sbtw ℝ C K H' ∧ dist K H' = d

/-- `nicomedes-on-conchoid-lines-iv-28-cube-doubling` (Pappus, *Coll.* IV.28): "this being so, the original problem
is shown (I mean, a cube double a cube is found)." Stated (mechanical construction: existence): for every given
edge `a > 0` there is an edge `x > 0` whose cube is double the cube on `a`. -/
def c32 : Prop := ∀ a : ℝ, 0 < a → ∃ x : ℝ, 0 < x ∧ x ^ 3 = 2 * a ^ 3

theorem c32_true : c32 := by
  intro a ha
  refine ⟨(2 * a ^ 3) ^ (((3 : ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)

/-- `nicomedes-on-conchoid-lines-iv-29-two-means` (Pappus, *Coll.* IV.29): "Let two straight lines ΓΛ, ΛΑ be given at
right angles ... complete the parallelogram ΑΒΓΛ, bisect each of ΑΒ, ΒΓ at Δ, Ε; join ΔΛ, produce it and let it meet
ΓΒ produced at Η; let ΕΖ be at right angles to ΒΓ and let ΓΖ be applied equal to ΑΔ; join ΖΗ and draw ΓΘ parallel
to it; and, the angle ΚΓΘ being given, from the given point Ζ draw ΖΘΚ making ΘΚ equal to ΑΔ or ΓΖ ...; join ΚΛ,
produce it and let it meet ΑΒ produced at Μ. I say that as ΛΓ is to ΓΚ, so is ΓΚ to ΜΑ, and ΜΑ to ΑΛ." A problem
("of which two means must be found") solved by a neusis made with the conchoid, so stated (mechanical
construction: existence): for every such figure there are `Θ` on the parallel to `ΖΗ` through `Γ`, `K` on `ΒΓ`
produced beyond `Γ` (as in the proof, "ΚΓ is added to ΒΓ") with `ΖΘΚ` a straight line, `ΘΚ = ΑΔ`, and `Μ` where
`ΚΛ` meets `ΑΒ`, and then `ΛΓ : ΓΚ = ΓΚ : ΜΑ = ΜΑ : ΑΛ`. -/
def c33 : Prop :=
  ∀ (A B Γ Λ Δ E H Z : Pt),
    Λ ≠ Γ → Λ ≠ A → inner ℝ (Γ - Λ) (A - Λ) = 0 → B = A + (Γ - Λ) →
    Δ = midpoint ℝ A B → E = midpoint ℝ B Γ →
    H ∈ line[ℝ, Δ, Λ] → H ∈ line[ℝ, Γ, B] →
    inner ℝ (Z - E) (Γ - B) = 0 → Z ≠ E → dist Γ Z = dist A Δ →
    ∃ Θ K M : Pt, (∃ σ : ℝ, Θ - Γ = σ • (H - Z)) ∧ Sbtw ℝ Z Θ K ∧ Sbtw ℝ B Γ K ∧ dist Θ K = dist A Δ ∧
      M ∈ line[ℝ, K, Λ] ∧ M ∈ line[ℝ, A, B] ∧
      dist Λ Γ / dist Γ K = dist Γ K / dist M A ∧ dist Γ K / dist M A = dist M A / dist A Λ

/-- Pappus' proof: in every such figure the proportion holds. -/
private theorem c33_config :
  ∀ (A B Γ Λ Δ E H Z Θ K M : Pt),
    Λ ≠ Γ → Λ ≠ A → inner ℝ (Γ - Λ) (A - Λ) = 0 → B = A + (Γ - Λ) →
    Δ = midpoint ℝ A B → E = midpoint ℝ B Γ →
    H ∈ line[ℝ, Δ, Λ] → H ∈ line[ℝ, Γ, B] →
    inner ℝ (Z - E) (Γ - B) = 0 → Z ≠ E → dist Γ Z = dist A Δ →
    (∃ σ : ℝ, Θ - Γ = σ • (H - Z)) → Θ ∈ line[ℝ, Z, K] → Sbtw ℝ B Γ K → dist Θ K = dist A Δ →
    M ∈ line[ℝ, K, Λ] → M ∈ line[ℝ, A, B] →
    dist Λ Γ / dist Γ K = dist Γ K / dist M A ∧ dist Γ K / dist M A = dist M A / dist A Λ := by
  intro A B Γ Λ Δ E H Z Θ K M hΛΓ hΛA huv0 hB hΔ hE hH1 hH2 hZp hZE hZd hσ hΘ hK hΘK hM1 hM2
  obtain ⟨u, hu_def⟩ : ∃ u, u = Γ - Λ := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v, v = A - Λ := ⟨_, rfl⟩
  have huv : inner ℝ u v = 0 := by rw [hu_def, hv_def]; exact huv0
  have hu : u ≠ 0 := by rw [hu_def]; exact sub_ne_zero.2 hΛΓ.symm
  have hv : v ≠ 0 := by rw [hv_def]; exact sub_ne_zero.2 hΛA.symm
  have ha : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hb : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmid : ∀ X Y : Pt, midpoint ℝ X Y = X + (1 / 2 : ℝ) • (Y - X) := by
    intro X Y; rw [midpoint, AffineMap.lineMap_apply, invOf_eq_inv, vsub_eq_sub, vadd_eq_add, add_comm, one_div]
  have hΓe : Γ = Λ + u := by rw [hu_def]; abel
  have hAe : A = Λ + v := by rw [hv_def]; abel
  have hBe : B = Λ + u + v := by rw [hB, ← hu_def, hAe]; abel
  have hΔe : Δ = Λ + (1 / 2 : ℝ) • u + v := by rw [hΔ, hmid, hBe, hAe]; module
  have hEe : E = Λ + u + (1 / 2 : ℝ) • v := by rw [hE, hmid, hBe, hΓe]; module
  -- H
  obtain ⟨h1, hh1⟩ := Hb.memL.1 hH1
  obtain ⟨h2, hh2⟩ := Hb.memL.1 hH2
  obtain ⟨eh1, eh2⟩ := Hb.cf2 huv hu hv (Hb.sub_eq (Λ := Λ) (hh1.symm.trans hh2)
    (p := ((1 - h1) * (1 / 2)) • u + (1 - h1) • v) (q := (1 : ℝ) • u + h2 • v)
    (by rw [hΔe]; module) (by rw [hΓe, hBe]; module))
  have hh : h2 = 2 := by linarith
  have hHe : H = Λ + u + (2 : ℝ) • v := by rw [hh2, hΓe, hBe, hh]; module
  -- Z
  have hZf := Hb.frame huv hu hv (Z - Λ)
  obtain ⟨z1, z2, hZe⟩ : ∃ z1 z2 : ℝ, Z = Λ + z1 • u + z2 • v :=
    ⟨_, _, by rw [add_assoc, ← hZf]; abel⟩
  have hz2 : z2 = 1 / 2 := by
    have h := hZp
    rw [show Z - E = (z1 - 1) • u + (z2 - 1 / 2) • v by rw [hZe, hEe]; module,
      show Γ - B = (0 : ℝ) • u + (-1 : ℝ) • v by rw [hΓe, hBe]; module, Hb.inn2 huv] at h
    have h' : (z2 - 1 / 2) * ‖v‖ ^ 2 = 0 := by linear_combination -h
    have := (mul_eq_zero.1 h').resolve_right (pow_pos hb 2).ne'
    linarith
  have hw : z1 - 1 ≠ 0 := by
    intro h; apply hZE; rw [hZe, hEe, hz2, show z1 = 1 by linarith]; module
  have hZd2 : (-(z1 - 1)) ^ 2 * ‖u‖ ^ 2 + (-(1 / 2 : ℝ)) ^ 2 * ‖v‖ ^ 2 =
      (-(1 / 2 : ℝ)) ^ 2 * ‖u‖ ^ 2 + (0 : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    rw [← Hb.n2 huv, ← Hb.n2 huv,
      show (-(z1 - 1)) • u + (-(1 / 2 : ℝ)) • v = Γ - Z by rw [hΓe, hZe, hz2]; module,
      show (-(1 / 2 : ℝ)) • u + (0 : ℝ) • v = A - Δ by rw [hAe, hΔe]; module,
      ← dist_eq_norm, ← dist_eq_norm, hZd]
  -- K
  obtain ⟨⟨μ, ⟨hμ0, hμ1⟩, hμ⟩, hΓB, hΓK⟩ := hK
  have hμ' : μ • (K - B) = Γ - B := by rw [← hμ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; abel
  have hμ0' : μ ≠ 0 := by rintro rfl; apply hΓB; rw [← hμ, AffineMap.lineMap_apply_zero]
  have hμ1' : μ ≠ 1 := by rintro rfl; apply hΓK; rw [← hμ, AffineMap.lineMap_apply_one]
  have hμpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμ0')
  have hμlt : μ < 1 := lt_of_le_of_ne hμ1 hμ1'
  obtain ⟨k, hk_def⟩ : ∃ k : ℝ, k = μ⁻¹ - 1 := ⟨_, rfl⟩
  have hk : 0 < k := by
    have : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ0'
    rw [hk_def]; nlinarith
  have hKe : K = Λ + u + (-k) • v := by
    have h1' : K - B = μ⁻¹ • (Γ - B) := by rw [← hμ', smul_smul, inv_mul_cancel₀ hμ0', one_smul]
    calc K = B + (K - B) := by abel
      _ = B + μ⁻¹ • (Γ - B) := by rw [h1']
      _ = _ := by rw [hBe, hΓe, hk_def]; module
  -- Θ
  obtain ⟨σ, hσ⟩ := hσ
  obtain ⟨ν, hν⟩ := Hb.memL.1 hΘ
  obtain ⟨eA, eB⟩ := Hb.cf2 huv hu hv (Hb.sub_eq (Λ := Λ) hν
    (p := (1 + σ * (1 - z1)) • u + (σ * (3 / 2)) • v)
    (q := (z1 + ν * (1 - z1)) • u + (1 / 2 + ν * (-k - 1 / 2)) • v)
    (by rw [show Θ - Λ = (Θ - Γ) + (Γ - Λ) by abel, hσ, ← hu_def, hHe, hZe, hz2]; module)
    (by rw [hZe, hKe, hz2]; module))
  have hσν : σ = ν - 1 := by
    have h3 : (1 - z1) * (1 + σ - ν) = 0 := by linear_combination eA
    have h1z : 1 - z1 ≠ 0 := fun h => hw (by linarith)
    have := (mul_eq_zero.1 h3).resolve_left h1z
    linarith
  have hνk : ν * (k + 2) = 2 := by rw [hσν] at eB; linear_combination eB
  have hΘK2 : ((1 - ν) * (z1 - 1)) ^ 2 * ‖u‖ ^ 2 + ((1 - ν) * (1 / 2 + k)) ^ 2 * ‖v‖ ^ 2 =
      (-(1 / 2 : ℝ)) ^ 2 * ‖u‖ ^ 2 + (0 : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    rw [← Hb.n2 huv, ← Hb.n2 huv,
      show ((1 - ν) * (z1 - 1)) • u + ((1 - ν) * (1 / 2 + k)) • v = Θ - K by rw [hν, hZe, hKe, hz2]; module,
      show (-(1 / 2 : ℝ)) • u + (0 : ℝ) • v = A - Δ by rw [hAe, hΔe]; module,
      ← dist_eq_norm, ← dist_eq_norm, hΘK]
  have hfin : k ^ 3 * ‖v‖ ^ 2 = ‖u‖ ^ 2 :=
    Hb.mean_alg (w := z1 - 1) hk (by linear_combination hZd2) hνk (by linear_combination hΘK2)
  -- M
  obtain ⟨m, hm⟩ := Hb.memL.1 hM1
  obtain ⟨m', hm'⟩ := Hb.memL.1 hM2
  obtain ⟨eM1, eM2⟩ := Hb.cf2 huv hu hv (Hb.sub_eq (Λ := Λ) (hm.symm.trans hm')
    (p := (1 - m) • u + (-k * (1 - m)) • v) (q := m' • u + (1 : ℝ) • v)
    (by rw [hKe]; module) (by rw [hAe, hBe]; module))
  have hm'k : m' * k = -1 := by rw [← eM1]; linear_combination -eM2
  have hm'neg : m' < 0 := by nlinarith
  have dΛΓ : dist Λ Γ = ‖u‖ := by rw [dist_comm, dist_eq_norm, hΓe, add_sub_cancel_left]
  have dΓK : dist Γ K = k * ‖v‖ := by
    rw [dist_eq_norm, hΓe, hKe, show Λ + u - (Λ + u + (-k) • v) = k • v by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos hk]
  have dMA : dist M A = -m' * ‖u‖ := by
    rw [dist_eq_norm, show M - A = m' • u by rw [hm', hBe, hAe]; module, norm_smul, Real.norm_eq_abs,
      abs_of_neg hm'neg]
  have dAΛ : dist A Λ = ‖v‖ := by rw [dist_eq_norm, hAe, add_sub_cancel_left]
  have hkb : k * ‖v‖ ≠ 0 := (mul_pos hk hb).ne'
  have hma : -m' * ‖u‖ ≠ 0 := (mul_pos (neg_pos.2 hm'neg) ha).ne'
  rw [dΛΓ, dΓK, dMA, dAΛ]
  constructor
  · rw [div_eq_div_iff hkb hma]
    linear_combination m' * hfin - k ^ 2 * ‖v‖ ^ 2 * hm'k
  · rw [div_eq_div_iff hma hb.ne']
    linear_combination m' ^ 2 * hfin - k * ‖v‖ ^ 2 * (m' * k - 1) * hm'k

theorem c33_true : c33 := by
  intro A B Γ Λ Δ E H Z hΛΓ hΛA huv0 hB hΔ hE hH1 hH2 hZp hZE hZd
  obtain ⟨u, hu_def⟩ : ∃ u, u = Γ - Λ := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v, v = A - Λ := ⟨_, rfl⟩
  have huv : inner ℝ u v = 0 := by rw [hu_def, hv_def]; exact huv0
  have hu : u ≠ 0 := by rw [hu_def]; exact sub_ne_zero.2 hΛΓ.symm
  have hv : v ≠ 0 := by rw [hv_def]; exact sub_ne_zero.2 hΛA.symm
  have ha : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hb : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmid : ∀ X Y : Pt, midpoint ℝ X Y = X + (1 / 2 : ℝ) • (Y - X) := by
    intro X Y; rw [midpoint, AffineMap.lineMap_apply, invOf_eq_inv, vsub_eq_sub, vadd_eq_add, add_comm, one_div]
  have hΓe : Γ = Λ + u := by rw [hu_def]; abel
  have hAe : A = Λ + v := by rw [hv_def]; abel
  have hBe : B = Λ + u + v := by rw [hB, ← hu_def, hAe]; abel
  have hΔe : Δ = Λ + (1 / 2 : ℝ) • u + v := by rw [hΔ, hmid, hBe, hAe]; module
  have hEe : E = Λ + u + (1 / 2 : ℝ) • v := by rw [hE, hmid, hBe, hΓe]; module
  obtain ⟨h1, hh1⟩ := Hb.memL.1 hH1
  obtain ⟨h2, hh2⟩ := Hb.memL.1 hH2
  obtain ⟨eh1, eh2⟩ := Hb.cf2 huv hu hv (Hb.sub_eq (Λ := Λ) (hh1.symm.trans hh2)
    (p := ((1 - h1) * (1 / 2)) • u + (1 - h1) • v) (q := (1 : ℝ) • u + h2 • v)
    (by rw [hΔe]; module) (by rw [hΓe, hBe]; module))
  have hh : h2 = 2 := by linarith
  have hHe : H = Λ + u + (2 : ℝ) • v := by rw [hh2, hΓe, hBe, hh]; module
  have hZf := Hb.frame huv hu hv (Z - Λ)
  obtain ⟨z1, z2, hZe⟩ : ∃ z1 z2 : ℝ, Z = Λ + z1 • u + z2 • v :=
    ⟨_, _, by rw [add_assoc, ← hZf]; abel⟩
  have hz2 : z2 = 1 / 2 := by
    have h := hZp
    rw [show Z - E = (z1 - 1) • u + (z2 - 1 / 2) • v by rw [hZe, hEe]; module,
      show Γ - B = (0 : ℝ) • u + (-1 : ℝ) • v by rw [hΓe, hBe]; module, Hb.inn2 huv] at h
    have h' : (z2 - 1 / 2) * ‖v‖ ^ 2 = 0 := by linear_combination -h
    have := (mul_eq_zero.1 h').resolve_right (pow_pos hb 2).ne'
    linarith
  have hZd2 : (-(z1 - 1)) ^ 2 * ‖u‖ ^ 2 + (-(1 / 2 : ℝ)) ^ 2 * ‖v‖ ^ 2 =
      (-(1 / 2 : ℝ)) ^ 2 * ‖u‖ ^ 2 + (0 : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    rw [← Hb.n2 huv, ← Hb.n2 huv,
      show (-(z1 - 1)) • u + (-(1 / 2 : ℝ)) • v = Γ - Z by rw [hΓe, hZe, hz2]; module,
      show (-(1 / 2 : ℝ)) • u + (0 : ℝ) • v = A - Δ by rw [hAe, hΔe]; module,
      ← dist_eq_norm, ← dist_eq_norm, hZd]
  -- the neusis: `ΓK = k · ΑΛ` with `k ^ 3 · ΑΛ ^ 2 = ΛΓ ^ 2`
  obtain ⟨k, hk, hk3⟩ : ∃ k : ℝ, 0 < k ∧ k ^ 3 * ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
    refine ⟨(‖u‖ ^ 2 / ‖v‖ ^ 2) ^ (((3 : ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
    rw [Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]
    field_simp
  obtain ⟨K, hKe⟩ : ∃ K : Pt, K = Λ + u + (-k) • v := ⟨_, rfl⟩
  obtain ⟨ν, hν_def⟩ : ∃ ν : ℝ, ν = 2 / (k + 2) := ⟨_, rfl⟩
  have hν : ν * (k + 2) = 2 := by rw [hν_def]; field_simp
  have hν0 : 0 < ν := by rw [hν_def]; positivity
  have hν1 : ν < 1 := by rw [hν_def, div_lt_one (by linarith)]; linarith
  obtain ⟨Θ, hΘe⟩ : ∃ Θ : Pt, Θ = Z + ν • (K - Z) := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = k⁻¹ := ⟨_, rfl⟩
  have hm : m * k = 1 := by rw [hm_def]; exact inv_mul_cancel₀ hk.ne'
  obtain ⟨M, hMe⟩ : ∃ M : Pt, M = A + (-m) • u := ⟨_, rfl⟩
  have hZK : Z ≠ K := by
    intro h
    have := Hb.cf2 huv hu hv (Hb.sub_eq (Λ := Λ) h (p := z1 • u + (1 / 2 : ℝ) • v)
      (q := (1 : ℝ) • u + (-k) • v) (by rw [hZe, hz2]; module) (by rw [hKe]; module))
    linarith [this.2]
  have hBK : B ≠ K := by
    intro h
    have := Hb.cf2 huv hu hv (Hb.sub_eq (Λ := Λ) h (p := (1 : ℝ) • u + (1 : ℝ) • v)
      (q := (1 : ℝ) • u + (-k) • v) (by rw [hBe]; module) (by rw [hKe]; module))
    linarith [this.2]
  have hsZK : Sbtw ℝ Z Θ K := by
    have e : Θ = AffineMap.lineMap Z K ν := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hΘe]; abel
    rw [e]; exact sbtw_lineMap_iff.2 ⟨hZK, hν0, hν1⟩
  have hsBK : Sbtw ℝ B Γ K := by
    have e1 : (1 / (1 + k)) • (K - B) = -v := by
      rw [show K - B = (-(1 + k)) • v by rw [hKe, hBe]; module, smul_smul,
        show 1 / (1 + k) * (-(1 + k)) = -1 by field_simp, neg_one_smul]
    have e : Γ = AffineMap.lineMap B K (1 / (1 + k)) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, e1, hBe, hΓe]; abel
    rw [e]
    exact sbtw_lineMap_iff.2 ⟨hBK, by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hσ : Θ - Γ = (ν - 1) • (H - Z) := by
    calc Θ - Γ = (z1 + ν * (1 - z1) - 1) • u + (1 / 2 + ν * (-k - 1 / 2)) • v := by
          rw [hΘe, hZe, hKe, hz2, hΓe]; module
      _ = ((ν - 1) * (1 - z1)) • u + ((ν - 1) * (3 / 2)) • v := by
          rw [show z1 + ν * (1 - z1) - 1 = (ν - 1) * (1 - z1) by ring,
            show (1 / 2 : ℝ) + ν * (-k - 1 / 2) = (ν - 1) * (3 / 2) by linear_combination -hν]
      _ = (ν - 1) • (H - Z) := by rw [hHe, hZe, hz2]; module
  have dAΔ : dist A Δ = ‖u‖ / 2 := by
    rw [dist_eq_norm, show A - Δ = (-(1 / 2 : ℝ)) • u by rw [hAe, hΔe]; module, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hΘK : dist Θ K = dist A Δ := by
    rw [dAΔ, dist_eq_norm]
    have hvec : Θ - K = ((1 - ν) * (z1 - 1)) • u + ((1 - ν) * (1 / 2 + k)) • v := by
      rw [hΘe, hZe, hKe, hz2]; module
    have hw : (1 - ν) * (k + 2) = k := by linear_combination -hν
    have key : (k + 2) ^ 2 * (((1 - ν) * (z1 - 1)) ^ 2 * ‖u‖ ^ 2 + ((1 - ν) * (1 / 2 + k)) ^ 2 * ‖v‖ ^ 2) =
        (k + 2) ^ 2 * ((‖u‖ / 2) ^ 2) := by
      linear_combination ((1 - ν) * (k + 2) + k) * ((z1 - 1) ^ 2 * ‖u‖ ^ 2 + (1 / 2 + k) ^ 2 * ‖v‖ ^ 2) * hw
        + k ^ 2 * hZd2 + (k + 1) * hk3
    have hsq : ‖Θ - K‖ ^ 2 = (‖u‖ / 2) ^ 2 := by
      rw [hvec, Hb.n2 huv]; exact mul_left_cancel₀ (by positivity) key
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hΘl : Θ ∈ line[ℝ, Z, K] := Hb.memL.2 ⟨ν, hΘe⟩
  have hM1 : M ∈ line[ℝ, K, Λ] := by
    refine Hb.memL.2 ⟨1 + m, ?_⟩
    calc M = (-m) • u + (1 : ℝ) • v + Λ := by rw [hMe, hAe]; module
      _ = (-m) • u + (-k + (1 + m) * k) • v + Λ := by
          rw [show (-k + (1 + m) * k) = (1 : ℝ) by linear_combination hm]
      _ = K + (1 + m) • (Λ - K) := by rw [hKe]; module
  have hM2 : M ∈ line[ℝ, A, B] := Hb.memL.2 ⟨-m, by rw [hMe, hBe, hAe]; module⟩
  obtain ⟨p1, p2⟩ := c33_config A B Γ Λ Δ E H Z Θ K M hΛΓ hΛA huv0 hB hΔ hE hH1 hH2 hZp hZE hZd
    ⟨ν - 1, hσ⟩ hΘl hsBK hΘK hM1 hM2
  exact ⟨Θ, K, M, ⟨ν - 1, hσ⟩, hsZK, hsBK, hΘK, hM1, hM2, p1, p2⟩

/-- `nicomedes-on-conchoid-lines-iv-29-cube-ratio` (Pappus, *Coll.* IV.30): "how, given a cube, to find another cube
in the given ratio. Let the given ratio be that of the straight line Α to Β, and let two mean proportionals Γ, Δ in
continued proportion be taken between Α and Β; then as Α is to Β, so is the cube on Α to the cube on Γ." -/
def c34 : Prop :=
  ∀ A B C D : ℝ, 0 < A → 0 < B → 0 < C → 0 < D → A / C = C / D → C / D = D / B → A / B = A ^ 3 / C ^ 3

theorem c34_true : c34 := by
  intro A B C D hA hB hC hD h1 h2
  rw [div_eq_div_iff hC.ne' hD.ne'] at h1
  rw [div_eq_div_iff hD.ne' hB.ne'] at h2
  have key : A * C ^ 3 = A ^ 3 * B := by
    have h3 : C * (A * C ^ 3 - A ^ 3 * B) = 0 := by
      linear_combination (-(A * (C ^ 2 + A * D))) * h1 + (-(A ^ 3)) * h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hC.ne'
    · linarith
  rw [div_eq_div_iff hB.ne' (by positivity)]
  exact key

/- `nicomedes-on-conchoid-lines-iv-30-quadratrix-use` (Pappus, *Coll.* IV.30): "For the squaring of the circle a
line was taken up by Dinostratus and Nicomedes and some other later men ... which seems useful for finding a square
equal to the given circle." Not statable: a report of who used the curve, with a hedged ("seems") usefulness. -/

/-- `nicomedes-on-conchoid-lines-iv-30-quadratrix-generation` (Pappus, *Coll.* IV.30): "Let a square ΑΒΓΔ be set out
and the arc ΒΕΔ described about the centre Α; let ΑΒ move so that Α stays fixed and Β is carried along the arc ΒΕΔ,
while ΒΓ, remaining always parallel to ΑΔ, follows the point Β carried along ΒΑ, and in equal time ΑΒ moving
uniformly traverses the angle ΒΑΔ ... and ΒΓ passes along ΒΑ. It will happen that both ΑΒ and ΒΓ fit onto ΑΔ
together. In such a motion the straight lines ΒΓ, ΒΑ will cut one another in their course at a point always
changing place with them, by which is described, in the space between the straight lines ΒΑΔ and the arc ΒΕΔ, a
line concave toward the same side, such as ΒΖΗ." Stated: (a) at the end both lines coincide with `AΔ`; (b) at each
earlier time they meet in exactly one point; (c) these points lie within the quadrant `BAΔ` of the circle;
(d) the curve is concave toward one side: for three times `τ₁ < τ < τ₂` the middle point lies on the other side of
the chord from `A`. -/
def c36 : Prop :=
  ∀ (A B Γ Δ : Pt), A ≠ B → inner ℝ (B - A) (Δ - A) = 0 → dist A B = dist A Δ → Γ = B + (Δ - A) →
    let θ : ℝ → ℝ := fun τ => π / 2 * (1 - τ)
    let rot : ℝ → Set Pt := fun τ =>
      {P | ∃ ρ : ℝ, P = A + ρ • (Real.cos (θ τ) • (Δ - A) + Real.sin (θ τ) • (B - A))}
    let mov : ℝ → Set Pt := fun τ => {P | ∃ x : ℝ, P = A + (1 - τ) • (B - A) + x • (Δ - A)}
    (rot 1 = (line[ℝ, A, Δ] : Set Pt) ∧ mov 1 = (line[ℝ, A, Δ] : Set Pt)) ∧
    (∀ τ, 0 ≤ τ → τ < 1 → ∃! Z, Z ∈ rot τ ∧ Z ∈ mov τ) ∧
    (∀ τ Z, 0 ≤ τ → τ < 1 → Z ∈ rot τ → Z ∈ mov τ →
      0 ≤ inner ℝ (Z - A) (Δ - A) ∧ 0 ≤ inner ℝ (Z - A) (B - A) ∧ dist A Z ≤ dist A B) ∧
    (∀ τ₁ τ τ₂ Z₁ Z Z₂, 0 ≤ τ₁ → τ₁ < τ → τ < τ₂ → τ₂ < 1 →
      Z₁ ∈ rot τ₁ → Z₁ ∈ mov τ₁ → Z ∈ rot τ → Z ∈ mov τ → Z₂ ∈ rot τ₂ → Z₂ ∈ mov τ₂ →
      (line[ℝ, Z₁, Z₂]).SOppSide A Z)

/-- `nicomedes-on-conchoid-lines-iv-30-quadratrix-symptom` (Pappus, *Coll.* IV.30): "Its principal property is this:
whatever line is drawn to the arc, as ΑΖΕ, the whole arc will be to ΕΔ as the straight line ΒΑ is to ΖΘ; for this
is clear from the generation of the line." Stated: `Z` the quadratrix point at time `τ ∈ [0, 1)`, `E` (`Ep`) on the
arc on the ray `AZ`, `Θ` the foot of the perpendicular from `Z` to `AΔ`: arc `BEΔ` : arc `EΔ` = `BA : ZΘ`. -/
def c37 : Prop :=
  ∀ (A B Γ Δ : Pt), A ≠ B → inner ℝ (B - A) (Δ - A) = 0 → dist A B = dist A Δ → Γ = B + (Δ - A) →
    ∀ τ : ℝ, 0 ≤ τ → τ < 1 → ∀ Z : Pt,
      (∃ ρ : ℝ, Z = A + ρ • (Real.cos (π / 2 * (1 - τ)) • (Δ - A) + Real.sin (π / 2 * (1 - τ)) • (B - A))) →
      (∃ x : ℝ, Z = A + (1 - τ) • (B - A) + x • (Δ - A)) →
      ∀ Ep : Pt, dist A Ep = dist A B → (∃ μ : ℝ, 0 < μ ∧ Ep - A = μ • (Z - A)) →
      ∀ Θ ∈ line[ℝ, A, Δ], inner ℝ (Z - Θ) (Δ - A) = 0 →
        (dist A B * (π / 2)) / (dist A B * ∠ Ep A Δ) = dist B A / dist Z Θ

theorem c37_true : c37 := by
  intro A B Γ Δ hAB hvu hL _ τ hτ0 hτ1 Z ⟨ρr, hZ1⟩ ⟨x, hZ2⟩ Ep _ ⟨μ, hμ, hEp⟩ Θ hΘ hΘp
  have hvu' : inner ℝ (Δ - A) (B - A) = 0 := by rw [real_inner_comm]; exact hvu
  have hLv : ‖B - A‖ = ‖Δ - A‖ := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev, norm_sub_rev A Δ] at hL; exact hL
  have hL0 : 0 < ‖Δ - A‖ := by rw [← hLv]; exact norm_pos_iff.2 (sub_ne_zero.2 hAB.symm)
  have hθ0 : 0 < π / 2 * (1 - τ) := by have := pi_pos; nlinarith
  have hθ1 : π / 2 * (1 - τ) ≤ π / 2 := by have := pi_pos; nlinarith
  have hsin : 0 < Real.sin (π / 2 * (1 - τ)) := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have e : ρr • (Real.cos (π / 2 * (1 - τ)) • (Δ - A) + Real.sin (π / 2 * (1 - τ)) • (B - A)) =
      (1 - τ) • (B - A) + x • (Δ - A) := by
    have := hZ1.symm.trans hZ2
    rw [add_assoc] at this
    exact add_left_cancel this
  have e1 := congrArg (fun w => inner ℝ w (B - A)) e
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hvu'] at e1
  have hs : ρr * Real.sin (π / 2 * (1 - τ)) = 1 - τ := by
    have h' : (ρr * Real.sin (π / 2 * (1 - τ)) - (1 - τ)) * ‖B - A‖ ^ 2 = 0 := by
      linear_combination e1
    have := (mul_eq_zero.1 h').resolve_right (by rw [hLv]; positivity)
    linarith
  have hρr : 0 < ρr := by
    by_contra hc; push_neg at hc; nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hsin.le]
  -- the angle
  set c := Real.cos (π / 2 * (1 - τ)) with hc
  set s := Real.sin (π / 2 * (1 - τ)) with hs'
  have hZA : Z - A = ρr • (c • (Δ - A) + s • (B - A)) := by rw [hZ1]; abel
  have hw2 : ‖c • (Δ - A) + s • (B - A)‖ ^ 2 = ‖Δ - A‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hvu', hLv,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    linear_combination ‖Δ - A‖ ^ 2 * Real.cos_sq_add_sin_sq (π / 2 * (1 - τ))
  have hwn : ‖c • (Δ - A) + s • (B - A)‖ = ‖Δ - A‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (c • (Δ - A) + s • (B - A))), hw2, Real.sqrt_sq (norm_nonneg _)]
  have hin : inner ℝ (c • (Δ - A) + s • (B - A)) (Δ - A) = c * ‖Δ - A‖ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm, hvu']; ring
  have hang : ∠ Ep A Δ = π / 2 * (1 - τ) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hEp, hZA, smul_smul,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (mul_pos hμ hρr), InnerProductGeometry.angle, hin, hwn,
      pow_two, mul_div_assoc, div_self (mul_ne_zero hL0.ne' hL0.ne'), mul_one, hc,
      Real.arccos_cos hθ0.le (by linarith [pi_pos])]
  -- the perpendicular ZΘ
  obtain ⟨σ, rfl⟩ := Hb.memL.1 hΘ
  have hZΘ : Z - (A + σ • (Δ - A)) = (x - σ) • (Δ - A) + (1 - τ) • (B - A) := by rw [hZ2]; module
  have hσ : x - σ = 0 := by
    have h := hΘp
    rw [hZΘ, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hvu,
      mul_zero, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (by positivity)
  have hdZ : dist Z (A + σ • (Δ - A)) = (1 - τ) * ‖Δ - A‖ := by
    rw [dist_eq_norm, hZΘ, hσ, zero_smul, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hLv]
  have hAB' : dist A B = ‖Δ - A‖ := by rw [dist_eq_norm, norm_sub_rev, hLv]
  have hBA' : dist B A = ‖Δ - A‖ := by rw [dist_eq_norm, hLv]
  rw [hang, hdZ, hAB', hBA']
  have h1τ : 0 < 1 - τ := by linarith
  have hpi : 0 < π := pi_pos
  field_simp

/-! ### Apollonius' arithmetic of large numbers (Pappus II) -/

/-- `apollonius-arithmetical-work-on-large-numbers-p15` (Pappus II.2, prop. 15): "Let there be any numbers whatever
B, each less than a thousand and measured by a hundred, and let it be required to state their product without
multiplying the numbers. ... let twice their count first be measured by four, ... the bases ... the product through
the bases be E, that is 120 units. It is shown by lines that the product through the B is 120 double myriads,
since the product through the B is equal to the product through the hundreds times the product of the bases, that
is one double myriad times the 120 units." Stated with `K` the quotient of twice the count by four. -/
def c38 : Prop :=
  ∀ (n : ℕ) (b : Fin n → ℕ), (∀ i, 1 ≤ b i ∧ b i ≤ 9) → ∀ K : ℕ, 2 * n = 4 * K →
    (∏ i, 100 * b i) = (∏ _i : Fin n, (100 : ℕ)) * ∏ i, b i ∧
    (∏ _i : Fin n, (100 : ℕ)) = 10000 ^ K ∧
    (∏ i, 100 * b i) = 10000 ^ K * ∏ i, b i ∧
    ((∏ i, b i) = 120 → K = 2 → (∏ i, 100 * b i) = 120 * 10000 ^ 2)

theorem c38_true : c38 := by
  intro n b _ K hK
  obtain rfl : n = 2 * K := by omega
  have hp : (∏ i, 100 * b i) = 100 ^ (2 * K) * ∏ i, b i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc : (∏ _i : Fin (2 * K), (100 : ℕ)) = 100 ^ (2 * K) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e : (100 : ℕ) ^ (2 * K) = 10000 ^ K := by rw [pow_mul]; norm_num
  refine ⟨by rw [hp, hc], by rw [hc, e], by rw [hp, e], fun h120 hK2 => ?_⟩
  subst hK2
  rw [hp, e, h120, mul_comm]

/-- `apollonius-arithmetical-work-on-large-numbers-p15b` (Pappus II.3): "But let twice the count of the B not be
measured by four; measured, then, it will leave two of necessity (for this was shown before), so that ... the count
of the hundreds measured by two will leave one hundred. The product through the hundreds will then be 100 myriads of
the order named by Ζ, that is double, so that ... the product through the B is 100 myriads of the order Ζ times
Ε, the 120 units: they make 12000 double myriads." -/
def c39 : Prop :=
  (∀ n : ℕ, ¬ 4 ∣ 2 * n → 2 * n % 4 = 2) ∧
  ∀ (n : ℕ) (b : Fin n → ℕ), (∀ i, 1 ≤ b i ∧ b i ≤ 9) → ∀ Z : ℕ, 2 * n = 4 * Z + 2 →
    n % 2 = 1 ∧ (∏ _i : Fin n, (100 : ℕ)) = 100 * 10000 ^ Z ∧
    (∏ i, 100 * b i) = 10000 ^ Z * (100 * ∏ i, b i) ∧
    ((∏ i, b i) = 120 → Z = 2 → (∏ i, 100 * b i) = 12000 * 10000 ^ 2)

theorem c39_true : c39 := by
  refine ⟨fun n h => by omega, ?_⟩
  intro n b _ Z hZ
  obtain rfl : n = 2 * Z + 1 := by omega
  have hp : (∏ i, 100 * b i) = 100 ^ (2 * Z + 1) * ∏ i, b i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc : (∏ _i : Fin (2 * Z + 1), (100 : ℕ)) = 100 ^ (2 * Z + 1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e : (100 : ℕ) ^ (2 * Z + 1) = 100 * 10000 ^ Z := by rw [pow_succ, pow_mul]; ring
  refine ⟨by omega, by rw [hc, e], by rw [hp, e]; ring, fun h120 hZ2 => ?_⟩
  subst hZ2
  rw [hp, e, h120] <;> norm_num

/-- `apollonius-arithmetical-work-on-large-numbers-p17b` (Pappus II.6): "But let the count of the Α [tens-numbers],
taking in addition twice the count of the Β [hundreds-numbers], measured by four leave first one. Apollonius
concludes that the product of the numbers Α Β is as many myriads of the order named by Ζ as the tenfold of Ε; if
the said count measured by four leaves two, as many as the hundredfold of Ε; when three are left, as many as the
thousandfold of Ε." (`Ε` the product of all the bases.) -/
def c40 : Prop :=
  ∀ (m n : ℕ) (a : Fin m → ℕ) (b : Fin n → ℕ), (∀ i, 1 ≤ a i ∧ a i ≤ 9) → (∀ j, 1 ≤ b j ∧ b j ≤ 9) →
    ∀ Z r : ℕ, m + 2 * n = 4 * Z + r → (r = 1 ∨ r = 2 ∨ r = 3) →
      (∏ i, 10 * a i) * (∏ j, 100 * b j) = 10000 ^ Z * (10 ^ r * ((∏ i, a i) * ∏ j, b j))

theorem c40_true : c40 := by
  intro m n a b _ _ Z r h _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have e : (10 : ℕ) ^ m * 100 ^ n = 10000 ^ Z * 10 ^ r := by
    rw [show (100 : ℕ) = 10 ^ 2 by norm_num, show (10000 : ℕ) = 10 ^ 4 by norm_num, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add, h]
  calc (10 ^ m * ∏ i, a i) * (100 ^ n * ∏ j, b j) = (10 ^ m * 100 ^ n) * ((∏ i, a i) * ∏ j, b j) := by ring
    _ = _ := by rw [e]; ring

/-- `apollonius-arithmetical-work-on-large-numbers-p21b` (Pappus II.11): "But let the count of the Α Β Γ Δ Ε
[more than three tens-numbers] not be measured by four; measured, it will leave 1 or 2 or 3. If it leaves one, the
product of the Α ... Ζ Η Θ [the units] will be of myriads of the order named by Ο as many as the product of the
Κ Λ Μ Ν Ξ [the bases] times the product of the Ζ Η Θ taken ten times; if it leaves two, a hundred times; if three,
a thousand times ... the linear proof is clear from the element." -/
def c41 : Prop :=
  ∀ (m l : ℕ) (a : Fin m → ℕ) (u : Fin l → ℕ), 3 < m → 1 ≤ l →
    (∀ i, 1 ≤ a i ∧ a i ≤ 9) → (∀ j, 1 ≤ u j ∧ u j ≤ 9) →
    ∀ O r : ℕ, m = 4 * O + r → (r = 1 ∨ r = 2 ∨ r = 3) →
      (∏ i, 10 * a i) * (∏ j, u j) = 10000 ^ O * (10 ^ r * ((∏ i, a i) * ∏ j, u j))

theorem c41_true : c41 := by
  intro m l a u _ _ _ _ O r h _
  have e : (10 : ℕ) ^ m = 10000 ^ O * 10 ^ r := by rw [h, pow_add, pow_mul]; norm_num
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, e]
  ring

/-- `apollonius-arithmetical-work-on-large-numbers-p25` (Pappus II.15, theorem 26): "Let there be two or more
numbers Α Β, each less than a thousand and measured by a hundred, and other numbers, however many, Γ Δ Ε, each less
than a hundred and measured by ten, and again other numbers, however many, Ζ Η Θ, each less than ten; ... let the
bases of Α Β Γ Δ Ε be Λ Μ Ν Ξ Ο. Twice the count of Α Β with the simple count of Γ Δ Ε is either measured by four or
not. Let it first be measured by four according to Κ ... the product of the [hundreds and tens] Π Ρ Σ Τ Υ times the
product of Λ Μ Ν Ξ Ο is equal to the product of Α Β Γ Δ Ε. Let the product of Λ Μ Ν Ξ Ο Ζ Η Θ be taken and be Φ:
[I say] that the product of Α Β Γ Δ Ε Ζ Η Θ is as many myriads of the order named by Κ as there are units in Φ." -/
def c42 : Prop :=
  ∀ (n m l : ℕ) (b : Fin n → ℕ) (a : Fin m → ℕ) (u : Fin l → ℕ), 2 ≤ n → 1 ≤ m → 1 ≤ l →
    (∀ i, 1 ≤ b i ∧ b i ≤ 9) → (∀ i, 1 ≤ a i ∧ a i ≤ 9) → (∀ j, 1 ≤ u j ∧ u j ≤ 9) →
    ∀ K : ℕ, 2 * n + m = 4 * K →
      (∏ _i : Fin n, (100 : ℕ)) * (∏ _i : Fin m, (10 : ℕ)) * ((∏ i, b i) * ∏ i, a i) =
          (∏ i, 100 * b i) * ∏ i, 10 * a i ∧
      (∏ i, 100 * b i) * (∏ i, 10 * a i) * (∏ j, u j) = 10000 ^ K * ((∏ i, b i) * (∏ i, a i) * ∏ j, u j)

theorem c42_true : c42 := by
  intro n m l b a u _ _ _ _ _ _ K hK
  have hb : (∏ i, 100 * b i) = 100 ^ n * ∏ i, b i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have ha : (∏ i, 10 * a i) = 10 ^ m * ∏ i, a i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have c1 : (∏ _i : Fin n, (100 : ℕ)) = 100 ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have c2 : (∏ _i : Fin m, (10 : ℕ)) = 10 ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e : (100 : ℕ) ^ n * 10 ^ m = 10000 ^ K := by
    rw [show (100 : ℕ) = 10 ^ 2 by norm_num, show (10000 : ℕ) = 10 ^ 4 by norm_num, ← pow_mul, ← pow_mul,
      ← pow_add, hK]
  refine ⟨by rw [hb, ha, c1, c2]; ring, ?_⟩
  calc (∏ i, 100 * b i) * (∏ i, 10 * a i) * (∏ j, u j)
      = (100 ^ n * 10 ^ m) * ((∏ i, b i) * (∏ i, a i) * ∏ j, u j) := by rw [hb, ha]; ring
    _ = _ := by rw [e]

/-- `apollonius-arithmetical-work-on-large-numbers-p25b` (Pappus II.16): "If twice the count of Α Β with the count
of Γ Δ Ε is not measured by four, measured according to Κ it will leave one or two or three. If it leaves one, the
product of Π Ρ Σ Τ Υ is ten myriads of the order named by Κ; if two, a hundred myriads of order Κ; if three, a
thousand myriads of order Κ. And it is clear from what has been written that the product of Α Β Γ Δ Ε Ζ Η Θ is as
many myriads of order Κ as the tenfold of Φ, or the hundredfold of Φ, or the thousandfold of Φ." -/
def c43 : Prop :=
  ∀ (n m l : ℕ) (b : Fin n → ℕ) (a : Fin m → ℕ) (u : Fin l → ℕ), 2 ≤ n → 1 ≤ m → 1 ≤ l →
    (∀ i, 1 ≤ b i ∧ b i ≤ 9) → (∀ i, 1 ≤ a i ∧ a i ≤ 9) → (∀ j, 1 ≤ u j ∧ u j ≤ 9) →
    ∀ K r : ℕ, 2 * n + m = 4 * K + r → (r = 1 ∨ r = 2 ∨ r = 3) →
      (∏ _i : Fin n, (100 : ℕ)) * (∏ _i : Fin m, (10 : ℕ)) = 10000 ^ K * 10 ^ r ∧
      (∏ i, 100 * b i) * (∏ i, 10 * a i) * (∏ j, u j) =
        10000 ^ K * (10 ^ r * ((∏ i, b i) * (∏ i, a i) * ∏ j, u j))

theorem c43_true : c43 := by
  intro n m l b a u _ _ _ _ _ _ K r hK _
  have hb : (∏ i, 100 * b i) = 100 ^ n * ∏ i, b i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have ha : (∏ i, 10 * a i) = 10 ^ m * ∏ i, a i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have c1 : (∏ _i : Fin n, (100 : ℕ)) = 100 ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have c2 : (∏ _i : Fin m, (10 : ℕ)) = 10 ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e : (100 : ℕ) ^ n * 10 ^ m = 10000 ^ K * 10 ^ r := by
    rw [show (100 : ℕ) = 10 ^ 2 by norm_num, show (10000 : ℕ) = 10 ^ 4 by norm_num, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add, hK]
  refine ⟨by rw [c1, c2, e], ?_⟩
  calc (∏ i, 100 * b i) * (∏ i, 10 * a i) * (∏ j, u j)
      = (100 ^ n * 10 ^ m) * ((∏ i, b i) * (∏ i, a i) * ∏ j, u j) := by rw [hb, ha]; ring
    _ = _ := by rw [e]; ring

/-- `apollonius-arithmetical-work-on-large-numbers-v-rule` (Pappus II.17): "This theorem having been established,
it is clear how to multiply the given verse and to state the number produced by multiplying the first number,
which the first of the letters has taken, by the second number, which the second of the letters has taken, and the
product by the third number, which the third letter has taken, and so on in order until the verse is gone
through." Stated: for every verse (list of letters `d · 10 ^ e`), the number obtained by multiplying the letters'
numbers in order is, by theorem 26, as many myriads of order `K` as `10 ^ r` times the product of the bases, where
`Σ e = 4K + r`, `r < 4`. -/
def c44 : Prop :=
  ∀ L : List (ℕ × ℕ), (∀ p ∈ L, 1 ≤ p.1 ∧ p.1 ≤ 9 ∧ p.2 ≤ 2) →
    ∀ K r : ℕ, (L.map Prod.snd).sum = 4 * K + r → r < 4 →
      (L.map fun p => p.1 * 10 ^ p.2).foldl (· * ·) 1 = 10000 ^ K * (10 ^ r * (L.map Prod.fst).prod)

theorem c44_true : c44 := by
  intro L _ K r h _
  rw [Hb.foldl_mul, one_mul, Hb.prod_letters, h, pow_add, pow_mul]
  ring

/-- `apollonius-arithmetical-work-on-large-numbers-v-orders` (Pappus II.21): "for nine-fold myriads multiplied by
four-fold make thirteen-fold, multiplied by three-fold make twelve-fold, and likewise multiplied by double become
eleven-fold; for all these have been shown before." -/
def c45 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    (a * 10000 ^ 9) * (b * 10000 ^ 4) = a * b * 10000 ^ 13 ∧
    (a * 10000 ^ 9) * (b * 10000 ^ 3) = a * b * 10000 ^ 12 ∧
    (a * 10000 ^ 9) * (b * 10000 ^ 2) = a * b * 10000 ^ 11

theorem c45_true : c45 := fun a b _ _ => ⟨by ring, by ring, by ring⟩

/-! ### Apollonius, *Comparison of the dodecahedron and the icosahedron* (Hypsicles, [Eucl.] XIV) -/

/-- `apollonius-comparison-of-dodecahedron-and-icosahedron-fr29a` (Hypsicles, [Eucl.] XIV p. 6): "The same circle
circumscribes both the pentagon of the dodecahedron and the triangle of the icosahedron inscribed in the same
sphere. This is written by Aristaeus ... and by Apollonius in the second edition of his comparison." Stated: the
circumscribed circles of the faces have equal radii. -/
def c46 : Prop :=
  ∀ (K₁ K₂ : Set Hb.E3) (s₁ s₂ : ℝ) (O : Hb.E3) (R : ℝ), Hb.Dodeca K₁ s₁ → Hb.Icosa K₂ s₂ →
    Hb.InSphere K₁ O R → Hb.InSphere K₂ O R →
    s₁ / (2 * Real.sin (π / 5)) = s₂ / (2 * Real.sin (π / 3))

/-- `apollonius-comparison-of-dodecahedron-and-icosahedron-fr29b` (Hypsicles, [Eucl.] XIV p. 6): "[Apollonius
showed] that as the surface of the dodecahedron is to the surface of the icosahedron, so is the dodecahedron itself
to the icosahedron, because the perpendicular from the centre of the sphere to the pentagon of the dodecahedron and
to the triangle of the icosahedron is the same." -/
def c47 : Prop :=
  ∀ (K₁ K₂ : Set Hb.E3) (s₁ s₂ : ℝ) (O : Hb.E3) (R : ℝ), Hb.Dodeca K₁ s₁ → Hb.Icosa K₂ s₂ →
    Hb.InSphere K₁ O R → Hb.InSphere K₂ O R →
    (∀ F₁ F₂, Hb.IsFace K₁ F₁ → Hb.IsFace K₂ F₂ → Metric.infDist O F₁ = Metric.infDist O F₂) ∧
    (Measure.hausdorffMeasure 2 (frontier K₁)).toReal / (Measure.hausdorffMeasure 2 (frontier K₂)).toReal =
      (volume K₁).toReal / (volume K₂).toReal

/-! ### Apollonius, *Conics* I.1–2 -/

/-- `apollonius-conics-books-i-iv-i-1` (*Conics* I.1): "Straight lines drawn from the vertex of the conic surface to
points on the surface are in the surface." -/
def c48 : Prop :=
  ∀ (A c e₁ e₂ : Hb.E3) (r : ℝ), Hb.ConeData A c e₁ e₂ r →
    ∀ B ∈ Hb.surf A c e₁ e₂ r, segment ℝ A B ⊆ Hb.surf A c e₁ e₂ r

theorem c48_true : c48 := by
  rintro A c e₁ e₂ r - B ⟨x, y, t, hxy, rfl⟩ P ⟨a, b, -, -, hab, rfl⟩
  refine ⟨x, y, b * t, hxy, ?_⟩
  rw [show a = 1 - b by linarith]; module

/-- `apollonius-conics-books-i-iv-i-1c` (*Conics* I.1, corollary): "And it is clear that if a straight line is joined
from the vertex to some point among those inside the surface, it will fall inside the conic surface, and if it is
joined to some point outside, it will be outside the surface." -/
def c49 : Prop :=
  ∀ (A c e₁ e₂ : Hb.E3) (r : ℝ), Hb.ConeData A c e₁ e₂ r →
    (∀ X ∈ Hb.inside A c e₁ e₂ r, ∀ P ∈ segment ℝ A X, P ≠ A → P ∈ Hb.inside A c e₁ e₂ r) ∧
    (∀ X ∈ Hb.outside A c e₁ e₂ r, ∀ P ∈ segment ℝ A X, P ≠ A → P ∈ Hb.outside A c e₁ e₂ r)

theorem c49_true : c49 := by
  rintro A c e₁ e₂ r -
  constructor
  · rintro X ⟨x, y, t, hxy, ht, rfl⟩ P ⟨a, b, -, -, hab, rfl⟩ hPA
    have hb0 : b ≠ 0 := by
      rintro rfl; apply hPA; rw [show a = 1 by linarith]; module
    exact ⟨x, y, b * t, hxy, mul_ne_zero hb0 ht, by rw [show a = 1 - b by linarith]; module⟩
  · rintro X ⟨hXs, hXi⟩ P ⟨a, b, -, -, hab, rfl⟩ hPA
    have hb0 : b ≠ 0 := by
      rintro rfl; apply hPA; rw [show a = 1 by linarith]; module
    have hX : X = A + b⁻¹ • (a • A + b • X - A) := by
      rw [show a • A + b • X - A = b • (X - A) by rw [show a = 1 - b by linarith]; module, smul_smul,
        inv_mul_cancel₀ hb0, one_smul]
      abel
    constructor
    · rintro ⟨x, y, t, hxy, hP⟩
      exact hXs ⟨x, y, b⁻¹ * t, hxy, by rw [hX, hP]; module⟩
    · rintro ⟨x, y, t, hxy, ht, hP⟩
      exact hXi ⟨x, y, b⁻¹ * t, hxy, mul_ne_zero (inv_ne_zero hb0) ht, by rw [hX, hP]; module⟩

/-- `apollonius-conics-books-i-iv-i-2` (*Conics* I.2): "If on either of the vertically opposite surfaces two points
are taken, and the straight line joining the points does not verge to the vertex, it will fall inside the surface,
and the straight line in a straight line with it outside." Stated: `D ≠ E` on the same one of the two surfaces
(`t₁ t₂ > 0`), `A` not on the line `DE`; the points strictly between `D` and `E` are inside, the points of the line
beyond `D` or beyond `E` are outside. -/
def c50 : Prop :=
  ∀ (A c e₁ e₂ : Hb.E3) (r : ℝ), Hb.ConeData A c e₁ e₂ r →
    ∀ (x₁ y₁ t₁ x₂ y₂ t₂ : ℝ) (D E : Hb.E3), x₁ ^ 2 + y₁ ^ 2 = r ^ 2 → x₂ ^ 2 + y₂ ^ 2 = r ^ 2 →
      0 < t₁ * t₂ → D = A + t₁ • (c + x₁ • e₁ + y₁ • e₂ - A) → E = A + t₂ • (c + x₂ • e₁ + y₂ • e₂ - A) →
      D ≠ E → A ∉ line[ℝ, D, E] →
      (∀ s : ℝ, 0 < s → s < 1 → AffineMap.lineMap D E s ∈ Hb.inside A c e₁ e₂ r) ∧
      (∀ s : ℝ, s < 0 ∨ 1 < s → AffineMap.lineMap D E s ∈ Hb.outside A c e₁ e₂ r)

theorem c50_true : c50 := by
  intro A c e₁ e₂ r hC x₁ y₁ t₁ x₂ y₂ t₂ D E h1 h2 ht hD hE hDE hA
  have hX : ∀ s : ℝ, AffineMap.lineMap D E s - A =
      ((1 - s) * t₁ + s * t₂) • (c - A) + ((1 - s) * t₁ * x₁ + s * t₂ * x₂) • e₁ +
        ((1 - s) * t₁ * y₁ + s * t₂ * y₂) • e₂ := by
    intro s; rw [AffineMap.lineMap_apply, hD, hE, vsub_eq_sub, vadd_eq_add]; module
  have hd : 0 < (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
    by_contra hneg
    push_neg at hneg
    have hx : x₁ = x₂ := by nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (y₁ - y₂)]
    have hy : y₁ = y₂ := by nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (y₁ - y₂)]
    subst hx hy
    have htt : t₁ - t₂ ≠ 0 := by
      intro h; apply hDE; rw [hD, hE, show t₁ = t₂ by linarith]
    apply hA
    refine Hb.memL.2 ⟨t₁ / (t₁ - t₂), ?_⟩
    rw [hD, hE]
    have hμ : t₁ / (t₁ - t₂) * (t₂ - t₁) = -t₁ := by rw [div_mul_eq_mul_div, div_eq_iff htt]; ring
    calc A = A + (t₁ + t₁ / (t₁ - t₂) * (t₂ - t₁)) • (c + x₁ • e₁ + y₁ • e₂ - A) := by
          rw [hμ, add_neg_cancel, zero_smul, add_zero]
      _ = _ := by module
  refine ⟨fun s hs0 hs1 => ?_, fun s hs => ?_⟩
  · have hαβ : 0 < ((1 - s) * t₁) * (s * t₂) := by
      have : ((1 - s) * t₁) * (s * t₂) = ((1 - s) * s) * (t₁ * t₂) := by ring
      rw [this]; exact mul_pos (mul_pos (by linarith) hs0) ht
    have hT : (1 - s) * t₁ + s * t₂ ≠ 0 := by
      intro h0
      have hβ : s * t₂ = -((1 - s) * t₁) := by linarith
      rw [hβ] at hαβ; nlinarith [sq_nonneg ((1 - s) * t₁)]
    have hT2 : 0 < ((1 - s) * t₁ + s * t₂) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hT))
    refine ⟨((1 - s) * t₁ * x₁ + s * t₂ * x₂) / ((1 - s) * t₁ + s * t₂),
      ((1 - s) * t₁ * y₁ + s * t₂ * y₂) / ((1 - s) * t₁ + s * t₂), (1 - s) * t₁ + s * t₂, ?_, hT, ?_⟩
    · rw [div_pow, div_pow, ← add_div, div_lt_iff₀ hT2]
      have key := Hb.ident ((1 - s) * t₁) (s * t₂) x₁ y₁ x₂ y₂ r h1 h2
      nlinarith [mul_pos hαβ hd]
    · have hx' : ((1 - s) * t₁ + s * t₂) * (((1 - s) * t₁ * x₁ + s * t₂ * x₂) / ((1 - s) * t₁ + s * t₂)) =
          (1 - s) * t₁ * x₁ + s * t₂ * x₂ := by field_simp
      have hy' : ((1 - s) * t₁ + s * t₂) * (((1 - s) * t₁ * y₁ + s * t₂ * y₂) / ((1 - s) * t₁ + s * t₂)) =
          (1 - s) * t₁ * y₁ + s * t₂ * y₂ := by field_simp
      calc AffineMap.lineMap D E s = A + (AffineMap.lineMap D E s - A) := by abel
        _ = A + (((1 - s) * t₁ + s * t₂) • (c - A) +
              (((1 - s) * t₁ + s * t₂) * (((1 - s) * t₁ * x₁ + s * t₂ * x₂) / ((1 - s) * t₁ + s * t₂))) • e₁ +
              (((1 - s) * t₁ + s * t₂) * (((1 - s) * t₁ * y₁ + s * t₂ * y₂) / ((1 - s) * t₁ + s * t₂))) • e₂) := by
            rw [hX s, hx', hy']
        _ = _ := by module
  · have hαβ : ((1 - s) * t₁) * (s * t₂) < 0 := by
      have : ((1 - s) * t₁) * (s * t₂) = ((1 - s) * s) * (t₁ * t₂) := by ring
      rw [this]
      apply mul_neg_of_neg_of_pos _ ht
      rcases hs with hs | hs <;> nlinarith
    have gen : ∀ x y t : ℝ, x ^ 2 + y ^ 2 ≤ r ^ 2 →
        AffineMap.lineMap D E s = A + t • (c + x • e₁ + y • e₂ - A) → False := by
      intro x y t hxy hP
      have hv : ((1 - s) * t₁ + s * t₂) • (c - A) + ((1 - s) * t₁ * x₁ + s * t₂ * x₂) • e₁ +
          ((1 - s) * t₁ * y₁ + s * t₂ * y₂) • e₂ = t • (c - A) + (t * x) • e₁ + (t * y) • e₂ := by
        rw [← hX s, hP]; module
      obtain ⟨hT, hN1, hN2⟩ := Hb.coef hC hv
      have key := Hb.ident ((1 - s) * t₁) (s * t₂) x₁ y₁ x₂ y₂ r h1 h2
      rw [hT, hN1, hN2] at key
      nlinarith [mul_neg_of_neg_of_pos hαβ hd, mul_le_mul_of_nonneg_left hxy (sq_nonneg t)]
    exact ⟨fun ⟨x, y, t, hxy, hP⟩ => gen x y t hxy.le hP, fun ⟨x, y, t, hxy, _, hP⟩ => gen x y t hxy.le hP⟩

end OldestOpen.Listed.r3u17
