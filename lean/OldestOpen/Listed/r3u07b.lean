import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Archimedes.QuadratureParabola

/-!
# Unit r3u07, half b

Conventions (beyond the shared rules).
* Space is `E3 := EuclideanSpace ℝ (Fin 3)`; volume is Lebesgue measure `volume`, surface is the 2-dimensional
  Hausdorff measure `hausdorffMeasure 2` (unnormalised, so only compared with itself).
* A cube with side `s` is the image of the unit cube `[0,1]³` under `v ↦ c + s • L v` for a linear isometry `L`
  (any position). A parallelepiped ("solid bounded by parallelograms") is the image of the unit cube under
  `v ↦ c + A v` with `det A ≠ 0`. A solid `Q` is similar to `P` when `Q` is the image of `P` under a similarity
  `v ↦ p + k • L v` (`k > 0`, `L` a linear isometry).
* A sphere (solid) is a ball; a segment of the sphere with centre `c`, radius `r` cut by a plane is
  `seg c r u k = {x | dist x c ≤ r ∧ k ≤ ⟪x - c, u⟫}` with `‖u‖ = 1`, `-r < k < r`; its (curved) surface is
  `capS c r u k`, the part of the sphere with `⟪x - c, u⟫ ≥ k`.
* A cone and a cylinder are right and circular (Euclid XI defs. 18, 21: a right triangle, resp. a rectangle,
  turned about a side): base centre `O`, unit axis `u`, height `h`, base radius `ρ`; a point `x` with axial
  coordinate `t = ⟪x - O, u⟫` and distance `‖(x - O) - t • u‖` from the axis belongs to the cone when `0 ≤ t ≤ h`
  and that distance is at most `ρ (1 - t / h)`, to the cylinder when it is at most `ρ`.
* Problems "to find" a solid (Archimedes to Conon) and Eratosthenes' instrument are stated as existence only:
  their solutions need two mean proportionals, which are not straightedge-and-compass constructions.
* The mesolabe figure (Eratosthenes, Pappus): `A i` (`A, B, Γ, Δ`, resp. `A, Π, O, Ξ`) are the upper ends and
  `E i` (`E, Z, H, Θ`, resp. `Γ, Θ, K, Λ`) the lower ends of the parallel lines; all `A i` lie on one straight line
  and all `E i` on another, the two meeting at `K`; the lines `A i E i` are parallel, and so are the diagonals
  `A i E (i+1)` (`Hb.Config`). "Parallel" for segments is `q - p = s • (s' - r')`.
* The spiral (Pappus IV.30) is in the plane `ℂ`, centre `c`, radius `ρ` of the circle, starting direction `φ₀`,
  sense of rotation `σ = ±1`: at time `t ∈ [0,1]` the radius has turned through `2πt` and the moving point is at
  distance `ρ t` from `c` on it. "Equal angles" between lines to the spiral are equal swept angles.
* The epigram (c35) uses an axis-parallel cube `[0,s]³` and similarity as any map multiplying all distances by
  one `k > 0`.
* Mechanical constructions (the mesolabe, Pappus' frame) assert that the figure exists (R6).
* The parabola segment (c41) uses the definitions of `OldestOpen.Archimedes.QuadratureParabola`.
-/

namespace OldestOpen.Listed.r3u07

open OldestOpen.Euclid MeasureTheory Set Metric
open scoped Pointwise

namespace Hb

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit cube `[0,1]³`. -/
def std : Set E3 := WithLp.ofLp ⁻¹' Set.Icc (0 : Fin 3 → ℝ) 1

/-- `C` is a cube with side `s`. -/
def IsCube (C : Set E3) (s : ℝ) : Prop :=
  ∃ (c : E3) (L : E3 ≃ₗᵢ[ℝ] E3), C = (fun v => c + s • L v) '' std

/-- `P` is a parallelepiped. -/
def IsPpd (P : Set E3) : Prop :=
  ∃ (c : E3) (A : E3 →ₗ[ℝ] E3), LinearMap.det A ≠ 0 ∧ P = (fun v => c + A v) '' std

/-- `Q` is similar to `P`. -/
def Similar (P Q : Set E3) : Prop :=
  ∃ (k : ℝ) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3), 0 < k ∧ Q = (fun v => p + k • L v) '' P

/-- Segment of the sphere `(c, r)` cut off by the plane `⟪x - c, u⟫ = k`, on the side of `u`. -/
def seg (c : E3) (r : ℝ) (u : E3) (k : ℝ) : Set E3 := {x | dist x c ≤ r ∧ k ≤ inner ℝ (x - c) u}

/-- The surface of that segment. -/
def capS (c : E3) (r : ℝ) (u : E3) (k : ℝ) : Set E3 := {x | dist x c = r ∧ k ≤ inner ℝ (x - c) u}

/-- Admissible segment data. -/
def SegOK (r : ℝ) (u : E3) (k : ℝ) : Prop := 0 < r ∧ ‖u‖ = 1 ∧ -r < k ∧ k < r

/-- Right circular cone. -/
def cone (O u : E3) (h ρ : ℝ) : Set E3 :=
  {x | 0 ≤ inner ℝ (x - O) u ∧ inner ℝ (x - O) u ≤ h ∧
    ‖(x - O) - inner ℝ (x - O) u • u‖ ≤ ρ * (1 - inner ℝ (x - O) u / h)}

/-- Right circular cylinder. -/
def cyl (O u : E3) (h ρ : ℝ) : Set E3 :=
  {x | 0 ≤ inner ℝ (x - O) u ∧ inner ℝ (x - O) u ≤ h ∧ ‖(x - O) - inner ℝ (x - O) u • u‖ ≤ ρ}

/-- The disc of a great circle of the sphere `(c, r)`, in the plane through `c` normal to `u`. -/
def greatDisc (c u : E3) (r : ℝ) : Set E3 := {x | dist x c ≤ r ∧ inner ℝ (x - c) u = 0}

/-- The mesolabe configuration with lines `0, …, m` (see the conventions). -/
def Config (K : Pt) (A E : ℕ → Pt) (m : ℕ) : Prop :=
  LinearIndependent ℝ ![A 0 - K, E 0 - K] ∧
  (∀ i ≤ m, ∃ α : ℝ, A i - K = α • (A 0 - K)) ∧
  (∀ i ≤ m, ∃ ε : ℝ, E i - K = ε • (E 0 - K)) ∧
  (∀ i ≤ m, A i ≠ E i) ∧
  (∀ i ≤ m, ∃ s : ℝ, E i - A i = s • (E 0 - A 0)) ∧
  (∀ i < m, ∃ s : ℝ, E (i + 1) - A i = s • (E 1 - A 0))

/-- The point of the spiral at time `t` (sense `σ`). -/
private noncomputable def bspiral (c : ℂ) (ρ φ₀ σ t : ℝ) : ℂ :=
  c + ((ρ * t : ℝ) : ℂ) * Complex.exp (((φ₀ + σ * (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I)

/-- The cube `[0,s]³`. -/
private def axCube (s : ℝ) : Set E3 := {x | ∀ i, x i ∈ Set.Icc 0 s}

/-- `Y` is similar to `X`: the image of `X` under a map multiplying all distances by `k > 0`. -/
private def dSimilar (X Y : Set E3) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∃ f : E3 → E3, (∀ x y, dist (f x) (f y) = k * dist x y) ∧ f '' X = Y

/-- `x 0, …, x (n+1)` positive, in continued proportion. -/
private def Means' (n : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i, i ≤ n + 1 → 0 < x i) ∧ ∀ i, i < n → x i / x (i + 1) = x (i + 1) / x (i + 2)

lemma cbrt_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma vol_aff (c : E3) (A : E3 →ₗ[ℝ] E3) (S : Set E3) :
    volume ((fun v => c + A v) '' S) = ENNReal.ofReal |LinearMap.det A| * volume S := by
  have : (fun v => c + A v) '' S = (fun x => c + x) '' (A '' S) := by rw [Set.image_image]
  rw [this, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap]

lemma vol_std : volume std = 1 := by
  rw [std, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

lemma absdet (L : E3 ≃ₗᵢ[ℝ] E3) : |LinearMap.det (L.toLinearEquiv : E3 →ₗ[ℝ] E3)| = 1 := by
  have h1 := Measure.addHaar_image_linearMap volume (L.toLinearEquiv : E3 →ₗ[ℝ] E3) (ball (0 : E3) 1)
  have h2 : ((L.toLinearEquiv : E3 →ₗ[ℝ] E3)) '' ball (0 : E3) 1 = ball 0 1 := by
    have := L.toIsometryEquiv.image_ball 0 1
    simpa using this
  rw [h2] at h1
  have hp : 0 < (volume (ball (0 : E3) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h3 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h3
  have : (1 - |LinearMap.det (L.toLinearEquiv : E3 →ₗ[ℝ] E3)|) * (volume (ball (0 : E3) 1)).toReal = 0 := by
    linarith
  rcases mul_eq_zero.1 this with h | h <;> linarith

lemma vol_cube {C : Set E3} {s : ℝ} (h : IsCube C s) (hs : 0 < s) : volume C = ENNReal.ofReal (s ^ 3) := by
  obtain ⟨c, L, rfl⟩ := h
  have : (fun v => c + s • L v) = (fun v => c + (s • (L.toLinearEquiv : E3 →ₗ[ℝ] E3)) v) := by
    funext v; simp
  rw [this, vol_aff, vol_std, mul_one, LinearMap.det_smul, finrank_euclideanSpace_fin, abs_mul, absdet,
    mul_one, abs_of_pos (by positivity)]

lemma vol_ppd (c : E3) (A : E3 →ₗ[ℝ] E3) :
    volume ((fun v => c + A v) '' std) = ENNReal.ofReal |LinearMap.det A| := by
  rw [vol_aff, vol_std, mul_one]

lemma scale_ppd (c : E3) (A : E3 →ₗ[ℝ] E3) (k : ℝ) :
    (fun v => (0 : E3) + k • (LinearIsometryEquiv.refl ℝ E3) v) '' ((fun v => c + A v) '' std) =
      (fun v => k • c + (k • A) v) '' std := by
  rw [Set.image_image]; congr 1; funext v; simp [smul_add]

lemma det_scale (A : E3 →ₗ[ℝ] E3) {k : ℝ} (hk : 0 < k) :
    |LinearMap.det (k • A)| = k ^ 3 * |LinearMap.det A| := by
  rw [LinearMap.det_smul, finrank_euclideanSpace_fin, abs_mul, abs_pow, abs_of_pos hk]

lemma means (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∃ x : ℕ → ℝ, x 0 = a ∧ x (n + 1) = b ∧ (∀ i, 0 < x i) ∧
      ∀ i, x i / x (i + 1) = x (i + 1) / x (i + 2) := by
  have hq : 0 < (b / a) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := Real.rpow_pos_of_pos (div_pos hb ha) _
  refine ⟨fun i => a * ((b / a) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^ i, by simp, ?_, fun i => by positivity, fun i => ?_⟩
  · show a * ((b / a) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^ (n + 1) = b
    rw [Real.rpow_inv_natCast_pow (div_pos hb ha).le (Nat.succ_ne_zero n)]
    field_simp
  · show a * ((b / a) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^ i / (a * ((b / a) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^ (i + 1)) =
      a * ((b / a) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^ (i + 1) / (a * ((b / a) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^ (i + 2))
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring

lemma coef {a e : Pt} (h : LinearIndependent ℝ ![a, e]) {u v u' v' : ℝ}
    (huv : u • a + v • e = u' • a + v' • e) : u = u' ∧ v = v' := by
  have h0 : (u - u') • a + (v - v') • e = 0 := by
    calc (u - u') • a + (v - v') • e = (u • a + v • e) - (u' • a + v' • e) := by module
      _ = 0 := by rw [huv, sub_self]
  have := (LinearIndependent.pair_iff.1 h) _ _ h0
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma chain {K : Pt} {A E : ℕ → Pt} {m : ℕ} (hm : 1 ≤ m) (h : Config K A E m) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ i ≤ m, A i - K = t ^ i • (A 0 - K) ∧ E i - K = t ^ i • (E 0 - K) := by
  obtain ⟨hind, hA, hE, hne, hv, hd⟩ := h
  have vert : ∀ i ≤ m, ∀ α ε : ℝ, A i - K = α • (A 0 - K) → E i - K = ε • (E 0 - K) → α = ε := by
    intro i hi α ε hα hε
    obtain ⟨s, hs⟩ := hv i hi
    have : (-α) • (A 0 - K) + ε • (E 0 - K) = (-s) • (A 0 - K) + s • (E 0 - K) := by
      calc (-α) • (A 0 - K) + ε • (E 0 - K) = (E i - K) - (A i - K) := by rw [hα, hε]; module
        _ = E i - A i := by abel
        _ = s • (E 0 - A 0) := hs
        _ = (-s) • (A 0 - K) + s • (E 0 - K) := by module
    obtain ⟨h1, h2⟩ := coef hind this
    linarith
  obtain ⟨t, ht⟩ := hA 1 hm
  obtain ⟨t', ht'⟩ := hE 1 hm
  have htt : t = t' := vert 1 hm t t' ht ht'
  subst htt
  have ht0 : t ≠ 0 := by
    intro h0
    apply hne 1 hm
    rw [h0, zero_smul, sub_eq_zero] at ht ht'
    rw [ht, ht']
  refine ⟨t, ht0, ?_⟩
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨hAi, -⟩ := ih (by omega)
    obtain ⟨ε, hε⟩ := hE (i + 1) hi
    obtain ⟨α, hα⟩ := hA (i + 1) hi
    obtain ⟨s, hs⟩ := hd i (by omega)
    have : (-(t ^ i)) • (A 0 - K) + ε • (E 0 - K) = (-s) • (A 0 - K) + (s * t) • (E 0 - K) := by
      calc (-(t ^ i)) • (A 0 - K) + ε • (E 0 - K) = (E (i + 1) - K) - (A i - K) := by
            rw [hε, hAi]; module
        _ = E (i + 1) - A i := by abel
        _ = s • (E 1 - A 0) := hs
        _ = s • ((E 1 - K) - (A 0 - K)) := by congr 1; abel
        _ = (-s) • (A 0 - K) + (s * t) • (E 0 - K) := by rw [ht']; module
    obtain ⟨h1, h2⟩ := coef hind this
    have hs' : s = t ^ i := by linarith
    have hεv : ε = t ^ (i + 1) := by rw [h2, hs', pow_succ]
    have hαv : α = ε := vert (i + 1) hi α ε hα hε
    exact ⟨by rw [hα, hαv, hεv], by rw [hε, hεv]⟩

lemma prop {K : Pt} {A E : ℕ → Pt} {m : ℕ} (hm : 1 ≤ m) (h : Config K A E m) :
    ∀ i, i + 2 ≤ m → dist (A i) (E i) / dist (A (i + 1)) (E (i + 1)) =
      dist (A (i + 1)) (E (i + 1)) / dist (A (i + 2)) (E (i + 2)) := by
  obtain ⟨t, ht0, ht⟩ := chain hm h
  have D0 : 0 < dist (A 0) (E 0) := dist_pos.2 (h.2.2.2.1 0 (Nat.zero_le _))
  have hd : ∀ j ≤ m, dist (A j) (E j) = |t| ^ j * dist (A 0) (E 0) := by
    intro j hj
    obtain ⟨h1, h2⟩ := ht j hj
    have : A j - E j = t ^ j • (A 0 - E 0) := by
      calc A j - E j = (A j - K) - (E j - K) := by abel
        _ = t ^ j • (A 0 - K) - t ^ j • (E 0 - K) := by rw [h1, h2]
        _ = t ^ j • (A 0 - E 0) := by module
    rw [dist_eq_norm, dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_pow]
  intro i hi
  have tp : 0 < |t| := abs_pos.2 ht0
  rw [hd i (by omega), hd (i + 1) (by omega), hd (i + 2) (by omega),
    div_eq_div_iff (by positivity) (by positivity)]
  ring

lemma ofReal_mul_lt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal x * volume (ball (0 : E3) 1) < ENNReal.ofReal y * volume (ball (0 : E3) 1) ↔ x < y := by
  have hV0 : volume (ball (0 : E3) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hVt : volume (ball (0 : E3) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hVr : 0 < (volume (ball (0 : E3) 1)).toReal := ENNReal.toReal_pos hV0 hVt
  rw [← ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

lemma ball_of_vol (W : ENNReal) (h0 : W ≠ 0) (h1 : W ≠ ⊤) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : E3, volume (ball c r) = W := by
  have hV0 : volume (ball (0 : E3) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hVt : volume (ball (0 : E3) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hVr : 0 < (volume (ball (0 : E3) 1)).toReal := ENNReal.toReal_pos hV0 hVt
  have hW : 0 < W.toReal := ENNReal.toReal_pos h0 h1
  have hr : 0 < (W.toReal / (volume (ball (0 : E3) 1)).toReal) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by positivity) _
  refine ⟨_, hr, fun c => ?_⟩
  rw [Measure.addHaar_ball _ _ hr.le, finrank_euclideanSpace_fin, cbrt_cube (by positivity)]
  have : ENNReal.ofReal (W.toReal / (volume (ball (0 : E3) 1)).toReal) * volume (ball (0 : E3) 1) =
      ENNReal.ofReal (W.toReal / (volume (ball (0 : E3) 1)).toReal) *
        ENNReal.ofReal (volume (ball (0 : E3) 1)).toReal := by
    rw [ENNReal.ofReal_toReal hVt]
  rw [this, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hVr.ne', ENNReal.ofReal_toReal h1]

lemma vol_pos_fin {S : Set E3} {c O : E3} {δ M : ℝ} (hδ : 0 < δ) (h1 : ball c δ ⊆ S)
    (h2 : S ⊆ closedBall O M) : volume S ≠ 0 ∧ volume S ≠ ⊤ :=
  ⟨(lt_of_lt_of_le (measure_ball_pos volume c hδ) (measure_mono h1)).ne',
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono h2)⟩

lemma axial (O u : E3) (hu : ‖u‖ = 1) (m : ℝ) (x : E3) :
    inner ℝ (x - O) u = inner ℝ (x - (O + m • u)) u + m ∧
      ‖(x - O) - inner ℝ (x - O) u • u‖ ≤ 2 * ‖x - (O + m • u)‖ := by
  have hxo : x - O = (x - (O + m • u)) + m • u := by abel
  have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have h1 : inner ℝ (x - O) u = inner ℝ (x - (O + m • u)) u + m := by
    rw [hxo, inner_add_left, real_inner_smul_left, huu, mul_one]
  refine ⟨h1, ?_⟩
  have : (x - O) - inner ℝ (x - O) u • u =
      (x - (O + m • u)) - inner ℝ (x - (O + m • u)) u • u := by
    rw [h1]; module
  rw [this]
  calc ‖(x - (O + m • u)) - inner ℝ (x - (O + m • u)) u • u‖
      ≤ ‖x - (O + m • u)‖ + ‖inner ℝ (x - (O + m • u)) u • u‖ := norm_sub_le _ _
    _ = ‖x - (O + m • u)‖ + |inner ℝ (x - (O + m • u)) u| := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
    _ ≤ ‖x - (O + m • u)‖ + ‖x - (O + m • u)‖ := by
      gcongr; simpa [hu] using abs_real_inner_le_norm (x - (O + m • u)) u
    _ = 2 * ‖x - (O + m • u)‖ := by ring

lemma norm_split (x O u : E3) (hu : ‖u‖ = 1) :
    ‖x - O‖ ≤ ‖(x - O) - inner ℝ (x - O) u • u‖ + |inner ℝ (x - O) u| := by
  calc ‖x - O‖ = ‖((x - O) - inner ℝ (x - O) u • u) + inner ℝ (x - O) u • u‖ := by rw [sub_add_cancel]
    _ ≤ ‖(x - O) - inner ℝ (x - O) u • u‖ + ‖inner ℝ (x - O) u • u‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]

lemma inner_bd (y u : E3) (hu : ‖u‖ = 1) : |inner ℝ y u| ≤ ‖y‖ := by
  simpa [hu] using abs_real_inner_le_norm y u

lemma cone_ball {O u : E3} {h ρ : ℝ} (hu : ‖u‖ = 1) (hh : 0 < h) (hρ : 0 < ρ) :
    ball (O + (h / 4) • u) (min (h / 8) (ρ / 4)) ⊆ cone O u h ρ := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  obtain ⟨h1, h2⟩ := axial O u hu (h / 4) x
  have hy := abs_le.1 (inner_bd (x - (O + (h / 4) • u)) u hu)
  have m1 := min_le_left (h / 8) (ρ / 4)
  have m2 := min_le_right (h / 8) (ρ / 4)
  refine ⟨by rw [h1]; linarith, by rw [h1]; linarith, ?_⟩
  have ht : inner ℝ (x - O) u / h ≤ 3 / 8 := by rw [div_le_iff₀ hh, h1]; linarith
  have : ρ / 2 ≤ ρ * (1 - inner ℝ (x - O) u / h) := by nlinarith
  linarith

lemma cone_bdd {O u : E3} {h ρ : ℝ} (hu : ‖u‖ = 1) (hh : 0 < h) (hρ : 0 < ρ) :
    cone O u h ρ ⊆ closedBall O (ρ + h) := by
  rintro x ⟨ht0, hth, hrad⟩
  rw [mem_closedBall, dist_eq_norm]
  have h1 := norm_split x O u hu
  rw [abs_of_nonneg ht0] at h1
  have : ρ * (1 - inner ℝ (x - O) u / h) ≤ ρ := by
    have : 0 ≤ inner ℝ (x - O) u / h := div_nonneg ht0 hh.le
    nlinarith
  linarith

lemma cyl_ball {O u : E3} {h ρ : ℝ} (hu : ‖u‖ = 1) (hh : 0 < h) (hρ : 0 < ρ) :
    ball (O + (h / 2) • u) (min (h / 2) (ρ / 2)) ⊆ cyl O u h ρ := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  obtain ⟨h1, h2⟩ := axial O u hu (h / 2) x
  have hy := abs_le.1 (inner_bd (x - (O + (h / 2) • u)) u hu)
  have m1 := min_le_left (h / 2) (ρ / 2)
  have m2 := min_le_right (h / 2) (ρ / 2)
  exact ⟨by rw [h1]; linarith, by rw [h1]; linarith, by linarith⟩

lemma cyl_bdd {O u : E3} {h ρ : ℝ} (hu : ‖u‖ = 1) :
    cyl O u h ρ ⊆ closedBall O (ρ + h) := by
  rintro x ⟨ht0, hth, hrad⟩
  rw [mem_closedBall, dist_eq_norm]
  have h1 := norm_split x O u hu
  rw [abs_of_nonneg ht0] at h1
  linarith

lemma seg_ball {c u : E3} {r k : ℝ} (hok : SegOK r u k) :
    ball (c + ((k + r) / 2) • u) ((r - k) / 2) ⊆ seg c r u k := by
  obtain ⟨hr, hu, hk1, hk2⟩ := hok
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  obtain ⟨h1, -⟩ := axial c u hu ((k + r) / 2) x
  have hy := abs_le.1 (inner_bd (x - (c + ((k + r) / 2) • u)) u hu)
  refine ⟨?_, by rw [h1]; linarith⟩
  rw [dist_eq_norm]
  calc ‖x - c‖ = ‖(x - (c + ((k + r) / 2) • u)) + ((k + r) / 2) • u‖ := by congr 1; abel
    _ ≤ ‖x - (c + ((k + r) / 2) • u)‖ + ‖((k + r) / 2) • u‖ := norm_add_le _ _
    _ = ‖x - (c + ((k + r) / 2) • u)‖ + (k + r) / 2 := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    _ ≤ r := by linarith

lemma seg_fin (c u : E3) (r k : ℝ) : seg c r u k ⊆ closedBall c r := fun _ hx => hx.1

lemma seg_smul {c u : E3} {r k l : ℝ} (hl : 0 < l) :
    l • seg c r u k = seg (l • c) (l * r) u (l * k) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hl.ne']
  simp only [seg, mem_setOf_eq]
  have e1 : l⁻¹ • x - c = l⁻¹ • (x - l • c) := by rw [smul_sub, inv_smul_smul₀ hl.ne']
  rw [dist_eq_norm, dist_eq_norm, e1, norm_smul, real_inner_smul_left, Real.norm_eq_abs, abs_inv,
    abs_of_pos hl, inv_mul_le_iff₀ hl, le_inv_mul_iff₀ hl]

private lemma bspiral_norm (c : ℂ) (ρ φ₀ σ t : ℝ) (hρ : 0 ≤ ρ) (ht : 0 ≤ t) :
    ‖bspiral c ρ φ₀ σ t - c‖ = ρ * t := by
  rw [bspiral, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private lemma axCube_vol {s : ℝ} (hs : 0 ≤ s) : (volume (axCube s)).toReal = s ^ 3 := by
  have : axCube s = WithLp.ofLp ⁻¹' Set.Icc (0 : Fin 3 → ℝ) (fun _ => s) := by
    ext x; simp [axCube, Set.mem_Icc, Pi.le_def, forall_and]
  rw [this, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [ENNReal.toReal_ofReal hs]

/-- A mesolabe figure with lines `0, …, m`, the first of length `a`, the last of length `d`, standing at right
angles on the lower line. -/
private lemma fig (m : ℕ) (hm : 1 ≤ m) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∃ (K : Pt) (A E : ℕ → Pt), Config K A E m ∧ inner ℝ (A 0 - E 0) (E 1 - E 0) = 0 ∧
      dist (A 0) (E 0) = a ∧ dist (A m) (E m) = d := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (d / a) ^ ((m : ℝ)⁻¹) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact Real.rpow_pos_of_pos (div_pos hd ha) _
  have tm : t ^ m = d / a := by rw [ht]; exact Real.rpow_inv_natCast_pow (div_pos hd ha).le (by omega)
  obtain ⟨w, u, wu, uw, nw, nu⟩ : ∃ w u : Pt, inner ℝ u w = (0 : ℝ) ∧ inner ℝ w u = (0 : ℝ) ∧
      ‖w‖ = 1 ∧ ‖u‖ = 1 :=
    ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
      by simp [EuclideanSpace.inner_single_left],
      by simp [EuclideanSpace.inner_single_left], by simp, by simp⟩
  have diff : ∀ i : ℕ, t ^ i • (w + a • u) - t ^ i • w = (t ^ i * a) • u := by
    intro i; rw [smul_add, smul_smul]; abel
  refine ⟨0, fun i => t ^ i • (w + a • u), fun i => t ^ i • w, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro p q hpq
    simp only [pow_zero, one_smul, sub_zero] at hpq
    have h1 := congrArg (fun v => inner ℝ v u) hpq
    have h2 := congrArg (fun v => inner ℝ v w) hpq
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq, nu, nw,
      wu, uw] at h1 h2
    have hp : p * a = 0 := by linarith
    have hp0 : p = 0 := (mul_eq_zero.1 hp).resolve_right ha.ne'
    subst hp0
    exact ⟨rfl, by linarith⟩
  · intro i _; exact ⟨t ^ i, by simp⟩
  · intro i _; exact ⟨t ^ i, by simp⟩
  · intro i _ h
    dsimp only at h
    have h3 := diff i
    rw [h, sub_self] at h3
    have h4 := congrArg norm h3
    rw [norm_zero, norm_smul, nu, mul_one, Real.norm_eq_abs] at h4
    have : 0 < |t ^ i * a| := abs_pos.2 (by positivity)
    linarith
  · intro i _
    refine ⟨t ^ i, ?_⟩
    dsimp only
    simp only [pow_zero, one_smul]
    module
  · intro i _
    refine ⟨t ^ i, ?_⟩
    dsimp only
    simp only [pow_zero, pow_one, one_smul, pow_succ]
    module
  · dsimp only
    rw [diff 0, show t ^ 1 • w - t ^ 0 • w = (t - 1) • w by simp [sub_smul], real_inner_smul_left,
      real_inner_smul_right, wu]
    ring
  · dsimp only
    rw [dist_eq_norm, diff 0, norm_smul, nu, Real.norm_eq_abs, pow_zero, one_mul, abs_of_pos ha, mul_one]
  · dsimp only
    rw [dist_eq_norm, diff m, norm_smul, nu, tm, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one,
      div_mul_cancel₀ _ ha.ne']

end Hb

open Hb

/-- `aristarchus-on-sizes-and-distances-18`. "The earth has to the moon a ratio greater than that which 1259712
has to 79507, but less than that which 216000 has to 6859." By the proof: the diameters `D` (earth) and `d`
(moon) have a ratio greater than 108 : 43 and less than 60 : 19 (Prop. 17), and the spheres are as the cubes on
their diameters. Stated: two balls whose diameters are in such a ratio have volumes in the stated ratios. -/
def c26 : Prop :=
  ∀ (e m : E3) (D d : ℝ), 0 < D → 0 < d → 108 / 43 < D / d → D / d < 60 / 19 →
    ENNReal.ofReal (1259712 / 79507) * volume (ball m (d / 2)) < volume (ball e (D / 2)) ∧
    volume (ball e (D / 2)) < ENNReal.ofReal (216000 / 6859) * volume (ball m (d / 2))

theorem c26_true : c26 := by
  intro e m D d hD hd h1 h2
  obtain ⟨r, hr⟩ : ∃ r, r = D / d := ⟨_, rfl⟩
  rw [← hr] at h1 h2
  have hDr : D = r * d := by rw [hr]; field_simp
  have eD : volume (ball e (D / 2)) = ENNReal.ofReal ((D / 2) ^ 3) * volume (ball (0 : E3) 1) := by
    rw [Measure.addHaar_ball volume e (by positivity : (0 : ℝ) ≤ D / 2), finrank_euclideanSpace_fin]
  have ed : volume (ball m (d / 2)) = ENNReal.ofReal ((d / 2) ^ 3) * volume (ball (0 : E3) 1) := by
    rw [Measure.addHaar_ball volume m (by positivity : (0 : ℝ) ≤ d / 2), finrank_euclideanSpace_fin]
  rw [eD, ed, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1259712 / 79507),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 216000 / 6859),
    ofReal_mul_lt _ _ (by positivity) (by positivity), ofReal_mul_lt _ _ (by positivity) (by positivity), hDr]
  have hr0 : 0 < r := by linarith
  have a1 : (108 / 43 : ℝ) ^ 3 < r ^ 3 := by gcongr
  have a2 : r ^ 3 < (60 / 19 : ℝ) ^ 3 := by gcongr
  have hd3 : 0 < (d / 2) ^ 3 := by positivity
  constructor
  · calc (1259712 / 79507 : ℝ) * (d / 2) ^ 3 = (108 / 43) ^ 3 * (d / 2) ^ 3 := by norm_num
      _ < r ^ 3 * (d / 2) ^ 3 := by gcongr
      _ = (r * d / 2) ^ 3 := by ring
  · calc (r * d / 2) ^ 3 = r ^ 3 * (d / 2) ^ 3 := by ring
      _ < (60 / 19) ^ 3 * (d / 2) ^ 3 := by gcongr
      _ = (216000 / 6859 : ℝ) * (d / 2) ^ 3 := by norm_num

/-- `eratosthenes-mesolabe-proof-and-epigram-e02`: If a : x = x : y = y : 2a (all positive), then any cube with side x has twice the volume of any cube with side a. -/
def c28 : Prop :=
  ∀ a x y : ℝ, 0 < a → 0 < x → 0 < y → a / x = x / y → x / y = y / (2 * a) →
    ∀ C D : Set E3, IsCube C a → IsCube D x → volume D = 2 * volume C

theorem c28_true : c28 := by
  intro a x y ha hx hy h1 h2 C D hC hD
  rw [div_eq_div_iff hx.ne' hy.ne'] at h1
  rw [div_eq_div_iff hy.ne' (by positivity)] at h2
  have key : x * (x ^ 3 - 2 * a ^ 3) = 0 := by
    linear_combination (-(a * y + x * x)) * h1 + (-a ^ 2) * h2
  have hx3 : x ^ 3 = 2 * a ^ 3 := by
    rcases mul_eq_zero.1 key with h | h
    · exact absurd h hx.ne'
    · linarith
  rw [vol_cube hD hx, vol_cube hC ha, hx3, ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- `eratosthenes-mesolabe-proof-and-epigram-e04`: For any two positive lengths a, b and any n >= 1 there are positive x_0 = a, x_1, ..., x_n, x_{n+1} = b in continued proportion. -/
def c29 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ n : ℕ, 1 ≤ n →
    ∃ x : ℕ → ℝ, x 0 = a ∧ x (n + 1) = b ∧ (∀ i, 0 < x i) ∧ ∀ i < n, x i / x (i + 1) = x (i + 1) / x (i + 2)

theorem c29_true : c29 := by
  intro a b ha hb n _
  obtain ⟨x, h0, h1, h2, h3⟩ := means a b ha hb n
  exact ⟨x, h0, h1, h2, fun i _ => h3 i⟩

/-- `eratosthenes-mesolabe-proof-and-epigram-e05`: Every parallelepiped has an equal cube; for any two parallelepipeds there is one similar to the second and equal to the first; every parallelepiped can be enlarged in any ratio k > 1 keeping similarity; every measurable solid of positive finite volume has an equal cube. -/
def c30 : Prop :=
  (∀ P : Set E3, IsPpd P → ∃ (C : Set E3) (s : ℝ), 0 < s ∧ IsCube C s ∧ volume C = volume P) ∧
  (∀ P Q : Set E3, IsPpd P → IsPpd Q → ∃ R : Set E3, IsPpd R ∧ Similar Q R ∧ volume R = volume P) ∧
  (∀ P : Set E3, IsPpd P → ∀ k : ℝ, 1 < k →
    ∃ R : Set E3, IsPpd R ∧ Similar P R ∧ volume R = ENNReal.ofReal k * volume P) ∧
  (∀ K : Set E3, MeasurableSet K → volume K ≠ 0 → volume K ≠ ⊤ →
    ∃ (C : Set E3) (s : ℝ), 0 < s ∧ IsCube C s ∧ volume C = volume K)

theorem c30_true : c30 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro P ⟨c, A, hA, rfl⟩
    have hs : 0 < |LinearMap.det A| ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (abs_pos.2 hA) _
    refine ⟨_, _, hs, ⟨c, LinearIsometryEquiv.refl ℝ E3, rfl⟩, ?_⟩
    rw [vol_cube ⟨c, LinearIsometryEquiv.refl ℝ E3, rfl⟩ hs, vol_ppd, cbrt_cube (abs_nonneg _)]
  · rintro P Q ⟨c, A, hA, rfl⟩ ⟨q, B, hB, rfl⟩
    have hB' : 0 < |LinearMap.det B| := abs_pos.2 hB
    have hk : 0 < (|LinearMap.det A| / |LinearMap.det B|) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (div_pos (abs_pos.2 hA) hB') _
    refine ⟨_, ⟨_, _, ?_, scale_ppd q B _⟩, ⟨_, 0, LinearIsometryEquiv.refl ℝ E3, hk, rfl⟩, ?_⟩
    · rw [LinearMap.det_smul]; exact mul_ne_zero (pow_ne_zero _ hk.ne') hB
    · rw [scale_ppd, vol_ppd, vol_ppd, det_scale B hk, cbrt_cube (by positivity)]
      congr 1; field_simp
  · rintro P ⟨c, A, hA, rfl⟩ k hk1
    have hk0 : 0 < k := by linarith
    have hk : 0 < k ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hk0 _
    refine ⟨_, ⟨_, _, ?_, scale_ppd c A _⟩, ⟨_, 0, LinearIsometryEquiv.refl ℝ E3, hk, rfl⟩, ?_⟩
    · rw [LinearMap.det_smul]; exact mul_ne_zero (pow_ne_zero _ hk.ne') hA
    · rw [scale_ppd, vol_ppd, vol_ppd, det_scale A hk, cbrt_cube hk0.le, ENNReal.ofReal_mul hk0.le]
  · intro K _ h0 ht
    have hp := ENNReal.toReal_pos h0 ht
    have hs : 0 < (volume K).toReal ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hp _
    refine ⟨_, _, hs, ⟨0, LinearIsometryEquiv.refl ℝ E3, rfl⟩, ?_⟩
    rw [vol_cube ⟨0, LinearIsometryEquiv.refl ℝ E3, rfl⟩ hs, cbrt_cube hp.le, ENNReal.ofReal_toReal ht]

/-- `eratosthenes-mesolabe-proof-and-epigram-e06`: In the mesolabe figure (lines meeting at K, parallel verticals and parallel diagonals, first vertical at right angles to the base) the four verticals are in continued proportion; and for any two unequal lengths such a figure exists with its first and last verticals equal to them. -/
def c31 : Prop :=
  (∀ (K : Pt) (A E : ℕ → Pt), Config K A E 3 → inner ℝ (A 0 - E 0) (E 1 - E 0) = 0 →
    dist (A 0) (E 0) / dist (A 1) (E 1) = dist (A 1) (E 1) / dist (A 2) (E 2) ∧
    dist (A 1) (E 1) / dist (A 2) (E 2) = dist (A 2) (E 2) / dist (A 3) (E 3)) ∧
  ∀ a d : ℝ, 0 < a → 0 < d → a ≠ d → ∃ (K : Pt) (A E : ℕ → Pt), Config K A E 3 ∧
    inner ℝ (A 0 - E 0) (E 1 - E 0) = 0 ∧ dist (A 0) (E 0) = a ∧ dist (A 3) (E 3) = d

theorem c31_true : c31 :=
  ⟨fun K A E h _ => ⟨prop (by norm_num) h 0 (by norm_num), prop (by norm_num) h 1 (by norm_num)⟩,
    fun a d ha hd _ => fig 3 (by norm_num) ha hd⟩

/-- `eratosthenes-mesolabe-proof-and-epigram-e08`: In the mesolabe figure with A, B, Γ, Δ in line the four verticals are in continued proportion; and for any two lengths such a figure exists with first and last verticals equal to them. -/
def c33 : Prop :=
  (∀ (K : Pt) (A E : ℕ → Pt), Config K A E 3 →
    dist (A 0) (E 0) / dist (A 1) (E 1) = dist (A 1) (E 1) / dist (A 2) (E 2) ∧
    dist (A 1) (E 1) / dist (A 2) (E 2) = dist (A 2) (E 2) / dist (A 3) (E 3)) ∧
  ∀ a d : ℝ, 0 < a → 0 < d → ∃ (K : Pt) (A E : ℕ → Pt), Config K A E 3 ∧
    dist (A 0) (E 0) = a ∧ dist (A 3) (E 3) = d

theorem c33_true : c33 := by
  refine ⟨fun K A E h => ⟨prop (by norm_num) h 0 (by norm_num), prop (by norm_num) h 1 (by norm_num)⟩, ?_⟩
  intro a d ha hd
  obtain ⟨K, A, E, h1, -, h3, h4⟩ := fig 3 (by norm_num) ha hd
  exact ⟨K, A, E, h1, h3, h4⟩

/-- `eratosthenes-mesolabe-proof-and-epigram-e09`: Means of a, d scaled by a'/a are means of a', d' when a:d = a':d'; for any n >= 1 and any two lengths the mesolabe figure with n+2 verticals exists with those end verticals; in any such figure the verticals are in continued proportion. -/
def c34 : Prop :=
  (∀ a d a' d' b c b' c' : ℝ, 0 < a → 0 < d → 0 < a' → 0 < d' → 0 < b → 0 < c → 0 < b' → 0 < c' →
    a / d = a' / d' → a / a' = b / b' → a / a' = c / c' → a / b = b / c → b / c = c / d →
    a' / b' = b' / c' ∧ b' / c' = c' / d') ∧
  (∀ n : ℕ, 1 ≤ n → ∀ a d : ℝ, 0 < a → 0 < d → ∃ (K : Pt) (A E : ℕ → Pt), Config K A E (n + 1) ∧
    dist (A 0) (E 0) = a ∧ dist (A (n + 1)) (E (n + 1)) = d) ∧
  ∀ n : ℕ, 1 ≤ n → ∀ (K : Pt) (A E : ℕ → Pt), Config K A E (n + 1) →
    ∀ i < n, dist (A i) (E i) / dist (A (i + 1)) (E (i + 1)) =
      dist (A (i + 1)) (E (i + 1)) / dist (A (i + 2)) (E (i + 2))

theorem c34_true : c34 := by
  refine ⟨?_, fun n hn a d ha hd => ?_, fun n hn K A E h i hi => prop (by omega) h i (by omega)⟩
  swap
  · obtain ⟨K, A, E, h1, -, h3, h4⟩ := fig (n + 1) (by omega) ha hd
    exact ⟨K, A, E, h1, h3, h4⟩
  intro a d a' d' b c b' c' ha hd ha' hd' hb hc hb' hc' H1 H2 H3 H4 H5
  rw [div_eq_div_iff hd.ne' hd'.ne'] at H1
  rw [div_eq_div_iff ha'.ne' hb'.ne'] at H2
  rw [div_eq_div_iff ha'.ne' hc'.ne'] at H3
  rw [div_eq_div_iff hb.ne' hc.ne'] at H4
  rw [div_eq_div_iff hc.ne' hd.ne'] at H5
  rw [div_eq_div_iff hb'.ne' hc'.ne', div_eq_div_iff hc'.ne' hd'.ne']
  have ha2 : a ^ 2 ≠ 0 := by positivity
  have e1 : a ^ 2 * (a' * c' - b' * b') = 0 := by
    linear_combination a * a' * H3 + a' ^ 2 * H4 - (a * b' + a' * b) * H2
  have e2 : a ^ 2 * (b' * d' - c' * c') = 0 := by
    linear_combination (a * d') * H2 + (a' * b) * H1 + a' ^ 2 * H5 - (a * c' + a' * c) * H3
  have f1 := (mul_eq_zero.1 e1).resolve_left ha2
  have f2 := (mul_eq_zero.1 e2).resolve_left ha2
  constructor <;> linarith

/-- `eratosthenes-mesolabe-proof-and-epigram-e10`: Every cube [0,s]^3 has a cube of double volume; for any two measurable solids of positive finite volume there is a solid similar to the second (image under a distance-scaling map) equal in volume to the first; between any two positive lengths there are n means in continued proportion for every n >= 1. -/
def c35 : Prop :=
  (∀ s : ℝ, 0 < s → ∃ t : ℝ, 0 < t ∧ (volume (axCube t)).toReal = 2 * (volume (axCube s)).toReal) ∧
  (∀ K L : Set E3, MeasurableSet K → 0 < volume K → volume K < ⊤ →
    MeasurableSet L → 0 < volume L → volume L < ⊤ →
      ∃ X, dSimilar L X ∧ (volume X).toReal = (volume K).toReal) ∧
  (∀ a b : ℝ, 0 < a → 0 < b → ∀ n : ℕ, 1 ≤ n → ∃ x : ℕ → ℝ, x 0 = a ∧ x (n + 1) = b ∧ Means' n x)

theorem c35_true : c35 := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    refine ⟨2 ^ ((1 : ℝ) / 3) * s, by positivity, ?_⟩
    rw [axCube_vol (by positivity), axCube_vol hs.le, mul_pow, cbrt_cube (by norm_num)]
  · intro K L _ hK0 hKt _ hL0 hLt
    have a := ENNReal.toReal_pos hK0.ne' hKt.ne
    have b := ENNReal.toReal_pos hL0.ne' hLt.ne
    obtain ⟨k, hk⟩ : ∃ k : ℝ, k = ((volume K).toReal / (volume L).toReal) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
    have k0 : 0 < k := by rw [hk]; exact Real.rpow_pos_of_pos (div_pos a b) _
    refine ⟨k • L, ⟨k, k0, fun x => k • x, fun x y => ?_, Set.image_smul⟩, ?_⟩
    · rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos k0]
    · rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        abs_of_pos (pow_pos k0 3), hk, cbrt_cube (by positivity), div_mul_cancel₀ _ b.ne']
  · intro a b ha hb n _
    obtain ⟨x, h0, h1, h2, h3⟩ := means a b ha hb n
    exact ⟨x, h0, h1, fun i _ => h2 i, fun i _ => h3 i⟩

/-- `eratosthenes-mesolabe-proof-and-epigram-p01`. Pappus: "Let there be a fixed frame ABΓΔ, and in it equal
right triangles AEΘ, MZK, NHΛ … whenever one wishes to make a cube double a cube, taking AΓ double ΛΞ and moving
the triangles MZK, NHΛ apart until the points A, Ξ are in line with the intersections Π, O of the triangles,
one joins AΠOΞ meeting ΓΔ at Ρ … For since as AΓ to ΠΘ, so AΡ to ΠΡ … and OK to ΛΞ, the two means of AΓ, ΛΞ in
continued proportion are ΠΘ, OK." Stated: in the figure (`A, Π, O, Ξ = A 0..A 3`, `Γ, Θ, K, Λ = E 0..E 3`,
`Ρ` the meeting point, verticals at right angles to the ruler ΓΔ), with `AΓ = 2 ΛΞ`, the four lines are in
continued proportion; and (the moving of the triangles, existence only, R6) for any `ΛΞ` the figure exists with
`AΓ` double it. -/
def c36 : Prop :=
  (∀ (P : Pt) (A E : ℕ → Pt), Config P A E 3 → inner ℝ (A 0 - E 0) (E 1 - E 0) = 0 →
    dist (A 0) (E 0) = 2 * dist (A 3) (E 3) →
    dist (A 0) (E 0) / dist (A 1) (E 1) = dist (A 1) (E 1) / dist (A 2) (E 2) ∧
    dist (A 1) (E 1) / dist (A 2) (E 2) = dist (A 2) (E 2) / dist (A 3) (E 3)) ∧
  ∀ d : ℝ, 0 < d → ∃ (P : Pt) (A E : ℕ → Pt), Config P A E 3 ∧ inner ℝ (A 0 - E 0) (E 1 - E 0) = 0 ∧
    dist (A 0) (E 0) = 2 * d ∧ dist (A 3) (E 3) = d

theorem c36_true : c36 :=
  ⟨fun _ _ _ h _ _ => ⟨prop (by norm_num) h 0 (by norm_num), prop (by norm_num) h 1 (by norm_num)⟩,
    fun d hd => fig 3 (by norm_num) (by positivity : (0 : ℝ) < 2 * d) hd⟩

/-- `eratosthenes-mesolabe-proof-and-epigram-p02`. "And AΓ is double ΛΞ; therefore the cube on AΓ is also double
the cube on ΠΘ. If the cube is to have some other ratio to the cube, AΓ must have that ratio to ΛΞ, and the rest
be constructed likewise." Stated: if `a : x = x : y = y : d`, then the cube on `a` is to the cube on `x` as `a`
to `d`, and in particular, when `a = 2d`, the cube on `a` is double the cube on `x`. -/
def c37 : Prop :=
  ∀ a x y d : ℝ, 0 < a → 0 < x → 0 < y → 0 < d → a / x = x / y → x / y = y / d →
    ∀ C D : Set E3, IsCube C a → IsCube D x →
      (a = 2 * d → volume C = 2 * volume D) ∧ (volume C).toReal / (volume D).toReal = a / d

theorem c37_true : c37 := by
  intro a x y d ha hx hy hd h1 h2 C D hC hD
  rw [div_eq_div_iff hx.ne' hy.ne'] at h1
  rw [div_eq_div_iff hy.ne' hd.ne'] at h2
  have k0 : x * (a ^ 2 * d - x ^ 3) = 0 := by
    linear_combination a ^ 2 * h2 + (a * y + x * x) * h1
  have key : a ^ 2 * d = x ^ 3 := by
    have := (mul_eq_zero.1 k0).resolve_left hx.ne'; linarith
  rw [vol_cube hC ha, vol_cube hD hx]
  refine ⟨fun had => ?_, ?_⟩
  · have : a ^ 3 = 2 * x ^ 3 := by subst had; linear_combination 2 * key
    rw [this, ENNReal.ofReal_mul (by norm_num)]; norm_num
  · rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      div_eq_div_iff (by positivity) hd.ne']
    linear_combination a * key

/-- `conon-of-samos-mathematical-works-spiral`. "The theorem on the spiral drawn in the plane was proposed by
Conon … and proved by Archimedes. … Whatever line is drawn to it, as BZ, and produced, as the whole circumference
of the circle is to the arc AΔΓ, so is the straight line AB to BZ." Stated: for the spiral generated (in either
sense) on the circle of radius `ρ` about `c`, a point `Z` of it at time `t ∈ (0,1)` whose line `cZ` makes the
swept angle `θ ∈ (0, 2π)` with the start (a proper arc, R1) satisfies `2πρ : ρθ = ρ : cZ`. -/
def c39 : Prop :=
  ∀ (c : ℂ) (ρ φ₀ σ t θ s : ℝ), 0 < ρ → (σ = 1 ∨ σ = -1) → t ∈ Set.Ioo 0 1 → θ ∈ Set.Ioo 0 (2 * Real.pi) →
    0 < s → bspiral c ρ φ₀ σ t = c + (s : ℂ) * Complex.exp (((φ₀ + σ * θ : ℝ) : ℂ) * Complex.I) →
    (2 * Real.pi * ρ) / (ρ * θ) = ρ / ‖bspiral c ρ φ₀ σ t - c‖

theorem c39_true : c39 := by
  intro c ρ φ₀ σ t θ s hρ hσ ht hθ hs h
  have hpi := Real.pi_pos
  obtain ⟨t0, t1⟩ := ht
  obtain ⟨θ0, θ1⟩ := hθ
  rw [bspiral_norm c ρ φ₀ σ t hρ.le t0.le]
  have hρt : 0 < ρ * t := mul_pos hρ t0
  have h' : ((ρ * t : ℝ) : ℂ) * Complex.exp (((φ₀ + σ * (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I) =
      (s : ℂ) * Complex.exp (((φ₀ + σ * θ : ℝ) : ℂ) * Complex.I) := by
    rw [bspiral] at h; exact add_left_cancel h
  have hn := congrArg norm h'
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρt, abs_of_pos hs] at hn
  have hs' : s = ρ * t := by linarith
  rw [hs'] at h'
  have he := mul_left_cancel₀ (by exact_mod_cast hρt.ne' : ((ρ * t : ℝ) : ℂ) ≠ 0) h'
  rw [Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨n, hn'⟩ := he
  have him := congrArg Complex.im hn'
  simp at him
  have key : σ * (2 * Real.pi * t - θ) = n * (2 * Real.pi) := by linarith
  have hn1 : (n : ℝ) < 1 := by
    rcases hσ with rfl | rfl <;> nlinarith
  have hn2 : (-1 : ℝ) < n := by
    rcases hσ with rfl | rfl <;> nlinarith
  have hn0 : n = 0 := by
    have a : n < 1 := by exact_mod_cast hn1
    have b : -1 < n := by exact_mod_cast hn2
    omega
  rw [hn0, Int.cast_zero, zero_mul] at key
  have hθt : θ = 2 * Real.pi * t := by
    rcases hσ with rfl | rfl <;> linarith
  rw [hθt]
  field_simp

/-- `conon-of-samos-mathematical-works-spiral-equal-angles`. "It is clear also that whatever straight lines are
drawn from B to the line containing equal angles exceed one another by an equal amount." Stated (as Archimedes,
Spirals 12: lines at successive equal angles are in arithmetical progression, R3): three lines from the origin to
points of the spiral (not the origin itself, R1) at successive equal swept angles exceed one another equally. -/
def c40 : Prop :=
  ∀ (c : ℂ) (ρ φ₀ σ t₁ t₂ t₃ : ℝ), 0 < ρ → (σ = 1 ∨ σ = -1) → 0 < t₁ → t₁ < t₂ → t₂ < t₃ → t₃ ≤ 1 →
    t₂ - t₁ = t₃ - t₂ →
    ‖bspiral c ρ φ₀ σ t₂ - c‖ - ‖bspiral c ρ φ₀ σ t₁ - c‖ =
      ‖bspiral c ρ φ₀ σ t₃ - c‖ - ‖bspiral c ρ φ₀ σ t₂ - c‖

theorem c40_true : c40 := by
  intro c ρ φ₀ σ t₁ t₂ t₃ hρ _ h1 h2 h3 _ he
  rw [bspiral_norm c ρ φ₀ σ t₁ hρ.le h1.le, bspiral_norm c ρ φ₀ σ t₂ hρ.le (by linarith),
    bspiral_norm c ρ φ₀ σ t₃ hρ.le (by linarith), ← mul_sub, ← mul_sub, he]

/-- `conon-of-samos-mathematical-works-parabola-segment`: Any parabolic segment has area 4/3 of the triangle on the same base with vertex at greatest height. -/
def c41 : Prop :=
  ∀ (P : OldestOpen.Archimedes.QP.Parabola) (s t : ℝ) (X : Pt), s < t →
    OldestOpen.Archimedes.QP.perp X (P.base s t) = P.height s t →
    area (P.region s t) = 4 / 3 * area (convexHull ℝ {P.pt s, P.pt t, X})

theorem c41_true : c41 := fun P s t X h1 h2 => OldestOpen.Archimedes.QP.Prop24_true P s t X h1 h2

/-- `conon-of-samos-mathematical-works-p1-sphere-area`: A sphere's surface (μH2) is four times its great-circle disc, and some planar set has the same μH2. -/
def c42 : Prop :=
  ∀ (c : E3) (r : ℝ), 0 < r →
    (∀ u : E3, ‖u‖ = 1 →
      Measure.hausdorffMeasure 2 (sphere c r) = 4 * Measure.hausdorffMeasure 2 (greatDisc c u r)) ∧
    ∃ D : Set E3, (∃ O n : E3, n ≠ 0 ∧ ∀ x ∈ D, inner ℝ (x - O) n = 0) ∧
      Measure.hausdorffMeasure 2 D = Measure.hausdorffMeasure 2 (sphere c r)

/-- `conon-of-samos-mathematical-works-p2-sphere-equal-cone`: For every right circular cone and every right circular cylinder there is a ball of equal volume. -/
def c43 : Prop :=
  ∀ (O u : E3) (h ρ : ℝ), ‖u‖ = 1 → 0 < h → 0 < ρ →
    (∃ (c : E3) (r : ℝ), 0 < r ∧ volume (ball c r) = volume (cone O u h ρ)) ∧
    (∃ (c : E3) (r : ℝ), 0 < r ∧ volume (ball c r) = volume (cyl O u h ρ))

theorem c43_true : c43 := by
  intro O u h ρ hu hh hρ
  constructor
  · obtain ⟨h0, ht⟩ := vol_pos_fin (by positivity) (cone_ball (O := O) hu hh hρ) (cone_bdd hu hh hρ)
    obtain ⟨r, hr, hv⟩ := ball_of_vol _ h0 ht
    exact ⟨O, r, hr, hv O⟩
  · obtain ⟨h0, ht⟩ := vol_pos_fin (by positivity) (cyl_ball (O := O) hu hh hρ) (cyl_bdd (h := h) (ρ := ρ) hu)
    obtain ⟨r, hr, hv⟩ := ball_of_vol _ h0 ht
    exact ⟨O, r, hr, hv O⟩

/-- `conon-of-samos-mathematical-works-p3-cut-volume`: For every ball and every k > 0 there is a plane cutting it into two segments whose volumes are in the ratio k : 1. -/
def c44 : Prop :=
  ∀ (c : E3) (r k : ℝ), 0 < r → 0 < k →
    ∃ (u : E3) (h : ℝ), SegOK r u h ∧ volume (seg c r u h) = ENNReal.ofReal k * volume (seg c r (-u) (-h))

/-- `conon-of-samos-mathematical-works-p4-cut-surface`: Any sphere can be cut by a plane so that its two surface caps have any given ratio k > 0 (μH2). -/
def c45 : Prop :=
  ∀ (c : E3) (r k : ℝ), 0 < r → 0 < k →
    ∃ (u : E3) (h : ℝ), SegOK r u h ∧
      Measure.hausdorffMeasure 2 (capS c r u h) = ENNReal.ofReal k * Measure.hausdorffMeasure 2 (capS c r (-u) (-h))

/-- `conon-of-samos-mathematical-works-p5-similar-segment`: For any two sphere segments there is a segment similar to the second (image under v -> p + k L v) whose volume equals the first's. -/
def c46 : Prop :=
  ∀ (c₁ u₁ c₂ u₂ : E3) (r₁ k₁ r₂ k₂ : ℝ), SegOK r₁ u₁ k₁ → SegOK r₂ u₂ k₂ →
    ∃ (c u : E3) (r k : ℝ), SegOK r u k ∧ Similar (seg c₂ r₂ u₂ k₂) (seg c r u k) ∧
      volume (seg c r u k) = volume (seg c₁ r₁ u₁ k₁)

theorem c46_true : c46 := by
  intro c₁ u₁ c₂ u₂ r₁ k₁ r₂ k₂ ok1 ok2
  obtain ⟨a0, at0⟩ := vol_pos_fin ((by linarith [ok1.2.2.2] : (0 : ℝ) < (r₁ - k₁) / 2)) (seg_ball (c := c₁) ok1)
    (seg_fin c₁ u₁ r₁ k₁)
  obtain ⟨b0, bt0⟩ := vol_pos_fin ((by linarith [ok2.2.2.2] : (0 : ℝ) < (r₂ - k₂) / 2)) (seg_ball (c := c₂) ok2)
    (seg_fin c₂ u₂ r₂ k₂)
  have hW1 := ENNReal.toReal_pos a0 at0
  have hW2 := ENNReal.toReal_pos b0 bt0
  obtain ⟨l, hl_def⟩ : ∃ l : ℝ,
      l = ((volume (seg c₁ r₁ u₁ k₁)).toReal / (volume (seg c₂ r₂ u₂ k₂)).toReal) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  have hl : 0 < l := by rw [hl_def]; exact Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨hr2, hu2, hk1, hk2⟩ := ok2
  refine ⟨l • c₂, u₂, l * r₂, l * k₂, ⟨by positivity, hu2, by nlinarith [mul_lt_mul_of_pos_left hk1 hl],
    by nlinarith [mul_lt_mul_of_pos_left hk2 hl]⟩, ⟨l, 0, LinearIsometryEquiv.refl ℝ E3, hl, ?_⟩, ?_⟩
  · rw [← seg_smul hl, ← Set.image_smul]; congr 1; funext v; simp
  · rw [← seg_smul hl, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_pow, abs_of_pos hl, hl_def,
      cbrt_cube (by positivity)]
    have : ENNReal.ofReal ((volume (seg c₁ r₁ u₁ k₁)).toReal / (volume (seg c₂ r₂ u₂ k₂)).toReal) *
        volume (seg c₂ r₂ u₂ k₂) =
        ENNReal.ofReal ((volume (seg c₁ r₁ u₁ k₁)).toReal / (volume (seg c₂ r₂ u₂ k₂)).toReal) *
        ENNReal.ofReal (volume (seg c₂ r₂ u₂ k₂)).toReal := by
      rw [ENNReal.ofReal_toReal bt0]
    rw [this, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hW2.ne', ENNReal.ofReal_toReal at0]

/-- `conon-of-samos-mathematical-works-p6-similar-equal-surface`: For any two sphere segments there is a segment similar to the first whose curved surface equals the second's (μH2). -/
def c47 : Prop :=
  ∀ (c₁ u₁ c₂ u₂ : E3) (r₁ k₁ r₂ k₂ : ℝ), SegOK r₁ u₁ k₁ → SegOK r₂ u₂ k₂ →
    ∃ (c u : E3) (r k : ℝ), SegOK r u k ∧ Similar (seg c₁ r₁ u₁ k₁) (seg c r u k) ∧
      Measure.hausdorffMeasure 2 (capS c r u k) = Measure.hausdorffMeasure 2 (capS c₂ r₂ u₂ k₂)

/-- `conon-of-samos-mathematical-works-p7-segment-cone-ratio`: For every ball and every q > 3/2 there is a plane cutting off a segment whose volume is q times the volume of the right cone with the segment's base circle and apex at the segment's pole. -/
def c48 : Prop :=
  ∀ (c : E3) (r q : ℝ), 0 < r → 3 / 2 < q →
    ∃ (u : E3) (h : ℝ), SegOK r u h ∧
      volume (seg c r u h) = ENNReal.ofReal q * volume (cone (c + h • u) u (r - h) (Real.sqrt (r ^ 2 - h ^ 2)))

end OldestOpen.Listed.r3u07
