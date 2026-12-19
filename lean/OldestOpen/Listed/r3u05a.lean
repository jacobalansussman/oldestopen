import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u05, half a: Euclid, *Optics*, Props. 33–48

Conventions (the rules leave these open):

* *Optics* def. 4 (the text's own definition of apparent size): a magnitude `XY` seen from the eye `E` is seen
  under the angle `∠ X E Y`; things seen under equal angles appear equal, under a greater angle greater. So
  "`XY` appears equal to (greater than) `UV`" is `∠ X E Y = ∠ U E' V` (resp. `>`).
* Solid propositions are stated in space `P3 := EuclideanSpace ℝ (Fin 3)`. A circle lies in a plane `S`
  (an affine subspace with two-dimensional direction), has centre `O ∈ S` and radius `r > 0`; its points are
  `OnCircle S O r X`. The other end of the diameter through `X` is `opp O X` (reflection of `X` in `O`).
  A line or vector "perpendicular to the plane" is `Perp S w` (orthogonal to every direction of `S`).
* Propositions whose figure lies in one plane (37, 38, 42–45, 47, 48) are stated in the plane `Pt`.
* "The angle a diameter `XX'` makes with the diameter `AB`" (how far it is from `AB`), Prop. 35, is
  `lineAngle Z A X = min (∠ X Z A) (π - ∠ X Z A)`, the angle between the two lines.
* Prop. 42: the eye moves on the ray from `C` (where the line meets `BA` produced) through `D`.
-/

namespace OldestOpen.Listed.r3u05

noncomputable section

open EuclideanGeometry Real OldestOpen.Euclid
open scoped RealInnerProductSpace

namespace Ha

/-- Space. -/
abbrev P3 := EuclideanSpace ℝ (Fin 3)

/-- `S` is a plane. -/
def IsPlane (S : AffineSubspace ℝ P3) : Prop := Module.finrank ℝ S.direction = 2

/-- The vector `w` is perpendicular to the plane `S`. -/
def Perp (S : AffineSubspace ℝ P3) (w : P3) : Prop := ∀ u ∈ S.direction, ⟪w, u⟫ = 0

/-- `X` is on the circle of plane `S`, centre `O`, radius `r`. -/
def OnCircle (S : AffineSubspace ℝ P3) (O : P3) (r : ℝ) (X : P3) : Prop := X ∈ S ∧ dist X O = r

/-- The other end of the diameter through `X` of a circle with centre `O`. -/
def opp (O X : P3) : P3 := (O -ᵥ X) +ᵥ O

/-- The angle between the line `ZX` and the line `ZA`. -/
noncomputable def lineAngle (Z A X : P3) : ℝ := min (∠ X Z A) (π - ∠ X Z A)

/-- `P` is on the ray from `C` through `D` (other than `C`). -/
def OnRay (C D P : Pt) : Prop := ∃ t : ℝ, 0 < t ∧ P = t • (D -ᵥ C) +ᵥ C

/-- `P` is on the line through `F` parallel to `AB`. -/
def OnParallel (A B F P : Pt) : Prop := ∃ s : ℝ, P = s • (B -ᵥ A) +ᵥ F

/-- A vector turned through a right angle. -/
noncomputable def rot (v : Pt) : Pt := !₂[-(v 1), v 0]

theorem rot_inner (v : Pt) : ⟪v, rot v⟫ = 0 := by
  simp [rot, PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem rot_norm (v : Pt) : ‖rot v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1; simp [rot, Fin.sum_univ_two]; ring

theorem rot_ne (v : Pt) (hv : v ≠ 0) : rot v ≠ 0 := by
  rw [← norm_pos_iff, rot_norm]; exact norm_pos_iff.2 hv

theorem mem_Icc_angle {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (X E Y : P) : ∠ X E Y ∈ Set.Icc 0 π :=
  ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩

theorem pos_of_sq {p : ℝ} (h0 : 0 ≤ p) (h : 0 < p ^ 2) : 0 < p := by
  rcases h0.lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1] at h; simp at h

theorem lt_of_cos {α β : ℝ} (hα : α ∈ Set.Icc 0 π) (hβ : β ∈ Set.Icc 0 π)
    (h : Real.cos β < Real.cos α) : α < β := by
  by_contra hc
  push Not at hc
  rcases hc.lt_or_eq with h' | h'
  · linarith [Real.strictAntiOn_cos hβ hα h']
  · subst h'; linarith

theorem eq_of_cos {α β : ℝ} (hα : α ∈ Set.Icc 0 π) (hβ : β ∈ Set.Icc 0 π)
    (h : Real.cos α = Real.cos β) : α = β :=
  Real.injOn_cos hα hβ h

/-- Side-side-side. -/
theorem sss {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] {E X Y E' X' Y' : P} (h1 : dist X E = dist X' E')
    (h2 : dist Y E = dist Y' E') (h3 : dist X Y = dist X' Y') : ∠ X E Y = ∠ X' E' Y' := by
  by_cases hX : X = E
  · subst hX
    have : X' = E' := dist_eq_zero.1 (by rw [← h1, dist_self])
    subst this
    simp [EuclideanGeometry.angle]
  by_cases hY : Y = E
  · subst hY
    have : Y' = E' := dist_eq_zero.1 (by rw [← h2, dist_self])
    subst this
    simp [EuclideanGeometry.angle]
  have ha : 0 < dist X E := dist_pos.2 hX
  have hb : 0 < dist Y E := dist_pos.2 hY
  have c1 := law_cos X E Y
  have c2 := law_cos X' E' Y'
  rw [← h1, ← h2, ← h3] at c2
  have h0 : (2 * dist X E * dist Y E) * (Real.cos (∠ X E Y) - Real.cos (∠ X' E' Y')) = 0 := by
    linear_combination c1 - c2
  have hne : 2 * dist X E * dist Y E ≠ 0 := by positivity
  have := (mul_eq_zero.1 h0).resolve_left hne
  exact eq_of_cos (mem_Icc_angle _ _ _) (mem_Icc_angle _ _ _) (by linarith)

/-- An angle through its cotangent. -/
theorem angle_arctan {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y : V} {k : ℝ}
    (hk : 0 < k) (h : ‖x‖ ^ 2 * ‖y‖ ^ 2 = ⟪x, y⟫ ^ 2 + k ^ 2) :
    InnerProductGeometry.angle x y = π / 2 - Real.arctan (⟪x, y⟫ / k) := by
  have hN : 0 < ‖x‖ * ‖y‖ := by
    rcases (mul_nonneg (norm_nonneg x) (norm_nonneg y)).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have e : (‖x‖ * ‖y‖) ^ 2 = 0 := by rw [← h0]; norm_num
      rw [mul_pow, h] at e
      have : 0 < k ^ 2 := by positivity
      nlinarith [sq_nonneg ⟪x, y⟫]
  apply Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  · constructor <;> linarith [Real.arctan_lt_pi_div_two (⟪x, y⟫ / k),
      Real.neg_pi_div_two_lt_arctan (⟪x, y⟫ / k), Real.pi_pos]
  rw [InnerProductGeometry.cos_angle, Real.cos_pi_div_two_sub, Real.sin_arctan]
  have hs : √(1 + (⟪x, y⟫ / k) ^ 2) = ‖x‖ * ‖y‖ / k := by
    have : 1 + (⟪x, y⟫ / k) ^ 2 = (‖x‖ * ‖y‖ / k) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, h, add_div, div_self (pow_ne_zero 2 hk.ne')]; ring
    rw [this]; exact Real.sqrt_sq (by positivity)
  rw [hs, div_div_div_cancel_right₀ hk.ne']

/-- Angle between combinations of two orthogonal vectors. -/
theorem angle_combo {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v n : V}
    (hvn : ⟪v, n⟫ = 0) (hv : v ≠ 0) (hn : n ≠ 0) (α γ β δ : ℝ) (hd : α * δ - β * γ ≠ 0) :
    InnerProductGeometry.angle (α • v + γ • n) (β • v + δ • n) =
      π / 2 - Real.arctan ((α * β * ‖v‖ ^ 2 + γ * δ * ‖n‖ ^ 2) / (|α * δ - β * γ| * ‖v‖ * ‖n‖)) := by
  have hnv : ⟪n, v⟫ = 0 := by rw [real_inner_comm]; exact hvn
  have key : ∀ a b c d : ℝ,
      ⟪a • v + b • n, c • v + d • n⟫ = a * c * ‖v‖ ^ 2 + b * d * ‖n‖ ^ 2 := by
    intro a b c d
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hvn, hnv,
      real_inner_self_eq_norm_sq]
    ring
  have hk : 0 < |α * δ - β * γ| * ‖v‖ * ‖n‖ := by
    have := abs_pos.2 hd; have := norm_pos_iff.2 hv; have := norm_pos_iff.2 hn; positivity
  have h1 : ‖α • v + γ • n‖ ^ 2 = α * α * ‖v‖ ^ 2 + γ * γ * ‖n‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, key]
  have h2 : ‖β • v + δ • n‖ ^ 2 = β * β * ‖v‖ ^ 2 + δ * δ * ‖n‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, key]
  rw [← key α γ β δ]
  apply angle_arctan hk
  rw [h1, h2, key, mul_pow, mul_pow, sq_abs]
  ring

/-- A right angle at the foot. -/
theorem right_arctan {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u y : V}
    (h : ⟪u, y⟫ = 0) (hu : u ≠ 0) (hy : y ≠ 0) :
    InnerProductGeometry.angle (u + y) y = π / 2 - Real.arctan (‖y‖ / ‖u‖) := by
  have hu' := norm_pos_iff.2 hu
  have hy' := norm_pos_iff.2 hy
  have hi : ⟪u + y, y⟫ = ‖y‖ ^ 2 := by
    rw [inner_add_left, h, real_inner_self_eq_norm_sq, zero_add]
  have hn : ‖u + y‖ ^ 2 = ‖u‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, h]; ring
  rw [angle_arctan (k := ‖u‖ * ‖y‖) (by positivity) (by rw [hn, hi]; ring), hi]
  congr 2
  rw [div_eq_div_iff (by positivity) (by positivity)]; ring

theorem nv (X A : P3) : ‖X -ᵥ A‖ = dist X A := (dist_eq_norm_vsub P3 X A).symm

theorem nv2 (X A : Pt) : ‖X -ᵥ A‖ = dist X A := (dist_eq_norm_vsub Pt X A).symm

/-! ### Diameters seen from an eye -/

theorem diam_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x w : V) :
    ⟪x - w, -x - w⟫ = ‖w‖ ^ 2 - ‖x‖ ^ 2 := by
  simp only [inner_sub_left, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq,
    real_inner_comm x w]
  ring

theorem diam_prd_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x w : V) :
    (‖x - w‖ * ‖-x - w‖) ^ 2 = (‖x‖ ^ 2 + ‖w‖ ^ 2) ^ 2 - 4 * ⟪x, w⟫ ^ 2 := by
  rw [show -x - w = -(x + w) by abel, norm_neg, mul_pow, norm_sub_sq_real, norm_add_sq_real]; ring

theorem diam_eq_of {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y w : V}
    (hn : ‖x‖ = ‖y‖) (hi : ⟪x, w⟫ ^ 2 = ⟪y, w⟫ ^ 2) :
    InnerProductGeometry.angle (x - w) (-x - w) = InnerProductGeometry.angle (y - w) (-y - w) := by
  have hp : ‖x - w‖ * ‖-x - w‖ = ‖y - w‖ * ‖-y - w‖ := by
    apply (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1
    rw [diam_prd_sq, diam_prd_sq, hn, hi]
  unfold InnerProductGeometry.angle
  rw [diam_inner, diam_inner, hp, hn]

theorem diam_sq_of_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y w : V}
    (hn : ‖x‖ = ‖y‖) (hd : ‖w‖ ^ 2 ≠ ‖x‖ ^ 2)
    (h1 : x - w ≠ 0) (h2 : -x - w ≠ 0) (h3 : y - w ≠ 0) (h4 : -y - w ≠ 0)
    (h : InnerProductGeometry.angle (x - w) (-x - w) = InnerProductGeometry.angle (y - w) (-y - w)) :
    ⟪x, w⟫ ^ 2 = ⟪y, w⟫ ^ 2 := by
  have hc := congrArg Real.cos h
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, diam_inner, diam_inner, ← hn] at hc
  have p1 : 0 < ‖x - w‖ * ‖-x - w‖ := mul_pos (norm_pos_iff.2 h1) (norm_pos_iff.2 h2)
  have p2 : 0 < ‖y - w‖ * ‖-y - w‖ := mul_pos (norm_pos_iff.2 h3) (norm_pos_iff.2 h4)
  have hp : ‖x - w‖ * ‖-x - w‖ = ‖y - w‖ * ‖-y - w‖ := by
    rw [div_eq_div_iff p1.ne' p2.ne'] at hc
    have hne : ‖w‖ ^ 2 - ‖x‖ ^ 2 ≠ 0 := sub_ne_zero.2 hd
    exact mul_left_cancel₀ hne (by linarith)
  have e := congrArg (· ^ 2) hp
  simp only [diam_prd_sq, ← hn] at e
  linarith

theorem diam_pt (Z E X : P3) :
    ∠ X E (opp Z X) = InnerProductGeometry.angle ((X -ᵥ Z) - (E -ᵥ Z)) (-(X -ᵥ Z) - (E -ᵥ Z)) := by
  unfold EuclideanGeometry.angle opp
  congr 1
  · rw [vsub_sub_vsub_cancel_right]
  · simp only [vsub_eq_sub, vadd_eq_add]; abel

theorem opp_mem {S : AffineSubspace ℝ P3} {O X : P3} (hO : O ∈ S) (hX : X ∈ S) : opp O X ∈ S :=
  AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction hO hX) hO

theorem opp_vsub (O X : P3) : opp O X -ᵥ O = -(X -ᵥ O) := by
  simp only [opp, vsub_eq_sub, vadd_eq_add]; abel

theorem sub_ne_of_notin {S : AffineSubspace ℝ P3} {Z E X : P3} (hE : E ∉ S) (hX : X ∈ S) :
    (X -ᵥ Z) - (E -ᵥ Z) ≠ 0 := by
  rw [vsub_sub_vsub_cancel_right]; intro h; rw [vsub_eq_zero_iff_eq] at h; exact hE (h ▸ hX)

theorem negsub_ne_of_notin {S : AffineSubspace ℝ P3} {Z E X : P3} (hE : E ∉ S) (hX : X ∈ S)
    (hZ : Z ∈ S) : -(X -ᵥ Z) - (E -ᵥ Z) ≠ 0 := by
  rw [← opp_vsub, vsub_sub_vsub_cancel_right]; intro h; rw [vsub_eq_zero_iff_eq] at h
  exact hE (h ▸ opp_mem hZ hX)

theorem sq_ne_of_ne {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≠ b) : a ^ 2 ≠ b ^ 2 := fun e =>
  h ((pow_left_inj₀ ha hb two_ne_zero).1 e)

/-! ### The lemma of Prop. 35 -/

theorem cos_foot {S : AffineSubspace ℝ P3} {A B C X : P3} (hA : A ∈ S) (hC : C ∈ S) (hX : X ∈ S)
    (hBC : Perp S (B -ᵥ C)) (hCA : C ≠ A) (hB : B ≠ A) (hXA : X ≠ A) :
    Real.cos (∠ X A B) = Real.cos (∠ X A C) * (dist C A / dist B A) := by
  simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
  have hi : ⟪X -ᵥ A, B -ᵥ A⟫ = ⟪X -ᵥ A, C -ᵥ A⟫ := by
    rw [← vsub_add_vsub_cancel B C A, inner_add_right, real_inner_comm,
      hBC _ (AffineSubspace.vsub_mem_direction hX hA), zero_add]
  rw [hi, nv, nv, nv]
  have h1 : dist X A ≠ 0 := dist_ne_zero.2 hXA
  have h2 : dist C A ≠ 0 := dist_ne_zero.2 hCA
  have h3 : dist B A ≠ 0 := dist_ne_zero.2 hB
  field_simp

theorem foot_mono {S : AffineSubspace ℝ P3} {A B C : P3} (hA : A ∈ S) (hB : B ∉ S) (hC : C ∈ S)
    (hBC : Perp S (B -ᵥ C)) (hCA : C ≠ A) {X Y : P3} (hX : X ∈ S) (hY : Y ∈ S) (hXA : X ≠ A)
    (hYA : Y ≠ A) : (∠ X A C < ∠ Y A C → ∠ X A B < ∠ Y A B) ∧
      (∠ X A C = ∠ Y A C → ∠ X A B = ∠ Y A B) := by
  have hBA : B ≠ A := fun h => hB (h ▸ hA)
  have hk : 0 < dist C A / dist B A := div_pos (dist_pos.2 hCA) (dist_pos.2 hBA)
  have eX := cos_foot hA hC hX hBC hCA hBA hXA
  have eY := cos_foot hA hC hY hBC hCA hBA hYA
  constructor
  · intro h
    apply lt_of_cos (mem_Icc_angle _ _ _) (mem_Icc_angle _ _ _)
    rw [eX, eY]
    exact mul_lt_mul_of_pos_right (Real.strictAntiOn_cos (mem_Icc_angle _ _ _)
      (mem_Icc_angle _ _ _) h) hk
  · intro h
    apply eq_of_cos (mem_Icc_angle _ _ _) (mem_Icc_angle _ _ _)
    rw [eX, eY, h]

/-! ### Prop. 35, the two cases -/

theorem min_facts {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    Real.cos (min θ (π - θ)) = |Real.cos θ| ∧ min θ (π - θ) ∈ Set.Icc 0 (π / 2) := by
  rcases le_total θ (π - θ) with h | h
  · rw [min_eq_left h]
    have : θ ≤ π / 2 := by linarith
    exact ⟨(abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], this⟩)).symm,
      h0, this⟩
  · rw [min_eq_right h, Real.cos_pi_sub]
    have : π / 2 ≤ θ := by linarith
    exact ⟨(abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le this
      (by linarith [Real.pi_pos]))).symm, by linarith, by linarith⟩

/-- Two orthogonal nonzero vectors span a plane. -/
theorem decomp {K : Submodule ℝ P3} (hK : Module.finrank ℝ K = 2) {a c x : P3} (ha : a ∈ K)
    (hc : c ∈ K) (hx : x ∈ K) (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hac : ⟪a, c⟫ = 0) :
    x = (⟪x, a⟫ / ‖a‖ ^ 2) • a + (⟪x, c⟫ / ‖c‖ ^ 2) • c := by
  have hA : ‖a‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 ha0; positivity
  have hC : ‖c‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 hc0; positivity
  have hca : ⟪c, a⟫ = 0 := by rw [real_inner_comm]; exact hac
  set y := x - (⟪x, a⟫ / ‖a‖ ^ 2) • a - (⟪x, c⟫ / ‖c‖ ^ 2) • c with hy
  have hya : ⟪y, a⟫ = 0 := by
    simp only [hy, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hca]
    field_simp; ring
  have hyc : ⟪y, c⟫ = 0 := by
    simp only [hy, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hac]
    field_simp; ring
  by_contra hne
  have hy0 : y ≠ 0 := by
    intro h; apply hne; rw [hy] at h; rw [← sub_eq_zero, ← h]; abel
  have hyK : y ∈ K := K.sub_mem (K.sub_mem hx (K.smul_mem _ ha)) (K.smul_mem _ hc)
  let f : Fin 3 → K := ![⟨a, ha⟩, ⟨c, hc⟩, ⟨y, hyK⟩]
  have hli : LinearIndependent ℝ f := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i; fin_cases i <;> simp [f, ha0, hc0, hy0]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [f, real_inner_comm]
  have := hli.fintype_card_le_finrank
  simp [hK] at this

/-- The product of the distances from the eye to the ends of the diameter through `X`. -/
noncomputable def prd (Z E X : P3) : ℝ := ‖X -ᵥ E‖ * ‖opp Z X -ᵥ E‖

theorem c08core {S : AffineSubspace ℝ P3} {Z E A C : P3} {r : ℝ} (hS : IsPlane S) (hZ : Z ∈ S)
    (hr : 0 < r) (hE : E ∉ S) (hA : OnCircle S Z r A) (hC : OnCircle S Z r C)
    (hCA : ∠ C Z A = π / 2) (hEC : ∠ E Z C = π / 2) (hEA : ∠ E Z A ≠ π / 2) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ X, OnCircle S Z r X →
      0 < prd Z E X ∧ Real.cos (∠ X E (opp Z X)) * prd Z E X = dist E Z ^ 2 - r ^ 2 ∧
      prd Z E X ^ 2 = (r ^ 2 + dist E Z ^ 2) ^ 2 - 4 * k ^ 2 * Real.cos (lineAngle Z A X) ^ 2 ∧
      lineAngle Z A X ∈ Set.Icc 0 (π / 2) := by
  set w := E -ᵥ Z
  set a := A -ᵥ Z
  set c := C -ᵥ Z
  have ha : a ∈ S.direction := AffineSubspace.vsub_mem_direction hA.1 hZ
  have hc : c ∈ S.direction := AffineSubspace.vsub_mem_direction hC.1 hZ
  have hna : ‖a‖ = r := by rw [nv, hA.2]
  have hnc : ‖c‖ = r := by rw [nv, hC.2]
  have ha0 : a ≠ 0 := by rw [← norm_pos_iff, hna]; exact hr
  have hc0 : c ≠ 0 := by rw [← norm_pos_iff, hnc]; exact hr
  have hca : ⟪c, a⟫ = 0 := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hCA
  have hac : ⟪a, c⟫ = 0 := by rw [real_inner_comm]; exact hca
  have hwc : ⟪w, c⟫ = 0 := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hEC
  have hwa : ⟪w, a⟫ ≠ 0 := fun h =>
    hEA ((InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 h)
  refine ⟨⟪a, w⟫, by rw [real_inner_comm]; exact hwa, fun X hX => ?_⟩
  set x := X -ᵥ Z
  have hx : x ∈ S.direction := AffineSubspace.vsub_mem_direction hX.1 hZ
  have hnx : ‖x‖ = r := by rw [nv, hX.2]
  have h1 : x - w ≠ 0 := sub_ne_of_notin hE hX.1
  have h2 : -x - w ≠ 0 := negsub_ne_of_notin hE hX.1 hZ
  have eX : X -ᵥ E = x - w := (vsub_sub_vsub_cancel_right X E Z).symm
  have eO : opp Z X -ᵥ E = -x - w := by rw [← opp_vsub, vsub_sub_vsub_cancel_right]
  have hprd : prd Z E X = ‖x - w‖ * ‖-x - w‖ := by rw [prd, eX, eO]
  have hpos : 0 < prd Z E X := by rw [hprd]; exact mul_pos (norm_pos_iff.2 h1) (norm_pos_iff.2 h2)
  have hθ := min_facts (EuclideanGeometry.angle_nonneg X Z A) (EuclideanGeometry.angle_le_pi X Z A)
  refine ⟨hpos, ?_, ?_, hθ.2⟩
  · have : Real.cos (∠ X E (opp Z X)) = ⟪X -ᵥ E, opp Z X -ᵥ E⟫ / prd Z E X := by
      rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, prd]
    rw [this, div_mul_cancel₀ _ hpos.ne', eX, eO, diam_inner, hnx, nv]
  · have hd := decomp hS ha hc hx ha0 hc0 hac
    have hxw : ⟪x, w⟫ = Real.cos (∠ X Z A) * ⟪a, w⟫ := by
      have e1 : ⟪x, w⟫ = (⟪x, a⟫ / ‖a‖ ^ 2) * ⟪a, w⟫ := by
        conv_lhs => rw [hd]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm w c, hwc,
          mul_zero, add_zero]
      rw [e1, EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
      change ⟪x, a⟫ / ‖a‖ ^ 2 * ⟪a, w⟫ = ⟪x, a⟫ / (‖x‖ * ‖a‖) * ⟪a, w⟫
      rw [hnx, hna]; ring
    rw [hprd, diam_prd_sq, hxw, lineAngle, hθ.1, sq_abs, hnx, nv]
    ring

end Ha

/-- `euclid-optics-34` (Prop. 34): "If a straight line is set up from the centre of a circle at right angles to
the plane of the circle, and the eye is placed on it, the diameters drawn in the plane of the circle will all
appear equal." -/
def c02 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (A B : Ha.P3) (r : ℝ), Ha.IsPlane S → A ∈ S → 0 < r → B ≠ A →
    Ha.Perp S (B -ᵥ A) → ∀ X Y : Ha.P3, Ha.OnCircle S A r X → Ha.OnCircle S A r Y →
      ∠ X B (Ha.opp A X) = ∠ Y B (Ha.opp A Y)

theorem c02_true : c02 := by
  intro S A B r hS hA hr hBA hperp X Y hX hY
  rw [Ha.diam_pt, Ha.diam_pt]
  apply Ha.diam_eq_of
  · rw [Ha.nv, Ha.nv, hX.2, hY.2]
  · have e1 : ⟪X -ᵥ A, B -ᵥ A⟫ = 0 := by
      rw [real_inner_comm]; exact hperp _ (AffineSubspace.vsub_mem_direction hX.1 hA)
    have e2 : ⟪Y -ᵥ A, B -ᵥ A⟫ = 0 := by
      rw [real_inner_comm]; exact hperp _ (AffineSubspace.vsub_mem_direction hY.1 hA)
    rw [e1, e2]

/-- `euclid-optics-34b` (Prop. 34, second case): "And if the line drawn from the centre is not at right angles
to the plane, but is equal to the radius, all the diameters will appear equal." -/
def c03 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (E Z : Ha.P3) (r : ℝ), Ha.IsPlane S → E ∈ S → 0 < r → Z ∉ S →
    dist Z E = r → ¬ Ha.Perp S (Z -ᵥ E) → ∀ X Y : Ha.P3, Ha.OnCircle S E r X → Ha.OnCircle S E r Y →
      ∠ X Z (Ha.opp E X) = ∠ Y Z (Ha.opp E Y)

theorem c03_true : c03 := by
  intro S E Z r hS hE hr hZ hd _ X Y hX hY
  have rt : ∀ W : Ha.P3, Ha.OnCircle S E r W → ∠ W Z (Ha.opp E W) = π / 2 := by
    intro W hW
    rw [Ha.diam_pt, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, Ha.diam_inner,
      Ha.nv, Ha.nv, hd, hW.2, sub_self]
  rw [rt X hX, rt Y hY]

/-- `euclid-optics-34c` (Prop. 34, third case): "But let `AZ` be neither equal to the radius nor at right angles
to the plane of the circle, but let it make equal angles `DAZ`, `ZAC` and `EAZ`, `ZAB`. I say that so too the
diameters that make the equal angles will appear equal." (Diameters `DB`, `EC`, centre `A`, eye `Z`; the proof
concludes `∠DZB = ∠EZC`.) -/
def c04 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (A Z : Ha.P3) (r : ℝ), Ha.IsPlane S → A ∈ S → 0 < r → Z ∉ S →
    dist Z A ≠ r → ¬ Ha.Perp S (Z -ᵥ A) → ∀ D E : Ha.P3, Ha.OnCircle S A r D → Ha.OnCircle S A r E →
      E ≠ D → E ≠ Ha.opp A D → ∠ D A Z = ∠ Z A (Ha.opp A E) → ∠ E A Z = ∠ Z A (Ha.opp A D) →
        ∠ D Z (Ha.opp A D) = ∠ E Z (Ha.opp A E)

theorem c04_true : c04 := by
  intro S A Z r hS hA hr hZ hd _ D E hD hE _ _ h1 _
  have hZA : Z ≠ A := fun h => hZ (h ▸ hA)
  have hw : 0 < ‖Z -ᵥ A‖ := by rw [Ha.nv]; exact dist_pos.2 hZA
  have hc := congrArg Real.cos h1
  simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, Ha.opp_vsub, norm_neg,
    inner_neg_right, Ha.nv, hD.2, hE.2] at hc
  rw [Ha.nv] at hw
  have key : ⟪D -ᵥ A, Z -ᵥ A⟫ = -⟪E -ᵥ A, Z -ᵥ A⟫ := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at hc
    rw [real_inner_comm (E -ᵥ A) (Z -ᵥ A)] at hc
    have : r * dist Z A ≠ 0 := by positivity
    apply mul_right_cancel₀ this
    linarith
  rw [Ha.diam_pt, Ha.diam_pt]
  apply Ha.diam_eq_of
  · rw [Ha.nv, Ha.nv, hD.2, hE.2]
  · rw [key]; ring

/-- `euclid-optics-35` (Prop. 35): "But if the line falling from the eye to the centre of the circle is neither
at right angles to the plane of the circle, nor equal to the radius, nor contains equal angles, the diameters
to which it makes unequal angles will appear unequal." -/
def c05 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (A Z : Ha.P3) (r : ℝ), Ha.IsPlane S → A ∈ S → 0 < r → Z ∉ S →
    dist Z A ≠ r → ¬ Ha.Perp S (Z -ᵥ A) → ∀ D E : Ha.P3, Ha.OnCircle S A r D → Ha.OnCircle S A r E →
      ∠ D A Z ≠ ∠ E A Z → ∠ D A Z ≠ ∠ (Ha.opp A E) A Z →
        ∠ D Z (Ha.opp A D) ≠ ∠ E Z (Ha.opp A E)

theorem c05_true : c05 := by
  intro S A Z r hS hA hr hZ hd _ D E hD hE n1 n2 heq
  rw [Ha.diam_pt, Ha.diam_pt] at heq
  have hnD : ‖D -ᵥ A‖ = ‖E -ᵥ A‖ := by rw [Ha.nv, Ha.nv, hD.2, hE.2]
  have hsq := Ha.diam_sq_of_eq hnD
    (Ha.sq_ne_of_ne (norm_nonneg _) (norm_nonneg _) (by rw [Ha.nv, Ha.nv, hD.2]; exact hd))
    (Ha.sub_ne_of_notin hZ hD.1) (Ha.negsub_ne_of_notin hZ hD.1 hA)
    (Ha.sub_ne_of_notin hZ hE.1) (Ha.negsub_ne_of_notin hZ hE.1 hA) heq
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · apply n1
    unfold EuclideanGeometry.angle InnerProductGeometry.angle
    rw [h, hnD]
  · apply n2
    unfold EuclideanGeometry.angle InnerProductGeometry.angle
    rw [h, Ha.opp_vsub, inner_neg_left, norm_neg, hnD]

/-- `euclid-optics-35l` (Prop. 35, lemma): "Let there be a circle with centre `A`, and the eye `B`, from which
the perpendicular drawn to the circle does not fall on the centre `A` but outside, and let it be `BC`, and let
`AC` and `AB` be joined. I say that of all the angles contained by the straight lines drawn through `A` and making
an angle with the straight line `AB`, the least is that contained by `CA`, `AB`." -/
def c06 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (A B C : Ha.P3), Ha.IsPlane S → A ∈ S → B ∉ S → C ∈ S →
    Ha.Perp S (B -ᵥ C) → C ≠ A → ∀ X ∈ S, X ≠ A → ∠ X A C ≠ 0 → ∠ C A B < ∠ X A B

theorem c06_true : c06 := by
  intro S A B C hS hA hB hC hBC hCA X hX hXA h0
  refine (Ha.foot_mono hA hB hC hBC hCA hC hX hCA hXA).1 ?_
  rw [angle_self_of_ne hCA]
  exact lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) (Ne.symm h0)

/-- `euclid-optics-35lc` (Prop. 35, lemma, continued): "And it is clear that if another straight line is drawn
through `A`, as `AΘ`, farther from `AC` than `AZ`, the angle `BAΘ` will be greater than `BAZ` ... Of all the
angles made at `BA` by the lines drawn through `A` the greatest is `BAH`, `CA` being produced to `H` ... and those
equally distant on either side of `MA`, which contains the least angle with `BA`, are equal." -/
def c07 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (A B C : Ha.P3), Ha.IsPlane S → A ∈ S → B ∉ S → C ∈ S →
    Ha.Perp S (B -ᵥ C) → C ≠ A →
      (∀ X Y : Ha.P3, X ∈ S → Y ∈ S → X ≠ A → Y ≠ A → ∠ X A C < ∠ Y A C → ∠ X A B < ∠ Y A B) ∧
      (∀ H : Ha.P3, H ∈ S → ∠ H A C = π → ∀ X ∈ S, X ≠ A → ∠ X A C ≠ π → ∠ X A B < ∠ H A B) ∧
      (∀ X Y : Ha.P3, X ∈ S → Y ∈ S → X ≠ A → Y ≠ A → ∠ X A C = ∠ Y A C → ∠ X A B = ∠ Y A B)

theorem c07_true : c07 := by
  intro S A B C hS hA hB hC hBC hCA
  refine ⟨fun X Y hX hY hXA hYA => (Ha.foot_mono hA hB hC hBC hCA hX hY hXA hYA).1, ?_,
    fun X Y hX hY hXA hYA => (Ha.foot_mono hA hB hC hBC hCA hX hY hXA hYA).2⟩
  intro H hH hHπ X hX hXA hXπ
  have hHA : H ≠ A := by
    rintro rfl; simp [EuclideanGeometry.angle] at hHπ; linarith [Real.pi_pos]
  refine (Ha.foot_mono hA hB hC hBC hCA hX hH hXA hHA).1 ?_
  rw [hHπ]; exact lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _) hXπ

/-- `euclid-optics-35d` (Prop. 35, case of the greater line): "Let there be a circle `ABCD` with centre `Z`, in
which let straight lines be drawn through `A`, `B`, `C`, `D` cutting one another at right angles, and let the eye
be `E`, the line from which to the centre is at right angles to `CD` and contains any angle with `AB`; and let `EZ`
be greater than the radius. I say that the diameters `AB`, `CD` will appear unequal, the greatest `CD` and the
least `AB`, and always the one nearer the least less than the one farther, and only two diameters will appear
equal, those equally distant on either side of the least." -/
def c08 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (Z E A C : Ha.P3) (r : ℝ), Ha.IsPlane S → Z ∈ S → 0 < r → E ∉ S →
    Ha.OnCircle S Z r A → Ha.OnCircle S Z r C → ∠ C Z A = π / 2 → ∠ E Z C = π / 2 →
    ∠ E Z A ≠ π / 2 → r < dist E Z →
      (∀ X, Ha.OnCircle S Z r X → Ha.lineAngle Z A X ≠ 0 →
        ∠ A E (Ha.opp Z A) < ∠ X E (Ha.opp Z X)) ∧
      (∀ X, Ha.OnCircle S Z r X → Ha.lineAngle Z A X ≠ π / 2 →
        ∠ X E (Ha.opp Z X) < ∠ C E (Ha.opp Z C)) ∧
      (∀ X Y, Ha.OnCircle S Z r X → Ha.OnCircle S Z r Y → Ha.lineAngle Z A X < Ha.lineAngle Z A Y →
        ∠ X E (Ha.opp Z X) < ∠ Y E (Ha.opp Z Y)) ∧
      (∀ X Y, Ha.OnCircle S Z r X → Ha.OnCircle S Z r Y →
        (∠ X E (Ha.opp Z X) = ∠ Y E (Ha.opp Z Y) ↔ Ha.lineAngle Z A X = Ha.lineAngle Z A Y))

/-- `euclid-optics-35e` (Prop. 35, case of the less line): "Let the line joined from the eye to the centre be
less than the radius. Then with the diameters it is the reverse: the one that before appeared greater will now
appear less, and the less greater." -/
def c09 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (Z E A C : Ha.P3) (r : ℝ), Ha.IsPlane S → Z ∈ S → 0 < r → E ∉ S →
    Ha.OnCircle S Z r A → Ha.OnCircle S Z r C → ∠ C Z A = π / 2 → ∠ E Z C = π / 2 →
    ∠ E Z A ≠ π / 2 → dist E Z < r →
      (∀ X, Ha.OnCircle S Z r X → Ha.lineAngle Z A X ≠ 0 →
        ∠ X E (Ha.opp Z X) < ∠ A E (Ha.opp Z A)) ∧
      (∀ X, Ha.OnCircle S Z r X → Ha.lineAngle Z A X ≠ π / 2 →
        ∠ C E (Ha.opp Z C) < ∠ X E (Ha.opp Z X)) ∧
      (∀ X Y, Ha.OnCircle S Z r X → Ha.OnCircle S Z r Y → Ha.lineAngle Z A X < Ha.lineAngle Z A Y →
        ∠ Y E (Ha.opp Z Y) < ∠ X E (Ha.opp Z X))

namespace Ha

/-- Comparison of the diameters in Prop. 35, from the core computation. -/
theorem c08cmp {S : AffineSubspace ℝ P3} {Z E A C : P3} {r : ℝ} (hS : IsPlane S) (hZ : Z ∈ S)
    (hr : 0 < r) (hE : E ∉ S) (hA : OnCircle S Z r A) (hC : OnCircle S Z r C)
    (hCA : ∠ C Z A = π / 2) (hEC : ∠ E Z C = π / 2) (hEA : ∠ E Z A ≠ π / 2) (X Y : P3)
    (hX : OnCircle S Z r X) (hY : OnCircle S Z r Y) :
    (lineAngle Z A X < lineAngle Z A Y →
      (r < dist E Z → ∠ X E (opp Z X) < ∠ Y E (opp Z Y)) ∧
      (dist E Z < r → ∠ Y E (opp Z Y) < ∠ X E (opp Z X))) ∧
    (dist E Z ≠ r →
      (∠ X E (opp Z X) = ∠ Y E (opp Z Y) ↔ lineAngle Z A X = lineAngle Z A Y)) := by
  obtain ⟨k, hk, H⟩ := c08core hS hZ hr hE hA hC hCA hEC hEA
  obtain ⟨pX, cX, sX, iX⟩ := H X hX
  obtain ⟨pY, cY, sY, iY⟩ := H Y hY
  have iX' : lineAngle Z A X ∈ Set.Icc 0 π := ⟨iX.1, by linarith [iX.2, Real.pi_pos]⟩
  have iY' : lineAngle Z A Y ∈ Set.Icc 0 π := ⟨iY.1, by linarith [iY.2, Real.pi_pos]⟩
  have fX : 0 ≤ Real.cos (lineAngle Z A X) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [iX.1, Real.pi_pos], iX.2⟩
  have fY : 0 ≤ Real.cos (lineAngle Z A Y) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [iY.1, Real.pi_pos], iY.2⟩
  have hk2 : 0 < k ^ 2 := by positivity
  set N := dist E Z ^ 2 - r ^ 2
  set a := Real.cos (∠ X E (opp Z X))
  set b := Real.cos (∠ Y E (opp Z Y))
  constructor
  · intro hlt
    have hf : Real.cos (lineAngle Z A Y) < Real.cos (lineAngle Z A X) :=
      Real.strictAntiOn_cos iX' iY' hlt
    have hsq : prd Z E X ^ 2 < prd Z E Y ^ 2 := by
      rw [sX, sY]; nlinarith [mul_lt_mul_of_pos_left hf hk2]
    have hp : prd Z E X < prd Z E Y := by nlinarith
    constructor
    · intro hd
      have hN : 0 < N := by
        have : r ^ 2 < dist E Z ^ 2 := by nlinarith
        linarith
      have ha : 0 < a := by
        by_contra h; push Not at h; nlinarith
      apply lt_of_cos (mem_Icc_angle _ _ _) (mem_Icc_angle _ _ _)
      by_contra h; push Not at h
      nlinarith [mul_le_mul_of_nonneg_right h pY.le]
    · intro hd
      have hN : N < 0 := by
        have : dist E Z ^ 2 < r ^ 2 := by nlinarith [dist_nonneg (x := E) (y := Z)]
        linarith
      have ha : a < 0 := by
        by_contra h; push Not at h; nlinarith
      apply lt_of_cos (mem_Icc_angle _ _ _) (mem_Icc_angle _ _ _)
      by_contra h; push Not at h
      nlinarith [mul_le_mul_of_nonneg_right h pY.le]
  · intro hd
    have hN : N ≠ 0 := by
      intro h0
      apply hd
      have : dist E Z ^ 2 = r ^ 2 := by linarith
      exact (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 this
    constructor
    · intro he
      have hab : a = b := congrArg Real.cos he
      have hp : prd Z E X = prd Z E Y := by
        have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at cX; exact hN cX.symm
        apply mul_left_cancel₀ ha0
        rw [cX]; rw [hab, cY]
      have hf : Real.cos (lineAngle Z A X) ^ 2 = Real.cos (lineAngle Z A Y) ^ 2 := by
        have : prd Z E X ^ 2 = prd Z E Y ^ 2 := by rw [hp]
        rw [sX, sY] at this
        have h4 : 4 * k ^ 2 ≠ 0 := by positivity
        apply mul_left_cancel₀ h4; linarith
      exact eq_of_cos iX' iY' ((pow_left_inj₀ fX fY two_ne_zero).1 hf)
    · intro he
      have hp : prd Z E X = prd Z E Y := by
        apply (pow_left_inj₀ pX.le pY.le two_ne_zero).1
        rw [sX, sY, he]
      apply eq_of_cos (mem_Icc_angle _ _ _) (mem_Icc_angle _ _ _)
      change a = b
      have e1 : a = N / prd Z E X := by rw [← cX, mul_div_cancel_right₀ _ pX.ne']
      have e2 : b = N / prd Z E Y := by rw [← cY, mul_div_cancel_right₀ _ pY.ne']
      rw [e1, e2, hp]

theorem lineAngle_self {Z A : P3} (h : A ≠ Z) : lineAngle Z A A = 0 := by
  rw [lineAngle, angle_self_of_ne h]; simp [Real.pi_pos.le]

theorem lineAngle_right {Z A C : P3} (h : ∠ C Z A = π / 2) : lineAngle Z A C = π / 2 := by
  rw [lineAngle, h]; ring_nf; simp

theorem lineAngle_mem (Z A X : P3) : lineAngle Z A X ∈ Set.Icc 0 (π / 2) :=
  (min_facts (EuclideanGeometry.angle_nonneg X Z A) (EuclideanGeometry.angle_le_pi X Z A)).2

end Ha

theorem c08_true : c08 := by
  intro S Z E A C r hS hZ hr hE hA hC hCA hEC hEA hd
  have hAZ : A ≠ Z := by intro h; have := hA.2; rw [h, dist_self] at this; linarith
  have cmp := Ha.c08cmp hS hZ hr hE hA hC hCA hEC hEA
  refine ⟨fun X hX h0 => ?_, fun X hX h0 => ?_, fun X Y hX hY h => ((cmp X Y hX hY).1 h).1 hd,
    fun X Y hX hY => (cmp X Y hX hY).2 (ne_of_gt hd)⟩
  · refine ((cmp A X hA hX).1 ?_).1 hd
    rw [Ha.lineAngle_self hAZ]
    exact lt_of_le_of_ne (Ha.lineAngle_mem Z A X).1 (Ne.symm h0)
  · refine ((cmp X C hX hC).1 ?_).1 hd
    rw [Ha.lineAngle_right hCA]
    exact lt_of_le_of_ne (Ha.lineAngle_mem Z A X).2 h0

theorem c09_true : c09 := by
  intro S Z E A C r hS hZ hr hE hA hC hCA hEC hEA hd
  have hAZ : A ≠ Z := by intro h; have := hA.2; rw [h, dist_self] at this; linarith
  have cmp := Ha.c08cmp hS hZ hr hE hA hC hCA hEC hEA
  refine ⟨fun X hX h0 => ?_, fun X hX h0 => ?_, fun X Y hX hY h => ((cmp X Y hX hY).1 h).2 hd⟩
  · refine ((cmp A X hA hX).1 ?_).2 hd
    rw [Ha.lineAngle_self hAZ]
    exact lt_of_le_of_ne (Ha.lineAngle_mem Z A X).1 (Ne.symm h0)
  · refine ((cmp X C hX hC).1 ?_).2 hd
    rw [Ha.lineAngle_right hCA]
    exact lt_of_le_of_ne (Ha.lineAngle_mem Z A X).2 h0

/-- `euclid-optics-36` (Prop. 36): "The wheels of chariots sometimes appear circular, sometimes distorted."
Stated as its mathematics: for any circle there is an eye off its plane from which all diameters appear equal
(the wheel appears circular), and one from which two diameters appear unequal (distorted). -/
def c10 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (Z : Ha.P3) (r : ℝ), Ha.IsPlane S → Z ∈ S → 0 < r →
    (∃ E, E ∉ S ∧ ∀ X Y, Ha.OnCircle S Z r X → Ha.OnCircle S Z r Y →
      ∠ X E (Ha.opp Z X) = ∠ Y E (Ha.opp Z Y)) ∧
    (∃ E, E ∉ S ∧ ∃ X Y, Ha.OnCircle S Z r X ∧ Ha.OnCircle S Z r Y ∧
      ∠ X E (Ha.opp Z X) ≠ ∠ Y E (Ha.opp Z Y))

namespace Ha

theorem plane_basis {S : AffineSubspace ℝ P3} (hS : IsPlane S) :
    ∃ e0 e1 : P3, e0 ∈ S.direction ∧ e1 ∈ S.direction ∧ ‖e0‖ = 1 ∧ ‖e1‖ = 1 ∧ ⟪e0, e1⟫ = 0 := by
  let b := (stdOrthonormalBasis ℝ S.direction).reindex (finCongr hS)
  refine ⟨(b 0 : P3), (b 1 : P3), (b 0).2, (b 1).2, ?_, ?_, ?_⟩
  · exact b.orthonormal.1 0
  · exact b.orthonormal.1 1
  · exact b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)

theorem plane_normal {S : AffineSubspace ℝ P3} (hS : IsPlane S) : ∃ n : P3, ‖n‖ = 1 ∧ Perp S n := by
  have h := Submodule.finrank_add_finrank_orthogonal S.direction
  rw [show Module.finrank ℝ S.direction = 2 from hS, finrank_euclideanSpace_fin] at h
  have hne : S.directionᗮ ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at h; omega
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpos := norm_pos_iff.2 hn0
  refine ⟨‖n‖⁻¹ • n, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'], ?_⟩
  intro u hu
  rw [real_inner_smul_left, real_inner_comm, (Submodule.mem_orthogonal _ _).1 hn u hu, mul_zero]

end Ha

theorem c10_true : c10 := by
  intro S Z r hS hZ hr
  obtain ⟨n, hn1, hnp⟩ := Ha.plane_normal hS
  obtain ⟨e0, e1, he0, he1, hn0, hn1', h01⟩ := Ha.plane_basis hS
  have notin : ∀ w : Ha.P3, ⟪w, n⟫ ≠ 0 → w +ᵥ Z ∉ S := by
    intro w hw hm
    have hwd : w ∈ S.direction := by
      have := AffineSubspace.vsub_mem_direction hm hZ; rwa [vadd_vsub] at this
    exact hw (by rw [real_inner_comm]; exact hnp w hwd)
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn1]; norm_num
  have he0n : ⟪e0, n⟫ = 0 := by rw [real_inner_comm]; exact hnp e0 he0
  have he1n : ⟪e1, n⟫ = 0 := by rw [real_inner_comm]; exact hnp e1 he1
  constructor
  · refine ⟨n +ᵥ Z, notin n (by rw [hnn]; norm_num), fun X Y hX hY => ?_⟩
    rw [Ha.diam_pt, Ha.diam_pt]
    apply Ha.diam_eq_of
    · rw [Ha.nv, Ha.nv, hX.2, hY.2]
    · rw [vadd_vsub, real_inner_comm, hnp _ (AffineSubspace.vsub_mem_direction hX.1 hZ),
        real_inner_comm, hnp _ (AffineSubspace.vsub_mem_direction hY.1 hZ)]
  · set w : Ha.P3 := (2 * r) • n + r • e0
    have hwn : ⟪w, n⟫ = 2 * r := by
      simp only [w, inner_add_left, real_inner_smul_left, hnn, he0n]; ring
    have hE : w +ᵥ Z ∉ S := notin w (by rw [hwn]; positivity)
    refine ⟨w +ᵥ Z, hE, (r • e0) +ᵥ Z, (r • e1) +ᵥ Z, ?_, ?_, ?_⟩
    · exact ⟨AffineSubspace.vadd_mem_of_mem_direction (S.direction.smul_mem _ he0) hZ, by
        rw [dist_vadd_left, norm_smul, hn0, Real.norm_of_nonneg hr.le, mul_one]⟩
    · exact ⟨AffineSubspace.vadd_mem_of_mem_direction (S.direction.smul_mem _ he1) hZ, by
        rw [dist_vadd_left, norm_smul, hn1', Real.norm_of_nonneg hr.le, mul_one]⟩
    · intro heq
      have hX : (r • e0) +ᵥ Z ∈ S := AffineSubspace.vadd_mem_of_mem_direction (S.direction.smul_mem _ he0) hZ
      have hY : (r • e1) +ᵥ Z ∈ S := AffineSubspace.vadd_mem_of_mem_direction (S.direction.smul_mem _ he1) hZ
      rw [Ha.diam_pt, Ha.diam_pt] at heq
      have hnx : ‖((r • e0) +ᵥ Z) -ᵥ Z‖ = ‖((r • e1) +ᵥ Z) -ᵥ Z‖ := by
        rw [vadd_vsub, vadd_vsub, norm_smul, norm_smul, hn0, hn1']
      have hne0 : ⟪n, e0⟫ = 0 := by rw [real_inner_comm]; exact he0n
      have hne1 : ⟪n, e1⟫ = 0 := by rw [real_inner_comm]; exact he1n
      have he00 : ⟪e0, e0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn0]; norm_num
      have h10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm]; exact h01
      have hww : ‖(w +ᵥ Z) -ᵥ Z‖ ^ 2 = 5 * r ^ 2 := by
        rw [vadd_vsub, ← real_inner_self_eq_norm_sq]
        simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hnn,
          he0n, hne0, he00]
        ring
      have hxx : ‖((r • e0) +ᵥ Z) -ᵥ Z‖ ^ 2 = r ^ 2 := by
        rw [vadd_vsub, norm_smul, hn0, Real.norm_of_nonneg hr.le]; ring
      have hsq := Ha.diam_sq_of_eq hnx (by rw [hww, hxx]; intro h; nlinarith)
        (Ha.sub_ne_of_notin hE hX) (Ha.negsub_ne_of_notin hE hX hZ)
        (Ha.sub_ne_of_notin hE hY) (Ha.negsub_ne_of_notin hE hY hZ) heq
      have i1 : ⟪((r • e0) +ᵥ Z) -ᵥ Z, (w +ᵥ Z) -ᵥ Z⟫ = r ^ 2 := by
        rw [vadd_vsub, vadd_vsub]
        simp only [w, inner_add_right, real_inner_smul_left, real_inner_smul_right, hne0, he00, he0n]
        ring
      have i2 : ⟪((r • e1) +ᵥ Z) -ᵥ Z, (w +ᵥ Z) -ᵥ Z⟫ = 0 := by
        rw [vadd_vsub, vadd_vsub]
        simp only [w, inner_add_right, real_inner_smul_left, real_inner_smul_right, he1n, h10]
        ring
      rw [i1, i2] at hsq
      nlinarith [pow_pos hr 4]

/-- `euclid-optics-37` (Prop. 37): "There is a locus such that, the eye remaining fixed and the object seen being
moved, the object always appears equal." (The eye `A` and the object `BC` on a circle; the object moved round the
circle, as a chord of the same length with the eye kept on the same arc, appears equal; "the same will happen if
the eye stays at the centre of the circle and the object moves on the circumference.") -/
def c11 : Prop :=
  ∀ (A B C O : Pt), ¬ Collinear ℝ {A, B, C} → dist A O = dist B O → dist C O = dist B O →
    (∀ D E : Pt, dist D O = dist B O → dist E O = dist B O → dist D E = dist B C → A ≠ D → A ≠ E →
      (line[ℝ, B, C].SSameSide A O ↔ line[ℝ, D, E].SSameSide A O) → ∠ D A E = ∠ B A C) ∧
    (∀ D E : Pt, dist D O = dist B O → dist E O = dist B O → dist D E = dist B C → ∠ D O E = ∠ B O C)

/-- `euclid-optics-38` (Prop. 38): "There is a locus such that, the eye being moved and the object seen remaining
fixed, the object always appears equal." (On `BC` the segment of a circle `BZC` through the eye `Z`; the eye moved
to any `D` on the arc `BDC`, the angles are equal, being in the same segment.) -/
def c12 : Prop :=
  ∀ (B C Z D : Pt), ¬ Collinear ℝ {B, C, Z} → Cospherical ({B, C, Z, D} : Set Pt) →
    line[ℝ, B, C].SSameSide Z D → ∠ B D C = ∠ B Z C

theorem c12_true : c12 := by
  intro B C Z D hcol hcos hside
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have : Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
    ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation⟩
  have hZ := hside.left_notMem
  have hD := hside.right_notMem
  have hB : B ∈ line[ℝ, B, C] := left_mem_affineSpan_pair ℝ B C
  have hC : C ∈ line[ℝ, B, C] := right_mem_affineSpan_pair ℝ B C
  have hZB : Z ≠ B := fun h => hZ (h ▸ hB)
  have hZC : Z ≠ C := fun h => hZ (h ▸ hC)
  have hDB : D ≠ B := fun h => hD (h ▸ hB)
  have hDC : D ≠ C := fun h => hD (h ▸ hC)
  have hset : ({B, Z, D, C} : Set Pt) = {B, C, Z, D} := by ext; simp; tauto
  have h2 := (hset ▸ hcos : Cospherical ({B, Z, D, C} : Set Pt)).two_zsmul_oangle_eq hZB hZC hDB hDC
  have hsign := hside.oangle_sign_eq hB hC
  rcases Real.Angle.two_zsmul_eq_iff.1 h2 with h | h
  · rw [angle_eq_abs_oangle_toReal hDB.symm hDC.symm, angle_eq_abs_oangle_toReal hZB.symm hZC.symm, h]
  · exfalso
    have e : (∡ B Z C).sign = -(∡ B Z C).sign := by
      conv_lhs => rw [h]
      rw [Real.Angle.sign_add_pi, hsign]
    have hs : (∡ B Z C).sign = 0 := by
      revert e; cases (∡ B Z C).sign <;> decide
    apply hcol
    have := oangle_sign_eq_zero_iff_collinear.1 hs
    have hs2 : ({B, Z, C} : Set Pt) = {B, C, Z} := by ext; simp; tauto
    rwa [hs2] at this

/-- `euclid-optics-39` (Prop. 39): "If a magnitude is at right angles to the underlying plane, and the eye is
placed at some point of the plane, and the object is moved on the circumference of a circle having the eye as
centre, the object will always appear equal, moving parallel to its original position. ... And if a straight line
is set up at right angles from the centre `Γ`, and the eye is placed on it, and the object is moved along the
circumference of the circle being parallel to the line on which the eye is, it will always appear equal." -/
def c13 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (G : Ha.P3) (ρ : ℝ) (v : Ha.P3), Ha.IsPlane S → G ∈ S → 0 < ρ →
    v ≠ 0 → Ha.Perp S v →
      (∀ X Y, Ha.OnCircle S G ρ X → Ha.OnCircle S G ρ Y → ∠ X G (v +ᵥ X) = ∠ Y G (v +ᵥ Y)) ∧
      (∀ E, E ≠ G → Ha.Perp S (E -ᵥ G) → ∀ X Y, Ha.OnCircle S G ρ X → Ha.OnCircle S G ρ Y →
        ∠ X E (v +ᵥ X) = ∠ Y E (v +ᵥ Y))

namespace Ha

theorem dist_eq_of_sq {a b c d : P3} (h : ‖a -ᵥ b‖ ^ 2 = ‖c -ᵥ d‖ ^ 2) : dist a b = dist c d := by
  rw [← nv, ← nv]; exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem g13 {S : AffineSubspace ℝ P3} {G : P3} {ρ : ℝ} {v : P3} (hG : G ∈ S) (hv : Perp S v) (E : P3)
    (hE : Perp S (E -ᵥ G)) (X : P3) (hX : OnCircle S G ρ X) :
    ‖X -ᵥ E‖ ^ 2 = ρ ^ 2 + ‖E -ᵥ G‖ ^ 2 ∧ ‖(v +ᵥ X) -ᵥ E‖ ^ 2 = ρ ^ 2 + ‖v - (E -ᵥ G)‖ ^ 2 := by
  have hx : X -ᵥ G ∈ S.direction := AffineSubspace.vsub_mem_direction hX.1 hG
  have hnx : ‖X -ᵥ G‖ = ρ := by rw [nv, hX.2]
  have i1 : ⟪X -ᵥ G, E -ᵥ G⟫ = 0 := by rw [real_inner_comm]; exact hE _ hx
  have i2 : ⟪X -ᵥ G, v⟫ = 0 := by rw [real_inner_comm]; exact hv _ hx
  constructor
  · rw [← vsub_sub_vsub_cancel_right X E G, norm_sub_sq_real, i1, hnx]; ring
  · rw [vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right X E G,
      show v + (X -ᵥ G - (E -ᵥ G)) = (X -ᵥ G) + (v - (E -ᵥ G)) by abel, norm_add_sq_real,
      inner_sub_right, i1, i2, hnx]; ring

theorem g13' {S : AffineSubspace ℝ P3} {G : P3} {ρ : ℝ} {v : P3} (hG : G ∈ S) (hv : Perp S v) (E : P3)
    (hE : Perp S (E -ᵥ G)) (X Y : P3) (hX : OnCircle S G ρ X) (hY : OnCircle S G ρ Y) :
    ∠ X E (v +ᵥ X) = ∠ Y E (v +ᵥ Y) := by
  obtain ⟨a1, a2⟩ := g13 hG hv E hE X hX
  obtain ⟨b1, b2⟩ := g13 hG hv E hE Y hY
  apply sss
  · exact dist_eq_of_sq (by rw [a1, b1])
  · exact dist_eq_of_sq (by rw [a2, b2])
  · rw [dist_comm, dist_vadd_left, dist_comm, dist_vadd_left]

end Ha

theorem c13_true : c13 := by
  intro S G ρ v hS hG hρ hv0 hv
  refine ⟨fun X Y hX hY => ?_, fun E _ hE X Y hX hY => Ha.g13' hG hv E hE X Y hX hY⟩
  have h0 : Ha.Perp S (G -ᵥ G) := by intro u _; simp
  exact Ha.g13' hG hv G h0 X Y hX hY

/-- `euclid-optics-40` (Prop. 40): "If the object is not at right angles to the underlying plane, and is moved on
the circumference of a circle, being equal to the radius, it will appear sometimes equal to itself, sometimes
unequal, moving parallel to its original position." (The eye `E` is at the centre.) -/
def c14 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (E : Ha.P3) (r : ℝ) (v : Ha.P3), Ha.IsPlane S → E ∈ S → 0 < r →
    ‖v‖ = r → v ∉ S.direction → ¬ Ha.Perp S v →
      (∃ X Y, Ha.OnCircle S E r X ∧ Ha.OnCircle S E r Y ∧ X ≠ Y ∧ ∠ X E (v +ᵥ X) = ∠ Y E (v +ᵥ Y)) ∧
      (∃ X Y, Ha.OnCircle S E r X ∧ Ha.OnCircle S E r Y ∧ ∠ X E (v +ᵥ X) ≠ ∠ Y E (v +ᵥ Y))

namespace Ha

/-- Prop. 40: the apparent size decreases as `⟪EX, v⟫` increases. -/
theorem c14mono {S : AffineSubspace ℝ P3} {E : P3} {r : ℝ} {v : P3} (hE : E ∈ S) (hr : 0 < r)
    (hv : ‖v‖ = r) (hvd : v ∉ S.direction) {X Y : P3} (hX : OnCircle S E r X)
    (hY : OnCircle S E r Y) :
    (⟪X -ᵥ E, v⟫ < ⟪Y -ᵥ E, v⟫ → ∠ Y E (v +ᵥ Y) < ∠ X E (v +ᵥ X)) ∧
    (⟪X -ᵥ E, v⟫ = ⟪Y -ᵥ E, v⟫ → ∠ X E (v +ᵥ X) = ∠ Y E (v +ᵥ Y)) := by
  have key : ∀ W, OnCircle S E r W → -r ^ 2 < ⟪W -ᵥ E, v⟫ ∧
      ‖(v +ᵥ W) -ᵥ E‖ ^ 2 = 2 * r ^ 2 + 2 * ⟪W -ᵥ E, v⟫ ∧
      Real.cos (∠ W E (v +ᵥ W)) * (r * ‖(v +ᵥ W) -ᵥ E‖) = r ^ 2 + ⟪W -ᵥ E, v⟫ := by
    intro W hW
    have hw : W -ᵥ E ∈ S.direction := AffineSubspace.vsub_mem_direction hW.1 hE
    have hnw : ‖W -ᵥ E‖ = r := by rw [nv, hW.2]
    have hlow : -r ^ 2 < ⟪W -ᵥ E, v⟫ := by
      have h1 : -(‖W -ᵥ E‖ * ‖v‖) ≤ ⟪W -ᵥ E, v⟫ := by
        have := abs_real_inner_le_norm (W -ᵥ E) v; linarith [neg_abs_le ⟪W -ᵥ E, v⟫]
      rcases h1.lt_or_eq with h1 | h1
      · rw [hnw, hv] at h1; linarith
      · exfalso
        have hw0 : W -ᵥ E ≠ 0 := by rw [← norm_pos_iff, hnw]; exact hr
        have hv0 : v ≠ 0 := by rw [← norm_pos_iff, hv]; exact hr
        have hπ := (InnerProductGeometry.inner_eq_neg_mul_norm_iff_angle_eq_pi hw0 hv0).1 h1.symm
        obtain ⟨_, c, _, hc⟩ := InnerProductGeometry.angle_eq_pi_iff.1 hπ
        exact hvd (hc ▸ S.direction.smul_mem c hw)
    have he : (v +ᵥ W) -ᵥ E = (W -ᵥ E) + v := by rw [vadd_vsub_assoc, add_comm]
    have hn2 : ‖(v +ᵥ W) -ᵥ E‖ ^ 2 = 2 * r ^ 2 + 2 * ⟪W -ᵥ E, v⟫ := by
      rw [he, norm_add_sq_real, hnw, hv]; ring
    refine ⟨hlow, hn2, ?_⟩
    have hpos : 0 < ‖(v +ᵥ W) -ᵥ E‖ := by
      have : 0 < ‖(v +ᵥ W) -ᵥ E‖ ^ 2 := by rw [hn2]; nlinarith
      exact pos_of_sq (norm_nonneg _) this
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, hnw, div_mul_cancel₀ _ (by positivity), he,
      inner_add_right, real_inner_self_eq_norm_sq, hnw]
  obtain ⟨lX, nX, cX⟩ := key X hX
  obtain ⟨lY, nY, cY⟩ := key Y hY
  constructor
  · intro hlt
    apply lt_of_cos (mem_Icc_angle _ _ _) (mem_Icc_angle _ _ _)
    set p := ‖(v +ᵥ X) -ᵥ E‖
    set q := ‖(v +ᵥ Y) -ᵥ E‖
    set a := Real.cos (∠ X E (v +ᵥ X))
    set b := Real.cos (∠ Y E (v +ᵥ Y))
    have hp : 0 < p := by
      have : 0 < p ^ 2 := by rw [nX]; nlinarith
      exact pos_of_sq (norm_nonneg _) this
    have hq : 0 < q := by
      have : 0 < q ^ 2 := by rw [nY]; nlinarith
      exact pos_of_sq (norm_nonneg _) this
    have ha : a * a * (2 * r ^ 2) = r ^ 2 + ⟪X -ᵥ E, v⟫ := by
      have : (a * (r * p)) ^ 2 = (r ^ 2 + ⟪X -ᵥ E, v⟫) ^ 2 := by rw [cX]
      have e : (a * (r * p)) ^ 2 = a * a * r ^ 2 * p ^ 2 := by ring
      rw [e, nX] at this
      have h0 : 0 < r ^ 2 + ⟪X -ᵥ E, v⟫ := by linarith
      have : a * a * r ^ 2 * (2 * (r ^ 2 + ⟪X -ᵥ E, v⟫)) = (r ^ 2 + ⟪X -ᵥ E, v⟫) * (r ^ 2 + ⟪X -ᵥ E, v⟫) := by
        rw [← sq]; linarith
      have := mul_right_cancel₀ h0.ne' (by linarith : a * a * (2 * r ^ 2) * (r ^ 2 + ⟪X -ᵥ E, v⟫) = (r ^ 2 + ⟪X -ᵥ E, v⟫) * (r ^ 2 + ⟪X -ᵥ E, v⟫))
      exact this
    have hb : b * b * (2 * r ^ 2) = r ^ 2 + ⟪Y -ᵥ E, v⟫ := by
      have : (b * (r * q)) ^ 2 = (r ^ 2 + ⟪Y -ᵥ E, v⟫) ^ 2 := by rw [cY]
      have e : (b * (r * q)) ^ 2 = b * b * r ^ 2 * q ^ 2 := by ring
      rw [e, nY] at this
      have h0 : 0 < r ^ 2 + ⟪Y -ᵥ E, v⟫ := by linarith
      have := mul_right_cancel₀ h0.ne' (by linarith : b * b * (2 * r ^ 2) * (r ^ 2 + ⟪Y -ᵥ E, v⟫) = (r ^ 2 + ⟪Y -ᵥ E, v⟫) * (r ^ 2 + ⟪Y -ᵥ E, v⟫))
      exact this
    have ha0 : 0 < a := by
      by_contra h; push Not at h
      have : a * (r * p) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    have hb0 : 0 < b := by
      by_contra h; push Not at h
      have : b * (r * q) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    have : a * a < b * b := by
      have h2 : 0 < 2 * r ^ 2 := by positivity
      by_contra h; push Not at h
      nlinarith [mul_le_mul_of_nonneg_right h h2.le]
    nlinarith
  · intro he
    apply sss
    · rw [hX.2, hY.2]
    · exact dist_eq_of_sq (by rw [nX, nY, he])
    · rw [dist_comm, dist_vadd_left, dist_comm, dist_vadd_left]

end Ha

theorem c14_true : c14 := by
  intro S E r v hS hE hr hv hvd hnp
  have circ : ∀ u : Ha.P3, u ∈ S.direction → u ≠ 0 →
      Ha.OnCircle S E r ((r / ‖u‖) • u +ᵥ E) ∧ Ha.OnCircle S E r (-((r / ‖u‖) • u) +ᵥ E) := by
    intro u hu hu0
    have hpos := norm_pos_iff.2 hu0
    refine ⟨⟨AffineSubspace.vadd_mem_of_mem_direction (S.direction.smul_mem _ hu) hE, ?_⟩,
      ⟨AffineSubspace.vadd_mem_of_mem_direction (S.direction.neg_mem (S.direction.smul_mem _ hu)) hE, ?_⟩⟩
    · rw [dist_vadd_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
    · rw [dist_vadd_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hpos.ne']
  constructor
  · obtain ⟨e0, e1, he0, he1, hn0, hn1, h01⟩ := Ha.plane_basis hS
    have h10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm]; exact h01
    have hq : ∃ q : Ha.P3, q ∈ S.direction ∧ q ≠ 0 ∧ ⟪q, v⟫ = 0 := by
      by_cases hz : ⟪v, e0⟫ = 0 ∧ ⟪v, e1⟫ = 0
      · refine ⟨e0, he0, by rw [← norm_pos_iff, hn0]; norm_num, by rw [real_inner_comm]; exact hz.1⟩
      · refine ⟨⟪v, e1⟫ • e0 - ⟪v, e0⟫ • e1,
          S.direction.sub_mem (S.direction.smul_mem _ he0) (S.direction.smul_mem _ he1), ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun z => ⟪z, e0⟫) h0
          have h2 := congrArg (fun z => ⟪z, e1⟫) h0
          simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn0, hn1, h01,
            h10, inner_zero_left] at h1 h2
          apply hz; constructor <;> nlinarith
        · simp only [inner_sub_left, real_inner_smul_left, real_inner_comm v e0, real_inner_comm v e1]
          ring
    obtain ⟨q, hqd, hq0, hqv⟩ := hq
    obtain ⟨hX, hY⟩ := circ q hqd hq0
    refine ⟨_, _, hX, hY, ?_, (Ha.c14mono hE hr hv hvd hX hY).2 ?_⟩
    · intro h
      have := congrArg (· -ᵥ E) h
      simp only [vadd_vsub] at this
      have h2 : (2 * (r / ‖q‖)) • q = 0 := by rw [mul_smul, two_smul]; nth_rewrite 2 [this]; simp
      rcases smul_eq_zero.1 h2 with h3 | h3
      · have := norm_pos_iff.2 hq0; have : 0 < r / ‖q‖ := by positivity
        linarith
      · exact hq0 h3
    · rw [vadd_vsub, vadd_vsub, inner_neg_left, real_inner_smul_left, hqv]; ring
  · unfold Ha.Perp at hnp; push Not at hnp
    obtain ⟨u, hu, huv⟩ := hnp
    have hu0 : u ≠ 0 := by rintro rfl; simp at huv
    obtain ⟨hX, hY⟩ := circ u hu hu0
    refine ⟨_, _, hX, hY, ?_⟩
    have hpos := norm_pos_iff.2 hu0
    have hc : 0 < r / ‖u‖ := by positivity
    rcases lt_or_gt_of_ne (show ⟪(r / ‖u‖) • u, v⟫ ≠ ⟪-((r / ‖u‖) • u), v⟫ by
      rw [inner_neg_left, real_inner_smul_left, real_inner_comm]
      intro h; have : r / ‖u‖ * ⟪v, u⟫ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact huv h) with h | h
    · have := (Ha.c14mono hE hr hv hvd hX hY).1 (by rw [vadd_vsub, vadd_vsub]; exact h)
      exact ne_of_gt this
    · have := (Ha.c14mono hE hr hv hvd hY hX).1 (by rw [vadd_vsub, vadd_vsub]; exact h)
      exact ne_of_lt this

/-- `euclid-optics-40c` (Prop. 40, corollary): "And it is clear from the lemma proved before that it will appear
least at `A`, greatest at the point diametrically opposite `A`, and equal at points equally distant on either
side of `A`." (`E` the eye at the centre, `EΓ` drawn parallel and equal to the object, `H` the foot of the
perpendicular from `Γ` to the plane, `A` where `EH` produced meets the circumference.) -/
def c15 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (E H A : Ha.P3) (r : ℝ) (v : Ha.P3), Ha.IsPlane S → E ∈ S → 0 < r →
    ‖v‖ = r → v ∉ S.direction → ¬ Ha.Perp S v → H ∈ S → Ha.Perp S ((v +ᵥ E) -ᵥ H) →
    Ha.OnCircle S E r A → ∠ A E H = 0 →
      (∀ X, Ha.OnCircle S E r X → X ≠ A → ∠ A E (v +ᵥ A) < ∠ X E (v +ᵥ X)) ∧
      (∀ X, Ha.OnCircle S E r X → X ≠ Ha.opp E A →
        ∠ X E (v +ᵥ X) < ∠ (Ha.opp E A) E (v +ᵥ Ha.opp E A)) ∧
      (∀ X Y, Ha.OnCircle S E r X → Ha.OnCircle S E r Y → ∠ X E A = ∠ Y E A →
        ∠ X E (v +ᵥ X) = ∠ Y E (v +ᵥ Y))

theorem c15_true : c15 := by
  intro S E H A r v hS hE hr hv hvd hnp hH hHp hA hAH
  obtain ⟨ha0, ρ, hρ, hρa⟩ := InnerProductGeometry.angle_eq_zero_iff.1 hAH
  have hnA : ‖A -ᵥ E‖ = r := by rw [Ha.nv, hA.2]
  -- `⟪x, v⟫ = ρ ⟪x, a⟫` for `x` in the plane
  have ht : ∀ X, Ha.OnCircle S E r X → ⟪X -ᵥ E, v⟫ = ρ * ⟪X -ᵥ E, A -ᵥ E⟫ := by
    intro X hX
    have hx := AffineSubspace.vsub_mem_direction hX.1 hE
    have : v = ((v +ᵥ E) -ᵥ H) + (H -ᵥ E) := by rw [vsub_add_vsub_cancel, vadd_vsub]
    rw [this, inner_add_right, real_inner_comm, hHp _ hx, zero_add, show H -ᵥ E = ρ • (A -ᵥ E) from hρa,
      real_inner_smul_right]
  have hoA : Ha.OnCircle S E r (Ha.opp E A) :=
    ⟨Ha.opp_mem hE hA.1, by rw [← Ha.nv, Ha.opp_vsub, norm_neg, hnA]⟩
  have cs : ∀ X, Ha.OnCircle S E r X → -r ^ 2 ≤ ⟪X -ᵥ E, A -ᵥ E⟫ ∧ ⟪X -ᵥ E, A -ᵥ E⟫ ≤ r ^ 2 := by
    intro X hX
    have := abs_real_inner_le_norm (X -ᵥ E) (A -ᵥ E)
    rw [hnA, Ha.nv, hX.2] at this
    constructor <;> nlinarith [abs_le.1 this]
  have hx0 : ∀ X, Ha.OnCircle S E r X → X -ᵥ E ≠ 0 := by
    intro X hX; rw [← norm_pos_iff, Ha.nv, hX.2]; exact hr
  refine ⟨fun X hX hXA => ?_, fun X hX hXo => ?_, fun X Y hX hY he => ?_⟩
  · apply (Ha.c14mono hE hr hv hvd hX hA).1
    rw [ht X hX, ht A hA, real_inner_self_eq_norm_sq, hnA]
    apply mul_lt_mul_of_pos_left _ hρ
    rcases (cs X hX).2.lt_or_eq with h | h
    · exact h
    · exfalso
      have h' : ⟪X -ᵥ E, A -ᵥ E⟫ = ‖X -ᵥ E‖ * ‖A -ᵥ E‖ := by rw [h, hnA, Ha.nv, hX.2]; ring
      have h0 := (InnerProductGeometry.inner_eq_mul_norm_iff_angle_eq_zero (hx0 X hX) ha0).1 h'
      obtain ⟨_, c, hc, hca⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h0
      have : c = 1 := by
        have := congrArg norm hca
        rw [norm_smul, Real.norm_of_nonneg hc.le, hnA, Ha.nv, hX.2] at this
        field_simp at this; linarith
      rw [this, one_smul] at hca
      exact hXA (vsub_left_cancel hca).symm
  · apply (Ha.c14mono hE hr hv hvd hoA hX).1
    rw [ht X hX, ht _ hoA, Ha.opp_vsub, inner_neg_left, real_inner_self_eq_norm_sq, hnA]
    apply mul_lt_mul_of_pos_left _ hρ
    rcases (cs X hX).1.lt_or_eq with h | h
    · linarith
    · exfalso
      have h' : ⟪X -ᵥ E, A -ᵥ E⟫ = -(‖X -ᵥ E‖ * ‖A -ᵥ E‖) := by rw [← h, hnA, Ha.nv, hX.2]; ring
      have h0 := (InnerProductGeometry.inner_eq_neg_mul_norm_iff_angle_eq_pi (hx0 X hX) ha0).1 h'
      obtain ⟨_, c, hc, hca⟩ := InnerProductGeometry.angle_eq_pi_iff.1 h0
      have : c = -1 := by
        have := congrArg norm hca
        rw [norm_smul, Real.norm_of_nonpos hc.le, hnA, Ha.nv, hX.2] at this
        field_simp at this; linarith
      rw [this, neg_one_smul] at hca
      apply hXo
      have : Ha.opp E A -ᵥ E = X -ᵥ E := by rw [Ha.opp_vsub, hca, neg_neg]
      exact (vsub_left_cancel this).symm
  · apply (Ha.c14mono hE hr hv hvd hX hY).2
    rw [ht X hX, ht Y hY]
    congr 1
    have hc := congrArg Real.cos he
    simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, Ha.nv, hX.2, hY.2] at hc
    rw [hA.2] at hc
    have : r * r ≠ 0 := by positivity
    field_simp at hc
    linarith

/-- `euclid-optics-41` (Prop. 41): "If the object is at right angles to the underlying plane, and the eye is
moved on the circumference of a circle having as centre the point at which the magnitude meets the plane, the
object will always appear equal." -/
def c16 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (A B : Ha.P3), Ha.IsPlane S → B ∈ S → A ≠ B → Ha.Perp S (A -ᵥ B) →
    ∀ ρ : ℝ, 0 < ρ → ∀ X Y, Ha.OnCircle S B ρ X → Ha.OnCircle S B ρ Y → ∠ A X B = ∠ A Y B

theorem c16_true : c16 := by
  intro S A B hS hB hAB hp ρ hρ X Y hX hY
  have k : ∀ W, Ha.OnCircle S B ρ W → ‖A -ᵥ W‖ ^ 2 = ‖A -ᵥ B‖ ^ 2 + ρ ^ 2 := by
    intro W hW
    have hw := AffineSubspace.vsub_mem_direction hB hW.1
    have hnw : ‖B -ᵥ W‖ = ρ := by rw [Ha.nv, dist_comm, hW.2]
    rw [← vsub_add_vsub_cancel A B W, norm_add_sq_real, hp _ hw, hnw]; ring
  apply Ha.sss
  · exact Ha.dist_eq_of_sq (by rw [k X hX, k Y hY])
  · rw [dist_comm, hX.2, dist_comm, hY.2]
  · rfl

/-- `euclid-optics-42` (Prop. 42): "The object remaining fixed and the eye being moved along a straight line
oblique to the magnitude seen, the object appears sometimes equal, sometimes unequal." (`BA` produced meets the
line `ΓΔ` at `Γ`; the eye moves on it; "oblique": the line is not at right angles to `ΓB`.) -/
def c17 : Prop :=
  ∀ A B C D : Pt, Sbtw ℝ C A B → D ≠ C → 0 < ∠ D C B → ∠ D C B < π → ∠ D C B ≠ π / 2 →
    (∃ P Q, Ha.OnRay C D P ∧ Ha.OnRay C D Q ∧ P ≠ Q ∧ ∠ A P B = ∠ A Q B) ∧
    (∃ P Q, Ha.OnRay C D P ∧ Ha.OnRay C D Q ∧ ∠ A P B ≠ ∠ A Q B)

/-- `euclid-optics-42m` (Prop. 42, continued): "It is clear that when the eye moves along `EΓ` the object appears
unequal, and greatest at the position `E` (`ΓE` the mean proportional between `BΓ`, `ΓA`), and always greater at
the position nearer to it on either of the lines `EΔ`, `EΓ`, and equal at `Z` and `Δ` and the points taken
similarly to them, because the angles are in the same segment." -/
def c18 : Prop :=
  ∀ A B C D E : Pt, Sbtw ℝ C A B → D ≠ C → 0 < ∠ D C B → ∠ D C B < π → ∠ D C B ≠ π / 2 → Ha.OnRay C D E →
    dist C E ^ 2 = dist C A * dist C B →
      (∀ P, Ha.OnRay C D P → P ≠ E → ∠ A P B < ∠ A E B) ∧
      (∀ P Q, Ha.OnRay C D P → Ha.OnRay C D Q →
        ((dist C P ≤ dist C E ∧ dist C Q ≤ dist C E) ∨ (dist C E ≤ dist C P ∧ dist C E ≤ dist C Q)) →
        dist P E < dist Q E → ∠ A Q B < ∠ A P B) ∧
      (∀ P Q, Ha.OnRay C D P → Ha.OnRay C D Q → dist C P * dist C Q = dist C A * dist C B →
        ∠ A P B = ∠ A Q B)

namespace Ha

theorem ray_dist {C : Pt} (u : Pt) {t : ℝ} (ht : 0 ≤ t) : dist C (t • u +ᵥ C) = t * ‖u‖ := by
  rw [dist_comm, dist_vadd_left, norm_smul, Real.norm_of_nonneg ht]

theorem ray_core {A B C D : Pt} (hS : Sbtw ℝ C A B) (hD : D ≠ C) (h1 : 0 < ∠ D C B)
    (h2 : ∠ D C B < π) :
    ∃ Φ : ℝ → ℝ, StrictAnti Φ ∧ 0 < dist C A ∧ dist C A < dist C B ∧
      ∀ t : ℝ, 0 < t → ∠ A (t • (D -ᵥ C) +ᵥ C) B =
        Φ (dist C (t • (D -ᵥ C) +ᵥ C) + dist C A * dist C B / dist C (t • (D -ᵥ C) +ᵥ C)) := by
  obtain ⟨⟨μ, ⟨hμ0, hμ1⟩, hμ⟩, hAC, hAB⟩ := hS
  set q := B -ᵥ C
  set u := D -ᵥ C
  have hp : A -ᵥ C = μ • q := by rw [← hμ, AffineMap.lineMap_vsub_left]
  have hμ0' : μ ≠ 0 := by
    rintro rfl; apply hAC; rw [← vsub_eq_zero_iff_eq, hp, zero_smul]
  have hμ1' : μ ≠ 1 := by
    rintro rfl; apply hAB; rw [← vsub_left_cancel_iff (p := C), hp, one_smul]
  have hm0 : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμ0')
  have hm1 : μ < 1 := lt_of_le_of_ne hμ1 hμ1'
  have hq0 : q ≠ 0 := by
    intro h; apply hAC; rw [← vsub_eq_zero_iff_eq, hp, h, smul_zero]
  have hu0 : u ≠ 0 := vsub_ne_zero.2 hD
  have hQ := norm_pos_iff.2 hq0
  have hU := norm_pos_iff.2 hu0
  set I := ⟪u, q⟫
  have hI1 : I < ‖u‖ * ‖q‖ := by
    rcases (real_inner_le_norm u q).lt_or_eq with h | h
    · exact h
    · exfalso
      have := (InnerProductGeometry.inner_eq_mul_norm_iff_angle_eq_zero hu0 hq0).1 h
      have h0 : ∠ D C B = 0 := this
      linarith
  have hI2 : -(‖u‖ * ‖q‖) < I := by
    have h0 : -(‖u‖ * ‖q‖) ≤ I := by
      have := abs_real_inner_le_norm u q; linarith [neg_abs_le I]
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have := (InnerProductGeometry.inner_eq_neg_mul_norm_iff_angle_eq_pi hu0 hq0).1 h.symm
      have h0 : ∠ D C B = π := this
      linarith
  set G := ‖q‖ ^ 2 * ‖u‖ ^ 2 - I ^ 2
  have hG : 0 < G := by nlinarith
  set K := (1 - μ) * √G
  have hK : 0 < K := mul_pos (by linarith) (Real.sqrt_pos.2 hG)
  have dA : dist C A = μ * ‖q‖ := by
    rw [dist_comm, ← nv2, hp, norm_smul, Real.norm_of_nonneg hm0.le]
  have dB : dist C B = ‖q‖ := by rw [dist_comm, ← nv2]
  refine ⟨fun z => π / 2 - Real.arctan ((‖u‖ * z - (1 + μ) * I) / K), ?_, ?_, ?_, ?_⟩
  · intro z1 z2 hz
    simp only
    have : (‖u‖ * z1 - (1 + μ) * I) / K < (‖u‖ * z2 - (1 + μ) * I) / K := by
      apply div_lt_div_of_pos_right _ hK; nlinarith
    linarith [Real.arctan_strictMono this]
  · rw [dA]; positivity
  · rw [dA, dB]; nlinarith
  · intro t ht
    simp only
    rw [ray_dist u ht.le, dA, dB]
    have ex : A -ᵥ (t • u +ᵥ C) = μ • q - t • u := by
      rw [← vsub_sub_vsub_cancel_right A (t • u +ᵥ C) C, hp, vadd_vsub]
    have ey : B -ᵥ (t • u +ᵥ C) = q - t • u := by
      rw [← vsub_sub_vsub_cancel_right B (t • u +ᵥ C) C, vadd_vsub]
    have hqu : ⟪q, u⟫ = I := real_inner_comm _ _
    have nq : ⟪q, q⟫ = ‖q‖ ^ 2 := real_inner_self_eq_norm_sq q
    have nu : ⟪u, u⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
    have ixy : ⟪μ • q - t • u, q - t • u⟫ = μ * ‖q‖ ^ 2 - (1 + μ) * t * I + t ^ 2 * ‖u‖ ^ 2 := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hqu, nq,
        nu]
      ring
    have nx : ‖μ • q - t • u‖ ^ 2 = μ ^ 2 * ‖q‖ ^ 2 - 2 * μ * t * I + t ^ 2 * ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hqu, nq,
        nu]
      ring
    have ny : ‖q - t • u‖ ^ 2 = ‖q‖ ^ 2 - 2 * t * I + t ^ 2 * ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hqu, nq,
        nu]
      ring
    have hk : 0 < t * K := mul_pos ht hK
    show InnerProductGeometry.angle (A -ᵥ (t • u +ᵥ C)) (B -ᵥ (t • u +ᵥ C)) = _
    rw [ex, ey, angle_arctan hk (by
      rw [nx, ny, ixy, mul_pow, mul_pow, Real.sq_sqrt hG.le]; ring), ixy]
    congr 2
    rw [div_eq_div_iff (by positivity) hK.ne']
    field_simp
    ring

end Ha

theorem c18_true : c18 := by
  intro A B C D E hS hD h1 h2 _ hE hEm
  obtain ⟨Φ, hΦ, ha, hab, hΦeq⟩ := Ha.ray_core hS hD h1 h2
  set m := dist C A * dist C B
  have hm : 0 < m := mul_pos ha (by linarith)
  have hU : 0 < ‖D -ᵥ C‖ := norm_pos_iff.2 (vsub_ne_zero.2 hD)
  obtain ⟨tE, htE, rfl⟩ := hE
  set sE := dist C (tE • (D -ᵥ C) +ᵥ C)
  have hsE : sE = tE * ‖D -ᵥ C‖ := Ha.ray_dist _ htE.le
  have hsE0 : 0 < sE := by rw [hsE]; exact mul_pos htE hU
  have dPE : ∀ t : ℝ, 0 < t → dist (t • (D -ᵥ C) +ᵥ C) (tE • (D -ᵥ C) +ᵥ C) =
      |dist C (t • (D -ᵥ C) +ᵥ C) - sE| := by
    intro t ht
    rw [hsE, Ha.ray_dist _ ht.le, dist_eq_norm_vsub Pt, vadd_vsub_vadd_cancel_right, ← sub_smul,
      norm_smul, Real.norm_eq_abs, ← abs_of_pos hU, ← abs_mul, abs_of_pos hU, sub_mul]
  have g_eq : ∀ s, 0 < s → s + m / s - (sE + m / sE) = (s - sE) ^ 2 / s := by
    intro s hs; rw [← hEm]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rintro P ⟨t, ht, rfl⟩ hne
    rw [hΦeq t ht, hΦeq tE htE]
    apply hΦ
    set s := dist C (t • (D -ᵥ C) +ᵥ C)
    have hs : s = t * ‖D -ᵥ C‖ := Ha.ray_dist _ ht.le
    have hs0 : 0 < s := by rw [hs]; positivity
    have hne' : s ≠ sE := by
      intro h; apply hne; rw [hs, hsE] at h
      rw [mul_right_cancel₀ hU.ne' h]
    have := g_eq s hs0
    have : 0 < (s - sE) ^ 2 / s := by
      have : 0 < (s - sE) ^ 2 := by positivity
      positivity
    linarith
  · rintro P Q ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩ hside hlt
    rw [hΦeq t ht, hΦeq t' ht']
    apply hΦ
    rw [dPE t ht, dPE t' ht'] at hlt
    set s := dist C (t • (D -ᵥ C) +ᵥ C)
    set s' := dist C (t' • (D -ᵥ C) +ᵥ C)
    have hs0 : 0 < s := by
      have e : s = t * ‖D -ᵥ C‖ := Ha.ray_dist _ ht.le
      rw [e]; exact mul_pos ht hU
    have hs0' : 0 < s' := by
      have e : s' = t' * ‖D -ᵥ C‖ := Ha.ray_dist _ ht'.le
      rw [e]; exact mul_pos ht' hU
    have key : s' + m / s' - (s + m / s) = (s' - s) * (s * s' - m) / (s * s') := by
      field_simp; ring
    have hpos : 0 < (s' - s) * (s * s' - m) / (s * s') := by
      apply div_pos _ (by positivity)
      rcases hside with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hlt
        have : s' < s := by linarith
        have : s * s' < m := by rw [← hEm]; nlinarith
        nlinarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hlt
        have : s < s' := by linarith
        have : m < s * s' := by rw [← hEm]; nlinarith
        nlinarith
    linarith
  · rintro P Q ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩ hPQ
    rw [hΦeq t ht, hΦeq t' ht']
    congr 1
    have hs0 : 0 < dist C (t • (D -ᵥ C) +ᵥ C) := by rw [Ha.ray_dist _ ht.le]; exact mul_pos ht hU
    have hs0' : 0 < dist C (t' • (D -ᵥ C) +ᵥ C) := by rw [Ha.ray_dist _ ht'.le]; exact mul_pos ht' hU
    rw [← hPQ]; field_simp; ring

theorem c17_true : c17 := by
  intro A B C D hS hD h1 h2 _
  obtain ⟨Φ, hΦ, ha, hab, hΦeq⟩ := Ha.ray_core hS hD h1 h2
  have hU : 0 < ‖D -ᵥ C‖ := norm_pos_iff.2 (vsub_ne_zero.2 hD)
  set a := dist C A
  set b := dist C B
  have pt : ∀ s, 0 < s → Ha.OnRay C D ((s / ‖D -ᵥ C‖) • (D -ᵥ C) +ᵥ C) ∧
      dist C ((s / ‖D -ᵥ C‖) • (D -ᵥ C) +ᵥ C) = s ∧
      ∠ A ((s / ‖D -ᵥ C‖) • (D -ᵥ C) +ᵥ C) B = Φ (s + a * b / s) := by
    intro s hs
    have ht : 0 < s / ‖D -ᵥ C‖ := by positivity
    have hd : dist C ((s / ‖D -ᵥ C‖) • (D -ᵥ C) +ᵥ C) = s := by
      rw [Ha.ray_dist _ ht.le, div_mul_cancel₀ _ hU.ne']
    refine ⟨⟨_, ht, rfl⟩, hd, ?_⟩
    rw [hΦeq _ ht, hd]
  have hb : 0 < b := by linarith
  obtain ⟨p1, d1, e1⟩ := pt a ha
  obtain ⟨p2, d2, e2⟩ := pt b hb
  obtain ⟨p3, _, e3⟩ := pt (2 * b) (by positivity)
  constructor
  · refine ⟨_, _, p1, p2, ?_, ?_⟩
    · intro h; rw [h] at d1; rw [d1] at d2; linarith
    · rw [e1, e2]; congr 1; field_simp; ring
  · refine ⟨_, _, p1, p3, ?_⟩
    rw [e1, e3]
    intro h
    have := hΦ.injective h
    field_simp at this
    nlinarith

/-- `euclid-optics-43` (Prop. 43): "The same will happen if the straight line is parallel to the magnitude seen."
(The eye moving on a line parallel to the object, the object appears sometimes equal, sometimes unequal.) -/
def c19 : Prop :=
  ∀ A B F : Pt, A ≠ B → F ∉ line[ℝ, A, B] →
    (∃ P Q, Ha.OnParallel A B F P ∧ Ha.OnParallel A B F Q ∧ P ≠ Q ∧ ∠ A P B = ∠ A Q B) ∧
    (∃ P Q, Ha.OnParallel A B F P ∧ Ha.OnParallel A B F Q ∧ ∠ A P B ≠ ∠ A Q B)

theorem c19_true : c19 := by
  intro A B F hAB hF
  set v := B -ᵥ A
  have hv : v ≠ 0 := vsub_ne_zero.2 hAB.symm
  have hV : 0 < ‖v‖ := norm_pos_iff.2 hv
  set κ := ⟪F -ᵥ A, v⟫ / ‖v‖ ^ 2
  set n := (F -ᵥ A) - κ • v
  have hvn : ⟪v, n⟫ = 0 := by
    simp only [n, κ, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm v (F -ᵥ A)]
    field_simp; ring
  have hn : n ≠ 0 := by
    intro h; apply hF
    have : F = κ • v +ᵥ A := by
      rw [← vsub_vadd F A, show F -ᵥ A = κ • v by rw [← sub_eq_zero]; exact h]
    rw [this]; exact vadd_left_mem_affineSpan_pair.2 ⟨κ, rfl⟩
  have hN : 0 < ‖n‖ := norm_pos_iff.2 hn
  -- positions on the parallel
  set P : ℝ → Pt := fun σ => (σ + 1 / 2 - κ) • v +ᵥ F
  have hP : ∀ σ, Ha.OnParallel A B F (P σ) := fun σ => ⟨_, rfl⟩
  have ang : ∀ σ, ∠ A (P σ) B =
      π / 2 - Real.arctan (((-1 / 2 - σ) * (1 / 2 - σ) * ‖v‖ ^ 2 + 1 * ‖n‖ ^ 2) / (‖v‖ * ‖n‖)) := by
    intro σ
    have ex : A -ᵥ P σ = (-1 / 2 - σ) • v + (-1 : ℝ) • n := by
      simp only [P, n, v, vsub_eq_sub, vadd_eq_add]; module
    have ey : B -ᵥ P σ = (1 / 2 - σ) • v + (-1 : ℝ) • n := by
      simp only [P, n, v, vsub_eq_sub, vadd_eq_add]; module
    show InnerProductGeometry.angle _ _ = _
    rw [ex, ey, Ha.angle_combo hvn hv hn _ _ _ _ (by ring_nf; norm_num)]
    congr 3
    · ring
    · rw [show (-1 / 2 - σ) * -1 - (1 / 2 - σ) * -1 = (1 : ℝ) by ring, abs_one, one_mul]
  constructor
  · refine ⟨P 1, P (-1), hP 1, hP (-1), ?_, ?_⟩
    · intro h
      have := congrArg (· -ᵥ F) h
      simp only [P, vadd_vsub] at this
      have : (2 : ℝ) • v = 0 := by rw [← sub_eq_zero] at this; rw [← this]; module
      exact hv ((smul_eq_zero.1 this).resolve_left two_ne_zero)
    · rw [ang 1, ang (-1)]; congr 3; ring
  · refine ⟨P 0, P 1, hP 0, hP 1, ?_⟩
    rw [ang 0, ang 1]
    intro h
    have h' := Real.arctan_injective (sub_right_inj.1 h)
    rw [div_left_inj' (by positivity)] at h'
    nlinarith

namespace Ha

theorem sbtw_vec {X Y Z : Pt} (h : Sbtw ℝ X Y Z) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ Y -ᵥ X = μ • (Z -ᵥ X) ∧ Z ≠ X := by
  obtain ⟨⟨μ, ⟨hμ0, hμ1⟩, hμ⟩, hYX, hYZ⟩ := h
  have hp : Y -ᵥ X = μ • (Z -ᵥ X) := by rw [← hμ, AffineMap.lineMap_vsub_left]
  have hμ0' : μ ≠ 0 := by
    rintro rfl; apply hYX; rw [← vsub_eq_zero_iff_eq, hp, zero_smul]
  have hμ1' : μ ≠ 1 := by
    rintro rfl; apply hYZ; rw [← vsub_left_cancel_iff (p := X), hp, one_smul]
  refine ⟨μ, lt_of_le_of_ne hμ0 (Ne.symm hμ0'), lt_of_le_of_ne hμ1 hμ1', hp, ?_⟩
  intro hZX; apply hYX; rw [← vsub_eq_zero_iff_eq, hp, hZX, vsub_self, smul_zero]

theorem notin_line {A C P : Pt} {v n : Pt} {κ a b : ℝ} (hC : C -ᵥ A = κ • v) (hP : P -ᵥ A = a • v + b • n)
    (hb : b ≠ 0) (hvn : ⟪v, n⟫ = 0) (hn : n ≠ 0) : P ∉ line[ℝ, A, C] := by
  intro hm
  rw [← vsub_vadd P A] at hm
  obtain ⟨c, hc⟩ := vadd_left_mem_affineSpan_pair.1 hm
  rw [hC, hP, smul_smul] at hc
  have := congrArg (fun z => ⟪z, n⟫) hc
  simp only [inner_add_left, real_inner_smul_left, hvn, real_inner_self_eq_norm_sq] at this
  have hN := norm_pos_iff.2 hn
  have : b * ‖n‖ ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact hb h
  · have : 0 < ‖n‖ ^ 2 := by positivity
    linarith

end Ha

/-- `euclid-optics-44` (Prop. 44): "There are loci on which, the eye being moved, equal magnitudes lying in one
line and sharing a point appear sometimes equal, sometimes unequal." -/
def c20 : Prop :=
  ∀ A B C : Pt, Sbtw ℝ A B C → dist A B = dist B C →
    (∃ P, P ∉ line[ℝ, A, C] ∧ ∠ A P B = ∠ B P C) ∧ (∃ Q, Q ∉ line[ℝ, A, C] ∧ ∠ A Q B ≠ ∠ B Q C)

theorem c20_true : c20 := by
  intro A B C hS hd
  obtain ⟨μ, hμ0, hμ1, hp, hCA⟩ := Ha.sbtw_vec hS
  have hL : 0 < ‖C -ᵥ A‖ := norm_pos_iff.2 (vsub_ne_zero.2 hCA)
  have hμ : μ = 1 / 2 := by
    have e1 : dist A B = μ * ‖C -ᵥ A‖ := by
      rw [dist_comm, ← Ha.nv2, hp, norm_smul, Real.norm_of_nonneg hμ0.le]
    have e2 : dist B C = (1 - μ) * ‖C -ᵥ A‖ := by
      rw [dist_comm, ← Ha.nv2, ← vsub_sub_vsub_cancel_right C B A, hp,
        show C -ᵥ A - μ • (C -ᵥ A) = (1 - μ) • (C -ᵥ A) by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
    rw [e1, e2] at hd
    have := mul_right_cancel₀ hL.ne' hd
    linarith
  set v := B -ᵥ A
  have hv : v = (1 / 2 : ℝ) • (C -ᵥ A) := by rw [← hμ]; exact hp
  have hv0 : v ≠ 0 := by rw [hv]; exact smul_ne_zero (by norm_num) (vsub_ne_zero.2 hCA)
  have hCv : C -ᵥ A = (2 : ℝ) • v := by rw [hv, smul_smul]; norm_num
  set n := Ha.rot v
  have hvn : ⟪v, n⟫ = 0 := Ha.rot_inner v
  have hn : n ≠ 0 := Ha.rot_ne v hv0
  have hnn : ‖n‖ = ‖v‖ := Ha.rot_norm v
  have hV : 0 < ‖v‖ := norm_pos_iff.2 hv0
  -- C = 2v + A, B = v + A
  have eB : B = v +ᵥ A := (vsub_vadd B A).symm
  have eC : C = (2 : ℝ) • v +ᵥ A := by rw [← hCv, vsub_vadd]
  constructor
  · have hPA : (n +ᵥ B) -ᵥ A = (1 : ℝ) • v + (1 : ℝ) • n := by
      rw [eB]; simp only [vsub_eq_sub, vadd_eq_add]; module
    refine ⟨n +ᵥ B, Ha.notin_line hCv hPA one_ne_zero hvn hn, ?_⟩
    show InnerProductGeometry.angle _ _ = InnerProductGeometry.angle _ _
    have e1 : A -ᵥ (n +ᵥ B) = (-1 : ℝ) • v + (-1 : ℝ) • n := by
      rw [eB]; simp only [vsub_eq_sub, vadd_eq_add]; module
    have e2 : B -ᵥ (n +ᵥ B) = (0 : ℝ) • v + (-1 : ℝ) • n := by
      simp only [vsub_eq_sub, vadd_eq_add]; module
    have e3 : C -ᵥ (n +ᵥ B) = (1 : ℝ) • v + (-1 : ℝ) • n := by
      rw [eC, eB]; simp only [vsub_eq_sub, vadd_eq_add]; module
    rw [e1, e2, e3, Ha.angle_combo hvn hv0 hn _ _ _ _ (by norm_num),
      Ha.angle_combo hvn hv0 hn _ _ _ _ (by norm_num)]
    norm_num
  · have hPA : ((v + n) +ᵥ B) -ᵥ A = (2 : ℝ) • v + (1 : ℝ) • n := by
      rw [eB]; simp only [vsub_eq_sub, vadd_eq_add]; module
    refine ⟨(v + n) +ᵥ B, Ha.notin_line hCv hPA one_ne_zero hvn hn, ?_⟩
    show InnerProductGeometry.angle _ _ ≠ InnerProductGeometry.angle _ _
    have e1 : A -ᵥ ((v + n) +ᵥ B) = (-2 : ℝ) • v + (-1 : ℝ) • n := by
      rw [eB]; simp only [vsub_eq_sub, vadd_eq_add]; module
    have e2 : B -ᵥ ((v + n) +ᵥ B) = (-1 : ℝ) • v + (-1 : ℝ) • n := by
      simp only [vsub_eq_sub, vadd_eq_add]; module
    have e3 : C -ᵥ ((v + n) +ᵥ B) = (0 : ℝ) • v + (-1 : ℝ) • n := by
      rw [eC, eB]; simp only [vsub_eq_sub, vadd_eq_add]; module
    rw [e1, e2, e3, Ha.angle_combo hvn hv0 hn _ _ _ _ (by norm_num),
      Ha.angle_combo hvn hv0 hn _ _ _ _ (by norm_num), hnn]
    intro h
    have h' := Real.arctan_injective (sub_right_inj.1 h)
    norm_num at h'
    rw [div_left_inj' (by positivity)] at h'
    nlinarith

/-- `euclid-optics-44a` (Prop. 44, another proof): "Let `BΓ` be equal to `ΓΔ`, and on `BΓ` let a semicircle `BZΓ`
be described, and on `ΓΔ` a segment `ΓZΔ` greater than a semicircle; and it is clear that it will cut the
semicircle ... It is possible to describe on `ΓΔ` a segment greater than a semicircle ... The angle in the
semicircle is greater than that in the greater segment; things seen under a greater angle appear greater; so
`BΓ` appears greater than `ΓΔ`. But it was equal. There is therefore a common locus in which, if the eye is
placed, the equal appear unequal." -/
def c21 : Prop :=
  ∀ B C D : Pt, B ≠ D → C = midpoint ℝ B D → ∀ α : ℝ, 0 < α → α < π / 2 →
    (∃ Z, Z ∉ line[ℝ, B, D] ∧ ∠ B Z C = π / 2 ∧ ∠ C Z D = α) ∧
    (∀ Z, Z ∉ line[ℝ, B, D] → ∠ B Z C = π / 2 → ∠ C Z D = α → ∠ C Z D < ∠ B Z C)

theorem c21_true : c21 := by
  intro B C D hBD hC α hα0 hα1
  refine ⟨?_, fun Z _ h1 h2 => by rw [h1, h2]; exact hα1⟩
  set v := C -ᵥ B
  have hDv : D -ᵥ B = (2 : ℝ) • v := by
    simp only [v, hC, midpoint_vsub_left, smul_smul, invOf_eq_inv]; norm_num
  have hv0 : v ≠ 0 := by
    intro h0; apply hBD.symm; rw [← vsub_eq_zero_iff_eq, hDv, h0, smul_zero]
  set n := Ha.rot v
  have hvn : ⟪v, n⟫ = 0 := Ha.rot_inner v
  have hn : n ≠ 0 := Ha.rot_ne v hv0
  have hnn : ‖n‖ = ‖v‖ := Ha.rot_norm v
  have hV : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have eC : C = v +ᵥ B := (vsub_vadd C B).symm
  have eD : D = (2 : ℝ) • v +ᵥ B := by rw [← hDv, vsub_vadd]
  set k := Real.tan (π / 2 - α) with hkdef
  have hk : 0 < k := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hka : Real.arctan k = π / 2 - α := Real.arctan_tan (by linarith) (by linarith)
  have h4 : (0 : ℝ) < 4 + k ^ 2 := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 / (4 + k ^ 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * k / (4 + k ^ 2) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb2 : b ^ 2 = a * (1 - a) := by rw [ha, hb]; field_simp; ring
  set Z : Pt := (a • v + b • n) +ᵥ B
  have e1 : B -ᵥ Z = (-a) • v + (-b) • n := by
    simp only [Z, vsub_eq_sub, vadd_eq_add]; module
  have e2 : C -ᵥ Z = (1 - a) • v + (-b) • n := by
    rw [eC]; simp only [Z, vsub_eq_sub, vadd_eq_add]; module
  have e3 : D -ᵥ Z = (2 - a) • v + (-b) • n := by
    rw [eD]; simp only [Z, vsub_eq_sub, vadd_eq_add]; module
  refine ⟨Z, Ha.notin_line hDv (a := a) (b := b) (by simp only [Z, vadd_vsub]) hb0.ne' hvn hn, ?_, ?_⟩
  · show InnerProductGeometry.angle _ _ = _
    rw [e1, e2, Ha.angle_combo hvn hv0 hn _ _ _ _
      (by rw [show -a * -b - (1 - a) * -b = b by ring]; exact hb0.ne'), hnn]
    have : -a * (1 - a) * ‖v‖ ^ 2 + -b * -b * ‖v‖ ^ 2 = 0 := by linear_combination ‖v‖ ^ 2 * hb2
    rw [this, zero_div, Real.arctan_zero, sub_zero]
  · show InnerProductGeometry.angle _ _ = _
    rw [e2, e3, Ha.angle_combo hvn hv0 hn _ _ _ _
      (by rw [show (1 - a) * -b - (2 - a) * -b = b by ring]; exact hb0.ne'), hnn]
    have : ((1 - a) * (2 - a) * ‖v‖ ^ 2 + -b * -b * ‖v‖ ^ 2) /
        (|(1 - a) * -b - (2 - a) * -b| * ‖v‖ * ‖v‖) = k := by
      rw [show (1 - a) * -b - (2 - a) * -b = b by ring, abs_of_pos hb0, div_eq_iff (by positivity)]
      rw [ha, hb]; field_simp; ring
    rw [this, hka]; ring

/-- `euclid-optics-45` (Prop. 45): "There is a common locus from which unequal magnitudes appear equal." (`BΓ`
greater than `ΓΔ`, lying in one line; similar segments greater than semicircles on them cut at `Z`.) -/
def c22 : Prop :=
  ∀ B C D : Pt, Sbtw ℝ B C D → dist C D < dist B C → ∃ Z, Z ∉ line[ℝ, B, D] ∧ ∠ B Z C = ∠ C Z D

theorem c22_true : c22 := by
  intro B C D hS hd
  obtain ⟨μ0, hμ0, hμ1, hp, hDB⟩ := Ha.sbtw_vec hS
  have hL : 0 < ‖D -ᵥ B‖ := norm_pos_iff.2 (vsub_ne_zero.2 hDB)
  have hμh : 1 / 2 < μ0 := by
    have e1 : dist B C = μ0 * ‖D -ᵥ B‖ := by
      rw [dist_comm, ← Ha.nv2, hp, norm_smul, Real.norm_of_nonneg hμ0.le]
    have e2 : dist C D = (1 - μ0) * ‖D -ᵥ B‖ := by
      rw [dist_comm, ← Ha.nv2, ← vsub_sub_vsub_cancel_right D C B, hp,
        show D -ᵥ B - μ0 • (D -ᵥ B) = (1 - μ0) • (D -ᵥ B) by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
    rw [e1, e2] at hd
    nlinarith
  set v := D -ᵥ C
  have hv : v = (1 - μ0) • (D -ᵥ B) := by
    simp only [v]; rw [← vsub_sub_vsub_cancel_right D C B, hp, sub_smul, one_smul]
  have hv0 : v ≠ 0 := by rw [hv]; exact smul_ne_zero (by linarith) (vsub_ne_zero.2 hDB)
  set lam := μ0 / (1 - μ0)
  have hl : 1 < lam := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hBC : B -ᵥ C = (-lam) • v := by
    rw [hv, smul_smul, ← neg_vsub_eq_vsub_rev, hp, ← neg_smul]
    congr 1
    have h1m : (1 - μ0) ≠ 0 := (by linarith : (0:ℝ) < 1 - μ0).ne'
    simp only [lam]; field_simp
  set n := Ha.rot v
  have hvn : ⟪v, n⟫ = 0 := Ha.rot_inner v
  have hn : n ≠ 0 := Ha.rot_ne v hv0
  have hnn : ‖n‖ = ‖v‖ := Ha.rot_norm v
  have hV : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set m := lam / (lam - 1)
  have hm : 1 < m := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hmdef : m * (lam - 1) = lam := div_mul_cancel₀ _ (by linarith)
  set Z : Pt := (m • v + m • n) +ᵥ C
  have eB : B = (-lam) • v +ᵥ C := by rw [← hBC, vsub_vadd]
  have eD : D = v +ᵥ C := (vsub_vadd D C).symm
  have e1 : B -ᵥ Z = (-(lam + m)) • v + (-m) • n := by
    rw [eB]; simp only [Z, vsub_eq_sub, vadd_eq_add]; module
  have e2 : C -ᵥ Z = (-m) • v + (-m) • n := by
    simp only [Z, vsub_eq_sub, vadd_eq_add]; module
  have e3 : D -ᵥ Z = (1 - m) • v + (-m) • n := by
    rw [eD]; simp only [Z, vsub_eq_sub, vadd_eq_add]; module
  have hDBv : D -ᵥ B = (1 + lam) • v := by
    rw [← vsub_sub_vsub_cancel_right D B C, hBC]; simp only [v]; module
  refine ⟨Z, Ha.notin_line hDBv (a := m + lam) (b := m) (by
    rw [show Z -ᵥ B = -(B -ᵥ Z) from (neg_vsub_eq_vsub_rev B Z).symm, e1]; module)
    (by linarith) hvn hn, ?_⟩
  show InnerProductGeometry.angle _ _ = InnerProductGeometry.angle _ _
  have d1 : -(lam + m) * -m - -m * -m ≠ 0 := by nlinarith
  have d2 : -m * -m - (1 - m) * -m ≠ 0 := by nlinarith
  rw [e1, e2, e3, Ha.angle_combo hvn hv0 hn _ _ _ _ d1, Ha.angle_combo hvn hv0 hn _ _ _ _ d2, hnn]
  congr 2
  rw [abs_of_pos (by nlinarith), abs_of_pos (by nlinarith)]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have hm' : m = lam / (lam - 1) := rfl
  field_simp
  rw [hm']
  field_simp
  ring

/-- `euclid-optics-46` (Prop. 46): "There are loci on which, the eye being moved, equal magnitudes that are at
right angles to the underlying plane appear sometimes equal, sometimes unequal." -/
def c23 : Prop :=
  ∀ (S : AffineSubspace ℝ Ha.P3) (A B C D : Ha.P3), Ha.IsPlane S → B ∈ S → D ∈ S → B ≠ D → A ≠ B →
    Ha.Perp S (A -ᵥ B) → Ha.Perp S (C -ᵥ D) → dist A B = dist C D →
      (∃ Z ∈ S, ∠ A Z B = ∠ C Z D) ∧ (∃ H ∈ S, ∠ A H B ≠ ∠ C H D)

theorem c23_true : c23 := by
  intro S A B C D hS hB hD hBD hAB hA hC hd
  constructor
  · refine ⟨midpoint ℝ B D, ?_, ?_⟩
    · exact AffineSubspace.vadd_mem_of_mem_direction
        (S.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hD hB)) hB
    · obtain ⟨M, hMd⟩ : ∃ M, M = midpoint ℝ B D := ⟨_, rfl⟩
      rw [← hMd]
      have hM : M ∈ S := by
        rw [hMd]; exact AffineSubspace.vadd_mem_of_mem_direction
          (S.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hD hB)) hB
      have hMB : dist B M = dist D M := by
        rw [hMd, dist_left_midpoint, dist_right_midpoint]
      have k : ∀ X Y : Ha.P3, Y ∈ S → Ha.Perp S (X -ᵥ Y) →
          ‖X -ᵥ M‖ ^ 2 = ‖X -ᵥ Y‖ ^ 2 + dist Y M ^ 2 := by
        intro X Y hY hp
        rw [← vsub_add_vsub_cancel X Y M, norm_add_sq_real, hp _ (AffineSubspace.vsub_mem_direction hY hM)]
        simp only [Ha.nv]; ring
      apply Ha.sss
      · exact Ha.dist_eq_of_sq (by rw [k A B hB hA, k C D hD hC, Ha.nv, Ha.nv, hd, hMB])
      · exact hMB
      · exact hd
  · set H : Ha.P3 := (B -ᵥ D) +ᵥ B
    have hH : H ∈ S := AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction hB hD) hB
    refine ⟨H, hH, ?_⟩
    show InnerProductGeometry.angle _ _ ≠ InnerProductGeometry.angle _ _
    have hCD : C ≠ D := by
      intro h; rw [h, dist_self] at hd; exact hAB (dist_eq_zero.1 hd)
    have y1 : B -ᵥ H = D -ᵥ B := by simp only [H, vsub_eq_sub, vadd_eq_add]; abel
    have y2 : D -ᵥ H = (2 : ℝ) • (D -ᵥ B) := by simp only [H, vsub_eq_sub, vadd_eq_add]; module
    have hDB0 : D -ᵥ B ≠ 0 := vsub_ne_zero.2 hBD.symm
    rw [← vsub_add_vsub_cancel A B H, ← vsub_add_vsub_cancel C D H, y1, y2,
      Ha.right_arctan (hA _ (AffineSubspace.vsub_mem_direction hD hB)) (vsub_ne_zero.2 hAB) hDB0,
      Ha.right_arctan (hC _ (S.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hD hB)))
        (vsub_ne_zero.2 hCD) (smul_ne_zero two_ne_zero hDB0)]
    intro h
    have h' := Real.arctan_injective (sub_right_inj.1 h)
    have e1 : ‖C -ᵥ D‖ = ‖A -ᵥ B‖ := by rw [Ha.nv, Ha.nv, hd]
    have hp : 0 < ‖A -ᵥ B‖ := norm_pos_iff.2 (vsub_ne_zero.2 hAB)
    have hq : 0 < ‖D -ᵥ B‖ := norm_pos_iff.2 hDB0
    have h2 : ‖(2 : ℝ)‖ = 2 := by norm_num
    rw [norm_smul, e1, h2, div_left_inj' hp.ne'] at h'
    linarith

/-- `euclid-optics-47` (Prop. 47): "There are certain loci in which, the eye being placed, unequal magnitudes put
together appear equal to each of the unequal." (On `BΓ`, `ΓΔ` and the whole `BΔ` semicircles are drawn; the
angles in them are right, so from points of the semicircles the whole appears equal to each part.) -/
def c24 : Prop :=
  ∀ B C D : Pt, Sbtw ℝ B C D → dist C D < dist B C → ∀ P Q R : Pt,
    P ∉ line[ℝ, B, D] → Q ∉ line[ℝ, B, D] → R ∉ line[ℝ, B, D] →
    dist P (midpoint ℝ B D) = dist B D / 2 → dist Q (midpoint ℝ B C) = dist B C / 2 →
    dist R (midpoint ℝ C D) = dist C D / 2 → ∠ B P D = ∠ B Q C ∧ ∠ B P D = ∠ C R D

namespace Ha

theorem thales (X Y P : Pt) (h : dist P (midpoint ℝ X Y) = dist X Y / 2) : ∠ X P Y = π / 2 := by
  set M := midpoint ℝ X Y
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    ← vsub_add_vsub_cancel X M P, ← vsub_add_vsub_cancel Y M P]
  have hm : Y -ᵥ M = -(X -ᵥ M) := by
    simp only [M, left_vsub_midpoint, right_vsub_midpoint, ← smul_neg, neg_vsub_eq_vsub_rev]
  have ha : ‖X -ᵥ M‖ = dist X Y / 2 := by
    rw [nv2, dist_left_midpoint]; simp; ring
  have hb : ‖M -ᵥ P‖ = dist X Y / 2 := by rw [nv2, dist_comm, h]
  rw [hm]
  simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_self_eq_norm_sq, ha, hb, real_inner_comm (X -ᵥ M) (M -ᵥ P)]
  ring

end Ha

theorem c24_true : c24 := by
  intro B C D _ _ P Q R _ _ _ hP hQ hR
  rw [Ha.thales B D P hP, Ha.thales B C Q hQ, Ha.thales C D R hR]
  exact ⟨rfl, rfl⟩

/-- `euclid-optics-48` (Prop. 48): "To find loci from which an equal magnitude will appear half, or a fourth part,
or in general in the ratio in which the angle is divided." (`AZ` equal to `BΓ`; `AZ` is seen under the right angle
from its semicircle; on `BΓ` a segment is drawn receiving the part of the right angle.) Stated as a construction:
given the dividing angle `UOW` (a part of the right angle), a point `P` constructible from the data from which `BΓ`
is seen under it. -/
def c25 : Prop :=
  ∀ A Z B C U O W : Pt, A ≠ Z → dist A Z = dist B C → 0 < ∠ U O W → ∠ U O W < π / 2 →
    ∃ P, Constructible {A, Z, B, C, U, O, W} P ∧ ∠ B P C = ∠ U O W

end

end OldestOpen.Listed.r3u05
