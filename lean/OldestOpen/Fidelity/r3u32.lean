import OldestOpen.Listed.r3u32a
import OldestOpen.Listed.r3u32b
import OldestOpen.Fidelity.r3u32Blind

/-! Fidelity check for unit r3u32: main statements versus blind statements. -/

namespace OldestOpen.Fidelity.r3u32

open EuclideanGeometry OldestOpen.Listed.r3u32
open OldestOpen.Euclid (Pt)

/-- The square's diagonal traced by two equal motions: an inner product zero is a right angle,
and the two parametrisations are the same map. -/
theorem c02_equiv : OldestOpen.Listed.r3u32.c02 ↔ Blind.c02 := by
  unfold OldestOpen.Listed.r3u32.c02 Blind.c02
  have key : ∀ A B D : Pt, inner ℝ (B - A) (D - A) = 0 ↔ ∠ B A D = Real.pi / 2 := by
    intro A B D
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  have himg : ∀ A B D : Pt, (fun τ : ℝ => A + τ • (B - A) + τ • (D - A)) =
      (fun t : ℝ => t • (B - A) + t • (D - A) + A) := by
    intro A B D; funext t; abel
  constructor
  · intro h A B D h1 h2 h3
    rw [← himg]; exact h A B D h1 h2 ((key A B D).2 h3)
  · intro h A B D h1 h2 h3
    rw [himg]; exact h A B D h1 h2 ((key A B D).1 h3)

/-- The sliding segment: the point dividing it in ratio `lam` is the same point on both sides. -/
theorem c03_equiv : OldestOpen.Listed.r3u32.c03 ↔ Blind.c03 := by
  have key : ∀ (O u v : Pt) (L lam : ℝ), Ha.slidePos O u v L lam =
      {p | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 = L ^ 2 ∧
        p = O + ((1 - lam) * a) • u + (lam * b) • v} := by
    intro O u v L lam
    have e : ∀ a b : ℝ, (O + a • u) + lam • ((O + b • v) - (O + a • u)) =
        O + ((1 - lam) * a) • u + (lam * b) • v := by
      intro a b; module
    ext p
    simp only [Ha.slidePos, Set.mem_ofPred_eq, e]
  unfold OldestOpen.Listed.r3u32.c03 Blind.c03 Ha.Frame2
  constructor
  · intro h O u w L hu hw huw hL
    obtain ⟨h0, h1, h2, h3⟩ := h O u w L ⟨hu, hw, huw⟩ hL
    rw [key] at h0 h1 h2
    dsimp only
    refine ⟨h0, h1, h2, fun l hl0 hl1 hl2 => ?_⟩
    have := h3 l hl0 hl1 hl2
    rw [key] at this
    exact this
  · rintro h O u v L ⟨hu, hv, huv⟩ hL
    have hb := h O u v L hu hv huv hL
    dsimp only at hb
    obtain ⟨h0, h1, h2, h3⟩ := hb
    rw [key, key, key]
    refine ⟨h0, h1, h2, fun l hl0 hl1 hl2 => ?_⟩
    rw [key]
    exact h3 l hl0 hl1 hl2

/-- Helix and axis: the blind file's helix and axis are the main file's in the standard frame,
moved by an injective isometry; conversely the main frame's coordinates are read off by inner
products, which carries a meeting point to one of the standard helix and axis. -/
theorem c06_equiv : OldestOpen.Listed.r3u32.c06 ↔ Blind.c06 := by
  unfold OldestOpen.Listed.r3u32.c06 Blind.c06
  have hstd : ∀ x y z : ℝ, (!₂[x, y, z] : Ha.E3) = x • EuclideanSpace.single 0 1 +
      y • EuclideanSpace.single 1 1 + z • EuclideanSpace.single 2 1 := by
    intro x y z; ext i; fin_cases i <;> simp [PiLp.single_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a c ha hc e => ?_⟩
    have hF : Ha.Frame3 (EuclideanSpace.single 0 1 : Ha.E3) (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [EuclideanSpace.inner_single_left]
    rw [Set.disjoint_image_iff e.injective]
    simp only [Blind.helix, Blind.axisZ]
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
    beta_reduce at hs
    apply h2 0 _ _ _ a c hF ha hc t s
    simp only [Ha.helix, zero_add]
    rw [← hstd, ← hs, hstd]
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun O e₁ e₂ e₃ r c hF hr hc t s heq => ?_⟩
    have hd := h2 r c hr hc (IsometryEquiv.refl _)
    simp only [Blind.helix, Blind.axisZ] at hd
    obtain ⟨h11, h22, h33, i12, i13, i23, i21, i31, i32⟩ := Ha.frame3_inner hF
    have hA := congrArg (fun X => inner ℝ X e₁) heq
    have hB := congrArg (fun X => inner ℝ X e₂) heq
    have hC := congrArg (fun X => inner ℝ X e₃) heq
    simp only [Ha.helix, inner_add_left, real_inner_smul_left, h11, h22, h33, i12, i13, i23, i21,
      i31, i32, mul_zero, mul_one, add_zero] at hA hB hC
    have ha : r * Real.cos t = 0 := by linarith
    have hb : r * Real.sin t = 0 := by linarith
    have hcc : c * t = s := by linarith
    rw [Set.disjoint_left] at hd
    exact hd (Set.mem_image_of_mem _ ⟨t, rfl⟩)
      ⟨_, ⟨s, rfl⟩, congrArg (IsometryEquiv.refl _) (by ext i; fin_cases i <;> simp [ha, hb, hcc])⟩

/-- Angle sum: the same three angles, named in the other order. -/
theorem c09_equiv : OldestOpen.Listed.r3u32.c09 ↔ Blind.c09 := by
  unfold OldestOpen.Listed.r3u32.c09 Blind.c09
  constructor
  · intro h A B C hT
    have := h A B C hT
    rw [EuclideanGeometry.angle_comm B C A, EuclideanGeometry.angle_comm C A B]
    linarith
  · intro h A B C hT
    have := h A B C hT
    rw [EuclideanGeometry.angle_comm B C A, EuclideanGeometry.angle_comm C A B] at this
    linarith

/-- Seventh term: the two conjuncts in the other order. -/
theorem c13_equiv : OldestOpen.Listed.r3u32.c13 ↔ Blind.c13 := by
  unfold OldestOpen.Listed.r3u32.c13 Blind.c13
  exact forall_congr' fun a => imp_congr_right fun _ => and_comm

/-- The 3-4-5 triangle: the right-angle vertex is `A` in the main file and `C` in the blind one. -/
theorem c14_equiv : OldestOpen.Listed.r3u32.c14 ↔ Blind.c14 := by
  unfold OldestOpen.Listed.r3u32.c14 Blind.c14
  constructor
  · intro h
    refine ⟨rfl, fun A B C k hk h1 h2 h3 => (h C A B k hk h1 h2 h3).1⟩
  · rintro ⟨h0, h⟩ A B C k hk h1 h2 h3
    exact ⟨h B C A k hk h1 h2 h3, h0⟩

/-- 271 rods: the sum of the rings `6 + 12 + ... + 6n` is `3 n (n + 1)`. -/
theorem c34_equiv : OldestOpen.Listed.r3u32.c34 ↔ Blind.c34 := by
  unfold OldestOpen.Listed.r3u32.c34 Blind.c34
  have hs : ∀ n : ℕ, ∑ k ∈ Finset.range n, 6 * (k + 1) = 3 * n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  simp only [hs]
  exact exists_congr fun n => ⟨fun h => by linarith, fun h => by linarith⟩

/-- The pole: the main file's ground line through `F` and `G`, and its height 3, are the blind
file's line and any height, by scaling about `F`. -/
theorem c47_equiv : OldestOpen.Listed.r3u32.c47 ↔ Blind.c47 := by
  unfold OldestOpen.Listed.r3u32.c47 Blind.c47
  have hang : ∀ F G R : Pt, inner ℝ (R - F) (G - F) = 0 ↔ ∠ R F G = Real.pi / 2 := by
    intro F G R
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  constructor
  · intro h ℓ F G R _ hF hG hR hperp hGF
    have hRF : R ≠ F := fun e => hR (e ▸ hF)
    set d := dist F R with hd
    have dpos : 0 < d := dist_pos.2 hRF.symm
    set s := 3 / d with hs
    have spos : 0 < s := by positivity
    have hsd : s * d = 3 := by rw [hs]; field_simp
    have key := h F (F + s • (G - F)) (F + s • (R - F)) ?_ ?_ ?_
    · have e : dist (F + s • (R - F)) (F + s • (G - F)) = s * dist G R := by
        rw [dist_comm G R]
        simp only [dist_eq_norm]
        rw [show F + s • (R - F) - (F + s • (G - F)) = s • (R - G) by module, norm_smul,
          Real.norm_of_nonneg spos.le]
      rw [e] at key
      by_contra hc
      push_neg at hc
      nlinarith [mul_le_mul_of_nonneg_left hc spos.le]
    · intro e
      simp [sub_eq_zero, spos.ne', hGF] at e
    · rw [← hang, show F + s • (R - F) - F = s • (R - F) by abel,
        show F + s • (G - F) - F = s • (G - F) by abel, real_inner_smul_left,
        real_inner_smul_right, hperp G hG, mul_zero, mul_zero]
    · rw [dist_eq_norm, show F + s • (R - F) - F = s • (R - F) by abel, norm_smul,
        Real.norm_of_nonneg spos.le, ← dist_eq_norm, dist_comm]
      exact hsd
  · intro h F G R hGF hRFG hRF
    have hperp0 := (hang F G R).2 hRFG
    have hmem : ∀ X ∈ line[ℝ, F, G], ∃ t : ℝ, X - F = t • (G - F) := by
      intro X hX
      obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hX
      exact ⟨t, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]⟩
    have := h line[ℝ, F, G] F G R ?_ (left_mem_affineSpan_pair ℝ F G)
      (right_mem_affineSpan_pair ℝ F G) ?_ ?_ hGF
    · rw [dist_comm F R, hRF, dist_comm G R] at this
      exact this
    · rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton]
      exact vsub_ne_zero.2 (Ne.symm hGF)
    · intro hR
      obtain ⟨t, ht⟩ := hmem R hR
      have hGF' : G - F ≠ 0 := sub_ne_zero.2 hGF
      rw [ht, real_inner_smul_left, real_inner_self_eq_norm_sq] at hperp0
      have ht0 : t = 0 := by
        rcases mul_eq_zero.1 hperp0 with h0 | h0
        · exact h0
        · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0) (norm_ne_zero_iff.2 hGF')
      rw [ht0, zero_smul, sub_eq_zero] at ht
      rw [ht, dist_self] at hRF
      norm_num at hRF
    · intro X hX
      obtain ⟨t, ht⟩ := hmem X hX
      rw [ht, real_inner_smul_right, hperp0, mul_zero]

/-- Columella: the same general rule and the same iugerum example; main adds the product 81 · 25 = 2025. -/
theorem c16_equiv : OldestOpen.Listed.r3u32.c16 ↔ Blind.c16 := by
  unfold OldestOpen.Listed.r3u32.c16 Blind.c16
  constructor
  · rintro ⟨h1, h2, h3, _, h5⟩; exact ⟨h1, h2, h3, h5⟩
  · rintro ⟨h1, h2, h3, h5⟩; exact ⟨h1, h2, h3, by norm_num, h5⟩

/-- Quintilian I.10.39: both sides say the same of strictly convex polygons, with the same definitions. -/
theorem c37_equiv : OldestOpen.Listed.r3u32.c37 ↔ Blind.c37 := Iff.rfl

end OldestOpen.Fidelity.r3u32
