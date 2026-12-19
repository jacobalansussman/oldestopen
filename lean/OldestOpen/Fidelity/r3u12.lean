import OldestOpen.Listed.r3u12a
import OldestOpen.Listed.r3u12b
import OldestOpen.Fidelity.r3u12Blind

/-!
# Unit r3u12: fidelity check (main vs blind)

For every name with a def on both sides where it is done here, `<name>_equiv : OldestOpen.Listed.r3u12.<name> ↔
OldestOpen.Listed.r3u12.Blind.<name>` is proved by rewriting one statement into the other. No proof uses the truth
or falsity of either statement.

Not proved here: the solid-geometry records stated in two different models (coordinate solids moved by a rigid
motion vs. solids given by centre and axis vector; `QP.Parabola` vs. a parabola by vertex, axis and parameter;
cones and conics in two parametrisations); and the records whose statements differ in content (c19, c21, c27,
c29, c37, c44, c45, c46; see the fidelity record).
-/

namespace OldestOpen.Fidelity.r3u12

open MeasureTheory Real
open OldestOpen.Euclid (Pt area)
open OldestOpen.Listed.r3u12

/-! ### Arithmetic and ratios -/

theorem c32_equiv : OldestOpen.Listed.r3u12.c32 ↔ OldestOpen.Listed.r3u12.Blind.c32 := by
  unfold OldestOpen.Listed.r3u12.c32 OldestOpen.Listed.r3u12.Blind.c32
  constructor
  · intro h d n hd hn
    exact h n d hn hd
  · intro h n d hn hd
    exact h d n hd hn

theorem c36_equiv : OldestOpen.Listed.r3u12.c36 ↔ OldestOpen.Listed.r3u12.Blind.c36 := by
  unfold OldestOpen.Listed.r3u12.c36 OldestOpen.Listed.r3u12.Blind.c36
  constructor
  · intro h d n hd hn
    exact h n d hn hd
  · intro h n d hn hd
    exact h d n hd hn

private lemma sum_ar (a x : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (a * (((k : ℝ) + 1) * x) + (((k : ℝ) + 1) * x) ^ 2) =
      ∑ i ∈ Finset.range m, ((i : ℝ) + 1) * x * (a + ((i : ℝ) + 1) * x) :=
  Finset.sum_congr rfl (fun _ _ => by ring)

theorem c35_equiv : OldestOpen.Listed.r3u12.c35 ↔ OldestOpen.Listed.r3u12.Blind.c35 := by
  unfold OldestOpen.Listed.r3u12.c35 OldestOpen.Listed.r3u12.Blind.c35
  have e2 : ∀ (n : ℕ) (a x : ℝ), (n : ℝ) * (a * (n * x) + (n * x) ^ 2) = n * ((n * x) * (a + n * x)) :=
    fun n a x => by ring
  constructor
  · intro h a x n ha hx hn
    dsimp only
    rw [sum_ar, sum_ar, e2]
    exact h n a x hn ha hx
  · intro h n a x hn ha hx
    have := h a x n ha hx hn
    dsimp only at this
    rw [sum_ar, sum_ar, e2] at this
    exact this

/-- Equal ratios of consecutive terms give equal ratios of any two terms (positive terms). -/
private lemma chain {n : ℕ} (A H : Fin n → ℝ) (hA : ∀ i, 0 < A i) (hH : ∀ i, 0 < H i)
    (h : ∀ i j : Fin n, j.val = i.val + 1 → A i / A j = H i / H j) : ∀ i j, A i / A j = H i / H j := by
  have key : ∀ i j : Fin n, j.val = i.val + 1 → A i / H i = A j / H j := by
    intro i j hij
    have hr := h i j hij
    rw [div_eq_div_iff (hA j).ne' (hH j).ne'] at hr
    rw [div_eq_div_iff (hH i).ne' (hH j).ne']
    linear_combination hr
  have hc : ∀ (k : ℕ) (hk : k < n), A ⟨k, hk⟩ / H ⟨k, hk⟩ = A ⟨0, by omega⟩ / H ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih => intro hk; exact (key ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl).symm.trans (ih (by omega))
  intro i j
  have e : A i / H i = A j / H j := (hc i.val i.isLt).trans (hc j.val j.isLt).symm
  rw [div_eq_div_iff (hH i).ne' (hH j).ne'] at e
  rw [div_eq_div_iff (hA j).ne' (hH j).ne']
  linear_combination e

theorem c33_equiv : OldestOpen.Listed.r3u12.c33 ↔ OldestOpen.Listed.r3u12.Blind.c33 := by
  unfold OldestOpen.Listed.r3u12.c33 OldestOpen.Listed.r3u12.Blind.c33
  constructor
  · intro h n A H N T hpos hcons I hI hN
    exact h n A H N T I (fun i => (hpos i).1) (fun i => (hpos i).2) (fun i hi => (hN i hi).1)
      (fun i hi => (hN i hi).2.1) hI (chain A H (fun i => (hpos i).1) (fun i => (hpos i).2) hcons)
      (fun i hi => (hN i hi).2.2)
  · intro h n A B C D I hA hB hC hD hI hall hr
    exact h n A B C D (fun i => ⟨hA i, hB i⟩) (fun i j _ => hall i j) I hI
      (fun i hi => ⟨hC i hi, hD i hi, hr i hi⟩)

private lemma filt (m : ℕ) :
    Finset.univ.filter (fun i : Fin (m + 1) => (i : ℕ) + 1 < m + 1) =
      Finset.univ.filter (fun i : Fin (m + 1) => i.val < m) := by
  ext i; simp

theorem c34_equiv : OldestOpen.Listed.r3u12.c34 ↔ OldestOpen.Listed.r3u12.Blind.c34 := by
  unfold OldestOpen.Listed.r3u12.c34 OldestOpen.Listed.r3u12.Blind.c34
  constructor
  · intro h m A H N T hm hpos hcons hN
    rw [← filt]
    exact h (m + 1) A H N T (by omega) (fun i => (hpos i).1) (fun i => (hpos i).2)
      (fun i hi => (hN i (by omega)).1) (fun i hi => (hN i (by omega)).2.1)
      (chain A H (fun i => (hpos i).1) (fun i => (hpos i).2) hcons) (fun i hi => (hN i (by omega)).2.2)
  · intro h n A B C D hn hA hB hC hD hall hr
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [filt]
    exact h m A B C D (by omega) (fun i => ⟨hA i, hB i⟩) (fun i j _ => hall i j)
      (fun i hi => ⟨hC i (by omega), hD i (by omega), hr i (by omega)⟩)

/-! ### Sphere surface (c02) -/

theorem c02_equiv : OldestOpen.Listed.r3u12.c02 ↔ OldestOpen.Listed.r3u12.Blind.c02 := by
  unfold OldestOpen.Listed.r3u12.c02 OldestOpen.Listed.r3u12.Blind.c02
  have hs : ∀ (O n : Blind.E3) (r : ℝ),
      Blind.disk O n r = Metric.closedBall O r ∩ {x | inner ℝ (x - O) n = 0} := by
    intro O n r; ext x; simp [Blind.disk, and_comm]
  have hp : (0 : ℝ) < π / 4 := by positivity
  constructor
  · intro h O n r hr hn
    rw [Blind.ar2, Blind.ar2, hs, h O r n hr hn]; ring
  · intro h O r n hr hn
    have := h O n r hr hn
    rw [Blind.ar2, Blind.ar2, hs] at this
    apply mul_left_cancel₀ hp.ne'
    rw [this]; ring

/-! ### Spheroids (c28) -/

private lemma rho2_eq (C e p : Blind.E3) (he : ‖e‖ = 1) :
    Hb.rho2 C e p = Blind.rad2 C e p := by
  unfold Hb.rho2 Hb.ax Blind.rad2
  rw [@norm_sub_sq_real, norm_smul, real_inner_smul_right, he, mul_one, Real.norm_eq_abs, sq_abs]
  ring

private lemma spheroid_eq (C e : Blind.E3) (a b : ℝ) (he : ‖e‖ = 1) :
    Hb.spheroid C e a b = Blind.spheroid C e a b := by
  ext p
  simp only [Hb.spheroid, Blind.spheroid, Set.mem_setOf_eq, rho2_eq C e p he]
  rfl

theorem c28_equiv : OldestOpen.Listed.r3u12.c28 ↔ OldestOpen.Listed.r3u12.Blind.c28 := by
  unfold OldestOpen.Listed.r3u12.c28 OldestOpen.Listed.r3u12.Blind.c28
  constructor
  · intro h O₁ u₁ O₂ u₂ a₁ b₁ a₂ b₂ h₁ h₂
    rw [← spheroid_eq _ _ _ _ h₁.1, ← spheroid_eq _ _ _ _ h₂.1]
    exact h O₁ u₁ a₁ b₁ O₂ u₂ a₂ b₂ h₁ h₂
  · intro h C₁ e₁ a₁ b₁ C₂ e₂ a₂ b₂ h₁ h₂
    rw [spheroid_eq _ _ _ _ h₁.1, spheroid_eq _ _ _ _ h₂.1]
    exact h C₁ e₁ C₂ e₂ a₁ b₁ a₂ b₂ h₁ h₂

/-! ### Ellipses in the plane (c40–c42) -/

private lemma f_affine (f : Pt ≃ᵃⁱ[ℝ] Pt) (x : Pt) : f x = f.linearIsometryEquiv x + f 0 := by
  have := f.map_vsub x 0
  simp only [vsub_eq_sub, sub_zero] at this
  rw [this]; abel

private lemma coord (q : Pt) (i : Fin 2) : inner ℝ q (EuclideanSpace.single i (1 : ℝ)) = q i := by
  simp [EuclideanSpace.inner_single_right]

/-- A rigidly moved ellipse region is the ellipse with centre `f 0` and axes along the images of the unit vectors. -/
private lemma ellP_eq (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b : ℝ) :
    Hb.ellP f a b = Blind.ell (f 0) (f.linearIsometryEquiv (EuclideanSpace.single 0 1))
      (f.linearIsometryEquiv (EuclideanSpace.single 1 1)) a b := by
  have key : ∀ (q : Pt) (i : Fin 2),
      inner ℝ (f q - f 0) (f.linearIsometryEquiv (EuclideanSpace.single i 1)) = q i := by
    intro q i
    rw [f_affine f q, add_sub_cancel_right, LinearIsometryEquiv.inner_map_map, coord]
  ext X
  simp only [Hb.ellP, Blind.ell, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [key, key, ← div_pow, ← div_pow]; exact hq
  · intro hX
    refine ⟨f.symm X, ?_, f.apply_symm_apply X⟩
    have k0 := key (f.symm X) 0
    have k1 := key (f.symm X) 1
    rw [f.apply_symm_apply] at k0 k1
    rw [div_pow, div_pow, ← k0, ← k1]; exact hX

private lemma ell_orth (f : Pt ≃ᵃⁱ[ℝ] Pt) :
    ‖f.linearIsometryEquiv (EuclideanSpace.single 0 (1 : ℝ))‖ = 1 ∧
      ‖f.linearIsometryEquiv (EuclideanSpace.single 1 (1 : ℝ))‖ = 1 ∧
      inner ℝ (f.linearIsometryEquiv (EuclideanSpace.single 0 (1 : ℝ)))
        (f.linearIsometryEquiv (EuclideanSpace.single 1 (1 : ℝ))) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]; simp
  · rw [LinearIsometryEquiv.norm_map]; simp
  · rw [LinearIsometryEquiv.inner_map_map, coord]; simp

/-- Every ellipse given by centre and orthonormal axis directions is a rigidly moved standard one. -/
private lemma ell_ellP (O u w : Pt) (a b : ℝ) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℝ u w = 0) :
    ∃ f : Pt ≃ᵃⁱ[ℝ] Pt, Hb.ellP f a b = Blind.ell O u w a b := by
  have hon : Orthonormal ℝ ![u, w] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hu, hw, huw, real_inner_self_eq_norm_sq, real_inner_comm]
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ Pt := by simp
  let B := (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hon)
  let L : Pt ≃ₗᵢ[ℝ] Pt := B.repr.symm
  have hL : ∀ i, L (EuclideanSpace.single i 1) = ![u, w] i := by
    intro i
    simp only [L, OrthonormalBasis.repr_symm_single, B, Module.Basis.coe_toOrthonormalBasis,
      coe_basisOfOrthonormalOfCardEqFinrank]
  let f : Pt ≃ᵃⁱ[ℝ] Pt := L.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ O)
  have hf0 : f 0 = O := by simp [f]
  have hfl : ∀ v, f.linearIsometryEquiv v = L v := by intro v; rfl
  refine ⟨f, ?_⟩
  rw [ellP_eq, hf0, hfl, hfl, hL, hL]
  rfl

private lemma ell_swap (O u w : Pt) (a b : ℝ) : Blind.ell O u w a b = Blind.ell O w u b a := by
  ext X; simp only [Blind.ell, Set.mem_setOf_eq, add_comm]

theorem c40_equiv : OldestOpen.Listed.r3u12.c40 ↔ OldestOpen.Listed.r3u12.Blind.c40 := by
  unfold OldestOpen.Listed.r3u12.c40 OldestOpen.Listed.r3u12.Blind.c40
  constructor
  · intro h O u w Z a b hu hw huw hb hab
    obtain ⟨f, hf⟩ := ell_ellP O u w a b hu hw huw
    rw [← hf]; exact h f a b Z hb hab
  · intro h f a b Q hb hab
    obtain ⟨h1, h2, h3⟩ := ell_orth f
    rw [ellP_eq]; exact h _ _ _ Q a b h1 h2 h3 hb hab

theorem c41_equiv : OldestOpen.Listed.r3u12.c41 ↔ OldestOpen.Listed.r3u12.Blind.c41 := by
  unfold OldestOpen.Listed.r3u12.c41 OldestOpen.Listed.r3u12.Blind.c41
  constructor
  · intro h O u w Z a b r hu hw huw ha hb hab hr
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · obtain ⟨f, hf⟩ := ell_ellP O w u b a hw hu (by rw [real_inner_comm]; exact huw)
      rw [ell_swap, ← hf, h f b a Z r ha hlt hr]; ring
    · obtain ⟨f, hf⟩ := ell_ellP O u w a b hu hw huw
      rw [← hf]; exact h f a b Z r hb hlt hr
  · intro h f a b Q r hb hab hr
    obtain ⟨h1, h2, h3⟩ := ell_orth f
    rw [ellP_eq]; exact h _ _ _ Q a b r h1 h2 h3 (hb.trans hab) hb hab.ne' hr

theorem c42_equiv : OldestOpen.Listed.r3u12.c42 ↔ OldestOpen.Listed.r3u12.Blind.c42 := by
  unfold OldestOpen.Listed.r3u12.c42 OldestOpen.Listed.r3u12.Blind.c42
  constructor
  · intro h O₁ u₁ w₁ O₂ u₂ w₂ a₁ b₁ a₂ b₂ hu₁ hw₁ huw₁ ha₁ hb₁ hab₁ hu₂ hw₂ huw₂ ha₂ hb₂ hab₂
    have red : ∀ (O u w : Pt) (a b : ℝ), ‖u‖ = 1 → ‖w‖ = 1 → inner ℝ u w = 0 → 0 < a → 0 < b → a ≠ b →
        ∃ (f : Pt ≃ᵃⁱ[ℝ] Pt) (a' b' : ℝ), 0 < b' ∧ b' < a' ∧ a' * b' = a * b ∧
          Hb.ellP f a' b' = Blind.ell O u w a b := by
      intro O u w a b hu hw huw ha hb hab
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · obtain ⟨f, hf⟩ := ell_ellP O w u b a hw hu (by rw [real_inner_comm]; exact huw)
        exact ⟨f, b, a, ha, hlt, mul_comm _ _, by rw [hf, ell_swap]⟩
      · obtain ⟨f, hf⟩ := ell_ellP O u w a b hu hw huw
        exact ⟨f, a, b, hb, hlt, rfl, hf⟩
    obtain ⟨f₁, a₁', b₁', hb₁', hab₁', e₁, hf₁⟩ := red O₁ u₁ w₁ a₁ b₁ hu₁ hw₁ huw₁ ha₁ hb₁ hab₁
    obtain ⟨f₂, a₂', b₂', hb₂', hab₂', e₂, hf₂⟩ := red O₂ u₂ w₂ a₂ b₂ hu₂ hw₂ huw₂ ha₂ hb₂ hab₂
    rw [← hf₁, ← hf₂, h f₁ a₁' b₁' f₂ a₂' b₂' hb₁' hab₁' hb₂' hab₂']
    have t1 : (2 * a₁') * (2 * b₁') = (2 * a₁) * (2 * b₁) := by linear_combination 4 * e₁
    have t2 : (2 * a₂') * (2 * b₂') = (2 * a₂) * (2 * b₂) := by linear_combination 4 * e₂
    rw [t1, t2]
  · intro h f₁ a₁ b₁ f₂ a₂ b₂ hb₁ hab₁ hb₂ hab₂
    obtain ⟨h1, h2, h3⟩ := ell_orth f₁
    obtain ⟨k1, k2, k3⟩ := ell_orth f₂
    rw [ellP_eq, ellP_eq]
    exact h _ _ _ _ _ _ a₁ b₁ a₂ b₂ h1 h2 h3 (hb₁.trans hab₁) hb₁ hab₁.ne' k1 k2 k3 (hb₂.trans hab₂) hb₂
      hab₂.ne'

end OldestOpen.Fidelity.r3u12
