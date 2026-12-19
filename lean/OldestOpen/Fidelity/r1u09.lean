import OldestOpen.Listed.r1u09a
import OldestOpen.Listed.r1u09b
import OldestOpen.Fidelity.r1u09Blind

/-!
# Fidelity check, unit r1u09

Equivalences between the main statements (`OldestOpen.Listed.r1u09`) and the blind statements
(`OldestOpen.Listed.r1u09.Blind`). Not proved because the contents differ: c02 (blind includes a zero
excess), c40 (main positive whole numbers, blind all reals), c07, c08, c19, c36, c37 (coordinate / numeric
versus general geometric forms), c32, c41 (different formalisations), c46 (blind includes 0).
-/

namespace OldestOpen.Listed.r1u09

open EuclideanGeometry Real OldestOpen.Euclid

theorem c05_equiv : OldestOpen.Listed.r1u09.c05 ↔ Blind.c05 := Iff.rfl

theorem c06_equiv : OldestOpen.Listed.r1u09.c06 ↔ Blind.c06 := Iff.rfl

theorem c09_equiv : OldestOpen.Listed.r1u09.c09 ↔ Blind.c09 := by
  unfold OldestOpen.Listed.r1u09.c09 Blind.c09
  refine forall_congr' fun d => imp_congr_right fun _ => ?_
  rw [show (3 + 1 / 5 : ℝ) * d = 3 * d + d / 5 by ring]

theorem c12_equiv : OldestOpen.Listed.r1u09.c12 ↔ Blind.c12 := by
  unfold OldestOpen.Listed.r1u09.c12 Blind.c12
  refine forall_congr' fun m => imp_congr_right fun hm => ?_
  rw [show m ^ 2 + m ^ 2 = m ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]

theorem c13_equiv : OldestOpen.Listed.r1u09.c13 ↔ Blind.c13 := by
  unfold OldestOpen.Listed.r1u09.c13 Blind.c13 Blind.RightTri
  refine forall_congr' fun L => imp_congr_right fun _ => ?_
  rw [show L / 2 - L / 2 / 6 = 5 * L / 12 by ring, show L + L / 2 - 5 * L / 12 = 13 * L / 12 by ring]
  constructor
  · intro h A B C h1 h2 h3; exact h B A C (by rwa [dist_comm]) h2 h3
  · intro h A B C h1 h2 h3; exact h B A C (by rwa [dist_comm]) h2 h3

theorem c14_equiv : OldestOpen.Listed.r1u09.c14 ↔ Blind.c14 := by
  unfold OldestOpen.Listed.r1u09.c14 Blind.c14 Blind.RightTri
  refine forall_congr' fun L => imp_congr_right fun _ => ?_
  rw [show L + L / 4 = 5 * L / 4 by ring]
  constructor
  · intro h A B C h1 h2 h3; exact h B A C (by rwa [dist_comm]) h2 h3
  · intro h A B C h1 h2 h3; exact h B A C (by rwa [dist_comm]) h2 h3

theorem c15_equiv : OldestOpen.Listed.r1u09.c15 ↔ Blind.c15 := Iff.rfl

theorem c16_equiv : OldestOpen.Listed.r1u09.c16 ↔ Blind.c16 := Iff.rfl

theorem c20_equiv : OldestOpen.Listed.r1u09.c20 ↔ Blind.c20 := by
  unfold OldestOpen.Listed.r1u09.c20 Blind.c20
  constructor
  · intro h a b A B C _ hba hang hAB hBC
    subst hAB hBC
    exact h A B C hang hba
  · intro h A B C hang hle
    rcases (dist_nonneg : 0 ≤ dist B C).eq_or_lt with h0 | hpos
    · have : B = C := dist_eq_zero.1 h0.symm
      subst this; simp
    · exact h _ _ A B C hpos hle hang rfl rfl

theorem c24_equiv : OldestOpen.Listed.r1u09.c24 ↔ Blind.c24 := Iff.rfl

theorem c25_equiv : OldestOpen.Listed.r1u09.c25 ↔ Blind.c25 := by
  unfold OldestOpen.Listed.r1u09.c25 Blind.c25
  refine forall_congr' fun d => imp_congr_right fun _ => ?_
  rw [show d - 2 * (d / 15) = 13 * d / 15 by ring]

theorem c35_equiv : OldestOpen.Listed.r1u09.c35 ↔ Blind.c35 := Iff.rfl

theorem c38_equiv : OldestOpen.Listed.r1u09.c38 ↔ Blind.c38 :=
  ⟨fun h n => ⟨(h n).1, fun hn => (h n).2 (by omega)⟩,
    fun h n => ⟨(h n).1, fun hn => (h n).2 (by omega)⟩⟩

theorem c39_equiv : OldestOpen.Listed.r1u09.c39 ↔ Blind.c39 := Iff.rfl

private lemma pyth' {A B C : Pt} (h : ∠ A B C = π / 2) :
    dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2 := by
  have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
  rw [dist_comm C B] at this
  nlinarith [this]

theorem c18_equiv : OldestOpen.Listed.r1u09.c18 ↔ Blind.c18 := by
  unfold OldestOpen.Listed.r1u09.c18 Blind.c18
  constructor
  · intro h s A B C hs hang hAB hBC
    have hPQ : dist (!₂[s, 0] : Pt) !₂[0, 0] = s := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp [Real.dist_eq, sq_abs, Real.sqrt_sq hs.le]
    have hQR : dist (!₂[0, 0] : Pt) !₂[0, s] = s := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp [Real.dist_eq, sq_abs, Real.sqrt_sq hs.le]
    have hPR : dist (!₂[s, 0] : Pt) !₂[0, s] = √(s ^ 2 + s ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp [Real.dist_eq, sq_abs]
    have hang' : ∠ (!₂[s, 0] : Pt) !₂[0, 0] !₂[0, s] = π / 2 := by
      rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
      simp [Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have := h _ _ _ A B C hang' (hPQ.trans hQR.symm) hang (hAB.trans hPQ.symm) (hBC.trans hPR.symm)
    rw [this, hPQ]
  · intro h A B C D E F h1 h2 h3 h4 h5
    rcases (dist_nonneg : 0 ≤ dist A B).eq_or_lt with h0 | hpos
    · have hBC : dist B C = 0 := by rw [← h2, ← h0]
      have hAC : dist A C = 0 := by
        have := pyth' h1
        rw [← h0, hBC] at this
        exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
      have := pyth' h3
      rw [h4, h5, ← h0, hAC] at this
      rw [this, ← h0]; ring
    · apply h (dist A B) D E F hpos h3 h4
      rw [h5]
      have := pyth' h1
      rw [← h2] at this
      rw [← this, Real.sqrt_sq dist_nonneg]

theorem c21_equiv : OldestOpen.Listed.r1u09.c21 ↔ Blind.c21 := by
  unfold OldestOpen.Listed.r1u09.c21 Blind.c21
  constructor
  · intro h a b A B P hb hba hang hAB hAP
    subst hAB hAP
    have := h P B A (by rw [angle_comm]; exact hang) (by rw [dist_comm]; exact hb)
      (by rw [dist_comm B A, dist_comm P A]; exact hba)
    rw [dist_comm B P, this, dist_comm P A, dist_comm B A]
  · intro h A B C hang h0 hlt
    have := h (dist A C) (dist B C) C B A h0 hlt (by rw [angle_comm]; exact hang) (dist_comm _ _)
      (dist_comm _ _)
    rw [dist_comm A B, this]

theorem c22_equiv : OldestOpen.Listed.r1u09.c22 ↔ Blind.c22 := by
  unfold OldestOpen.Listed.r1u09.c22 Blind.c22
  constructor
  · intro h A B P hang h1 h2
    have := h P B A (by rw [angle_comm]; exact hang) (by rw [dist_comm]; exact h1)
      (by rw [dist_comm]; exact h2)
    rwa [dist_comm] at this
  · intro h A B C hang h1 h2
    have := h C B A (by rw [angle_comm]; exact hang) (by rw [dist_comm]; exact h1)
      (by rw [dist_comm]; exact h2)
    rwa [dist_comm] at this

theorem c23_equiv : OldestOpen.Listed.r1u09.c23 ↔ Blind.c23 :=
  ⟨fun h a b h1 h2 => h b a h1 h2, fun h a b h1 h2 => h b a h1 h2⟩

theorem c26_equiv : OldestOpen.Listed.r1u09.c26 ↔ Blind.c26 := Iff.rfl

private lemma cordRight_iff (a b c : ℝ) : cordRight a b c ↔ Blind.RightTri a b c := by
  unfold cordRight Blind.RightTri
  constructor
  · intro h A B C hAB hAC hBC
    exact h B A C (by rw [dist_comm]; exact hAB) hAC hBC
  · intro h A B C hAB hBC hAC
    exact h B A C (by rw [dist_comm]; exact hAB) hBC hAC

private lemma rightTri_swap (a b c : ℝ) : Blind.RightTri a b c ↔ Blind.RightTri b a c := by
  have key : ∀ a b c : ℝ, Blind.RightTri a b c → Blind.RightTri b a c := by
    intro a b c h A B C hAB hAC hBC
    rw [angle_comm]
    exact h A C B hAC hAB (by rw [dist_comm]; exact hBC)
  exact ⟨key a b c, key b a c⟩

theorem c27_equiv : OldestOpen.Listed.r1u09.c27 ↔ Blind.c27 := cordRight_iff _ _ _

theorem c28_equiv : OldestOpen.Listed.r1u09.c28 ↔ Blind.c28 := by
  unfold OldestOpen.Listed.r1u09.c28 Blind.c28
  rw [cordRight_iff, cordRight_iff, cordRight_iff, rightTri_swap 3 4 5,
    rightTri_swap (3 * 3) (3 * 4), rightTri_swap (4 * 3) (4 * 4)]

theorem c29_equiv : OldestOpen.Listed.r1u09.c29 ↔ Blind.c29 := by
  unfold OldestOpen.Listed.r1u09.c29 Blind.c29
  rw [cordRight_iff, cordRight_iff]

theorem c30_equiv : OldestOpen.Listed.r1u09.c30 ↔ Blind.c30 := cordRight_iff _ _ _

theorem c31_equiv : OldestOpen.Listed.r1u09.c31 ↔ Blind.c31 := cordRight_iff _ _ _

theorem c33_equiv : OldestOpen.Listed.r1u09.c33 ↔ Blind.c33 := Iff.rfl

theorem c44_equiv : OldestOpen.Listed.r1u09.c44 ↔ Blind.c44 := Iff.rfl

theorem c45_equiv : OldestOpen.Listed.r1u09.c45 ↔ Blind.c45 := Iff.rfl

end OldestOpen.Listed.r1u09
