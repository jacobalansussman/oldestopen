import OldestOpen.Listed.r1u07a
import OldestOpen.Listed.r1u07b
import OldestOpen.Fidelity.r1u07Blind

/-!
Fidelity check for unit r1u07: the main statements against the blind ones.
Left out because the statements differ in content: c03, c04, c05, c06, c08.
-/

namespace OldestOpen.Listed.r1u07.Fidelity

open EuclideanGeometry OldestOpen.Euclid

theorem c02_equiv : OldestOpen.Listed.r1u07.c02 ↔ OldestOpen.Listed.r1u07.Blind.c02 := by
  have hc : ∀ H K X : Pt, OldestOpen.Listed.r1u07.Blind.cross (K - H) (X - H) =
      (X 0 - K 0) * (H 1 - K 1) - (X 1 - K 1) * (H 0 - K 0) := by
    intro H K X; simp [OldestOpen.Listed.r1u07.Blind.cross] <;> ring
  constructor
  · intro h H K M M' hHK hd h1 h2 hr
    rw [hc] at h1 h2
    exact h H K M M' hHK h1 h2 (by rw [dist_comm M' K, dist_comm M K]; exact hd) hr
  · intro h H K M X hHK h1 h2 hd hr
    rw [← hc] at h1 h2
    exact h H K M X hHK (by rw [dist_comm K X, dist_comm K M]; exact hd) h1 h2 hr

theorem c09_equiv : OldestOpen.Listed.r1u07.c09 ↔ OldestOpen.Listed.r1u07.Blind.c09 := Iff.rfl

theorem c10_equiv : OldestOpen.Listed.r1u07.c10 ↔ OldestOpen.Listed.r1u07.Blind.c10 := Iff.rfl

theorem c12_equiv : OldestOpen.Listed.r1u07.c12 ↔ OldestOpen.Listed.r1u07.Blind.c12 := by
  constructor
  · intro h H A B hang hAB
    exact ⟨(h H A B hang).1, (h H A B hang).2 hAB⟩
  · intro h A B C hang
    by_cases hBC : B = C
    · subst hBC
      exact ⟨by simp, fun h' => absurd rfl h'⟩
    · exact ⟨(h A B C hang hBC).1, fun _ => (h A B C hang hBC).2⟩

theorem c13_equiv : OldestOpen.Listed.r1u07.c13 ↔ OldestOpen.Listed.r1u07.Blind.c13 := Iff.rfl

theorem c14_equiv : OldestOpen.Listed.r1u07.c14 ↔ OldestOpen.Listed.r1u07.Blind.c14 := by
  unfold OldestOpen.Listed.r1u07.c14 OldestOpen.Listed.r1u07.Blind.c14
  simp only [affineIndependent_iff_not_collinear_set]

theorem c15_equiv : OldestOpen.Listed.r1u07.c15 ↔ OldestOpen.Listed.r1u07.Blind.c15 := Iff.rfl

theorem c19_equiv : OldestOpen.Listed.r1u07.c19 ↔ OldestOpen.Listed.r1u07.Blind.c19 := by
  have e : ∀ r M : ℝ, ∀ k : ℕ, r * M * (1 - r) ^ k = r * (1 - r) ^ k * M :=
    fun _ _ _ => by ring
  unfold OldestOpen.Listed.r1u07.c19 OldestOpen.Listed.r1u07.Blind.c19
  simp only [e]

theorem c20_equiv : OldestOpen.Listed.r1u07.c20 ↔ OldestOpen.Listed.r1u07.Blind.c20 := Iff.rfl

theorem c22_equiv : OldestOpen.Listed.r1u07.c22 ↔ OldestOpen.Listed.r1u07.Blind.c22 := Iff.rfl

theorem c24_equiv : OldestOpen.Listed.r1u07.c24 ↔ OldestOpen.Listed.r1u07.Blind.c24 := by
  constructor
  · intro h M a b hM ha hb
    obtain ⟨x, hx, hxM, hr⟩ := h M a b hM ha hb
    have hy : 0 < M - x := by linarith
    refine ⟨x, M - x, hx, hy, by ring, ?_⟩
    rw [div_eq_div_iff hy.ne' hb.ne'] at hr
    linear_combination hr
  · intro h L a b hL ha hb
    obtain ⟨x, y, hx, hy, hs, hr⟩ := h L a b hL ha hb
    have e : L - x = y := by linarith
    refine ⟨x, hx, by linarith, ?_⟩
    rw [e, div_eq_div_iff hy.ne' hb.ne']
    linear_combination hr

theorem c26_equiv : OldestOpen.Listed.r1u07.c26 ↔ OldestOpen.Listed.r1u07.Blind.c26 := Iff.rfl

theorem c07_equiv : OldestOpen.Listed.r1u07.c07 ↔ OldestOpen.Listed.r1u07.Blind.c07 := Iff.rfl

theorem c11_equiv : OldestOpen.Listed.r1u07.c11 ↔ OldestOpen.Listed.r1u07.Blind.c11 := by
  constructor
  · intro h hpi A B C D X hABC h1 h2
    exact h Real.pi hpi A B C D X hABC h1 h2
  · intro h S hS A B C D E hABC h1 h2
    have hAB : A ≠ B := by
      have := hABC.injective.ne (show (0 : Fin 3) ≠ 1 by decide); simpa using this
    have hsum := angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := B) C hAB.symm
    have hSpi : S = Real.pi := by
      linarith [hS A B C hABC, angle_comm C A B, angle_comm A B C, angle_comm B C A]
    subst hSpi
    exact h hS A B C D E hABC h1 h2

theorem c21_equiv : OldestOpen.Listed.r1u07.c21 ↔ OldestOpen.Listed.r1u07.Blind.c21 := by
  have e : ∀ r M : ℝ, ∀ k : ℕ, r * M * (1 - r) ^ k = r * (1 - r) ^ k * M :=
    fun _ _ _ => by ring
  unfold OldestOpen.Listed.r1u07.c21 OldestOpen.Listed.r1u07.Blind.c21
  simp only [e]
  constructor
  · intro h M q hM hq h1
    obtain ⟨a, b, c⟩ := h M q hM hq h1
    refine ⟨a, b, fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := c (q * ε) (mul_pos hq hε)
    refine ⟨n, ?_⟩
    by_contra hc; push_neg at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hq.le]
  · intro h M r hM hr h1
    obtain ⟨a, b, c⟩ := h M r hM hr h1
    refine ⟨a, b, fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := c ε hε
    refine ⟨n, ?_⟩
    have hp : 0 < M * (1 - r) ^ n := mul_pos hM (pow_pos (by linarith) n)
    nlinarith [mul_lt_mul_of_pos_right h1 hp]

end OldestOpen.Listed.r1u07.Fidelity
