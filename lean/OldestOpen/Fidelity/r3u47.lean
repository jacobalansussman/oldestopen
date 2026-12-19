import OldestOpen.Listed.r3u47a
import OldestOpen.Listed.r3u47b
import OldestOpen.Fidelity.r3u47Blind

/-!
# Unit r3u47: equivalence of the main and the blind statements

Each `<name>_equiv` rewrites one statement into the other; none uses the truth or falsity of either side.
-/

namespace OldestOpen.Listed.r3u47.Fidelity

open OldestOpen.Euclid EuclideanGeometry Real

theorem c04_equiv : OldestOpen.Listed.r3u47.c04 ↔ OldestOpen.Listed.r3u47.Blind.c04 := Iff.rfl

theorem c05_equiv : OldestOpen.Listed.r3u47.c05 ↔ OldestOpen.Listed.r3u47.Blind.c05 := by
  unfold OldestOpen.Listed.r3u47.c05 OldestOpen.Listed.r3u47.Blind.c05
  refine forall_congr' fun A => forall_congr' fun B => forall_congr' fun C => imp_congr_right fun _ => ?_
  exact iff_iff_implies_and_implies

theorem c11_equiv : OldestOpen.Listed.r3u47.c11 ↔ OldestOpen.Listed.r3u47.Blind.c11 := by
  unfold OldestOpen.Listed.r3u47.c11 OldestOpen.Listed.r3u47.Blind.c11
  refine forall_congr' fun A => forall_congr' fun B => forall_congr' fun C => imp_congr_right fun _ => ?_
  constructor
  · intro h
    exact h _ _ _ _ rfl (dist_comm A C) rfl rfl
  · rintro h a b c s rfl rfl rfl rfl
    rw [dist_comm C A]; exact h

theorem c13_equiv : OldestOpen.Listed.r3u47.c13 ↔ OldestOpen.Listed.r3u47.Blind.c13 := by
  unfold OldestOpen.Listed.r3u47.c13 OldestOpen.Listed.r3u47.Blind.c13
  refine forall_congr' fun m => imp_congr_right fun hm => ?_
  constructor
  · intro h
    obtain ⟨-, h2⟩ := h _ _ _ rfl rfl rfl
    exact h2
  · rintro h a b c rfl rfl rfl
    refine ⟨?_, h⟩
    have hab : m ^ 2 < (m + 1) ^ 2 := by nlinarith
    exact hab.trans h.1

theorem c14_equiv : OldestOpen.Listed.r3u47.c14 ↔ OldestOpen.Listed.r3u47.Blind.c14 := Iff.rfl

theorem c02_equiv : OldestOpen.Listed.r3u47.c02 ↔ OldestOpen.Listed.r3u47.Blind.c02 := by
  unfold OldestOpen.Listed.r3u47.c02 OldestOpen.Listed.r3u47.Blind.c02
  have hb : ∀ (O : Pt) (r : ℝ), area (Metric.closedBall O r) = area (Metric.ball O r) := by
    intro O r
    unfold area
    rw [MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball]
  simp only [hb, dist_comm]

theorem c12_equiv : OldestOpen.Listed.r3u47.c12 ↔ OldestOpen.Listed.r3u47.Blind.c12 := by
  unfold OldestOpen.Listed.r3u47.c12 OldestOpen.Listed.r3u47.Blind.c12 OldestOpen.Listed.r3u47.Blind.IsSqQ
  simp only [OldestOpen.Listed.r3u47.Ha.IsSq, eq_sub_iff_add_eq]

/-! Sulbasutra encodings: the blind rectangle `ABCD` (right angle at `B`, `D = A + (C - B)`) is the main rectangle
`ABCD` (corner `A`, `C = B + (D - A)`), and "the cord `s` produces `x`" is `x = s²`. -/

private lemma rect_iff (A B C D : Pt) :
    OldestOpen.Listed.r3u47.Blind.IsRect A B C D ↔ OldestOpen.Listed.r3u47.Ha.IsRect A B C D := by
  unfold OldestOpen.Listed.r3u47.Blind.IsRect OldestOpen.Listed.r3u47.Ha.IsRect
  constructor
  · rintro ⟨hAB, hCB, hang, rfl⟩
    refine ⟨hAB, fun h => hCB ?_, ?_, by abel⟩
    · have := congrArg (· - A) h; simp only [sub_self, add_sub_cancel_left] at this
      exact (sub_eq_zero.1 this.symm)
    · have h0 : inner ℝ (A - B) (C - B) = 0 :=
        (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (A - B) (C - B)).2 hang
      rw [add_sub_cancel_left, show B - A = -(A - B) by abel, inner_neg_left, h0, neg_zero]
  · rintro ⟨hAB, hAD, hi, rfl⟩
    refine ⟨hAB, fun h => hAD ?_, ?_, by abel⟩
    · have := congrArg (· - B) h; simp only [sub_self, add_sub_cancel_left] at this
      exact (sub_eq_zero.1 this).symm
    · show InnerProductGeometry.angle (A -ᵥ B) (B + (D - A) -ᵥ B) = π / 2
      rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, vsub_eq_sub, vsub_eq_sub,
        add_sub_cancel_left, show A - B = -(B - A) by abel, inner_neg_left, hi, neg_zero]

private lemma rect_side {A B C D : Pt} (h : OldestOpen.Listed.r3u47.Ha.IsRect A B C D) :
    dist A D = dist B C := by
  obtain ⟨-, -, -, rfl⟩ := h
  rw [dist_comm A D, dist_comm B _, dist_eq_norm, dist_eq_norm, add_sub_cancel_left]

private lemma diag_pos {A B C D : Pt} (h : OldestOpen.Listed.r3u47.Ha.IsRect A B C D) : 0 < dist A C := by
  have e := OldestOpen.Listed.r3u47.Ha.rect_diag h
  have hp : 0 < dist A B := dist_pos.2 h.1
  rcases (dist_nonneg (x := A) (y := C)).lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1] at e; nlinarith [sq_nonneg (dist A D)]

private lemma rect_area {A B C D : Pt} (h : OldestOpen.Listed.r3u47.Ha.IsRect A B C D) :
    OldestOpen.Listed.r3u47.Blind.quadArea A B C D = dist A B * dist A D := by
  obtain ⟨-, -, hi, hC⟩ := h
  unfold OldestOpen.Listed.r3u47.Blind.quadArea
  rw [OldestOpen.Euclid.BookI.Prop43to46Aux.area_pgram hC]
  have h1 := OldestOpen.Euclid.BookI.Prop43to46Aux.norm_mul_sin (B - A) (D - A)
  rw [(InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp hi, Real.sin_pi_div_two,
    mul_one] at h1
  rw [← h1, dist_comm A B, dist_comm A D, dist_eq_norm B A, dist_eq_norm D A]

private lemma square_iff (A B C D : Pt) :
    OldestOpen.Listed.r3u47.Blind.IsSquare A B C D ↔ OldestOpen.Listed.r3u47.Ha.IsSquare A B C D := by
  unfold OldestOpen.Listed.r3u47.Blind.IsSquare OldestOpen.Listed.r3u47.Ha.IsSquare
  rw [rect_iff]
  exact and_congr_right fun h => by rw [rect_side h]

private lemma prod_iff (s x : ℝ) (hs : 0 < s) : OldestOpen.Listed.r3u47.Blind.Produces s x ↔ x = s ^ 2 := by
  unfold OldestOpen.Listed.r3u47.Blind.Produces
  constructor
  · intro h
    have hR : OldestOpen.Listed.r3u47.Ha.IsRect !₂[0, 0] !₂[s, 0] !₂[s, s] !₂[0, s] := by
      refine ⟨fun e => ?_, fun e => ?_, ?_, ?_⟩
      · have := congrArg (· 0) e; simp at this; linarith
      · have := congrArg (· 1) e; simp at this; linarith
      · rw [OldestOpen.Listed.r3u47.Hb.inner_c]; simp
      · ext i; fin_cases i <;> simp
    have hAB : dist (!₂[0, 0] : Pt) !₂[s, 0] = s := by
      rw [OldestOpen.Listed.r3u47.Hb.dist_lit]; simp [Real.sqrt_sq hs.le]
    have hAD : dist (!₂[0, 0] : Pt) !₂[0, s] = s := by
      rw [OldestOpen.Listed.r3u47.Hb.dist_lit]; simp [Real.sqrt_sq hs.le]
    have hsq : OldestOpen.Listed.r3u47.Ha.IsSquare !₂[0, 0] !₂[s, 0] !₂[s, s] !₂[0, s] :=
      ⟨hR, by rw [hAB, hAD]⟩
    have := h _ _ _ _ ((square_iff _ _ _ _).2 hsq) hAB
    rw [rect_area hR, hAB, hAD] at this
    rw [← this]; ring
  · rintro rfl A B C D hsq hAB
    rw [square_iff] at hsq
    rw [rect_area hsq.1, ← hsq.2, hAB]; ring

theorem c16_equiv : OldestOpen.Listed.r3u47.c16 ↔ OldestOpen.Listed.r3u47.Blind.c16 := by
  unfold OldestOpen.Listed.r3u47.c16 OldestOpen.Listed.r3u47.Blind.c16
  constructor
  · intro h u hu A B C D hR hAB hBC
    have hR' := (rect_iff A B C D).1 hR
    rw [prod_iff _ _ (diag_pos hR')]
    have := h u A B C D hu hR' hAB (by rw [rect_side hR', hBC])
    rw [OldestOpen.Listed.r3u47.Ha.area_sqOn] at this
    exact this.symm
  · intro h p A B C D hp hR hAB hAD
    have := h p hp A B C D ((rect_iff _ _ _ _).2 hR) hAB (by rw [← rect_side hR, hAD])
    rw [prod_iff _ _ (diag_pos hR)] at this
    rw [OldestOpen.Listed.r3u47.Ha.area_sqOn]
    exact this.symm

theorem c17_equiv : OldestOpen.Listed.r3u47.c17 ↔ OldestOpen.Listed.r3u47.Blind.c17 := by
  unfold OldestOpen.Listed.r3u47.c17 OldestOpen.Listed.r3u47.Blind.c17
  constructor
  · intro h u hu A B C D hR hAB hBC
    have hR' := (rect_iff A B C D).1 hR
    rw [prod_iff _ _ (diag_pos hR')]
    have := h u A B C D hu hR' hAB (by rw [rect_side hR', hBC])
    rw [OldestOpen.Listed.r3u47.Ha.area_sqOn] at this
    exact this.symm
  · intro h p A B C D hp hR hAB hAD
    have := h p hp A B C D ((rect_iff _ _ _ _).2 hR) hAB (by rw [← rect_side hR, hAD])
    rw [prod_iff _ _ (diag_pos hR)] at this
    rw [OldestOpen.Listed.r3u47.Ha.area_sqOn]
    exact this.symm

theorem c19_equiv : OldestOpen.Listed.r3u47.c19 ↔ OldestOpen.Listed.r3u47.Blind.c19 := by
  unfold OldestOpen.Listed.r3u47.c19 OldestOpen.Listed.r3u47.Blind.c19
  refine forall_congr' fun A => forall_congr' fun B => forall_congr' fun C => forall_congr' fun D => ?_
  rw [square_iff]
  refine imp_congr_right fun hs => ?_
  rw [prod_iff _ _ (diag_pos hs.1), rect_area hs.1, ← hs.2, OldestOpen.Listed.r3u47.Ha.area_sqOn,
    OldestOpen.Listed.r3u47.Ha.area_sqOn]
  constructor <;> intro h <;> linear_combination -h

theorem c20_equiv : OldestOpen.Listed.r3u47.c20 ↔ OldestOpen.Listed.r3u47.Blind.c20 := by
  unfold OldestOpen.Listed.r3u47.c20 OldestOpen.Listed.r3u47.Blind.c20
  refine forall_congr' fun A => forall_congr' fun B => forall_congr' fun C => forall_congr' fun D => ?_
  rw [rect_iff]
  refine imp_congr_right fun hR => ?_
  have hAB : 0 < dist A B := dist_pos.2 hR.1
  have hAD : 0 < dist A D := dist_pos.2 hR.2.1
  simp only [← rect_side hR]
  simp only [prod_iff _ _ hAB, prod_iff _ _ hAD, prod_iff _ _ (diag_pos hR), OldestOpen.Listed.r3u47.Ha.area_sqOn]
  constructor
  · rintro h x rfl h2
    exact (h h2.symm).symm
  · intro h h2
    exact (h _ rfl h2.symm).symm

theorem c25_equiv : OldestOpen.Listed.r3u47.c25 ↔ OldestOpen.Listed.r3u47.Blind.c25 := by
  unfold OldestOpen.Listed.r3u47.c25 OldestOpen.Listed.r3u47.Blind.c25
  constructor
  · intro h n m hn hm
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [prod_iff _ _ (by positivity)]
    have hPQ : dist (!₂[0, 0] : Pt) !₂[n * m, 0] = n * m := by
      rw [OldestOpen.Listed.r3u47.Hb.dist_lit]; simp [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n * m)]
    have := h n m _ _ hn hm hPQ
    rw [OldestOpen.Listed.r3u47.Ha.area_sqOn, hPQ] at this
    exact this.symm
  · intro h n p P Q hn hp hPQ
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have := h n p hn hp
    rw [prod_iff _ _ (by positivity)] at this
    rw [OldestOpen.Listed.r3u47.Ha.area_sqOn, hPQ]
    exact this.symm

end OldestOpen.Listed.r3u47.Fidelity
