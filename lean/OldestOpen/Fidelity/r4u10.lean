import OldestOpen.Listed.r4u10a
import OldestOpen.Listed.r4u10b
import OldestOpen.Fidelity.r4u10Blind

/-!
# Unit r4u10: fidelity check (main statements ↔ independent statements)

Each `<name>_equiv` turns one statement into the other. Not proved here:
* c05 (differs: the main statement drops nothing the source says, the independent one adds "odd"),
* c11 (differs: the independent statement reads "numero pari" as "even"; the main statement reads it as "equal"),
* c24 (two definitions of the inscribed circle; their identification is not proved).
-/

namespace OldestOpen.Listed.r4u10.Fidelity

open OldestOpen.Euclid OldestOpen.Euclid.BookI EuclideanGeometry Real

/-! ### Helpers -/

lemma pa (a n : ℕ) (ha : 2 ≤ a) : (Ha.poly a n : ℚ) = Blind.polygonal a n := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (Ha.poly_two a n ha)
  push_cast at h
  unfold Blind.polygonal
  linear_combination h / 2

lemma pb (a n : ℕ) (ha : 2 ≤ a) : (Hb.poly a n : ℚ) = Blind.polygonal a n := by
  have : Hb.poly a n = Ha.poly a n := by
    unfold Hb.poly Ha.poly; exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [this, pa a n ha]

lemma ai_of_right {A B C : Pt} (hAB : A ≠ B) (hCB : C ≠ B) (h : ∠ A B C = π / 2) :
    AffineIndependent ℝ ![A, C, B] := by
  rw [affineIndependent_iff_not_collinear_set, Set.pair_comm C B,
    collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  rintro (h1 | h1 | h1 | h1)
  · exact hAB h1
  · exact hCB h1
  · rw [h] at h1; linarith [Real.pi_pos]
  · rw [h] at h1; linarith [Real.pi_pos]

lemma pyth (A B C : Pt) (h : ∠ A B C = π / 2) : dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2 := by
  have E := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord A B C).1 h
  rw [Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord]
  linear_combination (-2) * E

lemma dist_of_sq {x y : Pt} {d : ℝ} (hd : 0 ≤ d) (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = d ^ 2) :
    dist x y = d :=
  (pow_left_inj₀ dist_nonneg hd two_ne_zero).1 (by rw [Prop47to48Aux.dist_sq_coord]; exact h)

/-- Four right angles: opposite sides equal. -/
lemma rect_opp (P Q R S : Pt) (hPQ : P ≠ Q) (hSP : S ≠ P) (aP : ∠ S P Q = π / 2)
    (aQ : ∠ P Q R = π / 2) (aS : ∠ R S P = π / 2) : dist P Q = dist R S := by
  have EP := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord _ _ _).1 aP
  have EQ := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord _ _ _).1 aQ
  have ES := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord _ _ _).1 aS
  have hdet : ((Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0)) ^ 2 =
      dist Q P ^ 2 * dist S P ^ 2 := by
    rw [Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord]
    linear_combination (-((S 0 - P 0) * (Q 0 - P 0) + (S 1 - P 1) * (Q 1 - P 1))) * EP
  have hpos : 0 < dist Q P ^ 2 * dist S P ^ 2 := by
    have := dist_pos.2 (Ne.symm hPQ); have := dist_pos.2 hSP; positivity
  have hne : ((Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0)) ≠ 0 := by
    intro h0; rw [h0] at hdet; linarith
  have k0 : (R 0 - Q 0 - S 0 + P 0) * ((Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0)) = 0 := by
    linear_combination (-(S 1 - P 1)) * (EQ + EP) + (Q 1 - P 1) * (ES + EP)
  have k1 : (R 1 - Q 1 - S 1 + P 1) * ((Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0)) = 0 := by
    linear_combination (-(Q 0 - P 0)) * (ES + EP) + (S 0 - P 0) * (EQ + EP)
  have x0 := (mul_eq_zero.1 k0).resolve_right hne
  have x1 := (mul_eq_zero.1 k1).resolve_right hne
  have : dist P Q ^ 2 = dist R S ^ 2 := by
    rw [Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord]
    have e0 : R 0 - S 0 = Q 0 - P 0 := by linarith
    have e1 : R 1 - S 1 = Q 1 - P 1 := by linarith
    rw [e0, e1]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this

lemma side_pos (n : ℕ) (hn : 3 ≤ n) (c : Pt) (r θ : ℝ) (hr : 0 < r) : 0 < Ha.side n c r θ := by
  unfold Ha.side
  apply dist_pos.2
  intro h
  have e0 : ∀ k : ℕ, Ha.vtx n c r θ k 0 = c 0 + r * Real.cos (θ + 2 * π * k / n) := by
    intro k; simp [Ha.vtx]
  have e1 : ∀ k : ℕ, Ha.vtx n c r θ k 1 = c 1 + r * Real.sin (θ + 2 * π * k / n) := by
    intro k; simp [Ha.vtx]
  have h0 := congrArg (fun p : Pt => p 0) h
  have h1 := congrArg (fun p : Pt => p 1) h
  simp only [e0, e1, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, add_zero, mul_one] at h0 h1
  have hc : Real.cos θ = Real.cos (θ + 2 * π / n) := mul_left_cancel₀ hr.ne' (add_left_cancel h0)
  have hs : Real.sin θ = Real.sin (θ + 2 * π / n) := mul_left_cancel₀ hr.ne' (add_left_cancel h1)
  have ha : Real.cos (2 * π / n) = 1 := by
    have : 2 * π / n = (θ + 2 * π / n) - θ := by ring
    rw [this, Real.cos_sub, ← hc, ← hs]
    linear_combination Real.cos_sq_add_sin_sq θ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hapos : 0 < 2 * π / n := by positivity
  have hale : 2 * π / n ≤ π := by
    rw [div_le_iff₀ hnpos]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hale hapos
  rw [Real.cos_zero] at this; linarith

lemma acb (x : Pt) (r : ℝ) : area (Metric.closedBall x r) = area (Metric.ball x r) := by
  unfold area
  rw [MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball (μ := MeasureTheory.volume)]

lemma not_mem_line (A B D : Pt) (hAB : A ≠ B) (hAD : A ≠ D) (hA : ∠ D A B = π / 2) :
    B ∉ line[ℝ, A, D] := by
  intro hB
  have hcol := collinear_insert_of_mem_affineSpan_pair hB
  have : ({B, A, D} : Set Pt) = {D, A, B} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [this, collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi] at hcol
  rcases hcol with h1 | h1 | h1 | h1
  · exact hAD h1.symm
  · exact hAB h1.symm
  · rw [hA] at h1; linarith [Real.pi_pos]
  · rw [hA] at h1; linarith [Real.pi_pos]

lemma div6 (k n : ℕ) (hn : 1 ≤ n) : 6 ∣ (n + 1) * (2 * Hb.poly k n + n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : Hb.poly k (m + 1) = (m + 1) + (k - 2) * ∑ i ∈ Finset.range (m + 1), i := by
    simp [Hb.poly, Finset.sum_add_distrib, Finset.mul_sum]
  have hs := Finset.sum_range_id_mul_two (m + 1)
  simp only [Nat.add_sub_cancel] at hs
  have hX : (m + 1 + 1) * (2 * Hb.poly k (m + 1) + (m + 1)) =
      (m + 2) * (3 * (m + 1) + (k - 2) * ((m + 1) * m)) := by
    rw [hp, ← hs]; ring
  rw [hX, ← ZMod.natCast_eq_zero_iff]
  push_cast
  generalize ((k - 2 : ℕ) : ZMod 6) = a
  generalize (m : ZMod 6) = b
  revert a b; decide

lemma div6' (n : ℕ) : 6 ∣ (2 * (n * n) + n) * (n + 1) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  generalize (n : ZMod 6) = b
  revert b; decide

/-! ### Equivalences -/

theorem c01_equiv : OldestOpen.Listed.r4u10.c01 ↔ Blind.c01 := by
  have key : ∀ a n : ℕ, 3 ≤ a →
      ((8 * ((a : ℤ) - 2) * Ha.poly a n + ((a : ℤ) - 4) ^ 2 : ℤ) : ℚ) =
        8 * ((a : ℚ) - 2) * Blind.polygonal a n + ((a : ℚ) - 4) ^ 2 := by
    intro a n ha; push_cast; rw [pa a n (by omega)]
  constructor
  · intro h a n ha hn
    obtain ⟨r, hr⟩ := h a n ha hn
    refine ⟨r.natAbs, ?_⟩
    have h2 : ((r.natAbs : ℚ)) ^ 2 = (r : ℚ) ^ 2 := by
      have e : ((r.natAbs : ℤ) : ℚ) ^ 2 = (r : ℚ) ^ 2 := by
        rw [← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
      rw [← e, Int.cast_natCast]
    have k := key a n ha
    rw [hr] at k
    rw [← k, h2]; push_cast; ring
  · intro h a n ha hn
    obtain ⟨m, hm⟩ := h a n ha hn
    refine ⟨m, ?_⟩
    have : ((8 * ((a : ℤ) - 2) * Ha.poly a n + ((a : ℤ) - 4) ^ 2 : ℤ) : ℚ) = (((m : ℤ) * m : ℤ) : ℚ) := by
      rw [key a n ha, hm]; push_cast; ring
    exact_mod_cast this

theorem c02_equiv : OldestOpen.Listed.r4u10.c02 ↔ Blind.c02 := by
  constructor
  · intro h a n ha hn; rw [← pa a n (by omega)]; exact h a n ha hn
  · intro h a n ha hn; rw [pa a n (by omega)]; exact h a n ha hn

theorem c03_equiv : OldestOpen.Listed.r4u10.c03 ↔ Blind.c03 := by
  have hk : ∀ a n : ℕ, 3 ≤ a → ∀ r : ℕ,
      (r : ℤ) ^ 2 = 8 * ((a : ℤ) - 2) * Ha.poly a n + ((a : ℤ) - 4) ^ 2 ↔
        (r : ℚ) ^ 2 = 8 * ((a : ℚ) - 2) * Blind.polygonal a n + ((a : ℚ) - 4) ^ 2 := by
    intro a n ha r
    rw [← pa a n (by omega)]
    constructor <;> intro h
    · exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) h
    · exact_mod_cast h
  constructor
  · intro h a n ha hn
    obtain ⟨r, hr, hn'⟩ := h a n ha hn
    refine ⟨⟨r, (hk a n ha r).1 hr⟩, fun r' hr' => ?_⟩
    have e : (r' : ℤ) ^ 2 = (r : ℤ) ^ 2 := by rw [(hk a n ha r').2 hr', hr]
    have e' : r' ^ 2 = r ^ 2 := by exact_mod_cast e
    have : r' = r := Nat.pow_left_injective (by norm_num : 2 ≠ 0) e'
    subst this; exact hn'.symm
  · intro h a n ha hn
    obtain ⟨⟨r, hr⟩, hu⟩ := h a n ha hn
    exact ⟨r, (hk a n ha r).2 hr, (hu r hr).symm⟩

theorem c04_equiv : OldestOpen.Listed.r4u10.c04 ↔ Blind.c04 := Iff.rfl

theorem c06_equiv : OldestOpen.Listed.r4u10.c06 ↔ Blind.c06 := by
  constructor
  · intro h A B C D hAB hAD hDC hA hD hss
    have hAB' : A ≠ B := by intro e; rw [e, dist_self] at hAB; norm_num at hAB
    have hAD' : A ≠ D := by intro e; rw [e, dist_self] at hAD; norm_num at hAD
    have EA := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord D A B).1 hA
    have ED := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord A D C).1 hD
    have NU : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = 1600 := by
      rw [← Prop47to48Aux.dist_sq_coord, hAB]; norm_num
    have NV : (A 0 - D 0) ^ 2 + (A 1 - D 1) ^ 2 = 900 := by
      rw [← Prop47to48Aux.dist_sq_coord, hAD]; norm_num
    have NW : (D 0 - C 0) ^ 2 + (D 1 - C 1) ^ 2 = 625 := by
      rw [← Prop47to48Aux.dist_sq_coord, hDC]; norm_num
    have K : ((C 0 - D 0) * (B 1 - A 1) - (C 1 - D 1) * (B 0 - A 0)) *
        ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2) = 0 := by
      linear_combination (-((B 1 - A 1) * (D 0 - A 0) - (B 0 - A 0) * (D 1 - A 1))) * ED -
        ((C 1 - D 1) * (D 0 - A 0) - (C 0 - D 0) * (D 1 - A 1)) * EA
    have hx : (C 0 - D 0) * (B 1 - A 1) - (C 1 - D 1) * (B 0 - A 0) = 0 := by
      have h9 : ((C 0 - D 0) * (B 1 - A 1) - (C 1 - D 1) * (B 0 - A 0)) * 900 = 0 := by
        linear_combination K - ((C 0 - D 0) * (B 1 - A 1) - (C 1 - D 1) * (B 0 - A 0)) * NV
      exact (mul_eq_zero.1 h9).resolve_right (by norm_num)
    have hp : ((C 0 - D 0) * (B 0 - A 0) + (C 1 - D 1) * (B 1 - A 1)) ^ 2 = 1000000 := by
      linear_combination ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) * NW + 625 * NU -
        ((C 0 - D 0) * (B 1 - A 1) - (C 1 - D 1) * (B 0 - A 0)) * hx
    have r0 : (C 0 - D 0) * 1600 =
        ((C 0 - D 0) * (B 0 - A 0) + (C 1 - D 1) * (B 1 - A 1)) * (B 0 - A 0) := by
      linear_combination (-(C 0 - D 0)) * NU + (B 1 - A 1) * hx
    have r1 : (C 1 - D 1) * 1600 =
        ((C 0 - D 0) * (B 0 - A 0) + (C 1 - D 1) * (B 1 - A 1)) * (B 1 - A 1) := by
      linear_combination (-(C 1 - D 1)) * NU - (B 0 - A 0) * hx
    have hpm : ((C 0 - D 0) * (B 0 - A 0) + (C 1 - D 1) * (B 1 - A 1) - 1000) *
        ((C 0 - D 0) * (B 0 - A 0) + (C 1 - D 1) * (B 1 - A 1) + 1000) = 0 := by
      linear_combination hp
    rcases mul_eq_zero.1 hpm with hP | hP
    · have c0 : C 0 - D 0 = 25 / 40 * (B 0 - A 0) := by
        linear_combination r0 / 1600 + (B 0 - A 0) * hP / 1600
      have c1 : C 1 - D 1 = 25 / 40 * (B 1 - A 1) := by
        linear_combination r1 / 1600 + (B 1 - A 1) * hP / 1600
      have hC : C - D = (25 / 40 : ℝ) • (B - A) := by
        ext i; fin_cases i <;> simp <;> linarith
      have := h A B C D hAB hAD hA hC
      rw [← this, Real.sqrt_sq dist_nonneg]
    · have c0 : C 0 - D 0 = -(25 / 40) * (B 0 - A 0) := by
        linear_combination r0 / 1600 + (B 0 - A 0) * hP / 1600
      have c1 : C 1 - D 1 = -(25 / 40) * (B 1 - A 1) := by
        linear_combination r1 / 1600 + (B 1 - A 1) * hP / 1600
      have hCe : C = (-(25 / 40) : ℝ) • (B -ᵥ A) +ᵥ D := by
        ext i; fin_cases i <;> simp <;> linarith
      have opp := AffineSubspace.sOppSide_smul_vsub_vadd_left (not_mem_line A B D hAB' hAD' hA)
        (left_mem_affineSpan_pair ℝ A D) (right_mem_affineSpan_pair ℝ A D)
        (t := -(25 / 40)) (by norm_num)
      rw [← hCe] at opp
      exact absurd opp.symm hss.not_sOppSide
  · intro h A B C D hAB hAD hA hC
    have hAB' : A ≠ B := by intro e; rw [e, dist_self] at hAB; norm_num at hAB
    have hAD' : A ≠ D := by intro e; rw [e, dist_self] at hAD; norm_num at hAD
    have EA := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord D A B).1 hA
    have c0 : C 0 - D 0 = 25 / 40 * (B 0 - A 0) := by
      simpa using congrArg (fun p : Pt => p 0) hC
    have c1 : C 1 - D 1 = 25 / 40 * (B 1 - A 1) := by
      simpa using congrArg (fun p : Pt => p 1) hC
    have hDC : dist D C = 25 := by
      rw [dist_comm, dist_eq_norm, hC, norm_smul, ← dist_eq_norm, dist_comm B A, hAB]; norm_num
    have hD : ∠ A D C = π / 2 := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord A D C).2 (by
      linear_combination (A 0 - D 0) * c0 + (A 1 - D 1) * c1 - (25 / 40) * EA)
    have hCe : C = (25 / 40 : ℝ) • (B -ᵥ A) +ᵥ D := by
      rw [vsub_eq_sub, vadd_eq_add, ← hC]; exact (sub_add_cancel C D).symm
    have hss : (line[ℝ, A, D]).SSameSide B C := by
      have := AffineSubspace.sSameSide_smul_vsub_vadd_left (not_mem_line A B D hAB' hAD' hA)
        (left_mem_affineSpan_pair ℝ A D) (right_mem_affineSpan_pair ℝ A D)
        (t := (25 / 40 : ℝ)) (by norm_num)
      rw [← hCe] at this
      exact this.symm
    rw [h A B C D hAB hAD hDC hA hD hss, Real.sq_sqrt (by norm_num)]

theorem c07_equiv : OldestOpen.Listed.r4u10.c07 ↔ Blind.c07 := by
  constructor
  · intro h A B C hI hang
    have hAC : A ≠ C := by simpa using hI.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
    have hBC : B ≠ C := by simpa using hI.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
    have := h A C B hAC hBC hang
    rwa [dist_comm C B] at this
  · intro h A B C hAB hCB hang
    have := h A C B (ai_of_right hAB hCB hang) hang
    rwa [dist_comm C B] at this

theorem c08_equiv : OldestOpen.Listed.r4u10.c08 ↔ Blind.c08 := by
  constructor
  · intro h A B C D hAB hBC hCD hDA a1 a2 a3 a4
    have e := rect_opp B C D A hBC hAB a2 a3 a1
    rw [h A B C D hAB hBC hCD hDA a1 a2 a3 a4, e, dist_comm D A]
  · intro h P Q R S hPQ hQR hRS hSP a1 a2 a3 a4
    have e := rect_opp Q R S P hQR hPQ a2 a3 a1
    rw [h P Q R S hPQ hQR hRS hSP a1 a2 a3 a4, e, dist_comm S P]

theorem c09_equiv : OldestOpen.Listed.r4u10.c09 ↔ Blind.c09 := by
  constructor
  · intro h A B C hI hang
    have hAC : A ≠ C := by simpa using hI.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
    have hBC : B ≠ C := by simpa using hI.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
    have := h A C B hAC hBC hang
    rw [Set.pair_comm C B, dist_comm C B] at this
    exact this
  · intro h A B C hAB hCB hang
    have := h A C B (ai_of_right hAB hCB hang) hang
    rw [Set.pair_comm C B, dist_comm C B] at this
    exact this

theorem c10_equiv : OldestOpen.Listed.r4u10.c10 ↔ Blind.c10 := by
  constructor
  · intro hm m h2
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h2
    have hs : 1 ≤ m ^ 2 := by nlinarith
    set A : Pt := !₂[2 * (m : ℝ), 0] with hA
    set B : Pt := 0 with hB
    set C : Pt := !₂[0, (m : ℝ) ^ 2 - 1] with hC
    have hAB : A ≠ B := by
      intro h
      have h0 : 2 * (m : ℝ) = 0 := by simpa [hA, hB] using congrArg (fun p : Pt => p 0) h
      linarith
    have hCB : C ≠ B := by
      intro h
      have h1 : (m : ℝ) ^ 2 - 1 = 0 := by simpa [hC, hB] using congrArg (fun p : Pt => p 1) h
      nlinarith
    have hang : ∠ A B C = π / 2 :=
      (Prop47to48Aux.angle_eq_pi_div_two_iff_coord A B C).2 (by simp [hA, hB, hC])
    have e : (((2 * m : ℕ) : ℝ) / 2) = m := by push_cast; ring
    have d1 : dist A B = ((2 * m : ℕ) : ℝ) :=
      dist_of_sq (by positivity) (by simp [hA, hB])
    have d2 : dist B C = (((2 * m : ℕ) : ℝ) / 2) ^ 2 - 1 := by
      rw [e]; exact dist_of_sq (by nlinarith) (by simp [hB, hC]; ring)
    have hd := hm (2 * m) ⟨m, by ring⟩ (by omega) A B C hAB hCB hang d1 d2
    have p := pyth A B C hang
    rw [hd, d1, d2, e] at p
    push_cast at p
    have : (((2 * m) ^ 2 + (m ^ 2 - 1) ^ 2 : ℕ) : ℝ) = (((m ^ 2 - 1 + 2) ^ 2 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hs]; linear_combination -p
    exact_mod_cast this
  · intro hb n hev h4 A B C hAB hCB hang hd1 hd2
    obtain ⟨m, rfl⟩ := hev
    have hm : 2 ≤ m := by omega
    have hs : 1 ≤ m ^ 2 := by nlinarith
    have e' : (2 * (m : ℝ)) ^ 2 + ((m : ℝ) ^ 2 - 1) ^ 2 = ((m : ℝ) ^ 2 - 1 + 2) ^ 2 := by
      have := congrArg (Nat.cast : ℕ → ℝ) (hb m hm)
      push_cast [Nat.cast_sub hs] at this
      linarith
    have hx : (((m + m : ℕ) : ℝ) / 2) = m := by push_cast; ring
    rw [hx] at hd2 ⊢
    have p := pyth A B C hang
    rw [hd1, hd2] at p
    push_cast at p
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hR : (0 : ℝ) ≤ (m : ℝ) ^ 2 - 1 + 2 := by nlinarith
    have : dist A C ^ 2 = ((m : ℝ) ^ 2 - 1 + 2) ^ 2 := by rw [p]; linear_combination e'
    exact (pow_left_inj₀ dist_nonneg hR two_ne_zero).1 this

theorem c12_equiv : OldestOpen.Listed.r4u10.c12 ↔ Blind.c12 := by
  constructor
  · rintro h s R - ⟨c, ρ, θ, hρ, rfl, rfl⟩; exact h c ρ θ hρ
  · intro h c r θ hr; exact h _ _ (side_pos 5 (by norm_num) c r θ hr) ⟨c, r, θ, hr, rfl, rfl⟩

theorem c13_equiv : OldestOpen.Listed.r4u10.c13 ↔ Blind.c13 := by
  constructor
  · rintro h s R - ⟨c, ρ, θ, hρ, rfl, rfl⟩; exact h c ρ θ hρ
  · intro h c r θ hr; exact h _ _ (side_pos 6 (by norm_num) c r θ hr) ⟨c, r, θ, hr, rfl, rfl⟩

theorem c14_equiv : OldestOpen.Listed.r4u10.c14 ↔ Blind.c14 := by
  constructor
  · rintro h s R - ⟨c, ρ, θ, hρ, rfl, rfl⟩; exact h c ρ θ hρ
  · intro h c r θ hr; exact h _ _ (side_pos 7 (by norm_num) c r θ hr) ⟨c, r, θ, hr, rfl, rfl⟩

theorem c15_equiv : OldestOpen.Listed.r4u10.c15 ↔ Blind.c15 := by
  constructor
  · rintro h s R - ⟨c, ρ, θ, hρ, rfl, rfl⟩; exact h c ρ θ hρ
  · intro h c r θ hr; exact h _ _ (side_pos 8 (by norm_num) c r θ hr) ⟨c, r, θ, hr, rfl, rfl⟩

theorem c16_equiv : OldestOpen.Listed.r4u10.c16 ↔ Blind.c16 := by
  constructor
  · rintro h s R - ⟨c, ρ, θ, hρ, rfl, rfl⟩; exact h c ρ θ hρ
  · intro h c r θ hr; exact h _ _ (side_pos 9 (by norm_num) c r θ hr) ⟨c, r, θ, hr, rfl, rfl⟩

theorem c17_equiv : OldestOpen.Listed.r4u10.c17 ↔ Blind.c17 := by
  constructor
  · rintro h s R - ⟨c, ρ, θ, hρ, rfl, rfl⟩; exact h c ρ θ hρ
  · intro h c r θ hr; exact h _ _ (side_pos 10 (by norm_num) c r θ hr) ⟨c, r, θ, hr, rfl, rfl⟩

theorem c18_equiv : OldestOpen.Listed.r4u10.c18 ↔ Blind.c18 := by
  constructor
  · rintro h s R - ⟨c, ρ, θ, hρ, rfl, rfl⟩; exact h c ρ θ hρ
  · intro h c r θ hr; exact h _ _ (side_pos 11 (by norm_num) c r θ hr) ⟨c, r, θ, hr, rfl, rfl⟩

theorem c19_equiv : OldestOpen.Listed.r4u10.c19 ↔ Blind.c19 := by
  constructor
  · rintro h s R - ⟨c, ρ, θ, hρ, rfl, rfl⟩; exact h c ρ θ hρ
  · intro h c r θ hr; exact h _ _ (side_pos 12 (by norm_num) c r θ hr) ⟨c, r, θ, hr, rfl, rfl⟩

theorem c23_equiv : OldestOpen.Listed.r4u10.c23 ↔ Blind.c23 := Iff.rfl

theorem c20_equiv : OldestOpen.Listed.r4u10.c20 ↔ Blind.c20 := by
  have hS : ∀ a n : ℕ, 3 ≤ a → (∑ j ∈ Finset.Icc 1 n, Blind.polygonal a j) =
      ((∑ j ∈ Finset.Icc 1 n, Hb.poly a j : ℕ) : ℚ) := by
    intro a n ha
    push_cast
    exact Finset.sum_congr rfl (fun j _ => (pb a j (by omega)).symm)
  constructor
  · intro h a n ha hn
    rw [hS a n ha, h a n ha hn, Nat.cast_div (div6 a n hn) (by norm_num)]
    push_cast
    rw [pb a n (by omega)]; ring
  · intro h k n hk hn
    have hb := h k n hk hn
    rw [hS k n hk] at hb
    have h6 : 6 * (∑ j ∈ Finset.Icc 1 n, Hb.poly k j) = (n + 1) * (2 * Hb.poly k n + n) := by
      have : ((6 * ∑ j ∈ Finset.Icc 1 n, Hb.poly k j : ℕ) : ℚ) =
          (((n + 1) * (2 * Hb.poly k n + n) : ℕ) : ℚ) := by
        rw [Nat.cast_mul, hb]; push_cast; rw [pb k n (by omega)]; ring
      exact_mod_cast this
    rw [← h6, Nat.mul_div_cancel_left _ (by norm_num)]

theorem c21_equiv : OldestOpen.Listed.r4u10.c21 ↔ Blind.c21 := by
  constructor
  · intro h c d hd; rw [← acb, sq]; exact h c d hd
  · intro h O d hd; rw [acb, ← sq]; exact h O d hd

theorem c22_equiv : OldestOpen.Listed.r4u10.c22 ↔ Blind.c22 := by
  constructor
  · intro h c r hr; rw [← acb]; exact h c r hr
  · intro h O r hr; rw [acb]; exact h O r hr

theorem c25_equiv : OldestOpen.Listed.r4u10.c25 ↔ Blind.c25 := by
  constructor
  · intro h n hn
    rw [h n hn, show 2 * n ^ 2 + n = 2 * (n * n) + n by ring]
    exact Nat.mul_div_cancel' (div6' n)
  · intro h n hn
    have := h n hn
    rw [show 2 * n ^ 2 + n = 2 * (n * n) + n by ring] at this
    rw [← this, Nat.mul_div_cancel_left _ (by norm_num)]

theorem c26_equiv : OldestOpen.Listed.r4u10.c26 ↔ Blind.c26 := Iff.rfl

end OldestOpen.Listed.r4u10.Fidelity
