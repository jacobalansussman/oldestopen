import OldestOpen.Listed.r2u05a
import OldestOpen.Listed.r2u05b
import OldestOpen.Fidelity.r2u05Blind

/-!
# Fidelity check, unit r2u05 (Euclid, *Elements* III.33 – V.23)

Equivalences between the main statements (`OldestOpen.Listed.r2u05`) and the blind ones
(`OldestOpen.Listed.r2u05.Blind`). Not proved, because the statements differ: V.1–V.6 and V.15 (`c26`–`c31`,
`c41`), where the main side reads "multiple" by Def. V.2 (a multiple `m ≥ 2`) and the blind side allows `m = 1`.
-/

open EuclideanGeometry OldestOpen.Euclid Real

namespace OldestOpen.Fidelity.r2u05

/-! ## Tangency -/

private lemma dsq (T Z O : Pt) (t : ℝ) :
    dist (AffineMap.lineMap T Z t) O ^ 2 =
      dist T O ^ 2 + 2 * t * inner ℝ (Z - T) (T - O) + t ^ 2 * ‖Z - T‖ ^ 2 := by
  have e : AffineMap.lineMap T Z t - O = (T - O) + t • (Z - T) := by
    rw [AffineMap.lineMap_apply_module]; module
  rw [dist_eq_norm, e, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    dist_eq_norm, real_inner_comm]
  ring

/-- On a line through a point `T` of a circle: no point inside the circle iff `T` is the only common point. -/
private lemma core {L : AffineSubspace ℝ Pt} {T O : Pt} {ρ : ℝ} (hT : T ∈ L) (hd : dist T O = ρ) :
    (∀ Z ∈ L, ρ ≤ dist Z O) ↔ (∀ Z ∈ L, dist Z O = ρ → Z = T) := by
  have hρ : 0 ≤ ρ := hd ▸ dist_nonneg
  constructor
  · intro h Z hZ hZd
    by_contra hne
    have hb : 0 < ‖Z - T‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2
    have e1 := dsq T Z O 1
    have e2 := dsq T Z O (1 / 2)
    rw [AffineMap.lineMap_apply_one, hZd, hd] at e1
    have hM := h _ (AffineMap.lineMap_mem (1 / 2 : ℝ) hT hZ)
    have h3 : ρ ^ 2 ≤ dist (AffineMap.lineMap T Z (1 / 2 : ℝ)) O ^ 2 := pow_le_pow_left₀ hρ hM 2
    rw [e2, hd] at h3
    nlinarith
  · intro h Z hZ
    by_contra hlt
    push_neg at hlt
    have hne : Z ≠ T := by rintro rfl; linarith
    have hb : 0 < ‖Z - T‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2
    have e1 := dsq T Z O 1
    rw [AffineMap.lineMap_apply_one, hd] at e1
    have h1 : dist Z O ^ 2 < ρ ^ 2 := by
      have := dist_nonneg (x := Z) (y := O); nlinarith
    set a := inner ℝ (Z - T) (T - O) with ha
    set b := ‖Z - T‖ ^ 2 with hb'
    have ha0 : a ≠ 0 := by intro h0; rw [h0] at e1; nlinarith
    have e2 := dsq T Z O (-2 * a / b)
    have ht : 2 * (-2 * a / b) * a + (-2 * a / b) ^ 2 * b = 0 := by field_simp; ring
    have hW : dist (AffineMap.lineMap T Z (-2 * a / b)) O = ρ := by
      have h4 : dist (AffineMap.lineMap T Z (-2 * a / b)) O ^ 2 = ρ ^ 2 := by rw [e2, hd]; linarith
      exact (sq_eq_sq₀ dist_nonneg hρ).1 h4
    have hWT := h _ (AffineMap.lineMap_mem (-2 * a / b) hT hZ) hW
    have hd0 := dist_lineMap_left T Z (-2 * a / b)
    rw [hWT, dist_self] at hd0
    have ht0 : -2 * a / b = 0 := by
      rcases mul_eq_zero.1 hd0.symm with h5 | h5
      · exact norm_eq_zero.1 h5
      · exact absurd h5 (dist_ne_zero.2 (Ne.symm hne))
    rcases div_eq_zero_iff.1 ht0 with h5 | h5
    · exact ha0 (by linarith)
    · linarith

private lemma touches_iff (O : Pt) (r : ℝ) (X Y : Pt) :
    OldestOpen.Listed.r2u05.Touches O r X Y ↔ OldestOpen.Listed.r2u05.Blind.Touches O r X Y := by
  unfold OldestOpen.Listed.r2u05.Touches OldestOpen.Listed.r2u05.Blind.Touches
  constructor
  · rintro ⟨T, hw, hd, h⟩
    exact ⟨T, mem_segment_iff_wbtw.2 hw, hd, (core hw.mem_affineSpan hd).1 h⟩
  · rintro ⟨T, hs, hd, h⟩
    have hw := mem_segment_iff_wbtw.1 hs
    exact ⟨T, hw, hd, (core hw.mem_affineSpan hd).2 h⟩

private lemma circ_iff {n : ℕ} [NeZero n] (P : Fin n → Pt) (O : Pt) (r : ℝ) :
    OldestOpen.Listed.r2u05.Blind.CircumAbout P O r ↔
      ∀ i, OldestOpen.Listed.r2u05.Touches O r (P i) (P (i + 1)) := by
  simp only [OldestOpen.Listed.r2u05.Blind.CircumAbout, touches_iff]

/-! ## Regular polygons -/

private lemma reg_iff {n : ℕ} [NeZero n] (h2 : ∀ i : Fin n, i + 2 ≠ i ∧ i + 2 ≠ i + 1) (V : Fin n → Pt) :
    OldestOpen.Listed.r2u05.RegularPolygon V ↔ OldestOpen.Listed.r2u05.Blind.RegularPoly V := by
  unfold OldestOpen.Listed.r2u05.RegularPolygon OldestOpen.Listed.r2u05.Blind.RegularPoly
    OldestOpen.Listed.r2u05.Blind.ConvexPoly
  constructor
  · rintro ⟨h01, hd, ha, hc⟩
    refine ⟨fun i => ⟨?_, fun j k hj1 hj2 hk1 hk2 => (hc i j hj1 hj2).trans (hc i k hk1 hk2).symm⟩,
      fun i j => (hd i).trans (hd j).symm, fun i j => (ha i).trans (ha j).symm⟩
    intro e
    apply h01
    have h3 := hd i
    rw [e, dist_self] at h3
    exact dist_eq_zero.1 h3.symm
  · rintro ⟨hc, hd, ha⟩
    refine ⟨by simpa only [zero_add] using (hc 0).1, fun i => by simpa only [zero_add] using hd i 0,
      fun i => by simpa only [zero_sub, zero_add] using ha i 0,
      fun i j hj1 hj2 => (hc i).2 j (i + 2) hj1 hj2 (h2 i).1 (h2 i).2⟩

private lemma h5 : ∀ i : Fin 5, i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by decide
private lemma h6 : ∀ i : Fin 6, i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by decide
private lemma h15 : ∀ i : Fin 15, i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by decide

/-! ## Squares (lemmas copied from the main file, where they are private) -/

private lemma inner2 (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

private lemma perp2 {u v w : Pt} (hu : u ≠ 0) (hv0 : v ≠ 0) (hv : inner ℝ u v = 0)
    (hw : inner ℝ u w = 0) : w = (inner ℝ v w / ‖v‖ ^ 2) • v := by
  rw [inner2] at hv hw
  have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hcross : v 0 * w 1 - v 1 * w 0 = 0 := by
    rcases hu' with h | h
    · apply mul_left_cancel₀ h
      linear_combination w 1 * hv - v 1 * hw
    · apply mul_left_cancel₀ h
      linear_combination v 0 * hw - w 0 * hv
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner2]; ring
  have hpos : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by rw [← hn]; positivity
  rw [inner2, hn]
  have h0 : w 0 = (v 0 * w 0 + v 1 * w 1) / (v 0 ^ 2 + v 1 ^ 2) * v 0 := by
    rw [div_mul_eq_mul_div, eq_div_iff hpos]; linear_combination (-(v 1)) * hcross
  have h1 : w 1 = (v 0 * w 0 + v 1 * w 1) / (v 0 ^ 2 + v 1 ^ 2) * v 1 := by
    rw [div_mul_eq_mul_div, eq_div_iff hpos]; linear_combination (v 0) * hcross
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

private lemma inner_of_ang_right {a b c : Pt} (h : ∠ a b c = π / 2) : inner ℝ (a - b) (c - b) = 0 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h
  exact h

private lemma inner_aux (u v : Pt) (k : ℝ) (huv : inner ℝ v u = 0) :
    inner ℝ (-(k • v)) ((1 - k) • v - u) = -(k * (1 - k)) * ‖v‖ ^ 2 := by
  simp only [inner_neg_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, huv]
  ring

private lemma sq_struct {A B C D : Pt} (h : OldestOpen.Listed.r2u05.IsSquare A B C D) :
    C = B + (D - A) ∧ inner ℝ (B - A) (D - A) = 0 ∧ ‖B - A‖ = ‖D - A‖ ∧ B - A ≠ 0 := by
  obtain ⟨hAB, d1, d2, d3, a1, a2, a3, -⟩ := h
  have hu : B - A ≠ 0 := sub_ne_zero.2 hAB.symm
  have huv : inner ℝ (B - A) (D - A) = 0 := by rw [real_inner_comm]; exact inner_of_ang_right a1
  have hn : ‖B - A‖ = ‖D - A‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, d1, d2, d3]
  have hv : D - A ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; exact hu (norm_eq_zero.1 hn)
  have h2 : inner ℝ (B - A) (C - B) = 0 := by
    have := inner_of_ang_right a2
    rw [show A - B = -(B - A) by abel, inner_neg_left, neg_eq_zero] at this
    exact this
  have hk := perp2 hu hv huv h2
  set k := inner ℝ (D - A) (C - B) / ‖D - A‖ ^ 2
  have hCB : ‖C - B‖ = ‖D - A‖ := by
    rw [← hn, ← dist_eq_norm, ← dist_eq_norm, dist_comm C B, ← d1, dist_comm]
  have hvpos : 0 < ‖D - A‖ := norm_pos_iff.2 hv
  have habs : |k| = 1 := by
    rw [hk, norm_smul, Real.norm_eq_abs] at hCB
    calc |k| = |k| * ‖D - A‖ / ‖D - A‖ := by field_simp
      _ = 1 := by rw [hCB, div_self hvpos.ne']
  have h3 := inner_of_ang_right a3
  have e1 : B - C = -(k • (D - A)) := by rw [← hk]; abel
  have e2 : D - C = (1 - k) • (D - A) - (B - A) := by
    rw [show D - C = (D - A) - (B - A) - (C - B) by abel, hk]; module
  rw [e1, e2, inner_aux _ _ _ (by rw [real_inner_comm]; exact huv)] at h3
  have hk1 : k * (1 - k) = 0 := by
    have : k * (1 - k) * ‖D - A‖ ^ 2 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  have hk' : k = 1 := by
    rcases mul_eq_zero.1 hk1 with h | h
    · rw [h, abs_zero] at habs; norm_num at habs
    · linarith
  refine ⟨?_, huv, hn, hu⟩
  rw [hk', one_smul] at hk
  rw [← hk]; abel

/-- In a square `A B C D`, the vertices `C`, `D` lie strictly on one side of `AB`. -/
private lemma sq_side {A B C D : Pt} (h : OldestOpen.Listed.r2u05.IsSquare A B C D) :
    (line[ℝ, A, B]).SSameSide C D := by
  obtain ⟨hC, huv, hn, hu⟩ := sq_struct h
  have hD : D ∉ line[ℝ, A, B] := by
    intro hm
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hm
    have e : D - A = t • (B - A) := by rw [← ht, AffineMap.lineMap_apply_module]; module
    rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq] at huv
    have hpos : 0 < ‖B - A‖ := norm_pos_iff.2 hu
    have ht0 : t = 0 := by
      rcases mul_eq_zero.1 huv with h | h
      · exact h
      · exact absurd h (pow_ne_zero 2 hpos.ne')
    rw [e, ht0, zero_smul, norm_zero] at hn
    exact hu (norm_eq_zero.1 hn)
  have := AffineSubspace.sSameSide_smul_vsub_vadd_left hD (left_mem_affineSpan_pair ℝ A B)
    (right_mem_affineSpan_pair ℝ A B) (one_pos (α := ℝ))
  convert this using 1
  rw [hC, one_smul, vsub_eq_sub, vadd_eq_add]; abel

private lemma sq_rot {A B C D : Pt} (h : OldestOpen.Listed.r2u05.IsSquare A B C D) :
    OldestOpen.Listed.r2u05.IsSquare B C D A := by
  obtain ⟨hAB, d1, d2, d3, a1, a2, a3, a4⟩ := h
  refine ⟨?_, d2, d3, (d1.trans (d2.trans d3)).symm, a2, a3, a4, a1⟩
  intro e; apply hAB; rw [← dist_eq_zero, d1, e, dist_self]

private lemma sq_iff (A B C D : Pt) :
    OldestOpen.Listed.r2u05.IsSquare A B C D ↔ OldestOpen.Listed.r2u05.Blind.IsSquare ![A, B, C, D] := by
  constructor
  · intro h
    have h2 := sq_rot h
    have h3 := sq_rot h2
    have h4 := sq_rot h3
    have s1 := sq_side h
    have s2 := sq_side h2
    have s3 := sq_side h3
    have s4 := sq_side h4
    have hBC : B ≠ C := h2.1
    have hCD : C ≠ D := h3.1
    have hDA : D ≠ A := h4.1
    obtain ⟨hAB, d1, d2, d3, a1, a2, a3, a4⟩ := h
    refine ⟨fun i => ⟨?_, fun j k hj1 hj2 hk1 hk2 => ?_⟩, fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> simpa
    · fin_cases i <;> fin_cases j <;> simp at hj1 hj2 ⊢ <;> fin_cases k <;> simp at hk1 hk2 ⊢ <;>
        first
        | exact s1 | exact s1.symm | exact s1.trans s1.symm | exact s1.symm.trans s1
        | exact s2 | exact s2.symm | exact s2.trans s2.symm | exact s2.symm.trans s2
        | exact s3 | exact s3.symm | exact s3.trans s3.symm | exact s3.symm.trans s3
        | exact s4 | exact s4.symm | exact s4.trans s4.symm | exact s4.symm.trans s4
    · have e : ∀ i : Fin 4, dist (![A, B, C, D] i) (![A, B, C, D] (i + 1)) = dist A B := by
        intro i; fin_cases i <;> simp <;> linarith
      rw [e i, e j]
    · fin_cases i <;> simp <;> assumption
  · rintro ⟨hc, hd, ha⟩
    have e0 := (hc 0).1
    have d01 := hd 0 1
    have d12 := hd 1 2
    have d23 := hd 2 3
    have a0 := ha 0
    have a1 := ha 1
    have a2 := ha 2
    have a3 := ha 3
    simp at e0 d01 d12 d23 a0 a1 a2 a3
    exact ⟨e0, d01, d12, d23, a0, a1, a2, a3⟩

private lemma eta4 (P : Fin 4 → Pt) : P = ![P 0, P 1, P 2, P 3] := by
  funext i; fin_cases i <;> rfl

private lemma forall4 {p : Pt → Prop} {A B C D : Pt} :
    (∀ i, p (![A, B, C, D] i)) ↔ p A ∧ p B ∧ p C ∧ p D := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i
    exacts [h0, h1, h2, h3]

private lemma range4 (A B C D : Pt) : Set.range ![A, B, C, D] = {A, B, C, D} := by
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]

private lemma circ4 (O : Pt) (r : ℝ) (A B C D : Pt) :
    OldestOpen.Listed.r2u05.Blind.CircumAbout ![A, B, C, D] O r ↔
      OldestOpen.Listed.r2u05.Touches O r A B ∧ OldestOpen.Listed.r2u05.Touches O r B C ∧
        OldestOpen.Listed.r2u05.Touches O r C D ∧ OldestOpen.Listed.r2u05.Touches O r D A := by
  rw [circ_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2, by simpa using h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3

/-! ## Equivalences -/

theorem c01_equiv : OldestOpen.Listed.r2u05.c01 ↔ OldestOpen.Listed.r2u05.Blind.c01 := by
  constructor
  · intro h A B D E F hAB hDEF
    obtain ⟨K, C, cK, cC, hC, h1, h2, h3⟩ := h A B D E F hAB hDEF
    exact ⟨K, C, cK, cC, h1.trans h2.symm, h1.symm, hC, fun Q hQ => h3 Q (hQ.trans h1)⟩
  · intro h A B D E F hAB hDEF
    obtain ⟨O, P, cO, cP, h1, h2, hP, h3⟩ := h A B D E F hAB hDEF
    exact ⟨O, P, cO, cP, hP, h2.symm, h1.symm.trans h2.symm, fun X hX => h3 X (hX.trans h2)⟩

theorem c02_equiv : OldestOpen.Listed.r2u05.c02 ↔ OldestOpen.Listed.r2u05.Blind.c02 :=
  Iff.rfl

theorem c03_equiv : OldestOpen.Listed.r2u05.c03 ↔ OldestOpen.Listed.r2u05.Blind.c03 := by
  constructor
  · intro h O A B C D E r _ hA hB hC hD hl h1 h2
    exact h O A C B D E (hA.trans hC.symm) (hB.trans hC.symm) (hD.trans hC.symm) h1 h2 hl
  · intro h O A B C D E hA hC hD h1 h2 hl
    refine h O A C B D E (dist B O) ?_ hA hC rfl hD hl h1 h2
    by_contra hneg
    have hB0 : dist B O = 0 := le_antisymm (not_lt.1 hneg) dist_nonneg
    apply h1.left_ne_right
    rw [dist_eq_zero.1 (hA.trans hB0), dist_eq_zero.1 hB0]

theorem c04_equiv : OldestOpen.Listed.r2u05.c04 ↔ OldestOpen.Listed.r2u05.Blind.c04 := by
  constructor
  · intro h O P A C T r hr hP hA hC hAC hs hT ht
    exact h O r P C A T hr hP hC hA hAC hs hT ((core (right_mem_affineSpan_pair ℝ P T) hT).2 ht)
  · intro h O ρ D A C B hρ hD hA hC hCA hs hB ht
    exact h O D C A B ρ hρ hD hC hA hCA hs hB ((core (right_mem_affineSpan_pair ℝ D B) hB).1 ht)

theorem c05_equiv : OldestOpen.Listed.r2u05.c05 ↔ OldestOpen.Listed.r2u05.Blind.c05 := by
  constructor
  · intro h O P A C T r hr hP hA hC hAC hs hT he
    exact (core (right_mem_affineSpan_pair ℝ P T) hT).1 (h O r P C A T hr hP hC hA hAC hs hT he)
  · intro h O ρ D A C B hρ hD hA hC hCA hs hB he
    exact (core (right_mem_affineSpan_pair ℝ D B) hB).2 (h O D C A B ρ hρ hD hC hA hCA hs hB he)

theorem c06_equiv : OldestOpen.Listed.r2u05.c06 ↔ OldestOpen.Listed.r2u05.Blind.c06 :=
  Iff.rfl

theorem c07_equiv : OldestOpen.Listed.r2u05.c07 ↔ OldestOpen.Listed.r2u05.Blind.c07 := by
  constructor <;>
  · intro h O R D E F hOR hDEF
    obtain ⟨A, B, C, hA, hB, hC, hi, h1, h2, h3, a1, a2, a3⟩ := h O R D E F hOR hDEF
    exact ⟨A, B, C, hA, hB, hC, hi, h1, h2, h3, a1, a2, by rw [angle_comm, a3, angle_comm]⟩

theorem c08_equiv : OldestOpen.Listed.r2u05.c08 ↔ OldestOpen.Listed.r2u05.Blind.c08 := by
  simp only [OldestOpen.Listed.r2u05.c08, OldestOpen.Listed.r2u05.Blind.c08, touches_iff]
  constructor <;>
  · intro h O R D E F hOR hDEF
    obtain ⟨A, B, C, hA, hB, hC, hi, h1, h2, h3, a1, a2, a3⟩ := h O R D E F hOR hDEF
    exact ⟨A, B, C, hA, hB, hC, hi, h1, h2, h3, a1, a2, by rw [angle_comm, a3, angle_comm]⟩

theorem c09_equiv : OldestOpen.Listed.r2u05.c09 ↔ OldestOpen.Listed.r2u05.Blind.c09 := by
  simp only [OldestOpen.Listed.r2u05.c09, OldestOpen.Listed.r2u05.Blind.c09, touches_iff]

theorem c10_equiv : OldestOpen.Listed.r2u05.c10 ↔ OldestOpen.Listed.r2u05.Blind.c10 :=
  Iff.rfl

theorem c11_equiv : OldestOpen.Listed.r2u05.c11 ↔ OldestOpen.Listed.r2u05.Blind.c11 :=
  Iff.rfl

theorem c12_equiv : OldestOpen.Listed.r2u05.c12 ↔ OldestOpen.Listed.r2u05.Blind.c12 := by
  constructor
  · intro h O R hOR
    obtain ⟨A, B, C, D, cA, cB, cC, cD, hs, dA, dB, dC, dD⟩ := h O R hOR
    exact ⟨![A, B, C, D], (forall4 (p := Constructible {O, R})).2 ⟨cA, cB, cC, cD⟩, (sq_iff A B C D).1 hs,
      (forall4 (p := fun X => dist X O = dist R O)).2 ⟨dA, dB, dC, dD⟩⟩
  · intro h O P hOP
    obtain ⟨Q, hc, hs, hi⟩ := h O P hOP
    obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, Q = ![A, B, C, D] := ⟨_, _, _, _, eta4 Q⟩
    obtain ⟨cA, cB, cC, cD⟩ := (forall4 (p := Constructible {O, P})).1 hc
    obtain ⟨dA, dB, dC, dD⟩ := (forall4 (p := fun X => dist X O = dist P O)).1 hi
    exact ⟨A, B, C, D, cA, cB, cC, cD, (sq_iff A B C D).2 hs, dA, dB, dC, dD⟩

theorem c13_equiv : OldestOpen.Listed.r2u05.c13 ↔ OldestOpen.Listed.r2u05.Blind.c13 := by
  constructor
  · intro h O R hOR
    obtain ⟨A, B, C, D, cA, cB, cC, cD, hs, t1, t2, t3, t4⟩ := h O R hOR
    exact ⟨![A, B, C, D], (forall4 (p := Constructible {O, R})).2 ⟨cA, cB, cC, cD⟩, (sq_iff A B C D).1 hs,
      (circ4 O _ A B C D).2 ⟨t1, t2, t3, t4⟩⟩
  · intro h O P hOP
    obtain ⟨Q, hc, hs, hi⟩ := h O P hOP
    obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, Q = ![A, B, C, D] := ⟨_, _, _, _, eta4 Q⟩
    obtain ⟨cA, cB, cC, cD⟩ := (forall4 (p := Constructible {O, P})).1 hc
    obtain ⟨t1, t2, t3, t4⟩ := (circ4 O _ A B C D).1 hi
    exact ⟨A, B, C, D, cA, cB, cC, cD, (sq_iff A B C D).2 hs, t1, t2, t3, t4⟩

theorem c14_equiv : OldestOpen.Listed.r2u05.c14 ↔ OldestOpen.Listed.r2u05.Blind.c14 := by
  constructor
  · intro h Q hs
    obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, Q = ![A, B, C, D] := ⟨_, _, _, _, eta4 Q⟩
    obtain ⟨K, X, cK, cX, hpos, t1, t2, t3, t4⟩ := h A B C D ((sq_iff A B C D).2 hs)
    exact ⟨K, X, by rw [range4]; exact cK, by rw [range4]; exact cX, hpos,
      (circ4 K _ A B C D).2 ⟨t1, t2, t3, t4⟩⟩
  · intro h A B C D hs
    obtain ⟨O, X, cO, cX, hpos, hc⟩ := h ![A, B, C, D] ((sq_iff A B C D).1 hs)
    obtain ⟨t1, t2, t3, t4⟩ := (circ4 O _ A B C D).1 hc
    rw [range4] at cO cX
    exact ⟨O, X, cO, cX, hpos, t1, t2, t3, t4⟩

theorem c15_equiv : OldestOpen.Listed.r2u05.c15 ↔ OldestOpen.Listed.r2u05.Blind.c15 := by
  constructor
  · intro h Q hs
    obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, Q = ![A, B, C, D] := ⟨_, _, _, _, eta4 Q⟩
    obtain ⟨K, cK, h1, h2, h3⟩ := h A B C D ((sq_iff A B C D).2 hs)
    refine ⟨K, by rw [range4]; exact cK, ?_⟩
    intro i
    fin_cases i <;> simp [h1, h2, h3]
  · intro h A B C D hs
    obtain ⟨O, cO, hc⟩ := h ![A, B, C, D] ((sq_iff A B C D).1 hs)
    rw [range4] at cO
    exact ⟨O, cO, by simpa using hc 1, by simpa using hc 2, by simpa using hc 3⟩

theorem c16_equiv : OldestOpen.Listed.r2u05.c16 ↔ OldestOpen.Listed.r2u05.Blind.c16 :=
  Iff.rfl

theorem c17_equiv : OldestOpen.Listed.r2u05.c17 ↔ OldestOpen.Listed.r2u05.Blind.c17 := by
  simp only [OldestOpen.Listed.r2u05.c17, OldestOpen.Listed.r2u05.Blind.c17, OldestOpen.Listed.r2u05.Blind.InscribeRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeRegular, OldestOpen.Listed.r2u05.Blind.InscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.InscribedIn, circ_iff, ← reg_iff h5, ← reg_iff h6, ← reg_iff h15]

theorem c18_equiv : OldestOpen.Listed.r2u05.c18 ↔ OldestOpen.Listed.r2u05.Blind.c18 := by
  simp only [OldestOpen.Listed.r2u05.c18, OldestOpen.Listed.r2u05.Blind.c18, OldestOpen.Listed.r2u05.Blind.InscribeRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeRegular, OldestOpen.Listed.r2u05.Blind.InscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.InscribedIn, circ_iff, ← reg_iff h5, ← reg_iff h6, ← reg_iff h15]

theorem c19_equiv : OldestOpen.Listed.r2u05.c19 ↔ OldestOpen.Listed.r2u05.Blind.c19 := by
  simp only [OldestOpen.Listed.r2u05.c19, OldestOpen.Listed.r2u05.Blind.c19, OldestOpen.Listed.r2u05.Blind.InscribeRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeRegular, OldestOpen.Listed.r2u05.Blind.InscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.InscribedIn, circ_iff, ← reg_iff h5, ← reg_iff h6, ← reg_iff h15]

theorem c20_equiv : OldestOpen.Listed.r2u05.c20 ↔ OldestOpen.Listed.r2u05.Blind.c20 := by
  simp only [OldestOpen.Listed.r2u05.c20, OldestOpen.Listed.r2u05.Blind.c20, OldestOpen.Listed.r2u05.Blind.InscribeRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeRegular, OldestOpen.Listed.r2u05.Blind.InscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.InscribedIn, circ_iff, ← reg_iff h5, ← reg_iff h6, ← reg_iff h15]

theorem c21_equiv : OldestOpen.Listed.r2u05.c21 ↔ OldestOpen.Listed.r2u05.Blind.c21 := by
  simp only [OldestOpen.Listed.r2u05.c21, OldestOpen.Listed.r2u05.Blind.c21, OldestOpen.Listed.r2u05.Blind.InscribeRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeRegular, OldestOpen.Listed.r2u05.Blind.InscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.InscribedIn, circ_iff, ← reg_iff h5, ← reg_iff h6, ← reg_iff h15]

theorem c22_equiv : OldestOpen.Listed.r2u05.c22 ↔ OldestOpen.Listed.r2u05.Blind.c22 := by
  simp only [OldestOpen.Listed.r2u05.c22, OldestOpen.Listed.r2u05.Blind.c22, OldestOpen.Listed.r2u05.Blind.InscribeRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeRegular, OldestOpen.Listed.r2u05.Blind.InscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.InscribedIn, circ_iff, ← reg_iff h5, ← reg_iff h6, ← reg_iff h15]

theorem c23_equiv : OldestOpen.Listed.r2u05.c23 ↔ OldestOpen.Listed.r2u05.Blind.c23 := by
  simp only [OldestOpen.Listed.r2u05.c23, OldestOpen.Listed.r2u05.Blind.c23, OldestOpen.Listed.r2u05.Blind.InscribeRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeRegular, OldestOpen.Listed.r2u05.Blind.InscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.InscribedIn, circ_iff, ← reg_iff h5, ← reg_iff h6, ← reg_iff h15]

theorem c24_equiv : OldestOpen.Listed.r2u05.c24 ↔ OldestOpen.Listed.r2u05.Blind.c24 := by
  simp only [OldestOpen.Listed.r2u05.c24, OldestOpen.Listed.r2u05.Blind.c24, OldestOpen.Listed.r2u05.Blind.InscribeRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeRegular, OldestOpen.Listed.r2u05.Blind.InscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.InscribedIn, circ_iff, ← reg_iff h5, ← reg_iff h6, ← reg_iff h15]

theorem c25_equiv : OldestOpen.Listed.r2u05.c25 ↔ OldestOpen.Listed.r2u05.Blind.c25 := by
  simp only [OldestOpen.Listed.r2u05.c25, OldestOpen.Listed.r2u05.Blind.c25, OldestOpen.Listed.r2u05.Blind.InscribeRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeRegular, OldestOpen.Listed.r2u05.Blind.InscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.CircumscribeCircleRegular, OldestOpen.Listed.r2u05.Blind.InscribedIn, circ_iff, ← reg_iff h5, ← reg_iff h6, ← reg_iff h15]

theorem c32_equiv : OldestOpen.Listed.r2u05.c32 ↔ OldestOpen.Listed.r2u05.Blind.c32 :=
  Iff.rfl

theorem c33_equiv : OldestOpen.Listed.r2u05.c33 ↔ OldestOpen.Listed.r2u05.Blind.c33 :=
  Iff.rfl

theorem c34_equiv : OldestOpen.Listed.r2u05.c34 ↔ OldestOpen.Listed.r2u05.Blind.c34 :=
  Iff.rfl

theorem c35_equiv : OldestOpen.Listed.r2u05.c35 ↔ OldestOpen.Listed.r2u05.Blind.c35 :=
  Iff.rfl

theorem c36_equiv : OldestOpen.Listed.r2u05.c36 ↔ OldestOpen.Listed.r2u05.Blind.c36 :=
  Iff.rfl

theorem c37_equiv : OldestOpen.Listed.r2u05.c37 ↔ OldestOpen.Listed.r2u05.Blind.c37 :=
  Iff.rfl

theorem c38_equiv : OldestOpen.Listed.r2u05.c38 ↔ OldestOpen.Listed.r2u05.Blind.c38 := by
  constructor
  · intro h n a b hn ha hb hr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact h k a b ha hb hr
  · intro h n a b ha hb hr
    exact h (n + 1) a b n.succ_pos ha hb hr

theorem c39_equiv : OldestOpen.Listed.r2u05.c39 ↔ OldestOpen.Listed.r2u05.Blind.c39 :=
  Iff.rfl

theorem c40_equiv : OldestOpen.Listed.r2u05.c40 ↔ OldestOpen.Listed.r2u05.Blind.c40 :=
  Iff.rfl

theorem c42_equiv : OldestOpen.Listed.r2u05.c42 ↔ OldestOpen.Listed.r2u05.Blind.c42 :=
  Iff.rfl

theorem c43_equiv : OldestOpen.Listed.r2u05.c43 ↔ OldestOpen.Listed.r2u05.Blind.c43 :=
  Iff.rfl

theorem c44_equiv : OldestOpen.Listed.r2u05.c44 ↔ OldestOpen.Listed.r2u05.Blind.c44 :=
  Iff.rfl

theorem c45_equiv : OldestOpen.Listed.r2u05.c45 ↔ OldestOpen.Listed.r2u05.Blind.c45 :=
  Iff.rfl

theorem c46_equiv : OldestOpen.Listed.r2u05.c46 ↔ OldestOpen.Listed.r2u05.Blind.c46 :=
  Iff.rfl

theorem c47_equiv : OldestOpen.Listed.r2u05.c47 ↔ OldestOpen.Listed.r2u05.Blind.c47 :=
  Iff.rfl

theorem c48_equiv : OldestOpen.Listed.r2u05.c48 ↔ OldestOpen.Listed.r2u05.Blind.c48 :=
  Iff.rfl

theorem c49_equiv : OldestOpen.Listed.r2u05.c49 ↔ OldestOpen.Listed.r2u05.Blind.c49 := by
  constructor
  · intro h n a b ha hb hr
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [show Fin.last 0 = 0 from rfl, div_self (ha 0).ne', div_self (hb 0).ne']
      · exact hr 0
    · let a' : ℕ → ℝ := fun i => if hi : i < n + 1 then a ⟨i, hi⟩ else 1
      let b' : ℕ → ℝ := fun i => if hi : i < n + 1 then b ⟨i, hi⟩ else 1
      have key := h n a' b' hn
        (fun i hi => by simp only [a', dif_pos (show i < n + 1 by omega)]; exact ha _)
        (fun i hi => by simp only [b', dif_pos (show i < n + 1 by omega)]; exact hb _)
        (fun i hi => by
          simp only [a', b', dif_pos (show i < n + 1 by omega), dif_pos (show i + 1 < n + 1 by omega)]
          exact hr ⟨i, hi⟩)
      simp only [a', b', dif_pos (show 0 < n + 1 by omega), dif_pos (show n < n + 1 by omega)] at key
      exact key
  · intro h n a b hn ha hb hr
    have key := h n (fun i => a i) (fun i => b i) (fun i => ha i (Nat.lt_succ_iff.1 i.2))
      (fun i => hb i (Nat.lt_succ_iff.1 i.2)) (fun i => by simpa using hr i i.2)
    simpa using key

theorem c50_equiv : OldestOpen.Listed.r2u05.c50 ↔ OldestOpen.Listed.r2u05.Blind.c50 :=
  Iff.rfl

end OldestOpen.Fidelity.r2u05
