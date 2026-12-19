import OldestOpen.Listed.r1u03a
import OldestOpen.Listed.r1u03b
import OldestOpen.Fidelity.r1u03Blind

/-! Fidelity check for unit r1u03: main statements ↔ blind statements. -/

namespace OldestOpen.Listed.r1u03.Fidelity

open EuclideanGeometry OldestOpen.Euclid MeasureTheory


/-! ### Plane helpers: the quarter turn, lines as zero sets of a linear form, sides, and half discs -/

/-- The quarter turn of the plane. -/
private noncomputable def J (u : Pt) : Pt := !₂[-(u 1), u 0]

private lemma J0 (u : Pt) : J u 0 = -(u 1) := by simp [J]
private lemma J1 (u : Pt) : J u 1 = u 0 := by simp [J]

private lemma inner_two (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  try ring

private lemma norm_sq_two (u : Pt) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp

private lemma dist_sq_two (X Y : Pt) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

private lemma ext_two {u v : Pt} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma norm_J (u : Pt) : ‖J u‖ = ‖u‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_sq_two, norm_sq_two, J0, J1]
  ring

private lemma midpoint_apply (C D : Pt) (i : Fin 2) : (midpoint ℝ C D) i = (C i + D i) / 2 := by
  rw [midpoint_eq_smul_add]
  simp
  try ring

/-- In the plane, a vector is orthogonal to the quarter turn of `u ≠ 0` iff it is a multiple of `u`. -/
private lemma perp_iff {u y : Pt} (hu : u ≠ 0) : inner ℝ y (J u) = 0 ↔ ∃ r : ℝ, r • u = y := by
  have hN : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    rw [← norm_sq_two]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  rw [inner_two, J0, J1]
  constructor
  · intro h
    refine ⟨(y 0 * u 0 + y 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2), ext_two ?_ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_eq_iff hN]
      linear_combination (u 1) * h
    · simp only [PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_eq_iff hN]
      linear_combination (-(u 0)) * h
  · rintro ⟨r, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring

/-- A line through `c` is the zero set of `x ↦ ⟪x - c, J (q - p)⟫`. -/
private lemma line_iff {p q c x : Pt} (hpq : p ≠ q) (hc : c ∈ line[ℝ, p, q]) :
    x ∈ line[ℝ, p, q] ↔ inner ℝ (x - c) (J (q - p)) = 0 := by
  rw [perp_iff (sub_ne_zero.2 hpq.symm)]
  have hx : x = (x - c) +ᵥ c := by simp [vadd_eq_add]
  conv_lhs => rw [hx]
  rw [AffineSubspace.vadd_mem_iff_mem_direction _ hc, direction_affineSpan, mem_vectorSpan_pair_rev]
  simp [vsub_eq_sub]

/-- Sides of a line given as the zero set of `x ↦ ⟪x - o, v⟫`, with `a` on the positive side. -/
private lemma sides {s : AffineSubspace ℝ Pt} {o v a : Pt} (ho : o ∈ s)
    (hs : ∀ x, x ∈ s ↔ inner ℝ (x - o) v = 0) (ha : 0 < inner ℝ (a - o) v) (x : Pt) :
    (s.SSameSide x a ↔ 0 < inner ℝ (x - o) v) ∧ (s.SOppSide x a ↔ inner ℝ (x - o) v < 0) := by
  have ha' : a ∉ s := by rw [hs]; exact ha.ne'
  have opp : inner ℝ (x - o) v < 0 → s.SOppSide x a := by
    intro hx
    rw [AffineSubspace.sOppSide_iff_exists_left ho]
    have hk : 0 < -(inner ℝ (a - o) v) / inner ℝ (x - o) v :=
      div_pos_of_neg_of_neg (neg_neg_of_pos ha) hx
    refine ⟨by rw [hs]; exact hx.ne, ha',
      a + (-(inner ℝ (a - o) v) / inner ℝ (x - o) v) • (x - o), ?_, ?_⟩
    · rw [hs, show a + (-(inner ℝ (a - o) v) / inner ℝ (x - o) v) • (x - o) - o =
          (a - o) + (-(inner ℝ (a - o) v) / inner ℝ (x - o) v) • (x - o) by abel,
        inner_add_left, real_inner_smul_left]
      have hxne : inner ℝ (x - o) v ≠ 0 := hx.ne
      field_simp
      ring
    · rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left]
      exact SameRay.sameRay_pos_smul_right _ hk
  have same : 0 < inner ℝ (x - o) v → s.SSameSide x a := by
    intro hx
    rw [AffineSubspace.sSameSide_iff_exists_left ho]
    have hk : 0 < inner ℝ (a - o) v / inner ℝ (x - o) v := div_pos ha hx
    refine ⟨by rw [hs]; exact hx.ne', ha',
      a - (inner ℝ (a - o) v / inner ℝ (x - o) v) • (x - o), ?_, ?_⟩
    · rw [hs, show a - (inner ℝ (a - o) v / inner ℝ (x - o) v) • (x - o) - o =
          (a - o) - (inner ℝ (a - o) v / inner ℝ (x - o) v) • (x - o) by abel,
        inner_sub_left, real_inner_smul_left]
      have hxne : inner ℝ (x - o) v ≠ 0 := hx.ne'
      field_simp
      ring
    · rw [vsub_eq_sub, vsub_eq_sub, sub_sub_cancel]
      exact SameRay.sameRay_pos_smul_right _ hk
  constructor
  · refine ⟨fun h => ?_, same⟩
    rcases lt_trichotomy 0 (inner ℝ (x - o) v) with h1 | h1 | h1
    · exact h1
    · exact absurd ((hs x).2 h1.symm) h.left_notMem
    · exact absurd (opp h1) h.not_sOppSide
  · refine ⟨fun h => ?_, opp⟩
    rcases lt_trichotomy (inner ℝ (x - o) v) 0 with h1 | h1 | h1
    · exact h1
    · exact absurd ((hs x).2 h1) h.left_notMem
    · exact absurd h (same h1).not_sOppSide

/-- A line with a point off it has measure zero. -/
private lemma line_null {s : AffineSubspace ℝ Pt} {o v a : Pt} (hs : ∀ x, x ∈ s ↔ inner ℝ (x - o) v = 0)
    (ha : a ∉ s) : volume {x : Pt | inner ℝ (x - o) v = 0} = 0 := by
  have : {x : Pt | inner ℝ (x - o) v = 0} = (s : Set Pt) := by ext x; exact (hs x).symm
  rw [this]
  exact Measure.addHaar_affineSubspace _ _ (fun h => ha (by rw [h]; exact AffineSubspace.mem_top _ _ _))

/-- Cutting a disc by a null zero set of `f`: closed and open halves have the same area, and the two open halves
make up the disc. -/
private lemma half_areas (o : Pt) (r : ℝ) (f : Pt → ℝ) (hf : Continuous f) (hZ : volume {x | f x = 0} = 0) :
    area {x | x ∈ Metric.closedBall o r ∧ 0 ≤ f x} = area {x | x ∈ Metric.closedBall o r ∧ 0 < f x} ∧
    area {x | x ∈ Metric.closedBall o r ∧ f x ≤ 0} = area {x | x ∈ Metric.closedBall o r ∧ f x < 0} ∧
    area (Metric.closedBall o r) =
      area {x | x ∈ Metric.closedBall o r ∧ 0 < f x} + area {x | x ∈ Metric.closedBall o r ∧ f x < 0} := by
  have fin : ∀ S ⊆ Metric.closedBall o r, volume S ≠ ⊤ := fun S hS =>
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hS)
  have e1 : ∀ P Q : ℝ → Prop, (∀ t, P t → Q t) → (∀ t, Q t → P t ∨ t = 0) →
      volume {x | x ∈ Metric.closedBall o r ∧ Q (f x)} = volume {x | x ∈ Metric.closedBall o r ∧ P (f x)} := by
    intro P Q hPQ hQP
    apply le_antisymm
    · calc volume {x | x ∈ Metric.closedBall o r ∧ Q (f x)}
          ≤ volume ({x | x ∈ Metric.closedBall o r ∧ P (f x)} ∪ {x | f x = 0}) :=
            measure_mono (fun x hx => (hQP _ hx.2).elim (fun h => Or.inl ⟨hx.1, h⟩) (fun h => Or.inr h))
        _ ≤ volume {x | x ∈ Metric.closedBall o r ∧ P (f x)} + volume {x | f x = 0} := measure_union_le _ _
        _ = _ := by rw [hZ, add_zero]
    · exact measure_mono (fun x hx => ⟨hx.1, hPQ _ hx.2⟩)
  have h1 : volume {x | x ∈ Metric.closedBall o r ∧ 0 ≤ f x} =
      volume {x | x ∈ Metric.closedBall o r ∧ 0 < f x} :=
    e1 (0 < ·) (0 ≤ ·) (fun t h => h.le) (fun t h => by
      rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr h.symm)
  have h2 : volume {x | x ∈ Metric.closedBall o r ∧ f x ≤ 0} =
      volume {x | x ∈ Metric.closedBall o r ∧ f x < 0} :=
    e1 (· < 0) (· ≤ 0) (fun t h => h.le) (fun t h => h.lt_or_eq)
  refine ⟨congrArg ENNReal.toReal h1, congrArg ENNReal.toReal h2, ?_⟩
  have hU : Metric.closedBall o r =
      {x | x ∈ Metric.closedBall o r ∧ 0 ≤ f x} ∪ {x | x ∈ Metric.closedBall o r ∧ f x < 0} := by
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hx
      rcases le_or_gt 0 (f x) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hD : Disjoint {x | x ∈ Metric.closedBall o r ∧ 0 ≤ f x} {x | x ∈ Metric.closedBall o r ∧ f x < 0} :=
    Set.disjoint_left.2 (fun x hx hy => absurd hy.2 (not_lt.2 hx.2))
  have hNm : MeasurableSet {x | x ∈ Metric.closedBall o r ∧ f x < 0} :=
    measurableSet_closedBall.inter (measurableSet_lt hf.measurable measurable_const)
  have hv : volume (Metric.closedBall o r) = volume {x | x ∈ Metric.closedBall o r ∧ 0 ≤ f x} +
      volume {x | x ∈ Metric.closedBall o r ∧ f x < 0} := by
    conv_lhs => rw [hU]
    exact measure_union hD hNm
  unfold area
  rw [hv, ENNReal.toReal_add (fin {x | x ∈ Metric.closedBall o r ∧ 0 ≤ f x} (fun x hx => hx.1))
    (fin {x | x ∈ Metric.closedBall o r ∧ f x < 0} (fun x hx => hx.1)), h1]

private lemma area_closedBall (o : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.closedBall o r) = Real.pi * r ^ 2 := by
  unfold area
  rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

/-- The closed half disc on a diameter `A B`, on the side of `X`, has area `π (AB/2)² / 2` (from Def. 17). -/
private lemma half_disc (A B X : Pt) (hAB : A ≠ B) (hX : X ∉ line[ℝ, A, B]) :
    area {p : Pt | dist p (midpoint ℝ A B) ≤ dist A (midpoint ℝ A B) ∧
      ((line[ℝ, A, B]).SSameSide p X ∨ p ∈ line[ℝ, A, B])} = Real.pi * (dist A B / 2) ^ 2 / 2 := by
  have hsb := sbtw_midpoint_of_ne ℝ hAB
  have hm : midpoint ℝ A B ∈ line[ℝ, A, B] := hsb.wbtw.mem_affineSpan
  have hfX : inner ℝ (X - midpoint ℝ A B) (J (B - A)) ≠ 0 := fun h => hX ((line_iff hAB hm).2 h)
  have hs : ∀ x, x ∈ line[ℝ, A, B] ↔
      inner ℝ (x - midpoint ℝ A B) (inner ℝ (X - midpoint ℝ A B) (J (B - A)) • J (B - A)) = 0 := by
    intro x
    rw [line_iff hAB hm, real_inner_smul_right, mul_eq_zero]
    exact ⟨Or.inr, fun h => h.resolve_left hfX⟩
  have ha : 0 < inner ℝ (X - midpoint ℝ A B) (inner ℝ (X - midpoint ℝ A B) (J (B - A)) • J (B - A)) := by
    rw [real_inner_smul_right]; exact mul_self_pos.2 hfX
  have hS := sides hm hs ha
  have hf : Continuous fun x : Pt =>
      inner ℝ (x - midpoint ℝ A B) (inner ℝ (X - midpoint ℝ A B) (J (B - A)) • J (B - A)) := by fun_prop
  obtain ⟨h1, -, h3⟩ := half_areas (midpoint ℝ A B) (dist A (midpoint ℝ A B)) _ hf (line_null hs hX)
  have hr : 0 < dist A (midpoint ℝ A B) := dist_pos.2 hsb.left_ne
  have hBm : dist B (midpoint ℝ A B) = dist A (midpoint ℝ A B) := by
    rw [dist_left_midpoint, dist_right_midpoint]
  have hD := OldestOpen.Euclid.BookI.Def17_true (midpoint ℝ A B) A B (dist A (midpoint ℝ A B)) hr rfl hBm hsb X hX
  have eP : {x | x ∈ Metric.closedBall (midpoint ℝ A B) (dist A (midpoint ℝ A B)) ∧
      line[ℝ, A, B].SSameSide x X} = {x | x ∈ Metric.closedBall (midpoint ℝ A B) (dist A (midpoint ℝ A B)) ∧
      0 < inner ℝ (x - midpoint ℝ A B) (inner ℝ (X - midpoint ℝ A B) (J (B - A)) • J (B - A))} := by
    ext x; simp only [Set.mem_setOf_eq, (hS x).1]
  have eN : {x | x ∈ Metric.closedBall (midpoint ℝ A B) (dist A (midpoint ℝ A B)) ∧
      line[ℝ, A, B].SOppSide x X} = {x | x ∈ Metric.closedBall (midpoint ℝ A B) (dist A (midpoint ℝ A B)) ∧
      inner ℝ (x - midpoint ℝ A B) (inner ℝ (X - midpoint ℝ A B) (J (B - A)) • J (B - A)) < 0} := by
    ext x; simp only [Set.mem_setOf_eq, (hS x).2]
  rw [eP, eN] at hD
  have eH : {p : Pt | dist p (midpoint ℝ A B) ≤ dist A (midpoint ℝ A B) ∧
      ((line[ℝ, A, B]).SSameSide p X ∨ p ∈ line[ℝ, A, B])} =
      {x | x ∈ Metric.closedBall (midpoint ℝ A B) (dist A (midpoint ℝ A B)) ∧
      0 ≤ inner ℝ (x - midpoint ℝ A B) (inner ℝ (X - midpoint ℝ A B) (J (B - A)) • J (B - A))} := by
    ext x
    simp only [Set.mem_setOf_eq, Metric.mem_closedBall, (hS x).1, hs x, le_iff_lt_or_eq, eq_comm (a := (0:ℝ))]
  rw [eH, h1]
  rw [area_closedBall _ hr.le, hD] at h3
  have hA : dist A (midpoint ℝ A B) = dist A B / 2 := by
    rw [dist_left_midpoint]; simp; ring
  rw [← hA]
  linarith

/-- The algebra of three hexagon sides in a semicircle: with `a`, `b` the second and third vertices and `w` the far
end of the diameter (centre at the origin, `-w` the near end), `a` and `b` lie on one side of the diameter. -/
private lemma hex_key (a0 a1 b0 b1 w0 w1 : ℝ) (ha : a0 ^ 2 + a1 ^ 2 = w0 ^ 2 + w1 ^ 2)
    (hb : b0 ^ 2 + b1 ^ 2 = w0 ^ 2 + w1 ^ 2) (hc : (a0 + w0) ^ 2 + (a1 + w1) ^ 2 = w0 ^ 2 + w1 ^ 2)
    (hd : (b0 - a0) ^ 2 + (b1 - a1) ^ 2 = w0 ^ 2 + w1 ^ 2) (he : (w0 - b0) ^ 2 + (w1 - b1) ^ 2 = w0 ^ 2 + w1 ^ 2)
    (hN : 0 < w0 ^ 2 + w1 ^ 2) : 0 < (a0 * w1 - a1 * w0) * (b0 * w1 - b1 * w0) := by
  have hew : a0 * w0 + a1 * w1 = -(w0 ^ 2 + w1 ^ 2) / 2 := by linear_combination (hc - ha) / 2
  have hgw : b0 * w0 + b1 * w1 = (w0 ^ 2 + w1 ^ 2) / 2 := by linear_combination (hb - he) / 2
  have heg : a0 * b0 + a1 * b1 = (w0 ^ 2 + w1 ^ 2) / 2 := by linear_combination (ha + hb - hd) / 2
  have : (a0 * w1 - a1 * w0) * (b0 * w1 - b1 * w0) = 3 / 4 * (w0 ^ 2 + w1 ^ 2) ^ 2 := by
    linear_combination (w0 ^ 2 + w1 ^ 2) * heg - (b0 * w0 + b1 * w1) * hew + ((w0 ^ 2 + w1 ^ 2) / 2) * hgw
  rw [this]; positivity

/-- Three chords `C E`, `E F`, `F D` each equal to the radius of the circle on diameter `C D` put `E` and `F` on one
side of `C D`. -/
private lemma hex_same_side {C D E F : Pt} (hCD : C ≠ D)
    (h1 : dist E (midpoint ℝ C D) = dist C (midpoint ℝ C D))
    (h2 : dist F (midpoint ℝ C D) = dist C (midpoint ℝ C D))
    (h3 : dist C E = dist C (midpoint ℝ C D)) (h4 : dist E F = dist C (midpoint ℝ C D))
    (h5 : dist F D = dist C (midpoint ℝ C D)) : (line[ℝ, C, D]).SSameSide E F := by
  have hm : midpoint ℝ C D ∈ line[ℝ, C, D] := (sbtw_midpoint_of_ne ℝ hCD).wbtw.mem_affineSpan
  have sq : ∀ {X Y Z W : Pt}, dist X Y = dist Z W →
      (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 = (Z 0 - W 0) ^ 2 + (Z 1 - W 1) ^ 2 := by
    intro X Y Z W h; rw [← dist_sq_two, ← dist_sq_two, h]
  have k1 := sq h1
  have k2 := sq h2
  have k3 := sq h3
  have k4 := sq h4
  have k5 := sq h5
  have kCD : 0 < (C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2 := by rw [← dist_sq_two]; exact pow_pos (dist_pos.2 hCD) 2
  simp only [midpoint_apply] at k1 k2 k3 k4 k5
  have key := hex_key (E 0 - (C 0 + D 0) / 2) (E 1 - (C 1 + D 1) / 2) (F 0 - (C 0 + D 0) / 2)
    (F 1 - (C 1 + D 1) / 2) (D 0 - (C 0 + D 0) / 2) (D 1 - (C 1 + D 1) / 2)
    (by linear_combination k1) (by linear_combination k2) (by linear_combination k3)
    (by linear_combination k4) (by linear_combination k5) (by nlinarith)
  have hprod : 0 < inner ℝ (E - midpoint ℝ C D) (J (D - C)) * inner ℝ (F - midpoint ℝ C D) (J (D - C)) := by
    simp only [inner_two, J0, J1, PiLp.sub_apply, midpoint_apply]
    nlinarith [key]
  have hE : inner ℝ (E - midpoint ℝ C D) (J (D - C)) ≠ 0 := left_ne_zero_of_mul hprod.ne'
  have hs : ∀ x, x ∈ line[ℝ, C, D] ↔
      inner ℝ (x - midpoint ℝ C D) (inner ℝ (E - midpoint ℝ C D) (J (D - C)) • J (D - C)) = 0 := by
    intro x
    rw [line_iff hCD hm, real_inner_smul_right, mul_eq_zero]
    exact ⟨Or.inr, fun h => h.resolve_left hE⟩
  have ha : 0 < inner ℝ (E - midpoint ℝ C D) (inner ℝ (E - midpoint ℝ C D) (J (D - C)) • J (D - C)) := by
    rw [real_inner_smul_right]; exact mul_self_pos.2 hE
  have := ((sides hm hs ha F).1).2 (by rw [real_inner_smul_right]; exact hprod)
  exact AffineSubspace.sSameSide_comm.1 this

theorem c01_equiv : OldestOpen.Listed.r1u03.c01 ↔ OldestOpen.Listed.r1u03.Blind.c01 :=
  ⟨fun ⟨a, b, hb, h, e⟩ => ⟨a, b, hb, by linarith, e⟩,
   fun ⟨a, b, hb, h, e⟩ => ⟨a, b, hb, by linarith, e⟩⟩

theorem c02_equiv : OldestOpen.Listed.r1u03.c02 ↔ OldestOpen.Listed.r1u03.Blind.c02 := Iff.rfl
theorem c03_equiv : OldestOpen.Listed.r1u03.c03 ↔ OldestOpen.Listed.r1u03.Blind.c03 := Iff.rfl
theorem c04_equiv : OldestOpen.Listed.r1u03.c04 ↔ OldestOpen.Listed.r1u03.Blind.c04 := Iff.rfl
theorem c11_equiv : OldestOpen.Listed.r1u03.c11 ↔ OldestOpen.Listed.r1u03.Blind.c11 := Iff.rfl

theorem c13_equiv : OldestOpen.Listed.r1u03.c13 ↔ OldestOpen.Listed.r1u03.Blind.c13 := by
  have perm : ∀ X Y Z : Pt, AffineIndependent ℝ ![X, Y, Z] → AffineIndependent ℝ ![X, Z, Y] := by
    intro X Y Z h
    rw [affineIndependent_iff_not_collinear_set] at h ⊢
    rwa [Set.pair_comm Z Y]
  constructor
  · intro hM a b c a' b' c' i1 i2 h1 h2 hs
    obtain ⟨x, y, z, w⟩ := hM a b c a' b' c' i1 i2 h1 h2
      (hs.elim Or.inl (fun h => Or.inr (Or.inl h)))
    exact ⟨x, z, y, w⟩
  · intro hB A B C D E F i1 i2 h1 h2 hs
    rcases hs with h | h | h
    · obtain ⟨x, y, z, w⟩ := hB A B C D E F i1 i2 h1 h2 (Or.inl h)
      exact ⟨x, z, y, w⟩
    · obtain ⟨x, y, z, w⟩ := hB A B C D E F i1 i2 h1 h2 (Or.inr h)
      exact ⟨x, z, y, w⟩
    · obtain ⟨x, y, z, w⟩ := hB A C B D F E (perm _ _ _ i1) (perm _ _ _ i2)
        (by rw [angle_comm A C B, angle_comm D F E]; exact h2)
        (by rw [angle_comm C B A, angle_comm F E D]; exact h1) (Or.inr h)
      exact ⟨z, x, by rw [dist_comm B C, dist_comm E F]; exact y,
        by rw [angle_comm B A C, angle_comm E D F]; exact w⟩

theorem c17_equiv : OldestOpen.Listed.r1u03.c17 ↔ OldestOpen.Listed.r1u03.Blind.c17 := by
  constructor
  · intro hM T F S t s h1 h2 h3 h4 a1 a2 a3
    exact hM F T S S t s a1 a2 (by rw [angle_comm F S T, angle_comm S s t]; exact a3) h2 h4 h3
  · intro hB B₁ T₁ S₁ B₂ T₂ S₂ a1 a2 a3 n1 n2 n3
    by_cases hT : T₁ = B₁
    · exfalso
      subst hT
      rw [angle_self_of_ne n1] at a3
      have e2 := tan_angle_mul_dist_of_angle_eq_pi_div_two a2 (Or.inr (Ne.symm n2))
      rw [← a3, Real.tan_zero, zero_mul] at e2
      exact n3 (dist_eq_zero.1 e2.symm)
    · have hshift : ∀ v x y z : Pt, ∠ (x + v) (y + v) (z + v) = ∠ x y z := by
        intro v x y z
        simp only [EuclideanGeometry.angle, vsub_eq_sub, add_sub_add_right_eq_sub]
      obtain ⟨v, hv⟩ : ∃ v : Pt, S₁ = B₂ + v := ⟨S₁ - B₂, by abel⟩
      subst hv
      have := hB T₁ B₁ (B₂ + v) (T₂ + v) (S₂ + v) hT n1
        (fun h => n3 (add_right_cancel h)) (fun h => n2 (add_right_cancel h)) a1
        (by rw [hshift]; exact a2)
        (by rw [hshift, angle_comm T₁, angle_comm T₂]; exact a3)
      simpa only [dist_add_right] using this

theorem c18_equiv : OldestOpen.Listed.r1u03.c18 ↔ OldestOpen.Listed.r1u03.Blind.c18 := Iff.rfl
theorem c19_equiv : OldestOpen.Listed.r1u03.c19 ↔ OldestOpen.Listed.r1u03.Blind.c19 := Iff.rfl
theorem c20_equiv : OldestOpen.Listed.r1u03.c20 ↔ OldestOpen.Listed.r1u03.Blind.c20 := Iff.rfl
theorem c21_equiv : OldestOpen.Listed.r1u03.c21 ↔ OldestOpen.Listed.r1u03.Blind.c21 := Iff.rfl

theorem c22_equiv : OldestOpen.Listed.r1u03.c22 ↔ OldestOpen.Listed.r1u03.Blind.c22 :=
  ⟨fun h => by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h⟩ <;> norm_num,
   fun h => h.2.2.2.2.2.2.2.2.2⟩

theorem c24_equiv : OldestOpen.Listed.r1u03.c24 ↔ OldestOpen.Listed.r1u03.Blind.c24 := Iff.rfl
theorem c25_equiv : OldestOpen.Listed.r1u03.c25 ↔ OldestOpen.Listed.r1u03.Blind.c25 := Iff.rfl

theorem c26_equiv : OldestOpen.Listed.r1u03.c26 ↔ OldestOpen.Listed.r1u03.Blind.c26 := by
  constructor
  · intro hM a b c h
    by_cases hi : AffineIndependent ℝ ![b, a, c]
    · have := hM b a c hi h
      rw [dist_comm b a] at this
      exact this
    · rw [affineIndependent_iff_not_collinear_set, not_not, Set.insert_comm b a,
        collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi] at hi
      rcases hi with rfl | rfl | h0 | h0
      · simp
      · simp
      · rw [h] at h0; linarith [Real.pi_pos]
      · rw [h] at h0; linarith [Real.pi_pos]
  · intro hB A B C _ h
    have := hB B A C h
    rw [dist_comm B A] at this
    exact this

theorem c39_equiv : OldestOpen.Listed.r1u03.c39 ↔ OldestOpen.Listed.r1u03.Blind.c39 :=
  ⟨fun h v u d hu huv hd t ht => h v u d hu.le huv hd t ht,
   fun h vf vs d hs hsf hd t ht => by
     have := h (vf + 1) (vs + 1) d (by linarith) (by linarith) hd t ht
     nlinarith [this]⟩

theorem c44_equiv : OldestOpen.Listed.r1u03.c44 ↔ OldestOpen.Listed.r1u03.Blind.c44 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun m hm F H hp e => h2 m hm H F (by omega) (by linear_combination e),
      fun F H e => (h1 H F (by linear_combination e)).symm⟩
  · rintro ⟨h2, h1⟩
    exact ⟨fun H F e => (h1 F H (by linear_combination e)).symm,
      fun m hm H F hp e => h2 m hm F H (by omega) (by linear_combination e)⟩

theorem c45_equiv : OldestOpen.Listed.r1u03.c45 ↔ OldestOpen.Listed.r1u03.Blind.c45 := Iff.rfl

theorem c49_equiv : OldestOpen.Listed.r1u03.c49 ↔ OldestOpen.Listed.r1u03.Blind.c49 := by
  have hset : ∀ A B C : Pt,
      {p : Pt | dist p (midpoint ℝ A C) ≤ dist A (midpoint ℝ A C) ∧
        dist A (midpoint ℝ A B) < dist p (midpoint ℝ A B)} =
      {p : Pt | dist p (midpoint ℝ A C) ≤ dist A (midpoint ℝ A C)} \
        Metric.closedBall (midpoint ℝ A B) (dist A (midpoint ℝ A B)) := by
    intro A B C; ext p; simp [Metric.mem_closedBall, not_le]
  constructor
  · intro hM A B C D h hD h1 h2
    subst hD
    rw [← hset, hM A B C h h1 h2]
  · intro hB A B C h h1 h2
    rw [hset, hB A B C _ h rfl h1 h2]

theorem c10_equiv : OldestOpen.Listed.r1u03.c10 ↔ OldestOpen.Listed.r1u03.Blind.c10 := by
  constructor
  · intro hM o r v hr hv
    have hv2 : 0 < inner ℝ v v := real_inner_self_pos.2 hv
    have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hk : 0 < r / ‖v‖ := div_pos hr hnv
    have hw : J v ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_J]; exact hnv.ne')
    have hkw : (r / ‖v‖) • J v ≠ 0 := smul_ne_zero hk.ne' hw
    have hqp : (o + (r / ‖v‖) • J v) - (o - (r / ‖v‖) • J v) = (2 : ℝ) • ((r / ‖v‖) • J v) := by module
    have hpq : o - (r / ‖v‖) • J v ≠ o + (r / ‖v‖) • J v := by
      intro h
      have h0 := sub_eq_zero.2 h.symm
      rw [hqp] at h0
      exact hkw ((smul_eq_zero.1 h0).resolve_left two_ne_zero)
    have hmid : midpoint ℝ (o - (r / ‖v‖) • J v) (o + (r / ‖v‖) • J v) = o := by
      rw [midpoint_eq_smul_add]; simp only [invOf_eq_inv]; module
    have hsb : Sbtw ℝ (o - (r / ‖v‖) • J v) o (o + (r / ‖v‖) • J v) := by
      have := sbtw_midpoint_of_ne ℝ hpq; rwa [hmid] at this
    have hdp : dist (o - (r / ‖v‖) • J v) o = r := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_J, Real.norm_eq_abs, abs_of_pos hk]
      field_simp
    have hdq : dist (o + (r / ‖v‖) • J v) o = r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_J, Real.norm_eq_abs, abs_of_pos hk]
      field_simp
    have hJ : J ((o + (r / ‖v‖) • J v) - (o - (r / ‖v‖) • J v)) = (-(2 * (r / ‖v‖))) • v := by
      rw [hqp]
      apply ext_two <;> simp [J] <;> ring
    have hc : o ∈ line[ℝ, o - (r / ‖v‖) • J v, o + (r / ‖v‖) • J v] := hsb.wbtw.mem_affineSpan
    have hs : ∀ x, x ∈ line[ℝ, o - (r / ‖v‖) • J v, o + (r / ‖v‖) • J v] ↔ inner ℝ (x - o) v = 0 := by
      intro x
      rw [line_iff hpq hc, hJ, real_inner_smul_right, mul_eq_zero]
      have : -(2 * (r / ‖v‖)) ≠ 0 := by have := hk.ne'; intro h; apply this; linarith
      exact ⟨fun h => h.resolve_left this, Or.inr⟩
    have ha : 0 < inner ℝ ((o + v) - o) v := by rw [add_sub_cancel_left]; exact hv2
    have ha' : o + v ∉ line[ℝ, o - (r / ‖v‖) • J v, o + (r / ‖v‖) • J v] := by rw [hs]; exact ha.ne'
    have hf : Continuous fun x : Pt => inner ℝ (x - o) v := by fun_prop
    obtain ⟨h1, -, h3⟩ := half_areas o r _ hf (line_null hs ha')
    have hmain := hM o _ _ r hr hdp hdq hsb (o + v) ha'
    have hS := sides hc hs ha
    have eP : {x | x ∈ Metric.closedBall o r ∧
        line[ℝ, o - (r / ‖v‖) • J v, o + (r / ‖v‖) • J v].SSameSide x (o + v)} =
        {x | x ∈ Metric.closedBall o r ∧ 0 < inner ℝ (x - o) v} := by
      ext x; simp only [Set.mem_setOf_eq, (hS x).1]
    have eN : {x | x ∈ Metric.closedBall o r ∧
        line[ℝ, o - (r / ‖v‖) • J v, o + (r / ‖v‖) • J v].SOppSide x (o + v)} =
        {x | x ∈ Metric.closedBall o r ∧ inner ℝ (x - o) v < 0} := by
      ext x; simp only [Set.mem_setOf_eq, (hS x).2]
    rw [eP, eN] at hmain
    show area {x : Pt | x ∈ Metric.closedBall o r ∧ 0 ≤ inner ℝ (x - o) v} = _
    rw [h1, h3, hmain]
    ring
  · intro hB c p q r hr _ _ hpcq a ha
    have hc : c ∈ line[ℝ, p, q] := hpcq.wbtw.mem_affineSpan
    have hpq : p ≠ q := hpcq.left_ne_right
    have hfa : inner ℝ (a - c) (J (q - p)) ≠ 0 := fun h => ha ((line_iff hpq hc).2 h)
    have hs : ∀ x, x ∈ line[ℝ, p, q] ↔ inner ℝ (x - c) (inner ℝ (a - c) (J (q - p)) • J (q - p)) = 0 := by
      intro x
      rw [line_iff hpq hc, real_inner_smul_right, mul_eq_zero]
      exact ⟨Or.inr, fun h => h.resolve_left hfa⟩
    have hav : 0 < inner ℝ (a - c) (inner ℝ (a - c) (J (q - p)) • J (q - p)) := by
      rw [real_inner_smul_right]; exact mul_self_pos.2 hfa
    have hv : inner ℝ (a - c) (J (q - p)) • J (q - p) ≠ 0 := by
      intro h; rw [h, inner_zero_right] at hav; exact lt_irrefl _ hav
    have hf : Continuous fun x : Pt => inner ℝ (x - c) (inner ℝ (a - c) (J (q - p)) • J (q - p)) := by fun_prop
    obtain ⟨h1, h2, -⟩ := half_areas c r _ hf (line_null hs ha)
    have b1 := hB c r _ hr hv
    have b2 := hB c r _ hr (neg_ne_zero.2 hv)
    have e2 : {x : Pt | dist x c ≤ r ∧ 0 ≤ inner ℝ (x - c) (-(inner ℝ (a - c) (J (q - p)) • J (q - p)))} =
        {x | x ∈ Metric.closedBall c r ∧ inner ℝ (x - c) (inner ℝ (a - c) (J (q - p)) • J (q - p)) ≤ 0} := by
      ext x; simp only [Set.mem_setOf_eq, Metric.mem_closedBall, inner_neg_right, neg_nonneg]
    rw [e2] at b2
    change area {x : Pt | x ∈ Metric.closedBall c r ∧
      0 ≤ inner ℝ (x - c) (inner ℝ (a - c) (J (q - p)) • J (q - p))} = _ at b1
    have hS := sides hc hs hav
    have eP : {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SSameSide x a} =
        {x | x ∈ Metric.closedBall c r ∧ 0 < inner ℝ (x - c) (inner ℝ (a - c) (J (q - p)) • J (q - p))} := by
      ext x; simp only [Set.mem_setOf_eq, (hS x).1]
    have eN : {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SOppSide x a} =
        {x | x ∈ Metric.closedBall c r ∧ inner ℝ (x - c) (inner ℝ (a - c) (J (q - p)) • J (q - p)) < 0} := by
      ext x; simp only [Set.mem_setOf_eq, (hS x).2]
    show area {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SSameSide x a} =
      area {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SOppSide x a}
    rw [eP, eN, ← h1, ← h2, b1, b2]

theorem c14_equiv : OldestOpen.Listed.r1u03.c14 ↔ OldestOpen.Listed.r1u03.Blind.c14 := Iff.rfl
theorem c15_equiv : OldestOpen.Listed.r1u03.c15 ↔ OldestOpen.Listed.r1u03.Blind.c15 := Iff.rfl
theorem c16_equiv : OldestOpen.Listed.r1u03.c16 ↔ OldestOpen.Listed.r1u03.Blind.c16 := Iff.rfl
theorem c27_equiv : OldestOpen.Listed.r1u03.c27 ↔ OldestOpen.Listed.r1u03.Blind.c27 := Iff.rfl

private lemma lune_set (X Y O : Pt) (ρ : ℝ) :
    {p : Pt | dist p (midpoint ℝ X Y) ≤ dist X (midpoint ℝ X Y) ∧ ρ < dist p O} =
      {p : Pt | dist p (midpoint ℝ X Y) ≤ dist X (midpoint ℝ X Y)} \ Metric.closedBall O ρ := by
  ext p; simp [Metric.mem_closedBall, not_le]

theorem c50_equiv : OldestOpen.Listed.r1u03.c50 ↔ OldestOpen.Listed.r1u03.Blind.c50 := by
  constructor
  · intro hM A B C D E F hAB hCD h1 h2 h3 h4 h5
    dsimp only
    have hCD' : C ≠ D := by
      intro h; rw [h, dist_self] at hCD; have := dist_pos.2 hAB; linarith
    have hm : midpoint ℝ A B ∈ line[ℝ, A, B] := (sbtw_midpoint_of_ne ℝ hAB).wbtw.mem_affineSpan
    have hX : midpoint ℝ A B + J (B - A) ∉ line[ℝ, A, B] := by
      rw [line_iff hAB hm, add_sub_cancel_left, real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (norm_ne_zero_iff.1
        (by rw [norm_J]; exact norm_ne_zero_iff.2 (sub_ne_zero.2 hAB.symm))))
    have := hM A B C D E F _ hAB hCD' hCD hX h1 h2 h3 h4 h5 (hex_same_side hCD' h1 h2 h3 h4 h5)
    rw [half_disc A B _ hAB hX, lune_set, lune_set, lune_set] at this
    exact this
  · intro hB A B C D E F X hAB _ hCD hX h1 h2 h3 h4 h5 _
    have := hB A B C D E F hAB hCD h1 h2 h3 h4 h5
    dsimp only at this
    rw [half_disc A B X hAB hX, lune_set, lune_set, lune_set]
    exact this

end OldestOpen.Listed.r1u03.Fidelity
