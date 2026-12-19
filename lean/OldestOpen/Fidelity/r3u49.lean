import OldestOpen.Listed.r3u49a
import OldestOpen.Listed.r3u49b
import OldestOpen.Fidelity.r3u49Blind

/-! Fidelity check for unit r3u49: main statements versus blind statements. -/

namespace OldestOpen.Fidelity.r3u49

open EuclideanGeometry OldestOpen.Euclid MeasureTheory OldestOpen.Listed.r3u49

/-- Two lines of the plane that never meet have the same direction (copy of the private lemma of `BookI`). -/
lemma dir_eq {A B C D : Pt} (hAB : A ≠ B) (hCD : C ≠ D)
    (h : ¬ ∃ P : Pt, P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D]) :
    (line[ℝ, A, B]).direction = (line[ℝ, C, D]).direction := by
  have hsup : (line[ℝ, A, B]).direction ⊔ (line[ℝ, C, D]).direction ≠ ⊤ := by
    intro htop
    obtain ⟨P, hP1, hP2⟩ := AffineSubspace.inter_nonempty_of_nonempty_of_sup_direction_eq_top
      ⟨A, left_mem_affineSpan_pair ℝ A B⟩ ⟨C, left_mem_affineSpan_pair ℝ C D⟩ htop
    exact h ⟨P, hP1, hP2⟩
  have h1 : Module.finrank ℝ (line[ℝ, A, B]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (vsub_ne_zero.2 hAB)
  have h2 : Module.finrank ℝ (line[ℝ, C, D]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (vsub_ne_zero.2 hCD)
  have hdim : Module.finrank ℝ Pt = 2 := finrank_euclideanSpace_fin
  have hlt := Submodule.finrank_lt hsup
  rw [hdim] at hlt
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (line[ℝ, A, B]).direction
    (line[ℝ, C, D]).direction
  have e1 := Submodule.eq_of_le_of_finrank_le
    (inf_le_left : (line[ℝ, A, B]).direction ⊓ (line[ℝ, C, D]).direction ≤ _) (by omega)
  have e2 := Submodule.eq_of_le_of_finrank_le
    (inf_le_right : (line[ℝ, A, B]).direction ⊓ (line[ℝ, C, D]).direction ≤ _) (by omega)
  exact e1.symm.trans e2

/-- Two distinct points of a line span that line. -/
lemma line_eq {P Q X Y : Pt} (hXY : X ≠ Y) (hX : X ∈ line[ℝ, P, Q]) (hY : Y ∈ line[ℝ, P, Q]) :
    line[ℝ, X, Y] = line[ℝ, P, Q] := by
  have hle := affineSpan_pair_le_of_mem_of_mem hX hY
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ⟨X, left_mem_affineSpan_pair ℝ X Y⟩ hle
  apply Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle)
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
    finrank_span_singleton (vsub_ne_zero.2 hXY)]
  exact (finrank_span_le_card ({P -ᵥ Q} : Set Pt)).trans (by simp)

/-- In the plane, a vector perpendicular to the same nonzero vector as the unit vector `w` is a multiple of `w`. -/
lemma perp2 (x w v : Pt) (hw : inner ℝ w w = 1) (hv : v ≠ 0) (h1 : inner ℝ w v = 0)
    (h2 : inner ℝ x v = 0) : x = (inner ℝ x w) • w := by
  rw [Hb.inner_coord] at hw h1 h2
  rw [Hb.inner_coord]
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hv
    ext i
    fin_cases i <;> simp [hc.1, hc.2]
  have hc0 : v 0 * (x 0 * w 1 - x 1 * w 0) = 0 := by linear_combination (w 1) * h2 - (x 1) * h1
  have hc1 : v 1 * (x 0 * w 1 - x 1 * w 0) = 0 := by linear_combination (x 0) * h1 - (w 0) * h2
  have hc : x 0 * w 1 - x 1 * w 0 = 0 := by
    rcases hv' with h | h
    · exact (mul_eq_zero.1 hc0).resolve_left h
    · exact (mul_eq_zero.1 hc1).resolve_left h
  ext i
  fin_cases i
  · show x 0 = ((x 0 * w 0 + x 1 * w 1) • w) 0
    rw [PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(x 0)) * hw + (w 1) * hc
  · show x 1 = ((x 0 * w 0 + x 1 * w 1) • w) 1
    rw [PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(x 1)) * hw - (w 0) * hc

theorem c06_equiv : OldestOpen.Listed.r3u49.c06 ↔ OldestOpen.Listed.r3u49.Blind.c06 := by
  have hG : ∀ (c : Ha.E3) (r : ℝ) (n : Ha.E3),
      Ha.greatCircle c r n = (fun y => y + c) '' Blind.great r n := by
    intro c r n
    ext y
    rw [Set.image_add_right]
    simp only [Ha.greatCircle, Blind.great, Blind.sph, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_sep_iff,
      Metric.mem_sphere, dist_zero_right, dist_eq_norm, ← sub_eq_add_neg, sub_zero]
    rw [real_inner_comm (y - c) n]
  have hP : ∀ (c : Ha.E3) (r : ℝ) (n m : Ha.E3),
      Ha.greatCircle c r n ∩ {x | 0 < inner ℝ m (x - c)} =
        (fun y => y + c) '' {x ∈ Blind.great r n | 0 < inner ℝ x m} := by
    intro c r n m
    ext y
    rw [Set.image_add_right]
    simp only [Ha.greatCircle, Blind.great, Blind.sph, Set.mem_inter_iff, Set.mem_setOf_eq,
      Set.mem_preimage, Set.mem_sep_iff, Metric.mem_sphere, dist_zero_right, dist_eq_norm, ← sub_eq_add_neg, sub_zero]
    rw [real_inner_comm (y - c) n, real_inner_comm (y - c) m]
  have hN : ∀ (c : Ha.E3) (r : ℝ) (n m : Ha.E3),
      Ha.greatCircle c r n ∩ {x | inner ℝ m (x - c) < 0} =
        (fun y => y + c) '' {x ∈ Blind.great r n | inner ℝ x m < 0} := by
    intro c r n m
    ext y
    rw [Set.image_add_right]
    simp only [Ha.greatCircle, Blind.great, Blind.sph, Set.mem_inter_iff, Set.mem_setOf_eq,
      Set.mem_preimage, Set.mem_sep_iff, Metric.mem_sphere, dist_zero_right, dist_eq_norm, ← sub_eq_add_neg, sub_zero]
    rw [real_inner_comm (y - c) n, real_inner_comm (y - c) m]
  have key : ∀ (c : Ha.E3) (r : ℝ) (n m : Ha.E3),
      (Ha.greatCircle c r n = Ha.greatCircle c r m ∨
        Measure.hausdorffMeasure 1 (Ha.greatCircle c r n ∩ {x | 0 < inner ℝ m (x - c)}) =
          Measure.hausdorffMeasure 1 (Ha.greatCircle c r n ∩ {x | inner ℝ m (x - c) < 0})) ↔
      (Blind.great r n = Blind.great r m ∨
        Blind.len1 {x ∈ Blind.great r n | 0 < inner ℝ x m} =
          Blind.len1 {x ∈ Blind.great r n | inner ℝ x m < 0}) := by
    intro c r n m
    have hiso : Isometry (fun z : Ha.E3 => z + c) :=
      Isometry.of_dist_eq fun x y => dist_add_right x y c
    rw [hP c r n m, hN c r n m, hG c r n, hG c r m,
      (Set.image_injective.2 (add_left_injective c)).eq_iff,
      hiso.hausdorffMeasure_image (Or.inl zero_le_one), hiso.hausdorffMeasure_image (Or.inl zero_le_one)]
    rfl
  constructor
  · intro h R n m hR hn hm
    exact (key 0 R n m).1 (h 0 R hR n m hn hm)
  · intro h c r hr n m hn hm
    exact (key c r n m).2 (h r n m hr hn hm)

theorem c19_equiv : OldestOpen.Listed.r3u49.c19 ↔ OldestOpen.Listed.r3u49.Blind.c19 := by
  constructor
  · intro h
    refine ⟨fun K hne hK => ?_, fun F c r hr hF hd hsub => ?_⟩
    · obtain ⟨x, hx⟩ := hne
      rcases (Metric.diam_nonneg (s := K)).lt_or_eq with hpos | hzero
      · obtain ⟨e, he⟩ := (h 0 (Metric.diam K) hpos).1 K hK ⟨x, hx⟩ rfl
        refine ⟨e.symm 0, fun y hy => ?_⟩
        have := he ⟨y, hy, rfl⟩
        rw [Metric.mem_closedBall] at this ⊢
        rwa [← e.dist_eq, e.apply_symm_apply]
      · refine ⟨x, fun y hy => ?_⟩
        rw [Metric.mem_closedBall, ← hzero, zero_div]
        have := Metric.dist_le_diam_of_mem hK.isBounded hy hx
        rwa [← hzero] at this
    · have key := (h c (2 * r) (by positivity)).2 F hF ⟨c, hsub (Metric.mem_closedBall_self hr.le)⟩ hd
        (IsometryEquiv.refl _)
      have himg : ((IsometryEquiv.refl Blind.E3 : Blind.E3 → Blind.E3) '' F) = F := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx; exact ⟨x, hx, rfl⟩
      rw [himg, show 2 * r / 2 = r by ring] at key
      exact key hsub
  · intro h c d hd
    refine ⟨fun F hF hne hdiam => ?_, fun F hF hne hdiam e hsub => ?_⟩
    · obtain ⟨c', hc'⟩ := h.1 F hne hF
      refine ⟨IsometryEquiv.addRight (c - c'), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have := hc' hy
      rw [Metric.mem_closedBall, hdiam] at this
      rw [Metric.mem_closedBall, IsometryEquiv.addRight_apply]
      have e1 : dist (y + (c - c')) c = dist y c' := by
        rw [← dist_add_right y c' (c - c'), add_sub_cancel]
      rw [e1]
      exact this
    · exact h.2 (e '' F) c (d / 2) (by positivity) (hF.image e.continuous)
        (by rw [e.diam_image, hdiam]; ring) hsub

theorem c22_equiv : OldestOpen.Listed.r3u49.c22 ↔ OldestOpen.Listed.r3u49.Blind.c22 := by
  constructor
  · intro hm A B C D hAB hCA hDB hBn hpar hopp
    have hCn : C ∉ line[ℝ, A, B] := hopp.left_notMem
    have hDn : D ∉ line[ℝ, A, B] := hopp.right_notMem
    have hAl : A ∈ line[ℝ, A, B] := left_mem_affineSpan_pair ℝ A B
    have hBl : B ∈ line[ℝ, A, B] := right_mem_affineSpan_pair ℝ A B
    obtain ⟨C', hC'⟩ : ∃ X : Pt, X = (-1 : ℝ) • (C -ᵥ A) +ᵥ A := ⟨_, rfl⟩
    obtain ⟨D', hD'⟩ : ∃ X : Pt, X = (-1 : ℝ) • (D -ᵥ B) +ᵥ B := ⟨_, rfl⟩
    obtain ⟨E', hE'⟩ : ∃ X : Pt, X = (-1 : ℝ) • (B -ᵥ A) +ᵥ A := ⟨_, rfl⟩
    have hC'opp : (line[ℝ, A, B]).SOppSide C' C := by
      rw [hC']; exact AffineSubspace.sOppSide_smul_vsub_vadd_left hCn hAl hAl (by norm_num)
    have hD'opp : (line[ℝ, A, B]).SOppSide D' D := by
      rw [hD']; exact AffineSubspace.sOppSide_smul_vsub_vadd_left hDn hBl hBl (by norm_num)
    have hE'l : E' ∈ line[ℝ, A, B] := by
      rw [hE', ← AffineMap.lineMap_apply]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have hE'B : E' ≠ B := by
      intro h
      apply hAB
      have : A - B = (1 / 2 : ℝ) • (E' - B) := by
        rw [hE']; simp only [vsub_eq_sub, vadd_eq_add]; module
      rw [h, sub_self, smul_zero] at this
      exact sub_eq_zero.1 this
    have hline : line[ℝ, E', B] = line[ℝ, A, B] := line_eq hE'B hE'l hBl
    have h1 : C ≠ C' := by
      intro h
      apply hCn
      have : C - A = (1 / 2 : ℝ) • (C - C') := by
        rw [hC']; simp only [vsub_eq_sub, vadd_eq_add]; module
      rw [← h, sub_self, smul_zero, sub_eq_zero] at this
      rw [this]; exact hAl
    have h2 : D' ≠ D := by
      intro h
      apply hDn
      have : D - B = (1 / 2 : ℝ) • (D - D') := by
        rw [hD']; simp only [vsub_eq_sub, vadd_eq_add]; module
      rw [h, sub_self, smul_zero, sub_eq_zero] at this
      rw [this]; exact hBl
    have hle1 : line[ℝ, C, C'] ≤ line[ℝ, A, C] := by
      refine affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ A C) ?_
      rw [hC', ← AffineMap.lineMap_apply]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have hle2 : line[ℝ, D', D] ≤ line[ℝ, B, D] := by
      refine affineSpan_pair_le_of_mem_of_mem ?_ (right_mem_affineSpan_pair ℝ B D)
      rw [hD', ← AffineMap.lineMap_apply]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have hdis : ¬ ∃ P : Pt, P ∈ line[ℝ, C, C'] ∧ P ∈ line[ℝ, D', D] := by
      rintro ⟨P, hP1, hP2⟩
      have heq := AffineSubspace.ext_of_direction_eq hpar.direction_eq ⟨P, hle1 hP1, hle2 hP2⟩
      apply hBn
      rw [heq]; exact left_mem_affineSpan_pair ℝ B D
    have h4 : A ∈ line[ℝ, C, C'] := by
      have : AffineMap.lineMap C C' (1 / 2 : ℝ) = A := by
        rw [AffineMap.lineMap_apply, hC']; simp only [vsub_eq_sub, vadd_eq_add]; module
      rw [← this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have h5 : B ∈ line[ℝ, D', D] := by
      have : AffineMap.lineMap D' D (1 / 2 : ℝ) = B := by
        rw [AffineMap.lineMap_apply, hD']; simp only [vsub_eq_sub, vadd_eq_add]; module
      rw [← this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have h8 : Sbtw ℝ E' A B := by
      have hmid : midpoint ℝ E' B = A := by
        rw [Hb.mid, hE']; simp only [vsub_eq_sub, vadd_eq_add]; module
      have := sbtw_midpoint_of_ne ℝ hE'B
      rwa [hmid] at this
    refine hm C C' D' D E' B A B h1 h2 hdis h4 h5 (by rw [hline]; exact hAl)
      (right_mem_affineSpan_pair ℝ E' B) h8 ?_ ?_ ?_
    · rw [hline]; exact hopp.trans hD'opp.symm
    · rw [hline]; exact hC'opp.trans hopp
    · rw [hline]; exact hC'opp.symm
  · intro hb A B C D E F G H hAB hCD hpar hG hH hGs hHs hEGH hAC hBD hABs
    have hA : A ∉ line[ℝ, E, F] := hABs.left_notMem
    have hD : D ∉ line[ℝ, E, F] := hBD.right_notMem
    have hGH : G ≠ H := hEGH.ne_right
    have hAG : A ≠ G := fun h => hA (h ▸ hGs)
    have hDH : D ≠ H := fun h => hD (h ▸ hHs)
    have hle1 : line[ℝ, G, A] ≤ line[ℝ, A, B] :=
      affineSpan_pair_le_of_mem_of_mem hG (left_mem_affineSpan_pair ℝ A B)
    have hle2 : line[ℝ, H, D] ≤ line[ℝ, C, D] :=
      affineSpan_pair_le_of_mem_of_mem hH (right_mem_affineSpan_pair ℝ C D)
    have hdis : ¬ ∃ P : Pt, P ∈ line[ℝ, G, A] ∧ P ∈ line[ℝ, H, D] :=
      fun ⟨P, h1, h2⟩ => hpar ⟨P, hle1 h1, hle2 h2⟩
    have hHn : H ∉ line[ℝ, G, A] := fun h => hdis ⟨H, h, left_mem_affineSpan_pair ℝ H D⟩
    have hparl : (line[ℝ, G, A]).Parallel (line[ℝ, H, D]) := by
      rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, ← direction_affineSpan,
        ← direction_affineSpan]
      exact dir_eq hAG.symm hDH.symm hdis
    have hline : line[ℝ, G, H] = line[ℝ, E, F] := line_eq hGH hGs hHs
    have hopp : (line[ℝ, G, H]).SOppSide A D := by
      rw [hline]; exact hABs.trans_sSameSide hBD
    exact hb G H A D hGH hAG hDH hHn hparl hopp

theorem c29_equiv : OldestOpen.Listed.r3u49.c29 ↔ OldestOpen.Listed.r3u49.Blind.c29 := by
  have hh : ∀ (O P : Pt) (t : ℝ), AffineMap.homothety O t P = t • (P - O) + O := fun O P t => by
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  simp only [OldestOpen.Listed.r3u49.c29, OldestOpen.Listed.r3u49.Blind.c29, hh,
    affineIndependent_iff_not_collinear_set]
  constructor
  · intro h O P Q t h1 h2 h3; exact (h O P Q t h1 h2 h3).symm
  · intro h O P Q t h1 h2 h3; exact (h O P Q t h1 h2 h3).symm

theorem c31_equiv : OldestOpen.Listed.r3u49.c31 ↔ OldestOpen.Listed.r3u49.Blind.c31 := by
  have hh : ∀ (O P : Pt) (t : ℝ), AffineMap.homothety O t P = t • (P - O) + O := fun O P t => by
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  have step : ∀ (A X : Pt) (k : ℕ),
      Wbtw ℝ A ((2 : ℝ) ^ k • (X - A) + A) ((2 : ℝ) ^ (k + 1) • (X - A) + A) ∧
        dist ((2 : ℝ) ^ k • (X - A) + A) ((2 : ℝ) ^ (k + 1) • (X - A) + A) =
          dist A ((2 : ℝ) ^ k • (X - A) + A) := by
    intro A X k
    refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
    · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, pow_succ]; module
    · rw [dist_eq_norm, dist_eq_norm,
        show (2 : ℝ) ^ k • (X - A) + A - ((2 : ℝ) ^ (k + 1) • (X - A) + A) = (-(2 : ℝ) ^ k) • (X - A) by
          rw [pow_succ]; module,
        show A - ((2 : ℝ) ^ k • (X - A) + A) = (-(2 : ℝ) ^ k) • (X - A) by module]
  constructor
  · intro hm A B C hai hiso n
    rw [hh, hh]
    exact hm A B C (affineIndependent_iff_not_collinear_set.1 hai) hiso
      (fun k => (2 : ℝ) ^ k • (B - A) + A) (fun k => (2 : ℝ) ^ k • (C - A) + A)
      (by simp) (by simp) (step A B) (step A C) n
  · intro hb C A B hnc hiso a b ha0 hb0 ha hb' n
    have ka : ∀ k, a k - C = (2 : ℝ) ^ k • (A - C) := by
      intro k
      induction k with
      | zero => simp [ha0]
      | succ k ih => rw [Hb.dbl (ha k).1 (ha k).2, ih, smul_smul, pow_succ, mul_comm]
    have kb : ∀ k, b k - C = (2 : ℝ) ^ k • (B - C) := by
      intro k
      induction k with
      | zero => simp [hb0]
      | succ k ih => rw [Hb.dbl (hb' k).1 (hb' k).2, ih, smul_smul, pow_succ, mul_comm]
    have hA' : a n = AffineMap.homothety C ((2 : ℝ) ^ n) A := by rw [hh]; exact eq_add_of_sub_eq (ka n)
    have hB' : b n = AffineMap.homothety C ((2 : ℝ) ^ n) B := by rw [hh]; exact eq_add_of_sub_eq (kb n)
    rw [hA', hB']
    exact hb C A B (affineIndependent_iff_not_collinear_set.2 hnc) hiso n

theorem c33_equiv : OldestOpen.Listed.r3u49.c33 ↔ OldestOpen.Listed.r3u49.Blind.c33 := Iff.rfl

theorem c36_equiv : OldestOpen.Listed.r3u49.c36 ↔ OldestOpen.Listed.r3u49.Blind.c36 := by
  have hbd : ∀ (O₁ O₂ : Hb.E3) (U : Set Hb.E3), Bornology.IsBounded U →
      ∃ R : ℝ, ∀ P ∈ U, Metric.infDist P (line[ℝ, O₁, O₂] : Set Hb.E3) ≤ R := by
    intro O₁ O₂ U hU
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall O₂).1 hU
    exact ⟨R, fun P hP =>
      (Metric.infDist_le_dist_of_mem (right_mem_affineSpan_pair ℝ O₁ O₂)).trans (hR hP)⟩
  constructor
  · intro h c₁ c₂ b a ha hb hd
    intro U axis
    obtain ⟨h1, h2, h3⟩ := h c₁ c₂ b a hb ha (by linarith)
    refine ⟨fun e => h1 e.symm, fun e => ?_, h3⟩
    have hn := h2 e
    refine ⟨fun hB => hn (hbd c₁ c₂ _ hB), ?_⟩
    push_neg at hn
    exact hn
  · intro h O₁ O₂ r₁ r₂ h1 h2 hd
    have k := h O₁ O₂ r₁ r₂ h2 h1 (by linarith)
    dsimp only at k
    obtain ⟨k1, k2, k3⟩ := k
    refine ⟨fun e => k1 e.symm, fun e => ?_, k3⟩
    rintro ⟨R, hR⟩
    obtain ⟨P, hP, hlt⟩ := (k2 e).2 R
    exact absurd (hR P hP) (not_le.2 hlt)

theorem c43_equiv : OldestOpen.Listed.r3u49.c43 ↔ OldestOpen.Listed.r3u49.Blind.c43 := by
  constructor
  · intro h d hd
    have h' : (3 : ℝ) * 1 < Real.pi * 1 := h
    rw [mul_one, mul_one] at h'
    exact mul_lt_mul_of_pos_right h' hd
  · intro h
    exact h 1 one_pos

theorem c47_equiv : OldestOpen.Listed.r3u49.c47 ↔ OldestOpen.Listed.r3u49.Blind.c47 := Iff.rfl

theorem c48_equiv : OldestOpen.Listed.r3u49.c48 ↔ OldestOpen.Listed.r3u49.Blind.c48 := by
  constructor
  · intro hM O P Q w r hr hPQ hPO hQO hw hwv
    dsimp only
    set M := midpoint ℝ P Q with hMdef
    have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
    have ha : ‖P - O‖ = r := by rw [← dist_eq_norm]; exact hPO
    have hb : ‖Q - O‖ = r := by rw [← dist_eq_norm]; exact hQO
    have hMO : M - O = (1 / 2 : ℝ) • ((P - O) + (Q - O)) := by rw [hMdef, Hb.mid]; module
    have hperpM : inner ℝ (M - O) (Q - P) = 0 := by
      have kk : ∀ a b : Pt, inner ℝ ((1 / 2 : ℝ) • (a + b)) (b - a) = (1 / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) := by
        intro a b
        rw [real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, real_inner_comm a b]
        ring
      rw [hMO, show Q - P = (Q - O) - (P - O) by abel, kk, ha, hb]
      ring
    have hvne : Q - P ≠ 0 := sub_ne_zero.2 hPQ.symm
    have hMs : M - O = (inner ℝ (M - O) w) • w := perp2 (M - O) w (Q - P) hww hvne hwv hperpM
    set s := inner ℝ (M - O) w with hs
    have hMn : ‖M - O‖ ≤ r := by
      rw [hMO, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := norm_add_le (P - O) (Q - O)
      rw [ha, hb] at this
      linarith
    have hsr : |s| ≤ r := by
      have := abs_real_inner_le_norm (M - O) w
      rw [hw, mul_one] at this
      linarith
    have hs1 := (abs_le.1 hsr).1
    have hs2 := (abs_le.1 hsr).2
    have hh : r + inner ℝ (O - M) w = r - s := by
      rw [show O - M = -(M - O) by abel, inner_neg_left]; ring
    have hM' : M = s • w + O := by rw [← hMs]; abel
    have hO' : O = midpoint ℝ (O + r • w) (O - r • w) := by rw [Hb.mid]; module
    have hOP' : dist O (O + r • w) = r := by
      rw [dist_eq_norm, show O - (O + r • w) = (-r) • w by module, norm_smul, hw, Real.norm_eq_abs,
        abs_neg, abs_of_pos hr, mul_one]
    have hW : Wbtw ℝ (O + r • w) M (O - r • w) := by
      refine ⟨(r - s) / (2 * r), ⟨div_nonneg (by linarith) (by positivity), ?_⟩, ?_⟩
      · rw [div_le_one (by positivity)]; linarith
      · have hsc : (r - s) / (2 * r) * (-2 * r) + r = s := by field_simp; ring
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hM']
        calc ((r - s) / (2 * r)) • (O - r • w - (O + r • w)) + (O + r • w)
            = ((r - s) / (2 * r) * (-2 * r) + r) • w + O := by module
          _ = s • w + O := by rw [hsc]
    have hperp' : inner ℝ (P - Q) (O - r • w - (O + r • w)) = 0 := by
      rw [show O - r • w - (O + r • w) = (-2 * r) • w by module, real_inner_smul_right,
        show P - Q = -(Q - P) by abel, inner_neg_left, real_inner_comm w (Q - P), hwv]
      ring
    have key := hM O (O + r • w) (O - r • w) P Q r hr hO' hOP' (by rw [dist_comm]; exact hPO)
      (by rw [dist_comm]; exact hQO) hPQ hW hperp'
    have hd1 : dist (O + r • w) M = r - s := by
      rw [hM', dist_eq_norm, show O + r • w - (s • w + O) = (r - s) • w by module, norm_smul, hw,
        Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_one]
    have hd2 : dist (O + r • w) (O - r • w) = 2 * r := by
      rw [dist_eq_norm, show O + r • w - (O - r • w) = (2 * r) • w by module, norm_smul, hw,
        Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
    rw [← hMdef] at key
    rw [key, hd1, hd2, hh]
  · intro hB O P Q A B r hr hO hOP hOA hOB hAB hW hperp
    have hOpq : O = (1 / 2 : ℝ) • (P + Q) := hO.trans (Hb.mid P Q)
    have hu : ‖Q - P‖ = 2 * r := by
      have e : O - P = (1 / 2 : ℝ) • (Q - P) := by rw [hOpq]; module
      rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hOP
      linarith
    obtain ⟨w, hwdef⟩ : ∃ w : Pt, w = (-(1 / (2 * r))) • (Q - P) := ⟨_, rfl⟩
    have hw : ‖w‖ = 1 := by
      rw [hwdef, norm_smul, hu, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      exact one_div_mul_cancel (by positivity)
    have hwv : inner ℝ w (B - A) = 0 := by
      rw [hwdef, real_inner_smul_left, show B - A = -(A - B) by abel, inner_neg_right,
        real_inner_comm (A - B) (Q - P), hperp]
      ring
    have key := hB O A B w r hr hAB (by rw [dist_comm]; exact hOA) (by rw [dist_comm]; exact hOB) hw hwv
    dsimp only at key
    obtain ⟨t, ⟨ht0, ht1⟩, hMt⟩ := hW
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hMt
    have hPM : dist P (midpoint ℝ A B) = t * (2 * r) := by
      rw [dist_eq_norm, ← hMt, show P - (t • (Q - P) + P) = (-t) • (Q - P) by module, norm_smul,
        Real.norm_eq_abs, abs_of_nonpos (by linarith), hu]
      ring
    have hPQ : dist P Q = 2 * r := by rw [dist_eq_norm, norm_sub_rev, hu]
    have hr2 : 1 / (2 * r) * (2 * r) = 1 := one_div_mul_cancel (by positivity)
    have hin : r + inner ℝ (O - midpoint ℝ A B) w = t * (2 * r) := by
      rw [← hMt, hwdef, hOpq,
        show (1 / 2 : ℝ) • (P + Q) - (t • (Q - P) + P) = (1 / 2 - t) • (Q - P) by module,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
      linear_combination (-(r - 2 * t * r)) * hr2
    rw [key, hPQ, hPM, ← hin]

theorem c01_equiv : OldestOpen.Listed.r3u49.c01 ↔ OldestOpen.Listed.r3u49.Blind.c01 := Iff.rfl

theorem c05_equiv : OldestOpen.Listed.r3u49.c05 ↔ OldestOpen.Listed.r3u49.Blind.c05 := Iff.rfl

theorem c07_equiv : OldestOpen.Listed.r3u49.c07 ↔ OldestOpen.Listed.r3u49.Blind.c07 := Iff.rfl

theorem c17_equiv : OldestOpen.Listed.r3u49.c17 ↔ OldestOpen.Listed.r3u49.Blind.c17 := Iff.rfl

theorem c21_equiv : OldestOpen.Listed.r3u49.c21 ↔ OldestOpen.Listed.r3u49.Blind.c21 := Iff.rfl

end OldestOpen.Fidelity.r3u49
