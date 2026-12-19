import OldestOpen.Listed.r4u01a
import OldestOpen.Listed.r4u01b
import OldestOpen.Fidelity.r4u01Blind

/-! Fidelity check for unit r4u01: main statements versus blind statements. Each `_equiv` turns one statement
into the other (touching lines, tangents from a point, index shifts, the parallel/meeting settings of the
*Cutting off of a ratio*). -/

namespace OldestOpen.Fidelity.r4u01

open OldestOpen.Listed.r4u01 EuclideanGeometry OldestOpen.Euclid RealInnerProductSpace
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2 affInd_iff mem_line_det mem_line_iff C_mid C_reflect)

open scoped Affine

set_option linter.style.longLine false

/-! ## Helpers -/

lemma inner_flip_right {x a b : Pt} : ⟪x, a - b⟫ = -⟪x, b - a⟫ := by rw [← inner_neg_right, neg_sub]

lemma inner_flip_left {x a b : Pt} : ⟪a - b, x⟫ = -⟪b - a, x⟫ := by rw [← inner_neg_left, neg_sub]

lemma mid_sub {X Y M : Pt} (h : midpoint ℝ X Y = M) : Y - X = (2 : ℝ) • (M - X) := by
  subst h; rw [midpoint_eq_smul_add, invOf_eq_inv]; module

lemma touches_iff {X Y O : Pt} {r : ℝ} :
    Ha.Touches X Y O r ↔ X ≠ Y ∧ dist Y O = r ∧ ⟪X - Y, O - Y⟫ = 0 := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, by rw [inner_flip_right, Ha.touch_inner h, neg_zero]⟩
  · rintro ⟨h1, h2, h3⟩
    exact Ha.touch_of_perp h1 h2 (by rw [inner_flip_right, h3, neg_zero])

lemma tang_iff {X Y O : Pt} {r : ℝ} : Blind.TangFrom X O r Y ↔ Ha.Touches X Y O r := by
  rw [touches_iff]; unfold Blind.TangFrom; tauto

lemma perp_of_line {P Q X Y O : Pt} (hX : X ∈ line[ℝ, P, Q]) (hY : Y ∈ line[ℝ, P, Q])
    (h : ⟪Q - P, O - X⟫ = 0) : ⟪Y - X, O - X⟫ = 0 := by
  obtain ⟨s, rfl⟩ := mem_line_iff.1 hX
  obtain ⟨t, rfl⟩ := mem_line_iff.1 hY
  rw [show P + t • (Q - P) - (P + s • (Q - P)) = (t - s) • (Q - P) by module, real_inner_smul_left, h,
    mul_zero]

lemma perp_dir {P Q X Y O : Pt} (hX : X ∈ line[ℝ, P, Q]) (hY : Y ∈ line[ℝ, P, Q]) (hne : Y ≠ X)
    (h : ⟪Y - X, O - X⟫ = 0) : ⟪Q - P, O - X⟫ = 0 := by
  obtain ⟨s, rfl⟩ := mem_line_iff.1 hX
  obtain ⟨t, rfl⟩ := mem_line_iff.1 hY
  rw [show P + t • (Q - P) - (P + s • (Q - P)) = (t - s) • (Q - P) by module, real_inner_smul_left] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (by rw [show t = s by linarith]) hne
  · exact h

/-- A line touches a circle (Euclid III def. 2) iff it meets it at a point where it is perpendicular to the
radius. -/
lemma lt_iff {Z W O : Pt} {r : ℝ} (hZW : Z ≠ W) :
    Ha.LineTouches line[ℝ, Z, W] O r ↔ Blind.Touches Z W O r := by
  constructor
  · rintro ⟨P, hP, hd, hall⟩
    refine ⟨P, hP, hd, ?_⟩
    by_cases hPZ : P = Z
    · subst hPZ
      have ht : Ha.Touches W P O r := ⟨hZW.symm, hd, fun Q hQ => hall Q
        (affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ P W) hP hQ)⟩
      exact perp_dir hP (right_mem_affineSpan_pair ℝ P W) hZW.symm (touches_iff.1 ht).2.2
    · have ht : Ha.Touches Z P O r := ⟨Ne.symm hPZ, hd, fun Q hQ => hall Q
        (affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ Z W) hP hQ)⟩
      exact perp_dir hP (left_mem_affineSpan_pair ℝ Z W) (Ne.symm hPZ) (touches_iff.1 ht).2.2
  · rintro ⟨X, hX, hd, hp⟩
    refine ⟨X, hX, hd, fun Q hQ => ?_⟩
    have hi : ⟪Q - X, X - O⟫ = 0 := by rw [inner_flip_right, perp_of_line hX hQ hp, neg_zero]
    have e : dist Q O ^ 2 = ‖Q - X‖ ^ 2 + r ^ 2 := by
      rw [dist_eq_norm, show Q - O = (Q - X) + (X - O) by abel, norm_add_sq_real, hi, ← hd, dist_eq_norm]
      ring
    have hr : 0 ≤ r := hd ▸ dist_nonneg
    nlinarith [dist_nonneg (x := Q) (y := O), sq_nonneg ‖Q - X‖]

lemma constr_trans {S T : Set Pt} (hT : ∀ p ∈ T, Constructible S p) {p : Pt} (h : Constructible T p) :
    Constructible S p := by
  induction h with
  | base hp => exact hT _ hp
  | lineLine _ _ _ _ hab hcd hne hp1 hp2 iha ihb ihc ihd => exact .lineLine iha ihb ihc ihd hab hcd hne hp1 hp2
  | lineCircle _ _ _ _ hab hp hpc iha ihb ihc ihr => exact .lineCircle iha ihb ihc ihr hab hp hpc
  | circleCircle _ _ _ _ hc hp1 hp2 ih1 ih2 ih3 ih4 => exact .circleCircle ih1 ih2 ih3 ih4 hc hp1 hp2

/-! ## Touching circles -/

theorem c02_equiv : c02 ↔ Blind.c02 := by
  constructor
  · intro h A B G D Z T H K hAB hd hp hD hs hT1 hT2 hH1 hH2 har hK ⟨c, hc⟩
    have hDG : D - G = B - A := by rw [hD]; abel
    obtain ⟨k, hk⟩ := mem_line_iff.1 hK
    have hL : K + (G - A) ∈ line[ℝ, G, D] := mem_line_iff.2 ⟨k, by rw [hDG, hk]; abel⟩
    have hTL : T ∈ line[ℝ, K, K + (G - A)] := mem_line_iff.2 ⟨c, by rw [add_sub_cancel_left, ← hc]; abel⟩
    obtain ⟨a, b, c1, c2, c3⟩ := h A B G D Z H T K (K + (G - A)) hAB hp hd.symm hDG hs.symm hH1 hT1 hH2 hT2 har
      hK hL hTL ⟨1, by rw [one_smul]; abel⟩
    exact ⟨a, b, c1, c3, c2⟩
  · intro h A B G D Z H T K L hAB hp hd hD hs hH1 hT1 hH2 hT2 har hK hL hTL ⟨c, hc⟩
    obtain ⟨s, hs'⟩ := mem_line_iff.1 hTL
    obtain ⟨a, b, c1, c2, c3⟩ := h A B G D Z T H K hAB hd.symm hp (by rw [sub_eq_iff_eq_add.1 hD]; abel)
      hs.symm hT1 hT2 hH1 hH2 har hK ⟨s * c, by rw [hs', hc, smul_smul]; abel⟩
    exact ⟨a, b, c1, c3, c2⟩

theorem c04_equiv : c04 ↔ Blind.c04 := by
  constructor
  · intro h n c r Z W hn ⟨h1, h2, h3⟩ hZ hseg hZW ht i hi
    exact h (n + 1) c r Z W (by omega) (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega))
      (fun i hi => h3 i (by omega)) hZ (by rw [Nat.add_sub_cancel]; exact fun hw => hseg (mem_segment_iff_wbtw.2 hw))
      hZW (fun i hi => (lt_iff hZW).2 (ht i (by omega))) i (by omega)
  · intro h n O r Z Y hn h1 h2 h3 hZ hW hZY ht i hi
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact h m O r Z Y (by omega) ⟨fun i hi => h1 i (by omega), fun i hi => h2 i (by omega),
      fun i hi => h3 i (by omega)⟩ hZ (fun hs => hW (by rw [Nat.add_sub_cancel]; exact mem_segment_iff_wbtw.1 hs))
      hZY (fun i hi => (lt_iff hZY).1 (ht i (by omega))) i (by omega)

theorem c05_equiv : c05 ↔ Blind.c05 := by
  constructor
  · intro h n c r Z W i hn ⟨h1, h2, h3⟩ hcp hZ hseg hZW hi ti ti1 j hj
    exact (lt_iff hZW).1 (h (n + 1) c r Z W (by omega) (fun i hi => h1 i (by omega))
      (fun i hi => h2 i (by omega)) (fun i hi => h3 i (by omega)) (fun i hi => hcp i (by omega)) hZ
      (by rw [Nat.add_sub_cancel]; exact fun hw => hseg (mem_segment_iff_wbtw.2 hw)) hZW i (by omega)
      ((lt_iff hZW).2 ti) ((lt_iff hZW).2 ti1) j (by omega))
  · intro h n O r Z Y hn h1 h2 h3 hcp hZ hW hZY j hj tj tj1 k hk
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (lt_iff hZY).2 (h m O r Z Y j (by omega) ⟨fun i hi => h1 i (by omega), fun i hi => h2 i (by omega),
      fun i hi => h3 i (by omega)⟩ (fun i hi => hcp i (by omega)) hZ
      (fun hs => hW (by rw [Nat.add_sub_cancel]; exact mem_segment_iff_wbtw.1 hs)) hZY (by omega)
      ((lt_iff hZY).1 tj) ((lt_iff hZY).1 tj1) k (by omega))

theorem c08_equiv : c08 ↔ Blind.c08 := by
  constructor
  · intro h a b P Q K T ra rb hra hrb hab hPQ ⟨hK1, hK2, hK3⟩ ⟨hT1, hT2, hT3⟩ hKT
    exact h a b K T ra rb hra hrb hab
      (touches_iff.2 ⟨hKT.symm, hK2, perp_of_line hK1 hT1 hK3⟩)
      (touches_iff.2 ⟨hKT, hT2, perp_of_line hT1 hK1 hT3⟩)
  · intro h O₁ O₂ T K r₁ r₂ hr₁ hr₂ hO h1 h2
    obtain ⟨hKT, hT, hp1⟩ := touches_iff.1 h1
    obtain ⟨hTK, hK, hp2⟩ := touches_iff.1 h2
    exact h O₁ O₂ K T T K r₁ r₂ hr₁ hr₂ hO hKT
      ⟨right_mem_affineSpan_pair ℝ K T, hT, by rw [inner_flip_left, hp1, neg_zero]⟩
      ⟨left_mem_affineSpan_pair ℝ K T, hK, hp2⟩ hTK

theorem c09_equiv : c09 ↔ Blind.c09 := by
  constructor
  · intro h a b D W X Y ra rb hab hra hrb hD hseg hDW ⟨hX1, hX2, hX3⟩ ⟨hY1, hY2, hY3⟩ hDX hDY
    have hDl := left_mem_affineSpan_pair ℝ D W
    obtain ⟨y, hy⟩ := mem_line_iff.1 hY1
    obtain ⟨x, hx⟩ := mem_line_iff.1 hX1
    have hy0 : y ≠ 0 := by rintro rfl; apply hDY; rw [hy]; simp
    have hXl : X ∈ line[ℝ, D, Y] := mem_line_iff.2 ⟨x / y, by
      rw [hx, hy, show D + y • (W - D) - D = y • (W - D) by abel, smul_smul, div_mul_cancel₀ x hy0]⟩
    exact h a b D Y X ra rb hra hrb hD (fun hw => hseg (mem_segment_iff_wbtw.2 hw))
      (touches_iff.2 ⟨hDY, hY2, perp_of_line hY1 hDl hY3⟩) (touches_iff.2 ⟨hDX, hX2, perp_of_line hX1 hDl hX3⟩) hXl
  · intro h A B Z E H rA rB hrA hrB hZ hW tE tH hH
    have hAB : A ≠ B := by
      rintro rfl
      obtain ⟨t, ht⟩ := mem_line_iff.1 hZ
      rw [sub_self, smul_zero, add_zero] at ht
      subst ht; exact hW (wbtw_self_left ℝ Z Z)
    obtain ⟨hZE, hE, pE⟩ := touches_iff.1 tE
    obtain ⟨hZH, hH', pH⟩ := touches_iff.1 tH
    exact h A B Z E H E rA rB hAB hrA hrB hZ (fun hs => hW (mem_segment_iff_wbtw.1 hs)) hZE
      ⟨hH, hH', perp_dir hH (left_mem_affineSpan_pair ℝ Z E) hZH pH⟩
      ⟨right_mem_affineSpan_pair ℝ Z E, hE, by rw [inner_flip_left, pE, neg_zero]⟩ hZH hZE

theorem c14_equiv : c14 ↔ Blind.c14 := by
  constructor
  · intro h a b G H D Z ra rb h1 h2 t1 t2 ha
    exact h a b G D H Z ra rb h1 h2 (tang_iff.1 t1) (tang_iff.1 t2) ha
  · intro h A B G D E Z rA rB h1 h2 t1 t2 ha
    exact h A B G E D Z rA rB h1 h2 (tang_iff.2 t1) (tang_iff.2 t2) ha

lemma touch_diam {G A B O : Pt} {r : ℝ} (hA : dist A O = r) (hm : midpoint ℝ A B = O) :
    Ha.Touches G A O r ↔ G ≠ A ∧ ⟪G - A, B - A⟫ = 0 := by
  rw [touches_iff, mid_sub hm, real_inner_smul_right]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, by rw [h3, mul_zero]⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, hA, by linarith⟩

theorem c16_equiv : c16 ↔ Blind.c16 := by
  constructor
  · intro h O A B G D r hr hA hm hGA hp hD hDB hDl
    exact h O A B G D r hr hA hm ((touch_diam hA hm).2 ⟨hGA, hp⟩) hDl hD hDB
  · intro h O A B G D r hr hA hm ht hDl hD hDB
    obtain ⟨hGA, hp⟩ := (touch_diam hA hm).1 ht
    exact h O A B G D r hr hA hm hGA hp hD hDB hDl

theorem c17_equiv : c17 ↔ Blind.c17 := by
  constructor
  · intro h O A B G D G' D' r hr hA hm hGA hp hD hDB hDl hGA' hp' hD' hDB' hDl'
    exact h O A B G D G' D' r hr hA hm ((touch_diam hA hm).2 ⟨hGA, hp⟩) hDl hD hDB
      ((touch_diam hA hm).2 ⟨hGA', hp'⟩) hDl' hD' hDB'
  · intro h O A B G₁ D₁ G₂ D₂ r hr hA hm t1 hDl hD hDB t2 hDl' hD' hDB'
    obtain ⟨hGA, hp⟩ := (touch_diam hA hm).1 t1
    obtain ⟨hGA', hp'⟩ := (touch_diam hA hm).1 t2
    exact h O A B G₁ D₁ G₂ D₂ r hr hA hm hGA hp hD hDB hDl hGA' hp' hD' hDB' hDl'

theorem c18_equiv : c18 ↔ Blind.c18 := by
  constructor
  · intro h A B G D E Z r hr hB hm hDB hp ht hEB hZ1 hZ2
    exact h A B G D E Z r hr hB hm (touches_iff.2 ⟨hDB, hB, hp⟩) (tang_iff.1 ht) hEB hZ2 hZ1
  · intro h A B G D E Z r hr hB hm t1 t2 hEB hZ1 hZ2
    obtain ⟨hDB, -, hp⟩ := touches_iff.1 t1
    exact h A B G D E Z r hr hB hm hDB hp (tang_iff.2 t2) hEB hZ2 hZ1

lemma line_mid {A B G : Pt} (hm : midpoint ℝ B G = A) : line[ℝ, A, G] = line[ℝ, B, G] := by
  have h := mid_sub hm
  apply le_antisymm
  · exact affineSpan_pair_le_of_mem_of_mem
      (mem_line_iff.2 ⟨1 / 2, by rw [h, smul_smul]; norm_num⟩) (right_mem_affineSpan_pair ℝ B G)
  · refine affineSpan_pair_le_of_mem_of_mem (mem_line_iff.2 ⟨-1, ?_⟩) (right_mem_affineSpan_pair ℝ A G)
    have hG : G = B + (2 : ℝ) • (A - B) := by rw [← h]; abel
    rw [hG]; module

theorem c19_equiv : c19 ↔ Blind.c19 := by
  constructor
  · intro h A B G D E Z r hr hB hm hDG hp ht hEG hZ1 hZ2
    have hG : dist G A = r := by
      rw [← hB, dist_eq_norm, dist_eq_norm, show G - A = A - B by rw [← sub_add_cancel G B, mid_sub hm]; module,
        ← neg_sub, norm_neg]
    exact h A G D E Z r hr hG (touches_iff.2 ⟨hDG, hG, hp⟩) (tang_iff.1 ht) hEG hZ2 (by rw [line_mid hm]; exact hZ1)
  · intro h A G D E Z r hr hG t1 t2 hEG hZ1 hZ2
    have hm : midpoint ℝ (A + (A - G)) G = A := by rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    obtain ⟨hDG, -, hp⟩ := touches_iff.1 t1
    exact h A (A + (A - G)) G D E Z r hr (by rw [dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm, dist_comm]; exact hG)
      hm hDG hp (tang_iff.2 t2) hEG (by rw [← line_mid hm]; exact hZ2) hZ1

lemma p16_iff {A G T D Z E H : Pt} {r : ℝ} :
    Blind.P16 A G T D Z E H r ↔ (0 < r ∧ dist G A = r ∧ midpoint ℝ G T = A ∧ Sbtw ℝ G T D ∧
      Ha.Touches D Z A r ∧ ⟪E - G, T - G⟫ = 0 ∧ E ∈ line[ℝ, D, Z] ∧ H ∈ line[ℝ, D, Z] ∧ ⟪G - H, D - Z⟫ = 0) := by
  unfold Blind.P16
  rw [tang_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨h1, h2, h3, h4, h5, by rw [mid_sub h3, real_inner_smul_right, h7, mul_zero], h6, h8,
      by rw [inner_flip_right, h9, neg_zero]⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rw [mid_sub h3, real_inner_smul_right] at h6
    exact ⟨h1, h2, h3, h4, h5, h7, by linarith, h8, by rw [inner_flip_right, h9, neg_zero]⟩

theorem c23_equiv : c23 ↔ Blind.c23 := by
  constructor
  · intro h A G T D Z E H r hP
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := p16_iff.1 hP
    exact h A G T D Z E H r h1 h2 h3 h4 h5 h6 h7 h8 h9
  · intro h A G T D Z E H r h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact h A G T D Z E H r (p16_iff.2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)

theorem c24_equiv : c24 ↔ Blind.c24 := by
  constructor
  · intro h A G T D Z E H r hP
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := p16_iff.1 hP
    exact h A G T D Z E H r h1 h2 h3 h4 h5 h6 h7 h8 h9
  · intro h A G T D Z E H r h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact h A G T D Z E H r (p16_iff.2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)

/-- The tangent from `D` meets the tangent at `G`. -/
lemma exists_E {A G T D Z : Pt} {r : ℝ} (hr : 0 < r) (hG : dist G A = r) (hm : midpoint ℝ G T = A)
    (hs : Sbtw ℝ G T D) (hZ : dist Z A = r) : ∃ E, E ∈ line[ℝ, D, Z] ∧ ⟪E - G, T - G⟫ = 0 := by
  obtain ⟨t, ht0, ht1, hT⟩ := Ha.sbtw_param hs
  have hTG := mid_sub hm
  have h1 : t • (D - G) = (2 : ℝ) • (A - G) := by rw [← hTG, hT]; abel
  have hD : D - G = (2 / t) • (A - G) := by
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  have hu : ‖A - G‖ = r := by rw [← dist_eq_norm, dist_comm]; exact hG
  have hZn : ‖Z - A‖ = r := by rw [← dist_eq_norm]; exact hZ
  have hc : ⟪Z - D, A - G⟫ ≠ 0 := by
    intro hc
    have e : ⟪Z - A, A - G⟫ = (2 / t - 1) * r ^ 2 := by
      rw [show Z - A = (Z - D) + (D - G) - (A - G) by abel, inner_sub_left, inner_add_left, hc, hD,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
      ring
    have cs := real_inner_le_norm (Z - A) (A - G)
    rw [e, hZn, hu] at cs
    have h2 : 2 < 2 / t := by rw [lt_div_iff₀ ht0]; linarith
    have h3 : 0 < (2 / t - 1 - 1) * (r * r) := mul_pos (by linarith) (mul_pos hr hr)
    nlinarith [h3]
  refine ⟨D + (-⟪D - G, A - G⟫ / ⟪Z - D, A - G⟫) • (Z - D), mem_line_iff.2 ⟨_, rfl⟩, ?_⟩
  rw [hTG, real_inner_smul_right, show D + (-⟪D - G, A - G⟫ / ⟪Z - D, A - G⟫) • (Z - D) - G =
    (D - G) + (-⟪D - G, A - G⟫ / ⟪Z - D, A - G⟫) • (Z - D) by abel, inner_add_left, real_inner_smul_left,
    div_mul_cancel₀ _ hc]
  ring

theorem c25_equiv : c25 ↔ Blind.c25 := by
  have key : ∀ {A G T K : Pt}, midpoint ℝ G T = A → (⟪K - T, A - T⟫ = 0 ↔ ⟪K - T, T - G⟫ = 0) := by
    intro A G T K hm
    have hT : T = G + (2 : ℝ) • (A - G) := by rw [← mid_sub hm]; abel
    subst hT
    rw [show A - (G + (2 : ℝ) • (A - G)) = (-(1 / 2) : ℝ) • (G + (2 : ℝ) • (A - G) - G) by module,
      real_inner_smul_right]
    constructor <;> intro h
    · linarith
    · rw [h, mul_zero]
  constructor
  · intro h A G T D Z E H K r hP hK hKp
    obtain ⟨h1, h2, h3, h4, h5, -, -, h8, h9⟩ := p16_iff.1 hP
    exact h A G T D Z H K r h1 h2 h3 h4 h5 h8 h9 hK ((key h3).1 hKp)
  · intro h A G T D Z H K r h1 h2 h3 h4 h5 h8 h9 hK hKp
    obtain ⟨E, hE1, hE2⟩ := exists_E h1 h2 h3 h4 (touches_iff.1 h5).2.1
    exact h A G T D Z E H K r (p16_iff.2 ⟨h1, h2, h3, h4, h5, hE2, hE1, h8, h9⟩) hK ((key h3).2 hKp)

theorem c26_equiv : c26 ↔ Blind.c26 := by
  constructor
  · intro h A B G D E Z r hr hB hm hs ht hZ hp
    obtain ⟨hE, hDE, hi⟩ := ht
    have hBG : B ≠ G := by
      rintro rfl; rw [midpoint_self] at hm; subst hm; rw [dist_self] at hB; linarith
    exact h A B G D E Z hBG hm.symm hs (by rw [hE, hB])
      (by rw [real_inner_comm, inner_flip_right, hi, neg_zero]) hZ hp
  · intro h O B C D E Z hBC hO hs hE hi hZ hp
    have hBO : B ≠ O := by
      rw [hO]; intro h'; exact hBC ((midpoint_eq_left_iff (R := ℝ)).1 h'.symm)
    have hDE : D ≠ E := by
      rintro rfl
      obtain ⟨t, ht0, ht1, hC⟩ := Ha.sbtw_param hs
      have hBD : B ≠ D := hs.left_ne_right
      have e1 : D - O = (1 - t / 2) • (D - B) := by rw [hO, hC, midpoint_eq_smul_add, invOf_eq_inv]; module
      have e2 : B - O = (-(t / 2)) • (D - B) := by rw [hO, hC, midpoint_eq_smul_add, invOf_eq_inv]; module
      rw [dist_eq_norm, dist_eq_norm, e1, e2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith), abs_neg, abs_of_pos (by linarith)] at hE
      have hn : 0 < ‖D - B‖ := norm_pos_iff.2 (sub_ne_zero.2 hBD.symm)
      nlinarith
    exact h O B C D E Z (dist B O) (dist_pos.2 hBO) rfl hO.symm hs
      ⟨hE, hDE, by rw [real_inner_comm, inner_flip_left, hi, neg_zero]⟩ hZ hp

theorem c27_equiv : c27 ↔ Blind.c27 := by
  constructor
  · intro h o A B G D E r hr hA hB hG hD hAB hGA hGB hlt hDAB hss hE hp
    exact h o A B G D E hAB (by rw [hA, hB]) (by rw [hG, hB]) (by rw [hD, hB]) hss.symm hDAB hlt hE hp
  · intro h O A B C D E hAB hA hC hD hss hDAB hlt hE hp
    have hBO : B ≠ O := by
      rintro rfl; rw [dist_self, dist_eq_zero] at hA; exact hAB hA
    refine h O A B C D E (dist B O) (dist_pos.2 hBO) hA rfl hC hD hAB ?_ ?_ hlt hDAB hss.symm hE hp
    · rintro rfl; rw [dist_self] at hlt; linarith [dist_nonneg (x := C) (y := B)]
    · rintro rfl; exact hss.2.1 (right_mem_affineSpan_pair ℝ A C)

/-! ## Apollonius, *Cutting off of a ratio* -/

lemma line_through {P Q E : Pt} (hPQ : P ≠ Q) (hE : E ∈ line[ℝ, P, Q]) :
    ∃ B, (B = P ∨ B = Q) ∧ E ≠ B ∧ line[ℝ, E, B] = line[ℝ, P, Q] := by
  by_cases hEP : E = P
  · subst hEP; exact ⟨Q, Or.inr rfl, hPQ, rfl⟩
  · refine ⟨P, Or.inl rfl, hEP, le_antisymm (affineSpan_pair_le_of_mem_of_mem hE (left_mem_affineSpan_pair ℝ P Q))
      (affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ E P) ?_)⟩
    obtain ⟨t, rfl⟩ := mem_line_iff.1 hE
    have ht : t ≠ 0 := by rintro rfl; simp at hEP
    refine mem_line_iff.2 ⟨(t - 1) / t, ?_⟩
    rw [show P - (P + t • (Q - P)) = (-t) • (Q - P) by module, smul_smul,
      show (t - 1) / t * -t = -(t - 1) by field_simp]
    module

theorem c32_equiv : c32 ↔ Blind.c32 := by
  constructor
  · intro h E B Z Δ Θ S ρ hEB hZΔ hl hΘ1 hΘ2 hS hρ ⟨P, Q, P', Q', hP, hQ, hP', hQ', hne, hρe⟩
    subst hρe
    have hPQ : P ≠ Q := by rintro rfl; simp at hρ
    obtain ⟨K, Λ, hK, hΛ, hK1, hΛ2, -, -, hKΛ, hΘ, hr⟩ := h E B Z Δ E Z Θ P Q P' Q' hEB hZΔ hl
      (left_mem_affineSpan_pair ℝ E B) (left_mem_affineSpan_pair ℝ Z Δ) hΘ1 hΘ2 hPQ hne
    have hT : ∀ p ∈ ({E, B, Z, Δ, E, Z, Θ, P, Q, P', Q'} : Set Pt), Constructible S p := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | exact .base (hS (by simp))
    exact ⟨K, Λ, constr_trans hT hK, constr_trans hT hΛ, hK1, hΛ2, hKΛ, hΘ, hr⟩
  · intro h P₁ Q₁ P₂ Q₂ E Z Θ N₁ N₂ O₁ O₂ h1 h2 hl hE hZ hΘ1 hΘ2 hN hO
    obtain ⟨B, hB, hEB, hlB⟩ := line_through h1 hE
    obtain ⟨Δ, hΔ, hZΔ, hlΔ⟩ := line_through h2 hZ
    have hρ : 0 < dist N₁ N₂ / dist O₁ O₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hO)
    have hsub : ({E, B, Z, Δ, Θ} : Set Pt) ⊆ {P₁, Q₁, P₂, Q₂, E, Z, Θ, N₁, N₂, O₁, O₂} := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hB with rfl | rfl <;> rcases hΔ with rfl | rfl <;> tauto
    obtain ⟨K, Λ, hK, hΛ, hK1, hΛ2, hKΛ, hΘ, hr⟩ := h E B Z Δ Θ {P₁, Q₁, P₂, Q₂, E, Z, Θ, N₁, N₂, O₁, O₂} _
      hEB hZΔ (by rw [hlB, hlΔ]; exact hl) (by rw [hlB]; exact hΘ1) (by rw [hlΔ]; exact hΘ2) hsub hρ
      ⟨N₁, N₂, O₁, O₂, .base (by simp), .base (by simp), .base (by simp), .base (by simp), hO, rfl⟩
    refine ⟨K, Λ, hK, hΛ, by rw [← hlB]; exact hK1, by rw [← hlΔ]; exact hΛ2, ?_, ?_, hKΛ, hΘ, hr⟩
    · rintro rfl; rw [dist_self, zero_div] at hr; exact absurd hr hρ.ne
    · rintro rfl; rw [dist_self, div_zero] at hr; exact absurd hr hρ.ne

/-! Parallel setting: `ΓΔ` is the line through `Z` along `B - E`. -/

lemma par_of_set {E B Z : Pt} (h : Blind.ParSet E B Z) : Hb.Par E B Z (Z + (B - E)) :=
  ⟨affInd_iff.2 fun h0 => h.2 ((mem_line_det h.1).2 h0), 1, one_pos, by rw [one_smul]; abel⟩

lemma set_of_par {E B Z Δ : Pt} (h : Hb.Par E B Z Δ) :
    Blind.ParSet E B Z ∧ ∃ μ : ℝ, 0 < μ ∧ Δ - Z = μ • (B - E) := by
  have hd := affInd_iff.1 h.1
  have hEB : E ≠ B := by rintro rfl; apply hd; simp [det2]
  exact ⟨⟨hEB, fun hz => hd ((mem_line_det hEB).1 hz)⟩, h.2⟩

lemma isM_iff {E B Z Δ Θ M : Pt} {μ : ℝ} (hΔ : Δ - Z = μ • (B - E)) (hμ : 0 < μ) :
    Blind.IsM E B Z Θ M ↔ M ∈ line[ℝ, E, Θ] ∧ M ∈ line[ℝ, Z, Δ] := by
  unfold Blind.IsM
  rw [mem_line_iff (p := M) (a := Z), hΔ]
  constructor
  · rintro ⟨h1, c, hc⟩
    exact ⟨h1, c / μ, by rw [hc, smul_smul, div_mul_cancel₀ c hμ.ne']⟩
  · rintro ⟨h1, c, hc⟩
    exact ⟨h1, c * μ, by rw [hc, smul_smul]⟩

lemma loc1_iff {E B Z Δ Θ : Pt} {μ : ℝ} (hΔ : Δ - Z = μ • (B - E)) (hμ : 0 < μ) :
    Blind.Loc1 E B Z Θ ↔ Hb.InAng Z (Δ - Z) (Z - E) Θ := by
  unfold Blind.Loc1 Hb.InAng
  rw [hΔ]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨a / μ, b, div_pos ha hμ, hb, by rw [smul_smul, div_mul_cancel₀ a hμ.ne']⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    exact ⟨s * μ, t, mul_pos hs hμ, ht, by rw [smul_smul]⟩

lemma loc2_iff {E B Z Δ Θ : Pt} {μ : ℝ} (hP : Hb.Par E B Z Δ) (hΔ : Δ - Z = μ • (B - E)) (hμ : 0 < μ) :
    Blind.Loc2 E B Z Θ ↔ Hb.InAng E (B - E) (Z - E) Θ ∧ Hb.InAng Z (Δ - Z) (E - Z) Θ := by
  constructor
  · rintro ⟨a, b, ha, hb, hb1, rfl⟩
    refine ⟨⟨a, b, ha, hb, rfl⟩, a / μ, 1 - b, div_pos ha hμ, by linarith, ?_⟩
    rw [hΔ, smul_smul, div_mul_cancel₀ a hμ.ne']
    module
  · rintro ⟨h1, h2⟩
    obtain ⟨-, a, τ, -, -, -, ha, hτ, hτ1, hΘ⟩ := Hb.locus2 hP h1 h2
    exact ⟨a, τ, ha, hτ, hτ1, hΘ⟩

lemma cut_iff {E B Z Δ Θ K Λ d₁ d₂ : Pt} {μ σ τ : ℝ} (hΔ : Δ - Z = μ • (B - E)) (hμ : 0 < μ)
    (h₁ : d₁ = σ • (B - E)) (h₂ : d₂ = τ • (Δ - Z)) :
    Blind.cutP E B Z Θ σ τ K Λ ↔ Hb.Cut E d₁ Z d₂ Θ K Λ := by
  unfold Blind.cutP Hb.Cut Hb.Ray
  subst h₁ h₂
  rw [hΔ]
  constructor
  · rintro ⟨s, t, hs, ht, rfl, rfl, hΘ⟩
    refine ⟨⟨s, hs, by rw [smul_smul, mul_comm]⟩, ⟨t / μ, div_pos ht hμ, ?_⟩, hΘ⟩
    rw [smul_smul, smul_smul, show t / μ * τ * μ = τ * t by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hμ.ne']; ring]
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hΘ⟩
    exact ⟨x, y * μ, hx, mul_pos hy hμ, by rw [smul_smul, mul_comm], by module, hΘ⟩

lemma sol_iff {E B Z Δ Θ d₁ d₂ : Pt} {μ σ τ ρ : ℝ} (hΔ : Δ - Z = μ • (B - E)) (hμ : 0 < μ)
    (h₁ : d₁ = σ • (B - E)) (h₂ : d₂ = τ • (Δ - Z)) :
    Blind.solP E B Z Θ σ τ ρ ↔ Hb.Sol E d₁ Z d₂ Θ ρ := by
  unfold Blind.solP Hb.Sol
  simp only [cut_iff hΔ hμ h₁ h₂]

lemma dist_pos_of {E P u : Pt} {a : ℝ} (hP : P = E + a • u) (ha : a ≠ 0) (hu : u ≠ 0) : 0 < dist E P := by
  rw [hP, Hb.dist_add_smul]; exact mul_pos (abs_pos.2 ha) (norm_pos_iff.2 hu)

lemma cutP_pos {E B Z Θ K Λ : Pt} {σ τ : ℝ} (hEB : E ≠ B) (hσ : σ ≠ 0) (hτ : τ ≠ 0)
    (h : Blind.cutP E B Z Θ σ τ K Λ) : 0 < dist E K / dist Z Λ := by
  obtain ⟨s, t, hs, ht, hK, hΛ, -⟩ := h
  have hu : B - E ≠ 0 := sub_ne_zero.2 hEB.symm
  exact div_pos (dist_pos_of hK (mul_ne_zero hσ hs.ne') hu) (dist_pos_of hΛ (mul_ne_zero hτ ht.ne') hu)

lemma e1 (B E : Pt) : B - E = (1 : ℝ) • (B - E) := (one_smul ℝ _).symm
lemma e2 (B E : Pt) : E - B = (-1 : ℝ) • (B - E) := by rw [neg_one_smul, neg_sub]

theorem c34_equiv : c34 ↔ Blind.c34 := by
  constructor
  · intro h E B Z Θ M K Λ hP hL hM hc
    have hΔ : Z + (B - E) - Z = (1 : ℝ) • (B - E) := by rw [one_smul]; abel
    obtain ⟨hM1, hM2⟩ := (isM_iff hΔ one_pos).1 hM
    exact h E B Z (Z + (B - E)) Θ M _ (par_of_set hP) ((loc1_iff hΔ one_pos).1 hL) hM1 hM2
      (cutP_pos hP.1 one_ne_zero one_ne_zero hc) ⟨K, Λ, (cut_iff hΔ one_pos (e1 _ _) (e1 _ _)).1 hc, rfl⟩
  · intro h E B Z Δ Θ M r hP hA hM1 hM2 hr ⟨K, Λ, hc, hr'⟩
    obtain ⟨hPs, μ, hμ, hΔ⟩ := set_of_par hP
    rw [← hr']
    exact h E B Z Θ M K Λ hPs ((loc1_iff hΔ hμ).2 hA) ((isM_iff hΔ hμ).2 ⟨hM1, hM2⟩)
      ((cut_iff hΔ hμ (e1 _ _) (e1 _ _)).2 hc)

theorem c37_equiv : c37 ↔ Blind.c37 := by
  constructor
  · intro h E B Z Θ M K Λ hP hL hM hc
    have hΔ : Z + (B - E) - Z = (1 : ℝ) • (B - E) := by rw [one_smul]; abel
    obtain ⟨hM1, hM2⟩ := (isM_iff hΔ one_pos).1 hM
    exact h E B Z (Z + (B - E)) Θ M _ (par_of_set hP) ((loc1_iff hΔ one_pos).1 hL) hM1 hM2
      (cutP_pos hP.1 (by norm_num) (by norm_num) hc) ⟨K, Λ, (cut_iff hΔ one_pos (e2 _ _) (e2 _ _)).1 hc, rfl⟩
  · intro h E B Z Δ Θ M r hP hA hM1 hM2 hr ⟨K, Λ, hc, hr'⟩
    obtain ⟨hPs, μ, hμ, hΔ⟩ := set_of_par hP
    rw [← hr']
    exact h E B Z Θ M K Λ hPs ((loc1_iff hΔ hμ).2 hA) ((isM_iff hΔ hμ).2 ⟨hM1, hM2⟩)
      ((cut_iff hΔ hμ (e2 _ _) (e2 _ _)).2 hc)

theorem c38_equiv : c38 ↔ Blind.c38 := by
  constructor
  · intro h E B Z Θ M ρ hP hL hM hρ
    have hΔ : Z + (B - E) - Z = (1 : ℝ) • (B - E) := by rw [one_smul]; abel
    obtain ⟨hM1, hM2⟩ := (isM_iff hΔ one_pos).1 hM
    have h' := h E B Z (Z + (B - E)) Θ M ρ (par_of_set hP) ((loc1_iff hΔ one_pos).1 hL) hM1 hM2 hρ
    simp only [← sol_iff hΔ one_pos (e1 _ _) (e1 _ _), ← sol_iff hΔ one_pos (e2 _ _) (e1 _ _),
      ← sol_iff hΔ one_pos (e2 _ _) (e2 _ _)] at h'
    dsimp only
    tauto
  · intro h E B Z Δ Θ M r hP hA hM1 hM2 hr
    obtain ⟨hPs, μ, hμ, hΔ⟩ := set_of_par hP
    have h' := h E B Z Θ M r hPs ((loc1_iff hΔ hμ).2 hA) ((isM_iff hΔ hμ).2 ⟨hM1, hM2⟩) hr
    dsimp only at h'
    simp only [sol_iff hΔ hμ (e1 _ _) (e1 _ _), sol_iff hΔ hμ (e2 _ _) (e1 _ _),
      sol_iff hΔ hμ (e2 _ _) (e2 _ _)] at h'
    tauto

theorem c41_equiv : c41 ↔ Blind.c41 := by
  constructor
  · intro h E B Z Θ M K Λ hP hL hM hc
    have hΔ : Z + (B - E) - Z = (1 : ℝ) • (B - E) := by rw [one_smul]; abel
    obtain ⟨hM1, hM2⟩ := (isM_iff hΔ one_pos).1 hM
    obtain ⟨hA1, hA2⟩ := (loc2_iff (par_of_set hP) hΔ one_pos).1 hL
    exact h E B Z (Z + (B - E)) Θ M _ (par_of_set hP) hA1 hA2 hM1 hM2
      (cutP_pos hP.1 (by norm_num) one_ne_zero hc) ⟨K, Λ, (cut_iff hΔ one_pos (e2 _ _) (e1 _ _)).1 hc, rfl⟩
  · intro h E B Z Δ Θ M r hP hA1 hA2 hM1 hM2 hr ⟨K, Λ, hc, hr'⟩
    obtain ⟨hPs, μ, hμ, hΔ⟩ := set_of_par hP
    rw [← hr']
    exact h E B Z Θ M K Λ hPs ((loc2_iff hP hΔ hμ).2 ⟨hA1, hA2⟩) ((isM_iff hΔ hμ).2 ⟨hM1, hM2⟩)
      ((cut_iff hΔ hμ (e2 _ _) (e1 _ _)).2 hc)

theorem c43_equiv : c43 ↔ Blind.c43 := by
  constructor
  · intro h E B Z Θ M K Λ hP hL hM hc
    have hΔ : Z + (B - E) - Z = (1 : ℝ) • (B - E) := by rw [one_smul]; abel
    obtain ⟨hM1, hM2⟩ := (isM_iff hΔ one_pos).1 hM
    obtain ⟨hA1, hA2⟩ := (loc2_iff (par_of_set hP) hΔ one_pos).1 hL
    exact h E B Z (Z + (B - E)) Θ M _ (par_of_set hP) hA1 hA2 hM1 hM2
      (cutP_pos hP.1 one_ne_zero (by norm_num) hc) ⟨K, Λ, (cut_iff hΔ one_pos (e1 _ _) (e2 _ _)).1 hc, rfl⟩
  · intro h E B Z Δ Θ M r hP hA1 hA2 hM1 hM2 hr ⟨K, Λ, hc, hr'⟩
    obtain ⟨hPs, μ, hμ, hΔ⟩ := set_of_par hP
    rw [← hr']
    exact h E B Z Θ M K Λ hPs ((loc2_iff hP hΔ hμ).2 ⟨hA1, hA2⟩) ((isM_iff hΔ hμ).2 ⟨hM1, hM2⟩)
      ((cut_iff hΔ hμ (e1 _ _) (e2 _ _)).2 hc)

theorem c44_equiv : c44 ↔ Blind.c44 := by
  constructor
  · intro h E B Z Θ M ρ hP hL hM hρ
    have hΔ : Z + (B - E) - Z = (1 : ℝ) • (B - E) := by rw [one_smul]; abel
    obtain ⟨hM1, hM2⟩ := (isM_iff hΔ one_pos).1 hM
    obtain ⟨hA1, hA2⟩ := (loc2_iff (par_of_set hP) hΔ one_pos).1 hL
    have h' := h E B Z (Z + (B - E)) Θ M ρ (par_of_set hP) hA1 hA2 hM1 hM2 hρ
    simp only [← sol_iff hΔ one_pos (e1 _ _) (e1 _ _), ← sol_iff hΔ one_pos (e2 _ _) (e1 _ _),
      ← sol_iff hΔ one_pos (e1 _ _) (e2 _ _)] at h'
    dsimp only
    tauto
  · intro h E B Z Δ Θ M r hP hA1 hA2 hM1 hM2 hr
    obtain ⟨hPs, μ, hμ, hΔ⟩ := set_of_par hP
    have h' := h E B Z Θ M r hPs ((loc2_iff hP hΔ hμ).2 ⟨hA1, hA2⟩) ((isM_iff hΔ hμ).2 ⟨hM1, hM2⟩) hr
    dsimp only at h'
    simp only [sol_iff hΔ hμ (e1 _ _) (e1 _ _), sol_iff hΔ hμ (e2 _ _) (e1 _ _),
      sol_iff hΔ hμ (e1 _ _) (e2 _ _)] at h'
    tauto

/-! Meeting setting (Locus 3). -/

lemma meet_iff {E B Δ Z : Pt} :
    Blind.MeetSet E B Δ Z ↔ AffineIndependent ℝ ![E, B, Δ] ∧ Hb.InAng E (B - E) (Δ - E) Z := by
  unfold Blind.MeetSet Hb.InAng
  rw [affInd_iff]
  constructor
  · rintro ⟨hEB, -, hΔ, hZ⟩
    exact ⟨fun h0 => hΔ ((mem_line_det hEB).2 h0), hZ⟩
  · rintro ⟨hd, hZ⟩
    have hEB : E ≠ B := by rintro rfl; apply hd; simp [det2]
    have hΔ : Δ ∉ line[ℝ, E, B] := fun h => hd ((mem_line_det hEB).1 h)
    exact ⟨hEB, by rintro rfl; exact hΔ (left_mem_affineSpan_pair ℝ _ B), hΔ, hZ⟩

lemma meet_Z {E B Δ Z : Pt} (h : Blind.MeetSet E B Δ Z) : Z ∉ line[ℝ, E, B] := by
  obtain ⟨hEB, -, hΔ, p, q, hp, hq, hZ⟩ := h
  intro hz
  have h0 := (mem_line_det hEB).1 hz
  have hd : det2 (B - E) (Δ - E) ≠ 0 := fun h0 => hΔ ((mem_line_det hEB).2 h0)
  have e : det2 (B - E) (Z - E) = q * det2 (B - E) (Δ - E) := by
    rw [hZ]; simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e] at h0
  exact mul_ne_zero hq.ne' hd h0

lemma isK_iff {E B Δ Z K : Pt} (h : Blind.MeetSet E B Δ Z) :
    Blind.IsK E B Δ Z K ↔ K ∈ line[ℝ, E, B] ∧ line[ℝ, Z, K] ∥ line[ℝ, E, Δ] := by
  unfold Blind.IsK
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair,
    Submodule.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨hK, c, hc⟩
    refine ⟨hK, ?_⟩
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [zero_smul, add_zero] at hc; exact meet_Z h (hc ▸ hK)
    refine ⟨Units.mk0 (-c)⁻¹ (by simpa using hc0), ?_⟩
    rw [Units.smul_def, Units.val_mk0, vsub_eq_sub, vsub_eq_sub, hc,
      show K + c • (Δ - E) - K = (-c) • (E - Δ) by module, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hc0),
      one_smul]
  · rintro ⟨hK, z, hz⟩
    rw [Units.smul_def, vsub_eq_sub, vsub_eq_sub] at hz
    have h2 : Z - K = (z : ℝ)⁻¹ • (E - Δ) := by rw [← hz, smul_smul, inv_mul_cancel₀ z.ne_zero, one_smul]
    exact ⟨hK, -(z : ℝ)⁻¹, by
      rw [← sub_eq_zero, show Z - (K + -(z : ℝ)⁻¹ • (Δ - E)) = (Z - K) - (z : ℝ)⁻¹ • (E - Δ) by module, h2,
        sub_self]⟩

lemma cut3_iff {E B Δ Z P Q d₁ d₂ : Pt} {σ τ : ℝ} (h₁ : d₁ = σ • (B - E)) (h₂ : d₂ = τ • (Δ - E)) :
    Blind.cut3 E B Δ Z σ τ P Q ↔ Hb.Cut E d₁ E d₂ Z P Q := by
  unfold Blind.cut3 Hb.Cut Hb.Ray
  subst h₁ h₂
  constructor
  · rintro ⟨s, t, hs, ht, rfl, rfl, hZ⟩
    exact ⟨⟨s, hs, by rw [smul_smul, mul_comm]⟩, ⟨t, ht, by rw [smul_smul, mul_comm]⟩, hZ⟩
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hZ⟩
    exact ⟨x, y, hx, hy, by rw [smul_smul, mul_comm], by rw [smul_smul, mul_comm], hZ⟩

lemma sol3_iff {E B Δ Z d₁ d₂ : Pt} {σ τ ρ : ℝ} (h₁ : d₁ = σ • (B - E)) (h₂ : d₂ = τ • (Δ - E)) :
    Blind.sol3 E B Δ Z σ τ ρ ↔ Hb.Sol3 E d₁ d₂ Z ρ := by
  unfold Blind.sol3 Hb.Sol3
  simp only [cut3_iff h₁ h₂]

lemma cut3_pos {E B Δ Z P Q : Pt} {σ τ : ℝ} (h : Blind.MeetSet E B Δ Z) (hσ : σ ≠ 0) (hτ : τ ≠ 0)
    (hc : Blind.cut3 E B Δ Z σ τ P Q) : 0 < dist E Q / dist E P := by
  obtain ⟨hEB, hEΔ, -⟩ := h
  obtain ⟨s, t, hs, ht, hP, hQ, -⟩ := hc
  exact div_pos (dist_pos_of hQ (mul_ne_zero hτ ht.ne') (sub_ne_zero.2 hEΔ.symm))
    (dist_pos_of hP (mul_ne_zero hσ hs.ne') (sub_ne_zero.2 hEB.symm))

lemma e3 (Δ E : Pt) : Δ - E = (1 : ℝ) • (Δ - E) := (one_smul ℝ _).symm
lemma e4 (Δ E : Pt) : E - Δ = (-1 : ℝ) • (Δ - E) := by rw [neg_one_smul, neg_sub]

theorem c46_equiv : c46 ↔ Blind.c46 := by
  constructor
  · intro h E B Δ Z K P Q hm hK hc
    obtain ⟨hai, hA⟩ := meet_iff.1 hm
    obtain ⟨hK1, hK2⟩ := (isK_iff hm).1 hK
    exact h E B Δ Z K _ hai hA hK1 hK2 (cut3_pos hm (by norm_num) one_ne_zero hc)
      ⟨P, Q, (cut3_iff (e2 _ _) (e3 _ _)).1 hc, rfl⟩
  · intro h E B Δ Z K r hai hA hK1 hK2 hr ⟨P, Q, hc, hr'⟩
    have hm := meet_iff.2 ⟨hai, hA⟩
    rw [← hr']
    exact h E B Δ Z K P Q hm ((isK_iff hm).2 ⟨hK1, hK2⟩) ((cut3_iff (e2 _ _) (e3 _ _)).2 hc)

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · intro h E B Δ Z K P Q hm hK hc
    obtain ⟨hai, hA⟩ := meet_iff.1 hm
    obtain ⟨hK1, hK2⟩ := (isK_iff hm).1 hK
    exact h E B Δ Z K _ hai hA hK1 hK2 (cut3_pos hm one_ne_zero (by norm_num) hc)
      ⟨P, Q, (cut3_iff (e1 _ _) (e4 _ _)).1 hc, rfl⟩
  · intro h E B Δ Z K r hai hA hK1 hK2 hr ⟨P, Q, hc, hr'⟩
    have hm := meet_iff.2 ⟨hai, hA⟩
    rw [← hr']
    exact h E B Δ Z K P Q hm ((isK_iff hm).2 ⟨hK1, hK2⟩) ((cut3_iff (e1 _ _) (e4 _ _)).2 hc)

theorem c50_equiv : c50 ↔ Blind.c50 := by
  constructor
  · intro h E B Δ Z K ρ hm hK hρ
    obtain ⟨hai, hA⟩ := meet_iff.1 hm
    obtain ⟨hK1, hK2⟩ := (isK_iff hm).1 hK
    have h' := h E B Δ Z K ρ hai hA hK1 hK2 hρ
    simp only [← sol3_iff (e2 _ _) (e3 _ _), ← sol3_iff (e1 _ _) (e4 _ _), ← sol3_iff (e1 _ _) (e3 _ _)] at h'
    dsimp only
    tauto
  · intro h E B Δ Z K r hai hA hK1 hK2 hr
    have hm := meet_iff.2 ⟨hai, hA⟩
    have h' := h E B Δ Z K r hm ((isK_iff hm).2 ⟨hK1, hK2⟩) hr
    dsimp only at h'
    simp only [sol3_iff (e2 _ _) (e3 _ _), sol3_iff (e1 _ _) (e4 _ _), sol3_iff (e1 _ _) (e3 _ _)] at h'
    tauto

/-! Constructions with a given ratio: existence (constructible), uniqueness, order of the ratios. -/

lemma constr_delta {S : Set Pt} {E B Z : Pt} (hE : Constructible S E) (hB : Constructible S B)
    (hZ : Constructible S Z) : Constructible S (Z + (B - E)) := by
  have := C_reflect hE (C_mid hB hZ)
  convert this using 1; module

theorem c35_equiv : c35 ↔ Blind.c35 := by
  constructor
  · intro h E B Z Θ S ρ hP hL hS hρ ⟨N₁, N₂, O₁, O₂, hN₁, hN₂, hO₁, hO₂, hO, hρe⟩
    subst hρe
    have hN : N₁ ≠ N₂ := by rintro rfl; simp at hρ
    obtain ⟨Δ, hΔd⟩ : ∃ Δ, Δ = Z + (B - E) := ⟨_, rfl⟩
    have hΔ : Δ - Z = (1 : ℝ) • (B - E) := by rw [hΔd, one_smul]; abel
    have hcΔ : Constructible S Δ := by
      rw [hΔd]; exact constr_delta (.base (hS (by simp))) (.base (hS (by simp))) (.base (hS (by simp)))
    have hP' : Hb.Par E B Z Δ := hΔd ▸ par_of_set hP
    obtain ⟨⟨K, Λ, hK, hΛ, hc, hr, hu⟩, hn⟩ := h E B Z Δ Θ N₁ N₂ O₁ O₂ hP' ((loc1_iff hΔ one_pos).1 hL) hN hO
    have hT : ∀ p ∈ ({E, B, Z, Δ, Θ, N₁, N₂, O₁, O₂} : Set Pt), Constructible S p := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | exact .base (hS (by simp))
    have cI := fun {K Λ : Pt} => cut_iff (Θ := Θ) (K := K) (Λ := Λ) hΔ one_pos (e2 B E) (e1 Δ Z)
    refine ⟨fun M _ _ => ⟨K, Λ, cI.2 hc, hr, constr_trans hT hK, constr_trans hT hΛ⟩, ?_, ?_⟩
    · intro K₁ Λ₁ K₂ Λ₂ c1 r1 c2 r2
      obtain ⟨a1, b1⟩ := hu K₁ Λ₁ (cI.1 c1) r1
      obtain ⟨a2, b2⟩ := hu K₂ Λ₂ (cI.1 c2) r2
      exact ⟨a1.trans a2.symm, b1.trans b2.symm⟩
    · intro K₁ Λ₁ K₂ Λ₂ c1 c2 hlt
      exact hn K₁ Λ₁ K₂ Λ₂ (cI.1 c1) (cI.1 c2) hlt
  · intro h E B Z Δ Θ N₁ N₂ O₁ O₂ hP hA hN hO
    obtain ⟨hPs, μ, hμ, hΔ⟩ := set_of_par hP
    have hL := (loc1_iff hΔ hμ).2 hA
    have cI := fun {K Λ : Pt} => cut_iff (Θ := Θ) (K := K) (Λ := Λ) hΔ hμ (e2 B E) (e1 Δ Z)
    obtain ⟨hex, hu, hn⟩ := h E B Z Θ {E, B, Z, Δ, Θ, N₁, N₂, O₁, O₂} _ hPs hL
      (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto)
      (div_pos (dist_pos.2 hN) (dist_pos.2 hO))
      ⟨N₁, N₂, O₁, O₂, .base (by simp), .base (by simp), .base (by simp), .base (by simp), hO, rfl⟩
    obtain ⟨a, b, ha, hb, hΘ⟩ := hL
    have hb1 : (1 + b) ≠ 0 := by linarith
    obtain ⟨K, Λ, hc, hr, hK, hΛ⟩ := hex (Z + (a / (1 + b)) • (B - E))
      ⟨mem_line_iff.2 ⟨1 / (1 + b), by rw [hΘ]; match_scalars <;> field_simp <;> ring⟩, _, rfl⟩ trivial
    refine ⟨⟨K, Λ, hK, hΛ, cI.1 hc, hr, fun K' Λ' hc' hr' => ?_⟩, fun K₁ Λ₁ K₂ Λ₂ c1 c2 hlt =>
      hn K₁ Λ₁ K₂ Λ₂ (cI.2 c1) (cI.2 c2) hlt⟩
    obtain ⟨h1, h2⟩ := hu K Λ K' Λ' hc hr (cI.2 hc') hr'
    exact ⟨h1.symm, h2.symm⟩

theorem c39_equiv : c39 ↔ Blind.c39 := by
  constructor
  · intro h E B Z Θ S ρ hP hL hS hρ ⟨N₁, N₂, O₁, O₂, hN₁, hN₂, hO₁, hO₂, hO, hρe⟩
    subst hρe
    have hN : N₁ ≠ N₂ := by rintro rfl; simp at hρ
    obtain ⟨Δ, hΔd⟩ : ∃ Δ, Δ = Z + (B - E) := ⟨_, rfl⟩
    have hΔ : Δ - Z = (1 : ℝ) • (B - E) := by rw [hΔd, one_smul]; abel
    have hcΔ : Constructible S Δ := by
      rw [hΔd]; exact constr_delta (.base (hS (by simp))) (.base (hS (by simp))) (.base (hS (by simp)))
    have hP' : Hb.Par E B Z Δ := hΔd ▸ par_of_set hP
    obtain ⟨hA1, hA2⟩ := (loc2_iff hP' hΔ one_pos).1 hL
    obtain ⟨⟨K, Λ, hK, hΛ, hc, hr, hu⟩, hn⟩ := h E B Z Δ Θ N₁ N₂ O₁ O₂ hP' hA1 hA2 hN hO
    have hT : ∀ p ∈ ({E, B, Z, Δ, Θ, N₁, N₂, O₁, O₂} : Set Pt), Constructible S p := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | exact .base (hS (by simp))
    have cI := fun {K Λ : Pt} => cut_iff (Θ := Θ) (K := K) (Λ := Λ) hΔ one_pos (e1 B E) (e1 Δ Z)
    refine ⟨fun M _ _ => ⟨K, Λ, cI.2 hc, hr, constr_trans hT hK, constr_trans hT hΛ⟩, ?_, ?_⟩
    · intro K₁ Λ₁ K₂ Λ₂ c1 r1 c2 r2
      obtain ⟨a1, b1⟩ := hu K₁ Λ₁ (cI.1 c1) r1
      obtain ⟨a2, b2⟩ := hu K₂ Λ₂ (cI.1 c2) r2
      exact ⟨a1.trans a2.symm, b1.trans b2.symm⟩
    · intro K₁ Λ₁ K₂ Λ₂ c1 c2 hlt
      exact hn K₁ Λ₁ K₂ Λ₂ (cI.1 c1) (cI.1 c2) hlt
  · intro h E B Z Δ Θ N₁ N₂ O₁ O₂ hP hA1 hA2 hN hO
    obtain ⟨hPs, μ, hμ, hΔ⟩ := set_of_par hP
    have hL := (loc2_iff hP hΔ hμ).2 ⟨hA1, hA2⟩
    have cI := fun {K Λ : Pt} => cut_iff (Θ := Θ) (K := K) (Λ := Λ) hΔ hμ (e1 B E) (e1 Δ Z)
    obtain ⟨hex, hu, hn⟩ := h E B Z Θ {E, B, Z, Δ, Θ, N₁, N₂, O₁, O₂} _ hPs hL
      (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto)
      (div_pos (dist_pos.2 hN) (dist_pos.2 hO))
      ⟨N₁, N₂, O₁, O₂, .base (by simp), .base (by simp), .base (by simp), .base (by simp), hO, rfl⟩
    obtain ⟨a, b, ha, hb, -, hΘ⟩ := hL
    have hb1 : b ≠ 0 := hb.ne'
    obtain ⟨K, Λ, hc, hr, hK, hΛ⟩ := hex (Z + (a / b) • (B - E))
      ⟨mem_line_iff.2 ⟨1 / b, by rw [hΘ]; match_scalars <;> field_simp <;> ring⟩, _, rfl⟩ trivial
    refine ⟨⟨K, Λ, hK, hΛ, cI.1 hc, hr, fun K' Λ' hc' hr' => ?_⟩, fun K₁ Λ₁ K₂ Λ₂ c1 c2 hlt =>
      hn K₁ Λ₁ K₂ Λ₂ (cI.2 c1) (cI.2 c2) hlt⟩
    obtain ⟨h1, h2⟩ := hu K Λ K' Λ' hc hr (cI.2 hc') hr'
    exact ⟨h1.symm, h2.symm⟩

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · intro h E B Δ Z S ρ hm hS hρ ⟨N₁, N₂, O₁, O₂, hN₁, hN₂, hO₁, hO₂, hO, hρe⟩
    subst hρe
    have hN : N₁ ≠ N₂ := by rintro rfl; simp at hρ
    obtain ⟨hai, hA⟩ := meet_iff.1 hm
    obtain ⟨⟨K, H, hK, hH, hc, hr, hu⟩, hn⟩ := h E B Δ Z N₁ N₂ O₁ O₂ hai hA hN hO
    have hT : ∀ p ∈ ({E, B, Δ, Z, N₁, N₂, O₁, O₂} : Set Pt), Constructible S p := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | exact .base (hS (by simp))
    have cI := fun {P Q : Pt} => cut3_iff (Z := Z) (P := P) (Q := Q) (e1 B E) (e3 Δ E)
    refine ⟨fun _ _ _ => ⟨K, H, cI.2 hc, hr, constr_trans hT hK, constr_trans hT hH⟩, ?_, ?_⟩
    · intro K₁ Λ₁ K₂ Λ₂ c1 r1 c2 r2
      obtain ⟨a1, b1⟩ := hu K₁ Λ₁ (cI.1 c1) r1
      obtain ⟨a2, b2⟩ := hu K₂ Λ₂ (cI.1 c2) r2
      exact ⟨a1.trans a2.symm, b1.trans b2.symm⟩
    · intro K₁ Λ₁ K₂ Λ₂ c1 c2 hlt
      exact hn K₁ Λ₁ K₂ Λ₂ (cI.1 c1) (cI.1 c2) hlt
  · intro h E B Δ Z N₁ N₂ O₁ O₂ hai hA hN hO
    have hm := meet_iff.2 ⟨hai, hA⟩
    have cI := fun {P Q : Pt} => cut3_iff (Z := Z) (P := P) (Q := Q) (e1 B E) (e3 Δ E)
    obtain ⟨hex, hu, hn⟩ := h E B Δ Z {E, B, Δ, Z, N₁, N₂, O₁, O₂} _ hm
      (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto)
      (div_pos (dist_pos.2 hN) (dist_pos.2 hO))
      ⟨N₁, N₂, O₁, O₂, .base (by simp), .base (by simp), .base (by simp), .base (by simp), hO, rfl⟩
    obtain ⟨p, q, -, -, hZ⟩ := hA
    obtain ⟨K, H, hc, hr, hK, hH⟩ := hex (E + p • (B - E)) ⟨mem_line_iff.2 ⟨p, rfl⟩, q, hZ⟩ trivial
    refine ⟨⟨K, H, hK, hH, cI.1 hc, hr, fun K' H' hc' hr' => ?_⟩, fun K₁ Λ₁ K₂ Λ₂ c1 c2 hlt =>
      hn K₁ Λ₁ K₂ Λ₂ (cI.2 c1) (cI.2 c2) hlt⟩
    obtain ⟨h1, h2⟩ := hu K H K' H' hc hr (cI.2 hc') hr'
    exact ⟨h1.symm, h2.symm⟩

/-! ## Settled mismatches (fix pass) -/

theorem c10_equiv : c10 ↔ Blind.c10 := by
  constructor
  · rintro h n c r T hn ⟨h1, h2, h3⟩ hcp hT i hi
    exact h n c r T hn h1 h2 h3 hcp (fun j hj => tang_iff.1 (hT j hj)) i hi
  · intro h n O r T hn h1 h2 h3 hcp hT i hi
    exact h n O r T hn ⟨h1, h2, h3⟩ hcp (fun j hj => tang_iff.2 (hT j hj)) i hi

theorem c12_equiv : c12 ↔ Blind.c12 := by
  constructor
  · rintro h n c r T hn ⟨h1, h2, h3⟩ hcp hT
    exact h n c r T hn h1 h2 h3 hcp (fun j hj => tang_iff.1 (hT j hj))
  · intro h n O r T hn h1 h2 h3 hcp F hT
    exact h n O r T hn ⟨h1, h2, h3⟩ hcp (fun j hj => tang_iff.2 (hT j hj))

theorem c13_equiv : c13 ↔ Blind.c13 := by
  constructor
  · intro h n A u r T hn hu hr hne hcp hT i hi
    exact h n A u r T hn hu hr hne hcp (fun j hj => tang_iff.1 (hT j hj)) i hi
  · intro h n A u r T hn hu hr hne hcp hT i hi
    exact h n A u r T hn hu hr hne hcp (fun j hj => tang_iff.2 (hT j hj)) i hi

lemma c15_ext {D A B : Pt} {x s : ℝ} (h : Sbtw ℝ D A B) (h1 : dist D A = x) (h2 : dist A B = s) :
    D = A + (x / s) • (A - B) := by
  obtain ⟨t, ht0, ht1, hA⟩ := Ha.sbtw_param h
  have hDB : D ≠ B := h.left_ne_right
  have hN : 0 < ‖B - D‖ := norm_pos_iff.2 (sub_ne_zero.2 hDB.symm)
  rw [hA, dist_comm, Ha.dl0, abs_of_pos ht0] at h1
  rw [hA, Ha.dl1, abs_of_neg (by linarith)] at h2
  subst h1 h2 hA
  have ht : t - 1 ≠ 0 := by intro h0; linarith
  have hk : t * ‖B - D‖ / (-(t - 1) * ‖B - D‖) * (t - 1) = -t := by
    field_simp
  rw [show D + t • (B - D) - B = (t - 1) • (B - D) by module, smul_smul, hk]
  module

lemma c15_sbtw {a w P Q R : Pt} (hw : w ≠ 0) {x y z : ℝ} (hP : P = a + x • w) (hQ : Q = a + y • w)
    (hR : R = a + z • w) (hxy : x < y) (hyz : y < z) : Sbtw ℝ P Q R := by
  subst hP hQ hR
  have hzx : z - x ≠ 0 := by intro h0; linarith
  rw [sbtw_iff_mem_image_Ioo_and_ne]
  refine ⟨⟨(y - x) / (z - x), ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩,
    ?_⟩, ?_⟩
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      show a + z • w - (a + x • w) = (z - x) • w by module, smul_smul, div_mul_cancel₀ _ hzx]
    module
  · intro h
    have h2 : (z - x) • w = (a + z • w) - (a + x • w) := by module
    rw [← h, sub_self] at h2
    exact hw ((smul_eq_zero.1 h2).resolve_left hzx)

theorem c15_equiv : c15 ↔ Blind.c15 := by
  constructor
  · intro h a b H Z X ra rb ha hb hab D E hH hZ hX1 hX2
    have hs : 0 < ra + rb := by linarith
    have hn : ‖b - a‖ = ra + rb := by rw [← hab, dist_eq_norm']
    have hw : b - a ≠ 0 := by intro h0; rw [h0, norm_zero] at hn; linarith
    have hD : D = a + (-(ra / (ra + rb))) • (b - a) := by
      rw [show D = a + (ra / (ra + rb)) • (a - b) from rfl]; module
    have hE : E = a + (1 + rb / (ra + rb)) • (b - a) := by
      rw [show E = b + (rb / (ra + rb)) • (b - a) from rfl]; module
    have hk : 0 < ra / (ra + rb) := div_pos ha hs
    have hk' : 0 < rb / (ra + rb) := div_pos hb hs
    refine h a b (a + (ra / (ra + rb)) • (b - a)) D E H Z ra rb ha hb hab ?_ ?_ ?_ ?_ ?_ ?_
      (tang_iff.1 hH) (tang_iff.1 hZ) ⟨X, hX1, hX2⟩
    · rw [Ha.dl0, hn, abs_of_pos hk]; field_simp
    · rw [Ha.dl1, hn, show ra / (ra + rb) - 1 = -(rb / (ra + rb)) by field_simp; ring, abs_neg,
        abs_of_pos hk']
      field_simp
    · exact c15_sbtw (y := 0) (z := 1) hw hD (by simp) (by module) (by linarith) (by norm_num)
    · rw [hD, Ha.dl0, hn, abs_neg, abs_of_pos hk]; field_simp
    · exact c15_sbtw (x := 0) (y := 1) hw (by simp) (by module) hE (by norm_num) (by linarith)
    · rw [hE, Ha.dl1, hn, show 1 + rb / (ra + rb) - 1 = rb / (ra + rb) by ring, abs_of_pos hk']
      field_simp
  · rintro h A B G D E H Z rA rB hA hB hAB - - hD hDA hE hEB hT1 hT2 ⟨X, hX1, hX2⟩
    have eD := c15_ext hD hDA hAB
    have eE := c15_ext hE.symm hEB (by rw [dist_comm, hAB])
    subst eD eE
    exact h A B H Z X rA rB hA hB hAB (tang_iff.2 hT1) (tang_iff.2 hT2) hX1 hX2

end OldestOpen.Fidelity.r4u01
