import OldestOpen.Listed.r3u33a
import OldestOpen.Listed.r3u33b
import OldestOpen.Fidelity.r3u33Blind

/-! # Unit r3u33: main statements against blind statements -/

namespace OldestOpen.Listed.r3u33.Fidelity

open EuclideanGeometry OldestOpen.Euclid

lemma part_iff {C A D : Pt} {x : ℝ} (hCA : C ≠ A) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (Wbtw ℝ C D A ∧ dist C D = dist C A * x) ↔ D = AffineMap.lineMap C A x := by
  constructor
  · rintro ⟨⟨t, ⟨ht0, _⟩, rfl⟩, hd⟩
    rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht0] at hd
    have h2 : (t - x) * dist C A = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · rw [show t = x by linarith]
    · exact absurd (dist_eq_zero.1 h) hCA
  · rintro rfl
    exact ⟨⟨x, ⟨hx0, hx1⟩, rfl⟩, by
      rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hx0, mul_comm]⟩

lemma ext_iff_part {C A D : Pt} {x : ℝ} (hCA : C ≠ A) (hx : 0 < x) :
    (Sbtw ℝ A C D ∧ dist C D = dist C A * x) ↔ D = AffineMap.lineMap C A (-x) := by
  have hpos : 0 < dist C A := dist_pos.2 hCA
  constructor
  · rintro ⟨⟨⟨t, ⟨ht0, ht1⟩, hC⟩, hCA', hCD⟩, hd⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hC
    have ht0' : t ≠ 0 := by rintro rfl; apply hCA'; rw [← hC]; simp
    have ht1' : t ≠ 1 := by rintro rfl; apply hCD; rw [← hC]; simp
    have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
    -- D = C + s • (C - A) with s = (1 - t) / t
    have hD : D = C + ((1 - t) / t) • (C - A) := by
      rw [← hC]
      have : D = A + (D - A) := by abel
      ext i
      have hi := congrArg (· i) this
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi ⊢
      field_simp
      ring
    have hs : 0 ≤ (1 - t) / t := div_nonneg (by linarith) htp.le
    have hdist : dist C D = (1 - t) / t * dist C A := by
      rw [hD, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs, dist_eq_norm, ← norm_neg, neg_sub]
    have hsx : (1 - t) / t = x := by
      have h2 : ((1 - t) / t - x) * dist C A = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h | h
      · linarith
      · linarith
    rw [hD, hsx, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, neg_smul, ← smul_neg, neg_sub,
      add_comm]
  · rintro rfl
    have hval : AffineMap.lineMap C A (-x) = C + x • (C - A) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, neg_smul, ← smul_neg, neg_sub, add_comm]
    refine ⟨⟨⟨1 / (1 + x), ⟨by positivity, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · rw [hval, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      ring
    · exact hCA
    · rw [hval]; intro h
      have : x • (C - A) = 0 := by
        have := congrArg (· - C) h; simpa using this.symm
      rcases smul_eq_zero.1 this with h1 | h1
      · linarith
      · exact hCA (sub_eq_zero.1 h1)
    · rw [hval, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hx, dist_eq_norm, mul_comm]

theorem c27_equiv : OldestOpen.Listed.r3u33.c27 ↔ OldestOpen.Listed.r3u33.Blind.c27 := by
  constructor
  · intro h A D G E hc hs hr
    have hai := affineIndependent_iff_not_collinear_set.2 hc
    refine ⟨(h ∅ A D G E hai hs hr).1, fun S cA cD cG => ?_⟩
    obtain ⟨P, Q, R, T, h1, h2, h3, h4, h5, h6, h7⟩ := (h S A D G E hai hs hr).2 cA cD cG
    exact ⟨P, Q, R, T, h1, h2, h3, h4, dist_pos.1 h5, dist_pos.1 h6, h7⟩
  · intro h S A D G E hai hs hr
    have hc := affineIndependent_iff_not_collinear_set.1 hai
    refine ⟨(h A D G E hc hs hr).1, fun cA cD cG => ?_⟩
    obtain ⟨P, Q, R, T, h1, h2, h3, h4, h5, h6, h7⟩ := (h A D G E hc hs hr).2 S cA cD cG
    exact ⟨P, Q, R, T, h1, h2, h3, h4, dist_pos.2 h5, dist_pos.2 h6, h7⟩

theorem c29_equiv : OldestOpen.Listed.r3u33.c29 ↔ OldestOpen.Listed.r3u33.Blind.c29 := by
  unfold OldestOpen.Listed.r3u33.c29 OldestOpen.Listed.r3u33.Blind.c29
  simp only [affineIndependent_iff_not_collinear_set]

theorem c30_equiv : OldestOpen.Listed.r3u33.c30 ↔ OldestOpen.Listed.r3u33.Blind.c30 := by
  unfold OldestOpen.Listed.r3u33.c30 OldestOpen.Listed.r3u33.Blind.c30
  simp only [affineIndependent_iff_not_collinear_set]

theorem c34_equiv : OldestOpen.Listed.r3u33.c34 ↔ OldestOpen.Listed.r3u33.Blind.c34 := by
  constructor
  · intro h A B C D E Z _ hCD hpar _ hE hZ hperp
    have hdir := (AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq).1 hpar
    rw [vectorSpan_pair, vectorSpan_pair] at hdir
    have hBA : A -ᵥ B ∈ Submodule.span ℝ {C -ᵥ D} := by
      rw [← hdir]; exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hBA
    rw [vsub_eq_sub, vsub_eq_sub] at hc
    refine ⟨?_, fun P hP Q hQ => ?_⟩
    · have : B - A = c • (D - C) := by
        rw [← neg_sub A B, ← hc, ← smul_neg, neg_sub]
      rw [this, inner_smul_right, hperp, mul_zero]
    · have hP' : P -ᵥ Z ∈ Submodule.span ℝ {C -ᵥ D} := by
        rw [← hdir, ← vectorSpan_pair, ← direction_affineSpan]
        exact AffineSubspace.vsub_mem_direction hP hZ
      have hQ' : Q -ᵥ E ∈ Submodule.span ℝ {C -ᵥ D} := by
        rw [← vectorSpan_pair, ← direction_affineSpan]
        exact AffineSubspace.vsub_mem_direction hQ hE
      obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 hP'
      obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 hQ'
      rw [vsub_eq_sub, vsub_eq_sub] at hx hy
      have hd : D - C ≠ 0 := by
        intro h0; exact hCD (sub_eq_zero.1 h0).symm
      have key := h E Z (D - C) hd hperp (-x) (-y)
      have eQ : E + (-x) • (D - C) = Q := by
        rw [neg_smul, ← smul_neg, neg_sub, hx]; abel
      have eP : Z + (-y) • (D - C) = P := by
        rw [neg_smul, ← smul_neg, neg_sub, hy]; abel
      rw [eQ, eP] at key
      rwa [dist_comm Q P] at key
  · intro h E Z d hd hperp x y
    by_cases hEZ : E = Z
    · rw [hEZ, dist_self]; exact dist_nonneg
    have hpar : (line[ℝ, Z, Z + d]).Parallel (line[ℝ, E, E + d]) := by
      rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair]
      simp [vsub_eq_sub]
    have hne : line[ℝ, Z, Z + d] ≠ line[ℝ, E, E + d] := by
      intro heq
      have hEm : E ∈ line[ℝ, Z, Z + d] := by rw [heq]; exact left_mem_affineSpan_pair ℝ _ _
      have hdir : E -ᵥ Z ∈ Submodule.span ℝ {Z -ᵥ (Z + d)} := by
        rw [← vectorSpan_pair, ← direction_affineSpan]
        exact AffineSubspace.vsub_mem_direction hEm (left_mem_affineSpan_pair ℝ _ _)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hdir
      rw [vsub_eq_sub, vsub_eq_sub, sub_add_cancel_left] at hc
      have h1 : Z - E = c • d := by rw [← neg_sub, ← hc, smul_neg, neg_neg]
      rw [h1, inner_smul_left] at hperp
      have hdd : inner ℝ d d ≠ 0 := inner_self_ne_zero.2 hd
      have hc0 : c = 0 := by
        rcases (by simpa using hperp : c = 0 ∨ d = 0) with h0 | h0
        · exact h0
        · exact absurd h0 hd
      apply hEZ
      have : Z - E = 0 := by rw [h1, hc0, zero_smul]
      exact (sub_eq_zero.1 this).symm
    have mem : ∀ (P v : Pt) (s : ℝ), P + s • v ∈ line[ℝ, P, P + v] := by
      intro P v s
      have : P + s • v = AffineMap.lineMap P (P + v) s := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, add_comm]
      rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have hZd : Z ≠ Z + d := by
      intro h0; have h1 := congrArg (· - Z) h0; simp at h1; exact hd h1.symm
    have hEd : E ≠ E + d := by
      intro h0; have h1 := congrArg (· - E) h0; simp at h1; exact hd h1.symm
    have := (h Z (Z + d) E (E + d) E Z hZd hEd hpar hne (left_mem_affineSpan_pair ℝ _ _)
      (left_mem_affineSpan_pair ℝ _ _) (by rwa [add_sub_cancel_left])).2
      (Z + y • d) (mem Z d y) (E + x • d) (mem E d x)
    rwa [dist_comm (Z + y • d)] at this

theorem c36_equiv : OldestOpen.Listed.r3u33.c36 ↔ OldestOpen.Listed.r3u33.Blind.c36 := by
  have aux : ∀ n : ℕ, 2 ≤ n → 0 ≤ 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 1 := by
    intro n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
  constructor
  · intro h A B C hc n hn D E hD1 hD2 hE1 hE2
    obtain ⟨h0, h1⟩ := aux n hn
    have hD := (part_iff (ne₁₃_of_not_collinear hc).symm h0 h1).1
      ⟨hD1, by rw [hD2, div_eq_mul_one_div]⟩
    have hE := (part_iff (ne₂₃_of_not_collinear hc).symm h0 h1).1
      ⟨hE1, by rw [hE2, div_eq_mul_one_div]⟩
    exact h A B C n (affineIndependent_iff_not_collinear_set.2 hc) hn D E hD hE
  · intro h A B C k hai hk D E hD hE
    have hc := affineIndependent_iff_not_collinear_set.1 hai
    obtain ⟨h0, h1⟩ := aux k hk
    obtain ⟨hD1, hD2⟩ := (part_iff (ne₁₃_of_not_collinear hc).symm h0 h1).2 hD
    obtain ⟨hE1, hE2⟩ := (part_iff (ne₂₃_of_not_collinear hc).symm h0 h1).2 hE
    exact h A B C hc k hk D E hD1 (by rw [hD2]; ring) hE1
      (by rw [hE2]; ring)

theorem c37_equiv : OldestOpen.Listed.r3u33.c37 ↔ OldestOpen.Listed.r3u33.Blind.c37 := by
  have aux : ∀ n : ℕ, 2 ≤ n → 0 < 1 / (n : ℝ) := by
    intro n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) < n := by linarith
    positivity
  constructor
  · intro h A B C hc n hn D E hD1 hD2 hE1 hE2
    have hD := (ext_iff_part (ne₁₃_of_not_collinear hc).symm (aux n hn)).1
      ⟨hD1, by rw [hD2, div_eq_mul_one_div]⟩
    have hE := (ext_iff_part (ne₂₃_of_not_collinear hc).symm (aux n hn)).1
      ⟨hE1, by rw [hE2, div_eq_mul_one_div]⟩
    exact h A B C n (affineIndependent_iff_not_collinear_set.2 hc) hn D E hD hE
  · intro h A B C k hai hk D E hD hE
    have hc := affineIndependent_iff_not_collinear_set.1 hai
    obtain ⟨hD1, hD2⟩ := (ext_iff_part (ne₁₃_of_not_collinear hc).symm (aux k hk)).2 hD
    obtain ⟨hE1, hE2⟩ := (ext_iff_part (ne₂₃_of_not_collinear hc).symm (aux k hk)).2 hE
    exact h A B C hc k hk D E hD1 (by rw [hD2]; ring) hE1
      (by rw [hE2]; ring)

theorem c15_equiv : OldestOpen.Listed.r3u33.c15 ↔ OldestOpen.Listed.r3u33.Blind.c15 := by
  constructor
  · intro h A B E Z Γ Δ _ hAEB hZ hZE hs hang hne
    exact h A B E Γ Δ Z hAEB hs.2.1 hs.2.2 hs hang hZ hZE hne
  · intro h A B E Γ Δ Z hAEB _ _ hs hang hZ hZE hne
    exact h A B E Z Γ Δ hAEB.left_ne_right hAEB hZ hZE hs hang hne

theorem c19_equiv : OldestOpen.Listed.r3u33.c19 ↔ OldestOpen.Listed.r3u33.Blind.c19 := by
  constructor
  · intro h O A B G D r hr hA hB hBA hG hD ⟨X, Y, hX, hY, hXAY, hang⟩ hne
    have hX' : inner ℝ (X - A) (A - O) = 0 := hX
    refine h O A X Y G D B r hr hA hXAY ?_ ?_ ?_ ?_ hB hBA hne
    · have : inner ℝ (O -ᵥ A) (X -ᵥ A) = 0 := by
        show inner ℝ (O - A) (X - A) = 0
        rw [real_inner_comm, ← neg_sub A O, inner_neg_right, hX', neg_zero]
      exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 this
    · rw [← neg_sub A O, inner_neg_right]; linarith
    · rw [← neg_sub A O, inner_neg_right]; linarith
    · rw [angle_comm]; exact hang
  · intro h O A P Q G D B r hr hA hPAQ hOAP hG hD hang hB hBA hne
    have hPt : inner ℝ (P - A) (A - O) = 0 := by
      have := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (O -ᵥ A) (P -ᵥ A)).2 hOAP
      change inner ℝ (O - A) (P - A) = 0 at this
      rw [← neg_sub O A, inner_neg_right, real_inner_comm, this, neg_zero]
    obtain ⟨a, ha0, _, hAe⟩ := Ha.sbtw_param hPAQ
    have hQt : inner ℝ (Q - A) (A - O) = 0 := by
      have e1 : P - A = (-a) • (Q - P) := by rw [hAe]; module
      have e2 : Q - A = (1 - a) • (Q - P) := by rw [hAe]; module
      have hPt' := hPt
      rw [e1, real_inner_smul_left] at hPt'
      have h0 : inner ℝ (Q - P) (A - O) = 0 := by
        rcases mul_eq_zero.1 hPt' with h' | h'
        · linarith
        · exact h'
      rw [e2, real_inner_smul_left, h0, mul_zero]
    exact h O A B G D r hr hA hB hBA (by rw [← neg_sub O A, inner_neg_right]; linarith)
      (by rw [← neg_sub O A, inner_neg_right]; linarith)
      ⟨P, Q, hPt, hQt, hPAQ, by rw [angle_comm]; exact hang⟩ hne

theorem c26_equiv : OldestOpen.Listed.r3u33.c26 ↔ OldestOpen.Listed.r3u33.Blind.c26 := Iff.rfl

theorem c28_equiv : OldestOpen.Listed.r3u33.c28 ↔ OldestOpen.Listed.r3u33.Blind.c28 := Iff.rfl

theorem c33_equiv : OldestOpen.Listed.r3u33.c33 ↔ OldestOpen.Listed.r3u33.Blind.c33 := Iff.rfl

theorem c39_equiv : OldestOpen.Listed.r3u33.c39 ↔ OldestOpen.Listed.r3u33.Blind.c39 := Iff.rfl

theorem c40_equiv : OldestOpen.Listed.r3u33.c40 ↔ OldestOpen.Listed.r3u33.Blind.c40 := Iff.rfl

theorem c44_equiv : OldestOpen.Listed.r3u33.c44 ↔ OldestOpen.Listed.r3u33.Blind.c44 := Iff.rfl

theorem c46_equiv : OldestOpen.Listed.r3u33.c46 ↔ OldestOpen.Listed.r3u33.Blind.c46 := Iff.rfl

theorem c47_equiv : OldestOpen.Listed.r3u33.c47 ↔ OldestOpen.Listed.r3u33.Blind.c47 := Iff.rfl

theorem c49_equiv : OldestOpen.Listed.r3u33.c49 ↔ OldestOpen.Listed.r3u33.Blind.c49 := Iff.rfl

theorem c50_equiv : OldestOpen.Listed.r3u33.c50 ↔ OldestOpen.Listed.r3u33.Blind.c50 := Iff.rfl

private lemma line_eq_r3u33 {P Q X Y : Pt} (hX : X ∈ line[ℝ, P, Q]) (hY : Y ∈ line[ℝ, P, Q])
    (hXY : X ≠ Y) : line[ℝ, X, Y] = line[ℝ, P, Q] := by
  refine le_antisymm (affineSpan_pair_le_of_mem_of_mem hX hY) (affineSpan_pair_le_of_mem_of_mem ?_ ?_)
  · exact (collinear_triple_of_mem_affineSpan_pair hX hY (left_mem_affineSpan_pair ℝ P Q)).mem_affineSpan_of_mem_of_ne
      (by simp) (by simp) (by simp) hXY
  · exact (collinear_triple_of_mem_affineSpan_pair hX hY (right_mem_affineSpan_pair ℝ P Q)).mem_affineSpan_of_mem_of_ne
      (by simp) (by simp) (by simp) hXY

theorem c17_equiv : OldestOpen.Listed.r3u33.c17 ↔ OldestOpen.Listed.r3u33.Blind.c17 := by
  constructor
  · intro h A B G D hAB hs ⟨X, Y, hX, hY, hXAY, hang⟩
    have hw : B - A ≠ 0 := sub_ne_zero.2 hAB.symm
    obtain ⟨x, hx⟩ := Ha.mem_line.1 hX
    obtain ⟨y, hy⟩ := Ha.mem_line.1 hY
    obtain ⟨t, ht0, ht1, hA⟩ := Ha.sbtw_param hXAY
    have hsc : (x + t * (y - x)) • (B - A) = 0 := by
      have e : A = A + x • (B - A) + t • ((A + y • (B - A)) - (A + x • (B - A))) := by
        rw [← hx, ← hy]; exact hA
      calc (x + t * (y - x)) • (B - A)
          = (A + x • (B - A) + t • ((A + y • (B - A)) - (A + x • (B - A)))) - A := by module
        _ = 0 := by rw [← e, sub_self]
    have h0 : x + t * (y - x) = 0 := (smul_eq_zero.1 hsc).resolve_right hw
    rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
    · have hx0 : 0 < x := by nlinarith
      have hYAB : Sbtw ℝ Y A B := by
        have k := Ha.sbtw_of (Y := A) (w := B - A) (by linarith : 0 < -y) one_pos hw
        rwa [show A - (-y) • (B - A) = Y by rw [hy]; module,
          show A + (1 : ℝ) • (B - A) = B by module] at k
      have hl := line_eq_r3u33 hY (right_mem_affineSpan_pair ℝ A B) hYAB.left_ne_right
      have hs' := hs
      rw [← hl] at hs'
      have hang' : ∠ Y A D = ∠ B A G := by
        have e1 : ∠ G A X = ∠ G A B := by
          unfold EuclideanGeometry.angle
          rw [show X -ᵥ A = x • (B -ᵥ A) by rw [hx, vsub_eq_sub, vsub_eq_sub]; module,
            InnerProductGeometry.angle_smul_right_of_pos _ _ hx0]
        rw [angle_comm, ← hang, e1, angle_comm]
      have := h Y A B D G hYAB hs'.2.2 hs'.2.1 hs'.symm hang'
      linarith [dist_comm D A, dist_comm A G, dist_comm D B, dist_comm B G]
    · exact absurd (by rw [hy, hy0, zero_smul, add_zero]) hXAY.ne_right
    · have hx0 : x < 0 := by nlinarith
      have hXAB : Sbtw ℝ X A B := by
        have k := Ha.sbtw_of (Y := A) (w := B - A) (by linarith : 0 < -x) one_pos hw
        rwa [show A - (-x) • (B - A) = X by rw [hx]; module,
          show A + (1 : ℝ) • (B - A) = B by module] at k
      have hl := line_eq_r3u33 hX (right_mem_affineSpan_pair ℝ A B) hXAB.left_ne_right
      have hs' := hs
      rw [← hl] at hs'
      have hang' : ∠ X A G = ∠ B A D := by
        have e1 : ∠ D A Y = ∠ D A B := by
          unfold EuclideanGeometry.angle
          rw [show Y -ᵥ A = y • (B -ᵥ A) by rw [hy, vsub_eq_sub, vsub_eq_sub]; module,
            InnerProductGeometry.angle_smul_right_of_pos _ _ hy0]
        rw [angle_comm, hang, e1, angle_comm]
      exact h X A B G D hXAB hs'.2.1 hs'.2.2 hs' hang'
  · intro h E A B G D hEAB _ _ hs hang
    have hAB : A ≠ B := hEAB.ne_right
    have hl : line[ℝ, A, B] = line[ℝ, E, B] :=
      line_eq_r3u33 (Wbtw.mem_affineSpan hEAB.wbtw) (right_mem_affineSpan_pair ℝ E B) hAB
    refine h A B G D hAB (by rw [hl]; exact hs) ⟨E, B, ?_, right_mem_affineSpan_pair ℝ A B, hEAB, ?_⟩
    · show E ∈ line[ℝ, A, B]
      rw [hl]; exact left_mem_affineSpan_pair ℝ E B
    · rw [angle_comm, hang, angle_comm]

end OldestOpen.Listed.r3u33.Fidelity
