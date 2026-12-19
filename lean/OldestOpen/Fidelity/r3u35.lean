import OldestOpen.Listed.r3u35a
import OldestOpen.Listed.r3u35b
import OldestOpen.Fidelity.r3u35Blind

/-!
# r3u35: main statements against the blind ones

Each `<name>_equiv` turns one statement into the other. Records whose two statements differ in
content, or whose equivalence is not proved here, have no theorem (see `lean-out/r3u35-fidelity.json`).
-/

namespace OldestOpen.Listed.r3u35

open OldestOpen.Euclid EuclideanGeometry Real

namespace Fid

lemma notMem_of_not_collinear {x y z : Pt} (h : ¬ Collinear ℝ ({x, y, z} : Set Pt)) :
    x ∉ line[ℝ, y, z] := fun hm => h (collinear_insert_of_mem_affineSpan_pair hm)

lemma not_collinear_of_notMem {x y z : Pt} (hyz : y ≠ z) (h : x ∉ line[ℝ, y, z]) :
    ¬ Collinear ℝ ({x, y, z} : Set Pt) := fun hc =>
  h (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hyz)

lemma ncol_perm {a b c : Pt} (s : Set Pt) (e : s = {a, b, c})
    (h : ¬ Collinear ℝ ({a, b, c} : Set Pt)) : ¬ Collinear ℝ s := e ▸ h

lemma far {X Y P : Pt} (h : P ∈ line[ℝ, X, Y]) (hne : X ≠ P) : Y ∈ line[ℝ, X, P] :=
  (collinear_insert_of_mem_affineSpan_pair h).mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne

/-- The two readings of a convex quadrilateral agree. -/
lemma quad_iff (A B C D : Pt) : Hb.Quad A B C D ↔ Blind.Quad A B C D := by
  constructor
  · rintro ⟨hT, P, hAPC, hBPD⟩
    have hPbd : P ∈ line[ℝ, B, D] := hBPD.wbtw.mem_affineSpan
    have hPac : P ∈ line[ℝ, A, C] := hAPC.wbtw.mem_affineSpan
    have hPca : P ∈ line[ℝ, C, A] := hAPC.wbtw.symm.mem_affineSpan
    have hPdb : P ∈ line[ℝ, D, B] := hBPD.wbtw.symm.mem_affineSpan
    have hcol := affineIndependent_iff_not_collinear_set.1 hT
    have nb : B ∉ line[ℝ, A, C] :=
      notMem_of_not_collinear (ncol_perm _ (by ext; simp; tauto) hcol)
    have na : A ∉ line[ℝ, B, D] := fun hA => hcol (collinear_triple_of_mem_affineSpan_pair hA
      (left_mem_affineSpan_pair _ _ _) (affineSpan_pair_le_of_mem_of_mem hA hPbd (far hPac hAPC.2.1.symm)))
    have nc : C ∉ line[ℝ, B, D] := fun hC => hcol (collinear_triple_of_mem_affineSpan_pair
      (affineSpan_pair_le_of_mem_of_mem hC hPbd (far hPca hAPC.2.2.symm)) (left_mem_affineSpan_pair _ _ _) hC)
    have nd : D ∉ line[ℝ, A, C] := fun hD =>
      nb (affineSpan_pair_le_of_mem_of_mem hD hPac (far hPdb hBPD.2.2.symm))
    exact ⟨hAPC.sOppSide_of_notMem_of_mem na hPbd, hBPD.sOppSide_of_notMem_of_mem nb hPac⟩
  · rintro ⟨h1, h2⟩
    have hac : A ≠ C := by rintro rfl; exact AffineSubspace.not_sOppSide_self _ _ h1
    have nb := h2.left_notMem
    obtain ⟨p, hp, hsp⟩ := h1.exists_sbtw
    obtain ⟨q, hq, hsq⟩ := h2.exists_sbtw
    have hp' : p ∈ line[ℝ, A, C] := hsp.wbtw.mem_affineSpan
    have hq' : q ∈ line[ℝ, B, D] := hsq.wbtw.mem_affineSpan
    have hpq : p = q := by
      by_contra hne
      have hcol : Collinear ℝ ({p, q, B, D} : Set Pt) :=
        collinear_insert_insert_of_mem_affineSpan_pair hp hq'
      have hb : B ∈ line[ℝ, p, q] := hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
      exact nb (affineSpan_pair_le_of_mem_of_mem hp' hq hb)
    subst hpq
    refine ⟨?_, p, hsp, hsq⟩
    rw [affineIndependent_iff_not_collinear_set]
    exact ncol_perm _ (by ext; simp; tauto) (not_collinear_of_notMem hac nb)

/-- In a circle segment set-up, the arc point `B` over the middle of the chord is off the chord. -/
lemma segB {O A B C : Pt} (hAC : A ≠ C) (hAO : dist A O = dist C O) (hBO : dist B O = dist A O)
    (hB : inner ℝ (B - midpoint ℝ A C) (C - A) = 0) : B ∉ line[ℝ, A, C] := by
  intro hm
  have hc := (BookI.Prop39to42Aux.mem_line_iff hAC).1 hm
  simp only [BookI.Prop39to42Aux.cross, PiLp.sub_apply] at hc
  rw [Ha.mid2] at hB
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hB
  have h1 : dist B O ^ 2 = dist A O ^ 2 := by rw [hBO]
  have h2 : dist A O ^ 2 = dist C O ^ 2 := by rw [hAO]
  simp only [Hb.dist_sq] at h1 h2
  have hu : (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 ≠ 0 := by
    intro h0
    have a0 : (C 0 - A 0) ^ 2 = 0 := by nlinarith [sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
    have a1 : (C 1 - A 1) ^ 2 = 0 := by nlinarith [sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
    apply hAC
    apply BookI.Prop43to46Aux.ext2
    · linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 a0]
    · linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 a1]
  have e0 : (B 0 - A 0 - (C 0 - A 0) / 2) * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) = 0 := by
    linear_combination (C 1 - A 1) * hc + (C 0 - A 0) * hB
  have e1 : (B 1 - A 1 - (C 1 - A 1) / 2) * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) = 0 := by
    linear_combination -(C 0 - A 0) * hc + (C 1 - A 1) * hB
  have f0 := (mul_eq_zero.1 e0).resolve_right hu
  have f1 := (mul_eq_zero.1 e1).resolve_right hu
  have eB0 : B 0 = (A 0 + C 0) / 2 := by linarith
  have eB1 : B 1 = (A 1 + C 1) / 2 := by linarith
  rw [eB0, eB1] at h1
  exact hu (by linear_combination (-4) * h1 - 2 * h2)

lemma segEq (O A B C : Pt) (hBn : B ∉ line[ℝ, A, C]) :
    Blind.segment O A B C = {X : Pt | dist X O ≤ dist A O ∧ line[ℝ, A, C].WSameSide X B} := by
  ext X
  simp only [Blind.segment, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (hX | hX)
    · exact AffineSubspace.wSameSide_of_left_mem B hX
    · exact hX.1
  · intro hX
    by_cases hX' : X ∈ line[ℝ, A, C]
    · exact Or.inl hX'
    · exact Or.inr ⟨hX, hX', hBn⟩

lemma memInt {A B C : Pt} (hT : AffineIndependent ℝ ![A, B, C]) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hs : a + b + c = 1) : a • A + b • B + c • C ∈ interior (convexHull ℝ {A, B, C}) := by
  have hspan : affineSpan ℝ (Set.range ![A, B, C]) = ⊤ := by
    rw [hT.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  let bs : AffineBasis (Fin 3) ℝ Pt := ⟨![A, B, C], hT, hspan⟩
  have hbs : ⇑bs = ![A, B, C] := rfl
  have hrange : Set.range bs = {A, B, C} := by
    rw [hbs]
    ext x
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  have hw : ∑ i, ![a, b, c] i = 1 := by simp [Fin.sum_univ_three, hs]
  have hx : a • A + b • B + c • C = Finset.univ.affineCombination ℝ bs ![a, b, c] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    simp [Fin.sum_univ_three, hbs]
  rw [← hrange, bs.interior_convexHull, hx]
  intro i
  rw [bs.coord_apply_combination_of_mem (Finset.mem_univ i) hw]
  fin_cases i <;> simp [ha, hb, hc]

end Fid

theorem c17_equiv : c17 ↔ Blind.c17 := by
  constructor
  · intro h a b c d hT1 _ hopp ξ η θ hξ hξd hη hηd hθ hθd
    have hbd : b ≠ d := by
      intro e; have := hT1.injective.ne (show (1 : Fin 3) ≠ 2 by decide); simp [e] at this
    have hcomm : ({b, c, d} : Set Pt) = {b, d, c} := by rw [Set.pair_comm]
    obtain ⟨r1, r2, r3⟩ := h a b c d (midpoint ℝ b d) ξ η θ hbd hopp rfl
      (mem_segment_iff_wbtw.2 hξ.wbtw) hξd (mem_segment_iff_wbtw.2 hη.wbtw) hηd (mem_segment_iff_wbtw.2 hθ)
      (by rw [← hcomm]; exact hθd)
    refine ⟨r1, ?_, ?_⟩
    · show Ha.bary (convexHull ℝ {b, c, d}) = η
      rw [hcomm]; exact r2
    · show Ha.bary (convexHull ℝ {a, b, d} ∪ convexHull ℝ {b, c, d}) = θ
      rw [hcomm]; exact r3
  · intro h α β γ δ ε ξ η θ hβδ hopp hε hξ hξd hη hηd hθ hθd
    subst hε
    have hm : midpoint ℝ β δ ∈ line[ℝ, β, δ] := AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have ai1 : AffineIndependent ℝ ![α, β, δ] := by
      rw [affineIndependent_iff_not_collinear_set]
      exact Fid.not_collinear_of_notMem hβδ hopp.2.1
    have ai2 : AffineIndependent ℝ ![β, γ, δ] := by
      rw [affineIndependent_iff_not_collinear_set]
      exact Fid.ncol_perm _ (by ext; simp; tauto) (Fid.not_collinear_of_notMem hβδ hopp.2.2)
    have hαm : α ≠ midpoint ℝ β δ := fun e => hopp.2.1 (e ▸ hm)
    have hγm : γ ≠ midpoint ℝ β δ := fun e => hopp.2.2 (e ▸ hm)
    have s1 : Sbtw ℝ α ξ (midpoint ℝ β δ) := by
      refine ⟨mem_segment_iff_wbtw.1 hξ, fun e => ?_, fun e => ?_⟩
      · rw [e, dist_self] at hξd; exact hαm (dist_eq_zero.1 (by linarith [dist_nonneg (x := α) (y := midpoint ℝ β δ)]))
      · rw [e, dist_self, mul_zero] at hξd; exact hαm (dist_eq_zero.1 hξd)
    have s2 : Sbtw ℝ γ η (midpoint ℝ β δ) := by
      refine ⟨mem_segment_iff_wbtw.1 hη, fun e => ?_, fun e => ?_⟩
      · rw [e, dist_self] at hηd; exact hγm (dist_eq_zero.1 (by linarith [dist_nonneg (x := γ) (y := midpoint ℝ β δ)]))
      · rw [e, dist_self, mul_zero] at hηd; exact hγm (dist_eq_zero.1 hηd)
    have hcomm : ({β, γ, δ} : Set Pt) = {β, δ, γ} := by rw [Set.pair_comm]
    obtain ⟨r1, r2, r3⟩ := h α β γ δ ai1 ai2 hopp ξ η θ s1 hξd s2 hηd (mem_segment_iff_wbtw.1 hθ)
      (by show dist η θ * area (convexHull ℝ {β, γ, δ}) = _; rw [hcomm]; exact hθd)
    refine ⟨r1, ?_, ?_⟩
    · rw [← hcomm]; exact r2
    · rw [← hcomm]; exact r3

theorem c21_equiv : c21 ↔ Blind.c21 := by
  constructor
  · intro h a b c δ ε hT wa wb wc ha hb hc hδ hδd hε hεd
    obtain ⟨e1, e2, x, y, z, hx, hy, hz, hs, he⟩ := h a b c δ ε wa wb wc hT ha hb hc
      (mem_segment_iff_wbtw.2 hδ) (by rw [dist_comm δ a]; exact hδd) (mem_segment_iff_wbtw.2 hε) hεd
    refine ⟨by linear_combination (norm := module) -e1, by linear_combination (norm := module) -e2, ?_⟩
    rw [he]; exact Fid.memInt hT hx hy hz hs
  · intro h α β γ δ ε wα wβ wγ hT ha hb hc hδ hδd hε hεd
    obtain ⟨e1, e2, hint⟩ := h α β γ δ ε hT wα wβ wγ ha hb hc (mem_segment_iff_wbtw.1 hδ)
      (by rw [dist_comm α δ]; exact hδd) (mem_segment_iff_wbtw.1 hε) hεd
    exact ⟨by linear_combination (norm := module) -e1, by linear_combination (norm := module) -e2,
      BookI.Prop20to23Aux.barycentric_of_mem_interior hT hint⟩

theorem c22_equiv : c22 ↔ Blind.c22 := by
  constructor
  · intro h a b c d e ξ η θ κ wa wb wc wd we h1 h2 h3 h4 h5 hξ hξd hη hηd hθ hθd hκ hκd
    obtain ⟨e1, e2, e3, e4⟩ := h a b c d e ξ η θ κ wa wb wc wd we h1 h2 h3 h4 h5
      (mem_segment_iff_wbtw.2 hξ) hξd (mem_segment_iff_wbtw.2 hη) hηd (mem_segment_iff_wbtw.2 hθ) hθd
      (mem_segment_iff_wbtw.2 hκ) hκd
    exact ⟨by linear_combination (norm := module) -e1, by linear_combination (norm := module) -e2,
      by linear_combination (norm := module) -e3, by linear_combination (norm := module) -e4⟩
  · intro h a b c d e ξ η θ κ wa wb wc wd we h1 h2 h3 h4 h5 hξ hξd hη hηd hθ hθd hκ hκd
    obtain ⟨e1, e2, e3, e4⟩ := h a b c d e ξ η θ κ wa wb wc wd we h1 h2 h3 h4 h5
      (mem_segment_iff_wbtw.1 hξ) hξd (mem_segment_iff_wbtw.1 hη) hηd (mem_segment_iff_wbtw.1 hθ) hθd
      (mem_segment_iff_wbtw.1 hκ) hκd
    exact ⟨by linear_combination (norm := module) -e1, by linear_combination (norm := module) -e2,
      by linear_combination (norm := module) -e3, by linear_combination (norm := module) -e4⟩

theorem c25_equiv : c25 ↔ Blind.c25 := Iff.rfl

theorem c26_equiv : c26 ↔ Blind.c26 := by
  constructor
  · intro h m n hm hn
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h m n hm hn
    refine ⟨h1, h2, h3, ?_⟩
    rw [← h4]; exact Nat.sqrt_eq' _
  · intro h m n hm hn
    obtain ⟨h1, h2, h3, h4⟩ := h m n hm hn
    refine ⟨⟨h1, h2⟩, h3, ?_⟩
    rw [h3]; ring

theorem c27_equiv : c27 ↔ Blind.c27 := by
  constructor
  · rintro ⟨h1, ⟨-, h2⟩, h3, h4, h5, h6, -, h7⟩
    have hx : ((720 : ℚ) / 27 + 27) / 2 = 26 + 1 / 2 + 1 / 3 := by rw [h3, h4, h5]
    refine ⟨h1, by norm_num, fun n => ?_, h3, hx, by rw [hx]; exact h6, ?_⟩
    · rw [abs_sub_comm (729 : ℤ), abs_sub_comm ((n : ℤ) ^ 2)]; exact h2 n
    · show |((720 / (((720 : ℚ) / 27 + 27) / 2) + ((720 : ℚ) / 27 + 27) / 2) / 2) ^ 2 - 720| < 1 / 36
      rw [hx, add_comm ((720 : ℚ) / (26 + 1 / 2 + 1 / 3))]; exact h7
  · rintro ⟨h1, -, h2, h3, hx, h6, h7⟩
    refine ⟨h1, ⟨by norm_num, fun n => ?_⟩, h3, by norm_num, by norm_num, by rw [hx] at h6; exact h6,
      by norm_num, ?_⟩
    · rw [abs_sub_comm (720 : ℤ), abs_sub_comm (720 : ℤ)]; exact h2 n
    · dsimp only at h7
      rw [hx, add_comm ((720 : ℚ) / (26 + 1 / 2 + 1 / 3))] at h7; exact h7

theorem c28_equiv : c28 ↔ Blind.c28 := Iff.rfl

theorem c31_equiv : c31 ↔ Blind.c31 := by
  constructor
  · intro h A B C hT h1 h2; exact h A B C hT (by rwa [angle_comm] at h1) h2
  · intro h A B C hT h1 h2; exact h A B C hT (by rwa [angle_comm] at h1) h2

theorem c32_equiv : c32 ↔ Blind.c32 := by
  constructor
  · intro h m n hm hn e; exact h ⟨m, n, hm, hn, e⟩
  · rintro h ⟨m, n, hm, hn, e⟩; exact h m n hm hn e

theorem c34_equiv : c34 ↔ Blind.c34 := Iff.rfl

theorem c35_equiv : c35 ↔ Blind.c35 := by
  constructor
  · intro h n a hn hp hr; exact h n hn a (fun i _ => hp i) hr
  · intro h n hn a hp hr
    have := h n (fun i => if i ≤ n then a i else 1) hn
      (fun i => by split_ifs with hi; exacts [hp i hi, one_pos])
      (fun i hi => by
        rw [if_pos hi.le, if_pos (Nat.lt_iff_add_one_le.1 hi)]; exact hr i hi)
    rw [if_pos (Nat.zero_le n), if_pos le_rfl,
      Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_Icc.1 hi).2)] at this
    exact this

theorem c36_equiv : c36 ↔ Blind.c36 := by
  constructor
  · intro h O A B C Z ⟨hAC, hAO, hBO, hB⟩ hZO hZ hs
    rw [dist_comm _ Z]
    exact h O A C B Z _ _ hAC hAO.symm hBO hZO rfl rfl hB hZ hs.symm
  · intro h O A C B Z D E hAC hCO hBO hZO hD hE hB hZ hs
    subst hD hE
    rw [dist_comm Z]
    exact h O A B C Z ⟨hAC, hCO.symm, hBO, hB⟩ hZO hZ hs.symm

theorem c37_equiv : c37 ↔ Blind.c37 := by
  constructor
  · intro h O A B C E Z ⟨hAC, hAO, hBO, hB⟩ hEO hAE hEC hZO hBZ hZA
    exact h O A C B E Z _ hAC hAO.symm hBO hEO hZO rfl hB (Fid.segB hAC hAO hBO hB)
      (by rw [dist_comm]; exact hAE) hEC (by rw [dist_comm]; exact hBZ) hZA
  · intro h O A C B E Z D hAC hCO hBO hEO hZO hD hB _ hEA hEC hZB hZA
    subst hD
    exact h O A B C E Z ⟨hAC, hCO.symm, hBO, hB⟩ hEO (by rw [dist_comm]; exact hEA) hEC hZO
      (by rw [dist_comm]; exact hZB) hZA

theorem c38_equiv : c38 ↔ Blind.c38 := by
  constructor
  · intro h O A B C ⟨hAC, hAO, hBO, hB⟩
    have hBn := Fid.segB hAC hAO hBO hB
    have := h O A C B _ hAC hAO.symm hBO rfl hB hBn
    show 4 / 3 * area (convexHull ℝ {A, B, C}) < area (Blind.segment O A B C)
    rw [Fid.segEq O A B C hBn]; exact this
  · intro h O A C B D hAC hCO hBO hD hB hBn
    subst hD
    have := h O A B C ⟨hAC, hCO.symm, hBO, hB⟩
    change 4 / 3 * area (convexHull ℝ {A, B, C}) < area (Blind.segment O A B C) at this
    rw [Fid.segEq O A B C hBn] at this; exact this

theorem c40_equiv : c40 ↔ Blind.c40 := Iff.rfl

theorem c46_equiv : c46 ↔ Blind.c46 :=
  ⟨fun h f s hs => h s f hs, fun h a f ha => h f a ha⟩

theorem c47_equiv : c47 ↔ Blind.c47 := Iff.rfl

theorem c49_equiv : c49 ↔ Blind.c49 :=
  ⟨fun h A B C D E hq => h A B C D E ((Fid.quad_iff A B C D).2 hq),
    fun h A B C D E hq => h A B C D E ((Fid.quad_iff A B C D).1 hq)⟩

theorem c16_equiv : c16 ↔ Blind.c16 := Iff.rfl

theorem c19_equiv : c19 ↔ Blind.c19 := by
  constructor
  · intro h a b c hT
    obtain ⟨h1, h2⟩ := h a b c hT
    exact ⟨h1, fun wa wb wc ha hb hc hs hm =>
      h2 _ wa wb wc (Ha.tri_pos a b c (Ha.cr_of_ai hT)) ha hb hc hs hm⟩
  · intro h α β γ hT
    obtain ⟨h1, h2⟩ := h α β γ hT
    refine ⟨h1, fun W rα rβ rγ hW ha hb hc hs hm => ?_⟩
    have hA : 0 < area (convexHull ℝ {α, β, γ}) := Ha.tri_pos α β γ (Ha.cr_of_ai hT)
    have hk : 0 < area (convexHull ℝ {α, β, γ}) / W := div_pos hA hW
    have hsum : rα * (area (convexHull ℝ {α, β, γ}) / W) + rβ * (area (convexHull ℝ {α, β, γ}) / W) +
        rγ * (area (convexHull ℝ {α, β, γ}) / W) = area (convexHull ℝ {α, β, γ}) := by
      rw [← add_mul, ← add_mul, hs]; field_simp
    have hmom : (rα * (area (convexHull ℝ {α, β, γ}) / W)) • α + (rβ * (area (convexHull ℝ {α, β, γ}) / W)) • β +
        (rγ * (area (convexHull ℝ {α, β, γ}) / W)) • γ =
        area (convexHull ℝ {α, β, γ}) • Ha.bary (convexHull ℝ {α, β, γ}) := by
      have e : area (convexHull ℝ {α, β, γ}) • Ha.bary (convexHull ℝ {α, β, γ}) =
          (area (convexHull ℝ {α, β, γ}) / W) • (W • Ha.bary (convexHull ℝ {α, β, γ})) := by
        rw [smul_smul]; congr 1; field_simp
      rw [e, ← hm]; module
    obtain ⟨e1, e2⟩ := h2 _ _ _ (mul_nonneg ha hk.le) (mul_nonneg hb hk.le) (mul_nonneg hc hk.le) hsum hmom
    exact ⟨mul_right_cancel₀ hk.ne' e1, mul_right_cancel₀ hk.ne' e2⟩

theorem c23_equiv : c23 ↔ Blind.c23 := Iff.rfl

theorem c24_equiv : c24 ↔ Blind.c24 := Iff.rfl

theorem c30_equiv : c30 ↔ Blind.c30 := by
  simp only [c30, Blind.c30, Fid.quad_iff]

theorem c41_equiv : c41 ↔ Blind.c41 := by
  constructor
  · rintro h O u w v R hO ⟨n, a, b, c, -, h1, h2, h3⟩ hd hv
    exact h O u w v R hO ⟨n, a, b, c, h1, h2, h3⟩ hd hv
  · rintro h O u w v R hO ⟨n, a, b, c, h1, h2, h3⟩ hd hv
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · subst h3
      simp [Hb.vol, area]
    · exact h O u w v R hO ⟨n, a, b, c, hn, h1, h2, h3⟩ hd hv

theorem c44_equiv : c44 ↔ Blind.c44 := Iff.rfl

theorem c50_equiv : c50 ↔ Blind.c50 := by
  simp only [c50, Blind.c50, Fid.quad_iff]

end OldestOpen.Listed.r3u35
