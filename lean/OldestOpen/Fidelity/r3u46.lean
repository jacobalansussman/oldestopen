import OldestOpen.Listed.r3u46a
import OldestOpen.Listed.r3u46b
import OldestOpen.Fidelity.r3u46Blind

/-!
# Unit r3u46: equivalence of the main and the blind statements

For each record whose main statement (`OldestOpen.Listed.r3u46.<name>`) and blind statement
(`OldestOpen.Listed.r3u46.Blind.<name>`) say the same thing, `<name>_equiv` turns one into the other.
Records whose statements differ in content have no theorem here (see the unit's fidelity report).
-/

namespace OldestOpen.Listed.r3u46

open OldestOpen.Euclid EuclideanGeometry Real

/-! ## Identical statements -/

theorem c11_equiv : c11 ↔ Blind.c11 := Iff.rfl

theorem c17_equiv : c17 ↔ Blind.c17 := Iff.rfl

theorem c33_equiv : c33 ↔ Blind.c33 := Iff.rfl

theorem c49_equiv : c49 ↔ Blind.c49 := Iff.rfl

/-! ## Sectio canonis 19 -/

theorem c05_equiv : c05 ↔ Blind.c05 := by
  unfold c05 Blind.c05
  constructor
  · intro H L hL
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
      H L _ _ _ _ _ _ _ hL rfl rfl rfl rfl rfl rfl rfl
    simp only []
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert h1 using 2; ring
    · rw [div_eq_iff (by positivity)]; linarith
    · rw [div_eq_iff (by positivity)]; linarith
    · rw [div_eq_iff (by positivity)]; linarith
    · convert h5 using 2 <;> ring
    · convert h6 using 2 <;> ring
    · convert h7 using 2 <;> ring
  · intro H L Γ Δ E Z Hh Θ K hL hΓ hΔ hE hZ hH hΘ hK
    subst hΓ hΔ hE hZ hH hΘ hK
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := H L hL
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert b1 using 2; ring
    · rw [div_eq_iff (by positivity)] at b2; linarith
    · rw [div_eq_iff (by positivity)] at b3; linarith
    · rw [div_eq_iff (by positivity)] at b4; linarith
    · convert b5 using 2 <;> ring
    · convert b6 using 2 <;> ring
    · convert b7 using 2 <;> ring

/-! ## Two straight lines do not enclose a figure (c08, c39, c48) -/

lemma seg_sub_line (a b : Pt) : segment ℝ a b ⊆ (line[ℝ, a, b] : Set Pt) :=
  fun _ hx => (mem_segment_iff_wbtw.1 hx).mem_affineSpan

lemma line_part (A B : Pt) (hAB : A ≠ B) (R : ℝ) :
    ∃ A' B' : Pt, A' ≠ B' ∧ ∀ x ∈ (line[ℝ, A, B] : Set Pt), dist x A ≤ R → x ∈ segment ℝ A' B' := by
  have hd : 0 < dist A B := dist_pos.2 hAB
  set T := |R| / dist A B + 1 with hT
  have hT0 : 0 < T := by positivity
  refine ⟨AffineMap.lineMap A B (-T), AffineMap.lineMap A B T, ?_, ?_⟩
  · intro h
    have := AffineMap.lineMap_injective ℝ hAB h
    linarith
  · intro x hx hxR
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq] at hx
    obtain ⟨s, rfl⟩ := hx
    rw [dist_lineMap_left, Real.norm_eq_abs] at hxR
    rw [← image_segment]
    refine ⟨s, ?_, rfl⟩
    rw [segment_eq_Icc (by linarith)]
    have hs : |s| ≤ |R| / dist A B := by
      rw [le_div_iff₀ hd]; linarith [le_abs_self R]
    constructor <;> linarith [abs_le.1 (hs.trans (le_of_lt (lt_add_one _)))]

lemma cn9_iff : BookI.CommonNotion9 ↔
    ∀ a b c d : Pt, a ≠ b → c ≠ d → ¬ Blind.Encloses (segment ℝ a b ∪ segment ℝ c d) := by
  unfold BookI.CommonNotion9 Blind.Encloses
  constructor
  · rintro H a b c d hab hcd ⟨U, hU, hne, hb, hf⟩
    exact H a b c d hab hcd U hU hne hb
      (hf.trans (Set.union_subset_union (seg_sub_line a b) (seg_sub_line c d)))
  · intro H A B C D hAB hCD U hU hne hb hf
    have hfb : Bornology.IsBounded (frontier U) := hb.closure.subset frontier_subset_closure
    obtain ⟨R, hR⟩ := hfb.subset_closedBall A
    obtain ⟨R', hR'⟩ := hfb.subset_closedBall C
    obtain ⟨A', B', hA'B', h1⟩ := line_part A B hAB R
    obtain ⟨C', D', hC'D', h2⟩ := line_part C D hCD R'
    refine H A' B' C' D' hA'B' hC'D' ⟨U, hU, hne, hb, fun x hx => ?_⟩
    rcases hf hx with h | h
    · exact Or.inl (h1 x h (Metric.mem_closedBall.1 (hR hx)))
    · exact Or.inr (h2 x h (Metric.mem_closedBall.1 (hR' hx)))

theorem c08_equiv : c08 ↔ Blind.c08 := by
  unfold c08 Blind.c08
  constructor
  · intro H
    have H2 := cn9_iff.1 H
    refine ⟨fun a b hab => ?_, H2⟩
    have := H2 a b a b hab hab
    rwa [Set.union_self] at this
  · intro H
    exact cn9_iff.2 H.2

theorem c39_equiv : c39 ↔ Blind.c39 := cn9_iff

theorem c48_equiv : c48 ↔ Blind.c48 := cn9_iff

/-! ## Kinds of triangles (c14) -/

lemma iso_iff {α : Type*} (x y z : α) :
    ((x = y ∧ y ≠ z) ∨ (y = z ∧ z ≠ x) ∨ (z = x ∧ x ≠ y)) ↔
      ((x = y ∨ y = z ∨ z = x) ∧ ¬ (x = y ∧ y = z)) := by
  by_cases h1 : x = y <;> by_cases h2 : y = z <;> by_cases h3 : z = x <;> simp_all

theorem c14_equiv : c14 ↔ Blind.c14 := by
  have key : ∀ A B C : Pt, Ha.isoT A B C ↔ Blind.Isosceles A B C := by
    intro A B C
    unfold Ha.isoT Blind.Isosceles Blind.Equilateral
    exact iso_iff _ _ _
  unfold c14 Blind.c14
  simp only [key]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a b c hT hE => h1 a b c hT hE.1 hE.2, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a b c hT e1 e2 => h1 a b c hT ⟨e1, e2⟩, h2⟩

/-! ## Plane section of a sphere (c18) -/

theorem c18_equiv : c18 ↔ Blind.c18 := by
  unfold c18 Blind.c18
  constructor
  · intro h o r P hr hP hx
    obtain ⟨c, hc, ρ, hρ, H⟩ := h o r hr P hP hx
    refine ⟨c, hc, ρ, hρ, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, (H x h2).1 h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨(H x h2).2 h1, h2⟩
  · intro h c r hr S hS hp
    obtain ⟨o, ho, ρ, hρ, H⟩ := h c r S hr hS hp
    refine ⟨o, ho, ρ, hρ, fun x hx => ?_⟩
    have := Set.ext_iff.1 H x
    simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_ofPred_eq, SetLike.mem_coe] at this
    exact ⟨fun h1 => (this.1 ⟨h1, hx⟩).2, fun h1 => (this.2 ⟨hx, h1⟩).1⟩

/-! ## Kinds of cones (c21) -/

theorem c21_equiv : c21 ↔ Blind.c21 := by
  have hR : ∀ A B C : Pt, Blind.RightT B A C ↔ Ha.rightT A B C := by
    intro A B C; unfold Blind.RightT Ha.rightT; rw [EuclideanGeometry.angle_comm B C A]; tauto
  have hA : ∀ A B C : Pt, Blind.AcuteT B A C ↔ Ha.acuteT A B C := by
    intro A B C; unfold Blind.AcuteT Ha.acuteT; rw [EuclideanGeometry.angle_comm B C A]; tauto
  have hO : ∀ A B C : Pt, Blind.ObtuseT B A C ↔ Ha.obtuseT A B C := by
    intro A B C; unfold Blind.ObtuseT Ha.obtuseT; rw [EuclideanGeometry.angle_comm B C A]; tauto
  unfold c21 Blind.c21
  constructor
  · intro H A O B C h ρ hh hρ hAO hO' hOB hang
    subst hAO hOB
    have hBC : B ≠ C := by
      rintro rfl
      have : dist O B = 0 := by rw [hO', midpoint_self, dist_self]
      linarith
    have hAO' : A ≠ O := by rintro rfl; simp at hh
    have := H A B C O hBC hO' hAO' hang
    rw [hR, hA, hO]
    exact this
  · intro H P Q R M hQR hM hPM hang
    have hMQ : M ≠ Q := by
      rintro rfl
      have : dist M (midpoint ℝ M R) = 0 := by rw [← hM, dist_self]
      rw [dist_left_midpoint] at this
      have h0 : 0 < dist M R := dist_pos.2 hQR
      simp at this
      exact hQR this
    have := H P M Q R (dist P M) (dist M Q) (dist_pos.2 hPM) (dist_pos.2 hMQ) rfl hM rfl hang
    rw [hR, hA, hO] at this
    exact this

/-! ## The pentagon (c26) -/

theorem c26_equiv : c26 ↔ Blind.c26 := by
  have hp : ∀ (O : Pt) (r θ : ℝ) (k : ℕ),
      (O + r • !₂[Real.cos (θ + 2 * π * k / 5), Real.sin (θ + 2 * π * k / 5)] : Pt) = Blind.pent O r θ k := by
    intro O r θ k
    unfold Blind.pent
    congr 1
    ext i
    fin_cases i <;> simp
  unfold c26 Blind.c26
  simp only [hp]

/-! ## Similar circles (c31) -/

theorem c31_equiv : c31 ↔ Blind.c31 := by
  unfold c31 Blind.c31 Blind.IsSimilarity
  constructor
  · intro h o₁ o₂ r₁ r₂ h1 h2
    obtain ⟨f, k, hk, hd, hf⟩ := h o₁ o₂ r₁ r₂ h1 h2
    exact ⟨f, ⟨k, hk, hd⟩, hf⟩
  · intro h c c' r r' h1 h2
    obtain ⟨f, ⟨k, hk, hd⟩, hf⟩ := h c c' r r' h1 h2
    exact ⟨f, k, hk, hd, hf⟩

/-! ## The horn angle (c32) -/

lemma dist_ray_sq (A O d : Pt) (t : ℝ) :
    dist (A + t • d) O ^ 2 = dist A O ^ 2 + 2 * t * inner ℝ (A - O) d + t ^ 2 * ‖d‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, show A + t • d - O = (A - O) + t • d by abel, norm_add_sq_real,
    norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem c32_equiv : c32 ↔ Blind.c32 := by
  unfold c32 Blind.c32
  constructor
  · intro H o a d r hr hoa hin
    have hne : o ≠ a := by rintro rfl; simp at hoa; linarith
    obtain ⟨ε, hε, hH⟩ := H o a (a + d) hne (by simpa using hin)
    refine ⟨ε / 2, by positivity, ?_⟩
    have := hH (ε / 2) (by positivity) (by linarith)
    rw [Metric.mem_ball]
    simp only [add_sub_cancel_left] at this
    rw [dist_comm a o, hoa] at this
    exact this
  · intro H O A P hOA hin
    have hr : 0 < dist O A := dist_pos.2 hOA
    obtain ⟨t0, ht0, hball⟩ := H O A (P - A) (dist O A) hr rfl hin
    rw [Metric.mem_ball] at hball
    refine ⟨t0, ht0, fun t ht htt => ?_⟩
    have e0 := dist_ray_sq A O (P - A) t0
    have e1 := dist_ray_sq A O (P - A) t
    have hip : inner ℝ (A - O) (P - A) = -inner ℝ (P - A) (O - A) := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    rw [hip] at e0 e1
    have q0 : dist (A + t0 • (P - A)) O ^ 2 < dist A O ^ 2 := by
      rw [dist_comm A O]; exact pow_lt_pow_left₀ hball dist_nonneg two_ne_zero
    set ip := inner ℝ (P - A) (O - A)
    set n := ‖P - A‖ ^ 2
    have hn : 0 ≤ n := by positivity
    have h1 : t0 * n < 2 * ip := by nlinarith
    have h2 : t * n ≤ t0 * n := mul_le_mul_of_nonneg_right htt.le hn
    have h3 : t ^ 2 * n - 2 * t * ip < 0 := by nlinarith
    have q1 : dist (A + t • (P - A)) O ^ 2 < dist A O ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg q1

/-! ## Triangle inequality (c34) -/

theorem c34_equiv : c34 ↔ Blind.c34 := by
  unfold c34 Blind.c34 BookI.Prop20 Blind.Tri
  constructor
  · intro h a b c hT
    obtain ⟨h1, h2, h3⟩ := h a b c hT
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [dist_comm a b, dist_comm b c, dist_comm c a]
  · intro h A B C hT
    obtain ⟨h1, h2, h3⟩ := h A B C hT
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [dist_comm A B, dist_comm B C, dist_comm C A]

/-! ## The straight line is the least of lines with the same ends (c07) -/

private lemma c07_lineMap_var {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) :
    eVariationOn (fun t : ℝ => AffineMap.lineMap p q t) (Set.Icc 0 1) ≤ edist p q := by
  have h1 := ((lipschitzWith_lineMap (𝕜 := ℝ) p q).lipschitzOnWith (s := Set.univ)).comp_eVariationOn_le
    (g := id) (s := Set.Icc (0 : ℝ) 1) (Set.mapsTo_univ _ _)
  have h2 : eVariationOn (id : ℝ → ℝ) (Set.Icc 0 1) = ENNReal.ofReal 1 := by
    have := (monotone_id.monotoneOn (Set.Icc (0 : ℝ) 1)).eVariationOn_eq (a := 0) (b := 1)
      (by simp) (by simp)
    simpa using this
  calc eVariationOn (fun t : ℝ => AffineMap.lineMap p q t) (Set.Icc 0 1)
        = eVariationOn ((AffineMap.lineMap p q : ℝ → EuclideanSpace ℝ (Fin n)) ∘ id) (Set.Icc 0 1) := rfl
    _ ≤ _ := h1
    _ = edist p q := by
      rw [h2, ENNReal.ofReal_one, mul_one]
      first | exact (edist_nndist p q).symm | exact (edist_nnDist p q).symm | exact (edist_nndist p q) | rfl

theorem c07_equiv : c07 ↔ Blind.c07 := by
  unfold c07 Blind.c07
  constructor
  · intro H n p q γ hγ h0 h1
    refine (c07_lineMap_var p q).trans ?_
    by_cases hpq : p = q
    · subst hpq; simp
    · exact H n p q γ hpq hγ h0 h1
  · intro H n P Q γ _ hγ h0 h1
    refine le_trans ?_ (H n P Q γ hγ h0 h1)
    have := eVariationOn.edist_le (fun t : ℝ => AffineMap.lineMap P Q t)
      (Set.left_mem_Icc.2 (zero_le_one (α := ℝ))) (Set.right_mem_Icc.2 (zero_le_one (α := ℝ)))
    simpa using this

/-! ## Right-angled triangles (c13) -/

theorem c13_equiv : c13 ↔ Blind.c13 := by
  have key : ∀ A B C : Pt, Ha.isoT A B C ↔ Blind.Isosceles A B C := by
    intro A B C
    unfold Ha.isoT Blind.Isosceles Blind.Equilateral
    exact iso_iff _ _ _
  unfold c13 Blind.c13
  simp only [key]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun a b c hT hR => (h3 a b c hT hR).2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun a b c hT hR => ⟨?_, h3 a b c hT hR⟩⟩
    have hne := h3 a b c hT hR
    clear h1 h2 h3 key
    unfold Blind.Isosceles Ha.scalT
    rcases em (dist a b = dist b c ∨ dist b c = dist c a ∨ dist c a = dist a b) with h | h
    · exact Or.inl ⟨h, hne⟩
    · push_neg at h; exact Or.inr h

/-! ## Isoperimetry in the plane (c19) and sections of a cone (c22): the same statements -/

theorem c19_equiv : c19 ↔ Blind.c19 := Iff.rfl

theorem c22_equiv : c22 ↔ Blind.c22 := Iff.rfl

/-! ## Pythagoras (c35) -/

private lemma c35_sq (X Y : Pt) :
    dist X (X + Blind.J (Y - X)) = dist (X + Blind.J (Y - X)) (Y + Blind.J (Y - X)) ∧
    dist (X + Blind.J (Y - X)) (Y + Blind.J (Y - X)) = dist (Y + Blind.J (Y - X)) Y ∧
    dist (Y + Blind.J (Y - X)) Y = dist Y X ∧
    ∠ Y X (X + Blind.J (Y - X)) = π / 2 ∧ ∠ X (X + Blind.J (Y - X)) (Y + Blind.J (Y - X)) = π / 2 ∧
    ∠ (X + Blind.J (Y - X)) (Y + Blind.J (Y - X)) Y = π / 2 ∧ ∠ (Y + Blind.J (Y - X)) Y X = π / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | rw [Ha.dist_iff] | rw [Ha.pang_eq']
  all_goals simp [Blind.J]; ring

private lemma c35_area (X Y : Pt) : area (Blind.sqOn X Y) = dist X Y ^ 2 := by
  unfold Blind.sqOn
  rw [show ({X, Y, Y + Blind.J (Y - X), X + Blind.J (Y - X)} : Set Pt) =
      {X, X + Blind.J (Y - X), Y + Blind.J (Y - X), Y} by ext; simp; tauto]
  exact BookI.Prop47to48Aux.area_square_on (c35_sq X Y)

private lemma c35_swap {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : AffineIndependent ℝ ![b, a, c] := by
  rw [affineIndependent_iff_not_collinear_set] at h ⊢
  rwa [Set.insert_comm]

theorem c35_equiv : c35 ↔ Blind.c35 := by
  unfold c35 BookI.Prop47 Blind.c35 Blind.Tri
  constructor
  · intro H a b c hT hR
    have := H b a c _ _ _ _ _ _ (c35_swap hT) hR (c35_sq a c) (c35_sq a b) (c35_sq b c)
    rw [BookI.Prop47to48Aux.area_square_on (c35_sq a c), BookI.Prop47to48Aux.area_square_on (c35_sq a b),
      BookI.Prop47to48Aux.area_square_on (c35_sq b c)] at this
    rw [c35_area, c35_area, c35_area]
    linarith
  · intro H A B C D E F G Hh K hT hR hBC hBA hAC
    rw [BookI.Prop47to48Aux.area_square_on hBC, BookI.Prop47to48Aux.area_square_on hBA,
      BookI.Prop47to48Aux.area_square_on hAC]
    have := H B A C (c35_swap hT) hR
    rw [c35_area, c35_area, c35_area] at this
    linarith

/-! ## Common notions 1, 5, 6 (c40, c45, c46): magnitudes of Book I and positive reals -/

private lemma cn_sum_pos {α : Type*} (L : List α) (f : α → ℝ) (hL : L ≠ []) (hf : ∀ x ∈ L, 0 < f x) :
    0 < (L.map f).sum := by
  apply List.sum_pos
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hf x hx
  · simpa using hL

private lemma cn_len_pos {L : List (Pt × Pt)} (h : BookI.SumOfLines L) : 0 < BookI.sumLength L :=
  cn_sum_pos L _ h.1 fun s hs => dist_pos.2 (h.2 s hs)

private lemma cn_ang_pos {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : 0 < ∠ A B C :=
  (Hb.angles h).2.1

private lemma cn_angs_pos {L : List (Pt × Pt × Pt)} (h : BookI.SumOfAngles L) : 0 < BookI.sumAngle L :=
  cn_sum_pos L _ h.1 fun t ht => cn_ang_pos (h.2 t ht)

private lemma cn_fig_pos {X : Set Pt} (h : BookI.RectilinealFigure X) : 0 < area X := by
  obtain ⟨L, hL, hT, rfl⟩ := h
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil L hL
  have h1 : 0 < area (convexHull ℝ {t.1, t.2.1, t.2.2}) := by
    rw [BookI.Prop43to46Aux.area_tri (hT t ht)]
    have := BookI.Prop43to46Aux.affInd_iff.1 (hT t ht)
    positivity
  have hc : IsCompact (⋃ s ∈ L, convexHull ℝ ({s.1, s.2.1, s.2.2} : Set Pt)) := by
    apply Set.Finite.isCompact_biUnion L.finite_toSet
    intro s _
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite ({s.1, s.2.1, s.2.2} : Set Pt))
  unfold area at h1 ⊢
  exact lt_of_lt_of_le h1 (ENNReal.toReal_mono hc.measure_lt_top.ne (MeasureTheory.measure_mono
    (Set.subset_iUnion₂ (s := fun s (_ : s ∈ L) => convexHull ℝ ({s.1, s.2.1, s.2.2} : Set Pt)) t ht)))

private lemma cn_d (x : ℝ) (hx : 0 ≤ x) : dist (0 : Pt) (!₂[x, 0]) = x := by
  have h' : dist (0 : Pt) (!₂[x, 0]) ^ 2 = x ^ 2 := by rw [Ha.distsq]; simp
  exact (pow_left_inj₀ dist_nonneg hx two_ne_zero).1 h'

private lemma cn_ne (x : ℝ) (hx : 0 < x) : (0 : Pt) ≠ !₂[x, 0] := by
  intro h
  have := cn_d x hx.le
  rw [← h, dist_self] at this
  linarith

theorem c40_equiv : c40 ↔ Blind.c40 := by
  unfold c40 BookI.CommonNotion1 Blind.c40
  constructor
  · intro hM a b c ha hb hc hac hbc
    have := hM.1 0 (!₂[a, 0]) 0 (!₂[b, 0]) 0 (!₂[c, 0]) (cn_ne a ha) (cn_ne b hb) (cn_ne c hc)
      (by rw [cn_d a ha.le, cn_d c hc.le, hac]) (by rw [cn_d b hb.le, cn_d c hc.le, hbc])
    rwa [cn_d a ha.le, cn_d b hb.le] at this
  · intro hB
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (dist_pos.2 h1) (dist_pos.2 h2) (dist_pos.2 h3) e1 e2
    · intro _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (cn_len_pos h1) (cn_len_pos h2) (cn_len_pos h3) e1 e2
    · intro _ _ _ _ _ _ _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (cn_ang_pos h1) (cn_ang_pos h2) (cn_ang_pos h3) e1 e2
    · intro _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (cn_angs_pos h1) (cn_angs_pos h2) (cn_angs_pos h3) e1 e2
    · intro _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (cn_fig_pos h1) (cn_fig_pos h2) (cn_fig_pos h3) e1 e2

theorem c45_equiv : c45 ↔ Blind.c45 := by
  unfold c45 BookI.CommonNotion5 Blind.c45
  constructor
  · intro hM a b c ha hb hc hac hbc
    have := hM.1 0 (!₂[a, 0]) 0 (!₂[b, 0]) 0 (!₂[c, 0]) (cn_ne a ha) (cn_ne b hb) (cn_ne c hc)
      (by rw [cn_d a ha.le, cn_d c hc.le, hac]) (by rw [cn_d b hb.le, cn_d c hc.le, hbc])
    rwa [cn_d a ha.le, cn_d b hb.le] at this
  · intro hB
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (dist_pos.2 h1) (dist_pos.2 h2) (dist_pos.2 h3) e1 e2
    · intro _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (cn_len_pos h1) (cn_len_pos h2) (cn_len_pos h3) e1 e2
    · intro _ _ _ _ _ _ _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (cn_ang_pos h1) (cn_ang_pos h2) (cn_ang_pos h3) e1 e2
    · intro _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (cn_angs_pos h1) (cn_angs_pos h2) (cn_angs_pos h3) e1 e2
    · intro _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (cn_fig_pos h1) (cn_fig_pos h2) (cn_fig_pos h3) e1 e2

theorem c46_equiv : c46 ↔ Blind.c46 := by
  unfold c46 BookI.CommonNotion6 Blind.c46
  constructor
  · intro hM a b c ha hb hc hac hbc
    have := hM.1 0 (!₂[a, 0]) 0 (!₂[b, 0]) 0 (!₂[c, 0]) (cn_ne a ha) (cn_ne b hb) (cn_ne c hc)
      (by rw [cn_d a ha.le, cn_d c hc.le, hac]; ring) (by rw [cn_d b hb.le, cn_d c hc.le, hbc]; ring)
    rwa [cn_d a ha.le, cn_d b hb.le] at this
  · intro hB
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (dist_pos.2 h1) (dist_pos.2 h2) (dist_pos.2 h3) (by linarith) (by linarith)
    · intro _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (cn_len_pos h1) (cn_len_pos h2) (cn_len_pos h3) (by linarith) (by linarith)
    · intro _ _ _ _ _ _ _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (cn_ang_pos h1) (cn_ang_pos h2) (cn_ang_pos h3) (by linarith) (by linarith)
    · intro _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (cn_angs_pos h1) (cn_angs_pos h2) (cn_angs_pos h3) (by linarith) (by linarith)
    · intro _ _ _ h1 h2 h3 e1 e2
      exact hB _ _ _ (cn_fig_pos h1) (cn_fig_pos h2) (cn_fig_pos h3) (by linarith) (by linarith)

end OldestOpen.Listed.r3u46
