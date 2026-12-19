import OldestOpen.Listed.r3u09a
import OldestOpen.Listed.r3u09b
import OldestOpen.Fidelity.r3u09Blind

/-!
# Unit r3u09: main statements against blind statements

Each `<name>_equiv` turns one statement into the other.
-/

namespace OldestOpen.Listed.r3u09.Fid

open OldestOpen.Euclid OldestOpen.Euclid.BookI.Prop39to42Aux MeasureTheory EuclideanGeometry AffineSubspace
open OldestOpen.Listed.r3u09
open scoped Affine

abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma cg_eq (s : Set Pt) : Ha.cg s = Blind.cog s := by
  rw [Ha.cg, setAverage_eq]; rfl

lemma fig_iff (s : Set Pt) : Ha.Fig s ↔ Blind.Body s := by
  constructor
  · rintro ⟨m, b, h⟩; exact ⟨m, b, (ENNReal.toReal_pos_iff.1 h).1⟩
  · rintro ⟨m, b, h⟩; exact ⟨m, b, ENNReal.toReal_pos h.ne' b.measure_lt_top.ne⟩

lemma sim3 {p q r p' q' r' : Pt} (k : ℝ) (hk : 0 < k) (h1 : dist p' q' = k * dist p q)
    (h2 : dist q' r' = k * dist q r) (h3 : dist r' p' = k * dist r p) :
    Similar ![p, q, r] ![p', q', r'] := by
  have e : ∀ {x y x' y' : Pt}, dist x' y' = k * dist x y → dist x y = k⁻¹ * dist x' y' := fun h => by
    rw [h]; field_simp
  have h1' : dist q' p' = k * dist q p := by rw [dist_comm, h1, dist_comm]
  have h2' : dist r' q' = k * dist r q := by rw [dist_comm, h2, dist_comm]
  have h3' : dist p' r' = k * dist p r := by rw [dist_comm, h3, dist_comm]
  rw [similar_iff_exists_pos_dist_eq]
  refine ⟨k⁻¹, inv_pos.2 hk, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [e h1, e h1', e h2, e h2', e h3, e h3']

lemma simtri_iff {a b c a' b' c' : Pt} (h : AffineIndependent ℝ ![a, b, c]) :
    Ha.SimTri a b c a' b' c' ↔ Blind.SimTri a b c a' b' c' := by
  constructor
  · rintro ⟨k, hk, h1, h2, h3⟩
    have h1' : dist b' a' = k * dist b a := by rw [dist_comm, h1, dist_comm]
    have h2' : dist c' b' = k * dist c b := by rw [dist_comm, h2, dist_comm]
    have h3' : dist a' c' = k * dist a c := by rw [dist_comm, h3, dist_comm]
    have s1 : Similar ![b, a, c] ![b', a', c'] := sim3 k hk h1' h3' h2'
    have s2 : Similar ![a, b, c] ![a', b', c'] := sim3 k hk h1 h2 h3
    have s3 : Similar ![a, c, b] ![a', c', b'] := sim3 k hk h3' h2' h1'
    exact ⟨s1.angle_eq, s2.angle_eq, s3.angle_eq⟩
  · rintro ⟨_, h2, h3⟩
    have hs := similar_of_angle_angle (affineIndependent_iff_not_collinear_set.1 h) h2
      (by rw [angle_comm, h3, angle_comm])
    obtain ⟨r, hr, hd⟩ := similar_iff_exists_pos_dist_eq.1 hs
    have e01 := hd 0 1; have e12 := hd 1 2; have e20 := hd 2 0
    simp at e01 e12 e20
    refine ⟨r⁻¹, inv_pos.2 hr, ?_, ?_, ?_⟩
    · rw [e01]; field_simp
    · rw [e12]; field_simp
    · rw [e20]; field_simp

lemma sq_iff (P Q R S : Pt) : Ha.IsSquare P Q R S ↔ Blind.Square P Q R S := by
  constructor
  · rintro ⟨hne, hd, ha, rfl⟩
    have i0 := Ha.ang_right.1 ha
    have d1 : dist Q (Q + S - P) = dist P S := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    have d2 : dist (Q + S - P) S = dist P Q := by
      rw [dist_comm P Q, dist_eq_norm, dist_eq_norm]; congr 1; abel
    refine ⟨hne, by rw [d1, hd], by rw [d1, d2, hd], by rw [d2, hd, dist_comm], ?_, ?_, ?_, ?_⟩
    · rw [Ha.ang_right]; rw [Ha.inner_c] at i0 ⊢; simp at i0 ⊢; linarith
    · rw [Ha.ang_right]; rw [Ha.inner_c] at i0 ⊢; simp at i0 ⊢; linarith
    · rw [Ha.ang_right]; rw [Ha.inner_c] at i0 ⊢; simp at i0 ⊢; linarith
    · rw [angle_comm]; exact ha
  · rintro ⟨hne, d1, d2, d3, a1, a2, a3, a4⟩
    have hd : dist P Q = dist P S := by rw [d1, d2, d3, dist_comm]
    refine ⟨hne, hd, by rw [angle_comm]; exact a4, ?_⟩
    have A := Ha.ang_right.1 a4; have D := Ha.ang_right.1 a3
    rw [Ha.inner_c] at A D; simp at A D
    have B := congrArg (· ^ 2) d1; have C := congrArg (· ^ 2) hd
    simp only [Ha.dist_sq'] at B C
    have hz : (R 0 - Q 0 - (S 0 - P 0)) ^ 2 + (R 1 - Q 1 - (S 1 - P 1)) ^ 2 = 0 := by
      linear_combination 2 * D + 2 * A - B + C
    have q0 := sq_nonneg (R 0 - Q 0 - (S 0 - P 0))
    have q1 := sq_nonneg (R 1 - Q 1 - (S 1 - P 1))
    have z0 : R 0 - Q 0 - (S 0 - P 0) = 0 := by nlinarith
    have z1 : R 1 - Q 1 - (S 1 - P 1) = 0 := by nlinarith
    ext i; fin_cases i <;> simp <;> linarith

/-! ## Plane Equilibria I -/

theorem c01_equiv : c01 ↔ Blind.c01 := by
  constructor
  · intro h s t C hs ht hd hirr hb hr
    have := h s t ((fig_iff s).2 hs) ((fig_iff t).2 ht)
      (by rw [Set.disjoint_iff_inter_eq_empty.1 hd]; simp) hirr C
      (by rw [cg_eq, cg_eq]; exact hb) (by rw [cg_eq, cg_eq]; exact hr)
    rwa [cg_eq] at this
  · intro h A B hA hB hAB hirr o ho hr
    have hsub : B \ A ⊆ B := Set.sdiff_subset
    have hnull : volume (B \ (B \ A)) = 0 := by
      rw [show B \ (B \ A) = A ∩ B by ext x; simp only [Set.mem_diff, Set.mem_inter_iff]; tauto]
      exact hAB
    obtain ⟨hcg, harea⟩ := Ha.cg_ae hsub hnull
    have hB' : Ha.Fig (B \ A) := ⟨hB.1.diff hA.1, hB.2.1.subset hsub, harea ▸ hB.2.2⟩
    have hU : A ∪ B \ A = A ∪ B := Set.union_diff_self
    have := h A (B \ A) o ((fig_iff A).1 hA) ((fig_iff _).1 hB') Set.disjoint_sdiff_right
      (by rw [harea]; exact hirr) (by rw [← cg_eq, ← cg_eq, hcg]; exact ho)
      (by rw [← cg_eq, ← cg_eq, hcg, harea]; exact hr)
    rwa [← cg_eq, hU] at this

theorem c02_equiv : c02 ↔ Blind.c02 := by
  constructor
  · intro h W R hW hR hRW hD hne
    have := h W R ((fig_iff W).2 hW) ((fig_iff R).2 hR) hRW ((fig_iff _).2 hD).2.2
      (by rw [cg_eq, cg_eq]; exact hne)
    simp only [cg_eq] at this
    rw [dist_comm (Blind.cog (W \ R)), dist_comm (Blind.cog W) (Blind.cog R)]; exact this
  · intro h W R hW hR hRW hD hne
    have hD' : Ha.Fig (W \ R) := ⟨hW.1.diff hR.1, hW.2.1.subset Set.sdiff_subset, hD⟩
    have := h W R ((fig_iff W).1 hW) ((fig_iff R).1 hR) hRW ((fig_iff _).1 hD')
      (by rw [← cg_eq, ← cg_eq]; exact hne)
    simp only [← cg_eq] at this
    rw [dist_comm (Ha.cg W) (Ha.cg (W \ R)), dist_comm (Ha.cg R)]; exact this

theorem c03_equiv : c03 ↔ Blind.c03 := by
  constructor
  · intro h a b c hT
    have := h a b c (a - b + c) hT (by abel)
    rwa [cg_eq] at this
  · intro h a b c d hT hd
    have : d = a - b + c := by rw [show a - b + c = c - (b - a) by abel, hd]; abel
    subst this
    have := h a b c hT
    rwa [← cg_eq] at this

theorem c04_equiv : c04 ↔ Blind.c04 := by
  constructor
  · intro h a b c hT
    have := h a b c (a - b + c) hT (by abel)
    rwa [cg_eq] at this
  · intro h a b c d hT hd
    have : d = a - b + c := by rw [show a - b + c = c - (b - a) by abel, hd]; abel
    subst this
    have := h a b c hT
    rwa [← cg_eq] at this

theorem c06_equiv : c06 ↔ Blind.c06 := by
  constructor
  · intro h a b c a' b' c' hT hT' hs hg
    have := h a b c a' b' c' hT hT' ((simtri_iff hT).2 hs) (by rw [cg_eq]; exact hg)
    rwa [cg_eq] at this
  · intro h a b c a' b' c' hT hT' hs hg
    have := h a b c a' b' c' hT hT' ((simtri_iff hT).1 hs) (by rw [← cg_eq]; exact hg)
    rwa [← cg_eq] at this

theorem c07_equiv : c07 ↔ Blind.c07 := by
  simp only [c07, Blind.c07, Blind.Tri, cg_eq]

theorem c08_equiv : c08 ↔ Blind.c08 := by
  simp only [c08, Blind.c08, Blind.Tri, cg_eq]

theorem c09_equiv : c09 ↔ Blind.c09 := by
  constructor
  · intro h a b c k hT hk0 hk1
    intro d G
    have hai : AffineIndependent ℝ ![b, c, d] := by
      apply ai_of_cross_ne_zero
      have e : cross (b - c) (d - c) = cross (a - b) (c - b) := by
        simp only [d, cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e]; exact cross_ne_zero_of_ai hT
    have := h b c d a hai k hk0 hk1 (by show a + k • (c - b) - a = k • (c - b); abel)
    have hset : ({b, c, d, a} : Set Pt) = {a, b, c, d} := by ext; simp; tauto
    rw [hset, cg_eq] at this; exact this
  · intro h a b c d hT r hr0 hr1 hcd
    have hd : d = c - r • (b - a) := by rw [← hcd]; abel
    have hc : d + r • (b - a) = c := by rw [hd]; abel
    have hai : Blind.Tri d a b := by
      apply ai_of_cross_ne_zero
      have e : cross (d - a) (b - a) = cross (a - b) (c - b) := by
        rw [hd]; simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e]; exact cross_ne_zero_of_ai hT
    have := h d a b r hai hr0 hr1
    simp only [hc] at this
    have hset : ({d, a, b, c} : Set Pt) = {a, b, c, d} := by ext; simp; tauto
    rw [hset, ← cg_eq] at this; exact this

/-! ## Plane Equilibria II -/

theorem c18_equiv : c18 ↔ Blind.c18 := by
  constructor
  · intro h a b c d x y hd hc hb hab h1 h2 hx hy h3 h4
    have q1 : 1 < b / c := by rw [← h1]; exact (one_lt_div hb).2 hab
    have hcb : c < b := (one_lt_div hc).1 q1
    have q2 : 1 < c / d := by rw [← h2]; exact q1
    have hdc : d < c := (one_lt_div hd).1 q2
    exact h a b c d x y hd hdc hcb hab h1 h2 hx hy h3 h4
  · intro h a b c d x y hd hdc hcb hba h1 h2 hx hy h3 h4
    exact h a b c d x y hd (by linarith) (by linarith) hba h1 h2 hx hy h3 h4

theorem c20_equiv : c20 ↔ Blind.c20 := Iff.rfl

/-! ## Stomachion -/

theorem c22_equiv : c22 ↔ Blind.c22 := by
  constructor
  · intro h Γ B E Z K H hΓB hd ha hZ hK h1 h2
    exact h Γ E Z B K H ⟨fun hΓE => hΓB (dist_eq_zero.1 (by rw [← hd, hΓE, dist_self])), hd, ha, hZ⟩
      hK h1 h2
  · rintro h Γ E Z B K H ⟨hΓE, hd, ha, hZ⟩ hK h1 h2
    exact h Γ B E Z K H (fun hΓB => hΓE (dist_eq_zero.1 (by rw [hd, hΓB, dist_self]))) hd ha hZ hK h1 h2

theorem c23_equiv : c23 ↔ Blind.c23 := by
  constructor
  · intro h Γ B E Z K H X hΓB hd ha hZ hK h1 h2 hX
    exact h Γ E Z B K H X ⟨fun hΓE => hΓB (dist_eq_zero.1 (by rw [← hd, hΓE, dist_self])), hd, ha, hZ⟩
      hK h1 h2 hX
  · rintro h Γ E Z B K H X ⟨hΓE, hd, ha, hZ⟩ hK h1 h2 hX
    exact h Γ B E Z K H X (fun hΓB => hΓE (dist_eq_zero.1 (by rw [hd, hΓB, dist_self]))) hd ha hZ hK h1 h2
      hX

lemma ne_of_par {E Z B Γ : Pt} (hΓB : Γ ≠ B) (hpar : line[ℝ, E, Z] ∥ line[ℝ, B, Γ]) : E ≠ Z := by
  rintro rfl
  have h := hpar.direction_eq
  rw [direction_affineSpan, direction_affineSpan, Set.pair_eq_singleton, vectorSpan_singleton,
    vectorSpan_pair, eq_comm, Submodule.span_singleton_eq_bot, vsub_eq_sub, sub_eq_zero] at h
  exact hΓB h.symm

theorem c24_equiv : c24 ↔ Blind.c24 := by
  constructor
  · intro h Γ A B Δ E Z hΓB ha hd hΔ hE hZ hpar
    have := h Γ A Δ B E Z hΓB (by rw [angle_comm]; exact ha) hΔ hd hE hZ (ne_of_par hΓB hpar) hpar
    rwa [sq_iff, sq_iff] at this
  · intro h Γ A Δ B E Z hΓB ha hΔ hd hE hZ _ hpar
    have := h Γ A B Δ E Z hΓB (by rw [angle_comm]; exact ha) hd hΔ hE hZ hpar
    rwa [sq_iff, sq_iff]

theorem c25_equiv : c25 ↔ Blind.c25 := by
  constructor
  · intro h Γ A B Δ E H Θ hΓB ha hd hΔ hE h1 h2 hΘ
    obtain ⟨x, y, z⟩ := h Γ A Δ B E H Θ hΓB (by rw [angle_comm]; exact ha) hΔ hd hE h1 h2 hΘ
    exact ⟨by rw [angle_comm]; exact x, z, by rw [angle_comm]; exact y⟩
  · intro h Γ A Δ B E H Θ hΓB ha hΔ hd hE h1 h2 hΘ
    obtain ⟨x, y, z⟩ := h Γ A B Δ E H Θ hΓB (by rw [angle_comm]; exact ha) hd hΔ hE h1 h2 hΘ
    exact ⟨by rw [angle_comm]; exact x, by rw [angle_comm]; exact z, y⟩

/-! ## Floating Bodies -/

theorem c26_equiv : c26 ↔ Blind.c26 := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  constructor
  · intro h S O hP
    apply h S O
    intro n hn
    have key : ∀ p, p ∈ AffineSubspace.mk' O (ℝ ∙ n)ᗮ ↔ inner ℝ (p - O) n = 0 := by
      intro p
      rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      rfl
    obtain ⟨r, hr, hS⟩ := hP (AffineSubspace.mk' O (ℝ ∙ n)ᗮ) (AffineSubspace.self_mem_mk' _ _)
      (by rw [AffineSubspace.direction_mk']; exact Submodule.finrank_orthogonal_span_singleton hn)
    refine ⟨r, hr, ?_⟩
    ext p
    have := Set.ext_iff.1 hS p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, Metric.mem_sphere] at this ⊢
    rw [key] at this; tauto
  · intro h S O hn
    apply h S O
    intro P hO hP
    set D := P.direction
    have hD : Module.finrank ℝ Dᗮ = 1 := by
      have := Submodule.finrank_add_finrank_orthogonal D
      rw [hP, finrank_euclideanSpace, Fintype.card_fin] at this; omega
    obtain ⟨n, hnD, hn0⟩ : ∃ n ∈ Dᗮ, n ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot (by
      intro h0; rw [h0, finrank_bot] at hD; omega)
    have hspan : (ℝ ∙ n) = Dᗮ := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).2 hnD) (by rw [finrank_span_singleton hn0, hD])
    have key : ∀ p, p ∈ P ↔ inner ℝ (p - O) n = 0 := by
      intro p
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hO]
      change p -ᵥ O ∈ D ↔ _
      rw [← Submodule.orthogonal_orthogonal D,
        ← hspan, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]; rfl
    obtain ⟨r, hr, hS⟩ := hn n hn0
    refine ⟨r, hr, ?_⟩
    ext p
    have := Set.ext_iff.1 hS p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, Metric.mem_sphere] at this ⊢
    rw [key]; tauto

theorem c34_equiv : c34 ↔ Blind.c34 := by
  constructor
  · intro h O₁ O₂ r₁ r₂ h1 h2 h3 h4
    obtain ⟨m, t, ρ, hm, hρ, hs⟩ := h O₁ O₂ r₁ r₂ h1 h2 h4 h3
    refine ⟨m, ρ, hρ, ?_, hs⟩
    have := smul_vsub_vadd_mem_affineSpan_pair (k := ℝ) t O₁ O₂
    rw [hm, add_comm]; exact this
  · intro h c₁ c₂ r₁ r₂ h1 h2 h3 h4
    obtain ⟨C, ρ, hρ, hC, hs⟩ := h c₁ c₂ r₁ r₂ h1 h2 h4 h3
    rw [show C = (C - c₁) +ᵥ c₁ by simp, vadd_left_mem_affineSpan_pair] at hC
    obtain ⟨t, ht⟩ := hC
    refine ⟨C, t, ρ, ?_, hρ, hs⟩
    rw [vsub_eq_sub] at ht; rw [ht]; abel

lemma norm_rej (x e : E3) (he : ‖e‖ = 1) :
    ‖x - (inner ℝ x e) • e‖ ^ 2 = ‖x‖ ^ 2 - inner ℝ x e ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]; ring

lemma surf_eq (V e : E3) (ℓ : ℝ) (he : ‖e‖ = 1) : Hb.surfParab V e ℓ = Blind.conoidSurf V e ℓ := by
  ext p; simp only [Hb.surfParab, Blind.conoidSurf, Set.mem_ofPred_eq, norm_rej _ _ he]

lemma seg_eq (V e : E3) (ℓ : ℝ) (n : E3) (c : ℝ) (he : ‖e‖ = 1) :
    Hb.segParab V e ℓ n c = Blind.conoidSeg V e ℓ n c := by
  ext p; simp only [Hb.segParab, Blind.conoidSeg, Hb.solidParab, Blind.conoidSolid, Set.mem_inter_iff,
    Set.mem_ofPred_eq, norm_rej _ _ he]

lemma ax1 {V e n T : E3} {ℓ c t : ℝ} (he : ‖e‖ = 1) (hn : 0 < inner ℝ n e)
    (h : Hb.SegAxis V e ℓ n c T t) : Blind.SegAxis V e ℓ n c T (T + t • e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [surf_eq _ _ _ he] at h1 h2
  refine ⟨h1, h2, ?_, ⟨t, rfl⟩, h4⟩
  rw [inner_add_left, real_inner_smul_left] at h4
  have : 0 < t * inner ℝ e n := mul_pos h3 (by rw [real_inner_comm]; exact hn)
  linarith

lemma ax2 {V e n T B : E3} {ℓ d : ℝ} (he : ‖e‖ = 1) (hn : 0 < inner ℝ n e)
    (h : Blind.SegAxis V e ℓ n d T B) : ∃ t : ℝ, B = T + t • e ∧ Hb.SegAxis V e ℓ n d T t := by
  obtain ⟨h1, h2, h3, ⟨t, rfl⟩, h5⟩ := h
  refine ⟨t, rfl, by rw [surf_eq _ _ _ he]; exact h1, by rw [surf_eq _ _ _ he]; exact h2, ?_, h5⟩
  rw [inner_add_left, real_inner_smul_left] at h5
  have hen : 0 < inner ℝ e n := by rw [real_inner_comm]; exact hn
  by_contra ht; push_neg at ht; nlinarith

lemma dist_ax (T u : E3) (t : ℝ) (hu : ‖u‖ = 1) : dist T (T + t • u) ^ 2 = t ^ 2 := by
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]

theorem c40_equiv : c40 ↔ Blind.c40 := by
  constructor
  · intro h V u c n d T B hu hc hn hax
    obtain ⟨t, rfl, hax'⟩ := ax2 hu hn hax
    have := h V u c n d T t hu hc hn hax'
    rw [show Blind.cog (Blind.conoidSeg V u c n d) = Hb.centroid (Hb.segParab V u c n d) by
      rw [seg_eq _ _ _ _ _ hu]; rfl, this]
    module
  · intro h V e ℓ n c T t he hℓ hn hax
    have := h V e ℓ n c T (T + t • e) he hℓ hn (ax1 he hn hax)
    rw [show Hb.centroid (Hb.segParab V e ℓ n c) = Blind.cog (Blind.conoidSeg V e ℓ n c) by
      rw [seg_eq _ _ _ _ _ he]; rfl, this]
    module

theorem c44_equiv : c44 ↔ Blind.c44 := by
  constructor
  · intro h V u c n₁ d₁ T₁ B₁ n₂ d₂ T₂ B₂ hu hc hn₁ hn₂ ha₁ ha₂
    obtain ⟨t₁, rfl, ha₁'⟩ := ax2 hu hn₁ ha₁
    obtain ⟨t₂, rfl, ha₂'⟩ := ax2 hu hn₂ ha₂
    have := h V u c n₁ n₂ d₁ d₂ T₁ T₂ t₁ t₂ hu hc hn₁ hn₂ ha₁' ha₂'
    rw [seg_eq _ _ _ _ _ hu, seg_eq _ _ _ _ _ hu] at this
    rw [this, dist_ax _ _ _ hu, dist_ax _ _ _ hu]
  · intro h V e ℓ n₁ n₂ c₁ c₂ T₁ T₂ t₁ t₂ he hℓ hn₁ hn₂ ha₁ ha₂
    have := h V e ℓ n₁ c₁ T₁ (T₁ + t₁ • e) n₂ c₂ T₂ (T₂ + t₂ • e) he hℓ hn₁ hn₂ (ax1 he hn₁ ha₁)
      (ax1 he hn₂ ha₂)
    rw [← seg_eq _ _ _ _ _ he, ← seg_eq _ _ _ _ _ he, dist_ax _ _ _ he, dist_ax _ _ _ he] at this
    exact this

end OldestOpen.Listed.r3u09.Fid
