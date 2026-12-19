import OldestOpen.Listed.r3u05a
import OldestOpen.Listed.r3u05b
import OldestOpen.Fidelity.r3u05Blind

/-!
# r3u05: main statements against the blind ones

Each `<name>_equiv` turns the main statement `OldestOpen.Listed.r3u05.<name>` into the blind statement
`OldestOpen.Listed.r3u05.Blind.<name>` and back. The main file gives a plane as an affine subspace with
two-dimensional direction, the blind file as a point and a nonzero normal; `pl C n` and `plane_eq` pass
between the two.
-/

namespace OldestOpen.Fidelity.r3u05

open EuclideanGeometry OldestOpen.Euclid OldestOpen.Listed.r3u05

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- The plane through `C` with normal `n`, as an affine subspace. -/
noncomputable def pl (C n : V3) : AffineSubspace ℝ V3 :=
  AffineSubspace.mk' C (Submodule.span ℝ {n})ᗮ

lemma dir_pl (C n : V3) : (pl C n).direction = (Submodule.span ℝ {n})ᗮ :=
  AffineSubspace.direction_mk' C _

lemma self_mem_pl (C n : V3) : C ∈ pl C n := AffineSubspace.self_mem_mk' C _

lemma mem_pl {C n X : V3} : X ∈ pl C n ↔ Blind.InPlane C n X := by
  unfold Blind.InPlane
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (self_mem_pl C n) X, dir_pl,
    Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub, real_inner_comm]

lemma mem_dir_pl {C n v : V3} : v ∈ (pl C n).direction ↔ inner ℝ v n = 0 := by
  rw [dir_pl, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]

lemma pl_isPlane {C n : V3} (hn : n ≠ 0) : Ha.IsPlane (pl C n) := by
  unfold Ha.IsPlane
  rw [dir_pl]
  have : Fact (Module.finrank ℝ V3 = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  exact Submodule.finrank_orthogonal_span_singleton hn

lemma perp_pl_iff {C n w : V3} : Ha.Perp (pl C n) w ↔ ∃ t : ℝ, w = t • n := by
  unfold Ha.Perp
  rw [dir_pl]
  have e : (∀ u ∈ (Submodule.span ℝ {n})ᗮ, inner ℝ w u = (0 : ℝ)) ↔
      w ∈ (Submodule.span ℝ {n})ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h u hu; rw [real_inner_comm]; exact h u hu
    · intro h u hu; rw [real_inner_comm]; exact h u hu
  rw [e, Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton]
  constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, ht.symm⟩

lemma notPerp_iff {C n Z : V3} : ¬ Ha.Perp (pl C n) (Z -ᵥ C) ↔ Blind.NotPerp C n Z := by
  rw [perp_pl_iff, vsub_eq_sub, not_exists]
  rfl

lemma plane_eq {S : AffineSubspace ℝ V3} (hS : Ha.IsPlane S) {C : V3} (hC : C ∈ S) :
    ∃ n : V3, n ≠ 0 ∧ S = pl C n := by
  obtain ⟨n, hn1, hn⟩ := Ha.plane_normal hS
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  refine ⟨n, hn0, ?_⟩
  have hle : S.direction ≤ (Submodule.span ℝ {n})ᗮ := by
    intro u hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hn u hu
  have h2 := pl_isPlane (C := C) hn0
  unfold Ha.IsPlane at h2
  rw [dir_pl] at h2
  have hdir : S.direction = (Submodule.span ℝ {n})ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hle ((show Module.finrank ℝ S.direction = 2 from hS).trans h2.symm)
  exact AffineSubspace.ext_of_direction_eq (hdir.trans (dir_pl C n).symm) ⟨C, hC, self_mem_pl C n⟩

lemma onCircle_iff {C n X : V3} {r : ℝ} : Ha.OnCircle (pl C n) C r X ↔ Blind.OnCirc C n r X := by
  unfold Ha.OnCircle Blind.OnCirc
  rw [mem_pl]

lemma opp_eq (O X : V3) : Ha.opp O X = Blind.anti O X := by
  simp only [Ha.opp, Blind.anti, vsub_eq_sub, vadd_eq_add, two_smul]
  abel

lemma opp_opp (O X : V3) : Ha.opp O (Ha.opp O X) = X := by
  simp only [Ha.opp, vsub_eq_sub, vadd_eq_add]
  abel

lemma add_smul_ne {G n : V3} {t : ℝ} (hn : n ≠ 0) (ht : t ≠ 0) : G + t • n ≠ G := by
  intro h
  apply smul_ne_zero ht hn
  calc t • n = (G + t • n) - G := by abel
    _ = 0 := by rw [h, sub_self]

lemma foot_mem {A n B : V3} (hn : n ≠ 0) : Blind.InPlane A n (Blind.foot A n B) := by
  have hnn : inner ℝ n n ≠ (0 : ℝ) := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hn)
  unfold Blind.InPlane Blind.foot
  rw [show B - (inner ℝ (B - A) n / inner ℝ n n) • n - A
      = (B - A) - (inner ℝ (B - A) n / inner ℝ n n) • n by abel,
    inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hnn, sub_self]

lemma foot_unique {A n B C : V3} {t : ℝ} (hn : n ≠ 0) (hC : Blind.InPlane A n C)
    (ht : B - C = t • n) : C = Blind.foot A n B := by
  have hnn : inner ℝ n n ≠ (0 : ℝ) := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hn)
  have hBA : B - A = (C - A) + t • n := by rw [← ht]; abel
  have hC' : inner ℝ (C - A) n = (0 : ℝ) := hC
  have hk : inner ℝ (B - A) n / inner ℝ n n = t := by
    rw [hBA, inner_add_left, hC', real_inner_smul_left, zero_add, mul_div_assoc, div_self hnn, mul_one]
  unfold Blind.foot
  rw [hk, ← ht]
  abel

/-! ### Optics, half a -/

theorem c02_equiv : OldestOpen.Listed.r3u05.c02 ↔ OldestOpen.Listed.r3u05.Blind.c02 := by
  constructor
  · intro h C n r t hn hr ht P Q hP hQ
    have := h (pl C n) C (C + t • n) r (pl_isPlane hn) (self_mem_pl C n) hr (add_smul_ne hn ht)
      (perp_pl_iff.2 ⟨t, by rw [vsub_eq_sub]; abel⟩) P Q (onCircle_iff.2 hP) (onCircle_iff.2 hQ)
    rw [opp_eq, opp_eq] at this
    exact this
  · intro h S A B r hS hA hr hBA hperp X Y hX hY
    obtain ⟨n, hn, rfl⟩ := plane_eq hS hA
    obtain ⟨t, ht⟩ := perp_pl_iff.1 hperp
    have hB : B = A + t • n := by rw [← ht, vsub_eq_sub]; abel
    subst hB
    have ht0 : t ≠ 0 := by rintro rfl; apply hBA; simp
    have := h A n r t hn hr ht0 X Y (onCircle_iff.1 hX) (onCircle_iff.1 hY)
    rw [opp_eq, opp_eq]
    exact this

theorem c04_equiv : OldestOpen.Listed.r3u05.c04 ↔ OldestOpen.Listed.r3u05.Blind.c04 := by
  constructor
  · intro h A n Z D E r hn hr hZ hNP hd hD hE h1 h2
    show ∠ D Z (Blind.anti A D) = ∠ E Z (Blind.anti A E)
    rw [← opp_eq, ← opp_eq]
    rw [← opp_eq] at h1 h2
    by_cases hED : E = D
    · subst hED; rfl
    by_cases hEo : E = Ha.opp A D
    · subst hEo
      rw [opp_opp]
      exact angle_comm _ _ _
    exact h (pl A n) A Z r (pl_isPlane hn) (self_mem_pl A n) hr (fun h' => hZ (mem_pl.1 h')) hd
      (notPerp_iff.2 hNP) D E (onCircle_iff.2 hD) (onCircle_iff.2 hE) hED hEo h1 h2
  · intro h S A Z r hS hA hr hZ hd hNP D E hD hE _ _ h1 h2
    obtain ⟨n, hn, rfl⟩ := plane_eq hS hA
    have := h A n Z D E r hn hr (fun h' => hZ (mem_pl.2 h')) (notPerp_iff.1 hNP) hd
      (onCircle_iff.1 hD) (onCircle_iff.1 hE) (by rwa [← opp_eq]) (by rwa [← opp_eq])
    rw [← opp_eq, ← opp_eq] at this
    exact this

theorem c05_equiv : OldestOpen.Listed.r3u05.c05 ↔ OldestOpen.Listed.r3u05.Blind.c05 := by
  constructor
  · intro h C n Z P Q r hn hr hZ hNP hd hP hQ h1 h2
    have := h (pl C n) C Z r (pl_isPlane hn) (self_mem_pl C n) hr (fun h' => hZ (mem_pl.1 h')) hd
      (notPerp_iff.2 hNP) P Q (onCircle_iff.2 hP) (onCircle_iff.2 hQ) h1 (by rwa [opp_eq])
    rw [opp_eq, opp_eq] at this
    exact this
  · intro h S A Z r hS hA hr hZ hd hNP D E hD hE h1 h2
    obtain ⟨n, hn, rfl⟩ := plane_eq hS hA
    have := h A n Z D E r hn hr (fun h' => hZ (mem_pl.2 h')) (notPerp_iff.1 hNP) hd
      (onCircle_iff.1 hD) (onCircle_iff.1 hE) h1 (by rwa [← opp_eq])
    rw [← opp_eq, ← opp_eq] at this
    exact this

theorem c06_equiv : OldestOpen.Listed.r3u05.c06 ↔ OldestOpen.Listed.r3u05.Blind.c06 := by
  constructor
  · intro h A n B hn hB hF X hX hXA h0
    exact h (pl A n) A B (Blind.foot A n B) (pl_isPlane hn) (self_mem_pl A n)
      (fun h' => hB (mem_pl.1 h')) (mem_pl.2 (foot_mem hn))
      (perp_pl_iff.2 ⟨_, by rw [vsub_eq_sub]; unfold Blind.foot; rw [sub_sub_cancel]⟩) hF X
      (mem_pl.2 hX) hXA (by rwa [angle_comm])
  · intro h S A B C hS hA hB hC hP hCA X hX hXA h0
    obtain ⟨n, hn, rfl⟩ := plane_eq hS hA
    obtain ⟨t, ht⟩ := perp_pl_iff.1 hP
    have hCf : C = Blind.foot A n B := foot_unique hn (mem_pl.1 hC) (by rw [← vsub_eq_sub]; exact ht)
    subst hCf
    exact h A n B hn (fun h' => hB (mem_pl.2 h')) hCA X (mem_pl.1 hX) hXA (by rwa [angle_comm])

private lemma angle_opp {A F : V3} (h : F ≠ A) : ∠ F A (Ha.opp A F) = Real.pi := by
  unfold EuclideanGeometry.angle
  rw [Ha.opp_vsub]
  exact InnerProductGeometry.angle_self_neg_of_nonzero (vsub_ne_zero.2 h)

theorem c07_equiv : OldestOpen.Listed.r3u05.c07 ↔ OldestOpen.Listed.r3u05.Blind.c07 := by
  constructor
  · intro h A n B hn hB hF
    obtain ⟨h1, h2, h3⟩ := h (pl A n) A B (Blind.foot A n B) (pl_isPlane hn) (self_mem_pl A n)
      (fun h' => hB (mem_pl.1 h')) (mem_pl.2 (foot_mem hn))
      (perp_pl_iff.2 ⟨_, by rw [vsub_eq_sub]; unfold Blind.foot; rw [sub_sub_cancel]⟩) hF
    have hK := angle_opp hF
    refine ⟨fun X Y hX hY hXA hYA hlt => h1 X Y (mem_pl.2 hX) (mem_pl.2 hY) hXA hYA
        (by rw [angle_comm X A, angle_comm Y A]; exact hlt), fun X hX hXA h0 => ?_,
      fun X Y hX hY hXA hYA heq => h3 X Y (mem_pl.2 hX) (mem_pl.2 hY) hXA hYA
        (by rw [angle_comm X A, angle_comm Y A]; exact heq)⟩
    rw [← opp_eq] at h0 ⊢
    refine h2 _ (Ha.opp_mem (self_mem_pl A n) (mem_pl.2 (foot_mem hn))) (by rw [angle_comm]; exact hK)
      X (mem_pl.2 hX) hXA (fun hπ => h0 ?_)
    have := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi X hK
    rw [angle_comm]; linarith
  · intro h S A B C hS hA hB hC hP hCA
    obtain ⟨n, hn, rfl⟩ := plane_eq hS hA
    obtain ⟨t, ht⟩ := perp_pl_iff.1 hP
    have hCf : C = Blind.foot A n B := foot_unique hn (mem_pl.1 hC) (by rw [← vsub_eq_sub]; exact ht)
    subst hCf
    obtain ⟨h1, h2, h3⟩ := h A n B hn (fun h' => hB (mem_pl.2 h')) hCA
    have hK := angle_opp hCA
    refine ⟨fun X Y hX hY hXA hYA hlt => h1 X Y (mem_pl.1 hX) (mem_pl.1 hY) hXA hYA
        (by rw [angle_comm _ A X, angle_comm _ A Y]; exact hlt), fun H _ hHπ X hX hXA hXπ => ?_,
      fun X Y hX hY hXA hYA heq => h3 X Y (mem_pl.1 hX) (mem_pl.1 hY) hXA hYA
        (by rw [angle_comm _ A X, angle_comm _ A Y]; exact heq)⟩
    have hH : ∠ (Blind.foot A n B) A H = Real.pi := by rw [angle_comm]; exact hHπ
    have e1 := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi B hH
    have e2 := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi B hK
    have e3 := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi X hK
    have hlt := h2 X (mem_pl.1 hX) hXA (by
      rw [← opp_eq, angle_comm]; intro h0; apply hXπ; linarith)
    rw [← opp_eq] at hlt
    rw [angle_comm H A B]
    rw [angle_comm (Ha.opp _ _) A B] at hlt
    linarith


theorem c10_equiv : OldestOpen.Listed.r3u05.c10 ↔ OldestOpen.Listed.r3u05.Blind.c10 := by
  constructor
  · intro h C n r hn hr
    obtain ⟨⟨E, hE, hall⟩, ⟨E', hE', X, Y, hX, hY, hne⟩⟩ :=
      h (pl C n) C r (pl_isPlane hn) (self_mem_pl C n) hr
    refine ⟨⟨E, fun h' => hE (mem_pl.2 h'), fun P Q hP hQ => ?_⟩,
      ⟨E', X, Y, fun h' => hE' (mem_pl.2 h'), onCircle_iff.1 hX, onCircle_iff.1 hY, ?_⟩⟩
    · have := hall P Q (onCircle_iff.2 hP) (onCircle_iff.2 hQ)
      rw [opp_eq, opp_eq] at this
      exact this
    · rw [opp_eq, opp_eq] at hne
      exact hne
  · intro h S Z r hS hZ hr
    obtain ⟨n, hn, rfl⟩ := plane_eq hS hZ
    obtain ⟨⟨E, hE, hall⟩, ⟨E', X, Y, hE', hX, hY, hne⟩⟩ := h Z n r hn hr
    refine ⟨⟨E, fun h' => hE (mem_pl.1 h'), fun P Q hP hQ => ?_⟩,
      ⟨E', fun h' => hE' (mem_pl.1 h'), X, Y, onCircle_iff.2 hX, onCircle_iff.2 hY, ?_⟩⟩
    · have := hall P Q (onCircle_iff.1 hP) (onCircle_iff.1 hQ)
      rw [opp_eq, opp_eq]
      exact this
    · rw [opp_eq, opp_eq]
      exact hne

theorem c12_equiv : OldestOpen.Listed.r3u05.c12 ↔ OldestOpen.Listed.r3u05.Blind.c12 := by
  constructor
  · intro h B Γ Z O hcol hB hΓ D hD hside
    refine h B Γ Z D hcol ⟨O, dist Z O, ?_⟩ hside.symm
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [hB, hΓ, rfl, hD]
  · rintro h B C Z D hcol ⟨O, R, hO⟩ hside
    have hB := hO B (by simp)
    have hC := hO C (by simp)
    have hZ := hO Z (by simp)
    have hD := hO D (by simp)
    exact h B C Z O hcol (by rw [hB, hZ]) (by rw [hC, hZ]) D (by rw [hD, hZ]) hside.symm

theorem c13_equiv : OldestOpen.Listed.r3u05.c13 ↔ OldestOpen.Listed.r3u05.Blind.c13 := by
  constructor
  · intro h Γ n B s hn hs hB hBΓ
    have hρ : 0 < dist B Γ := dist_pos.2 hBΓ
    obtain ⟨h1, h2⟩ := h (pl Γ n) Γ (dist B Γ) (s • n) (pl_isPlane hn) (self_mem_pl Γ n) hρ
      (smul_ne_zero hs hn) (perp_pl_iff.2 ⟨s, rfl⟩)
    refine ⟨fun B' hB' hd => ?_, fun t ht B' hB' hd => ?_⟩
    · have := h1 B' B ⟨mem_pl.2 hB', hd⟩ ⟨mem_pl.2 hB, rfl⟩
      show ∠ (B' + s • n) Γ B' = ∠ (B + s • n) Γ B
      rw [angle_comm (B' + s • n), angle_comm (B + s • n), add_comm B', add_comm B]
      exact this
    · have := h2 (Γ + t • n) (add_smul_ne hn ht) (perp_pl_iff.2 ⟨t, by rw [vsub_eq_sub]; abel⟩)
        B' B ⟨mem_pl.2 hB', hd⟩ ⟨mem_pl.2 hB, rfl⟩
      show ∠ (B' + s • n) (Γ + t • n) B' = ∠ (B + s • n) (Γ + t • n) B
      rw [angle_comm (B' + s • n), angle_comm (B + s • n), add_comm B', add_comm B]
      exact this
  · intro h S G ρ v hS hG hρ hv hperp
    obtain ⟨n, hn, rfl⟩ := plane_eq hS hG
    obtain ⟨s, rfl⟩ := perp_pl_iff.1 hperp
    have hs : s ≠ 0 := by rintro rfl; exact hv (zero_smul _ _)
    have hne : ∀ X, Ha.OnCircle (pl G n) G ρ X → X ≠ G := fun X hX hXG =>
      hρ.ne (by rw [← hX.2, hXG, dist_self])
    refine ⟨fun X Y hX hY => ?_, fun E hE hperpE X Y hX hY => ?_⟩
    · have := (h G n X s hn hs (mem_pl.1 hX.1) (hne X hX)).1 Y (mem_pl.1 hY.1) (hY.2.trans hX.2.symm)
      show ∠ X G (s • n + X) = ∠ Y G (s • n + Y)
      rw [angle_comm X, angle_comm Y, add_comm (s • n) X, add_comm (s • n) Y]
      exact this.symm
    · obtain ⟨t, ht⟩ := perp_pl_iff.1 hperpE
      have hEe : E = G + t • n := by rw [← ht, vsub_eq_sub]; abel
      subst hEe
      have ht0 : t ≠ 0 := by rintro rfl; apply hE; simp
      have := (h G n X s hn hs (mem_pl.1 hX.1) (hne X hX)).2 t ht0 Y (mem_pl.1 hY.1)
        (hY.2.trans hX.2.symm)
      show ∠ X (G + t • n) (s • n + X) = ∠ Y (G + t • n) (s • n + Y)
      rw [angle_comm X, angle_comm Y, add_comm (s • n) X, add_comm (s • n) Y]
      exact this.symm

theorem c14_equiv : OldestOpen.Listed.r3u05.c14 ↔ OldestOpen.Listed.r3u05.Blind.c14 := by
  constructor
  · intro h E n v r hn hr hv hin hnp
    obtain ⟨⟨X, Y, hX, hY, hXY, he⟩, ⟨X', Y', hX', hY', hne⟩⟩ :=
      h (pl E n) E r v (pl_isPlane hn) (self_mem_pl E n) hr hv (fun h0 => hin (mem_dir_pl.1 h0))
        (fun hp => by obtain ⟨t, ht⟩ := perp_pl_iff.1 hp; exact hnp t ht)
    refine ⟨⟨X, Y, onCircle_iff.1 hX, onCircle_iff.1 hY, hXY, ?_⟩,
      ⟨X', Y', onCircle_iff.1 hX', onCircle_iff.1 hY', ?_⟩⟩
    · show ∠ X E (X + v) = ∠ Y E (Y + v)
      rw [add_comm X, add_comm Y]; exact he
    · show ∠ X' E (X' + v) ≠ ∠ Y' E (Y' + v)
      rw [add_comm X', add_comm Y']; exact hne
  · intro h S E r v hS hE hr hv hvd hnp
    obtain ⟨n, hn, rfl⟩ := plane_eq hS hE
    obtain ⟨⟨X, Y, hX, hY, hXY, he⟩, ⟨X', Y', hX', hY', hne⟩⟩ :=
      h E n v r hn hr hv (fun h0 => hvd (mem_dir_pl.2 h0)) (fun t ht => hnp (perp_pl_iff.2 ⟨t, ht⟩))
    refine ⟨⟨X, Y, onCircle_iff.2 hX, onCircle_iff.2 hY, hXY, ?_⟩,
      ⟨X', Y', onCircle_iff.2 hX', onCircle_iff.2 hY', ?_⟩⟩
    · show ∠ X E (v + X) = ∠ Y E (v + Y)
      rw [add_comm v, add_comm v]; exact he
    · show ∠ X' E (v + X') ≠ ∠ Y' E (v + Y')
      rw [add_comm v, add_comm v]; exact hne

theorem c16_equiv : OldestOpen.Listed.r3u05.c16 ↔ OldestOpen.Listed.r3u05.Blind.c16 := by
  constructor
  · intro h B n s ρ hn hs hρ E E' hE hE'
    exact h (pl B n) (B + s • n) B (pl_isPlane hn) (self_mem_pl B n) (add_smul_ne hn hs)
      (perp_pl_iff.2 ⟨s, by rw [vsub_eq_sub]; abel⟩) ρ hρ E E' (onCircle_iff.2 hE) (onCircle_iff.2 hE')
  · intro h S A B hS hB hAB hP ρ hρ X Y hX hY
    obtain ⟨n, hn, rfl⟩ := plane_eq hS hB
    obtain ⟨s, hs⟩ := perp_pl_iff.1 hP
    have hA : A = B + s • n := by rw [← hs, vsub_eq_sub]; abel
    subst hA
    have hs0 : s ≠ 0 := by rintro rfl; apply hAB; simp
    exact h B n s ρ hn hs0 hρ X Y (onCircle_iff.1 hX) (onCircle_iff.1 hY)

/-- A point on the circle with diameter `UV` (both on the line `BD`), off that line. -/
lemma semi_pt (B D : Pt) (hBD : B ≠ D) (μ ν : ℝ) (hne : μ ≠ ν) :
    ∃ P : Pt, P ∉ line[ℝ, B, D] ∧
      dist P (midpoint ℝ (B + μ • (D - B)) (B + ν • (D - B))) =
        dist (B + μ • (D - B)) (B + ν • (D - B)) / 2 := by
  set w := D - B with hw
  have hw0 : w ≠ 0 := sub_ne_zero.2 (Ne.symm hBD)
  refine ⟨B + ((μ + ν) / 2) • w + ((ν - μ) / 2) • Ha.rot w, ?_, ?_⟩
  · refine Ha.notin_line (κ := 1) (a := (μ + ν) / 2) (b := (ν - μ) / 2) ?_ ?_ ?_
      (Ha.rot_inner w) (Ha.rot_ne w hw0)
    · rw [vsub_eq_sub, one_smul, hw]
    · rw [vsub_eq_sub]; abel
    · intro h0; apply hne; linarith
  · have hm : midpoint ℝ (B + μ • w) (B + ν • w) = B + ((μ + ν) / 2) • w := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [hm, dist_eq_norm, dist_eq_norm]
    have e1 : B + ((μ + ν) / 2) • w + ((ν - μ) / 2) • Ha.rot w - (B + ((μ + ν) / 2) • w)
        = ((ν - μ) / 2) • Ha.rot w := by abel
    have e2 : B + μ • w - (B + ν • w) = (μ - ν) • w := by rw [sub_smul]; abel
    rw [e1, e2, norm_smul, norm_smul, Ha.rot_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_two, abs_sub_comm ν μ]
    ring

theorem c24_equiv : OldestOpen.Listed.r3u05.c24 ↔ OldestOpen.Listed.r3u05.Blind.c24 := by
  constructor
  · intro h B Γ Δ hs hlt
    refine ⟨?_, fun X Y W hX hY hW h1 h2 h3 => h B Γ Δ hs hlt X Y W hX hY hW h1 h2 h3⟩
    obtain ⟨μ, hμ0, hμ1, hΓ, hDB⟩ := Ha.sbtw_vec hs
    have eB : B = B + (0 : ℝ) • (Δ - B) := by rw [zero_smul, add_zero]
    have eΔ : Δ = B + (1 : ℝ) • (Δ - B) := by rw [one_smul]; abel
    have eΓ : Γ = B + μ • (Δ - B) := by rw [← vsub_eq_sub Δ B, ← hΓ, vsub_eq_sub]; abel
    obtain ⟨X, hX, hXd⟩ := semi_pt B Δ (Ne.symm hDB) 0 1 zero_ne_one
    obtain ⟨Y, hY, hYd⟩ := semi_pt B Δ (Ne.symm hDB) 0 μ hμ0.ne
    obtain ⟨W, hW, hWd⟩ := semi_pt B Δ (Ne.symm hDB) μ 1 hμ1.ne
    rw [← eB, ← eΔ] at hXd
    rw [← eB, ← eΓ] at hYd
    rw [← eΓ, ← eΔ] at hWd
    exact ⟨X, Y, W, hX, hY, hW, h B Γ Δ hs hlt X Y W hX hY hW hXd hYd hWd⟩
  · intro h B C D hs hlt
    exact (h B C D hs hlt).2

theorem c11_equiv : OldestOpen.Listed.r3u05.c11 ↔ OldestOpen.Listed.r3u05.Blind.c11 := Iff.rfl

private lemma onRay_iff {C D P : Pt} : Ha.OnRay C D P ↔ Blind.OnRay C D P := by
  unfold Ha.OnRay Blind.OnRay
  constructor <;> rintro ⟨t, ht, rfl⟩ <;> exact ⟨t, ht, by simp only [vsub_eq_sub, vadd_eq_add]; abel⟩

private lemma ray_angle {A B C D : Pt} (hS : Sbtw ℝ C A B) : ∠ A C D = ∠ D C B := by
  rw [angle_comm]; exact angle_eq_angle_of_angle_eq_pi D hS.angle₁₂₃_eq_pi

private lemma ray_line {A B C D : Pt} (hS : Sbtw ℝ C A B) :
    D ∉ line[ℝ, A, B] ↔ (D ≠ C ∧ 0 < ∠ D C B ∧ ∠ D C B < Real.pi) := by
  have hCB : C ≠ B := hS.left_ne_right
  have hcol : Collinear ℝ {C, A, B} := hS.wbtw.collinear
  have hC : C ∈ line[ℝ, A, B] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hS.ne_right
  have hA : A ∈ line[ℝ, C, B] := hS.wbtw.mem_affineSpan
  have heq : line[ℝ, A, B] = line[ℝ, C, B] :=
    le_antisymm (affineSpan_pair_le_of_mem_of_mem hA (right_mem_affineSpan_pair _ _ _))
      (affineSpan_pair_le_of_mem_of_mem hC (right_mem_affineSpan_pair _ _ _))
  rw [heq]
  have key : D ∈ line[ℝ, C, B] ↔ Collinear ℝ {D, C, B} :=
    ⟨collinear_insert_of_mem_affineSpan_pair,
      fun h => h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hCB⟩
  rw [key, collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  have h0 := EuclideanGeometry.angle_nonneg D C B
  have hπ := EuclideanGeometry.angle_le_pi D C B
  constructor
  · intro h
    exact ⟨fun e => h (Or.inl e), lt_of_le_of_ne h0 (fun e => h (Or.inr (Or.inr (Or.inl e.symm)))),
      lt_of_le_of_ne hπ (fun e => h (Or.inr (Or.inr (Or.inr e))))⟩
  · rintro ⟨h1, h2, h3⟩ (e | e | e | e)
    · exact h1 e
    · exact hCB e.symm
    · linarith
    · linarith

theorem c17_equiv : OldestOpen.Listed.r3u05.c17 ↔ OldestOpen.Listed.r3u05.Blind.c17 := by
  constructor
  · intro h A B Γ Δ hS hΔ hperp
    have hS' := hS.symm
    obtain ⟨hD, h1, h2⟩ := (ray_line hS').1 hΔ
    obtain ⟨⟨P, Q, hP, hQ, hPQ, he⟩, ⟨P', Q', hP', hQ', hne⟩⟩ :=
      h A B Γ Δ hS' hD h1 h2 (by rw [← ray_angle hS']; exact hperp)
    exact ⟨⟨P, Q, onRay_iff.1 hP, onRay_iff.1 hQ, hPQ, he⟩, ⟨P', Q', onRay_iff.1 hP', onRay_iff.1 hQ', hne⟩⟩
  · intro h A B C D hS hD h1 h2 hperp
    obtain ⟨⟨P, Q, hP, hQ, hPQ, he⟩, ⟨P', Q', hP', hQ', hne⟩⟩ :=
      h A B C D hS.symm ((ray_line hS).2 ⟨hD, h1, h2⟩) (by rw [ray_angle hS]; exact hperp)
    exact ⟨⟨P, Q, onRay_iff.2 hP, onRay_iff.2 hQ, hPQ, he⟩, ⟨P', Q', onRay_iff.2 hP', onRay_iff.2 hQ', hne⟩⟩

theorem c21_equiv : OldestOpen.Listed.r3u05.c21 ↔ OldestOpen.Listed.r3u05.Blind.c21 := Iff.rfl

/-! ### Optics, half b -/

theorem c29_equiv : OldestOpen.Listed.r3u05.c29 ↔ OldestOpen.Listed.r3u05.Blind.c29 := by
  have mid : ∀ E a : V3, E = midpoint ℝ (E + a) (E - a) := fun E a => by
    rw [midpoint_eq_smul_add, invOf_eq_inv,
      show E + a + (E - a) = (2 : ℝ) • E by rw [two_smul]; abel, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  constructor
  · intro h E a b n t ha hab hp hn han hbn ht
    dsimp only
    have := h (E + a) (E + b) (E - a) (E - b) E (E + t • n) (mid E a) (mid E b)
      (fun h' => ha (by simpa using h'))
      (by rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left]; exact hab)
      (by rw [add_sub_cancel_left, add_sub_cancel_left]; exact hp) (add_smul_ne hn ht)
      (by rw [add_sub_cancel_left, add_sub_cancel_left, real_inner_smul_left, real_inner_comm, han,
        mul_zero])
      (by rw [add_sub_cancel_left, add_sub_cancel_left, real_inner_smul_left, real_inner_comm, hbn,
        mul_zero])
    exact this
  · intro h A B C D O E hAC hBD hAO hd hp hEO hEA hEB
    have refl : ∀ X Y : V3, O = midpoint ℝ X Y → Y = O - (X - O) := by
      intro X Y hXY
      have h1 := right_vsub_midpoint (R := ℝ) X Y
      have h2 := left_vsub_midpoint (R := ℝ) X Y
      rw [← hXY] at h1 h2
      simp only [vsub_eq_sub] at h1 h2
      have h3 : Y - O = -(X - O) := by rw [h1, h2, ← smul_neg, neg_sub]
      calc Y = O + (Y - O) := by abel
        _ = O - (X - O) := by rw [h3]; abel
    have hb := h O (A - O) (B - O) (E - O) 1 (sub_ne_zero.2 hAO)
      (by rw [← dist_eq_norm, ← dist_eq_norm]; exact hd) hp (sub_ne_zero.2 hEO)
      (by rw [real_inner_comm]; exact hEA) (by rw [real_inner_comm]; exact hEB) one_ne_zero
    dsimp only at hb
    have eA : O + (A - O) = A := by abel
    have eB : O + (B - O) = B := by abel
    have eE : O + (1 : ℝ) • (E - O) = E := by rw [one_smul]; abel
    rw [eA, eB, eE] at hb
    rw [refl A C hAC, refl B D hBD]
    exact hb

end OldestOpen.Fidelity.r3u05
