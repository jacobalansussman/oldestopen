import OldestOpen.Listed.r3u24a
import OldestOpen.Listed.r3u24b
import OldestOpen.Fidelity.r3u24Blind

/-!
# Fidelity check for unit r3u24 (Diocles; AO 6478; Zenodorus/Pappus V; Theon; Huainanzi)

Equivalences `cNN_equiv : OldestOpen.Listed.r3u24.cNN ↔ OldestOpen.Listed.r3u24.Blind.cNN`, each proved by
rewriting one statement into the other (cones and caps matched as sets, the line coordinates moved, the angle
conditions of a triangle matched with affine independence, the Dipper's months matched by induction).

Not proved here: the claims about circumferences and arcs (the blind side measures them by `μH[1]`, the main side
by the formula `2πr`), and the claims whose statements differ in content (see the unit's fidelity report).
-/

namespace OldestOpen.Listed.r3u24.Fid

open OldestOpen.Listed.r3u24 OldestOpen.Listed.r3u24.Ha OldestOpen.Listed.r3u24.Hb
open EuclideanGeometry OldestOpen.Euclid Real

/-! ## Helpers -/

lemma ai_swap12 {a b c : Pt} : AffineIndependent ℝ ![a, b, c] ↔ AffineIndependent ℝ ![b, a, c] := by
  rw [affineIndependent_iff_not_collinear_set, affineIndependent_iff_not_collinear_set, Set.insert_comm]

lemma tri_swap (a b c : Pt) : Blind.tri b a c = area (convexHull ℝ {a, b, c}) := by
  unfold Blind.tri; rw [Set.insert_comm]

lemma tri_iff_angle {A B C : Pt} :
    Blind.Tri A B C ↔ A ≠ B ∧ C ≠ B ∧ ∠ A B C ≠ 0 ∧ ∠ A B C ≠ π := by
  unfold Blind.Tri
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  tauto

/-! ## Diocles -/

lemma disc_eq (C n : Ha.E3) (R t k : ℝ) (hn : ‖n‖ = 1) (hk : k ≠ 0) (ht : t ^ 2 ≤ R ^ 2) (hR : 0 ≤ R) :
    Ha.disc (C + t • n) (C + t • n + k • n - (C + t • n)) (√(R ^ 2 - t ^ 2)) = Blind.CapBase C R n t := by
  ext x
  simp only [Ha.disc, Blind.CapBase, Set.mem_ofPred_eq, add_sub_cancel_left]
  have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have e1 : inner ℝ (x - (C + t • n)) (k • n) = k * (inner ℝ (x - C) n - t) := by
    rw [inner_smul_right, show x - (C + t • n) = (x - C) - t • n by abel, inner_sub_left,
      inner_smul_left, hnn]
    simp
  have key : inner ℝ (x - C) n = t → dist x (C + t • n) ^ 2 = dist x C ^ 2 - t ^ 2 := by
    intro hi
    rw [dist_eq_norm, dist_eq_norm, show x - (C + t • n) = (x - C) - t • n by abel, norm_sub_sq_real,
      inner_smul_right, hi, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]
    ring
  rw [e1]
  constructor
  · rintro ⟨h1, h2⟩
    have hi : inner ℝ (x - C) n = t := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h hk
      · linarith
    refine ⟨?_, hi⟩
    have h3 : dist x (C + t • n) ^ 2 ≤ R ^ 2 - t ^ 2 := by
      calc dist x (C + t • n) ^ 2 ≤ (√(R ^ 2 - t ^ 2)) ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
        _ = R ^ 2 - t ^ 2 := Real.sq_sqrt (by linarith)
    rw [key hi] at h3
    nlinarith [dist_nonneg (x := x) (y := C)]
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h2]; ring, ?_⟩
    have h3 : dist x (C + t • n) ^ 2 ≤ R ^ 2 - t ^ 2 := by
      rw [key h2]; nlinarith [dist_nonneg (x := x) (y := C)]
    calc dist x (C + t • n) = √(dist x (C + t • n) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ √(R ^ 2 - t ^ 2) := Real.sqrt_le_sqrt h3

theorem c04_equiv : c04 ↔ Blind.c04 := by
  have hset : ∀ (C n : Ha.E3) (R t : ℝ), 0 < R → ‖n‖ = 1 → -R < t → t < R →
      Ha.cone (C + t • n + ((R - t) * (R + (R + t)) / (R + t)) • n) (C + t • n) (√(R ^ 2 - t ^ 2)) =
      convexHull ℝ (insert (C + (t + (R - t) * (R + (R + t)) / (R + t)) • n) (Blind.CapBase C R n t)) := by
    intro C n R t hR hn h1 h2
    have hk : (R - t) * (R + (R + t)) / (R + t) ≠ 0 := by
      apply ne_of_gt; apply div_pos; apply mul_pos <;> linarith; linarith
    unfold Ha.cone
    rw [disc_eq C n R t _ hn hk (by nlinarith) hR.le, add_assoc, ← add_smul]
  constructor
  · intro h c u R t hR hu h1 h2
    rw [← hset c u R t hR hu h1 h2]
    exact h c u R t hR hu h1 h2
  · intro h C n R t hR hn h1 h2
    rw [hset C n R t hR hn h1 h2]
    exact h C n R t hR hn h1 h2

lemma rcone_eq (p u : Ha.E3) (ρ h : ℝ) (hh : h ≠ 0) : Blind.RCone p u ρ h = Ha.cone (p + h • u) p ρ := by
  unfold Blind.RCone Ha.cone Ha.disc
  rw [add_sub_cancel_left]
  have hs : {x : Ha.E3 | dist x p ≤ ρ ∧ inner ℝ (x - p) u = (0 : ℝ)} =
      {q | inner ℝ (q - p) (h • u) = (0 : ℝ) ∧ dist q p ≤ ρ} := by
    ext x
    simp only [Set.mem_ofPred_eq, inner_smul_right, mul_eq_zero, hh, false_or]
    exact and_comm
  rw [hs]

lemma unit_rep (v o : Ha.E3) (h : v ≠ o) :
    o + dist v o • ((dist v o)⁻¹ • (v - o)) = v ∧ ‖(dist v o)⁻¹ • (v - o)‖ = 1 := by
  have hd : dist v o ≠ 0 := dist_ne_zero.mpr h
  constructor
  · rw [smul_smul, mul_inv_cancel₀ hd, one_smul, add_sub_cancel]
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, ← dist_eq_norm, inv_mul_cancel₀ hd]

lemma dist_add_smul (p u : Ha.E3) (h : ℝ) (hu : ‖u‖ = 1) (hh : 0 < h) : dist (p + h • u) p = h := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, Real.norm_eq_abs, abs_of_pos hh, mul_one]

theorem c05_equiv : c05 ↔ Blind.c05 := by
  constructor
  · intro hm p₁ u₁ p₂ u₂ ρ h₁ h₂ hu1 hu2 hρ hh1 hh2
    have d1 := dist_add_smul p₁ u₁ h₁ hu1 hh1
    have d2 := dist_add_smul p₂ u₂ h₂ hu2 hh2
    have n1 : p₁ + h₁ • u₁ ≠ p₁ := fun e => by rw [e, dist_self] at d1; linarith
    have n2 : p₂ + h₂ • u₂ ≠ p₂ := fun e => by rw [e, dist_self] at d2; linarith
    have := hm (p₁ + h₁ • u₁) p₁ (p₂ + h₂ • u₂) p₂ ρ hρ n1 n2
    rw [d1, d2] at this
    rw [rcone_eq _ _ _ _ hh1.ne', rcone_eq _ _ _ _ hh2.ne']
    exact this
  · intro hb v₁ o₁ v₂ o₂ ρ hρ hv1 hv2
    have e1 := unit_rep v₁ o₁ hv1
    have e2 := unit_rep v₂ o₂ hv2
    have := hb o₁ _ o₂ _ ρ (dist v₁ o₁) (dist v₂ o₂) e1.2 e2.2 hρ (dist_pos.mpr hv1) (dist_pos.mpr hv2)
    rw [rcone_eq _ _ _ _ (dist_pos.mpr hv1).ne', rcone_eq _ _ _ _ (dist_pos.mpr hv2).ne', e1.1, e2.1] at this
    exact this

theorem c06_equiv : c06 ↔ Blind.c06 := by
  constructor
  · intro hm a b z θ h h1 h2 h3 h4 e1 e2
    have k := hm ((b - a) / 2) (z - a) (b - z) (a - θ) (h - b) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring)
      (by rw [show a - θ + (z - a) = z - θ by ring, show (b - a) / 2 = b - (a + b) / 2 by ring]; exact e2)
      (by rw [show h - b + (b - z) = h - z by ring, show (b - a) / 2 = (a + b) / 2 - a by ring]; exact e1)
    rw [show b - (a + b) / 2 = (b - a) / 2 by ring]
    exact k
  · intro hb R a b t h hR ha hb' ht hh hab e1 e2
    have r1 : a + b - (0 + (a + b)) / 2 = R := by linarith
    have r2 : a + b - a = b := by ring
    have k := hb 0 (a + b) a (-t) (a + b + h) (by linarith) ha (by linarith) (by linarith)
      (by
        rw [show a + b + h - a = h + b by ring, r2, show (0 + (a + b)) / 2 - 0 = R by linarith,
          show a - 0 = a by ring]
        exact e2)
      (by rw [show a - -t = t + a by ring, show a - 0 = a by ring, r1, r2]; exact e1)
    rw [show (0 : ℝ) - -t = t by ring, show a - 0 = a by ring, r1, r2,
      show a + b + h - (a + b) = h by ring] at k
    exact k

theorem c07_equiv : c07 ↔ Blind.c07 := by
  constructor
  · intro hm a b r d hab hr hd
    obtain ⟨x, y, z, h, hx, hy, hz, hh, hxy, e1, e2, e3⟩ := hm (b - a) d r (by linarith) hd hr
    refine ⟨a + x, a - z, b + h, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
    · rw [show a + x - (a - z) = z + x by ring, show b + h - (a + x) = y + h by linarith]; exact e1
    · rw [show a - (a - z) = z by ring, show a + x - a = x by ring, show b - (a + x) = y by linarith]
      exact e2
    · rw [show b + h - b = h by ring, show b - (a + x) = y by linarith, show a + x - a = x by ring]
      exact e3
  · intro hb L g k hL hg hk
    obtain ⟨e, z, h, h1, h2, h3, h4, e1, e2, e3⟩ := hb 0 L k g hL hk hg
    refine ⟨e, L - e, -z, h - L, h1, by linarith, by linarith, by linarith, by ring, ?_, ?_, ?_⟩
    · rw [show -z + e = e - z by ring, show L - e + (h - L) = h - e by ring]; exact e1
    · simpa only [zero_sub, sub_zero] using e2
    · simpa only [sub_zero] using e3

/-! ## AO 6478 -/

theorem c11_equiv : c11 ↔ Blind.c11 := Iff.rfl

/-! ## Zenodorus -/

lemma regFig_eq (C : Pt) (R ψ : ℝ) (n : ℕ) : Ha.regFig C R ψ n = Blind.RegPoly n C R ψ := by
  unfold Ha.regFig Blind.RegPoly
  congr 1
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, k.2, rfl⟩

theorem c13_equiv : c13 ↔ Blind.c13 := by
  constructor
  · intro h m n c c' ρ θ ρ' θ' h1 h2 h3 h4 h5
    rw [← regFig_eq, ← regFig_eq]
    exact h c c' ρ ρ' θ θ' m n h1 h2 h3 h4 h5
  · intro h C₁ C₂ R₁ R₂ ψ₁ ψ₂ m n h1 h2 h3 h4 h5
    rw [regFig_eq, regFig_eq]
    exact h m n C₁ C₂ R₁ ψ₁ R₂ ψ₂ h1 h2 h3 h4 h5

theorem c14_equiv : c14 ↔ Blind.c14 := by
  constructor
  · intro h A H K M h1 _ h2 h3; exact h A H K M h1 h2 h3
  · intro h A H K M h1 h2 h3; exact h A H K M h1 h3.left_ne_right.symm h2 h3

theorem c20_equiv : c20 ↔ Blind.c20 := by
  constructor
  · intro h A D B Γ h1 h2 h3 h4
    exact (h B Γ A D h1 h2 h3).2 h4
  · intro h B C X Y h1 h2 h3
    refine ⟨fun hiso => ?_, fun hd => h X Y B C h1 h2 h3 hd⟩
    rcases lt_or_eq_of_le (abs_nonneg (dist Y B - dist Y C)) with hlt | heq
    · exact (h X Y B C h1 h2 h3 (by rw [hiso, sub_self, abs_zero]; exact hlt)).le
    · have hY : dist Y B - dist Y C = 0 := abs_eq_zero.mp heq.symm
      have hX : dist X B - dist X C = 0 := by rw [hiso, sub_self]
      have e1 := Ha.tri_sq X B C
      have e2 := Ha.tri_sq Y B C
      rw [hX, h3] at e1
      rw [hY] at e2
      have hc : BookI.Prop39to42Aux.cross (Y - B) (C - B) ^ 2 =
          BookI.Prop39to42Aux.cross (X - B) (C - B) ^ 2 := by linarith
      rw [Ha.area3 Y B C, Ha.area3 X B C, (sq_eq_sq_iff_abs_eq_abs _ _).mp hc]

theorem c21_equiv : c21 ↔ Blind.c21 := Iff.rfl

theorem c22_equiv : c22 ↔ Blind.c22 := by
  constructor
  · rintro h P Q P' Q' X X' Y Y' ⟨hX1, hX2⟩ ⟨hX'1, hX'2⟩ ⟨hY1, hY2⟩ ⟨hY'1, hY'2⟩ r1 r2 r3 r4 hp
    simp only [tri_swap]
    exact h P Q P' Q' X X' Y Y' (ai_swap12.mp hX1) (ai_swap12.mp hX'1) (ai_swap12.mp hY1)
      (ai_swap12.mp hY'1) (by rw [dist_comm P X]; exact hX2) (by rw [dist_comm P' X']; exact hX'2)
      (by rw [dist_comm P Y]; exact hY2) (by rw [dist_comm P' Y']; exact hY'2)
      (by rw [dist_comm P X, dist_comm P' X']; exact r1) (by rw [dist_comm P Y, dist_comm P' Y']; exact r2)
      (by rw [dist_comm P Y, dist_comm P X]; exact r3) (by rw [dist_comm P' Y', dist_comm P' X']; exact r4)
      (by rw [dist_comm P X, dist_comm P' X', dist_comm P Y, dist_comm P' Y']; linarith)
  · intro h P Q P' Q' X X' Y Y' hX1 hX'1 hY1 hY'1 hX2 hX'2 hY2 hY'2 r1 r2 r3 r4 hp
    have := h P Q P' Q' X X' Y Y' ⟨ai_swap12.mp hX1, by rw [dist_comm X P]; exact hX2⟩
      ⟨ai_swap12.mp hX'1, by rw [dist_comm X' P']; exact hX'2⟩
      ⟨ai_swap12.mp hY1, by rw [dist_comm Y P]; exact hY2⟩
      ⟨ai_swap12.mp hY'1, by rw [dist_comm Y' P']; exact hY'2⟩
      (by rw [dist_comm X P, dist_comm X' P']; exact r1) (by rw [dist_comm Y P, dist_comm Y' P']; exact r2)
      (by rw [dist_comm Y P, dist_comm X P]; exact r3) (by rw [dist_comm Y' P', dist_comm X' P']; exact r4)
      (by rw [dist_comm X P, dist_comm X' P', dist_comm Y P, dist_comm Y' P']; linarith)
    simp only [tri_swap] at this
    exact this

lemma set6 (A B E Γ Δ Z : Pt) : ({A, B, E, Γ, Δ, Z} : Set Pt) = {A, B, Γ, Δ, E, Z} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

theorem c23_equiv : c23 ↔ Blind.c23 := by
  constructor
  · rintro h A B Γ Δ E Z ⟨hE1, hE2⟩ ⟨hZ1, hZ2⟩ h3 h4
    obtain ⟨K, M, hK, hM, hK1, hM1, hK2, hM2, hr, hp⟩ := h A B E Γ Δ Z
      ⟨ai_swap12.mp hE1, ai_swap12.mp hZ1, by rw [dist_comm]; exact hE2, by rw [dist_comm]; exact hZ2, h3, h4⟩
    refine ⟨K, M, by rw [← set6]; exact hK, by rw [← set6]; exact hM,
      ⟨ai_swap12.mp hK1, by rw [dist_comm]; exact hK2⟩, ⟨ai_swap12.mp hM1, by rw [dist_comm]; exact hM2⟩,
      by rw [dist_comm K A, dist_comm M Γ]; exact hr, ?_⟩
    rw [dist_comm K A, dist_comm M Γ, dist_comm E A, dist_comm Z Γ]; exact hp
  · rintro h A B E Γ Δ Z ⟨hE1, hZ1, hE2, hZ2, h3, h4⟩
    obtain ⟨K, M, hK, hM, ⟨hK1, hK2⟩, ⟨hM1, hM2⟩, hr, hp⟩ := h A B Γ Δ E Z
      ⟨ai_swap12.mp hE1, by rw [dist_comm]; exact hE2⟩ ⟨ai_swap12.mp hZ1, by rw [dist_comm]; exact hZ2⟩ h3 h4
    refine ⟨K, M, by rw [set6]; exact hK, by rw [set6]; exact hM, ai_swap12.mp hK1, ai_swap12.mp hM1,
      by rw [dist_comm]; exact hK2, by rw [dist_comm]; exact hM2,
      by rw [dist_comm A K, dist_comm Γ M]; exact hr, ?_⟩
    rw [dist_comm A K, dist_comm Γ M, dist_comm A E, dist_comm Γ Z]; exact hp

lemma v15_iff (A B E Γ Δ Z : Pt) : V15 A B E Γ Δ Z ↔ Blind.C24 A B E Γ Δ Z := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨ai_swap12.mp h1, by rw [dist_comm]; exact h3⟩, ⟨ai_swap12.mp h2, by rw [dist_comm]; exact h4⟩, h5, h6⟩
  · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h5, h6⟩
    exact ⟨ai_swap12.mp h1, ai_swap12.mp h2, by rw [dist_comm]; exact h3, by rw [dist_comm]; exact h4, h5, h6⟩

theorem c24_equiv : c24 ↔ Blind.c24 := by
  unfold c24 Blind.c24 Blind.tri
  simp only [v15_iff]

theorem c33_equiv : c33 ↔ Blind.c33 := by
  constructor
  · intro h C a b hC ha hab
    obtain ⟨N, hN⟩ := exists_nat_gt (b / C)
    have hNpos : (0 : ℝ) < N := lt_trans (div_pos (ha.trans hab) hC) hN
    have hcirc : circum (N * C / (2 * π)) = N * C := by
      unfold circum; have := Real.pi_pos; field_simp
    have hr : 0 < N * C / (2 * π) := by positivity
    have hb : b ≤ circum (N * C / (2 * π)) := by
      rw [hcirc]; rw [div_lt_iff₀ hC] at hN; linarith
    obtain ⟨c, h1, h2, q, hq⟩ := h _ a b hr ha hab hb
    rw [hcirc] at hq
    have hcq : c = q * N * C := by
      rw [div_eq_iff (by positivity)] at hq; rw [hq]; ring
    have hqpos : (0 : ℝ) < (q : ℝ) * N := by
      by_contra hc; push_neg at hc
      have := mul_nonpos_of_nonpos_of_nonneg hc hC.le
      linarith
    refine ⟨q * N, by exact_mod_cast hqpos, ?_, ?_⟩
    · push_cast; rw [← hcq]; exact h1
    · push_cast; rw [← hcq]; exact h2
  · intro h r a b hr ha hab _
    have hC : 0 < circum r := by unfold circum; positivity
    obtain ⟨q, _, h1, h2⟩ := h (circum r) a b hC ha hab
    exact ⟨q * circum r, h1, h2, q, by field_simp⟩

theorem c35_equiv : c35 ↔ Blind.c35 := by
  constructor
  · intro h A B Γ H K Δ E Z Θ Λ t1 t2 hΓ hZ hang hlt h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨hAB, _, hne0, _⟩ := tri_iff_angle.mp t1
    obtain ⟨hΔE, _, _, _⟩ := tri_iff_angle.mp t2
    exact h B A Γ H K E Δ Z Θ Λ hAB hΓ hΔE hZ hang (lt_of_le_of_ne (angle_nonneg _ _ _) (Ne.symm hne0))
      hlt h1 h2 h3 h4 h5 h6 h7 h8
  · intro h B A Γ H K E Δ Z Θ Λ hAB hΓ hΔE hZ hang hpos hlt h1 h2 h3 h4 h5 h6 h7 h8
    have hΓB : Γ ≠ B := fun e => hAB (dist_eq_zero.mp (by rw [← hΓ, e, dist_self]))
    have hZE : Z ≠ E := fun e => hΔE (dist_eq_zero.mp (by rw [← hZ, e, dist_self]))
    have hpi : ∠ A B Γ ≠ π := ne_of_lt (by linarith [Real.pi_pos])
    exact h A B Γ H K Δ E Z Θ Λ (tri_iff_angle.mpr ⟨hAB, hΓB, hpos.ne', hpi⟩)
      (tri_iff_angle.mpr ⟨hΔE, hZE, by rw [← hang]; exact hpos.ne', by rw [← hang]; exact hpi⟩)
      hΓ hZ hang hlt h1 h2 h3 h4 h5 h6 h7 h8

lemma c36_set (Γ A B : Pt) (k : ℝ) (hk : 0 < k) :
    Blind.Trilinear Γ A (Γ + k • (B - Γ)) B =
      {X | X ∈ sectorC Γ A (Γ + k • (B - Γ)) ∧ 0 ≤ inner ℝ (X - B) (B - Γ)} := by
  ext X
  show X ∈ Blind.SectorP Γ A _ ∧ 0 ≤ inner ℝ (X - B) (Γ + k • (B - Γ) - Γ) ↔
    X ∈ sectorC Γ A _ ∧ 0 ≤ inner ℝ (X - B) (B - Γ)
  rw [add_sub_cancel_left, inner_smul_right, mul_nonneg_iff_of_pos_left hk]
  exact Iff.rfl

theorem c36_equiv : c36 ↔ Blind.c36 := by
  constructor
  · intro h A B Γ Δ t1 hang hS hd
    obtain ⟨hAB, hΓB, _, _⟩ := tri_iff_angle.mp t1
    obtain ⟨⟨t, ⟨ht0, ht1⟩, hB⟩, hBΓ, _⟩ := hS
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hB
    have hv : B - Γ = t • (Δ - Γ) := by rw [← hB]; abel
    have htne : t ≠ 0 := by rintro rfl; apply hBΓ; rw [← hB]; simp
    have hΓBpos : 0 < dist Γ B := dist_pos.mpr hΓB
    have hdB : dist Γ B = t * dist Γ A := by
      rw [dist_comm Γ B, dist_eq_norm, hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, ← dist_eq_norm,
        dist_comm Δ Γ, hd]
    have hΓA : dist Γ A ≠ 0 := fun e => by rw [e, mul_zero] at hdB; linarith
    have hΔ : Δ = Γ + (dist Γ A / dist Γ B) • (B - Γ) := by
      rw [hdB, hv, smul_smul, show dist Γ A / (t * dist Γ A) * t = 1 by field_simp, one_smul]; abel
    have hk : 0 < dist Γ A / dist Γ B := div_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hΓA)) hΓBpos
    subst hΔ
    rw [c36_set Γ A B _ hk]
    exact h A B Γ hAB hΓB hang
  · intro h A B Γ hAB hΓB hang
    have hΓBpos : 0 < dist Γ B := dist_pos.mpr hΓB
    have hpy := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B Γ).mpr hang
    have hABpos : 0 < dist A B := dist_pos.mpr hAB
    have hlt : dist Γ B < dist Γ A := by
      rw [dist_comm Γ A]; by_contra hc; push_neg at hc
      nlinarith [mul_le_mul hc hc dist_nonneg dist_nonneg, mul_pos hABpos hABpos]
    have hk1 : 1 < dist Γ A / dist Γ B := (one_lt_div hΓBpos).mpr hlt
    have hk : 0 < dist Γ A / dist Γ B := by linarith
    have hdist : dist Γ (Γ + (dist Γ A / dist Γ B) • (B - Γ)) = dist Γ A := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk,
        ← dist_eq_norm, dist_comm B Γ, div_mul_cancel₀ _ hΓBpos.ne']
    have hBeq : AffineMap.lineMap Γ (Γ + (dist Γ A / dist Γ B) • (B - Γ)) (1 / (dist Γ A / dist Γ B)) = B := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul, one_div,
        inv_mul_cancel₀ hk.ne', one_smul, sub_add_cancel]
    have hneq : Γ ≠ Γ + (dist Γ A / dist Γ B) • (B - Γ) := by
      intro e; rw [← e, dist_self] at hdist; linarith
    have hS : Sbtw ℝ Γ B (Γ + (dist Γ A / dist Γ B) • (B - Γ)) := by
      have h0 : Sbtw ℝ Γ (AffineMap.lineMap Γ (Γ + (dist Γ A / dist Γ B) • (B - Γ)) (1 / (dist Γ A / dist Γ B)))
          (Γ + (dist Γ A / dist Γ B) • (B - Γ)) :=
        sbtw_lineMap_iff.mpr ⟨hneq, one_div_pos.mpr hk, (div_lt_one hk).mpr hk1⟩
      rw [hBeq] at h0
      exact h0
    have htri : Blind.Tri A B Γ := tri_iff_angle.mpr
      ⟨hAB, hΓB, by rw [hang]; positivity, by rw [hang]; exact ne_of_lt (by linarith [Real.pi_pos])⟩
    have := h A B Γ (Γ + (dist Γ A / dist Γ B) • (B - Γ)) htri hang hS hdist
    rw [c36_set Γ A B _ hk] at this
    exact this

/-! ## Huainanzi -/

theorem c47_equiv : c47 ↔ Blind.c47 := by
  constructor
  · intro h
    have := h Blind.male Blind.female (by simp [Blind.male]) (by simp [Blind.female])
      (fun k => by simp [Blind.male]) (fun k => by simp only [Blind.female]; push_cast; ring)
    exact ⟨this.1.2.1, this.1.2.2, this.2.2.1, this.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩ m f hm0 hf0 hm hf
    have em : ∀ k, m k = Blind.male k := by
      intro k
      induction k with
      | zero => simp [hm0, Blind.male]
      | succ k ih => rw [hm, ih]; simp [Blind.male]
    have ef : ∀ k, f k = Blind.female k := by
      intro k
      induction k with
      | zero => simp [hf0, Blind.female]
      | succ k ih => rw [hf, ih]; simp only [Blind.female]; push_cast; ring
    rw [em, em, ef, ef]
    exact ⟨⟨by decide, h1, h2⟩, ⟨by decide, h3, h4⟩⟩

end OldestOpen.Listed.r3u24.Fid
