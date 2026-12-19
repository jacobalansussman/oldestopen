import OldestOpen.Listed.r3u14a
import OldestOpen.Listed.r3u14b
import OldestOpen.Fidelity.r3u14Blind

/-!
# r3u14 fidelity: main statements vs blind statements

Each `_equiv` turns one statement into the other. The spiral speeds differ by a factor `2π`
(main: `ρ = c t`, blind: `ρ = c θ / 2π`), so the blind `c` corresponds to the main `c / (2π)`.
-/

namespace OldestOpen.Listed.r3u14.Fid

open OldestOpen.Euclid MeasureTheory Set Real EuclideanGeometry

/-! ## Spiral helpers -/

lemma sp_eq (O u v : Pt) (c θ : ℝ) : Blind.sp O u v c θ = Ha.sp O u v (c / (2 * π)) θ := by
  unfold Blind.sp Ha.sp Blind.dir Ha.dir
  congr 2; ring

lemma dist_bsp {O u v : Pt} (hF : Ha.Frame u v) {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 ≤ θ) :
    dist O (Blind.sp O u v c θ) = c / (2 * π) * θ := by
  rw [sp_eq, Ha.dist_sp hF, abs_of_nonneg (by positivity)]

lemma swept_eq {O u v : Pt} {c θ₁ θ₂ : ℝ} (hc : 0 ≤ c) (h1 : 0 ≤ θ₁) :
    Blind.swept O u v c θ₁ θ₂ = Ha.polarReg O u v θ₁ θ₂ (fun _ => 0) (fun t => c / (2 * π) * t) := by
  ext p
  simp only [Blind.swept, Ha.polarReg, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨θ, hθ, t, ht, rfl⟩
    have hr : 0 ≤ c / (2 * π) * θ := mul_nonneg (by positivity) (h1.trans hθ.1)
    refine ⟨θ, hθ, t * (c / (2 * π) * θ), mul_nonneg ht.1 hr, mul_le_of_le_one_left hr ht.2, ?_⟩
    rw [sp_eq]; simp only [Ha.sp, add_sub_cancel_left, smul_smul]
  · rintro ⟨θ, hθ, ρ, h0, h1', rfl⟩
    have hr : 0 ≤ c / (2 * π) * θ := mul_nonneg (by positivity) (h1.trans hθ.1)
    rcases eq_or_lt_of_le hr with hr0 | hrp
    · have : ρ = 0 := le_antisymm (hr0 ▸ h1') h0
      refine ⟨θ, hθ, 0, ⟨le_refl _, zero_le_one⟩, ?_⟩
      simp [this]
    · refine ⟨θ, hθ, ρ / (c / (2 * π) * θ), ⟨div_nonneg h0 hrp.le, (div_le_one hrp).2 h1'⟩, ?_⟩
      rw [sp_eq]; simp only [Ha.sp, add_sub_cancel_left, smul_smul]
      rw [div_mul_cancel₀ _ hrp.ne']

lemma dir_shift (u v : Pt) (τ : ℝ) (j : ℕ) : Ha.dir u v (τ + 2 * π * j) = Ha.dir u v τ := by
  simp only [Ha.dir]
  rw [show 2 * π * (j : ℝ) = (j : ℝ) * (2 * π) by ring, Real.cos_add_nat_mul_two_pi,
    Real.sin_add_nat_mul_two_pi]

lemma polar_shift (O u v : Pt) (a b : ℝ) (f g : ℝ → ℝ) (j : ℕ) :
    Ha.polarReg O u v (a + 2 * π * j) (b + 2 * π * j) f g =
      Ha.polarReg O u v a b (fun t => f (t + 2 * π * j)) (fun t => g (t + 2 * π * j)) := by
  ext p
  simp only [Ha.polarReg, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, ρ, hf, hg, rfl⟩
    refine ⟨t - 2 * π * j, ⟨by linarith, by linarith⟩, ρ, by simpa using hf, by simpa using hg, ?_⟩
    rw [← dir_shift u v (t - 2 * π * j) j, sub_add_cancel]
  · rintro ⟨t, ⟨h1, h2⟩, ρ, hf, hg, rfl⟩
    exact ⟨t + 2 * π * j, ⟨by linarith, by linarith⟩, ρ, hf, hg, by rw [dir_shift]⟩

lemma region_eq {O u v : Pt} {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    Blind.region O u v c (j + 1) =
      Ha.polarReg O u v 0 (2 * π) (fun _ => 0) (fun t => c / (2 * π) * (t + 2 * π * j)) := by
  unfold Blind.region
  rw [show (2 : ℝ) * π * (((j + 1 : ℕ) : ℝ) - 1) = 0 + 2 * π * j by push_cast; ring,
    show (2 : ℝ) * π * ((j + 1 : ℕ) : ℝ) = 2 * π + 2 * π * j by push_cast; ring,
    swept_eq hc (by positivity), polar_shift]

lemma region1 {O u v : Pt} {c : ℝ} (hc : 0 ≤ c) :
    Blind.region O u v c 1 = Ha.polarReg O u v 0 (2 * π) (fun _ => 0) (fun t => c / (2 * π) * t) := by
  unfold Blind.region
  rw [show (2 : ℝ) * π * (((1 : ℕ) : ℝ) - 1) = 0 by push_cast; ring,
    show (2 : ℝ) * π * ((1 : ℕ) : ℝ) = 2 * π by push_cast; ring, swept_eq hc le_rfl]

lemma region2 {O u v : Pt} {c : ℝ} (hc : 0 ≤ c) :
    Blind.region O u v c 2 =
      Ha.polarReg O u v 0 (2 * π) (fun _ => 0) (fun t => c / (2 * π) * (t + 2 * π)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, region_eq hc 1]
  simp only [Nat.cast_one, mul_one]

lemma sector_eq (O u v : Pt) (R α β : ℝ) :
    Blind.sector O u v R α β = Ha.polarReg O u v α β (fun _ => 0) (fun _ => R) := by
  ext p
  simp only [Blind.sector, Ha.polarReg, Set.mem_ofPred_eq, Set.mem_Icc, Blind.dir, Ha.dir]
  constructor
  · rintro ⟨φ, hφ, t, ht, rfl⟩; exact ⟨φ, hφ, t, ht.1, ht.2, rfl⟩
  · rintro ⟨φ, hφ, ρ, h0, h1, rfl⟩; exact ⟨φ, hφ, ρ, ⟨h0, h1⟩, rfl⟩

lemma polar_eq (O u v : Pt) (a b : ℝ) (f g : ℝ → ℝ) :
    {p : Pt | ∃ θ ∈ Icc a b, ∃ s ∈ Icc (f θ) (g θ), p = O + s • Blind.dir u v θ} =
      Ha.polarReg O u v a b f g := by
  ext p
  simp only [Ha.polarReg, Set.mem_ofPred_eq, Set.mem_Icc, Blind.dir, Ha.dir]
  constructor
  · rintro ⟨φ, hφ, t, ht, rfl⟩; exact ⟨φ, hφ, t, ht.1, ht.2, rfl⟩
  · rintro ⟨φ, hφ, ρ, h0, h1, rfl⟩; exact ⟨φ, hφ, ρ, ⟨h0, h1⟩, rfl⟩

lemma two_pi_div (c : ℝ) : 2 * π * c / (2 * π) = c := by field_simp

/-! ## On Spirals -/

theorem c05_equiv : OldestOpen.Listed.r3u14.c05 ↔ OldestOpen.Listed.r3u14.Blind.c05 := by
  constructor
  · intro H n a d hn h0 hd hstep
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have ha : ∀ i, i ≤ k + 1 → a i = a 0 + (i : ℝ) * d := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have := hstep i (by omega)
        rw [show a (i + 1) = a i + d by linarith, ih (by omega)]; push_cast; ring
    have e1 : k + 2 - 1 = k + 1 := by omega
    have hs1 : ∑ i ∈ Finset.Ico 1 (k + 2), a i ^ 2 =
        ∑ i ∈ Finset.range (k + 2 - 1), (a 0 + ((i : ℝ) + 1) * d) ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [ha (1 + i) (by omega)]; push_cast; ring
    have hs2 : ∑ i ∈ Finset.range (k + 2 - 1), a i ^ 2 =
        ∑ i ∈ Finset.range (k + 2 - 1), (a 0 + (i : ℝ) * d) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [ha i (by omega)]
    have hl : a (k + 2 - 1) = a 0 + (((k + 2 : ℕ) : ℝ) - 1) * d := by
      rw [e1, ha (k + 1) le_rfl]; push_cast; ring
    rw [hs1, hs2, hl]
    exact H (k + 2) (by omega) (a 0) d h0 hd
  · intro H n hn m d hm hd
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have h := H (k + 2) (fun i => m + (i : ℝ) * d) d (by omega) (by simpa using hm) hd
      (fun i _ => by push_cast; ring)
    beta_reduce at h
    have e1 : k + 2 - 1 = k + 1 := by omega
    have h0 : m + ((0 : ℕ) : ℝ) * d = m := by simp
    have hl : m + ((k + 2 - 1 : ℕ) : ℝ) * d = m + (((k + 2 : ℕ) : ℝ) - 1) * d := by
      rw [e1]; push_cast; ring
    have hs : ∑ i ∈ Finset.Ico 1 (k + 2), (m + (i : ℝ) * d) ^ 2 =
        ∑ i ∈ Finset.range (k + 2 - 1), (m + ((i : ℝ) + 1) * d) ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [hs, hl, h0] at h
    exact h

theorem c06_equiv : OldestOpen.Listed.r3u14.c06 ↔ OldestOpen.Listed.r3u14.Blind.c06 := by
  constructor
  · intro H O u v c n m θ δ hF hc hn hm hδ hθ hst i hi
    simp only [sp_eq]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact H O u v hF (c / (2 * π)) (by positivity) n hn m' (by omega) θ δ hδ
      (fun i hi' => hθ i (by omega)) (fun i hi' => hst i (by omega)) i (by omega)
  · intro H K e₁ e₂ hF c hc k hk m hm θ δ hδ hθ hst i hi
    have h := H K e₁ e₂ (2 * π * c) k (m + 1) θ δ hF (by positivity) hk (by omega) hδ
      (fun i hi' => hθ i (by omega)) (fun i hi' => hst i (by omega)) i (by omega)
    simp only [sp_eq, two_pi_div] at h
    exact h

theorem c20_equiv : OldestOpen.Listed.r3u14.c20 ↔ OldestOpen.Listed.r3u14.Blind.c20 := by
  constructor
  · intro H O u v c hF hc
    rw [region1 hc.le]
    have h := H O u v hF (c / (2 * π)) (by positivity)
    rwa [show 2 * π * (c / (2 * π)) = c by field_simp] at h
  · intro H K e₁ e₂ hF c hc
    have h := H K e₁ e₂ (2 * π * c) hF (by positivity)
    rwa [region1 (by positivity), two_pi_div] at h

theorem c21_equiv : OldestOpen.Listed.r3u14.c21 ↔ OldestOpen.Listed.r3u14.Blind.c21 := by
  constructor
  · intro H O u v c hF hc
    obtain ⟨h1, h2⟩ := H O u v hF (c / (2 * π)) (by positivity)
    rw [region2 hc.le]
    refine ⟨?_, ?_⟩
    · rwa [show 4 * π * (c / (2 * π)) = 2 * c by field_simp; ring] at h1
    · rw [h2]; field_simp; ring
  · intro H K e₁ e₂ hF c hc
    obtain ⟨h1, h2⟩ := H K e₁ e₂ (2 * π * c) hF (by positivity)
    rw [region2 (by positivity), two_pi_div] at h1
    refine ⟨?_, ?_⟩
    · rwa [show 2 * (2 * π * c) = 4 * π * c by ring] at h1
    · rw [h2]; field_simp; ring

theorem c22_equiv : OldestOpen.Listed.r3u14.c22 ↔ OldestOpen.Listed.r3u14.Blind.c22 := by
  constructor
  · intro H O u v c n hF hc hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have h := H O u v hF (c / (2 * π)) (by positivity) (j + 1) hn
    rw [region_eq hc.le j]
    push_cast at h ⊢
    simp only [add_sub_cancel_right] at h ⊢
    rw [show ((j : ℝ) + 1) * c = 2 * π * ((j : ℝ) + 1) * (c / (2 * π)) by field_simp, h]
    field_simp
  · intro H K e₁ e₂ hF c hc k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := H K e₁ e₂ (2 * π * c) (j + 1) hF (by positivity) hk
    rw [region_eq (by positivity) j, two_pi_div] at h
    push_cast at h ⊢
    simp only [add_sub_cancel_right] at h ⊢
    rw [show 2 * π * ((j : ℝ) + 1) * c = ((j : ℝ) + 1) * (2 * π * c) by ring, h]
    field_simp

theorem c23_equiv : OldestOpen.Listed.r3u14.c23 ↔ OldestOpen.Listed.r3u14.Blind.c23 := by
  constructor
  · intro H O u v c θ₁ θ₂ hF hc h1 h12 h2
    dsimp only
    rw [dist_bsp hF hc.le h1.le, dist_bsp hF hc.le (by linarith), swept_eq hc.le h1.le, sector_eq]
    rw [H O u v hF (c / (2 * π)) (by positivity) θ₁ θ₂ h1 h12 (by linarith)]
    ring
  · intro H K e₁ e₂ hF c hc α β h1 h12 h2
    have h := H K e₁ e₂ (2 * π * c) α β hF (by positivity) h1 h12 (by linarith)
    dsimp only at h
    rw [dist_bsp hF (by positivity) h1.le, dist_bsp hF (by positivity) (by linarith),
      swept_eq (by positivity) h1.le, sector_eq, two_pi_div] at h
    rw [h]; ring

theorem c25_equiv : OldestOpen.Listed.r3u14.c25 ↔ OldestOpen.Listed.r3u14.Blind.c25 := by
  constructor
  · intro H O u v c θ₁ θ₂ n hF hc hn hθ₁ hθ₂ h12
    dsimp only
    rw [polar_eq O u v θ₁ θ₂ (fun θ => c * θ / (2 * π)) (fun _ => c * θ₂ / (2 * π)),
      polar_eq O u v θ₁ θ₂ (fun _ => c * θ₁ / (2 * π)) (fun θ => c * θ / (2 * π))]
    have h := H O u v hF (c / (2 * π)) (by positivity) n hn θ₁ θ₂ hθ₁.1 h12 hθ₂.2
    simp only [div_mul_eq_mul_div] at h ⊢
    exact h
  · intro H K e₁ e₂ hF c hc k hk θ₁ θ₂ h1 h12 h2
    have h := H K e₁ e₂ (2 * π * c) θ₁ θ₂ k hF (by positivity) hk ⟨h1, by linarith⟩ ⟨by linarith, h2⟩ h12
    dsimp only at h
    rw [polar_eq K e₁ e₂ θ₁ θ₂ (fun θ => 2 * π * c * θ / (2 * π)) (fun _ => 2 * π * c * θ₂ / (2 * π)),
      polar_eq K e₁ e₂ θ₁ θ₂ (fun _ => 2 * π * c * θ₁ / (2 * π)) (fun θ => 2 * π * c * θ / (2 * π))] at h
    have e : ∀ t : ℝ, 2 * π * c * t / (2 * π) = c * t := fun t => by field_simp
    simp only [e] at h
    exact h

/-! ## Quadrature of the Parabola -/

theorem c27_equiv : OldestOpen.Listed.r3u14.c27 ↔ OldestOpen.Listed.r3u14.Blind.c27 := by
  constructor
  · intro H a b K hb hba hK
    exact H b a K hb hba hK
  · intro H a b c ha hab hc
    exact H b a c ha hab hc

theorem c28_equiv : OldestOpen.Listed.r3u14.c28 ↔ OldestOpen.Listed.r3u14.Blind.c28 := Iff.rfl

theorem c29_equiv : OldestOpen.Listed.r3u14.c29 ↔ OldestOpen.Listed.r3u14.Blind.c29 := Iff.rfl

theorem c39_equiv : OldestOpen.Listed.r3u14.c39 ↔ OldestOpen.Listed.r3u14.Blind.c39 := by
  have hl : ∀ K D C : Pt, K ∈ line[ℝ, D, C] ↔ ∃ t : ℝ, K = D + t • (C - D) :=
    fun _ _ _ => BookI.Prop43to46Aux.mem_line_iff
  have hk : ∀ K E D B : Pt, (∃ s : ℝ, K = E + s • (D - B)) ↔ ∃ k : ℝ, K - E = k • (D - B) :=
    fun K E D B => exists_congr fun s => by rw [sub_eq_iff_eq_add']
  constructor
  · intro H B D C E K hDB hBC hang hs hdist hK hK2
    rw [midpoint_comm]
    exact H B D C E K hDB.symm hBC hang hs.wbtw hdist ((hl K D C).1 hK) ((hk K E D B).1 hK2)
  · intro H B D C E K hBD hBC hang hw hdist hK hK2
    rw [midpoint_comm]
    have hEB : E ≠ B := by
      intro hE; rw [hE, dist_self, mul_zero] at hdist; exact hBC (dist_eq_zero.1 hdist).symm
    have hEC : E ≠ C := by
      intro hE; rw [hE, dist_self] at hdist
      have := dist_nonneg (x := C) (y := B)
      exact hBC (dist_eq_zero.1 (by linarith)).symm
    exact H B D C E K hBD.symm hBC hang ⟨hw, hEB, hEC⟩ hdist ((hl K D C).2 hK) ((hk K E D B).2 hK2)

/-! ## Props. 10, 14, 15 (after the fixes) -/

theorem c03_equiv : OldestOpen.Listed.r3u14.c03 ↔ OldestOpen.Listed.r3u14.Blind.c03 := by
  constructor
  · intro H n a hn h0 hstep
    have ha : ∀ k, k < n → a k = ((k : ℝ) + 1) * a 0 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [show a (k + 1) = a k + a 0 by linarith [hstep k hk], ih (by omega)]; push_cast; ring
    have hl : a (n - 1) = (n : ℝ) * a 0 := by
      rw [ha (n - 1) (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have s1 : ∑ k ∈ Finset.range n, a k = ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * a 0 :=
      Finset.sum_congr rfl fun k hk => ha k (Finset.mem_range.1 hk)
    have s2 : ∑ k ∈ Finset.range n, a k ^ 2 = ∑ i ∈ Finset.range n, (((i : ℝ) + 1) * a 0) ^ 2 :=
      Finset.sum_congr rfl fun k hk => by rw [ha k (Finset.mem_range.1 hk)]
    rw [hl, s1, s2]
    exact H n hn (a 0) h0
  · intro H n hn a ha
    have e : (((n - 1 : ℕ) : ℝ) + 1) = n := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have := H n (fun k => ((k : ℝ) + 1) * a) hn (by simp [ha]) (fun k _ => by push_cast; ring)
    simp only [Nat.cast_zero, zero_add, one_mul, e] at this
    exact this

lemma arc1 {c θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) : Blind.arcFwd c 0 θ = c * θ := by
  unfold Blind.arcFwd
  rw [sub_zero, (toIcoMod_eq_self two_pi_pos).2 ⟨hθ.1.le, by rw [zero_add]; exact hθ.2⟩]

lemma arc2 {c θ : ℝ} (hθ : θ ∈ Ioo (2 * π) (4 * π)) : Blind.arcFwd c 0 θ + 2 * π * c = c * θ := by
  unfold Blind.arcFwd
  have h : toIcoMod two_pi_pos 0 θ = θ - 2 * π := (toIcoMod_eq_iff two_pi_pos).2
    ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, 1, by rw [one_zsmul]; ring⟩
  rw [sub_zero, h]
  ring

lemma ray_pt {O u v : Pt} (hF : Ha.Frame u v) {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    (O + (2 * π * c) • Ha.dir u v θ) - O = (2 * π / θ) • (Ha.sp O u v c θ - O) ∧
      dist O (O + (2 * π * c) • Ha.dir u v θ) = 2 * π * c := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · simp only [Ha.sp, add_sub_cancel_left, smul_smul]
    congr 1
    field_simp
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, (Ha.frame_dir hF θ).1, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem c08_equiv : OldestOpen.Listed.r3u14.c08 ↔ OldestOpen.Listed.r3u14.Blind.c08 := by
  have hpi := Real.pi_pos
  constructor
  · intro H O u v c θ₁ θ₂ hF hc h1 h2
    have hc' : 0 < c / (2 * π) := by positivity
    have e : 2 * π * (c / (2 * π)) = c := by field_simp
    obtain ⟨q1, d1⟩ := ray_pt (O := O) hF hc' h1.1
    obtain ⟨q2, d2⟩ := ray_pt (O := O) hF hc' h2.1
    have key := H O u v hF (c / (2 * π)) hc' θ₁ h1 θ₂ h2 _ _ _ _ (div_pos (by positivity) h1.1)
      (div_pos (by positivity) h2.1) q1 q2 d1 d2 _ _ ⟨θ₁, ⟨h1.1, h1.2.le⟩, rfl, rfl⟩
      ⟨θ₂, ⟨h2.1, h2.2.le⟩, rfl, rfl⟩
    rw [sp_eq, sp_eq, arc1 h1, arc1 h2, key, e]
  · intro H K e₁ e₂ h c hc θ₁ hθ₁ θ₂ hθ₂ Q₁ Q₂ s₁ s₂ hs₁ hs₂ hQ₁ hQ₂ hd₁ hd₂ ℓ₁ ℓ₂ ha₁ ha₂
    have q1 := Ha.ray_circle h hc hθ₁.1 hs₁ hQ₁ hd₁
    have q2 := Ha.ray_circle h hc hθ₂.1 hs₂ hQ₂ hd₂
    have l1 := Ha.arc_val h (by positivity) ⟨hθ₁.1, hθ₁.2.le⟩ q1 rfl rfl ha₁
    have l2 := Ha.arc_val h (by positivity) ⟨hθ₂.1, hθ₂.2.le⟩ q2 rfl rfl ha₂
    have B := H K e₁ e₂ (2 * π * c) θ₁ θ₂ h (by positivity) hθ₁ hθ₂
    rw [sp_eq, sp_eq, two_pi_div, arc1 hθ₁, arc1 hθ₂] at B
    rw [l1, l2]
    exact B

theorem c09_equiv : OldestOpen.Listed.r3u14.c09 ↔ OldestOpen.Listed.r3u14.Blind.c09 := by
  have hpi := Real.pi_pos
  have hd : ∀ (u v : Pt) (θ : ℝ), Ha.dir u v (θ - 2 * π) = Ha.dir u v θ := fun u v θ => by
    have := dir_shift u v (θ - 2 * π) 1
    rw [Nat.cast_one, mul_one, sub_add_cancel] at this
    exact this.symm
  constructor
  · intro H O u v c θ₁ θ₂ hF hc h1 h2
    have hc' : 0 < c / (2 * π) := by positivity
    have e : 2 * π * (c / (2 * π)) = c := by field_simp
    have p1 : 0 < θ₁ := by linarith [h1.1]
    have p2 : 0 < θ₂ := by linarith [h2.1]
    obtain ⟨q1, d1⟩ := ray_pt (O := O) hF hc' p1
    obtain ⟨q2, d2⟩ := ray_pt (O := O) hF hc' p2
    have key := H O u v hF (c / (2 * π)) hc' θ₁ h1 θ₂ h2 _ _ _ _ (div_pos (by positivity) p1)
      (div_pos (by positivity) p2) q1 q2 d1 d2 _ _
      ⟨θ₁ - 2 * π, ⟨by linarith [h1.1], by linarith [h1.2]⟩, by rw [hd], rfl⟩
      ⟨θ₂ - 2 * π, ⟨by linarith [h2.1], by linarith [h2.2]⟩, by rw [hd], rfl⟩
    rw [sp_eq, sp_eq, arc2 h1, arc2 h2, key, e]
    congr 1 <;> ring
  · intro H K e₁ e₂ h c hc θ₁ hθ₁ θ₂ hθ₂ Q₁ Q₂ s₁ s₂ hs₁ hs₂ hQ₁ hQ₂ hd₁ hd₂ ℓ₁ ℓ₂ ha₁ ha₂
    have t1 : θ₁ - 2 * π ∈ Ioc 0 (2 * π) := ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
    have t2 : θ₂ - 2 * π ∈ Ioc 0 (2 * π) := ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
    have q1 := Ha.ray_circle h hc (by linarith [hθ₁.1]) hs₁ hQ₁ hd₁
    have q2 := Ha.ray_circle h hc (by linarith [hθ₂.1]) hs₂ hQ₂ hd₂
    have l1 := Ha.arc_val h (by positivity) t1 q1 (Real.cos_periodic.sub_eq θ₁)
      (Real.sin_periodic.sub_eq θ₁) ha₁
    have l2 := Ha.arc_val h (by positivity) t2 q2 (Real.cos_periodic.sub_eq θ₂)
      (Real.sin_periodic.sub_eq θ₂) ha₂
    have B := H K e₁ e₂ (2 * π * c) θ₁ θ₂ h (by positivity) hθ₁ hθ₂
    rw [sp_eq, sp_eq, two_pi_div, arc2 hθ₁, arc2 hθ₂] at B
    rw [l1, l2, B]
    congr 1 <;> ring

end OldestOpen.Listed.r3u14.Fid
