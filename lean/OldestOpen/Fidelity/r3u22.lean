import Mathlib
import OldestOpen.Listed.r3u22a
import OldestOpen.Listed.r3u22b
import OldestOpen.Fidelity.r3u22Blind

/-!
# r3u22: equivalence of the main and the blind statements

Proved: c36, c38, c39, c40, c42, c43, c44, c45, c47. The conic-section propositions (c01–c32) use different
parametrisations of the sections and of contact on the two sides and are not proved equivalent here;
the other records differ in content or have a def on one side only (see the fidelity report).
-/

namespace OldestOpen.Listed.r3u22.FidelityProofs

open OldestOpen.Euclid EuclideanGeometry
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2 mem_line_iff mem_line_det affInd_iff)

lemma li_of_orth {e n : Pt} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : inner ℝ e n = 0) :
    LinearIndependent ℝ ![e, n] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg (fun w => inner ℝ e w) h
  have h2 := congrArg (fun w => inner ℝ n w) h
  have hne : inner ℝ n e = (0 : ℝ) := by rw [real_inner_comm]; exact hen
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he, hn, hen, hne,
    inner_zero_right] at h1 h2
  constructor <;> nlinarith

lemma lt_of_sq' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by nlinarith

lemma le_of_sq' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

end OldestOpen.Listed.r3u22.FidelityProofs

namespace OldestOpen.Listed.r3u22

open OldestOpen.Euclid EuclideanGeometry FidelityProofs
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2 mem_line_iff mem_line_det affInd_iff)

theorem c38_equiv : OldestOpen.Listed.r3u22.c38 ↔ OldestOpen.Listed.r3u22.Blind.c38 := by
  constructor
  · intro hM O u v p hF hp
    obtain ⟨⟨hu, hv, -⟩, huv⟩ := hF
    obtain ⟨-, hB, hC⟩ := hM O u v _ p hu hv huv hp rfl
    dsimp only
    refine ⟨?_, hB, hC⟩
    intro P hP hne
    simp only [Blind.parab, Set.mem_ofPred_eq] at hP
    obtain ⟨x, y, rfl, hxy⟩ := hP
    have hx : 0 < x := by
      rcases lt_trichotomy x 0 with h | h | h
      · nlinarith [sq_nonneg y]
      · exfalso; apply hne
        have h2 : y ^ 2 = 0 := by rw [hxy, h, mul_zero]
        have hy : y = 0 := by simpa using h2
        simp [Blind.coord, h, hy]
      · exact h
    have := hC x y hxy
    exact lt_of_sq' dist_nonneg dist_nonneg (by simp only [Blind.coord]; rw [this]; nlinarith)
  · intro hB V e n G ℓ he hn hen hℓ hG
    subst hG
    have h := hB V e n ℓ ⟨⟨he, hn, li_of_orth he hn hen⟩, hen⟩ hℓ
    simp only [Blind.coord] at h
    obtain ⟨-, h2, h3⟩ := h
    refine ⟨fun x y hxy => ?_, h2, h3⟩
    have := h3 x y hxy
    exact le_of_sq' dist_nonneg dist_nonneg (by rw [this]; nlinarith [sq_nonneg x])

theorem c39_equiv : OldestOpen.Listed.r3u22.c39 ↔ OldestOpen.Listed.r3u22.Blind.c39 := by
  constructor
  · intro hM O u v p d hF hp hd
    obtain ⟨⟨hu, hv, -⟩, huv⟩ := hF
    obtain ⟨-, hB, hC⟩ := hM O u v _ p d hu hv huv hp hd rfl
    dsimp only
    refine ⟨?_, hB, hC⟩
    intro P hP hne
    simp only [Blind.hyp, Set.mem_ofPred_eq] at hP
    obtain ⟨x, y, rfl, hx0, hxy⟩ := hP
    have hx : 0 < x := by
      rcases hx0.lt_or_eq with h | h
      · exact h
      · exfalso; apply hne
        have h2 : y ^ 2 = 0 := by rw [hxy, ← h]; ring
        have hy : y = 0 := by simpa using h2
        simp [Blind.coord, ← h, hy]
    have := hC x y hx0 hxy
    have hpos : 0 < x * (x * (d + p) / d) := by positivity
    exact lt_of_sq' dist_nonneg dist_nonneg (by simp only [Blind.coord]; rw [this]; linarith)
  · intro hB V e n G ℓ D he hn hen hℓ hD hG
    subst hG
    have h := hB V e n ℓ D ⟨⟨he, hn, li_of_orth he hn hen⟩, hen⟩ hℓ hD
    simp only [Blind.coord] at h
    obtain ⟨-, h2, h3⟩ := h
    refine ⟨fun x y hx hxy => ?_, h2, h3⟩
    have := h3 x y hx hxy
    have hpos : 0 ≤ x * (x * (D + ℓ) / D) := by positivity
    exact le_of_sq' dist_nonneg dist_nonneg (by rw [this]; linarith)

theorem c40_equiv : OldestOpen.Listed.r3u22.c40 ↔ OldestOpen.Listed.r3u22.Blind.c40 := by
  constructor
  · intro hM O u v p d hF hp hpd
    obtain ⟨⟨hu, hv, -⟩, huv⟩ := hF
    obtain ⟨-, hB, hC⟩ := hM O u v _ _ p d hu hv huv hp hpd rfl rfl
    have hd : 0 < d := by linarith
    dsimp only
    -- range of the abscissa
    have range : ∀ x y : ℝ, y ^ 2 = p * x - p / d * x ^ 2 → 0 ≤ x ∧ x ≤ d ∧ (x = 0 ∨ x = d → y = 0) := by
      intro x y hxy
      have key : p * (x * (d - x)) = d * y ^ 2 := by rw [hxy]; field_simp
      have h0 : 0 ≤ x * (d - x) := by nlinarith [sq_nonneg y]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      rintro (h | h)
      · have : d * y ^ 2 = 0 := by rw [← key, h]; ring
        have : y ^ 2 = 0 := by
          rcases mul_eq_zero.1 this with h' | h'
          · linarith
          · exact h'
        simpa [Blind.coord] using this
      · have : d * y ^ 2 = 0 := by rw [← key, h]; ring
        have : y ^ 2 = 0 := by
          rcases mul_eq_zero.1 this with h' | h'
          · linarith
          · exact h'
        simpa [Blind.coord] using this
    refine ⟨?_, ?_, ?_, hB, hC⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0:ℝ) < p / 2)]
    · intro P hP hne
      simp only [Blind.ell, Set.mem_ofPred_eq] at hP
      obtain ⟨x, y, rfl, hxy⟩ := hP
      obtain ⟨hx0, -, hy⟩ := range x y hxy
      have hx : 0 < x := by
        rcases hx0.lt_or_eq with h | h
        · exact h
        · exfalso; apply hne
          have := hy (Or.inl h.symm)
          simp [Blind.coord, ← h, this]
      have := hC x y hxy
      have hpos : 0 < x * (x * (d - p) / d) := by
        have : 0 < d - p := by linarith
        positivity
      exact lt_of_sq' dist_nonneg dist_nonneg (by simp only [Blind.coord]; rw [this]; linarith)
    · intro P hP hne
      simp only [Blind.ell, Set.mem_ofPred_eq] at hP
      obtain ⟨x, y, rfl, hxy⟩ := hP
      obtain ⟨-, hxd, hy⟩ := range x y hxy
      have hx : x < d := by
        rcases hxd.lt_or_eq with h | h
        · exact h
        · exfalso; apply hne
          have := hy (Or.inr h)
          simp [Blind.coord, h, this]
      have h0 : (0 : ℝ) ^ 2 = p * d - p / d * d ^ 2 := by field_simp; ring
      have := hB x y d 0 hxy h0 hx
      simpa [Blind.coord] using this
  · intro hB V e n G V' ℓ D he hn hen hℓ hD hG hV'
    subst hG hV'
    have h := hB V e n ℓ D ⟨⟨he, hn, li_of_orth he hn hen⟩, hen⟩ hℓ hD
    dsimp only at h
    obtain ⟨-, h1, h1', h2, h3⟩ := h
    refine ⟨fun x y hxy => ⟨?_, ?_⟩, h2, h3⟩
    · rcases eq_or_ne (Blind.coord V e n x y) V with h | h
      · rw [show V + x • e + y • n = V from h]
      · exact (h1 _ (by simp only [Blind.ell, Set.mem_ofPred_eq]; exact ⟨x, y, rfl, hxy⟩) h).le
    · rcases eq_or_ne (Blind.coord V e n x y) (V + D • e) with h | h
      · rw [show V + x • e + y • n = V + D • e from h]
      · exact (h1' _ (by simp only [Blind.ell, Set.mem_ofPred_eq]; exact ⟨x, y, rfl, hxy⟩) h).le

theorem c42_equiv : OldestOpen.Listed.r3u22.c42 ↔ OldestOpen.Listed.r3u22.Blind.c42 := by
  constructor
  · intro hM O u v p g yM hF hp hg hyM
    obtain ⟨⟨hu, hv, -⟩, huv⟩ := hF
    dsimp only
    -- the formula of the main statement, for either sign of the ordinate `yM`
    have hC : ∀ x y : ℝ, y ^ 2 = p * x →
        dist (O + g • u) (Blind.coord O u v x y) ^ 2 =
          dist (O + g • u) (Blind.coord O u v (g - p / 2) yM) ^ 2 + (x - (g - p / 2)) ^ 2 := by
      have hpos : 0 < yM ^ 2 := by rw [hyM]; nlinarith
      rcases lt_or_gt_of_ne (show yM ≠ 0 by rintro rfl; simp at hpos) with hneg | hpos'
      · have hv' : ‖-v‖ = 1 := by rw [norm_neg, hv]
        have huv' : inner ℝ u (-v) = (0 : ℝ) := by rw [inner_neg_right, huv, neg_zero]
        obtain ⟨-, -, -, hC⟩ := hM O u (-v) _ (Blind.coord O u v (g - p / 2) yM) p g (-yM) hu hv' huv'
          hp hg rfl (by linarith) (by rw [neg_sq, hyM]) (by simp only [Blind.coord, neg_smul_neg])
        intro x y hxy
        have := hC x (-y) (by rw [neg_sq, hxy])
        simpa only [Blind.coord, neg_smul_neg] using this
      · obtain ⟨-, -, -, hC⟩ := hM O u v _ (Blind.coord O u v (g - p / 2) yM) p g yM hu hv huv
          hp hg rfl hpos' hyM rfl
        exact hC
    refine ⟨?_, ?_, hC⟩
    · intro P hP
      simp only [Blind.parab, Set.mem_ofPred_eq] at hP
      obtain ⟨x, y, rfl, hxy⟩ := hP
      exact le_of_sq' dist_nonneg dist_nonneg (by rw [hC x y hxy]; nlinarith [sq_nonneg (x - (g - p / 2))])
    · intro x₁ y₁ x₂ y₂ h1 h2 _ _ hlt
      have := sq_lt_sq.2 hlt
      exact lt_of_sq' dist_nonneg dist_nonneg (by rw [hC x₁ y₁ h1, hC x₂ y₂ h2]; linarith)
  · intro hB V e n G P₀ ℓ g y₀ he hn hen hℓ hg hG hy₀ hyy hP₀
    subst hG hP₀
    have h := hB V e n ℓ g y₀ ⟨⟨he, hn, li_of_orth he hn hen⟩, hen⟩ hℓ hg hyy
    simp only [Blind.coord] at h
    obtain ⟨-, -, hC⟩ := h
    refine ⟨fun x y hxy => ?_, fun x₁ y₁ x₂ y₂ _ _ h1 h2 ha hb => ?_,
      fun x₁ y₁ x₂ y₂ _ _ h1 h2 ha hb => ?_, hC⟩
    · exact le_of_sq' dist_nonneg dist_nonneg (by rw [hC x y hxy]; nlinarith [sq_nonneg (x - (g - ℓ / 2))])
    · exact lt_of_sq' dist_nonneg dist_nonneg (by rw [hC x₁ y₁ h1, hC x₂ y₂ h2]; nlinarith)
    · exact lt_of_sq' dist_nonneg dist_nonneg (by rw [hC x₁ y₁ h1, hC x₂ y₂ h2]; nlinarith)

theorem c44_equiv : OldestOpen.Listed.r3u22.c44 ↔ OldestOpen.Listed.r3u22.Blind.c44 := by
  constructor
  · intro hM O A B E G₁ G₂ Z₁ Z₂ hOA hOB hl hE1 hE2 hG1 hp1 hG2 hp2 hZ1 hZ2 hc
    have hab : det2 (A - O) (B - O) ≠ 0 := by
      intro h0
      apply hl
      apply le_antisymm
      · apply affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ O B)
        rw [mem_line_det hOB]; simp only [det2, PiLp.sub_apply] at h0 ⊢; linear_combination -h0
      · apply affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ O A)
        rw [mem_line_det hOA]; exact h0
    rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair,
      vectorSpan_pair_rev] at hp1 hp2
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.1 (hp1 ▸ Submodule.mem_span_singleton_self (E -ᵥ G₁))
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.1 (hp2 ▸ Submodule.mem_span_singleton_self (E -ᵥ G₂))
    simp only [vsub_eq_sub] at hc₁ hc₂
    obtain ⟨t₁, rfl⟩ := mem_line_iff.1 hG1
    obtain ⟨t₂, rfl⟩ := mem_line_iff.1 hG2
    obtain ⟨a₁, rfl⟩ := mem_line_iff.1 hZ1
    obtain ⟨a₂, rfl⟩ := mem_line_iff.1 hZ2
    have ht₁ : t₁ ≠ 0 := by
      rintro rfl
      apply hE2; rw [mem_line_iff]; refine ⟨c₁, ?_⟩; rw [hc₁]; module
    have ht₂ : t₂ ≠ 0 := by
      rintro rfl
      apply hE1; rw [mem_line_iff]; refine ⟨c₂, ?_⟩; rw [hc₂]; module
    refine hM O (O + t₁ • (A - O)) (O + t₂ • (B - O)) E (O + a₁ • (A - O)) (O + a₂ • (B - O))
      ?_ ⟨c₁ / t₂, ?_⟩ ⟨c₂ / t₁, ?_⟩ ?_ ?_ hc
    · rw [affInd_iff]
      have : det2 (O + t₁ • (A - O) - O) (O + t₂ • (B - O) - O) = t₁ * t₂ * det2 (A - O) (B - O) := by
        simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; exact mul_ne_zero (mul_ne_zero ht₁ ht₂) hab
    · rw [← hc₁, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht₂]
    · rw [← hc₂, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht₁]
    · exact mem_line_iff.2 ⟨a₁ / t₁, by rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht₁]⟩
    · exact mem_line_iff.2 ⟨a₂ / t₂, by rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht₂]⟩
  · intro hB O A B E X Y hAI ⟨r, hr⟩ ⟨s, hs⟩ hX hY hc
    have hab := affInd_iff.1 hAI
    have c0 := congrArg (· 0) hr; have c1 := congrArg (· 1) hr
    have d0 := congrArg (· 0) hs; have d1 := congrArg (· 1) hs
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at c0 c1 d0 d1
    have hr1 : (1 - r) * det2 (A - O) (B - O) = 0 := by
      simp only [det2, PiLp.sub_apply]
      linear_combination (A 0 - O 0) * (c1 - d1) - (A 1 - O 1) * (c0 - d0)
    have hr1' : r = 1 := by have := (mul_eq_zero.1 hr1).resolve_right hab; linarith
    have hE : E = A + B - O := by
      rw [hr1', one_smul, sub_eq_iff_eq_add] at hr; rw [hr]; abel
    have hOA : O ≠ A := by rintro rfl; simp [det2] at hab
    have hOB : O ≠ B := by rintro rfl; simp [det2] at hab
    refine hB O A B E A B X Y hOA hOB ?_ ?_ ?_ (right_mem_affineSpan_pair ℝ O A) ?_
      (right_mem_affineSpan_pair ℝ O B) ?_ hX hY hc
    · intro h
      have hm : B ∈ line[ℝ, O, A] := h ▸ right_mem_affineSpan_pair ℝ O B
      rw [mem_line_det hOA] at hm
      exact hab hm
    · rw [mem_line_det hOA, hE]; intro h; apply hab
      simp only [det2, PiLp.sub_apply, PiLp.add_apply] at h ⊢; linear_combination h
    · rw [mem_line_det hOB, hE]; intro h; apply hab
      simp only [det2, PiLp.sub_apply, PiLp.add_apply] at h ⊢; linear_combination -h
    · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair,
        vectorSpan_pair_rev, vsub_eq_sub, vsub_eq_sub, show E - A = B - O by rw [hE]; abel]
    · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair,
        vectorSpan_pair_rev, vsub_eq_sub, vsub_eq_sub, show E - B = A - O by rw [hE]; abel]

theorem c47_equiv : OldestOpen.Listed.r3u22.c47 ↔ OldestOpen.Listed.r3u22.Blind.c47 := Iff.rfl

theorem c36_equiv : OldestOpen.Listed.r3u22.c36 ↔ OldestOpen.Listed.r3u22.Blind.c36 := by
  constructor
  · intro h O u v n p d y hf hp hd hnc hn hnu hy
    have := h O u n v (O + (d / 2) • u) (O + (d / 2) • u + y • v) (O + (p / 2) • n) p d y hf.1 hn
      (by rw [real_inner_comm]; exact hnu) hf.2.1 hf.2.2 hp hd hnc rfl rfl rfl hy
    rw [dist_eq_norm] at this
    exact this
  · intro h b e n w d a h' ℓ D y he hn hen hw hli hℓ hD hnc hd ha hh hy
    subst hd ha hh
    have := h b e w n ℓ D y ⟨he, hw, hli⟩ hℓ hD hnc hn (by rw [real_inner_comm]; exact hen) hy
    rw [dist_eq_norm]
    exact this

theorem c43_equiv : OldestOpen.Listed.r3u22.c43 ↔ OldestOpen.Listed.r3u22.Blind.c43 := Iff.rfl

theorem c45_equiv : OldestOpen.Listed.r3u22.c45 ↔ OldestOpen.Listed.r3u22.Blind.c45 := Iff.rfl

end OldestOpen.Listed.r3u22
