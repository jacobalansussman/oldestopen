import OldestOpen.Listed.r3u51a
import OldestOpen.Listed.r3u51b
import OldestOpen.Fidelity.r3u51Blind

/-!
# r3u51: main statements against the blind ones

Each `<name>_equiv` turns one statement into the other. Records whose two statements differ in
content, or whose equivalence was not proved, have no theorem here (see `r3u51-fidelity.json`).
-/

namespace OldestOpen.Listed.r3u51

open EuclideanGeometry OldestOpen.Euclid Real
open scoped RealInnerProductSpace

namespace Fid

lemma inner_swap (a b v : Pt) : ⟪a - b, v⟫ = 0 ↔ ⟪b - a, v⟫ = 0 := by
  rw [← neg_sub, inner_neg_left, neg_eq_zero]

lemma inner_swap_r (v a b : Pt) : ⟪v, a - b⟫ = 0 ↔ ⟪v, b - a⟫ = 0 := by
  rw [← neg_sub, inner_neg_right, neg_eq_zero]

lemma dlm (R K : Pt) : dist R (midpoint ℝ R K) = dist R K / 2 := by
  rw [dist_left_midpoint, Real.norm_eq_abs, abs_two]; ring

lemma drm (R K : Pt) : dist K (midpoint ℝ R K) = dist R K / 2 := by
  rw [dist_right_midpoint, Real.norm_eq_abs, abs_two]; ring

/-- A line through `R` tangent at `Q` (`RQ ⊥ QO`) with `R` on the circle meets it only at `Q`. -/
lemma tangent_eq {R Q O : Pt} (h : ⟪R - Q, Q - O⟫ = 0) (hd : dist R O = dist Q O) : R = Q := by
  have e : ‖R - O‖ ^ 2 = ‖R - Q‖ ^ 2 + ‖Q - O‖ ^ 2 := by
    rw [show R - O = (R - Q) + (Q - O) by abel, norm_add_sq_real, h]; ring
  rw [dist_eq_norm, dist_eq_norm] at hd
  rw [hd] at e
  have : ‖R - Q‖ = 0 := by nlinarith [norm_nonneg (R - Q)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

lemma step_eq : ∀ l : List Bool, Blind.step l = Ha.step l
  | [] => rfl
  | true :: _ => rfl
  | false :: l => by simp only [Blind.step, Ha.step, step_eq l]

lemma row_eq (n k : ℕ) : Blind.row n k = Ha.row n k := by
  have : Blind.step = Ha.step := funext step_eq
  simp only [Blind.row, Ha.row, this]

lemma nasta_eq : ∀ n k : ℕ, Blind.nasta n k = Ha.nasta n k
  | 0, _ => rfl
  | n + 1, k => by simp only [Blind.nasta, Ha.nasta, nasta_eq n]

end Fid

open Fid

theorem c01_equiv : c01 ↔ Blind.c01 := by
  unfold c01 Blind.c01 Blind.Tri
  constructor
  · intro h Q R U X I h1 h2 h3 h4 h5 h6
    exact h Q R U X I h1 ((inner_swap _ _ _).2 h2) ((inner_swap _ _ _).2 h3) h4 h5 h6
  · intro h Q R U X I h1 h2 h3 h4 h5 h6
    exact h Q R U X I h1 ((inner_swap _ _ _).2 h2) ((inner_swap _ _ _).2 h3) h4 h5 h6

theorem c04_equiv : c04 ↔ Blind.c04 := by
  unfold c04 Blind.c04 Blind.Tri
  constructor
  · intro h R Q K W N ht h1 h2 hWQ _ hN2
    have hm := h R Q K W ht h1 h2 hWQ
    obtain ⟨s, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ)).mp hN2
    rw [Ha.inner_eq] at hm ⊢
    simp only [Ha.lmap_apply, PiLp.sub_apply] at hm ⊢
    linear_combination s * hm
  · intro h R Q K W ht h1 h2 hWQ
    have hRK : R ≠ K := by
      have := ht.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
      simpa using this
    rw [Ha.inner_eq] at h1 h2 ⊢
    simp only [PiLp.sub_apply] at h1 h2 ⊢
    set D := (W 0 - Q 0) * (K 1 - R 1) - (W 1 - Q 1) * (K 0 - R 0) with hD
    by_cases hD0 : D = 0
    · -- `QW ∥ RK`: then the hypotheses force `QW ⊥ RK` as well, so `W = Q` or `R = K`
      have hd := Ha.pos_of_ne (W - Q) (sub_ne_zero.mpr hWQ)
      have he := Ha.pos_of_ne (K - R) (sub_ne_zero.mpr hRK.symm)
      simp only [PiLp.sub_apply] at hd he
      have hdot : (W 0 - Q 0) * (K 0 - R 0) + (W 1 - Q 1) * (K 1 - R 1) = 0 := by
        linear_combination h1 + h2
      exfalso
      have : ((W 0 - Q 0) ^ 2 + (W 1 - Q 1) ^ 2) * ((K 0 - R 0) ^ 2 + (K 1 - R 1) ^ 2) = 0 := by
        linear_combination ((W 0 - Q 0) * (K 0 - R 0) + (W 1 - Q 1) * (K 1 - R 1)) * hdot + D * hD0
      exact (mul_pos hd he).ne' this
    · -- the foot `N` of the line `QW` on `RK`
      set s := ((R 0 - Q 0) * (K 1 - R 1) - (R 1 - Q 1) * (K 0 - R 0)) / D with hs
      set t := ((R 0 - Q 0) * (W 1 - Q 1) - (R 1 - Q 1) * (W 0 - Q 0)) / D with ht'
      have e0 : (AffineMap.lineMap Q W s : Pt) 0 = (AffineMap.lineMap R K t : Pt) 0 := by
        rw [Ha.lmap_apply, Ha.lmap_apply, hs, ht']
        field_simp
        rw [hD]
        ring
      have e1 : (AffineMap.lineMap Q W s : Pt) 1 = (AffineMap.lineMap R K t : Pt) 1 := by
        rw [Ha.lmap_apply, Ha.lmap_apply, hs, ht']
        field_simp
        rw [hD]
        ring
      have hN : (AffineMap.lineMap Q W s : Pt) = AffineMap.lineMap R K t := by
        ext i
        fin_cases i
        exacts [e0, e1]
      have hb := h R Q K W (AffineMap.lineMap Q W s) ht
        (by rw [Ha.inner_eq]; simpa only [PiLp.sub_apply] using h1)
        (by rw [Ha.inner_eq]; simpa only [PiLp.sub_apply] using h2) hWQ
        (by rw [hN]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _)
        (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      rw [Ha.inner_eq] at hb
      simp only [Ha.lmap_apply, PiLp.sub_apply] at hb
      have hs0 : s ≠ 0 := by
        intro hs0
        have hQ : Q ∈ line[ℝ, R, K] := by
          have : (AffineMap.lineMap Q W s : Pt) = Q := by rw [hs0]; simp
          rw [← this, hN]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
        have hc := collinear_insert_of_mem_affineSpan_pair hQ
        rw [Set.insert_comm] at hc
        exact (affineIndependent_iff_not_collinear_set.mp ht) hc
      have : s * ((W 0 - Q 0) * (K 0 - R 0) + (W 1 - Q 1) * (K 1 - R 1)) = 0 := by
        linear_combination hb
      exact (mul_eq_zero.mp this).resolve_left hs0

theorem c08_equiv : c08 ↔ Blind.c08 := by
  unfold c08 Blind.c08
  constructor
  · intro h O R Q U K V A X H r hr hR hQ hRQ _ _ ht1 ht2 hK hV hKV hVl hA hAQ hAR hpar hX1 hX2
      hH hXH
    exact h O R K Q U V A X H r hr hR hK hQ hV hA hRQ ht1 ht2 hKV.symm hVl hAQ hpar hAR hX1 hX2 hH
      ((inner_swap_r _ _ _).1 hXH)
  · intro h O R K Q U V A X H ρ hρ hR hK hQ hV hA hRQ ht1 ht2 hVK hVl hAQ hpar hAR hX1 hX2 hH hXH
    have hUR : U ≠ R := by
      rintro rfl
      exact hRQ (tangent_eq ht2 (hR.trans hQ.symm))
    have hUQ : U ≠ Q := by
      rintro rfl
      exact hRQ (tangent_eq ht1 (hQ.trans hR.symm)).symm
    exact h O R Q U K V A X H ρ hρ hR hQ hRQ hUR hUQ ht1 ht2 hK hV hVK.symm hVl hA hAQ hAR hpar
      hX1 hX2 hH ((inner_swap_r _ _ _).1 hXH)

theorem c10_equiv : c10 ↔ Blind.c10 := by
  unfold c10 Blind.c10
  constructor
  · intro h R K Q A U B hRK hQ hA hQA hs ht1 ht2 hB1 hB2
    by_cases hUB : U = B
    · subst hUB; simp
    have hQn := hs.left_notMem
    have hAn := hs.right_notMem
    exact h (midpoint ℝ R K) R K U Q A B (dist R K / 2) (by have := dist_pos.mpr hRK; linarith) rfl
      (dlm R K) hQ hA hQA
      (fun e => hQn (e ▸ left_mem_affineSpan_pair ℝ R K))
      (fun e => hQn (e ▸ right_mem_affineSpan_pair ℝ R K))
      (fun e => hAn (e ▸ left_mem_affineSpan_pair ℝ R K))
      (fun e => hAn (e ▸ right_mem_affineSpan_pair ℝ R K)) hs ht1 ht2 hB1 hB2 hUB
  · intro h O R K U Q A B ρ hρ hO hR hQ hA hQA _ _ _ _ hs ht1 ht2 hB1 hB2 _
    subst hO
    have hRK : R ≠ K := by
      rintro rfl; simp at hR; linarith
    rw [dlm] at hR
    exact h R K Q A U B hRK (hQ.trans hR.symm) (hA.trans hR.symm) hQA hs ht1 ht2 hB1 hB2

theorem c12_equiv : c12 ↔ Blind.c12 := by
  unfold c12 Blind.c12
  constructor
  · intro h R U K Q A X hRU hK hQ hKQ hO hA hRA hX hUX
    exact h (midpoint ℝ R U) R U K Q A X (dist R U / 2) (by have := dist_pos.mpr hRU; linarith) rfl
      (dlm R U) (drm R U) hK hQ hKQ hO hA hRA hX hUX
  · intro h O R U K Q A X ρ hρ hO hR _ hK hQ hKQ hOn hA hRA hX hUX
    subst hO
    have hRU : R ≠ U := by
      rintro rfl; simp at hR; linarith
    rw [dlm] at hR
    exact h R U K Q A X hRU (hK.trans hR.symm) (hQ.trans hR.symm) hKQ hOn hA hRA hX hUX

theorem c15_equiv : c15 ↔ Blind.c15 := by
  have e : ({Ha.bha, Ha.ma, Ha.ja, Ha.sa, Ha.ra, Ha.ta, Ha.ya, Ha.na} : Finset (Fin 3 → Bool)) =
      [Blind.bha, Blind.ma, Blind.ja, Blind.sa, Blind.ra, Blind.ta, Blind.ya, Blind.na].toFinset := by
    decide
  unfold c15 Blind.c15
  rw [e]
  set L := [Blind.bha, Blind.ma, Blind.ja, Blind.sa, Blind.ra, Blind.ta, Blind.ya, Blind.na]
  have hlen : L.length = 8 := rfl
  constructor
  · rintro ⟨hu, hc⟩
    refine ⟨?_, fun w => List.mem_toFinset.mp (hu ▸ Finset.mem_univ w)⟩
    rw [List.card_toFinset] at hc
    exact List.dedup_eq_self.mp ((List.dedup_sublist L).eq_of_length (hc.trans hlen.symm))
  · rintro ⟨hn, hm⟩
    exact ⟨(Finset.eq_univ_iff_forall.mpr fun w => List.mem_toFinset.mpr (hm w)).symm,
      (List.toFinset_card_of_nodup hn).trans hlen⟩

theorem c16_equiv : c16 ↔ Blind.c16 := by
  unfold c16 Blind.c16
  simp only [row_eq]
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨by simp, fun w hw => ⟨0, by norm_num, ?_⟩, rfl⟩
      rw [List.length_eq_zero_iff.mp hw]; rfl
    obtain ⟨_, hu, hl⟩ := h n hn
    refine ⟨List.Nodup.map_on ?_ List.nodup_range, fun w hw => ?_, hl⟩
    · intro x hx y hy hxy
      rw [List.mem_range] at hx hy
      exact (hu _ (Ha.row_spec n x hx).1).unique ⟨hx, rfl⟩ ⟨hy, by rw [← row_eq, ← row_eq]; exact hxy.symm⟩
    · obtain ⟨k, ⟨hk, hk'⟩, _⟩ := hu w hw
      exact ⟨k, hk, hk'⟩
  · intro h n _
    obtain ⟨hnd, he, hl⟩ := h n
    refine ⟨rfl, fun l hl' => ?_, hl⟩
    obtain ⟨k, hk, hk'⟩ := he l hl'
    refine ⟨k, ⟨hk, hk'⟩, fun j ⟨hj, hj'⟩ => ?_⟩
    exact List.inj_on_of_nodup_map hnd (List.mem_range.mpr hj) (List.mem_range.mpr hk)
      (by rw [row_eq, row_eq]; exact hj'.trans hk'.symm)

theorem c17_equiv : c17 ↔ Blind.c17 := by
  unfold c17 Blind.c17
  simp only [row_eq]
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨rfl, rfl, fun k h1 h2 => by simp at h2⟩
    exact h n hn
  · intro h n _
    exact h n

theorem c18_equiv : c18 ↔ Blind.c18 := by
  have e : ∀ n : ℕ, Fintype.card {p : (Fin n → Bool) × (Fin n → Bool) // p.1 ≠ p.2} =
      ((Finset.univ : Finset (Fin n → Bool)).offDiag).card := by
    intro n
    rw [Fintype.card_subtype]
    congr 1
    ext p
    simp [Finset.mem_offDiag]
  unfold c18 Blind.c18
  simp only [e]
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.offDiag_card]; simp
    exact h n hn
  · intro h n _
    exact h n

theorem c19_equiv : c19 ↔ Blind.c19 := by
  unfold c19 Blind.c19
  simp only [row_eq, nasta_eq]
  constructor
  · intro h n k hk1 hk2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : k = 1 := by simp at hk2; omega
      rfl
    exact h n k hn hk1 hk2
  · intro h n k _ hk1 hk2
    exact h n k hk1 hk2

theorem c42_equiv : c42 ↔ Blind.c42 := by
  unfold c42 Blind.c42
  constructor
  · rintro ⟨⟨k, hk, h⟩, h2⟩
    exact ⟨⟨⟨k, hk⟩, by show k = 6 - k; omega⟩,
      fun ⟨i, hi⟩ => h2 ⟨i, i.2, by omega⟩⟩
  · rintro ⟨⟨i, hi⟩, h2⟩
    exact ⟨⟨i, i.2, by omega⟩, fun ⟨k, hk, h⟩ => h2 ⟨⟨k, hk⟩, by show k = 7 - k; omega⟩⟩

theorem c43_equiv : c43 ↔ Blind.c43 := by
  unfold c43 Blind.c43 Blind.Multiple Blind.Superparticular
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a b c ha hb hc => h1 a b c ha (Or.inl ⟨hb, hc⟩),
      fun a b c ha hb hc => h1 a b c ha (Or.inr ⟨hb, hc⟩), h2⟩
  · rintro ⟨h1, h1', h2⟩
    refine ⟨fun a b c ha h => ?_, h2⟩
    rcases h with ⟨hb, hc⟩ | ⟨hb, hc⟩
    exacts [h1 a b c ha hb hc, h1' a b c ha hb hc]

theorem c44_equiv : c44 ↔ Blind.c44 := by
  unfold c44 Blind.c44
  constructor
  · rintro ⟨⟨k, hk, h⟩, h2⟩
    exact ⟨⟨⟨k, hk⟩, by show k = 6 - k; omega⟩,
      fun ⟨i, hi⟩ => h2 ⟨i, i.2, by omega⟩⟩
  · rintro ⟨⟨i, hi⟩, h2⟩
    exact ⟨⟨i, i.2, by omega⟩, fun ⟨k, hk, h⟩ => h2 ⟨⟨k, hk⟩, by show k = 7 - k; omega⟩⟩

theorem c02_equiv : c02 ↔ Blind.c02 := Iff.rfl

theorem c03_equiv : c03 ↔ Blind.c03 := Iff.rfl

theorem c09_equiv : c09 ↔ Blind.c09 := by
  have key : ∀ R U K Q X : Pt, Sbtw ℝ R X U → Sbtw ℝ K X Q →
      (⟪U - R, Q - K⟫ = 0 ↔ ∠ R X K = π / 2) := by
    intro R U K Q X h1 h2
    obtain ⟨⟨s, ⟨_, _⟩, hX⟩, hXR, _⟩ := h1
    obtain ⟨⟨t, ⟨_, _⟩, hX'⟩, hXK, _⟩ := h2
    have hs : s ≠ 0 := by rintro rfl; apply hXR; rw [← hX]; simp
    have ht : t ≠ 0 := by rintro rfl; apply hXK; rw [← hX']; simp
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    have e1 : R -ᵥ X = (-s) • (U - R) := by
      rw [← hX, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub, vadd_eq_add]; module
    have e2 : K -ᵥ X = (-t) • (Q - K) := by
      rw [← hX', AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub, vadd_eq_add]; module
    rw [e1, e2, real_inner_smul_left, real_inner_smul_right]
    simp [hs, ht]
  constructor
  · intro h O R U K Q X r hR hU hK hQ h1 h2 hang hXO
    have hRU : R ≠ U := h1.left_ne_right
    have hKQ : K ≠ Q := h2.left_ne_right
    have hr : 0 < r := by
      have h0 := dist_nonneg (x := R) (y := O)
      rw [hR] at h0
      rcases eq_or_lt_of_le h0 with h0 | h0
      · exfalso; apply hRU; rw [← h0] at hR hU; rw [dist_eq_zero.1 hR, dist_eq_zero.1 hU]
      · exact h0
    exact h O R U K Q X r hr hR hU hK hQ hRU hKQ h1 h2 hXO ((key R U K Q X h1 h2).2 hang)
  · intro h O R U K Q X ρ _ hR hU hK hQ _ _ h1 h2 hXO hperp
    exact h O R U K Q X ρ hR hU hK hQ h1 h2 ((key R U K Q X h1 h2).1 hperp) hXO

theorem c33_equiv : c33 ↔ Blind.c33 := Iff.rfl

theorem c36_equiv : c36 ↔ Blind.c36 := Iff.rfl

theorem c49_equiv : c49 ↔ Blind.c49 := Iff.rfl

theorem c50_equiv : c50 ↔ Blind.c50 := Iff.rfl

end OldestOpen.Listed.r3u51
