import OldestOpen.Listed.r3u34a
import OldestOpen.Listed.r3u34b
import OldestOpen.Fidelity.r3u34Blind

/-!
# r3u34: main statements versus blind statements

Equivalences proved: c04, c05, c09, c10, c12, c13, c25, c26, c27, c28, c30, c37.
Not equivalent (see the fidelity report): c07 (the blind statement also allows zero parts, where it fails), c14, c29,
c48.
-/

namespace OldestOpen.Fidelity.r3u34

open OldestOpen.Euclid OldestOpen.Euclid.BookI EuclideanGeometry
open scoped Real

theorem c04_equiv : OldestOpen.Listed.r3u34.c04 ↔ OldestOpen.Listed.r3u34.Blind.c04 := by
  unfold OldestOpen.Listed.r3u34.c04 OldestOpen.Listed.r3u34.Blind.c04
  constructor
  · intro h A B C hAB hCB hB
    have hT : AffineIndependent ℝ ![A, B, C] := by
      rw [Prop43to46Aux.affInd_iff]
      intro hd
      have hp := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord A B C).1 hB
      have key : dist A B ^ 2 * dist C B ^ 2 = 0 := by
        rw [Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord]
        simp only [Prop43to46Aux.det2, PiLp.sub_apply] at hd
        linear_combination ((A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1)) * hp +
          ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) * hd
      have := mul_pos (pow_pos (dist_pos.2 hAB) 2) (pow_pos (dist_pos.2 hCB) 2)
      linarith
    rw [h A B C hT hB, dist_comm B A]
  · intro h A B C hT hB
    have hT' := Prop43to46Aux.affInd_iff.1 hT
    have hAB : A ≠ B := by
      rintro rfl; apply hT'; simp only [Prop43to46Aux.det2, PiLp.sub_apply]; ring
    have hCB : C ≠ B := by
      rintro rfl; apply hT'; simp only [Prop43to46Aux.det2, PiLp.sub_apply]; ring
    rw [h A B C hAB hCB hB, dist_comm A B]

theorem c05_equiv : OldestOpen.Listed.r3u34.c05 ↔ OldestOpen.Listed.r3u34.Blind.c05 := by
  unfold OldestOpen.Listed.r3u34.c05 OldestOpen.Listed.r3u34.Blind.c05
  constructor
  · intro h A B C D hAB hDC hAD hA hD hS
    refine h A B C D hAB hDC hAD ?_ hA
    obtain ⟨hW, hBn, hCn⟩ := hS
    rcases (AffineSubspace.wSameSide_iff_exists_left (left_mem_affineSpan_pair ℝ A D)).1 hW with
      hB | ⟨p, hp, hray⟩
    · exact absurd hB hBn
    have hv : B -ᵥ A ≠ 0 := by rw [vsub_eq_sub]; exact sub_ne_zero.2 (Ne.symm hAB)
    have hw : C -ᵥ p ≠ 0 := by
      rw [vsub_eq_sub]; intro h0; exact hCn (by rw [sub_eq_zero.1 h0]; exact hp)
    obtain ⟨r, hr, hrv⟩ := hray.exists_pos_left hv hw
    obtain ⟨t, rfl⟩ := Prop43to46Aux.mem_line_iff.1 hp
    rw [vsub_eq_sub, vsub_eq_sub] at hrv
    have e0 := congrArg (fun x : Pt => x 0) hrv
    have e1 := congrArg (fun x : Pt => x 1) hrv
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul] at e0 e1
    have hA' := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord D A B).1 hA
    have hD' := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord A D C).1 hD
    have hu : 0 < (D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2 := by
      rw [← Prop47to48Aux.dist_sq_coord]; exact pow_pos (dist_pos.2 (Ne.symm hAD)) 2
    have ht : (1 - t) * ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2) = 0 := by
      linear_combination hD' - (D 0 - A 0) * e0 - (D 1 - A 1) * e1 + r * hA'
    have ht1 : t = 1 := by
      rcases mul_eq_zero.1 ht with h1 | h1
      · linarith
      · linarith
    subst ht1
    have hCD : C - D = r • (B - A) := by
      apply Prop43to46Aux.ext2 <;> simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> linarith
    rw [hCD]; exact SameRay.sameRay_pos_smul_right _ hr
  · intro h A B C D hAB hDC hAD hray hA
    have hv : B - A ≠ 0 := sub_ne_zero.2 (Ne.symm hAB)
    have hw : C - D ≠ 0 := sub_ne_zero.2 (Ne.symm hDC)
    obtain ⟨r, hr, hrv⟩ := hray.exists_pos_left hv hw
    have e0 := congrArg (fun x : Pt => x 0) hrv
    have e1 := congrArg (fun x : Pt => x 1) hrv
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at e0 e1
    have hA' := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord D A B).1 hA
    have hu : 0 < (D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2 := by
      rw [← Prop47to48Aux.dist_sq_coord]; exact pow_pos (dist_pos.2 (Ne.symm hAD)) 2
    have hv2 : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
      rw [← Prop47to48Aux.dist_sq_coord]; exact pow_pos (dist_pos.2 (Ne.symm hAB)) 2
    refine h A B C D hAB hDC hAD hA ?_ ⟨?_, ?_, ?_⟩
    · rw [Prop47to48Aux.angle_eq_pi_div_two_iff_coord]
      linear_combination -r * hA' - (A 0 - D 0) * e0 - (A 1 - D 1) * e1
    · exact (AffineSubspace.wSameSide_iff_exists_left (left_mem_affineSpan_pair ℝ A D)).2
        (Or.inr ⟨D, right_mem_affineSpan_pair ℝ A D, by rw [vsub_eq_sub, vsub_eq_sub]; exact hray⟩)
    · intro hB
      obtain ⟨t, ht⟩ := Prop43to46Aux.mem_line_iff.1 hB
      have b0 := congrArg (fun x : Pt => x 0) ht
      have b1 := congrArg (fun x : Pt => x 1) ht
      simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul] at b0 b1
      have key : t * ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2) = 0 := by
        linear_combination hA' - (D 0 - A 0) * b0 - (D 1 - A 1) * b1
      rcases mul_eq_zero.1 key with h0 | h0
      · apply hAB; rw [ht, h0]; simp
      · linarith
    · intro hC
      obtain ⟨t, ht⟩ := Prop43to46Aux.mem_line_iff.1 hC
      have c0 := congrArg (fun x : Pt => x 0) ht
      have c1 := congrArg (fun x : Pt => x 1) ht
      simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul] at c0 c1
      have key : r * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) = 0 := by
        linear_combination (B 0 - A 0) * (e0 + c0) + (B 1 - A 1) * (e1 + c1) - (1 - t) * hA'
      rcases mul_eq_zero.1 key with h0 | h0
      · linarith
      · linarith

lemma rect_exists (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ∃ P Q R S : Pt,
    dist P Q = a ∧ dist P S = b ∧ dist P Q = dist R S ∧ ∠ S P Q = π / 2 ∧ ∠ P Q R = π / 2 := by
  refine ⟨WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![a, 0], WithLp.toLp 2 ![a, b], WithLp.toLp 2 ![0, b],
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← pow_left_inj₀ dist_nonneg ha two_ne_zero, Prop47to48Aux.dist_sq_coord]; simp <;> ring
  · rw [← pow_left_inj₀ dist_nonneg hb two_ne_zero, Prop47to48Aux.dist_sq_coord]; simp <;> ring
  · rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, Prop47to48Aux.dist_sq_coord,
      Prop47to48Aux.dist_sq_coord]; simp <;> ring
  · rw [Prop47to48Aux.angle_eq_pi_div_two_iff_coord]; simp
  · rw [Prop47to48Aux.angle_eq_pi_div_two_iff_coord]; simp

theorem c10_equiv : OldestOpen.Listed.r3u34.c10 ↔ OldestOpen.Listed.r3u34.Blind.c10 := by
  unfold OldestOpen.Listed.r3u34.c10 OldestOpen.Listed.r3u34.Blind.c10
  constructor
  · intro h A B M N hT hN hperp
    obtain ⟨P, Q, R, S, h1, h2, h3, hP, hQ⟩ := rect_exists (dist A B) (dist M N) dist_nonneg dist_nonneg
    have := h A B M N hT hN hperp P Q R S h1 h2 h3 hP hQ
    rw [Prop47to48Aux.area_rectangle h3 hP hQ, h1, h2] at this
    exact this
  · intro h A B M N hT hN hperp P Q R S h1 h2 h3 hP hQ
    rw [Prop47to48Aux.area_rectangle h3 hP hQ, h1, h2]
    exact h A B M N hT hN hperp

theorem c12_equiv : OldestOpen.Listed.r3u34.c12 ↔ OldestOpen.Listed.r3u34.Blind.c12 := by
  unfold OldestOpen.Listed.r3u34.c12 OldestOpen.Listed.r3u34.Blind.c12
  constructor
  · intro h Z H T n h1 h2
    have := h Z H T n h2 h1
    dsimp only at this ⊢
    exact ⟨this.1, this.2.1.symm, this.2.2⟩
  · intro h Z H T n h1 h2
    have := h Z H T n h2 h1
    dsimp only at this ⊢
    exact ⟨this.1, this.2.1.symm, this.2.2⟩

theorem c13_equiv : OldestOpen.Listed.r3u34.c13 ↔ OldestOpen.Listed.r3u34.Blind.c13 := Iff.rfl

theorem c25_equiv : OldestOpen.Listed.r3u34.c25 ↔ OldestOpen.Listed.r3u34.Blind.c25 := by
  unfold OldestOpen.Listed.r3u34.c25 OldestOpen.Listed.r3u34.Blind.c25
  constructor
  · intro h a b c h1 h2 h3
    obtain ⟨hs, -, hd⟩ := h a b c h1 h2 h3
    dsimp only
    exact ⟨fun t h0 h1 => hs t ⟨h0, h1⟩, hd⟩
  · intro h a b c h1 h2 h3
    have := h a b c h1 h2 h3
    dsimp only at this
    obtain ⟨hs, hd⟩ := this
    exact ⟨fun t ht => hs t ht.1 ht.2, by rw [one_smul, one_smul]; abel, hd⟩

/-! ### c28 -/

lemma mid_eq (a b c : Pt) : midpoint ℝ b (a + (c - b)) = midpoint ℝ a c := by
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add]; congr 1; abel

lemma sbtw_iff {a b x : Pt} (hab : a ≠ b) :
    Sbtw ℝ b a x ↔ ∃ l : ℝ, 1 < l ∧ x = AffineMap.lineMap b a l := by
  constructor
  · intro h
    obtain ⟨t, ⟨ht0, ht1⟩, hta⟩ := h.wbtw
    have htne0 : t ≠ 0 := by
      rintro rfl; apply h.2.1; rw [← hta]; simp
    have htne1 : t ≠ 1 := by
      rintro rfl; apply h.2.2; rw [← hta]; simp
    have ht0' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htne0)
    have ht1' : t < 1 := lt_of_le_of_ne ht1 htne1
    refine ⟨1 / t, (one_lt_div ht0').2 ht1', ?_⟩
    rw [← hta, AffineMap.lineMap_lineMap_right, one_div, inv_mul_cancel₀ htne0,
      AffineMap.lineMap_apply_one]
  · rintro ⟨l, hl, rfl⟩
    have hl0 : l ≠ 0 := by intro h0; rw [h0] at hl; norm_num at hl
    have key : AffineMap.lineMap b (AffineMap.lineMap b a l) (1 / l) = a := by
      rw [AffineMap.lineMap_lineMap_right, one_div, inv_mul_cancel₀ hl0, AffineMap.lineMap_apply_one]
    have hne : b ≠ AffineMap.lineMap b a l := by
      intro hb
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hb
      have h2 : l • (a - b) = 0 := by
        calc l • (a - b) = (l • (a - b) + b) - b := by abel
          _ = 0 := by rw [← hb]; exact sub_self b
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact hl0 h3
      · exact hab (sub_eq_zero.1 h3)
    have h01 : (1 / l : ℝ) ∈ Set.Ioo 0 1 :=
      ⟨div_pos one_pos (by linarith), by rw [div_lt_one (by linarith)]; exact hl⟩
    have : Sbtw ℝ b (AffineMap.lineMap b (AffineMap.lineMap b a l) (1 / l)) (AffineMap.lineMap b a l) :=
      sbtw_lineMap_iff.2 ⟨hne, h01⟩
    rwa [key] at this

lemma rect_sbtw {α β γ ξ ε : Pt} (hαβ : α ≠ β) (hγβ : γ ≠ β) (hang : ∠ α β γ = π / 2)
    {l m : ℝ} (hl : 1 < l) (hm : 1 < m) (hξ : ξ = AffineMap.lineMap β α l)
    (hε : ε = AffineMap.lineMap β γ m) (hδ : α + (γ - β) ∈ line[ℝ, ξ, ε]) :
    Sbtw ℝ ξ (α + (γ - β)) ε := by
  have hp := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord α β γ).1 hang
  have hξ0 : ξ 0 = β 0 + l * (α 0 - β 0) := by
    rw [hξ, AffineMap.lineMap_apply]; simp <;> ring
  have hξ1 : ξ 1 = β 1 + l * (α 1 - β 1) := by
    rw [hξ, AffineMap.lineMap_apply]; simp <;> ring
  have hε0 : ε 0 = β 0 + m * (γ 0 - β 0) := by
    rw [hε, AffineMap.lineMap_apply]; simp <;> ring
  have hε1 : ε 1 = β 1 + m * (γ 1 - β 1) := by
    rw [hε, AffineMap.lineMap_apply]; simp <;> ring
  have hu : 0 < (α 0 - β 0) ^ 2 + (α 1 - β 1) ^ 2 := by
    rw [← Prop47to48Aux.dist_sq_coord]; exact pow_pos (dist_pos.2 hαβ) 2
  have hw : 0 < (γ 0 - β 0) ^ 2 + (γ 1 - β 1) ^ 2 := by
    rw [← Prop47to48Aux.dist_sq_coord]; exact pow_pos (dist_pos.2 hγβ) 2
  obtain ⟨s, hs⟩ := Prop43to46Aux.mem_line_iff.1 hδ
  have E0 := congrArg (fun x : Pt => x 0) hs
  have E1 := congrArg (fun x : Pt => x 1) hs
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at E0 E1
  rw [hξ0, hε0] at E0
  rw [hξ1, hε1] at E1
  have k1 : (1 - l + s * l) * ((α 0 - β 0) ^ 2 + (α 1 - β 1) ^ 2) = 0 := by
    linear_combination (α 0 - β 0) * E0 + (α 1 - β 1) * E1 - (1 - s * m) * hp
  have k2 : (1 - s * m) * ((γ 0 - β 0) ^ 2 + (γ 1 - β 1) ^ 2) = 0 := by
    linear_combination (γ 0 - β 0) * E0 + (γ 1 - β 1) * E1 - (1 - l + s * l) * hp
  have hsm : s * m = 1 := by
    rcases mul_eq_zero.1 k2 with h0 | h0
    · linarith
    · linarith
  have hs0 : 0 < s := by nlinarith
  have hs1 : s < 1 := by nlinarith
  have hne : ξ ≠ ε := by
    intro heq
    have e0 : ξ 0 = ε 0 := by rw [heq]
    have e1 : ξ 1 = ε 1 := by rw [heq]
    rw [hξ0, hε0] at e0
    rw [hξ1, hε1] at e1
    have : l * ((α 0 - β 0) ^ 2 + (α 1 - β 1) ^ 2) = 0 := by
      linear_combination (α 0 - β 0) * e0 + (α 1 - β 1) * e1 + m * hp
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  have hl' : α + (γ - β) = AffineMap.lineMap ξ ε s := by
    rw [hs, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  rw [hl']
  exact sbtw_lineMap_iff.2 ⟨hne, hs0, hs1⟩

lemma conf {α β γ δ ξ ε : Pt} (hδ : δ = α + (γ - β)) (hαβ : α ≠ β) (hγβ : γ ≠ β)
    (hang : ∠ α β γ = π / 2) :
    (Sbtw ℝ β α ξ ∧ Sbtw ℝ β γ ε ∧ Sbtw ℝ ξ δ ε ∧
      dist (midpoint ℝ β δ) ξ = dist (midpoint ℝ β δ) ε) ↔
      OldestOpen.Listed.r3u34.Hb.Pos28 α δ γ ξ ε := by
  subst hδ
  have hb : α + γ - (α + (γ - β)) = β := by abel
  unfold OldestOpen.Listed.r3u34.Hb.Pos28
  rw [hb, sbtw_iff hαβ, sbtw_iff hγβ, mid_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3.wbtw.mem_affineSpan, h4⟩
  · rintro ⟨⟨l, hl, hξ⟩, ⟨m, hm, hε⟩, h3, h4⟩
    exact ⟨⟨l, hl, hξ⟩, ⟨m, hm, hε⟩, rect_sbtw hαβ hγβ hang hl hm hξ hε h3, h4⟩

lemma swap_facts {α β γ : Pt} (hαβ : α ≠ β) (hγβ : γ ≠ β) (hang : ∠ α β γ = π / 2) :
    α ≠ α + (γ - β) ∧ γ ≠ α + (γ - β) ∧ ∠ α (α + (γ - β)) γ = π / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply hγβ
    have : γ - β = 0 := by
      calc γ - β = α + (γ - β) - α := by abel
        _ = 0 := by rw [← h]; exact sub_self α
    exact sub_eq_zero.1 this
  · intro h; apply hαβ
    have : α - β = 0 := by
      calc α - β = α + (γ - β) - γ := by abel
        _ = 0 := by rw [← h]; exact sub_self γ
    exact sub_eq_zero.1 this
  · have hp := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord α β γ).1 hang
    rw [Prop47to48Aux.angle_eq_pi_div_two_iff_coord]
    simp only [PiLp.add_apply, PiLp.sub_apply]
    linear_combination hp

theorem c28_equiv : OldestOpen.Listed.r3u34.c28 ↔ OldestOpen.Listed.r3u34.Blind.c28 := by
  unfold OldestOpen.Listed.r3u34.c28 OldestOpen.Listed.r3u34.Blind.c28
  constructor
  · intro h α β γ hαβ hγβ hang
    dsimp only
    obtain ⟨hαδ, hγδ, hang'⟩ := swap_facts hαβ hγβ hang
    obtain ⟨hex, hall⟩ := h α (α + (γ - β)) γ hαδ hγδ hang'
    have hc := fun ξ ε => conf (ξ := ξ) (ε := ε) (rfl : α + (γ - β) = α + (γ - β)) hαβ hγβ hang
    refine ⟨?_, ?_⟩
    · obtain ⟨ξ, ε, hP⟩ := hex
      exact ⟨ξ, ε, (hc ξ ε).2 hP⟩
    · intro ξ ε h1 h2 h3 h4
      obtain ⟨r1, r2⟩ := hall ξ ε ((hc ξ ε).1 ⟨h1, h2, h3, h4⟩)
      have d1 : dist α (α + (γ - β)) = dist β γ := by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
      have d2 : dist γ (α + (γ - β)) = dist α β := by
        rw [dist_eq_norm, dist_eq_norm, ← norm_neg]; congr 1; abel
      rw [d1] at r1
      rw [d2] at r2
      have i1 := congrArg Inv.inv r1
      have i2 := congrArg Inv.inv r2
      simp only [inv_div] at i1 i2
      exact ⟨i2.symm, i1.symm⟩
  · intro h α β γ hαβ hγβ hang
    obtain ⟨hαδ, hγδ, hang'⟩ := swap_facts hαβ hγβ hang
    have hb := h α (α + (γ - β)) γ hαδ hγδ hang'
    dsimp only at hb
    have hβ : α + (γ - (α + (γ - β))) = β := by abel
    rw [hβ] at hb
    obtain ⟨hex, hall⟩ := hb
    have hc := fun ξ ε => conf (ξ := ξ) (ε := ε) hβ.symm hαδ hγδ hang'
    refine ⟨?_, ?_⟩
    · obtain ⟨ξ, ε, hP⟩ := hex
      exact ⟨ξ, ε, (hc ξ ε).1 hP⟩
    · intro ξ ε hP
      obtain ⟨h1, h2, h3, h4⟩ := (hc ξ ε).2 hP
      obtain ⟨r1, r2⟩ := hall ξ ε h1 h2 h3 h4
      have d1 : dist α (α + (γ - β)) = dist γ β := by
        rw [dist_eq_norm, dist_eq_norm, ← norm_neg]; congr 1; abel
      have d2 : dist (α + (γ - β)) γ = dist α β := by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
      rw [d1] at r1
      rw [d2] at r2
      have i1 := congrArg Inv.inv r1
      have i2 := congrArg Inv.inv r2
      simp only [inv_div] at i1 i2
      exact ⟨i2.symm, i1.symm⟩

/-! ### c37 -/

lemma quad {a c : ℝ} (ha : 0 < a) : 2 * (-2 * c / a) * c + (-2 * c / a) ^ 2 * a = 0 := by
  field_simp; ring

theorem c37_equiv : OldestOpen.Listed.r3u34.c37 ↔ OldestOpen.Listed.r3u34.Blind.c37 := by
  unfold OldestOpen.Listed.r3u34.c37 OldestOpen.Listed.r3u34.Blind.c37
  constructor
  · intro h O P Q r hr hOP hPQ htan
    have hm : ∀ X ∈ line[ℝ, P, Q], dist X O = r → X = P := by
      intro X hX hXr
      by_contra hne
      have := htan X hX hne
      rw [dist_comm] at this; linarith
    let J : Pt := WithLp.toLp 2 ![-(Q 1 - P 1), Q 0 - P 0]
    have hJ0 : J 0 = -(Q 1 - P 1) := rfl
    have hJ1 : J 1 = Q 0 - P 0 := rfl
    have hQ' : P + J ≠ P := by
      intro h0
      have e0 := congrArg (fun x : Pt => x 0) h0
      have e1 := congrArg (fun x : Pt => x 1) h0
      simp only [PiLp.add_apply, hJ0, hJ1] at e0 e1
      exact hPQ (Prop43to46Aux.ext2 (by linarith) (by linarith))
    have hang : ∠ Q P (P + J) = π / 2 := by
      rw [Prop47to48Aux.angle_eq_pi_div_two_iff_coord]
      simp only [PiLp.add_apply, hJ0, hJ1]; ring
    have hO := h O P Q r hr (by rw [dist_comm]; exact hOP) hPQ.symm hm (P + J) hQ' hang
    obtain ⟨s, hs⟩ := Prop43to46Aux.mem_line_iff.1 hO
    rw [Prop43to46Aux.inner2, hs]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hJ0, hJ1]; ring
  · intro h O T P r hr hTO hPT huniq Q hQT hang
    have hd : 0 < (P 0 - T 0) ^ 2 + (P 1 - T 1) ^ 2 := by
      rw [← Prop47to48Aux.dist_sq_coord]; exact pow_pos (dist_pos.2 hPT) 2
    have hr2 : (T 0 - O 0) ^ 2 + (T 1 - O 1) ^ 2 = r ^ 2 := by
      rw [← Prop47to48Aux.dist_sq_coord, hTO]
    -- the contact: a line meeting the circle only at `T` has every other point outside
    have hc0 : (P 0 - T 0) * (T 0 - O 0) + (P 1 - T 1) * (T 1 - O 1) = 0 := by
      have hq := quad (c := (P 0 - T 0) * (T 0 - O 0) + (P 1 - T 1) * (T 1 - O 1)) hd
      have hX := huniq (T + (-2 * ((P 0 - T 0) * (T 0 - O 0) + (P 1 - T 1) * (T 1 - O 1)) /
          ((P 0 - T 0) ^ 2 + (P 1 - T 1) ^ 2)) • (P - T))
        (Prop43to46Aux.mem_line_iff.2 ⟨_, rfl⟩) (by
          rw [← pow_left_inj₀ dist_nonneg hr.le two_ne_zero, Prop47to48Aux.dist_sq_coord, ← hr2]
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination hq)
      have e0 := congrArg (fun x : Pt => x 0) hX
      have e1 := congrArg (fun x : Pt => x 1) hX
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
      have key : -2 * ((P 0 - T 0) * (T 0 - O 0) + (P 1 - T 1) * (T 1 - O 1)) /
          ((P 0 - T 0) ^ 2 + (P 1 - T 1) ^ 2) * ((P 0 - T 0) ^ 2 + (P 1 - T 1) ^ 2) = 0 := by
        linear_combination (P 0 - T 0) * e0 + (P 1 - T 1) * e1
      rw [div_mul_cancel₀ _ hd.ne'] at key
      linarith
    have hout : ∀ X ∈ line[ℝ, T, P], X ≠ T → r < dist O X := by
      intro X hX hXT
      obtain ⟨t, rfl⟩ := Prop43to46Aux.mem_line_iff.1 hX
      have ht : t ≠ 0 := by rintro rfl; apply hXT; simp
      have htp : 0 < t ^ 2 * ((P 0 - T 0) ^ 2 + (P 1 - T 1) ^ 2) :=
        mul_pos (lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 ht))) hd
      rw [← pow_lt_pow_iff_left₀ hr.le dist_nonneg two_ne_zero, dist_comm,
        Prop47to48Aux.dist_sq_coord, ← hr2]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have key : (T 0 + t * (P 0 - T 0) - O 0) ^ 2 + (T 1 + t * (P 1 - T 1) - O 1) ^ 2 =
          ((T 0 - O 0) ^ 2 + (T 1 - O 1) ^ 2) +
            2 * t * ((P 0 - T 0) * (T 0 - O 0) + (P 1 - T 1) * (T 1 - O 1)) +
            t ^ 2 * ((P 0 - T 0) ^ 2 + (P 1 - T 1) ^ 2) := by ring
      rw [key, hc0]; linarith
    have hperp := h O T P r hr (by rw [dist_comm]; exact hTO) hPT.symm hout
    rw [Prop39to42Aux.mem_line_iff hQT.symm]
    rw [Prop43to46Aux.inner2] at hperp
    simp only [PiLp.sub_apply] at hperp
    have hang' := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord P T Q).1 hang
    have key : ((P 0 - T 0) ^ 2 + (P 1 - T 1) ^ 2) * Prop39to42Aux.cross (O - T) (Q - T) = 0 := by
      simp only [Prop39to42Aux.cross, PiLp.sub_apply]
      linear_combination ((P 0 - T 0) * (Q 1 - T 1) - (P 1 - T 1) * (Q 0 - T 0)) * hperp -
        ((P 0 - T 0) * (O 1 - T 1) - (P 1 - T 1) * (O 0 - T 0)) * hang'
    rcases mul_eq_zero.1 key with h0 | h0
    · linarith
    · exact h0

theorem c09_equiv : OldestOpen.Listed.r3u34.c09 ↔ OldestOpen.Listed.r3u34.Blind.c09 := Iff.rfl

theorem c26_equiv : OldestOpen.Listed.r3u34.c26 ↔ OldestOpen.Listed.r3u34.Blind.c26 := Iff.rfl

theorem c27_equiv : OldestOpen.Listed.r3u34.c27 ↔ OldestOpen.Listed.r3u34.Blind.c27 := Iff.rfl

theorem c30_equiv : OldestOpen.Listed.r3u34.c30 ↔ OldestOpen.Listed.r3u34.Blind.c30 := Iff.rfl

end OldestOpen.Fidelity.r3u34
