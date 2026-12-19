import Mathlib
import OldestOpen.Listed.r4u02a
import OldestOpen.Listed.r4u02b
import OldestOpen.Fidelity.r4u02Blind

/-!
Fidelity check for unit r4u02 (Apollonius, *De sectione rationis*): equivalences between the main
statements (`OldestOpen.Listed.r4u02`) and the blind ones (`OldestOpen.Listed.r4u02.Blind`).
-/

namespace OldestOpen.Listed.r4u02.Fid

open OldestOpen.Euclid OldestOpen.Listed.r4u02

noncomputable section

lemma lp_eq (A B : Pt) (t : ℝ) : Blind.Lp A B t = Hb.pt A B t := rfl

lemma hp_eq (E Z W : Pt) (p q : ℝ) : Blind.Hp E Z W p q = Hb.pt E Z p + q • (W - E) := rfl

lemma aff_iff {a b c : Pt} :
    AffineIndependent ℝ ![a, b, c] ↔ ∀ s t : ℝ, s • (b - a) + t • (c - a) = 0 → s = 0 ∧ t = 0 := by
  rw [affineIndependent_iff_not_collinear_set]
  constructor
  · intro h s t hst
    by_contra hne
    apply h
    rw [collinear_iff_of_mem (p₀ := a) (by simp)]
    by_cases hs : s = 0
    · have ht : t ≠ 0 := fun ht => hne ⟨hs, ht⟩
      subst hs
      have hc : c - a = 0 := by
        rw [zero_smul, zero_add] at hst
        exact (smul_eq_zero.1 hst).resolve_left ht
      rw [sub_eq_zero] at hc
      refine ⟨b - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hc]⟩
    · have e : b - a = (-(t / s)) • (c - a) := by
        have h1 : s • (b - a) = -(t • (c - a)) := eq_neg_of_add_eq_zero_left hst
        calc b - a = s⁻¹ • (s • (b - a)) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
          _ = (-(t / s)) • (c - a) := by rw [h1, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
      refine ⟨c - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨-(t / s), by rw [vadd_eq_add, ← e]; abel⟩
      · exact ⟨1, by simp⟩
  · intro h hcol
    rw [collinear_iff_of_mem (p₀ := a) (by simp)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r1, hr1⟩ := hv b (by simp)
    obtain ⟨r2, hr2⟩ := hv c (by simp)
    have hb : b - a = r1 • v := by rw [hr1, vadd_eq_add]; abel
    have hc : c - a = r2 • v := by rw [hr2, vadd_eq_add]; abel
    obtain ⟨-, h2⟩ := h r2 (-r1) (by rw [hb, hc]; module)
    have h2' : r1 = 0 := neg_eq_zero.1 h2
    have := h 1 0 (by rw [hb, h2']; simp)
    norm_num at this

lemma li_iff {E Z W : Pt} : AffineIndependent ℝ ![E, Z, W] ↔ LinearIndependent ℝ ![W - E, Z - E] := by
  rw [aff_iff, LinearIndependent.pair_iff]
  exact ⟨fun h s t e => (h t s (by rw [add_comm]; exact e)).symm,
    fun h s t e => (h t s (by rw [add_comm]; exact e)).symm⟩

lemma li_iff2 {M Γ Z : Pt} : AffineIndependent ℝ ![M, Γ, Z] ↔ LinearIndependent ℝ ![Γ - M, Z - M] := by
  rw [aff_iff, LinearIndependent.pair_iff]

lemma col3 {P H Q : Pt} (hPQ : P ≠ Q) : Collinear ℝ {P, H, Q} ↔ ∃ t : ℝ, H = P + t • (Q - P) := by
  constructor
  · intro hc
    have hm : H ∈ line[ℝ, P, Q] := hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hPQ
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hm
    obtain ⟨r, hr⟩ := hm
    refine ⟨r, ?_⟩
    rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  · rintro ⟨t, rfl⟩
    have hm : P + t • (Q - P) ∈ line[ℝ, P, Q] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      exact ⟨t, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩
    have := collinear_insert_of_mem_affineSpan_pair hm
    rwa [Set.insert_comm] at this

lemma col3' {P H Q : Pt} (hPQ : P ≠ Q) : Collinear ℝ {Q, H, P} ↔ ∃ t : ℝ, H = P + t • (Q - P) := by
  rw [show ({Q, H, P} : Set Pt) = {P, H, Q} by ext; simp; tauto]
  exact col3 hPQ

lemma pt_ne {O W₁ W₂ : Pt} (hli : LinearIndependent ℝ ![W₁ - O, W₂ - O]) {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    Hb.pt O W₁ x ≠ Hb.pt O W₂ y := by
  intro e
  rw [LinearIndependent.pair_iff] at hli
  simp only [Hb.pt] at e
  have e' : x • (W₁ - O) + (-y) • (W₂ - O) = 0 := by
    calc x • (W₁ - O) + (-y) • (W₂ - O) = (O + x • (W₁ - O)) - (O + y • (W₂ - O)) := by module
      _ = 0 := by rw [e, sub_self]
  obtain ⟨h1, h2⟩ := hli x (-y) e'
  rcases h with h | h
  · exact h h1
  · exact h (neg_eq_zero.1 h2)

lemma real_sbtw {a b c : ℝ} : Sbtw ℝ a b c ↔ (a < b ∧ b < c ∨ c < b ∧ b < a) := by
  rw [sbtw_iff_mem_image_Ioo_and_ne]
  simp only [Set.mem_image, Set.mem_Ioo, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    smul_eq_mul]
  constructor
  · rintro ⟨⟨t, ⟨h0, h1⟩, rfl⟩, hne⟩
    rcases lt_or_gt_of_ne hne with h | h
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hca : c - a ≠ 0 := sub_ne_zero.2 (by linarith : a < c).ne'
      refine ⟨⟨(b - a) / (c - a), ⟨div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩, (by linarith : a < c).ne⟩
      rw [div_mul_cancel₀ _ hca]; ring
    · have hca : c - a ≠ 0 := sub_ne_zero.2 (by linarith : c < a).ne
      refine ⟨⟨(b - a) / (c - a), ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩, ?_⟩, (by linarith : c < a).ne'⟩
      rw [div_mul_cancel₀ _ hca]; ring

lemma sbtw_pt {E Z : Pt} (hEZ : E ≠ Z) {a b c : ℝ} :
    Sbtw ℝ (Hb.pt E Z a) (Hb.pt E Z b) (Hb.pt E Z c) ↔ (a < b ∧ b < c ∨ c < b ∧ b < a) := by
  have e : ∀ t, Hb.pt E Z t = AffineMap.lineMap E Z t := fun t => by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Hb.pt, add_comm]
  rw [e, e, e, (AffineMap.lineMap_injective ℝ hEZ).sbtw_map_iff, real_sbtw]

lemma ne_of_norm {E Z : Pt} (h : 0 < ‖Z - E‖) : E ≠ Z := by
  rintro rfl; simp at h

/-- Blind `Cut` (Book I) is the main `Tr` with the two coordinates swapped. -/
lemma cut_tr {E Z W : Pt} {p q x y : ℝ} (hli : LinearIndependent ℝ ![W - E, Z - E])
    (h : y ≠ 0 ∨ x ≠ 0) :
    Blind.Cut E Z W p q x y ↔ Hb.Tr E W Z (Blind.Hp E Z W p q) y x := by
  have hne : Hb.pt E W y ≠ Hb.pt E Z x := pt_ne hli h
  unfold Blind.Cut Hb.Tr
  rw [lp_eq, lp_eq, col3' hne]
  exact ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩

lemma cfgI_of {E Z W : Pt} {p q : ℝ} (hc : Blind.Cfg E Z W q) (hp : 0 < p) :
    Hb.CfgI E W Z (Blind.Hp E Z W p q) p q :=
  ⟨li_iff.1 hc.1, hp, hc.2, rfl⟩

lemma rat_pos {E Z W : Pt} {x y : ℝ} (hW : 0 < ‖W - E‖) (hZ : 0 < ‖Z - E‖) (hy : y ≠ 0) (hx : x ≠ 1) :
    0 < Blind.rat E Z W x y := by
  unfold Blind.rat
  rw [lp_eq, lp_eq, Hb.d_Op, Hb.d_Wp]
  exact div_pos (mul_pos (abs_pos.2 hy) hW) (mul_pos (abs_pos.2 (sub_ne_zero.2 (Ne.symm hx))) hZ)

/-- The auxiliary point `M` of the blind statements (at distance `ΘH / r` from `Z`, toward `E`). -/
lemma mk_m {E Z W : Pt} {p q r : ℝ} (hq : 0 < q) (hW : 0 < ‖W - E‖) (hZ : 0 < ‖Z - E‖) (hr : 0 < r) :
    1 - dist (Hb.pt E Z p) (Blind.Hp E Z W p q) / r / dist E Z < 1 ∧
    dist (Hb.pt E Z p) (Blind.Hp E Z W p q) /
      dist Z (Hb.pt E Z (1 - dist (Hb.pt E Z p) (Blind.Hp E Z W p q) / r / dist E Z)) = r := by
  have hd : dist (Hb.pt E Z p) (Blind.Hp E Z W p q) = q * ‖W - E‖ := by
    rw [hp_eq, Hb.d_ΘH, abs_of_pos hq]
  have hX : 0 < q * ‖W - E‖ := mul_pos hq hW
  rw [hd, Hb.d_Wp, Hb.d_OW]
  have hpos : 0 < q * ‖W - E‖ / r / ‖Z - E‖ := div_pos (div_pos hX hr) hZ
  refine ⟨by linarith, ?_⟩
  rw [sub_sub_cancel, abs_of_pos hpos, div_mul_cancel₀ _ hZ.ne', div_div_eq_mul_div,
    mul_div_cancel_left₀ _ hX.ne']

lemma in_eq {E Z A : Pt} {θ h m ρ : ℝ} (hh : 0 < h) (hA : 0 < ‖A - E‖) (hZ : 0 < ‖Z - E‖) (hm : m < 1)
    (hρ : dist (Hb.pt E Z θ) (Hb.pt E Z θ + h • (A - E)) / dist Z (Hb.pt E Z m) = ρ) :
    Blind.In E Z (dist (Blind.Lp E Z θ) (Blind.Hp E Z A θ h) / ρ) = Hb.pt E Z m := by
  have hd : dist (Blind.Lp E Z θ) (Blind.Hp E Z A θ h) = h * ‖A - E‖ := by
    rw [lp_eq, hp_eq, Hb.d_ΘH, abs_of_pos hh]
  rw [Hb.d_ΘH, Hb.d_Wp, abs_of_pos hh, abs_of_pos (by linarith : (0:ℝ) < 1 - m)] at hρ
  unfold Blind.In
  rw [hd, ← hρ, Hb.d_OW, lp_eq]
  congr 1
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (mul_pos hh hA).ne', mul_div_assoc,
    div_self hZ.ne', mul_one]
  ring

lemma meanprop_iff {E Z : Pt} {θ k : ℝ} (hθ : 0 < θ) (hZ : 0 < ‖Z - E‖) :
    Blind.MeanProp E Z θ k ↔ k ^ 2 = θ := by
  unfold Blind.MeanProp
  rw [lp_eq, lp_eq, Hb.d_Op, Hb.d_Op, Hb.d_OW, mul_pow, sq_abs, abs_of_pos hθ]
  constructor
  · intro h
    have h2 : (k ^ 2 - θ) * ‖Z - E‖ ^ 2 = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 (pow_pos hZ 2).ne'
  · intro h; rw [h]; ring

lemma neg_sqrt_of {θ k : ℝ} (hk : k < 0) (h : k ^ 2 = θ) : k = -√θ := by
  have := Real.sqrt_sq (le_of_lt (neg_pos.2 hk))
  rw [neg_sq, h] at this
  linarith

lemma sqrt_of {θ k : ℝ} (hk : 0 < k) (h : k ^ 2 = θ) : k = √θ := by
  have := Real.sqrt_sq hk.le
  rw [h] at this
  linarith

/-! ## Book I, Locus 7 -/

theorem c31_equiv : OldestOpen.Listed.r4u02.c31 ↔ OldestOpen.Listed.r4u02.Blind.c31 := by
  constructor
  · intro hm E Z W p q hc hp hp1 r x hsol
    obtain ⟨hx, y, hy, hcut, hr⟩ := hsol
    have hcf := cfgI_of hc hp
    obtain ⟨hW, hZ⟩ := Hb.cfg_pq hcf
    have htr := (cut_tr hcf.1 (Or.inl (ne_of_gt hy))).1 hcut
    have hr0 : 0 < r := hr ▸ rat_pos hW hZ (ne_of_gt hy) (ne_of_lt hx.2)
    obtain ⟨hm1, hmr⟩ := mk_m (p := p) hc.2 hW hZ hr0
    simp only [Blind.In, lp_eq]
    set m := 1 - dist (Hb.pt E Z p) (Blind.Hp E Z W p q) / r / dist E Z with hm_def
    obtain ⟨h1, h2, h3⟩ := hm E W Z (Blind.Hp E Z W p q) p q hcf hp1 y x m htr hy hx.1 hx.2 hm1
      (hmr.trans hr.symm)
    refine ⟨?_, (sbtw_pt (ne_of_norm hZ)).2 (Or.inl ⟨h1, h2⟩), ?_⟩
    · rw [Hb.d_Wp, Hb.d_pW, abs_of_pos (by linarith : (0:ℝ) < 1 - m),
        abs_of_pos (by linarith [hx.2] : (0:ℝ) < 1 - x)]
      exact mul_lt_mul_of_pos_right (by linarith) hZ
    · rw [dist_comm (Hb.pt E Z x) (Hb.pt E Z p)]; exact h3.symm
  · intro hb E A Z H θ h hc hθ1 x y m htr hx hy hy1 hm1 hrat
    have hc' := hc
    obtain ⟨hli, hθ, hh, rfl⟩ := hc
    obtain ⟨hA, hZ⟩ := Hb.cfg_pq hc'
    have hcut : Blind.Cut E Z A θ h y x := (cut_tr hli (Or.inl (ne_of_gt hx))).2 htr
    have := hb E Z A θ h ⟨li_iff.2 hli, hh⟩ hθ hθ1 (Hb.rat E A Z x y) y ⟨⟨hy, hy1⟩, x, hx, hcut, rfl⟩
    rw [in_eq hh hA hZ hm1 hrat] at this
    simp only [lp_eq] at this
    obtain ⟨h1, h2, h3⟩ := this
    rw [Hb.d_Wp, Hb.d_pW, abs_of_pos (by linarith : (0:ℝ) < 1 - m),
      abs_of_pos (by linarith : (0:ℝ) < 1 - y)] at h1
    have hym : y < m := by nlinarith
    rcases (sbtw_pt (ne_of_norm hZ)).1 h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · refine ⟨h4, h5, ?_⟩
      rw [dist_comm (Hb.pt E Z θ) (Hb.pt E Z y)]; exact h3.symm
    · exact absurd h4 (not_lt.2 hym.le)

theorem c38_equiv : OldestOpen.Listed.r4u02.c38 ↔ OldestOpen.Listed.r4u02.Blind.c38 := by
  constructor
  · intro hm E Z W p q hc hp hp1 r x hsol
    obtain ⟨hx, y, hy, hcut, hr⟩ := hsol
    have hx' : x < 0 := hx
    have hcf := cfgI_of hc hp
    obtain ⟨hW, hZ⟩ := Hb.cfg_pq hcf
    have htr := (cut_tr hcf.1 (Or.inl (ne_of_gt hy))).1 hcut
    have hr0 : 0 < r := hr ▸ rat_pos hW hZ (ne_of_gt hy) (by linarith : x < 1).ne
    obtain ⟨hm1, hmr⟩ := mk_m (p := p) hc.2 hW hZ hr0
    simp only [Blind.In, lp_eq]
    set m := 1 - dist (Hb.pt E Z p) (Blind.Hp E Z W p q) / r / dist E Z with hm_def
    obtain ⟨h1, h3⟩ := hm E W Z (Blind.Hp E Z W p q) p q hcf hp1 y x m htr hy hx' hm1
      (hmr.trans hr.symm)
    exact ⟨(sbtw_pt (ne_of_norm hZ)).2 (Or.inr ⟨h1, by linarith⟩), h3.symm⟩
  · intro hb E A Z H θ h hc hθ1 x y m htr hx hy hm1 hrat
    have hc' := hc
    obtain ⟨hli, hθ, hh, rfl⟩ := hc
    obtain ⟨hA, hZ⟩ := Hb.cfg_pq hc'
    have hcut : Blind.Cut E Z A θ h y x := (cut_tr hli (Or.inl (ne_of_gt hx))).2 htr
    have := hb E Z A θ h ⟨li_iff.2 hli, hh⟩ hθ hθ1 (Hb.rat E A Z x y) y ⟨hy, x, hx, hcut, rfl⟩
    rw [in_eq hh hA hZ hm1 hrat] at this
    simp only [lp_eq] at this
    obtain ⟨h2, h3⟩ := this
    rcases (sbtw_pt (ne_of_norm hZ)).1 h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact absurd h4 (by linarith)
    · exact ⟨h4, h3.symm⟩

theorem c40_equiv : OldestOpen.Listed.r4u02.c40 ↔ OldestOpen.Listed.r4u02.Blind.c40 := by
  constructor
  · intro hm E Z W p q hc hp hp1
    have hcf := cfgI_of hc hp
    obtain ⟨hW, hZ⟩ := Hb.cfg_pq hcf
    obtain ⟨hA1, hA2, hA3⟩ := hm E W Z (Blind.Hp E Z W p q) p q hcf hp1
    refine ⟨fun k m hm1 hk hyp => ?_, fun k hk hmp => ?_⟩
    · subst hk
      have := hA1 m hm1 hyp
      show dist E (Hb.pt E Z ((p + m) / 2)) ^ 2 = dist E (Hb.pt E Z p) * dist E Z
      rw [this, dist_comm Z E, mul_comm]
    · have hk' : k < 0 := by linarith
      have hk2 := neg_sqrt_of hk' ((meanprop_iff hp hZ).1 hmp)
      subst hk2
      have e : 2 * -√p - p = -2 * √p - p := by ring
      simp only [lp_eq, e]
      refine ⟨?_, fun y hcut => ?_⟩
      · calc dist (Hb.pt E Z p) E * dist Z (Hb.pt E Z (-2 * √p - p))
            = dist Z (Hb.pt E Z (-2 * √p - p)) * dist E (Hb.pt E Z p) := by
              rw [dist_comm (Hb.pt E Z p) E, mul_comm]
          _ = dist (Hb.pt E Z p) (Hb.pt E Z (-√p)) * dist (Hb.pt E Z (-√p)) (Hb.pt E Z (-2 * √p - p)) := hA2
          _ = _ := by
              rw [dist_comm (Hb.pt E Z p) (Hb.pt E Z (-√p)),
                dist_comm (Hb.pt E Z (-√p)) (Hb.pt E Z (-2 * √p - p)), mul_comm]
      · have hs : -√p ≠ 0 := neg_ne_zero.2 (Real.sqrt_pos.2 hp).ne'
        have htr := (cut_tr hcf.1 (Or.inr hs)).1 hcut
        have := hA3 y htr
        exact this
  · intro hb E A Z H θ h hc hθ1
    have hc' := hc
    obtain ⟨hli, hθ, hh, rfl⟩ := hc
    obtain ⟨hA, hZ⟩ := Hb.cfg_pq hc'
    obtain ⟨hB1, hB2⟩ := hb E Z A θ h ⟨li_iff.2 hli, hh⟩ hθ hθ1
    have hs : 0 < √θ := Real.sqrt_pos.2 hθ
    have hmp : Blind.MeanProp E Z θ (-√θ) := (meanprop_iff hθ hZ).2 (by rw [neg_sq, Real.sq_sqrt hθ.le])
    obtain ⟨hC1, hC2⟩ := hB2 (-√θ) (by linarith) hmp
    have e : 2 * -√θ - θ = -2 * √θ - θ := by ring
    simp only [lp_eq, e] at hC1 hC2
    refine ⟨fun m hm1 hyp => ?_, ?_, fun x htr => ?_⟩
    · have := hB1 ((θ + m) / 2) m hm1 rfl hyp
      unfold Blind.MeanProp at this
      simp only [lp_eq] at this
      rw [this, dist_comm E Z, mul_comm]
    · calc dist Z (Hb.pt E Z (-2 * √θ - θ)) * dist E (Hb.pt E Z θ)
          = dist (Hb.pt E Z θ) E * dist Z (Hb.pt E Z (-2 * √θ - θ)) := by
            rw [dist_comm (Hb.pt E Z θ) E, mul_comm]
        _ = _ := hC1
        _ = _ := by
            rw [dist_comm (Hb.pt E Z θ) (Hb.pt E Z (-√θ)),
              dist_comm (Hb.pt E Z (-√θ)) (Hb.pt E Z (-2 * √θ - θ)), mul_comm]
    · have hcut : Blind.Cut E Z A θ h (-√θ) x := (cut_tr hli (Or.inr (by linarith))).2 htr
      exact hC2 x hcut

/-! ## Book I, Loci 6-7: the extreme lines -/

lemma max_core {E A Z : Pt} {θ h : ℝ} (hc : Hb.CfgI E A Z (Blind.Hp E Z A θ h) θ h) :
    (∀ x₀, Hb.Tr E A Z (Blind.Hp E Z A θ h) x₀ (-√θ) →
      (∀ x y, Hb.Tr E A Z (Blind.Hp E Z A θ h) x y → 0 < x → y < 0 → y ≠ -√θ →
        Hb.rat E A Z x y < Hb.rat E A Z x₀ (-√θ)) ∧
      (∀ x₁ y₁ x₂ y₂, Hb.Tr E A Z (Blind.Hp E Z A θ h) x₁ y₁ → 0 < x₁ → y₁ < 0 →
        Hb.Tr E A Z (Blind.Hp E Z A θ h) x₂ y₂ → 0 < x₂ → y₂ < 0 →
        (y₂ < y₁ ∧ y₁ ≤ -√θ ∨ -√θ ≤ y₁ ∧ y₁ < y₂) → Hb.rat E A Z x₂ y₂ < Hb.rat E A Z x₁ y₁)) ↔
    Blind.MaxAt E Z A θ h (Set.Iio 0) (Set.Ioi 0) (-√θ) := by
  have hs : 0 < √θ := Real.sqrt_pos.2 hc.2.1
  have hk0 : -√θ ≠ 0 := by linarith
  have hkθ : -√θ ≠ θ := by linarith [hc.2.1]
  have hh := hc.2.2.1
  constructor
  · intro hm
    have htr0 := Hb.cfg_mk hc hk0 hkθ
    obtain ⟨h1, h2⟩ := hm _ htr0
    have hyk : 0 < h * -√θ / (-√θ - θ) :=
      div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hh (by linarith)) (by linarith [hc.2.1])
    refine ⟨show -√θ < 0 by linarith, ⟨_, hyk, (cut_tr hc.1 (Or.inr hk0)).2 htr0, ?_⟩, ?_⟩
    · intro x y hx hy hcut hxk
      exact h1 y x ((cut_tr hc.1 (Or.inl (show (0:ℝ) < y from hy).ne')).1 hcut) hy hx hxk
    · intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hc1 hc2 hor
      refine h2 y₁ x₁ y₂ x₂ ((cut_tr hc.1 (Or.inl (show (0:ℝ) < y₁ from hy₁).ne')).1 hc1) hy₁ hx₁
        ((cut_tr hc.1 (Or.inl (show (0:ℝ) < y₂ from hy₂).ne')).1 hc2) hy₂ hx₂ ?_
      rcases hor with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨a.le, b⟩
      · exact Or.inl ⟨a, b.le⟩
  · intro hmax x₀ htr₀
    obtain ⟨-, ⟨yk, hyk, hcutk, hmx⟩, hnr⟩ := hmax
    have htrk := (cut_tr hc.1 (Or.inr hk0)).1 hcutk
    have e : x₀ = yk := by
      rw [(Hb.cfg_rat hc htr₀).2.2.1, (Hb.cfg_rat hc htrk).2.2.1]
    rw [e]
    refine ⟨fun x y htr hx hy hyk' =>
      hmx y x hy hx ((cut_tr hc.1 (Or.inl hx.ne')).2 htr) hyk', ?_⟩
    intro x₁ y₁ x₂ y₂ ht1 hx1 hy1 ht2 hx2 hy2 hor
    have hc1 := (cut_tr hc.1 (Or.inl hx1.ne')).2 ht1
    have hc2 := (cut_tr hc.1 (Or.inl hx2.ne')).2 ht2
    by_cases hy1k : y₁ = -√θ
    · subst hy1k
      have e1 : x₁ = yk := by
        rw [(Hb.cfg_rat hc ht1).2.2.1, (Hb.cfg_rat hc htrk).2.2.1]
      rw [e1]
      have hne : y₂ ≠ -√θ := by rcases hor with ⟨a, -⟩ | ⟨-, b⟩ <;> [exact a.ne; exact b.ne']
      exact hmx y₂ x₂ hy2 hx2 hc2 hne
    · refine hnr y₁ x₁ y₂ x₂ hy1 hx1 hy2 hx2 hc1 hc2 ?_
      rcases hor with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨a, lt_of_le_of_ne b hy1k⟩
      · exact Or.inl ⟨lt_of_le_of_ne a (Ne.symm hy1k), b⟩

theorem c26_equiv : OldestOpen.Listed.r4u02.c26 ↔ OldestOpen.Listed.r4u02.Blind.c26 := by
  constructor
  · intro hm E Z W p q hc hp k hk hmp
    have hcf := cfgI_of (p := p) hc (by linarith)
    obtain ⟨-, hZ⟩ := Hb.cfg_pq hcf
    have hk2 := neg_sqrt_of hk ((meanprop_iff (by linarith) hZ).1 hmp)
    subst hk2
    exact (max_core hcf).1 (hm E W Z _ p q hcf hp)
  · intro hb E A Z H θ h hc hθ1
    have hc' := hc
    obtain ⟨hli, hθ, hh, rfl⟩ := hc
    obtain ⟨-, hZ⟩ := Hb.cfg_pq hc'
    have hmp : Blind.MeanProp E Z θ (-√θ) :=
      (meanprop_iff hθ hZ).2 (by rw [neg_sq, Real.sq_sqrt hθ.le])
    exact (max_core hc').2 (hb E Z A θ h ⟨li_iff.2 hli, hh⟩ hθ1 (-√θ)
      (by linarith [Real.sqrt_pos.2 hθ]) hmp)

theorem c41_equiv : OldestOpen.Listed.r4u02.c41 ↔ OldestOpen.Listed.r4u02.Blind.c41 := by
  constructor
  · intro hm E Z W p q hc hp hp1 k hk hmp
    have hcf := cfgI_of hc hp
    obtain ⟨-, hZ⟩ := Hb.cfg_pq hcf
    have hk2 := neg_sqrt_of hk ((meanprop_iff hp hZ).1 hmp)
    subst hk2
    exact (max_core hcf).1 (hm E W Z _ p q hcf hp1)
  · intro hb E A Z H θ h hc hθ1
    have hc' := hc
    obtain ⟨hli, hθ, hh, rfl⟩ := hc
    obtain ⟨-, hZ⟩ := Hb.cfg_pq hc'
    have hmp : Blind.MeanProp E Z θ (-√θ) :=
      (meanprop_iff hθ hZ).2 (by rw [neg_sq, Real.sq_sqrt hθ.le])
    exact (max_core hc').2 (hb E Z A θ h ⟨li_iff.2 hli, hh⟩ hθ hθ1 (-√θ)
      (by linarith [Real.sqrt_pos.2 hθ]) hmp)

lemma min_core {E A Z : Pt} {θ h : ℝ} (hc : Hb.CfgI E A Z (Blind.Hp E Z A θ h) θ h) (hθ1 : θ < 1) :
    (∀ x₀, Hb.Tr E A Z (Blind.Hp E Z A θ h) x₀ √θ →
      (∀ x y, Hb.Tr E A Z (Blind.Hp E Z A θ h) x y → 0 < x → 0 < y → y < 1 → y ≠ √θ →
        Hb.rat E A Z x₀ √θ < Hb.rat E A Z x y) ∧
      (∀ x₁ y₁ x₂ y₂, Hb.Tr E A Z (Blind.Hp E Z A θ h) x₁ y₁ → 0 < x₁ → 0 < y₁ → y₁ < 1 →
        Hb.Tr E A Z (Blind.Hp E Z A θ h) x₂ y₂ → 0 < x₂ → 0 < y₂ → y₂ < 1 →
        (y₂ < y₁ ∧ y₁ ≤ √θ ∨ √θ ≤ y₁ ∧ y₁ < y₂) → Hb.rat E A Z x₁ y₁ < Hb.rat E A Z x₂ y₂)) ↔
    Blind.MinAt E Z A θ h (Set.Ioo 0 1) (Set.Ioi 0) √θ := by
  have hθ := hc.2.1
  have hs : 0 < √θ := Real.sqrt_pos.2 hθ
  have hs1 : √θ < 1 := by
    have := Real.sqrt_lt_sqrt hθ.le hθ1; rwa [Real.sqrt_one] at this
  have hsθ : θ < √θ := by
    have := Real.mul_self_sqrt hθ.le; nlinarith
  have hk0 : √θ ≠ 0 := hs.ne'
  have hkθ : √θ ≠ θ := hsθ.ne'
  have hh := hc.2.2.1
  constructor
  · intro hm
    have htr0 := Hb.cfg_mk hc hk0 hkθ
    obtain ⟨h1, h2⟩ := hm _ htr0
    have hyk : 0 < h * √θ / (√θ - θ) := div_pos (mul_pos hh hs) (by linarith)
    refine ⟨⟨hs, hs1⟩, ⟨_, hyk, (cut_tr hc.1 (Or.inr hk0)).2 htr0, ?_⟩, ?_⟩
    · intro x y hx hy hcut hxk
      exact h1 y x ((cut_tr hc.1 (Or.inl (show (0:ℝ) < y from hy).ne')).1 hcut) hy hx.1 hx.2 hxk
    · intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hc1 hc2 hor
      refine h2 y₁ x₁ y₂ x₂ ((cut_tr hc.1 (Or.inl (show (0:ℝ) < y₁ from hy₁).ne')).1 hc1) hy₁
        hx₁.1 hx₁.2 ((cut_tr hc.1 (Or.inl (show (0:ℝ) < y₂ from hy₂).ne')).1 hc2) hy₂ hx₂.1 hx₂.2 ?_
      rcases hor with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨a.le, b⟩
      · exact Or.inl ⟨a, b.le⟩
  · intro hmin x₀ htr₀
    obtain ⟨-, ⟨yk, hyk, hcutk, hmx⟩, hnr⟩ := hmin
    have htrk := (cut_tr hc.1 (Or.inr hk0)).1 hcutk
    have e : x₀ = yk := by
      rw [(Hb.cfg_rat hc htr₀).2.2.1, (Hb.cfg_rat hc htrk).2.2.1]
    rw [e]
    refine ⟨fun x y htr hx hy hy1 hyk' =>
      hmx y x ⟨hy, hy1⟩ hx ((cut_tr hc.1 (Or.inl hx.ne')).2 htr) hyk', ?_⟩
    intro x₁ y₁ x₂ y₂ ht1 hx1 hy1 hy1' ht2 hx2 hy2 hy2' hor
    have hc1 := (cut_tr hc.1 (Or.inl hx1.ne')).2 ht1
    have hc2 := (cut_tr hc.1 (Or.inl hx2.ne')).2 ht2
    by_cases hy1k : y₁ = √θ
    · subst hy1k
      have e1 : x₁ = yk := by
        rw [(Hb.cfg_rat hc ht1).2.2.1, (Hb.cfg_rat hc htrk).2.2.1]
      rw [e1]
      have hne : y₂ ≠ √θ := by rcases hor with ⟨a, -⟩ | ⟨-, b⟩ <;> [exact a.ne; exact b.ne']
      exact hmx y₂ x₂ ⟨hy2, hy2'⟩ hx2 hc2 hne
    · refine hnr y₁ x₁ y₂ x₂ ⟨hy1, hy1'⟩ hx1 ⟨hy2, hy2'⟩ hx2 hc1 hc2 ?_
      rcases hor with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨a, lt_of_le_of_ne b hy1k⟩
      · exact Or.inl ⟨lt_of_le_of_ne a (Ne.symm hy1k), b⟩

theorem c34_equiv : OldestOpen.Listed.r4u02.c34 ↔ OldestOpen.Listed.r4u02.Blind.c34 := by
  constructor
  · intro hm E Z W p q hc hp hp1 k hk hmp
    have hcf := cfgI_of hc hp
    obtain ⟨-, hZ⟩ := Hb.cfg_pq hcf
    have hk2 := sqrt_of hk ((meanprop_iff hp hZ).1 hmp)
    subst hk2
    exact (min_core hcf hp1).1 (hm E W Z _ p q hcf hp1)
  · intro hb E A Z H θ h hc hθ1
    have hc' := hc
    obtain ⟨hli, hθ, hh, rfl⟩ := hc
    obtain ⟨-, hZ⟩ := Hb.cfg_pq hc'
    have hmp : Blind.MeanProp E Z θ √θ := (meanprop_iff hθ hZ).2 (Real.sq_sqrt hθ.le)
    exact (min_core hc' hθ1).2 (hb E Z A θ h ⟨li_iff.2 hli, hh⟩ hθ hθ1 √θ (Real.sqrt_pos.2 hθ) hmp)

/-! ## Book I, Loci 4-6 (half a): passing between the two coordinate systems

Main half a writes points as `E + x u + y v` with the given point `Z` at `x = z`; the blind file
puts `Z` at parameter `1`. From blind to main: `u = Z - E`, `v = W - E`, `z = 1`. From main to
blind: `Z = E + z u`, `W = E + v`, and a main abscissa `x` is the blind parameter `x / z`. -/

lemma colm {X H Y : Pt} (hXH : X ≠ H) : Collinear ℝ {X, H, Y} ↔ Y ∈ line[ℝ, X, H] := by
  constructor
  · intro hc; exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hXH
  · intro h
    have := collinear_insert_of_mem_affineSpan_pair h
    rwa [show ({Y, X, H} : Set Pt) = {X, H, Y} by ext; simp; tauto] at this

lemma B_x (E Z W : Pt) (x : ℝ) : Ha.pt E (Z - E) (W - E) x 0 = Blind.Lp E Z x := by
  simp only [Ha.pt, Blind.Lp]; module

lemma B_y (E Z W : Pt) (y : ℝ) : Ha.pt E (Z - E) (W - E) 0 y = Blind.Lp E W y := by
  simp only [Ha.pt, Blind.Lp]; module

lemma B_one (E Z : Pt) : Blind.Lp E Z 1 = Z := by simp only [Blind.Lp]; module

lemma B_H (E Z W : Pt) (p q : ℝ) : Ha.pt E (Z - E) (W - E) p q = Blind.Hp E Z W p q := rfl

lemma B_li {E Z W : Pt} {q : ℝ} (hc : Blind.Cfg E Z W q) : LinearIndependent ℝ ![Z - E, W - E] := by
  have := li_iff.1 hc.1
  rw [LinearIndependent.pair_iff] at this ⊢
  exact fun s t e => (this t s (by rw [add_comm]; exact e)).symm

lemma B_cut {E Z W : Pt} {p q x y : ℝ} (hc : Blind.Cfg E Z W q) :
    Ha.cut E (Z - E) (W - E) p q x y ↔ Blind.Cut E Z W p q x y := by
  have hne : Blind.Lp E Z x ≠ Blind.Hp E Z W p q := by
    intro e
    have li := B_li hc
    rw [LinearIndependent.pair_iff] at li
    have := li (p - x) q (by
      calc (p - x) • (Z - E) + q • (W - E) = Blind.Hp E Z W p q - Blind.Lp E Z x := by
            simp only [Blind.Hp, Blind.Lp]; module
        _ = 0 := by rw [e, sub_self])
    exact hc.2.ne' this.2
  unfold Ha.cut Blind.Cut
  rw [B_x, B_y, B_H, colm hne]

lemma B_rat (E Z W : Pt) (x y : ℝ) : Ha.rat E (Z - E) (W - E) 1 x y = Blind.rat E Z W x y := by
  unfold Ha.rat Blind.rat
  simp only [B_x, B_y, B_one]

lemma A_lp (E u v : Pt) (z t : ℝ) : Blind.Lp E (Ha.pt E u v z 0) t = Ha.pt E u v (z * t) 0 := by
  simp only [Blind.Lp, Ha.pt]; module

lemma A_lpW (E u v : Pt) (y : ℝ) : Blind.Lp E (Ha.pt E u v 0 1) y = Ha.pt E u v 0 y := by
  simp only [Blind.Lp, Ha.pt]; module

lemma A_hp {E u v : Pt} {z p a : ℝ} (hp : z * p = a) (b : ℝ) :
    Blind.Hp E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) p b = Ha.pt E u v a b := by
  simp only [Blind.Hp, Ha.pt]; rw [← hp]; module

lemma A_cfg {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {z b : ℝ} (hz : z ≠ 0) (hb : 0 < b) :
    Blind.Cfg E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) b := by
  refine ⟨aff_iff.2 ?_, hb⟩
  intro s t hst
  rw [LinearIndependent.pair_iff] at h
  have e : (s * z) • u + t • v = s • (Ha.pt E u v z 0 - E) + t • (Ha.pt E u v 0 1 - E) := by
    simp only [Ha.pt]; module
  obtain ⟨h1, h2⟩ := h (s * z) t (e.trans hst)
  exact ⟨(mul_eq_zero.1 h1).resolve_right hz, h2⟩

lemma A_ptne {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {x a b : ℝ} (hb : b ≠ 0) :
    Ha.pt E u v x 0 ≠ Ha.pt E u v a b := by
  intro e
  rw [LinearIndependent.pair_iff] at h
  have := h (a - x) b (by
    calc (a - x) • u + b • v = Ha.pt E u v a b - Ha.pt E u v x 0 := by simp only [Ha.pt]; module
      _ = 0 := by rw [e, sub_self])
  exact hb this.2

lemma A_cut {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {z p a b t y : ℝ} (hp : z * p = a)
    (hb : b ≠ 0) :
    Blind.Cut E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) p b t y ↔ Ha.cut E u v a b (z * t) y := by
  unfold Blind.Cut Ha.cut
  rw [A_lp, A_lpW, A_hp hp, colm (A_ptne h hb)]

lemma A_rat (E u v : Pt) (z t y : ℝ) :
    Blind.rat E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) t y = Ha.rat E u v z (z * t) y := by
  unfold Blind.rat Ha.rat
  rw [A_lp, A_lpW]

lemma A_in {E u v : Pt} {z : ℝ} (hz : 0 < z) (hu : 0 < ‖u‖) (d : ℝ) :
    Blind.In E (Ha.pt E u v z 0) d = Ha.pt E u v (z - d / ‖u‖) 0 := by
  unfold Blind.In
  rw [A_lp, dist_comm, Ha.d_E, abs_of_pos hz, mul_sub, mul_one, mul_div_assoc',
    mul_div_mul_left d ‖u‖ hz.ne']

lemma A_out {E u v : Pt} {z : ℝ} (hz : 0 < z) (hu : 0 < ‖u‖) (d : ℝ) :
    Blind.Out E (Ha.pt E u v z 0) d = Ha.pt E u v (z + d / ‖u‖) 0 := by
  unfold Blind.Out
  rw [A_lp, dist_comm, Ha.d_E, abs_of_pos hz, mul_add, mul_one, mul_div_assoc',
    mul_div_mul_left d ‖u‖ hz.ne']

lemma A_cut_aa {E u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b y : ℝ} (ha : a ≠ 0)
    (hc : Ha.cut E u v a b a y) : False := by
  unfold Ha.cut at hc
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hc
  obtain ⟨t, ht⟩ := hc
  rw [AffineMap.lineMap_apply] at ht
  simp only [Ha.pt, vsub_eq_sub, vadd_eq_add] at ht
  rw [LinearIndependent.pair_iff] at h
  have := h a (t * b - y) (by
    calc a • u + (t * b - y) • v
        = t • (E + a • u + b • v - (E + a • u + 0 • v)) + (E + a • u + 0 • v) - (E + 0 • u + y • v) := by
          module
      _ = 0 := sub_eq_zero.2 ht)
  exact ha this.1

lemma sbtw_of_sum {P K M : Pt} (h1 : dist P K + dist K M = dist P M) (hPK : 0 < dist P K)
    (hKM : 0 < dist K M) : Sbtw ℝ P K M :=
  ⟨dist_add_dist_eq_iff.1 h1, fun e => by rw [e, dist_self] at hPK; exact lt_irrefl _ hPK,
    fun e => by rw [e, dist_self] at hKM; exact lt_irrefl _ hKM⟩

theorem c09_equiv : OldestOpen.Listed.r4u02.c09 ↔ OldestOpen.Listed.r4u02.Blind.c09 := by
  constructor
  · intro hm E Z W q hc r x hsol
    have h := B_li hc
    have hu := Ha.nu_pos h
    have hv := Ha.nv_pos h
    obtain ⟨hx, y, hy, hcut, hr⟩ := hsol
    have hx0 : x < 0 := hx
    have hr0 : 0 < r := hr ▸ rat_pos hv hu (show (0:ℝ) < y from hy).ne' (by linarith : x < 1).ne
    have hZH : dist Z (Blind.Hp E Z W 1 q) = q * ‖W - E‖ := by
      rw [dist_comm, dist_eq_norm, show Blind.Hp E Z W 1 q - Z = q • (W - E) by
        simp only [Blind.Hp]; module, norm_smul, Real.norm_eq_abs, abs_of_pos hc.2]
    have hEZ : dist E Z = ‖Z - E‖ := Hb.d_OW E Z
    set l := dist Z (Blind.Hp E Z W 1 q) / r / dist E Z with hl
    have hl0 : 0 < l := by rw [hl, hZH, hEZ]; exact div_pos (div_pos (mul_pos hc.2 hv) hr0) hu
    have hd : dist (Ha.pt E (Z - E) (W - E) 1 0) (Ha.pt E (Z - E) (W - E) 1 q) =
        r * dist (Ha.pt E (Z - E) (W - E) 1 0) (Ha.pt E (Z - E) (W - E) (1 - l) 0) := by
      rw [Ha.d_H, Ha.d_xx, abs_of_pos hc.2, show (1:ℝ) - (1 - l) = l by ring, abs_of_pos hl0, hl,
        hZH, hEZ]
      field_simp
    have hsolm : Ha.Sol E (Z - E) (W - E) 1 q 1 r (Set.Iio 0) (0 < ·) x :=
      ⟨y, ⟨hx0, hy, (B_cut hc).2 hcut⟩, by rw [B_rat]; exact hr⟩
    obtain ⟨h1, h2⟩ := hm E (Z - E) (W - E) h 1 q r one_pos hc.2 hr0 l hl0 hd x hsolm
    simp only [B_x, B_one] at h1 h2
    show Sbtw ℝ Z (Blind.Lp E Z x) (Blind.Lp E Z (1 - l)) ∧ _ = _
    have hMZ : dist (Blind.Lp E Z (1 - l)) Z = l * ‖Z - E‖ := by
      rw [lp_eq, Hb.d_pW, show (1:ℝ) - (1 - l) = l by ring, abs_of_pos hl0]
    have hZE : dist Z E = ‖Z - E‖ := Hb.d_WO E Z
    have hpos : 0 < dist (Blind.Lp E Z (1 - l)) Z * dist Z E := by
      rw [hMZ, hZE]; exact mul_pos (mul_pos hl0 hu) hu
    refine ⟨sbtw_of_sum h1 ?_ ?_, h2⟩
    · by_contra hn
      have : dist Z (Blind.Lp E Z x) = 0 := le_antisymm (not_lt.1 hn) dist_nonneg
      rw [this, zero_mul] at h2; linarith
    · by_contra hn
      have : dist (Blind.Lp E Z x) (Blind.Lp E Z (1 - l)) = 0 := le_antisymm (not_lt.1 hn) dist_nonneg
      rw [this, mul_zero] at h2; linarith
  · intro hb E u v h z b r hz hb0 hr l hl hd x hx
    obtain ⟨y, ⟨hx0, hy, hcut⟩, hr'⟩ := hx
    have hx0' : x < 0 := hx0
    have hu := Ha.nu_pos h
    have hzx : z * (x / z) = x := by rw [mul_comm]; exact div_mul_cancel₀ x hz.ne'
    have hsol : Blind.Sol E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) 1 b (Set.Iio 0) (Set.Ioi 0) r (x / z) :=
      ⟨div_neg_of_neg_of_pos hx0' hz, y, hy,
        (A_cut h (mul_one z) hb0.ne').2 (by rw [hzx]; exact hcut), by rw [A_rat, hzx]; exact hr'⟩
    obtain ⟨h1, h2⟩ := hb E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) b (A_cfg h hz.ne' hb0) r (x / z) hsol
    have hM : Blind.In E (Ha.pt E u v z 0)
        (dist (Ha.pt E u v z 0) (Blind.Hp E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) 1 b) / r) =
        Ha.pt E u v (z - l) 0 := by
      rw [A_in hz hu, A_hp (mul_one z), hd, Ha.d_xx, show z - (z - l) = l by ring, abs_of_pos hl,
        mul_div_cancel_left₀ _ hr.ne', mul_div_cancel_right₀ _ hu.ne']
    rw [hM, A_lp, hzx] at h1 h2
    exact ⟨dist_add_dist_eq_iff.2 h1.wbtw, h2⟩

theorem c23_equiv : OldestOpen.Listed.r4u02.c23 ↔ OldestOpen.Listed.r4u02.Blind.c23 := by
  constructor
  · intro hm E Z W p q hc hp r x hsol
    have h := B_li hc
    have hu := Ha.nu_pos h
    have hv := Ha.nv_pos h
    obtain ⟨hx, y, hy, hcut, hr⟩ := hsol
    have hx0 : x < 0 := hx
    have hr0 : 0 < r := hr ▸ rat_pos hv hu (show (0:ℝ) < y from hy).ne' (by linarith : x < 1).ne
    have hΘH : dist (Blind.Lp E Z p) (Blind.Hp E Z W p q) = q * ‖W - E‖ := by
      rw [lp_eq, hp_eq, Hb.d_ΘH, abs_of_pos hc.2]
    have hEZ : dist E Z = ‖Z - E‖ := Hb.d_OW E Z
    set l := dist (Blind.Lp E Z p) (Blind.Hp E Z W p q) / r / dist E Z with hl
    have hl0 : 0 < l := by rw [hl, hΘH, hEZ]; exact div_pos (div_pos (mul_pos hc.2 hv) hr0) hu
    have hd : dist (Ha.pt E (Z - E) (W - E) p 0) (Ha.pt E (Z - E) (W - E) p q) =
        r * dist (Ha.pt E (Z - E) (W - E) 1 0) (Ha.pt E (Z - E) (W - E) (1 - l) 0) := by
      rw [Ha.d_H, Ha.d_xx, abs_of_pos hc.2, show (1:ℝ) - (1 - l) = l by ring, abs_of_pos hl0, hl,
        hΘH, hEZ]
      field_simp
    have hsolm : Ha.Sol E (Z - E) (W - E) p q 1 r (Set.Iio 0) (0 < ·) x :=
      ⟨y, ⟨hx0, hy, (B_cut hc).2 hcut⟩, by rw [B_rat]; exact hr⟩
    obtain ⟨h1, h2⟩ := hm E (Z - E) (W - E) h 1 p q r one_pos hp hc.2 hr0 l hl0 hd x hsolm
    simp only [B_x, B_one] at h1 h2
    show Sbtw ℝ (Blind.Lp E Z p) (Blind.Lp E Z x) (Blind.Lp E Z (1 - l)) ∧ _ = _
    have hZM : dist Z (Blind.Lp E Z (1 - l)) = l * ‖Z - E‖ := by
      rw [lp_eq, Hb.d_Wp, show (1:ℝ) - (1 - l) = l by ring, abs_of_pos hl0]
    have hΘE : dist (Blind.Lp E Z p) E = p * ‖Z - E‖ := by
      rw [lp_eq, Hb.d_pO, abs_of_pos (by linarith)]
    have hpos : 0 < dist Z (Blind.Lp E Z (1 - l)) * dist (Blind.Lp E Z p) E := by
      rw [hZM, hΘE]; exact mul_pos (mul_pos hl0 hu) (mul_pos (by linarith) hu)
    refine ⟨sbtw_of_sum h1 ?_ ?_, h2.symm⟩
    · by_contra hn
      have : dist (Blind.Lp E Z p) (Blind.Lp E Z x) = 0 := le_antisymm (not_lt.1 hn) dist_nonneg
      rw [this, zero_mul] at h2; linarith
    · by_contra hn
      have : dist (Blind.Lp E Z x) (Blind.Lp E Z (1 - l)) = 0 := le_antisymm (not_lt.1 hn) dist_nonneg
      rw [this, mul_zero] at h2; linarith
  · intro hb E u v h z a b r hz hza hb0 hr l hl hd x hx
    obtain ⟨y, ⟨hx0, hy, hcut⟩, hr'⟩ := hx
    have hx0' : x < 0 := hx0
    have hu := Ha.nu_pos h
    have hzx : z * (x / z) = x := by rw [mul_comm]; exact div_mul_cancel₀ x hz.ne'
    have hza' : z * (a / z) = a := by rw [mul_comm]; exact div_mul_cancel₀ a hz.ne'
    have hp1 : 1 < a / z := (one_lt_div hz).2 hza
    have hsol : Blind.Sol E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) (a / z) b (Set.Iio 0) (Set.Ioi 0) r
        (x / z) :=
      ⟨div_neg_of_neg_of_pos hx0' hz, y, hy,
        (A_cut h hza' hb0.ne').2 (by rw [hzx]; exact hcut), by rw [A_rat, hzx]; exact hr'⟩
    obtain ⟨h1, h2⟩ :=
      hb E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) (a / z) b (A_cfg h hz.ne' hb0) hp1 r (x / z) hsol
    have hM : Blind.In E (Ha.pt E u v z 0)
        (dist (Blind.Lp E (Ha.pt E u v z 0) (a / z))
          (Blind.Hp E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) (a / z) b) / r) =
        Ha.pt E u v (z - l) 0 := by
      rw [A_in hz hu, A_hp hza', A_lp, hza', hd, Ha.d_xx, show z - (z - l) = l by ring, abs_of_pos hl,
        mul_div_cancel_left₀ _ hr.ne', mul_div_cancel_right₀ _ hu.ne']
    rw [hM, A_lp, A_lp, hzx, hza'] at h1 h2
    exact ⟨dist_add_dist_eq_iff.2 h1.wbtw, h2.symm⟩

lemma mul_div' {z : ℝ} (hz : z ≠ 0) (t : ℝ) : z * (t / z) = t := by
  rw [mul_comm]; exact div_mul_cancel₀ t hz

theorem c16_equiv : OldestOpen.Listed.r4u02.c16 ↔ OldestOpen.Listed.r4u02.Blind.c16 := by
  constructor
  · intro hm E Z W p q hc hp r x hsol
    have h := B_li hc
    have hu := Ha.nu_pos h
    have hv := Ha.nv_pos h
    obtain ⟨hx, y, hy, hcut, hr⟩ := hsol
    have hx1 : 1 < x := hx
    have hy0 : y < 0 := hy
    have hr0 : 0 < r := hr ▸ rat_pos hv hu hy0.ne hx1.ne'
    have hxp : x < p := by
      rcases lt_trichotomy x p with hlt | heq | hgt
      · exact hlt
      · exfalso; rw [heq] at hcut
        exact A_cut_aa h (by linarith : (0:ℝ) < p).ne' ((B_cut hc).2 hcut)
      · exfalso
        have e := (Ha.cut_iff h hgt.ne').1 ((B_cut hc).2 hcut)
        have : 0 < q * x / (x - p) := div_pos (mul_pos hc.2 (by linarith)) (by linarith)
        linarith
    have hΘH : dist (Blind.Lp E Z p) (Blind.Hp E Z W p q) = q * ‖W - E‖ := by
      rw [lp_eq, hp_eq, Hb.d_ΘH, abs_of_pos hc.2]
    have hEZ : dist E Z = ‖Z - E‖ := Hb.d_OW E Z
    set l := dist (Blind.Lp E Z p) (Blind.Hp E Z W p q) / r / dist E Z with hl
    have hl0 : 0 < l := by rw [hl, hΘH, hEZ]; exact div_pos (div_pos (mul_pos hc.2 hv) hr0) hu
    have hd : dist (Ha.pt E (Z - E) (W - E) p 0) (Ha.pt E (Z - E) (W - E) p q) =
        r * dist (Ha.pt E (Z - E) (W - E) 1 0) (Ha.pt E (Z - E) (W - E) (1 - l) 0) := by
      rw [Ha.d_H, Ha.d_xx, abs_of_pos hc.2, show (1:ℝ) - (1 - l) = l by ring, abs_of_pos hl0, hl,
        hΘH, hEZ]
      field_simp
    have hsolm : Ha.Sol E (Z - E) (W - E) p q 1 r (Set.Ioo 1 p) (· < 0) x :=
      ⟨y, ⟨⟨hx1, hxp⟩, hy0, (B_cut hc).2 hcut⟩, by rw [B_rat]; exact hr⟩
    obtain ⟨h1, h2⟩ := hm E (Z - E) (W - E) h 1 p q r one_pos hp hc.2 hr0 l hl0 hd x hsolm
    simp only [B_x, B_one] at h1 h2
    show Sbtw ℝ (Blind.Lp E Z p) (Blind.Lp E Z x) (Blind.Lp E Z (1 - l)) ∧
      dist E (Blind.Lp E Z p) * dist (Blind.Lp E Z (1 - l)) Z =
        dist (Blind.Lp E Z p) (Blind.Lp E Z x) * dist (Blind.Lp E Z x) (Blind.Lp E Z (1 - l))
    have hZM : dist Z (Blind.Lp E Z (1 - l)) = l * ‖Z - E‖ := by
      rw [lp_eq, Hb.d_Wp, show (1:ℝ) - (1 - l) = l by ring, abs_of_pos hl0]
    have hΘE : dist (Blind.Lp E Z p) E = p * ‖Z - E‖ := by
      rw [lp_eq, Hb.d_pO, abs_of_pos (by linarith)]
    have hpos : 0 < dist (Blind.Lp E Z p) E * dist Z (Blind.Lp E Z (1 - l)) := by
      rw [hZM, hΘE]; exact mul_pos (mul_pos (by linarith) hu) (mul_pos hl0 hu)
    refine ⟨(sbtw_of_sum h1 ?_ ?_).symm, ?_⟩
    · by_contra hn
      have : dist (Blind.Lp E Z (1 - l)) (Blind.Lp E Z x) = 0 := le_antisymm (not_lt.1 hn) dist_nonneg
      rw [dist_comm] at this; rw [this, mul_zero] at h2; linarith
    · by_contra hn
      have : dist (Blind.Lp E Z x) (Blind.Lp E Z p) = 0 := le_antisymm (not_lt.1 hn) dist_nonneg
      rw [dist_comm (Blind.Lp E Z p), this, zero_mul] at h2; linarith
    · rw [dist_comm E (Blind.Lp E Z p), dist_comm (Blind.Lp E Z (1 - l)) Z]; exact h2.symm
  · intro hb E u v h z a b r hz hza hb0 hr m hm hd x hx
    obtain ⟨y, ⟨⟨hxz, hxa⟩, hy, hcut⟩, hr'⟩ := hx
    have hy' : y < 0 := hy
    have hu := Ha.nu_pos h
    have hzx : z * (x / z) = x := mul_div' hz.ne' x
    have hza' : z * (a / z) = a := mul_div' hz.ne' a
    have hp1 : 1 < a / z := (one_lt_div hz).2 hza
    have hsol : Blind.Sol E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) (a / z) b (Set.Ioi 1) (Set.Iio 0) r
        (x / z) :=
      ⟨(one_lt_div hz).2 hxz, y, hy',
        (A_cut h hza' hb0.ne').2 (by rw [hzx]; exact hcut), by rw [A_rat, hzx]; exact hr'⟩
    obtain ⟨h1, h2⟩ :=
      hb E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) (a / z) b (A_cfg h hz.ne' hb0) hp1 r (x / z) hsol
    have hM : Blind.In E (Ha.pt E u v z 0)
        (dist (Blind.Lp E (Ha.pt E u v z 0) (a / z))
          (Blind.Hp E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) (a / z) b) / r) =
        Ha.pt E u v (z - m) 0 := by
      rw [A_in hz hu, A_hp hza', A_lp, hza', hd, Ha.d_xx, show z - (z - m) = m by ring, abs_of_pos hm,
        mul_div_cancel_left₀ _ hr.ne', mul_div_cancel_right₀ _ hu.ne']
    rw [hM, A_lp, A_lp, hzx, hza'] at h1 h2
    refine ⟨dist_add_dist_eq_iff.2 h1.wbtw.symm, ?_⟩
    rw [dist_comm E (Ha.pt E u v a 0), dist_comm (Ha.pt E u v (z - m) 0) (Ha.pt E u v z 0)] at h2
    exact h2.symm

theorem c18_equiv : OldestOpen.Listed.r4u02.c18 ↔ OldestOpen.Listed.r4u02.Blind.c18 := by
  constructor
  · intro hm E Z W p q hc hp
    have h := B_li hc
    obtain ⟨A1, A2⟩ := hm E (Z - E) (W - E) h 1 p q one_pos hp hc.2
    simp only [B_x, B_y, B_one] at A1 A2
    have conv : ∀ k, Blind.MeanProp E Z p k →
        dist (Blind.Lp E Z k) E ^ 2 = dist (Blind.Lp E Z p) E * dist Z E := by
      intro k hk
      unfold Blind.MeanProp at hk
      rw [dist_comm (Blind.Lp E Z k), dist_comm (Blind.Lp E Z p), dist_comm Z]; exact hk
    refine ⟨⟨fun k m hm1 hk hyp => ?_, fun k hk hmp => ?_⟩, fun k hk hmp => (A2 k hk (conv k hmp)).1⟩
    · subst hk
      have := A1 (1 - m) (by linarith)
      rw [show (1:ℝ) - (1 - m) = m by ring] at this
      have := this hyp.symm
      show dist E (Blind.Lp E Z ((p + m) / 2)) ^ 2 = dist E (Blind.Lp E Z p) * dist E Z
      rw [dist_comm E (Blind.Lp E Z ((p + m) / 2)), dist_comm E (Blind.Lp E Z p), dist_comm E Z]
      exact this
    · obtain ⟨-, R1, R2⟩ := A2 k (by linarith) (conv k hmp)
      exact ⟨R1, fun y hcut => R2 y ((B_cut hc).2 hcut)⟩
  · intro hb E u v h z a b hz hza hb0
    have hu := Ha.nu_pos h
    have hza' : z * (a / z) = a := mul_div' hz.ne' a
    have hp1 : 1 < a / z := (one_lt_div hz).2 hza
    obtain ⟨⟨L1, L2⟩, L3⟩ := hb E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) (a / z) b (A_cfg h hz.ne' hb0) hp1
    refine ⟨fun m hm hyp => ?_, fun k hk hmp => ?_⟩
    · have e1 : z * ((z - m) / z) = z - m := mul_div' hz.ne' _
      have e2 : z * ((a / z + (z - m) / z) / 2) = (a + (z - m)) / 2 := by
        rw [show (a / z + (z - m) / z) / 2 = ((a + (z - m)) / 2) / z by ring, mul_div' hz.ne']
      have := L1 _ ((z - m) / z) ((div_lt_one hz).2 (by linarith)) rfl
      unfold Blind.MeanProp at this
      simp only [A_lp, hza', e1, e2] at this
      have := this hyp.symm
      rw [dist_comm E (Ha.pt E u v ((a + (z - m)) / 2) 0), dist_comm E (Ha.pt E u v a 0),
        dist_comm E (Ha.pt E u v z 0)] at this
      exact this
    · have hmp' : Blind.MeanProp E (Ha.pt E u v z 0) (a / z) (k / z) := by
        unfold Blind.MeanProp
        rw [A_lp, A_lp, mul_div' hz.ne', hza', dist_comm E (Ha.pt E u v k 0),
          dist_comm E (Ha.pt E u v a 0), dist_comm E (Ha.pt E u v z 0)]
        exact hmp
      have hkz : 0 < k / z := div_pos hk hz
      obtain ⟨R1, R2⟩ := L2 (k / z) (by rw [one_mul]; exact hkz) hmp'
      have R3 := L3 (k / z) hkz hmp'
      have e3 : z * (2 * (k / z) - a / z) = 2 * k - a := by
        rw [show 2 * (k / z) - a / z = (2 * k - a) / z by ring, mul_div' hz.ne']
      simp only [A_lp, A_hp hza', mul_div' hz.ne', hza', e3] at R1 R2 R3
      refine ⟨R3, R1, fun y hcut => ?_⟩
      have := R2 y ((A_cut h hza' hb0.ne').2 (by rw [mul_div' hz.ne']; exact hcut))
      rw [A_rat, mul_div' hz.ne'] at this
      exact this

lemma mid_Z (E Z : Pt) (t : ℝ) : midpoint ℝ Z (Blind.Lp E Z t) = Blind.Lp E Z ((1 + t) / 2) := by
  rw [midpoint_eq_smul_add]; simp only [Blind.Lp, invOf_eq_inv]; module

lemma mid_A (E u v : Pt) (x x' : ℝ) :
    midpoint ℝ (Ha.pt E u v x 0) (Ha.pt E u v x' 0) = Ha.pt E u v ((x + x') / 2) 0 := by
  rw [midpoint_eq_smul_add]; simp only [Ha.pt, invOf_eq_inv]; module

lemma lm_A (E u v : Pt) (x x' t : ℝ) :
    AffineMap.lineMap (Ha.pt E u v x 0) (Ha.pt E u v x' 0) t = Ha.pt E u v (x + t * (x' - x)) 0 := by
  rw [AffineMap.lineMap_apply]; simp only [Ha.pt, vsub_eq_sub, vadd_eq_add]; module

theorem c11_equiv : OldestOpen.Listed.r4u02.c11 ↔ OldestOpen.Listed.r4u02.Blind.c11 := by
  constructor
  · intro hm E Z W q hc
    have h := B_li hc
    have hu := Ha.nu_pos h
    obtain ⟨A1, A2⟩ := hm E (Z - E) (W - E) h 1 q one_pos hc.2
    simp only [B_x, B_y, B_one] at A1 A2
    refine ⟨fun d hd hyp => ?_, fun y hcut => ?_⟩
    · have hmid : midpoint ℝ Z (Blind.In E Z d) = Blind.Lp E Z (1 - d / dist E Z / 2) := by
        unfold Blind.In; rw [mid_Z]; congr 1; ring
      have hIn : Blind.In E Z d = Blind.Lp E Z (1 - d / dist E Z) := rfl
      rw [hmid] at hyp ⊢
      rw [hIn] at hyp
      have hl : 0 < d / dist E Z := div_pos hd (by rw [Hb.d_OW]; exact hu)
      have := A1 _ hl (by rw [dist_comm (Blind.Lp E Z (1 - d / dist E Z / 2)) Z]; exact hyp)
      rw [dist_comm E]; exact this.symm
    · have hIn3 : Blind.In E Z (2 * dist Z (Blind.Lp E Z (-1))) = Blind.Lp E Z (-(3 * 1)) := by
        unfold Blind.In
        rw [show dist Z (Blind.Lp E Z (-1)) = 2 * ‖Z - E‖ by rw [lp_eq, Hb.d_Wp]; norm_num, Hb.d_OW]
        congr 1
        rw [mul_div_assoc, mul_div_assoc, div_self hu.ne']; ring
      rw [hIn3, dist_comm (Blind.Hp E Z W 1 q) Z]
      exact A2 y ((B_cut hc).2 hcut)
  · intro hb E u v h z b hz hb0
    have hu := Ha.nu_pos h
    obtain ⟨B1, B2⟩ := hb E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) b (A_cfg h hz.ne' hb0)
    refine ⟨fun l hl hyp => ?_, fun y hcut => ?_⟩
    · have := B1 (l * ‖u‖) (mul_pos hl hu)
      rw [A_in hz hu, mul_div_cancel_right₀ _ hu.ne', mid_A,
        show (z + (z - l)) / 2 = z - l / 2 by ring] at this
      rw [dist_comm (Ha.pt E u v (z - l / 2) 0) (Ha.pt E u v z 0)] at hyp
      have := this hyp
      rw [dist_comm E] at this; exact this.symm
    · have := B2 y ((A_cut h (mul_one z) hb0.ne').2 (by rw [show z * (-1) = -z by ring]; exact hcut))
      have hZ1 : dist (Ha.pt E u v z 0) (Ha.pt E u v (-z) 0) = 2 * z * ‖u‖ := by
        rw [Ha.d_xx, show z - -z = 2 * z by ring, abs_of_pos (by linarith)]
      rw [A_rat, A_hp (mul_one z), A_lp, A_in hz hu, show z * -1 = -z by ring, hZ1,
        show z - 2 * (2 * z * ‖u‖) / ‖u‖ = -(3 * z) by
          rw [mul_div_assoc, mul_div_assoc, div_self hu.ne']; ring] at this
      unfold Ha.rat at this
      rw [dist_comm (Ha.pt E u v z b) (Ha.pt E u v z 0)] at this
      exact this

theorem c02_equiv : OldestOpen.Listed.r4u02.c02 ↔ OldestOpen.Listed.r4u02.Blind.c02 := by
  constructor
  · intro hm E Z W p q hc hp r hr
    have h := B_li hc
    have hu := Ha.nu_pos h
    have hv := Ha.nv_pos h
    have hΘH : dist (Blind.Lp E Z p) (Blind.Hp E Z W p q) = q * ‖W - E‖ := by
      rw [lp_eq, hp_eq, Hb.d_ΘH, abs_of_pos hc.2]
    have hEZ : dist E Z = ‖Z - E‖ := Hb.d_OW E Z
    set l := dist (Blind.Lp E Z p) (Blind.Hp E Z W p q) / r / dist E Z with hl
    have hl0 : 0 < l := by rw [hl, hΘH, hEZ]; exact div_pos (div_pos (mul_pos hc.2 hv) hr) hu
    have hd : dist (Ha.pt E (Z - E) (W - E) p 0) (Ha.pt E (Z - E) (W - E) p q) =
        r * dist (Ha.pt E (Z - E) (W - E) 1 0) (Ha.pt E (Z - E) (W - E) (1 + l) 0) := by
      rw [Ha.d_H, Ha.d_xx, abs_of_pos hc.2, show (1:ℝ) - (1 + l) = -l by ring, abs_neg,
        abs_of_pos hl0, hl, hΘH, hEZ]
      field_simp
    obtain ⟨M1, x, M2, M3⟩ := hm E (Z - E) (W - E) h 1 p q r one_pos hp hc.2 hr l hl0 hd
    simp only [B_x, B_one] at M1 M2 M3
    show (dist (Blind.Lp E Z p) E * dist Z (Blind.Lp E Z (1 + l)) <
        dist (Blind.Lp E Z p) Z * dist Z (Blind.Lp E Z (1 + l))) ∧
      ∃ K, Sbtw ℝ (Blind.Lp E Z p) K (Blind.Lp E Z (1 + l)) ∧
        dist (Blind.Lp E Z p) K * dist K (Blind.Lp E Z (1 + l)) =
          dist (Blind.Lp E Z p) E * dist Z (Blind.Lp E Z (1 + l))
    have hpos : 0 < dist (Blind.Lp E Z p) E * dist Z (Blind.Lp E Z (1 + l)) := by
      rw [lp_eq, lp_eq, Hb.d_pO, Hb.d_Wp, abs_of_neg hp, show (1:ℝ) - (1 + l) = -l by ring, abs_neg,
        abs_of_pos hl0]
      exact mul_pos (mul_pos (by linarith) hu) (mul_pos hl0 hu)
    refine ⟨M1, _, sbtw_of_sum M2 ?_ ?_, M3⟩
    · by_contra hn
      have : dist (Blind.Lp E Z p) (Blind.Lp E Z x) = 0 := le_antisymm (not_lt.1 hn) dist_nonneg
      rw [this, zero_mul] at M3; linarith
    · by_contra hn
      have : dist (Blind.Lp E Z x) (Blind.Lp E Z (1 + l)) = 0 := le_antisymm (not_lt.1 hn) dist_nonneg
      rw [this, mul_zero] at M3; linarith
  · intro hb E u v h z a b r hz ha hb0 hr p hp hd
    have hu := Ha.nu_pos h
    have hza' : z * (a / z) = a := mul_div' hz.ne' a
    obtain ⟨N1, K, N2, N3⟩ := hb E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) (a / z) b (A_cfg h hz.ne' hb0)
      (div_neg_of_neg_of_pos ha hz) r hr
    have hPi : Blind.Out E (Ha.pt E u v z 0)
        (dist (Blind.Lp E (Ha.pt E u v z 0) (a / z))
          (Blind.Hp E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) (a / z) b) / r) =
        Ha.pt E u v (z + p) 0 := by
      rw [A_out hz hu, A_hp hza', A_lp, hza', hd, Ha.d_xx, show z - (z + p) = -p by ring, abs_neg,
        abs_of_pos hp, mul_div_cancel_left₀ _ hr.ne', mul_div_cancel_right₀ _ hu.ne']
    rw [hPi, A_lp, hza'] at N1 N2 N3
    refine ⟨N1, ?_⟩
    have hw := N2.wbtw
    obtain ⟨t, -, ht⟩ := hw
    rw [lm_A] at ht
    rw [← ht] at N2 N3
    exact ⟨a + t * (z + p - a), dist_add_dist_eq_iff.2 N2.wbtw, N3⟩

lemma x_lt_p {E Z W : Pt} {p q x y : ℝ} (hc : Blind.Cfg E Z W q) (hp : 0 < p) (hx : 0 < x)
    (hy : y < 0) (hcut : Blind.Cut E Z W p q x y) : x < p := by
  have h := B_li hc
  rcases lt_trichotomy x p with hlt | heq | hgt
  · exact hlt
  · exfalso; rw [heq] at hcut
    exact A_cut_aa h hp.ne' ((B_cut hc).2 hcut)
  · exfalso
    have e := (Ha.cut_iff h hgt.ne').1 ((B_cut hc).2 hcut)
    have : 0 < q * x / (x - p) := div_pos (mul_pos hc.2 hx) (by linarith)
    linarith

lemma ne_div {z x k : ℝ} (hz : z ≠ 0) (h : x ≠ k) : x / z ≠ k / z := by
  intro e; apply h
  have := congrArg (fun t => z * t) e
  simp only [mul_div' hz] at this
  exact this

theorem c12_equiv : OldestOpen.Listed.r4u02.c12 ↔ OldestOpen.Listed.r4u02.Blind.c12 := by
  constructor
  · intro hm E Z W q hc
    have h := B_li hc
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    have hcut0 : Ha.cut E (Z - E) (W - E) 1 q (-1) (q / 2) := by
      rw [Ha.cut_iff h hne]; ring
    obtain ⟨M1, M2, M3⟩ := hm E (Z - E) (W - E) h 1 q one_pos hc.2 (q / 2) hcut0
    refine ⟨⟨show (-1 : ℝ) < 0 by norm_num, ⟨q / 2, show (0:ℝ) < q / 2 by linarith [hc.2],
      (B_cut hc).1 hcut0, fun x y hx hy hcx hxk => ?_⟩, fun x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hc1 hc2 hor => ?_⟩,
      fun y hcut => ?_⟩
    · have := M1 x y ⟨hx, hy, (B_cut hc).2 hcx⟩ hxk
      rwa [B_rat, B_rat] at this
    · have := M2 x₁ y₁ x₂ y₂ ⟨hx₁, hy₁, (B_cut hc).2 hc1⟩ ⟨hx₂, hy₂, (B_cut hc).2 hc2⟩ (by
        rcases hor with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨a.le, b⟩
        · exact Or.inr ⟨a, b.le⟩)
      rwa [B_rat, B_rat] at this
    · have hy : y = q / 2 := by
        have := (Ha.cut_iff h hne).1 ((B_cut hc).2 hcut); rw [this]; ring
      subst hy
      rw [B_rat] at M3
      simp only [B_x, B_one] at M3
      exact M3
  · intro hb E u v h z b hz hb0 y₀ hcut0
    obtain ⟨⟨-, ⟨yk, -, hcutk, hmx⟩, hnr⟩, B2⟩ := hb E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) b
      (A_cfg h hz.ne' hb0)
    have hzm : z * -1 = -z := by ring
    have hcutk' : Ha.cut E u v z b (-z) yk := by
      have := (A_cut h (mul_one z) hb0.ne').1 hcutk; rwa [hzm] at this
    have hne : -z ≠ z := by intro e; linarith
    have e : y₀ = yk := by rw [(Ha.cut_iff h hne).1 hcut0, (Ha.cut_iff h hne).1 hcutk']
    rw [e]
    have hk : (-1 : ℝ) = -z / z := by rw [neg_div, div_self hz.ne']
    have key : ∀ x y, Ha.Ln E u v z b (Set.Iio 0) (0 < ·) x y → x ≠ -z →
        Ha.rat E u v z x y < Ha.rat E u v z (-z) yk := by
      intro x y hl hxk
      obtain ⟨hx, hy, hcx⟩ := hl
      have := hmx (x / z) y (div_neg_of_neg_of_pos hx hz) hy
        ((A_cut h (mul_one z) hb0.ne').2 (by rw [mul_div' hz.ne']; exact hcx))
        (by rw [hk]; exact ne_div hz.ne' hxk)
      rwa [A_rat, A_rat, mul_div' hz.ne', hzm] at this
    refine ⟨key, fun x₁ y₁ x₂ y₂ hl1 hl2 hor => ?_, ?_⟩
    · by_cases hx1 : x₁ = -z
      · subst hx1
        obtain ⟨-, -, hc1⟩ := hl1
        rw [(Ha.cut_iff h hne).1 hc1, ← (Ha.cut_iff h hne).1 hcutk']
        exact key x₂ y₂ hl2 (by rcases hor with ⟨-, b⟩ | ⟨a, -⟩ <;> [exact b.ne'; exact a.ne])
      · obtain ⟨hx1', hy1, hc1⟩ := hl1
        obtain ⟨hx2', hy2, hc2⟩ := hl2
        have hx1'' : x₁ < 0 := hx1'
        have hx2'' : x₂ < 0 := hx2'
        have := hnr (x₁ / z) y₁ (x₂ / z) y₂ (div_neg_of_neg_of_pos hx1'' hz) hy1
          (div_neg_of_neg_of_pos hx2'' hz) hy2
          ((A_cut h (mul_one z) hb0.ne').2 (by rw [mul_div' hz.ne']; exact hc1))
          ((A_cut h (mul_one z) hb0.ne').2 (by rw [mul_div' hz.ne']; exact hc2)) (by
            rw [hk]; simp only [div_lt_div_iff_of_pos_right hz]
            rcases hor with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inl ⟨lt_of_le_of_ne a (Ne.symm hx1), b⟩
            · exact Or.inr ⟨a, lt_of_le_of_ne b hx1⟩)
        rwa [A_rat, A_rat, mul_div' hz.ne', mul_div' hz.ne'] at this
    · have := B2 yk hcutk
      rwa [A_rat, A_hp (mul_one z), hzm] at this

theorem c19_equiv : OldestOpen.Listed.r4u02.c19 ↔ OldestOpen.Listed.r4u02.Blind.c19 := by
  constructor
  · intro hm E Z W p q hc hp k hk hmp
    have h := B_li hc
    have hu := Ha.nu_pos h
    have hk2 := (meanprop_iff (by linarith) hu).1 hmp
    have hk1 : 1 < k := by nlinarith
    have hkp : k < p := by nlinarith
    have hmk : dist (Ha.pt E (Z - E) (W - E) k 0) E ^ 2 =
        dist (Ha.pt E (Z - E) (W - E) p 0) E * dist (Ha.pt E (Z - E) (W - E) 1 0) E := by
      simp only [B_x, B_one]
      rw [dist_comm (Blind.Lp E Z k) E, dist_comm (Blind.Lp E Z p) E, dist_comm Z E]; exact hmp
    have hcut0 : Ha.cut E (Z - E) (W - E) p q k (q * k / (k - p)) := (Ha.cut_iff h hkp.ne).2 rfl
    obtain ⟨M1, M2⟩ := hm E (Z - E) (W - E) h 1 p q one_pos hp hc.2 k hk hmk _ hcut0
    refine ⟨hk1, ⟨q * k / (k - p), div_neg_of_pos_of_neg (mul_pos hc.2 hk) (by linarith : k - p < 0), (B_cut hc).1 hcut0,
      fun x y hx hy hcx hxk => ?_⟩, fun x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hc1 hc2 hor => ?_⟩
    · have hx' : 1 < x := hx
      have := M1 x y ⟨⟨hx', x_lt_p (p := p) (x := x) hc (by linarith) (by linarith) hy hcx⟩, hy, (B_cut hc).2 hcx⟩ hxk
      rwa [B_rat, B_rat] at this
    · have hx1 : 1 < x₁ := hx₁
      have hx2 : 1 < x₂ := hx₂
      have := M2 x₁ y₁ x₂ y₂ ⟨⟨hx1, x_lt_p (p := p) (x := x₁) hc (by linarith) (by linarith) hy₁ hc1⟩, hy₁, (B_cut hc).2 hc1⟩
        ⟨⟨hx2, x_lt_p (p := p) (x := x₂) hc (by linarith) (by linarith) hy₂ hc2⟩, hy₂, (B_cut hc).2 hc2⟩ (by
        rcases hor with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨a.le, b⟩
        · exact Or.inr ⟨a, b.le⟩)
      rwa [B_rat, B_rat] at this
  · intro hb E u v h z a b hz hza hb0 k hk hmk y₀ hcut0
    have hu := Ha.nu_pos h
    have hza' : z * (a / z) = a := mul_div' hz.ne' a
    have hp1 : 1 < a / z := (one_lt_div hz).2 hza
    have hkz : 0 < k / z := div_pos hk hz
    have hmp' : Blind.MeanProp E (Ha.pt E u v z 0) (a / z) (k / z) := by
      unfold Blind.MeanProp
      rw [A_lp, A_lp, mul_div' hz.ne', hza', dist_comm E (Ha.pt E u v k 0),
        dist_comm E (Ha.pt E u v a 0), dist_comm E (Ha.pt E u v z 0)]
      exact hmk
    obtain ⟨-, ⟨yk, -, hcutk, hmn⟩, hnr⟩ :=
      hb E (Ha.pt E u v z 0) (Ha.pt E u v 0 1) (a / z) b (A_cfg h hz.ne' hb0) hp1 (k / z) hkz hmp'
    have hcutk' : Ha.cut E u v a b k yk := by
      have := (A_cut h hza' hb0.ne').1 hcutk; rwa [mul_div' hz.ne'] at this
    have hne : k ≠ a := by
      intro e; rw [e] at hcut0; exact A_cut_aa h (by linarith : (0:ℝ) < a).ne' hcut0
    have e : y₀ = yk := by rw [(Ha.cut_iff h hne).1 hcut0, (Ha.cut_iff h hne).1 hcutk']
    rw [e]
    have key : ∀ x y, Ha.Ln E u v a b (Set.Ioo z a) (· < 0) x y → x ≠ k →
        Ha.rat E u v z k yk < Ha.rat E u v z x y := by
      intro x y hl hxk
      obtain ⟨⟨hxz, -⟩, hy, hcx⟩ := hl
      have := hmn (x / z) y ((one_lt_div hz).2 hxz) hy
        ((A_cut h hza' hb0.ne').2 (by rw [mul_div' hz.ne']; exact hcx)) (ne_div hz.ne' hxk)
      rwa [A_rat, A_rat, mul_div' hz.ne', mul_div' hz.ne'] at this
    refine ⟨key, fun x₁ y₁ x₂ y₂ hl1 hl2 hor => ?_⟩
    by_cases hx1 : x₁ = k
    · subst hx1
      obtain ⟨-, -, hc1⟩ := hl1
      rw [(Ha.cut_iff h hne).1 hc1, ← (Ha.cut_iff h hne).1 hcutk']
      exact key x₂ y₂ hl2 (by rcases hor with ⟨-, b⟩ | ⟨a, -⟩ <;> [exact b.ne'; exact a.ne])
    · obtain ⟨⟨hxz1, -⟩, hy1, hc1⟩ := hl1
      obtain ⟨⟨hxz2, -⟩, hy2, hc2⟩ := hl2
      have := hnr (x₁ / z) y₁ (x₂ / z) y₂ ((one_lt_div hz).2 hxz1) hy1 ((one_lt_div hz).2 hxz2) hy2
        ((A_cut h hza' hb0.ne').2 (by rw [mul_div' hz.ne']; exact hc1))
        ((A_cut h hza' hb0.ne').2 (by rw [mul_div' hz.ne']; exact hc2)) (by
          simp only [div_lt_div_iff_of_pos_right hz]
          rcases hor with ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl ⟨lt_of_le_of_ne a (Ne.symm hx1), b⟩
          · exact Or.inr ⟨a, lt_of_le_of_ne b hx1⟩)
      rwa [A_rat, A_rat, mul_div' hz.ne', mul_div' hz.ne'] at this

/-! ## Book II, Locus 1 -/

lemma h2_eq (M Γ Z : Pt) (α β : ℝ) :
    Blind.H2 M Γ Z (-β) (-α) = M + α • (M - Z) + β • (M - Γ) := by
  simp only [Blind.H2]; module

theorem c47_equiv : OldestOpen.Listed.r4u02.c47 ↔ OldestOpen.Listed.r4u02.Blind.c47 := by
  constructor
  · intro hm M Γ Z α β hc r n hsol
    obtain ⟨hai, hα, hβ⟩ := hc
    obtain ⟨hn, s, hs, hcut, hr⟩ := hsol
    have hn' : n < 0 := hn
    have hli := li_iff2.1 hai
    have hcfg : Hb.CfgII M Γ Z (Blind.H2 M Γ Z α β) (-β) (-α) :=
      ⟨hli, by linarith, by linarith, by simp only [Blind.H2]; module⟩
    have hne : Hb.pt M Γ n ≠ Hb.pt M Z s := pt_ne hli (Or.inl hn'.ne)
    have htr : Hb.Tr M Γ Z (Blind.H2 M Γ Z α β) n s := ⟨hne, (col3 hne).1 hcut⟩
    rw [← hr]
    exact hm M Γ Z _ (-β) (-α) hcfg n s htr (by linarith) hs.1 hs.2
  · intro hb M Γ Z H α β hc s t htr hs ht0 ht1
    have hc' := hc
    obtain ⟨hli, hα, hβ, rfl⟩ := hc
    obtain ⟨-, -, rel⟩ := (Hb.cfg2_tr hc' s t).1 htr
    have hs0 : s < 0 := by nlinarith
    have hcut : Blind.Cut2 M Γ Z (-β) (-α) s t := by
      unfold Blind.Cut2
      rw [h2_eq]
      exact (col3 htr.1).2 htr.2
    exact hb M Γ Z (-β) (-α) ⟨li_iff2.2 hli, by linarith, by linarith⟩ (Hb.rat2 M Γ Z s t) s
      ⟨hs0, t, ⟨ht0, ht1⟩, hcut, rfl⟩

theorem c50_equiv : OldestOpen.Listed.r4u02.c50 ↔ OldestOpen.Listed.r4u02.Blind.c50 := by
  constructor
  · intro hm M Γ Z α β hc r n hsol
    obtain ⟨hai, hα, hβ⟩ := hc
    obtain ⟨hn, s, hs, hcut, hr⟩ := hsol
    have hs' : s < 0 := hs
    have hli := li_iff2.1 hai
    have hcfg : Hb.CfgII M Γ Z (Blind.H2 M Γ Z α β) (-β) (-α) :=
      ⟨hli, by linarith, by linarith, by simp only [Blind.H2]; module⟩
    have hne : Hb.pt M Γ n ≠ Hb.pt M Z s := pt_ne hli (Or.inr hs'.ne)
    have htr : Hb.Tr M Γ Z (Blind.H2 M Γ Z α β) n s := ⟨hne, (col3 hne).1 hcut⟩
    rw [← hr]
    exact hm M Γ Z _ (-β) (-α) hcfg n s htr hn.1 hn.2 (by linarith)
  · intro hb M Γ Z H α β hc s t htr hs0 hs1 ht1
    have hc' := hc
    obtain ⟨hli, hα, hβ, rfl⟩ := hc
    obtain ⟨-, -, rel⟩ := (Hb.cfg2_tr hc' s t).1 htr
    have ht0 : t < 0 := by nlinarith
    have hcut : Blind.Cut2 M Γ Z (-β) (-α) s t := by
      unfold Blind.Cut2
      rw [h2_eq]
      exact (col3 htr.1).2 htr.2
    exact hb M Γ Z (-β) (-α) ⟨li_iff2.2 hli, by linarith, by linarith⟩ (Hb.rat2 M Γ Z s t) s
      ⟨⟨hs0, hs1⟩, t, ht0, hcut, rfl⟩


/-! ## Records settled after the fidelity check -/

private lemma c39_set {E Z W : Pt} {p q : ℝ} (hc : Blind.Cfg E Z W q) (r : ℝ) :
    Blind.sols E Z W p q (Set.Iio 0) (Set.Ioi 0) r =
      Hb.SI E W Z (Blind.Hp E Z W p q) (fun x y => 0 < x ∧ y < 0) r := by
  have hli := li_iff.1 hc.1
  ext x
  simp only [Blind.sols, Blind.Sol, Hb.SI, Set.mem_setOf_eq, Set.mem_Iio, Set.mem_Ioi]
  constructor
  · rintro ⟨hx, y, hy, hcut, hr⟩
    exact ⟨y, (cut_tr hli (Or.inl hy.ne')).1 hcut, ⟨hy, hx⟩, hr⟩
  · rintro ⟨y, htr, ⟨hy, hx⟩, hr⟩
    exact ⟨hx, y, hy, (cut_tr hli (Or.inl hy.ne')).2 htr, hr⟩

theorem c39_equiv : OldestOpen.Listed.r4u02.c39 ↔ OldestOpen.Listed.r4u02.Blind.c39 := by
  constructor
  · intro hm E Z W p q hc hp hp1
    have := hm E W Z (Blind.Hp E Z W p q) p q (cfgI_of hc hp) hp1
    simp only [c39_set hc]
    exact this
  · intro hb E A Z H θ h hc hθ1
    obtain ⟨hli, hθ, hh, rfl⟩ := hc
    have hc2 : Blind.Cfg E Z A h := ⟨li_iff.2 hli, hh⟩
    have := hb E Z A θ h hc2 hθ hθ1
    simp only [c39_set hc2] at this
    exact this

private lemma sol2_set {M Γ Z : Pt} {α β : ℝ} (hc : Blind.Cfg2 M Γ Z α β) {Rn Rs : Set ℝ}
    {P : ℝ → ℝ → Prop} (h0 : (0 : ℝ) ∉ Rn)
    (hP : ∀ s t, Hb.Tr M Γ Z (Blind.H2 M Γ Z α β) s t → (P s t ↔ s ∈ Rn ∧ t ∈ Rs)) (r : ℝ) :
    {n | Blind.Sol2 M Γ Z α β Rn Rs r n} =
      {s | ∃ t, Hb.Tr M Γ Z (Blind.H2 M Γ Z α β) s t ∧ P s t ∧ Hb.rat2 M Γ Z s t = r} := by
  have hli := li_iff2.1 hc.1
  ext n
  simp only [Set.mem_setOf_eq, Blind.Sol2]
  constructor
  · rintro ⟨hn, s, hs, hcut, hr⟩
    have hne : Hb.pt M Γ n ≠ Hb.pt M Z s := pt_ne hli (Or.inl (fun h => h0 (h ▸ hn)))
    have htr : Hb.Tr M Γ Z (Blind.H2 M Γ Z α β) n s := ⟨hne, (col3 hne).1 hcut⟩
    exact ⟨s, htr, (hP n s htr).2 ⟨hn, hs⟩, hr⟩
  · rintro ⟨t, htr, hp, hr⟩
    obtain ⟨hn, ht⟩ := (hP n t htr).1 hp
    exact ⟨hn, t, ht, (col3 htr.1).2 htr.2, hr⟩

private lemma c48_P {M Γ Z H : Pt} {α β : ℝ} (hc : Hb.CfgII M Γ Z H α β) (s t : ℝ)
    (htr : Hb.Tr M Γ Z H s t) : (1 < s ∧ t < 1) ↔ (s ∈ Set.Ioi 1 ∧ t ∈ Set.Iio 0) := by
  obtain ⟨-, -, rel⟩ := (Hb.cfg2_tr hc s t).1 htr
  have hα := hc.2.1
  have hβ := hc.2.2.1
  simp only [Set.mem_Ioi, Set.mem_Iio]
  constructor
  · rintro ⟨hs, -⟩
    refine ⟨hs, ?_⟩
    by_contra ht; push_neg at ht
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ s) ht, mul_nonneg hβ.le ht, mul_pos hα (by linarith : (0:ℝ) < s)]
  · rintro ⟨hs, ht⟩
    exact ⟨hs, by linarith⟩

private lemma ratio_pts {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ A₁ A₂ B₁ B₂ : Pt, A₁ ≠ A₂ ∧ B₁ ≠ B₂ ∧ ρ = dist A₁ A₂ / dist B₁ B₂ := by
  have he : (EuclideanSpace.single 0 1 : Pt) ≠ 0 := by
    intro h
    have := congrArg (fun p : Pt => p 0) h
    simp at this
  refine ⟨0, ρ • EuclideanSpace.single 0 1, 0, EuclideanSpace.single 0 1, ?_, Ne.symm he, ?_⟩
  · intro h
    apply he
    have h' : ρ • (EuclideanSpace.single 0 1 : Pt) = 0 := h.symm
    exact (smul_eq_zero.1 h').resolve_left hρ.ne'
  · rw [dist_zero_left, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_div_assoc,
      div_self (norm_ne_zero_iff.2 he), mul_one]

theorem c48_equiv : OldestOpen.Listed.r4u02.c48 ↔ OldestOpen.Listed.r4u02.Blind.c48 := by
  constructor
  · intro hm M Γ Z α β hc A₁ A₂ B₁ B₂ hA hB
    obtain ⟨hai, hα, hβ⟩ := hc
    have hli := li_iff2.1 hai
    have hcfg : Hb.CfgII M Γ Z (Blind.H2 M Γ Z α β) (-β) (-α) :=
      ⟨hli, by linarith, by linarith, by simp only [Blind.H2]; module⟩
    have hset := sol2_set ⟨hai, hα, hβ⟩ (by simp) (c48_P hcfg)
    obtain ⟨hcon, hu⟩ := hm M Γ Z _ (-β) (-α) hcfg
    have hr : 0 < dist A₁ A₂ / dist B₁ B₂ := div_pos (dist_pos.2 hA) (dist_pos.2 hB)
    refine ⟨?_, ?_⟩
    · show ∃ x, {n | Blind.Sol2 M Γ Z α β (Set.Ioi 1) (Set.Iio 0) (dist A₁ A₂ / dist B₁ B₂) n} = {x}
      rw [hset]
      obtain ⟨x, hx, hx'⟩ := hu _ hr
      exact ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => hx' y hy⟩⟩
    · intro n hn
      have hn' : n ∈ {n | Blind.Sol2 M Γ Z α β (Set.Ioi 1) (Set.Iio 0) (dist A₁ A₂ / dist B₁ B₂) n} := hn
      rw [hset] at hn'
      obtain ⟨t, htr, hp, hrr⟩ := hn'
      exact hcon A₁ A₂ B₁ B₂ hA hB n t htr hp hrr
  · intro hb M Γ Z H α β hc
    have hc' := hc
    obtain ⟨hli, hα, hβ, rfl⟩ := hc
    have hcb : Blind.Cfg2 M Γ Z (-β) (-α) := ⟨li_iff2.2 hli, by linarith, by linarith⟩
    have hcfg : Hb.CfgII M Γ Z (Blind.H2 M Γ Z (-β) (-α)) α β := by rw [h2_eq]; exact hc'
    have hset := sol2_set hcb (by simp) (c48_P hcfg)
    have hB := hb M Γ Z (-β) (-α) hcb
    refine ⟨?_, ?_⟩
    · intro A₁ A₂ B₁ B₂ hA hB' s t htr hp hr
      have hs : s ∈ {n | Blind.Sol2 M Γ Z (-β) (-α) (Set.Ioi 1) (Set.Iio 0) (dist A₁ A₂ / dist B₁ B₂) n} := by
        rw [hset]; exact ⟨t, by rw [h2_eq]; exact htr, hp, hr⟩
      have := (hB A₁ A₂ B₁ B₂ hA hB').2 s hs
      rwa [h2_eq] at this
    · intro ρ hρ
      obtain ⟨A₁, A₂, B₁, B₂, hA, hB', hrho⟩ := ratio_pts hρ
      obtain ⟨x, hx⟩ := (hB A₁ A₂ B₁ B₂ hA hB').1
      rw [hset, ← hrho, h2_eq] at hx
      obtain ⟨hx1, hx2⟩ := Set.eq_singleton_iff_unique_mem.1 hx
      exact ⟨x, hx1, fun y hy => hx2 y hy⟩

end

end OldestOpen.Listed.r4u02.Fid
