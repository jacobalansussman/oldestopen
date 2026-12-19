import OldestOpen.Listed.r4u08a
import OldestOpen.Listed.r4u08b
import OldestOpen.Fidelity.r4u08Blind

/-!
# r4u08: main statements against the blind statements

Each `<name>_equiv` turns one statement into the other. Records whose two statements differ in content,
or whose equivalence is not proved here, are listed in `work/list/lean-out/r4u08-fidelity.json`.
-/

namespace OldestOpen.Fidelity.r4u08

open scoped RealInnerProductSpace EuclideanGeometry
open OldestOpen.Listed.r4u08 OldestOpen.Listed.r4u08.Ha OldestOpen.Euclid Real

/-! Blind helpers are the main helpers. -/

lemma barc : OldestOpen.Listed.r4u08.Blind.arc = Ha.arc := rfl
lemma bsang : OldestOpen.Listed.r4u08.Blind.sang = Ha.sang := rfl
lemma bstri : OldestOpen.Listed.r4u08.Blind.STri = Ha.Tri := rfl
lemma bbtw : ∀ a x b : Ha.E3, OldestOpen.Listed.r4u08.Blind.Btw a x b = Ha.Within a b x :=
  fun _ _ _ => rfl
lemma bons : ∀ x : Ha.E3, OldestOpen.Listed.r4u08.Blind.OnS x = (‖x‖ = 1) := fun _ => rfl

lemma sang_comm (X V Y : Ha.E3) : Ha.sang X V Y = Ha.sang Y V X := InnerProductGeometry.angle_comm _ _
lemma arc_comm (X Y : Ha.E3) : Ha.arc X Y = Ha.arc Y X := InnerProductGeometry.angle_comm _ _

lemma sang_neg (X V Y : Ha.E3) : Ha.sang X V (-Y) = π - Ha.sang X V Y := by
  have : Ha.tang V (-Y) = -Ha.tang V Y := by unfold Ha.tang; rw [inner_neg_right]; module
  unfold Ha.sang; rw [this, InnerProductGeometry.angle_neg_right]

lemma div_flip {a b c d : ℝ} (h : a / b = c / d) : b / a = d / c := by
  rw [← inv_div, h, inv_div]

lemma li_of_indP {A B C : Ha.E3} (h : IndP A B C) : LinearIndependent ℝ ![A, B, C] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  obtain ⟨h0, h1, h2⟩ := h _ _ _ hg
  intro i; fin_cases i <;> simp [h0, h1, h2]

lemma tri_swap13 {A B C : Ha.E3} (h : Ha.Tri A B C) : Ha.Tri C B A := by
  obtain ⟨hA, hB, hC, hli⟩ := h
  exact ⟨hC, hB, hA, li_of_indP (indP_of_li hli).s12.s23.s12⟩

/-! ### Menelaus -/

theorem c01_equiv : OldestOpen.Listed.r4u08.c01 ↔ OldestOpen.Listed.r4u08.Blind.c01 := by
  constructor
  · intro h A B Γ Δ E Z hT hΔ hE hZ1 hZ2
    exact h A B Γ Δ E Z (affineIndependent_iff_not_collinear_set.2 hT) hΔ hE hZ1.wbtw hZ2.wbtw
  · intro h A B Γ Δ E Z hT hΔ hE hZ1 hZ2
    have hT' := hT
    refine h A B Γ Δ E Z (affineIndependent_iff_not_collinear_set.1 hT) hΔ hE ?_ ?_ <;> clear h
    all_goals
      obtain ⟨⟨s, ⟨hs0, hs1⟩, rfl⟩, hΔA, hΔB⟩ := hΔ
      obtain ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hEA, hEΓ⟩ := hE
      obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hZ1
      obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := hZ2
      have hs0' : 0 < s := lt_of_le_of_ne hs0 (fun h => hΔA (by rw [← h]; simp))
      have hs1' : s < 1 := lt_of_le_of_ne hs1 (fun h => hΔB (by rw [h]; simp))
      have ht0' : 0 < t := lt_of_le_of_ne ht0 (fun h => hEA (by rw [← h]; simp))
      have ht1' : t < 1 := lt_of_le_of_ne ht1 (fun h => hEΓ (by rw [h]; simp))
      have hv2 := hv
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hv2
      obtain ⟨h1, h2⟩ := aff3 hT' (1 - v - u * s) (v * t + u - 1)
        (by linear_combination (norm := module) hv2)
      have hu : u * (1 - s * t) = 1 - t := by linear_combination h2 + t * h1
      have hst : 0 < 1 - s * t := by nlinarith
      have hu0' : 0 < u := by nlinarith
      have hu1' : u < 1 := by nlinarith [mul_pos ht0' (sub_pos.2 hs1')]
      have hus : 0 < u * (1 - s) := mul_pos hu0' (sub_pos.2 hs1')
      have hv0' : 0 < v := by nlinarith
      have hv1' : v < 1 := by nlinarith [mul_pos hu0' hs0']
    · have hΓΔ : Γ ≠ AffineMap.lineMap A B s := fun h => by
        have := aff3 hT' s (-1) (by rw [h, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; module)
        norm_num at this
      rw [sbtw_iff_mem_image_Ioo_and_ne]
      exact ⟨⟨u, ⟨hu0', hu1'⟩, rfl⟩, hΓΔ⟩
    · have hBE : B ≠ AffineMap.lineMap A Γ t := fun h => by
        have := aff3 hT' 1 (-t) (by rw [h, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; module)
        norm_num at this
      rw [← hv, sbtw_iff_mem_image_Ioo_and_ne]
      exact ⟨⟨v, ⟨hv0', hv1'⟩, rfl⟩, hBE⟩

theorem c02_equiv : OldestOpen.Listed.r4u08.c02 ↔ OldestOpen.Listed.r4u08.Blind.c02 := Iff.rfl

theorem c04_equiv : OldestOpen.Listed.r4u08.c04 ↔ OldestOpen.Listed.r4u08.Blind.c04 := Iff.rfl

theorem c05_equiv : OldestOpen.Listed.r4u08.c05 ↔ OldestOpen.Listed.r4u08.Blind.c05 := Iff.rfl

theorem c06_equiv : OldestOpen.Listed.r4u08.c06 ↔ OldestOpen.Listed.r4u08.Blind.c06 := by
  simp only [OldestOpen.Listed.r4u08.c06, OldestOpen.Listed.r4u08.Blind.c06, barc, bsang, bstri]
  constructor
  · intro h A B Γ Δ E Z H Θ h1 h2 h3 h4 h5 h6 h7 h8
    rw [arc_comm Θ E]; exact h A B Γ Δ E Z H Θ h1 h2 h3 h4 h5 h6 h7 h8
  · intro h A B Γ Δ E Z H Θ h1 h2 h3 h4 h5 h6 h7 h8
    rw [arc_comm E Θ]; exact h A B Γ Δ E Z H Θ h1 h2 h3 h4 h5 h6 h7 h8

/-- In a triangle right-angled at `A`, with `ΓA` under a quadrant, the hypotenuse `BΓ` exceeds `ΓA`. -/
lemma hyp_gt {A B Γ : Ha.E3} (hT : Ha.Tri A B Γ) (hr : Ha.sang B A Γ = π / 2) (hq : Ha.arc Γ A < π / 2) :
    Ha.arc Γ A < Ha.arc B Γ := by
  obtain ⟨hA, hB, hΓ, hli⟩ := hT
  have h0 : ⟪Ha.tang A B, Ha.tang A Γ⟫ = 0 :=
    InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.2 hr
  rw [tang_inner _ _ _ hA] at h0
  have hc1 : Real.cos (Ha.arc Γ A) = ⟪A, Γ⟫ := by
    unfold Ha.arc; rw [InnerProductGeometry.cos_angle, hΓ, hA, real_inner_comm]; simp
  have hc2 : Real.cos (Ha.arc B Γ) = ⟪B, Γ⟫ := by
    unfold Ha.arc; rw [InnerProductGeometry.cos_angle, hΓ, hB]; simp
  have hpos : 0 < ⟪A, Γ⟫ := by
    rw [← hc1]
    have : 0 ≤ Ha.arc Γ A := InnerProductGeometry.angle_nonneg Γ A
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hq⟩
  have hs := sin_arc_pos (indP_of_li hli)
  rw [sin_arc _ _ hA hB, Real.sqrt_pos] at hs
  have hAB : ⟪A, B⟫ < 1 := by nlinarith
  have hlt : Real.cos (Ha.arc B Γ) < Real.cos (Ha.arc Γ A) := by
    rw [hc1, hc2]; nlinarith
  by_contra hle
  push Not at hle
  exact absurd (Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
    (InnerProductGeometry.angle_le_pi _ _) hle) (not_le.2 hlt)

theorem c08_equiv : OldestOpen.Listed.r4u08.c08 ↔ OldestOpen.Listed.r4u08.Blind.c08 := by
  simp only [OldestOpen.Listed.r4u08.c08, OldestOpen.Listed.r4u08.Blind.c08, barc, bsang, bstri]
  constructor
  · intro h A B Γ Δ E Z h1 h2 h3 h4 h5 h6 h7 h8
    rw [abs_of_pos (sub_pos.2 (hyp_gt h1 h3 h7)), abs_of_pos (sub_pos.2 (hyp_gt h2 h4 h8))]
    exact h A B Γ Δ E Z h1 h2 h3 h4 h5 h6 h7 h8
  · intro h A B Γ Δ E Z h1 h2 h3 h4 h5 h6 h7 h8
    have := h A B Γ Δ E Z h1 h2 h3 h4 h5 h6 h7 h8
    rwa [abs_of_pos (sub_pos.2 (hyp_gt h1 h3 h7)), abs_of_pos (sub_pos.2 (hyp_gt h2 h4 h8))] at this

theorem c09_equiv : OldestOpen.Listed.r4u08.c09 ↔ OldestOpen.Listed.r4u08.Blind.c09 := by
  simp only [OldestOpen.Listed.r4u08.c09, OldestOpen.Listed.r4u08.Blind.c09, barc, bsang, bstri, bbtw, bons]
  have ext : ∀ A B E Γ : Ha.E3, (Ha.sang Γ B E = Ha.sang E B (-A) ↔ Ha.sang A B E + Ha.sang Γ B E = π) := by
    intro A B E Γ
    rw [sang_neg, sang_comm E B A]
    constructor <;> intro h <;> linarith
  constructor
  · intro h A B Γ hT
    obtain ⟨P1, P2, P3, P4⟩ := h A B Γ hT
    refine ⟨fun Δ hΔ => ⟨P1 Δ hΔ, P2 Δ hΔ⟩, ?_⟩
    intro S α β hS hSe hαβ
    rcases lt_or_gt_of_ne (show α ≠ 0 by rintro rfl; simp at hαβ) with hα | hα
    · have hβ : 0 < β := by nlinarith
      have hW : Ha.Within A S Γ := ⟨hT.2.2.1, -α / β, 1 / β, div_pos (by linarith) hβ, one_div_pos.2 hβ, by
        rw [hSe]; match_scalars <;> field_simp <;> ring⟩
      rw [← ext]
      exact ⟨P3 S hS hW, P4 S hS hW⟩
    · have hβ : β < 0 := by nlinarith
      have hW : Ha.Within Γ S A := ⟨hT.1, -β / α, 1 / α, by
        have : 0 < -β / α := div_pos (by linarith) hα
        exact this, one_div_pos.2 hα, by
        rw [hSe]; match_scalars <;> field_simp <;> ring⟩
      obtain ⟨-, -, Q3, Q4⟩ := h Γ B A (tri_swap13 hT)
      have e : Ha.sang A B S + Ha.sang Γ B S = π ↔ Ha.sang Γ B S + Ha.sang A B S = π := by
        constructor <;> intro h <;> linarith
      rw [e, ← ext Γ B S A]
      rw [arc_comm A B, arc_comm A S]
      constructor
      · intro hc; have := Q3 S hS hW hc
        rw [arc_comm Γ B, arc_comm Γ S] at this; exact div_flip this
      · intro hc; apply Q4 S hS hW
        rw [arc_comm Γ B, arc_comm Γ S]; exact div_flip hc
  · intro h A B Γ hT
    obtain ⟨P, Q⟩ := h A B Γ hT
    refine ⟨fun Δ hΔ => (P Δ hΔ).1, fun Δ hΔ => (P Δ hΔ).2, ?_, ?_⟩
    all_goals
      intro E hE hW
      obtain ⟨-, a, b, ha, hb, hΓ⟩ := hW
      have hEe : E = (-a / b) • A + (1 / b) • Γ := by rw [hΓ]; match_scalars <;> field_simp <;> ring
      have hneg : (-a / b) * (1 / b) < 0 := by
        rw [neg_div, neg_mul]; exact neg_neg_of_pos (mul_pos (div_pos ha hb) (one_div_pos.2 hb))
      have := Q E (-a / b) (1 / b) hE hEe hneg
    · intro hc; exact this.1 ((ext A B E Γ).1 hc)
    · intro hc; exact (ext A B E Γ).2 (this.2 hc)

theorem c10_equiv : OldestOpen.Listed.r4u08.c10 ↔ OldestOpen.Listed.r4u08.Blind.c10 := by
  simp only [OldestOpen.Listed.r4u08.c10, OldestOpen.Listed.r4u08.Blind.c10, barc, bsang, bstri, bbtw]
  constructor
  · intro h A B Γ Δ E h1 h2 h3
    rw [arc_comm Δ Γ, mul_comm (Real.sin (Ha.arc A E))]; exact h A B Γ Δ E h1 h2 h3
  · intro h A B Γ Δ E h1 h2 h3
    rw [arc_comm Γ Δ, mul_comm (Real.sin (Ha.arc A Δ))]; exact h A B Γ Δ E h1 h2 h3

theorem c11_equiv : OldestOpen.Listed.r4u08.c11 ↔ OldestOpen.Listed.r4u08.Blind.c11 := by
  simp only [OldestOpen.Listed.r4u08.c11, OldestOpen.Listed.r4u08.Blind.c11, barc, bsang, bstri, bbtw, bons]
  constructor
  · intro h A B Γ Δ E α β hT hE hΔ hΔe hα hβ
    have hW : Ha.Within Γ Δ A := ⟨hT.1, -β / α, 1 / α, div_pos (by linarith) hα, one_div_pos.2 hα, by
      rw [hΔe]; match_scalars <;> field_simp <;> ring⟩
    obtain ⟨M1, M2, M3⟩ := h A B Γ E Δ hT hE hΔ hW
    refine ⟨fun hr ha => (M1 hr ?_).symm, fun hq ha => M2 ?_ hq.symm, fun hq hr => ?_⟩
    · rw [← ha, sang_comm Δ B A]
    · rw [sang_comm A B E, ha]
    · rw [sang_comm E B A, M3 hr hq.symm]
  · intro h A B Γ Δ E hT hΔ hE hW
    obtain ⟨-, a, b, ha, hb, hA⟩ := hW
    have hEe : E = (1 / b) • A + (-a / b) • Γ := by rw [hA]; match_scalars <;> field_simp <;> ring
    obtain ⟨B1, B2, B3⟩ := h A B Γ E Δ (1 / b) (-a / b) hT hΔ hE hEe (one_div_pos.2 hb)
      (by rw [neg_div]; exact neg_neg_of_pos (div_pos ha hb))
    refine ⟨fun hr ha => (B1 hr ?_).symm, fun ha hq => B2 hq.symm ?_, fun hr hq => ?_⟩
    · rw [sang_comm E B A, ha]
    · rw [sang_comm Δ B A, ha]
    · rw [← sang_comm Δ B A, B3 hq.symm hr]

theorem c12_equiv : OldestOpen.Listed.r4u08.c12 ↔ OldestOpen.Listed.r4u08.Blind.c12 := Iff.rfl

theorem c13_equiv : OldestOpen.Listed.r4u08.c13 ↔ OldestOpen.Listed.r4u08.Blind.c13 := Iff.rfl

/-! ### Hyginus, Nipsus -/

lemma norm_par (k p : Ha.E3) (hk : ‖k‖ = 1) (hp : ‖p‖ = 1) :
    ‖p - ⟪k, p⟫ • k‖ = OldestOpen.Listed.r4u08.Blind.parRad k p := by
  rw [show p - ⟪k, p⟫ • k = Ha.tang k p from rfl, norm_tang k p hk hp]
  unfold OldestOpen.Listed.r4u08.Blind.parRad OldestOpen.Listed.r4u08.Blind.ip
  rw [real_inner_comm]

theorem c19_equiv : OldestOpen.Listed.r4u08.c19 ↔ OldestOpen.Listed.r4u08.Blind.c19 := by
  unfold OldestOpen.Listed.r4u08.c19 OldestOpen.Listed.r4u08.Blind.c19
  simp only [bons, OldestOpen.Listed.r4u08.Blind.ip]
  constructor
  · intro h n p q hn hp hq hq0
    rw [← norm_par n p hn hp, ← norm_par n q hn hq]
    have hq0' : ⟪n, q⟫ = 0 := by rw [real_inner_comm]; exact hq0
    have strict : ⟪p, n⟫ ≠ 0 → 2 * π * ‖p - ⟪n, p⟫ • n‖ < 2 * π * ‖q - ⟪n, q⟫ • n‖ := fun hp0 =>
      h n p q hn hp hq hq0' (by rw [real_inner_comm]; exact hp0)
    refine ⟨?_, strict⟩
    by_cases hp0 : ⟪p, n⟫ = 0
    · rw [hq0', real_inner_comm, hp0]
      simp only [zero_smul, sub_zero, hp, hq, le_refl]
    · exact (lt_of_mul_lt_mul_left (strict hp0) (by positivity)).le
  · intro h k p q hk hp hq hq0 hp0
    rw [norm_par k p hk hp, norm_par k q hk hq]
    exact (h k p q hk hp hq (by rw [real_inner_comm]; exact hq0)).2 (by rw [real_inner_comm]; exact hp0)

lemma babove (u w k z : Ha.E3) (h : ℝ) : OldestOpen.Listed.r4u08.Blind.above k u w z h = (Ha.above u w k z h).toReal := by
  unfold OldestOpen.Listed.r4u08.Blind.above Ha.above Ha.alt OldestOpen.Listed.r4u08.Blind.ip
  have e : ∀ t : ℝ, (@inner ℝ _ _ (h • k + √(1 - h ^ 2) • (Real.cos t • u + Real.sin t • w)) z) =
      ⟪z, h • k + √(1 - h ^ 2) • (Real.cos (t + 0) • u + Real.sin (t + 0) • w)⟫ := fun t => by
    rw [add_zero, real_inner_comm]
  simp only [e]

lemma bframe (u w k z : Ha.E3) : Ha.Frame u w k z ↔ (OldestOpen.Listed.r4u08.Blind.Frame k u w ∧ OldestOpen.Listed.r4u08.Blind.Sky k z) := by
  simp only [Ha.Frame, OldestOpen.Listed.r4u08.Blind.Frame, OldestOpen.Listed.r4u08.Blind.Sky, OldestOpen.Listed.r4u08.Blind.OnS, OldestOpen.Listed.r4u08.Blind.ip, real_inner_comm k u, real_inner_comm k w]
  tauto

theorem c22_equiv : OldestOpen.Listed.r4u08.c22 ↔ OldestOpen.Listed.r4u08.Blind.c22 := by
  constructor
  · intro H n e1 e2 u hF hS
    have := H e1 e2 n u ((bframe e1 e2 n u).2 ⟨hF, hS⟩)
    simpa only [babove] using this
  · intro H u w k z hfr
    obtain ⟨h1, h2⟩ := (bframe u w k z).1 hfr
    have := H k u w z h1 h2
    simpa only [babove] using this

theorem c25_equiv : OldestOpen.Listed.r4u08.c25 ↔ OldestOpen.Listed.r4u08.Blind.c25 := by
  constructor
  · intro h F T T₂ M P R h1 h2 h3 h4 hM h5 h6
    subst hM
    exact h T T₂ F P R h2 h1 h3 (by rw [EuclideanGeometry.angle_comm]; exact h4) h5 h6
  · intro h T U S V R h1 h2 h3 h4 h5 h6
    exact h S T U _ V R h2 h1 h3 (by rw [EuclideanGeometry.angle_comm]; exact h4) rfl h5 h6

/-! ### Diophantus -/

theorem c29_equiv : OldestOpen.Listed.r4u08.c29 ↔ OldestOpen.Listed.r4u08.Blind.c29 := by
  constructor
  · intro h x m n hx hm hn hmn
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := h x hx
    have : m ≤ 5 := by omega
    have : n ≤ 5 := by omega
    interval_cases m <;> interval_cases n <;> (try omega) <;>
      simp only [pow_one, Nat.reduceAdd] <;> first | assumption | (rw [mul_comm]; assumption)
  · intro h x hx
    have f := fun m n (h1 : 1 ≤ m) (h2 : 1 ≤ n) (h3 : m + n ≤ 6) => h x m n hx h1 h2 h3
    have e1 := f 1 1 le_rfl le_rfl (by norm_num)
    have e2 := f 1 2 le_rfl (by norm_num) (by norm_num)
    have e3 := f 1 3 le_rfl (by norm_num) (by norm_num)
    have e4 := f 1 4 le_rfl (by norm_num) (by norm_num)
    have e5 := f 1 5 le_rfl (by norm_num) (by norm_num)
    have e6 := f 2 2 (by norm_num) (by norm_num) (by norm_num)
    have e7 := f 2 3 (by norm_num) (by norm_num) (by norm_num)
    have e8 := f 2 4 (by norm_num) (by norm_num) (by norm_num)
    have e9 := f 3 3 (by norm_num) (by norm_num) (by norm_num)
    simp only [pow_one, Nat.reduceAdd] at e1 e2 e3 e4 e5 e6 e7 e8 e9
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩

theorem c30_equiv : OldestOpen.Listed.r4u08.c30 ↔ OldestOpen.Listed.r4u08.Blind.c30 := by
  constructor
  · intro h x hx; rw [one_div]; exact h x hx
  · intro h x hx; have := h x hx; rwa [one_div] at this

theorem c31_equiv : OldestOpen.Listed.r4u08.c31 ↔ OldestOpen.Listed.r4u08.Blind.c31 := by
  constructor
  · intro h x k hx h1 h2; rw [mul_comm]; exact h x hx k h1 h2
  · intro h x hx n h1 h2; rw [mul_comm]; exact h x n hx h1 h2

theorem c32_equiv : OldestOpen.Listed.r4u08.c32 ↔ OldestOpen.Listed.r4u08.Blind.c32 := by
  constructor
  · intro h x m n hx h1 h2 h3; simp only [one_div]; exact h x hx m n h1 h2 h3
  · intro h x hx m n h1 h2 h3; have := h x m n hx h1 h2 h3; simpa only [one_div] using this

theorem c33_equiv : OldestOpen.Listed.r4u08.c33 ↔ OldestOpen.Listed.r4u08.Blind.c33 := by
  constructor
  · intro h x m n hx h1 h2 h3 h4 h5; rw [one_div]; exact h x hx m n h1 h2 h3 h4 h5
  · intro h x hx m n h1 h2 h3 h4 h5; have := h x m n hx h1 h2 h3 h4 h5; rwa [one_div] at this

theorem c34_equiv : OldestOpen.Listed.r4u08.c34 ↔ OldestOpen.Listed.r4u08.Blind.c34 := Iff.rfl

theorem c35_equiv : OldestOpen.Listed.r4u08.c35 ↔ OldestOpen.Listed.r4u08.Blind.c35 := Iff.rfl

theorem c36_equiv : OldestOpen.Listed.r4u08.c36 ↔ OldestOpen.Listed.r4u08.Blind.c36 := by
  constructor
  · intro h N p q G a b hp hq hpq ha hb hs he
    exact h N p q G (by linarith) hp hq hpq ⟨a, b, ha, hb, hs, he⟩
  · rintro h N p q P - hp hq hpq ⟨a, b, ha, hb, hs, he⟩
    exact h N p q P a b hp hq hpq ha hb hs he

theorem c37_equiv : OldestOpen.Listed.r4u08.c37 ↔ OldestOpen.Listed.r4u08.Blind.c37 := by
  constructor
  · intro h N p q D a b hp hq ha hb hD hs he
    exact h N p q D (by linarith) hp hq hD ⟨a, b, ha, hb, hs, he⟩
  · rintro h N p q D - hp hq hD ⟨a, b, ha, hb, hs, he⟩
    exact h N p q D a b hp hq ha hb hD hs he

theorem c38_equiv : OldestOpen.Listed.r4u08.c38 ↔ OldestOpen.Listed.r4u08.Blind.c38 := by
  constructor
  · intro h A B k x hB hBA hx he
    have hk : 0 < k := by by_contra hk; push Not at hk; nlinarith
    exact h A B k hB hBA hk ⟨x, hx, he⟩
  · rintro h A B r hB hBA - ⟨x, hx, he⟩
    exact h A B r x hB hBA hx he

theorem c39_equiv : OldestOpen.Listed.r4u08.c39 ↔ OldestOpen.Listed.r4u08.Blind.c39 := by
  constructor
  · intro h A B k x hB hBA hx hxB he
    have hk : 0 < k := by by_contra hk; push Not at hk; nlinarith
    exact h A B k hB hBA hk ⟨x, hx, hxB, he⟩
  · rintro h A B r hB hBA - ⟨x, hx, hxB, he⟩
    exact h A B r x hB hBA hx hxB he

theorem c40_equiv : OldestOpen.Listed.r4u08.c40 ↔ OldestOpen.Listed.r4u08.Blind.c40 := by
  constructor
  · intro h k x y hk hx hy he; exact h k y x hk hy hx (by linear_combination he)
  · intro h k x y hk hx hy he; exact h k y x hk hy hx (by linear_combination he)

theorem c41_equiv : OldestOpen.Listed.r4u08.c41 ↔ OldestOpen.Listed.r4u08.Blind.c41 := by
  constructor
  · intro h x y z a b c hx hy hz e1 e2 e3
    exact h a b c (by linarith) (by linarith) (by linarith) ⟨x, y, z, hx, hy, hz, e1, e2, e3⟩
  · rintro h a b c - - - ⟨x, y, z, hx, hy, hz, e1, e2, e3⟩
    exact h x y z a b c hx hy hz e1 e2 e3

theorem c42_equiv : OldestOpen.Listed.r4u08.c42 ↔ OldestOpen.Listed.r4u08.Blind.c42 := by
  constructor
  · intro h x₁ x₂ x₃ x₄ a₁ a₂ a₃ a₄ h1 h2 h3 h4 e1 e2 e3 e4
    exact h a₁ a₂ a₃ a₄ (by linarith) (by linarith) (by linarith) (by linarith)
      ⟨x₂, x₃, x₄, x₁, h2, h3, h4, h1, by linarith, by linarith, by linarith, by linarith⟩
  · rintro h a b c d - - - - ⟨x, y, z, w, hx, hy, hz, hw, e1, e2, e3, e4⟩
    exact h w x y z a b c d hw hx hy hz (by linarith) (by linarith) (by linarith) (by linarith)

theorem c46_equiv : OldestOpen.Listed.r4u08.c46 ↔ OldestOpen.Listed.r4u08.Blind.c46 := by
  constructor
  · intro h x y d p hy hyx hd hp
    obtain ⟨q, -, hq⟩ := h d p (by linarith) (by rw [← hp]; nlinarith) ⟨x, y, by linarith, hy, hd, hp⟩
    exact ⟨q, hq⟩
  · rintro h d p hd hp ⟨x, y, hx, hy, hxd, hxp⟩
    obtain ⟨r, hr⟩ := h x y d p hy (by linarith) hxd hxp
    refine ⟨|r|, abs_pos.2 ?_, by rw [sq_abs]; exact hr⟩
    rintro rfl; nlinarith [sq_nonneg d]

theorem c47_equiv : OldestOpen.Listed.r4u08.c47 ↔ OldestOpen.Listed.r4u08.Blind.c47 := Iff.rfl

theorem c48_equiv : OldestOpen.Listed.r4u08.c48 ↔ OldestOpen.Listed.r4u08.Blind.c48 := Iff.rfl

theorem c49_equiv : OldestOpen.Listed.r4u08.c49 ↔ OldestOpen.Listed.r4u08.Blind.c49 := by
  constructor
  · rintro ⟨h1, ⟨x, hx, a, b⟩, e2, e3⟩
    refine ⟨h1, fun y hy hc => ?_, fun y hy hc => ?_, ⟨x, hx, b, a⟩, e2, e3⟩
    · linarith [h1 y hy, hc.1]
    · linarith [h1 y hy, hc.1]
  · rintro ⟨h1, -, -, ⟨x, hx, a, b⟩, e2, e3⟩
    exact ⟨h1, ⟨x, hx, b, a⟩, e2, e3⟩

theorem c50_equiv : OldestOpen.Listed.r4u08.c50 ↔ OldestOpen.Listed.r4u08.Blind.c50 := Iff.rfl

end OldestOpen.Fidelity.r4u08
