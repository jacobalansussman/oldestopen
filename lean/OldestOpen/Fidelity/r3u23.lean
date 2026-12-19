import OldestOpen.Listed.r3u23a
import OldestOpen.Listed.r3u23b
import OldestOpen.Fidelity.r3u23Blind

/-!
# Unit r3u23: equivalence of the main and the blind statements

For each record whose two statements say the same thing and whose conversion was carried out, the theorem
`<name>_equiv : OldestOpen.Listed.r3u23.<name> ↔ OldestOpen.Listed.r3u23.Blind.<name>`. Every proof rewrites one
statement into the other; none uses the truth of either side. The records that differ, and the ones left unproved,
are listed in `work/list/lean-out/r3u23-fidelity.json`.
-/

namespace OldestOpen.Listed.r3u23.Fidelity

open EuclideanGeometry OldestOpen.Euclid Real

/-! ## c05 -/

theorem c05_equiv : OldestOpen.Listed.r3u23.c05 ↔ OldestOpen.Listed.r3u23.Blind.c05 := Iff.rfl

/-! ## c06 -/

lemma mem_line_pair (P O d : Pt) : O ∈ line[ℝ, P, P + d] ↔ ∃ t : ℝ, P + t • d = O := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine exists_congr fun t => ?_
  rw [AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, vadd_eq_add, add_sub_cancel_left]
  rw [add_comm]

theorem c06_equiv : OldestOpen.Listed.r3u23.c06 ↔ OldestOpen.Listed.r3u23.Blind.c06 := by
  unfold OldestOpen.Listed.r3u23.c06 OldestOpen.Listed.r3u23.Blind.c06 OldestOpen.Listed.r3u23.Ha.refl
  constructor
  · intro h O X v r hr hv hX hs
    simp only
    intro t ht
    have hXO : X ≠ O := by
      intro e; rw [e, dist_self] at hX; linarith
    have hw : ∀ t : ℝ, v ≠ t • (X - O) := by
      intro s e
      have hs0 : s ≠ 0 := by rintro rfl; exact hv (by simpa using e)
      exact hs s⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ hs0, one_smul])
    apply h O X v hXO hw
    rw [mem_line_pair]
    exact ⟨t, by rw [← real_inner_self_eq_norm_sq]; exact ht⟩
  · intro h O P w hPO hw hO
    have hw0 : w ≠ 0 := by
      intro e; exact hw 0 (by rw [e, zero_smul])
    have hs : ∀ s : ℝ, P - O ≠ s • w := by
      intro s e
      have hs0 : s ≠ 0 := by
        rintro rfl; exact hPO (sub_eq_zero.1 (by simpa using e))
      exact hw s⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ hs0, one_smul])
    rw [mem_line_pair] at hO
    obtain ⟨t, ht⟩ := hO
    have := h O P w (dist P O) (dist_pos.2 hPO) hw0 rfl hs
    simp only at this
    exact this t (by rw [real_inner_self_eq_norm_sq]; exact ht)

/-! ## c13 -/

lemma cont_iff (a b : ℝ) (n : ℕ) :
    (∃ x : ℕ → ℝ, OldestOpen.Listed.r3u23.Ha.Cont a b n x) ↔
      ∃ z : Fin (n + 2) → ℝ, (∀ i, 0 < z i) ∧ z 0 = a ∧ z (Fin.last (n + 1)) = b ∧
        ∀ i : Fin (n + 1), z i.succ / z i.castSucc = z 1 / z 0 := by
  constructor
  · rintro ⟨x, h0, hn, hpos, hr⟩
    have key : ∀ i, i ≤ n → x (i + 1) / x i = x 1 / x 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have e := hr k (by omega)
        have h1 := hpos k; have h2 := hpos (k + 1); have h3 := hpos (k + 2)
        rw [← ih (by omega), div_eq_div_iff h2.ne' h1.ne']
        rw [div_eq_div_iff h2.ne' h3.ne'] at e
        linarith
    refine ⟨fun i => x i.val, fun i => hpos _, ?_, ?_, ?_⟩
    · simpa using h0
    · simpa using hn
    · intro i
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_one, Fin.val_zero]
      exact key i.val (by omega)
  · rintro ⟨z, hpos, h0, hn, hr⟩
    refine ⟨fun i => if h : i < n + 2 then z ⟨i, h⟩ else 1, ?_, ?_, ?_, ?_⟩
    · simpa using h0
    · simp only [show n + 1 < n + 2 by omega, dite_true]
      rw [← hn]; rfl
    · intro i
      by_cases h : i < n + 2
      · simp only [h, dite_true]; exact hpos _
      · simp only [h, dite_false]; exact one_pos
    · intro i hi
      simp only [show i < n + 2 by omega, show i + 1 < n + 2 by omega, show i + 2 < n + 2 by omega, dite_true]
      have e1 := hr ⟨i, by omega⟩
      have e2 := hr ⟨i + 1, by omega⟩
      simp only [Fin.succ_mk, Fin.castSucc_mk] at e1 e2
      rw [← e2] at e1
      have p0 := hpos ⟨i, by omega⟩; have p1 := hpos ⟨i + 1, by omega⟩; have p2 := hpos ⟨i + 1 + 1, by omega⟩
      rw [div_eq_div_iff p0.ne' p1.ne'] at e1
      rw [div_eq_div_iff p1.ne' p2.ne']
      linarith

theorem c13_equiv : OldestOpen.Listed.r3u23.c13 ↔ OldestOpen.Listed.r3u23.Blind.c13 := by
  unfold OldestOpen.Listed.r3u23.c13 OldestOpen.Listed.r3u23.Blind.c13 OldestOpen.Listed.r3u23.Blind.CommSq
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x y hx hy hc n hn => (cont_iff x y n).1 (h2 x y hx hy hc n hn),
      fun x y hx hy n hn => (cont_iff x y n).1 (h1 x y hx hy n hn)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x y hx hy n hn => (cont_iff x y n).2 (h2 x y hx hy n hn),
      fun x y hx hy hc n hn => (cont_iff x y n).2 (h1 x y hx hy hc n hn)⟩

/-! ## c14 -/

lemma commSq_symm {x y : ℝ} (hx : 0 < x) (h : ∃ q : ℚ, x ^ 2 = q * y ^ 2) : ∃ q : ℚ, y ^ 2 = q * x ^ 2 := by
  obtain ⟨q, hq⟩ := h
  have hq0 : (q : ℝ) ≠ 0 := by
    intro e; rw [e, zero_mul] at hq; have := pow_pos hx 2; linarith
  refine ⟨q⁻¹, ?_⟩
  rw [hq, Rat.cast_inv, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]

lemma commLen_symm {x y : ℝ} (hx : 0 < x) (h : ∃ q : ℚ, x = q * y) : ∃ q : ℚ, y = q * x := by
  obtain ⟨q, hq⟩ := h
  have hq0 : (q : ℝ) ≠ 0 := by
    intro e; rw [e, zero_mul] at hq; linarith
  refine ⟨q⁻¹, ?_⟩
  rw [hq, Rat.cast_inv, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]

theorem c14_equiv : OldestOpen.Listed.r3u23.c14 ↔ OldestOpen.Listed.r3u23.Blind.c14 := by
  unfold OldestOpen.Listed.r3u23.c14 OldestOpen.Listed.r3u23.Blind.c14 OldestOpen.Listed.r3u23.Blind.RatLine
    OldestOpen.Listed.r3u23.Blind.CommSq OldestOpen.Listed.r3u23.Blind.CommLen
    OldestOpen.Listed.r3u23.Ha.RatL OldestOpen.Listed.r3u23.Ha.CSqOnly
  constructor
  · intro h ρ hρ n x hpos hrat hch i
    obtain ⟨hlt, hsq, hlen⟩ := hch i
    set a := x i.castSucc
    set b := x i.succ
    have ha := hpos i.castSucc; have hb := hpos i.succ
    -- a third line `c = b / √2`, rational and commensurable with `b` in square only
    have hs2 : (0 : ℝ) < √2 := by positivity
    have hss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    set c := b / √2
    have hc : 0 < c := by positivity
    have hcb : c < b := by
      rw [div_lt_iff₀ hs2]; nlinarith [Real.one_lt_sqrt_two]
    have hc2 : c ^ 2 = b ^ 2 / 2 := by
      simp only [c, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    obtain ⟨qb, hqb⟩ := hrat i.succ
    have hratc : 0 < c ∧ ∃ q : ℚ, c ^ 2 = q * ρ ^ 2 :=
      ⟨hc, ⟨qb / 2, by rw [hc2, hqb]; push_cast; ring⟩⟩
    have hbc : (∃ q : ℚ, b ^ 2 = q * c ^ 2) ∧ ¬ ∃ q : ℚ, b = q * c := by
      refine ⟨⟨2, by rw [hc2]; push_cast; ring⟩, ?_⟩
      rintro ⟨q, hq⟩
      have hq' : (q : ℝ) = √2 := by
        have e : (q : ℝ) * c * √2 = (q : ℝ) * b := by
          simp only [c]; rw [mul_assoc, div_mul_cancel₀ b hs2.ne']
        rw [← hq] at e
        exact mul_right_cancel₀ hb.ne' (by linarith)
      exact irrational_sqrt_two ⟨q, hq'⟩
    have hab : (∃ q : ℚ, a ^ 2 = q * b ^ 2) ∧ ¬ ∃ q : ℚ, a = q * b :=
      ⟨commSq_symm hb hsq, fun e => hlen (commLen_symm ha e)⟩
    have := (h ρ a b c hρ ⟨ha, hrat _⟩ ⟨hb, hrat _⟩ hratc hlt hcb hab hbc).1
    exact fun e => this ⟨by linarith, e⟩
  · intro h ρ a b c hρ ha hb hc hba hcb hab hbc
    have H := h ρ hρ 2 ![a, b, c]
      (by intro i; fin_cases i <;> simp [ha.1, hb.1, hc.1])
      (by intro i; fin_cases i <;> simp [ha.2, hb.2, hc.2])
      (by
        intro i; fin_cases i
        · refine ⟨by simpa using hba, ?_, ?_⟩
          · simpa using commSq_symm ha.1 hab.1
          · simpa using fun e => hab.2 (commLen_symm hb.1 e)
        · refine ⟨by simpa using hcb, ?_, ?_⟩
          · simpa using commSq_symm hb.1 hbc.1
          · simpa using fun e => hbc.2 (commLen_symm hc.1 e))
    exact ⟨fun e => by simpa using H 0 e.2, fun e => by simpa using H 1 e.2⟩

/-! ## c31 -/

lemma ratio_iff {A B X : Pt} {γ δ : ℝ} (hAB : A ≠ B) (hγ : 0 < γ) (hδ : 0 < δ) :
    dist X A / dist X B = γ / δ ↔ dist X A * δ = dist X B * γ := by
  by_cases hXB : dist X B = 0
  · have hXB' : X = B := dist_eq_zero.1 hXB
    rw [hXB, div_zero, zero_mul]
    constructor
    · intro e; have := div_pos hγ hδ; linarith
    · intro e
      rcases mul_eq_zero.1 e with e | e
      · exact absurd (hXB'.symm.trans (dist_eq_zero.1 e)) (Ne.symm hAB)
      · linarith
  · rw [div_eq_div_iff hXB hδ.ne', mul_comm γ]

theorem c31_equiv : OldestOpen.Listed.r3u23.c31 ↔ OldestOpen.Listed.r3u23.Blind.c31 := by
  unfold OldestOpen.Listed.r3u23.c31 OldestOpen.Listed.r3u23.Blind.c31
  constructor
  · intro h A B γ δ hAB hγ hδ hne O r hr hcirc X hX
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine h B A δ γ (Ne.symm hAB) hγ hlt O r hr (fun P hP => ?_) X ?_
      · rw [ratio_iff (Ne.symm hAB) hδ hγ]; linarith [hcirc P hP]
      · rw [ratio_iff (Ne.symm hAB) hδ hγ]; linarith
    · refine h A B γ δ hAB hδ hlt O r hr (fun P hP => ?_) X ?_
      · rw [ratio_iff hAB hγ hδ]; exact hcirc P hP
      · rw [ratio_iff hAB hγ hδ]; exact hX
  · intro h A B γ δ hAB hδ hlt O ρ hρ hcirc P hP
    have hγ : 0 < γ := hδ.trans hlt
    refine h A B γ δ hAB hγ hδ hlt.ne' O ρ hρ (fun X hX => ?_) P ?_
    · exact (ratio_iff hAB hγ hδ).1 (hcirc X hX)
    · exact (ratio_iff hAB hγ hδ).1 hP

/-! ## c35 -/

/-- The blind datum as a main datum (the two inductive types have the same constructors). -/
def toMain : OldestOpen.Listed.r3u23.Blind.Datum → OldestOpen.Listed.r3u23.Hb.Given
  | .point p => .pt p
  | .line p q => .ln p q
  | .circle c q => .circ c q

def toBlind : OldestOpen.Listed.r3u23.Hb.Given → OldestOpen.Listed.r3u23.Blind.Datum
  | .pt p => .point p
  | .ln p q => .line p q
  | .circ c q => .circle c q

lemma toMain_ok (d) : (toMain d).ok ↔ d.ok := by cases d <;> rfl
lemma toMain_pts (d) : (toMain d).pts = d.pts := by cases d <;> rfl
lemma toMain_fits (O r d) : (toMain d).fits O r ↔ d.fits O r := by cases d <;> rfl
lemma toBlind_ok (g) : (toBlind g).ok ↔ g.ok := by cases g <;> rfl
lemma toBlind_pts (g) : (toBlind g).pts = g.pts := by cases g <;> rfl
lemma toBlind_fits (O r g) : (toBlind g).fits O r ↔ g.fits O r := by cases g <;> rfl

lemma card_sym2 :
    Fintype.card (Sym OldestOpen.Listed.r3u23.Hb.Kind 2) = Fintype.card (Sym (Fin 3) 2) :=
  Fintype.card_congr (Sym.equivCongr (Fintype.equivFinOfCardEq (by decide)))

theorem c35_equiv : OldestOpen.Listed.r3u23.c35 ↔ OldestOpen.Listed.r3u23.Blind.c35 := by
  unfold OldestOpen.Listed.r3u23.c35 OldestOpen.Listed.r3u23.Blind.c35
  rw [card_sym2]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · intro d P Q hok hPQ
    simp only
    rintro ⟨O, hO⟩
    obtain ⟨O', hc, h1, h2⟩ := h (toMain (d 0)) (toMain (d 1)) P Q ((toMain_ok _).2 (hok 0))
      ((toMain_ok _).2 (hok 1)) hPQ ⟨O, (toMain_fits _ _ _).2 (hO 0), (toMain_fits _ _ _).2 (hO 1)⟩
    refine ⟨O', hc.mono ?_, ?_⟩
    · rw [toMain_pts, toMain_pts]
      rintro x ((hx | hx) | hx)
      · exact Or.inl (Set.mem_iUnion.2 ⟨0, hx⟩)
      · exact Or.inl (Set.mem_iUnion.2 ⟨1, hx⟩)
      · exact Or.inr hx
    · intro i; fin_cases i
      · exact (toMain_fits _ _ _).1 h1
      · exact (toMain_fits _ _ _).1 h2
  · intro g₁ g₂ u v h1 h2 huv ⟨O, f1, f2⟩
    have H := h ![toBlind g₁, toBlind g₂] u v
      (by intro i; fin_cases i
          · exact (toBlind_ok _).2 h1
          · exact (toBlind_ok _).2 h2) huv
    simp only at H
    obtain ⟨O', hc, hf⟩ := H ⟨O, by
      intro i; fin_cases i
      · exact (toBlind_fits _ _ _).2 f1
      · exact (toBlind_fits _ _ _).2 f2⟩
    refine ⟨O', hc.mono ?_, (toBlind_fits _ _ _).1 (hf 0), (toBlind_fits _ _ _).1 (hf 1)⟩
    rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      fin_cases i
      · exact Or.inl (Or.inl (by simpa [toBlind_pts] using hi))
      · exact Or.inl (Or.inr (by simpa [toBlind_pts] using hi))
    · exact Or.inr hx

/-! ## c46 -/

lemma rev {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : a / b = b / c ↔ c / b = b / a := by
  rw [div_eq_div_iff hb hc, div_eq_div_iff hb ha]
  constructor <;> intro h <;> linarith

theorem c46_equiv : OldestOpen.Listed.r3u23.c46 ↔ OldestOpen.Listed.r3u23.Blind.c46 := by
  unfold OldestOpen.Listed.r3u23.c46 OldestOpen.Listed.r3u23.Blind.c46
  refine forall_congr' fun A => forall_congr' fun B => forall_congr' fun Γ => forall_congr' fun Θ =>
    forall_congr' fun Δ => forall_congr' fun E => ?_
  refine imp_congr_right fun hAB => imp_congr_right fun hAΓ => imp_congr_right fun _ =>
    imp_congr Iff.rfl ?_
  refine imp_congr_right fun hΔ => imp_congr_right fun hE => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have h1 : dist A Γ ≠ 0 := dist_ne_zero.2 hAΓ
  have h2 : dist B Δ ≠ 0 := dist_ne_zero.2 hΔ.ne_right
  have h3 : dist Γ E ≠ 0 := dist_ne_zero.2 hE.ne_right
  have h4 : dist A B ≠ 0 := dist_ne_zero.2 hAB
  rw [rev h1 h2 h3, rev h2 h3 h4, dist_comm B A]
  exact and_comm

/-! ## c02, c03, c18 - c29, c38, c39: the main statements were rewritten to the faithful form; the two agree term for
term once the helper definitions are unfolded. -/

theorem c02_equiv : OldestOpen.Listed.r3u23.c02 ↔ OldestOpen.Listed.r3u23.Blind.c02 := Iff.rfl
theorem c03_equiv : OldestOpen.Listed.r3u23.c03 ↔ OldestOpen.Listed.r3u23.Blind.c03 := Iff.rfl
theorem c18_equiv : OldestOpen.Listed.r3u23.c18 ↔ OldestOpen.Listed.r3u23.Blind.c18 := Iff.rfl
theorem c19_equiv : OldestOpen.Listed.r3u23.c19 ↔ OldestOpen.Listed.r3u23.Blind.c19 := Iff.rfl
theorem c20_equiv : OldestOpen.Listed.r3u23.c20 ↔ OldestOpen.Listed.r3u23.Blind.c20 := Iff.rfl
theorem c21_equiv : OldestOpen.Listed.r3u23.c21 ↔ OldestOpen.Listed.r3u23.Blind.c21 := Iff.rfl
theorem c22_equiv : OldestOpen.Listed.r3u23.c22 ↔ OldestOpen.Listed.r3u23.Blind.c22 := Iff.rfl
theorem c23_equiv : OldestOpen.Listed.r3u23.c23 ↔ OldestOpen.Listed.r3u23.Blind.c23 := Iff.rfl
theorem c24_equiv : OldestOpen.Listed.r3u23.c24 ↔ OldestOpen.Listed.r3u23.Blind.c24 := Iff.rfl
theorem c25_equiv : OldestOpen.Listed.r3u23.c25 ↔ OldestOpen.Listed.r3u23.Blind.c25 := Iff.rfl
theorem c26_equiv : OldestOpen.Listed.r3u23.c26 ↔ OldestOpen.Listed.r3u23.Blind.c26 := Iff.rfl
theorem c27_equiv : OldestOpen.Listed.r3u23.c27 ↔ OldestOpen.Listed.r3u23.Blind.c27 := Iff.rfl
theorem c28_equiv : OldestOpen.Listed.r3u23.c28 ↔ OldestOpen.Listed.r3u23.Blind.c28 := Iff.rfl
theorem c29_equiv : OldestOpen.Listed.r3u23.c29 ↔ OldestOpen.Listed.r3u23.Blind.c29 := Iff.rfl
theorem c38_equiv : OldestOpen.Listed.r3u23.c38 ↔ OldestOpen.Listed.r3u23.Blind.c38 := Iff.rfl
theorem c39_equiv : OldestOpen.Listed.r3u23.c39 ↔ OldestOpen.Listed.r3u23.Blind.c39 := Iff.rfl

/-! ## c12 -/

theorem c12_equiv : OldestOpen.Listed.r3u23.c12 ↔ OldestOpen.Listed.r3u23.Blind.c12 := by
  unfold OldestOpen.Listed.r3u23.c12 OldestOpen.Listed.r3u23.Blind.c12 OldestOpen.Listed.r3u23.Ha.RatL
    OldestOpen.Listed.r3u23.Ha.CSqOnly OldestOpen.Listed.r3u23.Blind.RatLine OldestOpen.Listed.r3u23.Blind.CommSq
    OldestOpen.Listed.r3u23.Blind.CommLen
  constructor
  · intro h ρ hρ n hn x hx hr hc hs
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact h ρ n x hρ hn (fun i => ⟨hx i, hr i⟩) hc
      ⟨Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty, hs⟩
  · intro h ρ n a hρ hn ha hc hs
    exact h ρ hρ n hn a (fun i => (ha i).1) (fun i => (ha i).2) hc hs.2

end OldestOpen.Listed.r3u23.Fidelity
