import OldestOpen.Listed.r3u17a
import OldestOpen.Listed.r3u17b
import OldestOpen.Fidelity.r3u17Blind

/-!
# r3u17: main statements against the blind ones

Each `<name>_equiv` turns one statement into the other. Records whose two statements differ in
content, or whose equivalence is not proved, have no theorem here (see
`lean-out/r3u17-fidelity.json`).
-/

namespace OldestOpen.Listed.r3u17

open OldestOpen.Euclid EuclideanGeometry Real

namespace Fid

/-- One subtraction step keeps the gcd. -/
lemma gcd_step {p q : ℕ × ℕ} (h : Blind.subStep p q) : Nat.gcd q.1 q.2 = Nat.gcd p.1 p.2 := by
  rcases h with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
  · exact Nat.gcd_sub_self_right hl.le
  · simp only
    rw [Nat.gcd_comm, Nat.gcd_sub_self_right hl.le, Nat.gcd_comm]

lemma gcd_reach {p q : ℕ × ℕ} (h : Relation.ReflTransGen Blind.subStep p q) :
    Nat.gcd q.1 q.2 = Nat.gcd p.1 p.2 := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact (gcd_step hs).trans ih

lemma reach_gcd : ∀ n a b : ℕ, a + b ≤ n → 0 < a → 0 < b →
    Relation.ReflTransGen Blind.subStep (a, b) (Nat.gcd a b, Nat.gcd a b) := by
  intro n
  induction n with
  | zero => intro a b h ha _; omega
  | succ n ih =>
    intro a b hab ha hb
    rcases lt_trichotomy a b with hl | he | hl
    · have := ih a (b - a) (by omega) ha (by omega)
      rw [Nat.gcd_sub_self_right hl.le] at this
      exact Relation.ReflTransGen.head (Or.inl ⟨hl, rfl⟩) this
    · subst he; rw [Nat.gcd_self]
    · have := ih (a - b) b (by omega) (by omega) hb
      rw [Nat.gcd_comm, Nat.gcd_sub_self_right hl.le, Nat.gcd_comm] at this
      exact Relation.ReflTransGen.head (Or.inr ⟨hl, rfl⟩) this

/-- The equal numbers reached by mutual subtraction are exactly `mutSub a b`. -/
lemma reach_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (g : ℕ) :
    Relation.ReflTransGen Blind.subStep (a, b) (g, g) ↔ g = Ha.mutSub a b := by
  rw [Ha.mutSub_eq]
  constructor
  · intro h; have := gcd_reach h; simpa using this
  · rintro rfl; exact reach_gcd _ a b le_rfl ha hb

lemma prod100 (n : ℕ) : (∏ _i : Fin n, (100 : ℕ)) = 100 ^ n := by simp

lemma prod10 (n : ℕ) : (∏ _i : Fin n, (10 : ℕ)) = 10 ^ n := by simp

lemma circ_iff {O u v : Blind.E3} {r : ℝ} (hr : 0 ≤ r) (p : Blind.E3) :
    p ∈ Blind.circ O u v r ↔ ∃ x y : ℝ, x ^ 2 + y ^ 2 = r ^ 2 ∧ p = O + x • u + y • v := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨r * cos θ, r * sin θ, by rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one], rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩
    let z : ℂ := ⟨x, y⟩
    have h1 : ‖z‖ ^ 2 = r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [z]; nlinarith
    have hz : ‖z‖ = r := by rw [← Real.sqrt_sq (norm_nonneg z), h1, Real.sqrt_sq hr]
    have hc : r * cos (Complex.arg z) = x := by rw [← hz, Complex.norm_mul_cos_arg]
    have hs : r * sin (Complex.arg z) = y := by rw [← hz, Complex.norm_mul_sin_arg]
    exact ⟨Complex.arg z, by rw [hc, hs]⟩

lemma surf_eq (A c e₁ e₂ : Blind.E3) {r : ℝ} (hr : 0 ≤ r) :
    Hb.surf A c e₁ e₂ r = Blind.conicSurf A c e₁ e₂ r := by
  ext X; constructor
  · rintro ⟨x, y, t, hxy, rfl⟩; exact ⟨c + x • e₁ + y • e₂, (circ_iff hr _).2 ⟨x, y, hxy, rfl⟩, t, rfl⟩
  · rintro ⟨P, hP, l, rfl⟩
    obtain ⟨x, y, hxy, rfl⟩ := (circ_iff hr _).1 hP
    exact ⟨x, y, l, hxy, rfl⟩

lemma inside_eq (A c e₁ e₂ : Blind.E3) (r : ℝ) :
    Hb.inside A c e₁ e₂ r = Blind.inside A c e₁ e₂ r := by
  ext X; constructor
  · rintro ⟨x, y, t, h, ht, rfl⟩; exact ⟨x, y, h, t, ht, rfl⟩
  · rintro ⟨x, y, h, t, ht, rfl⟩; exact ⟨x, y, t, h, ht, rfl⟩

lemma outside_eq (A c e₁ e₂ : Blind.E3) {r : ℝ} (hr : 0 ≤ r) :
    Hb.outside A c e₁ e₂ r = Blind.outside A c e₁ e₂ r := by
  unfold Hb.outside Blind.outside; rw [surf_eq A c e₁ e₂ hr, inside_eq]

lemma cd_iff (A c e₁ e₂ : Blind.E3) (r : ℝ) : Hb.ConeData A c e₁ e₂ r ↔ Blind.ConeData A c e₁ e₂ r :=
  ⟨fun ⟨a, b, c, d, e⟩ => ⟨b, c, d, a, e⟩, fun ⟨b, c, d, a, e⟩ => ⟨a, b, c, d, e⟩⟩

end Fid

theorem c01_equiv : c01 ↔ Blind.c01 := Iff.rfl

theorem c02_equiv : c02 ↔ Blind.c02 := Iff.rfl

theorem c03_equiv : c03 ↔ Blind.c03 := by
  constructor
  · intro H a b k ha hb hk
    exact ⟨(H a b (a + k) b ha hb (by omega) hb).1 (by omega),
      (H a b a (b + k) ha hb ha (by omega)).2 (by omega)⟩
  · intro H a b a' b' ha hb _ _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := (H a b (a' - a) ha hb (by omega)).1
      rwa [show a + (a' - a) = a' by omega] at this
    · have := (H a b (b' - b) ha hb (by omega)).2
      rwa [show b + (b' - b) = b' by omega] at this

theorem c04_equiv : c04 ↔ Blind.c04 := by
  constructor
  · intro H a b k ha hb hk; exact H k (by simpa using hk) a b ha hb
  · intro H n hn a b ha hb; exact H a b n ha hb (by simpa using hn)

theorem c05_equiv : c05 ↔ Blind.c05 :=
  ⟨fun H a b k ha hb hk => H k a b hk ha hb, fun H n a b hn ha hb => H a b n ha hb hn⟩

theorem c06_equiv : c06 ↔ Blind.c06 := by
  constructor
  · intro H a b ha hb
    exact ⟨⟨_, (Fid.reach_iff ha hb _).2 rfl⟩,
      fun g hg => by rw [(Fid.reach_iff ha hb g).1 hg]; exact H a b ha hb⟩
  · intro H a b ha hb
    exact (H a b ha hb).2 _ ((Fid.reach_iff ha hb _).2 rfl)

theorem c07_equiv : c07 ↔ Blind.c07 := by
  constructor
  · intro H a b k ha hb hk h1 h2; exact H.2 a b k ha hb (by omega) h1 h2
  · intro H
    refine ⟨fun a b ha hb h1 h2 => H a b 2 ha hb le_rfl h1 h2, fun a b k ha hb hk h1 h2 => ?_⟩
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      simp
    · exact H a b k ha hb hk2 h1 h2

theorem c08_equiv : c08 ↔ Blind.c08 := by
  constructor
  · intro H a b ha hb g hg
    rw [(Fid.reach_iff ha hb g).1 hg]; exact H a b ha hb
  · intro H a b ha hb
    exact H a b ha hb _ ((Fid.reach_iff ha hb _).2 rfl)

theorem c09_equiv : c09 ↔ Blind.c09 := by
  constructor
  · rintro ⟨H1, H2⟩
    exact ⟨H1, fun a b k ha hb hk1 hk2 => H2 k (Finset.mem_Icc.2 ⟨hk1, hk2⟩) a b ha hb⟩
  · rintro ⟨H1, H2⟩
    exact ⟨H1, fun k hk a b ha hb => H2 a b k ha hb (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2⟩

theorem c10_equiv : c10 ↔ Blind.c10 := by
  constructor
  · rintro ⟨H1, H2⟩
    refine ⟨H1, fun a b c d ha hb hc hd => ?_⟩
    rcases eq_or_ne b d with rfl | hbd
    · rw [H1 a c b ha hc hb]
      have : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
      push_cast; field_simp
    · exact H2 a b c d ha hb hc hd hbd
  · rintro ⟨H1, H2⟩
    exact ⟨H1, fun a b c d ha hb hc hd _ => H2 a b c d ha hb hc hd⟩

theorem c11_equiv : c11 ↔ Blind.c11 := Iff.rfl

theorem c12_equiv : c12 ↔ Blind.c12 := by
  constructor
  · rintro ⟨H1, H2⟩
    exact ⟨fun a b k ha hb hk1 hk2 => H1 k (Finset.mem_Icc.2 ⟨hk1, hk2⟩) a b ha hb, H2⟩
  · rintro ⟨H1, H2⟩
    exact ⟨fun k hk a b ha hb => H1 a b k ha hb (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2, H2⟩

theorem c21_equiv : c21 ↔ Blind.c21 := Iff.rfl

theorem c23_equiv : c23 ↔ Blind.c23 := by
  constructor
  · intro H n M hn hM hdiv
    have H' := H n M hn hM hdiv
    dsimp only
    generalize (∑ k ∈ Finset.Icc 1 n, M / k) = d at H' ⊢
    generalize (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k) = S at H' ⊢
    have e : ((240 * M : ℕ) : ℚ) = 240 * (M : ℚ) := by push_cast; ring
    rw [e]
    have h := (H' (240 * (M : ℚ) / d)).2 rfl
    have hd : (d : ℚ) ≠ 0 := by
      intro h0; rw [h0, div_zero, zero_mul] at h; norm_num at h
    refine ⟨?_, h⟩
    rw [div_mul_eq_mul_div, div_eq_iff hd] at h
    linear_combination (-1 / 240 : ℚ) * h
  · intro H n M hn hM hdiv L
    have H' := H n M hn hM hdiv
    dsimp only at H'
    generalize (∑ k ∈ Finset.Icc 1 n, M / k) = d at H' ⊢
    generalize (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k) = S at H' ⊢
    have e : ((240 * M : ℕ) : ℚ) = 240 * (M : ℚ) := by push_cast; ring
    rw [e] at H'
    obtain ⟨-, h2⟩ := H'
    have hS : S ≠ 0 := by intro h0; rw [h0, mul_zero] at h2; norm_num at h2
    constructor
    · intro h; rw [← h2] at h; exact mul_right_cancel₀ hS h
    · rintro rfl; exact h2

theorem c25_equiv : c25 ↔ Blind.c25 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [div_eq_iff (by norm_num)] at h3
    exact ⟨by exact_mod_cast h3.trans (mul_comm _ _), by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by exact_mod_cast h2, by exact_mod_cast h3, ?_⟩
    rw [div_eq_iff (by norm_num)]
    have := congrArg (Nat.cast (R := ℚ)) h1
    push_cast at this
    linarith

theorem c26_equiv : c26 ↔ Blind.c26 := by
  constructor
  · intro H A B E a hAB hE ha P hP
    obtain ⟨D, hD, hPD⟩ := hP
    have hDE : D ≠ E := fun h => hE (h ▸ hD)
    have hd : 0 < dist D E := dist_pos.2 hDE
    have htp : 0 < a / dist D E := div_pos ha hd
    have hsb : Sbtw ℝ E D P := by
      refine ⟨⟨(1 + a / dist D E)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩, hDE, ?_⟩
      · rw [AffineMap.lineMap_apply, hPD, vsub_eq_sub, vadd_eq_add,
          show D + (a / dist D E) • (D - E) - E = (1 + a / dist D E) • (D - E) by module, smul_smul,
          inv_mul_cancel₀ (by positivity), one_smul, sub_add_cancel]
      · intro h
        have h2 : (a / dist D E) • (D - E) = 0 := by
          calc (a / dist D E) • (D - E) = (D + (a / dist D E) • (D - E)) - D := by abel
            _ = 0 := by rw [← h.trans hPD, sub_self]
        rcases smul_eq_zero.1 h2 with h3 | h3
        · linarith
        · exact hDE (sub_eq_zero.1 h3)
    exact ⟨D, hD, hsb, H E A B a hAB hE ha P ⟨D, hD, hPD⟩ D hD hsb.wbtw.mem_affineSpan⟩
  · intro H E A B k hAB hE hk C hC Q hQ hQC
    obtain ⟨D, hD, hsb, hDC⟩ := H A B E k hAB hE hk C hC
    suffices Q = D by rw [this]; exact hDC
    by_contra hne
    have hDl : D ∈ line[ℝ, E, C] := hsb.wbtw.mem_affineSpan
    have hcol : Collinear ℝ ({Q, D, E, C} : Set Pt) := by
      rw [collinear_insert_iff_of_mem_affineSpan, collinear_insert_iff_of_mem_affineSpan]
      all_goals first
        | exact collinear_pair ℝ E C
        | exact hDl
        | exact affineSpan_mono ℝ (Set.subset_insert _ _) hQC
    have hEm : E ∈ line[ℝ, Q, D] := hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
    exact hE (affineSpan_pair_le_of_mem_of_mem hQ hD hEm)

theorem c34_equiv : c34 ↔ Blind.c34 := Iff.rfl

theorem c38_equiv : c38 ↔ Blind.c38 := by
  constructor
  · intro H n h hb hdvd
    obtain ⟨K, hK⟩ := hdvd
    have := H n h hb K hK
    rw [Fid.prod100] at this
    refine ⟨this.1, ?_⟩
    rw [hK, Nat.mul_div_cancel_left _ (by norm_num)]
    exact this.2.1
  · intro H n b hb K hK
    obtain ⟨h1, h2⟩ := H n b hb ⟨K, hK⟩
    rw [hK, Nat.mul_div_cancel_left _ (by norm_num)] at h2
    rw [Fid.prod100]
    have h3 : (∏ i, 100 * b i) = 10000 ^ K * ∏ i, b i := by rw [h1, h2]
    exact ⟨h1, h2, h3, fun he hk => by rw [h3, he, hk, mul_comm]⟩

theorem c39_equiv : c39 ↔ Blind.c39 := by
  constructor
  · rintro ⟨H1, H2⟩ n h hb hnd
    have hr := H1 n hnd
    obtain ⟨a, b, c, -⟩ := H2 n h hb (2 * n / 4) (by omega)
    rw [Fid.prod100] at b
    exact ⟨hr, a, b, by rw [c]; ring⟩
  · intro H
    refine ⟨fun n hnd => (H n (fun _ => 1) (fun _ => ⟨le_rfl, by norm_num⟩) hnd).1, ?_⟩
    intro n b hb Z hZ
    obtain ⟨-, a, c, d⟩ := H n b hb (by omega)
    have hz : 2 * n / 4 = Z := by omega
    rw [hz] at c d
    exact ⟨a, by rw [Fid.prod100]; exact c, by rw [d]; ring, fun he hz2 => by rw [d, he, hz2]; norm_num⟩

theorem c40_equiv : c40 ↔ Blind.c40 := by
  constructor
  · intro H m n t h ht hh r hr hmod
    have hr' : r = 1 ∨ r = 2 ∨ r = 3 := by simpa using hr
    rw [H m n t h ht hh ((m + 2 * n) / 4) r (by omega) hr']; ring
  · intro H m n a b ha hb Z r hZ hr
    have hm : r ∈ ({1, 2, 3} : Set ℕ) := by rcases hr with h | h | h <;> simp [h]
    rw [H m n a b ha hb r hm (by omega), show (m + 2 * n) / 4 = Z by omega]; ring

theorem c45_equiv : c45 ↔ Blind.c45 := Iff.rfl

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · intro H V O u v r hc X hX
    have hc' := (Fid.cd_iff V O u v r).2 hc
    rw [← Fid.surf_eq V O u v hc'.1.le] at hX ⊢
    exact H V O u v r hc' X hX
  · intro H A c e₁ e₂ r hc B hB
    rw [Fid.surf_eq A c e₁ e₂ hc.1.le] at hB ⊢
    exact H A c e₁ e₂ r ((Fid.cd_iff A c e₁ e₂ r).1 hc) B hB

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · intro H V O u v r hc
    have hc' := (Fid.cd_iff V O u v r).2 hc
    rw [← Fid.inside_eq, ← Fid.outside_eq V O u v hc'.1.le]
    exact H V O u v r hc'
  · intro H A c e₁ e₂ r hc
    rw [Fid.inside_eq, Fid.outside_eq A c e₁ e₂ hc.1.le]
    exact H A c e₁ e₂ r ((Fid.cd_iff A c e₁ e₂ r).1 hc)

theorem c50_equiv : c50 ↔ Blind.c50 := by
  constructor
  · intro H V O u v r σ hc hσ X hX Y hY hXY hV
    have hc' := (Fid.cd_iff V O u v r).2 hc
    have hr := hc'.1.le
    obtain ⟨P, hP, l₁, hl₁, rfl⟩ := hX
    obtain ⟨Q, hQ, l₂, hl₂, rfl⟩ := hY
    obtain ⟨x₁, y₁, h₁, rfl⟩ := (Fid.circ_iff hr P).1 hP
    obtain ⟨x₂, y₂, h₂, rfl⟩ := (Fid.circ_iff hr Q).1 hQ
    have ht : 0 < l₁ * l₂ := by rcases hσ with rfl | rfl <;> nlinarith
    obtain ⟨H1, H2⟩ := H V O u v r hc' x₁ y₁ l₁ x₂ y₂ l₂ _ _ h₁ h₂ ht rfl rfl hXY hV
    rw [← Fid.inside_eq, ← Fid.outside_eq V O u v hr]
    refine ⟨fun Z hZ => ?_, fun Z hZ hZs => ?_⟩
    · rw [openSegment_eq_image_lineMap] at hZ
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hZ
      exact H1 s hs0 hs1
    · obtain ⟨s, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hZ
      apply H2 s
      by_contra hs
      push Not at hs
      exact hZs (by rw [segment_eq_image_lineMap]; exact ⟨s, ⟨hs.1, hs.2⟩, rfl⟩)
  · intro H A c e₁ e₂ r hc x₁ y₁ t₁ x₂ y₂ t₂ D E h₁ h₂ ht hD hE hDE hA
    have hc' := (Fid.cd_iff A c e₁ e₂ r).1 hc
    have hr := hc.1.le
    obtain ⟨σ, hσ, hs1, hs2⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * t₁ ∧ 0 < σ * t₂ := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos ht with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · exact ⟨1, Or.inl rfl, by linarith, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith, by linarith⟩
    have hDm : D ∈ Blind.nappe A c e₁ e₂ r σ :=
      ⟨c + x₁ • e₁ + y₁ • e₂, (Fid.circ_iff hr _).2 ⟨x₁, y₁, h₁, rfl⟩, t₁, hs1, hD⟩
    have hEm : E ∈ Blind.nappe A c e₁ e₂ r σ :=
      ⟨c + x₂ • e₁ + y₂ • e₂, (Fid.circ_iff hr _).2 ⟨x₂, y₂, h₂, rfl⟩, t₂, hs2, hE⟩
    obtain ⟨H1, H2⟩ := H A c e₁ e₂ r σ hc' hσ D hDm E hEm hDE hA
    rw [← Fid.inside_eq] at H1
    rw [← Fid.outside_eq A c e₁ e₂ hr] at H2
    refine ⟨fun s hs0 hs1 => H1 ?_, fun s hs => H2 _ (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_⟩
    · rw [openSegment_eq_image_lineMap]; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩
    · rw [segment_eq_image_lineMap]
      rintro ⟨s', ⟨h0, h1⟩, hs'⟩
      have := AffineMap.lineMap_injective (k := ℝ) hDE hs'
      rcases hs with h | h <;> linarith

theorem c13_equiv : c13 ↔ Blind.c13 := by
  have hm : ∀ k : ℕ, k ∈ ({2, 3, 4} : Finset ℕ) ↔ k ∈ ({2, 3, 4} : Set ℕ) := by intro k; simp
  exact ⟨fun h n k hk => h k ((hm k).2 hk) n, fun h k hk n => h n k ((hm k).1 hk)⟩

theorem c33_equiv : c33 ↔ Blind.c33 := by
  have hang : ∀ X Y W : Pt, ∠ X Y W = π / 2 ↔ inner ℝ (X - Y) (W - Y) = 0 := fun X Y W => by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]; rfl
  have hpar : ∀ Θ C Z H : Pt,
      Θ ∈ AffineSubspace.mk' C (line[ℝ, Z, H]).direction ↔ ∃ σ : ℝ, Θ - C = σ • (H - Z) := by
    intro Θ C Z H
    rw [AffineSubspace.mem_mk', direction_affineSpan, mem_vectorSpan_pair_rev]
    simp only [vsub_eq_sub, eq_comm]
  have hZEC : ∀ B C Z : Pt, inner ℝ (Z - midpoint ℝ B C) (C - midpoint ℝ B C) = 0 ↔
      inner ℝ (Z - midpoint ℝ B C) (C - B) = 0 := by
    intro B C Z
    have e : C - midpoint ℝ B C = (⅟2 : ℝ) • (C - B) := right_vsub_midpoint B C
    have h2 : (⅟2 : ℝ) ≠ 0 := by rw [invOf_eq_inv]; norm_num
    rw [e, real_inner_smul_right]
    exact ⟨fun h => (mul_eq_zero.1 h).resolve_left h2, fun h => by rw [h, mul_zero]⟩
  constructor
  · intro h L C A H Z hCL hAL hA B D E hH1 hH2 hZE hZ hZd
    obtain ⟨Θ, K, M, hσ, hZΘK, hBK, hΘK, hM1, hM2, p1, p2⟩ :=
      h A B C L D E H Z hCL.symm hAL.symm ((hang C L A).1 hA) (add_sub_assoc A C L) rfl rfl hH1 hH2
        ((hZEC B C Z).1 ((hang Z E C).1 hZ)) hZE hZd
    exact ⟨K, Θ, M, hBK, (hpar Θ C Z H).2 hσ, hZΘK, hΘK, hM1, hM2, p1, p2⟩
  · intro h A B Γ Λ Δ E H Z hΛΓ hΛA hi hB hΔ hE hH1 hH2 hZp hZE hZd
    have hB' : B = A + Γ - Λ := by rw [hB, add_sub_assoc]
    subst hB' hΔ hE
    obtain ⟨K, Θ, M, hBK, hΘ, hZΘK, hΘK, hM1, hM2, p1, p2⟩ :=
      h Λ Γ A H Z hΛΓ.symm hΛA.symm ((hang Γ Λ A).2 hi) hH1 hH2 hZE
        ((hang Z _ Γ).2 ((hZEC _ Γ Z).2 hZp)) hZd
    exact ⟨Θ, K, M, (hpar Θ Γ Z H).1 hΘ, hZΘK, hBK, hΘK, hM1, hM2, p1, p2⟩

end OldestOpen.Listed.r3u17
