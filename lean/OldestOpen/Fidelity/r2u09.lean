import OldestOpen.Listed.r2u09a
import OldestOpen.Listed.r2u09b
import OldestOpen.Fidelity.r2u09Blind

/-!
# Fidelity check, unit r2u09

For each shared name proved here, `<name>_equiv : OldestOpen.Listed.r2u09.<name> ↔
OldestOpen.Listed.r2u09.Blind.<name>`, each direction rewriting one statement into the other
(commensurability by a common measure vs. by a rational ratio, the parts of an applied
parallelogram, the square on the side of a medial area, and so on).
Where the two sides differ in content no equivalence is stated (see the unit's fidelity report):
c06, c12, c16, c33, c34, c38-c41, c43-c45 (the main side asks for constructible lines, the blind
side only for lines that exist), c10 (the main side also states that square-ratio squares have
length-commensurable sides), c28 (main: commensurable in length; blind: in square).
-/

namespace OldestOpen.Listed.r2u09

open OldestOpen.Euclid AffineSubspace

/-! ### Bridges for half a -/

private lemma fid_commA (a b : ℝ) : Comm a b ↔ Blind.Comm a b := by
  constructor
  · rintro ⟨c, hc, ⟨n, hn⟩, ⟨m, hm⟩⟩; exact ⟨c, hc, n, m, hn, hm⟩
  · rintro ⟨c, hc, n, m, hn, hm⟩; exact ⟨c, hc, ⟨n, hn⟩, ⟨m, hm⟩⟩

private lemma fid_crefl {a : ℝ} (ha : 0 < a) : Blind.Comm a a := ⟨a, ha, 1, 1, by simp, by simp⟩

private lemma fid_csymm {a b : ℝ} (h : Blind.Comm a b) : Blind.Comm b a := by
  obtain ⟨c, hc, n, m, hn, hm⟩ := h; exact ⟨c, hc, m, n, hm, hn⟩

private lemma fid_ratLineA {ρ x : ℝ} (hx : 0 < x) : RatLine ρ x ↔ Blind.RatLine ρ x :=
  ⟨fun h => ⟨hx, (fid_commA _ _).1 h⟩, fun h => (fid_commA _ _).2 h.2⟩

private lemma fid_ratAreaA {ρ A : ℝ} (hA : 0 < A) : RatArea ρ A ↔ Blind.RatArea ρ A :=
  ⟨fun h => ⟨hA, (fid_commA _ _).1 h⟩, fun h => (fid_commA _ _).2 h.2⟩

private lemma fid_gcm {k : ℕ} (g : ℝ) (x : Fin k → ℝ) : IsGCM g x ↔ Blind.GCM g (Set.range x) := by
  constructor
  · rintro ⟨⟨hg, hm⟩, hmax⟩
    refine ⟨⟨hg, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact hm i
    · rw [mem_upperBounds]
      rintro c ⟨hc, hcm⟩
      exact hmax c ⟨hc, fun i => hcm _ ⟨i, rfl⟩⟩
  · rintro ⟨⟨hg, hm⟩, hmax⟩
    refine ⟨⟨hg, fun i => hm _ ⟨i, rfl⟩⟩, ?_⟩
    rintro c ⟨hc, hcm⟩
    exact (mem_upperBounds.1 hmax) c ⟨hc, by rintro _ ⟨i, rfl⟩; exact hcm i⟩

private lemma fid_range2 (a b : ℝ) : Set.range ![a, b] = {a, b} := by
  ext z; simp [Matrix.range_cons, Matrix.range_empty]; tauto

private lemma fid_range3 (a b c : ℝ) : Set.range ![a, b, c] = {a, b, c} := by
  ext z; simp [Matrix.range_cons, Matrix.range_empty]; tauto

private lemma fid_fin3 {P : ℝ → Prop} {a b c : ℝ} (ha : P a) (hb : P b) (hc : P c) :
    ∀ i, P (![a, b, c] i) := by
  intro i; fin_cases i <;> first | exact ha | exact hb | exact hc | simp [ha, hb, hc]

private lemma fid_pw_of_cm {k : ℕ} (f : Fin k → ℝ) {u : ℝ} (h : CommonMeasure u f) (i j : Fin k) :
    Blind.Comm (f i) (f j) := by
  obtain ⟨hu, hm⟩ := h
  obtain ⟨n, hn⟩ := hm i
  obtain ⟨m, hm'⟩ := hm j
  exact ⟨u, hu, n, m, hn, hm'⟩

private lemma fid_cm_of_pw {k : ℕ} (f : Fin (k + 1) → ℝ) (hf : ∀ i, 0 < f i)
    (h : ∀ i, Blind.Comm (f i) (f 0)) : ∃ u, CommonMeasure u f := by
  have key : ∀ i, ∃ pq : ℕ × ℕ, 0 < pq.2 ∧ f i * pq.2 = f 0 * pq.1 := by
    intro i
    obtain ⟨m, hm, p, q, h1, h2⟩ := h i
    have hq : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · have := hf 0; rw [h2, h0] at this; simp at this
      · exact h0
    exact ⟨(p, q), hq, by rw [h1, h2]; ring⟩
  choose pq hpos heq using key
  have hQpos : 0 < ∏ i, (pq i).2 := Finset.prod_pos (fun i _ => hpos i)
  have hQr : (0 : ℝ) < ((∏ i, (pq i).2 : ℕ) : ℝ) := by exact_mod_cast hQpos
  refine ⟨f 0 / ((∏ i, (pq i).2 : ℕ) : ℝ), div_pos (hf 0) hQr, fun i => ?_⟩
  have hdvd : (pq i).2 ∣ ∏ i, (pq i).2 := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  refine ⟨(pq i).1 * ((∏ i, (pq i).2) / (pq i).2), ?_⟩
  have hqi : ((pq i).2 : ℝ) ≠ 0 := by exact_mod_cast (hpos i).ne'
  rw [Nat.cast_mul, Nat.cast_div hdvd hqi]
  have hfi : f i = f 0 * (pq i).1 / (pq i).2 := by rw [eq_div_iff hqi]; exact heq i
  rw [hfi]
  field_simp
  try ring

/-! ### Bridges for half b -/

private lemma fid_commensB {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : XB.commens a b ↔ Blind.Comm a b := by
  constructor
  · rintro ⟨q, hq⟩
    have hqpos : (0 : ℝ) < q := by
      by_contra hneg
      push_neg at hneg
      have : a ≤ 0 := by rw [hq]; exact mul_nonpos_of_nonpos_of_nonneg hneg hb.le
      linarith
    have hq0 : 0 < q := by exact_mod_cast hqpos
    have hnum : 0 < q.num := Rat.num_pos.mpr hq0
    have hden : (0 : ℝ) < q.den := by exact_mod_cast Nat.pos_of_ne_zero q.den_nz
    refine ⟨b / q.den, div_pos hb hden, q.num.toNat, q.den, ?_, ?_⟩
    · have h1 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
        have := Int.toNat_of_nonneg hnum.le
        exact_mod_cast this
      rw [h1, hq, Rat.cast_def]; ring
    · field_simp
  · rintro ⟨m, hm, p, r, hp, hr⟩
    have hr0 : (r : ℝ) ≠ 0 := by
      rintro h0; rw [h0, zero_mul] at hr; linarith
    refine ⟨(p : ℚ) / r, ?_⟩
    push_cast
    rw [hp, hr]
    field_simp
    try ring

private lemma fid_ratLineB {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    XB.ratLine ρ x ↔ Blind.RatLine ρ x :=
  ⟨fun h => ⟨hx, (fid_commensB (pow_pos hx 2) (pow_pos hρ 2)).1 h⟩,
    fun h => (fid_commensB (pow_pos hx 2) (pow_pos hρ 2)).2 h.2⟩

private lemma fid_ratAreaB {ρ A : ℝ} (hρ : 0 < ρ) (hA : 0 < A) :
    XB.ratArea ρ A ↔ Blind.RatArea ρ A :=
  ⟨fun h => ⟨hA, (fid_commensB hA (pow_pos hρ 2)).1 h⟩,
    fun h => (fid_commensB hA (pow_pos hρ 2)).2 h.2⟩

private lemma fid_eq_of_sq {x m : ℝ} (hx : 0 < x) (hm : 0 < m) (h : x ^ 2 = m ^ 2) : x = m := by
  have h' : (x - m) * (x + m) = 0 := by ring_nf; linarith [h]
  rcases mul_eq_zero.1 h' with h1 | h1 <;> linarith

private lemma fid_medAB {ρ A : ℝ} (hρ : 0 < ρ) : XB.medialArea ρ A ↔ Blind.MedialArea ρ A := by
  constructor
  · rintro ⟨a, b, ha, hb, ra, rb, hsq, hn, rfl⟩
    refine ⟨Real.sqrt (a * b), ⟨Real.sqrt_pos.2 (mul_pos ha hb), a, b, (fid_ratLineB hρ ha).1 ra,
      (fid_ratLineB hρ hb).1 rb, ⟨(fid_commensB (pow_pos ha 2) (pow_pos hb 2)).1 hsq,
      fun c => hn ((fid_commensB ha hb).2 c)⟩, Real.sq_sqrt (mul_pos ha hb).le⟩,
      (Real.sq_sqrt (mul_pos ha hb).le).symm⟩
  · rintro ⟨m, ⟨hm, x, y, rx, ry, ⟨hsq, hn⟩, hxy⟩, rfl⟩
    exact ⟨x, y, rx.1, ry.1, (fid_ratLineB hρ rx.1).2 rx, (fid_ratLineB hρ ry.1).2 ry,
      (fid_commensB (pow_pos rx.1 2) (pow_pos ry.1 2)).2 hsq,
      fun c => hn ((fid_commensB rx.1 ry.1).1 c), hxy⟩

private lemma fid_medLB {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    XB.medialLine ρ x ↔ Blind.Medial ρ x := by
  show XB.medialArea ρ (x ^ 2) ↔ _
  rw [fid_medAB hρ]
  constructor
  · rintro ⟨m, hm, hxm⟩
    have : x = m := fid_eq_of_sq hx hm.1 hxm
    subst this; exact hm
  · intro h; exact ⟨x, h, rfl⟩

private lemma fid_isSq {n : ℕ} (hn : 0 < n) : IsSquare n ↔ Blind.IsSq n := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, Nat.pos_of_ne_zero (by rintro rfl; simp at hn), rfl⟩
  · rintro ⟨r, _, rfl⟩; exact ⟨r, rfl⟩

private lemma fid_sqr {m n : ℕ} : SquareRatioN m n ↔ Blind.SqRatio (m : ℝ) (n : ℝ) := by
  unfold SquareRatioN Blind.SqRatio
  constructor
  · rintro ⟨p, q, hp, hq, h⟩; exact ⟨p, q, hp, hq, by exact_mod_cast h⟩
  · rintro ⟨p, q, hp, hq, h⟩; exact ⟨p, q, hp, hq, by exact_mod_cast h⟩

/-! ### Half a -/

theorem c01_equiv : c01 ↔ Blind.c01 := by
  constructor
  · intro h a b m g ha hb hm hg h1 h2
    exact h a b m g ha hb ((fid_gcm g _).2 (by rw [fid_range2]; exact hg)) hm h1 h2
  · intro h a b c g ha hb hg hc h1 h2
    exact h a b c g ha hb hc (by rw [← fid_range2]; exact (fid_gcm g _).1 hg) h1 h2

theorem c02_equiv : c02 ↔ Blind.c02 := by
  constructor
  · intro h a b c ha hb hc hab _ hac
    have hf : ∀ i, 0 < ![a, b, c] i := fid_fin3 (P := fun z => 0 < z) ha hb hc
    obtain ⟨u, hu⟩ := fid_cm_of_pw ![a, b, c] hf
      (fid_fin3 (P := fun z => Blind.Comm z a) (fid_crefl ha) (fid_csymm hab) (fid_csymm hac))
    obtain ⟨g, hg⟩ := h a b c ha hb hc ⟨u, hu⟩
    exact ⟨g, by rw [← fid_range3]; exact (fid_gcm g _).1 hg⟩
  · rintro h a b c ha hb hc ⟨u, hu⟩
    obtain ⟨g, hg⟩ := h a b c ha hb hc (by simpa using fid_pw_of_cm _ hu 0 1)
      (by simpa using fid_pw_of_cm _ hu 1 2) (by simpa using fid_pw_of_cm _ hu 0 2)
    exact ⟨g, (fid_gcm g _).2 (by rw [fid_range3]; exact hg)⟩

theorem c03_equiv : c03 ↔ Blind.c03 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b c m g ha hb hc hm hg hma hmb hmc
      exact h1 a b c m g ha hb hc ((fid_gcm g _).2 (by rw [fid_range3]; exact hg))
        ⟨hm, fid_fin3 (P := fun z => Measures m z) hma hmb hmc⟩
    · intro n f hf hpw
      obtain ⟨g, hg, -⟩ := h2 n f hf (fid_cm_of_pw f hf (fun i => hpw i 0))
      exact ⟨g, (fid_gcm g f).1 hg⟩
    · intro n f m g hf hm hg hmf
      obtain ⟨g', hg', hprop⟩ := h2 n f hf ⟨m, hm, hmf⟩
      have : g = g' := IsGreatest.unique hg ((fid_gcm g' f).1 hg')
      rw [this]; exact hprop m ⟨hm, hmf⟩
  · rintro ⟨b1, b2, b3⟩
    refine ⟨?_, ?_⟩
    · intro a b c d g ha hb hc hg hd
      exact b1 a b c d g ha hb hc hd.1 (by rw [← fid_range3]; exact (fid_gcm g _).1 hg)
        (hd.2 0) (hd.2 1) (hd.2 2)
    · rintro k x hx ⟨u, hu⟩
      obtain ⟨g, hg⟩ := b2 k x hx (fid_pw_of_cm x hu)
      exact ⟨g, (fid_gcm g x).2 hg, fun d hd => b3 k x d g hx hd.1 hg hd.2⟩

theorem c04_equiv : c04 ↔ Blind.c04 := by
  simp only [c04, Blind.c04, fid_commA, NumRatio, Blind.RatioNum]

theorem c05_equiv : c05 ↔ Blind.c05 := by
  simp only [c05, Blind.c05, fid_commA, NumRatio, Blind.RatioNum]

theorem c07_equiv : c07 ↔ Blind.c07 := by
  simp only [c07, Blind.c07, fid_commA, NumRatio, Blind.RatioNum]

theorem c08_equiv : c08 ↔ Blind.c08 := by
  simp only [c08, Blind.c08, fid_commA, NumRatio, Blind.RatioNum]

theorem c09_equiv : c09 ↔ Blind.c09 := by
  simp only [c09, Blind.c09, fid_commA, SqNumRatio, Blind.SqRatio, Nat.cast_pow]

theorem c11_equiv : c11 ↔ Blind.c11 := by
  simp only [c11, Blind.c11, fid_sqr, SimilarPlane, Blind.SimPlane]

theorem c13_equiv : c13 ↔ Blind.c13 := by
  simp only [c13, Blind.c13, fid_commA]
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => forall_congr' fun d => ?_
  refine forall_congr' fun ha => forall_congr' fun hb => forall_congr' fun hc => forall_congr' fun hd => ?_
  rw [div_eq_div_iff hb.ne' hd.ne', mul_comm c b]

theorem c14_equiv : c14 ↔ Blind.c14 := by
  simp only [c14, Blind.c14, fid_commA]

theorem c15_equiv : c15 ↔ Blind.c15 := by
  simp only [c15, Blind.c15, fid_commA]

theorem c17_equiv : c17 ↔ Blind.c17 := by
  simp only [c17, Blind.c17, fid_commA, forall_exists_index, and_imp]
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => forall_congr' fun d => ?_
  refine forall_congr' fun ha => forall_congr' fun hb => forall_congr' fun hc => forall_congr' fun hd => ?_
  rw [div_eq_div_iff hb.ne' hd.ne', mul_comm c b]

theorem c18_equiv : c18 ↔ Blind.c18 := by
  simp only [c18, Blind.c18, fid_commA]

theorem c19_equiv : c19 ↔ Blind.c19 := by
  simp only [c19, Blind.c19, fid_commA]

theorem c20_equiv : c20 ↔ Blind.c20 := by
  constructor
  · intro h A B C D t hAB ht0 ht1 hC hang hCD
    have hi : inner ℝ (B - C) (D - C) = 0 :=
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hang
    have hn : ‖D - C‖ = ‖C - B‖ := by rw [← dist_eq_norm, dist_comm, hCD, dist_eq_norm]
    have hn2 : ‖B - C‖ = ‖C - B‖ := norm_sub_rev _ _
    refine h A B C D (B + (D - C)) (A + (D - C)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by abel)
    · rw [sbtw_iff_mem_image_Ioo_and_ne]
      exact ⟨⟨t, ⟨ht0, ht1⟩, by rw [AffineMap.lineMap_apply, hC, vsub_eq_sub, vadd_eq_add, add_comm]⟩, hAB⟩
    · rw [dist_eq_norm, dist_eq_norm, show B - (B + (D - C)) = -(D - C) by abel, norm_neg, hn]
    · rw [dist_eq_norm, dist_eq_norm, show B - (B + (D - C)) = -(D - C) by abel,
        show B + (D - C) - D = B - C by abel, norm_neg, hn, hn2]
    · rw [dist_eq_norm, dist_eq_norm, show B + (D - C) - D = B - C by abel, hn2, hn]
    · show InnerProductGeometry.angle (D - C) (B - C) = Real.pi / 2
      rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, real_inner_comm, hi]
    · show InnerProductGeometry.angle (C - B) (B + (D - C) - B) = Real.pi / 2
      rw [show C - B = -(B - C) by abel, show B + (D - C) - B = D - C by abel,
        ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner_neg_left, hi, neg_zero]
    · show InnerProductGeometry.angle (B - (B + (D - C))) (D - (B + (D - C))) = Real.pi / 2
      rw [show B - (B + (D - C)) = -(D - C) by abel, show D - (B + (D - C)) = -(B - C) by abel,
        ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner_neg_left, inner_neg_right,
        neg_neg, real_inner_comm, hi]
    · show InnerProductGeometry.angle (B + (D - C) - D) (C - D) = Real.pi / 2
      rw [show B + (D - C) - D = B - C by abel, show C - D = -(D - C) by abel,
        ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner_neg_right, hi, neg_zero]
  · intro h A B C D E F hs h1 h2 h3 ha1 _ _ _ hF
    obtain ⟨⟨t, ⟨ht0, ht1⟩, htC⟩, hAB⟩ := sbtw_iff_mem_image_Ioo_and_ne.1 hs
    have hF' : F = A + (D - C) := by rw [← hF]; abel
    subst hF'
    refine h A B C D t hAB ht0 ht1 ?_ ?_ ?_
    · rw [← htC, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    · rw [EuclideanGeometry.angle_comm]; exact ha1
    · rw [dist_comm, ← h3, ← h2, ← h1]

theorem c21_equiv : c21 ↔ Blind.c21 := by
  simp only [c21, Blind.c21, fid_commA]
  constructor
  · intro h a b hb hab
    constructor
    · intro x y hx hy hs hp hc
      have hxy : a - y = x := by linarith
      exact (h a b y hb hab hy (by linarith) (by rw [hxy]; exact hp)).1 (by rw [hxy]; exact hc)
    · intro e he h1 h2 x y hx hy hs hp
      have hxy : a - y = x := by linarith
      have := (h a b y hb hab hy (by linarith) (by rw [hxy]; exact hp)).2 ⟨e, he, h1, h2⟩
      rwa [hxy] at this
  · intro h a b x hb hab hx hxa hp
    constructor
    · intro hc; exact (h a b hb hab).1 (a - x) x (by linarith) hx (by ring) hp hc
    · rintro ⟨e, he, h1, h2⟩
      exact (h a b hb hab).2 e he h1 h2 (a - x) x (by linarith) hx (by ring) hp

theorem c22_equiv : c22 ↔ Blind.c22 := by
  simp only [c22, Blind.c22, fid_commA]
  constructor
  · intro h a b hb hab
    constructor
    · intro x y hx hy hs hp hc
      have hxy : a - y = x := by linarith
      exact (h a b y hb hab hy (by linarith) (by rw [hxy]; exact hp)).1 (by rw [hxy]; exact hc)
    · intro e he h1 h2 x y hx hy hs hp
      have hxy : a - y = x := by linarith
      have := (h a b y hb hab hy (by linarith) (by rw [hxy]; exact hp)).2 ⟨e, he, h1, h2⟩
      rwa [hxy] at this
  · intro h a b x hb hab hx hxa hp
    constructor
    · intro hc; exact (h a b hb hab).1 (a - x) x (by linarith) hx (by ring) hp hc
    · rintro ⟨e, he, h1, h2⟩
      exact (h a b hb hab).2 e he h1 h2 (a - x) x (by linarith) hx (by ring) hp

theorem c23_equiv : c23 ↔ Blind.c23 := by
  constructor
  · intro h ρ x y hρ rx ry hc
    exact (fid_ratAreaA (mul_pos rx.1 ry.1)).1 (h ρ x y hρ rx.1 ry.1 ((fid_ratLineA rx.1).2 rx)
      ((fid_ratLineA ry.1).2 ry) ((fid_commA _ _).2 hc))
  · intro h ρ a b hρ ha hb ra rb hc
    exact (fid_ratAreaA (mul_pos ha hb)).2 (h ρ a b hρ ((fid_ratLineA ha).1 ra)
      ((fid_ratLineA hb).1 rb) ((fid_commA _ _).1 hc))

theorem c24_equiv : c24 ↔ Blind.c24 := by
  constructor
  · intro h ρ A x w hρ hA hx hw hxw
    subst hxw
    obtain ⟨h1, h2⟩ := h ρ x w hρ hx.1 hw ((fid_ratLineA hx.1).2 hx) ((fid_ratAreaA hA.1).2 hA)
    exact ⟨(fid_ratLineA hw).1 h1, (fid_commA _ _).1 h2⟩
  · intro h ρ a w hρ ha hw ra rA
    obtain ⟨h1, h2⟩ := h ρ (a * w) a w hρ ((fid_ratAreaA (mul_pos ha hw)).1 rA)
      ((fid_ratLineA ha).1 ra) hw rfl
    exact ⟨(fid_ratLineA hw).2 h1, (fid_commA _ _).2 h2⟩

theorem c25_equiv : c25 ↔ Blind.c25 := by
  constructor
  · intro h ρ x y hρ rx ry hco
    obtain ⟨hsq, hn⟩ := hco
    obtain ⟨h1, h2⟩ := h ρ x y hρ rx.1 ry.1 ((fid_ratLineA rx.1).2 rx) ((fid_ratLineA ry.1).2 ry)
      ((fid_commA _ _).2 hsq) (fun c => hn ((fid_commA _ _).1 c))
    exact ⟨fun c => h1 ((fid_commA _ _).2 c), fun m hm hm2 c => h2 m hm hm2 ((fid_ratLineA hm).2 c)⟩
  · intro h ρ a b hρ ha hb ra rb hsq hn
    obtain ⟨h1, h2⟩ := h ρ a b hρ ((fid_ratLineA ha).1 ra) ((fid_ratLineA hb).1 rb)
      ⟨(fid_commA _ _).1 hsq, fun c => hn ((fid_commA _ _).2 c)⟩
    exact ⟨fun c => h1 ((fid_commA _ _).1 c), fun m hm hm2 c => h2 m hm hm2 ((fid_ratLineA hm).1 c)⟩

/-! ### Half b -/

theorem c26_equiv : c26 ↔ Blind.c26 := Iff.rfl

theorem c27_equiv : c27 ↔ Blind.c27 := by
  constructor
  · intro h ρ m x w hρ hm hx hw he
    obtain ⟨h1, h2⟩ := h ρ m x w hρ hm.1 hx.1 hw ((fid_medLB hρ hm.1).2 hm)
      ((fid_ratLineB hρ hx.1).2 hx) he.symm
    exact ⟨(fid_ratLineB hρ hw).1 h1, fun c => h2 ((fid_commensB hw hx.1).2 c)⟩
  · intro h ρ x r w hρ hx hr hw mx rr he
    obtain ⟨h1, h2⟩ := h ρ x r w hρ ((fid_medLB hρ hx).1 mx) ((fid_ratLineB hρ hr).1 rr) hw he.symm
    exact ⟨(fid_ratLineB hρ hw).2 h1, fun c => h2 ((fid_commensB hw hr).1 c)⟩

theorem c29_equiv : c29 ↔ Blind.c29 := by
  constructor
  · intro h ρ A B hρ hA hB hc
    have hApos : 0 < A := by obtain ⟨m, hm, rfl⟩ := hA; exact pow_pos hm.1 2
    have hBm : Blind.MedialArea ρ B :=
      (fid_medAB hρ).1 (h ρ A B hρ hApos hB ((fid_medAB hρ).2 hA) ((fid_commensB hB hApos).2 hc))
    refine ⟨hBm, fun a b ha hb haA hbB => ⟨?_, ?_⟩⟩
    · rw [haA, hbB]; exact fid_csymm hc
    · obtain ⟨m, hm, hBm'⟩ := hBm
      have : b = m := fid_eq_of_sq hb hm.1 (by rw [hbB, hBm'])
      rw [this]; exact hm
  · intro h ρ A C hρ hA hC mA hc
    exact (fid_medAB hρ).2 (h ρ A C hρ ((fid_medAB hρ).1 mA) hC ((fid_commensB hC hA).1 hc)).1

theorem c30_equiv : c30 ↔ Blind.c30 := by
  constructor
  · intro h ρ x y hρ mx my c
    exact (fid_medAB hρ).1 (h ρ x y hρ mx.1 my.1 ((fid_medLB hρ mx.1).2 mx)
      ((fid_medLB hρ my.1).2 my) ((fid_commensB mx.1 my.1).2 c))
  · intro h ρ x y hρ hx hy mx my c
    exact (fid_medAB hρ).2 (h ρ x y hρ ((fid_medLB hρ hx).1 mx) ((fid_medLB hρ hy).1 my)
      ((fid_commensB hx hy).1 c))

theorem c31_equiv : c31 ↔ Blind.c31 := by
  constructor
  · intro h ρ x y hρ mx my hco
    obtain ⟨hs, hn⟩ := hco
    rcases h ρ x y hρ mx.1 my.1 ((fid_medLB hρ mx.1).2 mx) ((fid_medLB hρ my.1).2 my)
      ((fid_commensB (pow_pos mx.1 2) (pow_pos my.1 2)).2 hs)
      (fun c => hn ((fid_commensB mx.1 my.1).1 c)) with r | r
    · exact Or.inl ((fid_ratAreaB hρ (mul_pos mx.1 my.1)).1 r)
    · exact Or.inr ((fid_medAB hρ).1 r)
  · intro h ρ x y hρ hx hy mx my hs hn
    rcases h ρ x y hρ ((fid_medLB hρ hx).1 mx) ((fid_medLB hρ hy).1 my)
      ⟨(fid_commensB (pow_pos hx 2) (pow_pos hy 2)).1 hs, fun c => hn ((fid_commensB hx hy).2 c)⟩
      with r | r
    · exact Or.inl ((fid_ratAreaB hρ (mul_pos hx hy)).2 r)
    · exact Or.inr ((fid_medAB hρ).2 r)

theorem c32_equiv : c32 ↔ Blind.c32 := by
  constructor
  · intro h ρ A C hρ mA mC hlt r
    exact h ρ A C hρ ((fid_medAB hρ).2 mA) ((fid_medAB hρ).2 mC) hlt
      ((fid_ratAreaB hρ (sub_pos.2 hlt)).2 r)
  · intro h ρ A C hρ mA mC hlt r
    exact h ρ A C hρ ((fid_medAB hρ).1 mA) ((fid_medAB hρ).1 mC) hlt
      ((fid_ratAreaB hρ (sub_pos.2 hlt)).1 r)

theorem c35_equiv : c35 ↔ Blind.c35 := by
  constructor
  · rintro ⟨m, n, k, hm, hn, hk⟩
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; nlinarith [pow_pos hm 2]
      · exact h0
    exact ⟨m ^ 2, n ^ 2, ⟨m, hm, sq m⟩, ⟨n, hn, sq n⟩, ⟨k, hk0, by rw [hk, sq]⟩⟩
  · rintro ⟨a, b, ⟨m, hm, rfl⟩, ⟨n, hn, rfl⟩, ⟨k, hk, hk'⟩⟩
    exact ⟨m, n, k, hm, hn, by rw [sq, sq, sq]; exact hk'⟩

theorem c36_equiv : c36 ↔ Blind.c36 := by
  constructor
  · intro h p q hq hpq hpar
    obtain ⟨h1, h2, h3⟩ := h p q hq hpq hpar
    have hpos : 0 < (q + (p - q) / 2) ^ 2 - ((p - q) / 2) ^ 2 := by
      rw [h1]; exact Nat.mul_pos (by omega) hq
    exact ⟨h1, fun s => (fid_isSq hpos).1 (h2 s), fun s c => h3 s ((fid_isSq hpos).2 c)⟩
  · intro h p q hq hpq hpar
    obtain ⟨h1, h2, h3⟩ := h p q hq hpq hpar
    have hpos : 0 < (q + (p - q) / 2) ^ 2 - ((p - q) / 2) ^ 2 := by
      rw [h1]; exact Nat.mul_pos (by omega) hq
    exact ⟨h1, fun s => (fid_isSq hpos).2 (h2 s), fun s c => h3 s ((fid_isSq hpos).1 c)⟩

theorem c37_equiv : c37 ↔ Blind.c37 := by
  constructor
  · rintro ⟨m, n, hm, hn, hs⟩
    exact ⟨m ^ 2, n ^ 2, ⟨m, hm, sq m⟩, ⟨n, hn, sq n⟩,
      fun c => hs ((fid_isSq (lt_of_lt_of_le (pow_pos hm 2) (Nat.le_add_right _ _))).2 c)⟩
  · rintro ⟨a, b, ⟨m, hm, rfl⟩, ⟨n, hn, rfl⟩, hs⟩
    refine ⟨m, n, hm, hn, fun c => hs ?_⟩
    rw [sq, sq] at c
    exact (fid_isSq (lt_of_lt_of_le (Nat.mul_pos hm hm) (Nat.le_add_right _ _))).1 c

theorem c42_equiv : c42 ↔ Blind.c42 := by
  constructor
  · intro h A B C D t hAB hAC hang hD hin
    refine h A B C D ?_ hang ?_ hin
    · rw [affineIndependent_iff_not_collinear_set, Set.insert_comm,
        EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
      rintro (h1 | h1 | h1 | h1)
      · exact hAB h1.symm
      · exact hAC h1.symm
      · rw [h1] at hang; linarith [Real.pi_pos]
      · rw [h1] at hang; linarith [Real.pi_pos]
    · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      exact ⟨t, by rw [AffineMap.lineMap_apply, hD, vsub_eq_sub, vadd_eq_add, add_comm]⟩
  · intro h A B C D hind hang hD hin
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hD
    have hAB : A ≠ B := by simpa using hind.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    have hAC : A ≠ C := by simpa using hind.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
    exact h A B C D r hAB hAC hang
      (by rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]) hin

theorem c46_equiv : c46 ↔ Blind.c46 := by
  constructor
  · intro h ρ x y hρ rx ry hco r
    obtain ⟨hs, hn⟩ := hco
    exact h ρ x y hρ rx.1 ry.1 ((fid_ratLineB hρ rx.1).2 rx) ((fid_ratLineB hρ ry.1).2 ry)
      ((fid_commensB (pow_pos rx.1 2) (pow_pos ry.1 2)).2 hs)
      (fun c => hn ((fid_commensB rx.1 ry.1).1 c)) ((fid_ratLineB hρ (add_pos rx.1 ry.1)).2 r)
  · intro h ρ x y hρ hx hy rx ry hs hn r
    exact h ρ x y hρ ((fid_ratLineB hρ hx).1 rx) ((fid_ratLineB hρ hy).1 ry)
      ⟨(fid_commensB (pow_pos hx 2) (pow_pos hy 2)).1 hs, fun c => hn ((fid_commensB hx hy).2 c)⟩
      ((fid_ratLineB hρ (add_pos hx hy)).1 r)

theorem c47_equiv : c47 ↔ Blind.c47 := by
  constructor
  · intro h ρ x y hρ mx my hco ra r
    obtain ⟨hs, hn⟩ := hco
    exact h ρ x y hρ mx.1 my.1 ((fid_medLB hρ mx.1).2 mx) ((fid_medLB hρ my.1).2 my)
      ((fid_commensB (pow_pos mx.1 2) (pow_pos my.1 2)).2 hs)
      (fun c => hn ((fid_commensB mx.1 my.1).1 c)) ((fid_ratAreaB hρ (mul_pos mx.1 my.1)).2 ra)
      ((fid_ratLineB hρ (add_pos mx.1 my.1)).2 r)
  · intro h ρ x y hρ hx hy mx my hs hn ra r
    exact h ρ x y hρ ((fid_medLB hρ hx).1 mx) ((fid_medLB hρ hy).1 my)
      ⟨(fid_commensB (pow_pos hx 2) (pow_pos hy 2)).1 hs, fun c => hn ((fid_commensB hx hy).2 c)⟩
      ((fid_ratAreaB hρ (mul_pos hx hy)).1 ra) ((fid_ratLineB hρ (add_pos hx hy)).1 r)

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · intro h ρ x y hρ mx my hco ma r
    obtain ⟨hs, hn⟩ := hco
    exact h ρ x y hρ mx.1 my.1 ((fid_medLB hρ mx.1).2 mx) ((fid_medLB hρ my.1).2 my)
      ((fid_commensB (pow_pos mx.1 2) (pow_pos my.1 2)).2 hs)
      (fun c => hn ((fid_commensB mx.1 my.1).1 c)) ((fid_medAB hρ).2 ma)
      ((fid_ratLineB hρ (add_pos mx.1 my.1)).2 r)
  · intro h ρ x y hρ hx hy mx my hs hn ma r
    exact h ρ x y hρ ((fid_medLB hρ hx).1 mx) ((fid_medLB hρ hy).1 my)
      ⟨(fid_commensB (pow_pos hx 2) (pow_pos hy 2)).1 hs, fun c => hn ((fid_commensB hx hy).2 c)⟩
      ((fid_medAB hρ).1 ma) ((fid_ratLineB hρ (add_pos hx hy)).1 r)

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · intro h ρ x y hρ hx hy hn ra ma r
    exact h ρ x y hρ hx hy (fun c => hn ((fid_commensB (pow_pos hx 2) (pow_pos hy 2)).1 c))
      ((fid_ratAreaB hρ (add_pos (pow_pos hx 2) (pow_pos hy 2))).2 ra) ((fid_medAB hρ).2 ma)
      ((fid_ratLineB hρ (add_pos hx hy)).2 r)
  · intro h ρ x y hρ hx hy hn ra ma r
    exact h ρ x y hρ hx hy (fun c => hn ((fid_commensB (pow_pos hx 2) (pow_pos hy 2)).2 c))
      ((fid_ratAreaB hρ (add_pos (pow_pos hx 2) (pow_pos hy 2))).1 ra) ((fid_medAB hρ).1 ma)
      ((fid_ratLineB hρ (add_pos hx hy)).1 r)

theorem c50_equiv : c50 ↔ Blind.c50 := by
  constructor
  · intro h ρ x y hρ hx hy hn ma ra r
    exact h ρ x y hρ hx hy (fun c => hn ((fid_commensB (pow_pos hx 2) (pow_pos hy 2)).1 c))
      ((fid_medAB hρ).2 ma) ((fid_ratAreaB hρ (mul_pos hx hy)).2 ra)
      ((fid_ratLineB hρ (add_pos hx hy)).2 r)
  · intro h ρ x y hρ hx hy hn ma ra r
    exact h ρ x y hρ hx hy (fun c => hn ((fid_commensB (pow_pos hx 2) (pow_pos hy 2)).2 c))
      ((fid_medAB hρ).1 ma) ((fid_ratAreaB hρ (mul_pos hx hy)).1 ra)
      ((fid_ratLineB hρ (add_pos hx hy)).1 r)

end OldestOpen.Listed.r2u09
