import OldestOpen.Listed.r3u03a
import OldestOpen.Listed.r3u03b
import OldestOpen.Fidelity.r3u03Blind

/-!
# Fidelity check for unit r3u03 (Euclid, *Elements* XIII.4 – 18; papyri; *On Divisions*)

Equivalences `cNN_equiv : OldestOpen.Listed.r3u03.cNN ↔ OldestOpen.Listed.r3u03.Blind.cNN`. Each proof turns one
statement into the other: extreme and mean ratio as a proportion or as `whole · lesser = greater²`, rationality and
commensurability as membership in `ℚ` or as `∃ q : ℚ`, the two ways of saying a pentagon is convex (one orientation
for all sides, or each side line leaving the others on one side; adjacent sides share a triangle, so the signs agree),
the two parallelogram definitions, and bisection as equal halves or as one side being half (the line itself is
null).
-/

namespace OldestOpen.Listed.r3u03.Fid

open EuclideanGeometry OldestOpen.Euclid MeasureTheory Affine


/-! ## Extreme and mean ratio, rational lines -/

lemma emr_iff {a g l : ℝ} : Ha.EMR a g l ↔ 0 < g ∧ 0 < l ∧ a = g + l ∧ a * l = g ^ 2 := by
  unfold Ha.EMR
  constructor
  · rintro ⟨hg, hl, ha, hr⟩
    rw [div_eq_div_iff hg.ne' hl.ne'] at hr
    exact ⟨hg, hl, ha, by nlinarith⟩
  · rintro ⟨hg, hl, ha, hr⟩
    refine ⟨hg, hl, ha, ?_⟩
    rw [div_eq_div_iff hg.ne' hl.ne']; nlinarith

lemma ratLine_iff {ρ x : ℝ} (hρ : 0 < ρ) : Ha.RatLine ρ x ↔ Blind.RatL ρ x := by
  unfold Ha.RatLine Ha.IsQ Blind.RatL
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [hq]; field_simp⟩
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [div_pow, hq]; field_simp⟩

lemma commSq_iff {a b : ℝ} (hb : b ≠ 0) : Ha.CommSq a b ↔ ∃ q : ℚ, a ^ 2 = q * b ^ 2 := by
  unfold Ha.CommSq Ha.IsQ
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [hq]; field_simp⟩
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [hq]; field_simp⟩

lemma commL_iff {a b : ℝ} (hb : b ≠ 0) : Ha.CommL a b ↔ ∃ q : ℚ, a = q * b := by
  unfold Ha.CommL Ha.IsQ
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [hq]; field_simp⟩
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [hq]; field_simp⟩

lemma apotome_iff {ρ x : ℝ} (hρ : 0 < ρ) : Ha.Apotome ρ x ↔ Blind.Apotome ρ x := by
  unfold Ha.Apotome Blind.Apotome
  constructor
  · rintro ⟨a, b, hb, hba, ha', hb', hs, hl, hx⟩
    exact ⟨a, b, hb, hba, hx, (ratLine_iff hρ).1 ha', (ratLine_iff hρ).1 hb', (commSq_iff hb.ne').1 hs,
      fun h => hl ((commL_iff hb.ne').2 h)⟩
  · rintro ⟨a, b, hb, hba, hx, ha', hb', hs, hl⟩
    exact ⟨a, b, hb, hba, (ratLine_iff hρ).2 ha', (ratLine_iff hρ).2 hb', (commSq_iff hb.ne').2 hs,
      fun h => hl ((commL_iff hb.ne').1 h), hx⟩

/-! ## XIII.4 – 6 -/

theorem c01_equiv : c01 ↔ Blind.c01 := by
  constructor
  · intro h w g l hg hl hw hwl; exact h w g l (emr_iff.2 ⟨hg, hl, hw, hwl⟩)
  · intro h a g l he
    obtain ⟨hg, hl, ha, hr⟩ := emr_iff.1 he
    exact h a g l hg hl ha hr

theorem c02_equiv : c02 ↔ Blind.c02 := by
  constructor
  · intro h w g l hg hl hw hwl
    obtain ⟨_, _, _, hr⟩ := emr_iff.1 (h w g l (emr_iff.2 ⟨hg, hl, hw, hwl⟩))
    exact ⟨by linarith, by linarith⟩
  · intro h a g l he
    obtain ⟨hg, hl, ha, hr⟩ := emr_iff.1 he
    obtain ⟨hga, h2⟩ := h a g l hg hl ha hr
    exact emr_iff.2 ⟨by linarith, hg, rfl, by linarith⟩

theorem c03_equiv : c03 ↔ Blind.c03 := by
  constructor
  · intro h ρ w g l hρ hg hl hw hwl hrat
    have := h ρ w g l hρ (by linarith) ((ratLine_iff hρ).2 hrat) (emr_iff.2 ⟨hg, hl, hw, hwl⟩)
    exact ⟨(apotome_iff hρ).1 this.1, (apotome_iff hρ).1 this.2⟩
  · intro h ρ a g l hρ _ hrat he
    obtain ⟨hg, hl, ha, hr⟩ := emr_iff.1 he
    have := h ρ a g l hρ hg hl ha hr ((ratLine_iff hρ).1 hrat)
    exact ⟨(apotome_iff hρ).2 this.1, (apotome_iff hρ).2 this.2⟩

/-! ## Convex pentagons -/

lemma cross_eq (P Q x : Pt) : Blind.cross P Q x = Ha.cr (Q - P) (x - P) := by
  simp [Blind.cross, Ha.cr]

lemma cr_cyc (a b c : Pt) : Ha.cr (b - a) (c - a) = Ha.cr (c - b) (a - b) := by
  simp [Ha.cr]; ring

lemma pos_of_pos_mul {a b : ℝ} (ha : 0 < a) (h : 0 < a * b) : 0 < b := (pos_iff_pos_of_mul_pos h).1 ha
lemma neg_of_neg_mul {a b : ℝ} (ha : a < 0) (h : 0 < a * b) : b < 0 := by
  by_contra hb; push_neg at hb; nlinarith

lemma conv_iff (P : Fin 5 → Pt) : Ha.ConvexPent P ↔ Blind.ConvexPoly P := by
  constructor
  · rintro (h | h) i j k hj1 hj2 hk1 hk2 <;> rw [cross_eq, cross_eq]
    · exact mul_pos (h i j hj1 hj2) (h i k hk1 hk2)
    · exact mul_pos_of_neg_of_neg (h i j hj1 hj2) (h i k hk1 hk2)
  · intro h
    have d1 : ∀ i : Fin 5, i + 2 ≠ i := by decide
    have d2 : ∀ i : Fin 5, i + 2 ≠ i + 1 := by decide
    have d3 : ∀ i : Fin 5, i ≠ i + 1 := by decide
    have d4 : ∀ i : Fin 5, i ≠ i + 1 + 1 := by decide
    have d5 : ∀ i : Fin 5, i + 1 + 2 ≠ i + 1 := by decide
    have d6 : ∀ i : Fin 5, i + 1 + 2 ≠ i + 1 + 1 := by decide
    have e : ∀ i j k : Fin 5, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
        0 < Ha.cr (P (i + 1) - P i) (P (i + 2) - P i) * Ha.cr (P (i + 1) - P i) (P k - P i) := by
      intro i j k _ _ hk1 hk2
      have := h i (i + 2) k (d1 i) (d2 i) hk1 hk2
      rwa [cross_eq, cross_eq] at this
    have link : ∀ i : Fin 5, 0 < Ha.cr (P (i + 1) - P i) (P (i + 2) - P i) *
        Ha.cr (P (i + 1 + 1) - P (i + 1)) (P (i + 1 + 2) - P (i + 1)) := by
      intro i
      have := h (i + 1) i (i + 1 + 2) (d3 i) (d4 i) (d5 i) (d6 i)
      rw [cross_eq, cross_eq] at this
      have h2 : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
      rw [h2] at this ⊢
      rwa [← cr_cyc] at this
    have h2 : ∀ i : Fin 5, i + 1 + 1 = i + 2 := fun i => by rw [add_assoc]; rfl
    set s : Fin 5 → ℝ := fun i => Ha.cr (P (i + 1) - P i) (P (i + 2) - P i) with hs
    have link' : ∀ i : Fin 5, 0 < s i * s (i + 1) := fun i => by
      have := link i; simp only [hs]; rw [h2 i] at this ⊢; exact this
    have e' : ∀ i j : Fin 5, j ≠ i → j ≠ i + 1 → 0 < s i * Ha.cr (P (i + 1) - P i) (P j - P i) :=
      fun i j hj1 hj2 => e i j j hj1 hj2 hj1 hj2
    have hs0 : s 0 ≠ 0 := by
      intro h0; have := e' 0 2 (by decide) (by decide); simp only [hs] at h0 this
      rw [h0] at this; simp at this
    rcases lt_or_gt_of_ne hs0 with hn | hp
    · right
      have h1 := neg_of_neg_mul hn (link' 0)
      have h2' := neg_of_neg_mul h1 (link' 1)
      have h3 := neg_of_neg_mul h2' (link' 2)
      have h4 := neg_of_neg_mul h3 (link' 3)
      have all : ∀ i, s i < 0 := by
        intro i; fin_cases i
        exacts [hn, h1, h2', h3, h4]
      intro i j hj1 hj2
      exact neg_of_neg_mul (all i) (e' i j hj1 hj2)
    · left
      have h1 := pos_of_pos_mul hp (link' 0)
      have h2' := pos_of_pos_mul h1 (link' 1)
      have h3 := pos_of_pos_mul h2' (link' 2)
      have h4 := pos_of_pos_mul h3 (link' 3)
      have all : ∀ i, 0 < s i := by
        intro i; fin_cases i
        exacts [hp, h1, h2', h3, h4]
      intro i j hj1 hj2
      exact pos_of_pos_mul (all i) (e' i j hj1 hj2)

theorem c04_equiv : c04 ↔ Blind.c04 := by
  constructor
  · intro h P hc he i j k hij hjk hik h1 h2 a b
    have := h P ((conv_iff P).2 hc) he i j k hij hjk hik h1 h2
    exact (this a).trans (this b).symm
  · intro h P hc he i j k hij hjk hik h1 h2 m
    exact h P ((conv_iff P).1 hc) he i j k hij hjk hik h1 h2 m 0

/-- Rotating the labels of a convex pentagon. -/
lemma convexPoly_rot {P : Fin 5 → Pt} (h : Blind.ConvexPoly P) (i : Fin 5) :
    Blind.ConvexPoly (fun k => P (i + k)) := by
  intro a j k hj1 hj2 hk1 hk2
  have := h (i + a) (i + j) (i + k) (by simpa using hj1) (by rw [add_assoc]; simpa using hj2)
    (by simpa using hk1) (by rw [add_assoc]; simpa using hk2)
  simp only [add_assoc] at this ⊢
  exact this

theorem c05_equiv : c05 ↔ Blind.c05 := by
  constructor
  · intro h P hc he heq
    obtain ⟨H, hAC, hBE, e1, e2, e3, e4⟩ := h P ((conv_iff P).2 hc) he (fun i => heq i 0) 0
    simp only [zero_add, zero_sub] at hAC hBE e1 e2 e3 e4
    have h4 : (-1 : Fin 5) = 4 := rfl
    rw [h4] at hBE e1 e3
    obtain ⟨-, -, -, r1⟩ := emr_iff.1 e1
    obtain ⟨-, -, -, r2⟩ := emr_iff.1 e2
    refine ⟨H, hAC, hBE, ?_, by rw [dist_comm]; exact e4, ?_, by rw [dist_comm]; exact e3⟩
    · rw [dist_comm (P 0) H, dist_comm H (P 2)]; exact r2
    · rw [dist_comm (P 1) H, dist_comm H (P 4)]; exact r1
  · intro h P hc he heq i
    set Q : Fin 5 → Pt := fun k => P (i + k) with hQ
    have hcQ := convexPoly_rot ((conv_iff P).1 hc) i
    have heQ : Blind.Equilateral Q := by
      intro k; simp only [hQ, add_zero]
      rw [← add_assoc]; exact (he (i + k)).trans (he i).symm
    have haQ : Blind.Equiangular Q := by
      intro a b
      have ha := heq (i + a); have hb := heq (i + b)
      have f1 : ∀ x : Fin 5, i + (x - 1) = i + x - 1 := fun x => by abel
      have f2 : ∀ x : Fin 5, i + (x + 1) = i + x + 1 := fun x => by abel
      simp only [Blind.angAt, hQ, Ha.ang, f1, f2] at ha hb ⊢
      rw [ha, hb]
    obtain ⟨H, hAC, hBE, e1, e2, e3, e4⟩ := h Q hcQ heQ haQ
    simp only [hQ, add_zero] at hAC hBE e1 e2 e3 e4
    have h4 : i + 4 = i - 1 := by rw [sub_eq_add_neg]; rfl
    rw [h4] at hBE e3 e4
    have dAC := hAC.wbtw.dist_add_dist
    have dBE := hBE.wbtw.dist_add_dist
    have p1 := dist_pos.2 hAC.ne_left; have p2 := dist_pos.2 hAC.ne_right
    have p3 := dist_pos.2 hBE.ne_left; have p4 := dist_pos.2 hBE.ne_right
    refine ⟨H, hAC, hBE, emr_iff.2 ⟨by rw [dist_comm]; exact p4, p3, ?_, ?_⟩,
      emr_iff.2 ⟨by rw [dist_comm]; exact p2, p1, ?_, ?_⟩, ?_, ?_⟩
    all_goals simp only [dist_comm] at dAC dBE e1 e2 e3 e4 ⊢; linarith

/-! ## XIII.11 (in the proof), XIII.12, XIII.13 lemma -/

theorem c09_equiv : c09 ↔ Blind.c09 := by
  constructor
  · intro h bk km n hbk hkm hn h5 hN
    obtain ⟨_, r2, r3, r4⟩ := h bk km n hbk hkm hn h5 hN
    refine ⟨r2, ?_, fun hq => r4 ((commL_iff hn.ne').2 hq)⟩
    rintro ⟨a, b, ha, hb, e⟩
    apply r3
    refine ⟨a, b, ha, hb, ?_⟩
    have e' : (5 : ℝ) * (b : ℝ) ^ 2 = 4 * (a : ℝ) ^ 2 := by exact_mod_cast e
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_eq_div_iff (by norm_num) (by positivity)]; linarith
  · intro h BK KM N hbk hkm hn h5 hN
    obtain ⟨r2, r3, r4⟩ := h BK KM N hbk hkm hn h5 hN
    refine ⟨by rw [h5]; field_simp, r2, ?_, fun hq => r4 ((commL_iff hn.ne').1 hq)⟩
    rintro ⟨m, n, hm, hn', e⟩
    apply r3
    refine ⟨m, n, hm, hn', ?_⟩
    have hn'' : (0 : ℝ) < n := by exact_mod_cast hn'
    rw [div_eq_div_iff (by norm_num) (by positivity)] at e
    exact_mod_cast (by linarith : (5 : ℝ) * (n : ℝ) ^ 2 = 4 * (m : ℝ) ^ 2)

lemma ext2 {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

lemma ne_iff2 {p q : Pt} : p ≠ q ↔ p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
  constructor
  · intro h; by_contra h'; rw [not_or, not_not, not_not] at h'; exact h (ext2 h'.1 h'.2)
  · rintro (h | h) rfl <;> exact h rfl

lemma mem_line_iff {a b p : Pt} : p ∈ line[ℝ, a, b] ↔ ∃ r : ℝ, p = a + r • (b - a) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, by abel⟩
  · rintro ⟨r, rfl⟩; exact ⟨r, by abel⟩

lemma mem_line_det {a b p : Pt} (hab : a ≠ b) : p ∈ line[ℝ, a, b] ↔ Ha.cr (b - a) (p - a) = 0 := by
  rw [mem_line_iff]
  constructor
  · rintro ⟨r, rfl⟩; simp [Ha.cr]; ring
  · intro h
    simp only [Ha.cr, PiLp.sub_apply] at h
    rcases ne_iff2.1 hab with h0 | h0
    · have h0' : b 0 - a 0 ≠ 0 := sub_ne_zero.2 (Ne.symm h0)
      refine ⟨(p 0 - a 0) / (b 0 - a 0), ext2 ?_ ?_⟩
      · simp; field_simp; ring
      · simp; field_simp; linear_combination h
    · have h0' : b 1 - a 1 ≠ 0 := sub_ne_zero.2 (Ne.symm h0)
      refine ⟨(p 1 - a 1) / (b 1 - a 1), ext2 ?_ ?_⟩
      · simp; field_simp; linear_combination -h
      · simp; field_simp; ring

/-- Three points are affinely independent exactly when their cross product is nonzero. -/
lemma affInd_iff {a b c : Pt} : AffineIndependent ℝ ![a, b, c] ↔ Ha.cr (b - a) (c - a) ≠ 0 := by
  rw [affineIndependent_iff_not_collinear_set, not_iff_not,
    collinear_iff_of_mem (p₀ := a) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r1, hr1⟩ := hv b (by simp)
    obtain ⟨r2, hr2⟩ := hv c (by simp)
    rw [hr1, hr2]; simp [Ha.cr]; ring
  · intro h
    by_cases hab : a = b
    · subst hab
      refine ⟨c - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · obtain ⟨r, hr⟩ := (mem_line_iff).1 ((mem_line_det hab).2 h)
      refine ⟨b - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨r, by rw [hr]; simp [add_comm]⟩

theorem c10_equiv : c10 ↔ Blind.c10 := by
  constructor
  · intro h O r P hr ⟨hc, he, hi⟩
    have hd := hc 0 2 2 (by decide) (by decide) (by decide) (by decide)
    rw [cross_eq] at hd
    have hind : AffineIndependent ℝ ![P 0, P 1, P 2] := by
      rw [affInd_iff]; intro h0; simp only [show (0 : Fin 3) + 1 = 1 from rfl] at hd; rw [h0] at hd; simp at hd
    have e1 := he 1; have e2 := he 2
    simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at e1 e2
    exact h O (P 0) (P 1) (P 2) r hr hind (hi 0) (hi 1) (hi 2) e1.symm (by rw [e1, ← e2])
  · intro h O A B C r hr hind hA hB hC h1 h2
    have hd := affInd_iff.1 hind
    simp only [Ha.cr, PiLp.sub_apply] at hd
    refine h O r ![A, B, C] hr ⟨?_, ?_, ?_⟩
    · intro i j k hj1 hj2 hk1 hk2
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hj1 hj2 hk1 hk2 ⊢ <;>
        simp [Blind.cross] <;> nlinarith [mul_self_pos.2 hd]
    · intro i; fin_cases i <;> simp [h1, h2] <;> rw [dist_comm] <;> simp [h1, h2]
    · intro i; fin_cases i <;> simp [hA, hB, hC]

lemma angle_pi_div_two_iff {A B C D : Pt} (hAB : A ≠ B) (hC : C ∈ line[ℝ, A, B]) (hCA : C ≠ A) :
    ∠ D C A = Real.pi / 2 ↔ inner ℝ (D - C) (B - A) = 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  obtain ⟨t, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hC
  have ht : t ≠ 0 := by rintro rfl; simp at hCA
  have : A -ᵥ AffineMap.lineMap A B t = (-t) • (B - A) := by
    rw [AffineMap.lineMap_apply]; simp [vsub_eq_sub, vadd_eq_add]
  rw [this, vsub_eq_sub, real_inner_smul_right]
  constructor
  · intro h; exact (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 ht)
  · intro h; rw [h, mul_zero]

theorem c12_equiv : c12 ↔ Blind.c12 := by
  constructor
  · intro h A B C D hAB hD hDA hDB hC hang
    by_cases hCA : C = A
    · subst hCA
      rw [dist_comm B C, dist_comm D C, div_self (dist_ne_zero.2 hAB),
        div_self (pow_ne_zero 2 (dist_ne_zero.2 (Ne.symm hDA)))]
    · exact h A B C D hAB hD hDA hDB hC ((angle_pi_div_two_iff hAB hC hCA).1 hang)
  · intro h A B C D hAB hD hDA hDB hC hin
    by_cases hCA : C = A
    · subst hCA
      exact h C B C D hAB hD hDA hDB hC (by simp [EuclideanGeometry.angle])
    · exact h A B C D hAB hD hDA hDB hC ((angle_pi_div_two_iff hAB hC hCA).2 hin)

/-! ## XIII.18, XIII.17 (in the proof) -/

theorem c27_equiv : c27 ↔ Blind.c27 := by
  constructor
  · intro h A B C hAB h1 h2
    refine h A B C ?_ h1 h2
    rw [affInd_iff]
    intro h0
    have key : 4 * Ha.cr (B - A) (C - A) ^ 2 =
        2 * dist A B ^ 2 * dist B C ^ 2 + 2 * dist B C ^ 2 * dist C A ^ 2 + 2 * dist C A ^ 2 * dist A B ^ 2
          - dist A B ^ 4 - dist B C ^ 4 - dist C A ^ 4 := by
      have e1 := Ha.dsq A B; have e2 := Ha.dsq B C; have e3 := Ha.dsq C A
      rw [show dist A B ^ 4 = (dist A B ^ 2) ^ 2 by ring, show dist B C ^ 4 = (dist B C ^ 2) ^ 2 by ring,
        show dist C A ^ 4 = (dist C A ^ 2) ^ 2 by ring, e1, e2, e3]
      simp [Ha.cr]; ring
    rw [h0, ← h2, ← h1] at key
    have hp := dist_pos.2 hAB
    nlinarith [pow_pos hp 4]
  · intro h A B C hind h1 h2
    have hAB : A ≠ B := by
      intro e; apply affInd_iff.1 hind; subst e; simp [Ha.cr]
    exact h A B C hAB h1 h2

/-! ## Papyri -/

theorem c29_equiv : c29 ↔ Blind.c29 := by
  constructor
  · intro h A B D hD hDM
    have hAB : A ≠ B := hD.left_ne_right
    exact h A B (midpoint ℝ A B) D (sbtw_midpoint_of_ne ℝ hAB)
      (by rw [dist_left_midpoint, dist_midpoint_right]) hD hDM
  · intro h A B C D hC hCe hD hDC
    have hsum := hC.wbtw.dist_add_dist
    have hM : C = midpoint ℝ A B := eq_midpoint_of_dist_eq_half (by linarith) (by linarith)
    subst hM
    exact h A B D hD hDC

theorem c30_equiv : c30 ↔ Blind.c30 := by
  constructor
  · intro h A B C D h1 h2 hAD hs harea
    obtain ⟨l, hA, hD, hpar, -⟩ := h A B C D h1 h2 hs harea
    rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq]
    have hmem : A -ᵥ D ∈ vectorSpan ℝ ({B, C} : Set Pt) := by
      rw [← direction_affineSpan, ← hpar.direction_eq]
      exact AffineSubspace.vsub_mem_direction hA hD
    rw [vectorSpan_pair] at hmem
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hmem
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [zero_smul, eq_comm, vsub_eq_zero_iff_eq] at hk; exact hAD hk
    rw [vectorSpan_pair, vectorSpan_pair, ← hk, Submodule.span_singleton_smul_eq (IsUnit.mk0 k hk0)]
  · intro h A B C D h1 h2 hs harea
    have hA : A ∉ line[ℝ, B, C] := hs.2.1
    by_cases hAD : A = D
    · subst hAD
      refine ⟨AffineSubspace.mk' A (line[ℝ, B, C]).direction, AffineSubspace.self_mem_mk' _ _,
        AffineSubspace.self_mem_mk' _ _, ?_, ?_⟩
      · rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot,
          AffineSubspace.direction_mk']
        refine ⟨rfl, ?_⟩
        constructor
        · intro e; exact absurd (e ▸ AffineSubspace.self_mem_mk' A _) (AffineSubspace.notMem_bot ℝ _ _)
        · intro e; exact absurd (e ▸ left_mem_affineSpan_pair ℝ B C) (AffineSubspace.notMem_bot ℝ _ _)
      · intro e; exact hA (e ▸ AffineSubspace.self_mem_mk' A _)
    · refine ⟨line[ℝ, A, D], left_mem_affineSpan_pair ℝ A D, right_mem_affineSpan_pair ℝ A D,
        h A B C D h1 h2 hAD hs harea, ?_⟩
      intro e; exact hA (e ▸ left_mem_affineSpan_pair ℝ A D)

lemma pgram_iff {A B C D : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    (line[ℝ, A, B] ∥ line[ℝ, D, C] ∧ line[ℝ, A, D] ∥ line[ℝ, B, C]) ↔ B - A = C - D := by
  constructor
  · rintro ⟨p1, p2⟩
    have hΔ := affInd_iff.1 h
    have par : ∀ {a b c d : Pt}, line[ℝ, a, b] ∥ line[ℝ, c, d] → Ha.cr (b - a) (d - c) = 0 := by
      intro a b c d hp
      rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair,
        Submodule.span_singleton_eq_span_singleton] at hp
      obtain ⟨z, hz⟩ := hp
      have h0 := congrArg (fun v : Pt => v 0) hz
      have h1 := congrArg (fun v : Pt => v 1) hz
      simp only [Units.smul_def, PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply, smul_eq_mul] at h0 h1
      simp only [Ha.cr, PiLp.sub_apply]
      linear_combination (b 0 - a 0) * h1 - (b 1 - a 1) * h0
    have q1 := par p1; have q2 := par p2
    simp only [Ha.cr, PiLp.sub_apply] at hΔ q1 q2
    have e0 : ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) * (D 0 - (A 0 + (C 0 - B 0))) = 0 := by
      linear_combination (B 0 - A 0) * q2 - (C 0 - B 0) * q1
    have e1 : ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) * (D 1 - (A 1 + (C 1 - B 1))) = 0 := by
      linear_combination (B 1 - A 1) * q2 - (C 1 - B 1) * q1
    have f0 := (mul_eq_zero.1 e0).resolve_left hΔ
    have f1 := (mul_eq_zero.1 e1).resolve_left hΔ
    ext i; fin_cases i <;> simp <;> linarith
  · intro e
    rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq,
      AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair,
      vectorSpan_pair, vectorSpan_pair]
    simp only [vsub_eq_sub]
    have e1 : A - B = D - C := by rw [← neg_sub B A, e, neg_sub]
    have e2 : A - D = B - C := by
      have : D = C - (B - A) := by rw [e]; abel
      rw [this]; abel
    rw [e1, e2]; exact ⟨rfl, rfl⟩

theorem c31_equiv : c31 ↔ Blind.c31 := by
  constructor
  · intro h A B C D E ⟨hind, he⟩ hE
    exact h A B C D E hind ((pgram_iff hind).2 he).1 ((pgram_iff hind).2 he).2 hE
  · intro h A B C D E hind p1 p2 hE
    exact h A B C D E ⟨hind, (pgram_iff hind).1 ⟨p1, p2⟩⟩ hE

/-! ## On Divisions: bisection -/

lemma left_eq (P Q : Pt) : Hb.left P Q = {x | 0 < Blind.cross P Q x} := by
  ext x; simp [Hb.left, Hb.det2, Blind.cross]

lemma right_eq (P Q : Pt) : Hb.left Q P = {x | Blind.cross P Q x < 0} := by
  ext x; simp only [Hb.left, Hb.det2, Blind.cross, Set.mem_setOf_eq, PiLp.sub_apply]
  constructor <;> intro h <;> nlinarith

lemma zero_null {P Q : Pt} (hPQ : P ≠ Q) : volume {x | Blind.cross P Q x = 0} = 0 := by
  have hsub : {x | Blind.cross P Q x = 0} ⊆ (line[ℝ, P, Q] : Set Pt) := by
    intro x hx
    rw [Set.mem_setOf_eq, cross_eq] at hx
    exact (mem_line_det hPQ).2 hx
  refine measure_mono_null hsub (Measure.addHaar_affineSubspace volume _ ?_)
  intro htop
  -- the point `P + J (Q - P)` is off the line
  set R : Pt := !₂[P 0 - (Q 1 - P 1), P 1 + (Q 0 - P 0)]
  have hR : R ∈ line[ℝ, P, Q] := htop ▸ AffineSubspace.mem_top ℝ Pt R
  obtain ⟨t, ht⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hR
  have h0 := congrArg (fun v : Pt => v 0) ht
  have h1 := congrArg (fun v : Pt => v 1) ht
  simp [AffineMap.lineMap_apply, R] at h0 h1
  have hsq : (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 = 0 := by
    linear_combination (Q 1 - P 1) * h0 - (Q 0 - P 0) * h1
  have hu : Q 0 - P 0 = 0 := by nlinarith [sq_nonneg (Q 0 - P 0), sq_nonneg (Q 1 - P 1)]
  have hv : Q 1 - P 1 = 0 := by nlinarith [sq_nonneg (Q 0 - P 0), sq_nonneg (Q 1 - P 1)]
  apply hPQ; ext i; fin_cases i <;> simp <;> linarith

lemma area_split {F : Set Pt} (hF : IsCompact F) {P Q : Pt} (hPQ : P ≠ Q) :
    area F = area (F ∩ Hb.left P Q) + area (F ∩ Hb.left Q P) := by
  rw [left_eq, right_eq]
  have hcont : Continuous (fun x => Blind.cross P Q x) := by unfold Blind.cross; fun_prop
  have mL : MeasurableSet {x | 0 < Blind.cross P Q x} := (isOpen_lt continuous_const hcont).measurableSet
  have mR : MeasurableSet {x | Blind.cross P Q x < 0} := (isOpen_lt hcont continuous_const).measurableSet
  have hfin : volume F ≠ ⊤ := hF.measure_lt_top.ne
  have hdisj : Disjoint (F ∩ {x | 0 < Blind.cross P Q x}) (F ∩ {x | Blind.cross P Q x < 0}) := by
    rw [Set.disjoint_left]; rintro x ⟨-, h1⟩ ⟨-, h2⟩; simp at h1 h2; linarith
  have hu : volume (F ∩ {x | 0 < Blind.cross P Q x} ∪ F ∩ {x | Blind.cross P Q x < 0}) =
      volume (F ∩ {x | 0 < Blind.cross P Q x}) + volume (F ∩ {x | Blind.cross P Q x < 0}) :=
    measure_union hdisj (hF.isClosed.measurableSet.inter mR)
  have heq : volume F = volume (F ∩ {x | 0 < Blind.cross P Q x} ∪ F ∩ {x | Blind.cross P Q x < 0}) := by
    apply le_antisymm
    · calc volume F ≤ volume ((F ∩ {x | 0 < Blind.cross P Q x} ∪ F ∩ {x | Blind.cross P Q x < 0}) ∪
            {x | Blind.cross P Q x = 0}) := by
            apply measure_mono; intro x hx
            rcases lt_trichotomy 0 (Blind.cross P Q x) with h | h | h
            · exact Or.inl (Or.inl ⟨hx, h⟩)
            · exact Or.inr h.symm
            · exact Or.inl (Or.inr ⟨hx, h⟩)
        _ ≤ _ := measure_union_le _ _
        _ = _ := by rw [zero_null hPQ, add_zero]
    · exact measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  unfold area
  rw [heq, hu, ENNReal.toReal_add]
  · exact (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hF.measure_lt_top).ne
  · exact (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hF.measure_lt_top).ne

lemma bisect_iff {F : Set Pt} (hF : IsCompact F) (P Q : Pt) :
    (P ≠ Q ∧ area (F ∩ Hb.left P Q) = area (F ∩ Hb.left Q P)) ↔ Blind.CutsOff F P Q (1 / 2) := by
  constructor
  · rintro ⟨hPQ, h⟩
    have hs := area_split hF hPQ
    refine ⟨hPQ, Or.inl ?_⟩
    rw [← left_eq]; linarith
  · rintro ⟨hPQ, h⟩
    have hs := area_split hF hPQ
    refine ⟨hPQ, ?_⟩
    rw [← left_eq, ← right_eq] at h
    rcases h with h | h <;> linarith

lemma cpt (s : Set Pt) (hs : s.Finite) : IsCompact (convexHull ℝ s) := by
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) hs

theorem c32_equiv : c32 ↔ Blind.c32 := by
  constructor
  · intro h A B C hind
    obtain ⟨P, Q, hP, hQ, hPQ, hpar, ha⟩ := h A B C hind
    exact ⟨P, Q, hP, hQ, hpar, (bisect_iff (cpt _ (Set.toFinite _)) P Q).1 ⟨hPQ, ha⟩⟩
  · intro h A B C hind
    obtain ⟨P, Q, hP, hQ, hpar, hc⟩ := h A B C hind
    obtain ⟨hPQ, ha⟩ := (bisect_iff (cpt _ (Set.toFinite _)) P Q).2 hc
    exact ⟨P, Q, hP, hQ, hPQ, hpar, ha⟩

theorem c34_equiv : c34 ↔ Blind.c34 := by
  constructor
  · intro h A B C E hind hE
    obtain ⟨Z, hZ, hZE, ha⟩ := h A B C E hind hE
    exact ⟨Z, hZ, (bisect_iff (cpt _ (Set.toFinite _)) E Z).1 ⟨hZE.symm, ha⟩⟩
  · intro h A B C E hind hE
    obtain ⟨Z, hZ, hc⟩ := h A B C E hind hE
    obtain ⟨hEZ, ha⟩ := (bisect_iff (cpt _ (Set.toFinite _)) E Z).2 hc
    exact ⟨Z, hZ, hEZ.symm, ha⟩

lemma pg_iff {A B C D : Pt} : Hb.IsPgram A B C D ↔ Blind.Parallelogram A B C D := by
  unfold Hb.IsPgram Blind.Parallelogram
  refine and_congr_right fun _ => ?_
  constructor
  · intro h; rw [h]; abel
  · intro h; rw [show D = C - (B - A) by rw [h]; abel]; abel

theorem c37_equiv : c37 ↔ Blind.c37 := by
  constructor
  · intro h A B C D E hp hE
    obtain ⟨Z, hZ, hZE, ha⟩ := h A B C D E (pg_iff.2 hp) hE
    exact ⟨Z, hZ, (bisect_iff (cpt _ (Set.toFinite _)) E Z).1 ⟨hZE.symm, ha⟩⟩
  · intro h A B C D E hp hE
    obtain ⟨Z, hZ, hc⟩ := h A B C D E (pg_iff.1 hp) hE
    obtain ⟨hEZ, ha⟩ := (bisect_iff (cpt _ (Set.toFinite _)) E Z).2 hc
    exact ⟨Z, hZ, hEZ.symm, ha⟩

theorem c41_equiv : c41 ↔ Blind.c41 := by
  constructor
  · intro h A B C D E hp hE
    obtain ⟨Z, hZ, hZE, ha⟩ := h A B C D E (pg_iff.2 hp) hE
    exact ⟨Z, hZ, (bisect_iff (cpt _ (Set.toFinite _)) E Z).1 ⟨hZE.symm, ha⟩⟩
  · intro h A B C D E hp hE
    obtain ⟨Z, hZ, hc⟩ := h A B C D E (pg_iff.1 hp) hE
    obtain ⟨hEZ, ha⟩ := (bisect_iff (cpt _ (Set.toFinite _)) E Z).2 hc
    exact ⟨Z, hZ, hEZ.symm, ha⟩

/-! ## Cutting off a part `1 / n` -/

private lemma left_reflect (E Q : Pt) : Hb.left E (E + (E - Q)) = Hb.left Q E := by
  have h : ∀ x : Pt, Hb.det2 (E + (E - Q) - E) (x - E) = Hb.det2 (E - Q) (x - Q) := by
    intro x; simp only [Hb.det2, PiLp.sub_apply, PiLp.add_apply]; ring
  ext x; simp only [Hb.left, Set.mem_setOf_eq, h]

private lemma part_iff {F : Set Pt} (hF : IsCompact F) {S : Set Pt} {E : Pt} (hE : Constructible S E)
    (r : ℝ) : (∃ Z, Constructible S Z ∧ Z ≠ E ∧ area (F ∩ Hb.left E Z) = r * area F) ↔
      ∃ Q, Constructible S Q ∧ Blind.CutsOff F E Q r := by
  constructor
  · rintro ⟨Z, hZ, hZE, ha⟩
    exact ⟨Z, hZ, hZE.symm, Or.inl (by rw [← left_eq]; exact ha)⟩
  · rintro ⟨Q, hQ, hEQ, h | h⟩
    · exact ⟨Q, hQ, hEQ.symm, by rw [left_eq]; exact h⟩
    · refine ⟨E + (E - Q), OldestOpen.Euclid.BookI.Prop43to46Aux.C_reflect hQ hE, ?_, ?_⟩
      · intro h'
        apply hEQ
        have : E - Q = 0 := by simpa using h'
        exact sub_eq_zero.1 this
      · rw [left_reflect, right_eq]; exact h

theorem c38_equiv : c38 ↔ Blind.c38 := by
  constructor
  · intro h A B C D P n hn hp hP
    exact (part_iff (cpt _ (Set.toFinite _)) (.of_mem (by simp)) _).1 (h n hn A B C D P (pg_iff.2 hp) hP)
  · intro h n hn A B C D E hp hE
    exact (part_iff (cpt _ (Set.toFinite _)) (.of_mem (by simp)) _).2 (h A B C D E n hn (pg_iff.1 hp) hE)

theorem c42_equiv : c42 ↔ Blind.c42 := by
  constructor
  · intro h A B C D P n hn hp hP
    exact (part_iff (cpt _ (Set.toFinite _)) (.of_mem (by simp)) _).1 (h n hn A B C D P (pg_iff.2 hp) hP)
  · intro h n hn A B C D E hp hE
    exact (part_iff (cpt _ (Set.toFinite _)) (.of_mem (by simp)) _).2 (h A B C D E n hn (pg_iff.1 hp) hE)

theorem c49_equiv : c49 ↔ Blind.c49 := Iff.rfl

end OldestOpen.Listed.r3u03.Fid
