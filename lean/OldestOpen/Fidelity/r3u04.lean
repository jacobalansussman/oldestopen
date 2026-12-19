import OldestOpen.Listed.r3u04a
import OldestOpen.Listed.r3u04b
import OldestOpen.Fidelity.r3u04Blind

/-!
# Fidelity check for unit r3u04 (Euclid, *On Divisions of Figures*; *Optics* 4–32)

Equivalences `cNN_equiv : OldestOpen.Listed.r3u04.cNN ↔ OldestOpen.Listed.r3u04.Blind.cNN`. Each proof turns one
statement into the other: two parallel chords as proportional direction vectors plus a nonzero cross product or as
Mathlib's `∥` plus distinct lines; a non-degenerate angle as affine independence or as `0 < ∠ < π`; a point on a ray
rescaled to the circle; the order of equal intervals on a line as `Sbtw` plus equal length or as an equal vector;
a horizontal distance as the slant distance at a fixed height; an angle with the vertical or the downward vertical
(`π - ·`); the angle of a ray with the rightward direction as the complement of its angle with the forward one.
-/

namespace OldestOpen.Listed.r3u04.Fid

open EuclideanGeometry OldestOpen.Euclid Real

/-! ## Helpers -/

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

lemma mem_line_det {a b p : Pt} (hab : a ≠ b) : p ∈ line[ℝ, a, b] ↔ Ha.cross (b - a) (p - a) = 0 := by
  rw [mem_line_iff]
  constructor
  · rintro ⟨r, rfl⟩; simp [Ha.cross]; ring
  · intro h
    simp only [Ha.cross, PiLp.sub_apply] at h
    rcases ne_iff2.1 hab with h0 | h0
    · have h0' : b 0 - a 0 ≠ 0 := sub_ne_zero.2 (Ne.symm h0)
      refine ⟨(p 0 - a 0) / (b 0 - a 0), ext2 ?_ ?_⟩
      · simp; field_simp; ring
      · simp; field_simp; linear_combination h
    · have h0' : b 1 - a 1 ≠ 0 := sub_ne_zero.2 (Ne.symm h0)
      refine ⟨(p 1 - a 1) / (b 1 - a 1), ext2 ?_ ?_⟩
      · simp; field_simp; linear_combination -h
      · simp; field_simp; ring

/-- Two chords on distinct parallel lines: the two formulations. -/
lemma par_iff {P₁ Q₁ P₂ Q₂ : Pt} (h1 : P₁ ≠ Q₁) (h2 : P₂ ≠ Q₂) :
    ((∃ c : ℝ, c ≠ 0 ∧ Q₂ - P₂ = c • (Q₁ - P₁)) ∧ Ha.cross (Q₁ - P₁) (P₂ - P₁) ≠ 0) ↔
      ((line[ℝ, P₁, Q₁]).Parallel (line[ℝ, P₂, Q₂]) ∧ line[ℝ, P₁, Q₁] ≠ line[ℝ, P₂, Q₂]) := by
  have hA : (∃ c : ℝ, c ≠ 0 ∧ Q₂ - P₂ = c • (Q₁ - P₁)) ↔ (line[ℝ, P₁, Q₁]).Parallel (line[ℝ, P₂, Q₂]) := by
    rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair,
      Submodule.span_singleton_eq_span_singleton]
    constructor
    · rintro ⟨c, hc, hq⟩
      refine ⟨Units.mk0 c hc, ?_⟩
      simp only [Units.smul_def, Units.val_mk0, vsub_eq_sub]
      rw [show P₂ - Q₂ = -(Q₂ - P₂) by abel, hq]; module
    · rintro ⟨z, hz⟩
      refine ⟨z, z.ne_zero, ?_⟩
      simp only [Units.smul_def, vsub_eq_sub] at hz
      rw [show Q₂ - P₂ = -(P₂ - Q₂) by abel, ← hz]; module
  constructor
  · rintro ⟨hc, hx⟩
    refine ⟨hA.1 hc, fun he => hx ((mem_line_det h1).1 ?_)⟩
    rw [he]; exact left_mem_affineSpan_pair ℝ P₂ Q₂
  · rintro ⟨hp, hne⟩
    refine ⟨hA.2 hp, fun hx => hne (AffineSubspace.ext_of_direction_eq hp.direction_eq
      ⟨P₂, (mem_line_det h1).2 hx, left_mem_affineSpan_pair ℝ P₂ Q₂⟩)⟩

lemma between_eq (O : Pt) (r : ℝ) (P₁ Q₁ P₂ : Pt) :
    Ha.between O r P₁ Q₁ P₂ =
      {X | dist X O ≤ r ∧ Blind.det (Q₁ - P₁) (X - P₁) * Blind.det (Q₁ - P₁) (X - P₂) ≤ 0} := rfl

lemma chords_iff (O R : Pt) (k : ℝ) (hk : k ≠ 0) :
    (∃ P₁ Q₁ P₂ Q₂ : Pt, Constructible {O, R} P₁ ∧ Constructible {O, R} Q₁ ∧ Constructible {O, R} P₂ ∧
      Constructible {O, R} Q₂ ∧ Ha.ParChords O (dist R O) P₁ Q₁ P₂ Q₂ ∧
      k * area (Ha.between O (dist R O) P₁ Q₁ P₂) = area (Metric.closedBall O (dist R O))) ↔
    (∃ E Z G B, Constructible {O, R} E ∧ Constructible {O, R} Z ∧ Constructible {O, R} G ∧
      Constructible {O, R} B ∧ dist E O = dist R O ∧ dist Z O = dist R O ∧ dist G O = dist R O ∧
      dist B O = dist R O ∧ E ≠ Z ∧ G ≠ B ∧ (line[ℝ, E, Z]).Parallel (line[ℝ, G, B]) ∧
      line[ℝ, E, Z] ≠ line[ℝ, G, B] ∧
      area {X | dist X O ≤ dist R O ∧ Blind.det (Z - E) (X - E) * Blind.det (Z - E) (X - G) ≤ 0} =
        area (Metric.closedBall O (dist R O)) / k) := by
  constructor
  · rintro ⟨P₁, Q₁, P₂, Q₂, c1, c2, c3, c4, ⟨h1, h2, d1, d2, d3, d4, hc, hx⟩, ha⟩
    obtain ⟨hp, hne⟩ := (par_iff h1 h2).1 ⟨hc, hx⟩
    refine ⟨P₁, Q₁, P₂, Q₂, c1, c2, c3, c4, d1, d2, d3, d4, h1, h2, hp, hne, ?_⟩
    rw [between_eq] at ha
    rw [← ha, mul_div_cancel_left₀ _ hk]
  · rintro ⟨P₁, Q₁, P₂, Q₂, c1, c2, c3, c4, d1, d2, d3, d4, h1, h2, hp, hne, ha⟩
    obtain ⟨hc, hx⟩ := (par_iff h1 h2).2 ⟨hp, hne⟩
    refine ⟨P₁, Q₁, P₂, Q₂, c1, c2, c3, c4, ⟨h1, h2, d1, d2, d3, d4, hc, hx⟩, ?_⟩
    rw [between_eq, ha]; field_simp

/-- `∠ A Z B = ∠ B Z E` when `E` lies strictly between `A` and `Z`. -/
lemma angle_sbtw {A E Z B : Pt} (h : Sbtw ℝ A E Z) : ∠ A Z B = ∠ B Z E := by
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hE⟩, hEA, hEZ⟩ := h
  have ht : t < 1 := lt_of_le_of_ne ht1 (by rintro rfl; apply hEZ; rw [← hE]; simp)
  rw [angle_comm B Z E]
  unfold EuclideanGeometry.angle
  have : E -ᵥ Z = (1 - t) • (A -ᵥ Z) := by
    rw [← hE, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; module
  rw [this, InnerProductGeometry.angle_smul_left_of_pos _ _ (by linarith)]

lemma lt_iff_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a < b ↔ a ^ 2 < b ^ 2 := by
  constructor
  · intro h; nlinarith
  · intro h; by_contra h'; push Not at h'; nlinarith

lemma nsq (v n : Blind.E3) (c : ℝ) (hn : ‖n‖ = 1) (hv : inner ℝ v n = c) :
    ‖v - c • n‖ ^ 2 = ‖v‖ ^ 2 - c ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, hv, norm_smul, hn, Real.norm_eq_abs, mul_one, sq_abs]; ring

/-- At a fixed height `c` above the eye `A`, horizontal and slant distances are in the same order. -/
lemma key (A X Y n : Blind.E3) (c : ℝ) (hn : ‖n‖ = 1) (hX : inner ℝ (X - A) n = c)
    (hY : inner ℝ (Y - A) n = c) : ‖X - A - c • n‖ < ‖Y - A - c • n‖ ↔ dist A X < dist A Y := by
  rw [dist_comm A X, dist_comm A Y, dist_eq_norm, dist_eq_norm, lt_iff_sq (norm_nonneg _) (norm_nonneg _),
    lt_iff_sq (norm_nonneg _) (norm_nonneg _), nsq _ _ _ hn hX, nsq _ _ _ hn hY]
  constructor <;> intro h <;> linarith

lemma inner_shift (X A n : Blind.E3) (l : ℝ) (hn : ‖n‖ = 1) :
    inner ℝ (X + l • n - A) n = inner ℝ (X - A) n + l := by
  have : X + l • n - A = (X - A) + l • n := by abel
  rw [this, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]; ring

/-- The angle of `x u + w r` with `r` is the complement of its angle with `u` (orthonormal `u`, `r`; `x, w > 0`). -/
lemma compl {u r : Pt} (hu : ‖u‖ = 1) (hr : ‖r‖ = 1) (hur : inner ℝ u r = 0) {x w : ℝ} (hx : 0 < x)
    (hw : 0 < w) :
    InnerProductGeometry.angle (x • u + w • r) r = π / 2 - InnerProductGeometry.angle (x • u + w • r) u := by
  set v := x • u + w • r with hv
  have hvu : inner ℝ v u = x := by
    rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu,
      real_inner_comm u r, hur]; ring
  have hvr : inner ℝ v r = w := by
    rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hr, hur]
    ring
  have hN : ‖v‖ ^ 2 = x ^ 2 + w ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [hv]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hvu, hvr]; ring
  have hN0 : ‖v‖ ≠ 0 := by
    intro h0; rw [h0] at hN; nlinarith
  have hNp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hN0)
  unfold InnerProductGeometry.angle
  rw [hvu, hvr, hu, hr, mul_one, ← Real.arcsin_eq_pi_div_two_sub_arccos,
    Real.arccos_eq_arcsin (by positivity)]
  congr 1
  rw [show 1 - (w / ‖v‖) ^ 2 = (x / ‖v‖) ^ 2 by
    rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 hN0), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hN0)]
    linarith]
  exact Real.sqrt_sq (by positivity)

/-! ## *On Divisions of Figures* -/

theorem c03_equiv : OldestOpen.Listed.r3u04.c03 ↔ OldestOpen.Listed.r3u04.Blind.c03 := Iff.rfl

theorem c04_equiv : OldestOpen.Listed.r3u04.c04 ↔ OldestOpen.Listed.r3u04.Blind.c04 := Iff.rfl

theorem c05_equiv : OldestOpen.Listed.r3u04.c05 ↔ OldestOpen.Listed.r3u04.Blind.c05 := Iff.rfl

theorem c06_equiv : OldestOpen.Listed.r3u04.c06 ↔ OldestOpen.Listed.r3u04.Blind.c06 := Iff.rfl

theorem c07_equiv : OldestOpen.Listed.r3u04.c07 ↔ OldestOpen.Listed.r3u04.Blind.c07 := Iff.rfl

theorem c11_equiv : OldestOpen.Listed.r3u04.c11 ↔ OldestOpen.Listed.r3u04.Blind.c11 := by
  unfold OldestOpen.Listed.r3u04.c11 OldestOpen.Listed.r3u04.Blind.c11 Blind.ParallelCut
  refine forall_congr' fun O => forall_congr' fun R => imp_congr_right fun _ => ?_
  have := chords_iff O R 3 (by norm_num)
  simpa only [Nat.cast_ofNat] using this

theorem c20_equiv : OldestOpen.Listed.r3u04.c20 ↔ OldestOpen.Listed.r3u04.Blind.c20 := by
  unfold OldestOpen.Listed.r3u04.c20 OldestOpen.Listed.r3u04.Blind.c20
  have hsec : ∀ A B G : Pt, Ha.sector A B G = Blind.sector A B G := by
    intro A B G; ext X
    simp only [Ha.sector, Blind.sector, Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_setOf_eq]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨s, t, hs, ht, rfl⟩; exact ⟨s, t, hs, ht, by abel⟩
    · rintro ⟨s, t, hs, ht, h⟩; exact ⟨s, t, hs, ht, by rw [show X = X - B + B by abel, h]; abel⟩
  have hai : ∀ A B G : Pt, dist G B = dist A B →
      (AffineIndependent ℝ ![A, B, G] ↔ (A ≠ B ∧ 0 < ∠ A B G ∧ ∠ A B G < π)) := by
    intro A B G hd
    rw [affineIndependent_iff_not_collinear_set, collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
    constructor
    · intro h; push Not at h
      exact ⟨h.1, lt_of_le_of_ne (angle_nonneg _ _ _) (Ne.symm h.2.2.1),
        lt_of_le_of_ne (angle_le_pi _ _ _) h.2.2.2⟩
    · rintro ⟨h1, h2, h3⟩ (h | h | h | h)
      · exact h1 h
      · rw [h, dist_self, eq_comm, dist_eq_zero] at hd; exact h1 hd
      · linarith
      · linarith
  constructor
  · intro h A B G hAB hd h0 hπ
    obtain ⟨P₁, Q₁, P₂, Q₂, c1, c2, c3, c4, ⟨h1, h2, d1, d2, d3, d4, hc, hx⟩, ha⟩ :=
      h A B G ((hai A B G hd).2 ⟨hAB, h0, hπ⟩) hd
    obtain ⟨hp, hne⟩ := (par_iff h1 h2).1 ⟨hc, hx⟩
    refine ⟨P₁, Q₁, P₂, Q₂, c1, c2, c3, c4, d1, d2, d3, d4, h1, h2, hp, hne, ?_⟩
    rw [between_eq, hsec] at ha; exact ha
  · intro h A B G hai' hd
    obtain ⟨hAB, h0, hπ⟩ := (hai A B G hd).1 hai'
    obtain ⟨P₁, Q₁, P₂, Q₂, c1, c2, c3, c4, d1, d2, d3, d4, h1, h2, hp, hne, ha⟩ := h A B G hAB hd h0 hπ
    obtain ⟨hc, hx⟩ := (par_iff h1 h2).2 ⟨hp, hne⟩
    refine ⟨P₁, Q₁, P₂, Q₂, c1, c2, c3, c4, ⟨h1, h2, d1, d2, d3, d4, hc, hx⟩, ?_⟩
    rw [between_eq, hsec]; exact ha

theorem c21_equiv : OldestOpen.Listed.r3u04.c21 ↔ OldestOpen.Listed.r3u04.Blind.c21 := by
  unfold OldestOpen.Listed.r3u04.c21 OldestOpen.Listed.r3u04.Blind.c21
  constructor
  · intro h A B G hBA hBG h0 h1
    have hAB : A ≠ B := by rintro rfl; rw [dist_self, eq_comm, dist_eq_zero] at hBA; exact hBG hBA
    obtain ⟨A', E, Z, ⟨c, hc, rfl⟩, hd, hs, hEB, hEZ, hs2, hang⟩ := h A B G hAB (Ne.symm hBG) h0 h1
    have hc1 : c = 1 := by
      rw [dist_eq_norm, show B + c • (A - B) - B = c • (A - B) by abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc, ← dist_eq_norm, dist_comm A B, hBA, dist_comm G B] at hd
      have : 0 < dist B G := dist_pos.2 hBG
      have h' : (c - 1) * dist B G = 0 := by linear_combination hd
      rcases mul_eq_zero.1 h' with h0 | h0
      · linarith
      · exact absurd h0 this.ne'
    have hA' : B + c • (A - B) = A := by rw [hc1, one_smul]; abel
    rw [hA'] at hs2
    refine ⟨E, Z, hs, by rw [hEB, dist_comm], hs2, by rw [hEZ, dist_comm], ?_⟩
    rw [angle_sbtw hs2]; exact hang
  · intro h A B G hAB hGB h0 h1
    set k := dist G B / dist A B with hk_def
    have hk : 0 < k := div_pos (dist_pos.2 hGB) (dist_pos.2 hAB)
    have hd : dist (B + k • (A - B)) B = dist G B := by
      rw [dist_eq_norm, show B + k • (A - B) - B = k • (A - B) by abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos hk, ← dist_eq_norm, hk_def, div_mul_cancel₀ _ (dist_pos.2 hAB).ne']
    have hang : ∠ (B + k • (A - B)) B G = ∠ A B G := by
      unfold EuclideanGeometry.angle
      rw [show (B + k • (A - B)) -ᵥ B = k • (A -ᵥ B) by simp,
        InnerProductGeometry.angle_smul_left_of_pos _ _ hk]
    obtain ⟨E, Z, hs, hEB, hs2, hEZ, ha⟩ :=
      h (B + k • (A - B)) B G (by rw [dist_comm, hd, dist_comm]) (Ne.symm hGB) (by rw [hang]; exact h0)
        (by rw [hang]; exact h1)
    refine ⟨B + k • (A - B), E, Z, ⟨k, hk, rfl⟩, hd, hs, by rw [hEB, dist_comm], by rw [hEZ, dist_comm], hs2, ?_⟩
    rw [← angle_sbtw hs2, ha, hang]

/-! ## *Optics* -/

theorem c25_equiv : OldestOpen.Listed.r3u04.c25 ↔ OldestOpen.Listed.r3u04.Blind.c25 := by
  unfold OldestOpen.Listed.r3u04.c25 OldestOpen.Listed.r3u04.Blind.c25
  constructor
  · intro h A B C D E hs1 hs2 hd hE hlt
    obtain ⟨⟨t, ⟨ht0, ht1⟩, hB⟩, hBA, hBC⟩ := id hs1
    obtain ⟨⟨s, ⟨hs0, hs1'⟩, hC⟩, hCB, hCD⟩ := id hs2
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hB hC
    have hs : s ≠ 0 := by rintro rfl; apply hCB; rw [← hC]; simp
    have hBA' : B - A = t • (C - A) := by rw [← hB]; abel
    have hCB' : C - B = (1 - t) • (C - A) := by
      have : C - B = (C - A) - (B - A) := by abel
      rw [this, hBA']; module
    have hDC : s • (D - C) = ((1 - s) * (1 - t)) • (C - A) := by
      have e : s • (D - B) = C - B := by rw [← hC]; abel
      have : s • (D - C) = s • (D - B) - s • (C - B) := by rw [← smul_sub]; congr 1; abel
      rw [this, e, hCB']; module
    have hAC : C - A ≠ 0 := by
      intro h0; rw [h0, smul_zero] at hBA'; exact hBA (sub_eq_zero.1 hBA')
    have hnorm : ‖B - A‖ = ‖D - C‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm B A, dist_comm D C]; exact hd
    have hst : s * t = (1 - s) * (1 - t) := by
      have e1 : ‖s • (D - C)‖ = ‖((1 - s) * (1 - t)) • (C - A)‖ := by rw [hDC]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (lt_of_le_of_ne hs0 (Ne.symm hs)),
        abs_of_nonneg (mul_nonneg (by linarith) (by linarith)), ← hnorm, hBA', norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht0] at e1
      have hpos : 0 < ‖C - A‖ := norm_pos_iff.2 hAC
      have : (s * t - (1 - s) * (1 - t)) * ‖C - A‖ = 0 := by linear_combination e1
      rcases mul_eq_zero.1 this with h0 | h0
      · linear_combination h0
      · exact absurd h0 hpos.ne'
    have hDC' : D - C = B - A :=
      smul_right_injective Pt hs (by rw [hDC, hBA', smul_smul, hst] : s • (D - C) = s • (B - A))
    have hDA : D - A = (t + 1) • (C - A) := by
      have : D - A = (D - C) + (C - A) := by abel
      rw [this, hDC', hBA']; module
    refine h A B C D E (Ne.symm hBA) hs1 (by simp only [vsub_eq_sub]; exact hDC') ?_ hlt
    intro hEl
    apply hE
    obtain ⟨r, hr⟩ := mem_line_iff.1 hEl
    refine mem_line_iff.2 ⟨r * t / (t + 1), ?_⟩
    have : t + 1 ≠ 0 := by linarith
    rw [hr, hBA', hDA]; simp only [smul_smul]; rw [div_mul_cancel₀ _ this]
  · intro h A B C D E hAB hs1 hDC hE hlt
    obtain ⟨⟨t, ⟨ht0, ht1⟩, hB⟩, hBA, hBC⟩ := id hs1
    have hs1c := hs1
    rw [← hB, sbtw_lineMap_iff] at hs1c
    obtain ⟨hAC, ht0', ht1'⟩ := hs1c
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hB
    simp only [vsub_eq_sub] at hDC
    have hBA' : B - A = t • (C - A) := by rw [← hB]; abel
    have hDB : D - B = C - A := by
      have : D - B = (D - C) + (C - B) := by abel
      rw [this, hDC]; abel
    have hBD : B ≠ D := by
      intro e; rw [e, sub_self] at hDB; exact hAC (sub_eq_zero.1 hDB.symm).symm
    have hC : AffineMap.lineMap B D (1 - t) = C := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hDB, ← hB]; module
    have hsbtw : Sbtw ℝ B C D := by
      rw [← hC, sbtw_lineMap_iff]; exact ⟨hBD, Set.mem_Ioo.2 ⟨by linarith, by linarith⟩⟩
    refine h A B C D E hs1 hsbtw ?_ ?_ hlt
    · rw [dist_eq_norm, dist_eq_norm, show C - D = A - B by rw [← neg_sub D C, hDC]; abel]
    · intro hEl
      apply hE
      obtain ⟨r, hr⟩ := mem_line_iff.1 hEl
      have hDA : D - A = (1 + 1 / t) • (B - A) := by
        have : D - A = (D - C) + (C - A) := by abel
        rw [this, hDC, hBA', smul_smul]
        have : t ≠ 0 := ht0'.ne'
        rw [show (1 + 1 / t) * t = t + 1 by field_simp]; module
      exact mem_line_iff.2 ⟨r * (1 + 1 / t), by rw [hr, hDA, smul_smul]⟩

theorem c26_equiv : OldestOpen.Listed.r3u04.c26 ↔ OldestOpen.Listed.r3u04.Blind.c26 := by
  unfold OldestOpen.Listed.r3u04.c26 OldestOpen.Listed.r3u04.Blind.c26
  constructor
  · intro h A B C D E h1 hAB _ h2 h3 h4
    exact h E A B C D h1 h2 h3 hAB h4
  · intro h E A B C D h1 h2 h3 hAB h4
    have hCD : C ≠ D := by
      rintro rfl; rw [dist_self, dist_eq_zero] at h4; exact hAB h4
    exact h A B C D E h1 hAB hCD h2 h3 h4

theorem c27_equiv : OldestOpen.Listed.r3u04.c27 ↔ OldestOpen.Listed.r3u04.Blind.c27 := by
  unfold OldestOpen.Listed.r3u04.c27 OldestOpen.Listed.r3u04.Blind.c27
  constructor
  · intro h A n X Y c hn hc hX hY hd
    rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_right]
    have e : ∀ Z : Blind.E3, Z - A + c • n = Z - A - (-c) • n := fun Z => by rw [neg_smul, sub_neg_eq_add]
    rw [e, e] at hd
    have := h n A X Y c hn hc hX hY ((key A X Y n (-c) hn hX hY).1 hd)
    unfold Hb.tilt at this
    linarith
  · intro h up A P Q c hn hc hP hQ hd
    have e : ∀ Z : Blind.E3, Z - A + c • up = Z - A - (-c) • up := fun Z => by rw [neg_smul, sub_neg_eq_add]
    have := h A up P Q c hn hc hP hQ (by rw [e, e]; exact (key A P Q up (-c) hn hP hQ).2 hd)
    rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_right] at this
    unfold Hb.tilt
    linarith

theorem c28_equiv : OldestOpen.Listed.r3u04.c28 ↔ OldestOpen.Listed.r3u04.Blind.c28 := by
  unfold OldestOpen.Listed.r3u04.c28 OldestOpen.Listed.r3u04.Blind.c28
  constructor
  · intro h A n X Y c hn hc hX hY hd
    exact h n A X Y c hn hc hX hY ((key A X Y n c hn hX hY).1 hd)
  · intro h up A P Q c hn hc hP hQ hd
    exact h A up P Q c hn hc hP hQ ((key A P Q up c hn hP hQ).2 hd)

theorem c29_equiv : OldestOpen.Listed.r3u04.c29 ↔ OldestOpen.Listed.r3u04.Blind.c29 := by
  unfold OldestOpen.Listed.r3u04.c29 OldestOpen.Listed.r3u04.Blind.c29
  constructor
  · intro h u r w x₁ x₂ hu hr hur hx1 hx12
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu; exact zero_ne_one hu
    have hr0 : r ≠ 0 := fun h0 => by rw [h0, norm_zero] at hr; exact zero_ne_one hr
    have e : ∀ (a : ℝ) (m : Pt), (0 : Pt) + m + a • u - 0 = a • u + m := fun a m => by abel
    constructor
    · intro hw
      have hm := h 0 u (w • r) x₁ x₂ hu0 (smul_ne_zero hw.ne' hr0)
        (by rw [real_inner_smul_left, real_inner_comm u r, hur, mul_zero]) hx1 hx12
      rw [e, e] at hm
      have k1 := compl hu hr hur hx1 hw
      have k2 := compl hu hr hur (show 0 < x₂ by linarith) hw
      rw [k1, k2]; linarith
    · intro hw
      have hr' : ‖-r‖ = 1 := by rw [norm_neg, hr]
      have hur' : inner ℝ u (-r) = 0 := by rw [inner_neg_right, hur, neg_zero]
      have hm := h 0 u ((-w) • (-r)) x₁ x₂ hu0 (smul_ne_zero (neg_ne_zero.2 hw.ne) (neg_ne_zero.2 hr0))
        (by rw [real_inner_smul_left, inner_neg_left, real_inner_comm u r, hur]; ring) hx1 hx12
      rw [e, e] at hm
      have hrw : ∀ x : ℝ, x • u + w • r = x • u + (-w) • (-r) := fun x => by rw [neg_smul_neg]
      rw [hrw x₁, hrw x₂]
      have k1 := InnerProductGeometry.angle_neg_right (x₁ • u + (-w) • (-r)) r
      have k2 := InnerProductGeometry.angle_neg_right (x₂ • u + (-w) • (-r)) r
      have k3 := compl hu hr' hur' hx1 (by linarith : 0 < -w)
      have k4 := compl hu hr' hur' (by linarith : 0 < x₂) (by linarith : 0 < -w)
      linarith
  · intro h E f n t₁ t₂ hf hn hnf ht1 ht12
    have ha : 0 < ‖f‖ := norm_pos_iff.2 hf
    have hb : 0 < ‖n‖ := norm_pos_iff.2 hn
    have hu : ‖‖f‖⁻¹ • f‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
    have hr : ‖‖n‖⁻¹ • n‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb.ne']
    have hur : inner ℝ (‖f‖⁻¹ • f) (‖n‖⁻¹ • n) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm n f, hnf]; ring
    have hv : ∀ t : ℝ, E + n + t • f - E = (t * ‖f‖) • (‖f‖⁻¹ • f) + ‖n‖ • (‖n‖⁻¹ • n) := by
      intro t
      rw [smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one, mul_inv_cancel₀ hb.ne', one_smul]
      abel
    have hf' : ∀ v : Pt, InnerProductGeometry.angle v f = InnerProductGeometry.angle v (‖f‖⁻¹ • f) :=
      fun v => (InnerProductGeometry.angle_smul_right_of_pos v f (inv_pos.2 ha)).symm
    rw [hv, hv, hf', hf']
    obtain ⟨hpos, -⟩ := h (‖f‖⁻¹ • f) (‖n‖⁻¹ • n) ‖n‖ (t₁ * ‖f‖) (t₂ * ‖f‖) hu hr hur (mul_pos ht1 ha)
      (mul_lt_mul_of_pos_right ht12 ha)
    have := hpos hb
    rw [compl hu hr hur (mul_pos ht1 ha) hb, compl hu hr hur (mul_pos (lt_trans ht1 ht12) ha) hb] at this
    linarith

theorem c30_equiv : OldestOpen.Listed.r3u04.c30 ↔ OldestOpen.Listed.r3u04.Blind.c30 := by
  unfold OldestOpen.Listed.r3u04.c30 OldestOpen.Listed.r3u04.Blind.c30
  constructor
  · intro h A n X Y c l hn hl hlc hX hY hd
    have hX' : inner ℝ (X + l • n - A) n = l - c := by rw [inner_shift _ _ _ _ hn, hX]; ring
    have hY' : inner ℝ (Y + l • n - A) n = l - c := by rw [inner_shift _ _ _ _ hn, hY]; ring
    have e : ∀ Z : Blind.E3, Z + l • n - A - (l - c) • n = Z - A + c • n := fun Z => by rw [sub_smul]; abel
    have hd' : dist A (X + l • n) < dist A (Y + l • n) := by
      rw [← key A _ _ n (l - c) hn hX' hY', e, e]; exact hd
    have hYX : inner ℝ (Y - X) n = 0 := by
      rw [show Y - X = (Y - A) - (X - A) by abel, inner_sub_left, hX, hY, sub_self]
    have := h n A X Y l hn hl hYX (by rw [hX']; linarith) hd'
    unfold Hb.tilt at this
    rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_right]
    linarith
  · intro h up H B₁ B₂ l hn hl h0 hlt hd
    set c := -inner ℝ (B₁ - H) up with hc
    have h1 : inner ℝ (B₁ - H) up = -c := by rw [hc, neg_neg]
    have h2 : inner ℝ (B₂ - H) up = -c := by
      rw [show B₂ - H = (B₂ - B₁) + (B₁ - H) by abel, inner_add_left, h0, h1, zero_add]
    have hX' : inner ℝ (B₁ + l • up - H) up = l - c := by rw [inner_shift _ _ _ _ hn, h1]; ring
    have hY' : inner ℝ (B₂ + l • up - H) up = l - c := by rw [inner_shift _ _ _ _ hn, h2]; ring
    have e : ∀ Z : Blind.E3, Z + l • up - H - (l - c) • up = Z - H + c • up := fun Z => by
      rw [sub_smul]; abel
    have hlc : l < c := by rw [hX'] at hlt; linarith
    have := h H up B₁ B₂ c l hn hl hlc h1 h2 (by rw [← e, ← e]; exact (key H _ _ up (l - c) hn hX' hY').2 hd)
    rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_right] at this
    unfold Hb.tilt
    linarith

theorem c31_equiv : OldestOpen.Listed.r3u04.c31 ↔ OldestOpen.Listed.r3u04.Blind.c31 := by
  unfold OldestOpen.Listed.r3u04.c31 OldestOpen.Listed.r3u04.Blind.c31
  constructor
  · intro h A n X Y c l hn hl hlc hX hY hd
    have sh : ∀ Z : Blind.E3, Z - l • n = Z + (-l) • n := fun Z => by rw [neg_smul, sub_eq_add_neg]
    have hX' : inner ℝ (X - l • n - A) n = c - l := by rw [sh, inner_shift _ _ _ _ hn, hX]; ring
    have hY' : inner ℝ (Y - l • n - A) n = c - l := by rw [sh, inner_shift _ _ _ _ hn, hY]; ring
    have e : ∀ Z : Blind.E3, Z - l • n - A - (c - l) • n = Z - A - c • n := fun Z => by rw [sub_smul]; abel
    have hYX : inner ℝ ((Y - l • n) - (X - l • n)) n = 0 := by
      rw [show (Y - l • n) - (X - l • n) = (Y - A) - (X - A) by abel, inner_sub_left, hX, hY, sub_self]
    exact h n A (X - l • n) (Y - l • n) l hn hl hYX (by rw [hX']; linarith)
      (by rw [← key A _ _ n (c - l) hn hX' hY', e, e]; exact hd)
  · intro h up H B₁ B₂ l hn hl h0 hpos hd
    set k := inner ℝ (B₁ - H) up with hk
    have h2 : inner ℝ (B₂ - H) up = k := by
      rw [show B₂ - H = (B₂ - B₁) + (B₁ - H) by abel, inner_add_left, h0, zero_add]
    have hX : inner ℝ (B₁ + l • up - H) up = k + l := by rw [inner_shift _ _ _ _ hn]
    have hY : inner ℝ (B₂ + l • up - H) up = k + l := by rw [inner_shift _ _ _ _ hn, h2]
    have e : ∀ Z : Blind.E3, Z + l • up - H - (k + l) • up = Z - H - k • up := fun Z => by rw [add_smul]; abel
    have c1 : ∀ Z : Blind.E3, Z + l • up - l • up = Z := fun Z => add_sub_cancel_right Z (l • up)
    have := h H up (B₁ + l • up) (B₂ + l • up) (k + l) l hn hl (by linarith) hX hY
      (by rw [e, e]; exact (key H B₁ B₂ up k hn rfl h2).2 hd)
    rw [c1, c1] at this
    exact this

theorem c36_equiv : OldestOpen.Listed.r3u04.c36 ↔ OldestOpen.Listed.r3u04.Blind.c36 := Iff.rfl

theorem c37_equiv : OldestOpen.Listed.r3u04.c37 ↔ OldestOpen.Listed.r3u04.Blind.c37 := by
  unfold OldestOpen.Listed.r3u04.c37 OldestOpen.Listed.r3u04.Blind.c37
  constructor
  · intro h A B D E Z h1 h2 h3 h4 h5 h6
    exact h A D E B Z h1 h5 h2 h4.symm h6 (by rw [angle_comm]; exact h3)
  · intro h A D E B Z h1 h5 h2 h4 h6 h3
    exact h A B D E Z h1 h2 (by rw [angle_comm]; exact h3) h4.symm h5 h6

theorem c35_equiv : OldestOpen.Listed.r3u04.c35 ↔ OldestOpen.Listed.r3u04.Blind.c35 := by
  unfold OldestOpen.Listed.r3u04.c35 OldestOpen.Listed.r3u04.Blind.c35
  constructor
  · intro h A B D E Z hAB hBD hB hs hZE hE hZ
    have hw : Wbtw ℝ D Z A := mem_segment_iff_wbtw.1 hZ
    obtain ⟨⟨t, -, hEt⟩, hED, -⟩ := id hs
    have hsc := hs
    rw [← hEt, sbtw_lineMap_iff] at hsc
    obtain ⟨-, ht0, ht1⟩ := hsc
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hEt
    have hZD : Z ≠ D := by
      intro e; rw [e, angle_self_of_ne hED.symm] at hE
      linarith [Real.pi_pos]
    have hZA : Z ≠ A := by
      intro e; rw [e] at hE
      have i1 := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hB
      have i2 := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hE
      simp only [vsub_eq_sub] at i1 i2
      rw [show A - E = (A - B) + (1 - t) • (B - D) by rw [← hEt]; module,
        show D - E = (-t) • (B - D) by rw [← hEt]; module] at i2
      rw [show D - B = (-1 : ℝ) • (B - D) by module] at i1
      simp only [inner_add_left, real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq] at i1 i2
      have hw' : 0 < ‖B - D‖ := norm_pos_iff.2 (sub_ne_zero.2 hBD)
      have hp : 0 < (1 - t) * t * ‖B - D‖ ^ 2 := mul_pos (mul_pos (by linarith) ht0) (pow_pos hw' 2)
      have : (1 - t) * t * ‖B - D‖ ^ 2 = 0 := by linear_combination (-1) * i2 + t * i1
      exact absurd this hp.ne'
    have := h A B D E Z hAB hs ⟨hw, hZD, hZA⟩ hB hE
    rwa [dist_comm Z E] at this
  · intro h A B Δ E Z hAB hs hsZ hB hE
    obtain ⟨⟨t, -, hEt⟩, -, -⟩ := id hs
    obtain ⟨⟨s, -, hZs⟩, -, -⟩ := id hsZ
    have hsc := hs
    have hsZc := hsZ
    rw [← hEt, sbtw_lineMap_iff] at hsc
    rw [← hZs, sbtw_lineMap_iff] at hsZc
    obtain ⟨hΔB, -, -⟩ := hsc
    obtain ⟨-, hs0, -⟩ := hsZc
    have hZE : Z ≠ E := by
      intro hZE
      rw [← hEt, ← hZs, AffineMap.lineMap_apply, AffineMap.lineMap_apply] at hZE
      simp only [vsub_eq_sub, vadd_eq_add] at hZE
      have hv : s • (A - Δ) = t • (B - Δ) := add_right_cancel hZE
      have i1 := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hB
      simp only [vsub_eq_sub] at i1
      have k : s • (A - B) = (t - s) • (B - Δ) := by
        calc s • (A - B) = s • (A - Δ) - s • (B - Δ) := by module
          _ = (t - s) • (B - Δ) := by rw [hv]; module
      have i2 : inner ℝ (s • (A - B)) (Δ - B) = 0 := by rw [real_inner_smul_left, i1, mul_zero]
      rw [k, real_inner_smul_left, show Δ - B = -(B - Δ) by abel, inner_neg_right,
        real_inner_self_eq_norm_sq] at i2
      have hw' : 0 < ‖B - Δ‖ := norm_pos_iff.2 (sub_ne_zero.2 hΔB.symm)
      have hts : t = s := by
        have : (t - s) * ‖B - Δ‖ ^ 2 = 0 := by linear_combination -i2
        rcases mul_eq_zero.1 this with h0 | h0
        · linarith
        · exact absurd h0 (pow_pos hw' 2).ne'
      rw [hts] at hv
      have := smul_right_injective Pt hs0.ne' hv
      exact hAB (sub_left_injective this)
    have := h A B Δ E Z hAB hΔB.symm hB hs hZE hE (mem_segment_iff_wbtw.2 hsZ.wbtw)
    rwa [dist_comm E Z] at this

lemma cross_ne_of_ai {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : Ha.cross (b - a) (c - a) ≠ 0 := by
  rw [affineIndependent_iff_not_collinear_set] at h
  intro h0; apply h
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  by_cases hab : a = b
  · subst hab
    refine ⟨c - a, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · obtain ⟨r, hr⟩ := (mem_line_iff).1 ((mem_line_det hab).2 h0)
    refine ⟨b - a, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨r, by rw [hr]; simp [add_comm]⟩

theorem c38_equiv : OldestOpen.Listed.r3u04.c38 ↔ OldestOpen.Listed.r3u04.Blind.c38 := by
  unfold OldestOpen.Listed.r3u04.c38 OldestOpen.Listed.r3u04.Blind.c38
  have hset : ∀ A B C : Pt, ({C, A, B} : Set Pt) = {A, B, C} := by
    intro A B C; ext X; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  constructor
  · intro h A B C D E hai hD hE hp
    rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair] at hp
    have hm : D -ᵥ E ∈ Submodule.span ℝ {A -ᵥ B} := by rw [← hp]; exact Submodule.mem_span_singleton_self _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
    simp only [vsub_eq_sub] at ha
    refine h A B C D E a ?_ hD hE.wbtw ?_
    · rw [hset]; exact (affineIndependent_iff_not_collinear_set).1 hai
    · rw [show E - D = -(D - E) by abel, ← ha]; module
  · intro h A B Γ Δ E k hnc hD hE hk
    have hai : AffineIndependent ℝ ![Γ, A, B] := (affineIndependent_iff_not_collinear_set).2 hnc
    have hai' : AffineIndependent ℝ ![A, B, Γ] :=
      (affineIndependent_iff_not_collinear_set).2 (by rw [← hset]; exact hnc)
    have hd := cross_ne_of_ai hai
    obtain ⟨⟨s, -, hDs⟩, -, -⟩ := id hD
    have hDc := hD
    rw [← hDs, sbtw_lineMap_iff] at hDc
    obtain ⟨-, hs0, hs1⟩ := hDc
    obtain ⟨t, ⟨ht0, ht1⟩, hEt⟩ := id hE
    have hk' := hk
    rw [← hDs, ← hEt] at hk'
    have e0 := congrArg (fun v : Pt => v 0) hk'
    have e1 := congrArg (fun v : Pt => v 1) hk'
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] at e0 e1
    simp only [Ha.cross, PiLp.sub_apply] at hd
    have htk : (t - k) * ((A 0 - Γ 0) * (B 1 - Γ 1) - (A 1 - Γ 1) * (B 0 - Γ 0)) = 0 := by
      linear_combination (A 0 - Γ 0) * e1 - (A 1 - Γ 1) * e0
    have hsk : (s - k) * ((A 0 - Γ 0) * (B 1 - Γ 1) - (A 1 - Γ 1) * (B 0 - Γ 0)) = 0 := by
      linear_combination (B 0 - Γ 0) * e1 - (B 1 - Γ 1) * e0
    have htk' : t = k := by
      rcases mul_eq_zero.1 htk with h0 | h0
      · linarith
      · exact absurd h0 hd
    have hsk' : s = k := by
      rcases mul_eq_zero.1 hsk with h0 | h0
      · linarith
      · exact absurd h0 hd
    have hk0 : k ≠ 0 := by rw [← hsk']; exact hs0.ne'
    have hΓB : Γ ≠ B := fun e => hd (by rw [e]; ring)
    have hsb : Sbtw ℝ Γ E B := by
      rw [← hEt, sbtw_lineMap_iff]; exact ⟨hΓB, Set.mem_Ioo.2 ⟨by linarith, by linarith⟩⟩
    have hpar : (line[ℝ, Δ, E]).Parallel (line[ℝ, A, B]) := by
      rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair,
        show Δ -ᵥ E = k • (A -ᵥ B) by
          simp only [vsub_eq_sub]; rw [show Δ - E = -(E - Δ) by abel, hk]; module,
        Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hk0)]
    exact h A B Γ Δ E hai' hD hsb hpar

/-! ## Statements rewritten to the independent form (fix pass) -/

theorem c10_equiv : OldestOpen.Listed.r3u04.c10 ↔ OldestOpen.Listed.r3u04.Blind.c10 := Iff.rfl

theorem c22_equiv : OldestOpen.Listed.r3u04.c22 ↔ OldestOpen.Listed.r3u04.Blind.c22 := Iff.rfl

theorem c40_equiv : OldestOpen.Listed.r3u04.c40 ↔ OldestOpen.Listed.r3u04.Blind.c40 := Iff.rfl

theorem c41_equiv : OldestOpen.Listed.r3u04.c41 ↔ OldestOpen.Listed.r3u04.Blind.c41 := Iff.rfl

theorem c43_equiv : OldestOpen.Listed.r3u04.c43 ↔ OldestOpen.Listed.r3u04.Blind.c43 := Iff.rfl

theorem c44_equiv : OldestOpen.Listed.r3u04.c44 ↔ OldestOpen.Listed.r3u04.Blind.c44 := Iff.rfl

theorem c45_equiv : OldestOpen.Listed.r3u04.c45 ↔ OldestOpen.Listed.r3u04.Blind.c45 := Iff.rfl

theorem c47_equiv : OldestOpen.Listed.r3u04.c47 ↔ OldestOpen.Listed.r3u04.Blind.c47 := Iff.rfl

theorem c48_equiv : OldestOpen.Listed.r3u04.c48 ↔ OldestOpen.Listed.r3u04.Blind.c48 := Iff.rfl

theorem c49_equiv : OldestOpen.Listed.r3u04.c49 ↔ OldestOpen.Listed.r3u04.Blind.c49 := Iff.rfl

theorem c50_equiv : OldestOpen.Listed.r3u04.c50 ↔ OldestOpen.Listed.r3u04.Blind.c50 := Iff.rfl

end OldestOpen.Listed.r3u04.Fid
