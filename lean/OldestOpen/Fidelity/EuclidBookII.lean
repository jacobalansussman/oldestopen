import OldestOpen.Euclid.BookII
import OldestOpen.Fidelity.EuclidBookIIBlind

/-!
# Euclid, *Elements* Book II: equivalence of the two formalizations

For each entry `OldestOpen.Euclid.BookII.<Name>` and its blind restatement `OldestOpen.Euclid.BookII.Blind.<Name>`
we prove `<Name>_equiv : OldestOpen.Euclid.BookII.<Name> ↔ OldestOpen.Euclid.BookII.Blind.<Name>` by turning one
statement into the other (relabelling, converting hypotheses and conclusions), never by proving either side true.

Not proved: `Prop14`. The blind statement takes any finite family of non-degenerate triangles, overlapping or not;
the main statement requires pairwise disjoint interiors (as in I.45). The blind one says more as stated, and turning
the main one into it would need a triangulation of overlapping triangles.
-/

namespace OldestOpen.Euclid.BookII

open EuclideanGeometry Real Affine
open OldestOpen.Euclid.BookI.Prop43to46Aux OldestOpen.Euclid.BookI.Prop47to48Aux

/-! ## Helpers -/

/-- "Bisected at `C`" in the main form is `C` being the midpoint. -/
private lemma bisect_iff {A B C : Pt} (hAB : A ≠ B) :
    (Sbtw ℝ A C B ∧ dist A C = dist C B) ↔ C = midpoint ℝ A B := by
  constructor
  · rintro ⟨h, hd⟩
    have hs := h.wbtw.dist_add_dist
    exact eq_midpoint_of_dist_eq_half (by linarith) (by linarith)
  · rintro rfl
    exact ⟨sbtw_midpoint_of_ne ℝ hAB, by rw [dist_left_midpoint, dist_midpoint_right]⟩

/-- The main file's square form (equilateral, four right angles). -/
private def MSq (p q r s : Pt) : Prop :=
  dist p q = dist q r ∧ dist q r = dist r s ∧ dist r s = dist s p ∧
    ∠ s p q = π / 2 ∧ ∠ p q r = π / 2 ∧ ∠ q r s = π / 2 ∧ ∠ r s p = π / 2

private lemma msq_of_isSquare {p q r s : Pt} (h : Blind.IsSquare p q r s) : MSq p q r s := by
  obtain ⟨-, hr, hd, hi⟩ := h
  rw [vsub_eq_sub, vsub_eq_sub] at hr
  have hr' : r = q + (s - p) := by rw [← hr]; abel
  subst hr'
  rw [vsub_eq_sub, vsub_eq_sub, inner2] at hi
  have hd2 : dist p q ^ 2 = dist p s ^ 2 := by rw [hd]
  rw [dist_sq2, dist_sq2] at hd2
  simp only [PiLp.sub_apply] at hi
  refine ⟨dist_eq_of_sq ?_, dist_eq_of_sq ?_, dist_eq_of_sq ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | rw [dist_sq2, dist_sq2]
    | rw [angle_eq_pi_div_two_iff_coord]
    simp only [PiLp.add_apply, PiLp.sub_apply]
  · linear_combination hd2
  · linear_combination -hd2
  · linear_combination hd2
  · linear_combination hi
  · linear_combination -hi
  · linear_combination hi
  · linear_combination -hi

private lemma isSquare_of_msq {p q r s : Pt} (h : MSq p q r s) (hpq : p ≠ q) : Blind.IsSquare p q r s := by
  obtain ⟨h1, h2, h3, hP, hQ, -, -⟩ := h
  have hP' := (angle_eq_pi_div_two_iff_coord _ _ _).1 hP
  have hQ' := (angle_eq_pi_div_two_iff_coord _ _ _).1 hQ
  have h1' : dist p q ^ 2 = dist r s ^ 2 := by rw [h1.trans h2]
  rw [dist_sq_coord, dist_sq_coord] at h1'
  have key : (r 0 - q 0 - s 0 + p 0) ^ 2 + (r 1 - q 1 - s 1 + p 1) ^ 2 = 0 := by
    linear_combination (-1 : ℝ) * h1' + 2 * hQ' + 2 * hP'
  have k0 : r 0 - q 0 - s 0 + p 0 = 0 := by
    nlinarith [sq_nonneg (r 0 - q 0 - s 0 + p 0), sq_nonneg (r 1 - q 1 - s 1 + p 1)]
  have k1 : r 1 - q 1 - s 1 + p 1 = 0 := by
    nlinarith [sq_nonneg (r 0 - q 0 - s 0 + p 0), sq_nonneg (r 1 - q 1 - s 1 + p 1)]
  refine ⟨hpq, ?_, ?_, ?_⟩
  · rw [vsub_eq_sub, vsub_eq_sub]; exact ext2 (by simp; linarith) (by simp; linarith)
  · rw [h1.trans (h2.trans h3), dist_comm]
  · rw [vsub_eq_sub, vsub_eq_sub, inner2]; simp only [PiLp.sub_apply]; linear_combination hP'

/-- If `b - a = k • (d - c)` with `k ≠ 0`, the lines `ab` and `cd` are parallel. -/
private lemma par_of_smul {a b c d : Pt} {k : ℝ} (hk : k ≠ 0) (h : b - a = k • (d - c)) :
    line[ℝ, a, b] ∥ line[ℝ, c, d] := by
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair,
    vsub_eq_sub, vsub_eq_sub, show a - b = k • (c - d) by rw [← neg_sub b a, h]; module,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hk)]

/-! ## II.1

The main file cuts the line at `P 0, …, P n` (`0 < n`), each `P (i+1)` on the segment from `P i` to the end `P n`
and distinct from `P i`; the blind file gives points `p 0, …, p (n+1)` with every ordered triple strictly between.
For at least two segments the hypotheses are the same configuration (each implies the other); for a single segment
the blind statement's sum has one term and both sides are literally equal. -/

theorem Prop01_equiv : OldestOpen.Euclid.BookII.Prop01 ↔
    OldestOpen.Euclid.BookII.Blind.Prop01 := by
  constructor
  · intro hm a b n p hp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    let q : ℕ → Pt := fun i => if h : i < n + 2 then p ⟨i, h⟩ else p (Fin.last (n + 1))
    have hq : ∀ i (h : i < n + 2), q i = p ⟨i, h⟩ := fun i h => by simp [q, h]
    have hp' : ∀ i j k, i < j → j < k → (hk : k < n + 2) → Sbtw ℝ (q i) (q j) (q k) := by
      intro i j k hij hjk hk
      rw [hq i (by omega), hq j (by omega), hq k hk]
      exact hp _ _ _ (Fin.mk_lt_mk.2 hij) (Fin.mk_lt_mk.2 hjk)
    have H := hm a b (n + 1) q (Nat.succ_pos n) (by
      intro i hi
      by_cases h : i + 1 < n + 1
      · have := hp' i (i + 1) (n + 1) (by omega) h (by omega)
        exact ⟨this.left_ne, this.wbtw⟩
      · have hi' : i = n := by omega
        subst hi'
        exact ⟨(hp' 0 _ _ hn (Nat.lt_succ_self _) (by omega)).ne_right, wbtw_self_right _ _ _⟩)
    rw [hq 0 (by omega), hq (n + 1) (by omega), ← Fin.sum_univ_eq_sum_range] at H
    refine H.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [hq (i : ℕ) (by omega), hq ((i : ℕ) + 1) (by omega)]
    rfl
  · intro hb X Y n P hn hP
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hw : ∀ i j, i ≤ j → j ≤ m + 1 → Wbtw ℝ (P i) (P j) (P (m + 1)) := by
      intro i j hij hj
      induction j, hij using Nat.le_induction with
      | base => exact wbtw_self_left _ _ _
      | succ j hij ih => exact (ih (by omega)).trans_right (hP j (by omega)).2
    have hlt : ∀ i j, i < j → j ≤ m + 1 → dist (P j) (P (m + 1)) < dist (P i) (P (m + 1)) := by
      intro i j hij hj
      induction j, hij using Nat.le_induction with
      | base =>
        have := (hP i (by omega)).2.dist_add_dist
        have := dist_pos.2 (hP i (by omega)).1
        linarith
      | succ j hij ih =>
        have := (hP j (by omega)).2.dist_add_dist
        have := dist_pos.2 (hP j (by omega)).1
        linarith [ih (by omega)]
    have H := hb X Y m (fun i => P i) (by
      intro i j k hij hjk
      have hij' : (i : ℕ) < j := hij
      have hjk' : (j : ℕ) < k := hjk
      have hk : (k : ℕ) ≤ m + 1 := by omega
      refine ⟨(hw i j hij'.le (by omega)).trans_right_left (hw j k hjk'.le hk), ?_, ?_⟩
      · intro h; have := hlt i j hij' (by omega); rw [h] at this; exact lt_irrefl _ this
      · intro h; have := hlt j k hjk' hk; rw [h] at this; exact lt_irrefl _ this)
    simp only [Fin.val_zero, Fin.val_last, Fin.val_castSucc, Fin.val_succ] at H
    rw [H, ← Fin.sum_univ_eq_sum_range (fun i => dist X Y * dist (P i) (P (i + 1)))]

/-! ## II.2–II.4, II.7, II.8, II.11–II.13: the same statements up to names and notation -/

theorem Prop02_equiv : OldestOpen.Euclid.BookII.Prop02 ↔
    OldestOpen.Euclid.BookII.Blind.Prop02 := Iff.rfl
theorem Prop04_equiv : OldestOpen.Euclid.BookII.Prop04 ↔
    OldestOpen.Euclid.BookII.Blind.Prop04 := Iff.rfl
theorem Prop07_equiv : OldestOpen.Euclid.BookII.Prop07 ↔
    OldestOpen.Euclid.BookII.Blind.Prop07 := Iff.rfl
theorem Prop08_equiv : OldestOpen.Euclid.BookII.Prop08 ↔
    OldestOpen.Euclid.BookII.Blind.Prop08 := Iff.rfl
theorem Prop11_equiv : OldestOpen.Euclid.BookII.Prop11 ↔
    OldestOpen.Euclid.BookII.Blind.Prop11 := Iff.rfl
theorem Prop12_equiv : OldestOpen.Euclid.BookII.Prop12 ↔
    OldestOpen.Euclid.BookII.Blind.Prop12 := Iff.rfl
theorem Prop13_equiv : OldestOpen.Euclid.BookII.Prop13 ↔
    OldestOpen.Euclid.BookII.Blind.Prop13 := Iff.rfl

/-- II.3: the main file's chosen segment is `CB`, the blind file's `AC`; swap `A` and `B`. -/
theorem Prop03_equiv : OldestOpen.Euclid.BookII.Prop03 ↔
    OldestOpen.Euclid.BookII.Blind.Prop03 := by
  constructor
  · intro hm a b c h
    have := hm b a c h.symm
    rw [dist_comm b a, dist_comm c a, dist_comm b c] at this
    linear_combination this
  · intro hb A B C h
    have := hb B A C h.symm
    rw [dist_comm B A, dist_comm B C, dist_comm C A] at this
    linear_combination this

/-! ## II.5, II.6, II.9, II.10: "bisected" is the midpoint -/

theorem Prop05_equiv : OldestOpen.Euclid.BookII.Prop05 ↔
    OldestOpen.Euclid.BookII.Blind.Prop05 := by
  constructor
  · intro hm a b c d hc hd hdc hab
    obtain ⟨h1, h2⟩ := (bisect_iff hab).2 hc
    exact hm a b c d h1 h2 hd hdc
  · intro hb A B C D h1 h2 hd hdc
    exact hb A B C D ((bisect_iff hd.left_ne_right).1 ⟨h1, h2⟩) hd hdc hd.left_ne_right

theorem Prop09_equiv : OldestOpen.Euclid.BookII.Prop09 ↔
    OldestOpen.Euclid.BookII.Blind.Prop09 := by
  constructor
  · intro hm a b c d hc hd hdc hab
    obtain ⟨h1, h2⟩ := (bisect_iff hab).2 hc
    exact hm a b c d h1 h2 hd hdc
  · intro hb A B C D h1 h2 hd hdc
    exact hb A B C D ((bisect_iff hd.left_ne_right).1 ⟨h1, h2⟩) hd hdc hd.left_ne_right

theorem Prop06_equiv : OldestOpen.Euclid.BookII.Prop06 ↔
    OldestOpen.Euclid.BookII.Blind.Prop06 := by
  constructor
  · intro hm a b c d hc hd
    obtain ⟨h1, h2⟩ := (bisect_iff hd.left_ne).2 hc
    exact hm a b c d h1 h2 hd
  · intro hb A B C D h1 h2 hd
    exact hb A B C D ((bisect_iff hd.left_ne).1 ⟨h1, h2⟩) hd

theorem Prop10_equiv : OldestOpen.Euclid.BookII.Prop10 ↔
    OldestOpen.Euclid.BookII.Blind.Prop10 := by
  constructor
  · intro hm a b c d hc hd
    obtain ⟨h1, h2⟩ := (bisect_iff hd.left_ne).2 hc
    exact hm a b c d h1 h2 hd
  · intro hb A B C D h1 h2 hd
    exact hb A B C D ((bisect_iff hd.left_ne).1 ⟨h1, h2⟩) hd

/-! ## II.4 porism

The square conditions agree (`msq_of_isSquare`, `isSquare_of_msq`). The main file places the corner `K` of the
parallelogram strictly between `A` and `C` and gives the parallelogram by `EK ∥ AD`, `HK ∥ AB`; the blind file
takes `g` weakly between `a` and `c`, gives the parallelogram by `g - e = f - a`, and asks `e ≠ a`. Under the
square, these single out the same parallelograms (`E`, `H`, `K` at the same parameter `t` along `AB`, `AD`, `AC`),
except that the blind file also allows `g = c`, the whole square itself, where its conclusion is the hypothesis. -/

theorem Prop04Cor_equiv : OldestOpen.Euclid.BookII.Prop04Cor ↔
    OldestOpen.Euclid.BookII.Blind.Prop04Cor := by
  constructor
  · intro hm a b c d e f g hsq he hf hg hgef hea
    have hsq' := hsq
    obtain ⟨hab, hcb, hd, hi⟩ := hsq'
    rw [vsub_eq_sub, vsub_eq_sub] at hcb hgef
    have hc : c = b + (d - a) := by rw [← hcb]; abel
    rw [vsub_eq_sub, vsub_eq_sub, inner2] at hi
    simp only [PiLp.sub_apply] at hi
    have hd2 : dist a b ^ 2 = dist a d ^ 2 := by rw [hd]
    rw [dist_sq2, dist_sq2] at hd2
    have hN := nsq_pos hab
    obtain ⟨r, rfl⟩ := mem_line_iff.1 he
    obtain ⟨s, rfl⟩ := mem_line_iff.1 hf
    obtain ⟨t, ht, rfl⟩ := hg
    subst hc
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hgef ⊢
    have g0 := congrArg (fun p : Pt => p 0) hgef
    have g1 := congrArg (fun p : Pt => p 1) hgef
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at g0 g1
    set Δ := (b 0 - a 0) * (d 1 - a 1) - (b 1 - a 1) * (d 0 - a 0) with hΔ
    have hΔsq : Δ ^ 2 = ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) ^ 2 := by
      rw [hΔ]; linear_combination (-(((b 0 - a 0) * (d 0 - a 0) + (b 1 - a 1) * (d 1 - a 1)))) * hi +
        (-((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)) * hd2
    have hΔ0 : Δ ≠ 0 := by
      intro h0; rw [h0] at hΔsq; nlinarith
    have hr : r = t := by
      have : (t - r) * Δ = 0 := by rw [hΔ]; linear_combination (d 1 - a 1) * g0 - (d 0 - a 0) * g1
      have := (mul_eq_zero.1 this).resolve_right hΔ0; linarith
    have hs : s = t := by
      have : (t - s) * Δ = 0 := by rw [hΔ]; linear_combination (b 0 - a 0) * g1 - (b 1 - a 1) * g0
      have := (mul_eq_zero.1 this).resolve_right hΔ0; linarith
    rw [hr] at hea; rw [hr, hs]
    have ht0 : t ≠ 0 := by rintro rfl; simp at hea
    by_cases ht1 : t = 1
    · subst ht1
      rw [show a + (1:ℝ) • (b - a) = b by module, show (1:ℝ) • (b + (d - a) - a) + a = b + (d - a) by module,
        show a + (1:ℝ) • (d - a) = d by module]
      exact hsq
    have hac : a ≠ b + (d - a) := by
      intro h
      have h0 := congrArg (fun p : Pt => p 0) h
      have h1 := congrArg (fun p : Pt => p 1) h
      simp only [PiLp.add_apply, PiLp.sub_apply] at h0 h1
      nlinarith
    have hK : Sbtw ℝ a (t • (b + (d - a) - a) + a) (b + (d - a)) := by
      rw [sbtw_iff_mem_image_Ioo_and_ne]
      refine ⟨⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩, ?_⟩, hac⟩
      simp [AffineMap.lineMap_apply]
    have H := hm a b (b + (d - a)) d (a + t • (b - a)) (a + t • (d - a)) (t • (b + (d - a) - a) + a)
      (msq_of_isSquare hsq) hK (mem_line_iff.2 ⟨t, rfl⟩) (mem_line_iff.2 ⟨t, rfl⟩)
      (par_of_smul ht0 (by module)) (par_of_smul ht0 (by module))
    obtain ⟨h1, h2, h3, hA, -, -, -⟩ := H
    refine ⟨Ne.symm hea, by rw [vsub_eq_sub, vsub_eq_sub]; module, ?_, ?_⟩
    · rw [h1.trans (h2.trans h3), dist_comm]
    · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
        real_inner_comm] at hA
      exact hA
  · intro hb A B C D E H K hsq hK hE hH hEK hHK
    have hAC : A ≠ C := hK.left_ne_right
    have hAB : A ≠ B := by
      rintro rfl
      obtain ⟨h1, h2, -⟩ := hsq
      rw [dist_self] at h1
      exact hAC (dist_eq_zero.1 h1.symm)
    have hsqB := isSquare_of_msq hsq hAB
    have hsqB' := hsqB
    obtain ⟨-, hcb, hd, hi⟩ := hsqB'
    rw [vsub_eq_sub, vsub_eq_sub] at hcb
    have hC : C = B + (D - A) := by rw [← hcb]; abel
    rw [vsub_eq_sub, vsub_eq_sub, inner2] at hi
    simp only [PiLp.sub_apply] at hi
    have hd2 : dist A B ^ 2 = dist A D ^ 2 := by rw [hd]
    rw [dist_sq2, dist_sq2] at hd2
    have hN := nsq_pos hAB
    obtain ⟨⟨t, ht, rfl⟩, hKA, -⟩ := hK
    obtain ⟨e, rfl⟩ := mem_line_iff.1 hE
    obtain ⟨h, rfl⟩ := mem_line_iff.1 hH
    have q1 := par_det hEK
    have q2 := par_det hHK
    subst hC
    simp only [det2, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] at q1 q2
    set Δ := (B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0) with hΔ
    have hΔsq : Δ ^ 2 = ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) ^ 2 := by
      rw [hΔ]; linear_combination (-(((B 0 - A 0) * (D 0 - A 0) + (B 1 - A 1) * (D 1 - A 1)))) * hi +
        (-((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2)) * hd2
    have hΔ0 : Δ ≠ 0 := by
      intro h0; rw [h0] at hΔsq; nlinarith
    have he : e = t := by
      have : (t - e) * Δ = 0 := by rw [hΔ]; linear_combination q1
      have := (mul_eq_zero.1 this).resolve_right hΔ0; linarith
    have hh : h = t := by
      have : (t - h) * Δ = 0 := by rw [hΔ]; linear_combination -q2
      have := (mul_eq_zero.1 this).resolve_right hΔ0; linarith
    rw [he, hh]
    have ht0 : t ≠ 0 := by rintro rfl; simp [AffineMap.lineMap_apply] at hKA
    have hEA : A + t • (B - A) ≠ A := by
      intro h0; rw [add_eq_left] at h0
      exact smul_ne_zero ht0 (sub_ne_zero.2 hAB.symm) h0
    have R := hb A B (B + (D - A)) D (A + t • (B - A)) (A + t • (D - A))
      (AffineMap.lineMap A (B + (D - A)) t) hsqB (mem_line_iff.2 ⟨t, rfl⟩) (mem_line_iff.2 ⟨t, rfl⟩)
      ⟨t, ht, rfl⟩ (by simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module) hEA
    exact msq_of_isSquare R

end OldestOpen.Euclid.BookII
