import Mathlib
import OldestOpen.Euclid.BookI

/-!
Unit r3u43, half b.

Conventions:
* Plane figures live in `OldestOpen.Euclid.Pt`; area is Lebesgue measure (`OldestOpen.Euclid.area`) of the
  figure, a quadrilateral or triangle being the convex hull of its vertices.
* A field's "width" (廣), "length" (從) and "straight length" (正從, the perpendicular height) are distances.
  1 li = 300 bu (the standard Han measure, used by the commentary's "a square li holds 3 qing 75 mu").
* The division by the mu-measure (畝法 240 square bu) and "100 mu make 1 qing" are unit definitions, not claims.
* Fractions are written with positive whole numerators and denominators and computed in `ℚ`.
* "Cross-multiplying" (母互乘子) a list of fractions `k i / d i` gives `k i * ∏_{j ≠ i} d j`; the product of all
  denominators (母相乘) is the divisor (法).
* The Han Sifen calendar records (c26–c37) are not statable: they are astronomical descriptions or computing
  prescriptions for calendar quantities.
-/

namespace OldestOpen.Listed.r3u43

open OldestOpen.Euclid EuclideanGeometry Real
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2 area_tri affInd_iff mem_line_det inner2)
open OldestOpen.Euclid.BookI.Prop47to48Aux (dist_sq_coord angle_eq_pi_div_two_iff_coord)

namespace Hb

/-! ## Fractions -/

/-- The "equal number" (等數) found by subtracting the lesser from the greater in turn. -/
def eqNum (a b : ℕ) : ℕ :=
  if h : a = 0 ∨ b = 0 then a + b
  else if h2 : a = b then a
  else if h3 : a < b then eqNum a (b - a) else eqNum (a - b) b
termination_by a + b
decreasing_by all_goals omega

theorem eqNum_eq (a b : ℕ) : eqNum a b = Nat.gcd a b := by
  unfold eqNum
  split_ifs with h1 h2 h3
  · rcases h1 with rfl | rfl <;> simp
  · subst h2; simp
  · rw [eqNum_eq a (b - a)]
    have := Nat.gcd_add_self_right a (b - a)
    rw [Nat.sub_add_cancel h3.le] at this
    exact this.symm
  · rw [eqNum_eq (a - b) b, Nat.gcd_comm (a - b) b, Nat.gcd_comm a b]
    have := Nat.gcd_add_self_right b (a - b)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this.symm
termination_by a + b
decreasing_by all_goals omega

/-- Reducing `m / d` (約分): halve while both can be halved; otherwise divide both by the equal number. -/
def yue (m d : ℕ) : ℕ × ℕ :=
  if h : 0 < m ∧ 2 ∣ m ∧ 2 ∣ d then yue (m / 2) (d / 2)
  else (m / eqNum m d, d / eqNum m d)
termination_by m
decreasing_by omega

theorem yue_spec (m : ℕ) : ∀ d, 0 < m → 0 < d →
    ((yue m d).1 : ℚ) / (yue m d).2 = (m : ℚ) / d ∧ Nat.Coprime (yue m d).1 (yue m d).2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro d hm hd
  unfold yue
  split_ifs with h
  · obtain ⟨_, ⟨m', rfl⟩, ⟨d', rfl⟩⟩ := h
    simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    obtain ⟨h1, h2⟩ := ih m' (by omega) d' (by omega) (by omega)
    refine ⟨?_, h2⟩
    rw [h1]; push_cast; rw [mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0)]
  · have hg : 0 < Nat.gcd m d := Nat.gcd_pos_of_pos_left _ hm
    have hg' : (Nat.gcd m d : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    simp only [eqNum_eq]
    refine ⟨?_, Nat.coprime_div_gcd_div_gcd hg⟩
    rw [Nat.cast_div (Nat.gcd_dvd_left m d) hg', Nat.cast_div (Nat.gcd_dvd_right m d) hg',
      div_div_div_cancel_right₀ hg']

/-- Cross-multiplied numerator `k i * ∏_{j ≠ i} d j`. -/
def cross {n : ℕ} (k d : Fin n → ℕ) (i : Fin n) : ℕ := k i * ∏ j ∈ Finset.univ.erase i, d j

theorem frac_eq {n : ℕ} (k d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (i : Fin n) :
    (k i : ℚ) / d i = (cross k d i : ℚ) / ((∏ j, d j : ℕ) : ℚ) := by
  unfold cross
  have h2 : (∏ j ∈ Finset.univ.erase i, (d j : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => by have := hd j; positivity)
  push_cast
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (d j : ℚ)) (Finset.mem_univ i),
    mul_div_mul_right _ _ h2]

theorem sum_eq {n : ℕ} (k d : Fin n → ℕ) (hd : ∀ i, 0 < d i) :
    ∑ i, (k i : ℚ) / d i = ((∑ i, cross k d i : ℕ) : ℚ) / ((∏ j, d j : ℕ) : ℚ) := by
  rw [Finset.sum_congr rfl (fun i _ => frac_eq k d hd i), ← Finset.sum_div, Nat.cast_sum]

theorem divmod (S D : ℕ) (hD : 0 < D) :
    (S : ℚ) / D = ((S / D : ℕ) : ℚ) + ((S % D : ℕ) : ℚ) / D := by
  have h := Nat.div_add_mod S D
  have hD' : (D : ℚ) ≠ 0 := by positivity
  conv_lhs => rw [← h]
  rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_left₀ _ hD']

/-! ## Areas -/

lemma tri_mem {P Q R x : Pt} (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (hx : x = a • P + b • Q + c • R) : x ∈ convexHull ℝ ({P, Q, R} : Set Pt) := by
  subst hx
  have := (convex_convexHull ℝ ({P, Q, R} : Set Pt)).sum_mem (t := Finset.univ) (w := ![a, b, c])
    (z := ![P, Q, R]) ?_ ?_ ?_
  · simpa [Fin.sum_univ_three, add_assoc] using this
  · intro i _; fin_cases i <;> simp [ha, hb, hc]
  · simp [Fin.sum_univ_three, hsum]
  · intro i _; fin_cases i <;> apply subset_convexHull <;> simp

lemma hull_sub (A u v : Pt) (s : ℝ) (hs : 0 < s) :
    convexHull ℝ ({A, A + u, A + v + s • u, A + v} : Set Pt) ⊆
      convexHull ℝ {A, A + u, A + v} ∪ convexHull ℝ {A + u, A + v + s • u, A + v} := by
  have h1 : convexHull ℝ ({A, A + u, A + v + s • u, A + v} : Set Pt) ⊆
      {x | ∃ a b c e : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧ a + b + c + e = 1 ∧
        x = a • A + b • (A + u) + c • (A + v + s • u) + e • (A + v)} := by
    apply convexHull_min
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h | h | h | h <;> rw [h]
      · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
      · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
      · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
      · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
    · intro x hx y hy p q hp hq hpq
      obtain ⟨a, b, c, e, ha, hb, hc, he, hsum, rfl⟩ := hx
      obtain ⟨a', b', c', e', ha', hb', hc', he', hsum', rfl⟩ := hy
      exact ⟨p * a + q * a', p * b + q * b', p * c + q * c', p * e + q * e', by positivity,
        by positivity, by positivity, by positivity,
        by linear_combination p * hsum + q * hsum' + hpq, by module⟩
  intro x hx
  obtain ⟨a, b, c, e, ha, hb, hc, he, hsum, rfl⟩ := h1 hx
  rcases le_or_gt (s * c) a with hac | hac
  · left
    exact tri_mem (a - s * c) (b + s * c) (c + e) (by linarith) (by positivity) (by positivity)
      (by linarith) (by module)
  · right
    obtain ⟨t, rfl⟩ : ∃ t, a = s * t := ⟨a / s, by field_simp⟩
    have ht : 0 ≤ t := by nlinarith
    have htc : t ≤ c := by nlinarith
    exact tri_mem (s * t + b) (c - t) (e + t) (by positivity) (by linarith) (by positivity)
      (by linarith) (by module)

lemma line_ne_top {A B : Pt} (hAB : A ≠ B) : line[ℝ, A, B] ≠ ⊤ := by
  intro h
  have h1 := congrArg AffineSubspace.direction h
  rw [AffineSubspace.direction_top, direction_affineSpan, vectorSpan_pair] at h1
  have h2 := finrank_span_singleton (K := ℝ) (vsub_ne_zero.mpr hAB)
  rw [h1, finrank_top, finrank_euclideanSpace_fin] at h2
  norm_num at h2

lemma area_trap (A u v : Pt) (s : ℝ) (hs : 0 < s) (hd : det2 u v ≠ 0) :
    area (convexHull ℝ ({A, A + u, A + v + s • u, A + v} : Set Pt)) = (1 + s) / 2 * |det2 u v| := by
  have hEq : convexHull ℝ ({A, A + u, A + v + s • u, A + v} : Set Pt) =
      convexHull ℝ {A, A + u, A + v} ∪ convexHull ℝ {A + u, A + v + s • u, A + v} := by
    apply subset_antisymm (hull_sub A u v s hs)
    apply Set.union_subset <;> apply convexHull_mono <;> intro x hx <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢ <;> tauto
  have e2 : det2 (A + v + s • u - (A + u)) (A + v - (A + u)) = s * det2 u v := by
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hT1 : area (convexHull ℝ ({A, A + u, A + v} : Set Pt)) = |det2 u v| / 2 := by
    rw [area_tri (affInd_iff.2 (by simpa using hd))]; simp
  have hT2 : area (convexHull ℝ ({A + u, A + v + s • u, A + v} : Set Pt)) = s * |det2 u v| / 2 := by
    rw [area_tri (affInd_iff.2 (by rw [e2]; exact mul_ne_zero hs.ne' hd)), e2, abs_mul, abs_of_pos hs]
  have hlin : IsLinearMap ℝ (fun x : Pt => det2 x (v - u) * det2 u v) :=
    ⟨fun x y => by simp only [det2, PiLp.add_apply]; ring,
     fun c x => by simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring⟩
  have h1 : convexHull ℝ ({A, A + u, A + v} : Set Pt) ⊆
      {x | det2 x (v - u) * det2 u v ≤ det2 A (v - u) * det2 u v + det2 u v ^ 2} := by
    apply convexHull_min _ (convex_halfSpace_le hlin _)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h <;> rw [h] <;>
      simp only [Set.mem_setOf_eq, det2, PiLp.add_apply, PiLp.sub_apply] <;>
      nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  have h2 : convexHull ℝ ({A + u, A + v + s • u, A + v} : Set Pt) ⊆
      {x | det2 A (v - u) * det2 u v + det2 u v ^ 2 ≤ det2 x (v - u) * det2 u v} := by
    apply convexHull_min _ (convex_halfSpace_ge hlin _)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h <;> rw [h] <;>
      simp only [Set.mem_setOf_eq, det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] <;>
      nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
        mul_nonneg hs.le (sq_nonneg (u 0 * v 1 - u 1 * v 0))]
  have huv : A + u ≠ A + v := by
    intro h
    have : u = v := add_left_cancel h
    subst this
    apply hd; simp only [det2]; ring
  have hline : convexHull ℝ ({A, A + u, A + v} : Set Pt) ∩
      convexHull ℝ ({A + u, A + v + s • u, A + v} : Set Pt) ⊆ (line[ℝ, A + u, A + v] : Set Pt) := by
    intro x hx
    have a1 := h1 hx.1
    have a2 := h2 hx.2
    simp only [Set.mem_setOf_eq] at a1 a2
    have heq := le_antisymm a1 a2
    rw [SetLike.mem_coe, mem_line_det huv]
    have key : det2 u v * det2 (A + v - (A + u)) (x - (A + u)) = 0 := by
      simp only [det2, PiLp.add_apply, PiLp.sub_apply] at heq ⊢
      linear_combination (-1 : ℝ) * heq
    exact (mul_eq_zero.1 key).resolve_left hd
  have hnull := MeasureTheory.measure_mono_null hline
    (MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume _ (line_ne_top huv))
  have hc1 : IsCompact (convexHull ℝ ({A, A + u, A + v} : Set Pt)) :=
    (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have hc2 : IsCompact (convexHull ℝ ({A + u, A + v + s • u, A + v} : Set Pt)) :=
    (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have h := MeasureTheory.measure_union_add_inter₀ (μ := MeasureTheory.volume)
    (convexHull ℝ ({A, A + u, A + v} : Set Pt)) hc2.isClosed.measurableSet.nullMeasurableSet
  rw [hnull, add_zero] at h
  unfold area at hT1 hT2 ⊢
  rw [hEq, h, ENNReal.toReal_add hc1.measure_lt_top.ne hc2.measure_lt_top.ne, hT1, hT2]
  ring

/-- Quadrilateral `ABCD` with `DC = s · AB` (same direction): area `(1 + s)/2 · |det(AB, AD)|`. -/
lemma area_quad (A B C D : Pt) (s : ℝ) (hs : 0 < s) (hC : C = D + s • (B - A))
    (hd : det2 (B - A) (D - A) ≠ 0) :
    area (convexHull ℝ ({A, B, C, D} : Set Pt)) = (1 + s) / 2 * |det2 (B - A) (D - A)| := by
  obtain ⟨u, rfl⟩ : ∃ u, B = A + u := ⟨B - A, by abel⟩
  obtain ⟨v, rfl⟩ : ∃ v, D = A + v := ⟨D - A, by abel⟩
  have hC' : C = A + v + s • u := by rw [hC]; simp
  subst hC'
  simp only [add_sub_cancel_left] at hd ⊢
  exact area_trap A u v s hs hd

lemma abs_det_perp (P Q X Y : Pt) (h : (Q 0 - P 0) * (Y 0 - X 0) + (Q 1 - P 1) * (Y 1 - X 1) = 0) :
    |det2 (Q - P) (Y - X)| = dist P Q * dist X Y := by
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (mul_nonneg dist_nonneg dist_nonneg)]
  congr 1
  rw [sq_abs, mul_pow, dist_sq_coord, dist_sq_coord]
  simp only [det2, PiLp.sub_apply]
  linear_combination (-((Q 0 - P 0) * (Y 0 - X 0) + (Q 1 - P 1) * (Y 1 - X 1))) * h

lemma rect_area {P Q R S : Pt} (hPQ : P ≠ Q) (hPS : P ≠ S) (hSPQ : ∠ S P Q = π / 2)
    (hPQR : ∠ P Q R = π / 2) (hRSP : ∠ R S P = π / 2) :
    area (convexHull ℝ ({P, Q, R, S} : Set Pt)) = dist P Q * dist P S := by
  have hP := (angle_eq_pi_div_two_iff_coord _ _ _).1 hSPQ
  have hQ := (angle_eq_pi_div_two_iff_coord _ _ _).1 hPQR
  have hS := (angle_eq_pi_div_two_iff_coord _ _ _).1 hRSP
  have hpq : 0 < (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 := by
    have h := dist_pos.2 hPQ.symm; have := dist_sq_coord Q P; nlinarith
  have hps : 0 < (S 0 - P 0) ^ 2 + (S 1 - P 1) ^ 2 := by
    have h := dist_pos.2 hPS.symm; have := dist_sq_coord S P; nlinarith
  have hD : (Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0) ≠ 0 := by
    intro h0
    have : ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) * ((S 0 - P 0) ^ 2 + (S 1 - P 1) ^ 2) = 0 := by
      linear_combination ((Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0)) * h0 +
        ((S 0 - P 0) * (Q 0 - P 0) + (S 1 - P 1) * (Q 1 - P 1)) * hP
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have ea : (R 0 - Q 0 - S 0 + P 0) * (Q 0 - P 0) + (R 1 - Q 1 - S 1 + P 1) * (Q 1 - P 1) = 0 := by
    linear_combination (-1 : ℝ) * hQ - hP
  have eb : (R 0 - Q 0 - S 0 + P 0) * (S 0 - P 0) + (R 1 - Q 1 - S 1 + P 1) * (S 1 - P 1) = 0 := by
    linear_combination (-1 : ℝ) * hS - hP
  have he0 : (R 0 - Q 0 - S 0 + P 0) * ((Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0)) = 0 := by
    linear_combination (S 1 - P 1) * ea - (Q 1 - P 1) * eb
  have he1 : (R 1 - Q 1 - S 1 + P 1) * ((Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0)) = 0 := by
    linear_combination (Q 0 - P 0) * eb - (S 0 - P 0) * ea
  have e0 := (mul_eq_zero.1 he0).resolve_right hD
  have e1 := (mul_eq_zero.1 he1).resolve_right hD
  have hR : R = S + (1 : ℝ) • (Q - P) := by
    ext i; fin_cases i <;> simp <;> linarith
  rw [area_quad P Q R S 1 one_pos hR (by simp only [det2, PiLp.sub_apply]; exact hD),
    abs_det_perp P Q P S (by linear_combination hP)]
  ring

end Hb

/-! ## Jiuzhang suanshu, chapter I -/

/-- jiuzhang-suanshu-rule-fangtian (I, after 2): "Rule: multiply the width and length in bu to get the
area in bu; divide by the mu-measure 240 bu to get mu; 100 mu make 1 qing." The claim: a rectangle's
area is width times length. -/
def c38 : Prop :=
  ∀ P Q R S : Pt, P ≠ Q → P ≠ S → ∠ S P Q = π / 2 → ∠ P Q R = π / 2 → ∠ Q R S = π / 2 →
    ∠ R S P = π / 2 → area (convexHull ℝ ({P, Q, R, S} : Set Pt)) = dist P Q * dist P S

theorem c38_true : c38 := fun _ _ _ _ hPQ hPS hP hQ _ hS => Hb.rect_area hPQ hPS hP hQ hS

/-- jiuzhang-suanshu-rule-litian (I, after 4): "Rule: multiply the width and length in li to get the
area in li; multiply by 375 to get the mu." (1 li = 300 bu, 1 mu = 240 square bu.) -/
def c39 : Prop :=
  ∀ P Q R S : Pt, P ≠ Q → P ≠ S → ∠ S P Q = π / 2 → ∠ P Q R = π / 2 → ∠ Q R S = π / 2 →
    ∠ R S P = π / 2 → ∀ a b : ℝ, 0 < a → 0 < b → dist P Q = 300 * a → dist P S = 300 * b →
      area (convexHull ℝ ({P, Q, R, S} : Set Pt)) / 240 = a * b * 375

theorem c39_true : c39 := by
  intro P Q R S hPQ hPS hP hQ _ hS a b _ _ ha hb
  rw [Hb.rect_area hPQ hPS hP hQ hS, ha, hb]; ring

/-- jiuzhang-suanshu-rule-yuefen (I, after 6): "Rule: if it can be halved, halve it. If it cannot be
halved, set out the numbers of denominator and numerator, subtract the lesser from the greater, in turn
reduce each by the other, to seek their equal; reduce them by the equal number."
Stated: halving both terms, when both can be halved, keeps the fraction; the equal number found by
subtracting in turn (`Hb.eqNum`) measures both terms, and dividing both by it keeps the fraction. (The
rule does not say the result is in lowest terms.) -/
def c40 : Prop :=
  (∀ m d : ℕ, 0 < m → 0 < d → 2 ∣ m → 2 ∣ d → ((m / 2 : ℕ) : ℚ) / ((d / 2 : ℕ) : ℚ) = m / d) ∧
  (∀ m d : ℕ, 0 < m → 0 < d → Hb.eqNum m d ∣ m ∧ Hb.eqNum m d ∣ d ∧
    ((m / Hb.eqNum m d : ℕ) : ℚ) / ((d / Hb.eqNum m d : ℕ) : ℚ) = m / d)

theorem c40_true : c40 := by
  refine ⟨fun m d _ _ hm2 hd2 => ?_, fun m d hm _ => ?_⟩
  · obtain ⟨m', rfl⟩ := hm2
    obtain ⟨d', rfl⟩ := hd2
    simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    push_cast
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0)]
  · have hg : 0 < Nat.gcd m d := Nat.gcd_pos_of_pos_left _ hm
    have hg' : (Nat.gcd m d : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    rw [Hb.eqNum_eq]
    refine ⟨Nat.gcd_dvd_left m d, Nat.gcd_dvd_right m d, ?_⟩
    rw [Nat.cast_div (Nat.gcd_dvd_left m d) hg', Nat.cast_div (Nat.gcd_dvd_right m d) hg',
      div_div_div_cancel_right₀ hg']

/-- jiuzhang-suanshu-rule-hefen (I, after 9): "Rule: the denominators multiply the numerators
crosswise; add them for the dividend; the denominators multiplied together are the divisor. Divide the
dividend by the divisor; what does not fill the divisor is named by the divisor. Where the denominators
are equal, add [the numerators] directly." -/
def c41 : Prop :=
  (∀ (n : ℕ) (k d : Fin n → ℕ), 2 ≤ n → (∀ i, 0 < k i) → (∀ i, 0 < d i) →
    ∑ i, (k i : ℚ) / d i = ((∑ i, Hb.cross k d i : ℕ) : ℚ) / ((∏ i, d i : ℕ) : ℚ) ∧
    ((∑ i, Hb.cross k d i : ℕ) : ℚ) / ((∏ i, d i : ℕ) : ℚ) =
      (((∑ i, Hb.cross k d i) / ∏ i, d i : ℕ) : ℚ) +
        (((∑ i, Hb.cross k d i) % ∏ i, d i : ℕ) : ℚ) / ((∏ i, d i : ℕ) : ℚ)) ∧
  (∀ (n : ℕ) (k : Fin n → ℕ) (d : ℕ), 2 ≤ n → (∀ i, 0 < k i) → 0 < d →
    ∑ i, (k i : ℚ) / d = ((∑ i, k i : ℕ) : ℚ) / d)

theorem c41_true : c41 := by
  refine ⟨fun n k d _ _ hd => ⟨Hb.sum_eq k d hd, Hb.divmod _ _ ?_⟩, fun n k d _ _ _ => ?_⟩
  · exact Finset.prod_pos (fun i _ => hd i)
  · rw [Nat.cast_sum, Finset.sum_div]

/-- jiuzhang-suanshu-rule-jianfen (I, after 11): "Rule: the denominators multiply the numerators
crosswise; subtract the lesser from the greater; the remainder is the dividend; the denominators
multiplied together are the divisor; divide the dividend by the divisor." -/
def c42 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → (c : ℚ) / d ≤ (a : ℚ) / b →
    c * b ≤ a * d ∧ ((a * d - c * b : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) = (a : ℚ) / b - (c : ℚ) / d

theorem c42_true : c42 := by
  intro a b c d _ hb _ hd h
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [div_le_div_iff₀ hd' hb'] at h
  have hle : c * b ≤ a * d := by exact_mod_cast h
  refine ⟨hle, ?_⟩
  rw [Nat.cast_sub hle]; push_cast
  rw [div_sub_div _ _ hb'.ne' hd'.ne']; ring

/-- jiuzhang-suanshu-rule-kefen (I, after 14): "Rule: the denominators multiply the numerators
crosswise; subtract the lesser from the greater; the remainder is the dividend; the denominators
multiplied together are the divisor; divide the dividend by the divisor: that is by how much one
exceeds the other." -/
def c43 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    ((max (a * d) (c * b) - min (a * d) (c * b) : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) =
      |(a : ℚ) / b - (c : ℚ) / d|

theorem c43_true : c43 := by
  intro a b c d _ hb _ hd
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rcases le_total (c * b) (a * d) with h | h
  · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h]
    have h' : (c : ℚ) * b ≤ a * d := by exact_mod_cast h
    push_cast
    rw [div_sub_div _ _ hb'.ne' hd'.ne', abs_of_nonneg (div_nonneg (by nlinarith) (by positivity))]
    ring
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_sub_comm]
    have h' : (a : ℚ) * d ≤ c * b := by exact_mod_cast h
    push_cast
    rw [div_sub_div _ _ hd'.ne' hb'.ne', abs_of_nonneg (div_nonneg (by nlinarith) (by positivity))]
    ring

/-- jiuzhang-suanshu-rule-pingfen (I, after 16): "Rule: the denominators multiply the numerators
crosswise; set aside and add them for the average dividend; the denominators multiplied together are
the divisor. Multiply the unsummed [numerators] by the number of terms, each for its column dividend;
also multiply the divisor by the number of terms. Subtract the average dividend from each column
dividend; reduce the remainders: that is what is taken away. Add what is taken away and give it to the
lesser. Name the average dividend by the divisor: each is equalised." -/
def c44 : Prop :=
  ∀ (n : ℕ) (k d : Fin n → ℕ), 2 ≤ n → (∀ i, 0 < k i) → (∀ i, 0 < d i) →
    ((∑ i, Hb.cross k d i : ℕ) : ℚ) / (n * ((∏ i, d i : ℕ) : ℚ)) = (∑ i, (k i : ℚ) / d i) / n ∧
    (∀ i, (k i : ℚ) / d i - ((n : ℚ) * Hb.cross k d i - ((∑ j, Hb.cross k d j : ℕ) : ℚ)) /
        (n * ((∏ j, d j : ℕ) : ℚ)) = ((∑ j, Hb.cross k d j : ℕ) : ℚ) / (n * ((∏ j, d j : ℕ) : ℚ))) ∧
    ∑ i, ((n : ℚ) * Hb.cross k d i - ((∑ j, Hb.cross k d j : ℕ) : ℚ)) = 0

theorem c44_true : c44 := by
  intro n k d hn _ hd
  have hn2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hn' : (n : ℚ) ≠ 0 := by linarith
  have hD : ((∏ i, d i : ℕ) : ℚ) ≠ 0 := by
    have : 0 < ∏ i, d i := Finset.prod_pos (fun i _ => hd i)
    exact_mod_cast this.ne'
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [Hb.sum_eq k d hd, div_div, mul_comm (n : ℚ)]
  · rw [Hb.frac_eq k d hd i]
    field_simp
    ring
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sum, sub_self]

/-- jiuzhang-suanshu-rule-jingfen (I, after 18): "Rule: the number of people is the divisor, the amount
of cash the dividend; divide the dividend by the divisor. Where there are fractions, convert them [to
parts]; where both have fractions, put them over a common denominator and convert." -/
def c45 : Prop :=
  ∀ a b c p q r : ℕ, 0 < c → 0 < r → 0 < a * c + b → 0 < p * r + q →
    ((a : ℚ) + b / c) / ((p : ℚ) + q / r) = (((a * c + b) * r : ℕ) : ℚ) / (((p * r + q) * c : ℕ) : ℚ)

theorem c45_true : c45 := by
  intro a b c p q r hc hr _ hpq
  have hc' : (c : ℚ) ≠ 0 := by positivity
  have hr' : (r : ℚ) ≠ 0 := by positivity
  have hpq0 : (0 : ℚ) < p * r + q := by exact_mod_cast hpq
  have hpq' : (p : ℚ) * r + q ≠ 0 := hpq0.ne'
  rw [show (a : ℚ) + b / c = (a * c + b) / c by field_simp,
    show (p : ℚ) + q / r = (p * r + q) / r by field_simp, div_div_div_eq]
  push_cast; ring

/-- jiuzhang-suanshu-rule-chengfen (I, after 21): "Rule: the denominators multiplied together are the
divisor, the numerators multiplied together the dividend; divide the dividend by the divisor." -/
def c46 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    ((a : ℚ) / b) * ((c : ℚ) / d) = ((a * c : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)

theorem c46_true : c46 := by
  intro a b c d _ _ _ _
  push_cast; rw [div_mul_div_comm]

/-- jiuzhang-suanshu-rule-daguangtian (I, after 24): "Rule: each denominator multiplies its whole
number, and the numerator is added to it; multiply them together for the dividend; the denominators
multiplied together are the divisor; divide the dividend by the divisor." -/
def c47 : Prop :=
  ∀ w₁ n₁ d₁ w₂ n₂ d₂ : ℕ, 0 < w₁ → 0 < n₁ → 0 < d₁ → 0 < w₂ → 0 < n₂ → 0 < d₂ →
    ((w₁ : ℚ) + n₁ / d₁) * ((w₂ : ℚ) + n₂ / d₂) =
      (((w₁ * d₁ + n₁) * (w₂ * d₂ + n₂) : ℕ) : ℚ) / ((d₁ * d₂ : ℕ) : ℚ)

theorem c47_true : c47 := by
  intro w₁ n₁ d₁ w₂ n₂ d₂ _ _ h1 _ _ h2
  have h1' : (d₁ : ℚ) ≠ 0 := by positivity
  have h2' : (d₂ : ℚ) ≠ 0 := by positivity
  rw [show (w₁ : ℚ) + n₁ / d₁ = (w₁ * d₁ + n₁) / d₁ by field_simp,
    show (w₂ : ℚ) + n₂ / d₂ = (w₂ * d₂ + n₂) / d₂ by field_simp, div_mul_div_comm]
  push_cast; ring

/-- jiuzhang-suanshu-rule-guitian (I, after 26): "Rule: halve the width and multiply by the straight
length." (圭田, a triangular field; the straight length is the height on the width.) -/
def c48 : Prop :=
  ∀ A B C H : Pt, AffineIndependent ℝ ![A, B, C] → H ∈ line[ℝ, B, C] → inner ℝ (A - H) (C - B) = 0 →
    area (convexHull ℝ ({A, B, C} : Set Pt)) = dist B C / 2 * dist A H

theorem c48_true : c48 := by
  intro A B C H hT hH hperp
  have hBC : B ≠ C := by
    intro h; subst h
    apply affInd_iff.1 hT; simp only [det2, PiLp.sub_apply]; ring
  rw [mem_line_det hBC] at hH
  rw [inner2] at hperp
  rw [area_tri hT]
  have e : det2 (B - A) (C - A) = det2 (C - B) (A - H) := by
    simp only [det2, PiLp.sub_apply] at hH ⊢; linear_combination hH
  rw [e, Hb.abs_det_perp B C H A (by simp only [PiLp.sub_apply] at hperp; linear_combination hperp),
    dist_comm H A]
  ring

/-- jiuzhang-suanshu-rule-xietian (I, after 28): "Rule: add the two [parallel] widths and halve, and
multiply by the straight length; or else halve the straight length and multiply by the sum; divide by
the mu-measure." (邪田, a field with two parallel widths joined by a straight side perpendicular to
both.) -/
def c49 : Prop :=
  ∀ A B C D : Pt, A ≠ B → D ≠ C → A ≠ D → ∠ D A B = π / 2 → ∠ A D C = π / 2 →
    SameRay ℝ (B - A) (C - D) →
    area (convexHull ℝ ({A, B, C, D} : Set Pt)) = (dist A B + dist D C) / 2 * dist A D ∧
    area (convexHull ℝ ({A, B, C, D} : Set Pt)) = dist A D / 2 * (dist A B + dist D C)

lemma Hb.same_ray_eq {A B C D : Pt} (hAB : A ≠ B) (hDC : D ≠ C) (h : SameRay ℝ (B - A) (C - D)) :
    ∃ s : ℝ, 0 < s ∧ C = D + s • (B - A) := by
  obtain ⟨r₁, r₂, hr₁, hr₂, he⟩ := h.exists_pos (sub_ne_zero.2 hAB.symm) (sub_ne_zero.2 hDC.symm)
  refine ⟨r₂⁻¹ * r₁, by positivity, ?_⟩
  calc C = D + (C - D) := by abel
    _ = D + (r₂⁻¹ * r₁) • (B - A) := by
      rw [mul_smul, he, smul_smul, inv_mul_cancel₀ hr₂.ne', one_smul]

lemma Hb.dist_DC {A B D : Pt} {s : ℝ} (hs : 0 < s) : dist D (D + s • (B - A)) = s * dist A B := by
  rw [dist_eq_norm, dist_eq_norm, show D - (D + s • (B - A)) = s • (A - B) by module, norm_smul,
    Real.norm_eq_abs, abs_of_pos hs]

theorem c49_true : c49 := by
  intro A B C D hAB hDC hAD hA _ hray
  obtain ⟨s, hs, hC⟩ := Hb.same_ray_eq hAB hDC hray
  have hperp := (angle_eq_pi_div_two_iff_coord _ _ _).1 hA
  have habs := Hb.abs_det_perp A B A D (by linear_combination hperp)
  have hd : det2 (B - A) (D - A) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at habs
    have := mul_pos (dist_pos.2 hAB) (dist_pos.2 hAD)
    linarith
  rw [Hb.area_quad A B C D s hs hC hd, habs, hC, Hb.dist_DC hs]
  constructor <;> ring

/-- jiuzhang-suanshu-rule-jitian (I, after 30): "Rule: add the heel and the tongue and halve, multiply
by the straight length; divide by the mu-measure." (箕田, a dustpan-shaped field: two parallel ends,
the heel and the tongue, with equal slanting sides; the straight length is the distance between the
ends.) -/
def c50 : Prop :=
  ∀ A B C D H : Pt, A ≠ B → D ≠ C → SameRay ℝ (B - A) (C - D) → dist A D = dist B C →
    D ∉ line[ℝ, A, B] → H ∈ line[ℝ, A, B] → inner ℝ (D - H) (B - A) = 0 →
    area (convexHull ℝ ({A, B, C, D} : Set Pt)) = (dist A B + dist D C) / 2 * dist D H

theorem c50_true : c50 := by
  intro A B C D H hAB hDC hray _ hD hH hperp
  obtain ⟨s, hs, hC⟩ := Hb.same_ray_eq hAB hDC hray
  have hd : det2 (B - A) (D - A) ≠ 0 := fun h => hD ((mem_line_det hAB).2 h)
  rw [mem_line_det hAB] at hH
  rw [inner2] at hperp
  have e : det2 (B - A) (D - A) = det2 (B - A) (D - H) := by
    simp only [det2, PiLp.sub_apply] at hH ⊢; linear_combination hH
  have habs := Hb.abs_det_perp A B H D (by simp only [PiLp.sub_apply] at hperp; linear_combination hperp)
  rw [Hb.area_quad A B C D s hs hC hd, e, habs, hC, Hb.dist_DC hs, dist_comm H D]
  ring

end OldestOpen.Listed.r3u43
