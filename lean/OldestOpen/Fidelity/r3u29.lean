import OldestOpen.Listed.r3u29a
import OldestOpen.Listed.r3u29b
import OldestOpen.Fidelity.r3u29Blind

/-!
# Unit r3u29: fidelity of the main statements against the blind ones

For each name with a def on both sides that says the same thing, `<name>_equiv` proves
`OldestOpen.Listed.r3u29.<name> ↔ OldestOpen.Listed.r3u29.Blind.<name>`.
Pairs that differ in content (c21, c28, c36) have no theorem; the spherics pairs c01-c05 are not
proved (the two sides use different parametrizations of the sphere).
-/

namespace OldestOpen.Listed.r3u29

open EuclideanGeometry OldestOpen.Euclid

namespace Fid

open BookI.Prop43to46Aux BookI.Prop47to48Aux

lemma deq {x y z w : Pt}
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2) :
    dist x y = dist z w := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq2, dist_sq2]; exact h

lemma dval {x y : Pt} {r : ℝ} (hr : 0 ≤ r) (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = r ^ 2) :
    dist x y = r := by
  rw [← pow_left_inj₀ dist_nonneg hr two_ne_zero, dist_sq2]; exact h

lemma key (a0 a1 c0 c1 d0 d1 : ℝ) (hac : a0 * c0 + a1 * c1 = 0) (hcd : c0 * d0 + c1 * d1 = 0)
    (had : a0 * d0 + a1 * d1 = a0 ^ 2 + a1 ^ 2) (ha : 0 < a0 ^ 2 + a1 ^ 2) (hc : 0 < c0 ^ 2 + c1 ^ 2) :
    d0 = a0 ∧ d1 = a1 := by
  have h0 : (a0 * d1 - a1 * d0) * c0 = 0 := by linear_combination d1 * hac - a1 * hcd
  have h1 : (a0 * d1 - a1 * d0) * c1 = 0 := by linear_combination (-d0) * hac + a0 * hcd
  have h2 : (a0 * d1 - a1 * d0) * (c0 ^ 2 + c1 ^ 2) = 0 := by linear_combination c0 * h0 + c1 * h1
  have hx : a0 * d1 - a1 * d0 = 0 := (mul_eq_zero.1 h2).resolve_right hc.ne'
  have e0 : (a0 ^ 2 + a1 ^ 2) * (d0 - a0) = 0 := by linear_combination a0 * had - a1 * hx
  have e1 : (a0 ^ 2 + a1 ^ 2) * (d1 - a1) = 0 := by linear_combination a1 * had + a0 * hx
  constructor
  · linarith [(mul_eq_zero.1 e0).resolve_left ha.ne']
  · linarith [(mul_eq_zero.1 e1).resolve_left ha.ne']

/-- The main square (four equal sides, four right angles) is the blind square (side, right angle at the
second vertex, fourth vertex completing the parallelogram). -/
lemma sq_iff {P Q R S : Pt} (hne : P ≠ Q) : Ha.IsSq P Q R S ↔ Blind.IsSq P Q R S (dist P Q) := by
  have hpos : 0 < dist P Q := dist_pos.2 hne
  constructor
  · rintro ⟨h1, -, -, hSPQ, hPQR, hQRS, -⟩
    refine ⟨hpos, rfl, h1.symm, hPQR, ?_⟩
    rw [angle_eq_pi_div_two_iff_coord] at hSPQ hPQR hQRS
    have ha : 0 < (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by rw [← dist_sq2]; positivity
    have hc : 0 < (R 0 - Q 0) ^ 2 + (R 1 - Q 1) ^ 2 := by
      have e : (R 0 - Q 0) ^ 2 + (R 1 - Q 1) ^ 2 = dist P Q ^ 2 := by rw [h1, dist_sq2]; ring
      rw [e]; positivity
    obtain ⟨e0, e1⟩ := key (P 0 - Q 0) (P 1 - Q 1) (R 0 - Q 0) (R 1 - Q 1) (S 0 - R 0) (S 1 - R 1)
      (by linear_combination hPQR) (by linear_combination (-1 : ℝ) * hQRS)
      (by linear_combination (-1 : ℝ) * hSPQ - hPQR) ha hc
    ext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨-, -, hQR, hPQR, rfl⟩
    have hc := (angle_eq_pi_div_two_iff_coord P Q R).1 hPQR
    have hqr : (Q 0 - R 0) ^ 2 + (Q 1 - R 1) ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
      rw [← dist_sq2, ← dist_sq2, hQR]
    refine ⟨hQR.symm, ?_, ?_, ?_, hPQR, ?_, ?_⟩
    · apply deq; simp only [PiLp.add_apply, PiLp.sub_apply]; linear_combination hqr
    · apply deq; simp only [PiLp.add_apply, PiLp.sub_apply]; linear_combination (-1 : ℝ) * hqr
    · rw [angle_eq_pi_div_two_iff_coord]; simp only [PiLp.add_apply, PiLp.sub_apply]
      linear_combination (-1 : ℝ) * hc
    · rw [angle_eq_pi_div_two_iff_coord]; simp only [PiLp.add_apply, PiLp.sub_apply]
      linear_combination (-1 : ℝ) * hc
    · rw [angle_eq_pi_div_two_iff_coord]; simp only [PiLp.add_apply, PiLp.sub_apply]
      linear_combination hc

lemma sq_ne {P Q R S : Pt} (h : Ha.IsSq P Q R S) (hne : P ≠ Q) : P ≠ R := by
  intro e
  have hc := (angle_eq_pi_div_two_iff_coord P Q R).1 h.2.2.2.2.1
  rw [← e] at hc
  have : 0 < dist P Q ^ 2 := by have := dist_pos.2 hne; positivity
  rw [dist_sq2] at this
  nlinarith

lemma ne_of_dist {A B : Pt} {r : ℝ} (h : dist A B = r) (hr : r ≠ 0) : A ≠ B := by
  rintro rfl; rw [dist_self] at h; exact hr h.symm

/-- Number of lattice points of the hexagon with `k` steps from centre to corner. -/
lemma hex_formula (k : ℕ) : Hb.hexCount k = 3 * k * (k + 1) + 1 := by
  unfold Hb.hexCount
  rw [Finset.card_filter, Finset.sum_product]
  have inner : ∀ x ∈ Finset.range (2 * k + 1),
      (∑ y ∈ Finset.range (2 * k + 1), if k ≤ x + y ∧ x + y ≤ 3 * k then 1 else 0) =
        2 * k + 1 - (if x ≤ k then k - x else x - k) := by
    intro x hx
    rw [← Finset.card_filter]
    simp only [Finset.mem_range] at hx
    have : (Finset.range (2 * k + 1)).filter (fun y => k ≤ x + y ∧ x + y ≤ 3 * k) =
        Finset.Icc (k - x) (min (2 * k) (3 * k - x)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [this, Nat.card_Icc]; split_ifs <;> omega
  refine (Finset.sum_congr rfl inner).trans ?_
  rw [show Finset.range (2 * k + 1) = Finset.range ((k + 1) + k) by congr 1; ring, Finset.sum_range_add]
  have hA : ∀ x ∈ Finset.range (k + 1), (2 * k + 1 - (if x ≤ k then k - x else x - k)) = k + 1 + x := by
    intro x hx; simp only [Finset.mem_range] at hx; split_ifs <;> omega
  have hB : ∀ i ∈ Finset.range k,
      (2 * k + 1 - (if k + 1 + i ≤ k then k - (k + 1 + i) else (k + 1 + i) - k)) = k + 1 + (k - 1 - i) := by
    intro i hi; simp only [Finset.mem_range] at hi; split_ifs <;> omega
  have hR := Finset.sum_range_reflect (fun j => k + 1 + j) k
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB, hR]
  have hs : ∀ n : ℕ, 2 * ∑ x ∈ Finset.range n, (k + 1 + x) = n * (2 * k + 1 + n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have h1 := hs (k + 1)
  have h2 := hs k
  nlinarith

end Fid

open Fid BookI.Prop43to46Aux BookI.Prop47to48Aux

theorem c09_equiv : c09 ↔ Blind.c09 := by
  unfold c09 Blind.c09
  constructor
  · rintro ⟨h1, h2, -, h4⟩; exact ⟨h1, by rw [h2]; norm_num, h4⟩
  · rintro ⟨h1, h2, h4⟩
    refine ⟨h1, ?_, by norm_num, h4⟩
    have : (1 - 2 * (1 / 8 : ℚ)) / 2 = 3 * ((1 - 2 * (1 / 8 : ℚ)) / 2 / 3) := by ring
    rw [this, h2]

theorem c13_equiv : c13 ↔ Blind.c13 := by
  have tri : ∀ A C D : Pt, ({C, D, A} : Set Pt) = {A, C, D} := by
    intro A C D; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  constructor
  · intro h A B C D hb
    have hAB : dist A B = 10 := hb.2.1
    have hne := ne_of_dist hAB (by norm_num)
    have hm : Ha.IsSq A B C D := (sq_iff hne).2 (by rw [hAB]; exact hb)
    obtain ⟨h1, h2, h3⟩ := h A B C D hm hAB
    exact ⟨h1, by rw [← tri]; exact h2, fun X Y hXY => h3 X Y ((sq_iff (sq_ne hm hne)).2 hXY)⟩
  · intro h A B C D hm hAB
    have hne := ne_of_dist hAB (by norm_num)
    have hb := (sq_iff hne).1 hm
    rw [hAB] at hb
    obtain ⟨h1, h2, h3⟩ := h A B C D hb
    exact ⟨h1, by rw [tri]; exact h2, fun X Y hXY => h3 X Y ((sq_iff (sq_ne hm hne)).1 hXY)⟩

theorem c14_equiv : c14 ↔ Blind.c14 := by
  constructor
  · intro h
    refine ⟨fun a b c h3 h4 h5 => (h a b c h3 h4 (by rw [dist_comm]; exact h5)).1, ?_⟩
    intro s hs A B C D hb
    obtain ⟨hpos, hAB, hBC, hABC, -⟩ := id hb
    have hne : A ≠ B := ne_of_dist hAB hpos.ne'
    have hm : Ha.IsSq A B C D := (sq_iff hne).2 (by rw [hAB]; exact hb)
    have hAB2 : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = s ^ 2 := by rw [← dist_sq2, hAB]
    have hBC2 : (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2 = s ^ 2 := by rw [← dist_sq2, hBC]
    have hp := (angle_eq_pi_div_two_iff_coord A B C).1 hABC
    rcases hs with rfl | rfl | rfl
    · set T : Pt := B + (4 / 3 : ℝ) • (C - B) with hT
      have d1 : dist B T = 4 := by
        apply dval (by norm_num); rw [hT]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination (16 / 9 : ℝ) * hBC2
      have d2 : dist T A = 5 := by
        apply dval (by norm_num); rw [hT]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination hAB2 + (16 / 9 : ℝ) * hBC2 - (8 / 3 : ℝ) * hp
      rw [(h A B T hAB d1 d2).2.1 C D hm]; norm_num
    · set T : Pt := A + (3 / 4 : ℝ) • (C - B) with hT
      have d1 : dist T A = 3 := by
        apply dval (by norm_num); rw [hT]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination (9 / 16 : ℝ) * hBC2
      have d2 : dist B T = 5 := by
        apply dval (by norm_num); rw [hT]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination hAB2 + (9 / 16 : ℝ) * hBC2 + (3 / 2 : ℝ) * hp
      rw [(h T A B d1 hAB d2).2.2.1 C D hm]; norm_num
    · set T : Pt := A + (16 / 25 : ℝ) • (B - A) + (12 / 25 : ℝ) • (C - B) with hT
      have d1 : dist B T = 3 := by
        apply dval (by norm_num); rw [hT]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination (81 / 625 : ℝ) * hAB2 + (144 / 625 : ℝ) * hBC2 + (216 / 625 : ℝ) * hp
      have d2 : dist T A = 4 := by
        apply dval (by norm_num); rw [hT]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination (256 / 625 : ℝ) * hAB2 + (144 / 625 : ℝ) * hBC2 - (384 / 625 : ℝ) * hp
      rw [(h B T A d1 d2 hAB).2.2.2 C D hm]; norm_num
  · rintro ⟨hang, hsq⟩ A B C h3 h4 h5
    refine ⟨hang A B C h3 h4 (by rw [dist_comm]; exact h5), fun X Y hm => ?_, fun X Y hm => ?_,
      fun X Y hm => ?_⟩
    · have hb := (sq_iff (ne_of_dist h3 (by norm_num))).1 hm
      rw [h3] at hb
      rw [hsq 3 (Or.inl rfl) A B X Y hb]; norm_num
    · have hb := (sq_iff (ne_of_dist h4 (by norm_num))).1 hm
      rw [h4] at hb
      rw [hsq 4 (Or.inr (Or.inl rfl)) B C X Y hb]; norm_num
    · have hb := (sq_iff (ne_of_dist h5 (by norm_num))).1 hm
      rw [h5] at hb
      rw [hsq 5 (Or.inr (Or.inr rfl)) C A X Y hb]; norm_num

theorem c26_equiv : c26 ↔ Blind.c26 := by
  unfold c26 Blind.c26 Blind.bhamsaClaim Nat.ModEq
  refine forall_congr' fun n => ?_
  split_ifs <;> constructor <;> intro h <;> omega

theorem c27_equiv : c27 ↔ Blind.c27 := by
  unfold c27 Blind.c27 Nat.ModEq
  refine forall_congr' fun n => ?_
  split_ifs <;> constructor <;> intro h <;> omega

theorem c29_equiv : c29 ↔ Blind.c29 := by
  unfold c29 Blind.c29 Blind.tithiClaim Int.ModEq
  constructor
  · intro _ t; ring
  · intro _ n t; omega

theorem c30_equiv : c30 ↔ Blind.c30 := by
  unfold c30 Blind.c30 Blind.visuvaClaim
  constructor
  · intro _ n _; ring
  · intro _ k hk; omega

theorem c31_equiv : c31 ↔ Blind.c31 := by
  unfold c31 Blind.c31
  refine forall_congr' fun p => forall_congr' fun t => ?_
  generalize (11 * p + 9 * t) / 124 = q
  generalize (11 * p + 9 * t) % 124 = r
  constructor
  · intro h
    have h' : ((135 * p + 9 * t : ℕ) : ℚ) = ((124 * (p + q) + r : ℕ) : ℚ) := by rw [h]
    push_cast at h'
    linarith
  · intro h
    have h' : ((135 * p + 9 * t : ℕ) : ℚ) = ((124 * (p + q) + r : ℕ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast h'

theorem c37_equiv : c37 ↔ Blind.c37 := by
  unfold c37 Blind.c37
  constructor
  · intro _ N k _ _ _ _ A
    by_cases hA : A % 2 = 0
    · rw [if_pos hA]; simp only [Prod.mk.injEq, hA]; exact ⟨by omega, by decide⟩
    · have h1 : A % 2 = 1 := by omega
      rw [if_neg hA]; simp only [Prod.mk.injEq, h1]; exact ⟨by omega, by decide⟩
  · intro _ h a _ _ _ _
    constructor <;> intro _ <;> omega

theorem c41_equiv : c41 ↔ Blind.c41 := by
  unfold c41 Blind.c41
  simp only [hex_formula]

theorem c43_equiv : c43 ↔ Blind.c43 := by
  unfold c43 Blind.c43
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [← h1]; ring, ?_⟩
    rw [← h1, ← h2]; ring
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [← h1]; ring, ?_⟩
    rw [← h2, ← h1]; ring

theorem c45_equiv : c45 ↔ Blind.c45 := by
  unfold c45 Blind.c45
  have hk : ∀ y : ℕ, (((y / 1539 * 1539 : ℕ) : ℚ) * (365 + 385 / 1539)) = ((y / 1539 * 562120 : ℕ) : ℚ) := by
    intro y; push_cast; ring
  constructor
  · intro h y
    obtain ⟨-, -, h3⟩ := h y
    exact ⟨y / 1539 * 562120, (hk y).symm, h3, by omega⟩
  · intro h Y
    obtain ⟨D, hD, h2, -⟩ := h Y
    rw [hk] at hD
    have hD' : D = Y / 1539 * 562120 := by exact_mod_cast hD
    subst hD'
    exact ⟨by omega, by omega, h2⟩

theorem c46_equiv : c46 ↔ Blind.c46 := by
  unfold c46 Blind.c46
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> omega

theorem c47_equiv : c47 ↔ Blind.c47 := by
  unfold c47 Blind.c47
  constructor
  · rintro ⟨-, -, -, h⟩
    exact ⟨by norm_num, by norm_num, by norm_num, fun m hm => by have := h m hm; omega⟩
  · rintro ⟨-, -, -, h⟩
    exact ⟨by norm_num, by norm_num, by norm_num, fun M hM => by have := h M hM; omega⟩

theorem c48_equiv : c48 ↔ Blind.c48 := by
  unfold c48 Blind.c48
  have hfl : ∀ y : ℕ, ⌊(y : ℚ) * (365 + 385 / 1539)⌋ = ((562120 * y / 1539 : ℕ) : ℤ) := by
    intro y
    have hqr := Nat.div_add_mod (562120 * y) 1539
    have hr := Nat.mod_lt (562120 * y) (by norm_num : 1539 > 0)
    generalize 562120 * y / 1539 = q at hqr ⊢
    generalize 562120 * y % 1539 = r at hqr hr
    rw [Int.floor_eq_iff]
    have e1 : (1539 : ℚ) * q + r = 562120 * y := by exact_mod_cast hqr
    have e2 : (r : ℚ) < 1539 := by exact_mod_cast hr
    have e3 : (0 : ℚ) ≤ r := Nat.cast_nonneg r
    push_cast
    constructor <;> linarith
  have hfr : ∀ y : ℕ, ((y : ℚ) * (365 + 385 / 1539) - ⌊(y : ℚ) * (365 + 385 / 1539)⌋) * 1539 =
      ((562120 * y % 1539 : ℕ) : ℚ) := by
    intro y
    rw [hfl y]
    have hqr := Nat.div_add_mod (562120 * y) 1539
    generalize 562120 * y / 1539 = q at hqr ⊢
    generalize 562120 * y % 1539 = r at hqr ⊢
    have e1 : (1539 : ℚ) * q + r = 562120 * y := by exact_mod_cast hqr
    push_cast
    linarith
  constructor
  · intro h y
    obtain ⟨h1, h2⟩ := h y
    refine ⟨?_, ?_⟩
    · rw [hfl]; omega
    · rw [hfr, h2]
  · intro h Y
    obtain ⟨h1, h2⟩ := h Y
    rw [hfl] at h1
    rw [hfr] at h2
    refine ⟨by omega, ?_⟩
    exact_mod_cast h2.symm

theorem c10_equiv : c10 ↔ Blind.c10 := Iff.rfl

theorem c11_equiv : c11 ↔ Blind.c11 := Iff.rfl

theorem c12_equiv : c12 ↔ Blind.c12 := by
  unfold c12 Blind.c12
  have hn : (¬ ∃ n : ℕ, 0 < n ∧ n * n = 2 * (10 * 10)) ↔ ¬ ∃ m : ℕ, m * m = 200 := by
    refine not_congr ⟨fun ⟨n, _, hn⟩ => ⟨n, by simpa using hn⟩, fun ⟨m, hm⟩ => ⟨m, ?_, by simpa using hm⟩⟩
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hm
    · exact h
  have hs : (∀ A B C D : Pt, Ha.IsSq A B C D → dist A B = 10 → dist A C ^ 2 = 200) ↔
      ∀ A B C D : Pt, Blind.IsSq A B C D 10 → dist A C ^ 2 = 200 := by
    constructor
    · intro h A B C D hb
      have hAB : dist A B = 10 := hb.2.1
      have hne := ne_of_dist hAB (by norm_num)
      rw [← hAB] at hb
      exact h A B C D ((sq_iff hne).2 hb) hAB
    · intro h A B C D hm hAB
      have hb := (sq_iff (ne_of_dist hAB (by norm_num))).1 hm
      rw [hAB] at hb
      exact h A B C D hb
  rw [hn, hs]

theorem c17_equiv : c17 ↔ Blind.c17 := Iff.rfl

theorem c19_equiv : c19 ↔ Blind.c19 := Iff.rfl

theorem c20_equiv : c20 ↔ Blind.c20 := c26_equiv

theorem c22_equiv : c22 ↔ Blind.c22 := c29_equiv

theorem c23_equiv : c23 ↔ Blind.c23 := by
  unfold c23 Blind.c23 Blind.ruleOfThree
  constructor
  · intro h k a b hk ha hb
    have := h a b (k * a) (k * b) ha hb (by positivity) (by positivity) (by field_simp)
    exact this.symm
  · intro h p q r x hp hq _ _ hxr
    have h1 : x = r / p * q := by rw [← hxr]; field_simp
    have h2 := h (r / p) p q (by positivity) hp hq
    rw [h1, ← h2]; field_simp

theorem c24_equiv : c24 ↔ Blind.c24 := c30_equiv

theorem c25_equiv : c25 ↔ Blind.c25 := Iff.rfl

theorem c32_equiv : c32 ↔ Blind.c32 := by
  unfold c32 Blind.c32 Blind.ruleOfThree
  constructor
  · intro h k a b hk ha hb
    have := h a b (k * a) (k * b) ha hb (by positivity) (by positivity) (by field_simp)
    exact this.symm
  · intro h p q r x hp hq _ _ hxr
    have h1 : x = r / p * q := by rw [← hxr]; field_simp
    have h2 := h (r / p) p q (by positivity) hp hq
    rw [h1, ← h2]; field_simp

theorem c33_equiv : c33 ↔ Blind.c33 := Iff.rfl

theorem c34_equiv : c34 ↔ Blind.c34 := Iff.rfl

theorem c35_equiv : c35 ↔ Blind.c35 := Iff.rfl

theorem c42_equiv : c42 ↔ Blind.c42 := by
  have e : Hb.luLen = Blind.lu := by
    funext k
    induction k with
    | zero => rfl
    | succ k ih => simp only [Hb.luLen, Blind.lu, ih]
  unfold c42 Blind.c42 Blind.answerRatios Blind.IsWhole
  rw [e]

theorem c49_equiv : c49 ↔ Blind.c49 := Iff.rfl

theorem c50_equiv : c50 ↔ Blind.c50 := by
  unfold c50 Blind.c50
  constructor
  · intro h s d hd hs
    obtain ⟨h1, h2⟩ := h d s hd hs
    generalize 12 * s / d = q at h1 h2 ⊢
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    have h1' : (q : ℚ) * d ≤ 12 * s := by exact_mod_cast h1
    have h2' : (12 : ℚ) * s < (q + 1) * d := by exact_mod_cast h2
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [mul_div_assoc', le_div_iff₀ hd']; exact h1'
    · rw [mul_div_assoc', div_lt_iff₀ hd']; exact h2'
  · intro h D s hD hs
    have h0 := h s D hD hs
    generalize 12 * s / D = q at h0 ⊢
    have hd' : (0 : ℚ) < D := by exact_mod_cast hD
    rw [Int.floor_eq_iff] at h0
    push_cast at h0
    obtain ⟨h1, h2⟩ := h0
    rw [mul_div_assoc', le_div_iff₀ hd'] at h1
    rw [mul_div_assoc', div_lt_iff₀ hd'] at h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end OldestOpen.Listed.r3u29
