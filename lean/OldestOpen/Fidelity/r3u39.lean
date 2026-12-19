import OldestOpen.Listed.r3u39a
import OldestOpen.Listed.r3u39b
import OldestOpen.Fidelity.r3u39Blind

/-!
# Unit r3u39: equivalence of the main and blind statements

For each entry with the same content on both sides, `<name>_equiv : main ↔ blind`. Each proof rewrites one
statement into the other: definitions shown to agree (oblong, even-times-even, odd-times-even, the five kinds of
ratio, the subtraction procedure), re-indexing, and instantiation. Entries whose content differs have no theorem
here; see `work/list/lean-out/r3u39-fidelity.json`.
-/

namespace OldestOpen.Listed.r3u39

namespace Fid

theorem nirr (x : ℝ) : ¬ Irrational x ↔ ∃ q : ℚ, x = q := by
  simp only [Irrational, not_not, Set.mem_range]
  exact ⟨fun ⟨q, h⟩ => ⟨q, h.symm⟩, fun ⟨q, h⟩ => ⟨q, h.symm⟩⟩

theorem oblb {n : ℕ} (hn : 0 < n) : Blind.Oblong n ↔ ¬ IsSquare n :=
  ⟨fun ⟨_, h⟩ ⟨r, hr⟩ => h ⟨r, hr.symm⟩, fun h => ⟨hn, fun ⟨r, hr⟩ => h ⟨r, hr.symm⟩⟩⟩

theorem hob {n : ℕ} (h2 : 2 ≤ n) : Ha.Oblong n ↔ Blind.Oblong n := by
  rw [oblb (by omega)]
  exact ⟨fun h => h.1, fun h => ⟨h, 1, n, by omega, (one_mul n).symm⟩⟩

theorem cnt_eq (n : ℕ) : Ha.cnt n = Blind.oblongBetween n := by
  classical
  unfold Ha.cnt Blind.oblongBetween
  congr 1
  refine Finset.filter_congr (fun m hm => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 hm
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hn : n = 0 := by nlinarith
    subst hn
    norm_num at h1 h2
    omega
  rw [hob hm2]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem bete_iff (n : ℕ) : Blind.ETE n ↔ ∃ k, 1 ≤ k ∧ n = 2 ^ k := by
  constructor
  · rintro ⟨h1, h⟩
    obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
    by_cases hm1 : m = 1
    · subst hm1
      refine ⟨k, ?_, by ring⟩
      rcases k with _ | k
      · simp at h1
      · omega
    · exfalso
      have hd := h k (dvd_mul_right _ _) (by rw [Nat.mul_div_cancel_left _ (by positivity)]; exact hm1)
      rw [Nat.mul_div_cancel_left _ (by positivity)] at hd
      exact (Nat.not_even_iff_odd.2 hm) hd
  · rintro ⟨k, hk, rfl⟩
    refine ⟨lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hk),
      fun j hj hne => ?_⟩
    have hjk : j ≤ k := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 hj
    rw [Nat.pow_div hjk (by norm_num)] at hne ⊢
    exact Nat.even_pow.2 ⟨even_two, fun h0 => hne (by rw [h0])⟩

theorem ete (n : ℕ) : Ha.ETE n ↔ Blind.ETE n := (Ha.ete_iff n).trans (bete_iff n).symm

theorem nopow {n : ℕ} (hn : n ≠ 0) : (∀ k : ℕ, n ≠ 2 ^ k) ↔ ∃ m, Odd m ∧ 1 < m ∧ m ∣ n := by
  constructor
  · intro h
    obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
    refine ⟨m, hm, ?_, dvd_mul_left _ _⟩
    by_contra h1
    have : m = 1 := by obtain ⟨r, rfl⟩ := hm; omega
    subst this
    exact h k (mul_one _)
  · rintro ⟨m, hm, h1, hd⟩ k rfl
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp at h1
    · exact (Nat.not_even_iff_odd.2 hm) (Nat.even_pow.2 ⟨even_two, by omega⟩)

theorem ote {n : ℕ} (hn : 0 < n) : Hb.OTE n ↔ Blind.OTE n :=
  and_congr Iff.rfl (nopow (by omega))

theorem comp {n : ℕ} (h2 : 2 ≤ n) : (∃ d < n, 1 < d ∧ d ∣ n) ↔ ¬ n.Prime := by
  constructor
  · rintro ⟨d, hdn, hd1, hdd⟩ hp
    have := (Nat.prime_def_lt.1 hp).2 d hdn hdd
    omega
  · intro hp
    by_contra hne
    push_neg at hne
    refine hp (Nat.prime_def_lt.2 ⟨h2, fun m hm hmd => ?_⟩)
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · exact absurd (Nat.eq_zero_of_zero_dvd hmd) (by omega)
      · rfl
    · exact absurd hmd (hne m hm h)

theorem mult_iff {a b : ℕ} (hb : 0 < b) (hab : b < a) : Hb.Mult a b ↔ Blind.Multiple a b := by
  constructor
  · rintro ⟨m, -, rfl⟩
    exact ⟨hab, dvd_mul_left b m⟩
  · rintro ⟨-, c, rfl⟩
    refine ⟨c, ?_, mul_comm b c⟩
    by_contra hc
    push_neg at hc
    interval_cases c <;> simp at hab

theorem ms_iff {a b : ℕ} (hb : 0 < b) (P : ℕ → Prop) :
    (∃ m, 2 ≤ m ∧ m * b < a ∧ a < (m + 1) * b ∧ P (a - m * b)) ↔ 2 * b < a ∧ ¬ b ∣ a ∧ P (a % b) := by
  constructor
  · rintro ⟨m, hm, h1, h2, hP⟩
    have hq : a / b = m := Nat.div_eq_of_lt_le h1.le h2
    have hr : a % b = a - m * b := by
      have := Nat.div_add_mod a b
      rw [hq, mul_comm] at this
      omega
    refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_right b hm) h1, fun hd => ?_, hr ▸ hP⟩
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  · rintro ⟨h2, hd, hP⟩
    have hdm := Nat.div_add_mod a b
    rw [mul_comm] at hdm
    refine ⟨a / b, (Nat.le_div_iff_mul_le hb).2 (by omega), ?_, ?_, ?_⟩
    · rcases (Nat.div_mul_le_self a b).lt_or_eq with h | h
      · exact h
      · exact absurd ⟨a / b, by rw [mul_comm]; exact h.symm⟩ hd
    · have := Nat.lt_div_mul_add (a := a) hb
      rw [add_mul, one_mul]
      exact this
    · have : a - a / b * b = a % b := by omega
      rw [this]
      exact hP

theorem anth_rtg {a b r : ℕ} (h : Blind.Anth a b r) : Relation.ReflTransGen Hb.Step (a, b) (r, r) := by
  induction h with
  | eq a => exact Relation.ReflTransGen.refl
  | left hab _ ih => exact Relation.ReflTransGen.head (Or.inr ⟨hab, rfl⟩) ih
  | right hba _ ih => exact Relation.ReflTransGen.head (Or.inl ⟨hba, rfl⟩) ih

theorem rtg_anth {p : ℕ × ℕ} {r : ℕ} (h : Relation.ReflTransGen Hb.Step p (r, r)) :
    Blind.Anth p.1 p.2 r := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Blind.Anth.eq r
  | head hs _ ih =>
    rcases hs with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
    · exact Blind.Anth.right hlt ih
    · exact Blind.Anth.left hlt ih

end Fid

open Fid

theorem c04_equiv : c04 ↔ Blind.c04 := by
  unfold c04 Blind.c04
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun n => imp_congr_right fun h3 =>
    imp_congr_right fun _ => imp_congr (oblb (by omega)).symm Iff.rfl))

theorem c05_equiv : c05 ↔ Blind.c05 := Iff.rfl

theorem c06_equiv : c06 ↔ Blind.c06 := by
  unfold c06 Blind.c06
  constructor
  · intro h
    refine ⟨(oblb (by norm_num)).2 (Ha.not_sq 3 (by norm_num) (by decide)),
      (oblb (by norm_num)).2 (Ha.not_sq 5 (by norm_num) (by decide)),
      (oblb (by norm_num)).2 (Ha.not_sq 6 (by norm_num) (by decide)),
      ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, fun n hn => ⟨⟨n, by simp⟩, fun ho => ?_, fun ⟨m, hm⟩ => ?_⟩⟩
    · have h2 : 2 ≤ n := by
        by_contra hlt
        have : n = 1 := by omega
        subst this
        exact ho.2 ⟨1, rfl⟩
      exact ((h n hn).1 ((hob h2).2 ho)).1
    · obtain ⟨k, hk⟩ := (h n hn).2 ⟨m, hm.symm⟩
      exact ⟨k, by rw [hk]; norm_cast⟩
  · rintro ⟨-, -, -, -, -, -, h⟩ n hn
    refine ⟨fun ho => ?_, fun ⟨r, hr⟩ => ⟨r, ?_⟩⟩
    · have h2 : 2 ≤ n := by
        by_contra hlt
        have : n = 1 := by omega
        subst this
        exact ho.1 ⟨1, rfl⟩
      refine ⟨(h n hn).2.1 ((hob h2).1 ho), fun hi => ?_⟩
      obtain ⟨q, hq⟩ := (h n hn).1
      exact hi ⟨q, hq.symm⟩
    · subst hr
      push_cast
      exact Real.sqrt_mul_self (Nat.cast_nonneg r)

theorem c11_equiv : c11 ↔ Blind.c11 := by
  unfold c11 Blind.c11
  constructor
  · intro h n m h1 h2 h3
    obtain ⟨hs, a, b, hab, he⟩ := h n m h1 h2 h3
    exact ⟨(oblb (lt_of_le_of_lt (Nat.zero_le _) h2)).2 hs, a, b, hab, he.symm⟩
  · rintro h n m h1 h2 h3
    obtain ⟨ho, a, b, hab, he⟩ := h n m h1 h2 h3
    exact ⟨(oblb (lt_of_le_of_lt (Nat.zero_le _) h2)).1 ho, a, b, hab, he.symm⟩

theorem c12_equiv : c12 ↔ Blind.c12 := by
  unfold c12 Blind.c12
  constructor
  · intro h
    refine ⟨fun n m hn hm => (nirr _).1 (h n m hn hm).1, fun n hn => ⟨fun ⟨k, hk⟩ =>
      (nirr _).1 ((h 1 n one_pos hn).2.1 ⟨k, hk.symm⟩), fun ho => (h 1 n one_pos hn).2.2 ((oblb hn).1 ho)⟩,
      ⟨1, one_pos, (nirr _).1 ((h 1 1 one_pos one_pos).2.1 ⟨1, rfl⟩)⟩,
      ⟨2, two_pos, (h 1 2 one_pos two_pos).2.2 (Ha.not_sq 2 (by norm_num) (by decide))⟩⟩
  · rintro ⟨h1, h2, -, -⟩ m n hm hn
    exact ⟨(nirr _).2 (h1 m n hm hn), fun ⟨k, hk⟩ => (nirr _).2 ((h2 n hn).1 ⟨k, hk.symm⟩),
      fun hs => (h2 n hn).2 ((oblb hn).2 hs)⟩

theorem c13_equiv : c13 ↔ Blind.c13 := by
  unfold c13 Blind.c13
  simp only [Fid.cnt_eq]

theorem c14_equiv : c14 ↔ Blind.c14 := by
  unfold c14 Blind.c14
  simp only [div_one, nirr]

theorem c15_equiv : c15 ↔ Blind.c15 := by
  unfold c15 Blind.c15
  constructor
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨a.symm, b.symm, c, d, fun ⟨q, hq, hq2⟩ => e ⟨q, hq, by rw [sq]; exact hq2⟩⟩
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨a.symm, b.symm, c, d, fun ⟨q, hq, hq2⟩ => e ⟨q, hq, by rw [← sq]; exact hq2⟩⟩

theorem cube_irr {n : ℕ} (hn : 0 < n) :
    (∀ x : ℝ, 0 < x → x ^ 3 = n → Irrational x) ↔ ¬ ∃ q : ℚ, q ^ 3 = n := by
  constructor
  · rintro h ⟨q, hq⟩
    have hq0 : 0 < q := by
      by_contra h0
      push_neg at h0
      have : q ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) h0
      have : (0 : ℚ) < n := by exact_mod_cast hn
      linarith
    exact h q (by exact_mod_cast hq0) (by exact_mod_cast hq) ⟨q, rfl⟩
  · rintro h x _ hx3 ⟨q, rfl⟩
    exact h ⟨q, by exact_mod_cast hx3⟩

theorem c18_equiv : c18 ↔ Blind.c18 := by
  unfold c18 Blind.c18
  constructor
  · rintro ⟨h, -, -⟩
    refine ⟨fun n hn => ?_, by norm_num⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · exact (cube_irr (by norm_num)).1 (fun x hx h3 => (h x hx (by rw [h3]; norm_num)).1)
    · exact (cube_irr (by norm_num)).1 (fun x hx h3 => (h x hx (by rw [h3]; norm_num)).1)
    · exact (cube_irr (by norm_num)).1 (fun x hx h3 => (h x hx (by rw [h3]; norm_num)).1)
  · rintro ⟨h, -⟩
    refine ⟨fun x hx hx3 => ?_, fun x hx h8 => ?_, fun x hx h27 => ?_⟩
    · rcases hx3 with h3 | h3 | h3
      · exact ⟨(cube_irr (n := 2) (by norm_num)).2 (h 2 (by decide)) x hx (by rw [h3]; norm_num),
          by rw [h3]; exact fun hi => hi ⟨2, by norm_num⟩⟩
      · exact ⟨(cube_irr (n := 3) (by norm_num)).2 (h 3 (by decide)) x hx (by rw [h3]; norm_num),
          by rw [h3]; exact fun hi => hi ⟨3, by norm_num⟩⟩
      · exact ⟨(cube_irr (n := 4) (by norm_num)).2 (h 4 (by decide)) x hx (by rw [h3]; norm_num),
          by rw [h3]; exact fun hi => hi ⟨4, by norm_num⟩⟩
    · exact (pow_left_inj₀ hx.le (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)).1 (by rw [h8]; norm_num)
    · exact (pow_left_inj₀ hx.le (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)).1 (by rw [h27]; norm_num)

theorem c20_equiv : c20 ↔ Blind.c20 := by
  unfold c20 Blind.c20
  exact ⟨fun h => ⟨fun n k hk => h.1 n k hk, rfl⟩, fun h => ⟨fun n k hk => h.1 n k hk, fun n _ => by omega, rfl⟩⟩

theorem c22_equiv : c22 ↔ Blind.c22 := by
  unfold c22 Blind.c22
  simp only [ete]

theorem c23_equiv : c23 ↔ Blind.c23 := by
  unfold c23 Blind.c23
  constructor
  · intro h n
    obtain ⟨hA, hE, hO⟩ := h n
    refine ⟨hA, fun ho => ?_, fun he => ?_⟩
    · obtain ⟨k, rfl⟩ := ho
      have h1 := (hE ⟨k + 1, by omega⟩).2
      rw [show (2 * k + 1 - 1) / 2 = (2 * k + 1) / 2 by omega,
        show (2 * k + 1 + 1) / 2 = (2 * k + 1) / 2 + 1 by omega]
      refine ⟨h1, ?_⟩
      obtain ⟨i, hi, hd, hq⟩ := hA _ (pow_dvd_pow 2 (by omega : (2 * k + 1) / 2 + 1 ≤ 2 * k + 1))
      rw [hq]
      have := Nat.pow_right_injective (le_refl 2) hd
      congr 1
      omega
    · obtain ⟨k, rfl⟩ := he
      exact hO ⟨k, by omega⟩
  · intro h n
    obtain ⟨hA, hO, hE⟩ := h n
    refine ⟨hA, fun he => ?_, fun ho => ?_⟩
    · obtain ⟨r, hr⟩ := he
      refine ⟨fun i hi => by omega, ?_⟩
      have := (hO ⟨r - 1, by omega⟩).1
      rw [show (n - 1) / 2 = n / 2 by omega, show (n + 1) / 2 = n / 2 + 1 by omega] at this
      exact this
    · obtain ⟨r, hr⟩ := ho
      exact hE ⟨r, by omega⟩

theorem c24_equiv : c24 ↔ Blind.c24 := Iff.rfl

theorem c25_equiv : c25 ↔ Blind.c25 := by
  unfold c25 Blind.c25
  constructor
  · intro h n
    obtain ⟨hp, -, ho⟩ := h (n + 1) (by omega)
    simp only [Nat.add_sub_cancel, pow_zero, one_mul] at hp ho
    refine ⟨fun i hi => ?_, fun he => ?_⟩
    · rw [one_mul]
      exact hp i (n - i) (by omega)
    · obtain ⟨r, hr⟩ := he
      have := ho ⟨r, by omega⟩
      rw [one_mul, this, sq]
  · intro h N hN
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    obtain ⟨hp, he⟩ := h n
    simp only [Nat.add_sub_cancel, pow_zero, one_mul]
    refine ⟨fun i j hij => ?_, fun hE => ?_, fun hO => ?_⟩
    · have := hp i (by omega)
      rw [show n - i = j by omega, one_mul] at this
      exact this
    · obtain ⟨r, hr⟩ := hE
      have := hp ((n + 1) / 2 - 1) (by omega)
      rw [show n - ((n + 1) / 2 - 1) = (n + 1) / 2 by omega, one_mul] at this
      exact this.symm
    · obtain ⟨r, hr⟩ := hO
      have := he ⟨r, by omega⟩
      rw [one_mul] at this
      rw [this, sq]

theorem c26_equiv : c26 ↔ Blind.c26 := by
  unfold c26 Blind.c26
  constructor
  · rintro ⟨h, -, r⟩
    refine ⟨fun n hn he d hd => ?_, r⟩
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · interval_cases d
      · exact absurd (Nat.eq_zero_of_zero_dvd hd) (by omega)
      · rw [Nat.div_one]
        exact iff_of_false (by decide) (Nat.not_odd_iff_even.2 he.1)
    · exact h n he d hd2 hd
  · rintro ⟨h, r⟩
    refine ⟨fun n he d _ hd => h n ?_ he d hd, ⟨by decide, by decide⟩, r⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd he.2 (by decide)
    · exact hn

theorem c29_equiv : c29 ↔ Blind.c29 := by
  unfold c29 Blind.c29
  constructor
  · rintro ⟨h, -⟩
    refine ⟨fun n hn => ?_, by norm_num⟩
    have hn' : n ∈ [24, 28, 40] := by simp only [Finset.mem_insert, Finset.mem_singleton] at hn; simpa using hn
    have hpos : 0 < n := by simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega
    have h1 := h n hn'
    exact ⟨(ote hpos).1 h1, fun ⟨k, hk⟩ => h1.2 k hk⟩
  · rintro ⟨h, h8⟩
    refine ⟨fun n hn => ?_, 24, by simp, h8⟩
    have hn' : n ∈ ({24, 28, 40} : Finset ℕ) := by simp only [List.mem_cons, List.not_mem_nil] at hn; simpa using hn
    have hpos : 0 < n := by simp at hn; omega
    exact (ote hpos).2 (h n hn').1

theorem c30_equiv : c30 ↔ Blind.c30 := by
  unfold c30 Blind.c30
  constructor
  · rintro ⟨h, -⟩
    refine ⟨fun k j hk hj => (ote (by positivity)).1 (h (2 * k + 1) j (odd_two_mul_add_one k) (by omega) hj),
      by norm_num⟩
  · rintro ⟨h, -⟩
    refine ⟨fun o j ho h3 hj => ?_, by decide⟩
    obtain ⟨k, rfl⟩ := ho
    exact (ote (by positivity)).2 (h k j (by omega) hj)

theorem c32_equiv : c32 ↔ Blind.c32 := by
  unfold c32 Blind.c32
  constructor
  · intro h p hp
    have hp' : p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp; simpa using hp
    have h2 : 2 ≤ p := by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega
    obtain ⟨ho, hd⟩ := h p hp'
    exact ⟨ho, Nat.prime_def_lt.2 ⟨h2, fun m hm hmd => hd m hmd hm⟩⟩
  · intro h n hn
    have hn' : n ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil] at hn; simpa using hn
    obtain ⟨ho, hp⟩ := h n hn'
    exact ⟨ho, fun d hd hdn => (Nat.prime_def_lt.1 hp).2 d hdn hd⟩

theorem c33_equiv : c33 ↔ Blind.c33 := by
  unfold c33 Blind.c33
  constructor
  · rintro ⟨h, r⟩
    refine ⟨fun n hn => ?_, r⟩
    have hn' : n ∈ [9, 15, 21, 25, 27, 33, 35, 39] := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn; simpa using hn
    have h2 : 2 ≤ n := by simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega
    obtain ⟨ho, hc⟩ := h n hn'
    exact ⟨ho, by omega, (comp h2).1 hc⟩
  · rintro ⟨h, r⟩
    refine ⟨fun n hn => ?_, r⟩
    have hn' : n ∈ ({9, 15, 21, 25, 27, 33, 35, 39} : Finset ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil] at hn; simpa using hn
    obtain ⟨ho, h1, hc⟩ := h n hn'
    exact ⟨ho, (comp h1).2 hc⟩

theorem c34_equiv : c34 ↔ Blind.c34 := by
  unfold c34 Blind.c34
  constructor
  · rintro ⟨h9, h25, hc, -⟩
    exact ⟨by decide, by decide, (comp (by norm_num)).1 h9, (comp (by norm_num)).1 h25, hc⟩
  · rintro ⟨-, -, h9, h25, hc⟩
    exact ⟨(comp (by norm_num)).2 h9, (comp (by norm_num)).2 h25, hc, by decide⟩

theorem c37_equiv : c37 ↔ Blind.c37 := by
  unfold c37 Blind.c37
  refine forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨g, hg⟩, h⟩
    refine ⟨⟨g, (rtg_anth hg : Blind.Anth a b g)⟩, fun r hr => ?_⟩
    obtain ⟨ho, hda, hdb, hc⟩ := h r (anth_rtg hr)
    exact ⟨fun h1 => hc.1 h1, fun h1 => ⟨fun hcop => h1 (hc.2 hcop), ho, hda, hdb⟩⟩
  · rintro ⟨⟨r, hr⟩, h⟩
    refine ⟨⟨r, anth_rtg hr⟩, fun g hg => ?_⟩
    have hA : Blind.Anth a b g := rtg_anth hg
    by_cases h1 : g = 1
    · subst h1
      exact ⟨odd_one, one_dvd _, one_dvd _, iff_of_true rfl ((h 1 hA).1 rfl)⟩
    · obtain ⟨hnc, ho, hda, hdb⟩ := (h g hA).2 h1
      exact ⟨ho, hda, hdb, iff_of_false h1 hnc⟩

theorem c40_equiv : c40 ↔ Blind.c40 := by
  unfold c40 Blind.c40
  refine forall_congr' fun n => iff_congr Iff.rfl ⟨fun ⟨k, hp, hn⟩ => ⟨k + 1, by omega, hp, ?_⟩, ?_⟩
  · rw [Nat.add_sub_cancel]; exact hn
  · rintro ⟨k, hk, hp, hn⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hn
    exact ⟨j, hp, hn⟩

theorem c42_equiv : c42 ↔ Blind.c42 := by
  unfold c42 Blind.c42
  refine forall_congr' fun a => forall_congr' fun b => imp_congr_right fun hb => imp_congr_right fun hab => ?_
  have e1 := mult_iff hb hab
  have e2 : Hb.MSPart a b ↔ Blind.MultSuperparticular a b := ms_iff hb (fun x => x ∣ b)
  have e3 : Hb.MSPartient a b ↔ Blind.MultSuperpartient a b := ms_iff hb (fun x => ¬ x ∣ b)
  have e4 : Hb.SPart a b ↔ Blind.Superparticular a b := Iff.rfl
  have e5 : Hb.SPartient a b ↔ Blind.Superpartient a b := Iff.rfl
  rw [e1, e2, e3, e4, e5]

theorem c44_equiv : c44 ↔ Blind.c44 := by
  unfold c44 Blind.c44
  exact ⟨fun h k m hk hm => h m k hm hk, fun h m j hm hj => h j m hj hm⟩

theorem c45_equiv : c45 ↔ Blind.c45 := Iff.rfl

theorem c27_equiv : c27 ↔ Blind.c27 := by
  unfold c27 Blind.c27 Hb.ETO Blind.ETO
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun n _ => (h1 n).trans ⟨fun ⟨o, ⟨k, hk⟩, e⟩ => ⟨k, by rw [e, hk]⟩,
      fun ⟨k, e⟩ => ⟨2 * k + 1, ⟨k, rfl⟩, e⟩⟩, h2, fun k => ?_⟩
    obtain ⟨-, e1, -, e2⟩ := h3 (2 * k + 1) ⟨k, rfl⟩
    rw [show 2 * (2 * (k + 1) + 1) = 2 * (2 * k + 1 + 2) by ring]
    exact ⟨e1, e2⟩
  · rintro ⟨h1, h2, h3⟩
    have key : ∀ n, (Even n ∧ Odd (n / 2)) ↔ ∃ o, Odd o ∧ n = 2 * o := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · constructor
        · rintro ⟨_, h⟩; simp at h
        · rintro ⟨o, ho, e⟩
          obtain rfl : o = 0 := by omega
          simp at ho
      · rw [h1 n hn]
        exact ⟨fun ⟨k, e⟩ => ⟨2 * k + 1, ⟨k, rfl⟩, e⟩, fun ⟨o, ⟨k, hk⟩, e⟩ => ⟨k, by rw [e, hk]⟩⟩
    refine ⟨key, h2, fun o ho => ?_⟩
    obtain ⟨k, rfl⟩ := ho
    obtain ⟨e1, e2⟩ := h3 k
    rw [show 2 * (2 * k + 1 + 2) = 2 * (2 * (k + 1) + 1) by ring]
    refine ⟨(key _).2 ⟨2 * (k + 1) + 1, ⟨k + 1, rfl⟩, rfl⟩, e1, fun m hm1 hm2 hm => ?_, e2⟩
    obtain ⟨o', ⟨j, rfl⟩, e⟩ := (key m).1 hm
    omega

theorem Fid.pair_of_mid (f : ℕ → ℕ) (op : ℕ → ℕ → ℕ) (hc : ∀ x y, op x y = op y x)
    (h1 : ∀ a m, op (f a) (f (a + 2 * m)) = op (f (a + m)) (f (a + m)))
    (h2 : ∀ a m, op (f a) (f (a + 2 * m + 1)) = op (f (a + m)) (f (a + m + 1))) :
    ∀ s L i, i ≤ L → op (f (s + i)) (f (s + L - i)) = op (f s) (f (s + L)) := by
  have key : ∀ s L i, 2 * i ≤ L → op (f (s + i)) (f (s + L - i)) = op (f s) (f (s + L)) := by
    intro s L i hi
    obtain ⟨M, hM | hM⟩ := Nat.even_or_odd' (L - 2 * i)
    · rw [show s + L - i = s + i + 2 * M by omega, show s + L = s + 2 * (i + M) by omega, h1, h1,
        show s + (i + M) = s + i + M by omega]
    · rw [show s + L - i = s + i + 2 * M + 1 by omega, show s + L = s + 2 * (i + M) + 1 by omega, h2, h2,
        show s + (i + M) = s + i + M by omega]
  intro s L i hi
  by_cases h : 2 * i ≤ L
  · exact key s L i h
  · have := key s L (L - i) (by omega)
    rw [show s + (L - i) = s + L - i by omega, show s + L - (L - i) = s + i by omega] at this
    rw [hc]; exact this

theorem c31_equiv : c31 ↔ Blind.c31 := by
  have e : Blind.c31 ↔ ∀ i j a m : ℕ,
      Hb.Tab a j + Hb.Tab (a + 2 * m) j = 2 * Hb.Tab (a + m) j ∧
      Hb.Tab a j + Hb.Tab (a + 2 * m + 1) j = Hb.Tab (a + m) j + Hb.Tab (a + m + 1) j ∧
      Hb.Tab i a * Hb.Tab i (a + 2 * m) = Hb.Tab i (a + m) ^ 2 ∧
      Hb.Tab i a * Hb.Tab i (a + 2 * m + 1) = Hb.Tab i (a + m) * Hb.Tab i (a + m + 1) := Iff.rfl
  rw [e]; unfold c31
  constructor
  · rintro ⟨hc, hr⟩ i j a m
    have c1 := hc j a (2 * m) m (by omega)
    have c2 := hc j a (2 * m + 1) m (by omega)
    have r1 := hr i a (2 * m) m (by omega)
    have r2 := hr i a (2 * m + 1) m (by omega)
    rw [show a + 2 * m - m = a + m by omega] at c1 r1
    rw [show a + (2 * m + 1) - m = a + m + 1 by omega, show a + (2 * m + 1) = a + 2 * m + 1 by omega] at c2 r2
    exact ⟨by omega, by omega, by rw [sq]; exact r1.symm, r2.symm⟩
  · intro h
    refine ⟨fun j => Fid.pair_of_mid (fun a => Hb.Tab a j) (· + ·) Nat.add_comm (fun a m => ?_)
      (fun a m => (h 0 j a m).2.1), fun o => Fid.pair_of_mid (fun a => Hb.Tab o a) (· * ·) Nat.mul_comm
      (fun a m => ?_) (fun a m => (h o 0 a m).2.2.2)⟩
    · show Hb.Tab a j + Hb.Tab (a + 2 * m) j = Hb.Tab (a + m) j + Hb.Tab (a + m) j
      rw [(h 0 j a m).1, two_mul]
    · show Hb.Tab o a * Hb.Tab o (a + 2 * m) = Hb.Tab o (a + m) * Hb.Tab o (a + m)
      rw [(h o 0 a m).2.2.1, sq]

end OldestOpen.Listed.r3u39
