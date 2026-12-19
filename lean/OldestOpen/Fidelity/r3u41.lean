import OldestOpen.Listed.r3u41a
import OldestOpen.Listed.r3u41b
import OldestOpen.Fidelity.r3u41Blind

/-!
# Unit r3u41 — fidelity: main statements against the blind restatements

For closed numerical records (no variables) both sides are decided by computation; the
equivalence then records that the two say the same finite facts.
-/

namespace OldestOpen.Listed.r3u41

open Ha Hb

theorem c01_equiv : c01 ↔ Blind.c01 := by
  unfold c01 Blind.c01
  constructor
  · intro h
    exact ⟨by norm_num, fun a b c ha hab hbc e => h a b c ha hab hbc (e.trans (mul_comm _ _))⟩
  · rintro ⟨-, h⟩ a b c ha hab hbc e
    exact h a b c ha hab hbc (e.trans (mul_comm _ _))

theorem c02_equiv : c02 ↔ Blind.c02 := by
  unfold c02 Blind.c02
  constructor
  · intro h
    exact ⟨by norm_num, fun a b c ha hab hbc e => h a b c ha hab hbc (e.trans (mul_comm _ _)),
      by norm_num⟩
  · rintro ⟨-, h, -⟩ a b c ha hab hbc e
    exact h a b c ha hab hbc (e.trans (mul_comm _ _))

/-- Main counts 6 = 1·2·3 as solid (sides ≥ 1), the blind requires sides ≥ 2; the two agree
because the claim scales: apply the blind statement to 8a, 8H, 8A, 8c. -/
theorem c03_equiv : c03 ↔ Blind.c03 := by
  constructor
  · intro h a H A c sa sc ha haH hHc haA hAc hA hH
    have sa' : IsSolid a := by
      obtain ⟨x, y, z, hx, hy, hz, e⟩ := sa
      exact ⟨x, y, z, by omega, by omega, by omega, e⟩
    have sc' : IsSolid c := by
      obtain ⟨x, y, z, hx, hy, hz, e⟩ := sc
      exact ⟨x, y, z, by omega, by omega, by omega, e⟩
    obtain ⟨h1, -, -⟩ := h a H A c ha haH hHc haA hAc sa' sc' (by omega)
      (by rw [mul_comm c (H - a), mul_comm a (c - H)]; exact hH)
    refine ⟨(mul_comm a c).trans h1, ?_⟩
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
    exact_mod_cast h1
  · intro h a H A c ha haH hHc haA hAc _ _ hA hH
    have s1 : Blind.IsSolid (8 * a) := ⟨2, 2, 2 * a, le_rfl, le_rfl, by omega, by ring⟩
    have s2 : Blind.IsSolid (8 * c) := ⟨2, 2, 2 * c, le_rfl, le_rfl, by omega, by ring⟩
    have e1 : 8 * H - 8 * a = 8 * (H - a) := by omega
    have e2 : 8 * c - 8 * H = 8 * (c - H) := by omega
    have hH8 : (8 * H - 8 * a) * (8 * c) = (8 * c - 8 * H) * (8 * a) := by
      rw [e1, e2]
      calc 8 * (H - a) * (8 * c) = 64 * (c * (H - a)) := by ring
        _ = 64 * (a * (c - H)) := by rw [hH]
        _ = 8 * (c - H) * (8 * a) := by ring
    obtain ⟨h1, -⟩ := h (8 * a) (8 * H) (8 * A) (8 * c) s1 s2 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hH8
    have h64 : 64 * (a * c) = 64 * (A * H) := by
      calc 64 * (a * c) = 8 * a * (8 * c) := by ring
        _ = 8 * A * (8 * H) := h1
        _ = 64 * (A * H) := by ring
    have h2 : a * c = A * H := Nat.eq_of_mul_eq_mul_left (by norm_num) h64
    refine ⟨(mul_comm c a).trans h2, by omega, ?_⟩
    zify [haH.le, hHc.le] at hH
    have : (H : ℤ) * (a + c) = 2 * (a * c) := by linear_combination hH
    exact_mod_cast this

theorem c04_equiv : c04 ↔ Blind.c04 :=
  ⟨fun _ => by norm_num [Blind.c04, Blind.pitch, Blind.heptachord, Blind.semitone, Blind.tone],
    fun _ => c04_true⟩

theorem c05_equiv : c05 ↔ Blind.c05 :=
  ⟨fun _ => by
    refine ⟨by norm_num, rfl, rfl, ?_⟩
    norm_num [Blind.pitch, Blind.octachord, Blind.semitone, Blind.tone], fun _ => c05_true⟩

theorem c07_equiv : c07 ↔ Blind.c07 :=
  ⟨fun _ => by norm_num [Blind.c07, Blind.pitch, Blind.octachord, Blind.semitone, Blind.tone],
    fun _ => c07_true⟩

theorem c08_equiv : c08 ↔ Blind.c08 := by
  have hst : Blind.tone ≠ Blind.semitone := by norm_num [Blind.tone, Blind.semitone]
  refine ⟨fun _ => ?_, fun _ => c08_true⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> norm_num [Blind.pitch, Blind.heptachord, Blind.semitone, Blind.tone]
  · intro i hi
    interval_cases i <;>
      simp [Blind.window, Blind.heptachord, List.count_cons, hst]
  · intro p hp
    interval_cases p
    · exact ⟨0, by norm_num, by
        simp only [Blind.window, Blind.heptachord, List.drop_zero, List.take_succ_cons,
          List.take_zero]
        exact List.idxOf_cons_eq _ rfl⟩
    · exact ⟨2, by norm_num, by
        simp only [Blind.window, Blind.heptachord, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero]
        rw [List.idxOf_cons_ne _ hst, List.idxOf_cons_eq _ rfl]⟩
    · exact ⟨1, by norm_num, by
        simp only [Blind.window, Blind.heptachord, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero]
        rw [List.idxOf_cons_ne _ hst, List.idxOf_cons_ne _ hst, List.idxOf_cons_eq _ rfl]⟩
  · intro i hi
    interval_cases i <;> norm_num [Blind.pitch, Blind.octachord, Blind.semitone, Blind.tone]
  · intro i hi
    interval_cases i <;>
      simp [Blind.window, Blind.octachord, List.count_cons, hst]
  · intro p hp
    interval_cases p
    · exact ⟨0, by norm_num, by
        simp only [Blind.window, Blind.octachord, List.drop_zero, List.take_succ_cons,
          List.take_zero]
        exact List.idxOf_cons_eq _ rfl⟩
    · exact ⟨3, by norm_num, by
        simp only [Blind.window, Blind.octachord, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero]
        rw [List.idxOf_cons_ne _ hst, List.idxOf_cons_eq _ rfl]⟩
    · exact ⟨2, by norm_num, by
        simp only [Blind.window, Blind.octachord, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero]
        rw [List.idxOf_cons_ne _ hst, List.idxOf_cons_ne _ hst, List.idxOf_cons_eq _ rfl]⟩
    · exact ⟨1, by norm_num, by
        simp only [Blind.window, Blind.octachord, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero]
        rw [List.idxOf_cons_ne _ hst, List.idxOf_cons_ne _ hst, List.idxOf_cons_ne _ hst,
          List.idxOf_cons_eq _ rfl]⟩

theorem c09_equiv : c09 ↔ Blind.c09 := by
  unfold c09 Blind.c09 Blind.tone Blind.semitone
  exact Iff.rfl

theorem c10_equiv : c10 ↔ Blind.c10 :=
  ⟨fun h => ⟨h, by norm_num [Blind.greaterSystem, Blind.semitone, Blind.tone]⟩, fun h => h.1⟩

theorem c11_equiv : c11 ↔ Blind.c11 := by
  have hst : Blind.tone ≠ Blind.semitone := by norm_num [Blind.tone, Blind.semitone]
  refine ⟨fun _ => ⟨rfl, ?_, ?_, ?_, ?_⟩, fun _ => c11_true⟩
  · simp [Blind.greaterSystem, List.count_cons, hst, hst.symm]
  · simp [Blind.greaterSystem, List.count_cons, hst, hst.symm]
  · norm_num [Blind.greaterSystem, Blind.semitone, Blind.tone]
  · norm_num [Blind.pitch, Blind.greaterSystem, Blind.semitone, Blind.tone]

theorem c12_equiv : c12 ↔ Blind.c12 :=
  ⟨fun _ => by norm_num [Blind.c12, Blind.pitch, Blind.greaterSystem, Blind.semitone, Blind.tone],
    fun _ => c12_true⟩

theorem c14_equiv : c14 ↔ Blind.c14 := by
  unfold c14 Blind.c14 Blind.tone Blind.semitone
  norm_num

theorem c15_equiv : c15 ↔ Blind.c15 := by
  unfold c15 Blind.c15
  constructor
  · rintro ⟨h0, h⟩; exact ⟨h0, fun n hn => h n (by omega) (by omega)⟩
  · rintro ⟨h0, h⟩; exact ⟨h0, fun n hn hn2 => h n (by omega)⟩

theorem c16_equiv : c16 ↔ Blind.c16 := by
  unfold c16 Blind.c16
  constructor
  · rintro ⟨a, b, h⟩; exact ⟨a, b, fun s hs => ⟨(h s hs).2.1, (h s hs).2.2, (h s hs).1⟩⟩
  · rintro ⟨a, b, h⟩; exact ⟨a, b, fun s hs => ⟨(h s hs).2.2, (h s hs).1, (h s hs).2.1⟩⟩

theorem c17_equiv : c17 ↔ Blind.c17 := by
  unfold c17 Blind.c17
  constructor
  · intro h n he h2; exact h n h2 he
  · intro h n h2 he; exact h n he h2

theorem c18_equiv : c18 ↔ Blind.c18 := by
  unfold c18 Blind.c18
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨a, b, fun m hm => by simpa using c m hm, d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨a, b, fun m hm => by simpa using c m hm, d⟩

theorem c19_equiv : c19 ↔ Blind.c19 := by
  unfold c19 Blind.c19
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, fun s hs => ⟨(h s hs).1, (h s hs).2, ⟨fun e => ?_, fun e => by subst e; rfl⟩⟩⟩
    rcases lt_trichotomy s 4 with l | l | l
    · exact absurd e (ne_of_gt ((h s hs).1 l))
    · exact l
    · exact absurd e (ne_of_lt ((h s hs).2 l))
  · rintro ⟨a, h⟩; exact ⟨a, fun s hs => ⟨(h s hs).1, (h s hs).2.1⟩⟩

theorem c20_equiv : c20 ↔ Blind.c20 := by
  unfold c20 Blind.c20 Nat.Perfect
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h2, by norm_num⟩, by rw [h1], rfl, fun n h0 h6 p => ?_,
      fun n h1' h10 => ⟨fun p => (h3 n h1' h10).1 p.1, fun e => ⟨(h3 n h1' h10).2 e, by omega⟩⟩⟩
    have := (h3 n h0 (by omega)).1 p.1
    omega
  · rintro ⟨hp, hd, -, -, h5⟩
    exact ⟨by rw [hd], hp.1,
      fun n h1 h10 => ⟨fun s => (h5 n h1 h10).1 ⟨s, by omega⟩, fun e => ((h5 n h1 h10).2 e).1⟩⟩

theorem c21_equiv : c21 ↔ Blind.c21 := by
  unfold c21 Blind.c21
  constructor
  · rintro ⟨a, b, -, c, -, d, e⟩; exact ⟨a, b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩; exact ⟨a, b, by decide, c, by decide, d, e⟩

theorem c22_equiv : c22 ↔ Blind.c22 :=
  ⟨fun _ => by unfold Blind.c22; decide, fun _ => c22_true⟩

theorem c23_equiv : c23 ↔ Blind.c23 := by
  have hC : ∀ k, (∀ r : ℕ, 2 ≤ r → Blind.IsCube (r ^ (k - 1))) ↔ cubePlace k := fun k =>
    forall₂_congr fun r _ => ⟨fun ⟨m, e⟩ => ⟨m, e.symm⟩, fun ⟨m, e⟩ => ⟨m, e.symm⟩⟩
  have hB : ∀ k, (∀ r : ℕ, 2 ≤ r → IsSquare (r ^ (k - 1)) ∧ Blind.IsCube (r ^ (k - 1))) ↔
      sqPlace k ∧ cubePlace k := fun k => by
    rw [← hC]
    exact ⟨fun h => ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩,
      fun h r hr => ⟨h.1 r hr, h.2 r hr⟩⟩
  have hS : ∀ k, (∀ r : ℕ, 2 ≤ r → IsSquare (r ^ (k - 1))) ↔ sqPlace k := fun k => Iff.rfl
  unfold c23 Blind.c23
  simp only [hB, hC, hS]
  refine forall_congr' fun k => imp_congr_right fun h1 => imp_congr_right fun h7 => ?_
  interval_cases k <;> simp <;> tauto

theorem c24_equiv : c24 ↔ Blind.c24 := by
  have small : ∀ n, n ≤ 2 → ¬ EvenlyEven n := by
    rintro n hn ⟨k, hk, rfl⟩
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    norm_num at this
    omega
  unfold c24 Blind.c24
  constructor
  · rintro ⟨⟨-, hc⟩, he⟩
    refine ⟨⟨2, rfl⟩, ?_, fun n h3 h10 => he n (by omega) h10⟩
    rintro n h2 h8 ⟨m, rfl⟩
    have hm : 2 ≤ m := by
      rcases Nat.lt_or_ge m 2 with h | h
      · interval_cases m <;> simp at h2
      · exact h
    exact absurd h8 (not_lt.mpr (hc m hm))
  · rintro ⟨-, hc, he⟩
    refine ⟨⟨rfl, fun m hm => ?_⟩, fun n h1 h10 => ?_⟩
    · by_contra hlt
      exact hc (m ^ 3) (le_trans hm (Nat.le_self_pow (by norm_num) m)) (not_le.mp hlt) ⟨m, rfl⟩
    · rcases Nat.lt_or_ge n 3 with h | h
      · exact iff_of_false (small n (by omega)) (by omega)
      · exact he n h h10

theorem c26_equiv : c26 ↔ Blind.c26 := Iff.rfl

theorem c27_equiv : c27 ↔ Blind.c27 := ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

theorem c28_equiv : c28 ↔ Blind.c28 := by
  unfold c28 Blind.c28
  constructor
  · intro h
    exact ⟨fun n hn => (h n hn).1, by norm_num, fun n hn => (h n hn).2.2⟩
  · rintro ⟨a, -, c⟩ n hn
    refine ⟨a n hn, ?_, c n hn⟩
    rw [add_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

theorem c29_equiv : c29 ↔ Blind.c29 := by
  unfold c29 Blind.c29
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · exact h n hn
  · intro h n _; exact h n

theorem c30_equiv : c30 ↔ Blind.c30 := by
  unfold c30 Blind.c30
  constructor
  · rintro ⟨a, b, -, c, d⟩; exact ⟨a, fun n h => (b n h).symm, c, d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨a, fun n h => (b n h).symm, by norm_num, c, d⟩

/-- The blind side does not state that the heteromecic lies between the two squares; that is
part of being their mean, and is added here. -/
theorem c33_equiv : c33 ↔ Blind.c33 := by
  unfold c33 Blind.c33
  constructor
  · intro h n hn
    obtain ⟨⟨-, -, e⟩, ⟨-, -, ne⟩⟩ := h n hn
    refine ⟨by rw [show n * n * ((n + 1) * (n + 1)) = n ^ 2 * (n + 1) ^ 2 by ring, e]; ring, ?_⟩
    rwa [show ((n + 1) * (n + 1)) ^ 2 = (n + 1) ^ 2 * (n + 1) ^ 2 by ring]
  · intro h n hn
    obtain ⟨e, ne⟩ := h n hn
    refine ⟨⟨by nlinarith, by nlinarith, ?_⟩, ⟨by nlinarith, by nlinarith, ?_⟩⟩
    · rw [show n ^ 2 * (n + 1) ^ 2 = n * n * ((n + 1) * (n + 1)) by ring, e]; ring
    · rwa [show ((n + 1) * (n + 1)) ^ 2 = (n + 1) ^ 2 * (n + 1) ^ 2 by ring] at ne

theorem c34_equiv : c34 ↔ Blind.c34 := by
  unfold c34 Blind.c34
  constructor
  · rintro ⟨a, ⟨n, p, q⟩, c, d, e⟩; exact ⟨a, fun h => q (h n p), c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩
    push Not at b
    exact ⟨a, b, c, d, e⟩

theorem c36_equiv : c36 ↔ Blind.c36 := by
  unfold c36 Blind.c36
  constructor
  · rintro ⟨-, h⟩ d hd k
    have := h (d + 2) (by omega) k
    simpa [poly, Blind.polygonal] using this
  · intro hb
    refine ⟨fun n => ?_, fun k hk n => ?_⟩
    · rw [hb 2 (by norm_num) n]
      unfold Blind.polygonal
      rcases n with _ | n
      · simp
      · have h2 : 2 ∣ (n + 1) * n := by
          rw [mul_comm]; exact (Nat.even_mul_succ_self n).two_dvd
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_div_cancel' h2]
        ring
    · have := hb (k - 2) (by omega) n
      rw [show k - 2 + 2 = k by omega] at this
      rw [this]
      rfl

theorem c37_equiv : c37 ↔ Blind.c37 := by
  unfold c37 Blind.c37
  constructor
  · rintro ⟨h, -⟩ r hr j
    have p2 : r ^ (6 * j) = (r ^ (2 * j)) ^ 3 := by rw [← pow_mul]; congr 1; ring
    have p3 : r ^ (6 * j) = (r ^ (3 * j)) ^ 2 := by rw [← pow_mul]; congr 1; ring
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩, ⟨p2, ⟨1, by simp⟩⟩, ⟨p3, ⟨1, by simp⟩⟩⟩
    · obtain ⟨sq, ⟨m, hm⟩, -, -⟩ := h r hr j hj
      exact ⟨sq, ⟨m, hm.symm⟩, ⟨p2, sq⟩, ⟨p3, ⟨m, hm.symm⟩⟩⟩
  · intro h
    refine ⟨fun a ha j _ => ?_, by norm_num⟩
    obtain ⟨hsq, ⟨m, hm⟩, ⟨p2, ⟨t, ht⟩⟩, ⟨p3, ⟨c, hc⟩⟩⟩ := h a ha j
    exact ⟨hsq, ⟨m, hm.symm⟩, ⟨t, by rw [p2, ht, pow_two]⟩, ⟨c, by rw [p3, ← hc]⟩⟩

theorem c41_equiv : c41 ↔ Blind.c41 := by
  have e : ∀ n, sd n = Blind.sideDiam n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [sd, Blind.sideDiam, ih]
  unfold c41 Blind.c41
  simp only [e]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨a, b⟩
    refine ⟨a, b, fun m => ?_⟩
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ (fun i => (Blind.sideDiam i).1 ^ 2),
        Finset.sum_range_succ (fun i => (Blind.sideDiam i).1 ^ 2)]
      linear_combination ih + b (2 * m)

theorem c42_equiv : c42 ↔ Blind.c42 := Iff.rfl

theorem c45_equiv : c45 ↔ Blind.c45 := by
  unfold c45 Blind.c45
  constructor
  · rintro ⟨-, h, -⟩ n hn q hq; exact h n hn ⟨q, hq⟩
  · intro b
    refine ⟨fun ⟨q, hq⟩ => b 8 (by norm_num) q (by rw [hq]; norm_num),
      fun n hn ⟨q, hq⟩ => b n hn q hq, by decide⟩

theorem c46_equiv : c46 ↔ Blind.c46 := by
  unfold c46 Blind.c46
  constructor
  · intro h r hr
    obtain ⟨a, b, ha, hb, e⟩ := h r (by simpa using hr)
    exact ⟨a, ha, b, hb, e⟩
  · intro h r hr
    obtain ⟨a, ha, b, hb, e⟩ := h r (by simpa using hr)
    exact ⟨a, b, ha, hb, e⟩

theorem c48_equiv : c48 ↔ Blind.c48 := Iff.rfl

theorem c49_equiv : c49 ↔ Blind.c49 := by
  unfold c49 Blind.c49 Blind.tone
  norm_num

theorem c50_equiv : c50 ↔ Blind.c50 := by
  unfold c50 Blind.c50
  norm_num

theorem c43_equiv : c43 ↔ Blind.c43 := by
  unfold c43 Blind.c43 Blind.pitch Blind.octachord Blind.tone Blind.semitone
  norm_num

theorem c47_equiv : c47 ↔ Blind.c47 := Iff.rfl

end OldestOpen.Listed.r3u41
