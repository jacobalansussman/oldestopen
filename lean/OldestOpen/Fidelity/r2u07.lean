import OldestOpen.Listed.r2u07a
import OldestOpen.Fidelity.r2u07Blind

/-!
# Fidelity check, unit r2u07, half a (Euclid VII.10-34)

`OldestOpen.Listed.r2u07a` and `OldestOpen.Listed.r2u07b` both declare
`OldestOpen.Listed.r2u07.SameRatios`, so they cannot be imported together; half b
(VII.35 - VIII.19) is checked in `OldestOpen.Fidelity.r2u07b`.

The main side states "same ratio" by Def. VII.20 (`SameRatio`), the blind side by equality of
rational quotients; `sr_iff_q` carries one to the other for positive numbers.
All shared names c01-c25 are proved equivalent.
-/

namespace OldestOpen.Fidelity.r2u07

open OldestOpen.Listed.r2u07

private lemma q_iff {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (a : ℚ) / b = c / d ↔ a * d = b * c := by
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hb.ne') (Nat.cast_ne_zero.mpr hd.ne')]
  norm_cast
  rw [Nat.mul_comm c b]

private lemma sr_iff_mul {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    SameRatio a b c d ↔ a * d = b * c := by
  constructor
  · rintro ⟨k, n, e, f, -, -, rfl, rfl, rfl, rfl⟩; ring
  · intro h
    have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
    obtain ⟨k, n, hkn, hk, hn⟩ := Nat.exists_coprime a b
    set g := Nat.gcd a b
    have h1 : k * d = n * c := by
      apply Nat.eq_of_mul_eq_mul_left hg0
      calc g * (k * d) = a * d := by rw [hk]; ring
        _ = b * c := h
        _ = g * (n * c) := by rw [hn]; ring
    have hkc : k ∣ c := hkn.dvd_of_dvd_mul_left ⟨d, by rw [← h1]⟩
    obtain ⟨f, hf⟩ := hkc
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [hk, h0] at ha; simp at ha
      · exact h0
    have hd : d = n * f := by
      apply Nat.eq_of_mul_eq_mul_left hk0
      rw [h1, hf]; ring
    have hf0 : 0 < f := by
      rcases Nat.eq_zero_or_pos f with h0 | h0
      · rw [hf, h0] at hc; simp at hc
      · exact h0
    exact ⟨k, n, g, f, hg0, hf0, hk, hn, hf, hd⟩

private lemma sr_iff_q {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    SameRatio a b c d ↔ (a : ℚ) / b = c / d := by
  rw [sr_iff_mul ha hb hc, q_iff hb hd]

private lemma sr2 {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Blind.SameRatios ![a, b] ![c, d] ↔ (a : ℚ) / b = c / d := by
  constructor
  · intro h; simpa using h 0 1
  · intro h i j
    have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hc' : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [div_eq_div_iff hb' hd'] at h
    fin_cases i <;> fin_cases j <;> simp [ha', hb', hc', hd'] <;> field_simp <;> linarith

private lemma least2 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Blind.LeastInRatio ![a, b] ↔ IsLeastPair a b := by
  constructor
  · rintro ⟨-, hL⟩ c d hc hd hs
    have hpos : Blind.Pos ![c, d] := fun i => by fin_cases i <;> simp [hc, hd]
    have := hL ![c, d] hpos ((sr2 ha hb hc hd).2 ((sr_iff_q hc hd ha hb).1 hs).symm)
    exact ⟨by simpa using this 0, by simpa using this 1⟩
  · intro hL
    refine ⟨fun i => by fin_cases i <;> simp [ha, hb], fun g hg hs i => ?_⟩
    have h01 : (a : ℚ) / b = g 0 / g 1 := by simpa using hs 0 1
    obtain ⟨h1, h2⟩ := hL (g 0) (g 1) (hg 0) (hg 1)
      ((sr_iff_q (hg 0) (hg 1) ha hb).2 h01.symm)
    fin_cases i
    · simpa using h1
    · simpa using h2

private lemma comp_iff {a : ℕ} : Composite a ↔ 1 < a ∧ ¬ a.Prime := by
  constructor
  · rintro ⟨d, h2, hlt, hd⟩
    refine ⟨by omega, fun hp => ?_⟩
    rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega
  · rintro ⟨h1, hnp⟩
    exact ⟨a.minFac, (Nat.minFac_prime (by omega)).two_le,
      (Nat.not_prime_iff_minFac_lt (by omega)).1 hnp, Nat.minFac_dvd a⟩

theorem c01_equiv : OldestOpen.Listed.r2u07.c01 ↔ OldestOpen.Listed.r2u07.Blind.c01 := by
  constructor
  · intro H a b c d ha hb hc hd hab hcd hq hac
    rcases H a b c d ha hb hc hd ⟨hab, hcd, (sr_iff_q ha hb hc hd).2 hq⟩ hac with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨Or.inr ⟨h1, h2⟩, (sr_iff_q ha hc hb hd).1 h3⟩
    · exact ⟨Or.inl ⟨h1, h2⟩, (sr_iff_q ha hc hb hd).1 h3⟩
  · rintro H a b c d ha hb hc hd ⟨hab, hcd, hs⟩ hac
    obtain ⟨h1, h2⟩ := H a b c d ha hb hc hd hab hcd ((sr_iff_q ha hb hc hd).1 hs) hac
    have hs' := (sr_iff_q ha hc hb hd).2 h2
    rcases h1 with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inr ⟨p, q, hs'⟩
    · exact Or.inl ⟨p, q, hs'⟩

theorem c02_equiv : OldestOpen.Listed.r2u07.c02 ↔ OldestOpen.Listed.r2u07.Blind.c02 := by
  constructor
  · intro H a b c d hc hd hca hdb hq
    obtain ⟨r, rfl⟩ : ∃ r, a = c + r := ⟨a - c, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, b = d + s := ⟨b - d, by omega⟩
    have hr : 0 < r := by omega
    have hs : 0 < s := by omega
    have := H c r d s hc hr hd hs ((sr_iff_q (by omega) (by omega) hc hd).2 hq)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    exact (sr_iff_q hr hs (by omega) (by omega)).1 this
  · intro H c r e s hc hr he hs hS
    have := H (c + r) (e + s) c e hc he (by omega) (by omega)
      ((sr_iff_q (by omega) (by omega) hc he).1 hS)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
    exact (sr_iff_q hr hs (by omega) (by omega)).2 this

private lemma sum_pos' {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i) : 0 < ∑ i, a i :=
  Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty

theorem c03_equiv : OldestOpen.Listed.r2u07.c03 ↔ OldestOpen.Listed.r2u07.Blind.c03 := by
  constructor
  · intro H n a b ha hb hr i
    cases n with
    | zero => exact i.elim0
    | succ m =>
      have hS := H m a b ha hb
        (fun i j => (sr_iff_q (ha i) (hb i) (ha j) (hb j)).2 (hr i j)) i
      exact (sr_iff_q (ha i) (hb i) (sum_pos' a ha) (sum_pos' b hb)).1 hS
  · intro H n a b ha hb hr j
    exact (sr_iff_q (ha j) (hb j) (sum_pos' a ha) (sum_pos' b hb)).2
      (H (n + 1) a b ha hb (fun i j => (sr_iff_q (ha i) (hb i) (ha j) (hb j)).1 (hr i j)) j)

theorem c04_equiv : OldestOpen.Listed.r2u07.c04 ↔ OldestOpen.Listed.r2u07.Blind.c04 := by
  constructor
  · intro H a b c d ha hb hc hd hq
    exact (sr_iff_q ha hc hb hd).1 (H a b c d ha hb hc hd ((sr_iff_q ha hb hc hd).2 hq))
  · intro H a b c d ha hb hc hd hs
    exact (sr_iff_q ha hc hb hd).2 (H a b c d ha hb hc hd ((sr_iff_q ha hb hc hd).1 hs))

/-- A `Fin n`-indexed family extended to all of `ℕ` by `1`. -/
private def ext {n : ℕ} (f : Fin n → ℕ) : ℕ → ℕ := fun k => if h : k < n then f ⟨k, h⟩ else 1

private lemma ext_lt {n : ℕ} (f : Fin n → ℕ) {k : ℕ} (hk : k < n) : ext f k = f ⟨k, hk⟩ :=
  dif_pos hk

theorem c05_equiv : OldestOpen.Listed.r2u07.c05 ↔ OldestOpen.Listed.r2u07.Blind.c05 := by
  constructor
  · intro H n a b ha hb hr
    have hA : ∀ i ≤ n, 0 < ext a i := fun i hi => by
      rw [ext_lt a (by omega : i < n + 1)]; exact ha _
    have hB : ∀ i ≤ n, 0 < ext b i := fun i hi => by
      rw [ext_lt b (by omega : i < n + 1)]; exact hb _
    have key := H n (ext a) (ext b) hA hB (fun i hi => by
      have := hr ⟨i, hi⟩
      rw [sr_iff_q (hA i (by omega)) (hA (i + 1) (by omega)) (hB i (by omega))
        (hB (i + 1) (by omega)), ext_lt a (by omega : i < n + 1),
        ext_lt a (by omega : i + 1 < n + 1), ext_lt b (by omega : i < n + 1),
        ext_lt b (by omega : i + 1 < n + 1)]
      exact this)
    rw [sr_iff_q (hA 0 (by omega)) (hA n le_rfl) (hB 0 (by omega)) (hB n le_rfl),
      ext_lt a (by omega : 0 < n + 1), ext_lt a (by omega : n < n + 1),
      ext_lt b (by omega : 0 < n + 1), ext_lt b (by omega : n < n + 1)] at key
    exact key
  · intro H n a b ha hb hr
    have hA : ∀ i : Fin (n + 1), 0 < a i := fun i => ha i (Nat.lt_succ_iff.mp i.isLt)
    have hB : ∀ i : Fin (n + 1), 0 < b i := fun i => hb i (Nat.lt_succ_iff.mp i.isLt)
    have key := H n (fun i => a i) (fun i => b i) hA hB (fun i =>
      (sr_iff_q (ha i (by have := i.isLt; omega)) (ha (i + 1) (by have := i.isLt; omega))
        (hb i (by have := i.isLt; omega)) (hb (i + 1) (by have := i.isLt; omega))).1
        (hr i i.isLt))
    simp only [Fin.val_zero, Fin.val_last] at key
    exact (sr_iff_q (ha 0 (by omega)) (ha n le_rfl) (hb 0 (by omega)) (hb n le_rfl)).2 key

theorem c06_equiv : OldestOpen.Listed.r2u07.c06 ↔ OldestOpen.Listed.r2u07.Blind.c06 := Iff.rfl

theorem c07_equiv : OldestOpen.Listed.r2u07.c07 ↔ OldestOpen.Listed.r2u07.Blind.c07 := Iff.rfl

theorem c08_equiv : OldestOpen.Listed.r2u07.c08 ↔ OldestOpen.Listed.r2u07.Blind.c08 := by
  constructor
  · intro H a b c ha hb hc
    exact (sr_iff_q (Nat.mul_pos ha hb) (Nat.mul_pos ha hc) hb hc).1 (H a b c ha hb hc)
  · intro H a b c ha hb hc
    exact (sr_iff_q (Nat.mul_pos ha hb) (Nat.mul_pos ha hc) hb hc).2 (H a b c ha hb hc)

theorem c09_equiv : OldestOpen.Listed.r2u07.c09 ↔ OldestOpen.Listed.r2u07.Blind.c09 := by
  constructor
  · intro H a b c ha hb hc
    exact (sr_iff_q (Nat.mul_pos hb ha) (Nat.mul_pos hc ha) hb hc).1 (H b c a hb hc ha)
  · intro H a b c ha hb hc
    exact (sr_iff_q (Nat.mul_pos ha hc) (Nat.mul_pos hb hc) ha hb).2 (H c a b hc ha hb)

theorem c10_equiv : OldestOpen.Listed.r2u07.c10 ↔ OldestOpen.Listed.r2u07.Blind.c10 := by
  constructor
  · intro H a b c d ha hb hc hd
    rw [← sr_iff_q ha hb hc hd]; exact H a b c d ha hb hc hd
  · intro H a b c d ha hb hc hd
    rw [sr_iff_q ha hb hc hd]; exact H a b c d ha hb hc hd

theorem c11_equiv : OldestOpen.Listed.r2u07.c11 ↔ OldestOpen.Listed.r2u07.Blind.c11 := by
  constructor
  · intro H a b hL c d hc hd hq
    have ha : 0 < a := by simpa using hL.1 0
    have hb : 0 < b := by simpa using hL.1 1
    exact H a b ha hb ((least2 ha hb).1 hL) c d hc hd ((sr_iff_q ha hb hc hd).2 hq)
  · intro H a b ha hb hL c d hc hd hs
    exact H a b ((least2 ha hb).2 hL) c d hc hd ((sr_iff_q ha hb hc hd).1 hs)

theorem c12_equiv : OldestOpen.Listed.r2u07.c12 ↔ OldestOpen.Listed.r2u07.Blind.c12 := by
  constructor
  · intro H a b ha hb h; exact (least2 ha hb).2 (H a b ha hb h)
  · intro H a b ha hb h; exact (least2 ha hb).1 (H a b ha hb h)

theorem c13_equiv : OldestOpen.Listed.r2u07.c13 ↔ OldestOpen.Listed.r2u07.Blind.c13 := by
  constructor
  · intro H a b hL
    have ha : 0 < a := by simpa using hL.1 0
    have hb : 0 < b := by simpa using hL.1 1
    exact H a b ha hb ((least2 ha hb).1 hL)
  · intro H a b ha hb hL; exact H a b ((least2 ha hb).2 hL)

theorem c14_equiv : OldestOpen.Listed.r2u07.c14 ↔ OldestOpen.Listed.r2u07.Blind.c14 := Iff.rfl

theorem c15_equiv : OldestOpen.Listed.r2u07.c15 ↔ OldestOpen.Listed.r2u07.Blind.c15 := Iff.rfl

theorem c16_equiv : OldestOpen.Listed.r2u07.c16 ↔ OldestOpen.Listed.r2u07.Blind.c16 := Iff.rfl

theorem c17_equiv : OldestOpen.Listed.r2u07.c17 ↔ OldestOpen.Listed.r2u07.Blind.c17 := Iff.rfl

theorem c18_equiv : OldestOpen.Listed.r2u07.c18 ↔ OldestOpen.Listed.r2u07.Blind.c18 := Iff.rfl

theorem c19_equiv : OldestOpen.Listed.r2u07.c19 ↔ OldestOpen.Listed.r2u07.Blind.c19 := Iff.rfl

theorem c20_equiv : OldestOpen.Listed.r2u07.c20 ↔ OldestOpen.Listed.r2u07.Blind.c20 :=
  ⟨fun H p a ha hp => H p a hp ha, fun H p a hp ha => H p a ha hp⟩

theorem c21_equiv : OldestOpen.Listed.r2u07.c21 ↔ OldestOpen.Listed.r2u07.Blind.c21 := Iff.rfl

theorem c22_equiv : OldestOpen.Listed.r2u07.c22 ↔ OldestOpen.Listed.r2u07.Blind.c22 :=
  ⟨fun H n h1 hnp => H n (comp_iff.2 ⟨h1, hnp⟩),
    fun H a hc => H a (comp_iff.1 hc).1 (comp_iff.1 hc).2⟩

theorem c23_equiv : OldestOpen.Listed.r2u07.c23 ↔ OldestOpen.Listed.r2u07.Blind.c23 := Iff.rfl

private lemma srs {n : ℕ} {c a : Fin (n + 1) → ℕ} (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 < a i) :
    OldestOpen.Listed.r2u07.SameRatios c a ↔ Blind.SameRatios c a :=
  forall₂_congr fun i j => sr_iff_q (hc i) (hc j) (ha i) (ha j)

theorem c24_equiv : OldestOpen.Listed.r2u07.c24 ↔ OldestOpen.Listed.r2u07.Blind.c24 := by
  constructor
  · intro H n f hf
    cases n with
    | zero => exact ⟨f, fun i => i.elim0, fun i => i.elim0, fun _ _ _ i => i.elim0⟩
    | succ m =>
      obtain ⟨b, hb, hba, hmin⟩ := H m f hf
      have hba' := (srs hb hf).1 hba
      exact ⟨b, fun i j => (hba' i j).symm, hb, fun g hg hbg i =>
        hmin g hg ((srs hg hf).2 fun i j => (hbg i j).symm.trans (hba' i j)) i⟩
  · intro H n a ha
    obtain ⟨g, hfg, hg, hmin⟩ := H (n + 1) a ha
    exact ⟨g, hg, (srs hg ha).2 fun i j => (hfg i j).symm, fun c hc hca i =>
      hmin c hc (fun i j => (hfg i j).symm.trans ((srs hc ha).1 hca i j).symm) i⟩

theorem c25_equiv : OldestOpen.Listed.r2u07.c25 ↔ OldestOpen.Listed.r2u07.Blind.c25 := Iff.rfl

end OldestOpen.Fidelity.r2u07
