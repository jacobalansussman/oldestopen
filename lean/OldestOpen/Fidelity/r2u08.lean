import OldestOpen.Listed.r2u08a
import OldestOpen.Listed.r2u08b
import OldestOpen.Fidelity.r2u08Blind

/-!
# Fidelity check, unit r2u08

For each shared name proved here, `<name>_equiv : OldestOpen.Listed.r2u08.<name> ↔
OldestOpen.Listed.r2u08.Blind.<name>`, each direction rewriting one statement into the other.
Where the two sides differ in content no equivalence is stated (see the unit's fidelity report).
-/

namespace OldestOpen.Listed.r2u08

private lemma bcube_pos {n : ℕ} (h : Blind.IsCube n) : 0 < n := by
  obtain ⟨m, hm, rfl⟩ := h; positivity

private lemma sq_iff {n : ℕ} (hn : 0 < n) : IsSquare n ↔ Blind.IsSq n := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, Nat.pos_of_ne_zero (by rintro rfl; simp at hn), rfl⟩
  · rintro ⟨r, _, rfl⟩; exact ⟨r, rfl⟩

private lemma cube_iff {n : ℕ} (hn : 0 < n) : HalfA.IsCube n ↔ Blind.IsCube n := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, Nat.pos_of_ne_zero (by rintro rfl; simp at hn), rfl⟩
  · rintro ⟨r, _, rfl⟩; exact ⟨r, rfl⟩

private lemma fu_iff {N : ℕ} {s : ℕ → ℕ} : HalfA.FromUnit N s ↔ Blind.FromUnit s N :=
  ⟨fun ⟨h0, h1, h2⟩ => ⟨⟨h1, h2⟩, h0⟩, fun ⟨⟨h1, h2⟩, h0⟩ => ⟨h0, h1, h2⟩⟩

/-- The terms of a continued proportion from the unit are the powers of the term after it. -/
private lemma pow_of_fu {N : ℕ} {s : ℕ → ℕ} (hs : HalfA.FromUnit N s) :
    ∀ i, i ≤ N → s i = s 1 ^ i := by
  obtain ⟨h0, hp, hr⟩ := hs
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i, ih, hi with
    | 0, _, _ => simp [h0]
    | 1, _, _ => simp
    | k + 2, ih, hi =>
      have e := hr k hi
      have hk := ih k (by omega) (by omega)
      have hk1 := ih (k + 1) (by omega) (by omega)
      rw [hk, hk1] at e
      have hpk : 0 < s 1 ^ k := by rw [← hk]; exact hp k (by omega)
      apply Nat.eq_of_mul_eq_mul_left hpk
      rw [e]; ring

theorem c01_equiv : c01 ↔ Blind.c01 :=
  ⟨fun h A B hA hB ⟨c, hc, e⟩ => h A B c hA hB hc e,
   fun h a b c ha hb hc e => h a b ha hb ⟨c, hc, e⟩⟩

theorem c02_equiv : c02 ↔ Blind.c02 :=
  ⟨fun h A B hA hB ⟨c, d, hc, hd, e1, e2⟩ => h A c d B hA hc hd hB e1 e2,
   fun h a x y b ha hx hy hb e1 e2 => h a b ha hb ⟨x, y, hx, hy, e1, e2⟩⟩

theorem c03_equiv : c03 ↔ Blind.c03 :=
  ⟨fun h a b c ha hb hc e hs => (sq_iff hc).1 (h a b c ha hb hc e ((sq_iff ha).2 hs)),
   fun h a b c ha hb hc e hs => (sq_iff hc).2 (h a b c ha hb hc e ((sq_iff ha).1 hs))⟩

theorem c04_equiv : c04 ↔ Blind.c04 := by
  constructor
  · intro h s ⟨hp, hr⟩ hc
    exact (cube_iff (hp 3 le_rfl)).1 (h (s 0) (s 1) (s 2) (s 3) (hp 0 (by norm_num))
      (hp 1 (by norm_num)) (hp 2 (by norm_num)) (hp 3 le_rfl) (hr 0 (by norm_num))
      (hr 1 (by norm_num)) ((cube_iff (hp 0 (by norm_num))).2 hc))
  · intro h a b c d ha hb hc hd e1 e2 hcube
    have key := h (fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d)
      ⟨fun i hi => by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simpa,
       fun i hi => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> simpa [e1, e2]⟩
      (by simpa using (cube_iff ha).1 hcube)
    exact (cube_iff hd).2 (by simpa using key)

theorem c05_equiv : c05 ↔ Blind.c05 := by
  constructor
  · intro h A B p q hA hB ⟨u, hu, hp⟩ ⟨v, hv, hq⟩ e hs
    subst hp hq
    exact (sq_iff hB).1 (h A B u v hA hB hu hv e ((sq_iff hA).2 hs))
  · intro h a b u v ha hb hu hv e hs
    exact (sq_iff hb).2 (h a b (u * u) (v * v) ha hb ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ e
      ((sq_iff ha).1 hs))

theorem c06_equiv : c06 ↔ Blind.c06 := by
  constructor
  · intro h A B p q hA hB ⟨u, hu, hp⟩ ⟨v, hv, hq⟩ e hs
    subst hp hq
    exact (cube_iff hB).1 (h A B u v hA hB hu hv e ((cube_iff hA).2 hs))
  · intro h a b u v ha hb hu hv e hs
    exact (cube_iff hb).2 (h a b (u * u * u) (v * v * v) ha hb ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ e
      ((cube_iff ha).1 hs))

theorem c07_equiv : c07 ↔ Blind.c07 := by
  constructor
  · intro h A B hs
    obtain ⟨u, v, hu, hv, e⟩ := h A B hs
    exact ⟨u * u, v * v, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, e⟩
  · intro h m n hs
    obtain ⟨p, q, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, e⟩ := h m n hs
    exact ⟨u, v, hu, hv, e⟩

theorem c08_equiv : c08 ↔ Blind.c08 := by
  constructor
  · intro h A B hs
    obtain ⟨u, v, hu, hv, e⟩ := h A B hs
    exact ⟨u * u * u, v * v * v, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, e⟩
  · intro h m n hs
    obtain ⟨p, q, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, e⟩ := h m n hs
    exact ⟨u, v, hu, hv, e⟩

private lemma ps_pos {m n : ℕ} (h : HalfA.PlaneSimilar m n) : 0 < m * n := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl, rfl, _⟩ := h; positivity

theorem c09_equiv : c09 ↔ Blind.c09 :=
  ⟨fun h A B hs => (sq_iff (ps_pos hs)).1 (h A B hs),
   fun h m n hs => (sq_iff (ps_pos hs)).2 (h m n hs)⟩

theorem c10_equiv : c10 ↔ Blind.c10 :=
  ⟨fun h A B hA hB hs => h A B hA hB ((sq_iff (Nat.mul_pos hA hB)).2 hs),
   fun h a b ha hb hs => h a b ha hb ((sq_iff (Nat.mul_pos ha hb)).1 hs)⟩

theorem c11_equiv : c11 ↔ Blind.c11 := by
  constructor
  · intro h A hc
    have hA := bcube_pos hc
    exact (cube_iff (Nat.mul_pos hA hA)).1 (h A hA ((cube_iff hA).2 hc))
  · intro h a ha hc
    exact (cube_iff (Nat.mul_pos ha ha)).2 (h a ((cube_iff ha).1 hc))

theorem c12_equiv : c12 ↔ Blind.c12 := by
  constructor
  · intro h A B hA hB
    have hA0 := bcube_pos hA
    have hB0 := bcube_pos hB
    exact (cube_iff (Nat.mul_pos hA0 hB0)).1
      (h A B hA0 hB0 ((cube_iff hA0).2 hA) ((cube_iff hB0).2 hB))
  · intro h a b ha hb hca hcb
    exact (cube_iff (Nat.mul_pos ha hb)).2 (h a b ((cube_iff ha).1 hca) ((cube_iff hb).1 hcb))

theorem c13_equiv : c13 ↔ Blind.c13 := by
  constructor
  · intro h A B hB hA hAB
    have hA0 := bcube_pos hA
    exact (cube_iff hB).1 (h A B hA0 hB ((cube_iff hA0).2 hA)
      ((cube_iff (Nat.mul_pos hA0 hB)).2 hAB))
  · intro h a b ha hb hca hcab
    exact (cube_iff hb).2 (h a b hb ((cube_iff ha).1 hca) ((cube_iff (Nat.mul_pos ha hb)).1 hcab))

theorem c14_equiv : c14 ↔ Blind.c14 :=
  ⟨fun h a ha hc => (cube_iff ha).1 (h a ha ((cube_iff (Nat.mul_pos ha ha)).2 hc)),
   fun h a ha hc => (cube_iff ha).2 (h a ha ((cube_iff (Nat.mul_pos ha ha)).1 hc))⟩

private lemma comp_iff {a : ℕ} : (1 < a ∧ ¬ a.Prime) ↔ ∃ d, 1 < d ∧ d < a ∧ d ∣ a := by
  constructor
  · rintro ⟨h1, hp⟩
    obtain ⟨m, hm, h2, hlt⟩ := Nat.exists_dvd_of_not_prime2 h1 hp
    exact ⟨m, h2, hlt, hm⟩
  · rintro ⟨d, hd1, hda, hdvd⟩
    exact ⟨by omega, fun hp => (hp.eq_one_or_self_of_dvd d hdvd).elim (by omega) (by omega)⟩

theorem c15_equiv : c15 ↔ Blind.c15 := by
  constructor
  · intro h A B hB hc
    have hA : 0 < A := by obtain ⟨d, _, hd, _⟩ := hc; omega
    exact h A B hA hB (comp_iff.2 hc)
  · intro h a b _ hb hc
    exact h a b hb (comp_iff.1 hc)

theorem c16_equiv : c16 ↔ Blind.c16 := by
  constructor
  · intro h s N hs i h1 hi
    have hm := fu_iff.2 hs
    have hp := hm.2.1 i hi
    obtain ⟨a, b, c⟩ := h N s hm i h1 hi
    exact ⟨fun d => (sq_iff hp).1 (a d), fun d => (cube_iff hp).1 (b d),
      fun d => ⟨(sq_iff hp).1 (c d).1, (cube_iff hp).1 (c d).2⟩⟩
  · intro h N s hm i h1 hi
    have hp := hm.2.1 i hi
    obtain ⟨a, b, c⟩ := h s N (fu_iff.1 hm) i h1 hi
    exact ⟨fun d => (sq_iff hp).2 (a d), fun d => (cube_iff hp).2 (b d),
      fun d => ⟨(sq_iff hp).2 (c d).1, (cube_iff hp).2 (c d).2⟩⟩

theorem c17_equiv : c17 ↔ Blind.c17 := by
  constructor
  · intro h s N hN hs
    have hm := fu_iff.2 hs
    have hp1 := hm.2.1 1 hN
    refine ⟨fun hsq i hi1 hiN => ?_, fun hc i hi1 hiN => ?_⟩
    · rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | h2
      · exact hsq
      · exact (sq_iff (hm.2.1 i hiN)).1 ((h N s hm).1 ((sq_iff hp1).2 hsq) i h2 hiN)
    · rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | h2
      · exact hc
      · exact (cube_iff (hm.2.1 i hiN)).1 ((h N s hm).2 ((cube_iff hp1).2 hc) i h2 hiN)
  · intro h N s hm
    refine ⟨fun hsq i h2 hiN => ?_, fun hc i h2 hiN => ?_⟩
    · have hp1 := hm.2.1 1 (by omega)
      exact (sq_iff (hm.2.1 i hiN)).2
        ((h s N (by omega) (fu_iff.1 hm)).1 ((sq_iff hp1).1 hsq) i (by omega) hiN)
    · have hp1 := hm.2.1 1 (by omega)
      exact (cube_iff (hm.2.1 i hiN)).2
        ((h s N (by omega) (fu_iff.1 hm)).2 ((cube_iff hp1).1 hc) i (by omega) hiN)

theorem c18_equiv : c18 ↔ Blind.c18 := by
  constructor
  · intro h s N hN hs
    have hm := fu_iff.2 hs
    have hp1 := hm.2.1 1 hN
    exact ⟨fun hn i h1 hiN hsq => (h N s hm).1 (fun x => hn ((sq_iff hp1).1 x)) i h1 hiN
        ((sq_iff (hm.2.1 i hiN)).2 hsq),
      fun hn i h1 hiN hc => (h N s hm).2 (fun x => hn ((cube_iff hp1).1 x)) i h1 hiN
        ((cube_iff (hm.2.1 i hiN)).2 hc)⟩
  · intro h N s hm
    refine ⟨fun hn i h1 hiN hsq => ?_, fun hn i h1 hiN hc => ?_⟩
    · have hp1 := hm.2.1 1 (by omega)
      exact (h s N (by omega) (fu_iff.1 hm)).1 (fun x => hn ((sq_iff hp1).2 x)) i h1 hiN
        ((sq_iff (hm.2.1 i hiN)).1 hsq)
    · have hp1 := hm.2.1 1 (by omega)
      exact (h s N (by omega) (fu_iff.1 hm)).2 (fun x => hn ((cube_iff hp1).2 x)) i h1 hiN
        ((cube_iff (hm.2.1 i hiN)).1 hc)

theorem c19_equiv : c19 ↔ Blind.c19 := by
  constructor
  · intro h s N hs i j hi hij hjN
    have hm := fu_iff.2 hs
    have pw := pow_of_fu hm
    rcases (show s 1 = 1 ∨ 1 < s 1 by have := hm.2.1 1 (by omega); omega) with h1 | h1
    · refine ⟨1, le_rfl, by omega, ?_⟩
      rw [pw j hjN, pw i (by omega), h1]; simp
    · have hlt : s i < s j := by
        rw [pw j hjN, pw i (by omega)]; exact Nat.pow_lt_pow_right h1 hij
      exact h N s hm i j (by omega) hjN hlt
  · intro h N s hm i j hi hj hlt
    have pw := pow_of_fu hm
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have : j ≠ 0 := by rintro rfl; exact lt_irrefl _ hlt
      exact ⟨j, by omega, hj, by rw [hm.1, one_mul]⟩
    · have ht : 0 < s 1 := hm.2.1 1 (by omega)
      have hij : i < j := by
        by_contra hle
        have := Nat.pow_le_pow_right ht (not_lt.1 hle)
        rw [← pw j hj, ← pw i hi] at this; omega
      exact h s N (fu_iff.1 hm) i j hi0 hij hj

theorem c20_equiv : c20 ↔ Blind.c20 := by
  constructor
  · intro h s N hs i j hi hij hjN
    have hm := fu_iff.2 hs
    have pw := pow_of_fu hm
    rcases (show s 1 = 1 ∨ 1 < s 1 by have := hm.2.1 1 (by omega); omega) with h1 | h1
    · rw [pw j hjN, pw i (by omega), pw (j - i) (by omega), h1]; simp
    · have hlt : s i < s j := by
        rw [pw j hjN, pw i (by omega)]; exact Nat.pow_lt_pow_right h1 hij
      obtain ⟨q, hq⟩ : s i ∣ s j := by
        rw [pw j hjN, pw i (by omega)]; exact Nat.pow_dvd_pow _ hij.le
      rw [hq, h N s hm i j q (by omega) hjN hlt hq.symm]
  · intro h N s hm i j q hi hj hlt hq
    have pw := pow_of_fu hm
    have hsi : 0 < s i := hm.2.1 i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hm.1, one_mul] at hq; rw [hq, Nat.sub_zero]
    · have ht : 0 < s 1 := hm.2.1 1 (by omega)
      have hij : i < j := by
        by_contra hle
        have := Nat.pow_le_pow_right ht (not_lt.1 hle)
        rw [← pw j hj, ← pw i hi] at this; omega
      have e := h s N (fu_iff.1 hm) i j hi0 hij hj
      apply Nat.eq_of_mul_eq_mul_left hsi
      rw [hq, e]

theorem c21_equiv : c21 ↔ Blind.c21 := by
  constructor
  · intro h s N _ hs p hp hd
    exact h N s (fu_iff.2 hs) p hp hd
  · intro h N s hm p hp hd
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [hm.1] at hd
      have := Nat.le_of_dvd one_pos hd
      have := hp.two_le
      omega
    · exact h s N hN (fu_iff.1 hm) p hp hd

theorem c22_equiv : c22 ↔ Blind.c22 := by
  constructor
  · intro h s N _ hs hp d hd
    exact h N s (fu_iff.2 hs) hp d hd
  · intro h N s hm hp d hd
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [hm.1, Nat.dvd_one] at hd
      exact ⟨0, le_rfl, by rw [hd, hm.1]⟩
    · exact h s N hN (fu_iff.1 hm) hp d hd

theorem c23_equiv : c23 ↔ Blind.c23 := Iff.rfl

theorem c24_equiv : c24 ↔ Blind.c24 := by
  constructor
  · intro h a b c ha hb hc e hmin
    apply h a b c ha hb hc e
    intro x y z hx hy hz e1 e2
    have hax : a ≤ x := hmin x y z hx hy hz (by rw [mul_comm x b, mul_comm y a]; exact e1.symm)
      (by rw [mul_comm y c, mul_comm z b]; exact e2.symm)
    have hby : b ≤ y := Nat.le_of_mul_le_mul_left (calc
      a * b = b * a := mul_comm _ _
      _ ≤ b * x := Nat.mul_le_mul_left b hax
      _ = a * y := e1.symm) ha
    have hcz : c ≤ z := Nat.le_of_mul_le_mul_left (calc
      b * c = c * b := mul_comm _ _
      _ ≤ c * y := Nat.mul_le_mul_left c hby
      _ = b * z := e2.symm) hb
    exact ⟨hax, hby, hcz⟩
  · intro h a b c ha hb hc e hmin
    apply h a b c ha hb hc e
    intro x y z hx hy hz e1 e2
    exact (hmin x y z hx hy hz (by rw [mul_comm a y, mul_comm b x]; exact e1.symm)
      (by rw [mul_comm b z, mul_comm c y]; exact e2.symm)).1

theorem c25_equiv : c25 ↔ Blind.c25 := Iff.rfl

theorem c26_equiv : c26 ↔ Blind.c26 :=
  ⟨fun h a n hn hc h2 hco => h n a hn h2 hc.2 hco,
   fun h n a hn h2 hr hco => h a n hn ⟨fun i hi => by have := h2 i hi; omega, hr⟩ h2 hco⟩

theorem c27_equiv : c27 ↔ Blind.c27 := by
  constructor
  · intro h A B hA hB
    obtain ⟨h1, h2⟩ := h A B hA hB
    exact ⟨h1, fun hn => ⟨fun hd => (h2 hn).2 hd, fun hnd he => hnd ((h2 hn).1 he)⟩⟩
  · intro h a b ha hb
    obtain ⟨h1, h2⟩ := h a b ha hb
    exact ⟨h1, fun hn => ⟨fun he => Classical.byContradiction fun hnd => (h2 hn).2 hnd he,
      (h2 hn).1⟩⟩

theorem c28_equiv : c28 ↔ Blind.c28 := by
  constructor
  · intro h A B C hA hB hC
    obtain ⟨h1, h2, h3, h4⟩ := h A B C hA hB hC
    exact ⟨fun x y => h1 ⟨x, y⟩, fun x y => h2 ⟨x, y⟩, fun x y => (h3 ⟨x, y⟩).symm,
      fun x y => (h4 ⟨x, y⟩).symm⟩
  · intro h a b c ha hb hc
    obtain ⟨h1, h2, h3, h4⟩ := h a b c ha hb hc
    exact ⟨fun ⟨x, y⟩ => h1 x y, fun ⟨x, y⟩ => h2 x y, fun ⟨x, y⟩ => (h3 x y).symm,
      fun ⟨x, y⟩ => (h4 x y).symm⟩

theorem c29_equiv : c29 ↔ Blind.c29 := Iff.rfl

theorem c30_equiv : c30 ↔ Blind.c30 :=
  ⟨fun h n f hf => h n f (fun i => (hf i).1) (fun i => (hf i).2),
   fun h n a h0 he => h n a (fun i => ⟨h0 i, he i⟩)⟩

theorem c31_equiv : c31 ↔ Blind.c31 :=
  ⟨fun h n f ho he => h n f (fun i => (ho i).pos) ho he, fun h n a _ ho he => h n a ho he⟩

theorem c32_equiv : c32 ↔ Blind.c32 :=
  ⟨fun h n f ho he => h n f (fun i => (ho i).pos) ho he, fun h n a _ ho he => h n a ho he⟩

theorem c33_equiv : c33 ↔ Blind.c33 := Iff.rfl
theorem c34_equiv : c34 ↔ Blind.c34 := Iff.rfl
theorem c35_equiv : c35 ↔ Blind.c35 := Iff.rfl
theorem c36_equiv : c36 ↔ Blind.c36 := Iff.rfl

theorem c37_equiv : c37 ↔ Blind.c37 :=
  ⟨fun h a b hb ha he => h a b ha.pos hb ha he, fun h a b _ hb ha he => h a b hb ha he⟩

theorem c38_equiv : c38 ↔ Blind.c38 :=
  ⟨fun h a b ha hb => h a b ha.pos hb.pos ha hb, fun h a b _ _ ha hb => h a b ha hb⟩

theorem c39_equiv : c39 ↔ Blind.c39 :=
  ⟨fun h a b hb ha he hd => h a b ha.pos hb ha he hd,
   fun h a b _ hb ha he hd => h a b hb ha he hd⟩

theorem c40_equiv : c40 ↔ Blind.c40 :=
  ⟨fun h a b hb ha hc => h a b ha.pos hb ha hc, fun h a b _ hb ha hc => h a b hb ha hc⟩

private lemma even_two_le {e : ℕ} (he : Even e) (h0 : 0 < e) : 2 ≤ e := by
  obtain ⟨r, rfl⟩ := he; omega

private lemma ete_iff (n : ℕ) : EvenTimesEven n ↔ Blind.EvenTimesEven n :=
  ⟨fun ⟨e, f, he, he0, hf, hf0, h⟩ => ⟨e, f, even_two_le he he0, even_two_le hf hf0, he, hf, h⟩,
   fun ⟨a, b, ha, hb, hea, heb, h⟩ => ⟨a, b, hea, by omega, heb, by omega, h⟩⟩

private lemma eto_iff (n : ℕ) : EvenTimesOdd n ↔ Blind.EvenTimesOdd n :=
  ⟨fun ⟨e, f, he, he0, hf, hf1, h⟩ => ⟨e, f, even_two_le he he0, hf1, he, hf, h⟩,
   fun ⟨a, b, ha, hb, hea, hob, h⟩ => ⟨a, b, hea, by omega, hob, hb, h⟩⟩

theorem c41_equiv : c41 ↔ Blind.c41 := by
  simp only [c41, Blind.c41, ete_iff, eto_iff]

theorem c42_equiv : c42 ↔ Blind.c42 := by
  constructor
  · intro H h h3 ho
    rw [← ete_iff, ← eto_iff]; exact H h ho (by omega)
  · intro H m ho h1
    rw [ete_iff, eto_iff]
    exact H m (by obtain ⟨r, rfl⟩ := ho; omega) ho

theorem c43_equiv : c43 ↔ Blind.c43 := by
  constructor
  · intro H n hn he hk ho
    rw [← ete_iff, ← eto_iff]; exact H n hn he hk (fun ⟨h1, _⟩ => ho h1)
  · intro H n hn he hk ho
    rw [ete_iff, eto_iff]
    apply H n hn he hk
    intro hodd
    apply ho ⟨hodd, ?_⟩
    by_contra hle
    obtain ⟨t, ht⟩ := hodd
    obtain ⟨r, hr⟩ := he
    have : n = 2 := by omega
    exact hk 1 le_rfl (by rw [this]; norm_num)

private lemma c44_core {a0 a1 an S : ℕ} (h01 : a0 < a1) (hS : 0 < S) :
    ((a1 : ℤ) - a0) * (S : ℤ) = (a0 : ℤ) * ((an : ℤ) - a0) ↔
      (a1 - a0) * S = (an - a0) * a0 := by
  rcases Nat.lt_or_ge an a0 with h | h
  swap
  · rw [← Nat.cast_sub h01.le, ← Nat.cast_sub h, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj,
      mul_comm a0]
  · have h1 : an - a0 = 0 := by omega
    rw [h1, zero_mul]
    constructor
    · intro e
      exfalso
      have p1 : (0 : ℤ) < ((a1 : ℤ) - a0) * S :=
        mul_pos (sub_pos.2 (by exact_mod_cast h01)) (by exact_mod_cast hS)
      have p2 : (a0 : ℤ) * ((an : ℤ) - a0) < 0 :=
        mul_neg_of_pos_of_neg (by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) h))
          (sub_neg.2 (by exact_mod_cast h))
      linarith
    · intro e
      exfalso
      have := Nat.mul_pos (Nat.sub_pos_of_lt h01) hS
      rw [e] at this
      exact lt_irrefl 0 this

theorem c44_equiv : c44 ↔ Blind.c44 := by
  have hS : ∀ (a : ℕ → ℕ) n, 1 ≤ n → (∀ i ≤ n, 0 < a i) →
      0 < ∑ i ∈ Finset.range n, a i := fun a n hn hp =>
    Finset.sum_pos (fun i hi => hp i (by have := Finset.mem_range.1 hi; omega))
      ⟨0, Finset.mem_range.2 (by omega)⟩
  constructor
  · intro h a n hn hc h01
    have := h n a hn hc.1 hc.2 h01
    rw [← Nat.cast_sum, c44_core h01 (hS a n hn hc.1)] at this
    exact this
  · intro h n a hn hp hr h01
    rw [← Nat.cast_sum, c44_core h01 (hS a n hn hp)]
    exact h a n hn ⟨hp, hr⟩ h01

theorem c45_equiv : c45 ↔ Blind.c45 := Iff.rfl

/-- For positive magnitudes, a common measure exists exactly when the ratio is rational. -/
private lemma comm_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Blind.Comm u v ↔ ∃ q : ℚ, u = q * v := by
  constructor
  · rintro ⟨m, hm, p, q, hp, hq⟩
    have hq0 : (q : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hq; linarith
    refine ⟨(p : ℚ) / q, ?_⟩
    rw [hp, hq]; push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hq0]; ring
  · rintro ⟨r, hr⟩
    have hr0' : (0 : ℝ) < r := by
      by_contra hc; push_neg at hc; nlinarith
    have hr0 : 0 < r := Rat.cast_pos.1 hr0'
    have hnn : 0 ≤ r.num := le_of_lt (Rat.num_pos.2 hr0)
    have hnum : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
    refine ⟨v / r.den, div_pos hv (by positivity), r.num.toNat, r.den, ?_, ?_⟩
    · rw [hr, hnum, Rat.cast_def, div_mul_eq_mul_div, mul_div_assoc]
    · rw [mul_div_assoc', mul_div_cancel_left₀ v hden]

theorem c46_equiv : c46 ↔ Blind.c46 := by
  have e1 : ∀ a : ℝ, 0 < a → {b : ℝ | 0 < b ∧ CommLen a b} = {x | 0 < x ∧ Blind.Comm x a} := by
    intro a ha; ext x; simp only [Set.mem_setOf_eq]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, (comm_iff hx ha).2 h⟩, fun ⟨hx, h⟩ => ⟨hx, (comm_iff hx ha).1 h⟩⟩
  have e2 : ∀ a : ℝ, 0 < a → {b : ℝ | 0 < b ∧ ¬ CommLen a b ∧ CommSq a b} =
      {x | 0 < x ∧ ¬ Blind.Comm x a ∧ Blind.Comm (x ^ 2) (a ^ 2)} := by
    intro a ha; ext x; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hx, h1, h2⟩
      exact ⟨hx, fun h => h1 ((comm_iff hx ha).1 h),
        (comm_iff (pow_pos hx 2) (pow_pos ha 2)).2 h2⟩
    · rintro ⟨hx, h1, h2⟩
      exact ⟨hx, fun h => h1 ((comm_iff hx ha).2 h),
        (comm_iff (pow_pos hx 2) (pow_pos ha 2)).1 h2⟩
  have e3 : ∀ a : ℝ, 0 < a → {b : ℝ | 0 < b ∧ ¬ CommSq a b} =
      {x | 0 < x ∧ ¬ Blind.Comm (x ^ 2) (a ^ 2)} := by
    intro a ha; ext x; simp only [Set.mem_setOf_eq]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, fun h' => h ((comm_iff (pow_pos hx 2) (pow_pos ha 2)).1 h')⟩,
      fun ⟨hx, h⟩ => ⟨hx, fun h' => h ((comm_iff (pow_pos hx 2) (pow_pos ha 2)).2 h')⟩⟩
  constructor
  · intro h a ha
    rw [← e1 a ha, ← e2 a ha, ← e3 a ha]; exact h a ha
  · intro h a ha
    rw [e1 a ha, e2 a ha, e3 a ha]; exact h a ha

theorem c47_equiv : c47 ↔ Blind.c47 :=
  ⟨fun h a b r h1 h2 h3 h4 => h a b h1 h2 r h3 h4,
   fun h a c h1 h2 x h3 h4 => h a c x h1 h2 h3 h4⟩

theorem c48_equiv : c48 ↔ Blind.c48 :=
  ⟨fun h a b r h1 h2 h3 h4 => h a b h1 h2 r h3 h4,
   fun h a c h1 h2 x h3 h4 => h a c x h1 h2 h3 h4⟩

private lemma comm_eq {a b : ℝ} : Commensurable a b ↔ Blind.Comm a b :=
  ⟨fun ⟨d, hd, ⟨p, hp⟩, ⟨q, hq⟩⟩ => ⟨d, hd, p, q, hp, hq⟩,
   fun ⟨m, hm, p, q, hp, hq⟩ => ⟨m, hm, ⟨p, hp⟩, ⟨q, hq⟩⟩⟩

private lemma rem_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x - ⌊x / y⌋ * y := by
  have h1 := Int.floor_le (x / y)
  have h2 : (⌊x / y⌋ : ℝ) * y ≤ x / y * y := mul_le_mul_of_nonneg_right h1 hy.le
  have e : x / y * y = x := by field_simp
  linarith

private lemma rem_zero_measures {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (h : x - ⌊x / y⌋ * y = 0) : ∃ m : ℕ, x = m * y := by
  have hnn : 0 ≤ ⌊x / y⌋ := Int.floor_nonneg.2 (div_nonneg hx hy.le)
  refine ⟨⌊x / y⌋.toNat, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; linarith

private lemma measures_rem_zero {x y : ℝ} (hy : 0 < y) (m : ℕ) (h : x = m * y) :
    x - ⌊x / y⌋ * y = 0 := by
  have e : x / y = m := by rw [h, mul_div_assoc, div_self hy.ne', mul_one]
  rw [e, Int.floor_natCast, Int.cast_natCast, h]; ring

theorem c49_equiv : c49 ↔ Blind.c49 := by
  have key : ∀ (a b : ℝ) (r : ℕ → ℝ), 0 < b → b < a → r 0 = a → r 1 = b →
      (∀ k, r (k + 2) = r k - ⌊r k / r (k + 1)⌋ * r (k + 1)) →
      ((∀ k, ¬ Measures (r (k + 1)) (r k)) ↔
        (∀ n, 0 < r (n + 2) ∧ ¬ ∃ k : ℕ, r (n + 1) = k * r (n + 2))) := by
    intro a b r hb hba h0 h1 hr
    constructor
    · intro hm
      have pos : ∀ n, 0 < r n ∧ 0 < r (n + 1) := by
        intro n
        induction n with
        | zero => exact ⟨by rw [h0]; linarith, by simp only [zero_add, h1]; exact hb⟩
        | succ n ih =>
          refine ⟨ih.2, ?_⟩
          have hnn := rem_nonneg ih.1.le ih.2
          rw [← hr n] at hnn
          rcases hnn.lt_or_eq with hlt | heq
          · exact hlt
          · exact absurd (rem_zero_measures ih.1.le ih.2 (by rw [← hr n]; exact heq.symm))
              (hm n)
      exact fun n => ⟨(pos (n + 1)).2, hm (n + 1)⟩
    · intro hb' k hk
      cases k with
      | zero =>
        obtain ⟨m, hm⟩ := hk
        have e := measures_rem_zero (x := r 0) (y := r (0 + 1))
          (by simp only [zero_add, h1]; exact hb) m hm
        rw [← hr 0] at e
        exact (hb' 0).1.ne' e
      | succ n => exact (hb' n).2 hk
  constructor
  · intro h a b x hb hba h0 h1 hr hx
    rw [← comm_eq]
    exact h a b hb hba x h0 h1 hr ((key a b x hb hba h0 h1 hr).2 hx)
  · intro h a b hb hba r h0 h1 hr hm
    rw [comm_eq]
    exact h a b r hb hba h0 h1 hr ((key a b r hb hba h0 h1 hr).1 hm)

theorem c50_equiv : c50 ↔ Blind.c50 := by
  constructor
  · intro h a b ha hb hc
    obtain ⟨d, hd, ⟨p, hp⟩, ⟨q, hq⟩, hmax⟩ := h a b ha hb (comm_eq.2 hc)
    refine ⟨d, ⟨hd, p, q, hp, hq⟩, ?_⟩
    intro e he
    obtain ⟨he0, p', q', hp', hq'⟩ := he
    exact hmax e he0 ⟨p', hp'⟩ ⟨q', hq'⟩
  · intro h a b ha hb hc
    obtain ⟨d, ⟨hd, p, q, hp, hq⟩, hmax⟩ := h a b ha hb (comm_eq.1 hc)
    refine ⟨d, hd, ⟨p, hp⟩, ⟨q, hq⟩, ?_⟩
    intro e he ⟨p', hp'⟩ ⟨q', hq'⟩
    exact hmax ⟨he, p', q', hp', hq'⟩

end OldestOpen.Listed.r2u08
