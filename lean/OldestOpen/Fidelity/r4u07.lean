import OldestOpen.Listed.r4u07a
import OldestOpen.Listed.r4u07b
import OldestOpen.Fidelity.r4u07Blind

/-!
# Unit r4u07: main statements against the blind ones

Each `<name>_equiv` turns one statement into the other. Records whose statements differ in content
(c37-c43, c45, c49) or are not reconciled (c44, c46, c47: different parametrizations) have no theorem here;
see `lean-out/r4u07-fidelity.json` and `lean-out/r4u07-fix.json`.
-/

namespace OldestOpen.Listed.r4u07.Fid

open InnerProductGeometry Real

local notation "V3" => EuclideanSpace ℝ (Fin 3)

lemma li3 (a b c : V3) :
    LinearIndependent ℝ ![a, b, c] ↔ ∀ r s t : ℝ, r • a + s • b + t • c = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h r s t hrst
    have := h ![r, s, t] (by simpa [Fin.sum_univ_three] using hrst)
    exact ⟨this 0, this 1, this 2⟩
  · intro h g hg i
    have := h (g 0) (g 1) (g 2) (by simpa [Fin.sum_univ_three] using hg)
    fin_cases i
    · exact this.1
    · exact this.2.1
    · exact this.2.2

lemma triA {a b c : V3} : Ha.Triangle a b c ↔ Blind.STri a b c := by
  unfold Ha.Triangle Blind.STri Ha.OnSphere Blind.OnS
  rw [li3]

lemma triB {a b c : V3} : Hb.Tri a b c ↔ Blind.STri a b c := by
  unfold Hb.Tri Blind.STri Hb.OnS Blind.OnS Hb.Indep
  rw [li3]

lemma triswap {a b c : V3} : Hb.Tri a b c ↔ Blind.STri a c b := by
  unfold Hb.Tri Blind.STri Hb.Indep
  rw [li3]
  constructor
  · rintro ⟨ha, hb, hc, h⟩
    refine ⟨ha, hc, hb, fun r s t e => ?_⟩
    have := h r t s (by rw [add_right_comm]; exact e)
    exact ⟨this.1, this.2.2, this.2.1⟩
  · rintro ⟨ha, hc, hb, h⟩
    refine ⟨ha, hb, hc, fun r s t e => ?_⟩
    have := h r t s (by rw [add_right_comm]; exact e)
    exact ⟨this.1, this.2.2, this.2.1⟩

lemma sw (x p q : V3) (h : Blind.SBtw x p q) : Blind.SBtw x q p := by
  obtain ⟨h0, a, b, ha, hb, e⟩ := h
  exact ⟨h0, b, a, hb, ha, by rw [e, add_comm]⟩

lemma midA {p q m : V3} : Ha.IsMid p q m ↔ Blind.SMid m p q :=
  ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

lemma poleA {x p q : V3} (hx : ‖x‖ = 1) : Ha.IsPole x p q ↔ Blind.IsPole x p q := by
  unfold Ha.IsPole Blind.IsPole Ha.arc Blind.OnS
  rw [← inner_eq_zero_iff_angle_eq_pi_div_two, ← inner_eq_zero_iff_angle_eq_pi_div_two]
  exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

lemma ac (x y : V3) : Blind.arc x y = Blind.arc y x := angle_comm x y

lemma sc (x a y : V3) : Blind.sang x a y = Blind.sang y a x := angle_comm _ _

lemma nz {N E A M Θ : V3} (hT : Hb.Tri N E A) (h1 : Hb.Btw N E M) (h4 : Hb.Btw A M Θ) :
    sin (angle M Θ) ≠ 0 ∧ sin (angle Θ A) ≠ 0 := by
  obtain ⟨hN, hE, hA, hI⟩ := hT
  obtain ⟨hM, α, β, hα, hβ, eM⟩ := h1
  obtain ⟨hΘ, p, q, hp, hq, eΘ⟩ := h4
  constructor
  · have hs := Hb.sin_arc_sqrt hM hΘ
    have hpos := Hb.S_pos hM hΘ (fun a b hab => by
      have e : ((a + b * q) * α) • N + ((a + b * q) * β) • E + (b * p) • A = a • M + b • Θ := by
        rw [eΘ, eM]; module
      have := hI _ _ _ (e.trans hab)
      exact (mul_eq_zero.1 this.2.2).resolve_right hp.ne')
    unfold Hb.arc at hs
    rw [hs]; exact hpos.ne'
  · have hs := Hb.sin_arc_sqrt hA hΘ
    have hpos := Hb.S_pos hA hΘ (fun a b hab => by
      have e : (b * q * α) • N + (b * q * β) • E + (a + b * p) • A = a • A + b • Θ := by
        rw [eΘ, eM]; module
      have := hI _ _ _ (e.trans hab)
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this.1).resolve_right hα.ne')).resolve_right hq.ne')
    unfold Hb.arc at hs
    rw [angle_comm, hs]; exact hpos.ne'

/-! ## Book I (half a) -/

theorem c01_equiv : OldestOpen.Listed.r4u07.c01 ↔ Blind.c01 := by
  constructor
  · intro h a b g d e z t1 t2; exact h a b g d e z (triA.2 t1) (triA.2 t2)
  · intro h a b g d e z t1 t2; exact h a b g d e z (triA.1 t1) (triA.1 t2)

theorem c02_equiv : OldestOpen.Listed.r4u07.c02 ↔ Blind.c02 := by
  constructor
  · intro h a b g d e z t1 t2; exact h a b g d e z (triA.2 t1) (triA.2 t2)
  · intro h a b g d e z t1 t2; exact h a b g d e z (triA.1 t1) (triA.1 t2)

theorem c03_equiv : OldestOpen.Listed.r4u07.c03 ↔ Blind.c03 := by
  constructor
  · intro h a b g d e z t1 t2 h1 h2 h3
    obtain ⟨c1, c2, c3⟩ := h a b g d e z (triA.2 t1) (triA.2 t2) h1 h2 h3.symm
    exact ⟨(ac a b).trans (c1.trans (ac e d)), (ac b g).trans (c2.symm.trans (ac z e)), c3⟩
  · intro h a b g d e z t1 t2 h1 h2 h3
    obtain ⟨c1, c2, c3⟩ := h a b g d e z (triA.1 t1) (triA.1 t2) h1 h2 h3.symm
    exact ⟨(ac b a).trans (c1.trans (ac d e)), (ac z e).trans (c2.symm.trans (ac b g)), c3⟩

theorem c04_equiv : OldestOpen.Listed.r4u07.c04 ↔ Blind.c04 := by
  constructor
  · intro h a b g d e z t1 t2 h1 h2 h3 h4 p1 p2
    exact (h a b g d e z (triA.2 t1) (triA.2 t2) h1 h2 h4.symm h3.symm
      (fun hp => p1 ((poleA t1.2.1).1 hp)) (fun hp => p2 ((poleA t2.2.1).1 hp))).symm
  · intro h a b g d e z t1 t2 h1 h2 h3 h4 p1 p2
    exact (h a b g d e z (triA.1 t1) (triA.1 t2) h1 h2 h4.symm h3.symm
      (fun hp => p1 ((poleA t1.2.1).2 hp)) (fun hp => p2 ((poleA t2.2.1).2 hp))).symm

theorem c05_equiv : OldestOpen.Listed.r4u07.c05 ↔ Blind.c05 := by
  constructor
  · intro h a b g d e z t1 t2; exact h a b g d e z (triA.2 t1) (triA.2 t2)
  · intro h a b g d e z t1 t2; exact h a b g d e z (triA.1 t1) (triA.1 t2)

theorem c06_equiv : OldestOpen.Listed.r4u07.c06 ↔ Blind.c06 := by
  constructor
  · intro h a b g d e z t1 t2; exact h a b g d e z (triA.2 t1) (triA.2 t2)
  · intro h a b g d e z t1 t2; exact h a b g d e z (triA.1 t1) (triA.1 t2)

theorem c07_equiv : OldestOpen.Listed.r4u07.c07 ↔ Blind.c07 := by
  constructor
  · intro h a b g d e z t1 t2; exact h a b g d e z (triA.2 t1) (triA.2 t2)
  · intro h a b g d e z t1 t2; exact h a b g d e z (triA.1 t1) (triA.1 t2)

theorem c08_equiv : OldestOpen.Listed.r4u07.c08 ↔ Blind.c08 := by
  constructor
  · intro h a b g d e z t1 t2; exact h a b g d e z (triA.2 t1) (triA.2 t2)
  · intro h a b g d e z t1 t2; exact h a b g d e z (triA.1 t1) (triA.1 t2)

theorem c09_equiv : OldestOpen.Listed.r4u07.c09 ↔ Blind.c09 := by
  constructor
  · intro h a b g d t hm; exact h a b g d (triA.2 t) (midA.2 hm)
  · intro h a b g d t hm; exact h a b g d (triA.1 t) (midA.1 hm)

theorem c10_equiv : OldestOpen.Listed.r4u07.c10 ↔ Blind.c10 := by
  constructor
  · intro h a b g d t hm he
    exact h a b g d (triA.2 t) (midA.2 hm) ((ac b d).trans (he.trans (ac d a)))
  · intro h a b g d t hm he
    exact h a b g d (triA.1 t) (midA.1 hm) ((ac d b).trans (he.trans (ac a d)))

theorem c11_equiv : OldestOpen.Listed.r4u07.c11 ↔ Blind.c11 := by
  constructor
  · intro h a b g t h1 h2 h3
    obtain ⟨c1, c2⟩ := h a b g (triA.2 t) h1 h2 h3
    exact ⟨c1, (sc b g a).trans_lt c2⟩
  · intro h a b g t h1 h2 h3
    obtain ⟨c1, c2⟩ := h a b g (triA.1 t) h1 h2 h3
    exact ⟨c1, (sc a g b).trans_lt c2⟩

theorem c12_equiv : OldestOpen.Listed.r4u07.c12 ↔ Blind.c12 := by
  constructor
  · intro h a b g t; exact h a b g (triA.2 t)
  · intro h a b g t; exact h a b g (triA.1 t)

theorem c13_equiv : OldestOpen.Listed.r4u07.c13 ↔ Blind.c13 := by
  constructor
  · intro h a b g d e t m1 m2; exact h a b g d e (triA.2 t) (midA.2 m1) (midA.2 m2)
  · intro h a b g d e t m1 m2; exact h a b g d e (triA.1 t) (midA.1 m1) (midA.1 m2)

theorem c14_equiv : OldestOpen.Listed.r4u07.c14 ↔ Blind.c14 := by
  constructor
  · intro h a b g d e t h1 m1 m2
    obtain ⟨c1, c2⟩ := h a b g d e (triA.2 t) h1 (midA.2 m1) (midA.2 m2)
    exact ⟨c1, c2.trans_eq (sc a g b)⟩
  · intro h a b g d e t h1 m1 m2
    obtain ⟨c1, c2⟩ := h a b g d e (triA.1 t) h1 (midA.1 m1) (midA.1 m2)
    exact ⟨c1, c2.trans_eq (sc b g a)⟩

theorem c15_equiv : OldestOpen.Listed.r4u07.c15 ↔ Blind.c15 := by
  constructor
  · intro h a b g d e z t h1 m1 m2 m3
    exact h a b g d e z (triA.2 t) h1 (midA.2 m1) (midA.2 m2) (midA.2 m3)
  · intro h a b g d e z t h1 m1 m2 m3
    exact h a b g d e z (triA.1 t) h1 (midA.1 m1) (midA.1 m2) (midA.1 m3)

theorem c16_equiv : OldestOpen.Listed.r4u07.c16 ↔ Blind.c16 := by
  constructor
  · intro h a b g d t h1 hd
    obtain ⟨f, k, r⟩ := h a b g d (triA.2 t) h1 hd.1 hd.2
    exact ⟨f, fun q => ⟨k q, r (Or.inr q)⟩⟩
  · intro h a b g d t h1 hs ho
    obtain ⟨f, k⟩ := h a b g d (triA.1 t) h1 ⟨hs, ho⟩
    exact ⟨f, fun q => (k q).1, fun pq => pq.elim (fun p => (k (f p)).2) (fun q => (k q).2)⟩

theorem c19_equiv : OldestOpen.Listed.r4u07.c19 ↔ Blind.c19 := by
  constructor
  · intro h a b g d t h1 hd; exact h a b g d (triA.2 t) h1 hd.1 hd.2
  · intro h a b g d t h1 hs ho; exact h a b g d (triA.1 t) h1 ⟨hs, ho⟩

theorem c20_equiv : OldestOpen.Listed.r4u07.c20 ↔ Blind.c20 := by
  constructor
  · intro h a b g d t h1 h2 hd; exact h a b g d (triA.2 t) h1 h2 hd.1 hd.2
  · intro h a b g d t h1 h2 hs ho; exact h a b g d (triA.1 t) h1 h2 ⟨hs, ho⟩

theorem c21_equiv : OldestOpen.Listed.r4u07.c21 ↔ Blind.c21 := by
  constructor
  · intro h a b g d t h1 h2 hd; exact h a b g d (triA.2 t) h1 h2 hd.1 hd.2
  · intro h a b g d t h1 h2 hs ho; exact h a b g d (triA.1 t) h1 h2 ⟨hs, ho⟩

theorem c22_equiv : OldestOpen.Listed.r4u07.c22 ↔ Blind.c22 := by
  constructor
  · intro h a b g d t h1 h2 hd; exact h a b g d (triA.2 t) h1 h2 hd.1 hd.2
  · intro h a b g d t h1 h2 hs ho; exact h a b g d (triA.1 t) h1 h2 ⟨hs, ho⟩

theorem c23_equiv : OldestOpen.Listed.r4u07.c23 ↔ Blind.c23 := by
  constructor
  · intro h a b g d t h1 h2 hd; exact h a b g d (triA.2 t) h1 h2 hd.1 hd.2
  · intro h a b g d t h1 h2 hs ho; exact h a b g d (triA.1 t) h1 h2 ⟨hs, ho⟩

theorem c24_equiv : OldestOpen.Listed.r4u07.c24 ↔ Blind.c24 := by
  constructor
  · intro h a b g d t h1 h2 hd; exact h a b g d (triA.2 t) h1 h2 hd.1 hd.2
  · intro h a b g d t h1 h2 hs ho; exact h a b g d (triA.1 t) h1 h2 ⟨hs, ho⟩

theorem c25_equiv : OldestOpen.Listed.r4u07.c25 ↔ Blind.c25 := by
  constructor
  · intro h a b g d t h1 h2 hd; exact h a b g d (triA.2 t) h1 h2 hd.1 hd.2
  · intro h a b g d t h1 h2 hs ho; exact h a b g d (triA.1 t) h1 h2 ⟨hs, ho⟩

theorem c17_equiv : OldestOpen.Listed.r4u07.c17 ↔ Blind.c17 := by
  constructor
  · intro h a b g d e t h1 hd he hne
    obtain ⟨f, k, r⟩ := h a b g d e (triA.2 t) h1 hd.1 hd.2 he.1 he.2 hne
    exact ⟨fun p => ⟨(f p).trans (ac e g), r (Or.inl p)⟩,
      fun q => ⟨k (q.trans (ac g e)), r (Or.inr (q.trans (ac g e)))⟩⟩
  · intro h A B G D E t h1 hD hDo hE hEo hne
    obtain ⟨f, k⟩ := h A B G D E (triA.1 t) h1 ⟨hD, hDo⟩ ⟨hE, hEo⟩ hne
    exact ⟨fun p => (f p).1.trans (ac G E), fun q => (k (q.trans (ac E G))).1,
      fun pq => pq.elim (fun p => (f p).2) (fun q => (k (q.trans (ac E G))).2)⟩

theorem c18_equiv : OldestOpen.Listed.r4u07.c18 ↔ Blind.c18 := by
  constructor
  · intro h a b g d t h1 hd hang; exact h a b g d (triA.2 t) h1 hd.1 hd.2 hang
  · intro h A B G D t h1 hD hDo hang; exact h A B G D (triA.1 t) h1 ⟨hD, hDo⟩ hang

/-! ## Book I, Book II.1-3, III.1 (half b) -/

theorem c26_equiv : OldestOpen.Listed.r4u07.c26 ↔ Blind.c26 := by
  constructor
  · intro h a b g d t h1 h2 hd h3
    obtain ⟨c1, c2⟩ := h a b g d (triB.2 t) h1 h2 hd h3
    exact ⟨c2.trans_eq (ac g d), c1.trans_eq (sc g b d)⟩
  · intro h a b g d t h1 h2 hd h3
    obtain ⟨c1, c2⟩ := h a b g d (triB.1 t) h1 h2 hd h3
    exact ⟨c2.trans_eq (sc d b g), c1.trans_eq (ac d g)⟩

theorem c27_equiv : OldestOpen.Listed.r4u07.c27 ↔ Blind.c27 := by
  constructor
  · intro h a b g d e t h1 h2 hm he; exact h a b g d e (triB.2 t) h1 h2 hm.1 hm.2 he
  · intro h a b g d e t h1 h2 hd hm he; exact h a b g d e (triB.1 t) h1 h2 ⟨hd, hm⟩ he

theorem c28_equiv : OldestOpen.Listed.r4u07.c28 ↔ Blind.c28 := by
  constructor
  · intro h a b g d e t h1 h2 hd he hq; exact h a b g d e (triB.2 t) h1 h2 hd he (hq.trans (ac g e))
  · intro h a b g d e t h1 h2 hd he hq; exact h a b g d e (triB.1 t) h1 h2 hd he (hq.trans (ac e g))

theorem c29_equiv : OldestOpen.Listed.r4u07.c29 ↔ Blind.c29 := by
  constructor
  · intro h a b g d e t h1 h2 hd he hq; exact h a b g d e (triB.2 t) h1 h2 hd he (hq.trans (ac g e))
  · intro h a b g d e t h1 h2 hd he hq; exact h a b g d e (triB.1 t) h1 h2 hd he (hq.trans (ac e g))

theorem c30_equiv : OldestOpen.Listed.r4u07.c30 ↔ Blind.c30 := by
  constructor
  · intro h a b g d e t; exact h a b g d e (triB.2 t)
  · intro h a b g d e t; exact h a b g d e (triB.1 t)

theorem c31_equiv : OldestOpen.Listed.r4u07.c31 ↔ Blind.c31 := by
  constructor
  · intro h a b g d e t; exact h a b g d e (triB.2 t)
  · intro h a b g d e t; exact h a b g d e (triB.1 t)

theorem c34_equiv : OldestOpen.Listed.r4u07.c34 ↔ Blind.c34 := by
  constructor
  · intro h a b g d t; exact h a b g d (triB.2 t)
  · intro h a b g d t; exact h a b g d (triB.1 t)

theorem c35_equiv : OldestOpen.Listed.r4u07.c35 ↔ Blind.c35 := by
  constructor
  · intro h a b g t h1 h2
    obtain ⟨c1, c2, c3, c4⟩ := h a b g (triB.2 t) h1 ((sc a g b).trans_lt h2)
    refine ⟨c1, fun d hd => ?_, fun d hd => ?_, c4⟩
    · obtain ⟨k, hk, hk2⟩ := c2 d (sw d a b hd)
      exact ⟨k, hk, hk2.trans (sc a g b)⟩
    · obtain ⟨⟨k, hk, hk2⟩, ⟨k', hk', hk2'⟩⟩ := c3 d hd
      exact ⟨⟨k, hk, hk2⟩, ⟨k', hk', hk2'.trans (sc a g b)⟩⟩
  · intro h a b g t h1 h2
    obtain ⟨c1, c2, c3, c4⟩ := h a b g (triB.1 t) h1 ((sc b g a).trans_lt h2)
    refine ⟨c1, fun d hd => ?_, fun d hd => ?_, c4⟩
    · obtain ⟨k, hk, hk2⟩ := c2 d (sw d b a hd)
      exact ⟨k, hk, hk2.trans (sc b g a)⟩
    · obtain ⟨⟨k, hk, hk2⟩, ⟨k', hk', hk2'⟩⟩ := c3 d hd
      exact ⟨⟨k, hk, hk2⟩, ⟨k', hk', hk2'.trans (sc b g a)⟩⟩

theorem c36_equiv : OldestOpen.Listed.r4u07.c36 ↔ Blind.c36 := by
  constructor
  · intro h a b g d z e θ i t h1 h2 h3 hd hz he hθ hi hdz hde a1 a2
    exact h a b g d z θ e i (triB.2 t) h1 h2 h3 hd hz hθ hdz a1 he (sw i a b hi) hde
      (a2.trans (sc b g a))
  · intro h a b g d z θ e i t h1 h2 h3 hd hz hθ hdz a1 he hi hde a2
    exact h a b g d z e θ i (triB.1 t) h1 h2 h3 hd hz he hθ (sw i b a hi) hdz hde a1
      (a2.trans (sc a g b))

theorem c48_equiv : OldestOpen.Listed.r4u07.c48 ↔ Blind.c48 := by
  constructor
  · intro h n m a e d θ hT h1 h2 h3 h4
    have hT' : Hb.Tri n a m := triswap.2 hT
    have hm := h n a m d e θ hT' h2 h1 (sw θ e a h3) (sw θ d m h4)
    obtain ⟨hx, hy⟩ := nz hT' h2 (sw θ d m h4)
    simp only [Hb.arc, Blind.arc] at hm ⊢
    rw [angle_comm a n, angle_comm m θ, angle_comm θ d, hm, mul_assoc,
      show sin (angle d θ) / sin (angle θ m) * (sin (angle θ m) / sin (angle d θ)) = 1 by
        field_simp, mul_one]
  · intro h N E A M D Θ hT h1 h2 h3 h4
    have hb := h N A E D M Θ (triswap.1 hT) h2 h1 (sw Θ E D h3) (sw Θ A M h4)
    obtain ⟨hx, hy⟩ := nz hT h1 h4
    simp only [Hb.arc, Blind.arc] at hb ⊢
    rw [angle_comm E N, angle_comm A Θ, angle_comm Θ M] at hb
    rw [hb, mul_assoc,
      show sin (angle Θ A) / sin (angle M Θ) * (sin (angle M Θ) / sin (angle Θ A)) = 1 by
        field_simp, mul_one]

theorem c50_equiv : OldestOpen.Listed.r4u07.c50 ↔ Blind.c50 := by
  constructor
  · intro h n m a e d θ hT h1 h2 h3 h4
    have hT' : Hb.Tri n a m := triswap.2 hT
    have hm := h n a m d e θ hT' h2 h1 (sw θ e a h3) (sw θ d m h4)
    obtain ⟨hx, hy⟩ := nz hT' h2 (sw θ d m h4)
    simp only [Hb.arc, Blind.arc] at hm ⊢
    rw [angle_comm θ d, angle_comm m θ] at hm
    rw [angle_comm a d, angle_comm m e, angle_comm θ d, angle_comm m θ, hm, ← mul_assoc,
      show sin (angle d θ) / sin (angle θ m) * (sin (angle θ m) / sin (angle d θ)) = 1 by
        field_simp, one_mul]
  · intro h N E A M D Θ hT h1 h2 h3 h4
    have hb := h N A E D M Θ (triswap.1 hT) h2 h1 (sw Θ E D h3) (sw Θ A M h4)
    obtain ⟨hx, hy⟩ := nz hT h1 h4
    simp only [Hb.arc, Blind.arc] at hb ⊢
    rw [angle_comm Θ M, angle_comm A Θ, angle_comm A D] at hb
    rw [angle_comm A Θ, angle_comm Θ M, angle_comm M E, hb, ← mul_assoc,
      show sin (angle Θ A) / sin (angle M Θ) * (sin (angle M Θ) / sin (angle Θ A)) = 1 by
        field_simp, one_mul]

theorem c32_equiv : OldestOpen.Listed.r4u07.c32 ↔ Blind.c32 := by
  constructor
  · intro h a b g d e t h1 h2 hd he h3 h4
    obtain ⟨c1, c2⟩ := h a b g d e (triB.2 t) h1 h2 hd he h3 h4; exact ⟨c2, c1⟩
  · intro h a b g d e t h1 h2 hd he h3 h4
    obtain ⟨c1, c2⟩ := h a b g d e (triB.1 t) h1 h2 hd he h3 h4; exact ⟨c2, c1⟩

theorem c33_equiv : OldestOpen.Listed.r4u07.c33 ↔ Blind.c33 := by
  constructor
  · intro h a b g d e t h1 h2 hd he h3 h4
    obtain ⟨c1, c2⟩ := h a b g d e (triB.2 t) h1 h2 hd he h3 h4; exact ⟨c2, c1⟩
  · intro h a b g d e t h1 h2 hd he h3 h4
    obtain ⟨c1, c2⟩ := h a b g d e (triB.1 t) h1 h2 hd he h3 h4; exact ⟨c2, c1⟩

end OldestOpen.Listed.r4u07.Fid
