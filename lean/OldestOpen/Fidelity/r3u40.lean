import OldestOpen.Listed.r3u40a
import OldestOpen.Listed.r3u40b
import OldestOpen.Fidelity.r3u40Blind
import OldestOpen.Euclid.BookI

/-!
# Fidelity check, unit r3u40 (Nicomachus, *Introduction to Arithmetic* I.21 - II.27)

For each shared name proved here, `<name>_equiv : OldestOpen.Listed.r3u40.<name> ↔
OldestOpen.Listed.r3u40.Blind.<name>`, each direction rewriting one statement into the other.
Where the two sides differ in content no equivalence is stated (see the unit's fidelity report).

Bridges used: the two sides' names for the same ratio kinds agree (`hsp`, `hmsp`, `hspart`); the
main side's polygonal numbers (closed form) agree with the blind side's (sums of gnomons) through
the main file's lemma `Ha.gnomon_sum`; the main square `Ha.poly 4 n` is `n * n`; the main reverse
rule `Ha.step` agrees with the blind `Blind.unstep` on triples in continued proportion.
-/

namespace OldestOpen.Listed.r3u40

open Finset OldestOpen.Euclid

namespace Fid

lemma hsp {m c A B : ℕ} (hc : 0 < c) (hm : 2 ≤ m) (hA : A = c * (2 * m + 1)) (hB : B = c * (m + 1)) :
    Ha.SupPt m A B ↔ Blind.IsSuperpartient A B m (m + 1) := by
  subst hA hB
  constructor
  · rintro ⟨-, d, hd, hcop, he⟩
    have h1 : c * (m * d) = c * (m * (m + 1)) := by linarith [he]
    have h2 : m * d = m * (m + 1) := Nat.eq_of_mul_eq_mul_left hc h1
    have hd' : d = m + 1 := Nat.eq_of_mul_eq_mul_left (by omega) h2
    subst hd'
    exact ⟨Nat.mul_pos hc (by omega), hm, by omega, hcop, by linarith [he]⟩
  · rintro ⟨-, -, -, hcop, he⟩
    exact ⟨hm, m + 1, by omega, hcop, by linarith [he]⟩

lemma hmsp {k d a b : ℕ} (hb : 0 < b) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    Ha.MultSP k d a b ↔ Blind.IsMultSuperparticular a b k d := by
  unfold Ha.MultSP Blind.IsMultSuperparticular
  constructor
  · intro e; exact ⟨hb, hk, hd, by linarith [e]⟩
  · rintro ⟨-, -, -, e⟩; linarith [e]

lemma hspart {n a b : ℕ} (hb : 0 < b) (hn : 2 ≤ n) :
    Ha.SupPart n a b ↔ Blind.IsSuperparticular a b n := by
  unfold Ha.SupPart Blind.IsSuperparticular
  constructor
  · intro e; exact ⟨hb, hn, by linarith [e]⟩
  · rintro ⟨-, -, e⟩; linarith [e]

lemma poly4 (n : ℕ) : Ha.poly 4 n = n * n := by
  unfold Ha.poly
  rw [show (4 : ℕ) - 2 = 2 from rfl, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  cases n with
  | zero => rfl
  | succ n => simp only [Nat.add_sub_cancel]; ring

lemma polyB (k n : ℕ) : Blind.poly k n = Ha.poly k n := by
  rw [Blind.poly, ← Ha.gnomon_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma triB (n : ℕ) : Blind.T n = Ha.poly 3 n := by
  rw [Blind.T, Finset.sum_range_succ', ← Ha.gnomon_sum]
  simp

end Fid

open Fid

theorem c01_equiv : c01 ↔ Blind.c01 := by
  constructor
  · intro h m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    obtain ⟨hc, hs⟩ := h j (by omega)
    refine ⟨by convert hc using 2 <;> ring, fun k hk => ?_⟩
    exact (hsp (c := k) hk hm (by ring) (by ring)).1 (by convert hs k hk using 2 <;> ring)
  · intro h j hj
    obtain ⟨hc, hs⟩ := h (j + 1) (by omega)
    refine ⟨by convert hc using 2 <;> ring, fun c hc' => ?_⟩
    have := (hsp (c := c) (m := j + 1) hc' (by omega) rfl rfl).2 (hs c hc')
    convert this using 2 <;> ring

theorem c02_equiv : c02 ↔ Blind.c02 := by
  constructor
  · intro h j hj
    obtain ⟨e, c⟩ := h j hj
    exact ⟨by omega, hj, by omega, c, by linarith [e]⟩
  · intro h m hm
    obtain ⟨-, -, -, c, e⟩ := h m hm
    exact ⟨by linarith [e], c⟩

theorem c04_equiv : c04 ↔ Blind.c04 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun n hn => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      have := (hmsp (by omega) le_rfl hn).1 (h1 j (by omega))
      rwa [show 2 * (j + 1) + 1 = 2 * j + 3 by ring]
    · exact (hmsp (by omega) le_rfl le_rfl).1 (h2 k hk)
    · exact (hmsp (by omega) (by norm_num) le_rfl).1 (h3 k hk)
    · exact (hmsp (by omega) (by norm_num) (by norm_num)).1 (h4 k hk)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun j hj => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · have := h1 (j + 1) (by omega)
      rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring] at this
      exact (hmsp (by omega) le_rfl (by omega)).2 this
    · exact (hmsp (by omega) le_rfl le_rfl).2 (h2 k hk)
    · exact (hmsp (by omega) (by norm_num) le_rfl).2 (h3 k hk)
    · exact (hmsp (by omega) (by norm_num) (by norm_num)).2 (h4 k hk)

theorem c05_equiv : c05 ↔ Blind.c05 := by
  constructor
  · rintro ⟨h1, h2⟩ k hk
    exact ⟨(hmsp (by omega) le_rfl (by norm_num)).1 (h1 k hk),
      (hmsp (by omega) le_rfl (by norm_num)).1 (h2 k hk)⟩
  · intro h
    exact ⟨fun k hk => (hmsp (by omega) le_rfl (by norm_num)).2 (h k hk).1,
      fun k hk => (hmsp (by omega) le_rfl (by norm_num)).2 (h k hk).2⟩

theorem c06_equiv : c06 ↔ Blind.c06 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ j hj1 hj2
    refine ⟨fun i hi1 hi2 => ⟨by omega, i, hi1, h1 i j hi1 hi2 hj1 hj2⟩,
      fun i hi1 hi2 => (hspart (Nat.mul_pos (by omega) hj1) hi1).1 (h2 i j hi1 (by omega) hj1 hj2),
      fun m hm1 hm2 => ?_, fun m hm1 hm2 => ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have := (hsp (c := j) hj1 hm1 (by ring) (by ring)).1 (h3 k j (by omega) (by omega) hj1 hj2)
      rwa [show (2 * (k + 1) + 1) * j = (2 * k + 3) * j by ring,
        show (k + 1 + 1) * j = (k + 2) * j by ring]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have := (hmsp (Nat.mul_pos (by omega) hj1) le_rfl hm1).1
        (h4 k j (by omega) (by omega) hj1 hj2)
      rwa [show (2 * (k + 1) + 1) * j = (2 * k + 3) * j by ring]
  · intro H
    refine ⟨fun i j _ _ _ _ => by ring,
      fun i j hi1 hi2 hj1 hj2 =>
        (hspart (Nat.mul_pos (by omega) hj1) hi1).2 ((H j hj1 hj2).2.1 i hi1 (by omega)),
      fun k j hk1 hk2 hj1 hj2 => ?_, fun k j hk1 hk2 hj1 hj2 => ?_⟩
    · have := (H j hj1 hj2).2.2.1 (k + 1) (by omega) (by omega)
      rw [show (2 * (k + 1) + 1) * j = (2 * k + 3) * j by ring,
        show (k + 1 + 1) * j = (k + 2) * j by ring] at this
      exact (hsp (c := j) hj1 (by omega) (by ring) (by ring)).2 this
    · have := (H j hj1 hj2).2.2.2 (k + 1) (by omega) (by omega)
      rw [show (2 * (k + 1) + 1) * j = (2 * k + 3) * j by ring] at this
      exact (hmsp (Nat.mul_pos (by omega) hj1) le_rfl (by omega)).2 this

theorem c07_equiv : c07 ↔ Blind.c07 := by
  constructor
  · intro h k hk
    obtain ⟨a, b, c, e⟩ := h k hk
    exact ⟨by omega, le_rfl, a, b, c, by linarith [e]⟩
  · intro h k hk
    obtain ⟨-, -, a, b, c, e⟩ := h k hk
    exact ⟨a, b, c, by linarith [e]⟩

theorem c08_equiv : c08 ↔ Blind.c08 := by
  constructor
  · intro h a n ha hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := h a (m + 1) ha
    rw [Function.iterate_succ_apply', h a m ha] at this
    rw [sq, sq] at this
    exact this
  · intro h a k ha
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, sq, sq]
      exact h a (k + 1) ha (by omega)

theorem c11_equiv : c11 ↔ Blind.c11 := by
  have hP : ∀ x : ℕ × ℕ × ℕ, x.1 * x.2.2 = x.2.1 * x.2.1 →
      Ha.step x = Blind.unstep x ∧
        (Ha.step x).1 * (Ha.step x).2.2 = (Ha.step x).2.1 * (Ha.step x).2.1 := by
    rintro ⟨p, m, q⟩ h
    simp only at h
    have hz : (p : ℤ) * q = m * m := by exact_mod_cast h
    have h2 : 2 * m ≤ p + q := by
      have : ((2 * m) * (2 * m) : ℤ) ≤ (p + q) * (p + q) := by nlinarith [sq_nonneg ((p : ℤ) - q)]
      exact Nat.mul_self_le_mul_self_iff.1 (by exact_mod_cast this)
    rcases le_or_gt p q with hpq | hpq
    · have hpm : p ≤ m := Nat.mul_self_le_mul_self_iff.1 ((Nat.mul_le_mul le_rfl hpq).trans h.le)
      have e : q - p - 2 * (m - p) = q + p - 2 * m := by omega
      simp only [Ha.step, Blind.unstep, if_pos hpq, min_eq_left hpq, max_eq_right hpq]
      refine ⟨by rw [e], ?_⟩
      rw [e]
      have h2' : 2 * m ≤ q + p := by omega
      zify [h2', hpm]
      linear_combination hz
    · have hqm : q ≤ m := Nat.mul_self_le_mul_self_iff.1 ((Nat.mul_le_mul hpq.le le_rfl).trans h.le)
      have e : p - q - 2 * (m - q) = p + q - 2 * m := by omega
      simp only [Ha.step, Blind.unstep, if_neg (not_le.2 hpq), min_eq_right hpq.le,
        max_eq_left hpq.le]
      refine ⟨by rw [e], ?_⟩
      rw [e]
      zify [h2, hqm]
      linear_combination hz
  have hit : ∀ k (x : ℕ × ℕ × ℕ), x.1 * x.2.2 = x.2.1 * x.2.1 →
      Ha.step^[k] x = Blind.unstep^[k] x := by
    intro k
    induction k with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← (hP x hx).1]
      exact ih _ (hP x hx).2
  constructor
  · intro h a b c ha hb hc habc
    obtain ⟨h1, k, hk⟩ := h a b c ha hb hc habc
    have hx : (a, b, c).1 * (a, b, c).2.2 = (a, b, c).2.1 * (a, b, c).2.1 := habc
    refine ⟨fun hne => ?_, ?_⟩
    · dsimp only
      rw [← (hP _ hx).1]
      exact h1 (fun ⟨e1, e2⟩ => hne ⟨e1, e2.symm⟩)
    · classical
      let it : ℕ → ℕ × ℕ × ℕ := fun i => Ha.step^[i] (a, b, c)
      have hex : ∃ i, (it i).1 = (it i).2.1 ∧ (it i).2.1 = (it i).2.2 := ⟨k, hk⟩
      have inv : ∀ i, i ≤ Nat.find hex →
          0 < (it i).1 ∧ 0 < (it i).2.1 ∧ 0 < (it i).2.2 ∧ (it i).1 * (it i).2.2 = (it i).2.1 * (it i).2.1 := by
        intro i
        induction i with
        | zero => intro _; exact ⟨ha, hb, hc, habc⟩
        | succ i ih =>
          intro hi
          obtain ⟨p1, p2, p3, p4⟩ := ih (by omega)
          have hnq := Nat.find_min hex (show i < Nat.find hex by omega)
          have hst := (h (it i).1 (it i).2.1 (it i).2.2 p1 p2 p3 p4).1
            (fun ⟨e1, e2⟩ => hnq ⟨e1, e2.symm⟩)
          have e : it (i + 1) = Ha.step (it i) := Function.iterate_succ_apply' _ _ _
          rw [e]
          exact hst
      obtain ⟨q1, -, -, -⟩ := inv _ le_rfl
      obtain ⟨s1, s2⟩ := Nat.find_spec hex
      refine ⟨Nat.find hex, ?_⟩
      dsimp only
      rw [← hit _ _ hx]
      exact ⟨q1, s1, s2⟩
  · intro h p m q hp hm hq hpq
    obtain ⟨h1, k, hk⟩ := h p m q hp hm hq hpq
    have hx : (p, m, q).1 * (p, m, q).2.2 = (p, m, q).2.1 * (p, m, q).2.1 := hpq
    refine ⟨fun hne => ?_, k, ?_⟩
    · rw [(hP _ hx).1]
      exact h1 (fun ⟨e1, e2⟩ => hne ⟨e1, e2.symm⟩)
    · rw [hit _ _ hx]
      exact ⟨hk.2.1, hk.2.2⟩

theorem c15_equiv : c15 ↔ Blind.c15 := Iff.rfl

theorem c16_equiv : c16 ↔ Blind.c16 := by
  have harea : ∀ O a b : Pt, 0 < Ha.cross O a b → 0 < area (convexHull ℝ {O, a, b}) := by
    intro O a b h
    rw [OldestOpen.Euclid.BookI.Prop39to42Aux.area_tri]
    refine mul_pos (abs_pos.2 ?_) OldestOpen.Euclid.BookI.Prop39to42Aux.area_T0_pos
    have e : OldestOpen.Euclid.BookI.Prop39to42Aux.cross (O - a) (b - a) = -Ha.cross O a b := by
      simp only [OldestOpen.Euclid.BookI.Prop39to42Aux.cross, Ha.cross, PiLp.sub_apply]; ring
    rw [e]; exact neg_ne_zero.2 h.ne'
  have hcyc : ∀ O a b : Pt, Ha.cross a b O = Ha.cross O a b := by
    intro O a b; simp only [Ha.cross]; ring
  constructor
  · intro h n v O h1 h2
    have hr : ∀ i : Fin (n + 3), finRotate (n + 3) i = i + 1 := fun i => by rw [finRotate_apply]
    obtain ⟨c1, c2, c3⟩ := h (n + 3) (by omega) v O
      (fun i j hi hj => by rw [hr] at hj ⊢; exact h1 i j hi hj) (fun i => by rw [hr]; exact h2 i)
    simp only [hr] at c1 c2 c3
    exact ⟨c2.symm, c3, fun i => harea _ _ _ (c1 i)⟩
  · intro h n hn V O h1 h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hr : ∀ i : Fin (m + 3), finRotate (m + 3) i = i + 1 := fun i => by rw [finRotate_apply]
    simp only [hr] at h1 h2 ⊢
    obtain ⟨c1, c2, -⟩ := h m V O h1 h2
    exact ⟨fun i => by rw [← hcyc]; exact h2 i, c1.symm, c2⟩

theorem c18_equiv : c18 ↔ Blind.c18 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n => (h1 n).trans (poly4 n), ?_⟩
    rw [← h2]
    congr 1
    funext i
    exact h1 (i + 1)
  · rintro ⟨h1, h2⟩
    refine ⟨fun n => (h1 n).trans (poly4 n).symm, ?_⟩
    rw [← h2]
    congr 1
    funext i
    exact ((h1 (i + 1)).trans (poly4 (i + 1)).symm).symm

theorem c21_equiv : c21 ↔ Blind.c21 := by
  constructor
  · intro h n hn
    have := h (n + 1) (by omega)
    rw [poly4, Nat.add_sub_cancel] at this
    rw [triB, triB, sq]
    linarith
  · intro h n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := h m (by omega)
    rw [triB, triB, sq] at this
    rw [poly4, Nat.add_sub_cancel]
    linarith

theorem c22_equiv : c22 ↔ Blind.c22 := by
  constructor
  · intro h k n hk hn
    rw [polyB, polyB, triB]
    have := h k hk (n + 1) (by omega)
    rwa [Nat.add_sub_cancel] at this
  · intro h k hk n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have := h k m hk (by omega)
    rwa [polyB, polyB, triB] at this

theorem c23_equiv : c23 ↔ Blind.c23 := by
  constructor
  · intro h k n hk hn
    rw [polyB, polyB, triB]
    have := h k hk (n + 1) (by omega)
    rwa [Nat.add_sub_cancel] at this
  · intro h k hk n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have := h k m hk (by omega)
    rwa [polyB, polyB, triB] at this

theorem c29_equiv : c29 ↔ Blind.c29 := by
  constructor
  · rintro ⟨h1, h2⟩ d hd1 hd9
    refine ⟨h2 d hd1 hd9, ?_⟩
    rintro (rfl | rfl | rfl) k hk
    exacts [(h1 k hk).2.2, (h1 k hk).1, (h1 k hk).2.1]
  · intro h
    exact ⟨fun k hk => ⟨(h 5 (by norm_num) (by norm_num)).2 (Or.inr (Or.inl rfl)) k hk,
      (h 6 (by norm_num) (by norm_num)).2 (Or.inr (Or.inr rfl)) k hk,
      (h 1 le_rfl (by norm_num)).2 (Or.inl rfl) k hk⟩, fun n h1 h9 hk => (h n h1 h9).1 hk⟩

theorem c30_equiv : c30 ↔ Blind.c30 := by
  constructor
  · intro h n hn
    obtain ⟨a, b, c, d, e, f⟩ := h n hn
    exact ⟨by linarith [a], by omega, by linarith [c], by omega, by omega, by omega⟩
  · intro h n hn
    obtain ⟨a, b, c, d, e, f⟩ := h n hn
    exact ⟨by linarith [a], by omega, by linarith [c], by omega, by omega, by omega⟩

theorem c34_equiv : c34 ↔ Blind.c34 := Iff.rfl

theorem c35_equiv : c35 ↔ Blind.c35 := by
  have key : ∀ n, ∑ i ∈ Finset.Ico (∑ j ∈ Finset.range n, j) (∑ j ∈ Finset.range (n + 1), j), (2 * i + 1) =
      ∑ i ∈ range n, (2 * (n * (n - 1) / 2 + i) + 1) := by
    intro n
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ (fun j => j) n, Nat.add_sub_cancel_left,
      Finset.sum_range_id]
  constructor
  · intro h n hn; rw [← key]; exact h n hn
  · intro h n hn; rw [key]; exact h n hn

theorem c38_equiv : c38 ↔ Blind.c38 := by
  constructor
  · rintro h a b c ⟨ha, hab, hbc, he⟩
    have hz : (b : ℤ) - a = c - b := by omega
    obtain ⟨-, h2⟩ := h a b c ha hab hz
    zify [hab.le]
    linear_combination (-1 : ℤ) * h2 + ((b : ℤ) - a) * hz
  · intro h a b c ha hab hz
    have hbc : b < c := by omega
    have := h a b c ⟨ha, hab, hbc, by omega⟩
    zify [hab.le] at this
    have hpos : (0 : ℤ) < (b - a) * (b - a) := by
      have : (0 : ℤ) < b - a := by omega
      positivity
    refine ⟨by linarith, ?_⟩
    linear_combination (-1 : ℤ) * this + ((b : ℤ) - a) * hz

theorem c39_equiv : c39 ↔ Blind.c39 := by
  constructor
  · intro h
    refine ⟨fun a b c ⟨ha, hab, hbc, he⟩ => ?_, fun a b c ⟨ha, hab, hbc, he⟩ => ?_,
      fun a b c hg => hg.2.2.2⟩
    · have := (h a b c (by exact_mod_cast ha) (by exact_mod_cast hab.trans hbc)).1 (by omega)
      exact_mod_cast this
    · have := (h a b c (by exact_mod_cast ha) (by exact_mod_cast hab.trans hbc)).2
        (by unfold Hb.Harm; zify [hab.le, hbc.le] at he; linarith)
      exact_mod_cast this
  · rintro ⟨hA, hH, -⟩ a b c ha hac
    refine ⟨fun he => ?_, fun hh => ?_⟩
    · have hab : a < b := by omega
      have hbc : b < c := by omega
      lift a to ℕ using ha.le
      lift b to ℕ using (by omega)
      lift c to ℕ using (by omega)
      have := hA a b c ⟨by exact_mod_cast ha, by exact_mod_cast hab, by exact_mod_cast hbc, by omega⟩
      exact_mod_cast this
    · unfold Hb.Harm at hh
      have hab : a < b := by nlinarith [mul_pos ha (sub_pos.2 hac)]
      have hbc : b < c := by nlinarith [mul_pos (ha.trans hac) (sub_pos.2 hac)]
      lift a to ℕ using ha.le
      lift b to ℕ using (by omega)
      lift c to ℕ using (by omega)
      have hab' : a < b := by exact_mod_cast hab
      have hbc' : b < c := by exact_mod_cast hbc
      have := hH a b c ⟨by exact_mod_cast ha, hab', hbc', by zify [hab'.le, hbc'.le]; linarith⟩
      exact_mod_cast this

theorem c40_equiv : c40 ↔ Blind.c40 := by
  constructor
  · intro H r hr i
    obtain ⟨h1, h2, h3⟩ := H r hr
    have hp : ∀ k, (0 : ℚ) < (r : ℚ) ^ k := fun k => by positivity
    have k1 : ∀ i j, (r : ℚ) ^ (i + 1) * (r : ℚ) ^ j = (r : ℚ) ^ (j + 1) * (r : ℚ) ^ i :=
      fun i j => by exact_mod_cast h1 i j
    have k2 : (r : ℚ) ^ (i + 3) * (r : ℚ) ^ i = (r : ℚ) ^ (i + 1) * (r : ℚ) ^ (i + 2) := by
      exact_mod_cast h2 i
    have a1 := k1 i (i + 1)
    have a2 := k1 (i + 1) (i + 2)
    rw [show i + 1 + 1 = i + 2 from rfl] at a1 a2
    rw [show i + 2 + 1 = i + 3 from rfl] at a2
    have le1 : r ^ i ≤ r ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have le2 : r ^ (i + 1) ≤ r ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_eq_div_iff (hp _).ne' (hp _).ne']; linarith
    · rw [div_eq_div_iff (hp _).ne' (hp _).ne']; linarith
    · rw [div_eq_div_iff (hp _).ne' (hp _).ne']; linarith
    · rw [div_eq_div_iff (hp _).ne' (hp _).ne']; linarith
    · rw [div_eq_div_iff (hp _).ne' (hp _).ne']; linarith
    · rw [div_eq_div_iff (hp _).ne' (hp _).ne']; linarith
    · intro e
      apply h3 i
      have : (((r ^ (i + 1) - r ^ i : ℕ)) : ℚ) = ((r ^ (i + 2) - r ^ (i + 1) : ℕ) : ℚ) := by
        push_cast [Nat.cast_sub le1, Nat.cast_sub le2]; exact e
      exact_mod_cast this
  · intro H r hr
    have hp : ∀ k, (0 : ℚ) < (r : ℚ) ^ k := fun k => by positivity
    have hf : ∀ k, (r : ℚ) ^ (k + 1) / (r : ℚ) ^ k = (r : ℚ) ^ (0 + 1) / (r : ℚ) ^ 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have := (H r hr k).1
        rw [show k + 1 + 1 = k + 2 from rfl]
        exact this.symm.trans ih
    refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_⟩
    · have := (hf i).trans (hf j).symm
      rw [div_eq_div_iff (hp _).ne' (hp _).ne'] at this
      exact_mod_cast this
    · have := (H r hr i).2.2.1
      rw [div_eq_div_iff (hp _).ne' (hp _).ne'] at this
      have : (((r ^ (i + 3) * r ^ i : ℕ)) : ℚ) = ((r ^ (i + 1) * r ^ (i + 2) : ℕ) : ℚ) := by
        push_cast; linarith
      exact_mod_cast this
    · intro e
      have le1 : r ^ i ≤ r ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have le2 : r ^ (i + 1) ≤ r ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      apply (H r hr i).2.2.2.2.2.2
      have := congrArg (fun x : ℕ => (x : ℚ)) e
      push_cast [Nat.cast_sub le1, Nat.cast_sub le2] at this
      exact this

theorem c43_equiv : c43 ↔ Blind.c43 := by
  constructor
  · intro h n hn
    obtain ⟨a, b⟩ := h n hn
    exact ⟨by linarith [a], by linarith [b]⟩
  · intro h n hn
    obtain ⟨a, b⟩ := h n hn
    exact ⟨by linarith [a], by linarith [b]⟩

theorem c45_equiv : c45 ↔ Blind.c45 := by
  constructor
  · rintro ⟨H1, H2, H3, H4, H5, H6, H7⟩
    refine ⟨?_, ?_, ?_, fun a h ha ⟨m, hm, e⟩ => ?_, H5, H6,
      fun x y hx hy => ⟨(H7 x y hx hy).1, (H7 x y hx hy).2.2.1⟩⟩
    · rintro a b ⟨r, rfl⟩ ⟨s, rfl⟩
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact ⟨0, by simp⟩
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact ⟨0, by simp⟩
      obtain ⟨c, hc⟩ := H1 r s hr hs
      exact ⟨c, by rw [sq, sq, sq] at hc; linarith⟩
    · rintro a h ha ⟨r, rfl⟩ ⟨m, hm, rfl⟩
      have hr : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp at ha
        · exact hr
      obtain ⟨n1, n2⟩ := H2 r m hr hm
      exact ⟨fun ⟨c, hc⟩ => n1 ⟨c, by rw [sq, sq]; linarith⟩,
        fun ⟨c, hc⟩ => n2 ⟨c, by rw [sq, sq]; linarith⟩⟩
    · intro a b
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨0, by simp⟩
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact ⟨0, by simp⟩
      exact H3 a b ha hb
    · subst e; exact H4 a m ha hm
  · rintro ⟨B1, B2, B3, B4, B5, B6, B7⟩
    refine ⟨fun a b _ _ => ?_, fun a m ha hm => ?_, fun a b _ _ => B3 a b,
      fun a m ha hm => B4 a (m * (m + 1)) ha ⟨m, hm, rfl⟩, B5, B6, fun x y hx hy => ?_⟩
    · obtain ⟨c, hc⟩ := B1 (a ^ 2) (b ^ 2) ⟨a, sq a⟩ ⟨b, sq b⟩
      exact ⟨c, by rw [hc, sq]⟩
    · obtain ⟨n1, n2⟩ := B2 (a ^ 2) (m * (m + 1)) (Nat.one_le_pow _ _ ha) ⟨a, sq a⟩ ⟨m, hm, rfl⟩
      exact ⟨fun ⟨c, hc⟩ => n1 ⟨c, by rw [hc, sq]⟩, fun ⟨c, hc⟩ => n2 ⟨c, by rw [hc, sq]⟩⟩
    · obtain ⟨e1, e2⟩ := B7 x y hx hy
      exact ⟨e1, Nat.not_odd_iff_even.2 e1, e2, Nat.not_odd_iff_even.2 e2⟩

theorem c47_equiv : c47 ↔ Blind.c47 := by
  constructor
  · rintro H a h b ⟨h0, h1, h2, he⟩
    have := H a h b (by exact_mod_cast h0) (by exact_mod_cast h1.trans h2)
      (by unfold Hb.Harm; zify [h1.le, h2.le] at he; linarith)
    exact_mod_cast this
  · intro H a b c ha hac hh
    unfold Hb.Harm at hh
    have hab : a < b := by nlinarith [mul_pos ha (sub_pos.2 hac)]
    have hbc : b < c := by nlinarith [mul_pos (ha.trans hac) (sub_pos.2 hac)]
    lift a to ℕ using ha.le
    lift b to ℕ using (by omega)
    lift c to ℕ using (by omega)
    have hab' : a < b := by exact_mod_cast hab
    have hbc' : b < c := by exact_mod_cast hbc
    have := H a b c ⟨by exact_mod_cast ha, hab', hbc', by zify [hab'.le, hbc'.le]; linarith⟩
    exact_mod_cast this

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · intro H a b ha hab hp
    obtain ⟨⟨m, hm⟩, ⟨g, hg⟩, ⟨h, hh⟩⟩ := H a b ha hab hp
    refine ⟨⟨m, ha, by omega, by omega, by omega⟩, ⟨g, ha, ?_, ?_, hg⟩, ⟨h, ?_⟩⟩
    · by_contra hc; push Not at hc
      have : g * g ≤ a * a := Nat.mul_le_mul hc hc
      nlinarith
    · by_contra hc; push Not at hc
      have : b * b ≤ g * g := Nat.mul_le_mul hc hc
      nlinarith
    · unfold Hb.Harm at hh
      have ha' : (0 : ℤ) < a := by exact_mod_cast ha
      have hab' : (a : ℤ) < b := by exact_mod_cast hab
      have h1 : (a : ℤ) < h := by nlinarith [mul_pos ha' (sub_pos.2 hab')]
      have h2 : (h : ℤ) < b := by nlinarith [mul_pos (ha'.trans hab') (sub_pos.2 hab')]
      have h1' : a < h := by exact_mod_cast h1
      have h2' : h < b := by exact_mod_cast h2
      exact ⟨ha, h1', h2', by zify [h1'.le, h2'.le]; linarith⟩
  · intro H a c ha hac hp
    obtain ⟨⟨m, -, h1, h2, hm⟩, ⟨g, -, -, -, hg⟩, ⟨h, -, k1, k2, hh⟩⟩ := H a c ha hac hp
    refine ⟨⟨m, by omega⟩, ⟨g, hg⟩, ⟨h, ?_⟩⟩
    unfold Hb.Harm
    zify [k1.le, k2.le] at hh
    linarith

theorem c03_equiv : c03 ↔ Blind.c03 := by
  constructor
  · intro H a b hb hab
    rcases H a b hb hab with ⟨k, hk, e⟩ | ⟨d, hd, e⟩ | ⟨m, hm, d, hmd, hc, e⟩ | ⟨k, d, hk, hd, e⟩ |
        ⟨k, m, d, hk, hm, hmd, hc, e⟩
    · exact Or.inl ⟨hb, k, hk, e⟩
    · exact Or.inr (Or.inl ⟨d, (hspart hb hd).1 e⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨m, d, hb, hm, hmd, hc, by linarith [e]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, d, (hmsp hb hk hd).1 e⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, m, d, hb, hk, hm, hmd, hc, by linarith [e]⟩)))
  · intro H a b hb hab
    rcases H a b hb hab with ⟨-, k, hk, e⟩ | ⟨n, hn⟩ | ⟨j, p, -, hj, hjp, hc, e⟩ | ⟨m, n, hn⟩ |
        ⟨m, j, p, -, hm, hj, hjp, hc, e⟩
    · exact Or.inl ⟨k, hk, e⟩
    · exact Or.inr (Or.inl ⟨n, hn.2.1, (hspart hb hn.2.1).2 hn⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, p, hjp, hc, by linarith [e]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, n, hn.2.1, hn.2.2.1, (hmsp hb hn.2.1 hn.2.2.1).2 hn⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, j, p, hm, hj, hjp, hc, by linarith [e]⟩)))

private lemma c17_T (n : ℕ) : Blind.T n = ∑ i ∈ range n, (i + 1) := by
  rw [Blind.T, Finset.sum_range_succ']
  simp

theorem c17_equiv : c17 ↔ Blind.c17 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n => (h1 n).trans (c17_T n).symm, ?_⟩
    rw [← h2]
    congr 1
    funext i
    rw [c17_T]
    exact (h1 (i + 1)).symm
  · rintro ⟨h1, h2⟩
    refine ⟨fun n => (h1 n).trans (c17_T n), ?_⟩
    rw [← h2]
    congr 1
    funext i
    exact h1 (i + 1)

private lemma c42_q0 {x y : ℕ} (hy : 0 < y) (h : (x : ℚ) / y = 0) : x = 0 := by
  have hy' : (y : ℚ) ≠ 0 := by positivity
  rcases div_eq_zero_iff.1 h with h | h
  · exact_mod_cast h
  · exact absurd h hy'

theorem c42_equiv : c42 ↔ Blind.c42 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun x p q hq hx hr => ?_, fun a b c d hb hd h => ?_⟩
    · have hp : 0 < p := by
        rcases Nat.eq_zero_or_pos p with e | e
        · have h0 := hr 0
          rw [e, mul_zero] at h0
          exact absurd h0 (Nat.mul_pos (hx _) hq).ne'
        · exact e
      obtain ⟨A, B⟩ := h2 p q x hp hq hx hr
      refine ⟨A 0, fun k hk => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have := B 0 j
      simp only [Nat.zero_add] at this
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show j + 1 - 1 = j by omega]
      exact this
    · rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        have hc : c = 0 := c42_q0 hd (by rw [← h]; simp)
        simp [hc]
      · rcases Nat.eq_zero_or_pos c with hc | hc
        · subst hc
          exact absurd (c42_q0 hb (by rw [h]; simp)) ha.ne'
        · exact h3 a b c d ha hb hc hd h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun p q t _ hq ht hr => ?_, fun a b c d _ hb _ hd h => h3 a b c d hb hd h⟩
    have hr' : ∀ i j, t (i + (j + 1)) * q = t (i + j) * p := fun i j => by
      rw [← Nat.add_assoc]; exact hr (i + j)
    refine ⟨fun i => ?_, fun i k => ?_⟩
    · have := (h2 (fun j => t (i + j)) p q hq (fun j => ht _) (hr' i)).1
      simpa only [Nat.add_zero] using this
    · have := (h2 (fun j => t (i + j)) p q hq (fun j => ht _) (hr' i)).2 (k + 1) (by omega)
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show k + 1 - 1 = k by omega] at this
      simpa only [Nat.add_zero, Nat.add_assoc] using this

end OldestOpen.Listed.r3u40
