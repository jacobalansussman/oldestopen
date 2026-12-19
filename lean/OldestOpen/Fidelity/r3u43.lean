import OldestOpen.Listed.r3u43a
import OldestOpen.Listed.r3u43b
import OldestOpen.Fidelity.r3u43Blind

/-!
# Unit r3u43: equivalence of the main and the blind statements

For each entry where both sides say the same thing, `<name>_equiv` turns one statement into the other.
Entries whose two statements differ in content have no theorem here (see the unit's fidelity report).
-/

namespace OldestOpen.Fidelity.r3u43

open OldestOpen.Euclid EuclideanGeometry Real
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2 area_tri affInd_iff mem_line_det inner2)
open OldestOpen.Euclid.BookI.Prop47to48Aux (dist_sq_coord angle_eq_pi_div_two_iff_coord)

theorem c11_equiv : OldestOpen.Listed.r3u43.c11 ↔ OldestOpen.Listed.r3u43.Blind.c11 := by
  constructor
  · intro h O P Q hP hQ hOP hOQ hne
    exact h P Q O hP hQ hne hOP hOQ
  · intro h P Q O hP hQ hne hOP hOQ
    exact h O P Q hP hQ hOP hOQ hne

theorem c16_equiv : OldestOpen.Listed.r3u43.c16 ↔ OldestOpen.Listed.r3u43.Blind.c16 := Iff.rfl

theorem c17_equiv : OldestOpen.Listed.r3u43.c17 ↔ OldestOpen.Listed.r3u43.Blind.c17 := by
  have pos : ∀ x : ℚ, ∀ q : ℚ, 0 < x → q * q = x → 0 < |q| ∧ |q| * |q| = x := by
    intro x q hx hq
    refine ⟨abs_pos.2 ?_, by rw [← abs_mul, hq, abs_of_pos hx]⟩
    rintro rfl; simp at hq; linarith
  constructor
  · rintro ⟨-, h⟩ n hn ⟨q, -, hq⟩
    exact h n hn ⟨q, hq⟩
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq⟩
      obtain ⟨hp, hq'⟩ := pos _ q (by norm_num) hq
      refine h 8 (by norm_num) ⟨|q|, hp, ?_⟩
      rw [hq']; push_cast; norm_num
    · rintro n hn ⟨q, hq⟩
      have hx : (0 : ℚ) < ((n : ℚ) + 1) / n := by
        have : (0 : ℚ) < n := by exact_mod_cast hn
        positivity
      obtain ⟨hp, hq'⟩ := pos _ q hx hq
      exact h n hn ⟨|q|, hp, hq'⟩

theorem c19_equiv : OldestOpen.Listed.r3u43.c19 ↔ OldestOpen.Listed.r3u43.Blind.c19 := by
  have e : ((3 / 2 : ℚ) / (4 / 3) = 9 / 8) ↔ ((4 / 3 : ℚ) * (9 / 8) = 3 / 2) := by
    rw [div_eq_iff (by norm_num : (4 / 3 : ℚ) ≠ 0), mul_comm, eq_comm]
  unfold OldestOpen.Listed.r3u43.c19 OldestOpen.Listed.r3u43.Blind.c19
  rw [e]

theorem c20_equiv : OldestOpen.Listed.r3u43.c20 ↔ OldestOpen.Listed.r3u43.Blind.c20 := by
  unfold OldestOpen.Listed.r3u43.c20 OldestOpen.Listed.r3u43.Blind.c20
  rw [eq_comm (a := (4 / 3 : ℚ))]

/-- The blind resolution step is Adrastus' step of the main file. -/
lemma resolveStep_eq (t : ℕ × ℕ × ℕ) :
    OldestOpen.Listed.r3u43.Blind.resolveStep t = OldestOpen.Listed.r3u43.Ha.resolve t := by
  obtain ⟨x, y, z⟩ := t
  simp only [OldestOpen.Listed.r3u43.Blind.resolveStep, OldestOpen.Listed.r3u43.Blind.asc,
    OldestOpen.Listed.r3u43.Ha.resolve]
  by_cases h : x ≤ z
  · simp [h]
  · have h' : z ≤ x := by omega
    simp [h, min_eq_right h', max_eq_left h']

theorem c25_equiv : OldestOpen.Listed.r3u43.c25 ↔ OldestOpen.Listed.r3u43.Blind.c25 := by
  have hfun : OldestOpen.Listed.r3u43.Blind.resolveStep = OldestOpen.Listed.r3u43.Ha.resolve :=
    funext resolveStep_eq
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x y z hx hxy hyz hp
      obtain ⟨-, p2, p3, pr, -⟩ := (h x y z hx (by omega) (by omega) hp).1 (by omega)
      have hr : OldestOpen.Listed.r3u43.Ha.resolve (x, y, z) = (x, y - x, z - x - 2 * (y - x)) := by
        simp [OldestOpen.Listed.r3u43.Ha.resolve, min_eq_left (by omega : x ≤ z),
          max_eq_right (by omega : x ≤ z)]
      rw [hr] at p2 p3 pr
      have p2' : 0 < y - x := p2
      have p3' : 0 < z - x - 2 * (y - x) := p3
      exact ⟨p2', p3', pr, by omega, by omega⟩
    · intro a b c ha hb hc hp
      rw [hfun]
      let T : ℕ → ℕ × ℕ × ℕ := fun k => OldestOpen.Listed.r3u43.Ha.resolve^[k] (a, b, c)
      have hex : ∃ n, (T n).1 = (T n).2.1 ∧ (T n).2.1 = (T n).2.2 := (h a b c ha hb hc hp).2
      classical
      let n₀ := Nat.find hex
      have inv : ∀ k, k ≤ n₀ → 0 < (T k).1 ∧ 0 < (T k).2.1 ∧ 0 < (T k).2.2 ∧
          (T k).1 * (T k).2.2 = (T k).2.1 * (T k).2.1 := by
        intro k
        induction k with
        | zero => intro _; exact ⟨ha, hb, hc, hp⟩
        | succ k ih =>
          intro hk
          obtain ⟨q1, q2, q3, qp⟩ := ih (by omega)
          have hne : ¬ ((T k).1 = (T k).2.1 ∧ (T k).2.1 = (T k).2.2) := Nat.find_min hex (by omega)
          have hac : (T k).1 ≠ (T k).2.2 := by
            intro he
            apply hne
            rw [← he] at qp
            have : (T k).2.1 = (T k).1 := Nat.mul_self_inj.mp qp.symm
            exact ⟨this.symm, by rw [this, he]⟩
          obtain ⟨r1, r2, r3, rp, -⟩ := (h _ _ _ q1 q2 q3 qp).1 hac
          have hT : T (k + 1) = OldestOpen.Listed.r3u43.Ha.resolve ((T k).1, (T k).2.1, (T k).2.2) := by
            show OldestOpen.Listed.r3u43.Ha.resolve^[k + 1] (a, b, c) = _
            rw [Function.iterate_succ_apply']
          rw [hT]
          exact ⟨r1, r2, r3, rp⟩
      exact ⟨n₀, (inv n₀ le_rfl).1, Nat.find_spec hex⟩
  · intro h a b c ha hb hc hp
    refine ⟨?_, ?_⟩
    · intro hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨h1, h2, -⟩ := OldestOpen.Listed.r3u43.Ha.core a b c ha hlt hp
        obtain ⟨p2, p3, pr, e1, e2⟩ := h.1 a b c ha h1 h2 hp
        have hr : OldestOpen.Listed.r3u43.Ha.resolve (a, b, c) = (a, b - a, c - a - 2 * (b - a)) := by
          simp [OldestOpen.Listed.r3u43.Ha.resolve, min_eq_left hlt.le, max_eq_right hlt.le]
        rw [hr]
        refine ⟨ha, p2, p3, pr, ?_⟩
        show (a, a + (b - a), a + 2 * (b - a) + (c - a - 2 * (b - a))) = (min a c, b, max a c)
        rw [min_eq_left hlt.le, max_eq_right hlt.le, e1, e2]
      · have hp' : c * a = b * b := by rw [mul_comm]; exact hp
        obtain ⟨h1, h2, -⟩ := OldestOpen.Listed.r3u43.Ha.core c b a hc hlt hp'
        obtain ⟨p2, p3, pr, e1, e2⟩ := h.1 c b a hc h1 h2 hp'
        have hr : OldestOpen.Listed.r3u43.Ha.resolve (a, b, c) = (c, b - c, a - c - 2 * (b - c)) := by
          simp [OldestOpen.Listed.r3u43.Ha.resolve, min_eq_right hlt.le, max_eq_left hlt.le]
        rw [hr]
        refine ⟨hc, p2, p3, pr, ?_⟩
        show (c, c + (b - c), c + 2 * (b - c) + (a - c - 2 * (b - c))) = (min a c, b, max a c)
        rw [min_eq_right hlt.le, max_eq_left hlt.le, e1, e2]
    · obtain ⟨n, -, hn⟩ := h.2 a b c ha hb hc hp
      rw [hfun] at hn
      exact ⟨n, hn⟩

/-! ## Jiuzhang suanshu -/

/-- Three right angles at `P`, `Q`, `S` of `PQRS` put `R` at `Q + S - P`. -/
lemma fourth_vertex {P Q R S : Pt} (hPQ : P ≠ Q) (hPS : P ≠ S) (hSPQ : ∠ S P Q = π / 2)
    (hPQR : ∠ P Q R = π / 2) (hRSP : ∠ R S P = π / 2) : R = Q + S - P := by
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
  ext i; fin_cases i <;> simp <;> linarith

/-- A blind rectangle has the four right angles of the main one. -/
lemma rect_angles {A B C D : Pt} (h : OldestOpen.Listed.r3u43.Blind.IsRect A B C D) :
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2 := by
  obtain ⟨-, -, hA, hC⟩ := h
  have hA' := (angle_eq_pi_div_two_iff_coord _ _ _).1 hA
  have c0 : C 0 = B 0 + D 0 - A 0 := by rw [hC]; simp
  have c1 : C 1 = B 1 + D 1 - A 1 := by rw [hC]; simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [angle_eq_pi_div_two_iff_coord]
  · linear_combination hA'
  · rw [c0, c1]; linear_combination (-1 : ℝ) * hA'
  · rw [c0, c1]; linear_combination hA'
  · rw [c0, c1]; linear_combination (-1 : ℝ) * hA'

theorem c38_equiv : OldestOpen.Listed.r3u43.c38 ↔ OldestOpen.Listed.r3u43.Blind.c38 := by
  constructor
  · intro h A B C D hR
    obtain ⟨a1, a2, a3, a4⟩ := rect_angles hR
    exact h A B C D hR.1 hR.2.1 a1 a2 a3 a4
  · intro h P Q R S hPQ hPS hP hQ _ hS
    exact h P Q R S ⟨hPQ, hPS, by rw [angle_comm]; exact hP, fourth_vertex hPQ hPS hP hQ hS⟩

theorem c39_equiv : OldestOpen.Listed.r3u43.c39 ↔ OldestOpen.Listed.r3u43.Blind.c39 := by
  constructor
  · intro h A B C D w l hR hw hl
    obtain ⟨a1, a2, a3, a4⟩ := rect_angles hR
    have dw := dist_pos.2 hR.1
    have dl := dist_pos.2 hR.2.1
    exact h A B C D hR.1 hR.2.1 a1 a2 a3 a4 w l (by linarith) (by linarith) hw hl
  · intro h P Q R S hPQ hPS hP hQ _ hS a b _ _ ha hb
    exact h P Q R S a b ⟨hPQ, hPS, by rw [angle_comm]; exact hP, fourth_vertex hPQ hPS hP hQ hS⟩ ha hb

/-- The distance from `A` to the line `BC` is the distance to the foot `H` of the perpendicular. -/
lemma infDist_foot {A B C H : Pt} (hBC : B ≠ C) (hH : H ∈ line[ℝ, B, C])
    (hp : inner ℝ (A - H) (C - B) = 0) :
    Metric.infDist A (line[ℝ, B, C] : Set Pt) = dist A H := by
  refine le_antisymm (Metric.infDist_le_dist_of_mem hH) ((Metric.le_infDist ⟨H, hH⟩).2 ?_)
  intro Y hY
  have hY' : Y ∈ line[ℝ, B, C] := hY
  rw [mem_line_det hBC] at hH hY'
  rw [inner2] at hp
  simp only [det2, PiLp.sub_apply] at hH hY' hp
  have hu : 0 < (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 := by
    have h := dist_pos.2 hBC.symm; have := dist_sq_coord C B; nlinarith
  have hperp : ((A 0 - H 0) * (Y 0 - H 0) + (A 1 - H 1) * (Y 1 - H 1)) *
      ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) = 0 := by
    linear_combination ((Y 0 - H 0) * (C 0 - B 0) + (Y 1 - H 1) * (C 1 - B 1)) * hp +
      ((C 0 - B 0) * (A 1 - H 1) - (C 1 - B 1) * (A 0 - H 0)) * (hY' - hH)
  have hv := (mul_eq_zero.1 hperp).resolve_right hu.ne'
  have hsq : dist A H ^ 2 ≤ dist A Y ^ 2 := by
    rw [dist_sq_coord, dist_sq_coord]
    nlinarith [sq_nonneg (Y 0 - H 0), sq_nonneg (Y 1 - H 1)]
  nlinarith [dist_nonneg (x := A) (y := H), dist_nonneg (x := A) (y := Y)]

/-- The foot of the perpendicular from `A` to the line `BC` exists. -/
lemma foot_exists (A B C : Pt) (hBC : B ≠ C) :
    ∃ H : Pt, H ∈ line[ℝ, B, C] ∧ inner ℝ (A - H) (C - B) = 0 := by
  have hu : 0 < (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 := by
    have h := dist_pos.2 hBC.symm; have := dist_sq_coord C B; nlinarith
  set t : ℝ := ((A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1)) /
    ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) with ht
  refine ⟨B + t • (C - B), ?_, ?_⟩
  · rw [mem_line_det hBC]; simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  · rw [inner2]; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hu' := hu.ne'
    rw [ht]; field_simp; ring

theorem c48_equiv : OldestOpen.Listed.r3u43.c48 ↔ OldestOpen.Listed.r3u43.Blind.c48 := by
  have neBC : ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → B ≠ C := by
    intro A B C hT h; subst h
    apply affInd_iff.1 hT; simp only [det2, PiLp.sub_apply]; ring
  constructor
  · intro h A B C hT
    obtain ⟨H, hH, hp⟩ := foot_exists A B C (neBC A B C hT)
    rw [infDist_foot (neBC A B C hT) hH hp]
    exact h A B C H hT hH hp
  · intro h A B C H hT hH hp
    rw [← infDist_foot (neBC A B C hT) hH hp]
    exact h A B C hT

theorem c03_equiv : OldestOpen.Listed.r3u43.c03 ↔ OldestOpen.Listed.r3u43.Blind.c03 := Iff.rfl

theorem c04_equiv : OldestOpen.Listed.r3u43.c04 ↔ OldestOpen.Listed.r3u43.Blind.c04 := Iff.rfl

theorem c05_equiv : OldestOpen.Listed.r3u43.c05 ↔ OldestOpen.Listed.r3u43.Blind.c05 := Iff.rfl

theorem c10_equiv : OldestOpen.Listed.r3u43.c10 ↔ OldestOpen.Listed.r3u43.Blind.c10 := by
  have e : ∀ d r : ℝ, (d - r) + ((d + r) - (d - r)) / 2 = ((d + r) + (d - r)) / 2 := by intros; ring
  constructor
  · intro h
    refine ⟨fun M a r hM hr hra => ?_, fun K R hK hKR => ?_⟩
    · obtain ⟨g1, l1, -, -, m1, -, n1, -⟩ := h a r M (r : ℂ) hr hra hM (by simp [abs_of_pos hr])
      exact ⟨g1, l1, n1, fun P hP => (m1 P hP).trans (e a r)⟩
    · obtain ⟨-, -, g2, l2, -, m2, -, n2⟩ := h R ‖K‖ (R : ℂ) K hK hKR
        (by simp [abs_of_pos (hK.trans hKR)]) rfl
      exact ⟨g2, l2, n2, fun P hP => (m2 P hP).trans (e R ‖K‖)⟩
  · rintro ⟨b1, b2⟩ d r m k hr hrd hm hk
    obtain ⟨g1, l1, n1, m1⟩ := b1 m d r hm hr hrd
    obtain ⟨g2, l2, n2, m2⟩ := b2 k d (by rw [hk]; exact hr) (by rw [hk]; exact hrd)
    rw [hk] at g2 l2 m2
    exact ⟨g1, l1, g2, l2, fun z hz => (m1 z hz).trans (e d r).symm,
      fun z hz => (m2 z hz).trans (e d r).symm, n1, n2⟩

theorem c18_equiv : OldestOpen.Listed.r3u43.c18 ↔ OldestOpen.Listed.r3u43.Blind.c18 := Iff.rfl

theorem c22_equiv : OldestOpen.Listed.r3u43.c22 ↔ OldestOpen.Listed.r3u43.Blind.c22 := Iff.rfl

private theorem blind_eqNum_eq (a b : ℕ) : OldestOpen.Listed.r3u43.Blind.eqNum a b = Nat.gcd a b := by
  unfold OldestOpen.Listed.r3u43.Blind.eqNum
  split_ifs with h1 h2 h3
  · rcases h1 with rfl | rfl <;> simp
  · subst h2; simp
  · rw [blind_eqNum_eq a (b - a)]
    have := Nat.gcd_add_self_right a (b - a)
    rw [Nat.sub_add_cancel h3.le] at this
    exact this.symm
  · rw [blind_eqNum_eq (a - b) b, Nat.gcd_comm (a - b) b, Nat.gcd_comm a b]
    have := Nat.gcd_add_self_right b (a - b)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this.symm
termination_by a + b
decreasing_by all_goals omega

theorem c40_equiv : OldestOpen.Listed.r3u43.c40 ↔ OldestOpen.Listed.r3u43.Blind.c40 := by
  unfold OldestOpen.Listed.r3u43.c40 OldestOpen.Listed.r3u43.Blind.c40
  simp only [OldestOpen.Listed.r3u43.Hb.eqNum_eq, blind_eqNum_eq]

end OldestOpen.Fidelity.r3u43
