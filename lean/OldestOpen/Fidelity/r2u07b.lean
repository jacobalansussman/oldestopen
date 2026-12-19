import OldestOpen.Listed.r2u07b
import OldestOpen.Fidelity.r2u07Blind

/-!
# Fidelity check, unit r2u07, half b (Euclid VII.35 - VIII.19)

Kept apart from `OldestOpen.Fidelity.r2u07` because `OldestOpen.Listed.r2u07a` and
`OldestOpen.Listed.r2u07b` both declare `OldestOpen.Listed.r2u07.SameRatiosB`.

The main side indexes numbers by `ℕ → ℕ` with cross-multiplied ratios; the blind side by
`Fin (n+1) → ℕ` with rational quotients. The helpers below carry one form to the other.
No equivalence for c31, c32, c34 (the blind side also covers one or two numbers "in continued
proportion"; the main side, like Elements V def. 8, starts at three). For c44 the one- and
two-number cases are vacuous on the blind side, so the two statements convert.
-/

namespace OldestOpen.Fidelity.r2u07

open OldestOpen.Listed.r2u07

private lemma q_iff' {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (a : ℚ) / b = c / d ↔ a * d = b * c := by
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hb.ne') (Nat.cast_ne_zero.mpr hd.ne')]
  norm_cast
  rw [Nat.mul_comm c b]

private lemma ne0 {a : ℕ} (ha : 0 < a) : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'

/-- A `Fin n`-indexed family extended to all of `ℕ` by `1`. -/
private def ext' {n : ℕ} (f : Fin n → ℕ) : ℕ → ℕ := fun k => if h : k < n then f ⟨k, h⟩ else 1

private lemma ext_lt' {n : ℕ} (f : Fin n → ℕ) {k : ℕ} (hk : k < n) : ext' f k = f ⟨k, hk⟩ :=
  dif_pos hk

/-- Equal successive ratios, in quotient form and in cross-multiplied form. -/
private lemma cp_iff (A : ℕ → ℕ) (n : ℕ) (hp : ∀ i ≤ n, 0 < A i) :
    (∀ i j, i < n → j < n → (A i : ℚ) / A (i + 1) = A j / A (j + 1)) ↔
      ∀ i, i + 2 ≤ n → A i * A (i + 2) = A (i + 1) * A (i + 1) := by
  constructor
  · intro h i hi
    have := h i (i + 1) (by omega) (by omega)
    rw [q_iff' (hp (i + 1) (by omega)) (hp (i + 1 + 1) (by omega))] at this
    exact this
  · intro h
    have key : ∀ i, i < n → (A i : ℚ) / A (i + 1) = A 0 / A 1 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [← ih (by omega), q_iff' (hp (k + 1 + 1) (by omega)) (hp (k + 1) (by omega))]
        exact (h k (by omega)).symm.trans (Nat.mul_comm _ _)
    intro i j hi hj
    rw [key i hi, key j hj]

private lemma cont_iff {N : ℕ} {f : Fin (N + 1) → ℕ} {A : ℕ → ℕ}
    (hA : ∀ k (hk : k < N + 1), A k = f ⟨k, hk⟩) (hp : Blind.Pos f) :
    Blind.ContProp f ↔ ∀ i, i + 2 ≤ N → A i * A (i + 2) = A (i + 1) * A (i + 1) := by
  rw [← cp_iff A N (fun i hi => by rw [hA i (by omega)]; exact hp _)]
  constructor
  · intro hc i j hi hj
    rw [hA i (by omega), hA (i + 1) (by omega), hA j (by omega), hA (j + 1) (by omega)]
    exact hc ⟨i, hi⟩ ⟨j, hj⟩
  · intro hc i j
    have := hc i j i.isLt j.isLt
    rw [hA (i : ℕ) (by have := i.isLt; omega), hA ((i : ℕ) + 1) (by have := i.isLt; omega),
      hA (j : ℕ) (by have := j.isLt; omega), hA ((j : ℕ) + 1) (by have := j.isLt; omega)] at this
    exact this

/-- Same successive ratios (cross-multiplied) versus same ratios of all pairs (quotients). -/
private lemma sr_chain (A B : ℕ → ℕ) (n : ℕ) (hA : ∀ i ≤ n, 0 < A i) (hB : ∀ i ≤ n, 0 < B i) :
    OldestOpen.Listed.r2u07.SameRatiosB A B n ↔
      ∀ i j, i ≤ n → j ≤ n → (A i : ℚ) / A j = B i / B j := by
  constructor
  · intro h
    have hA0 := ne0 (hA 0 (by omega))
    have key : ∀ i, i ≤ n → (B i : ℚ) = (B 0 / A 0) * A i := by
      intro i
      induction i with
      | zero => intro _; rw [div_mul_cancel₀ _ hA0]
      | succ k ih =>
        intro hk
        have e := ih (by omega)
        have h1 : (A k : ℚ) * B (k + 1) = A (k + 1) * B k := by exact_mod_cast h k (by omega)
        apply mul_left_cancel₀ (ne0 (hA k (by omega)))
        rw [h1, e]; ring
    intro i j hi hj
    have hc : (B 0 : ℚ) / A 0 ≠ 0 := div_ne_zero (ne0 (hB 0 (by omega))) hA0
    rw [key i hi, key j hj, mul_div_mul_left _ _ hc]
  · intro h i hi
    have := h i (i + 1) (by omega) (by omega)
    rw [div_eq_div_iff (ne0 (hA (i + 1) (by omega))) (ne0 (hB (i + 1) (by omega)))] at this
    have : A i * B (i + 1) = B i * A (i + 1) := by exact_mod_cast this
    rw [this, Nat.mul_comm]

private lemma least_iff {N : ℕ} {f : Fin (N + 1) → ℕ} {A : ℕ → ℕ}
    (hA : ∀ k (hk : k < N + 1), A k = f ⟨k, hk⟩) (hp : Blind.Pos f) :
    LeastCP A N ↔ ∀ g : Fin (N + 1) → ℕ, Blind.Pos g → Blind.SameRatios f g → ∀ i, f i ≤ g i := by
  have hApos : ∀ i ≤ N, 0 < A i := fun i hi => by rw [hA i (by omega)]; exact hp _
  constructor
  · intro hL g hg hs i
    have hgpos : ∀ i ≤ N, 0 < ext' g i := fun k hk => by
      rw [ext_lt' g (by omega : k < N + 1)]; exact hg _
    have := hL (ext' g) hgpos ((sr_chain A (ext' g) N hApos hgpos).2 (fun k l hk hl => by
      rw [hA k (by omega), hA l (by omega), ext_lt' g (by omega : k < N + 1),
        ext_lt' g (by omega : l < N + 1)]
      exact hs ⟨k, by omega⟩ ⟨l, by omega⟩)) i (Nat.lt_succ_iff.mp i.isLt)
    rw [hA i i.isLt, ext_lt' g i.isLt] at this
    exact this
  · intro hL B hB hs i hi
    have hBpos : Blind.Pos (fun j : Fin (N + 1) => B j) :=
      fun j => hB j (Nat.lt_succ_iff.mp j.isLt)
    have := hL (fun j => B j) hBpos (fun j l => by
      have := (sr_chain A B N hApos hB).1 hs j l (Nat.lt_succ_iff.mp j.isLt)
        (Nat.lt_succ_iff.mp l.isLt)
      rw [hA (j : ℕ) j.isLt, hA (l : ℕ) l.isLt] at this
      exact this) ⟨i, by omega⟩
    rw [hA i (by omega)]
    exact this

private lemma between_iff (k x y : ℕ) :
    Between k x y ↔ ∃ g : Fin (k + 2) → ℕ, Blind.Pos g ∧ Blind.ContProp g ∧ g 0 = x ∧
      g (Fin.last (k + 1)) = y := by
  constructor
  · rintro ⟨s, ⟨hp, hc⟩, h0, h1⟩
    have hpos : Blind.Pos (fun i : Fin (k + 2) => s i) :=
      fun i => hp i (Nat.lt_succ_iff.mp i.isLt)
    refine ⟨fun i => s i, hpos, (cont_iff (fun _ _ => rfl) hpos).2 hc, ?_, h1⟩
    simp only [Fin.val_zero]; exact h0
  · rintro ⟨g, hp, hc, h0, h1⟩
    have hA : ∀ j (hj : j < k + 1 + 1), ext' g j = g ⟨j, hj⟩ := fun j hj => ext_lt' g hj
    refine ⟨ext' g, ⟨fun i hi => by rw [hA i (by omega)]; exact hp _,
      (cont_iff hA hp).1 hc⟩, ?_, ?_⟩
    · rw [hA 0 (by omega)]; exact h0
    · rw [hA (k + 1) (by omega)]; exact h1

private lemma between1_iff {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    Between 1 X Y ↔ ∃ m : ℕ, 0 < m ∧ (X : ℚ) / m = m / Y := by
  constructor
  · rintro ⟨s, ⟨hp, hc⟩, h0, h2⟩
    refine ⟨s 1, hp 1 (by norm_num), ?_⟩
    rw [q_iff' (hp 1 (by norm_num)) hY, ← h0, ← h2]
    exact hc 0 (by norm_num)
  · rintro ⟨m, hm, hq⟩
    rw [q_iff' hm hY] at hq
    refine ⟨fun i => if i = 0 then X else if i = 1 then m else Y, ⟨?_, ?_⟩, by simp, by simp⟩
    · intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [hX, hm, hY]
    · intro i hi
      obtain rfl : i = 0 := by omega
      simpa using hq

private lemma between2_iff {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    Between 2 X Y ↔ ∃ m₁ m₂ : ℕ, 0 < m₁ ∧ 0 < m₂ ∧ (X : ℚ) / m₁ = m₁ / m₂ ∧
      (m₁ : ℚ) / m₂ = m₂ / Y := by
  constructor
  · rintro ⟨s, ⟨hp, hc⟩, h0, h3⟩
    refine ⟨s 1, s 2, hp 1 (by norm_num), hp 2 (by norm_num), ?_, ?_⟩
    · rw [q_iff' (hp 1 (by norm_num)) (hp 2 (by norm_num)), ← h0]
      exact hc 0 (by norm_num)
    · rw [q_iff' (hp 2 (by norm_num)) hY, ← h3]
      exact hc 1 (by norm_num)
  · rintro ⟨m₁, m₂, h1, h2, hq1, hq2⟩
    rw [q_iff' h1 h2] at hq1
    rw [q_iff' h2 hY] at hq2
    refine ⟨fun i => if i = 0 then X else if i = 1 then m₁ else if i = 2 then m₂ else Y,
      ⟨?_, ?_⟩, by simp, by simp⟩
    · intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp [hX, h1, h2, hY]
    · intro i hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simpa using hq1
      · simpa using hq2

private lemma isLeast_lcm {a b m : ℕ} :
    IsLeast {k | 0 < k ∧ a ∣ k ∧ b ∣ k} m ↔ Blind.IsLCM a b m :=
  ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, fun _ hk ha hb => h4 ⟨hk, ha, hb⟩⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, fun k ⟨hk, ha, hb⟩ => h4 k hk ha hb⟩⟩

theorem c26_equiv : OldestOpen.Listed.r2u07.c26 ↔ OldestOpen.Listed.r2u07.Blind.c26 :=
  ⟨fun H a b m k ha hb hk h1 h2 hl => H a b k m ha hb hk h1 h2 (isLeast_lcm.2 hl),
    fun H a b n m ha hb hn h1 h2 hl => H a b m n ha hb hn h1 h2 (isLeast_lcm.1 hl)⟩

theorem c27_equiv : OldestOpen.Listed.r2u07.c27 ↔ OldestOpen.Listed.r2u07.Blind.c27 := by
  constructor
  · intro H a b c ha hb hc
    obtain ⟨m, ⟨h0, h1, h2, h3⟩, h4⟩ := H a b c ha hb hc
    exact ⟨m, h0, h1, h2, h3, fun k hk ha' hb' hc' => h4 ⟨hk, ha', hb', hc'⟩⟩
  · intro H a b c ha hb hc
    obtain ⟨m, h0, h1, h2, h3, h4⟩ := H a b c ha hb hc
    exact ⟨m, ⟨h0, h1, h2, h3⟩, fun k ⟨hk, ha', hb', hc'⟩ => h4 k hk ha' hb' hc'⟩

theorem c28_equiv : OldestOpen.Listed.r2u07.c28 ↔ OldestOpen.Listed.r2u07.Blind.c28 := Iff.rfl

theorem c29_equiv : OldestOpen.Listed.r2u07.c29 ↔ OldestOpen.Listed.r2u07.Blind.c29 :=
  ⟨fun H a b c ha hb hc h => H a b ha hb ⟨c, hc, h⟩,
    fun H n m hn hm ⟨x, hx, h⟩ => H n m x hn hm hx h⟩

theorem c30_equiv : OldestOpen.Listed.r2u07.c30 ↔ OldestOpen.Listed.r2u07.Blind.c30 := by
  constructor
  · intro H n b hb
    obtain ⟨m, ⟨hm, hpart⟩, hlow⟩ := H (Finset.univ.image b) (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hb i)
    refine ⟨m, hm, fun i => hpart (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i)),
      fun k hk hk' => hlow ⟨hk, fun x hx => ?_⟩⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hk' i
  · intro H s hs
    obtain ⟨m, hm, hpart, hlow⟩ := H s.card (fun i => (s.equivFin.symm i : ℕ))
      (fun i => hs _ (s.equivFin.symm i).2)
    refine ⟨m, ⟨hm, fun x hx => ?_⟩, fun k ⟨hk, hk'⟩ =>
      hlow k hk (fun i => hk' _ (s.equivFin.symm i).2)⟩
    have := hpart (s.equivFin ⟨x, hx⟩)
    rwa [Equiv.symm_apply_apply] at this

theorem c33_equiv : OldestOpen.Listed.r2u07.c33 ↔ OldestOpen.Listed.r2u07.Blind.c33 := by
  constructor
  · rintro ⟨H2, H3⟩
    refine ⟨fun f hc ⟨hp, hl⟩ => ?_, fun f hc ⟨hp, hl⟩ => ?_⟩
    · have hA : ∀ k (hk : k < 2 + 1), ext' f k = f ⟨k, hk⟩ := fun k hk => ext_lt' f hk
      obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := H2 (ext' f)
        ⟨fun k hk => by rw [hA k (by omega)]; exact hp _, (cont_iff hA hp).1 hc⟩
        ((least_iff hA hp).2 hl)
      rw [hA 0 (by omega)] at hr
      rw [hA 2 (by omega)] at hs
      exact ⟨⟨r, by rw [← sq]; exact hr⟩, ⟨s, by rw [← sq]; exact hs⟩⟩
    · have hA : ∀ k (hk : k < 3 + 1), ext' f k = f ⟨k, hk⟩ := fun k hk => ext_lt' f hk
      obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := H3 (ext' f)
        ⟨fun k hk => by rw [hA k (by omega)]; exact hp _, (cont_iff hA hp).1 hc⟩
        ((least_iff hA hp).2 hl)
      rw [hA 0 (by omega)] at hr
      rw [hA 3 (by omega)] at hs
      exact ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
  · rintro ⟨H2, H3⟩
    refine ⟨fun a hcp hl => ?_, fun a hcp hl => ?_⟩
    · have hp : Blind.Pos (fun i : Fin (2 + 1) => a i) :=
        fun i => hcp.1 i (Nat.lt_succ_iff.mp i.isLt)
      have hA : ∀ k (hk : k < 2 + 1), a k = (fun i : Fin (2 + 1) => a i) ⟨k, hk⟩ :=
        fun _ _ => rfl
      obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := H2 _ ((cont_iff hA hp).2 hcp.2) ⟨hp, (least_iff hA hp).1 hl⟩
      exact ⟨⟨r, by rw [sq]; exact hr⟩, ⟨s, by rw [sq]; exact hs⟩⟩
    · have hp : Blind.Pos (fun i : Fin (3 + 1) => a i) :=
        fun i => hcp.1 i (Nat.lt_succ_iff.mp i.isLt)
      have hA : ∀ k (hk : k < 3 + 1), a k = (fun i : Fin (3 + 1) => a i) ⟨k, hk⟩ :=
        fun _ _ => rfl
      obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := H3 _ ((cont_iff hA hp).2 hcp.2) ⟨hp, (least_iff hA hp).1 hl⟩
      exact ⟨⟨r, hr⟩, ⟨s, hs⟩⟩

theorem c35_equiv : OldestOpen.Listed.r2u07.c35 ↔ OldestOpen.Listed.r2u07.Blind.c35 := by
  constructor
  · intro H n a b ha hb hcop
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun _ => 1, fun _ => Nat.one_pos, fun i => i.elim0, fun g hg _ j => hg j⟩
    obtain ⟨A, hApos, hArat, hAmin⟩ := H n (ext' a) (ext' b) hn (fun i hi => by
      rw [ext_lt' a hi, ext_lt' b hi]; exact ⟨ha _, hb _, hcop _⟩)
    refine ⟨fun i => A i, fun i => hApos i (Nat.lt_succ_iff.mp i.isLt), fun i => ?_,
      fun g hg hgr j => ?_⟩
    · have e1 := hArat i i.isLt
      rw [ext_lt' a i.isLt, ext_lt' b i.isLt] at e1
      show (A i : ℚ) / A (i + 1) = a i / b i
      rw [div_eq_div_iff (ne0 (hApos _ (by have := i.isLt; omega))) (ne0 (hb i))]
      exact_mod_cast e1.trans (Nat.mul_comm _ _)
    · have hgpos : ∀ k ≤ n, 0 < ext' g k := fun k hk => by
        rw [ext_lt' g (by omega : k < n + 1)]; exact hg _
      have := hAmin (ext' g) hgpos (fun k hk => by
        rw [ext_lt' g (by omega : k < n + 1), ext_lt' g (by omega : k + 1 < n + 1),
          ext_lt' a hk, ext_lt' b hk]
        have := hgr ⟨k, hk⟩
        rw [div_eq_div_iff (ne0 (hg _)) (ne0 (hb _))] at this
        exact_mod_cast this.trans (mul_comm _ _)) j (Nat.lt_succ_iff.mp j.isLt)
      rw [ext_lt' g j.isLt] at this
      exact this
  · intro H n P Q hn hPQ
    obtain ⟨f, hf, hfr, hfl⟩ := H n (fun i => P i) (fun i => Q i)
      (fun i => (hPQ i i.isLt).1) (fun i => (hPQ i i.isLt).2.1) (fun i => (hPQ i i.isLt).2.2)
    refine ⟨ext' f, fun i hi => by rw [ext_lt' f (by omega : i < n + 1)]; exact hf _,
      fun i hi => ?_, fun B hB hBr i hi => ?_⟩
    · rw [ext_lt' f (by omega : i < n + 1), ext_lt' f (by omega : i + 1 < n + 1)]
      have := hfr ⟨i, hi⟩
      rw [div_eq_div_iff (ne0 (hf _)) (ne0 (hPQ i hi).2.1)] at this
      exact_mod_cast this.trans (mul_comm _ _)
    · have := hfl (fun j => B j) (fun j => hB j (Nat.lt_succ_iff.mp j.isLt)) (fun j => by
        show (B j : ℚ) / B (j + 1) = P j / Q j
        rw [div_eq_div_iff (ne0 (hB _ (by have := j.isLt; omega)))
          (ne0 (hPQ j j.isLt).2.1)]
        exact_mod_cast (hBr j j.isLt).trans (Nat.mul_comm _ _)) ⟨i, by omega⟩
      rw [ext_lt' f (by omega : i < n + 1)]
      exact this

theorem c36_equiv : OldestOpen.Listed.r2u07.c36 ↔ OldestOpen.Listed.r2u07.Blind.c36 := by
  constructor
  · intro H c d e f hc hd he hf
    have h := H c d e f hc hd he hf
    unfold Compound at h
    rw [div_mul_div_comm, div_eq_div_iff (ne0 (Nat.mul_pos he hf))
      (mul_ne_zero (ne0 he) (ne0 hf))]
    have h' : ((c * d * (e * f) : ℕ) : ℚ) = ((e * f * (c * d)) : ℕ) := by exact_mod_cast h
    push_cast at h' ⊢
    linear_combination h'
  · intro H a b c d ha hb hc hd
    have h := H a b c d ha hb hc hd
    rw [div_mul_div_comm, div_eq_div_iff (ne0 (Nat.mul_pos hc hd))
      (mul_ne_zero (ne0 hc) (ne0 hd))] at h
    unfold Compound
    have h' : ((a * b * (c * d) : ℕ) : ℚ) = ((c * d * (a * b)) : ℕ) := by
      push_cast at h ⊢; linear_combination h
    exact_mod_cast h'

theorem c37_equiv : OldestOpen.Listed.r2u07.c37 ↔ OldestOpen.Listed.r2u07.Blind.c37 := by
  constructor
  · intro H n f hf hc h01 i j hij
    rcases n with _ | n
    · rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩ <;>
        simp only [Fin.mk_lt_mk] at hij <;> first | omega | exact h01
    · have hA : ∀ k (hk : k < n + 2 + 1), ext' f k = f ⟨k, hk⟩ := fun k hk => ext_lt' f hk
      have := H (n + 2) (ext' f) (by omega)
        ⟨fun k hk => by rw [hA k (by omega)]; exact hf _, (cont_iff hA hf).1 hc⟩
        (by rw [hA 0 (by omega), hA 1 (by omega)]; exact h01) i j hij
        (Nat.lt_succ_iff.mp j.isLt)
      rw [hA i i.isLt, hA j j.isLt] at this
      exact this
  · intro H n a hn hcp h01 i j hij hj
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hp : Blind.Pos (fun i : Fin (m + 1 + 1) => a i) :=
      fun i => hcp.1 i (Nat.lt_succ_iff.mp i.isLt)
    have hA : ∀ k (hk : k < m + 1 + 1), a k = (fun i : Fin (m + 1 + 1) => a i) ⟨k, hk⟩ :=
      fun _ _ => rfl
    exact H m (fun i => a i) hp ((cont_iff hA hp).2 hcp.2) (by simpa using h01)
      ⟨i, by omega⟩ ⟨j, by omega⟩ (Fin.mk_lt_mk.2 hij)

theorem c38_equiv : OldestOpen.Listed.r2u07.c38 ↔ OldestOpen.Listed.r2u07.Blind.c38 := by
  constructor
  · intro H n f hf hc h0l
    rcases n with _ | n
    · exact h0l
    · have hA : ∀ k (hk : k < n + 2 + 1), ext' f k = f ⟨k, hk⟩ := fun k hk => ext_lt' f hk
      have := H (n + 2) (ext' f) (by omega)
        ⟨fun k hk => by rw [hA k (by omega)]; exact hf _, (cont_iff hA hf).1 hc⟩
        (by rw [hA 0 (by omega), hA (n + 2) (by omega)]; exact h0l)
      rw [hA 0 (by omega), hA 1 (by omega)] at this
      exact this
  · intro H n a hn hcp h0n
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hp : Blind.Pos (fun i : Fin (m + 1 + 1) => a i) :=
      fun i => hcp.1 i (Nat.lt_succ_iff.mp i.isLt)
    have hA : ∀ k (hk : k < m + 1 + 1), a k = (fun i : Fin (m + 1 + 1) => a i) ⟨k, hk⟩ :=
      fun _ _ => rfl
    have := H m (fun i => a i) hp ((cont_iff hA hp).2 hcp.2) (by simpa using h0n)
    simpa using this

theorem c39_equiv : OldestOpen.Listed.r2u07.c39 ↔ OldestOpen.Listed.r2u07.Blind.c39 := by
  constructor
  · intro H m f hf hc c d hc0 hd0 hq
    rw [q_iff' (hf _) hd0] at hq
    exact (between_iff m c d).1 (H m _ _ c d hc0 hd0 hq ((between_iff m _ _).2 ⟨f, hf, hc, rfl, rfl⟩))
  · intro H k a b c d hc hd hcr hb
    obtain ⟨g, hg, hgc, h0, hl⟩ := (between_iff k a b).1 hb
    refine (between_iff k c d).2 (H k g hg hgc c d hc hd ?_)
    rw [h0, hl, q_iff' (hl ▸ hg _) hd]
    exact hcr

theorem c40_equiv : OldestOpen.Listed.r2u07.c40 ↔ OldestOpen.Listed.r2u07.Blind.c40 := by
  constructor
  · intro H m f hf hc hcop
    obtain ⟨h1, h2⟩ := H m _ _ hcop ((between_iff m _ _).2 ⟨f, hf, hc, rfl, rfl⟩)
    exact ⟨(between_iff m _ _).1 h1, (between_iff m _ _).1 h2⟩
  · intro H k a b hcop hb
    obtain ⟨g, hg, hgc, rfl, rfl⟩ := (between_iff k a b).1 hb
    obtain ⟨h1, h2⟩ := H k g hg hgc hcop
    exact ⟨(between_iff k _ _).2 h1, (between_iff k _ _).2 h2⟩

theorem c41_equiv : OldestOpen.Listed.r2u07.c41 ↔ OldestOpen.Listed.r2u07.Blind.c41 := by
  constructor
  · intro H m a b g h _ _ hg hgc hg0 hgl hh hhc hh0 hhl
    exact (between_iff m a b).1 (H m a b ((between_iff m 1 a).2 ⟨g, hg, hgc, hg0, hgl⟩)
      ((between_iff m 1 b).2 ⟨h, hh, hhc, hh0, hhl⟩))
  · intro H k a b h1 h2
    obtain ⟨g, hg, hgc, hg0, hgl⟩ := (between_iff k 1 a).1 h1
    obtain ⟨h, hh, hhc, hh0, hhl⟩ := (between_iff k 1 b).1 h2
    exact (between_iff k a b).2 (H k a b g h (hgl ▸ hg _) (hhl ▸ hh _) hg hgc hg0 hgl
      hh hhc hh0 hhl)

theorem c42_equiv : OldestOpen.Listed.r2u07.c42 ↔ OldestOpen.Listed.r2u07.Blind.c42 := by
  constructor
  · intro H c d hc hd
    obtain ⟨h1, -⟩ := H c d hc hd
    rw [sq, sq] at h1
    refine ⟨(between1_iff (Nat.mul_pos hc hc) (Nat.mul_pos hd hd)).1 h1, ?_⟩
    rw [div_pow]; push_cast; ring
  · intro H x y hx hy
    obtain ⟨h1, -⟩ := H x y hx hy
    refine ⟨?_, by unfold Dup; ring⟩
    rw [sq, sq]
    exact (between1_iff (Nat.mul_pos hx hx) (Nat.mul_pos hy hy)).2 h1

theorem c43_equiv : OldestOpen.Listed.r2u07.c43 ↔ OldestOpen.Listed.r2u07.Blind.c43 := by
  have e : ∀ x : ℕ, x ^ 3 = x * x * x := fun x => by ring
  constructor
  · intro H c d hc hd
    obtain ⟨h1, -⟩ := H c d hc hd
    rw [e, e] at h1
    refine ⟨(between2_iff (by positivity) (by positivity)).1 h1, ?_⟩
    rw [div_pow]; push_cast; ring
  · intro H x y hx hy
    obtain ⟨h1, -⟩ := H x y hx hy
    refine ⟨?_, by unfold Trip; ring⟩
    rw [e, e]
    exact (between2_iff (by positivity) (by positivity)).2 h1

private lemma cp_cont_c44 {N : ℕ} {f : Fin (N + 1) → ℕ} {A : ℕ → ℕ}
    (hA : ∀ k (hk : k < N + 1), A k = f ⟨k, hk⟩) (hp : Blind.Pos f) :
    CP A N ↔ Blind.ContProp f :=
  ⟨fun h => (cont_iff hA hp).2 h.2,
    fun h => ⟨fun i hi => by rw [hA i (by omega)]; exact hp _, (cont_iff hA hp).1 h⟩⟩

theorem c44_equiv : OldestOpen.Listed.r2u07.c44 ↔ OldestOpen.Listed.r2u07.Blind.c44 := by
  constructor
  · intro H n f hp hc
    by_cases hn : 2 ≤ n
    · have hA : ∀ k (hk : k < n + 1), ext' f k = f ⟨k, hk⟩ := fun k hk => ext_lt' f hk
      obtain ⟨h1, h2, h3⟩ := H n (ext' f) hn ((cp_cont_c44 hA hp).2 hc)
      refine ⟨(cp_cont_c44 (A := fun i => ext' f i * ext' f i)
          (fun k hk => by simp only [hA k hk]) (fun i => Nat.mul_pos (hp i) (hp i))).1 h1,
        (cp_cont_c44 (A := fun i => ext' f i * (ext' f i * ext' f i))
          (fun k hk => by simp only [hA k hk])
          (fun i => Nat.mul_pos (hp i) (Nat.mul_pos (hp i) (hp i)))).1 h2,
        fun k hk => (cp_cont_c44 (A := fun i => ext' f i ^ k)
          (fun j hj => by simp only [hA j hj]) (fun i => pow_pos (hp i) k)).1 (h3 k hk)⟩
    · have triv : ∀ g : Fin (n + 1) → ℕ, Blind.ContProp g := fun g i j => by
        have : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
        rw [this]
      exact ⟨triv _, triv _, fun _ _ => triv _⟩
  · intro H n a hn hcp
    have hp : Blind.Pos (fun i : Fin (n + 1) => a i) :=
      fun i => hcp.1 i (Nat.lt_succ_iff.mp i.isLt)
    obtain ⟨h1, h2, h3⟩ := H n _ hp ((cp_cont_c44 (fun _ _ => rfl) hp).1 hcp)
    exact ⟨(cp_cont_c44 (f := fun i : Fin (n + 1) => a i * a i) (fun _ _ => rfl)
        (fun i => Nat.mul_pos (hp i) (hp i))).2 h1,
      (cp_cont_c44 (f := fun i : Fin (n + 1) => a i * (a i * a i)) (fun _ _ => rfl)
        (fun i => Nat.mul_pos (hp i) (Nat.mul_pos (hp i) (hp i)))).2 h2,
      fun k hk => (cp_cont_c44 (f := fun i : Fin (n + 1) => a i ^ k) (fun _ _ => rfl)
        (fun i => pow_pos (hp i) k)).2 (h3 k hk)⟩

theorem c45_equiv : OldestOpen.Listed.r2u07.c45 ↔ OldestOpen.Listed.r2u07.Blind.c45 := by
  unfold OldestOpen.Listed.r2u07.c45 OldestOpen.Listed.r2u07.Blind.c45; simp only [sq]

theorem c46_equiv : OldestOpen.Listed.r2u07.c46 ↔ OldestOpen.Listed.r2u07.Blind.c46 := by
  have e : ∀ x : ℕ, x ^ 3 = x * x * x := fun x => by ring
  unfold OldestOpen.Listed.r2u07.c46 OldestOpen.Listed.r2u07.Blind.c46; simp only [e]

theorem c47_equiv : OldestOpen.Listed.r2u07.c47 ↔ OldestOpen.Listed.r2u07.Blind.c47 := by
  unfold OldestOpen.Listed.r2u07.c47 OldestOpen.Listed.r2u07.Blind.c47; simp only [sq]

theorem c48_equiv : OldestOpen.Listed.r2u07.c48 ↔ OldestOpen.Listed.r2u07.Blind.c48 := by
  have e : ∀ x : ℕ, x ^ 3 = x * x * x := fun x => by ring
  unfold OldestOpen.Listed.r2u07.c48 OldestOpen.Listed.r2u07.Blind.c48; simp only [e]

theorem c49_equiv : OldestOpen.Listed.r2u07.c49 ↔ OldestOpen.Listed.r2u07.Blind.c49 := by
  constructor
  · intro H p q r s hp hq hr hs hpq
    rw [q_iff' hq hs] at hpq
    obtain ⟨hb, hd, -⟩ := H p q r s hp hq hr hs hpq
    refine ⟨(between1_iff (Nat.mul_pos hp hq) (Nat.mul_pos hr hs)).1 hb, ?_⟩
    unfold Dup at hd
    have hd' : ((p * q * r ^ 2 : ℕ) : ℚ) = ((r * s * p ^ 2 : ℕ) : ℚ) := by exact_mod_cast hd
    rw [div_pow, div_eq_div_iff (ne0 (Nat.mul_pos hr hs)) (pow_ne_zero _ (ne0 hr))]
    push_cast at hd' ⊢
    linear_combination hd'
  · intro H a b c d ha hb hc hd hcr
    obtain ⟨h1, h2⟩ := H a b c d ha hb hc hd ((q_iff' hb hd).2 hcr)
    have hcr' : (a : ℚ) * d = b * c := by exact_mod_cast hcr
    rw [div_pow, div_eq_div_iff (ne0 (Nat.mul_pos hc hd)) (pow_ne_zero _ (ne0 hc))] at h2
    push_cast at h2
    refine ⟨(between1_iff (Nat.mul_pos ha hb) (Nat.mul_pos hc hd)).2 h1, ?_, ?_⟩
    · unfold Dup
      have : ((a * b * c ^ 2 : ℕ) : ℚ) = ((c * d * a ^ 2 : ℕ) : ℚ) := by
        push_cast; linear_combination h2
      exact_mod_cast this
    · unfold Dup
      have : ((a * b * d ^ 2 : ℕ) : ℚ) = ((c * d * b ^ 2 : ℕ) : ℚ) := by
        push_cast; linear_combination (b * d) * hcr'
      exact_mod_cast this

theorem c50_equiv : OldestOpen.Listed.r2u07.c50 ↔ OldestOpen.Listed.r2u07.Blind.c50 := by
  constructor
  · intro H p q t r s u hp hq ht hr hs hu h1 h2
    rw [q_iff' hq hs] at h1
    rw [q_iff' ht hu] at h2
    have c1 : (p : ℚ) * s = q * r := by exact_mod_cast h1
    have c2 : (q : ℚ) * u = t * s := by exact_mod_cast h2
    have c3 : p * u = t * r := by
      have : (q : ℚ) * (p * u) = q * (t * r) := by linear_combination p * c2 + t * c1
      exact_mod_cast mul_left_cancel₀ (ne0 hq) this
    obtain ⟨hb, ht1, -⟩ := H p q t r s u hp hq ht hr hs hu h1 c3
    refine ⟨(between2_iff (by positivity) (by positivity)).1 hb, ?_⟩
    unfold Trip at ht1
    have ht1' : ((p * q * t * r ^ 3 : ℕ) : ℚ) = ((r * s * u * p ^ 3 : ℕ) : ℚ) := by
      exact_mod_cast ht1
    rw [div_pow, div_eq_div_iff (ne0 (by positivity)) (pow_ne_zero _ (ne0 hr))]
    push_cast at ht1' ⊢
    linear_combination ht1'
  · intro H a b e c d f ha hb he hc hd hf h1 h2
    have H1 : (a : ℚ) * d = b * c := by exact_mod_cast h1
    have H2 : (a : ℚ) * f = e * c := by exact_mod_cast h2
    have h3 : b * f = e * d := by
      have : (a : ℚ) * (b * f) = a * (e * d) := by linear_combination b * H2 - e * H1
      exact_mod_cast mul_left_cancel₀ (ne0 ha) this
    have H3 : (b : ℚ) * f = e * d := by exact_mod_cast h3
    obtain ⟨hm, ht⟩ := H a b e c d f ha hb he hc hd hf ((q_iff' hb hd).2 h1)
      ((q_iff' he hf).2 h3)
    rw [div_pow, div_eq_div_iff (ne0 (by positivity)) (pow_ne_zero _ (ne0 hc))] at ht
    push_cast at ht
    refine ⟨(between2_iff (by positivity) (by positivity)).2 hm, ?_, ?_, ?_⟩
    · unfold Trip
      have : ((a * b * e * c ^ 3 : ℕ) : ℚ) = ((c * d * f * a ^ 3 : ℕ) : ℚ) := by
        push_cast; linear_combination ht
      exact_mod_cast this
    · unfold Trip
      have : ((a * b * e * d ^ 3 : ℕ) : ℚ) = ((c * d * f * b ^ 3 : ℕ) : ℚ) := by
        push_cast; linear_combination (b * d * e * d) * H1 - (b * d * b * c) * H3
      exact_mod_cast this
    · unfold Trip
      have : ((a * b * e * f ^ 3 : ℕ) : ℚ) = ((c * d * f * e ^ 3 : ℕ) : ℚ) := by
        push_cast; linear_combination (e * f * b * f) * H2 + (e * f * e * c) * H3
      exact_mod_cast this

end OldestOpen.Fidelity.r2u07
