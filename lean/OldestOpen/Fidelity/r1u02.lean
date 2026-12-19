import OldestOpen.Listed.r1u02a
import OldestOpen.Listed.r1u02b
import OldestOpen.Fidelity.r1u02Blind

/-!
# Fidelity check, unit r1u02

Main statements are over ℚ, blind ones over ℝ. Each equivalence rewrites both sets with the same
generic lemma (a quadratic with positive leading and constant terms has at most one positive root,
so "the positive solutions are exactly {r}" is "r is a positive solution"), then moves that
condition between ℚ and ℝ by casting. No `_true` theorem of either side is used.

Not proved, because the statements differ in content: c04 (main 1 2/3 sides, side 0;30; blind 2/3
side, side (−2+√43)/6), c16 (main 2 sides, side 30; blind 1 side, side (1+√3361)/2), c30 (main
adds that no rational diagonal exists). c31-c34 and c49-c50 are proved; c29 is proved.
-/

namespace OldestOpen.Fidelity.r1u02

open OldestOpen.Listed.r1u02

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem key (p : K → Prop) (A B C r : K) (hA : 0 < A) (hC : 0 < C)
    (hp : ∀ x, p x ↔ A * x ^ 2 + B * x = C) :
    {x | 0 < x ∧ p x} = {r} ↔ 0 < r ∧ A * r ^ 2 + B * r = C := by
  constructor
  · intro h
    have : r ∈ {x | 0 < x ∧ p x} := h ▸ rfl
    exact ⟨this.1, (hp r).1 this.2⟩
  · rintro ⟨hr, hrr⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hp]
    constructor
    · rintro ⟨hx, h⟩
      have h3 : (x - r) * (A * (x + r) + B) = 0 := by linear_combination h - hrr
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · exfalso
        have hB : B = -(A * (x + r)) := by linear_combination h4
        subst hB
        nlinarith [mul_pos (mul_pos hA hx) hr]
    · rintro rfl; exact ⟨hr, hrr⟩

theorem addKey (a b r : K) (hb : 0 < b) :
    {x : K | 0 < x ∧ x ^ 2 + a * x = b} = {r} ↔ 0 < r ∧ r ^ 2 + a * r = b := by
  rw [key _ 1 a b r one_pos hb (fun x => by constructor <;> intro h <;> linear_combination h)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linear_combination h2⟩

theorem subKey (a b r : K) (hb : 0 < b) :
    {x : K | 0 < x ∧ x ^ 2 - a * x = b} = {r} ↔ 0 < r ∧ r ^ 2 - a * r = b := by
  rw [key _ 1 (-a) b r one_pos hb (fun x => by constructor <;> intro h <;> linear_combination h)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linear_combination h2⟩

theorem circKey (b r : K) (hb : 0 < b) :
    {x : K | 0 < x ∧ x ^ 2 / 12 = b} = {r} ↔ 0 < r ∧ r ^ 2 / 12 = b := by
  rw [key _ (1 / 12) 0 b r (by norm_num) hb
    (fun x => by constructor <;> intro h <;> linear_combination h)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linear_combination h2⟩

theorem circAddKey (a b r : K) (hb : 0 < b) :
    {x : K | 0 < x ∧ x ^ 2 / 12 + a * x = b} = {r} ↔ 0 < r ∧ r ^ 2 / 12 + a * r = b := by
  rw [key _ (1 / 12) a b r (by norm_num) hb
    (fun x => by constructor <;> intro h <;> linear_combination h)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linear_combination h2⟩

theorem circSubKey (a b r : K) (hb : 0 < b) :
    {x : K | 0 < x ∧ x ^ 2 / 12 - a * x = b} = {r} ↔ 0 < r ∧ r ^ 2 / 12 - a * r = b := by
  rw [key _ (1 / 12) (-a) b r (by norm_num) hb
    (fun x => by constructor <;> intro h <;> linear_combination h)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linear_combination h2⟩

theorem pairKey (s r r' : K) :
    {p : K × K | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 / 12 + p.2 ^ 2 / 12 = s ∧ p.1 - p.2 = 10} =
        {(r, r')} ↔ 0 < r ∧ 0 < r' ∧ r ^ 2 / 12 + r' ^ 2 / 12 = s ∧ r - r' = 10 := by
  constructor
  · intro h
    have : (r, r') ∈ {p : K × K | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 / 12 + p.2 ^ 2 / 12 = s ∧
        p.1 - p.2 = 10} := h ▸ rfl
    exact this
  · rintro ⟨h1, h2, h3, h4⟩
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨g1, g2, g3, g4⟩
      have hy : y = x - 10 := by linear_combination -g4
      have hr' : r' = r - 10 := by linear_combination -h4
      subst hy hr'
      have h5 : (x - r) * (x + r - 10) = 0 := by linear_combination 6 * g3 - 6 * h3
      rcases mul_eq_zero.1 h5 with h6 | h6
      · constructor <;> linarith
      · exfalso; linarith
    · rintro ⟨rfl, rfl⟩; exact ⟨h1, h2, h3, h4⟩

theorem c01_equiv : c01 ↔ Blind.c01 := by
  unfold c01 Blind.c01 Blind.AddSide
  rw [addKey _ _ _ (by norm_num), addKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c02_equiv : c02 ↔ Blind.c02 := by
  unfold c02 Blind.c02 Blind.AddSide
  rw [addKey _ _ _ (by norm_num), addKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c03_equiv : c03 ↔ Blind.c03 := by
  unfold c03 Blind.c03 Blind.AddSide
  rw [addKey _ _ _ (by norm_num), addKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c05_equiv : c05 ↔ Blind.c05 := by
  unfold c05 Blind.c05 Blind.AddSide
  rw [addKey _ _ _ (by norm_num), addKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c06_equiv : c06 ↔ Blind.c06 := by
  unfold c06 Blind.c06 Blind.AddSide
  rw [addKey _ _ _ (by norm_num), addKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c07_equiv : c07 ↔ Blind.c07 := by
  unfold c07 Blind.c07 Blind.AddSide
  rw [addKey _ _ _ (by norm_num), addKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c08_equiv : c08 ↔ Blind.c08 := by
  unfold c08 Blind.c08 Blind.AddSide
  rw [addKey _ _ _ (by norm_num), addKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c09_equiv : c09 ↔ Blind.c09 := by
  unfold c09 Blind.c09 Blind.AddSide
  rw [addKey _ _ _ (by norm_num), addKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c10_equiv : c10 ↔ Blind.c10 := by
  unfold c10 Blind.c10 Blind.AddSide
  rw [addKey _ _ _ (by norm_num), addKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c11_equiv : c11 ↔ Blind.c11 := by
  unfold c11 Blind.c11 Blind.AddSide
  rw [addKey _ _ _ (by norm_num), addKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c12_equiv : c12 ↔ Blind.c12 := by
  unfold c12 Blind.c12 Blind.AddSide
  rw [addKey _ _ _ (by norm_num), addKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c13_equiv : c13 ↔ Blind.c13 := by
  unfold c13 Blind.c13 Blind.AddSide
  rw [addKey _ _ _ (by norm_num), addKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c14_equiv : c14 ↔ Blind.c14 := by
  unfold c14 Blind.c14 Blind.AddSide
  rw [addKey _ _ _ (by norm_num), addKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c15_equiv : c15 ↔ Blind.c15 := by
  unfold c15 Blind.c15 Blind.SubSide
  rw [subKey _ _ _ (by norm_num), subKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c17_equiv : c17 ↔ Blind.c17 := by
  unfold c17 Blind.c17 Blind.SubSide
  rw [subKey _ _ _ (by norm_num), subKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c18_equiv : c18 ↔ Blind.c18 := by
  unfold c18 Blind.c18 Blind.SubSide
  rw [subKey _ _ _ (by norm_num), subKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c19_equiv : c19 ↔ Blind.c19 := by
  unfold c19 Blind.c19 Blind.SubSide
  rw [subKey _ _ _ (by norm_num), subKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c20_equiv : c20 ↔ Blind.c20 := by
  unfold c20 Blind.c20 Blind.SubSide
  rw [subKey _ _ _ (by norm_num), subKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c21_equiv : c21 ↔ Blind.c21 := by
  unfold c21 Blind.c21 Blind.SubSide
  rw [subKey _ _ _ (by norm_num), subKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c22_equiv : c22 ↔ Blind.c22 := by
  unfold c22 Blind.c22 Blind.SubSide
  rw [subKey _ _ _ (by norm_num), subKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c23_equiv : c23 ↔ Blind.c23 := by
  unfold c23 Blind.c23 Blind.SubSide
  rw [subKey _ _ _ (by norm_num), subKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c24_equiv : c24 ↔ Blind.c24 := by
  unfold c24 Blind.c24 Blind.SubSide
  rw [subKey _ _ _ (by norm_num), subKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c25_equiv : c25 ↔ Blind.c25 := by
  unfold c25 Blind.c25 Blind.SubSide
  rw [subKey _ _ _ (by norm_num), subKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c26_equiv : c26 ↔ Blind.c26 := by
  unfold c26 Blind.c26 Blind.SubSide
  rw [subKey _ _ _ (by norm_num), subKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c27_equiv : c27 ↔ Blind.c27 := by
  unfold c27 Blind.c27 Blind.SubSide
  rw [subKey _ _ _ (by norm_num), subKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c28_equiv : c28 ↔ Blind.c28 := by
  unfold c28 Blind.c28 Blind.SubSide
  rw [subKey _ _ _ (by norm_num), subKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c31_equiv : c31 ↔ Blind.c31 := by
  unfold c31 Blind.c31 Blind.CircleOf
  rw [circKey _ _ (by norm_num), circKey _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c32_equiv : c32 ↔ Blind.c32 := by
  unfold c32 Blind.c32 Blind.CircleOf
  rw [circKey _ _ (by norm_num), circKey _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c33_equiv : c33 ↔ Blind.c33 := by
  unfold c33 Blind.c33 Blind.CircleOf
  rw [circKey _ _ (by norm_num), circKey _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c34_equiv : c34 ↔ Blind.c34 := by
  unfold c34 Blind.c34 Blind.CircleOf
  rw [circKey _ _ (by norm_num), circKey _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c35_equiv : c35 ↔ Blind.c35 := by
  unfold c35 Blind.c35 Blind.CircAdd
  rw [circAddKey _ _ _ (by norm_num), circAddKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c36_equiv : c36 ↔ Blind.c36 := by
  unfold c36 Blind.c36 Blind.CircAdd
  rw [circAddKey _ _ _ (by norm_num), circAddKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c37_equiv : c37 ↔ Blind.c37 := by
  unfold c37 Blind.c37 Blind.CircAdd
  rw [circAddKey _ _ _ (by norm_num), circAddKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c39_equiv : c39 ↔ Blind.c39 := by
  unfold c39 Blind.c39 Blind.CircAdd
  rw [circAddKey _ _ _ (by norm_num), circAddKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c41_equiv : c41 ↔ Blind.c41 := by
  unfold c41 Blind.c41 Blind.CircAdd
  rw [circAddKey _ _ _ (by norm_num), circAddKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c43_equiv : c43 ↔ Blind.c43 := by
  unfold c43 Blind.c43 Blind.CircAdd
  rw [circAddKey _ _ _ (by norm_num), circAddKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c45_equiv : c45 ↔ Blind.c45 := by
  unfold c45 Blind.c45 Blind.CircAdd
  rw [circAddKey _ _ _ (by norm_num), circAddKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c47_equiv : c47 ↔ Blind.c47 := by
  unfold c47 Blind.c47 Blind.CircAdd
  rw [circAddKey _ _ _ (by norm_num), circAddKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c38_equiv : c38 ↔ Blind.c38 := by
  unfold c38 Blind.c38 Blind.CircSub
  rw [circSubKey _ _ _ (by norm_num), circSubKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c40_equiv : c40 ↔ Blind.c40 := by
  unfold c40 Blind.c40 Blind.CircSub
  rw [circSubKey _ _ _ (by norm_num), circSubKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c42_equiv : c42 ↔ Blind.c42 := by
  unfold c42 Blind.c42 Blind.CircSub
  rw [circSubKey _ _ _ (by norm_num), circSubKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c44_equiv : c44 ↔ Blind.c44 := by
  unfold c44 Blind.c44 Blind.CircSub
  rw [circSubKey _ _ _ (by norm_num), circSubKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c46_equiv : c46 ↔ Blind.c46 := by
  unfold c46 Blind.c46 Blind.CircSub
  rw [circSubKey _ _ _ (by norm_num), circSubKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c48_equiv : c48 ↔ Blind.c48 := by
  unfold c48 Blind.c48 Blind.CircSub
  rw [circSubKey _ _ _ (by norm_num), circSubKey _ _ _ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by
      have h3 := congrArg (Rat.cast : ℚ → ℝ) h2; push_cast at h3; linear_combination h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h2)⟩

theorem c49_equiv : c49 ↔ Blind.c49 := by
  unfold c49 Blind.c49
  rw [pairKey, pairKey]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by have hp := (Rat.cast_pos (K := ℝ)).2 h2; push_cast at hp; exact hp,
      by have h5 := congrArg (Rat.cast : ℚ → ℝ) h3; push_cast at h5; linear_combination h5,
      by have h5 := congrArg (Rat.cast : ℚ → ℝ) h4; push_cast at h5; linear_combination h5⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), (Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h2),
      Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h3),
      Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h4)⟩

theorem c50_equiv : c50 ↔ Blind.c50 := by
  unfold c50 Blind.c50
  rw [pairKey, pairKey]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by have hp := (Rat.cast_pos (K := ℝ)).2 h1; push_cast at hp; exact hp, by have hp := (Rat.cast_pos (K := ℝ)).2 h2; push_cast at hp; exact hp,
      by have h5 := congrArg (Rat.cast : ℚ → ℝ) h3; push_cast at h5; linear_combination h5,
      by have h5 := congrArg (Rat.cast : ℚ → ℝ) h4; push_cast at h5; linear_combination h5⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h1), (Rat.cast_pos (K := ℝ)).1 (by push_cast; exact h2),
      Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h3),
      Rat.cast_injective (α := ℝ) (by push_cast; linear_combination h4)⟩

theorem c29_equiv : c29 ↔ Blind.c29 := by
  unfold c29 Blind.c29
  constructor
  · intro h A B C _ _ hang
    exact (h A B C hang).2
  · intro h A B C hang
    by_cases hAB : A = B
    · subst hAB; simp
    by_cases hCB : C = B
    · subst hCB; simp
    have hd := h A B C hAB hCB hang
    refine ⟨?_, hd⟩
    by_cases hX : 0 ≤ dist A C ^ 2 - dist A B ^ 2
    · rw [hd, Real.sq_sqrt hX]
    · exfalso
      rw [Real.sqrt_eq_zero'.2 (le_of_lt (not_le.1 hX))] at hd
      exact hCB (dist_eq_zero.1 hd).symm

end OldestOpen.Fidelity.r1u02
