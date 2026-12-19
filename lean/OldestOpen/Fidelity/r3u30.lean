import OldestOpen.Listed.r3u30a
import OldestOpen.Listed.r3u30b
import OldestOpen.Fidelity.r3u30Blind

/-!
# r3u30: main statements against blind statements

Equivalences proved: c01, c03, c04, c08, c11, c14, c15, c16, c19, c20, c23, c37, c43, c46, c49. The other
pairs differ in content or were not reduced to one another; see `work/list/lean-out/r3u30-fidelity.json` and
`r3u30-fix.json`.
-/

namespace OldestOpen.Listed.r3u30

open Real

theorem c03_equiv : c03 ↔ Blind.c03 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · have := h1 (n * 140530 % 4617) (Nat.mod_lt _ (by norm_num)) hn
      omega
    · have := h2 (n * 2392 % 81) (Nat.mod_lt _ (by norm_num)) hn
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun r hr1 hr2 => ?_, fun r hr1 hr2 => ?_⟩
    · have k : ∀ n : ℕ, (n + 1) * 140530 / 4617 - n * 140530 / 4617 =
          (n * 140530 % 4617 + 140530) / 4617 := fun n => by omega
      have e : r * 16 * 140530 % 4617 = r := by
        rw [show r * 16 * 140530 = r + 4617 * (r * 487) by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hr1]
      have := h1 (r * 16) (by rw [e]; exact hr2)
      rwa [k, e] at this
    · have k : ∀ n : ℕ, (n + 1) * 2392 / 81 - n * 2392 / 81 = (n * 2392 % 81 + 2392) / 81 :=
        fun n => by omega
      have e : r * 49 * 2392 % 81 = r := by
        rw [show r * 49 * 2392 = r + 81 * (r * 1447) by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hr1]
      have := h2 (r * 49) (by rw [e]; exact hr2)
      rwa [k, e] at this

theorem c04_equiv : c04 ↔ Blind.c04 := by
  constructor
  · rintro ⟨-, h⟩ a b c d e f hc hf
    rw [h a b c d e f hc hf]
    push_cast; ring
  · intro h
    refine ⟨fun n b c hc => ?_, fun a b c d e f hc hf => ?_⟩
    · rw [show (n : ℚ) * ((b : ℚ) / c) =
          ((n : ℚ) + ((0 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) * (((0 : ℕ) : ℚ) + (b : ℚ) / (c : ℚ)) by simp,
        h n 0 1 0 b c one_pos hc]
      push_cast; ring
    · rw [h a b c d e f hc hf]
      push_cast; ring

theorem c14_equiv : c14 ↔ Blind.c14 := Iff.rfl

theorem c15_equiv : c15 ↔ Blind.c15 := by
  constructor
  · intro h
    refine ⟨by norm_num, fun x hx => ?_, fun L hL => ?_⟩
    · obtain ⟨a, b, -, -⟩ := h x hx
      simp only [Ha.lower] at a
      exact ⟨a, b⟩
    · have e1 := (h (L / 4) (by positivity)).2.2.1
      have e2 := (h (L / 3) (by positivity)).2.2.2
      have e3 := (h (L / 2) (by positivity)).2.2.1
      have e4 := (h (2 * L / 3) (by positivity)).2.2.1
      simp only [Ha.lower] at e1 e2 e3 e4
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← e1]; congr 1 <;> ring
      · rw [← e2]; congr 1 <;> ring
      · rw [← e3]; congr 1 <;> ring
      · rw [← e4]; congr 1 <;> ring
  · rintro ⟨-, hx, hL⟩ l hl
    obtain ⟨a, b⟩ := hx l hl
    have e1 := (hL (4 * l) (by positivity)).1
    have e2 := (hL (3 * l) (by positivity)).2.1
    simp only [Ha.lower]
    refine ⟨a, b, ?_, ?_⟩
    · rw [← e1]; congr 1 <;> ring
    · rw [← e2]; congr 1 <;> ring

theorem c16_equiv : c16 ↔ Blind.c16 := Iff.rfl

theorem c37_equiv : c37 ↔ Blind.c37 := by
  have kA : ∀ ε l t : ℝ, Hb.alt ε (π / 2) l t = sin ε * sin l := by
    intro ε l t; simp [Hb.alt, cos_pi_div_two, sin_pi_div_two]
  have kB : ∀ ε l t : ℝ, Blind.dot3 (Blind.rot t (Blind.ecl ε l)) (Blind.zen (π / 2)) = sin ε * sin l := by
    intro ε l t; simp [Blind.dot3, Blind.rot, Blind.zen, Blind.ecl, cos_pi_div_two, sin_pi_div_two] <;> ring
  have pos : ∀ ε l t : ℝ, Blind.above (π / 2) t (Blind.ecl ε l) ↔ 0 < Hb.alt ε (π / 2) l t := by
    intro ε l t; unfold Blind.above; rw [kB, kA]
  constructor
  · intro h ε h0 h1
    obtain ⟨A, B⟩ := h ε h0 h1
    refine ⟨fun l hl t => (pos ε l t).2 (A l hl t), fun l hl t hc => ?_, fun l hl => ?_, fun l hl => ?_⟩
    · have := (pos ε l t).1 hc; linarith [B l hl t]
    · unfold Blind.dayLen Blind.upTime
      have : {t ∈ Set.Ico (0 : ℝ) 24 | Blind.above (π / 2) t (Blind.ecl ε l)} = Set.Ico 0 24 := by
        ext t; rw [Set.mem_sep_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, (pos ε l t).2 (A l hl t)⟩⟩
      rw [this, Real.volume_Ico]; norm_num
    · unfold Blind.dayLen Blind.upTime
      have : {t ∈ Set.Ico (0 : ℝ) 24 | Blind.above (π / 2) t (Blind.ecl ε l)} = ∅ := by
        ext t; rw [Set.mem_sep_iff]
        simp only [Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hc; have := (pos ε l t).1 hc; linarith [B l hl t]
      rw [this]; simp
  · intro h ε h0 h1
    obtain ⟨A, B, -, -⟩ := h ε h0 h1
    refine ⟨fun l hl t => (pos ε l t).1 (A l hl t), fun l hl t => ?_⟩
    have hε : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
    have hl' : sin l < 0 := by
      have : 0 < sin (l - π) := sin_pos_of_pos_of_lt_pi (by linarith [hl.1]) (by linarith [hl.2])
      rw [sin_sub_pi] at this; linarith
    rw [kA]
    exact mul_neg_of_pos_of_neg hε hl'

theorem c01_equiv : c01 ↔ Blind.c01 := Iff.rfl

theorem c08_equiv : c08 ↔ Blind.c08 := Iff.rfl

theorem c11_equiv : c11 ↔ Blind.c11 := Iff.rfl

theorem c19_equiv : c19 ↔ Blind.c19 := Iff.rfl

theorem c20_equiv : c20 ↔ Blind.c20 := Iff.rfl

theorem c23_equiv : c23 ↔ Blind.c23 := Iff.rfl

theorem c43_equiv : c43 ↔ Blind.c43 := Iff.rfl

theorem c46_equiv : c46 ↔ Blind.c46 := Iff.rfl

theorem c49_equiv : c49 ↔ Blind.c49 := Iff.rfl

end OldestOpen.Listed.r3u30
