import OldestOpen.Listed.r1u10a
import OldestOpen.Listed.r1u10b
import OldestOpen.Fidelity.r1u10Blind

/-!
# Fidelity check, unit r1u10

Shared names: c01-c07, c12, c13, c15-c19, c22, c30-c33, c38.
* c01, c02, c04, c12, c13, c15-c19, c22, c31, c32, c38 are the same statement on both sides.
* c06, c07: the main side works with pitch ratios (multiplicative, fourth `f`, fifth `g`),
  the blind side with interval sizes (additive, fourth `F`, fifth `V`). The equivalence is
  carried through `Real.exp` / `Real.log`.
* c33: the main side characterises the arrangements of (diesis, diesis, ditone) as an inductive
  type; the blind side counts the rearrangements of `[1/4, 1/4, 2]` in `ℚ`. The equivalence
  transports one set onto the other by the injective relabelling `diesis ↦ 1/4, ditone ↦ 2`.
* c03, c05, c30: the main side is more general (any lower parhypate; concords enlarged by
  octaves with positive sizes; the general four-sizes rule and the 2-3-4 conclusion), so no
  equivalence is stated for them.
-/

namespace OldestOpen.Fidelity.r1u10

open Real
open OldestOpen.Listed.r1u10 (testExtremes FourthPart)

theorem c01_equiv : OldestOpen.Listed.r1u10.c01 ↔ OldestOpen.Listed.r1u10.Blind.c01 := Iff.rfl

theorem c02_equiv : OldestOpen.Listed.r1u10.c02 ↔ OldestOpen.Listed.r1u10.Blind.c02 := Iff.rfl

theorem c04_equiv : OldestOpen.Listed.r1u10.c04 ↔ OldestOpen.Listed.r1u10.Blind.c04 := Iff.rfl

theorem c12_equiv : OldestOpen.Listed.r1u10.c12 ↔ OldestOpen.Listed.r1u10.Blind.c12 := Iff.rfl

theorem c13_equiv : OldestOpen.Listed.r1u10.c13 ↔ OldestOpen.Listed.r1u10.Blind.c13 := Iff.rfl

theorem c15_equiv : OldestOpen.Listed.r1u10.c15 ↔ OldestOpen.Listed.r1u10.Blind.c15 := Iff.rfl

theorem c16_equiv : OldestOpen.Listed.r1u10.c16 ↔ OldestOpen.Listed.r1u10.Blind.c16 := Iff.rfl

theorem c17_equiv : OldestOpen.Listed.r1u10.c17 ↔ OldestOpen.Listed.r1u10.Blind.c17 := Iff.rfl

theorem c18_equiv : OldestOpen.Listed.r1u10.c18 ↔ OldestOpen.Listed.r1u10.Blind.c18 := Iff.rfl

theorem c19_equiv : OldestOpen.Listed.r1u10.c19 ↔ OldestOpen.Listed.r1u10.Blind.c19 := Iff.rfl

theorem c22_equiv : OldestOpen.Listed.r1u10.c22 ↔ OldestOpen.Listed.r1u10.Blind.c22 := Iff.rfl

theorem c31_equiv : OldestOpen.Listed.r1u10.c31 ↔ OldestOpen.Listed.r1u10.Blind.c31 := Iff.rfl

theorem c32_equiv : OldestOpen.Listed.r1u10.c32 ↔ OldestOpen.Listed.r1u10.Blind.c32 := Iff.rfl

theorem c38_equiv : OldestOpen.Listed.r1u10.c38 ↔ OldestOpen.Listed.r1u10.Blind.c38 := Iff.rfl

private lemma ratio_exp (F V : ℝ) : exp V / exp F = exp (V - F) := (exp_sub V F).symm

private lemma sq_exp (a : ℝ) : exp a ^ 2 = exp (2 * a) := by
  rw [sq, ← exp_add]; congr 1; ring

private lemma cube_exp (a : ℝ) : exp a ^ 3 = exp (3 * a) := by
  rw [pow_succ, sq, ← exp_add, ← exp_add]; congr 1; ring

private lemma excess_exp (F V : ℝ) : exp F / (exp V / exp F) ^ 2 = exp (3 * F - 2 * V) := by
  rw [ratio_exp, sq_exp, ← exp_sub]; congr 1; ring

private lemma tE_exp (F V : ℝ) : testExtremes (exp F) (exp V) = exp (7 * F - 4 * V) := by
  unfold testExtremes
  rw [ratio_exp, sq_exp, ← exp_sub, ← exp_add, ← exp_sub, ← exp_sub]; congr 1; ring

private lemma exists_exp {f : ℝ} (hf : 0 < f) : ∃ F, f = exp F := ⟨log f, (exp_log hf).symm⟩

theorem c06_equiv : OldestOpen.Listed.r1u10.c06 ↔ OldestOpen.Listed.r1u10.Blind.c06 := by
  unfold OldestOpen.Listed.r1u10.c06 OldestOpen.Listed.r1u10.Blind.c06
  constructor
  · intro hM F V
    dsimp only
    intro h
    obtain ⟨h1, -⟩ := hM (exp F) (exp V) (exp_pos _) (exp_pos _)
      (by rw [tE_exp]; congr 1; linarith)
    rw [excess_exp, ratio_exp, sq_exp, exp_eq_exp] at h1
    constructor <;> linarith
  · intro hB f g hf hg h
    obtain ⟨F, rfl⟩ := exists_exp hf
    obtain ⟨V, rfl⟩ := exists_exp hg
    rw [tE_exp, exp_eq_exp] at h
    obtain ⟨h1, -⟩ := hB F V (by linarith)
    refine ⟨?_, ?_⟩
    · rw [excess_exp, ratio_exp, sq_exp, exp_eq_exp]; linarith
    · have : (exp V / exp F) ≠ 0 := by positivity
      field_simp

theorem c07_equiv : OldestOpen.Listed.r1u10.c07 ↔ OldestOpen.Listed.r1u10.Blind.c07 := by
  unfold OldestOpen.Listed.r1u10.c07 OldestOpen.Listed.r1u10.Blind.c07
  constructor
  · intro hM F V
    dsimp only
    intro h1 h2
    obtain ⟨a, b, -⟩ := hM (exp F) (exp V) (exp_pos _) (exp_lt_exp.mpr (by linarith))
      (by rw [ratio_exp, sq_exp, exp_lt_exp]; linarith)
      (by rw [ratio_exp, cube_exp, exp_lt_exp]; linarith)
    rw [tE_exp, exp_lt_exp] at a
    rw [tE_exp, ← exp_add, exp_lt_exp] at b
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; linarith
    · intro h; linarith
    · linarith
    · linarith
  · intro hB f g hf hfg h1 h2
    obtain ⟨F, rfl⟩ := exists_exp hf
    obtain ⟨V, rfl⟩ := exists_exp (hf.trans hfg)
    rw [ratio_exp, sq_exp, exp_lt_exp] at h1
    rw [ratio_exp, cube_exp, exp_lt_exp] at h2
    obtain ⟨-, -, a, b⟩ := hB F V (by linarith) (by linarith)
    rw [tE_exp, ← exp_add]
    refine ⟨exp_lt_exp.mpr (by linarith), exp_lt_exp.mpr (by linarith), ?_⟩
    intro hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exp_eq_exp] at hm ⊢
    rcases hm with h | h | h
    · linarith
    · exact h
    · linarith

/-- Relabelling of the parts of the fourth by their sizes in tones. -/
private def φ : FourthPart → ℚ
  | .diesis => 1 / 4
  | .ditone => 2

private def ψ (q : ℚ) : FourthPart := if q = 2 then .ditone else .diesis

private lemma φ_inj : Function.Injective φ := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [φ] at h; norm_num at h)

private lemma image_eq :
    {l : List ℚ | l.Perm [1/4, 1/4, 2]} =
      List.map φ '' {l : List FourthPart | l.Perm [.diesis, .diesis, .ditone]} := by
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro h
    refine ⟨l.map ψ, ?_, ?_⟩
    · have := h.map ψ
      have e : ([1/4, 1/4, 2] : List ℚ).map ψ = [.diesis, .diesis, .ditone] := by
        simp only [List.map_cons, List.map_nil, ψ]; norm_num
      rwa [e] at this
    · rw [List.map_map]
      conv_rhs => rw [← List.map_id l]
      apply List.map_congr_left
      intro x hx
      rw [h.mem_iff] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [φ, ψ] <;> norm_num
  · rintro ⟨l', hl', rfl⟩
    simpa [φ] using hl'.map φ

private lemma ncard_eq :
    {l : List ℚ | l.Perm [1/4, 1/4, 2]}.ncard =
      {l : List FourthPart | l.Perm [.diesis, .diesis, .ditone]}.ncard := by
  rw [image_eq, Set.ncard_image_of_injective _ (List.map_injective_iff.mpr φ_inj)]

theorem c33_equiv : OldestOpen.Listed.r1u10.c33 ↔ OldestOpen.Listed.r1u10.Blind.c33 := by
  unfold OldestOpen.Listed.r1u10.c33 OldestOpen.Listed.r1u10.Blind.c33
  rw [ncard_eq]
  constructor
  · rintro ⟨hc, h12, h13, h23⟩
    rw [Set.ncard_eq_three]
    refine ⟨_, _, _, h12, h13, h23, ?_⟩
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hc l
  · intro h
    have h12 : ([.diesis, .diesis, .ditone] : List FourthPart) ≠ [.diesis, .ditone, .diesis] := by
      decide
    have h13 : ([.diesis, .diesis, .ditone] : List FourthPart) ≠ [.ditone, .diesis, .diesis] := by
      decide
    have h23 : ([.diesis, .ditone, .diesis] : List FourthPart) ≠ [.ditone, .diesis, .diesis] := by
      decide
    refine ⟨fun l => ?_, h12, h13, h23⟩
    have hsub : ({[.diesis, .diesis, .ditone], [.diesis, .ditone, .diesis],
        [.ditone, .diesis, .diesis]} : Set (List FourthPart)) ⊆
        {l : List FourthPart | l.Perm [.diesis, .diesis, .ditone]} := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp only [Set.mem_ofPred_eq] <;> decide
    have hfin : {l : List FourthPart | l.Perm [.diesis, .diesis, .ditone]}.Finite :=
      Set.finite_of_ncard_ne_zero (by rw [h]; norm_num)
    have heq := Set.eq_of_subset_of_ncard_le hsub
      (by rw [h, Set.ncard_eq_three.mpr ⟨_, _, _, h12, h13, h23, rfl⟩]) hfin
    have := congrArg (l ∈ ·) heq
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, eq_iff_iff] at this
    exact this.symm

end OldestOpen.Fidelity.r1u10
