import OldestOpen.Listed.r3u10a
import OldestOpen.Listed.r3u10b
import OldestOpen.Fidelity.r3u10Blind

/-!
# Fidelity check, unit r3u10: main statements against the blind ones

Proved equivalences: c09, c13, c16, c17-c24, c26, c27. The rest: see `work/list/lean-out/r3u10-fidelity.json`.
-/

namespace OldestOpen.Listed.r3u10.Fid

open Real

lemma on3 {u w n : EuclideanSpace ℝ (Fin 3)} :
    Orthonormal ℝ ![u, w, n] ↔ ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ‖n‖ = 1 ∧ inner ℝ u w = 0 ∧ inner ℝ u n = 0 ∧
      inner ℝ w n = 0 := by
  constructor
  · intro h
    refine ⟨by simpa using h.1 0, by simpa using h.1 1, by simpa using h.1 2,
      by simpa using h.2 (by decide : (0 : Fin 3) ≠ 1), by simpa using h.2 (by decide : (0 : Fin 3) ≠ 2),
      by simpa using h.2 (by decide : (1 : Fin 3) ≠ 2)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> simpa
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]

lemma sarea_eq : Hb.sarea = Blind.surf := rfl

lemma bp_eq (O u w : EuclideanSpace ℝ (Fin 3)) (ρ t : ℝ) :
    Blind.bp O u w ρ t = O + (ρ * cos t) • u + (ρ * sin t) • w := by
  simp only [Blind.bp, smul_add, smul_smul, add_assoc]

lemma circ_eq (K : Hb.Rnd) (φ : ℝ) : K.circ φ = Blind.bp K.o K.e1 K.e2 K.r φ := by
  rw [bp_eq]; rfl

lemma tmeet_eq (K : Hb.Rnd) (α β : ℝ) : K.tmeet α β = Blind.tv3 K.o K.e1 K.e2 K.r α β := by
  rw [Blind.tv3, bp_eq]; rfl

lemma piece_eq (K : Hb.Rnd) (φ₁ φ₂ : ℝ) :
    K.cylPiece φ₁ φ₂ = ⋃ t ∈ Set.Icc φ₁ φ₂,
      segment ℝ (Blind.bp K.o K.e1 K.e2 K.r t) (Blind.bp K.o K.e1 K.e2 K.r t + K.a) := by
  ext p
  simp only [Hb.Rnd.cylPiece, Set.mem_iUnion, segment_eq_image', Set.mem_image,
    add_sub_cancel_left, exists_prop]
  constructor
  · rintro ⟨φ, s, hφ, hs, rfl⟩; exact ⟨φ, hφ, s, hs, by rw [circ_eq]⟩
  · rintro ⟨φ, hφ, s, hs, rfl⟩; exact ⟨φ, s, hφ, hs, by rw [circ_eq]⟩

/-- A frame `u, w, n` with height `h` gives a valid `Rnd`. -/
lemma valid_of (O u w n : EuclideanSpace ℝ (Fin 3)) (r h : ℝ) (hon : Orthonormal ℝ ![u, w, n])
    (hr : 0 < r) (hh : 0 < h) : (⟨O, h • n, u, w, r⟩ : Hb.Rnd).Valid := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := on3.1 hon
  refine ⟨?_, h1, h2, h4, ?_, ?_, hr⟩
  · intro h0
    have := congrArg norm h0
    rw [norm_smul, h3, Real.norm_eq_abs, abs_of_pos hh] at this
    simp at this; linarith
  · simp [inner_smul_right, h5]
  · simp [inner_smul_right, h6]

/-- A valid `Rnd` gives an orthonormal frame with `‖a‖ • n = a`. -/
lemma frame_of (K : Hb.Rnd) (hK : K.Valid) :
    Orthonormal ℝ ![K.e1, K.e2, ‖K.a‖⁻¹ • K.a] ∧ 0 < ‖K.a‖ ∧ ‖K.a‖ • (‖K.a‖⁻¹ • K.a) = K.a := by
  obtain ⟨ha, h1, h2, h12, h1a, h2a, _⟩ := hK
  have hpos : 0 < ‖K.a‖ := norm_pos_iff.2 ha
  refine ⟨on3.2 ⟨h1, h2, ?_, h12, ?_, ?_⟩, hpos, ?_⟩
  · exact norm_smul_inv_norm ha
  · simp [inner_smul_right, h1a]
  · simp [inner_smul_right, h2a]
  · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

theorem c09_equiv : OldestOpen.Listed.r3u10.c09 ↔ OldestOpen.Listed.r3u10.Blind.c09 := by
  constructor
  · intro H A B γ hc h0 h1
    rw [← edist_dist]
    exact (H A B γ hc h0 h1).1
  · intro H A B γ hc h0 h1
    exact ⟨by rw [edist_dist]; exact H A B γ hc h0 h1, (c09_true A B γ hc h0 h1).2⟩

theorem c13_equiv : OldestOpen.Listed.r3u10.c13 ↔ OldestOpen.Listed.r3u10.Blind.c13 := Iff.rfl

theorem c16_equiv : OldestOpen.Listed.r3u10.c16 ↔ OldestOpen.Listed.r3u10.Blind.c16 := Iff.rfl

theorem c26_equiv : OldestOpen.Listed.r3u10.c26 ↔ OldestOpen.Listed.r3u10.Blind.c26 := by
  constructor
  · intro H O u w n r h a b hon hr hh hab hba
    have := H ⟨O, h • n, u, w, r⟩ a b (valid_of O u w n r h hon hr hh) hab hba
    rw [piece_eq] at this
    simpa only [Hb.rect, circ_eq, sarea_eq] using this
  · intro H K φ₁ φ₂ hK h1 h2
    obtain ⟨hon, hpos, hsm⟩ := frame_of K hK
    have := H K.o K.e1 K.e2 _ K.r _ φ₁ φ₂ hon hK.2.2.2.2.2.2 hpos h1 h2
    rw [hsm] at this
    rw [piece_eq]
    simpa only [Hb.rect, circ_eq, sarea_eq] using this

theorem c27_equiv : OldestOpen.Listed.r3u10.c27 ↔ OldestOpen.Listed.r3u10.Blind.c27 := by
  constructor
  · intro H O u w n r h a b hon hr hh hab hba
    have := H ⟨O, h • n, u, w, r⟩ a b (valid_of O u w n r h hon hr hh) hab hba
    rw [piece_eq] at this
    simpa only [Hb.rect, circ_eq, tmeet_eq, sarea_eq] using this
  · intro H K φ₁ φ₂ hK h1 h2
    obtain ⟨hon, hpos, hsm⟩ := frame_of K hK
    have := H K.o K.e1 K.e2 _ K.r _ φ₁ φ₂ hon hK.2.2.2.2.2.2 hpos h1 h2
    rw [hsm] at this
    rw [piece_eq]
    simpa only [Hb.rect, circ_eq, tmeet_eq, sarea_eq] using this

/-- c17: the main statement was rewritten to the independent one's content; the two unfold to each other. -/
theorem c17_equiv : OldestOpen.Listed.r3u10.c17 ↔ OldestOpen.Listed.r3u10.Blind.c17 := Iff.rfl

/-- c18: the main statement was rewritten to the independent one's content; the two unfold to each other. -/
theorem c18_equiv : OldestOpen.Listed.r3u10.c18 ↔ OldestOpen.Listed.r3u10.Blind.c18 := Iff.rfl

/-- c19: the main statement was rewritten to the independent one's content; the two unfold to each other. -/
theorem c19_equiv : OldestOpen.Listed.r3u10.c19 ↔ OldestOpen.Listed.r3u10.Blind.c19 := Iff.rfl

/-- c20: the main statement was rewritten to the independent one's content; the two unfold to each other. -/
theorem c20_equiv : OldestOpen.Listed.r3u10.c20 ↔ OldestOpen.Listed.r3u10.Blind.c20 := Iff.rfl

/-- c21: the main statement was rewritten to the independent one's content; the two unfold to each other. -/
theorem c21_equiv : OldestOpen.Listed.r3u10.c21 ↔ OldestOpen.Listed.r3u10.Blind.c21 := Iff.rfl

/-- c22: the main statement was rewritten to the independent one's content; the two unfold to each other. -/
theorem c22_equiv : OldestOpen.Listed.r3u10.c22 ↔ OldestOpen.Listed.r3u10.Blind.c22 := Iff.rfl

/-- c23: the main statement was rewritten to the independent one's content; the two unfold to each other. -/
theorem c23_equiv : OldestOpen.Listed.r3u10.c23 ↔ OldestOpen.Listed.r3u10.Blind.c23 := Iff.rfl

/-- c24: the main statement was rewritten to the independent one's content; the two unfold to each other. -/
theorem c24_equiv : OldestOpen.Listed.r3u10.c24 ↔ OldestOpen.Listed.r3u10.Blind.c24 := Iff.rfl

end OldestOpen.Listed.r3u10.Fid
