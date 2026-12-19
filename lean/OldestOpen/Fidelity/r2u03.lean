import OldestOpen.Listed.r2u03a
import OldestOpen.Fidelity.r2u03Blind

/-!
# Fidelity check, unit r2u03, half a (Euclid, *Data* 32-56)

`OldestOpen.Listed.r2u03a` and `OldestOpen.Listed.r2u03b` both declare
`OldestOpen.Listed.r2u03.SameForm`, so they cannot be imported together; half b
(*Data* 57-81) is checked in `OldestOpen.Fidelity.r2u03b`.

The main side states "same form" by ratios of sides to one another, the blind side by one scale
factor `k`; `sfm_of_sfb` / `sfb_of_sfm` and `sft_of_sfb` / `sfb_of_sft` carry one to the other when
the sides are positive. "The angles" a drawn line makes (an angle and its supplement) are a set on
the main side and a disjunction on the blind side (`lineAngles_iff`). No `_true` theorem is used.

c07: the main side prolongs beyond the second parallel, the blind side beyond the first; the two parallels
change places. Not proved equivalent (the statements differ): c08-c15 (main: similar under the named correspondence; blind: under some correspondence),
c19 (main lets the second pair of figures have another number of sides).
-/

namespace OldestOpen.Fidelity.r2u03

open EuclideanGeometry OldestOpen.Euclid OldestOpen.Listed.r2u03

/-! ### Helpers -/

private lemma lineAngles_iff (u u' d : Pt) :
    lineAngles u d = lineAngles u' d ↔
      (InnerProductGeometry.angle u d = InnerProductGeometry.angle u' d ∨
        InnerProductGeometry.angle u d = Real.pi - InnerProductGeometry.angle u' d) := by
  rw [lineAngles, lineAngles, InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_right]
  constructor
  · intro h
    have : InnerProductGeometry.angle u d ∈
        ({InnerProductGeometry.angle u' d, Real.pi - InnerProductGeometry.angle u' d} : Set ℝ) :=
      h ▸ Set.mem_insert _ _
    simpa using this
  · rintro (h | h)
    · rw [h]
    · rw [h, sub_sub_cancel, Set.pair_comm]

private lemma sfm_of_sfb {n : ℕ} {P Q : Fin (n + 3) → Pt} (h : Blind.SameForm P Q) : SameForm P Q := by
  obtain ⟨ha, k, hk, hs⟩ := h
  refine ⟨ha, fun i j => ?_⟩
  show Blind.side P i / Blind.side P j = Blind.side Q i / Blind.side Q j
  rw [hs i, hs j, mul_div_mul_left _ _ hk.ne']

private lemma sfb_of_sfm {n : ℕ} {P Q : Fin (n + 3) → Pt} (hP : ∀ i, P i ≠ P (i + 1))
    (hQ : ∀ i, Q i ≠ Q (i + 1)) (h : SameForm P Q) : Blind.SameForm P Q := by
  obtain ⟨ha, hr⟩ := h
  have pP : ∀ i, 0 < Blind.side P i := fun i => dist_pos.2 (hP i)
  have pQ : ∀ i, 0 < Blind.side Q i := fun i => dist_pos.2 (hQ i)
  refine ⟨ha, Blind.side Q 0 / Blind.side P 0, div_pos (pQ 0) (pP 0), fun i => ?_⟩
  have e : Blind.side P i / Blind.side P 0 = Blind.side Q i / Blind.side Q 0 := hr i 0
  rw [div_eq_div_iff (pP 0).ne' (pQ 0).ne'] at e
  rw [div_mul_eq_mul_div, eq_div_iff (pP 0).ne']
  linarith

private lemma tri_sf (a b c a' b' c' : Pt) :
    Blind.SameForm (n := 0) ![a, b, c] ![a', b', c'] ↔
      (∠ b a c = ∠ b' a' c' ∧ ∠ a b c = ∠ a' b' c' ∧ ∠ b c a = ∠ b' c' a') ∧
        ∃ k : ℝ, 0 < k ∧ dist a' b' = k * dist a b ∧ dist b' c' = k * dist b c ∧
          dist c' a' = k * dist c a := by
  have e0 : ((0 : Fin 3) - 1) = 2 := by decide
  have e1 : ((1 : Fin 3) - 1) = 0 := by decide
  have e2 : ((2 : Fin 3) - 1) = 1 := by decide
  have f0 : ((0 : Fin 3) + 1) = 1 := by decide
  have f1 : ((1 : Fin 3) + 1) = 2 := by decide
  have f2 : ((2 : Fin 3) + 1) = 0 := by decide
  constructor
  · rintro ⟨ha, k, hk, hs⟩
    have a0 := ha 0
    have a1 := ha 1
    have a2 := ha 2
    have s0 := hs 0
    have s1 := hs 1
    have s2 := hs 2
    simp only [Blind.vangle, Blind.side, e0, e1, e2, f0, f1, f2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at a0 a1 a2 s0 s1 s2
    refine ⟨⟨?_, a1, a2⟩, k, hk, s0, s1, s2⟩
    rw [angle_comm b a c, angle_comm b' a' c']; exact a0
  · rintro ⟨⟨a0, a1, a2⟩, k, hk, s0, s1, s2⟩
    refine ⟨fun i => ?_, k, hk, fun i => ?_⟩ <;> fin_cases i <;>
      simp only [Blind.vangle, Blind.side, e0, e1, e2, f0, f1, f2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> try assumption
    rw [angle_comm c a b, angle_comm c' a' b']; exact a0

private lemma sft_of_sfb {a b c a' b' c' : Pt} (h : Blind.SameForm (n := 0) ![a, b, c] ![a', b', c']) :
    SameFormTri a b c a' b' c' := by
  obtain ⟨⟨a0, a1, a2⟩, k, hk, s0, s1, s2⟩ := (tri_sf a b c a' b' c').1 h
  refine ⟨a0, a1, a2, ?_, ?_, ?_⟩ <;> (simp only [s0, s1, s2]; rw [mul_div_mul_left _ _ hk.ne'])

private lemma sfb_of_sft {a b c a' b' c' : Pt} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hab' : a' ≠ b') (hbc' : b' ≠ c') (hca' : c' ≠ a') (h : SameFormTri a b c a' b' c') :
    Blind.SameForm (n := 0) ![a, b, c] ![a', b', c'] := by
  obtain ⟨a0, a1, a2, r1, r2, r3⟩ := h
  have p1 := dist_pos.2 hab
  have p2 := dist_pos.2 hbc
  have p3 := dist_pos.2 hca
  have p1' := dist_pos.2 hab'
  have p2' := dist_pos.2 hbc'
  have p3' := dist_pos.2 hca'
  rw [div_eq_div_iff p2.ne' p2'.ne'] at r1
  rw [div_eq_div_iff p1.ne' p1'.ne'] at r3
  refine (tri_sf a b c a' b' c').2 ⟨⟨a0, a1, a2⟩, dist a' b' / dist a b, div_pos p1' p1, ?_, ?_, ?_⟩ <;>
    rw [div_mul_eq_mul_div, eq_div_iff p1.ne'] <;> linarith

private lemma ai_ne {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  have hi : Function.Injective ![a, b, c] := h.injective
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact absurd (hi (a₁ := 0) (a₂ := 1) (by simp [e])) (by decide)
  · exact absurd (hi (a₁ := 1) (a₂ := 2) (by simp [e])) (by decide)
  · exact absurd (hi (a₁ := 2) (a₂ := 0) (by simp [e])) (by decide)

private lemma sft_iff {a b c a' b' c' : Pt} (h : AffineIndependent ℝ ![a, b, c])
    (h' : AffineIndependent ℝ ![a', b', c']) :
    SameFormTri a b c a' b' c' ↔ Blind.SameForm (n := 0) ![a, b, c] ![a', b', c'] := by
  obtain ⟨n1, n2, n3⟩ := ai_ne h
  obtain ⟨n1', n2', n3'⟩ := ai_ne h'
  exact ⟨sfb_of_sft n1 n2 n3 n1' n2' n3', sft_of_sfb⟩

private lemma poly_ne {n : ℕ} {P : Fin (n + 3) → Pt} (hP : ConvexPolygon P) : ∀ i, P i ≠ P (i + 1) :=
  fun i => (hP i).1

private lemma sub_tri_ne {n : ℕ} {P : Fin (n + 3) → Pt} (hP : ConvexPolygon P) (i : Fin (n + 3))
    (h1 : 1 ≤ i.val) (h2 : i.val + 1 < n + 3) : P 0 ≠ P i ∧ P i ≠ P (i + 1) ∧ P (i + 1) ≠ P 0 := by
  have hi0 : (0 : Fin (n + 3)) ≠ i := by
    intro e; rw [← e] at h1; simp at h1
  have hi1 : (0 : Fin (n + 3)) ≠ i + 1 := by
    intro e
    have hv := congrArg Fin.val e
    rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simp; omega)] at hv
    simp at hv
  have hs := (hP i).2 0 0 hi0 hi1 hi0 hi1
  have hn : P 0 ∉ line[ℝ, P i, P (i + 1)] := hs.left_notMem
  refine ⟨fun e => hn ?_, (hP i).1, fun e => hn ?_⟩
  · rw [e]; exact left_mem_affineSpan_pair ℝ _ _
  · rw [← e]; exact right_mem_affineSpan_pair ℝ _ _

private lemma refl_inner (v d : Pt) (hdd : inner ℝ d d ≠ 0) :
    inner ℝ (v - (2 * inner ℝ v d / inner ℝ d d) • d) d = - inner ℝ v d ∧
      inner ℝ (v - (2 * inner ℝ v d / inner ℝ d d) • d) (v - (2 * inner ℝ v d / inner ℝ d d) • d) =
        inner ℝ v v := by
  constructor
  · simp only [inner_sub_left, real_inner_smul_left]; field_simp; ring
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm d v]
    field_simp; ring

/-! ### Equivalences -/

theorem c01_equiv : OldestOpen.Listed.r2u03.c01 ↔ Blind.c01 := by
  constructor
  · intro h p₁ q₁ p₂ q₂ ⟨h1, h2, h3, h4⟩ X Y X' Y' hX hY hX' hY' hd
    refine h p₁ q₁ p₂ q₂ h1 h2 h3 h4 X Y X' Y' hX hY hX' hY' ?_
    exact (lineAngles_iff _ _ _).2 (Or.inl hd)
  · intro h a₁ a₂ b₁ b₂ h1 h2 h3 h4 P Q P' Q' hP hQ hP' hQ' hl
    rcases (lineAngles_iff _ _ _).1 hl with e | e
    · exact h a₁ a₂ b₁ b₂ ⟨h1, h2, h3, h4⟩ P Q P' Q' hP hQ hP' hQ' e
    · have hd0 : a₂ - a₁ ≠ 0 := sub_ne_zero.2 h1.symm
      have hdd : inner ℝ (a₂ - a₁) (a₂ - a₁) ≠ 0 := inner_self_ne_zero.2 hd0
      obtain ⟨hwd, hww⟩ := refl_inner (Q' - P') (a₂ - a₁) hdd
      obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * inner ℝ (Q' - P') (a₂ - a₁) / inner ℝ (a₂ - a₁) (a₂ - a₁) := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w : Pt, w = Q' - P' - c • (a₂ - a₁) := ⟨_, rfl⟩
      rw [← hc, ← hw] at hwd hww
      set d : Pt := a₂ - a₁ with hd
      set v : Pt := Q' - P' with hv
      have hnorm : ‖w‖ = ‖v‖ := by
        have h1' : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hww]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1'
      have hang : InnerProductGeometry.angle w d = Real.pi - InnerProductGeometry.angle v d := by
        unfold InnerProductGeometry.angle
        rw [hwd, hnorm, neg_div, Real.arccos_neg]
      have hdir : d ∈ (line[ℝ, b₁, b₂]).direction := by
        rw [← h3.direction_eq, direction_affineSpan]
        exact vsub_rev_mem_vectorSpan_pair ℝ a₁ a₂
      have hY : P' + w ∈ line[ℝ, b₁, b₂] := by
        have : P' + w = (-c) • d +ᵥ Q' := by
          rw [vadd_eq_add, hw, hv]; simp only [neg_smul]; abel
        rw [this]
        exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ hdir) hQ'
      have := h a₁ a₂ b₁ b₂ ⟨h1, h2, h3, h4⟩ P Q P' (P' + w) hP hQ hP' hY ?_
      · rw [this, dist_self_add_right, hnorm, hv, dist_comm, dist_eq_norm]
      · show InnerProductGeometry.angle (Q - P) (a₂ - a₁) =
          InnerProductGeometry.angle (P' + w - P') (a₂ - a₁)
        rw [add_sub_cancel_left, ← hd, hang, e]

theorem c02_equiv : OldestOpen.Listed.r2u03.c02 ↔ Blind.c02 := by
  constructor
  · intro h p₁ q₁ p₂ q₂ ⟨h1, h2, h3, h4⟩ X Y X' Y' hX hY hX' hY' hd
    exact (lineAngles_iff _ _ _).1 (h p₁ q₁ p₂ q₂ h1 h2 h3 h4 X Y X' Y' hX hY hX' hY' hd)
  · intro h a₁ a₂ b₁ b₂ h1 h2 h3 h4 P Q P' Q' hP hQ hP' hQ' hd
    exact (lineAngles_iff _ _ _).2 (h a₁ a₂ b₁ b₂ ⟨h1, h2, h3, h4⟩ P Q P' Q' hP hQ hP' hQ' hd)

theorem c03_equiv : OldestOpen.Listed.r2u03.c03 ↔ Blind.c03 := by
  constructor
  · intro h p₁ q₁ p₂ q₂ A ⟨h1, h2, h3, h4⟩ hA1 hA2 X Y X' Y' hX hY hX' hY' hc hc'
    exact h p₁ q₁ p₂ q₂ h1 h2 h3 h4 A hA1 hA2 X Y X' Y' hX hY hc hX' hY' hc'
  · intro h a₁ a₂ b₁ b₂ h1 h2 h3 h4 E hE1 hE2 P Q P' Q' hP hQ hc hP' hQ' hc'
    exact h a₁ a₂ b₁ b₂ E ⟨h1, h2, h3, h4⟩ hE1 hE2 P Q P' Q' hP hQ hP' hQ' hc hc'

theorem c04_equiv : OldestOpen.Listed.r2u03.c04 ↔ Blind.c04 := by
  constructor
  · intro h p q A hpq hA r _ Y Z Y' Z' hY hY' hs hs' e e'
    exact h p q A hpq hA Y Z Y' Z' hY hY' hs hs' (e.trans e'.symm)
  · intro h a₁ a₂ E h1 hE P X P' X' hP hP' hs hs' e
    exact h a₁ a₂ E h1 hE _ (div_pos (dist_pos.2 hs.left_ne) (dist_pos.2 hs.ne_right))
      P X P' X' hP hP' hs hs' rfl e.symm

theorem c05_equiv : OldestOpen.Listed.r2u03.c05 ↔ Blind.c05 := by
  constructor
  · intro h p q A hpq hA r _ Y E Y' E' hY hY' hS hS' h1 h2
    exact h p q A hpq hA Y E Y' E' hY hY' hS hS' (h1.trans h2.symm)
  · intro h a₁ a₂ A ha hA P E P' E' hP hP' hS hS' hr
    exact h a₁ a₂ A ha hA _ (div_pos (dist_pos.2 hS.ne_left) (dist_pos.2 hS.ne_right)) P E P' E' hP hP' hS hS'
      rfl hr.symm

theorem c07_equiv : OldestOpen.Listed.r2u03.c07 ↔ Blind.c07 := by
  constructor
  · intro h p₁ q₁ p₂ q₂ hpp r _ X Y W X' Y' W' hX hY hX' hY' hS hS' h1 h2
    obtain ⟨n1, n2, hpar, hne⟩ := hpp
    have e := h p₂ q₂ p₁ q₁ n2 n1 hpar.symm (Ne.symm hne) Y X W Y' X' W' hY hX hS.symm hY' hX' hS'.symm
      (by rw [dist_comm Y X, dist_comm Y' X', h1, h2])
    rwa [← hpar.direction_eq] at e
  · intro h a₁ a₂ b₁ b₂ n1 n2 hpar hne P Q X P' Q' X' hP hQ hS hP' hQ' hS' hr
    have e := h b₁ b₂ a₁ a₂ ⟨n2, n1, hpar.symm, Ne.symm hne⟩ (dist Q X / dist P Q)
      (div_pos (dist_pos.2 hS.ne_right) (dist_pos.2 hS.left_ne)) Q P X Q' P' X' hQ hP hQ' hP' hS.symm hS'.symm
      (by rw [dist_comm Q P]) (by rw [dist_comm Q' P', hr])
    rwa [← hpar.direction_eq] at e

theorem c06_equiv : OldestOpen.Listed.r2u03.c06 ↔ Blind.c06 := by
  constructor
  · intro h p₁ q₁ p₂ q₂ ⟨h1, h2, h3, h4⟩ r _ X Y Z X' Y' Z' hX hY hX' hY' hs hs' e e'
    exact h p₁ q₁ p₂ q₂ h1 h2 h3 h4 X Y Z X' Y' Z' hX hY hs hX' hY' hs' (e.trans e'.symm)
  · intro h a₁ a₂ b₁ b₂ h1 h2 h3 h4 P Q X P' Q' X' hP hQ hs hP' hQ' hs' e
    exact h a₁ a₂ b₁ b₂ ⟨h1, h2, h3, h4⟩ _ (div_pos (dist_pos.2 hs.left_ne) (dist_pos.2 hs.ne_right))
      P Q X P' Q' X' hP hQ hP' hQ' hs hs' rfl e.symm

theorem c16_equiv : OldestOpen.Listed.r2u03.c16 ↔ Blind.c16 := by
  constructor
  · intro h n P Q hP hQ hs i h1 h2
    have hP' : ConvexPolygon P := hP
    have hQ' : ConvexPolygon Q := hQ
    have := h n P Q hP hQ (sfm_of_sfb hs) i h1 (by omega)
    obtain ⟨n1, n2, n3⟩ := sub_tri_ne hP' i h1 (by omega)
    obtain ⟨n1', n2', n3'⟩ := sub_tri_ne hQ' i h1 (by omega)
    exact sfb_of_sft n1 n2 n3 n1' n2' n3' this
  · intro h n P Q hP hQ hs i h1 h2
    exact sft_of_sfb (h n P Q hP hQ (sfb_of_sfm (poly_ne hP) (poly_ne hQ) hs) i h1 (by omega))

theorem c17_equiv : OldestOpen.Listed.r2u03.c17 ↔ Blind.c17 := by
  constructor
  · intro h a b c d a' b' c' d' t1 t2 t1' t2' s1 s2
    exact h a b c d a' b' c' d' t1 t2 t1' t2' ((sft_iff t1 t1').2 s1) ((sft_iff t2 t2').2 s2)
  · intro h A B X Y A' B' X' Y' t1 t2 t1' t2' s1 s2
    exact h A B X Y A' B' X' Y' t1 t2 t1' t2' ((sft_iff t1 t1').1 s1) ((sft_iff t2 t2').1 s2)

theorem c18_equiv : OldestOpen.Listed.r2u03.c18 ↔ Blind.c18 := by
  constructor
  · intro h n m P P' Q Q' hP hP' hQ hQ' e1 e2 e3 e4 s1 s2
    exact h n m P P' Q Q' hP hP' hQ hQ' e1 e2 e3 e4 (sfm_of_sfb s1) (sfm_of_sfb s2)
  · intro h n m P P' Q Q' hP hP' hQ hQ' e1 e2 e3 e4 s1 s2
    exact h n m P P' Q Q' hP hP' hQ hQ' e1 e2 e3 e4 (sfb_of_sfm (poly_ne hP) (poly_ne hP') s1)
      (sfb_of_sfm (poly_ne hQ) (poly_ne hQ') s2)

theorem c20_equiv : OldestOpen.Listed.r2u03.c20 ↔ Blind.c20 := by
  constructor
  · intro h n m P P' Q Q' hP hP' hQ hQ' s1 s2
    exact h n m P P' Q Q' hP hP' hQ hQ' (sfm_of_sfb s1) (sfm_of_sfb s2)
  · intro h n m P P' Q Q' hP hP' hQ hQ' s1 s2
    exact h n m P P' Q Q' hP hP' hQ hQ' (sfb_of_sfm (poly_ne hP) (poly_ne hP') s1)
      (sfb_of_sfm (poly_ne hQ) (poly_ne hQ') s2)

theorem c21_equiv : OldestOpen.Listed.r2u03.c21 ↔ Blind.c21 := by
  constructor
  · intro h n P P' hP hP' s
    exact h n P P' hP hP' (sfm_of_sfb s)
  · intro h n P P' hP hP' s
    exact h n P P' hP hP' (sfb_of_sfm (poly_ne hP) (poly_ne hP') s)

theorem c22_equiv : OldestOpen.Listed.r2u03.c22 ↔ Blind.c22 := by
  constructor
  · intro h n m P P' Q Q' hP hP' hQ hQ' s1 s2
    exact h n m P P' Q Q' hP hP' hQ hQ' (sfm_of_sfb s1) (sfm_of_sfb s2)
  · intro h n m P P' Q Q' hP hP' hQ hQ' s1 s2
    exact h n m P P' Q Q' hP hP' hQ hQ' (sfb_of_sfm (poly_ne hP) (poly_ne hP') s1)
      (sfb_of_sfm (poly_ne hQ) (poly_ne hQ') s2)

theorem c23_equiv : OldestOpen.Listed.r2u03.c23 ↔ Blind.c23 := by
  constructor
  · intro h n m P P' Q Q' hP hP' hQ hQ' s1 s2
    exact h n m P P' Q Q' hP hP' hQ hQ' (sfm_of_sfb s1) (sfm_of_sfb s2)
  · intro h n m P P' Q Q' hP hP' hQ hQ' s1 s2
    exact h n m P P' Q Q' hP hP' hQ hQ' (sfb_of_sfm (poly_ne hP) (poly_ne hP') s1)
      (sfb_of_sfm (poly_ne hQ) (poly_ne hQ') s2)

theorem c24_equiv : OldestOpen.Listed.r2u03.c24 ↔ Blind.c24 := by
  constructor
  · intro h n P P' hP hP' s
    exact h n P P' hP hP' (sfm_of_sfb s)
  · intro h n P P' hP hP' s
    exact h n P P' hP hP' (sfb_of_sfm (poly_ne hP) (poly_ne hP') s)

theorem c25_equiv : OldestOpen.Listed.r2u03.c25 ↔ Blind.c25 := by
  constructor
  · intro h a b c d e f g k ⟨p1, q1⟩ ⟨p2, q2⟩ hang X hX hr
    exact h a b c d e f g k p1 (sub_eq_iff_eq_add'.1 q1) p2 (sub_eq_iff_eq_add'.1 q2) hang X hX hr
  · intro h A B C D A' B' C' D' p1 q1 p2 q2 hang x hx hr
    exact h A B C D A' B' C' D' ⟨p1, sub_eq_iff_eq_add'.2 q1⟩ ⟨p2, sub_eq_iff_eq_add'.2 q2⟩ hang x hx hr

end OldestOpen.Fidelity.r2u03
