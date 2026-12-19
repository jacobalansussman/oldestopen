import OldestOpen.Listed.r3u52a
import OldestOpen.Listed.r3u52b
import OldestOpen.Fidelity.r3u52Blind

/-!
# Unit r3u52: equivalence of the main and the blind statements

For each entry where both sides say the same thing, `<name>_equiv` turns one statement into the other.
Entries whose two statements differ in content, or whose encodings could not be bridged here (circumference as
`2πr` against `μH[1]`, solids in `ℝ × Pt` against `EuclideanSpace ℝ (Fin 3)`), have no theorem here (see the
unit's fidelity report).
-/

namespace OldestOpen.Fidelity.r3u52

open OldestOpen.Euclid EuclideanGeometry Real Pointwise
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2 affInd_iff mem_line_det inner2)
open OldestOpen.Euclid.BookI.Prop47to48Aux (dist_sq_coord angle_eq_pi_div_two_iff_coord area_square_on
  exists_square_on vertices_eq)


lemma ai_swap {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : AffineIndependent ℝ ![b, a, c] := by
  rw [affInd_iff] at *; simp only [det2, PiLp.sub_apply] at *
  intro h'; apply h; linear_combination -h'

lemma ai_rot {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : AffineIndependent ℝ ![b, c, a] := by
  rw [affInd_iff] at *; simp only [det2, PiLp.sub_apply] at *
  intro h'; apply h; linear_combination h'

lemma ai_ne12 {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : b ≠ c := by
  intro e; subst e; apply affInd_iff.1 h; simp only [det2, PiLp.sub_apply]; ring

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

/-- A right angle at `b` in a triangle, against two non-degenerate perpendicular legs. -/
lemma right_iff (a b c : Pt) : (AffineIndependent ℝ ![a, b, c] ∧ ∠ a b c = π / 2) ↔
    (a ≠ b ∧ c ≠ b ∧ inner ℝ (a - b) (c - b) = 0) := by
  rw [affInd_iff, angle_eq_pi_div_two_iff_coord, inner2]
  simp only [det2, PiLp.sub_apply]
  constructor
  · rintro ⟨hd, hp⟩
    refine ⟨?_, ?_, hp⟩ <;> rintro rfl <;> apply hd <;> ring
  · rintro ⟨hab, hcb, hp⟩
    refine ⟨?_, hp⟩
    intro hd
    have h1 : 0 < (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
      have := dist_pos.2 hab; rw [← dist_sq_coord]; positivity
    have h2 : 0 < (c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2 := by
      have := dist_pos.2 hcb; rw [← dist_sq_coord]; positivity
    have hdet : (a 0 - b 0) * (c 1 - b 1) - (a 1 - b 1) * (c 0 - b 0) = 0 := by
      linear_combination -hd
    have key : ((a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1)) ^ 2 +
        ((a 0 - b 0) * (c 1 - b 1) - (a 1 - b 1) * (c 0 - b 0)) ^ 2 =
        ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) * ((c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2) := by ring
    rw [hp, hdet] at key
    nlinarith [mul_pos h1 h2]

theorem c03_equiv : OldestOpen.Listed.r3u52.c03 ↔ OldestOpen.Listed.r3u52.Blind.c03 := by
  constructor
  · intro h a b c hT
    obtain ⟨h1, h2, h3⟩ := h a b c hT
    refine ⟨?_, ?_, ?_⟩ <;> linarith [dist_comm a b, dist_comm b c, dist_comm a c]
  · intro h A B C hT
    obtain ⟨h1, h2, h3⟩ := h A B C hT
    refine ⟨?_, ?_, ?_⟩ <;> linarith [dist_comm A B, dist_comm B C, dist_comm A C]

theorem c04_equiv : OldestOpen.Listed.r3u52.c04 ↔ OldestOpen.Listed.r3u52.Blind.c04 := by
  constructor
  · intro h a b c hT hR
    obtain ⟨D, E, hs1⟩ := exists_square_on a c
    obtain ⟨F, G, hs2⟩ := exists_square_on a b
    obtain ⟨H, K, hs3⟩ := exists_square_on b c
    have := h b a c D E F G H K (ai_swap hT) hR hs1 hs2 hs3
    rw [area_square_on hs1, area_square_on hs2, area_square_on hs3] at this
    (rw [dist_comm a b] at *; linarith)
  · intro h A B C D E F G H K hT hR hs1 hs2 hs3
    rw [area_square_on hs1, area_square_on hs2, area_square_on hs3]
    have := h B A C (ai_swap hT) hR
    (rw [dist_comm A B] at *; linarith)

theorem c06_equiv : OldestOpen.Listed.r3u52.c06 ↔ OldestOpen.Listed.r3u52.Blind.c06 := by
  constructor
  · intro h O r hr
    obtain ⟨v, hv⟩ := exists_norm_eq Pt (show (0 : ℝ) ≤ 2 * r by linarith)
    obtain ⟨X', Y', hs⟩ := exists_square_on O (O + v)
    have hd : dist O (O + v) = 2 * r := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, hv]
    have := h O r hr O X' Y' (O + v) hd hs
    rwa [area_square_on hs, hd] at this
  · intro h O r hr X X' Y' Y hd hs
    rw [area_square_on hs, hd]
    exact h O r hr

theorem c08_equiv : OldestOpen.Listed.r3u52.c08 ↔ OldestOpen.Listed.r3u52.Blind.c08 := by
  constructor
  · intro h a b c hT hR
    have := h b a c (ai_swap hT) hR
    (rw [dist_comm a b] at *; linarith)
  · intro h A B C hT hR
    have := h B A C (ai_swap hT) hR
    (rw [dist_comm A B] at *; linarith)

theorem c09_equiv : OldestOpen.Listed.r3u52.c09 ↔ OldestOpen.Listed.r3u52.Blind.c09 := Iff.rfl

theorem c10_equiv : OldestOpen.Listed.r3u52.c10 ↔ OldestOpen.Listed.r3u52.Blind.c10 := Iff.rfl

theorem c11_equiv : OldestOpen.Listed.r3u52.c11 ↔ OldestOpen.Listed.r3u52.Blind.c11 := by
  constructor
  · intro h a b c hT he
    rw [← he.1]; exact h a b c hT he.1 he.2
  · intro h A B C hT h1 h2
    rw [h1]; exact h A B C hT ⟨h1, h2⟩

theorem c12_equiv : OldestOpen.Listed.r3u52.c12 ↔ OldestOpen.Listed.r3u52.Blind.c12 := by
  constructor
  · intro h a b c hT he
    obtain ⟨H, hH, hp⟩ := foot_exists a b c (ai_ne12 hT)
    show Metric.infDist a (line[ℝ, b, c] : Set Pt) = _
    rw [infDist_foot (ai_ne12 hT) hH hp]
    exact h a b c H hT he.1 he.2 hH hp
  · intro h A B C H hT h1 h2 hH hp
    rw [← infDist_foot (ai_ne12 hT) hH hp]
    exact h A B C hT ⟨h1, h2⟩

lemma scal_swap {a b c : Pt} (h : OldestOpen.Listed.r3u52.Blind.Scal a b c) : OldestOpen.Listed.r3u52.Blind.Scal b a c := by
  obtain ⟨s1, s2, s3⟩ := h
  exact ⟨by rw [dist_comm b a, dist_comm a c]; exact s3.symm,
    by rw [dist_comm a c, dist_comm c b]; exact s2.symm,
    by rw [dist_comm c b, dist_comm b a]; exact s1.symm⟩

lemma acute_swap {a b c : Pt} (h : OldestOpen.Listed.r3u52.Blind.Acute a b c) : OldestOpen.Listed.r3u52.Blind.Acute b a c := by
  obtain ⟨g1, g2, g3⟩ := h
  exact ⟨g2, g1, by rw [angle_comm]; exact g3⟩

theorem c14_equiv : OldestOpen.Listed.r3u52.c14 ↔ OldestOpen.Listed.r3u52.Blind.c14 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a b c hT hS hA
      obtain ⟨s1, s2, s3⟩ := scal_swap hS
      have := (h b a c (ai_swap hT) s1 s2 s3).1 (acute_swap hA)
      (rw [dist_comm a b] at *; linarith)
    · intro a b c hT hS hO
      obtain ⟨s1, s2, s3⟩ := scal_swap hS
      have := (h b a c (ai_swap hT) s1 s2 s3).2 hO
      (rw [dist_comm a b] at *; linarith)
  · rintro ⟨h1, h2⟩ A B C hT s1 s2 s3
    have hS : OldestOpen.Listed.r3u52.Blind.Scal B A C := scal_swap ⟨s1, s2, s3⟩
    refine ⟨fun hA => ?_, fun hO => ?_⟩
    · have := h1 B A C (ai_swap hT) hS (acute_swap hA)
      (rw [dist_comm A B] at *; linarith)
    · have := h2 B A C (ai_swap hT) hS hO
      (rw [dist_comm A B] at *; linarith)

theorem c15_equiv : OldestOpen.Listed.r3u52.c15 ↔ OldestOpen.Listed.r3u52.Blind.c15 := Iff.rfl

theorem c17_equiv : OldestOpen.Listed.r3u52.c17 ↔ OldestOpen.Listed.r3u52.Blind.c17 := by
  have hIso : ∀ A B C : Pt, OldestOpen.Listed.r3u52.Ha.sideKind A B C .iso ↔ OldestOpen.Listed.r3u52.Blind.Isos A B C := by
    intro A B C; simp only [OldestOpen.Listed.r3u52.Ha.sideKind, OldestOpen.Listed.r3u52.Blind.Isos, OldestOpen.Listed.r3u52.Blind.Equi, OldestOpen.Listed.r3u52.Blind.Scal]; tauto
  have hacute : ∀ A B C : Pt, ¬ OldestOpen.Listed.r3u52.Blind.Right A B C → ¬ OldestOpen.Listed.r3u52.Blind.Obtuse A B C → OldestOpen.Listed.r3u52.Blind.Acute A B C := by
    intro A B C h1 h2
    simp only [OldestOpen.Listed.r3u52.Blind.Right, OldestOpen.Listed.r3u52.Blind.Obtuse, not_or, not_lt] at h1 h2
    exact ⟨lt_of_le_of_ne h2.1 h1.1, lt_of_le_of_ne h2.2.1 h1.2.1, lt_of_le_of_ne h2.2.2 h1.2.2⟩
  have hRA : ∀ A B C : Pt, OldestOpen.Listed.r3u52.Blind.Right A B C → ¬ OldestOpen.Listed.r3u52.Blind.Acute A B C := by
    rintro A B C (h | h | h) ⟨g1, g2, g3⟩ <;> linarith
  have hOA : ∀ A B C : Pt, OldestOpen.Listed.r3u52.Blind.Obtuse A B C → ¬ OldestOpen.Listed.r3u52.Blind.Acute A B C := by
    rintro A B C (h | h | h) ⟨g1, g2, g3⟩ <;> linarith
  have hEI : ∀ A B C : Pt, OldestOpen.Listed.r3u52.Blind.Equi A B C → ¬ OldestOpen.Listed.r3u52.Blind.Isos A B C := fun _ _ _ h hi => hi.1 h
  have hES : ∀ A B C : Pt, OldestOpen.Listed.r3u52.Blind.Equi A B C → ¬ OldestOpen.Listed.r3u52.Blind.Scal A B C := by
    rintro A B C ⟨e1, -⟩ ⟨s1, -, -⟩; exact s1 e1
  unfold OldestOpen.Listed.r3u52.c17 OldestOpen.Listed.r3u52.Blind.c17
  constructor
  · intro h
    have mem := fun k => Set.ext_iff.1 h k
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff] at mem
    obtain ⟨A1, B1, C1, t1, s1, a1⟩ := (mem (.equi, .acute)).2 (by simp)
    obtain ⟨A2, B2, C2, t2, s2, a2⟩ := (mem (.iso, .right)).2 (by simp)
    obtain ⟨A3, B3, C3, t3, s3, a3⟩ := (mem (.iso, .obtuse)).2 (by simp)
    obtain ⟨A4, B4, C4, t4, s4, a4⟩ := (mem (.iso, .acute)).2 (by simp)
    obtain ⟨A5, B5, C5, t5, s5, a5⟩ := (mem (.scal, .right)).2 (by simp)
    obtain ⟨A6, B6, C6, t6, s6, a6⟩ := (mem (.scal, .obtuse)).2 (by simp)
    obtain ⟨A7, B7, C7, t7, s7, a7⟩ := (mem (.scal, .acute)).2 (by simp)
    refine ⟨?_, ⟨A1, B1, C1, t1, s1⟩, ⟨A2, B2, C2, t2, (hIso _ _ _).1 s2, a2⟩,
      ⟨A3, B3, C3, t3, (hIso _ _ _).1 s3, a3⟩, ⟨A4, B4, C4, t4, (hIso _ _ _).1 s4, a4⟩,
      ⟨A5, B5, C5, t5, s5, a5⟩, ⟨A6, B6, C6, t6, s6, a6⟩, ⟨A7, B7, C7, t7, s7, a7⟩⟩
    intro a b c hT
    have ang : OldestOpen.Listed.r3u52.Blind.Right a b c ∨ OldestOpen.Listed.r3u52.Blind.Obtuse a b c ∨ OldestOpen.Listed.r3u52.Blind.Acute a b c := by
      by_cases hR : OldestOpen.Listed.r3u52.Blind.Right a b c
      · exact Or.inl hR
      by_cases hO : OldestOpen.Listed.r3u52.Blind.Obtuse a b c
      · exact Or.inr (Or.inl hO)
      exact Or.inr (Or.inr (hacute _ _ _ hR hO))
    by_cases hE : OldestOpen.Listed.r3u52.Blind.Equi a b c
    · left; refine ⟨hE, ?_⟩
      rcases ang with hR | hO | hA
      · have := (mem (.equi, .right)).1 ⟨a, b, c, hT, hE, hR⟩; simp at this
      · have := (mem (.equi, .obtuse)).1 ⟨a, b, c, hT, hE, hO⟩; simp at this
      · exact hA
    by_cases hS : OldestOpen.Listed.r3u52.Blind.Scal a b c
    · exact Or.inr (Or.inr ⟨hS, ang⟩)
    · exact Or.inr (Or.inl ⟨⟨hE, hS⟩, ang⟩)
  · rintro ⟨hc, e1, e2, e3, e4, e5, e6, e7⟩
    ext ⟨s, a⟩
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨A, B, C, hT, hs, ha⟩
      cases s <;> cases a <;> simp
      all_goals
        rcases hc A B C hT with ⟨-, hac⟩ | ⟨hi, -⟩ | ⟨hsc, -⟩
        · first | exact hRA _ _ _ ha hac | exact hOA _ _ _ ha hac
        · exact hEI _ _ _ hs hi
        · exact hES _ _ _ hs hsc
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · obtain ⟨A, B, C, t, s⟩ := e1
        refine ⟨A, B, C, t, s, ?_⟩
        rcases hc A B C t with ⟨-, hac⟩ | ⟨hi, -⟩ | ⟨hsc, -⟩
        · exact hac
        · exact absurd hi (hEI _ _ _ s)
        · exact absurd hsc (hES _ _ _ s)
      · obtain ⟨A, B, C, t, s, a⟩ := e2; exact ⟨A, B, C, t, (hIso _ _ _).2 s, a⟩
      · obtain ⟨A, B, C, t, s, a⟩ := e3; exact ⟨A, B, C, t, (hIso _ _ _).2 s, a⟩
      · obtain ⟨A, B, C, t, s, a⟩ := e4; exact ⟨A, B, C, t, (hIso _ _ _).2 s, a⟩
      · obtain ⟨A, B, C, t, s, a⟩ := e5; exact ⟨A, B, C, t, s, a⟩
      · obtain ⟨A, B, C, t, s, a⟩ := e6; exact ⟨A, B, C, t, s, a⟩
      · obtain ⟨A, B, C, t, s, a⟩ := e7; exact ⟨A, B, C, t, s, a⟩

theorem c22_equiv : OldestOpen.Listed.r3u52.c22 ↔ OldestOpen.Listed.r3u52.Blind.c22 := by
  have hm : ∀ a b : Pt, midpoint ℝ a b = a + (1 / 2 : ℝ) • (b - a) := by
    intro a b; ext i
    rw [midpoint_eq_smul_add]
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, invOf_eq_inv]; ring
  have hang : ∀ a b d : Pt, ∠ d a b = π / 2 ↔ inner ℝ (b - a) (d - a) = 0 := by
    intro a b d; rw [angle_eq_pi_div_two_iff_coord, inner2]
    simp only [PiLp.sub_apply]; constructor <;> intro h <;> linear_combination h
  constructor
  · intro h a b c d hab h16 h12 hp hc
    intro e
    have := h a b c d e ((hang a b d).2 hp) h16 h12 hc (hm a b)
    exact this
  · intro h A B C D E hA h16 h12 hc hE
    subst hE
    have hab : A ≠ B := by rintro rfl; simp at h16
    have := h A B C D hab h16 h12 ((hang A B D).1 hA) hc
    simp only at this
    rwa [hm] at this

theorem c24_equiv : OldestOpen.Listed.r3u52.c24 ↔ OldestOpen.Listed.r3u52.Blind.c24 := by
  constructor
  · intro h o u r t hu ht hr
    exact h o u r t (by linarith) hu ht hr
  · intro h O u r δ _ hu hδ hr
    exact h O u r δ hu hδ hr

lemma rect_eq (A B D : Pt) :
    OldestOpen.Listed.r3u52.Hb.rectReg A B D = convexHull ℝ ({A, B, B + D - A, D} : Set Pt) := by
  have e1 : A + (B - A) = B := by abel
  have e2 : A + (B - A) + (D - A) = B + D - A := by abel
  have e3 : A + (D - A) = D := by abel
  have hpar : convexHull ℝ (({0, B - A} : Set Pt) + ({0, D - A} : Set Pt)) =
      parallelepiped ℝ ![B - A, D - A] := by
    rw [parallelepiped_eq_convexHull, Fin.sum_univ_two]
    simp
  have hset : ({A, B, B + D - A, D} : Set Pt) = A +ᵥ (({0, B - A} : Set Pt) + ({0, D - A} : Set Pt)) := by
    rw [← vertices_eq, e2, e1, e3]
  rw [hset, convexHull_vadd, hpar]
  ext X
  rw [Set.mem_vadd_set]
  simp only [mem_parallelepiped_iff, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, vadd_eq_add, OldestOpen.Listed.r3u52.Hb.rectReg, Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨s • (B - A) + t • (D - A), ⟨![s, t], ⟨fun i => ?_, fun i => ?_⟩, by simp⟩, by abel⟩
    · fin_cases i <;> simp [hs.1, ht.1]
    · fin_cases i <;> simp [hs.2, ht.2]
  · rintro ⟨y, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t 0, ⟨ht.1 0, ht.2 0⟩, t 1, ⟨ht.1 1, ht.2 1⟩, by abel⟩

lemma inscR_iff (A B D O : Pt) (r : ℝ) :
    OldestOpen.Listed.r3u52.Hb.InscribedRect A B (B + D - A) D O r ↔ OldestOpen.Listed.r3u52.Blind.InscQ A B (B + D - A) D O r := by
  unfold OldestOpen.Listed.r3u52.Hb.InscribedRect OldestOpen.Listed.r3u52.Blind.InscQ OldestOpen.Listed.r3u52.Blind.quad
  rw [rect_eq]
  simp only [Set.Nonempty, Set.mem_inter_iff, Metric.mem_sphere]

theorem c32_equiv : OldestOpen.Listed.r3u52.c32 ↔ OldestOpen.Listed.r3u52.Blind.c32 := by
  constructor
  · rintro h a b c d ⟨hab, had, hp, hc⟩ h4 h3
    have hc' : c = b + d - a := by
      rw [← sub_eq_zero, show c - (b + d - a) = (c - b) - (d - a) by abel, hc, sub_self]
    subst hc'
    obtain ⟨⟨O, r, hI⟩, h2⟩ := h a b (b + d - a) d hp rfl h4 h3
    exact ⟨⟨O, r, (inscR_iff _ _ _ _ _).1 hI, h2 O r hI⟩,
      fun o r hI => h2 o r ((inscR_iff _ _ _ _ _).2 hI)⟩
  · intro h A B C D hp hC h4 h3
    subst hC
    have hab : A ≠ B := by rintro rfl; simp at h4
    have had : A ≠ D := by rintro rfl; simp at h3
    obtain ⟨⟨O, r, hI, -⟩, h2⟩ := h A B (B + D - A) D ⟨hab, had, hp, by abel⟩ h4 h3
    exact ⟨⟨O, r, (inscR_iff _ _ _ _ _).2 hI⟩, fun O r hI => h2 O r ((inscR_iff _ _ _ _ _).1 hI)⟩

theorem c33_equiv : OldestOpen.Listed.r3u52.c33 ↔ OldestOpen.Listed.r3u52.Blind.c33 := by
  constructor
  · intro h a b c d hT hR hd hp
    obtain ⟨h1, h2, h3⟩ := (right_iff a b c).1 ⟨hT, hR⟩
    exact h a b c d h1 h2 h3 hd hp
  · intro h A B C D h1 h2 h3 hd hp
    obtain ⟨hT, hR⟩ := (right_iff A B C).2 ⟨h1, h2, h3⟩
    exact h A B C D hT hR hd hp

lemma sq_dist {P Q R S : Pt} (h : R - Q = S - P) : dist Q R = dist P S := by
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev Q R, h, norm_sub_rev]

lemma sq_inner {P Q R S : Pt} (h : R - Q = S - P) :
    inner ℝ (R - Q) (P - Q) = - inner ℝ (Q - P) (S - P) := by
  rw [h, real_inner_comm (P - Q) (S - P), ← neg_sub Q P, inner_neg_left]

theorem c34_equiv : OldestOpen.Listed.r3u52.c34 ↔ OldestOpen.Listed.r3u52.Blind.c34 := by
  constructor
  · rintro h a b c p q r s hT ⟨⟨hpq, hps, hin, hrq⟩, hd⟩ hp hq hs hr
    obtain ⟨D, hD, hDp⟩ := foot_exists a b c (ai_ne12 hT)
    unfold OldestOpen.Listed.r3u52.Blind.ht
    rw [infDist_foot (ai_ne12 hT) hD hDp]
    refine h a b c D p q r s hT hD hDp hp hq (by rwa [segment_symm]) hs hpq hrq ?_ ?_
    · rw [sq_dist hrq, hd]
    · rw [sq_inner hrq, hin, neg_zero]
  · intro h A B C D P Q R S hT hD hDp hP hQ hR hS hPQ hRQ hd hin
    have hsq : OldestOpen.Listed.r3u52.Blind.IsSq P Q R S := by
      refine ⟨⟨hPQ, ?_, ?_, hRQ⟩, ?_⟩
      · have hpos : 0 < dist P S := by rw [← sq_dist hRQ, hd]; exact dist_pos.2 hPQ
        exact dist_pos.1 hpos
      · have := sq_inner hRQ; rw [hin] at this; linarith
      · rw [← sq_dist hRQ, hd]
    have := h A B C P Q R S hT hsq hP hQ hS (by rwa [segment_symm])
    rw [this]
    unfold OldestOpen.Listed.r3u52.Blind.ht
    rw [infDist_foot (ai_ne12 hT) hD hDp]

lemma inscT_iff {a b c o : Pt} {r : ℝ} : OldestOpen.Listed.r3u52.Blind.InscT a b c o r ↔ OldestOpen.Listed.r3u52.Hb.InscribedTri a c b o r := by
  have hs : convexHull ℝ ({a, c, b} : Set Pt) = convexHull ℝ {a, b, c} := by rw [Set.pair_comm c b]
  unfold OldestOpen.Listed.r3u52.Blind.InscT OldestOpen.Listed.r3u52.Hb.InscribedTri OldestOpen.Listed.r3u52.Blind.tri
  rw [hs, segment_symm ℝ a c, segment_symm ℝ c b, segment_symm ℝ b a]
  simp only [Set.Nonempty, Set.mem_inter_iff, Metric.mem_sphere]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩; exact ⟨h0, h1, h4, h3, h2⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩; exact ⟨h0, h1, h4, h3, h2⟩

theorem c35_equiv : OldestOpen.Listed.r3u52.c35 ↔ OldestOpen.Listed.r3u52.Blind.c35 := by
  have hs : ∀ a b c : Pt, convexHull ℝ ({a, c, b} : Set Pt) = convexHull ℝ {a, b, c} := by
    intro a b c; rw [Set.pair_comm c b]
  constructor
  · intro h a b c o r hT hR hI
    obtain ⟨h1, h2, h3⟩ := (right_iff a b c).1 ⟨hT, hR⟩
    obtain ⟨k1, k2⟩ := h a c b o r h1 h2 h3 (inscT_iff.1 hI)
    rw [hs] at k2
    have e : dist a c + dist c b + dist b a = dist a b + dist b c + dist c a := by
      rw [dist_comm c b, dist_comm b a, dist_comm a c]; ring
    refine ⟨by (rw [dist_comm a b] at *; linarith), ?_⟩
    rw [k2, e]; rfl
  · intro h A B C O r h1 h2 h3 hI
    obtain ⟨hT, hR⟩ := (right_iff A C B).2 ⟨h1, h2, h3⟩
    obtain ⟨k1, k2⟩ := h A C B O r hT hR (inscT_iff.2 hI)
    have e : dist A C + dist C B + dist B A = dist A B + dist B C + dist C A := by
      rw [dist_comm C B, dist_comm B A, dist_comm A C]; ring
    refine ⟨by linarith [dist_comm A C], ?_⟩
    rw [k2, ← e]; unfold OldestOpen.Listed.r3u52.Blind.tri; rw [hs]

theorem c36_equiv : OldestOpen.Listed.r3u52.c36 ↔ OldestOpen.Listed.r3u52.Blind.c36 := by
  constructor
  · intro h a b c o r hT hR ha hb hc
    obtain ⟨h1, h2, h3⟩ := (right_iff a b c).1 ⟨hT, hR⟩
    exact h a c b o r h1 h2 h3 (by rwa [dist_comm]) (by rwa [dist_comm]) (by rwa [dist_comm])
  · intro h A B C O R h1 h2 h3 ha hb hc
    obtain ⟨hT, hR⟩ := (right_iff A C B).2 ⟨h1, h2, h3⟩
    exact h A C B O R hT hR (by rwa [dist_comm]) (by rwa [dist_comm]) (by rwa [dist_comm])

theorem c37_equiv : OldestOpen.Listed.r3u52.c37 ↔ OldestOpen.Listed.r3u52.Blind.c37 := by
  constructor
  · intro h a b c o r hT ha hb hc
    obtain ⟨D, hD, hDp⟩ := foot_exists a b c (ai_ne12 hT)
    show 2 * r = dist a b * dist a c / Metric.infDist a (line[ℝ, b, c] : Set Pt)
    rw [infDist_foot (ai_ne12 hT) hD hDp]
    exact h b c a o D r (ai_rot hT) (by rwa [dist_comm]) (by rwa [dist_comm]) (by rwa [dist_comm]) hD hDp
  · intro h A B C O D R hT ha hb hc hD hDp
    have hT' := ai_rot (ai_rot hT)
    have := h C A B O R hT' (by rwa [dist_comm]) (by rwa [dist_comm]) (by rwa [dist_comm])
    rw [this]
    show _ / Metric.infDist C (line[ℝ, A, B] : Set Pt) = _
    rw [infDist_foot (ai_ne12 hT') hD hDp]

theorem c47_equiv : OldestOpen.Listed.r3u52.c47 ↔ OldestOpen.Listed.r3u52.Blind.c47 := Iff.rfl

theorem c48_equiv : OldestOpen.Listed.r3u52.c48 ↔ OldestOpen.Listed.r3u52.Blind.c48 := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem c49_equiv : OldestOpen.Listed.r3u52.c49 ↔ OldestOpen.Listed.r3u52.Blind.c49 := Iff.rfl

lemma par_perp {B E D F X : Pt} (hBE : B ≠ E) (hDF : D ≠ F) (hD : D ∈ line[ℝ, B, E])
    (hF : F ∈ line[ℝ, B, E]) : inner ℝ X (F - D) = 0 ↔ inner ℝ X (E - B) = 0 := by
  rw [mem_line_det hBE] at hD hF
  simp only [det2, PiLp.sub_apply] at hD hF
  rw [inner2, inner2]
  simp only [PiLp.sub_apply]
  have hw : 0 < (E 0 - B 0) ^ 2 + (E 1 - B 1) ^ 2 := by
    have := dist_pos.2 hBE.symm; rw [← dist_sq_coord]; positivity
  have hz : 0 < (F 0 - D 0) ^ 2 + (F 1 - D 1) ^ 2 := by
    have := dist_pos.2 hDF.symm; rw [← dist_sq_coord]; positivity
  have hdet : (E 0 - B 0) * (F 1 - D 1) - (E 1 - B 1) * (F 0 - D 0) = 0 := by
    linear_combination hF - hD
  constructor
  · intro h
    have k : (X 0 * (E 0 - B 0) + X 1 * (E 1 - B 1)) * ((F 0 - D 0) ^ 2 + (F 1 - D 1) ^ 2) = 0 := by
      linear_combination ((F 0 - D 0) * (E 0 - B 0) + (F 1 - D 1) * (E 1 - B 1)) * h +
        (X 0 * (F 1 - D 1) - X 1 * (F 0 - D 0)) * hdet
    exact (mul_eq_zero.1 k).resolve_right hz.ne'
  · intro h
    have k : (X 0 * (F 0 - D 0) + X 1 * (F 1 - D 1)) * ((E 0 - B 0) ^ 2 + (E 1 - B 1) ^ 2) = 0 := by
      linear_combination ((F 0 - D 0) * (E 0 - B 0) + (F 1 - D 1) * (E 1 - B 1)) * h -
        (X 0 * (E 1 - B 1) - X 1 * (E 0 - B 0)) * hdet
    exact (mul_eq_zero.1 k).resolve_right hw.ne'

theorem c56_equiv : OldestOpen.Listed.r3u52.c56 ↔ OldestOpen.Listed.r3u52.Blind.c56 := by
  constructor
  · intro h g₁ a₁ s₁ g₂ a₂ s₂ h1 h2 h3 hg hs h4 hp1 hp2 hk
    exact h a₁ g₁ s₁ a₂ g₂ s₂ h1 h4 h2 h3 hg hs hp1 ((par_perp h1 h4 hg hs).2 hp2) hk
  · intro h A B E C D F h1 h2 h3 h4 hD hF hp1 hp2 hk
    exact h B A E D C F h1 h3 h4 hD hF h2 hp1 ((par_perp h1 h2 hD hF).1 hp2) hk

/-! Entries settled in the fix pass. -/

theorem c02_equiv : OldestOpen.Listed.r3u52.c02 ↔ OldestOpen.Listed.r3u52.Blind.c02 := Iff.rfl

theorem c13_equiv : OldestOpen.Listed.r3u52.c13 ↔ OldestOpen.Listed.r3u52.Blind.c13 := by
  constructor
  · intro h a b c hT h1 h2 h3
    have hbc := ai_ne12 hT
    have hca := ai_ne12 (ai_rot hT)
    have hab := ai_ne12 (ai_rot (ai_rot hT))
    obtain ⟨D, hD, hpD⟩ := foot_exists a b c hbc
    obtain ⟨E, hE, hpE⟩ := foot_exists b c a hca
    obtain ⟨F, hF, hpF⟩ := foot_exists c a b hab
    obtain ⟨e1, e2, e3⟩ := h a b c D E F hT h1 h2 h3 hD hpD hE hpE hF hpF
    simp only [OldestOpen.Listed.r3u52.Blind.ht, OldestOpen.Listed.r3u52.Blind.tri]
    rw [infDist_foot hbc hD hpD, infDist_foot hca hE hpE, infDist_foot hab hF hpF]
    exact ⟨by rw [← e1]; ring, by rw [← e2]; ring, by rw [← e3]; ring⟩
  · intro h A B C D E F hT h1 h2 h3 hD hpD hE hpE hF hpF
    have hbc := ai_ne12 hT
    have hca := ai_ne12 (ai_rot hT)
    have hab := ai_ne12 (ai_rot (ai_rot hT))
    obtain ⟨e1, e2, e3⟩ := h A B C hT h1 h2 h3
    simp only [OldestOpen.Listed.r3u52.Blind.ht, OldestOpen.Listed.r3u52.Blind.tri] at e1 e2 e3
    rw [infDist_foot hbc hD hpD] at e1
    rw [infDist_foot hca hE hpE] at e2
    rw [infDist_foot hab hF hpF] at e3
    exact ⟨by rw [← e1]; ring, by rw [← e2]; ring, by rw [← e3]; ring⟩

theorem c16_equiv : OldestOpen.Listed.r3u52.c16 ↔ OldestOpen.Listed.r3u52.Blind.c16 := Iff.rfl

theorem c19_equiv : OldestOpen.Listed.r3u52.c19 ↔ OldestOpen.Listed.r3u52.Blind.c19 := Iff.rfl

theorem c20_equiv : OldestOpen.Listed.r3u52.c20 ↔ OldestOpen.Listed.r3u52.Blind.c20 := Iff.rfl

theorem c21_equiv : OldestOpen.Listed.r3u52.c21 ↔ OldestOpen.Listed.r3u52.Blind.c21 := Iff.rfl

theorem c27_equiv : OldestOpen.Listed.r3u52.c27 ↔ OldestOpen.Listed.r3u52.Blind.c27 := Iff.rfl

theorem c28_equiv : OldestOpen.Listed.r3u52.c28 ↔ OldestOpen.Listed.r3u52.Blind.c28 := by
  constructor
  · rintro h a b c hT ⟨e1, e2⟩
    obtain ⟨H, hH, hp⟩ := foot_exists a b c (ai_ne12 hT)
    obtain ⟨k1, k2⟩ := h a b c hT e1 e2
    refine ⟨k1, ?_⟩
    simp only [OldestOpen.Listed.r3u52.Blind.ht]
    rw [infDist_foot (ai_ne12 hT) hH hp]
    exact k2 H hH hp
  · intro h A B C hT e1 e2
    obtain ⟨k1, k2⟩ := h A B C hT ⟨e1, e2⟩
    refine ⟨k1, fun H hH hp => ?_⟩
    simp only [OldestOpen.Listed.r3u52.Blind.ht] at k2
    rwa [infDist_foot (ai_ne12 hT) hH hp] at k2

private lemma vol_ball3 (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    (MeasureTheory.volume (Metric.closedBall c r)).toReal = 4 / 3 * π * r ^ 3 := by
  rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  ring

theorem c39_equiv : OldestOpen.Listed.r3u52.c39 ↔ OldestOpen.Listed.r3u52.Blind.c39 := by
  constructor
  · intro h c r hr
    have := h 0 0 r hr
    rw [OldestOpen.Listed.r3u52.Hb.sball_toReal 0 0 hr.le] at this
    simp only [OldestOpen.Listed.r3u52.Blind.vol]
    rw [vol_ball3 c hr.le]; exact this
  · intro h z₀ c r hr
    have := h 0 r hr
    simp only [OldestOpen.Listed.r3u52.Blind.vol] at this
    rw [vol_ball3 0 hr.le] at this
    rw [OldestOpen.Listed.r3u52.Hb.sball_toReal z₀ c hr.le]; exact this

theorem c40_equiv : OldestOpen.Listed.r3u52.c40 ↔ OldestOpen.Listed.r3u52.Blind.c40 := Iff.rfl

theorem c50_equiv : OldestOpen.Listed.r3u52.c50 ↔ OldestOpen.Listed.r3u52.Blind.c50 := by
  constructor
  · intro h c r hr
    have := h 0 0 r hr
    rw [OldestOpen.Listed.r3u52.Hb.sball_toReal 0 0 hr.le] at this
    simp only [OldestOpen.Listed.r3u52.Blind.vol]
    rw [vol_ball3 c hr.le]; exact this
  · intro h z₀ c r hr
    have := h 0 r hr
    simp only [OldestOpen.Listed.r3u52.Blind.vol] at this
    rw [vol_ball3 0 hr.le] at this
    rw [OldestOpen.Listed.r3u52.Hb.sball_toReal z₀ c hr.le]; exact this

theorem c51_equiv : OldestOpen.Listed.r3u52.c51 ↔ OldestOpen.Listed.r3u52.Blind.c51 := Iff.rfl

theorem c55_equiv : OldestOpen.Listed.r3u52.c55 ↔ OldestOpen.Listed.r3u52.Blind.c55 := Iff.rfl

theorem c57_equiv : OldestOpen.Listed.r3u52.c57 ↔ OldestOpen.Listed.r3u52.Blind.c57 := Iff.rfl

theorem c58_equiv : OldestOpen.Listed.r3u52.c58 ↔ OldestOpen.Listed.r3u52.Blind.c58 := Iff.rfl

end OldestOpen.Fidelity.r3u52
