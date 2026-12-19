import OldestOpen.Listed.r2u03b
import OldestOpen.Fidelity.r2u03Blind

/-!
# Fidelity check, unit r2u03, half b (Euclid, *Data* 57-81)

Kept apart from `OldestOpen.Fidelity.r2u03` because `OldestOpen.Listed.r2u03a` and
`OldestOpen.Listed.r2u03b` both declare `OldestOpen.Listed.r2u03.SameFormB`.

The main side writes a parallelogram as `pg A B D` (fourth corner `B + (D - A)`), the blind side as
`Pgram a b c d` with `c -ᵥ b = d -ᵥ a`; "equal or given angles" is a conjunction of two statements on
the main side and a disjunction of hypotheses on the blind side; triangles of the same form are
written with ratios on the main side and with one scale factor on the blind side (`sf_iff`).
No `_true` theorem of either side is used.

No equivalence for c27, c28, c29 (not proved: the blind side states the form of a parallelogram by
all four angles and a scale factor, the main side by one angle and one ratio), c30, c31, c46, c47
(not proved: the main side's figure is a similar copy of a fixed figure `F` with corners `V`, the
blind side's a convex polygon of the same angles and proportional sides; carrying one to the other needs
that such polygons are similar copies) or c49 (main: similar with `A ↔ A'`, possibly `B, C` exchanged; blind: under some
correspondence).
-/

namespace OldestOpen.Fidelity.r2u03

open EuclideanGeometry OldestOpen.Euclid OldestOpen.Listed.r2u03

/-! ### Helpers -/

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

private lemma ai_ne {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  have hi : Function.Injective ![a, b, c] := h.injective
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact absurd (hi (a₁ := 0) (a₂ := 1) (by simp [e])) (by decide)
  · exact absurd (hi (a₁ := 1) (a₂ := 2) (by simp [e])) (by decide)
  · exact absurd (hi (a₁ := 2) (a₂ := 0) (by simp [e])) (by decide)

private lemma sf_iff {a b c a' b' c' : Pt} (h : NonDeg a b c) (h' : NonDeg a' b' c') :
    SameFormB a b c a' b' c' ↔ Blind.SameForm (n := 0) ![a, b, c] ![a', b', c'] := by
  obtain ⟨n1, n2, n3⟩ := ai_ne h
  obtain ⟨n1', n2', n3'⟩ := ai_ne h'
  have p1 := dist_pos.2 n1
  have p2 := dist_pos.2 n2
  have p3 := dist_pos.2 n3
  have p1' := dist_pos.2 n1'
  have p2' := dist_pos.2 n2'
  have p3' := dist_pos.2 n3'
  rw [tri_sf]
  constructor
  · rintro ⟨a0, a1, a2, r1, r2⟩
    have r3 := r1.trans r2
    rw [div_eq_div_iff p1'.ne' p2'.ne'] at r1
    rw [dist_comm c a, dist_comm c' a'] at r3
    rw [div_eq_div_iff p1'.ne' (dist_pos.2 n3'.symm).ne'] at r3
    refine ⟨⟨a0, a1, by rw [angle_comm b c a, angle_comm b' c' a']; exact a2⟩, dist a' b' / dist a b,
      div_pos p1' p1, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff p1.ne']
    · rw [div_mul_eq_mul_div, eq_div_iff p1.ne']; linarith
    · rw [div_mul_eq_mul_div, eq_div_iff p1.ne', dist_comm c' a', dist_comm c a]; linarith
  · rintro ⟨⟨a0, a1, a2⟩, k, hk, s0, s1, s2⟩
    refine ⟨a0, a1, by rw [angle_comm a c b, angle_comm a' c' b']; exact a2, ?_, ?_⟩ <;>
      (simp only [s0, s1, s2]; field_simp)

private lemma pgOf {a b d : Pt} (h : NonDeg a b d) : Blind.Pgram a b (b + (d - a)) d :=
  ⟨h, by rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left]⟩

private lemma pgEq {a b c d : Pt} (h : Blind.Pgram a b c d) : c = b + (d - a) := sub_eq_iff_eq_add'.1 h.2

private lemma ac {a b c d e f : Pt} (h : ∠ a b c = ∠ d e f) : ∠ c b a = ∠ f e d := by
  rw [angle_comm, h, angle_comm]

private lemma hdA (A G B C : Pt) : ∠ A G (G + (C - B)) = Blind.dirAngle G A B C := by
  rw [EuclideanGeometry.angle, Blind.dirAngle, vsub_eq_sub (G + _) G, add_sub_cancel_left]
  rfl

/-! ### Equivalences -/

theorem c26_equiv : OldestOpen.Listed.r2u03.c26 ↔ Blind.c26 := by
  constructor
  · intro h a b c d a' b' c' d' p1 p2 e1 e2 e3
    obtain rfl := pgEq p1
    obtain rfl := pgEq p2
    exact h a b d a' b' d' p1.1 p2.1 e1 (ac e2) e3
  · intro h A B D A' B' D' n1 n2 e1 e2 e3
    exact h A B _ D A' B' _ D' (pgOf n1) (pgOf n2) e1 (ac e2) e3

theorem c32_equiv : OldestOpen.Listed.r2u03.c32 ↔ Blind.c32 := by
  constructor
  · intro h a b c a' b' c' t t' s
    exact h a b c a' b' c' t t' ((sf_iff t t').2 s)
  · intro h A B C A' B' C' t t' s
    exact h A B C A' B' C' t t' ((sf_iff t t').1 s)

theorem c33_equiv : OldestOpen.Listed.r2u03.c33 ↔ Blind.c33 := by
  constructor
  · intro h a b c a' b' c' t t' h1 h2
    have := h a b c a' b' c' t t' h1 h2
    rw [sub_sub, sub_sub] at this; exact this
  · intro h A B C A' B' C' t t' h1 h2
    have := h A B C A' B' C' t t' h1 h2
    show (_ - _ - _) / _ = (_ - _ - _) / _
    rw [sub_sub, sub_sub]; exact this

theorem c34_equiv : OldestOpen.Listed.r2u03.c34 ↔ Blind.c34 := Iff.rfl

theorem c35_equiv : OldestOpen.Listed.r2u03.c35 ↔ Blind.c35 := Iff.rfl

theorem c36_equiv : OldestOpen.Listed.r2u03.c36 ↔ Blind.c36 := Iff.rfl

theorem c37_equiv : OldestOpen.Listed.r2u03.c37 ↔ Blind.c37 := by
  constructor
  · intro h a b c d e f g k a' b' c' d' e' f' g' k' p1 p2 p3 p4 x y r1 r2
    obtain rfl := pgEq p1
    obtain rfl := pgEq p2
    obtain rfl := pgEq p3
    obtain rfl := pgEq p4
    exact h a b d e f k a' b' d' e' f' k' p1.1 p2.1 p3.1 p4.1 (ac x) (ac y) r1 r2
  · intro h A B D E F H A' B' D' E' F' H' n1 n2 n3 n4 x y r1 r2
    exact h A B _ D E F _ H A' B' _ D' E' F' _ H' (pgOf n1) (pgOf n2) (pgOf n3) (pgOf n4) (ac x) (ac y) r1 r2

theorem c38_equiv : OldestOpen.Listed.r2u03.c38 ↔ Blind.c38 := by
  constructor
  · intro h a b c d e f g k a' b' c' d' e' f' g' k' p1 p2 p3 p4 x y r1 r2
    obtain rfl := pgEq p1
    obtain rfl := pgEq p2
    obtain rfl := pgEq p3
    obtain rfl := pgEq p4
    exact h a b d e f k a' b' d' e' f' k' p1.1 p2.1 p3.1 p4.1 (ac x) (ac y) r1 r2
  · intro h A B D E F H A' B' D' E' F' H' n1 n2 n3 n4 x y r1 r2
    exact h A B _ D E F _ H A' B' _ D' E' F' _ H' (pgOf n1) (pgOf n2) (pgOf n3) (pgOf n4) (ac x) (ac y) r1 r2

theorem c39_equiv : OldestOpen.Listed.r2u03.c39 ↔ Blind.c39 := by
  constructor
  · rintro ⟨hA, hB⟩ a b c d e f g k a' b' c' d' e' f' g' k' p1 p2 p3 p4 hd r1 r2
    obtain rfl := pgEq p1
    obtain rfl := pgEq p2
    obtain rfl := pgEq p3
    obtain rfl := pgEq p4
    rcases hd with ⟨x, y⟩ | ⟨x, y⟩
    · exact hA a b d e f k a' b' d' e' f' k' p1.1 p2.1 p3.1 p4.1 (ac x) (ac y) r1 r2
    · exact hB a b d e f k a' b' d' e' f' k' p1.1 p2.1 p3.1 p4.1 (ac x) (ac y) r1 r2
  · intro h
    refine ⟨fun A B D E F H A' B' D' E' F' H' n1 n2 n3 n4 x y r1 r2 => ?_,
      fun A B D E F H A' B' D' E' F' H' n1 n2 n3 n4 x y r1 r2 => ?_⟩
    · exact h A B _ D E F _ H A' B' _ D' E' F' _ H' (pgOf n1) (pgOf n2) (pgOf n3) (pgOf n4)
        (Or.inl ⟨ac x, ac y⟩) r1 r2
    · exact h A B _ D E F _ H A' B' _ D' E' F' _ H' (pgOf n1) (pgOf n2) (pgOf n3) (pgOf n4)
        (Or.inr ⟨ac x, ac y⟩) r1 r2

theorem c40_equiv : OldestOpen.Listed.r2u03.c40 ↔ Blind.c40 := by
  constructor
  · rintro ⟨hA, hB⟩ a b c d e f a' b' c' d' e' f' t1 t2 t3 t4 hd r1 r2
    rcases hd with ⟨x, y⟩ | ⟨x, y⟩
    · exact hA a b c d e f a' b' c' d' e' f' t1 t2 t3 t4 x y r1 r2
    · exact hB a b c d e f a' b' c' d' e' f' t1 t2 t3 t4 x y r1 r2
  · intro h
    exact ⟨fun A B C D E F A' B' C' D' E' F' t1 t2 t3 t4 x y r1 r2 =>
        h A B C D E F A' B' C' D' E' F' t1 t2 t3 t4 (Or.inl ⟨x, y⟩) r1 r2,
      fun A B C D E F A' B' C' D' E' F' t1 t2 t3 t4 x y r1 r2 =>
        h A B C D E F A' B' C' D' E' F' t1 t2 t3 t4 (Or.inr ⟨x, y⟩) r1 r2⟩

theorem c41_equiv : OldestOpen.Listed.r2u03.c41 ↔ Blind.c41 := by
  constructor
  · rintro ⟨hA, hB⟩ a b c d e f p q a' b' c' d' e' f' p' q' t1 t2 t3 t4 m1 m2 m3 m4 hd r1 r2
    rcases hd with ⟨x, y⟩ | ⟨x, y⟩
    · exact hA a b c p d e f q a' b' c' p' d' e' f' q' t1 t2 t3 t4 m1 m2 m3 m4
        (by rw [hdA, hdA]; exact x) (by rw [hdA, hdA]; exact y) r1 r2
    · exact hB a b c p d e f q a' b' c' p' d' e' f' q' t1 t2 t3 t4 m1 m2 m3 m4
        (by rw [hdA, hdA]; exact x) (by rw [hdA, hdA]; exact y) r1 r2
  · intro h
    refine ⟨fun A B C G D E F H A' B' C' G' D' E' F' H' t1 t2 t3 t4 m1 m2 m3 m4 x y r1 r2 => ?_,
      fun A B C G D E F H A' B' C' G' D' E' F' H' t1 t2 t3 t4 m1 m2 m3 m4 x y r1 r2 => ?_⟩
    · rw [hdA, hdA] at x y
      exact h A B C D E F G H A' B' C' D' E' F' G' H' t1 t2 t3 t4 m1 m2 m3 m4 (Or.inl ⟨x, y⟩) r1 r2
    · rw [hdA, hdA] at x y
      exact h A B C D E F G H A' B' C' D' E' F' G' H' t1 t2 t3 t4 m1 m2 m3 m4 (Or.inr ⟨x, y⟩) r1 r2

theorem c42_equiv : OldestOpen.Listed.r2u03.c42 ↔ Blind.c42 := by
  constructor
  · rintro ⟨hA, hB⟩ a b c d e f g k a' b' c' d' e' f' g' k' p1 p2 p3 p4 hd X X' hX hX' r1 r2 r3
    obtain rfl := pgEq p1
    obtain rfl := pgEq p2
    obtain rfl := pgEq p3
    obtain rfl := pgEq p4
    rcases hd with ⟨x, y⟩ | ⟨x, y⟩
    · exact hA a b d e f k a' b' d' e' f' k' X X' p1.1 p2.1 p3.1 p4.1 hX hX' (ac x) (ac y) r1 r2 r3
    · exact hB a b d e f k a' b' d' e' f' k' X X' p1.1 p2.1 p3.1 p4.1 hX hX' (ac x) (ac y) r1 r2 r3
  · intro h
    refine ⟨fun A B D E F H A' B' D' E' F' H' x x' n1 n2 n3 n4 hx hx' u v r1 r2 r3 => ?_,
      fun A B D E F H A' B' D' E' F' H' x x' n1 n2 n3 n4 hx hx' u v r1 r2 r3 => ?_⟩
    · exact h A B _ D E F _ H A' B' _ D' E' F' _ H' (pgOf n1) (pgOf n2) (pgOf n3) (pgOf n4)
        (Or.inl ⟨ac u, ac v⟩) x x' hx hx' r1 r2 r3
    · exact h A B _ D E F _ H A' B' _ D' E' F' _ H' (pgOf n1) (pgOf n2) (pgOf n3) (pgOf n4)
        (Or.inr ⟨ac u, ac v⟩) x x' hx hx' r1 r2 r3

theorem c43_equiv : OldestOpen.Listed.r2u03.c43 ↔ Blind.c43 := by
  constructor
  · rintro ⟨hA, hB⟩ a b c d e f g k a' b' c' d' e' f' g' k' p1 p2 p3 p4 hd ha X X' hX hX' r1 r2
    obtain rfl := pgEq p1
    obtain rfl := pgEq p2
    obtain rfl := pgEq p3
    obtain rfl := pgEq p4
    rcases hd with ⟨x, y⟩ | ⟨x, y⟩
    · exact hA a b d e f k a' b' d' e' f' k' X X' p1.1 p2.1 p3.1 p4.1 hX hX' (ac x) (ac y) ha r1 r2
    · exact hB a b d e f k a' b' d' e' f' k' X X' p1.1 p2.1 p3.1 p4.1 hX hX' (ac x) (ac y) ha r1 r2
  · intro h
    refine ⟨fun A B D E F H A' B' D' E' F' H' x x' n1 n2 n3 n4 hx hx' u v ha r1 r2 => ?_,
      fun A B D E F H A' B' D' E' F' H' x x' n1 n2 n3 n4 hx hx' u v ha r1 r2 => ?_⟩
    · exact h A B _ D E F _ H A' B' _ D' E' F' _ H' (pgOf n1) (pgOf n2) (pgOf n3) (pgOf n4)
        (Or.inl ⟨ac u, ac v⟩) ha x x' hx hx' r1 r2
    · exact h A B _ D E F _ H A' B' _ D' E' F' _ H' (pgOf n1) (pgOf n2) (pgOf n3) (pgOf n4)
        (Or.inr ⟨ac u, ac v⟩) ha x x' hx hx' r1 r2

theorem c44_equiv : OldestOpen.Listed.r2u03.c44 ↔ Blind.c44 := by
  constructor
  · rintro ⟨hA, hB⟩ a b c d e f a' b' c' d' e' f' t1 t2 t3 t4 hd ha X X' hX hX' r1 r2
    rcases hd with ⟨x, y⟩ | ⟨x, y⟩
    · exact hA a b c d e f a' b' c' d' e' f' X X' t1 t2 t3 t4 hX hX' x y ha r1 r2
    · exact hB a b c d e f a' b' c' d' e' f' X X' t1 t2 t3 t4 hX hX' x y ha r1 r2
  · intro h
    exact ⟨fun A B C D E F A' B' C' D' E' F' x x' t1 t2 t3 t4 hx hx' u v ha r1 r2 =>
        h A B C D E F A' B' C' D' E' F' t1 t2 t3 t4 (Or.inl ⟨u, v⟩) ha x x' hx hx' r1 r2,
      fun A B C D E F A' B' C' D' E' F' x x' t1 t2 t3 t4 hx hx' u v ha r1 r2 =>
        h A B C D E F A' B' C' D' E' F' t1 t2 t3 t4 (Or.inr ⟨u, v⟩) ha x x' hx hx' r1 r2⟩

theorem c45_equiv : OldestOpen.Listed.r2u03.c45 ↔ Blind.c45 := by
  constructor
  · intro h a b c g a' b' c' g' t t' s m1 i1 m2 i2
    exact h a b c g a' b' c' g' t t' ((sf_iff t t').2 s) m1 i1 m2 i2
  · intro h A B C G A' B' C' G' t t' s m1 i1 m2 i2
    exact h A B C G A' B' C' G' t t' ((sf_iff t t').1 s) m1 i1 m2 i2

theorem c48_equiv : OldestOpen.Listed.r2u03.c48 ↔ Blind.c48 := by
  constructor
  · intro h a b c d e f g k t t' x m1 i1 m2 i2 r
    exact h a b c g d e f k t t' x m1 i1 m2 i2 r
  · intro h A B C G A' B' C' G' t t' x m1 i1 m2 i2 r
    exact h A B C A' B' C' G G' t t' x m1 i1 m2 i2 r

theorem c50_equiv : OldestOpen.Listed.r2u03.c50 ↔ Blind.c50 := Iff.rfl

end OldestOpen.Fidelity.r2u03
