import Mathlib
import OldestOpen.Listed.r2u06a
import OldestOpen.Listed.r2u06b
import OldestOpen.Fidelity.r2u06Blind

/-!
# Fidelity, unit r2u06: main statements against the blind ones

Each `cNN_equiv` turns the main statement into the blind one and back.
-/

namespace OldestOpen.Listed.r2u06

open EuclideanGeometry OldestOpen.Euclid OldestOpen.Euclid.BookI

/-! ## Helpers -/

private lemma pos3 {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < dist A B ∧ 0 < dist B C ∧ 0 < dist C A ∧ 0 < dist B A ∧ 0 < dist C B ∧ 0 < dist A C := by
  have h01 := h.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h12 := h.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have h02 := h.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  simp at h01 h12 h02
  exact ⟨dist_pos.2 h01, dist_pos.2 h12, dist_pos.2 (Ne.symm h02), dist_pos.2 (Ne.symm h01),
    dist_pos.2 (Ne.symm h12), dist_pos.2 h02⟩

private lemma ai_perm {a b c a' b' c' : Pt} (h : AffineIndependent ℝ ![a, b, c])
    (e : ({a', b', c'} : Set Pt) = {a, b, c}) : AffineIndependent ℝ ![a', b', c'] := by
  rw [affineIndependent_iff_not_collinear_set] at h ⊢; rwa [e]

private lemma rswap {x y z w : ℝ} (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    x / y = z / w ↔ x / z = y / w := by
  rw [div_eq_div_iff hy.ne' hw.ne', div_eq_div_iff hz.ne' hw.ne', mul_comm z y]

private lemma ratio3 {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) :
    (a / c = d / f ∧ a / b = d / e ∧ c / b = f / e) ↔ (a / d = b / e ∧ b / e = c / f) := by
  rw [div_eq_div_iff hc.ne' hf.ne', div_eq_div_iff hb.ne' he.ne', div_eq_div_iff hb.ne' he.ne',
    div_eq_div_iff hd.ne' he.ne', div_eq_div_iff he.ne' hf.ne']
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination h2, by linear_combination -h3⟩
  · rintro ⟨g1, g2⟩
    refine ⟨mul_right_cancel₀ he.ne' ?_, by linear_combination g1, by linear_combination -g2⟩
    linear_combination f * g1 + d * g2

private lemma eq_of_par {A B C D : Pt} (h : A - B = D - C) : D = C + A - B := by
  have h0 : (A - B) - (D - C) = 0 := sub_eq_zero.2 h
  have : D = C + A - B - ((A - B) - (D - C)) := by abel
  rw [this, h0, sub_zero]

/-- Blind similar triangles are Mathlib's similar vertex triples of a non-degenerate triangle. -/
private lemma simTri_iff (A B C D E F : Pt) :
    Blind.SimTri A B C D E F ↔ AffineIndependent ℝ ![A, B, C] ∧ _root_.Similar ![A, B, C] ![D, E, F] := by
  constructor
  · rintro ⟨h1, -, -, -, -, k, hk, e1, e2, e3⟩
    refine ⟨h1, ?_⟩
    have p := pos3 h1
    apply similar_of_dist_mul_eq_dist_mul_eq p.1.ne'
    · rw [e1]; exact (mul_pos hk p.1).ne'
    · rw [e1, e2]; ring
    · rw [e1, e3]; ring
  · rintro ⟨h1, hs⟩
    obtain ⟨a1, a2, a3⟩ := hs.angle_eq_all
    obtain ⟨r, hr, hd⟩ := similar_iff_exists_pos_dist_eq.1 hs
    have d01 : dist A B = r * dist D E := hd 0 1
    have d12 : dist B C = r * dist E F := hd 1 2
    have d20 : dist C A = r * dist F D := hd 2 0
    have p := pos3 h1
    have hDE : D ≠ E := by rintro rfl; rw [dist_self, mul_zero] at d01; linarith [p.1]
    have hFE : F ≠ E := by rintro rfl; rw [dist_comm, dist_self, mul_zero] at d12; linarith [p.2.1]
    have nc := affineIndependent_iff_not_collinear_set.1 h1
    have hT : AffineIndependent ℝ ![D, E, F] := by
      rw [affineIndependent_iff_not_collinear_set]
      intro hc
      rcases collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.1 hc with h | h | h | h
      · exact hDE h
      · exact hFE h
      · exact nc (collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.2
          (Or.inr (Or.inr (Or.inl (a1.trans h)))))
      · exact nc (collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.2
          (Or.inr (Or.inr (Or.inr (a1.trans h)))))
    refine ⟨h1, hT, ?_, a1, ?_, r⁻¹, inv_pos.2 hr, ?_, ?_, ?_⟩
    · rw [angle_comm B A C, a3, angle_comm F D E]
    · rw [angle_comm A C B, a2, angle_comm E F D]
    · rw [d01, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    · rw [d12, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    · rw [d20, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

/-- A quadrilateral `PQRS` with `PQ = RS` and right angles at `P`, `Q` is the rectangle `R = Q + S - P`. -/
private lemma rect_fourth {P Q R S : Pt} (h1 : dist P Q = dist R S) (h2 : ∠ S P Q = Real.pi / 2)
    (h3 : ∠ P Q R = Real.pi / 2) : R = Q + S - P := by
  rw [Prop47to48Aux.angle_eq_pi_div_two_iff_coord] at h2 h3
  have h1' : dist P Q ^ 2 = dist R S ^ 2 := by rw [h1]
  rw [Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord] at h1'
  have hx : (R 0 - Q 0 - S 0 + P 0) ^ 2 + (R 1 - Q 1 - S 1 + P 1) ^ 2 = 0 := by
    linear_combination -h1' + 2 * h3 + 2 * h2
  have e0 : R 0 - Q 0 - S 0 + P 0 = 0 := by
    nlinarith [sq_nonneg (R 0 - Q 0 - S 0 + P 0), sq_nonneg (R 1 - Q 1 - S 1 + P 1)]
  have e1 : R 1 - Q 1 - S 1 + P 1 = 0 := by
    nlinarith [sq_nonneg (R 0 - Q 0 - S 0 + P 0), sq_nonneg (R 1 - Q 1 - S 1 + P 1)]
  ext i; fin_cases i <;> simp <;> linarith

private lemma rt_coord {A B D : Pt} (h : ∠ B A D = Real.pi / 2) :
    (B 0 - A 0) * (D 0 - A 0) + (B 1 - A 1) * (D 1 - A 1) = 0 :=
  (Prop47to48Aux.angle_eq_pi_div_two_iff_coord _ _ _).1 h

private lemma rect_mk {A B D : Pt} (h : ∠ B A D = Real.pi / 2) :
    dist A B = dist (B + D - A) D ∧ ∠ D A B = Real.pi / 2 ∧ ∠ A B (B + D - A) = Real.pi / 2 := by
  refine ⟨?_, by rw [angle_comm]; exact h, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, show B + D - A - D = B - A by abel, norm_sub_rev]
  · rw [Prop47to48Aux.angle_eq_pi_div_two_iff_coord]
    have := rt_coord h
    simp only [PiLp.add_apply, PiLp.sub_apply]
    linear_combination -this

private lemma set4 {a b c d : Pt} : ({a, b, c, d} : Set Pt) = {b, c, d, a} := by
  ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-! ## Equivalences -/

theorem c01_equiv : c01 ↔ Blind.c01 := Iff.rfl

theorem c02_equiv : c02 ↔ Blind.c02 := by
  constructor
  · intro h m hm hp i j hi hj
    have e : ![m 0, m 1, m 2, m 3] = m := by ext k; fin_cases k <;> first | rfl | simp
    have := h (m 0) (m 1) (m 2) (m 3) (hm 0) (hm 1) (hm 2) (hm 3) hp i j (by rw [e]; exact hi)
      (by rw [e]; exact hj)
    rw [e] at this
    rw [Fin.sum_univ_four]; linarith
  · intro h a b c d ha hb hc hd hp i j hi hj
    have := h ![a, b, c, d] (by intro k; fin_cases k <;> simpa) hp i j hi hj
    have hs : ∑ k, ![a, b, c, d] k = a + b + c + d := by simp [Fin.sum_univ_four]
    rw [hs] at this; linarith

theorem c03_equiv : c03 ↔ Blind.c03 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun A B C D E F hA hD hh => ?_⟩
    have := h2 A B C (C + A - B) D E F (F + D - E) hA (by abel) hD (by abel) hh
    rw [set4, set4 (a := D)] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun A B C D E F G H hA hD hE hH hh => ?_⟩
    obtain rfl := eq_of_par hD
    obtain rfl := eq_of_par hH
    have := h2 A B C E F G hA hE hh
    rw [set4 (a := A), set4 (a := E)]
    exact this

theorem c04_equiv : c04 ↔ Blind.c04 := Iff.rfl

theorem c05_equiv : c05 ↔ Blind.c05 := by
  constructor
  · intro h A B C D h1 h2; rw [dist_comm A B]; exact h A B C D h1 h2
  · intro h A B C D h1 h2; rw [dist_comm B A]; exact h A B C D h1 h2

theorem c06_equiv : c06 ↔ Blind.c06 := by
  constructor
  · intro h A B C D E F h1 h2 a1 a2 a3
    have := h A B C D E F h1 h2 a1 a2 (by rw [angle_comm B C A, angle_comm E F D]; exact a3)
    rw [dist_comm A C, dist_comm D F, dist_comm B A, dist_comm E D, dist_comm C B, dist_comm F E] at this
    obtain ⟨p1, p2, p3, -⟩ := pos3 h1; obtain ⟨q1, q2, q3, -⟩ := pos3 h2
    exact (ratio3 p1 p2 p3 q1 q2 q3).1 this
  · intro h A B C D E F h1 h2 a1 a2 a3
    have := h A B C D E F h1 h2 a1 a2 (by rw [angle_comm A C B, angle_comm D F E]; exact a3)
    rw [dist_comm A C, dist_comm D F, dist_comm B A, dist_comm E D, dist_comm C B, dist_comm F E]
    obtain ⟨p1, p2, p3, -⟩ := pos3 h1; obtain ⟨q1, q2, q3, -⟩ := pos3 h2
    exact (ratio3 p1 p2 p3 q1 q2 q3).2 this

theorem c07_equiv : c07 ↔ Blind.c07 := by
  constructor
  · intro h A B C D E F h1 h2 r1 r2
    obtain ⟨a, b, c⟩ := h A B C D E F h1 h2 r1 r2
    refine ⟨?_, a, ?_⟩
    · rw [angle_comm B A C, angle_comm E D F]; exact c
    · rw [angle_comm A C B, angle_comm D F E]; exact b
  · intro h A B C D E F h1 h2 r1 r2
    obtain ⟨a, b, c⟩ := h A B C D E F h1 h2 r1 r2
    refine ⟨b, ?_, ?_⟩
    · rw [angle_comm B C A, angle_comm E F D]; exact c
    · rw [angle_comm C A B, angle_comm F D E]; exact a

theorem c08_equiv : c08 ↔ Blind.c08 := by
  constructor
  · intro h A B C D E F h1 h2 a1 hr
    obtain ⟨-, -, -, -, -, p⟩ := pos3 h1; obtain ⟨q, -, -, -, -, q'⟩ := pos3 h2
    refine h A B C D E F h1 h2 a1 ?_
    rw [dist_comm B A, dist_comm E D]; exact (rswap p q q').2 hr
  · intro h A B C D E F h1 h2 a1 hr
    obtain ⟨-, -, -, -, -, p⟩ := pos3 h1; obtain ⟨q, -, -, -, -, q'⟩ := pos3 h2
    refine h A B C D E F h1 h2 a1 ?_
    rw [dist_comm B A, dist_comm E D] at hr; exact (rswap p q q').1 hr

theorem c09_equiv : c09 ↔ Blind.c09 := by
  constructor
  · intro h A B C D E F h1 h2 a1 hr ho
    obtain ⟨-, p, -⟩ := pos3 h1; obtain ⟨q, q', -⟩ := pos3 h2
    refine h A B C D E F h1 h2 a1 ((rswap p q q').2 hr) ?_
    simp only [not_lt] at ho; exact ho
  · intro h A B C D E F h1 h2 a1 hr ho
    obtain ⟨-, p, -⟩ := pos3 h1; obtain ⟨q, q', -⟩ := pos3 h2
    refine h A B C D E F h1 h2 a1 ((rswap p q q').1 hr) ?_
    simp only [not_lt]; exact ho

theorem c10_equiv : c10 ↔ Blind.c10 := by
  constructor
  · intro h A B C D h1 hA hD hp
    obtain ⟨s1, s2, s3⟩ := h A B C D h1 hA hD hp
    have tDBA := ((simTri_iff A B C D B A).2 ⟨h1, s1.symm⟩).2.1
    refine ⟨(simTri_iff _ _ _ _ _ _).2 ⟨h1, s1.symm⟩, (simTri_iff _ _ _ _ _ _).2 ⟨h1, s2.symm⟩,
      (simTri_iff _ _ _ _ _ _).2 ⟨ai_perm tDBA ?_, s3.reverse_of_three⟩⟩
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · intro h A B C D h1 hA hD hp
    obtain ⟨s1, s2, s3⟩ := h A B C D h1 hA hD hp
    exact ⟨((simTri_iff _ _ _ _ _ _).1 s1).2.symm, ((simTri_iff _ _ _ _ _ _).1 s2).2.symm,
      ((simTri_iff _ _ _ _ _ _).1 s3).2.reverse_of_three⟩

theorem c11_equiv : c11 ↔ Blind.c11 := by
  constructor
  · intro h A B C D h1 hA hD hp
    have := h A B C D h1 hA hD hp
    rw [dist_comm D A, dist_comm C B, dist_comm B A, dist_comm C A] at this; exact this
  · intro h A B C D h1 hA hD hp
    rw [dist_comm D A, dist_comm C B, dist_comm B A, dist_comm C A]; exact h A B C D h1 hA hD hp

theorem c12_equiv : c12 ↔ Blind.c12 := by
  constructor
  · intro h A B hAB n hn
    obtain ⟨C, hc, hs, hd⟩ := h A B n hAB hn
    exact ⟨C, hc, mem_segment_iff_wbtw.2 hs.wbtw, hd⟩
  · intro h A B n hAB hn
    obtain ⟨P, hc, hs, hd⟩ := h A B hAB n hn
    have hpos : 0 < dist A B := dist_pos.2 hAB
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨P, hc, ⟨mem_segment_iff_wbtw.1 hs, ?_, ?_⟩, hd⟩
    · rintro rfl
      rw [dist_self] at hd
      have := div_pos hpos (show (0 : ℝ) < n by linarith)
      linarith
    · rintro rfl
      rw [eq_div_iff (by intro h0; linarith)] at hd
      nlinarith

theorem c13_equiv : c13 ↔ Blind.c13 := by
  constructor
  · intro h A B P Q m D hAB hPQ hD
    obtain ⟨F, hF⟩ := h A B P Q m D hAB hPQ hD
    exact ⟨F, fun i => (hF i).1, fun i => ⟨mem_segment_iff_wbtw.2 (hF i).2.1.wbtw, (hF i).2.2⟩⟩
  · intro h A B P Q m D hAB hPQ hD
    obtain ⟨F, hc, hF⟩ := h A B P Q m D hAB hPQ hD
    refine ⟨F, fun i => ⟨hc i, ⟨mem_segment_iff_wbtw.1 (hF i).1, ?_, ?_⟩, (hF i).2⟩⟩
    · intro e
      have hr := (hF i).2
      have h1 : 0 < dist P (D i) := dist_pos.2 (hD i).left_ne
      have h3 : 0 < dist P Q := dist_pos.2 hPQ
      rw [e, dist_self, zero_div] at hr
      exact (div_pos h1 h3).ne' hr.symm
    · intro e
      have hr := (hF i).2
      have h2 : 0 < dist (D i) Q := dist_pos.2 (hD i).ne_right
      have h3 : 0 < dist P Q := dist_pos.2 hPQ
      have hs := (hD i).wbtw.dist_add_dist
      rw [e, div_self (dist_pos.2 hAB).ne', eq_div_iff h3.ne', one_mul] at hr
      linarith

theorem c14_equiv : c14 ↔ Blind.c14 := Iff.rfl

theorem c15_equiv : c15 ↔ Blind.c15 := Iff.rfl

theorem c16_equiv : c16 ↔ Blind.c16 := Iff.rfl

theorem c17_equiv : c17 ↔ Blind.c17 := by
  constructor
  · intro h A B D E F H h1 h2 ha
    have e1 : ({B, A, D, B + D - A} : Set Pt) = {A, B, B + D - A, D} := by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have e2 : ({F, E, H, F + H - E} : Set Pt) = {E, F, F + H - E, H} := by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have := h B A D (B + D - A) F E H (F + H - E)
      (ai_perm h1 (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)) (by abel)
      (ai_perm h2 (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)) (by abel) ha
    rw [e1, e2] at this
    exact this
  · intro h A B C D E F G H h1 hD h2 hH ha
    obtain rfl := eq_of_par hD
    obtain rfl := eq_of_par hH
    have := h B A C F E G
      (ai_perm h1 (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
      (ai_perm h2 (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)) ha
    have e1 : ({A, B, C, C + A - B} : Set Pt) = {B, A, A + C - B, C} := by
      rw [show A + C - B = C + A - B by abel]
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have e2 : ({E, F, G, G + E - F} : Set Pt) = {F, E, E + G - F, G} := by
      rw [show E + G - F = G + E - F by abel]
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [e1, e2]
    exact this

theorem c18_equiv : c18 ↔ Blind.c18 := Iff.rfl

theorem c19_equiv : c19 ↔ Blind.c19 := by
  constructor
  · intro h a b c d ha hb hc hd A B D E F H hA hE h1 h2 h3 h4
    obtain ⟨r1, r2, r3⟩ := rect_mk hA
    obtain ⟨s1, s2, s3⟩ := rect_mk hE
    exact h a b c d A B (B + D - A) D E F (F + H - E) H ha hb hc hd ⟨r1, r2, r3, h1, h2⟩
      ⟨s1, s2, s3, h3, h4⟩
  · intro h a b c d P Q R S P' Q' R' S' ha hb hc hd ⟨r1, r2, r3, r4, r5⟩ ⟨s1, s2, s3, s4, s5⟩
    obtain rfl := rect_fourth r1 r2 r3
    obtain rfl := rect_fourth s1 s2 s3
    exact h a b c d ha hb hc hd P Q S P' Q' S' (by rw [angle_comm]; exact r2)
      (by rw [angle_comm]; exact s2) r4 r5 s4 s5

theorem c20_equiv : c20 ↔ Blind.c20 := by
  constructor
  · intro h a b c ha hb hc A B D E F H hA hE h1 h2 h3 h4
    obtain ⟨r1, r2, r3⟩ := rect_mk hA
    have he := rt_coord hE
    have d1 : dist F (F + H - E) = dist E H := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    have d2 : dist (F + H - E) H = dist E F := by
      rw [dist_eq_norm, dist_eq_norm, show F + H - E - H = -(E - F) by abel, norm_neg]
    refine h a b c A B (B + D - A) D E F (F + H - E) H ha hb hc ⟨r1, r2, r3, h1, h2⟩
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h4⟩
    · rw [d1, h3, h4]
    · rw [d1, d2, h3, h4]
    · rw [d2, dist_comm H E, h3, h4]
    · rw [angle_comm]; exact hE
    all_goals
      rw [Prop47to48Aux.angle_eq_pi_div_two_iff_coord]
      simp only [PiLp.add_apply, PiLp.sub_apply]
    · linear_combination -he
    · linear_combination he
    · linear_combination -he
  · intro h a b c P Q R S X X' Y' Y ha hb hc ⟨r1, r2, r3, r4, r5⟩ ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩
    obtain rfl := rect_fourth r1 r2 r3
    obtain rfl := rect_fourth (s1.trans s2) s4 s5
    have hb' : dist X X' = b := by rw [s1, s2, s3, dist_comm, s8]
    exact h a b c ha hb hc P Q S X X' Y (by rw [angle_comm]; exact r2)
      (by rw [angle_comm]; exact s4) r4 r5 hb' s8

theorem c22_equiv : c22 ↔ Blind.c22 := by
  constructor
  · intro h A B C D E F hs
    obtain ⟨h1, h2⟩ := (simTri_iff A B C D E F).1 hs
    exact h A B C D E F h1 h2
  · intro h A B C D E F h1 h2
    exact h A B C D E F ((simTri_iff A B C D E F).2 ⟨h1, h2⟩)

theorem c30_equiv : c30 ↔ Blind.c30 := by
  constructor
  · intro h A B D E F H h1 h2 ha
    have := h A B (B + (D - A)) D E F (F + (H - E)) H h1 rfl h2 rfl ha
    simp only [Blind.pgram, add_sub_assoc]; exact this
  · intro h A B C D E F G H h1 hC h2 hG ha
    subst hC hG
    have := h A B D E F H h1 h2 ha
    simp only [Blind.pgram, add_sub_assoc] at this; exact this

theorem c37_equiv : c37 ↔ Blind.c37 := Iff.rfl

private lemma par_iff (A B C D : Pt) (k : ℝ) : D - C = k • (A - B) ↔ C - D = k • (B - A) := by
  constructor <;> intro h
  · rw [← neg_sub D C, h, ← smul_neg, neg_sub]
  · rw [← neg_sub C D, h, ← smul_neg, neg_sub]

theorem c39_equiv : c39 ↔ Blind.c39 := by
  constructor
  · intro h A B C D E h1 h2 ⟨k, hk, e1⟩ he hr
    exact h A B C D E h1 h2 hr ⟨k, hk, (par_iff A B C D k).1 e1⟩ he
  · intro h A B C D E h1 h2 hr ⟨k, hk, e1⟩ he
    exact h A B C D E h1 h2 ⟨k, hk, (par_iff A B C D k).2 e1⟩ he hr

/-! ### Book VII -/

private lemma anth_step {a b : ℕ} (hb : 0 < b) (hnd : ¬ b ∣ a) : anth a b = anth b (a % b) := by
  obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [anth.eq_2, if_neg hnd]

private lemma anth_dvd {a b : ℕ} (hb : 0 < b) (hd : b ∣ a) : anth a b = b := by
  obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [anth.eq_2, if_pos hd]

private lemma mod_pos_of {a b : ℕ} (hnd : ¬ b ∣ a) : 0 < a % b :=
  Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)

private lemma anth_of_iter : ∀ (k a b : ℕ), 0 < b →
    (∀ j < k, ¬ (Blind.eStep^[j] (a, b)).2 ∣ (Blind.eStep^[j] (a, b)).1) →
    (Blind.eStep^[k] (a, b)).2 = 1 → anth a b = 1 := by
  intro k
  induction k with
  | zero =>
    intro a b _ _ h1
    change b = 1 at h1
    subst h1
    exact anth_dvd one_pos (one_dvd a)
  | succ k ih =>
    intro a b hb hk h1
    have h0 := hk 0 (Nat.succ_pos k)
    change ¬ b ∣ a at h0
    rw [anth_step hb h0]
    refine ih b (a % b) (mod_pos_of h0) (fun j hj => ?_) ?_
    · have := hk (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    · rwa [Function.iterate_succ_apply] at h1

private lemma iter_of_anth : ∀ (b a : ℕ), 0 < b → anth a b = 1 →
    ∃ k, (∀ j < k, ¬ (Blind.eStep^[j] (a, b)).2 ∣ (Blind.eStep^[j] (a, b)).1) ∧
      (Blind.eStep^[k] (a, b)).2 = 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb h
    by_cases hd : b ∣ a
    · rw [anth_dvd hb hd] at h
      exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j), h⟩
    · rw [anth_step hb hd] at h
      obtain ⟨k, hk, h1⟩ := ih (a % b) (Nat.mod_lt a hb) b (mod_pos_of hd) h
      refine ⟨k + 1, fun j hj => ?_, ?_⟩
      · rcases j with _ | j
        · exact hd
        · rw [Function.iterate_succ_apply]; exact hk j (by omega)
      · rw [Function.iterate_succ_apply]; exact h1

private lemma relPrime_iff (a b : ℕ) : Blind.RelPrime a b ↔ Nat.Coprime a b := by
  constructor
  · intro h; exact h _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  · intro h d h1 h2
    have := Nat.dvd_gcd h1 h2
    rw [Nat.Coprime.gcd_eq_one h] at this
    exact Nat.dvd_one.1 this

theorem c41_equiv : c41 ↔ Blind.c41 := by
  constructor
  · intro h a b hb hab k hk h1
    rw [relPrime_iff]; exact h a b hb hab (anth_of_iter k a b hb hk h1)
  · intro h a b hb hab han
    obtain ⟨k, hk, h1⟩ := iter_of_anth b a hb han
    rw [← relPrime_iff]; exact h a b hb hab k hk h1

theorem c43_equiv : c43 ↔ Blind.c43 := by
  constructor
  · intro h a b c d ha hb hc h1 h2 hg; exact h a b c d ha hb hc hg h1 h2
  · intro h a b c d ha hb hc hg h1 h2; exact h a b c d ha hb hc h1 h2 hg

private lemma isPart_iff {a b n : ℕ} : IsPart a b n ↔ Blind.PartOf n a b := by
  unfold IsPart Blind.PartOf
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by rw [← h2]; ring⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by rw [h2]; ring⟩

private lemma parts_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (∃ m n, IsParts a b m n) ↔ (∃ m n, Blind.PartsOf m n a b) := by
  constructor
  · rintro ⟨m, n, -, -, -, hd⟩
    have h1 : a ≠ 1 := by rintro rfl; exact hd (one_dvd b)
    exact ⟨a, b, by omega, hab, hd, 1, one_pos, (mul_one a).symm, (mul_one b).symm⟩
  · rintro ⟨m, n, hm, -, hmn, q, hq, rfl, rfl⟩
    refine ⟨m * q, n * q, Nat.mul_pos (by omega) hq, hab, rfl, ?_⟩
    rwa [mul_dvd_mul_iff_right hq.ne']

theorem c45_equiv : c45 ↔ Blind.c45 := by
  have hp : ∀ a b : ℕ, (∃ n, IsPart a b n) ↔ (∃ n, Blind.PartOf n a b) := fun a b =>
    exists_congr fun n => isPart_iff
  constructor
  · intro h a b ha hab; rw [← hp, ← parts_iff ha hab]; exact h a b ha hab
  · intro h a b ha hab; rw [hp, parts_iff ha hab]; exact h a b ha hab

theorem c46_equiv : c46 ↔ Blind.c46 := by
  constructor
  · intro h n a b c d ha hc h1 h2
    rw [← isPart_iff] at h1; rw [← isPart_iff] at h2; rw [← isPart_iff]
    have hb : 0 < b := by rw [← h1.2]; exact Nat.mul_pos ha (by have := h1.1; omega)
    have hd : 0 < d := by rw [← h2.2]; exact Nat.mul_pos hc (by have := h2.1; omega)
    exact h a b c d n ha hb hc hd h1 h2
  · intro h a b c d n ha hb hc hd h1 h2
    rw [isPart_iff] at h1; rw [isPart_iff] at h2; rw [isPart_iff]
    exact h n a b c d ha hc h1 h2

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · intro h n a b c d hc hd hca hdb h1 h2
    rw [← isPart_iff] at h1; rw [← isPart_iff] at h2; rw [← isPart_iff]
    exact h a b c d n (by omega) (by omega) hc hd h1 h2 hca hdb
  · intro h a b c d n ha hb hc hd h1 h2 hca hdb
    rw [isPart_iff] at h1; rw [isPart_iff] at h2; rw [isPart_iff]
    exact h n a b c d hc hd hca hdb h1 h2

theorem c40_equiv : c40 ↔ Blind.c40 := Iff.rfl

private lemma mparts_pos {a b m n : ℕ} (h : IsMParts a b m n) : 0 < a ∧ 0 < b := by
  obtain ⟨hm, hmn, _, q, hq, rfl, rfl⟩ := h
  exact ⟨Nat.mul_pos (by omega) hq, Nat.mul_pos (by omega) hq⟩

theorem c47_equiv : c47 ↔ Blind.c47 := by
  constructor
  · intro h m n a b c d h1 h2
    exact h a b c d m n (mparts_pos h1).1 (mparts_pos h1).2 (mparts_pos h2).1 (mparts_pos h2).2 h1 h2
  · intro h a b c d m n _ _ _ _ h1 h2
    exact h m n a b c d h1 h2

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · intro h m n a b c d hca hdb h1 h2
    exact h a b c d m n (mparts_pos h1).1 (mparts_pos h1).2 (mparts_pos h2).1 (mparts_pos h2).2 h1 h2 hca hdb
  · intro h a b c d m n _ _ _ _ h1 h2 hca hdb
    exact h m n a b c d hca hdb h1 h2

theorem c50_equiv : c50 ↔ Blind.c50 := by
  constructor
  · intro h n a b c d ha hc h1 h2
    rw [← isPart_iff] at h1 h2
    have hb : 0 < b := by rw [← h1.2]; exact Nat.mul_pos ha (by have := h1.1; omega)
    have hd : 0 < d := by rw [← h2.2]; exact Nat.mul_pos hc (by have := h2.1; omega)
    obtain ⟨p1, p2⟩ := h a b c d n ha hb hc hd h1 h2
    exact ⟨fun k hk => isPart_iff.1 (p1 k (isPart_iff.2 hk)), fun m k hk => p2 m k hk⟩
  · intro h a b c d n ha _ hc _ h1 h2
    obtain ⟨p1, p2⟩ := h n a b c d ha hc (isPart_iff.1 h1) (isPart_iff.1 h2)
    exact ⟨fun k hk => isPart_iff.2 (p1 k (isPart_iff.1 hk)), fun m k hk => p2 m k hk⟩

end OldestOpen.Listed.r2u06
