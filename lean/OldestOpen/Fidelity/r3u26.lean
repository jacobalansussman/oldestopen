import OldestOpen.Listed.r3u26a
import OldestOpen.Listed.r3u26b
import OldestOpen.Fidelity.r3u26Blind

/-!
# r3u26: main statements against the blind ones

Each `<name>_equiv` turns one statement into the other. Records whose two statements differ in
content have no theorem here (see `lean-out/r3u26-fidelity.json`).
-/

namespace OldestOpen.Listed.r3u26

open OldestOpen.Euclid EuclideanGeometry Real

namespace Fid

lemma notMem_of_not_collinear {x y z : Pt} (h : ¬ Collinear ℝ ({x, y, z} : Set Pt)) :
    x ∉ line[ℝ, y, z] := fun hm => h (collinear_insert_of_mem_affineSpan_pair hm)

lemma not_collinear_of_notMem {x y z : Pt} (hyz : y ≠ z) (h : x ∉ line[ℝ, y, z]) :
    ¬ Collinear ℝ ({x, y, z} : Set Pt) := fun hc =>
  h (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hyz)

lemma ai_rot {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : AffineIndependent ℝ ![b, c, a] := by
  rw [affineIndependent_iff_not_collinear_set] at h ⊢
  have e : ({b, c, a} : Set Pt) = {a, b, c} := by ext; simp; tauto
  rwa [e]

lemma ncol_perm {a b c : Pt} (s : Set Pt) (e : s = {a, b, c})
    (h : ¬ Collinear ℝ ({a, b, c} : Set Pt)) : ¬ Collinear ℝ s := e ▸ h

/-- Diagonals crossing (with no three vertices on a line) is the same as each diagonal's line
strictly separating the other two vertices. -/
lemma convexQuad_iff (a b c d : Pt) :
    Ha.ConvexQuad a b c d ↔ (line[ℝ, b, d].SOppSide a c ∧ line[ℝ, a, c].SOppSide b d) := by
  constructor
  · rintro ⟨⟨h1, -, -, h4⟩, P, hAPC, hBPD⟩
    rw [affineIndependent_iff_not_collinear_set] at h1 h4
    refine ⟨hAPC.sOppSide_of_notMem_of_mem ?_ hBPD.wbtw.mem_affineSpan,
      hBPD.sOppSide_of_notMem_of_mem ?_ hAPC.wbtw.mem_affineSpan⟩
    · exact notMem_of_not_collinear (ncol_perm _ (by ext; simp; tauto) h4)
    · exact notMem_of_not_collinear (ncol_perm _ (by ext; simp; tauto) h1)
  · rintro ⟨h1, h2⟩
    have hbd : b ≠ d := by rintro rfl; exact AffineSubspace.not_sOppSide_self _ _ h2
    have hac : a ≠ c := by rintro rfl; exact AffineSubspace.not_sOppSide_self _ _ h1
    have na := h1.left_notMem
    have nc := h1.right_notMem
    have nb := h2.left_notMem
    have nd := h2.right_notMem
    obtain ⟨p, hp, hsp⟩ := h1.exists_sbtw
    obtain ⟨q, hq, hsq⟩ := h2.exists_sbtw
    have hp' : p ∈ line[ℝ, a, c] := hsp.wbtw.mem_affineSpan
    have hq' : q ∈ line[ℝ, b, d] := hsq.wbtw.mem_affineSpan
    have hpq : p = q := by
      by_contra hne
      have hcol : Collinear ℝ ({p, q, b, d} : Set Pt) :=
        collinear_insert_insert_of_mem_affineSpan_pair hp hq'
      have hb : b ∈ line[ℝ, p, q] := hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
      exact nb (affineSpan_pair_le_of_mem_of_mem hp' hq hb)
    subst hpq
    refine ⟨⟨?_, ?_, ?_, ?_⟩, p, hsp, hsq⟩
    · rw [affineIndependent_iff_not_collinear_set]
      exact ncol_perm _ (by ext; simp; tauto) (not_collinear_of_notMem hac nb)
    · rw [affineIndependent_iff_not_collinear_set]
      exact ncol_perm _ (by ext; simp; tauto) (not_collinear_of_notMem hbd nc)
    · rw [affineIndependent_iff_not_collinear_set]
      exact ncol_perm _ (by ext; simp; tauto) (not_collinear_of_notMem hac nd)
    · rw [affineIndependent_iff_not_collinear_set]
      exact ncol_perm _ (by ext; simp; tauto) (not_collinear_of_notMem hbd na)

end Fid

theorem c01_equiv : c01 ↔ Blind.c01 := by
  unfold c01 Blind.c01
  constructor
  · rintro ⟨hq, ht⟩
    refine ⟨fun a b c d h1 h2 => hq a b c d ((Fid.convexQuad_iff a b c d).2 ⟨h1, h2⟩), ?_⟩
    intro a b c h
    have h' := ht c a b (Fid.ai_rot (Fid.ai_rot h))
    have e : ({c, a, b} : Set Pt) = {a, b, c} := by ext; simp; tauto
    rw [e] at h'
    rw [h']; ring
  · rintro ⟨hq, ht⟩
    refine ⟨fun A B C D h => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := (Fid.convexQuad_iff A B C D).1 h
      exact hq A B C D h1 h2
    intro A B C h
    have h' := ht B C A (Fid.ai_rot h)
    have e : ({B, C, A} : Set Pt) = {A, B, C} := by ext; simp; tauto
    rw [e] at h'
    rw [h']; ring

theorem c06_equiv : c06 ↔ Blind.c06 := by
  unfold c06 Blind.c06
  constructor
  · intro h L hL
    refine ⟨strictAnti_nat_of_succ_lt fun n => (h L hL n).2, fun n => ?_⟩
    cases n with
    | zero => simpa using hL
    | succ n => exact (h L hL n).1
  · intro h L hL n
    exact ⟨(h L hL).2 (n + 1), (h L hL).1 (Nat.lt_succ_self n)⟩

theorem c09_equiv : c09 ↔ Blind.c09 := by
  unfold c09 Blind.c09
  constructor
  · intro h M N hMN
    obtain ⟨X, R, h1, h2, h3, h4, h5, h6, h7⟩ := h M N hMN
    exact ⟨X, R, h1, h2, h3, h4, h3.trans h4.symm, h5, h6, h7⟩
  · intro h M N hMN
    obtain ⟨X, R, h1, h2, h3, h4, -, h5, h6, h7⟩ := h M N hMN
    exact ⟨X, R, h1, h2, h3, h4, h5, h6, h7⟩

theorem c12_equiv : c12 ↔ Blind.c12 := by
  unfold c12 Blind.c12
  constructor
  · intro h a b c hi
    obtain ⟨h1, h2, h3⟩ := h a b c hi
    exact ⟨h2, by linarith [dist_comm a b, dist_comm b c, dist_comm c a],
      by linarith [dist_comm a b, dist_comm b c, dist_comm c a]⟩
  · intro h a b c hi
    obtain ⟨h1, h2, h3⟩ := h a b c hi
    exact ⟨by linarith [dist_comm a b, dist_comm b c, dist_comm c a], h1,
      by linarith [dist_comm a b, dist_comm b c, dist_comm c a]⟩

theorem c13_equiv : c13 ↔ Blind.c13 := Iff.rfl

theorem c21_equiv : c21 ↔ Blind.c21 := by
  unfold c21 Blind.c21
  constructor
  · intro h a b hab
    obtain ⟨F, hF, hi⟩ := h a b hab b (right_mem_affineSpan_pair ℝ a b)
    refine ⟨F, hF, ?_⟩
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp only [vsub_eq_sub]
    rw [show a - b = -(b - a) by abel, inner_neg_left, real_inner_comm, hi, neg_zero]
  · intro h A B hAB C hC
    by_cases hCA : C = A
    · subst hCA
      obtain ⟨e, he, ha⟩ := h B C (Ne.symm hAB)
      refine ⟨e, he, ?_⟩
      rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at ha
      simp only [vsub_eq_sub] at ha
      rw [real_inner_comm]; exact ha
    · obtain ⟨e, he, ha⟩ := h A C (Ne.symm hCA)
      refine ⟨e, he, ?_⟩
      rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at ha
      simp only [vsub_eq_sub] at ha
      obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hC
      rw [AffineMap.lineMap_apply] at ha hCA ⊢
      simp only [vsub_eq_sub, vadd_eq_add] at ha hCA ⊢
      have ht : t ≠ 0 := by rintro rfl; apply hCA; simp
      have e1 : A - (t • (B - A) + A) = -(t • (B - A)) := by abel
      rw [e1, real_inner_comm, inner_neg_right, inner_smul_right] at ha
      simp only [conj_trivial, neg_eq_zero, mul_eq_zero, ht, false_or] at ha
      exact ha

theorem c24_equiv : c24 ↔ Blind.c24 := by
  unfold c24 Blind.c24
  constructor
  · intro H m N d hN hd
    obtain ⟨h1, h2⟩ := H (N / 2) d (by positivity) hd
    dsimp only
    refine ⟨fun hl => ⟨by linarith [(h1 hl).1], by ring⟩, fun hl => ⟨by linarith [(h2 hl).1], by ring⟩⟩
  · intro H h d hh hd
    obtain ⟨h1, h2⟩ := H 0 (2 * h) d (by positivity) hd
    have e : 2 * h / 2 = h := by ring
    simp only [e, zero_add] at h1 h2
    exact ⟨fun hl => ⟨by linarith [(h1 hl).1], by ring⟩, fun hl => ⟨by linarith [(h2 hl).1], by ring⟩⟩

theorem c07_equiv : c07 ↔ Blind.c07 := Iff.rfl

theorem c22_equiv : c22 ↔ Blind.c22 := Iff.rfl

set_option maxHeartbeats 4000000 in
private lemma eo7 (a b c d e f g : Prop) :
    Ha.ExactlyOne [a, b, c, d, e, f, g] ↔ ∃! i : Fin 7, ![a, b, c, d, e, f, g] i := by
  unfold Ha.ExactlyOne
  simp only [List.foldr_cons, List.foldr_nil, or_false, List.pairwise_cons, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
    ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ, Fin.exists_fin_zero, Fin.forall_fin_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_inj, Fin.succ_ne_zero, Fin.succ_zero_eq_one,
    false_or, imp_false]
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    by_cases he : e <;> by_cases hf : f <;> by_cases hg : g <;>
    simp [ha, hb, hc, hd, he, hf, hg, Fin.ext_iff]

set_option maxHeartbeats 4000000 in
private lemma c14_key (A B C D : Pt) (i : Fin 7) :
    ![Ha.Square A B C D, Ha.Oblong A B C D, Ha.Rhombus A B C D, Ha.Rhomboid A B C D,
      Ha.IsoscelesTrapezium A B C D, Ha.ScaleneTrapezium A B C D, Ha.Trapezoid A B C D] i ↔
      Blind.quadKind A B C D i := by
  fin_cases i <;>
    simp [Blind.quadKind, Ha.Square, Ha.Oblong, Ha.Rhombus, Ha.Rhomboid, Ha.IsoscelesTrapezium,
      Ha.ScaleneTrapezium, Ha.Trapezoid, Ha.Par, Ha.Equi, Ha.Rect, Ha.OnePair, Ha.LegsEq] <;> tauto

theorem c14_equiv : c14 ↔ Blind.c14 := by
  unfold c14 Blind.c14
  constructor
  · intro H A B C D h1 h2 h3 h4 h5 h6
    have := H A B C D ⟨h1, h2, h3, h4⟩ h5 h6
    rw [eo7] at this
    exact (existsUnique_congr (c14_key A B C D)).1 this
  · rintro H A B C D ⟨h1, h2, h3, h4⟩ h5 h6
    rw [eo7]
    exact (existsUnique_congr (c14_key A B C D)).2 (H A B C D h1 h2 h3 h4 h5 h6)

end OldestOpen.Listed.r3u26
