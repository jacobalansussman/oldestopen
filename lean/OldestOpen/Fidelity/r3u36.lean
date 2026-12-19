import Mathlib
import OldestOpen.Listed.r3u36a
import OldestOpen.Listed.r3u36b
import OldestOpen.Fidelity.r3u36Blind

/-!
# Unit r3u36: equivalence of the main and blind statements

Each theorem turns one statement into the other. Pairs whose content differs are left out (see the
fidelity report).
-/

namespace OldestOpen.Listed.r3u36.Fidelity

open EuclideanGeometry OldestOpen.Euclid OldestOpen.Euclid.BookI MeasureTheory
open scoped Real RealInnerProductSpace

lemma ip (x y : Pt) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  have : ⟪x, y⟫ = ∑ i, ⟪x i, y i⟫ := PiLp.inner_apply x y
  simp [Fin.sum_univ_two] at this
  linarith

/-- In the plane, with `n ⟂ e`, the component of `v` across `e` is along `n`. -/
lemma key (e n v t : Pt) (he : e ≠ 0) (h : ⟪n, e⟫ = 0) :
    ⟪t, v - (⟪v, e⟫ / ⟪e, e⟫) • e⟫ * ⟪n, n⟫ = ⟪v, n⟫ * ⟪t, n⟫ := by
  have hee : ⟪e, e⟫ ≠ 0 := by simpa using he
  have hid : ⟪t, v⟫ * ⟪e, e⟫ * ⟪n, n⟫ = ⟪v, e⟫ * ⟪t, e⟫ * ⟪n, n⟫ + ⟪v, n⟫ * ⟪t, n⟫ * ⟪e, e⟫ := by
    have h' : n 0 * e 0 + n 1 * e 1 = 0 := by rw [ip] at h; exact h
    simp only [ip]
    linear_combination (t 0 * (v 0 * (e 1 * n 1 - e 0 * n 0) - v 1 * (e 0 * n 1 + e 1 * n 0)) +
      t 1 * (v 1 * (e 0 * n 0 - e 1 * n 1) - v 0 * (e 1 * n 0 + e 0 * n 1))) * h'
  rw [inner_sub_right, real_inner_smul_right]
  have hq : ⟪v, e⟫ / ⟪e, e⟫ * ⟪e, e⟫ = ⟪v, e⟫ := div_mul_cancel₀ _ hee
  apply mul_left_cancel₀ hee
  linear_combination hid - ⟪t, e⟫ * ⟪n, n⟫ * hq

lemma hull_rect (P u v : Pt) :
    convexHull ℝ ({P, P + u, P + u + v, P + v} : Set Pt) = Blind.rect P u v := by
  apply le_antisymm
  · apply convexHull_min
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      simp only [Blind.rect, Set.mem_ofPred_eq]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, by simp, 0, by simp, by simp⟩
      · exact ⟨1, by simp, 0, by simp, by simp⟩
      · exact ⟨1, by simp, 1, by simp, by simp⟩
      · exact ⟨0, by simp, 1, by simp, by simp⟩
    · intro x hx y hy a b ha hb hab
      simp only [Blind.rect, Set.mem_ofPred_eq] at hx hy ⊢
      obtain ⟨s1, hs1, t1, ht1, rfl⟩ := hx
      obtain ⟨s2, hs2, t2, ht2, rfl⟩ := hy
      refine ⟨a * s1 + b * s2, ⟨by nlinarith [hs1.1, hs2.1], by nlinarith [hs1.2, hs2.2]⟩,
        a * t1 + b * t2, ⟨by nlinarith [ht1.1, ht2.1], by nlinarith [ht1.2, ht2.2]⟩, ?_⟩
      obtain rfl : b = 1 - a := by linarith
      module
  · intro x hx
    simp only [Blind.rect, Set.mem_ofPred_eq] at hx
    obtain ⟨s, hs, t, ht, rfl⟩ := hx
    have hc := convex_convexHull ℝ ({P, P + u, P + u + v, P + v} : Set Pt)
    have m : ∀ y ∈ ({P, P + u, P + u + v, P + v} : Set Pt),
        y ∈ convexHull ℝ ({P, P + u, P + u + v, P + v} : Set Pt) := fun y hy => subset_convexHull ℝ _ hy
    have h1 : P + t • v ∈ convexHull ℝ ({P, P + u, P + u + v, P + v} : Set Pt) :=
      hc.segment_subset (m P (by simp)) (m (P + v) (by simp))
        ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, by module⟩
    have h2 : P + u + t • v ∈ convexHull ℝ ({P, P + u, P + u + v, P + v} : Set Pt) :=
      hc.segment_subset (m (P + u) (by simp)) (m (P + u + v) (by simp))
        ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, by module⟩
    exact hc.segment_subset h1 h2 ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, by module⟩

lemma isRect_of (a u v : Pt) (hu : u ≠ 0) (hv : v ≠ 0) (huv : ⟪u, v⟫ = 0) :
    Ha.IsRect a (a + u) (a + u + v) (a + v) := by
  refine ⟨by simpa using hu, by simpa using hv, ?_, by abel⟩
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simp only [vsub_eq_sub, add_sub_cancel_left]
  rw [real_inner_comm]; exact huv

lemma hull_of_rect {P Q R S : Pt} (hR : R = Q + (S - P)) :
    convexHull ℝ ({P, Q, R, S} : Set Pt) = Blind.rect P (Q - P) (S - P) := by
  rw [← hull_rect]; congr 1; rw [hR]; simp

lemma inner_of_rect {P Q S : Pt} (hang : ∠ S P Q = π / 2) : ⟪Q - P, S - P⟫ = 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at hang
  rw [real_inner_comm]; exact hang

lemma dist_add (a u : Pt) : dist a (a + u) = ‖u‖ := by
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left]

theorem c06_equiv : OldestOpen.Listed.r3u36.c06 ↔ OldestOpen.Listed.r3u36.Blind.c06 := Iff.rfl

theorem c21_equiv : OldestOpen.Listed.r3u36.c21 ↔ OldestOpen.Listed.r3u36.Blind.c21 := by
  constructor
  · intro hM a u v c d hd hu hv huv
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu; linarith
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv; linarith
    have h := hM a (a + u) (a + u + v) (a + v) c (isRect_of a u v hu0 hv0 huv)
      (by rw [dist_add, dist_add, hu, hv])
    rw [hull_rect, dist_add, hu] at h
    exact h
  · rintro hB P Q R S c ⟨hPQ, hPS, hang, hR⟩ hd
    rw [hull_of_rect hR]
    exact hB P (Q - P) (S - P) c (dist P Q) (dist_pos.2 hPQ) (by rw [dist_comm, dist_eq_norm])
      (by rw [hd, dist_comm, dist_eq_norm]) (inner_of_rect hang)

theorem c22_equiv : OldestOpen.Listed.r3u36.c22 ↔ OldestOpen.Listed.r3u36.Blind.c22 := by
  constructor
  · intro hM a u v hu hv huv
    have h := hM a (a + u) (a + u + v) (a + v) (isRect_of a u v hu hv huv)
    rw [hull_rect, dist_add, dist_add] at h
    exact h
  · rintro hB P Q R S ⟨hPQ, hPS, hang, hR⟩
    rw [hull_of_rect hR, hB P (Q - P) (S - P) (sub_ne_zero.2 hPQ.symm) (sub_ne_zero.2 hPS.symm)
      (inner_of_rect hang), dist_comm P Q, dist_comm P S, dist_eq_norm, dist_eq_norm]

theorem c23_equiv : OldestOpen.Listed.r3u36.c23 ↔ OldestOpen.Listed.r3u36.Blind.c23 := by
  constructor
  · intro hM a u v w hu hv hw huv huw hvw
    exact hM a u v w hu hv hw huv hvw huw
  · intro hB P u v w hu hv hw huv hvw huw
    exact hB P u v w hu hv hw huv huw hvw

theorem c24_equiv : OldestOpen.Listed.r3u36.c24 ↔ OldestOpen.Listed.r3u36.Blind.c24 := by
  constructor
  · intro hM A B C D hS hD heq
    have hDB : D ≠ B := by rintro rfl; exact hD hS.wbtw.mem_affineSpan
    obtain ⟨⟨h1, h2⟩, h3⟩ := hM A B C D hS hDB heq
    exact ⟨h1, h2, fun E hE hEB => (h3 E hE hEB).2⟩
  · intro hB A B C D hS hDB heq
    have hsum := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi D hS.angle₁₂₃_eq_pi
    rw [EuclideanGeometry.angle_comm D B A] at hsum
    have h1 : ∠ A B D = π / 2 := by linarith
    have h2 : ∠ D B C = π / 2 := by linarith
    have hi1 : inner ℝ (A - B) (D - B) = 0 := by
      rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h1
      simpa using h1
    have hi2 : inner ℝ (C - B) (D - B) = 0 := by
      rw [EuclideanGeometry.angle_comm, EuclideanGeometry.angle,
        ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h2
      simpa using h2
    have hD : D ∉ line[ℝ, A, C] := by
      intro hD
      obtain ⟨r, hr⟩ := Prop43to46Aux.mem_line_iff.1 hD
      have e : D - B = (1 - r) • (A - B) + r • (C - B) := by rw [hr]; module
      have hdd : ⟪D - B, D - B⟫ = 0 := by
        nth_rewrite 1 [e]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hi1, hi2]; simp
      exact hDB (sub_eq_zero.1 (inner_self_eq_zero.1 hdd))
    obtain ⟨h1', h2', h3⟩ := hB A B C D hS hD heq
    refine ⟨⟨h1', h2'⟩, fun E hE hEB => ⟨?_, h3 E hE hEB⟩⟩
    have h3' := h3 E hE hEB
    rw [affineIndependent_iff_not_collinear_set,
      EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
    rintro (h | h | h | h)
    · exact hEB h
    · exact hDB h
    · rw [h3'] at h; linarith [Real.pi_pos]
    · rw [h3'] at h; linarith [Real.pi_pos]

theorem c25_equiv : OldestOpen.Listed.r3u36.c25 ↔ OldestOpen.Listed.r3u36.Blind.c25 :=
  ⟨fun h A B C F h1 h2 h3 h4 => h A B C h1 h2 F h3 h4, fun h A B C h1 h2 F h3 h4 => h A B C F h1 h2 h3 h4⟩

lemma ai_swap {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : AffineIndependent ℝ ![A, C, B] := by
  rw [affineIndependent_iff_not_collinear_set] at h ⊢
  rwa [Set.pair_comm]

theorem c26_equiv : OldestOpen.Listed.r3u36.c26 ↔ OldestOpen.Listed.r3u36.Blind.c26 := by
  constructor
  · intro hM A B C F hAI heq hac hF hperp
    obtain ⟨H, hS, hH⟩ := hM A C B (ai_swap hAI) heq hac
    have hAC : A ≠ C := fun h => by
      have := hAI.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
      simp [h] at this
    have hCA : ⟪C - A, C - A⟫ ≠ 0 := by simpa [sub_eq_zero] using hAC.symm
    obtain ⟨r, hr⟩ := Prop43to46Aux.mem_line_iff.1 hF
    obtain ⟨s, hs⟩ := Prop43to46Aux.mem_line_iff.1 hS.wbtw.mem_affineSpan
    have e : B - F = (B - H) + (s - r) • (C - A) := by rw [hr, hs]; module
    have e1 : ⟪B - F, C - A⟫ = 0 := hperp
    have e2 : ⟪B - H, C - A⟫ = 0 := hH
    rw [e, inner_add_left, real_inner_smul_left, e2, zero_add] at e1
    have hsr : s - r = 0 := (mul_eq_zero.1 e1).resolve_right hCA
    have hFH : F = H := by rw [hr, hs, show r = s by linarith]
    rw [hFH]; exact hS
  · intro hB A B C hAI heq hac
    have hAB : A ≠ B := fun h => by
      have := hAI.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
      simp [h] at this
    have hBA : ⟪B - A, B - A⟫ ≠ 0 := by simpa [sub_eq_zero] using hAB.symm
    set k := ⟪C - A, B - A⟫ / ⟪B - A, B - A⟫ with hk
    have hperp : ⟪C - (A + k • (B - A)), B - A⟫ = 0 := by
      rw [show C - (A + k • (B - A)) = (C - A) - k • (B - A) by abel, inner_sub_left,
        real_inner_smul_left, hk, div_mul_cancel₀ _ hBA, sub_self]
    have := hB A C B (A + k • (B - A)) (ai_swap hAI) heq hac (Prop43to46Aux.mem_line_iff.2 ⟨k, rfl⟩) hperp
    exact ⟨_, this, hperp⟩

theorem c27_equiv : OldestOpen.Listed.r3u36.c27 ↔ OldestOpen.Listed.r3u36.Blind.c27 := by
  constructor
  · intro hM O P t hP ht hi
    obtain ⟨h1, h2⟩ := hM O P t hP ht hi
    exact ⟨h1.trans h2.symm, h1⟩
  · intro hB O A t hA ht hi
    obtain ⟨h1, h2⟩ := hB O A t hA ht hi
    exact ⟨h2, h1.symm.trans h2⟩

lemma comp_facts {O A P : Pt} (hAO : A ≠ O) :
    let e := A - O
    let c := (P - O) - (⟪P - O, e⟫ / ⟪e, e⟫) • e
    e ≠ 0 ∧ ⟪c, e⟫ = 0 ∧ ⟪P - O, c⟫ = ⟪c, c⟫ := by
  intro e c
  have he : e ≠ 0 := sub_ne_zero.2 hAO
  have hee : ⟪e, e⟫ ≠ 0 := by simpa using he
  have hce : ⟪c, e⟫ = 0 := by
    simp only [c]; rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hee, sub_self]
  have hec : ⟪e, c⟫ = 0 := by rw [real_inner_comm]; exact hce
  refine ⟨he, hce, ?_⟩
  have : P - O = c + (⟪P - O, e⟫ / ⟪e, e⟫) • e := by simp [c]
  nth_rewrite 1 [this]
  rw [inner_add_left, real_inner_smul_left, hec, mul_zero, add_zero]

theorem c28_equiv : OldestOpen.Listed.r3u36.c28 ↔ OldestOpen.Listed.r3u36.Blind.c28 := by
  constructor
  · intro hM O e n P Q t he hn hne hP hQ hPQ hk _ ht htP hs
    obtain ⟨k, hk⟩ := hk
    have hAe : (O + e -ᵥ O) = e := by simp
    have hnn : 0 < ⟪n, n⟫ := lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (by simpa using hn))
    refine hM O (O + e) P Q t (by simpa using he) hPQ (by rw [hP, dist_comm, dist_add])
      (by rw [hQ, dist_comm, dist_add]) ⟨k, by rw [hAe]; exact hk⟩ ht htP ?_
    rw [hAe]
    show ⟪t, (P - O) - (⟪P - O, e⟫ / ⟪e, e⟫) • e⟫ < 0
    have hkey := key e n (P - O) t he hne
    by_contra hX; push Not at hX
    nlinarith [mul_nonneg hX hnn.le]
  · intro hB O A P Q t hAO hPQ hP hQ hc ht htP hs
    obtain ⟨he, hce, hvc⟩ := comp_facts (P := P) hAO
    set c := (P - O) - (⟪P - O, A - O⟫ / ⟪A - O, A - O⟫) • (A - O) with hcdef
    have hs' : ⟪t, c⟫ < 0 := hs
    have hcn : c ≠ 0 := by intro h0; rw [h0, inner_zero_right] at hs'; exact lt_irrefl _ hs'
    have hcc : 0 < ⟪c, c⟫ := lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (by simpa using hcn))
    exact hB O (A - O) c P Q t he hcn hce (by rw [hP, dist_eq_norm]) (by rw [hQ, dist_eq_norm]) hPQ hc
      (by rw [hvc]; exact hcc.ne') ht htP (by rw [hvc]; exact mul_neg_of_neg_of_pos hs' hcc)

theorem c29_equiv : OldestOpen.Listed.r3u36.c29 ↔ OldestOpen.Listed.r3u36.Blind.c29 := by
  constructor
  · intro hM O e n P Q t he hn hne hP hQ hPQ hk _ ht htP hs
    obtain ⟨k, hk⟩ := hk
    have hAe : (O + e -ᵥ O) = e := by simp
    have hnn : 0 < ⟪n, n⟫ := lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (by simpa using hn))
    refine hM O (O + e) P Q t (by simpa using he) hPQ (by rw [hP, dist_comm, dist_add])
      (by rw [hQ, dist_comm, dist_add]) ⟨k, by rw [hAe]; exact hk⟩ ht htP ?_
    rw [hAe]
    show 0 < ⟪t, (P - O) - (⟪P - O, e⟫ / ⟪e, e⟫) • e⟫
    have hkey := key e n (P - O) t he hne
    by_contra hX; push Not at hX
    nlinarith [mul_nonneg (neg_nonneg.2 hX) hnn.le]
  · intro hB O A P Q t hAO hPQ hP hQ hc ht htP hs
    obtain ⟨he, hce, hvc⟩ := comp_facts (P := P) hAO
    set c := (P - O) - (⟪P - O, A - O⟫ / ⟪A - O, A - O⟫) • (A - O) with hcdef
    have hs' : 0 < ⟪t, c⟫ := hs
    have hcn : c ≠ 0 := by intro h0; rw [h0, inner_zero_right] at hs'; exact lt_irrefl _ hs'
    have hcc : 0 < ⟪c, c⟫ := lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (by simpa using hcn))
    exact hB O (A - O) c P Q t he hcn hce (by rw [hP, dist_eq_norm]) (by rw [hQ, dist_eq_norm]) hPQ hc
      (by rw [hvc]; exact hcc.ne') ht htP (by rw [hvc]; exact mul_pos hs' hcc)

theorem c30_equiv : OldestOpen.Listed.r3u36.c30 ↔ OldestOpen.Listed.r3u36.Blind.c30 := by
  constructor
  · intro hM O O' C u v hOO' hC1 hC2 hu hu1 hu2 hv hv1 hv2
    obtain ⟨a, b, c, d⟩ := hM O O' C u v hOO' hC1 hC2 hu hv hu1 hv1 hu2 hv2
    exact ⟨a, b, d, c⟩
  · intro hB O O' C t t' h hC1 hC2 ht ht' h1 h2 h3 h4
    obtain ⟨a, b, c, d⟩ := hB O O' C t t' h hC1 hC2 ht h1 h3 ht' h2 h4
    exact ⟨a, b, d, c⟩

theorem c34_equiv : OldestOpen.Listed.r3u36.c34 ↔ OldestOpen.Listed.r3u36.Blind.c34 := Iff.rfl

theorem c35_equiv : OldestOpen.Listed.r3u36.c35 ↔ OldestOpen.Listed.r3u36.Blind.c35 :=
  ⟨fun h A B C h1 h2 h3 h4 => h A B C h1 h3 h4 h2, fun h A B C h1 h2 h3 h4 => h A B C h1 h4 h2 h3⟩

theorem c36_equiv : OldestOpen.Listed.r3u36.c36 ↔ OldestOpen.Listed.r3u36.Blind.c36 := Iff.rfl

theorem c01_equiv : OldestOpen.Listed.r3u36.c01 ↔ OldestOpen.Listed.r3u36.Blind.c01 := Iff.rfl

theorem c02_equiv : OldestOpen.Listed.r3u36.c02 ↔ OldestOpen.Listed.r3u36.Blind.c02 := Iff.rfl

theorem c03_equiv : OldestOpen.Listed.r3u36.c03 ↔ OldestOpen.Listed.r3u36.Blind.c03 := Iff.rfl

theorem c04_equiv : OldestOpen.Listed.r3u36.c04 ↔ OldestOpen.Listed.r3u36.Blind.c04 := Iff.rfl

theorem c08_equiv : OldestOpen.Listed.r3u36.c08 ↔ OldestOpen.Listed.r3u36.Blind.c08 := Iff.rfl

theorem c49_equiv : OldestOpen.Listed.r3u36.c49 ↔ OldestOpen.Listed.r3u36.Blind.c49 := Iff.rfl

end OldestOpen.Listed.r3u36.Fidelity
