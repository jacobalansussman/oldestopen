import OldestOpen.Listed.r3u38a
import OldestOpen.Listed.r3u38b
import OldestOpen.Fidelity.r3u38Blind

/-!
# Fidelity check for unit r3u38

Each theorem below turns the main statement (`OldestOpen.Listed.r3u38`) into the blind one
(`OldestOpen.Listed.r3u38.Blind`) and back. Pairs that differ in content have no theorem here; the differences are
recorded in `work/list/lean-out/r3u38-fidelity.json`.
-/

namespace OldestOpen.Listed.r3u38

open OldestOpen.Euclid
open scoped EuclideanGeometry

namespace Fid

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A similarity of the plane carries convex hulls to convex hulls. -/
theorem sim_image_hull (f : Pt → Pt) (k : ℝ) (hk : 0 < k) (hf : ∀ x y, dist (f x) (f y) = k * dist x y)
    (s : Set Pt) : f '' convexHull ℝ s = convexHull ℝ (f '' s) := by
  have hgi : Isometry (fun x => k⁻¹ • (f x - f 0)) := by
    refine Isometry.of_dist_eq fun x y => ?_
    show dist (k⁻¹ • (f x - f 0)) (k⁻¹ • (f y - f 0)) = dist x y
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, ← dist_eq_norm, hf, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hk), ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  let φ : Pt →ᵃ[ℝ] Pt := k • hgi.affineIsometryOfStrictConvexSpace.toAffineMap + AffineMap.const ℝ Pt (f 0)
  have hφ : ⇑φ = f := by
    funext x
    simp [φ, smul_smul, mul_inv_cancel₀ hk.ne']
  rw [← hφ]
  exact AffineMap.image_convexHull φ s

theorem verts_eq {n : ℕ} (T : Fin n → Pt × Pt × Pt) :
    Blind.verts T = Set.range (fun i => (T i).1) ∪ Set.range (fun i => (T i).2.1) ∪
      Set.range (fun i => (T i).2.2) := by
  ext x
  simp only [Blind.verts, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
    Set.mem_range]
  constructor
  · rintro ⟨i, rfl | rfl | rfl⟩
    exacts [Or.inl (Or.inl ⟨i, rfl⟩), Or.inl (Or.inr ⟨i, rfl⟩), Or.inr ⟨i, rfl⟩]
  · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [⟨i, Or.inl rfl⟩, ⟨i, Or.inr (Or.inl rfl)⟩, ⟨i, Or.inr (Or.inr rfl)⟩]

theorem ai_iff (O A B C : E) :
    AffineIndependent ℝ ![O, A, B, C] ↔ LinearIndependent ℝ ![A - O, B - O, C - O] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4))]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

theorem li_smul {x y z : E} (c : ℝ) (hc : c ≠ 0) (h : LinearIndependent ℝ ![x, y, z]) :
    LinearIndependent ℝ ![c • x, c • y, c • z] := by
  have := h.map' (LinearEquiv.smulOfNeZero (K := ℝ) (M := E) c hc).toLinearMap (LinearEquiv.ker _)
  convert this using 1
  funext i
  fin_cases i <;> rfl

theorem li_swap12 {A B C : E} (h : LinearIndependent ℝ ![A, B, C]) : LinearIndependent ℝ ![A, C, B] := by
  have := h.comp (Equiv.swap (1 : Fin 3) 2) (Equiv.injective _)
  convert this using 1
  ext i; fin_cases i <;> rfl

theorem li_swap01 {A B C : E} (h : LinearIndependent ℝ ![A, B, C]) : LinearIndependent ℝ ![B, A, C] := by
  have := h.comp (Equiv.swap (0 : Fin 3) 1) (Equiv.injective _)
  convert this using 1
  ext i; fin_cases i <;> rfl

theorem key (O X Y : E) (r : ℝ) (hr : 0 < r) :
    ∠ X O Y = InnerProductGeometry.angle (r⁻¹ • (X - O)) (r⁻¹ • (Y - O)) := by
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.2 hr),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.2 hr)]
  rfl

theorem key0 (X Y : E) : ∠ X 0 Y = InnerProductGeometry.angle X Y := by
  simpa using key 0 X Y 1 one_pos

theorem nrm (O X : E) (r : ℝ) (hr : 0 < r) (h : dist X O = r) : ‖r⁻¹ • (X - O)‖ = 1 := by
  rw [norm_smul, ← dist_eq_norm, h, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']

end Fid

open Fid

theorem c06_equiv : c06 ↔ Blind.c06 := by
  simp only [c06, Blind.c06, IsLeast, lowerBounds, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨_, he⟩, h1⟩, ⟨⟨_, ho⟩, h2⟩, h3, h4⟩
    exact ⟨⟨he, fun n a b => h1 ⟨a, b⟩⟩, ⟨ho, fun n a b => h2 ⟨a, b⟩⟩, h3, h4⟩
  · rintro ⟨⟨he, h1⟩, ⟨ho, h2⟩, h3, h4⟩
    exact ⟨⟨⟨le_refl _, he⟩, fun n ⟨a, b⟩ => h1 n a b⟩, ⟨⟨by norm_num, ho⟩, fun n ⟨a, b⟩ => h2 n a b⟩, h3, h4⟩

theorem c11_equiv : c11 ↔ Blind.c11 := by
  constructor
  · intro hm n m F G hF hG
    obtain ⟨hn, hFi, hFd⟩ := hF
    obtain ⟨hm', hGi, hGd⟩ := hG
    obtain ⟨k, f, hk, hf, hc, ha⟩ := hm n m (fun i => (F i).1) (fun i => (F i).2.1) (fun i => (F i).2.2)
      (fun j => (G j).1) (fun j => (G j).2.1) (fun j => (G j).2.2) hn hm' hFi (fun i j hij => hFd i j hij)
      hGi (fun i j hij => hGd i j hij)
    refine ⟨f, k, hk, hf, ?_, ?_⟩
    · simp only [Blind.region, Blind.tri, Set.image_iUnion, sim_image_hull f k hk hf, Set.image_insert_eq,
        Set.image_singleton]
      exact ha
    · intro p hp
      rw [verts_eq F, verts_eq G]
      rw [verts_eq F] at hp
      simp only [Set.union_assoc] at hc ⊢
      rcases hp with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      exacts [(hc i).1, (hc i).2.1, (hc i).2.2]
  · intro hb n m P Q R P' Q' R' hn hm hPi hPd hP'i hP'd
    obtain ⟨f, k, hk, hf, ha, hc⟩ := hb n m (fun i => (P i, Q i, R i)) (fun j => (P' j, Q' j, R' j))
      ⟨hn, hPi, fun i j hij => hPd hij⟩ ⟨hm, hP'i, fun i j hij => hP'd hij⟩
    refine ⟨k, f, hk, hf, ?_, ?_⟩
    · have hS : Blind.verts (fun i => (P i, Q i, R i)) ∪ Blind.verts (fun j => (P' j, Q' j, R' j)) =
          Set.range P ∪ Set.range Q ∪ Set.range R ∪ Set.range P' ∪ Set.range Q' ∪ Set.range R' := by
        rw [verts_eq, verts_eq]
        simp only [Set.union_assoc]
      rw [← hS]
      have hv : ∀ i, P i ∈ Blind.verts (fun i => (P i, Q i, R i)) ∧
          Q i ∈ Blind.verts (fun i => (P i, Q i, R i)) ∧ R i ∈ Blind.verts (fun i => (P i, Q i, R i)) :=
        fun i => by
          rw [verts_eq]
          exact ⟨Or.inl (Or.inl ⟨i, rfl⟩), Or.inl (Or.inr ⟨i, rfl⟩), Or.inr ⟨i, rfl⟩⟩
      intro i
      exact ⟨hc _ (hv i).1, hc _ (hv i).2.1, hc _ (hv i).2.2⟩
    · simp only [Blind.region, Blind.tri, Set.image_iUnion, sim_image_hull f k hk hf, Set.image_insert_eq,
        Set.image_singleton] at ha
      exact ha

theorem c09_equiv : c09 ↔ Blind.c09 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun n hn e => ?_, fun A B C e1 e2 e3 => ?_⟩
    · by_contra hc
      exact h2 n hn (by omega) e
    · exact h3 A C B 1 one_pos (by rw [dist_comm, e1]; norm_num) (by rw [e2]; norm_num) (by rw [e3]; norm_num)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun n hn h5 e => ?_, fun A B C u hu e1 e2 e3 => ?_⟩
    · have := h2 n hn e
      omega
    · have hd : ∀ X Y : Pt, dist (C + u⁻¹ • (X - C)) (C + u⁻¹ • (Y - C)) = u⁻¹ * dist X Y := by
        intro X Y
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu)]
      have hdC : ∀ X : Pt, dist (C + u⁻¹ • (X - C)) C = u⁻¹ * dist X C := by
        intro X
        simpa using hd X C
      have ha : ∠ (C + u⁻¹ • (A - C)) C (C + u⁻¹ • (B - C)) = ∠ A C B := by
        simp [EuclideanGeometry.angle, InnerProductGeometry.angle_smul_left_of_pos,
          InnerProductGeometry.angle_smul_right_of_pos, hu]
      rw [← ha]
      refine h3 _ C _ ?_ ?_ ?_
      · rw [hdC, dist_comm, e1]; field_simp
      · rw [dist_comm, hdC, dist_comm, e2]; field_simp
      · rw [hd, e3]; field_simp

theorem c12_equiv : c12 ↔ Blind.c12 := Iff.rfl

theorem c18_equiv : c18 ↔ Blind.c18 := by
  constructor
  · rintro ⟨h1, ⟨m, hm⟩, _⟩
    refine ⟨fun k hk => ?_, by norm_num, ⟨m, by rw [hm, sq]⟩⟩
    obtain ⟨r, hr⟩ := h1 k hk
    exact ⟨r, by rw [hr, sq]⟩
  · rintro ⟨h1, h2, ⟨r, hr⟩⟩
    refine ⟨fun k hk => ?_, ⟨r, by rw [hr, sq]⟩, ⟨1, le_refl _, h2.symm⟩⟩
    obtain ⟨r, hr⟩ := h1 k hk
    exact ⟨r, by rw [hr, sq]⟩

theorem c21_equiv : c21 ↔ Blind.c21 := Iff.rfl

theorem c28_equiv : c28 ↔ Blind.c28 := by
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4, h5⟩, h⟩
    refine ⟨?_, h2.symm, by omega, h4.symm, h5, by omega⟩
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, b, ha, hb, rfl, hp⟩
      rcases h a b (by omega) (by omega) hp with ⟨e, _⟩ | ⟨e, _⟩
      · exact Or.inl e
      · exact Or.inr e
    · rintro (rfl | rfl)
      · exact ⟨4, 4, by norm_num, by norm_num, h2.symm, h1⟩
      · exact ⟨3, 6, by norm_num, by norm_num, h4.symm, h3⟩
  · rintro ⟨hs, h1, h2, h3, h4, h5⟩
    refine ⟨⟨by omega, h1.symm⟩, ⟨by omega, h3.symm, h4⟩, fun a b ha hb hp => ?_⟩
    have ha2 : 2 ≤ a := by
      by_contra hc
      have : a = 1 := by omega
      subst this
      omega
    have hb2 : 2 ≤ b := by
      by_contra hc
      have : b = 1 := by omega
      subst this
      omega
    have hmem : a * b ∈ ({16, 18} : Set ℕ) := by
      rw [← hs]
      exact ⟨a, b, ha2, hb2, rfl, hp⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with e | e
    · refine Or.inl ⟨e, ?_⟩
      have hs8 : a + b = 8 := by omega
      have : a ≤ 8 := by omega
      interval_cases a <;> omega
    · refine Or.inr ⟨e, ?_⟩
      rintro rfl
      omega

theorem c29_equiv : c29 ↔ Blind.c29 := by
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, by exact_mod_cast b, by exact_mod_cast c, d⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, by exact_mod_cast b, by exact_mod_cast c, d⟩

theorem c32_equiv : c32 ↔ Blind.c32 := by
  constructor
  · rintro ⟨h1, h2, h3, h⟩
    refine ⟨h1, h2, fun a ha => ⟨fun e => ?_, fun e => ?_⟩⟩
    · have := h a ha (by rw [sq]; exact e)
      exact Nat.pow_left_injective (by norm_num) (this.trans h1)
    · subst e
      rfl
  · rintro ⟨h1, h2, h⟩
    exact ⟨h1, h2, (sq (4 : ℕ)).symm, fun n hn e => by
      rw [(h n hn).1 (by rw [← sq]; exact e)]
      exact h1.symm⟩

theorem c47_equiv : c47 ↔ Blind.c47 := Iff.rfl

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · intro hm O A B C r hr hA hB hC hai
    have hli := li_smul r⁻¹ (inv_ne_zero hr.ne') ((ai_iff O A B C).1 hai)
    obtain ⟨m1, m2, m3⟩ := hm _ _ _ (nrm O A r hr hA) (nrm O B r hr hB) (nrm O C r hr hC) hli
      (lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) (Hb.angle_ne_pi_of_li (li_swap12 hli)))
      (lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) (Hb.angle_ne_pi_of_li (li_swap01 hli)))
      (by
        rw [InnerProductGeometry.angle_comm]
        exact lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) (Hb.angle_ne_pi_of_li hli))
    rw [key O A B r hr, key O B C r hr, key O A C r hr, key O C A r hr, key O B A r hr, key O C B r hr]
    have c1 := InnerProductGeometry.angle_comm (r⁻¹ • (C - O)) (r⁻¹ • (A - O))
    have c2 := InnerProductGeometry.angle_comm (r⁻¹ • (B - O)) (r⁻¹ • (A - O))
    have c3 := InnerProductGeometry.angle_comm (r⁻¹ • (C - O)) (r⁻¹ • (B - O))
    refine ⟨by linarith, by linarith, by linarith⟩
  · intro hb A B C hA hB hC h _ _ _
    have hai : AffineIndependent ℝ ![(0 : E), A, B, C] := (ai_iff 0 A B C).2 (by simpa using h)
    obtain ⟨m1, m2, m3⟩ := hb 0 A B C 1 one_pos (by rwa [dist_zero_right]) (by rwa [dist_zero_right])
      (by rwa [dist_zero_right]) hai
    simp only [key0] at m1 m2 m3
    have c1 := InnerProductGeometry.angle_comm C A
    have c2 := InnerProductGeometry.angle_comm B A
    have c3 := InnerProductGeometry.angle_comm C B
    refine ⟨by linarith, by linarith, by linarith⟩

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · intro hm O A B C D r a b c hr hA hB hC hD hai ha hb hc hDe
    have hli := li_smul r⁻¹ (inv_ne_zero hr.ne') ((ai_iff O A B C).1 hai)
    simp only [vsub_eq_sub] at hDe
    have := hm _ _ _ (r⁻¹ • (D - O)) (nrm O A r hr hA) (nrm O B r hr hB) (nrm O C r hr hC) hli
      (nrm O D r hr hD) ⟨a, b, c, ha, hb, hc, by
        rw [hDe, smul_add, smul_add, smul_comm r⁻¹ a, smul_comm r⁻¹ b, smul_comm r⁻¹ c]⟩
    rw [key O B D r hr, key O D C r hr, key O B A r hr, key O A C r hr]
    exact this
  · intro hb A B C D hA hB hC h hD ⟨α, β, γ, hα, hβ, hγ, hDe⟩
    have hai : AffineIndependent ℝ ![(0 : E), A, B, C] := (ai_iff 0 A B C).2 (by simpa using h)
    have := hb 0 A B C D 1 α β γ one_pos (by rwa [dist_zero_right]) (by rwa [dist_zero_right])
      (by rwa [dist_zero_right]) (by rwa [dist_zero_right]) hai hα hβ hγ (by simp [hDe])
    simpa only [key0] using this

theorem c03_equiv : c03 ↔ Blind.c03 := Iff.rfl

theorem c07_equiv : c07 ↔ Blind.c07 := by
  constructor
  · rintro ⟨hE, hO, hX⟩
    exact ⟨hX, fun k hk => ⟨hE (2 * k) (by omega) ⟨k, by ring⟩, hO (2 * k + 1) (by omega) ⟨k, rfl⟩⟩⟩
  · rintro ⟨hX, hK⟩
    refine ⟨fun m hm ⟨k, hk⟩ => ?_, fun m hm ⟨k, hk⟩ => ?_, hX⟩
    · have := (hK k (by omega)).1
      rw [hk]; rwa [two_mul] at this
    · have := (hK k (by omega)).2
      rw [hk]; exact this

theorem c19_equiv : c19 ↔ Blind.c19 := Iff.rfl

theorem c23_equiv : c23 ↔ Blind.c23 := Iff.rfl

theorem c27_equiv : c27 ↔ Blind.c27 := Iff.rfl

end OldestOpen.Listed.r3u38
