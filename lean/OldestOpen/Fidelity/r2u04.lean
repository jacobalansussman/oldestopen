import OldestOpen.Listed.r2u04a
import OldestOpen.Listed.r2u04b
import OldestOpen.Fidelity.r2u04Blind

/-!
# r2u04: the main statements and the independent statements say the same thing

Each `<name>_equiv` turns one statement into the other. Records whose two statements differ in content, or whose
equivalence was not proved, have no theorem here (see `work/list/lean-out/r2u04-fidelity.json`).
-/

namespace OldestOpen.Listed.r2u04.Fidelity

open EuclideanGeometry OldestOpen.Euclid Real

/-- "A quantity is fixed by the data" in the two forms: invariance gives a function of the data. -/
lemma inv_fun {α β γ : Type*} [Nonempty β] (P : α → γ → Prop) (v : α → γ → β)
    (h : ∀ a a' g, P a g → P a' g → v a g = v a' g) : ∃ f : γ → β, ∀ a g, P a g → v a g = f g := by
  classical
  refine ⟨fun g => if hg : ∃ a, P a g then v hg.choose g else Classical.arbitrary β, ?_⟩
  intro a g ha
  have hg : ∃ a, P a g := ⟨a, ha⟩
  simp only [dif_pos hg]
  exact h _ _ _ ha hg.choose_spec

lemma rpos {O A C : Pt} {r : ℝ} (hA : dist A O = r) (hC : dist C O = r) (h : A ≠ C) : 0 < r := by
  rcases (dist_nonneg : 0 ≤ dist A O).lt_or_eq with h0 | h0
  · linarith
  · exfalso; apply h
    rw [dist_eq_zero.1 h0.symm, dist_eq_zero.1 (by rw [hC, ← hA, ← h0] : dist C O = 0)]

lemma pa (A B C : Pt) : Blind.para A B C = convexHull ℝ {B, A, A + (C - B), C} := by
  unfold Blind.para; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

lemma area_pos' {A B C : Pt} (hAB : A ≠ B) (hCB : C ≠ B) (h0 : 0 < ∠ A B C) (hπ : ∠ A B C < π) :
    0 < area (Blind.para A B C) := by
  rw [pa, BookI.Prop43to46Aux.area_pgram (a := B) (b := A) (c := A + (C - B)) (d := C) rfl,
    ← BookI.Prop43to46Aux.norm_mul_sin]
  have hs : 0 < Real.sin (∠ A B C) := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have h1 := dist_pos.2 hAB
  have h2 := dist_pos.2 hCB
  simp only [EuclideanGeometry.angle, dist_eq_norm, vsub_eq_sub] at hs h1 h2 ⊢
  positivity

lemma inner_of_angle {A P X : Pt} (h : ∠ X P A = π / 2) : inner ℝ (X - P) (A - P) = 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h
  simpa only [vsub_eq_sub] using h

lemma angle_of_inner {A P X : Pt} (h : inner ℝ (X - P) (A - P) = 0) : ∠ X P A = π / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simpa only [vsub_eq_sub] using h

/-! ## Data -/

theorem c01_equiv : r2u04.c01 ↔ Blind.c01 := by
  constructor
  · intro hM
    choose m hm hM using hM
    classical
    refine ⟨fun k => if hk : 0 < k then m k hk else 0, ?_⟩
    intro k hk A B C D E hA hB hC hD hE h1 h2
    simp only [dif_pos hk]
    have hmk := hm k hk
    refine ⟨D / m k hk, div_pos hD hmk, by field_simp, ?_⟩
    exact hM k hk A B C D E (D / m k hk) hA hB hC hD hE (div_pos hD hmk) h1 h2 (by field_simp)
  · rintro ⟨g, hg⟩ k hk
    obtain ⟨F0, hF0, h0, -⟩ := hg k hk 1 1 1 1 (1 / k) one_pos one_pos one_pos one_pos (by positivity) rfl
      (by field_simp)
    have hgk : 0 < g k := by rw [← h0]; positivity
    refine ⟨g k, hgk, ?_⟩
    intro A B C D E F hA hB hC hD hE hF h1 h2 h3
    obtain ⟨F', hF', e1, e2⟩ := hg k hk A B C D E hA hB hC hD hE h1 h2
    have : F = F' := by
      rw [← e1] at h3
      field_simp at h3
      linarith
    rw [this]; exact e2

theorem c02_equiv : r2u04.c02 ↔ Blind.c02 := by
  constructor
  · intro hM
    choose m hm hM using hM
    classical
    refine ⟨fun k => if hk : 0 < k then m k hk else 0, ?_⟩
    intro k hk A B C D E hA hB hC hD hE h1 h2
    simp only [dif_pos hk]
    have hmk := hm k hk
    refine ⟨A / m k hk, div_pos hA hmk, by field_simp, ?_⟩
    exact hM k hk A B C D E (A / m k hk) hA hB hC hD hE (div_pos hA hmk) h1 h2 (by field_simp)
  · rintro ⟨g, hg⟩ k hk
    obtain ⟨F0, hF0, h0, -⟩ := hg k hk 1 1 1 k 1 one_pos one_pos one_pos hk one_pos (by simp) (by simp)
    have hgk : 0 < g k := by rw [← h0]; positivity
    refine ⟨g k, hgk, ?_⟩
    intro A B C D E G hA hB hC hD hE hG h1 h2 h3
    obtain ⟨F', hF', e1, e2⟩ := hg k hk A B C D E hA hB hC hD hE h1 h2
    have : G = F' := by
      rw [← e1] at h3
      field_simp at h3
      linarith
    rw [this]; exact e2

theorem c03_equiv : r2u04.c03 ↔ Blind.c03 := by
  constructor
  · intro hM
    refine (inv_fun (α := Pt × Pt × Pt) (γ := ℝ × ℝ × ℝ)
      (fun p g => p.1 ≠ p.2.1 ∧ p.2.2 ≠ p.2.1 ∧ 0 < g.2.1 ∧ g.2.1 < π ∧ 0 < g.1 ∧ 0 < g.2.2 ∧
        ∠ p.1 p.2.1 p.2.2 = g.2.1 ∧ area (Blind.para p.1 p.2.1 p.2.2) = g.1 ∧
        dist p.1 p.2.1 = dist p.2.1 p.2.2 + g.2.2)
      (fun p _ => (dist p.1 p.2.1, dist p.2.1 p.2.2)) ?_).elim (fun f hf => ?_)
    rotate_left
    · exact ⟨fun S θ d => f (S, θ, d), fun A B C S θ d h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
        hf (A, B, C) (S, θ, d) ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
    · rintro ⟨A, B, C⟩ ⟨A', B', C'⟩ ⟨S, θ, d⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩
      dsimp only at *
      obtain ⟨e1, e2⟩ := hM A B C A' B' C' h1 h2 h1' h2' (by rw [h7]; exact h3) (by rw [h7]; exact h4)
        (h7'.trans h7.symm) (by rw [← pa, ← pa, h8, h8']) (by linarith) (by linarith)
      exact Prod.ext e1 e2
  · rintro ⟨f, hf⟩ A B C A' B' C' hAB hCB hAB' hCB' h0 hπ ha har hlt hd
    have hS := area_pos' hAB hCB h0 hπ
    have e := hf A B C _ _ (dist A B - dist B C) hAB hCB h0 hπ hS (by linarith) rfl rfl (by ring)
    have e' := hf A' B' C' (area (Blind.para A B C)) (∠ A B C) (dist A B - dist B C) hAB' hCB' h0 hπ hS
      (by linarith) ha (by rw [pa, pa]; exact har.symm) (by linarith)
    have := e.trans e'.symm
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩

theorem c05_equiv : r2u04.c05 ↔ Blind.c05 := by
  constructor
  · intro hM
    refine (inv_fun (α := Pt × Pt × Pt) (γ := ℝ × ℝ × ℝ × ℝ)
      (fun p g => p.1 ≠ p.2.1 ∧ p.2.2 ≠ p.2.1 ∧ 0 < g.2.1 ∧ g.2.1 < π ∧ 0 < g.1 ∧ 0 < g.2.2.1 ∧
        0 < g.2.2.2 ∧ ∠ p.1 p.2.1 p.2.2 = g.2.1 ∧ area (Blind.para p.1 p.2.1 p.2.2) = g.1 ∧
        dist p.2.1 p.2.2 ^ 2 = g.2.2.1 + g.2.2.2 * dist p.1 p.2.1 ^ 2)
      (fun p _ => (dist p.1 p.2.1, dist p.2.1 p.2.2)) ?_).elim (fun f hf => ?_)
    rotate_left
    · exact ⟨fun S θ c k => f (S, θ, c, k), fun A B C S θ c k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        hf (A, B, C) (S, θ, c, k) ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩
    · rintro ⟨A, B, C⟩ ⟨A', B', C'⟩ ⟨S, θ, c, k⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10'⟩
      dsimp only at *
      obtain ⟨e1, e2⟩ := hM k h7 A B C A' B' C' h1 h2 h1' h2' (by rw [h8]; exact h3)
        (by rw [h8]; exact h4) (h8'.trans h8.symm) (by rw [← pa, ← pa, h9, h9']) (by linarith)
        (by linarith)
      exact Prod.ext e1 e2
  · rintro ⟨f, hf⟩ k hk A B C A' B' C' hAB hCB hAB' hCB' h0 hπ ha har hpos hd
    have hS := area_pos' hAB hCB h0 hπ
    have e := hf A B C _ _ (dist B C ^ 2 - k * dist A B ^ 2) k hAB hCB h0 hπ hS hpos hk rfl rfl (by ring)
    have e' := hf A' B' C' (area (Blind.para A B C)) (∠ A B C) (dist B C ^ 2 - k * dist A B ^ 2) k hAB' hCB'
      h0 hπ hS hpos hk ha (by rw [pa, pa]; exact har.symm) (by linarith)
    have := e.trans e'.symm
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩

theorem c06_equiv : r2u04.c06 ↔ Blind.c06 := by
  constructor
  · intro hM
    refine (inv_fun (α := Pt × Pt × Pt × Pt) (γ := ℝ × ℝ)
      (fun p g => 0 < g.1 ∧ Blind.OnC p.1 g.1 p.2.1 ∧ Blind.OnC p.1 g.1 p.2.2.1 ∧
        Blind.OnC p.1 g.1 p.2.2.2 ∧ p.2.1 ≠ p.2.2.1 ∧ p.2.2.2 ≠ p.2.1 ∧ p.2.2.2 ≠ p.2.2.1 ∧
        ∠ p.2.1 p.2.2.2 p.2.2.1 = g.2)
      (fun p _ => dist p.2.1 p.2.2.1) ?_).elim (fun f hf => ?_)
    rotate_left
    · exact ⟨fun r α => f (r, α), fun O A B P r α h1 h2 h3 h4 h5 h6 h7 h8 =>
        hf (O, A, B, P) (r, α) ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
    · rintro ⟨O, A, B, P⟩ ⟨O', A', B', P'⟩ ⟨r, α⟩ ⟨-, h2, h3, h4, h5, h6, h7, h8⟩
        ⟨-, h2', h3', h4', h5', h6', h7', h8'⟩
      dsimp only at *
      exact hM O A P B O' A' P' B' r h2 h4 h3 h2' h4' h3' h6.symm h5 h7 h6'.symm h5' h7' (h8.trans h8'.symm)
  · rintro ⟨f, hf⟩ O A B C O' A' B' C' r hA hB hC hA' hB' hC' h1 h2 h3 h1' h2' h3' ha
    have hr := rpos hA hC h2
    rw [hf O A C B r _ hr hA hC hB h2 h1.symm h3 rfl, hf O' A' C' B' r (∠ A B C) hr hA' hC' hB' h2' h1'.symm h3'
      ha.symm]

theorem c10_equiv : r2u04.c10 ↔ Blind.c10 := by
  constructor
  · intro hM
    refine (inv_fun (α := Pt × Pt) (γ := Pt × ℝ × Pt)
      (fun p g => 0 < g.2.1 ∧ g.2.1 < dist g.2.2 g.1 ∧ Blind.OnC g.1 g.2.1 p.1 ∧ Blind.OnC g.1 g.2.1 p.2 ∧
        Sbtw ℝ g.2.2 p.2 p.1)
      (fun p g => dist p.1 g.2.2 * dist g.2.2 p.2) ?_).elim (fun f hf => ?_)
    rotate_left
    · exact ⟨fun O r D => f (O, r, D), fun O D B C r h1 h2 h3 h4 h5 =>
        hf (B, C) (O, r, D) ⟨h1, h2, h3, h4, h5⟩⟩
    · rintro ⟨B, C⟩ ⟨B', C'⟩ ⟨O, r, D⟩ ⟨-, h2, h3, h4, h5⟩ ⟨-, -, h3', h4', h5'⟩
      dsimp only at *
      have := hM O D C B C' B' r h2 h4 h3 h4' h3' h5 h5'
      rw [dist_comm B D, dist_comm B' D]; exact this
  · rintro ⟨f, hf⟩ O D P Q P' Q' r hD hP hQ hP' hQ' hS hS'
    have hr := rpos hP hQ hS.ne_right
    rw [dist_comm D Q, dist_comm D Q', hf O D Q P r hr hD hQ hP hS, hf O D Q' P' r hr hD hQ' hP' hS']

theorem c11_equiv : r2u04.c11 ↔ Blind.c11 := by
  constructor
  · intro hM
    refine (inv_fun (α := Pt × Pt) (γ := Pt × ℝ × Pt)
      (fun p g => 0 < g.2.1 ∧ dist g.2.2 g.1 < g.2.1 ∧ Blind.OnC g.1 g.2.1 p.1 ∧ Blind.OnC g.1 g.2.1 p.2 ∧
        Sbtw ℝ p.2 g.2.2 p.1)
      (fun p g => dist p.2 g.2.2 * dist g.2.2 p.1) ?_).elim (fun f hf => ?_)
    rotate_left
    · exact ⟨fun O r A => f (O, r, A), fun O A B C r h1 h2 h3 h4 h5 =>
        hf (B, C) (O, r, A) ⟨h1, h2, h3, h4, h5⟩⟩
    · rintro ⟨B, C⟩ ⟨B', C'⟩ ⟨O, r, A⟩ ⟨-, h2, h3, h4, h5⟩ ⟨-, -, h3', h4', h5'⟩
      dsimp only at *
      exact hM O A C B C' B' r h2 h4 h3 h4' h3' h5 h5'
  · rintro ⟨f, hf⟩ O E P Q P' Q' r hE hP hQ hP' hQ' hS hS'
    have hr : 0 < r := lt_of_le_of_lt dist_nonneg hE
    rw [hf O E Q P r hr hE hQ hP hS, hf O E Q' P' r hr hE hQ' hP' hS']

theorem c14_equiv : r2u04.c14 ↔ Blind.c14 := by
  constructor
  · intro hM
    refine (inv_fun (α := Pt × Pt × Pt) (γ := ℝ × ℝ × ℝ)
      (fun p g => p.1 ≠ p.2.1 ∧ p.2.2 ≠ p.2.1 ∧ 0 < g.2.1 ∧ g.2.1 < π ∧ 0 < g.1 ∧ 0 < g.2.2 ∧
        ∠ p.1 p.2.1 p.2.2 = g.2.1 ∧ area (Blind.para p.1 p.2.1 p.2.2) = g.1 ∧
        dist p.2.1 p.2.2 < dist p.1 p.2.1 ∧ dist p.1 p.2.1 ^ 2 = dist p.2.1 p.2.2 ^ 2 + g.2.2)
      (fun p _ => (dist p.1 p.2.1, dist p.2.1 p.2.2)) ?_).elim (fun f hf => ?_)
    rotate_left
    · exact ⟨fun S θ c => f (S, θ, c), fun A B C S θ c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        hf (A, B, C) (S, θ, c) ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩
    · rintro ⟨A, B, C⟩ ⟨A', B', C'⟩ ⟨S, θ, c⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10'⟩
      dsimp only at *
      obtain ⟨e1, e2⟩ := hM A B C A' B' C' h1 h2 h1' h2' (by rw [h7]; exact h3) (by rw [h7]; exact h4)
        (h7'.trans h7.symm) (by rw [← pa, ← pa, h8, h8']) h9 h9' (by linarith)
      exact Prod.ext e1 e2
  · rintro ⟨f, hf⟩ A B C A' B' C' hAB hCB hAB' hCB' h0 hπ ha har hlt hlt' hd
    have hS := area_pos' hAB hCB h0 hπ
    have hc : 0 < dist A B ^ 2 - dist B C ^ 2 := by nlinarith [dist_nonneg (x := B) (y := C)]
    have e := hf A B C _ _ _ hAB hCB h0 hπ hS hc rfl rfl hlt (by ring)
    have e' := hf A' B' C' (area (Blind.para A B C)) (∠ A B C) _ hAB' hCB' h0 hπ hS hc ha
      (by rw [pa, pa]; exact har.symm) hlt' (by linarith)
    have := e.trans e'.symm
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩

theorem c15_equiv : r2u04.c15 ↔ Blind.c15 := by
  constructor
  · intro hM
    refine (inv_fun (α := Pt × Pt × Pt) (γ := ℝ × ℝ)
      (fun p g => p.1 ≠ p.2.1 ∧ p.2.2 ≠ p.2.1 ∧ π / 2 < g.2 ∧ g.2 < π ∧ 0 < g.1 ∧
        ∠ p.1 p.2.1 p.2.2 = g.2 ∧ area (Blind.para p.1 p.2.1 p.2.2) = g.1)
      (fun p _ => dist p.1 p.2.1 * dist p.2.1 p.2.2) ?_).elim (fun f hf => ?_)
    rotate_left
    · exact ⟨fun S θ => f (S, θ), fun A B C S θ h1 h2 h3 h4 h5 h6 h7 =>
        hf (A, B, C) (S, θ) ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
    · rintro ⟨A, B, C⟩ ⟨A', B', C'⟩ ⟨S, θ⟩ ⟨h1, h2, h3, h4, h5, h6, h7⟩ ⟨h1', h2', h3', h4', h5', h6', h7'⟩
      dsimp only at *
      exact hM A B C A' B' C' h1 h2 h1' h2' (by rw [h6]; exact h3) (by rw [h6]; exact h4)
        (h6'.trans h6.symm) (by rw [← pa, ← pa, h7, h7'])
  · rintro ⟨f, hf⟩ A B C A' B' C' hAB hCB hAB' hCB' hob hπ ha har
    have hS := area_pos' hAB hCB (by linarith [pi_pos]) hπ
    rw [hf A B C _ _ hAB hCB hob hπ hS rfl rfl,
      hf A' B' C' (area (Blind.para A B C)) (∠ A B C) hAB' hCB' hob hπ hS ha (by rw [pa, pa]; exact har.symm)]

/-! ## Elements III -/

theorem c18_equiv : r2u04.c18 ↔ Blind.c18 :=
  ⟨fun h O A B P r _ hA hB hAB hS => h O A B P r hA hB hAB hS,
    fun h O A B X r hA hB hAB hS => h O A B X r (rpos hA hB hAB) hA hB hAB hS⟩

lemma lm' (a e : Pt) (s : ℝ) : AffineMap.lineMap a e s = a + s • (e - a) := by
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

lemma perpK {O P A B M : Pt} (hMO : M ∈ line[ℝ, O, P]) (hMA : M ∈ line[ℝ, A, B]) (hO : O ∉ line[ℝ, A, B])
    (hne : M ≠ A) : inner ℝ (O - M) (A - M) = 0 ↔ inner ℝ (P - O) (B - A) = 0 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hMO
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hMA
  have h1 : O - M = (-t) • (P - O) := by rw [← ht, lm', neg_smul]; abel
  have h2 : A - M = (-u) • (B - A) := by rw [← hu, lm', neg_smul]; abel
  have ht0 : t ≠ 0 := by
    intro h; apply hO; rw [h, AffineMap.lineMap_apply_zero] at ht; rw [ht]; exact hMA
  have hu0 : u ≠ 0 := by
    intro h; apply hne; rw [← hu, h, AffineMap.lineMap_apply_zero]
  rw [h1, h2, real_inner_smul_left, real_inner_smul_right]
  simp [ht0, hu0]

theorem c19_equiv : r2u04.c19 ↔ Blind.c19 := by
  constructor
  · intro hM O A B X r _ hA hB hAB hO hX
    have hm := hM O A B X r hA hB hAB hO hX
    have hmidAB : midpoint ℝ A B ∈ line[ℝ, A, B] := (wbtw_midpoint ℝ A B).mem_affineSpan
    have hmA : midpoint ℝ A B ≠ A := fun h => hAB ((midpoint_eq_left_iff (R := ℝ)).1 h)
    exact ⟨fun hmid => angle_of_inner ((perpK hmid hmidAB hO hmA).2 (hm.1 hmid)),
      fun M hM1 hS ha => hm.2 M hM1 hS.wbtw ((perpK hM1 hS.wbtw.mem_affineSpan hO hS.ne_left).1 (inner_of_angle ha))⟩
  · intro hB O A B P r hA hB' hAB hO hP
    have hb := hB O A B P r (rpos hA hB' hAB) hA hB' hAB hO hP
    have hmidAB : midpoint ℝ A B ∈ line[ℝ, A, B] := (wbtw_midpoint ℝ A B).mem_affineSpan
    have hmA : midpoint ℝ A B ≠ A := fun h => hAB ((midpoint_eq_left_iff (R := ℝ)).1 h)
    refine ⟨fun hmid => (perpK hmid hmidAB hO hmA).1 (inner_of_angle (hb.1 hmid)), fun E hE hW hi => ?_⟩
    rw [dist_eq_norm] at hA hB'
    by_cases hEA : E = A
    · exfalso
      rw [hEA] at hE
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hE
      have h1 : A - O = t • (P - O) := by rw [← ht, lm']; abel
      have hi2 : inner ℝ (B - A) (A - O) = 0 := by rw [h1, real_inner_smul_right, real_inner_comm, hi, mul_zero]
      have := norm_add_sq_real (B - A) (A - O)
      rw [show B - A + (A - O) = B - O by abel, hi2, hA, hB'] at this
      have h0 : ‖B - A‖ ^ 2 = 0 := by linarith
      exact hAB (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))).symm
    by_cases hEB : E = B
    · exfalso
      rw [hEB] at hE
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hE
      have h1 : B - O = t • (P - O) := by rw [← ht, lm']; abel
      have hi2 : inner ℝ (A - B) (B - O) = 0 := by
        rw [h1, real_inner_smul_right, show A - B = -(B - A) by abel, inner_neg_left, real_inner_comm, hi,
          neg_zero, mul_zero]
      have := norm_add_sq_real (A - B) (B - O)
      rw [show A - B + (B - O) = A - O by abel, hi2, hA, hB'] at this
      have h0 : ‖A - B‖ ^ 2 = 0 := by linarith
      exact hAB (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)))
    exact hb.2 E hE ⟨hW, hEA, hEB⟩ (angle_of_inner ((perpK hE hW.mem_affineSpan hO hEA).2 hi))

theorem c20_equiv : r2u04.c20 ↔ Blind.c20 := by
  constructor
  · intro hM O A B C D E r _ hA hB hC hD h1 h2 h3 h4 h5 h6 h7
    exact hM O A C B D E r hA hC hB hD h1 h2 h3 h4 h5 h6.wbtw h7.wbtw
  · rintro hB O A C B D E r hA hC hB' hD h1 h2 h3 h4 h5 h6 h7 ⟨e1, e2⟩
    refine hB O A B C D E r (rpos hA hC h1) hA hB' hC hD h1 h2 h3 h4 h5 ⟨h6, ?_, ?_⟩ ⟨h7, ?_, ?_⟩ ⟨e1, e2⟩
    · rw [e1]; intro h; exact h1 ((midpoint_eq_left_iff (R := ℝ)).1 h)
    · rw [e1]; intro h; exact h1 ((midpoint_eq_right_iff (R := ℝ)).1 h)
    · rw [e2]; intro h; exact h2 ((midpoint_eq_left_iff (R := ℝ)).1 h)
    · rw [e2]; intro h; exact h2 ((midpoint_eq_right_iff (R := ℝ)).1 h)

theorem c21_equiv : r2u04.c21 ↔ Blind.c21 :=
  ⟨fun h O₁ O₂ r₁ r₂ h1 h2 hc => h O₁ O₂ r₁ r₂ h1 h2 hc.1 hc.2.1 hc.2.2,
    fun h O₁ O₂ r₁ r₂ h1 h2 a b c => h O₁ O₂ r₁ r₂ h1 h2 ⟨a, b, c⟩⟩

theorem c22_equiv : r2u04.c22 ↔ Blind.c22 := by
  constructor
  · rintro hM O₁ O₂ r₁ r₂ h1 h2 ⟨hmeet, hdist, hc12, -⟩
    refine hM O₁ O₂ r₁ r₂ h1 h2 ?_ hmeet ?_
    · intro h
      rcases hdist with hd | hd
      · exact hd (Prod.mk.inj h).1
      · exact hd (Prod.mk.inj h).2
    · rintro ⟨hx, hy⟩; exact hc12 ⟨hmeet, hx, hy⟩
  · intro hB O₁ O₂ r₁ r₂ h1 h2 hne hmeet hno hO
    have hd : O₁ ≠ O₂ ∨ r₁ ≠ r₂ := by
      by_contra hh; push_neg at hh; exact hne (Prod.ext hh.1 hh.2)
    obtain ⟨P, hP1, hP2⟩ := hmeet
    have hr : r₁ = r₂ := by rw [← hP1, ← hP2, hO]
    refine hB O₁ O₂ r₁ r₂ h1 h2 ⟨⟨P, hP1, hP2⟩, hd, fun hc => hno ⟨hc.2.1, hc.2.2⟩, ?_⟩ hO
    rintro ⟨-, ⟨X, hX2, hX1⟩, -⟩
    have hX2' : dist X O₂ = r₂ := hX2
    rw [hO, hX2', hr] at hX1
    exact lt_irrefl _ hX1

theorem c25_equiv : r2u04.c25 ↔ Blind.c25 :=
  ⟨fun hM O D P₁ P₂ P₃ r _ h0 h1 h2 h3 n1 n2 n3 e1 e2 => hM O D P₁ P₂ P₃ r h0 h1 h2 h3 n1 n3 n2 e1 (e1.trans e2),
    fun hB O F P₁ P₂ P₃ r h0 h1 h2 h3 n1 n2 n3 e1 e2 =>
      hB O F P₁ P₂ P₃ r (lt_of_le_of_lt dist_nonneg h0) h0 h1 h2 h3 n1 n3 n2 e1 (e1.symm.trans e2)⟩

theorem c33_equiv : r2u04.c33 ↔ Blind.c33 := by
  constructor
  · intro hM
    refine ⟨?_, ?_⟩
    · intro O A B T r hr hA hB hO hT ha
      refine (hM O r hr).1 A T hA hT ?_
      have h := inner_of_angle ha
      have hm : O - A = (⅟2 : ℝ) • (B - A) := by
        rw [hO]; simpa only [vsub_eq_sub] using midpoint_vsub_left (R := ℝ) A B
      rw [hm, inner_smul_right, h, mul_zero]
    · intro O P Q X Y r hr hPQ ht hX hY hXo hYo
      exact (hM O r hr).2 P Q hPQ ht X Y hX hY hXo hYo
  · intro hB c r hr
    refine ⟨?_, ?_⟩
    · intro a e ha he hi
      obtain ⟨b, hbdef⟩ : ∃ b, b = AffineEquiv.pointReflection ℝ c a := ⟨_, rfl⟩
      have hmid : midpoint ℝ a b = c := (midpoint_eq_iff (R := ℝ)).2 hbdef.symm
      have hb : dist b c = r := by
        rw [hbdef, AffineEquiv.pointReflection_apply, dist_vadd_left, vsub_eq_sub, ← dist_eq_norm, dist_comm]
        exact ha
      refine hB.1 c a b e r hr ha hb hmid.symm he (angle_of_inner ?_)
      have hm : c - a = (⅟2 : ℝ) • (b - a) := by
        rw [← hmid]; simpa only [vsub_eq_sub] using midpoint_vsub_left (R := ℝ) a b
      rw [hm, inner_smul_right] at hi
      exact (mul_eq_zero.1 hi).resolve_left (by norm_num)
    · intro u v huv ht p q hp hq hpc hqc
      exact hB.2 c u v p q r hr huv ht hp hq hpc hqc

theorem c34_equiv : r2u04.c34 ↔ Blind.c34 := Iff.rfl

theorem c35_equiv : r2u04.c35 ↔ Blind.c35 := by
  constructor
  · intro hM O P X r hr hP hX ht
    exact hM O r hr P X P hX.symm ht (left_mem_affineSpan_pair ℝ P X) hP X (right_mem_affineSpan_pair ℝ P X) hX
  · intro hB c r hr u v p huv ht hp hpc x hx hxp
    have hle := affineSpan_pair_le_of_mem_of_mem hp hx
    exact hB c p x r hr hpc hxp ⟨⟨p, left_mem_affineSpan_pair ℝ p x, hpc⟩, fun y hy => ht.2 y (hle hy)⟩

theorem c36_equiv : r2u04.c36 ↔ Blind.c36 := by
  constructor
  · intro hM O P X Y r hr hP hX ht hY ha
    exact hM O r hr P X P Y hX.symm ht (left_mem_affineSpan_pair ℝ P X) hP hY
      (by rw [real_inner_comm]; exact inner_of_angle ha)
  · intro hB c r hr u v p q huv ht hp hpc hq hi
    obtain ⟨X, hXdef⟩ : ∃ X, X = (v -ᵥ u) +ᵥ p := ⟨_, rfl⟩
    have hXmem : X ∈ line[ℝ, u, v] := by
      rw [hXdef]
      exact AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction
        (right_mem_affineSpan_pair ℝ u v) (left_mem_affineSpan_pair ℝ u v)) hp
    have hXv : X -ᵥ p = v -ᵥ u := by rw [hXdef, vadd_vsub]
    have hXp : X ≠ p := fun h => huv (by
      rw [h, vsub_self] at hXv; exact (vsub_eq_zero_iff_eq.1 hXv.symm).symm)
    have hle := affineSpan_pair_le_of_mem_of_mem hp hXmem
    refine hB c p X q r hr hpc hXp ⟨⟨p, left_mem_affineSpan_pair ℝ p X, hpc⟩, fun y hy => ht.2 y (hle hy)⟩ hq
      (angle_of_inner ?_)
    have : X - p = v - u := by simpa only [vsub_eq_sub] using hXv
    rw [this, real_inner_comm]; exact hi

theorem c37_equiv : r2u04.c37 ↔ Blind.c37 := by
  constructor
  · intro hM O A B C r hr hA hB hC _ _ hBC hs
    exact hM O r hr B C A hB hC hA hBC hs
  · intro hB c r hr a b p ha hb hp hab hs
    have hpl := hs.left_notMem
    exact hB c p a b r hr hp ha hb (fun h => hpl (by rw [h]; exact left_mem_affineSpan_pair ℝ a b))
      (fun h => hpl (by rw [h]; exact right_mem_affineSpan_pair ℝ a b)) hab hs

theorem c38_equiv : r2u04.c38 ↔ Blind.c38 :=
  ⟨fun h O A D B C r hr hA hD hB hC hBC hs => h O r hr B C A D hB hC hA hD hBC hs,
    fun h c r hr a b p q ha hb hp hq hab hs => h c p q a b r hr hp hq ha hb hab hs⟩

theorem c39_equiv : r2u04.c39 ↔ Blind.c39 :=
  ⟨fun h O A B C D r hr hA hB hC hD h1 h2 h3 h4 => (h O r hr A B C D hA hB hC hD h1 h2 h4 h3).symm,
    fun h O r hr a b c d ha hb hc hd h1 h2 h3 h4 => (h O a b c d r hr ha hb hc hd h1 h2 h4 h3).symm⟩

lemma lc (x y : Pt) : line[ℝ, x, y] = line[ℝ, y, x] := by rw [Set.pair_comm]

/-- The centre on a chord's line is its midpoint, so it lies between the ends. -/
lemma mid_of_mem {O B C : Pt} {r : ℝ} (hB : dist B O = r) (hC : dist C O = r) (hBC : B ≠ C)
    (hO : O ∈ line[ℝ, B, C]) : Wbtw ℝ B O C := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hO
  have h1 := dist_lineMap_left B C t
  have h2 := dist_lineMap_right B C t
  rw [ht, dist_comm, hB, Real.norm_eq_abs] at h1
  rw [ht, dist_comm, hC, Real.norm_eq_abs] at h2
  have hd := dist_pos.2 hBC
  have hab : |t| = |1 - t| := mul_right_cancel₀ hd.ne' (h1.symm.trans h2)
  have : t = 1 / 2 := by
    rcases abs_eq_abs.1 hab with h | h <;> linarith
  exact ⟨t, ⟨by rw [this]; norm_num, by rw [this]; norm_num⟩, ht⟩

theorem c48_equiv : r2u04.c48 ↔ Blind.c48 := by
  constructor
  · intro hM O B C r hr hB hC hBC
    have hm1 := hM O r hr B C hB hC hBC
    have hm2 := hM O r hr C B hC hB hBC.symm
    refine ⟨fun A hA hAB hAC => ⟨fun hO => hm1.1 (mid_of_mem hB hC hBC hO) A hA hAB hAC,
      fun hs => hm1.2.1 A hA hs, fun hs => hm1.2.2.1 A hA hs⟩, fun X hX ha => ⟨fun hs => ?_, fun hs => ?_⟩⟩
    · have hi : inner ℝ (X - C) (B - C) = 0 := by rw [real_inner_comm]; exact inner_of_angle ha
      obtain ⟨t, ht, h⟩ := hm2.2.2.2.1 X hi (by rw [lc]; exact hs)
      exact ⟨t, ht, fun s h0 h1 => by rw [← lm']; exact h s h0 h1⟩
    · have hi : inner ℝ (X - C) (B - C) = 0 := by rw [real_inner_comm]; exact inner_of_angle ha
      obtain ⟨t, ht, h⟩ := hm2.2.2.2.2 X hi (by rw [lc]; exact hs)
      exact ⟨t, ht, fun s h0 h1 => by rw [← lm']; exact h s h0 h1⟩
  · intro hB c r hr a b ha hb hab
    have hb1 := hB c a b r hr ha hb hab
    have hb2 := hB c b a r hr hb ha hab.symm
    have na : ∀ p, p ∉ line[ℝ, a, b] → p ≠ a := fun p hp h => hp (by rw [h]; exact left_mem_affineSpan_pair ℝ a b)
    have nb : ∀ p, p ∉ line[ℝ, a, b] → p ≠ b := fun p hp h => hp (by rw [h]; exact right_mem_affineSpan_pair ℝ a b)
    refine ⟨fun hw p hp hpa hpb => (hb1.1 p hp hpa hpb).1 hw.mem_affineSpan,
      fun p hp hs => (hb1.1 p hp (na p hs.left_notMem) (nb p hs.left_notMem)).2.1 hs,
      fun p hp hs => (hb1.1 p hp (na p hs.left_notMem) (nb p hs.left_notMem)).2.2 hs,
      fun e hi hs => ?_, fun e hi hs => ?_⟩
    · have ha' : ∠ b a e = π / 2 := angle_of_inner (by rw [real_inner_comm]; exact hi)
      obtain ⟨t, ht, h⟩ := (hb2.2 e (na e hs.left_notMem) ha').1 (by rw [lc]; exact hs)
      exact ⟨t, ht, fun s h0 h1 => by rw [lm']; exact h s h0 h1⟩
    · have ha' : ∠ b a e = π / 2 := angle_of_inner (by rw [real_inner_comm]; exact hi)
      obtain ⟨t, ht, h⟩ := (hb2.2 e (na e hs.left_notMem) ha').2 (by rw [lc]; exact hs)
      exact ⟨t, ht, fun s h0 h1 => by rw [lm']; exact h s h0 h1⟩

theorem c49_equiv : r2u04.c49 ↔ Blind.c49 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun A B C D hS _ he => ?_⟩
    have := h2 B D A C hS (by rw [angle_comm D B A]; exact he)
    exact ⟨this.2, by rw [angle_comm]; exact this.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a b c d hS he => ?_⟩
    by_cases hc : c ∈ line[ℝ, b, d]
    · have hpi := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi c hS.angle₁₂₃_eq_pi
      rw [angle_comm c a b] at hpi
      constructor <;> linarith
    · have := h2 c a d b hS hc (by rw [angle_comm c a b]; exact he)
      exact ⟨by rw [angle_comm]; exact this.2, this.1⟩

theorem c50_equiv : r2u04.c50 ↔ Blind.c50 := by
  constructor
  · intro hM O B D E F r hr hB hD hBD hS ht
    have hBl : B ∈ line[ℝ, E, F] := hS.wbtw.mem_affineSpan
    refine ⟨fun A hA hopp => ?_, fun C hC hopp => ?_⟩
    · have hle := affineSpan_pair_le_of_mem_of_mem hBl (right_mem_affineSpan_pair ℝ E F)
      exact hM O r hr B F D A hB hS.ne_right.symm
        ⟨⟨B, left_mem_affineSpan_pair ℝ B F, hB⟩, fun y hy => ht.2 y (hle hy)⟩ hD hBD.symm hA hopp
    · have hle := affineSpan_pair_le_of_mem_of_mem hBl (left_mem_affineSpan_pair ℝ E F)
      exact hM O r hr B E D C hB hS.left_ne
        ⟨⟨B, left_mem_affineSpan_pair ℝ B E, hB⟩, fun y hy => ht.2 y (hle hy)⟩ hD hBD.symm hC hopp
  · intro hB c r hr a f b p ha hfa ht hb hba hp hopp
    obtain ⟨E, hE⟩ : ∃ E, E = AffineEquiv.pointReflection ℝ a f := ⟨_, rfl⟩
    have hS : Sbtw ℝ E a f := by rw [hE]; exact (sbtw_pointReflection_of_ne ℝ hfa.symm).symm
    have hEl : E ∈ line[ℝ, a, f] := by
      rw [hE, AffineEquiv.pointReflection_apply]
      exact AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction
        (left_mem_affineSpan_pair ℝ a f) (right_mem_affineSpan_pair ℝ a f)) (left_mem_affineSpan_pair ℝ a f)
    have hle := affineSpan_pair_le_of_mem_of_mem hEl (right_mem_affineSpan_pair ℝ a f)
    exact (hB c a b E f r hr ha hb hba.symm hS
      ⟨⟨a, hS.wbtw.mem_affineSpan, ha⟩, fun y hy => ht.2 y (hle hy)⟩).1 p hp hopp

theorem c26_equiv : r2u04.c26 ↔ Blind.c26 := by
  constructor
  · rintro h O₁ O₂ r₁ r₂ h1 h2 hc ⟨P, Q, R, n1, n2, n3, p1, p2, q1, q2, s1, s2⟩
    exact h O₁ O₂ r₁ r₂ h1 h2 hc.1 hc.2.1 hc.2.2 ⟨P, Q, R, n1, n2, n3, p1, q1, s1, p2, q2, s2⟩
  · rintro h O₁ O₂ r₁ r₂ h1 h2 a b c ⟨P, Q, R, n1, n2, n3, p1, q1, s1, p2, q2, s2⟩
    exact h O₁ O₂ r₁ r₂ h1 h2 ⟨a, b, c⟩ ⟨P, Q, R, n1, n2, n3, p1, p2, q1, q2, s1, s2⟩

end OldestOpen.Listed.r2u04.Fidelity
