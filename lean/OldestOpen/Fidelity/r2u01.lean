import OldestOpen.Listed.r2u01a
import OldestOpen.Listed.r2u01b
import OldestOpen.Fidelity.r2u01Blind

/-!
# Unit r2u01: equivalence of the main and the blind statements

For each entry with a statement on both sides that says the same thing and whose encodings are close enough,
`<name>_equiv : OldestOpen.Listed.r2u01.<name> ↔ OldestOpen.Listed.r2u01.Blind.<name>`. Each proof rewrites one
statement into the other (hypotheses and conclusions matched clause by clause); none uses the truth or falsity of
either side. The entries without an equivalence are listed, with the reason, in
`work/list/lean-out/r2u01-fidelity.json`.
-/

namespace OldestOpen.Listed.r2u01.Fidelity

open EuclideanGeometry OldestOpen.Euclid Real

theorem c01_equiv : OldestOpen.Listed.r2u01.c01 ↔ OldestOpen.Listed.r2u01.Blind.c01 := Iff.rfl

/-- For two crossing segments, the lines differ iff an end of the second is off the first line. -/
private lemma lines_ne_iff {a b c d e : Pt} (h1 : Sbtw ℝ a e b) (h2 : Sbtw ℝ c e d) :
    line[ℝ, a, b] ≠ line[ℝ, c, d] ↔ c ∉ line[ℝ, a, b] := by
  constructor
  · intro hne hc
    apply hne
    have he : e ∈ line[ℝ, a, b] := h1.wbtw.mem_affineSpan
    have hce : c ≠ e := h2.left_ne
    have hcol : Collinear ℝ {c, e, a, b} :=
      collinear_insert_insert_of_mem_affineSpan_pair hc he
    have ha : a ∈ line[ℝ, c, e] := hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hce
    have hb : b ∈ line[ℝ, c, e] := hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hce
    have he' : e ∈ line[ℝ, c, d] := h2.wbtw.mem_affineSpan
    have hcol2 : Collinear ℝ {c, e, c, d} :=
      collinear_insert_insert_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ c d) he'
    have hd : d ∈ line[ℝ, c, e] := hcol2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hce
    have hL1 : line[ℝ, a, b] = line[ℝ, c, e] :=
      le_antisymm (affineSpan_pair_le_of_mem_of_mem ha hb)
        (affineSpan_pair_le_of_mem_of_mem hc he)
    have hL2 : line[ℝ, c, d] = line[ℝ, c, e] :=
      le_antisymm (affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ c e) hd)
        (affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ c d) he')
    rw [hL1, hL2]
  · intro hc heq
    exact hc (heq ▸ left_mem_affineSpan_pair ℝ c d)

theorem c19_equiv : OldestOpen.Listed.r2u01.c19 ↔ OldestOpen.Listed.r2u01.Blind.c19 := by
  constructor
  · intro h A B C D O h1 h2 hC
    have := (h A B C D O h1 h2 ((lines_ne_iff h1 h2).2 hC)).1
    rw [this, angle_comm]
  · intro h a b c d e h1 h2 hne
    have hc := (lines_ne_iff h1 h2).1 hne
    refine ⟨by rw [h a b c d e h1 h2 hc, angle_comm], ?_⟩
    have hc' : c ∉ line[ℝ, b, a] := by rwa [Set.pair_comm]
    rw [angle_comm, h b a c d e h1.symm h2 hc']

private lemma indep_iff_angle (D C E : Pt) :
    AffineIndependent ℝ ![D, C, E] ↔ 0 < ∠ D C E ∧ ∠ D C E < π ∧ D ≠ C ∧ E ≠ C := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  have h0 := angle_nonneg D C E
  have h1 := angle_le_pi D C E
  constructor
  · intro h
    push Not at h
    exact ⟨lt_of_le_of_ne h0 (Ne.symm h.2.2.1), lt_of_le_of_ne h1 h.2.2.2, h.1, h.2.1⟩
  · rintro ⟨a, b, c, d⟩
    push Not
    exact ⟨c, d, a.ne', b.ne⟩

theorem c20_equiv : OldestOpen.Listed.r2u01.c20 ↔ OldestOpen.Listed.r2u01.Blind.c20 := by
  constructor
  · intro h A B C D E hAB h0 hπ hD hE
    obtain ⟨F, hF, hFA, hang⟩ := h A B C D E hAB ((indep_iff_angle D C E).2 ⟨h0, hπ, hD, hE⟩)
    exact ⟨F, hF, hFA, by rw [angle_comm, hang]⟩
  · intro h A B C D E hAB hind
    obtain ⟨h0, hπ, hD, hE⟩ := (indep_iff_angle D C E).1 hind
    obtain ⟨F, hF, hFA, hang⟩ := h A B C D E hAB h0 hπ hD hE
    exact ⟨F, hF, hFA, by rw [angle_comm, hang]⟩

private lemma indep_swap {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    AffineIndependent ℝ ![A, C, B] := by
  rw [affineIndependent_iff_not_collinear_set] at *
  rwa [Set.pair_comm]

theorem c21_equiv : OldestOpen.Listed.r2u01.c21 ↔ OldestOpen.Listed.r2u01.Blind.c21 := by
  constructor
  · intro h A B C D E F h1 h2 hB hC hs
    obtain ⟨e1, e2, e3, e4⟩ := h A B C D E F h1 h2 hB hC (hs.elim Or.inl (fun x => Or.inr (Or.inl x)))
    exact ⟨e1, e3, by rw [dist_comm, e2, dist_comm], e4⟩
  · intro h A B C D E F h1 h2 hB hC hs
    rcases hs with hs | hs | hs
    · obtain ⟨e1, e2, e3, e4⟩ := h A B C D E F h1 h2 hB hC (Or.inl hs)
      exact ⟨e1, by rw [dist_comm, e3, dist_comm], e2, e4⟩
    · obtain ⟨e1, e2, e3, e4⟩ := h A B C D E F h1 h2 hB hC (Or.inr hs)
      exact ⟨e1, by rw [dist_comm, e3, dist_comm], e2, e4⟩
    · obtain ⟨e1, e2, e3, e4⟩ := h A C B D F E (indep_swap h1) (indep_swap h2)
        (by rw [angle_comm, hC, angle_comm]) (by rw [angle_comm C B A, hB, angle_comm]) (Or.inr hs)
      refine ⟨by rw [dist_comm, e3, dist_comm], e1, by rw [dist_comm, e2, dist_comm], ?_⟩
      rw [angle_comm, e4, angle_comm]

theorem c22_equiv : OldestOpen.Listed.r2u01.c22 ↔ OldestOpen.Listed.r2u01.Blind.c22 := by
  constructor
  · intro h A B C hABC
    have := h A B C hABC
    rw [angle_comm C A B] at this
    linarith
  · intro h A B C hABC
    have := h A B C hABC
    rw [angle_comm C A B]
    linarith

private lemma div_eq_q_iff {x a : ℝ} (ha : 0 < a) (q : ℚ) : x / a = q ↔ x = q * a := by
  rw [div_eq_iff ha.ne']

theorem c37_equiv : OldestOpen.Listed.r2u01.c37 ↔ OldestOpen.Listed.r2u01.Blind.c37 := by
  constructor
  · intro h a ha
    obtain ⟨u, hu, H⟩ := h a ha
    refine ⟨u, hu, fun x hx hq => H x hx ?_⟩
    obtain ⟨q, hq⟩ := hq
    exact ⟨q, (div_eq_q_iff ha q).1 hq⟩
  · intro h a ha
    obtain ⟨u, hu, H⟩ := h a ha
    refine ⟨u, hu, fun x hx hq => H x hx ?_⟩
    obtain ⟨q, hq⟩ := hq
    exact ⟨q, (div_eq_q_iff ha q).2 hq⟩

theorem c38_equiv : OldestOpen.Listed.r2u01.c38 ↔ OldestOpen.Listed.r2u01.Blind.c38 := by
  constructor
  · intro h ρ x y hρ hx hy ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
    obtain ⟨q, hq⟩ := h ρ x y hρ hx hy ⟨q₁, (div_eq_q_iff (by positivity) q₁).1 h₁⟩
      ⟨q₂, (div_eq_q_iff (by positivity) q₂).1 h₂⟩
    exact ⟨q, (div_eq_q_iff (by positivity) q).2 hq⟩
  · intro h ρ x y hρ hx hy ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
    obtain ⟨q, hq⟩ := h ρ x y hρ hx hy ⟨q₁, (div_eq_q_iff (by positivity) q₁).2 h₁⟩
      ⟨q₂, (div_eq_q_iff (by positivity) q₂).2 h₂⟩
    exact ⟨q, (div_eq_q_iff (by positivity) q).1 hq⟩

theorem c44_equiv : OldestOpen.Listed.r2u01.c44 ↔ OldestOpen.Listed.r2u01.Blind.c44 := by
  have e : ∀ a : ℝ, 0 < a → ((∃ u : ℝ, 0 < u ∧ ∀ b : ℝ, 0 < b → (∃ q : ℚ, b = q * a) → ∃ n : ℕ, b = n * u) ↔
      ∃ m : ℝ, 0 < m ∧ ∀ x : ℝ, 0 < x → (∃ q : ℚ, x / a = q) → ∃ k : ℕ, x = k * m) := by
    intro a ha
    constructor
    · rintro ⟨u, hu, H⟩
      exact ⟨u, hu, fun x hx ⟨q, hq⟩ => H x hx ⟨q, (div_eq_q_iff ha q).1 hq⟩⟩
    · rintro ⟨u, hu, H⟩
      exact ⟨u, hu, fun x hx ⟨q, hq⟩ => H x hx ⟨q, (div_eq_q_iff ha q).2 hq⟩⟩
  exact and_congr (forall₂_congr fun a ha => not_congr (e a ha)) Iff.rfl

theorem c46_equiv : OldestOpen.Listed.r2u01.c46 ↔ OldestOpen.Listed.r2u01.Blind.c46 := by
  constructor
  · intro h a ha H x y hx hy
    obtain ⟨⟨q₁, h₁⟩, ⟨q₂, h₂⟩⟩ := h a ha H x y hx hy
    exact ⟨⟨q₁, (div_eq_q_iff hy q₁).2 h₁⟩, ⟨q₂, (div_eq_q_iff (by positivity) q₂).2 h₂⟩⟩
  · intro h a ha H x y hx hy
    obtain ⟨⟨q₁, h₁⟩, ⟨q₂, h₂⟩⟩ := h a ha H x y hx hy
    exact ⟨⟨q₁, (div_eq_q_iff hy q₁).1 h₁⟩, ⟨q₂, (div_eq_q_iff (by positivity) q₂).1 h₂⟩⟩

private lemma square_iff (A B C D : Pt) (hC : C - B = D - A) :
    (dist A B = dist B C ∧ ∠ A B C = π / 2) ↔ (inner ℝ (B - A) (D - A) = 0 ∧ dist A B = dist A D) := by
  have h1 : dist B C = dist A D := by rw [dist_comm B C, dist_comm A D, dist_eq_norm, dist_eq_norm, hC]
  have h2 : ∠ A B C = π / 2 ↔ inner ℝ (B - A) (D - A) = 0 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, vsub_eq_sub,
      vsub_eq_sub, hC, ← neg_sub B A, inner_neg_left, neg_eq_zero]
  rw [h1, h2]
  exact and_comm

theorem c50_equiv : OldestOpen.Listed.r2u01.c50 ↔ OldestOpen.Listed.r2u01.Blind.c50 := by
  constructor
  · rintro h A B C D ⟨hAB, hDC, hd, ha⟩
    obtain ⟨hp, hd'⟩ := (square_iff A B C D hDC.symm).1 ⟨hd, ha⟩
    exact h A B C D hAB hp hd' hDC.symm
  · intro h A B C D hAB hp hd hC
    obtain ⟨hd', ha⟩ := (square_iff A B C D hC).2 ⟨hp, hd⟩
    exact h A B C D ⟨hAB, hC.symm, hd', ha⟩

end OldestOpen.Listed.r2u01.Fidelity
