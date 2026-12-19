import OldestOpen.Listed.r2u02a
import OldestOpen.Listed.r2u02b
import OldestOpen.Fidelity.r2u02Blind

/-!
# Unit r2u02: fidelity check (main vs blind)

For every name with a def on both sides, `<name>_equiv : OldestOpen.Listed.r2u02.<name> ↔
OldestOpen.Listed.r2u02.Blind.<name>` is proved by rewriting one statement into the other, where the two say the
same thing. No proof uses the truth or falsity of either statement.

Not proved here:
* c01, c03, c13, c18, c44: the statements differ in content (see the fix record).
* c15, c16, c17: same content in two models of the parabola (`{O + t u + t² v}` with touching by the inner region,
  vs. the focus–directrix set with touching by local one-sidedness); identifying the models is not done here.
* c09, c10 have a def only on the blind side (ruled not statable).
-/

namespace OldestOpen.Fidelity.r2u02

open EuclideanGeometry Real
open OldestOpen.Euclid (Pt Constructible)
open OldestOpen.Listed.r2u02

private lemma rflip {S : Set Pt} {x y : ℝ} (h : GivenRat S (x / y)) : GivenRat S (y / x) := by
  obtain ⟨a, b, ha, hb, ga, gb, e⟩ := h
  exact ⟨b, a, hb, ha, gb, ga, by rw [← inv_div, e, inv_div]⟩

private lemma eb {S : Set Pt} {a c : ℝ} : ExceedsBy S a c ↔ c < a ∧ GivenLen S (a - c) := by
  constructor
  · rintro ⟨d, hd, g, rfl⟩
    exact ⟨by linarith, by rwa [sub_sub_cancel]⟩
  · rintro ⟨lt, g⟩
    exact ⟨a - c, sub_pos.2 lt, g, sub_sub_cancel a c⟩

private lemma line_eq_of_mem {X Y G H : Pt} (hG : G ∈ line[ℝ, X, Y]) (hH : H ∈ line[ℝ, X, Y]) (hGH : G ≠ H) :
    line[ℝ, X, Y] = line[ℝ, G, H] := by
  refine le_antisymm ?_ (affineSpan_pair_le_of_mem_of_mem hG hH)
  have hX : X ∈ line[ℝ, G, H] :=
    (collinear_triple_of_mem_affineSpan_pair hG hH (left_mem_affineSpan_pair ℝ X Y)).mem_affineSpan_of_mem_of_ne
      (by simp) (by simp) (by simp) hGH
  have hY : Y ∈ line[ℝ, G, H] :=
    (collinear_triple_of_mem_affineSpan_pair hG hH (right_mem_affineSpan_pair ℝ X Y)).mem_affineSpan_of_mem_of_ne
      (by simp) (by simp) (by simp) hGH
  exact affineSpan_pair_le_of_mem_of_mem hX hY

/-- A degenerate angle at `P` on a given line: the line through `P` and `Q` is that line. -/
private lemma degen {S : Set Pt} {l : AffineSubspace ℝ Pt} {P Q R : Pt} (hl : GivenLine S l) (hP : P ∈ l)
    (hR : R ∈ l) (hRP : R ≠ P) (hQP : Q ≠ P) (h : ¬ (0 < ∠ R P Q ∧ ∠ R P Q < π)) :
    GivenLine S line[ℝ, P, Q] := by
  obtain ⟨p, q, cp, cq, hpq, rfl⟩ := hl
  have hcol : Collinear ℝ {R, P, Q} := by
    rcases (angle_nonneg R P Q).eq_or_lt with h0 | h0
    · exact collinear_of_angle_eq_zero h0.symm
    · exact collinear_of_angle_eq_pi
        (le_antisymm (angle_le_pi _ _ _) (not_lt.1 fun hlt => h ⟨h0, hlt⟩))
  have hQ : Q ∈ line[ℝ, P, R] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hRP.symm
  have e1 : line[ℝ, p, q] = line[ℝ, P, R] := line_eq_of_mem hP hR hRP.symm
  have e2 : line[ℝ, P, R] = line[ℝ, P, Q] := line_eq_of_mem (left_mem_affineSpan_pair ℝ P R) hQ hQP.symm
  exact ⟨p, q, cp, cq, hpq, by rw [← e2, ← e1]⟩

theorem c02_equiv : c02 ↔ Blind.c02 := Iff.rfl

theorem c19_equiv : c19 ↔ Blind.c19 := Iff.rfl

theorem c20_equiv : c20 ↔ Blind.c20 := Iff.rfl
theorem c21_equiv : c21 ↔ Blind.c21 := Iff.rfl
theorem c22_equiv : c22 ↔ Blind.c22 := Iff.rfl
theorem c23_equiv : c23 ↔ Blind.c23 := Iff.rfl
theorem c24_equiv : c24 ↔ Blind.c24 := Iff.rfl
theorem c25_equiv : c25 ↔ Blind.c25 := Iff.rfl
theorem c26_equiv : c26 ↔ Blind.c26 := Iff.rfl
theorem c27_equiv : c27 ↔ Blind.c27 := Iff.rfl

theorem c28_equiv : c28 ↔ Blind.c28 :=
  ⟨fun h S k a b hk => h S k hk a b, fun h S n hn a b => h S n a b hn⟩

theorem c29_equiv : c29 ↔ Blind.c29 := Iff.rfl
theorem c30_equiv : c30 ↔ Blind.c30 := Iff.rfl

theorem c31_equiv : c31 ↔ Blind.c31 := by
  constructor
  · intro h S a b c ha hb hc h1 h2
    rcases h S a b c ha hb hc h1 h2 with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl (eb.1 e))
    · exact Or.inr (Or.inr (eb.1 e))
  · intro h S a b c ha hb hc h1 h2
    rcases h S a b c ha hb hc h1 h2 with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl (eb.2 e))
    · exact Or.inr (Or.inr (eb.2 e))

theorem c32_equiv : c32 ↔ Blind.c32 := Iff.rfl
theorem c33_equiv : c33 ↔ Blind.c33 := Iff.rfl

theorem c34_equiv : c34 ↔ Blind.c34 :=
  ⟨fun h S A B d e hd hdA he heB hr gd ge =>
      h S A B d e (hd.trans hdA) (he.trans heB) hd he hdA heB hr gd ge,
    fun h S a b c₁ c₂ _ _ h₁ h₂ h₁a h₂b hr g₁ g₂ => h S a b c₁ c₂ h₁ h₁a h₂ h₂b hr g₁ g₂⟩

theorem c35_equiv : c35 ↔ Blind.c35 :=
  ⟨fun h S A C d e hA hd hdC he hr gd ge => h S C A d e (hd.trans hdC) hA hd he hdC (rflip hr) gd ge,
    fun h S a b c₁ c₂ _ hb h₁ h₂ h₁a hr g₁ g₂ => h S b a c₁ c₂ hb h₁ h₁a h₂ (rflip hr) g₁ g₂⟩

theorem c36_equiv : c36 ↔ Blind.c36 := Iff.rfl
theorem c37_equiv : c37 ↔ Blind.c37 := Iff.rfl
theorem c38_equiv : c38 ↔ Blind.c38 := Iff.rfl

theorem c39_equiv : c39 ↔ Blind.c39 :=
  ⟨fun h S A C a c ha haA hc hcC gA gC hr => h S A C a c ha hc haA hcC gA gC hr,
    fun h S a b x y hx hy hxa hyb ga gb hr => h S a b x y hx hxa hy hyb ga gb hr⟩

theorem c40_equiv : c40 ↔ Blind.c40 := Iff.rfl
theorem c41_equiv : c41 ↔ Blind.c41 := Iff.rfl

theorem c42_equiv : c42 ↔ Blind.c42 := by
  constructor <;>
  · intro h S p q r s h1 h2 h3 h4 h5 h6 h7 h8 x hx y hy
    apply h S p q r s h1 h2 h3 h4 h5 h6 h7 h8 <;>
      simp only [List.mem_cons] at hx hy ⊢ <;> tauto

theorem c43_equiv : c43 ↔ Blind.c43 := Iff.rfl
theorem c45_equiv : c45 ↔ Blind.c45 := Iff.rfl
theorem c46_equiv : c46 ↔ Blind.c46 := Iff.rfl

theorem c47_equiv : c47 ↔ Blind.c47 := by
  constructor
  · intro h S P l m hP hl hPm hpar
    by_cases hml : m = l
    · subst hml; exact hl
    obtain ⟨p, q, cp, cq, hpq, rfl⟩ := hl
    have hm : m = line[ℝ, P, P + (q - p)] := by
      refine AffineSubspace.ext_of_direction_eq ?_ ⟨P, hPm, left_mem_affineSpan_pair ℝ _ _⟩
      rw [hpar.direction_eq, direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
        show P -ᵥ (P + (q - p)) = p -ᵥ q by simp only [vsub_eq_sub]; abel]
    have hne : P ≠ P + (q - p) := by
      intro e
      have : q = p := sub_eq_zero.1 (by simpa using congrArg (fun x => x - P) e.symm)
      exact hpq this.symm
    rw [hm] at hpar hml ⊢
    exact h S P (P + (q - p)) line[ℝ, p, q] ⟨p, q, cp, cq, hpq, rfl⟩ hP hne hpar hml
  · intro h S A E m hm hA _ hpar _
    exact h S A m line[ℝ, A, E] hA hm (left_mem_affineSpan_pair ℝ A E) hpar

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · intro h S l P Q R hl hP hPl hQP hRl hRP hang
    by_cases hnd : 0 < ∠ R P Q ∧ ∠ R P Q < π
    · exact h S l P R Q hl hP hPl hRl hRP hQP hnd.1 hnd.2 (by rwa [angle_comm])
    · exact degen hl hPl hRl hRP hQP hnd
  · intro h S m C B D hm hC hCm hBm hBC hDC _ _ hang
    exact h S m C D B hm hC hCm hDC hBm hBC (by rwa [angle_comm])

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · intro h S l A X R hA hl hX hXA hR hRX hang
    by_cases hnd : 0 < ∠ A X R ∧ ∠ A X R < π
    · exact h S l A X R hl hA hX hR hRX hXA.symm hnd.1 hnd.2 hang
    · have := degen (Q := A) hl hX hR hRX hXA.symm (by rwa [angle_comm])
      rwa [show line[ℝ, A, X] = line[ℝ, X, A] by rw [Set.pair_comm]]
  · intro h S m A D C hm hA hD hC hCD hAD _ _ hang
    exact h S m A D C hA hm hD hAD.symm hC hCD hang

theorem c50_equiv : c50 ↔ Blind.c50 :=
  ⟨fun h S l A X hA hl hX hXA hg => h S l A X hl hA hX hXA.symm hg,
    fun h S m A D hm hA hD hAD hg => h S m A D hA hm hD hAD.symm hg⟩

end OldestOpen.Fidelity.r2u02
