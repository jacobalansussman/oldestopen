import OldestOpen.Listed.r3u06a
import OldestOpen.Listed.r3u06b
import OldestOpen.Fidelity.r3u06Blind

/-!
# Unit r3u06: fidelity check (main vs blind)

For every name with a def on both sides, `<name>_equiv : OldestOpen.Listed.r3u06.<name> ↔
OldestOpen.Listed.r3u06.Blind.<name>` is proved by rewriting one statement into the other, where the two say the
same thing. No proof uses the truth or falsity of either statement.

The conic sections of *Surface Loci* (c17, c18) are identified across the two models: the main side's Apollonian
symptom on a signed abscissa (`Ha.Ellipse`, `Ha.Hyperbola`, `Ha.Parabola`) and the blind side's symptom through
the foot of the ordinate (`Blind.OnEllipse`, `Blind.OnHyperbola`, `Blind.OnParabola`).

Not proved here (see the fidelity record): c01-c13 (two different models of rising, setting and crossing times;
c02 and c11 also differ in content), c21, c33 (differ in content). c15, c50 have a def only on the blind side.
-/

namespace OldestOpen.Fidelity.r3u06

open EuclideanGeometry Real
open OldestOpen.Euclid (Pt)
open OldestOpen.Listed.r3u06

/-! ## Lines and feet -/

lemma memLine (P Q X : Pt) : X ∈ line[ℝ, P, Q] ↔ ∃ r : ℝ, X = P + r • (Q - P) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, by rw [hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩

lemma lineMap_eq (V H : Pt) (t : ℝ) : AffineMap.lineMap V H t = V + t • (H - V) := by
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

lemma normpos {V H : Pt} (h : V ≠ H) : 0 < ‖H - V‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))

lemma foot_iff (V H X D : Pt) (h : V ≠ H) :
    Blind.Foot V H X D ↔ D = V + (Ha.absc V H X / ‖H - V‖) • (H - V) := by
  have hn := normpos h
  have hn2 : ‖H - V‖ ^ 2 ≠ 0 := by positivity
  unfold Blind.Foot Ha.absc
  rw [memLine]
  constructor
  · rintro ⟨⟨r, rfl⟩, hi⟩
    have e : X - (V + r • (H - V)) = (X - V) - r • (H - V) := by abel
    rw [e, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hi
    have : inner ℝ (X - V) (H - V) = r * ‖H - V‖ ^ 2 := by linarith
    rw [this]
    congr 2
    field_simp
  · intro hD
    refine ⟨⟨_, hD⟩, ?_⟩
    rw [hD]
    have e : ∀ c : ℝ, X - (V + c • (H - V)) = (X - V) - c • (H - V) := fun c => by abel
    rw [e, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    ring

/-- Distances from the foot `D = V + t • (H - V)`, `t = absc / ‖H - V‖`. -/
lemma foot_dists (V H X : Pt) (h : V ≠ H) :
    dist V (V + (Ha.absc V H X / ‖H - V‖) • (H - V)) = |Ha.absc V H X| ∧
    dist (V + (Ha.absc V H X / ‖H - V‖) • (H - V)) H = |Ha.absc V H X - ‖H - V‖| ∧
    dist (V + (Ha.absc V H X / ‖H - V‖) • (H - V)) X ^ 2 = Ha.ordSq V H X := by
  have hn := normpos h
  have hin : inner ℝ (X - V) (H - V) = Ha.absc V H X * ‖H - V‖ := by rw [Ha.absc]; field_simp
  unfold Ha.ordSq
  generalize Ha.absc V H X = y at hin ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn]
    field_simp
  · rw [dist_eq_norm]
    have e : V + (y / ‖H - V‖) • (H - V) - H = (y / ‖H - V‖ - 1) • (H - V) := by
      rw [sub_smul, one_smul]; abel
    rw [e, norm_smul, Real.norm_eq_abs]
    have : y / ‖H - V‖ - 1 = (y - ‖H - V‖) / ‖H - V‖ := by field_simp
    rw [this, abs_div, abs_of_pos hn]
    field_simp
  · rw [dist_comm, dist_eq_norm]
    have e : X - (V + (y / ‖H - V‖) • (H - V)) = (X - V) - (y / ‖H - V‖) • (H - V) := by abel
    rw [e, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn, hin,
      mul_pow, div_pow, sq_abs]
    field_simp
    ring

lemma foot_lineMap (V H X : Pt) :
    V + (Ha.absc V H X / ‖H - V‖) • (H - V) = AffineMap.lineMap V H (Ha.absc V H X / ‖H - V‖) :=
  (lineMap_eq V H _).symm

lemma ordSq_nonneg (V H X : Pt) (h : V ≠ H) : 0 ≤ Ha.ordSq V H X := by
  rw [← (foot_dists V H X h).2.2]; positivity

lemma div_nonneg' {y n : ℝ} (hn : 0 < n) (h : 0 ≤ y / n) : 0 ≤ y := by
  have := mul_nonneg h hn.le; rwa [div_mul_cancel₀ _ hn.ne'] at this

/-! ## The three conics -/

lemma onEllipse_iff (V H X : Pt) (c : ℝ) (h : V ≠ H) (hc : 0 < c) :
    Blind.OnEllipse V H c X ↔ Ha.absc V H X * (‖H - V‖ - Ha.absc V H X) = c * Ha.ordSq V H X := by
  have hn := normpos h
  obtain ⟨d1, d2, d3⟩ := foot_dists V H X h
  have hO := ordSq_nonneg V H X h
  unfold Blind.OnEllipse
  constructor
  · rintro ⟨D, hF, hW, he⟩
    rw [foot_iff V H X D h] at hF
    subst hF
    rw [foot_lineMap, wbtw_lineMap_iff, or_iff_right h] at hW
    rw [d1, d2, d3] at he
    obtain ⟨h0, h1⟩ := hW
    have hy0 := div_nonneg' hn h0
    have hy1 := (div_le_one hn).mp h1
    rw [abs_of_nonneg hy0, abs_of_nonpos (by linarith)] at he
    linarith
  · intro he
    have hp : 0 ≤ Ha.absc V H X * (‖H - V‖ - Ha.absc V H X) := by rw [he]; positivity
    have hy0 : 0 ≤ Ha.absc V H X := by
      by_contra hy; push_neg at hy; nlinarith
    have hy1 : Ha.absc V H X ≤ ‖H - V‖ := by
      by_contra hy; push_neg at hy; nlinarith
    refine ⟨_, (foot_iff V H X _ h).2 rfl, ?_, ?_⟩
    · rw [foot_lineMap, wbtw_lineMap_iff, or_iff_right h]
      exact ⟨div_nonneg hy0 hn.le, (div_le_one hn).mpr hy1⟩
    · rw [d1, d2, d3, abs_of_nonneg hy0, abs_of_nonpos (by linarith)]
      linarith

lemma onHyperbola_iff (V H X : Pt) (c : ℝ) (h : V ≠ H) (hc : 0 < c) :
    Blind.OnHyperbola V H c X ↔ Ha.absc V H X * (Ha.absc V H X - ‖H - V‖) = c * Ha.ordSq V H X := by
  have hn := normpos h
  obtain ⟨d1, d2, d3⟩ := foot_dists V H X h
  have hO := ordSq_nonneg V H X h
  unfold Blind.OnHyperbola
  constructor
  · rintro ⟨D, hF, hS, he⟩
    rw [foot_iff V H X D h] at hF
    subst hF
    rw [foot_lineMap, sbtw_lineMap_iff] at hS
    rw [d1, d2, d3] at he
    rcases le_or_gt (Ha.absc V H X) 0 with hy | hy
    · rw [abs_of_nonpos hy, abs_of_nonpos (by linarith)] at he; linarith
    · rcases le_or_gt ‖H - V‖ (Ha.absc V H X) with hy' | hy'
      · rw [abs_of_pos hy, abs_of_nonneg (by linarith)] at he; linarith
      · exact absurd ⟨h, div_pos hy hn, (div_lt_one hn).mpr hy'⟩ hS
  · intro he
    have hp : 0 ≤ Ha.absc V H X * (Ha.absc V H X - ‖H - V‖) := by rw [he]; positivity
    refine ⟨_, (foot_iff V H X _ h).2 rfl, ?_, ?_⟩
    · rw [foot_lineMap, sbtw_lineMap_iff]
      rintro ⟨_, h0, h1⟩
      have a : 0 < Ha.absc V H X := by
        have := mul_pos h0 hn; rwa [div_mul_cancel₀ _ hn.ne'] at this
      have b := (div_lt_one hn).mp h1
      nlinarith
    · rw [d1, d2, d3]
      rcases le_or_gt (Ha.absc V H X) 0 with hy | hy
      · rw [abs_of_nonpos hy, abs_of_nonpos (by linarith)]; linarith
      · have hy' : ‖H - V‖ ≤ Ha.absc V H X := by by_contra hc'; push_neg at hc'; nlinarith
        rw [abs_of_pos hy, abs_of_nonneg (by linarith)]; linarith

lemma onParabola_iff (V H X : Pt) (p : ℝ) (h : V ≠ H) (hp : 0 < p) :
    Blind.OnParabola V H p X ↔ X ∈ Ha.Parabola V H p := by
  have hn := normpos h
  obtain ⟨d1, d2, d3⟩ := foot_dists V H X h
  have hO := ordSq_nonneg V H X h
  show _ ↔ Ha.ordSq V H X = p * Ha.absc V H X
  unfold Blind.OnParabola
  constructor
  · rintro ⟨D, hF, hW, he⟩
    rw [foot_iff V H X D h] at hF
    subst hF
    rw [d1, d3] at he
    have hy0 : 0 ≤ Ha.absc V H X := by
      rcases hW with hW | hW
      · rw [foot_lineMap, wbtw_lineMap_iff, or_iff_right h] at hW
        exact div_nonneg' hn hW.1
      · obtain ⟨s, ⟨hs0, _⟩, hs⟩ := hW
        rw [lineMap_eq, add_sub_cancel_left, smul_smul] at hs
        have e : ((s * (Ha.absc V H X / ‖H - V‖)) - 1) • (H - V) = 0 := by
          rw [sub_smul, one_smul]
          have : (s * (Ha.absc V H X / ‖H - V‖)) • (H - V) = H - V := by
            rw [← sub_eq_iff_eq_add'.mpr hs.symm]
          rw [this, sub_self]
        rcases smul_eq_zero.mp e with e | e
        · by_contra hy; push_neg at hy
          have : Ha.absc V H X / ‖H - V‖ < 0 := div_neg_of_neg_of_pos hy hn
          nlinarith
        · exact absurd (sub_eq_zero.mp e) (Ne.symm h)
    rw [abs_of_nonneg hy0] at he; linarith
  · intro he
    have hy0 : 0 ≤ Ha.absc V H X := by
      by_contra hy; push_neg at hy; nlinarith
    refine ⟨_, (foot_iff V H X _ h).2 rfl, ?_, ?_⟩
    · have := wbtw_or_wbtw_smul_vadd_of_nonneg (R := ℝ) V (H - V) (div_nonneg hy0 hn.le) zero_le_one
      simp only [vadd_eq_add, one_smul, sub_add_cancel] at this
      rcases this with a | a
      · left; rwa [add_comm]
      · right; rwa [add_comm]
    · rw [d1, d3, abs_of_nonneg hy0]; linarith

/-! ### Moving the second vertex along the axis -/

lemma absc_pos (V W X : Pt) {κ : ℝ} (hκ : 0 < κ) :
    Ha.absc V (V + κ • (W - V)) X = Ha.absc V W X := by
  rw [Ha.absc_smul V (W - V) X hκ]; rfl

lemma absc_neg (V W X : Pt) {κ : ℝ} (hκ : 0 < κ) :
    Ha.absc V (V - κ • (W - V)) X = -Ha.absc V W X := by
  unfold Ha.absc
  rw [show V - κ • (W - V) - V = -(κ • (W - V)) by abel, inner_neg_right, norm_neg, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg hκ.le]
  field_simp

lemma ordSq_pos (V W X : Pt) {κ : ℝ} (hκ : 0 < κ) :
    Ha.ordSq V (V + κ • (W - V)) X = Ha.ordSq V W X := by
  unfold Ha.ordSq; rw [absc_pos V W X hκ]

lemma ordSq_neg (V W X : Pt) {κ : ℝ} (hκ : 0 < κ) :
    Ha.ordSq V (V - κ • (W - V)) X = Ha.ordSq V W X := by
  unfold Ha.ordSq; rw [absc_neg V W X hκ, neg_sq]

lemma norm_move (V W : Pt) (h : V ≠ W) {d : ℝ} (hd : 0 < d) :
    ‖V + (d / ‖W - V‖) • (W - V) - V‖ = d ∧ ‖V - (d / ‖W - V‖) • (W - V) - V‖ = d := by
  have hn := normpos h
  constructor
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  · rw [show V - (d / ‖W - V‖) • (W - V) - V = -((d / ‖W - V‖) • (W - V)) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)]; field_simp

lemma ne_of_norm {V H : Pt} {d : ℝ} (h : ‖H - V‖ = d) (hd : 0 < d) : V ≠ H := by
  rintro rfl; simp at h; linarith

/-- Main ellipse to blind ellipse. -/
lemma ell_fwd (V W X : Pt) (d p : ℝ) (h : V ≠ W) (hd : 0 < d) (hp : 0 < p) :
    X ∈ Ha.Ellipse V W d p ↔ Blind.OnEllipse V (V + (d / ‖W - V‖) • (W - V)) (d / p) X := by
  have hn := normpos h
  have hκ : 0 < d / ‖W - V‖ := by positivity
  have hN := (norm_move V W h hd).1
  rw [onEllipse_iff _ _ _ _ (ne_of_norm hN hd) (by positivity), hN, absc_pos V W X hκ, ordSq_pos V W X hκ]
  show Ha.ordSq V W X = p * Ha.absc V W X - p / d * Ha.absc V W X ^ 2 ↔ _
  constructor
  · intro e; rw [e]; field_simp; try ring
  · intro e; field_simp at e ⊢; linarith

lemma ell_bwd (Θ H X : Pt) (c : ℝ) (h : Θ ≠ H) (hc : 0 < c) :
    Blind.OnEllipse Θ H c X ↔ X ∈ Ha.Ellipse Θ H ‖H - Θ‖ (‖H - Θ‖ / c) := by
  have hn := normpos h
  rw [onEllipse_iff _ _ _ _ h hc]
  show _ ↔ Ha.ordSq Θ H X = _ * Ha.absc Θ H X - _ / _ * Ha.absc Θ H X ^ 2
  constructor
  · intro e; field_simp; linarith
  · intro e; rw [e]; field_simp; try ring

lemma hyp_fwd (V W X : Pt) (d p : ℝ) (h : V ≠ W) (hd : 0 < d) (hp : 0 < p) :
    X ∈ Ha.Hyperbola V W d p ↔ Blind.OnHyperbola V (V - (d / ‖W - V‖) • (W - V)) (d / p) X := by
  have hn := normpos h
  have hκ : 0 < d / ‖W - V‖ := by positivity
  have hN := (norm_move V W h hd).2
  rw [onHyperbola_iff _ _ _ _ (ne_of_norm hN hd) (by positivity), hN, absc_neg V W X hκ, ordSq_neg V W X hκ]
  show Ha.ordSq V W X = p * Ha.absc V W X + p / d * Ha.absc V W X ^ 2 ↔ _
  constructor
  · intro e; rw [e]; field_simp; try ring
  · intro e; field_simp at e ⊢; linarith

lemma hyp_bwd (Θ H X : Pt) (c : ℝ) (h : Θ ≠ H) (hc : 0 < c) :
    Blind.OnHyperbola Θ H c X ↔ X ∈ Ha.Hyperbola Θ (Θ - (1 : ℝ) • (H - Θ)) ‖H - Θ‖ (‖H - Θ‖ / c) := by
  have hn := normpos h
  rw [onHyperbola_iff _ _ _ _ h hc]
  show _ ↔ Ha.ordSq Θ (Θ - (1 : ℝ) • (H - Θ)) X = _ * Ha.absc Θ (Θ - (1 : ℝ) • (H - Θ)) X + _ / _ *
    Ha.absc Θ (Θ - (1 : ℝ) • (H - Θ)) X ^ 2
  rw [absc_neg Θ H X one_pos, ordSq_neg Θ H X one_pos]
  constructor
  · intro e; field_simp; linarith
  · intro e; field_simp at e; linarith

lemma ne_back (Θ H : Pt) (h : Θ ≠ H) : Θ ≠ Θ - (1 : ℝ) • (H - Θ) := by
  intro e
  have : H - Θ = 0 := by
    have := congrArg (fun P => Θ - P) e; simp at this; exact this.symm ▸ by simp
  exact h (sub_eq_zero.mp this).symm

/-! ### Hypotheses on the ordinate -/

lemma ord_hyp (A B Γ Δ : Pt) (h : A ≠ B) :
    ((∃ s : ℝ, Δ = A + s • (B - A)) ∧ Γ ≠ Δ ∧ inner ℝ (Γ - Δ) (B - A) = 0) ↔
      (Γ ∉ line[ℝ, A, B] ∧ Blind.Foot A B Γ Δ) := by
  have hn := normpos h
  unfold Blind.Foot
  rw [memLine, memLine]
  constructor
  · rintro ⟨⟨s, hs⟩, hne, hi⟩
    refine ⟨?_, ⟨s, hs⟩, hi⟩
    rintro ⟨r, hr⟩
    apply hne
    rw [hr, hs] at hi ⊢
    have e : A + r • (B - A) - (A + s • (B - A)) = (r - s) • (B - A) := by rw [sub_smul]; abel
    rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq] at hi
    have : r - s = 0 := by
      rcases mul_eq_zero.mp hi with a | a
      · exact a
      · exact absurd a (by positivity)
    rw [sub_eq_zero.mp this]
  · rintro ⟨hΓ, ⟨s, hs⟩, hi⟩
    refine ⟨⟨s, hs⟩, ?_, hi⟩
    rintro rfl
    exact hΓ ⟨s, hs⟩

/-! ## Equivalences -/

theorem c34_equiv : c34 ↔ Blind.c34 := Iff.rfl

theorem c19_equiv : c19 ↔ Blind.c19 := by
  have h : ∀ n, Ha.stick n = 1 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [Ha.stick]
    | succ n ih => simp only [Ha.stick, ih]; ring
  unfold c19 Blind.c19
  simp only [h]

theorem c28_equiv : c28 ↔ Blind.c28 := by
  unfold c28 Blind.c28
  constructor
  · intro h O A B O' A' B' hOA hOA' h0 hπ hang hd hlt
    have k : ∀ P : Pt, P + (O - O') - O = P - O' := fun P => by abel
    have hang' : ∠ A' O' B' = ∠ (A' + (O - O')) O (B' + (O - O')) := by
      simp only [EuclideanGeometry.angle, vsub_eq_sub, k]
    have hd' : ∀ P : Pt, dist O (P + (O - O')) = dist O' P := fun P => by
      rw [dist_comm, dist_eq_norm, k, ← dist_eq_norm, dist_comm]
    have := h O A B (A' + (O - O')) (B' + (O - O')) (hang.trans hang') h0 hπ hd hOA
      (by rw [hd', hd', hOA']) (by rw [hd']; exact hlt)
    rwa [dist_add_right] at this
  · intro h O A B A' B' hang h0 hπ hd hOA hOA' hlt
    exact h O A B O A' B' hOA hOA' h0 hπ hang hd hlt

/-- Three points are affinely independent iff the two sides from the first are linearly independent. -/
lemma affInd_iff (A e₁ e₂ : Pt) :
    AffineIndependent ℝ ![A, A + e₁, A + e₂] ↔ ∀ a b : ℝ, a • e₁ + b • e₂ = 0 → a = 0 ∧ b = 0 := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := A) (by simp)]
  constructor
  · intro hn a b hab
    by_contra hc
    apply hn
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hc ⟨ha, hb⟩
      subst ha
      have e2 : e₂ = 0 := by
        rw [zero_smul, zero_add] at hab; exact (smul_eq_zero.mp hab).resolve_left hb
      refine ⟨e₁, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [add_comm]⟩
      · exact ⟨0, by simp [e2]⟩
    · refine ⟨e₂, ?_⟩
      have e1 : e₁ = (-b / a) • e₂ := by
        have : a • e₁ = -(b • e₂) := eq_neg_of_add_eq_zero_left hab
        calc e₁ = a⁻¹ • (a • e₁) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          _ = (-b / a) • e₂ := by rw [this, smul_neg, smul_smul, ← neg_smul]; congr 1; ring
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨-b / a, by rw [e1, vadd_eq_add, add_comm]⟩
      · exact ⟨1, by simp [add_comm]⟩
  · rintro hi ⟨v, hv⟩
    obtain ⟨r₁, h₁⟩ := hv (A + e₁) (by simp)
    obtain ⟨r₂, h₂⟩ := hv (A + e₂) (by simp)
    rw [vadd_eq_add, add_comm] at h₁ h₂
    have h₁' : e₁ = r₁ • v := add_right_cancel h₁
    have h₂' : e₂ = r₂ • v := add_right_cancel h₂
    have := hi r₂ (-r₁) (by rw [h₁', h₂', smul_smul, smul_smul, neg_mul, neg_smul, mul_comm]; simp)
    obtain ⟨hr₂, hr₁⟩ := this
    have hr₁' : r₁ = 0 := by linarith
    have := hi 1 0 (by rw [h₁', hr₁']; simp)
    exact one_ne_zero this.1

lemma line_iff (P : ℝ → Pt) (t₀ t₁ : ℝ) (h01 : t₀ ≤ t₁) :
    (∃ Q₁ Q₂ : Pt, Q₁ ≠ Q₂ ∧ ∀ t ∈ Set.Icc t₀ t₁, P t ∈ line[ℝ, Q₁, Q₂]) ↔
      (∃ w : Pt, w ≠ 0 ∧ ∀ t ∈ Set.Icc t₀ t₁, ∃ c : ℝ, P t - P t₀ = c • w) := by
  constructor
  · rintro ⟨Q₁, Q₂, hQ, hall⟩
    refine ⟨Q₂ - Q₁, sub_ne_zero.mpr (Ne.symm hQ), fun t ht => ?_⟩
    obtain ⟨r, hr⟩ := (memLine _ _ _).1 (hall t ht)
    obtain ⟨r₀, hr₀⟩ := (memLine _ _ _).1 (hall t₀ ⟨le_rfl, h01⟩)
    exact ⟨r - r₀, by rw [hr, hr₀, sub_smul]; abel⟩
  · rintro ⟨w, hw, hall⟩
    refine ⟨P t₀, P t₀ + w, by simpa using hw, fun t ht => ?_⟩
    obtain ⟨c, hc⟩ := hall t ht
    rw [memLine]
    exact ⟨c, by rw [add_sub_cancel_left, ← hc]; abel⟩

theorem c25_equiv : c25 ↔ Blind.c25 := by
  unfold c25 Blind.c25
  constructor
  · intro h A B C hABC a c hno t₁ t₂ hlt hline
    have hB : B = A + (B - A) := by abel
    have hC : C = A + (C - A) := by abel
    rw [hB, hC, affInd_iff] at hABC
    refine h A (B - A) (C - A) a c hABC ?_ t₁ t₂ hlt ?_
    · rintro s₀ s₁ hs ⟨α, β, hαβ, hall⟩
      exact hno s₀ s₁ hs ⟨β, α, hαβ.symm, hall⟩
    · have := (line_iff (fun t => A + a t • (B - A) + c t • (C - A)) t₁ t₂ hlt.le).1 hline
      simpa using this
  · intro h A e₁ e₂ x y hind hno t₀ t₁ hlt hw
    rw [← affInd_iff] at hind
    refine h A (A + e₁) (A + e₂) hind x y ?_ t₀ t₁ hlt ?_
    · rintro s₀ s₁ hs ⟨α, β, hαβ, hall⟩
      exact hno s₀ s₁ hs ⟨β, α, hαβ.symm, hall⟩
    · have := (line_iff (fun t => A + x t • e₁ + y t • e₂) t₀ t₁ hlt.le).2 hw
      simpa only [add_sub_cancel_left] using this

theorem c26_equiv : c26 ↔ Blind.c26 := by
  unfold c26 Blind.c26
  -- the two facts about one circle: the foot `F` of the half-chord `PF` lies at `√(r² - h²)` from the centre
  have circ : ∀ (O E F P : Pt) (r : ℝ), 0 < r → dist E O = r → dist P O = r → Wbtw ℝ E F O →
      inner ℝ (P - F) (O - E) = 0 →
      dist P F ≤ r ∧ dist E F = r - √(r ^ 2 - dist P F ^ 2) := by
    intro O E F P r hr hE hP hW hi
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hW
    rw [lineMap_eq] at hs
    have hOF : O - F = (1 - s) • (O - E) := by rw [← hs, sub_smul, one_smul]; abel
    have hi' : inner ℝ (P - F) (O - F) = 0 := by rw [hOF, real_inner_smul_right, hi, mul_zero]
    have pyth : dist P O ^ 2 = dist P F ^ 2 + dist F O ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
        show P - O = (P - F) - (O - F) by abel, norm_sub_sq_real, hi', ← norm_neg (F - O), neg_sub]
      ring
    have hEF : dist E F + dist F O = dist E O := (Wbtw.dist_add_dist ⟨s, ⟨hs0, hs1⟩, by rw [lineMap_eq]; exact hs⟩)
    have hFO : dist F O = √(r ^ 2 - dist P F ^ 2) := by
      rw [← hP, pyth, add_sub_cancel_left, Real.sqrt_sq dist_nonneg]
    have : dist P F ^ 2 ≤ r ^ 2 := by rw [← hP, pyth]; nlinarith [dist_nonneg (x := F) (y := O)]
    refine ⟨by nlinarith [dist_nonneg (x := P) (y := F)], by rw [← hFO]; linarith⟩
  constructor
  · intro h O₁ O₂ E₁ E₂ F₁ F₂ P₁ P₂ r₁ r₂ h1 h12 hE₁ hP₁ hE₂ hP₂ hW₁ hW₂ hi₁ hi₂ hne hPF
    obtain ⟨hle₁, hd₁⟩ := circ O₁ E₁ F₁ P₁ r₁ h1 hE₁ hP₁ hW₁ hi₁
    obtain ⟨_, hd₂⟩ := circ O₂ E₂ F₂ P₂ r₂ (by linarith) hE₂ hP₂ hW₂ hi₂
    rw [hd₁, hd₂, ← hPF]
    exact h r₁ r₂ (dist P₁ F₁) (dist_pos.mpr hne) hle₁ h12
  · intro h r₁ r₂ k hk hk1 h12
    -- the configuration: centre at the origin, diameter on the first axis
    have conf : ∀ r : ℝ, k ≤ r → ∃ E F P : Pt, dist E (Hb.pt 0 0) = r ∧ dist P (Hb.pt 0 0) = r ∧
        Wbtw ℝ E F (Hb.pt 0 0) ∧ inner ℝ (P - F) (Hb.pt 0 0 - E) = 0 ∧ dist P F = k ∧
        dist E F = r - √(r ^ 2 - k ^ 2) := by
      intro r hr
      have hr0 : 0 < r := by linarith
      set a := √(r ^ 2 - k ^ 2) with ha
      have ha2 : a ^ 2 = r ^ 2 - k ^ 2 := Real.sq_sqrt (by nlinarith)
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have har : a ≤ r := by nlinarith
      refine ⟨Hb.pt (-r) 0, Hb.pt (-a) 0, Hb.pt (-a) k, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Hb.dist_pt]; simp [Real.sqrt_sq_eq_abs, abs_of_pos hr0]
      · rw [Hb.dist_pt, show (-a - 0) ^ 2 + (k - 0) ^ 2 = r ^ 2 by nlinarith, Real.sqrt_sq hr0.le]
      · refine ⟨(r - a) / r, ⟨div_nonneg (by linarith) hr0.le, (div_le_one hr0).mpr (by linarith)⟩, ?_⟩
        rw [lineMap_eq]
        ext i; fin_cases i <;> simp [Hb.pt] <;> field_simp <;> ring
      · rw [Ha.inner2]; simp [Hb.pt]
      · rw [Hb.dist_pt]; simp [Real.sqrt_sq_eq_abs, abs_of_pos hk]
      · rw [Hb.dist_pt]; simp [Real.sqrt_sq_eq_abs]; rw [abs_of_nonpos (by linarith)]; ring
    obtain ⟨E₁, F₁, P₁, a1, a2, a3, a4, a5, a6⟩ := conf r₁ hk1
    obtain ⟨E₂, F₂, P₂, b1, b2, b3, b4, b5, b6⟩ := conf r₂ (by linarith)
    have := h _ _ E₁ E₂ F₁ F₂ P₁ P₂ r₁ r₂ (by linarith) h12 a1 a2 b1 b2 a3 b3 a4 b4
      (by intro e; rw [e, dist_self] at a5; linarith) (by rw [a5, b5])
    rwa [a6, b6] at this

theorem c17_equiv : c17 ↔ Blind.c17 := by
  unfold c17 Blind.c17
  constructor
  · intro h A B hAB k hk
    obtain ⟨hE, hH⟩ := h A B hAB
    constructor
    · intro hk1
      obtain ⟨V, W, d, p, hVW, hd, hp, hall⟩ := hE k hk hk1
      refine ⟨V, V + (d / ‖W - V‖) • (W - V), d / p, ne_of_norm (norm_move V W hVW hd).1 hd, by positivity, ?_⟩
      intro Γ Δ hΓ hF heq
      obtain ⟨hs, hne, hi⟩ := (ord_hyp A B Γ Δ hAB).2 ⟨hΓ, hF⟩
      exact (ell_fwd V W Γ d p hVW hd hp).1 (hall Γ Δ hs hne hi heq)
    · intro hk1
      obtain ⟨V, W, d, p, hVW, hd, hp, hall⟩ := hH k hk1
      refine ⟨V, V - (d / ‖W - V‖) • (W - V), d / p, ne_of_norm (norm_move V W hVW hd).2 hd, by positivity, ?_⟩
      intro Γ Δ hΓ hF heq
      obtain ⟨hs, hne, hi⟩ := (ord_hyp A B Γ Δ hAB).2 ⟨hΓ, hF⟩
      exact (hyp_fwd V W Γ d p hVW hd hp).1 (hall Γ Δ hs hne hi heq)
  · intro h A B hAB
    constructor
    · intro k hk hk1
      obtain ⟨Θ, H, c, hΘH, hc, hall⟩ := (h A B hAB k hk).1 hk1
      have hn := normpos hΘH
      refine ⟨Θ, H, ‖H - Θ‖, ‖H - Θ‖ / c, hΘH, hn, by positivity, ?_⟩
      intro Γ Δ hs hne hi heq
      obtain ⟨hΓ, hF⟩ := (ord_hyp A B Γ Δ hAB).1 ⟨hs, hne, hi⟩
      exact (ell_bwd Θ H Γ c hΘH hc).1 (hall Γ Δ hΓ hF heq)
    · intro k hk1
      obtain ⟨Θ, H, c, hΘH, hc, hall⟩ := (h A B hAB k (by linarith)).2 hk1
      have hn := normpos hΘH
      refine ⟨Θ, Θ - (1 : ℝ) • (H - Θ), ‖H - Θ‖, ‖H - Θ‖ / c, ne_back Θ H hΘH, hn, by positivity, ?_⟩
      intro Γ Δ hs hne hi heq
      obtain ⟨hΓ, hF⟩ := (ord_hyp A B Γ Δ hAB).1 ⟨hs, hne, hi⟩
      exact (hyp_bwd Θ H Γ c hΘH hc).1 (hall Γ Δ hΓ hF heq)

theorem c18_equiv : c18 ↔ Blind.c18 := by
  unfold c18 Blind.c18
  have hΓ : ∀ A B Γ : Pt, (∀ s : ℝ, Γ ≠ A + s • (B - A)) ↔ Γ ∉ line[ℝ, A, B] := by
    intro A B Γ; rw [memLine]; push_neg; rfl
  have hF : ∀ A B Δ E : Pt, ((∃ r : ℝ, E = A + r • (B - A)) ∧ inner ℝ (Δ - E) (B - A) = 0) ↔
      Blind.Foot A B Δ E := by
    intro A B Δ E; unfold Blind.Foot; rw [memLine]
  constructor
  · intro h A B Γ hAB hG k hk
    obtain ⟨hP, hE, hH⟩ := h A B Γ k hAB ((hΓ A B Γ).2 hG) hk
    refine ⟨fun hk1 => ?_, fun hk1 => ?_, fun hk1 => ?_⟩
    · obtain ⟨V, W, p, hVW, hp, hall⟩ := hP hk1
      refine ⟨V, W, p, hVW, hp, fun Δ E hfo heq => ?_⟩
      obtain ⟨a, b⟩ := (hF A B Δ E).2 hfo
      exact (onParabola_iff V W Δ p hVW hp).2 (hall Δ E a b heq)
    · obtain ⟨V, W, d, p, hVW, hd, hp, hall⟩ := hE hk1
      refine ⟨V, V + (d / ‖W - V‖) • (W - V), d / p, ne_of_norm (norm_move V W hVW hd).1 hd, by positivity,
        fun Δ E hfo heq => ?_⟩
      obtain ⟨a, b⟩ := (hF A B Δ E).2 hfo
      exact (ell_fwd V W Δ d p hVW hd hp).1 (hall Δ E a b heq)
    · obtain ⟨V, W, d, p, hVW, hd, hp, hall⟩ := hH hk1
      refine ⟨V, V - (d / ‖W - V‖) • (W - V), d / p, ne_of_norm (norm_move V W hVW hd).2 hd, by positivity,
        fun Δ E hfo heq => ?_⟩
      obtain ⟨a, b⟩ := (hF A B Δ E).2 hfo
      exact (hyp_fwd V W Δ d p hVW hd hp).1 (hall Δ E a b heq)
  · intro h A B Γ e hAB hG he
    obtain ⟨hP, hE, hH⟩ := h A B Γ hAB ((hΓ A B Γ).1 hG) e he
    refine ⟨fun hk1 => ?_, fun hk1 => ?_, fun hk1 => ?_⟩
    · obtain ⟨V, W, p, hVW, hp, hall⟩ := hP hk1
      exact ⟨V, W, p, hVW, hp, fun Δ E a b heq =>
        (onParabola_iff V W Δ p hVW hp).1 (hall Δ E ((hF A B Δ E).1 ⟨a, b⟩) heq)⟩
    · obtain ⟨Θ, H, c, hΘH, hc, hall⟩ := hE hk1
      exact ⟨Θ, H, ‖H - Θ‖, ‖H - Θ‖ / c, hΘH, normpos hΘH, div_pos (normpos hΘH) hc, fun Δ E a b heq =>
        (ell_bwd Θ H Δ c hΘH hc).1 (hall Δ E ((hF A B Δ E).1 ⟨a, b⟩) heq)⟩
    · obtain ⟨Θ, H, c, hΘH, hc, hall⟩ := hH hk1
      exact ⟨Θ, Θ - (1 : ℝ) • (H - Θ), ‖H - Θ‖, ‖H - Θ‖ / c, ne_back Θ H hΘH, normpos hΘH,
        div_pos (normpos hΘH) hc, fun Δ E a b heq =>
        (hyp_bwd Θ H Δ c hΘH hc).1 (hall Δ E ((hF A B Δ E).1 ⟨a, b⟩) heq)⟩

/-! ## Settled mismatches -/

theorem c14_equiv : c14 ↔ Blind.c14 := Iff.rfl

theorem c23_equiv : c23 ↔ Blind.c23 := Iff.rfl

theorem c37_equiv : c37 ↔ Blind.c37 := Iff.rfl

theorem c45_equiv : c45 ↔ Blind.c45 := Iff.rfl

theorem c46_equiv : c46 ↔ Blind.c46 := Iff.rfl

theorem c47_equiv : c47 ↔ Blind.c47 := Iff.rfl

theorem c48_equiv : c48 ↔ Blind.c48 := Iff.rfl

theorem c49_equiv : c49 ↔ Blind.c49 := Iff.rfl

theorem c16_equiv : c16 ↔ Blind.c16 := by
  unfold c16 Blind.c16
  have hm : ∀ A B : Pt, midpoint ℝ A B = (1 / 2 : ℝ) • (A + B) := fun A B => by
    rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]
  have hne : ∀ A B : Pt, A ≠ B → (1 / 2 : ℝ) • (A + B) ≠ B := fun A B h e => by
    apply h
    have : A = (2 : ℝ) • ((1 / 2 : ℝ) • (A + B)) - B := by rw [smul_smul]; norm_num
    rw [this, e, two_smul, add_sub_cancel_right]
  have hG : ∀ A B Γ Δ : Pt, A ≠ B → Δ ∈ line[ℝ, A, B] → inner ℝ (Γ - Δ) (B - A) = 0 →
      (Γ ∉ line[ℝ, A, B] ↔ Γ ≠ Δ) := by
    intro A B Γ Δ hAB hΔ hi
    constructor
    · intro h e; exact h (e ▸ hΔ)
    · intro h hl; apply h
      obtain ⟨r, hr⟩ := (memLine _ _ _).1 hl
      obtain ⟨s, hs⟩ := (memLine _ _ _).1 hΔ
      rw [hr, hs, show A + r • (B - A) - (A + s • (B - A)) = (r - s) • (B - A) by module,
        real_inner_smul_left, real_inner_self_eq_norm_sq] at hi
      have hn := normpos hAB
      have h0 : r - s = 0 := by
        rcases mul_eq_zero.1 hi with h | h
        · exact h
        · exact absurd h (by positivity)
      rw [hr, hs, sub_eq_zero.1 h0]
  have hp : ∀ A B : Pt, A ≠ B → (0 : ℝ) < 2 * dist A B := fun A B h => by
    have := dist_pos.2 h; linarith
  constructor
  · intro h A B Γ Δ hAB hΓ ⟨hΔ, hi⟩
    have hΓΔ := (hG A B Γ Δ hAB hΔ hi).1 hΓ
    obtain ⟨h1, h2⟩ := h A B Γ Δ hAB ((memLine _ _ _).1 hΔ) hΓΔ hi
    rw [hm]
    exact ⟨fun e => (onParabola_iff _ _ _ _ (hne A B hAB) (hp A B hAB)).2 (h1 e), h2⟩
  · intro h A B Γ Δ hAB hs hΓΔ hi
    have hΔ : Δ ∈ line[ℝ, A, B] := (memLine _ _ _).2 hs
    obtain ⟨h1, h2⟩ := h A B Γ Δ hAB ((hG A B Γ Δ hAB hΔ hi).2 hΓΔ) ⟨hΔ, hi⟩
    rw [hm] at h1 h2
    exact ⟨fun e => (onParabola_iff _ _ _ _ (hne A B hAB) (hp A B hAB)).1 (h1 e), h2⟩

/-- Three points are affinely independent iff they are distinct in the two named pairs and the third does not
lie on the line of the first two (stated by vectors). -/
lemma affInd_iff3 (A B C : Pt) :
    AffineIndependent ℝ ![A, B, C] ↔ (A ≠ B ∧ A ≠ C ∧ ∀ s : ℝ, C - A ≠ s • (B - A)) := by
  have hB : B = A + (B - A) := by abel
  have hC : C = A + (C - A) := by abel
  conv_lhs => rw [hB, hC]
  rw [affInd_iff]
  constructor
  · intro hi
    refine ⟨fun e => ?_, fun e => ?_, fun s e => ?_⟩
    · have := hi 1 0 (by rw [← e, sub_self]; simp)
      exact one_ne_zero this.1
    · have := hi 0 1 (by rw [← e, sub_self]; simp)
      exact one_ne_zero this.2
    · have := hi s (-1) (by rw [e]; simp)
      norm_num at this
  · rintro ⟨h1, h2, h3⟩ a b hab
    by_cases hb : b = 0
    · subst hb
      rw [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.1 hab).resolve_right (sub_ne_zero.2 h1.symm), rfl⟩
    · exfalso
      apply h3 (-a / b)
      have : b • (C - A) = -(a • (B - A)) := eq_neg_of_add_eq_zero_right hab
      calc C - A = b⁻¹ • (b • (C - A)) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = (-a / b) • (B - A) := by rw [this, smul_neg, smul_smul, ← neg_smul]; congr 1; ring

theorem c24_equiv : c24 ↔ Blind.c24 := by
  unfold c24 Blind.c24
  have hline : ∀ A B C X : Pt, X ∈ line[ℝ, A, B + C - A] ↔ ∃ c : ℝ, X = A + c • ((B - A) + (C - A)) := by
    intro A B C X
    rw [memLine, show B + C - A - A = (B - A) + (C - A) by abel]
  constructor
  · intro h A B C hind a c
    obtain ⟨h1, h2, h3⟩ := (affInd_iff3 A B C).1 hind
    obtain ⟨f1, f2⟩ := h A B C a c h1 h2 h3
    exact ⟨fun hr t => (hline _ _ _ _).2 (f1 hr t), fun hl => f2 fun t => (hline _ _ _ _).1 (hl t)⟩
  · intro h A B C a c h1 h2 h3
    obtain ⟨f1, f2⟩ := h A B C ((affInd_iff3 A B C).2 ⟨h1, h2, h3⟩) a c
    exact ⟨fun hr t => (hline _ _ _ _).1 (f1 hr t), fun hl => f2 fun t => (hline _ _ _ _).2 (hl t)⟩

end OldestOpen.Fidelity.r3u06
