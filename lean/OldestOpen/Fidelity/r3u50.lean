import OldestOpen.Listed.r3u50a
import OldestOpen.Listed.r3u50b
import OldestOpen.Fidelity.r3u50Blind

/-!
# Unit r3u50: equivalence of the main and the blind statements

For each entry with a statement on both sides that says the same thing and whose encodings are close enough,
`<name>_equiv : OldestOpen.Listed.r3u50.<name> ↔ OldestOpen.Listed.r3u50.Blind.<name>`. Each proof rewrites one
statement into the other; none uses the truth or falsity of either side. The entries without an equivalence are
listed, with the reason, in `work/list/lean-out/r3u50-fidelity.json`.
-/

namespace OldestOpen.Listed.r3u50.Fidelity

open EuclideanGeometry OldestOpen.Euclid Real MeasureTheory

theorem c01_equiv : OldestOpen.Listed.r3u50.c01 ↔ OldestOpen.Listed.r3u50.Blind.c01 := Iff.rfl

theorem c02_equiv : OldestOpen.Listed.r3u50.c02 ↔ OldestOpen.Listed.r3u50.Blind.c02 :=
  ⟨fun h r a b h1 h2 h3 h4 => h r b a h1 h2 h3 h4, fun h r a b h1 h2 h3 h4 => h r b a h1 h2 h3 h4⟩

theorem c03_equiv : OldestOpen.Listed.r3u50.c03 ↔ OldestOpen.Listed.r3u50.Blind.c03 := Iff.rfl

private lemma area_cb (O : Pt) (r : ℝ) : area (Metric.closedBall O r) = area (Metric.ball O r) := by
  unfold area; rw [Measure.addHaar_closedBall_eq_addHaar_ball]

theorem c04_equiv : OldestOpen.Listed.r3u50.c04 ↔ OldestOpen.Listed.r3u50.Blind.c04 := by
  constructor
  · intro h c d hd
    have := h c (d / 2) (by linarith)
    rw [area_cb] at this
    rw [this]; ring
  · intro h O r hr
    have := h O (2 * r) (by linarith)
    rw [show 2 * r / 2 = r by ring] at this
    rw [area_cb, this]

theorem c06_equiv : OldestOpen.Listed.r3u50.c06 ↔ OldestOpen.Listed.r3u50.Blind.c06 := by
  constructor
  · rintro h w t b hh ht hb hh' ⟨m, k, hw⟩ h0 h1 y
    rw [hw] at h0 h1
    have e := h b t hh m hb ht hh' (by linarith)
    rw [hw, hw, e]; ring
  · intro H base top h k hb ht hh e
    have hx := H (fun y => k * y + top) top base h ht hb hh ⟨k, top, fun y => rfl⟩ (by simp)
      (by show k * h + top = base; linarith) 0
    rw [← hx]
    show k = (k * (0 + 1) + top) - (k * 0 + top)
    ring

theorem c08_equiv : OldestOpen.Listed.r3u50.c08 ↔ OldestOpen.Listed.r3u50.Blind.c08 := by
  constructor
  · intro h d δ _ _ hr; exact h d δ hr
  · intro H D δ hr n hn
    have hx := H (fun k : ℕ => D k + (|D 1| + 1) + (k : ℝ) * (|δ| + 1)) (δ + (|δ| + 1))
      (by have := neg_abs_le δ; linarith)
      (by show 0 < D 1 + (|D 1| + 1) + ((1 : ℕ) : ℝ) * (|δ| + 1)
          push_cast; have := neg_abs_le (D 1); have := abs_nonneg δ; linarith)
      (by intro k hk
          show D (k + 1) + (|D 1| + 1) + ((k + 1 : ℕ) : ℝ) * (|δ| + 1) =
            D k + (|D 1| + 1) + (k : ℝ) * (|δ| + 1) + (δ + (|δ| + 1))
          rw [hr k hk]; push_cast; ring) n hn
    push_cast at hx
    linear_combination hx

private lemma lenY_eq (y : ℝ) :
    Ha.lenY y 3 128 (27 / 2) = y + 3 * Blind.krosa + 128 * Blind.dhanus + (27 / 2) * Blind.angula := by
  unfold Ha.lenY Blind.krosa Blind.dhanus Blind.angula; ring

private lemma angula_eq : Ha.angula = Blind.angula := by unfold Ha.angula Blind.angula; rfl

theorem c11_equiv : OldestOpen.Listed.r3u50.c11 ↔ OldestOpen.Listed.r3u50.Blind.c11 := by
  unfold c11 Blind.c11 Blind.littleMore; rw [lenY_eq, angula_eq]

theorem c13_equiv : OldestOpen.Listed.r3u50.c13 ↔ OldestOpen.Listed.r3u50.Blind.c13 := Iff.rfl

theorem c14_equiv : OldestOpen.Listed.r3u50.c14 ↔ OldestOpen.Listed.r3u50.Blind.c14 :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨d, a, b, c⟩, fun ⟨d, a, b, c⟩ => ⟨a, b, c, d⟩⟩

theorem c15_equiv : OldestOpen.Listed.r3u50.c15 ↔ OldestOpen.Listed.r3u50.Blind.c15 := by
  have hS : ∀ n : ℕ, n ∈ [5, 12, 7, 32] ↔ n ∈ ({5, 12, 7, 32} : Finset ℕ) := by intro n; simp
  simp only [c15, Blind.c15, hS]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, d, c⟩, fun ⟨a, b, d, c⟩ => ⟨a, b, c, d⟩⟩

theorem c16_equiv : OldestOpen.Listed.r3u50.c16 ↔ OldestOpen.Listed.r3u50.Blind.c16 := by
  have hS : ∀ n : ℕ, n ∈ [3, 6, 35, 4] ↔ n ∈ ({3, 6, 35, 4} : Finset ℕ) := by intro n; simp
  simp only [c16, Blind.c16, hS]
  exact Iff.rfl

theorem c17_equiv : OldestOpen.Listed.r3u50.c17 ↔ OldestOpen.Listed.r3u50.Blind.c17 := by
  have hS : ∀ n : ℕ, n ∈ [9, 4, 27, 8] ↔ n ∈ ({9, 4, 27, 8} : Finset ℕ) := by intro n; simp
  simp only [c17, Blind.c17, hS]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, d, c⟩, fun ⟨a, b, d, c⟩ => ⟨a, b, c, d⟩⟩

theorem c18_equiv : OldestOpen.Listed.r3u50.c18 ↔ OldestOpen.Listed.r3u50.Blind.c18 := by
  have hS : ∀ n : ℕ, n ∈ [3, 2, 15, 6, 45, 12] ↔ n ∈ ({3, 2, 15, 6, 45, 12} : Finset ℕ) := by
    intro n; simp
  simp only [c18, Blind.c18, hS]
  exact Iff.rfl

theorem c19_equiv : OldestOpen.Listed.r3u50.c19 ↔ OldestOpen.Listed.r3u50.Blind.c19 := by
  have hS : ∀ n : ℕ, n ∈ [20, 40] ↔ n ∈ ({20, 40} : Finset ℕ) := by intro n; simp
  simp only [c19, Blind.c19, hS]
  exact Iff.rfl

theorem c20_equiv : OldestOpen.Listed.r3u50.c20 ↔ OldestOpen.Listed.r3u50.Blind.c20 := by
  unfold c20 Blind.c20 Blind.littleMore; rw [lenY_eq, angula_eq]

theorem c23_equiv : OldestOpen.Listed.r3u50.c23 ↔ OldestOpen.Listed.r3u50.Blind.c23 := by
  constructor
  · intro h d _
    have := h 0 (by norm_num)
    push_cast at this
    linear_combination this
  · intro h k _
    have := h (300 + 100 * (k : ℝ)) (by positivity)
    linear_combination this

theorem c24_equiv : OldestOpen.Listed.r3u50.c24 ↔ OldestOpen.Listed.r3u50.Blind.c24 := by
  constructor
  · intro h n hn
    obtain ⟨hor, e1, e2, e3, e4, e5, e6⟩ := h n hn
    rcases hor with a | a | a | a
    · refine ⟨0, Or.inl ⟨rfl, a⟩, ?_⟩
      rintro k (⟨rfl, _⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩)
      · rfl
      · exact absurd ⟨a, b⟩ e1
      · exact absurd ⟨a, b⟩ e2
      · exact absurd ⟨a, b⟩ e3
    · refine ⟨1, Or.inr (Or.inl ⟨rfl, a⟩), ?_⟩
      rintro k (⟨rfl, b⟩ | ⟨rfl, _⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩)
      · exact absurd ⟨b, a⟩ e1
      · rfl
      · exact absurd ⟨a, b⟩ e4
      · exact absurd ⟨a, b⟩ e5
    · refine ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, a⟩)), ?_⟩
      rintro k (⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, _⟩ | ⟨rfl, b⟩)
      · exact absurd ⟨b, a⟩ e2
      · exact absurd ⟨b, a⟩ e4
      · rfl
      · exact absurd ⟨a, b⟩ e6
    · refine ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, a⟩)), ?_⟩
      rintro k (⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, _⟩)
      · exact absurd ⟨b, a⟩ e3
      · exact absurd ⟨b, a⟩ e5
      · exact absurd ⟨b, a⟩ e6
      · rfl
  · intro h n hn
    obtain ⟨k, hk, hu⟩ := h n hn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hk with ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr a))
    · rintro ⟨a, b⟩
      exact absurd ((hu 0 (Or.inl ⟨rfl, a⟩)).trans (hu 1 (Or.inr (Or.inl ⟨rfl, b⟩))).symm) (by decide)
    · rintro ⟨a, b⟩
      exact absurd ((hu 0 (Or.inl ⟨rfl, a⟩)).trans
        (hu 2 (Or.inr (Or.inr (Or.inl ⟨rfl, b⟩)))).symm) (by decide)
    · rintro ⟨a, b⟩
      exact absurd ((hu 0 (Or.inl ⟨rfl, a⟩)).trans
        (hu 3 (Or.inr (Or.inr (Or.inr ⟨rfl, b⟩)))).symm) (by decide)
    · rintro ⟨a, b⟩
      exact absurd ((hu 1 (Or.inr (Or.inl ⟨rfl, a⟩))).trans
        (hu 2 (Or.inr (Or.inr (Or.inl ⟨rfl, b⟩)))).symm) (by decide)
    · rintro ⟨a, b⟩
      exact absurd ((hu 1 (Or.inr (Or.inl ⟨rfl, a⟩))).trans
        (hu 3 (Or.inr (Or.inr (Or.inr ⟨rfl, b⟩)))).symm) (by decide)
    · rintro ⟨a, b⟩
      exact absurd ((hu 2 (Or.inr (Or.inr (Or.inl ⟨rfl, a⟩)))).trans
        (hu 3 (Or.inr (Or.inr (Or.inr ⟨rfl, b⟩)))).symm) (by decide)

theorem c25_equiv : OldestOpen.Listed.r3u50.c25 ↔ OldestOpen.Listed.r3u50.Blind.c25 := Iff.rfl

private lemma prod_one_add (n : ℕ) : ∏ i ∈ Finset.range n, (1 + i) = Blind.seriesProduct n := by
  unfold Blind.seriesProduct
  exact Finset.prod_congr rfl (fun i _ => Nat.add_comm 1 i)

theorem c26_equiv : OldestOpen.Listed.r3u50.c26 ↔ OldestOpen.Listed.r3u50.Blind.c26 := by
  unfold c26 Blind.c26 Blind.nonSequential; rw [prod_one_add]

theorem c28_equiv : OldestOpen.Listed.r3u50.c28 ↔ OldestOpen.Listed.r3u50.Blind.c28 := by
  unfold c28 Blind.c28 Blind.nonSequential; rw [prod_one_add]

theorem c29_equiv : OldestOpen.Listed.r3u50.c29 ↔ OldestOpen.Listed.r3u50.Blind.c29 := by
  unfold c29 Blind.c29 Blind.nonSequential; rw [prod_one_add]

theorem c33_equiv : OldestOpen.Listed.r3u50.c33 ↔ OldestOpen.Listed.r3u50.Blind.c33 := Iff.rfl

/-! ## Book of Lemmas -/

private lemma dRM (R U : Pt) : dist R (midpoint ℝ R U) = dist R U / 2 := by
  have : ‖(2 : ℝ)‖ = 2 := by norm_num
  rw [dist_left_midpoint (𝕜 := ℝ), this]; ring

theorem c45_equiv : OldestOpen.Listed.r3u50.c45 ↔ OldestOpen.Listed.r3u50.Blind.c45 := by
  constructor
  · intro h R U Q K A X h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact h R U Q K A X h1 (by rw [dRM, ← h2, dist_comm]) h3 h4 h5 h6 h7 h8 h9 h10
  · intro h R U Q K A X h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact h R U Q K A X h1 (by rw [dist_comm, h2, dRM]) h3 h4 h5 h6 h7 h8 h9 h10

private lemma inner_swap (x y z : Pt) : inner ℝ (x - y) z = - inner ℝ (y -ᵥ x) z := by
  rw [vsub_eq_sub, ← inner_neg_left, neg_sub]

theorem c46_equiv : OldestOpen.Listed.r3u50.c46 ↔ OldestOpen.Listed.r3u50.Blind.c46 := by
  constructor
  · intro h R Q H K hai hang hs hp hqk
    have hRQ : R ≠ Q := by simpa using hai.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    have hHQ : H ≠ Q := by simpa using hai.injective.ne (show (2 : Fin 3) ≠ 1 by decide)
    refine h R Q H K hRQ hHQ hang hs.wbtw ?_ hqk
    have := inner_swap K Q (H - R)
    rw [hp] at this
    show inner ℝ (Q -ᵥ K) (H - R) = 0
    linarith
  · intro h R Q H K hRQ hHQ hang hw hp hqk
    have hai : AffineIndependent ℝ ![R, Q, H] := by
      rw [affineIndependent_iff_not_collinear_set]
      intro hc
      rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi] at hc
      rcases hc with e | e | e | e
      · exact hRQ e
      · exact hHQ e
      · rw [hang] at e; linarith [Real.pi_pos]
      · rw [hang] at e; linarith [Real.pi_pos]
    have hKR : K ≠ R := by
      intro e; rw [e, dist_self] at hqk; exact hRQ (dist_eq_zero.1 hqk).symm
    have hKH : K ≠ H := by
      intro e
      rw [e] at hp
      have ha : inner ℝ (R -ᵥ Q) (H -ᵥ Q) = 0 :=
        (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hang
      rw [Hb.inner_c] at ha hp
      simp only [vsub_eq_sub, PiLp.sub_apply] at ha hp
      have := Hb.dsq_pos hHQ
      nlinarith [ha, hp]
    refine h R Q H K hai hang ⟨hw, hKR, hKH⟩ ?_ hqk
    rw [inner_swap]; simp only [vsub_eq_sub] at hp ⊢; rw [hp, neg_zero]

/-- On a semicircle over `RU`, the foot `K` of a perpendicular strictly inside `RU` is not the point `Q`. -/
private lemma QneK {R K U Q : Pt} (hK : Sbtw ℝ R K U) (hQ : dist Q (midpoint ℝ R U) = dist R (midpoint ℝ R U)) :
    Q ≠ K := by
  obtain ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hKR, hKU⟩ := hK
  have t0 : t ≠ 0 := by rintro rfl; simp at hKR
  have t1 : t ≠ 1 := by rintro rfl; simp at hKU
  have hRU : R ≠ U := by rintro rfl; simp at hKR
  have hW := Hb.dsq_pos hRU
  have tp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm t0)
  have tq : 0 < 1 - t := by have := lt_of_le_of_ne ht1 t1; linarith
  intro e
  rw [e] at hQ
  have hQ' := congrArg (· ^ 2) hQ
  simp only [Hb.dsq, Hb.mid, Hb.lm] at hQ'
  have h0 : t * (1 - t) * ((R 0 - U 0) ^ 2 + (R 1 - U 1) ^ 2) = 0 := by linear_combination -hQ'
  have := mul_pos (mul_pos tp tq) hW
  linarith

/-- The closed and the open arbelos have the same area. -/
private lemma arb_eq (R K U Q : Pt) (hs : Sbtw ℝ R K U) (hp : inner ℝ (Q - K) (U - R) = 0) (hne : Q ≠ K) :
    area {P : Pt | dist P (midpoint ℝ R U) ≤ dist R U / 2 ∧ (line[ℝ, R, U]).WSameSide P Q ∧
        dist R K / 2 ≤ dist P (midpoint ℝ R K) ∧ dist K U / 2 ≤ dist P (midpoint ℝ K U)} =
      area (Blind.arbelos R K U Q) := by
  have hQ : Q ∉ line[ℝ, R, U] := by
    intro hQ
    obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hQ
    obtain ⟨⟨t, -, rfl⟩, hKR, -⟩ := hs
    have hRU : R ≠ U := by rintro rfl; simp at hKR
    rw [Hb.inner_c] at hp
    simp only [PiLp.sub_apply, Hb.lm] at hp
    have h1 : (s - t) * ((R 0 - U 0) ^ 2 + (R 1 - U 1) ^ 2) = 0 := by linear_combination hp
    have h2 := (mul_eq_zero.1 h1).resolve_right (Hb.dsq_pos hRU).ne'
    exact hne (by rw [show s = t by linarith])
  have htop : line[ℝ, R, U] ≠ ⊤ := by
    intro e; apply hQ; rw [e]; exact AffineSubspace.mem_top ℝ _ Q
  set N : Set Pt := Metric.sphere (midpoint ℝ R U) (dist R U / 2) ∪
    Metric.sphere (midpoint ℝ R K) (dist R K / 2) ∪ Metric.sphere (midpoint ℝ K U) (dist K U / 2) ∪
    (line[ℝ, R, U] : Set Pt) with hNdef
  have hN : volume N = 0 := by
    rw [hNdef, measure_union_null_iff, measure_union_null_iff, measure_union_null_iff]
    exact ⟨⟨⟨Measure.addHaar_sphere (μ := volume) _ _, Measure.addHaar_sphere (μ := volume) _ _⟩,
      Measure.addHaar_sphere (μ := volume) _ _⟩, Measure.addHaar_affineSubspace (μ := volume) _ htop⟩
  have hsub : {P : Pt | dist P (midpoint ℝ R U) ≤ dist R U / 2 ∧ (line[ℝ, R, U]).WSameSide P Q ∧
        dist R K / 2 ≤ dist P (midpoint ℝ R K) ∧ dist K U / 2 ≤ dist P (midpoint ℝ K U)} ⊆
      Blind.arbelos R K U Q ∪ N := by
    rintro P ⟨h1, h2, h3, h4⟩
    by_cases a : P ∈ N
    · exact Or.inr a
    left
    simp only [hNdef, Set.mem_union, not_or, Metric.mem_sphere] at a
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := a
    exact ⟨lt_of_le_of_ne h1 a1, lt_of_le_of_ne h3 (fun e => a2 e.symm),
      lt_of_le_of_ne h4 (fun e => a3 e.symm), ⟨h2, a4, hQ⟩⟩
  have hsub2 : Blind.arbelos R K U Q ⊆ {P : Pt | dist P (midpoint ℝ R U) ≤ dist R U / 2 ∧
      (line[ℝ, R, U]).WSameSide P Q ∧ dist R K / 2 ≤ dist P (midpoint ℝ R K) ∧
      dist K U / 2 ≤ dist P (midpoint ℝ K U)} := by
    rintro P ⟨h1, h2, h3, h4⟩
    exact ⟨h1.le, h4.1, h2.le, h3.le⟩
  unfold area
  congr 1
  refine le_antisymm ?_ (measure_mono hsub2)
  calc _ ≤ volume (Blind.arbelos R K U Q ∪ N) := measure_mono hsub
    _ ≤ volume (Blind.arbelos R K U Q) + volume N := measure_union_le _ _
    _ = volume (Blind.arbelos R K U Q) := by rw [hN, add_zero]

theorem c48_equiv : OldestOpen.Listed.r3u50.c48 ↔ OldestOpen.Listed.r3u50.Blind.c48 := by
  constructor
  · intro h R K U Q hs hq hp hne
    rw [← arb_eq R K U Q hs hp hne, ← area_cb]
    exact h R U K Q hs hp (by rw [dRM, ← hq, dist_comm])
  · intro h R U K Q hs hp hq
    rw [arb_eq R K U Q hs hp (QneK hs hq), area_cb]
    exact h R K U Q hs (by rw [dist_comm, hq, dRM]) hp (QneK hs hq)

theorem c49_equiv : OldestOpen.Listed.r3u50.c49 ↔ OldestOpen.Listed.r3u50.Blind.c49 := by
  constructor
  · intro h R K U Q hs hq hp _
    exact h R U Q K (by rw [dRM, ← hq, dist_comm]) hs hp
  · intro h R U Q K hq hs hp
    exact h R K U Q hs (by rw [dist_comm, hq, dRM]) hp (QneK hs hq)

theorem c21_equiv : OldestOpen.Listed.r3u50.c21 ↔ OldestOpen.Listed.r3u50.Blind.c21 := Iff.rfl

theorem c22_equiv : OldestOpen.Listed.r3u50.c22 ↔ OldestOpen.Listed.r3u50.Blind.c22 := by
  unfold c22 Blind.c22 Blind.littleMore; rw [lenY_eq, angula_eq]

theorem c32_equiv : OldestOpen.Listed.r3u50.c32 ↔ OldestOpen.Listed.r3u50.Blind.c32 := Iff.rfl

theorem c34_equiv : OldestOpen.Listed.r3u50.c34 ↔ OldestOpen.Listed.r3u50.Blind.c34 := by
  unfold c34 Blind.c34 Blind.littleMore Blind.krosa Blind.dhanus Blind.angula
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end OldestOpen.Listed.r3u50.Fidelity
