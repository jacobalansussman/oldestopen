import OldestOpen.Listed.r3u08a
import OldestOpen.Listed.r3u08b
import OldestOpen.Fidelity.r3u08Blind

/-!
# Unit r3u08: main statements against blind statements

Each `<name>_equiv` turns one statement into the other. The bridge lemmas say that the blind
file's arc length (the variation of the circle's parametrisation) is `r θ`, that its polygon
perimeter over `Fin n` with `finRotate` is the main file's sum over `range n` with a closing
vertex at `θ 0 + 2π`, and that a closed ball has the area of the open ball.
-/

namespace OldestOpen.Listed.r3u08.Fid

open Real EuclideanGeometry MeasureTheory OldestOpen.Euclid

lemma circlePt_eq (O : Pt) (r t : ℝ) : Blind.circlePt O r t = Ha.onC O r t := by
  ext i; fin_cases i <;> simp [Blind.circlePt, Ha.onC]

lemma onC_two_pi (O : Pt) (r t : ℝ) : Ha.onC O r (t + 2 * π) = Ha.onC O r t := by
  simp [Ha.onC, cos_add_two_pi, sin_add_two_pi]

/-- The blind arc length is `r θ`. -/
lemma arcLen_eq (O : Pt) {r : ℝ} (a θ : ℝ) (hr : 0 < r) (hθ : 0 ≤ θ) :
    Blind.arcLen O r a (a + θ) = r * θ := by
  unfold Blind.arcLen
  set V := eVariationOn (fun t => Blind.circlePt O r t) (Set.Icc a (a + θ)) with hV
  have hd : ∀ s t, dist (Blind.circlePt O r s) (Blind.circlePt O r t)
      = r * √(2 - 2 * cos (t - s)) := by
    intro s t; rw [circlePt_eq, circlePt_eq]; exact Ha.dist_onC O r s t hr.le
  have hup : V ≤ ENNReal.ofReal (r * θ) := by
    refine iSup_le ?_
    rintro ⟨n, u, hu, us⟩
    dsimp only
    calc (∑ i ∈ Finset.range n, edist (Blind.circlePt O r (u (i + 1))) (Blind.circlePt O r (u i)))
        ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (r * (u (i + 1) - u i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [edist_dist]
          apply ENNReal.ofReal_le_ofReal
          rcases (hu (Nat.le_succ i)).lt_or_eq with h | h
          · rw [dist_comm, circlePt_eq, circlePt_eq]; exact (Ha.chord_lt O hr h).le
          · simp [h]
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n, r * (u (i + 1) - u i)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i _; exact mul_nonneg hr.le (sub_nonneg.2 (hu (Nat.le_succ i)))
      _ ≤ ENNReal.ofReal (r * θ) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Finset.mul_sum, Finset.sum_range_sub u]
          have h1 := (us n).2; have h0 := (us 0).1
          exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  have hfin : V ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hlow : ∀ n : ℕ, 1 ≤ n → θ ≤ n → r * θ - r * θ ^ 3 / (n : ℝ) ^ 2 ≤ V.toReal := by
    intro n hn hθn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    set x := θ / n with hx
    have hx0 : 0 ≤ x := div_nonneg hθ hnpos.le
    have hx1 : x ≤ 1 := (div_le_one hnpos).2 hθn
    let u : ℕ → ℝ := fun i => a + x * ((min i n : ℕ) : ℝ)
    have hu : Monotone u := fun i j hij => by
      have : ((min i n : ℕ) : ℝ) ≤ ((min j n : ℕ) : ℝ) := by exact_mod_cast min_le_min_right n hij
      have := mul_le_mul_of_nonneg_left this hx0
      simp only [u]; linarith
    have us : ∀ i, u i ∈ Set.Icc a (a + θ) := by
      intro i
      have h1 : ((min i n : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_right i n
      have h2 : x * n = θ := by rw [hx]; field_simp
      constructor
      · have : 0 ≤ x * ((min i n : ℕ) : ℝ) := by positivity
        show a ≤ a + _; linarith
      · have : x * ((min i n : ℕ) : ℝ) ≤ x * n := mul_le_mul_of_nonneg_left h1 hx0
        show a + _ ≤ _; linarith
    have key : (∑ i ∈ Finset.range n, edist (Blind.circlePt O r (u (i + 1)))
        (Blind.circlePt O r (u i))) ≤ V :=
      eVariationOn.sum_le (f := fun t => Blind.circlePt O r t) (n := n) hu us
    have hterm : ∀ i ∈ Finset.range n, edist (Blind.circlePt O r (u (i + 1)))
        (Blind.circlePt O r (u i)) = ENNReal.ofReal (r * √(2 - 2 * cos x)) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [edist_dist, hd]
      have : u i - u (i + 1) = -x := by
        simp only [u, min_eq_left hi'.le, min_eq_left (Nat.succ_le_of_lt hi')]
        push_cast; ring
      rw [this, cos_neg]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at key
    have hsq : x - x ^ 3 ≤ √(2 - 2 * cos x) := by
      refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
      have hb := Real.cos_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
      rw [abs_of_nonneg hx0] at hb
      have h3 := (abs_le.1 hb).2
      have h4 : 0 ≤ x ^ 4 * (91 / 48 - x ^ 2) :=
        mul_nonneg (pow_nonneg hx0 4) (by nlinarith)
      nlinarith
    have hk := ENNReal.toReal_mono hfin key
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hk
    calc r * θ - r * θ ^ 3 / (n : ℝ) ^ 2 = n * (r * (x - x ^ 3)) := by
          rw [hx]; field_simp
          try ring
      _ ≤ n * (r * √(2 - 2 * cos x)) := by gcongr
      _ ≤ V.toReal := hk
  apply le_antisymm
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) hup
  · by_contra hlt
    push Not at hlt
    have hD : 0 < r * θ - V.toReal := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (r * θ ^ 3 / (r * θ - V.toReal) + θ + 1)
    have hq : 0 ≤ r * θ ^ 3 / (r * θ - V.toReal) := by positivity
    have hn1 : (1 : ℝ) ≤ n := by linarith
    have h := hlow n (by exact_mod_cast hn1) (by linarith)
    have h5 : r * θ ^ 3 < n * (r * θ - V.toReal) :=
      (div_lt_iff₀ hD).1 (by linarith)
    have h6 : r * θ ^ 3 / (n : ℝ) ^ 2 < r * θ - V.toReal := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hn1) (by linarith : (0:ℝ) ≤ n)) hD.le]
    linarith

lemma circ_eq (O : Pt) {r : ℝ} (hr : 0 < r) : Blind.circumference O r = 2 * π * r := by
  have := arcLen_eq O 0 (2 * π) hr (by positivity)
  rw [zero_add] at this
  rw [Blind.circumference, this]; ring

lemma area_closedBall (O : Pt) (r : ℝ) :
    area (Metric.closedBall O r) = area (Metric.ball O r) := by
  unfold area; rw [Measure.addHaar_closedBall_eq_addHaar_ball]

/-- One side of the blind polygon is the main file's side `θ i → θ (i+1)`. -/
lemma side_eq (O : Pt) (r : ℝ) (n : ℕ) (θ : ℕ → ℝ) (hn : 0 < n) (hθ : θ n = θ 0 + 2 * π)
    (i : Fin n) :
    dist (Blind.circlePt O r ((fun j : Fin n => θ j) i))
      (Blind.circlePt O r ((fun j : Fin n => θ j) (finRotate n i)))
      = dist (Ha.onC O r (θ i)) (Ha.onC O r (θ (i + 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [circlePt_eq]
  rw [coe_finRotate]
  split_ifs with hi
  · subst hi
    simp only [Fin.val_last]
    rw [hθ, onC_two_pi]
  · rfl

lemma sum_bridge (O : Pt) (r : ℝ) (n : ℕ) (θ : ℕ → ℝ) (hn : 0 < n) (hθ : θ n = θ 0 + 2 * π) :
    ∑ i ∈ Finset.range n, dist (Ha.onC O r (θ i)) (Ha.onC O r (θ (i + 1)))
      = Blind.inscPerimeter O r (fun i : Fin n => θ i) := by
  unfold Blind.inscPerimeter
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => (side_eq O r n θ hn hθ i).symm

/-- Strict increase along a chain of increasing steps. -/
lemma chain_lt (θ : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, θ i < θ (i + 1)) :
    ∀ i j, i < j → j ≤ n → θ i < θ j := by
  intro i j hij
  induction hij with
  | refl => intro hj; exact h i (by omega)
  | step hle ih => intro hj; exact (ih (by omega)).trans (h _ (by omega))

/-- The closing extension of a polygon listed over `Fin n`. -/
noncomputable def closeUp (n : ℕ) (hn : 0 < n) (θ : Fin n → ℝ) : ℕ → ℝ :=
  fun j => if hj : j < n then θ ⟨j, hj⟩ else θ ⟨0, hn⟩ + 2 * π

lemma closeUp_props (n : ℕ) (hn : 0 < n) (θ : Fin n → ℝ) (hc : Blind.CyclicOrder θ) :
    (fun i : Fin n => closeUp n hn θ i) = θ ∧ closeUp n hn θ n = closeUp n hn θ 0 + 2 * π ∧
      ∀ i < n, closeUp n hn θ i < closeUp n hn θ (i + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i; simp [closeUp, i.isLt]
  · simp [closeUp, hn]
  · intro i hi
    by_cases hi1 : i + 1 < n
    · simp only [closeUp, dif_pos hi, dif_pos hi1]
      exact hc.1 (Fin.mk_lt_mk.2 (by omega))
    · simp only [closeUp, dif_pos hi, dif_neg hi1]
      have := hc.2 ⟨0, hn⟩ ⟨i, hi⟩
      linarith

theorem c11_equiv : OldestOpen.Listed.r3u08.c11 ↔ OldestOpen.Listed.r3u08.Blind.c11 := by
  constructor
  · intro h O r n θ hr hn hc
    obtain ⟨heq, hθn, hstep⟩ := closeUp_props n (by omega) θ hc
    have := h O r n (closeUp n (by omega) θ) hr hn hstep hθn
    rwa [sum_bridge O r n _ (by omega) hθn, heq] at this
  · intro h c r n θ hr hn hstep hθn
    have hlt := chain_lt θ n hstep
    have hc : Blind.CyclicOrder (fun i : Fin n => θ i) := by
      refine ⟨fun i j hij => hlt i j (Fin.lt_def.1 hij) j.2.le, fun i j => ?_⟩
      have h1 : θ j < θ n := hlt j n j.2 le_rfl
      have h2 : θ 0 ≤ θ i := by
        rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
        · simp [h0]
        · exact (hlt 0 i h0 i.2.le).le
      show θ j - θ i < 2 * π
      linarith
    have := h c r n (fun i : Fin n => θ i) hr hn hc
    rwa [← sum_bridge c r n θ (by omega) hθn] at this

theorem c12_equiv : OldestOpen.Listed.r3u08.c12 ↔ OldestOpen.Listed.r3u08.Blind.c12 := by
  constructor
  · intro h O r hr; rw [circ_eq O hr]; exact h r hr
  · intro h r hr; have := h 0 r hr; rwa [circ_eq 0 hr] at this

theorem c13_equiv : OldestOpen.Listed.r3u08.c13 ↔ OldestOpen.Listed.r3u08.Blind.c13 := by
  constructor
  · intro h A B C A' B' C' h1 h2 h3 h4 h5 h6 h7 h8
    rw [angle_comm A' C' B', angle_comm A C B]
    exact h A B C A' B' C' h5 h6 h1 (Ne.symm h2) h3 (Ne.symm h4) h7 h8
  · intro h A B C A' B' C' h5 h6 h1 h2 h3 h4 h7 h8
    rw [angle_comm B' C' A', angle_comm B C A]
    exact h A B C A' B' C' h1 (Ne.symm h2) h3 (Ne.symm h4) h5 h6 h7 h8

theorem c15_equiv : OldestOpen.Listed.r3u08.c15 ↔ OldestOpen.Listed.r3u08.Blind.c15 := by
  constructor
  · intro h O r n θ hr hn hc heqi
    have hn0 : 0 < n := by omega
    obtain ⟨heq, hθn, hstep⟩ := closeUp_props n hn0 θ hc
    set φ := closeUp n hn0 θ
    have hlt := chain_lt φ n hstep
    have hle : ∀ i j, i ≤ j → j ≤ n → φ i ≤ φ j := by
      intro i j hij hj
      rcases hij.lt_or_eq with h' | h'
      · exact (hlt i j h' hj).le
      · rw [h']
    -- the gaps
    set g : ℕ → ℝ := fun i => φ (i + 1) - φ i with hg
    have hgpos : ∀ i < n, 0 < g i := fun i hi => by simp only [hg]; linarith [hstep i hi]
    -- equal sides give equal cosines of the gaps
    have hside : ∀ i : Fin n, dist (Blind.circlePt O r (θ i)) (Blind.circlePt O r (θ (finRotate n i)))
        = r * √(2 - 2 * cos (g i)) := by
      intro i
      have := side_eq O r n φ hn0 hθn i
      rw [heq] at this
      rw [this, Ha.dist_onC O r _ _ hr.le]
      try rfl
    have hcos : ∀ i < n, cos (g i) = cos (g 0) := by
      intro i hi
      have := heqi ⟨i, hi⟩ ⟨0, hn0⟩
      rw [hside, hside] at this
      simp only [Fin.val_mk] at this
      have h2 := mul_left_cancel₀ hr.ne' this
      rw [Real.sqrt_inj (by linarith [cos_le_one (g i)]) (by linarith [cos_le_one (g 0)])] at h2
      linarith
    -- two distinct gaps sum to less than a full turn
    have hsum2 : ∀ i < n, 0 < i → g 0 + g i < 2 * π := by
      intro i hi hi0
      have hφn : φ n - φ 0 = 2 * π := by linarith
      simp only [hg, zero_add]
      rcases (Nat.succ_le_of_lt hi0).lt_or_eq with h1 | h1
      · have := hlt 1 i h1 hi.le
        have := hle (i + 1) n hi le_rfl
        linarith
      · subst h1
        have := hlt 2 n (by omega) le_rfl
        show φ 1 - φ 0 + (φ 2 - φ 1) < 2 * π
        linarith
    -- so all gaps are equal
    have hgeq : ∀ i < n, g i = g 0 := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0]
      have hs := hsum2 i hi h0
      have p0 := hgpos 0 hn0
      have pi' := hgpos i hi
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 (hcos i hi).symm
      · have hk1 : (k : ℝ) < 1 := by nlinarith [pi_pos]
        have hk2 : (-1 : ℝ) < k := by nlinarith [pi_pos]
        have : k = 0 := by
          have a1 : k < 1 := by exact_mod_cast hk1
          have a2 : -1 < k := by exact_mod_cast hk2
          omega
        rw [hk, this]; simp
      · have hk1 : (k : ℝ) < 1 := by nlinarith [pi_pos]
        have hk2 : (0 : ℝ) < k := by nlinarith [pi_pos]
        have a1 : k < 1 := by exact_mod_cast hk1
        have a2 : 0 < k := by exact_mod_cast hk2
        omega
    have hform : ∀ i ≤ n, φ i = φ 0 + i * g 0 := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hgm : φ (m + 1) - φ m = g 0 := hgeq m (by omega)
        have := ih (by omega)
        push_cast
        linarith
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hg0 : g 0 = 2 * π / n := by
      have := hform n le_rfl
      rw [eq_div_iff hnR.ne']; linarith
    have hφ : ∀ i ≤ n, φ i = θ ⟨0, hn0⟩ + 2 * π * i / n := by
      intro i hi
      rw [hform i hi, hg0]
      have : φ 0 = θ ⟨0, hn0⟩ := congrFun heq ⟨0, hn0⟩
      rw [this]; ring
    have hm := h O r (θ ⟨0, hn0⟩) n hr hn
    rw [← heq, ← sum_bridge O r n φ hn0 hθn]
    have hS : (∑ i ∈ Finset.range n, dist (Ha.onC O r (φ i)) (Ha.onC O r (φ (i + 1))))
        = ∑ i ∈ Finset.range n, dist (Ha.onC O r (θ ⟨0, hn0⟩ + 2 * π * i / n))
          (Ha.onC O r (θ ⟨0, hn0⟩ + 2 * π * (i + 1) / n)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [hφ i hi'.le, hφ (i + 1) hi', Nat.cast_succ]
    rw [hS]; exact hm
  · intro h c r θ₀ n hr hn
    have hn0 : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    set φ : ℕ → ℝ := fun i => θ₀ + 2 * π * i / n with hφ
    have h2n : 2 * π * (n : ℝ) / n = 2 * π := by field_simp
    have hθn : φ n = φ 0 + 2 * π := by simp only [hφ, Nat.cast_zero, h2n]; ring
    have hstep : ∀ i < n, φ i < φ (i + 1) := by
      intro i _; simp only [hφ]; push_cast
      have : 0 < 2 * π / n := by positivity
      have e : θ₀ + 2 * π * (i + 1) / n = θ₀ + 2 * π * i / n + 2 * π / n := by ring
      linarith
    have hlt := chain_lt φ n hstep
    have hc : Blind.CyclicOrder (fun i : Fin n => φ i) := by
      refine ⟨fun i j hij => hlt i j (Fin.lt_def.1 hij) j.2.le, fun i j => ?_⟩
      show φ j - φ i < 2 * π
      have h1 : φ j < φ n := hlt j n j.2 le_rfl
      have h2 : φ 0 ≤ φ i := by
        rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
        · simp [h0]
        · exact (hlt 0 i h0 i.2.le).le
      linarith
    have hside : ∀ i : Fin n, dist (Blind.circlePt c r (φ i)) (Blind.circlePt c r (φ (finRotate n i)))
        = r * √(2 - 2 * cos (2 * π / n)) := by
      intro i
      rw [side_eq c r n φ hn0 hθn i, Ha.dist_onC c r _ _ hr.le]
      have e : φ (i + 1) - φ i = 2 * π / n := by simp only [hφ]; push_cast; ring
      rw [e]
    have := h c r n (fun i : Fin n => φ i) hr hn hc (fun i j => by rw [hside, hside])
    rw [← sum_bridge c r n φ hn0 hθn] at this
    simpa only [hφ, Nat.cast_add, Nat.cast_one] using this

theorem c16_equiv : OldestOpen.Listed.r3u08.c16 ↔ OldestOpen.Listed.r3u08.Blind.c16 := by
  constructor
  · intro h O r hr; rw [circ_eq O hr]; exact h r hr
  · intro h r hr; have := h 0 r hr; rwa [circ_eq 0 hr] at this

theorem c18_equiv : OldestOpen.Listed.r3u08.c18 ↔ OldestOpen.Listed.r3u08.Blind.c18 := by
  constructor
  · intro h q m n hq hm hmn
    obtain ⟨k, _, he, _, hk⟩ := h q hq m n hm hmn
    exact ⟨k, he.symm, by omega, hk⟩
  · intro h a ha p q hp hpq
    obtain ⟨k, he, _, hk⟩ := h a p q ha hp hpq
    exact ⟨k, by omega, he.symm, by omega, hk⟩

theorem c19_equiv : OldestOpen.Listed.r3u08.c19 ↔ OldestOpen.Listed.r3u08.Blind.c19 := Iff.rfl

theorem c23_equiv : OldestOpen.Listed.r3u08.c23 ↔ OldestOpen.Listed.r3u08.Blind.c23 := by
  have hl : ∀ (P Q : Pt) (s : ℝ), AffineMap.lineMap P Q s = P + s • (Q - P) := by
    intro P Q s; rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  constructor
  · intro h O A T P hOA hTA hPA hOAT hTAP hOAP
    have hpos : 0 < ∠ T A P := by
      by_contra h0
      push Not at h0
      have h0 : ∠ T A P = 0 := le_antisymm h0 (angle_nonneg _ _ _)
      rw [EuclideanGeometry.angle, InnerProductGeometry.angle_eq_zero_iff] at h0
      obtain ⟨-, k, hk, hk'⟩ := h0
      have : ∠ O A P = ∠ O A T := by
        rw [EuclideanGeometry.angle, EuclideanGeometry.angle, hk',
          InnerProductGeometry.angle_smul_right_of_pos _ _ hk]
      linarith
    obtain ⟨ε, hε, hε'⟩ := h O A T P (dist O A) (dist_pos.2 hOA) rfl hOAT hpos hTAP hOAP
    exact ⟨ε, hε, fun t ht1 ht2 => by rw [← hl A P t]; exact hε' t ht1 ht2⟩
  · intro h O P T Q r hr hOP hOPT hpos hTPQ hOPQ
    have hOP' : O ≠ P := by intro e; rw [e, dist_self] at hOP; linarith
    have hTP : T ≠ P := by
      intro e; rw [e] at hTPQ; simp [EuclideanGeometry.angle] at hTPQ
    have hQP : Q ≠ P := by
      intro e; rw [e] at hTPQ; simp [EuclideanGeometry.angle] at hTPQ
    obtain ⟨ε, hε, hε'⟩ := h O P T Q hOP' hTP hQP hOPT hTPQ hOPQ
    exact ⟨ε, hε, fun s h1 h2 => by rw [hl P Q s, ← hOP]; exact hε' s h1 h2⟩

theorem c24_equiv : OldestOpen.Listed.r3u08.c24 ↔ OldestOpen.Listed.r3u08.Blind.c24 := by
  constructor
  · intro h O r hr hc
    rw [circ_eq O hr] at hc
    have := h r hr hc
    exact ⟨this, by rw [this]⟩
  · intro h R hR hc
    exact (h 0 R hR (by rw [circ_eq 0 hR]; exact hc)).1

theorem c30_equiv : OldestOpen.Listed.r3u08.c30 ↔ OldestOpen.Listed.r3u08.Blind.c30 := by
  constructor
  · intro h O r₁ r₂ a θ hr hr1 hθ hθ2
    subst hr1
    rw [arcLen_eq O a θ (by linarith) hθ.le, arcLen_eq O a θ hr hθ.le]
    have := h (2 * r₂) θ (by linarith) hθ hθ2
    simp only [Hb.arcLen] at this
    linear_combination this
  · intro h d θ hd hθ hθ2
    have := h 0 d (d / 2) 0 θ (by linarith) (by ring) hθ hθ2
    rw [arcLen_eq 0 0 θ hd hθ.le, arcLen_eq 0 0 θ (by linarith) hθ.le] at this
    simp only [Hb.arcLen]
    linear_combination this

theorem c33_equiv : OldestOpen.Listed.r3u08.c33 ↔ OldestOpen.Listed.r3u08.Blind.c33 := by
  have hs : ∀ A B C : Pt, ({A, C, B} : Set Pt) = {A, B, C} := by
    intro A B C; rw [Set.pair_comm C B]
  constructor
  · intro h O A B C r hr hang hBA hBC
    rw [area_closedBall]
    have := h O A C B r hr hang hBA (by rw [hBC, circ_eq O hr]; rfl)
    rwa [hs] at this
  · intro h O A B C r hr hang hCA hCB
    rw [← area_closedBall]
    have := h O A C B r hr hang hCA (by rw [hCB, circ_eq O hr]; rfl)
    rwa [hs] at this

theorem c34_equiv : OldestOpen.Listed.r3u08.c34 ↔ OldestOpen.Listed.r3u08.Blind.c34 := by
  constructor
  · intro h O A B C D r hr ⟨_, hAB, hBC, hCD, hDA, hB, hC, hD⟩
    rw [area_closedBall]
    have hA : ∠ D A B = π / 2 := by
      rw [← dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two]
      have h2 := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B C D).2 hC
      rw [dist_comm D B, h2, dist_comm D C, dist_comm B A, hBC, hCD, hDA, hAB]
    exact h O A B C D r hr (by rw [dist_comm]; exact hDA)
      ⟨by rw [hAB, hBC], by rw [hBC, hCD], by rw [hCD, hDA], hA, hB, hC, hD⟩
  · intro h O X X' Y' Y r hr hXY ⟨h1, h2, h3, _, a2, a3, a4⟩
    rw [← area_closedBall]
    exact h O X X' Y' Y r hr ⟨by positivity, by rw [h1, h2, h3, dist_comm, hXY],
      by rw [h2, h3, dist_comm, hXY], by rw [h3, dist_comm, hXY], by rw [dist_comm, hXY], a2, a3, a4⟩

theorem c35_equiv : OldestOpen.Listed.r3u08.c35 ↔ OldestOpen.Listed.r3u08.Blind.c35 := by
  constructor
  · intro h O r hr
    rw [circ_eq O hr]
    obtain ⟨h1, h2⟩ := h r hr
    unfold Hb.circum at h1 h2
    exact ⟨by nlinarith, h1, h2⟩
  · intro h r hr
    obtain ⟨-, h1, h2⟩ := h 0 r hr
    rw [circ_eq 0 hr] at h1 h2
    exact ⟨h1, h2⟩

theorem c02_equiv : OldestOpen.Listed.r3u08.c02 ↔ OldestOpen.Listed.r3u08.Blind.c02 := Iff.rfl

theorem c08_equiv : OldestOpen.Listed.r3u08.c08 ↔ OldestOpen.Listed.r3u08.Blind.c08 := Iff.rfl

theorem c09_equiv : OldestOpen.Listed.r3u08.c09 ↔ OldestOpen.Listed.r3u08.Blind.c09 := Iff.rfl

private lemma int_const (ρ L : ℝ) : (∫ _ in (0:ℝ)..L, ρ) = ρ * L := by
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma int_lin (ρ L : ℝ) : (∫ x in (0:ℝ)..L, ρ * x) = ρ * L * (L / 2) := by
  rw [intervalIntegral.integral_const_mul, integral_id]; ring

theorem c31_equiv : OldestOpen.Listed.r3u08.c31 ↔ OldestOpen.Listed.r3u08.Blind.c31 := by
  constructor
  · intro h ρ L R₁ R₂ hρ hL h1 h2 hs hm
    rw [int_const] at hs ⊢
    rw [int_lin] at hm
    exact h L (ρ * L) R₁ R₂ hL (by positivity) h1 h2 hs hm
  · intro h L W R₁ R₂ hL hW h1 h2 hs hm
    have := h (W / L) L R₁ R₂ (by positivity) hL h1 h2
      (by rw [int_const, div_mul_cancel₀ _ hL.ne']; exact hs)
      (by rw [int_lin, div_mul_cancel₀ _ hL.ne']; exact hm)
    rwa [int_const, div_mul_cancel₀ _ hL.ne'] at this

end OldestOpen.Listed.r3u08.Fid
