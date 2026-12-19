import OldestOpen.Listed.r3u16a
import OldestOpen.Listed.r3u16b
import OldestOpen.Fidelity.r3u16Blind

/-!
# Unit r3u16: main statements against the blind statements

Each `<name>_equiv` turns one statement into the other. Bridges used:
* icosahedron (c14, c16): the blind points `P, Q, Ψ` are the main points `Zv, Rv, Psi`, and the blind
  `polySide n r = 2 r sin (π/n)` is the main chord `ρ √(2 - 2 cos (2π/n))`;
* c18: the chord of central angle `θ` has square `2 r² (1 - cos θ)` (law of cosines), and a configuration with any
  angle in `[0, π]` exists;
* sieve (c30, c36-c38, c40, c41): the blind row number `N` (odd, `≥ 3`) is the main `row n`, and the blind
  `Meas m N` (an earlier row number dividing `N`) is the main positional strike `marks i n` with `m = row i`
  (`Hb.marks_iff`);
* c49: in the plane two lines that never meet are parallel and distinct, and conversely;
* c50: `(a / b).toReal = a.toReal / b.toReal`, and the blind arc is the main arc of radius `dist A O`.
-/

namespace OldestOpen.Listed.r3u16

open OldestOpen.Euclid MeasureTheory Real EuclideanGeometry

namespace Fid

/-! ### Polygon sides -/

lemma chord2 (ρ x : ℝ) (hx : 0 ≤ sin x) : Ha.chord ρ (2 * x) = 2 * ρ * sin x := by
  unfold Ha.chord
  have e : 2 - 2 * cos (2 * x) = (2 * sin x) ^ 2 := by
    rw [cos_two_mul]; linear_combination (-4) * sin_sq_add_cos_sq x
  rw [e, Real.sqrt_sq (by linarith)]; ring

lemma sinpos (n : ℝ) (hn : 1 ≤ n) : 0 ≤ sin (π / n) :=
  sin_nonneg_of_nonneg_of_le_pi (div_nonneg pi_pos.le (by linarith))
    (div_le_self pi_pos.le hn)

lemma s5 (r : ℝ) : Blind.polySide 5 r = Ha.chord r (2 * π / 5) := by
  simp only [Blind.polySide, Nat.cast_ofNat]
  rw [show (2 * π / 5 : ℝ) = 2 * (π / 5) by ring, chord2 _ _ (sinpos 5 (by norm_num))]

lemma s6 (r : ℝ) : Blind.polySide 6 r = Ha.chord r (π / 3) := by
  simp only [Blind.polySide, Nat.cast_ofNat]
  rw [show (π / 3 : ℝ) = 2 * (π / 6) by ring, chord2 _ _ (sinpos 6 (by norm_num))]

lemma s10 (r : ℝ) : Blind.polySide 10 r = Ha.chord r (π / 5) := by
  simp only [Blind.polySide, Nat.cast_ofNat]
  rw [show (π / 5 : ℝ) = 2 * (π / 10) by ring, chord2 _ _ (sinpos 10 (by norm_num))]

lemma eP (r : ℝ) (k : ℕ) : Blind.P r k = Ha.Zv r k := rfl
lemma eQ (r : ℝ) (k : ℕ) : Blind.Q r k = Ha.Rv r k := rfl
lemma ePsi (r : ℝ) : Blind.Ψ r = Ha.Psi r := by
  unfold Blind.Ψ Ha.Psi Ha.cyl Ha.P3; rw [s10]; simp only [zero_mul]
lemma eOm (r : ℝ) : Blind.Ω r = Ha.Om r := by
  unfold Blind.Ω Ha.Om Ha.cyl Ha.P3; rw [s10]; simp only [zero_mul]

/-! ### Chords by angle -/

lemma chordsq {O P Q : Pt} {r θ : ℝ} (hP : dist P O = r) (hQ : dist Q O = r) (hθ : ∠ P O Q = θ) :
    dist P Q ^ 2 = 2 * r ^ 2 * (1 - cos θ) := by
  have e := law_cos P O Q
  rw [hP, hQ, hθ] at e
  rw [sq, e]; ring

lemma psq (r x : ℝ) : (2 * r * sin x) ^ 2 = 2 * r ^ 2 * (1 - cos (2 * x)) := by
  rw [cos_two_mul]; linear_combination (4 * r ^ 2) * sin_sq_add_cos_sq x

lemma cfg (r θ : ℝ) (hr : 0 < r) (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    ∃ P Q : Pt, dist P 0 = r ∧ dist Q 0 = r ∧ ∠ P 0 Q = θ := by
  set P : Pt := WithLp.toLp 2 ![r, 0]
  set Q : Pt := WithLp.toLp 2 ![r * cos θ, r * sin θ]
  have nP : ‖P‖ = r := (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 (by
    rw [Ha.nsq2]; simp [P])
  have nQ : ‖Q‖ = r := (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 (by
    rw [Ha.nsq2]; simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination r ^ 2 * sin_sq_add_cos_sq θ)
  refine ⟨P, Q, by rw [dist_zero_right, nP], by rw [dist_zero_right, nQ], ?_⟩
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero, InnerProductGeometry.angle, nP, nQ, Ha.inn2]
  simp only [P, Q, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (r * (r * cos θ) + 0 * (r * sin θ)) / (r * r) = cos θ by field_simp; ring, arccos_cos h0 hπ]

/-! ### Lines in the plane -/

lemma par_of_disj (A B C D : Pt) (hAB : A ≠ B) (hCD : C ≠ D)
    (h : ¬ ∃ P : Pt, P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D]) : (line[ℝ, A, B]).Parallel (line[ℝ, C, D]) := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  refine ⟨?_, by simp [affineSpan_eq_bot]⟩
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair, vsub_eq_sub,
    vsub_eq_sub]
  have hv : A - B ≠ 0 := sub_ne_zero.2 hAB
  have hw : C - D ≠ 0 := sub_ne_zero.2 hCD
  by_cases hli : LinearIndependent ℝ ![A - B, C - D]
  · exfalso
    have hspan := hli.span_eq_top_of_card_eq_finrank (by simp)
    have hmem : A - C ∈ Submodule.span ℝ (Set.range ![A - B, C - D]) := hspan ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    apply h
    refine ⟨AffineMap.lineMap A B (c 0), AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩
    have e : AffineMap.lineMap A B (c 0) = AffineMap.lineMap C D (-(c 1)) := by
      rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub, vadd_eq_add,
        vadd_eq_add]
      have key : c 0 • (B - A) + A - ((-(c 1)) • (D - C) + C) =
          -(c 0 • (A - B) + c 1 • (C - D) - (A - C)) := by module
      rw [hc, sub_self, neg_zero] at key
      exact sub_eq_zero.1 key
    rw [e]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [LinearIndependent.pair_iff] at hli
    push_neg at hli
    obtain ⟨s, t, hst, hne⟩ := hli
    have ht : t ≠ 0 := by
      rintro rfl
      simp only [zero_smul, add_zero, smul_eq_zero] at hst
      exact hne (hst.resolve_right hv) rfl
    have hs : s ≠ 0 := by
      rintro rfl
      simp only [zero_smul, zero_add, smul_eq_zero] at hst
      exact ht (hst.resolve_right hw)
    have h1 : t • (C - D) = -(s • (A - B)) := eq_neg_of_add_eq_zero_right hst
    have hwv : C - D = (-(s / t)) • (A - B) := by
      calc C - D = t⁻¹ • (t • (C - D)) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = _ := by rw [h1, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
    rw [hwv, Submodule.span_singleton_smul_eq (neg_ne_zero.2 (div_ne_zero hs ht)).isUnit]

/-! ### The sieve -/

lemma inRow_iff {N : ℕ} : Blind.InRow N ↔ ∃ n, Hb.row n = N := by
  constructor
  · rintro ⟨⟨k, rfl⟩, h⟩; exact ⟨k - 1, by unfold Hb.row; omega⟩
  · rintro ⟨n, rfl⟩; exact ⟨⟨n + 1, by unfold Hb.row; ring⟩, by unfold Hb.row; omega⟩

lemma row_inj {i j : ℕ} : Hb.row i = Hb.row j ↔ i = j := by unfold Hb.row; omega

lemma meas_iff {m n : ℕ} : Blind.Meas m (Hb.row n) ↔ ∃ i, Hb.marks i n ∧ Hb.row i = m := by
  constructor
  · rintro ⟨hm, hlt, hd⟩
    obtain ⟨i, rfl⟩ := inRow_iff.1 hm
    exact ⟨i, (Hb.marks_iff i n (by unfold Hb.row at hlt; omega)).1 hd, rfl⟩
  · rintro ⟨i, hmk, rfl⟩
    have hi := Hb.marks_lt hmk
    exact ⟨inRow_iff.2 ⟨i, rfl⟩, by unfold Hb.row; omega, (Hb.marks_iff i n hi).2 hmk⟩

lemma noMeas {n : ℕ} : (¬ ∃ m, Blind.Meas m (Hb.row n)) ↔ ∀ i, ¬ Hb.marks i n := by
  constructor
  · intro h i hi; exact h ⟨_, meas_iff.2 ⟨i, hi, rfl⟩⟩
  · rintro h ⟨m, hm⟩; obtain ⟨i, hi, -⟩ := meas_iff.1 hm; exact h i hi

lemma uniq {n i : ℕ} :
    (∀ m', Blind.Meas m' (Hb.row n) → m' = Hb.row i) ↔ (∀ i', Hb.marks i' n → i' = i) := by
  constructor
  · intro h i' hi'; exact row_inj.1 (h _ (meas_iff.2 ⟨i', hi', rfl⟩))
  · intro h m' hm'; obtain ⟨i', hi', rfl⟩ := meas_iff.1 hm'; rw [h i' hi']

lemma hp (n : ℕ) : Blind.heteroParts (Hb.row n) = (Hb.properDivs (Hb.row n)).card := by
  have h0 : Hb.row n ≠ 0 := by unfold Hb.row; omega
  unfold Blind.heteroParts Hb.properDivs
  congr 1; ext d
  simp only [Finset.mem_filter, Finset.mem_Ioo, Nat.mem_divisors]
  tauto

end Fid

open Fid

/-! ## Equivalences -/

theorem c11_equiv : c11 ↔ Blind.c11 := by
  unfold c11 Blind.c11
  have hp2 : 0 < 2 * π := by positivity
  constructor
  · intro h G g b hG hg hb
    refine (h b (G / (2 * π)) (g / (2 * π)) (G ^ 2 * b / g ^ 2) hb (by positivity) (by positivity)
      (by positivity)).2 ?_
    field_simp
  · intro h B r r' x hB hr hr' _
    have e := h (2 * π * r) (2 * π * r') B (by positivity) (by positivity) hB
    rw [show 2 * π * r / (2 * π) = r by field_simp, show 2 * π * r' / (2 * π) = r' by field_simp] at e
    rw [← e, div_left_inj₀ hB.ne']

theorem c14_equiv : c14 ↔ Blind.c14 := by
  unfold c14 Blind.c14 Blind.Equilateral
  simp only [eP, eQ, ePsi, s5]
  constructor
  · intro h r hr k
    obtain ⟨a1, a2, a3, a4, a5⟩ := h r hr k
    obtain ⟨b1, b2, b3, b4, b5⟩ := h r hr (k + 1)
    exact ⟨⟨a2, a3, (dist_comm _ _).trans a1⟩, ⟨a3, b2, (dist_comm _ _).trans a4⟩, a5,
      ⟨a5, a4, (dist_comm _ _).trans b5⟩⟩
  · intro h r hr k
    obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c, -⟩ := h r hr k
    exact ⟨(dist_comm _ _).trans a3, a1, a2, (dist_comm _ _).trans b3, c⟩

theorem c16_equiv : c16 ↔ Blind.c16 := by
  unfold c16 Blind.c16
  simp only [eP, eQ, ePsi, eOm, s6, s10]
  constructor
  · intro h r hr
    obtain ⟨h1, h2⟩ := h r hr
    exact ⟨h1, fun k => ⟨h2 _ (Or.inl (Or.inr ⟨k, rfl⟩)), h2 _ (Or.inr ⟨k, rfl⟩)⟩⟩
  · intro h ρ hρ
    obtain ⟨h1, h2⟩ := h ρ hρ
    refine ⟨h1, fun V hV => ?_⟩
    rcases hV with ((rfl | rfl) | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · rw [dist_midpoint_left]; norm_num [div_eq_inv_mul]
    · rw [dist_midpoint_right]; norm_num [div_eq_inv_mul]
    · exact (h2 k).1
    · exact (h2 k).2

theorem c18_equiv : c18 ↔ Blind.c18 := by
  unfold c18 Blind.c18
  have a5 : 2 * (π / 5) = 2 * π / 5 := by ring
  have a6 : 2 * (π / 6) = π / 3 := by ring
  have a10 : 2 * (π / 10) = π / 5 := by ring
  simp only [Blind.polySide, Nat.cast_ofNat, psq, a5, a6, a10]
  have hπ := pi_pos
  constructor
  · intro h r hr
    obtain ⟨P, Q, hP, hQ, hθ⟩ := cfg r (2 * π / 5) hr (by positivity) (by linarith)
    obtain ⟨H, H', hH, hH', hη⟩ := cfg r (π / 3) hr (by positivity) (by linarith)
    obtain ⟨D, D', hD, hD', hδ⟩ := cfg r (π / 5) hr (by positivity) (by linarith)
    have e := h 0 P Q H H' D D' r hr hP hQ hH hH' hD hD' hθ hη hδ
    rwa [chordsq hP hQ hθ, chordsq hH hH' hη, chordsq hD hD' hδ] at e
  · intro h O P Q H H' D D' r hr hP hQ hH hH' hD hD' hθ hη hδ
    rw [chordsq hP hQ hθ, chordsq hH hH' hη, chordsq hD hD' hδ]
    exact h r hr

theorem c30_equiv : c30 ↔ Blind.c30 := by
  unfold c30 Blind.c30
  constructor
  · intro h N hN; obtain ⟨n, rfl⟩ := inRow_iff.1 hN; rw [noMeas]; exact h n
  · intro h n; rw [← noMeas]; exact h _ (inRow_iff.2 ⟨n, rfl⟩)

theorem c36_equiv : c36 ↔ Blind.c36 := by
  unfold c36 Blind.c36
  constructor
  · intro h N hN hm; obtain ⟨n, rfl⟩ := inRow_iff.1 hN; exact h n (noMeas.1 hm)
  · intro h n hm; exact h _ (inRow_iff.2 ⟨n, rfl⟩) (noMeas.2 hm)

theorem c37_equiv : c37 ↔ Blind.c37 := by
  unfold c37 Blind.c37
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨fun N m hN hm hu hsq => ?_, fun N hN hcond => ?_, fun N hN ⟨m, hm⟩ => ?_⟩
    · obtain ⟨n, rfl⟩ := inRow_iff.1 hN
      obtain ⟨i, hi, rfl⟩ := meas_iff.1 hm
      rw [hp]; exact ha n i hi (uniq.1 hu) hsq.symm
    · obtain ⟨n, rfl⟩ := inRow_iff.1 hN
      rw [hp]; apply hb n
      rcases hcond with ⟨m, hm, hu, hsq⟩ | ⟨m, m', hne, hm, hm'⟩
      · obtain ⟨i, hi, rfl⟩ := meas_iff.1 hm
        exact Or.inl ⟨i, hi, uniq.1 hu, fun e => hsq e.symm⟩
      · obtain ⟨i, hi, rfl⟩ := meas_iff.1 hm
        obtain ⟨i', hi', rfl⟩ := meas_iff.1 hm'
        exact Or.inr ⟨i, i', fun e => hne (congrArg Hb.row e), hi, hi'⟩
    · obtain ⟨n, rfl⟩ := inRow_iff.1 hN
      obtain ⟨i, hi, rfl⟩ := meas_iff.1 hm
      exact hc n i hi
  · rintro ⟨ha, hb, hc⟩
    refine ⟨fun n i hi hu hsq => ?_, fun n hcond => ?_, fun n i hi => ?_⟩
    · rw [← hp]
      exact ha _ _ (inRow_iff.2 ⟨n, rfl⟩) (meas_iff.2 ⟨i, hi, rfl⟩) (uniq.2 hu) hsq.symm
    · rw [← hp]; apply hb _ (inRow_iff.2 ⟨n, rfl⟩)
      rcases hcond with ⟨i, hi, hu, hsq⟩ | ⟨i, i', hne, hi, hi'⟩
      · exact Or.inl ⟨_, meas_iff.2 ⟨i, hi, rfl⟩, uniq.2 hu, fun e => hsq e.symm⟩
      · exact Or.inr ⟨_, _, fun e => hne (row_inj.1 e), meas_iff.2 ⟨i, hi, rfl⟩,
          meas_iff.2 ⟨i', hi', rfl⟩⟩
    · exact hc _ (inRow_iff.2 ⟨n, rfl⟩) ⟨_, meas_iff.2 ⟨i, hi, rfl⟩⟩

theorem c38_equiv : c38 ↔ Blind.c38 := by
  unfold c38 Blind.c38
  constructor
  · rintro ⟨h, h9⟩
    refine ⟨fun p q hp hq hP hQ hne => ?_, h9⟩
    obtain ⟨i, rfl⟩ := inRow_iff.1 hP
    obtain ⟨j, rfl⟩ := inRow_iff.1 hQ
    exact h i j (fun e => hne (congrArg Hb.row e)) hp hq
  · rintro ⟨h, h9⟩
    exact ⟨fun i j hij hp hq => h _ _ hp hq (inRow_iff.2 ⟨i, rfl⟩) (inRow_iff.2 ⟨j, rfl⟩)
      (fun e => hij (row_inj.1 e)), h9⟩

theorem c40_equiv : c40 ↔ Blind.c40 := by
  unfold c40 Blind.c40
  constructor
  · rintro ⟨h, -⟩ k hk
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n, ⟨j, hj, hn⟩, hsq⟩ := h i
    have e1 : (2 * i + 3) * (2 * j + 1) = (2 * i + 3) * (2 * i + 3) := by
      have : Hb.row n = 2 * n + 3 := rfl
      rw [← show Hb.row i * Hb.row i = (2 * i + 3) * (2 * i + 3) from rfl, ← hsq, this, hn]; ring
    have hj' : j = i + 1 := by
      have := Nat.eq_of_mul_eq_mul_left (by omega) e1; omega
    subst hj'
    have e : Blind.pos (i + 1) (i + 1) = n := by
      simp only [Blind.pos, Nat.add_sub_cancel]; rw [hn]; ring
    show Hb.row (Blind.pos (i + 1) (i + 1)) = Hb.row (i + 1 - 1) * Hb.row (i + 1 - 1)
    rw [e, hsq, Nat.add_sub_cancel]
  · intro h
    refine ⟨fun i => ⟨i + (i + 1) * (2 * i + 3), ⟨i + 1, by omega, rfl⟩, ?_⟩, rfl⟩
    have := h (i + 1) (by omega)
    have e : Blind.pos (i + 1) (i + 1) = i + (i + 1) * (2 * i + 3) := by
      simp only [Blind.pos, Nat.add_sub_cancel]; ring
    rw [e, Nat.add_sub_cancel] at this
    exact this

theorem c41_equiv : c41 ↔ Blind.c41 := by
  unfold c41 Blind.c41
  constructor
  · intro h N hN
    obtain ⟨n, rfl⟩ := inRow_iff.1 hN
    refine ⟨fun ⟨m, hm⟩ => ?_, fun hm => (h n).2 (noMeas.1 hm)⟩
    obtain ⟨i, hi, rfl⟩ := meas_iff.1 hm
    refine ⟨((h n).1 i hi).2, fun m' hm' => ?_⟩
    obtain ⟨i', hi', rfl⟩ := meas_iff.1 hm'
    exact ((h n).1 i' hi').1
  · intro h n
    have hn := h _ (inRow_iff.2 ⟨n, rfl⟩)
    refine ⟨fun i hi => ?_, fun hm => hn.2 (noMeas.2 hm)⟩
    have hm : Blind.Meas (Hb.row i) (Hb.row n) := meas_iff.2 ⟨i, hi, rfl⟩
    exact ⟨(hn.1 ⟨_, hm⟩).2 _ hm, (hn.1 ⟨_, hm⟩).1⟩

theorem c49_equiv : c49 ↔ Blind.c49 := by
  unfold c49 Blind.c49
  constructor
  · intro h A B C D hAB hCD hBC hpar hne hside
    exact h A B C D B C hAB hCD
      (fun ⟨P, h1, h2⟩ => hne (AffineSubspace.ext_of_direction_eq hpar.direction_eq ⟨P, h1, h2⟩))
      (right_mem_affineSpan_pair ℝ A B) (left_mem_affineSpan_pair ℝ C D) hBC hside
  · intro h A B C D G H hAB hCD hdisj hG hH hGH hside
    have hA := hside.left_notMem
    have hD := hside.right_notMem
    have hAG : A ≠ G := fun e => hA (e ▸ left_mem_affineSpan_pair ℝ G H)
    have hHD : H ≠ D := fun e => hD (e ▸ right_mem_affineSpan_pair ℝ G H)
    have le1 : line[ℝ, A, G] ≤ line[ℝ, A, B] :=
      affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ A B) hG
    have le2 : line[ℝ, H, D] ≤ line[ℝ, C, D] :=
      affineSpan_pair_le_of_mem_of_mem hH (right_mem_affineSpan_pair ℝ C D)
    have hdisj' : ¬ ∃ P : Pt, P ∈ line[ℝ, A, G] ∧ P ∈ line[ℝ, H, D] :=
      fun ⟨P, h1, h2⟩ => hdisj ⟨P, le1 h1, le2 h2⟩
    refine h A G H D hAG hHD hGH (par_of_disj A G H D hAG hHD hdisj') (fun e => hdisj' ?_) hside
    exact ⟨G, right_mem_affineSpan_pair ℝ A G, e ▸ right_mem_affineSpan_pair ℝ A G⟩

lemma frac (O A B : Pt) : Blind.arcFrac O A B = Hb.arcRatio O A B (dist A O) := by
  unfold Blind.arcFrac Hb.arcRatio
  rw [ENNReal.toReal_div]; rfl

theorem c50_equiv : c50 ↔ Blind.c50 := by
  unfold c50 Blind.c50
  constructor
  · intro h O₁ A₁ B₁ O₂ A₂ B₂ hA₁ hA₂ hB₁ hB₂ a b c
    rw [frac, frac]
    exact h O₁ A₁ B₁ O₂ A₂ B₂ _ _ (dist_pos.2 hA₁) (dist_pos.2 hA₂) rfl hB₁ rfl hB₂ a b c
  · intro h O A B O' A' B' r r' hr hr' hA hB hA' hB' a b c
    subst hA hA'
    rw [← frac, ← frac]
    exact h O A B O' A' B' (dist_pos.1 hr) (dist_pos.1 hr') hB hB' a b c

theorem c08_equiv : c08 ↔ Blind.c08 := Iff.rfl

theorem c15_equiv : c15 ↔ Blind.c15 := by
  unfold c15 Blind.c15 Blind.Equilateral
  simp only [eP, eOm, s5]
  constructor
  · intro h r hr k
    obtain ⟨a, b, c⟩ := h r hr k
    exact ⟨a, a, b, c⟩
  · intro h r hr k
    obtain ⟨a, -, b, c⟩ := h r hr k
    exact ⟨a, b, c⟩

theorem c17_equiv : c17 ↔ Blind.c17 := by
  unfold c17 Blind.c17
  simp only [ePsi, eOm]

theorem c21_equiv : c21 ↔ Blind.c21 := Iff.rfl

theorem c24_equiv : c24 ↔ Blind.c24 := Iff.rfl

theorem c29_equiv : c29 ↔ Blind.c29 := by
  unfold c29 Blind.c29
  have e1 : ∀ N : ℕ, (∃ m : ℕ, N < ∑ _i ∈ Finset.range m, (1 : ℕ)) ↔ ∃ n : ℕ, N < n • (1 : ℕ) := by
    intro N; simp
  have e2 : (∀ (n : ℕ) (a : ℕ → ℝ), (∀ i, 0 < a i) → (∀ i, a i = a 0) →
      ∏ i ∈ Finset.range n, (a i / a (i + 1)) = 1) ↔
      ∀ a : ℝ, 0 < a → ∀ n : ℕ, 1 ≤ n → (a / a) ^ n = a / a := by
    constructor
    · intro h a ha n _
      have := h n (fun _ => a) (fun _ => ha) (fun _ => rfl)
      simp only [Finset.prod_const, Finset.card_range] at this
      rw [this, div_self ha.ne']
    · intro h n a hpos heq
      have hq : ∀ i ∈ Finset.range n, a i / a (i + 1) = a 0 / a 0 := fun i _ => by rw [heq i, heq (i + 1)]
      rw [Finset.prod_congr rfl hq, Finset.prod_const, Finset.card_range]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [h (a 0) (hpos 0) n hn, div_self (hpos 0).ne']
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨a, b, fun N => (e1 N).1 (c N), e2.1 d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨a, b, fun N => (e1 N).2 (c N), e2.2 d⟩

theorem c31_equiv : c31 ↔ Blind.c31 := by
  have e : ∀ j, Blind.pos 1 j = 3 * j := fun j => by unfold Blind.pos; omega
  unfold c31 Blind.c31
  simp only [e]
  exact Iff.rfl

theorem c32_equiv : c32 ↔ Blind.c32 := by
  have e : ∀ j, Blind.pos 2 j = 1 + 5 * j := fun j => by unfold Blind.pos; omega
  unfold c32 Blind.c32
  simp only [e]
  exact Iff.rfl

theorem c33_equiv : c33 ↔ Blind.c33 := by
  have e : ∀ j, Blind.pos 3 j = 2 + 7 * j := fun j => by unfold Blind.pos; omega
  unfold c33 Blind.c33
  simp only [e]
  exact Iff.rfl

theorem c34_equiv : c34 ↔ Blind.c34 := Iff.rfl

theorem c39_equiv : c39 ↔ Blind.c39 := Iff.rfl

theorem c44_equiv : c44 ↔ Blind.c44 := Iff.rfl

end OldestOpen.Listed.r3u16
