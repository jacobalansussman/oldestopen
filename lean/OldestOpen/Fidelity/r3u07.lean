import OldestOpen.Listed.r3u07a
import OldestOpen.Listed.r3u07b
import OldestOpen.Fidelity.r3u07Blind

/-!
# Unit r3u07: equivalence of the main and the blind statements

For each entry with a definition on both sides that says the same thing and whose translation could be carried
out, `<name>_equiv : OldestOpen.Listed.r3u07.<name> ↔ OldestOpen.Listed.r3u07.Blind.<name>`. Each proof rewrites
one statement into the other (volume formulas, the angle/inner-product dictionary, cube volumes, the reindexing of a
finite sequence); none proves either side on its own.
-/

namespace OldestOpen.Listed.r3u07

open Real EuclideanGeometry MeasureTheory Metric

namespace Fid

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume of the unit ball (a positive real). -/
noncomputable def U : ℝ := (volume (ball (0 : E3) 1)).toReal

lemma U_pos : 0 < U :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

lemma vball (x : E3) {r : ℝ} (hr : 0 < r) : volume (ball x r) = ENNReal.ofReal (r ^ 3 * U) := by
  rw [Measure.addHaar_ball volume x hr.le, finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity), U,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

lemma vcball (x : E3) {r : ℝ} (hr : 0 < r) : volume (closedBall x r) = ENNReal.ofReal (r ^ 3 * U) := by
  rw [Measure.addHaar_closedBall volume x hr.le, finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity), U,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- The blind cube `[0,s]³` has volume `s³`. -/
lemma bcube {s : ℝ} (hs : 0 ≤ s) : Blind.vol (Blind.cube s) = s ^ 3 := by
  have : Blind.cube s = WithLp.ofLp ⁻¹' Set.Icc (0 : Fin 3 → ℝ) (fun _ => s) := by
    ext x; simp [Blind.cube, Set.mem_Icc, Pi.le_def, forall_and]
  rw [Blind.vol, this, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [ENNReal.toReal_ofReal hs]

/-- A cube in the main sense, of side `s`. -/
noncomputable def stdCube (s : ℝ) : Set E3 := (fun v => (0 : E3) + s • (LinearIsometryEquiv.refl ℝ E3) v) '' Hb.std

lemma stdCube_is (s : ℝ) : Hb.IsCube (stdCube s) s := ⟨0, LinearIsometryEquiv.refl ℝ E3, rfl⟩

lemma vstd {s : ℝ} (hs : 0 < s) : volume (stdCube s) = ENNReal.ofReal (s ^ 3) := Hb.vol_cube (stdCube_is s) hs

end Fid

open Fid

theorem c14_equiv : c14 ↔ Blind.c14 := by
  have key : ∀ E M S : Ha.E3, inner ℝ (E - M) (S - M) = 0 ↔ ∠ E M S = π / 2 := by
    intro E M S
    show _ ↔ InnerProductGeometry.angle (E -ᵥ M) (S -ᵥ M) = π / 2
    rw [vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  constructor
  · intro h E S M h1 h2 h3
    exact h E M S h1 (Ne.symm h2) ((key E M S).1 h3)
  · intro h E M S h1 h2 h3
    exact h E S M h1 (Ne.symm h2) ((key E M S).2 h3)

theorem c15_equiv : c15 ↔ Blind.c15 := by
  have e : (29 / 30 * (π / 2) : ℝ) = π / 2 - π / 60 := by ring
  have hp : 0 < π / 2 - π / 60 := by linarith [pi_pos]
  constructor
  · intro h E S M h1 h2
    have hEM : E ≠ M := by
      rintro rfl
      rw [EuclideanGeometry.angle_self_left] at h2
      linarith [pi_pos]
    have hMS : M ≠ S := by
      rintro rfl
      rw [EuclideanGeometry.angle_self_of_ne (Ne.symm hEM)] at h2
      linarith
    exact h E M S hEM hMS h1 (by rw [e]; exact h2)
  · intro h E M S _ _ h1 h2
    exact h E S M h1 (by rw [← e]; exact h2)

theorem c26_equiv : c26 ↔ Blind.c26 := by
  have U0 := U_pos
  constructor
  · intro h G M e r hr h1 h2
    have he : 0 < e := by
      have := (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < 2 * r)).1 (lt_trans (by norm_num) h1)
      linarith
    obtain ⟨k1, k2⟩ := h G M (2 * e) (2 * r) (by positivity) (by positivity) h1 h2
    rw [show 2 * r / 2 = r by ring, show 2 * e / 2 = e by ring, vball _ hr, vball _ he,
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by positivity)] at k1
    rw [show 2 * r / 2 = r by ring, show 2 * e / 2 = e by ring, vball _ hr, vball _ he,
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by positivity)] at k2
    simp only [Blind.vol]
    rw [vcball _ hr, vcball _ he, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have hp : 0 < r ^ 3 * U := by positivity
    exact ⟨(lt_div_iff₀ hp).2 k1, (div_lt_iff₀ hp).2 k2⟩
  · intro h e m D d hD hd h1 h2
    have hD2 : 0 < D / 2 := by positivity
    have hd2 : 0 < d / 2 := by positivity
    have e1 : 2 * (D / 2) / (2 * (d / 2)) = D / d := by ring
    obtain ⟨k1, k2⟩ := h e m (D / 2) (d / 2) hd2 (by rw [e1]; exact h1) (by rw [e1]; exact h2)
    simp only [Blind.vol] at k1 k2
    rw [vcball _ hd2, vcball _ hD2, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at k1 k2
    have hp : 0 < (d / 2) ^ 3 * U := by positivity
    rw [lt_div_iff₀ hp] at k1
    rw [div_lt_iff₀ hp] at k2
    rw [vball _ hd2, vball _ hD2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    exact ⟨(ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 k1,
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 k2⟩

theorem c28_equiv : c28 ↔ Blind.c28 := by
  constructor
  · intro h d g x y hd hg hx hy h1 h2
    subst hg
    have k := h d x y hd hx hy h1 h2 (stdCube d) (stdCube x) (stdCube_is d) (stdCube_is x)
    rw [vstd hx, vstd hd, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at k
    rw [bcube hx.le, bcube hd.le, k]
  · intro h a x y ha hx hy h1 h2 C D hC hD
    have k := h a (2 * a) x y ha rfl hx hy h1 h2
    rw [bcube hx.le, bcube ha.le] at k
    rw [Hb.vol_cube hD hx, Hb.vol_cube hC ha, k, ENNReal.ofReal_mul (by norm_num)]
    simp

theorem c29_equiv : c29 ↔ Blind.c29 := by
  constructor
  · intro h a b ha hb n hn
    obtain ⟨x, h0, h1, h2, h3⟩ := h a b ha hb n hn
    exact ⟨x, h0, h1, fun i _ => h2 i, h3⟩
  · intro h a b ha hb n hn
    obtain ⟨x, h0, h1, h2, h3⟩ := h a b ha hb n hn
    refine ⟨fun i => if i ≤ n + 1 then x i else 1, by simpa using h0, by simpa using h1, ?_, ?_⟩
    · intro i
      show 0 < if i ≤ n + 1 then x i else 1
      split_ifs with hi
      · exact h2 i hi
      · exact one_pos
    · intro i hi
      simp only [show i ≤ n + 1 by omega, show i + 1 ≤ n + 1 by omega, show i + 2 ≤ n + 1 by omega,
        ite_true]
      exact h3 i hi

theorem c37_equiv : c37 ↔ Blind.c37 := by
  constructor
  · intro h
    constructor
    · intro a x y d ha hx hy hd had h1 h2
      have k := (h a x y d ha hx hy hd h1 h2 (stdCube a) (stdCube x) (stdCube_is a) (stdCube_is x)).1 had
      rw [vstd hx, vstd ha, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at k
      rw [bcube hx.le, bcube ha.le, k]
    · intro k a x y d hk ha hx hy hd had h1 h2
      have q := (h a x y d ha hx hy hd h1 h2 (stdCube a) (stdCube x) (stdCube_is a) (stdCube_is x)).2
      rw [vstd hx, vstd ha, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
        div_eq_div_iff (by positivity) hd.ne'] at q
      rw [bcube hx.le, bcube ha.le]
      rw [had] at q ⊢
      have : d * ((k * d) ^ 3 - k * x ^ 3) = 0 := by linear_combination q
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hd.ne'
      · linarith
  · rintro ⟨h1, h2⟩ a x y d ha hx hy hd r1 r2 C D hC hD
    rw [Hb.vol_cube hC ha, Hb.vol_cube hD hx]
    refine ⟨fun had => ?_, ?_⟩
    · have k := h1 a x y d ha hx hy hd had r1 r2
      rw [bcube hx.le, bcube ha.le] at k
      rw [k, ENNReal.ofReal_mul (by norm_num)]
      simp
    · have k := h2 (a / d) a x y d (by positivity) ha hx hy hd (div_mul_cancel₀ a hd.ne').symm r1 r2
      rw [bcube hx.le, bcube ha.le] at k
      rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), k, mul_div_assoc,
        div_self (by positivity), mul_one]

lemma seg_eq (c n : E3) (r s : ℝ) : Blind.seg c r n s = Hb.seg c r n s := rfl

lemma seg_fin' (c n : E3) (r s : ℝ) : volume (Hb.seg c r n s) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (Hb.seg_fin c n r s)) measure_closedBall_lt_top).ne

theorem c44_equiv : c44 ↔ Blind.c44 := by
  constructor
  · intro h c r k hr hk
    obtain ⟨u, s, ⟨-, hu, h1, h2⟩, hv⟩ := h c r k hr hk
    refine ⟨u, s, hu, h1, h2, ?_⟩
    simp only [Blind.vol, seg_eq]
    rw [hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le]
  · intro h c r k hr hk
    obtain ⟨u, s, hu, h1, h2, hv⟩ := h c r k hr hk
    refine ⟨u, s, ⟨hr, hu, h1, h2⟩, ?_⟩
    simp only [Blind.vol, seg_eq] at hv
    rw [← ENNReal.ofReal_toReal (seg_fin' c u r s), hv, ENNReal.ofReal_mul hk.le,
      ENNReal.ofReal_toReal (seg_fin' c (-u) r (-s))]

namespace Fid

lemma huu {u : E3} (hu : ‖u‖ = 1) : inner ℝ u u = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, hu]; norm_num

lemma diskSmul (O n : E3) (ρ a : ℝ) (ha : a ≠ 0) : Blind.disk O (a • n) ρ = Blind.disk O n ρ := by
  ext y; simp [Blind.disk, real_inner_smul_right, ha]

/-- The main right cone is the blind cone over its base disk with vertex at the top. -/
lemma coneEq {O u : E3} {h ρ : ℝ} (hu : ‖u‖ = 1) (hh : 0 < h) (hρ : 0 ≤ ρ) :
    Hb.cone O u h ρ = Blind.coneOver (O + h • u) (Blind.disk O u ρ) := by
  have h1 := huu hu
  ext x
  constructor
  · rintro ⟨ht0, hth, hw⟩
    set t := inner ℝ (x - O) u with ht
    set w := (x - O) - t • u with hwdef
    have hwu : inner ℝ w u = 0 := by
      rw [hwdef, inner_sub_left, real_inner_smul_left, h1, mul_one, ← ht, sub_self]
    have hx : x = O + t • u + w := by rw [hwdef]; abel
    show ∃ y ∈ Blind.disk O u ρ, ∃ s ∈ Set.Icc (0 : ℝ) 1, x = O + h • u + s • (y - (O + h • u))
    by_cases hs : t = h
    · have hw' : ‖w‖ ≤ 0 := by rw [hs, div_self hh.ne', sub_self, mul_zero] at hw; exact hw
      have hw0 : w = 0 := norm_le_zero_iff.1 hw'
      refine ⟨O, ⟨by simp, by simpa using hρ⟩, 0, ⟨le_refl _, zero_le_one⟩, ?_⟩
      rw [hx, hw0, hs]; simp
    · set s := 1 - t / h with hsdef
      have hs0 : 0 < s := by
        have : t < h := lt_of_le_of_ne hth hs
        rw [hsdef, sub_pos, div_lt_one hh]; exact this
      refine ⟨O + s⁻¹ • w, ⟨?_, ?_⟩, s, ⟨hs0.le, ?_⟩, ?_⟩
      · show inner ℝ (O + s⁻¹ • w - O) u = 0
        rw [add_sub_cancel_left, real_inner_smul_left, hwu, mul_zero]
      · show dist (O + s⁻¹ • w) O ≤ ρ
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0,
          inv_mul_le_iff₀ hs0, mul_comm]
        exact hw
      · rw [hsdef]; have := div_nonneg ht0 hh.le; linarith
      · have e1 : s • ((O + s⁻¹ • w) - (O + h • u)) = w - (s * h) • u := by
          rw [show (O + s⁻¹ • w) - (O + h • u) = s⁻¹ • w - h • u by abel, smul_sub, smul_smul, smul_smul,
            mul_inv_cancel₀ hs0.ne', one_smul]
        have ht' : t = h - s * h := by rw [hsdef]; field_simp; ring
        rw [e1, hx, ht']
        module
  · rintro ⟨y, ⟨hy1, hy2⟩, s, ⟨hs0, hs1⟩, rfl⟩
    have hx : O + h • u + s • (y - (O + h • u)) - O = ((1 - s) * h) • u + s • (y - O) := by module
    have ht : inner ℝ (O + h • u + s • (y - (O + h • u)) - O) u = (1 - s) * h := by
      rw [hx, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, hy1]; ring
    show 0 ≤ _ ∧ _ ≤ h ∧ _
    refine ⟨?_, ?_, ?_⟩
    · rw [ht]; nlinarith
    · rw [ht]; nlinarith
    · rw [ht, hx]
      have e2 : ((1 - s) * h) • u + s • (y - O) - ((1 - s) * h) • u = s • (y - O) := by abel
      have e3 : 1 - (1 - s) * h / h = s := by field_simp; ring
      rw [e2, e3, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, ← dist_eq_norm, mul_comm ρ]
      exact mul_le_mul_of_nonneg_left hy2 hs0

/-- The main right cylinder is the blind cylinder. -/
lemma cylEq {O u : E3} {h ρ : ℝ} (hu : ‖u‖ = 1) (hh : 0 < h) :
    Hb.cyl O u h ρ = Blind.cylinder (O + h • u) O ρ := by
  have h1 := huu hu
  have hv : O + h • u - O = h • u := by abel
  ext x
  constructor
  · rintro ⟨ht0, hth, hw⟩
    set t := inner ℝ (x - O) u with ht
    set w := (x - O) - t • u with hwdef
    have hwu : inner ℝ w u = 0 := by
      rw [hwdef, inner_sub_left, real_inner_smul_left, h1, mul_one, ← ht, sub_self]
    show ∃ y ∈ Blind.disk O (O + h • u - O) ρ, ∃ τ ∈ Set.Icc (0 : ℝ) 1, x = y + τ • (O + h • u - O)
    rw [hv, diskSmul _ _ _ _ hh.ne']
    refine ⟨O + w, ⟨?_, ?_⟩, t / h, ⟨div_nonneg ht0 hh.le, (div_le_one hh).2 hth⟩, ?_⟩
    · show inner ℝ (O + w - O) u = 0
      rw [add_sub_cancel_left, hwu]
    · show dist (O + w) O ≤ ρ
      rw [dist_eq_norm, add_sub_cancel_left]; exact hw
    · rw [smul_smul, div_mul_cancel₀ t hh.ne', hwdef]; abel
  · rintro ⟨y, ⟨hy1, hy2⟩, τ, ⟨hs0, hs1⟩, rfl⟩
    rw [hv] at hy1 ⊢
    have hyu : inner ℝ (y - O) u = 0 := by
      rw [real_inner_smul_right] at hy1; exact (mul_eq_zero.1 hy1).resolve_left hh.ne'
    have hx : y + τ • (h • u) - O = (τ * h) • u + (y - O) := by module
    have ht : inner ℝ (y + τ • (h • u) - O) u = τ * h := by
      rw [hx, inner_add_left, real_inner_smul_left, h1, hyu]; ring
    show 0 ≤ _ ∧ _ ≤ h ∧ _
    refine ⟨?_, ?_, ?_⟩
    · rw [ht]; positivity
    · rw [ht]; nlinarith
    · rw [ht, hx, add_sub_cancel_left, ← dist_eq_norm]; exact hy2

lemma transfer {S : Set E3} (c : E3) {r : ℝ} (hr : 0 < r) :
    volume (ball c r) = volume S ↔ Blind.vol (closedBall c r) = Blind.vol S := by
  have U0 := U_pos
  simp only [Blind.vol]
  rw [vball c hr, vcball c hr, ENNReal.toReal_ofReal (by positivity)]
  constructor
  · intro h; rw [← h, ENNReal.toReal_ofReal (by positivity)]
  · intro h
    have hpos : 0 < (volume S).toReal := by rw [← h]; positivity
    have hfin : volume S ≠ ⊤ := fun ht => by rw [ht] at hpos; simp at hpos
    rw [← ENNReal.ofReal_toReal hfin, ← h]

end Fid

theorem c43_equiv : c43 ↔ Blind.c43 := by
  constructor
  · intro h V O ρ hVO hρ
    have hh : 0 < ‖V - O‖ := norm_pos_iff.2 (sub_ne_zero.2 hVO)
    set u := ‖V - O‖⁻¹ • (V - O) with hudef
    have hu : ‖u‖ = 1 := by rw [hudef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hh.ne']
    have hV : O + ‖V - O‖ • u = V := by
      rw [hudef, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]; abel
    have hn : V - O = ‖V - O‖ • u := by rw [hudef, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    obtain ⟨⟨c, r, hr, hc⟩, ⟨c', r', hr', hc'⟩⟩ := h O u ‖V - O‖ ρ hu hh hρ
    rw [coneEq hu hh hρ.le, hV] at hc
    rw [cylEq hu hh, hV] at hc'
    refine ⟨⟨c, r, hr, ?_⟩, ⟨c', r', hr', (transfer c' hr').1 hc'⟩⟩
    rw [hn, diskSmul _ _ _ _ hh.ne']
    · exact (transfer c hr).1 hc
  · intro h O u hgt ρ hu hh hρ
    have hne : O + hgt • u ≠ O := by
      intro he
      have : hgt • u = 0 := by
        have := congrArg (· - O) he; simpa using this
      rcases smul_eq_zero.1 this with h0 | h0
      · exact hh.ne' h0
      · rw [h0, norm_zero] at hu; exact zero_ne_one hu
    obtain ⟨⟨c, r, hr, hc⟩, ⟨c', r', hr', hc'⟩⟩ := h (O + hgt • u) O ρ hne hρ
    rw [show O + hgt • u - O = hgt • u by abel, diskSmul _ _ _ _ hh.ne'] at hc
    refine ⟨⟨c, r, hr, ?_⟩, ⟨c', r', hr', ?_⟩⟩
    · rw [coneEq hu hh hρ.le]; exact (transfer c hr).2 hc
    · rw [cylEq hu hh]; exact (transfer c' hr').2 hc'

theorem c48_equiv : c48 ↔ Blind.c48 := by
  have key : ∀ (c u : E3) (r s : ℝ), ‖u‖ = 1 → -r < s → s < r →
      Hb.cone (c + s • u) u (r - s) (Real.sqrt (r ^ 2 - s ^ 2)) =
        Blind.coneOver (c + r • u) (Blind.disk (c + s • u) u (Real.sqrt (r ^ 2 - s ^ 2))) := by
    intro c u r s hu h1 h2
    rw [coneEq hu (by linarith) (Real.sqrt_nonneg _)]
    congr 1; module
  have fin : ∀ (c u : E3) (r s : ℝ), ‖u‖ = 1 → -r < s → s < r →
      volume (Hb.cone (c + s • u) u (r - s) (Real.sqrt (r ^ 2 - s ^ 2))) ≠ ⊤ := by
    intro c u r s hu h1 h2
    have hρ : 0 < Real.sqrt (r ^ 2 - s ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    exact (lt_of_le_of_lt (measure_mono (Hb.cone_bdd hu (by linarith) hρ)) measure_closedBall_lt_top).ne
  constructor
  · intro h c r k hr hk
    obtain ⟨u, s, ⟨-, hu, h1, h2⟩, hv⟩ := h c r k hr hk
    refine ⟨u, s, hu, h1, h2, ?_⟩
    simp only [Blind.vol, seg_eq]
    rw [← key c u r s hu h1 h2, hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  · intro h c r k hr hk
    obtain ⟨u, s, hu, h1, h2, hv⟩ := h c r k hr hk
    refine ⟨u, s, ⟨hr, hu, h1, h2⟩, ?_⟩
    simp only [Blind.vol, seg_eq] at hv
    rw [← key c u r s hu h1 h2] at hv
    rw [← ENNReal.ofReal_toReal (seg_fin' c u r s), hv, ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_toReal (fin c u r s hu h1 h2)]

theorem c02_equiv : c02 ↔ Blind.c02 := Iff.rfl

theorem c09_equiv : c09 ↔ Blind.c09 := Iff.rfl

theorem c10_equiv : c10 ↔ Blind.c10 := Iff.rfl

theorem c11_equiv : c11 ↔ Blind.c11 := Iff.rfl

theorem c18_equiv : c18 ↔ Blind.c18 := Iff.rfl

theorem c24_equiv : c24 ↔ Blind.c24 := Iff.rfl

theorem c25_equiv : c25 ↔ Blind.c25 := Iff.rfl

theorem c35_equiv : c35 ↔ Blind.c35 := Iff.rfl

theorem c39_equiv : c39 ↔ Blind.c39 := Iff.rfl

namespace Fid

/-- A map multiplying all distances by `k > 0` is `v ↦ p + k • L v` with `L` a linear isometry (an isometry of a
strictly convex space is affine). -/
lemma simConv {X Y : Set E3} (h : Blind.Similar X Y) : Hb.Similar X Y := by
  obtain ⟨k, hk, f, hf, rfl⟩ := h
  have hg : Isometry (fun x => k⁻¹ • f x) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_smul₀, hf, Real.norm_eq_abs, abs_inv, abs_of_pos hk, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  set g := hg.affineIsometryOfStrictConvexSpace
  have hgf : ∀ x, g x = k⁻¹ • f x := fun x => congrFun hg.coe_affineIsometryOfStrictConvexSpace x
  refine ⟨k, k • g 0, g.linearIsometry.toLinearIsometryEquiv rfl, hk, ?_⟩
  apply Set.image_congr
  intro v _
  have h1 : g v = g.linearIsometry v + g 0 := by simpa using g.map_vadd 0 v
  have h2 : f v = k • g v := by rw [hgf, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  rw [h2, h1, smul_add, add_comm]
  rfl

end Fid

theorem c46_equiv : c46 ↔ Blind.c46 := by
  constructor
  · rintro h X₁ X₂ ⟨c₁, r₁, n₁, s₁, hr₁, hn₁, a₁, b₁, rfl⟩ ⟨c₂, r₂, n₂, s₂, hr₂, hn₂, a₂, b₂, rfl⟩
    obtain ⟨c, u, r, k, ⟨hr, hu, ha, hb⟩, ⟨κ, p, L, hκ, hsim⟩, hv⟩ :=
      h c₁ n₁ c₂ n₂ r₁ s₁ r₂ s₂ ⟨hr₁, hn₁, a₁, b₁⟩ ⟨hr₂, hn₂, a₂, b₂⟩
    refine ⟨Hb.seg c r u k, ⟨c, r, u, k, hr, hu, ha, hb, rfl⟩,
      ⟨κ, hκ, fun v => p + κ • L v, fun x y => ?_, hsim.symm⟩, congrArg ENNReal.toReal hv⟩
    rw [dist_add_left, dist_smul₀, L.dist_map, Real.norm_eq_abs, abs_of_pos hκ]
  · intro h c₁ u₁ c₂ u₂ r₁ k₁ r₂ k₂ ⟨hr₁, hu₁, a₁, b₁⟩ ⟨hr₂, hu₂, a₂, b₂⟩
    obtain ⟨X, ⟨c, r, n, s, hr, hn, ha, hb, rfl⟩, hsim, hv⟩ := h (Blind.seg c₁ r₁ u₁ k₁) (Blind.seg c₂ r₂ u₂ k₂)
      ⟨c₁, r₁, u₁, k₁, hr₁, hu₁, a₁, b₁, rfl⟩ ⟨c₂, r₂, u₂, k₂, hr₂, hu₂, a₂, b₂, rfl⟩
    refine ⟨c, n, r, s, ⟨hr, hn, ha, hb⟩, Fid.simConv hsim, ?_⟩
    simp only [Blind.vol] at hv
    rw [← ENNReal.ofReal_toReal (seg_fin' c n r s), ← ENNReal.ofReal_toReal (seg_fin' c₁ u₁ r₁ k₁)]
    exact congrArg ENNReal.ofReal hv

end OldestOpen.Listed.r3u07
