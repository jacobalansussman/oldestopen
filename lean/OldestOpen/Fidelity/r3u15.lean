import OldestOpen.Listed.r3u15a
import OldestOpen.Listed.r3u15b
import OldestOpen.Fidelity.r3u15Blind

/-!
# Fidelity check, unit r3u15: main statements vs blind statements.
-/

set_option linter.style.longLine false

namespace OldestOpen.Listed.r3u15

open OldestOpen.Euclid MeasureTheory Set Real

namespace Fid

abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma circlePt_dist (O : Pt) {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    dist (Blind.circlePt O r a) (Blind.circlePt O r b) = 2 * r * |Real.sin ((a - b) / 2)| := by
  obtain ⟨x, y, rfl, rfl⟩ : ∃ x y : ℝ, a = x + y ∧ b = x - y :=
    ⟨(a + b) / 2, (a - b) / 2, by ring, by ring⟩
  have hy : (x + y - (x - y)) / 2 = y := by ring
  rw [hy, EuclideanSpace.dist_eq]
  have h2 : 2 * r * |Real.sin y| = √((2 * r * Real.sin y) ^ 2) := by
    rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * r)]
  rw [h2]
  congr 1
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs, Blind.circlePt, Real.cos_add, Real.cos_sub,
    Real.sin_add, Real.sin_sub]
  linear_combination (4 * r ^ 2 * Real.sin y ^ 2) * Real.sin_sq_add_cos_sq x

lemma circlePt_lip (O : Pt) {r : ℝ} (hr : 0 ≤ r) :
    LipschitzWith (Real.toNNReal r) (Blind.circlePt O r) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [circlePt_dist O hr, Real.coe_toNNReal _ hr, Real.dist_eq]
  have h := Real.abs_sin_le_abs (x := (a - b) / 2)
  rw [abs_div, abs_two] at h
  nlinarith

lemma circ_ge (O : Pt) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (hn : 2 ≤ n) :
    ENNReal.ofReal (n * (2 * r * Real.sin (π / n))) ≤
      eVariationOn (Blind.circlePt O r) (Icc 0 (2 * π)) := by
  set u : ℕ → ℝ := fun i => 2 * π * (min i n : ℕ) / n with hu_def
  have hn0 : (0:ℝ) < n := by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have hu : Monotone u := by
    intro i j hij
    simp only [u]
    have : ((min i n : ℕ) : ℝ) ≤ (min j n : ℕ) := by exact_mod_cast min_le_min_right n hij
    have hp := Real.pi_pos
    gcongr
  have us : ∀ i, u i ∈ Icc 0 (2 * π) := by
    intro i
    simp only [u, mem_Icc]
    have h1 : ((min i n : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_right i n
    have hp := Real.pi_pos
    constructor
    · positivity
    · rw [div_le_iff₀ hn0]; nlinarith
  refine le_trans (le_of_eq ?_) (eVariationOn.sum_le (f := Blind.circlePt O r) (n := n) hu us)
  rw [Finset.sum_congr rfl (g := fun _ => ENNReal.ofReal (2 * r * Real.sin (π / n)))]
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul hn0.le,
      ENNReal.ofReal_natCast]
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [edist_dist, circlePt_dist O hr]
    congr 1
    have e1 : min (i + 1) n = i + 1 := min_eq_left hi
    have e2 : min i n = i := min_eq_left hi.le
    simp only [u, e1, e2]
    have : (2 * π * ((i + 1 : ℕ) : ℝ) / n - 2 * π * (i : ℝ) / n) / 2 = π / n := by
      push_cast; field_simp; ring
    rw [this, abs_of_nonneg]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n)))

/-- The curve length of a circle of radius `r` is `2 π r`. -/
lemma circ_eq (O : Pt) {r : ℝ} (hr : 0 ≤ r) : Blind.circumference O r = 2 * π * r := by
  have hup : eVariationOn (Blind.circlePt O r) (Icc 0 (2 * π)) ≤ ENNReal.ofReal (2 * π * r) := by
    have h1 := ((circlePt_lip O hr).lipschitzOnWith (s := univ)).comp_eVariationOn_le
      (g := id) (s := Icc 0 (2 * π)) (mapsTo_univ _ _)
    have h2 : eVariationOn (id : ℝ → ℝ) (Icc 0 (2 * π)) ≤ ENNReal.ofReal (2 * π - 0) := by
      have := le_of_eq <| (monotoneOn_id (s := Icc (0:ℝ) (2 * π))).eVariationOn_eq (a := 0) (b := 2 * π)
        ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩
      rwa [inter_self] at this
    calc eVariationOn (Blind.circlePt O r) (Icc 0 (2 * π))
        = eVariationOn (Blind.circlePt O r ∘ id) (Icc 0 (2 * π)) := rfl
      _ ≤ _ := h1
      _ ≤ (Real.toNNReal r : ENNReal) * ENNReal.ofReal (2 * π - 0) := by gcongr
      _ = ENNReal.ofReal (2 * π * r) := by
        rw [sub_zero, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hr, ← ENNReal.ofReal_mul hr]
        congr 1; ring
  have hfin : eVariationOn (Blind.circlePt O r) (Icc 0 (2 * π)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  show (eVariationOn (Blind.circlePt O r) (Icc 0 (2 * π))).toReal = _
  apply le_antisymm
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) hup
  · rcases hr.eq_or_lt with rfl | hr'
    · simp
    by_contra hlt
    push Not at hlt
    set V := (eVariationOn (Blind.circlePt O r) (Icc 0 (2 * π))).toReal with hV
    have hd : 0 < 2 * π * r - V := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (r * π ^ 3 / (3 * (2 * π * r - V))))
    have hn2 : (2:ℝ) ≤ n := le_trans (le_max_left _ _) hn.le
    have hn2' : 2 ≤ n := by exact_mod_cast hn2
    have hn0 : (0:ℝ) < n := by linarith
    have h1 : n * (2 * r * Real.sin (π / n)) ≤ V :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).1 (circ_ge O hr n hn2')
    have h2 := Real.sin_gt_sub_cube (x := π / n) (by positivity)
    have h3 : r * π ^ 3 / (3 * (2 * π * r - V)) < n := lt_of_le_of_lt (le_max_right _ _) hn
    rw [div_lt_iff₀ (by positivity)] at h3
    have key : n * (2 * r * (π / n - (π / n) ^ 3 / 6)) = 2 * π * r - r * π ^ 3 / (3 * n ^ 2) := by
      field_simp; ring
    have h4 : n * (2 * r * (π / n - (π / n) ^ 3 / 6)) ≤ V :=
      le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2.le (by positivity)) hn0.le) h1
    have h5 : 2 * π * r - V ≤ r * π ^ 3 / (3 * n ^ 2) := by linarith
    rw [le_div_iff₀ (by positivity)] at h5
    have h6 : (2 * π * r - V) * n * 2 ≤ (2 * π * r - V) * n * n :=
      mul_le_mul_of_nonneg_left hn2 (by positivity)
    nlinarith

lemma ball_cb (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.ball O r) = area (Metric.closedBall O r) := by
  rw [Hb.area_ball O hr, Ha.area_disk O hr]

lemma rect_eq (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b : ℝ) : Ha.rect f a b = f '' Blind.rectR a b := by
  unfold Ha.rect Blind.rectR
  congr 1; ext q; simp [and_assoc]

lemma vb (Φ : E3 ≃ᵃⁱ[ℝ] E3) {h : ℝ} (hh : 0 < h) (c₀ c₁ : ℝ → ℝ) (hc₀ : Continuous c₀)
    (hc₁ : Continuous c₁) {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) (hv₀ : 0 ≤ v₀)
    (hv₁ : 0 ≤ v₁) :
    Ha.vol (Ha.solid Φ h (fun z => Ha.box (c₀ z) (c₁ z) (Ha.lin u₀ u₁ h z) (Ha.lin v₀ v₁ h z))) =
      Ha.vol (Ha.solid Φ h (fun z => Ha.box 0 0 (Ha.lin u₀ u₁ h z) (Ha.lin v₀ v₁ h z))) :=
  (Ha.vol_box Φ hh c₀ c₁ hc₀ hc₁ _ _ _ _ hu₀ hu₁ hv₀ hv₁).trans
    (Ha.vol_box Φ hh (fun _ => 0) (fun _ => 0) continuous_const continuous_const _ _ _ _ hu₀ hu₁ hv₀ hv₁).symm

lemma vr (Φ : E3 ≃ᵃⁱ[ℝ] E3) {h : ℝ} (hh : 0 < h) (c : ℝ → Pt) (hc : Continuous c) {ρ₀ ρ₁ : ℝ}
    (h₀ : 0 ≤ ρ₀) (h₁ : 0 ≤ ρ₁) :
    Ha.vol (Ha.solid Φ h (fun z => Metric.closedBall (c z) (Ha.lin ρ₀ ρ₁ h z))) =
      Ha.vol (Ha.solid Φ h (fun z => Metric.closedBall (0 : Pt) (Ha.lin ρ₀ ρ₁ h z))) :=
  (Ha.vol_round Φ hh c hc ρ₀ ρ₁ h₀ h₁).trans
    (Ha.vol_round Φ hh (fun _ => 0) continuous_const ρ₀ ρ₁ h₀ h₁).symm

lemma hbv {O u v : Pt} (hON : Hb.ON u v) {L₀ W₀ L₁ W₁ h : ℝ} (hh : 0 < h) (h0 : 0 ≤ L₀)
    (h1 : 0 ≤ W₀) (h2 : 0 ≤ L₁) (h3 : 0 ≤ W₁) (Φ : E3 ≃ᵃⁱ[ℝ] E3) :
    Hb.vol (Hb.solid O u v L₀ W₀ L₁ W₁ h) =
      Ha.vol (Ha.solid Φ h (fun z => Ha.box 0 0 (Ha.lin L₀ L₁ h z) (Ha.lin W₀ W₁ h z))) := by
  rw [Hb.vol_solid hON hh h0 h1 h2 h3]
  exact (Ha.vol_box Φ hh (fun _ => 0) (fun _ => 0) continuous_const continuous_const _ _ _ _
    h0 h2 h1 h3).symm

lemma stack_eq (f : E3 ≃ᵃⁱ[ℝ] E3) (w₁ l₁ w₂ l₂ h : ℝ) :
    f '' Blind.stack w₁ l₁ w₂ l₂ h =
      Ha.solid f h (fun z => Ha.box 0 0 (Ha.lin l₁ l₂ h z) (Ha.lin w₁ w₂ h z)) := by
  unfold Ha.solid; congr 1; ext p
  simp [Blind.stack, Ha.box, Ha.lin, and_assoc]

lemma wall_eq (f : E3 ≃ᵃⁱ[ℝ] E3) (a b L h : ℝ) :
    f '' Blind.wallR a b L h =
      Ha.solid f h (fun z => Ha.box (L / 2) 0 (Ha.lin L L h z) (Ha.lin b a h z)) := by
  unfold Ha.solid; congr 1; ext p
  simp [Blind.wallR, Ha.box, Ha.lin, abs_le]
  tauto

lemma cuboid_eq (f : E3 ≃ᵃⁱ[ℝ] E3) (w l h : ℝ) :
    f '' Blind.cuboid w l h =
      Ha.solid f h (fun z => Ha.box (w / 2) (l / 2) (Ha.lin w w h z) (Ha.lin l l h z)) := by
  unfold Ha.solid; congr 1; ext p
  simp [Blind.cuboid, Ha.box, Ha.lin, abs_le]
  tauto

lemma circFrustum_eq (f : E3 ≃ᵃⁱ[ℝ] E3) {r₁ r₂ h : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (hh : 0 < h) :
    f '' Blind.circFrustum r₁ r₂ h = Ha.solid f h (fun z => Metric.closedBall (0 : Pt) (Ha.lin r₁ r₂ h z)) := by
  unfold Ha.solid; congr 1; ext p
  simp [Blind.circFrustum, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨⟨a, b⟩, ?_⟩
    have hl := Ha.lin_nonneg h₁ h₂ hh ⟨a, b⟩
    rw [← Real.sqrt_sq hl]
    exact Real.sqrt_le_sqrt (by simpa [Ha.lin] using c)
  · rintro ⟨⟨a, b⟩, c⟩
    refine ⟨a, b, ?_⟩
    have e : p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 = (√(p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2)) ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm
    rw [e]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) c 2
    simpa [Ha.lin] using this

lemma sqPerim_eq (f : Pt ≃ᵃⁱ[ℝ] Pt) (s k : ℝ) (h : 0 ≤ s + 2 * k) : Blind.sqPerim f s k = 4 * (s + 2 * k) := by
  unfold Blind.sqPerim
  simp only [AffineIsometryEquiv.dist_map, Fin.sum_univ_four]
  have r0 : finRotate 4 0 = 1 := rfl
  have r1 : finRotate 4 1 = 2 := rfl
  have r2 : finRotate 4 2 = 3 := rfl
  have r3 : finRotate 4 3 = 0 := rfl
  simp [r0, r1, r2, r3, Blind.sqC, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, show -k - (s + k) = -(s + 2 * k) by ring,
    show s + k + k = s + 2 * k by ring, abs_neg, abs_of_nonneg h]
  ring

lemma trapR_area (a b L e : ℝ) :
    area (Blind.trapR a b L e) = area (Ha.trap (AffineIsometryEquiv.refl ℝ Pt) L 0 e a (e + b)) := by
  have hON : Hb.ON !₂[0, 1] !₂[1, 0] := by simp [Hb.ON]
  have hs : Blind.trapR a b L e = {p : Pt | (fun s t => s ∈ Icc 0 L ∧ Ha.lin 0 e L s ≤ t ∧ t ≤ Ha.lin a (e + b) L s)
      (Hb.co 0 !₂[0, 1] p) (Hb.co 0 !₂[1, 0] p)} := by
    ext p; simp [Blind.trapR, Hb.co, Ha.lin]
    have key : e * p.ofLp 1 / L + a + (b - a) * p.ofLp 1 / L = a + (e + b - a) * p.ofLp 1 / L := by ring
    rw [key]; tauto
  rw [hs, Hb.frame_eq (O := 0) hON (fun s t => s ∈ Icc 0 L ∧ Ha.lin 0 e L s ≤ t ∧ t ≤ Ha.lin a (e + b) L s), Ha.trap, OldestOpen.Archimedes.QP.area_image_frame]
  unfold area
  rw [Euclid.BookI.Prop39to42Aux.volume_aff_image, Hb.abs_cross hON, ENNReal.ofReal_one, one_mul]

lemma trapR_hb (a b L : ℝ) :
    Blind.trapR a b L ((a - b) / 2) = Hb.trap !₂[a / 2, 0] !₂[0, 1] !₂[1, 0] a b L := by
  ext p; simp [Blind.trapR, Hb.trap, Hb.co, abs_le]
  intro _ _
  rw [show (a - b) / 2 * p.ofLp 1 / L + a + (b - a) * p.ofLp 1 / L =
      (a + (b - a) * p.ofLp 1 / L) / 2 + a / 2 by ring,
    show (a - b) / 2 * p.ofLp 1 / L = a / 2 - (a + (b - a) * p.ofLp 1 / L) / 2 by ring]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma wall_bridge (Φ : E3 ≃ᵃⁱ[ℝ] E3) {H : ℝ} (hH : 0 < H) (m L a b : ℝ) (hL : 0 < L) (ha : 0 < a)
    (hb : 0 < b) :
    Ha.vol (Ha.solid Φ H (fun z => Ha.box 0 (m * z / H) L (Ha.lin b a H z))) =
      Ha.vol (Ha.solid Φ H (fun z => Ha.box (L / 2) 0 (Ha.lin L L H z) (Ha.lin b a H z))) := by
  have e : (fun z => Ha.box 0 (m * z / H) L (Ha.lin b a H z)) =
      (fun z => Ha.box 0 (m * z / H) (Ha.lin L L H z) (Ha.lin b a H z)) := by
    funext z; simp [Ha.lin]
  rw [e]
  exact (vb Φ hH (fun _ => 0) (fun z => m * z / H) continuous_const (by fun_prop) hL.le hL.le hb.le
    ha.le).trans (vb Φ hH (fun _ => L / 2) (fun _ => 0) continuous_const continuous_const hL.le hL.le
    hb.le ha.le).symm

lemma trap_norm (f : Pt ≃ᵃⁱ[ℝ] Pt) {L l₀ l₁ r₀ r₁ : ℝ} (hL : 0 < L) (h0 : l₀ ≤ r₀) (h1 : l₁ ≤ r₁) :
    area (Ha.trap f L l₀ l₁ r₀ r₁) =
      area (Ha.trap (AffineIsometryEquiv.refl ℝ Pt) L 0 (l₁ - l₀) (r₀ - l₀) (r₁ - l₀)) := by
  rw [Ha.area_trap f hL h0 h1, Ha.area_trap _ hL (by linarith) (by linarith)]
  ring

lemma ON' : Hb.ON !₂[0, 1] !₂[1, 0] := by simp [Hb.ON]

lemma dist_mid (f : Pt ≃ᵃⁱ[ℝ] Pt) (a L : ℝ) (hL : 0 ≤ L) : dist (f !₂[a / 2, 0]) (f !₂[a / 2, L]) = L := by
  rw [f.dist_map, EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hL]

lemma hbtrap {O u v : Pt} (hON : Hb.ON u v) {a b l : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    area (Hb.trap O u v a b l) = area (Hb.trap !₂[a / 2, 0] !₂[0, 1] !₂[1, 0] a b l) := by
  rw [Hb.area_trap hON ha hb hl, Hb.area_trap ON' ha hb hl]

end Fid

open Fid OldestOpen.Archimedes.QP

theorem c02_equiv : c02 ↔ Blind.c02 := by
  constructor
  · intro H f a b ha hb
    have hab : area (f '' Blind.rectR a b) = a * b := by
      have hk1 : (⌊a / 240⌋₊ : ℝ) ≤ a / 240 := Nat.floor_le (by positivity)
      have hk2 : a / 240 < ⌊a / 240⌋₊ + 1 := Nat.lt_floor_add_one _
      have := (H f a b ha hb).1 ⌊a / 240⌋₊ (a - 240 * ⌊a / 240⌋₊) (by ring) (by linarith) (by linarith)
      rw [rect_eq] at this
      rw [this]; ring
    refine ⟨hab, fun h => ?_, fun h => ?_⟩ <;> rw [hab] <;> subst h <;> ring
  · intro H f a b ha hb
    have hab := (H f a b ha hb).1
    rw [rect_eq, hab]
    refine ⟨fun k r hk _ _ => ?_, fun k r hk _ _ => ?_⟩ <;> subst hk <;> ring

theorem c03_equiv : c03 ↔ Blind.c03 := by
  unfold c03 Blind.c03
  refine forall_congr' fun O => forall_congr' fun r => forall_congr' fun hr => ?_
  rw [circ_eq O hr.le]

theorem c04_equiv : c04 ↔ Blind.c04 := by
  unfold c04 Blind.c04
  refine forall_congr' fun O => forall_congr' fun r => forall_congr' fun hr => ?_
  rw [circ_eq O hr.le]

theorem c05_equiv : c05 ↔ Blind.c05 := by
  unfold c05 Blind.c05
  refine forall_congr' fun O => forall_congr' fun r => forall_congr' fun hr => ?_
  rw [circ_eq O hr.le]

theorem c06_equiv : c06 ↔ Blind.c06 := by
  unfold c06 Blind.c06
  refine forall_congr' fun O => forall_congr' fun r => forall_congr' fun hr => ?_
  rw [circ_eq O hr.le]

theorem c07_equiv : c07 ↔ Blind.c07 := Iff.rfl

theorem c11_equiv : c11 ↔ Blind.c11 := by
  constructor
  · intro H f r h hr hh
    have e := vr f hh (fun z => (z / h) • (0 : Pt)) (by fun_prop) hr.le le_rfl
    have := H f h r 0 hh hr
    rw [circFrustum_eq f hr.le le_rfl hh, show Blind.circ r = 2 * π * r from circ_eq 0 hr.le]
    exact e.symm.trans this
  · intro H Φ h r m hh hr
    have e := vr Φ hh (fun z => (z / h) • m) (by fun_prop) hr.le le_rfl
    have := H Φ r h hr hh
    rw [circFrustum_eq Φ hr.le le_rfl hh, show Blind.circ r = 2 * π * r from circ_eq 0 hr.le] at this
    exact e.trans this

theorem c14_equiv : c14 ↔ Blind.c14 := by
  constructor
  · intro H f a b L h ha hb hL hh
    rw [wall_eq]
    exact (wall_bridge f hh 0 L a b hL ha hb).symm.trans (H f h L a b 0 hh hL ha hb)
  · intro H Φ h L a b m hh hL ha hb
    have := H Φ a b L h ha hb hL hh
    rw [wall_eq] at this
    exact (wall_bridge Φ hh m L a b hL ha hb).trans this

theorem c15_equiv : c15 ↔ Blind.c15 := by
  constructor
  · intro H f w₁ l₁ w₂ l₂ h hw₁ hl₁ hw₂ hl₂ hh
    rw [stack_eq]
    exact (vb f hh (fun z => 0 * z / h) (fun z => 0 * z / h) (by fun_prop) (by fun_prop) hl₁.le hl₂.le
      hw₁.le hw₂.le).symm.trans (H f h l₂ w₂ l₁ w₁ 0 0 hh hl₂ hw₂ hl₁ hw₁)
  · intro H Φ h tl tw bl bw m₀ m₁ hh htl htw hbl hbw
    have := H Φ bw bl tw tl h hbw hbl htw htl hh
    rw [stack_eq] at this
    exact (vb Φ hh (fun z => m₀ * z / h) (fun z => m₁ * z / h) (by fun_prop) (by fun_prop) hbl.le htl.le
      hbw.le htw.le).trans this

theorem c16_equiv : c16 ↔ Blind.c16 := by
  constructor
  · intro H f w₁ l₁ l₂ h hw hl₁ hl₂ hh
    rw [stack_eq]
    exact (vb f hh (fun z => 0 * z / h) (fun z => 0 * z / h) (by fun_prop) (by fun_prop) hl₁.le hl₂.le
      hw.le le_rfl).symm.trans (H f h l₂ l₁ w₁ 0 0 hh hl₂ hl₁ hw)
  · intro H Φ h tl bl bw m₀ m₁ hh htl hbl hbw
    have := H Φ bw bl tl h hbw hbl htl hh
    rw [stack_eq] at this
    exact (vb Φ hh (fun z => m₀ * z / h) (fun z => m₁ * z / h) (by fun_prop) (by fun_prop) hbl.le htl.le
      hbw.le le_rfl).trans this

theorem c19_equiv : c19 ↔ Blind.c19 := by
  constructor
  · intro H f a b L e ha hb hL
    rw [area_image_frame, trapR_area, H _ L 0 e a (e + b) hL ha (by linarith)]
    ring
  · intro H f L l₀ l₁ r₀ r₁ hL h0 h1
    rw [trap_norm f hL h0.le h1.le]
    have := H (AffineIsometryEquiv.refl ℝ Pt) (r₀ - l₀) (r₁ - l₁) L (l₁ - l₀) (by linarith) (by linarith) hL
    rw [area_image_frame, trapR_area, show l₁ - l₀ + (r₁ - l₁) = r₁ - l₀ by ring] at this
    exact this

theorem c21_equiv : c21 ↔ Blind.c21 := by
  unfold c21 Blind.c21
  refine forall_congr' fun O => forall_congr' fun r => forall_congr' fun hr => ?_
  rw [circ_eq O hr.le]

theorem c22_equiv : c22 ↔ Blind.c22 := by
  unfold c22 Blind.c22
  refine forall_congr' fun O => forall_congr' fun r => forall_congr' fun hr => ?_
  rw [circ_eq O hr.le]

theorem c23_equiv : c23 ↔ Blind.c23 := by
  unfold c23 Blind.c23
  refine forall_congr' fun O => forall_congr' fun r => forall_congr' fun hr => ?_
  rw [circ_eq O hr.le]

theorem c24_equiv : c24 ↔ Blind.c24 := by
  constructor
  · intro H f a b q r hb hr0 hr ha' ha
    have h1 := (H f a b ha hb).1 q r ha' hr0 hr
    have h2 := (H f b a hb ha).2 q r ha' hr0 hr
    rw [rect_eq] at h1 h2
    constructor
    · rw [h1]; ring
    · rw [h2]; ring
  · intro H f a b ha hb
    rw [rect_eq]
    refine ⟨fun k r hk hr0 hr => ?_, fun k r hk hr0 hr => ?_⟩
    · have := (H f a b k r hb hr0 hr hk ha).1
      linear_combination 240 * this
    · have := (H f b a k r ha hr0 hr hk hb).2
      linear_combination 240 * this

theorem c26_equiv : c26 ↔ Blind.c26 := by
  unfold c26 Blind.c26 Hb.tax18
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

theorem c27_equiv : c27 ↔ Blind.c27 := by
  have hp := Real.pi_pos
  constructor
  · intro H O r₁ r₂ hr₁ hr₂ h1 h2
    rw [circ_eq O hr₁.le] at h1
    rw [circ_eq O hr₂.le] at h2
    have e1 : r₁ = 30 / (2 * π) := by rw [eq_div_iff (by positivity)]; linarith
    have e2 : r₂ = 28 / (2 * π) := by rw [eq_div_iff (by positivity)]; linarith
    subst e1 e2
    ext x
    simp only [mem_setOf_eq, mem_singleton_iff]
    rw [← ball_cb O hr₁.le, ← ball_cb O hr₂.le]
    constructor
    · rintro ⟨hx, he⟩
      exact (H O x hx).1 (by linear_combination he / 10)
    · rintro rfl
      refine ⟨by norm_num, ?_⟩
      have := (H O (75 / 7) (by norm_num)).2 rfl
      linear_combination 10 * this
  · intro H O x hx
    have h30 : Blind.circumference O (30 / (2 * π)) = 30 := by
      rw [circ_eq O (by positivity)]; field_simp
    have h28 : Blind.circumference O (28 / (2 * π)) = 28 := by
      rw [circ_eq O (by positivity)]; field_simp
    have := H O (30 / (2 * π)) (28 / (2 * π)) (by positivity) (by positivity) h30 h28
    have hm := Set.ext_iff.1 this x
    simp only [mem_setOf_eq, mem_singleton_iff] at hm
    rw [← ball_cb O (r := 30 / (2 * π)) (by positivity), ← ball_cb O (r := 28 / (2 * π)) (by positivity)] at hm
    constructor
    · intro he
      exact hm.1 ⟨hx, by linear_combination 10 * he⟩
    · intro e
      have := (hm.2 e).2
      linear_combination this / 10

theorem c28_equiv : c28 ↔ Blind.c28 := by
  constructor
  · intro H B T m n k hB hT hm h
    have e : ((81 * (n + k / 81) + k % 81 : ℕ) : ℚ) = ((81 * n + k : ℕ) : ℚ) := by congr 1; omega
    push_cast at e
    have := H B T m (n + k / 81) (k % 81) hB hT hm (Nat.mod_lt _ (by norm_num)) (by push_cast; linarith)
    push_cast at this
    rw [e] at this
    exact this
  · intro H w T E n m hw hT hE _ h
    exact H w T E n m hw hT hE h

theorem c29_equiv : c29 ↔ Blind.c29 := by
  constructor
  · intro H f s hs
    obtain ⟨h1, h2⟩ := H s hs
    rw [sqPerim_eq f s 1 (by linarith), sqPerim_eq f s 0 (by linarith)]
    refine ⟨by linarith, fun h => ?_⟩
    rw [sqPerim_eq f s (-1) (by linarith)]
    linarith [h2 h]
  · intro H s hs
    obtain ⟨h1, h2⟩ := H (AffineIsometryEquiv.refl ℝ Pt) s hs
    rw [sqPerim_eq _ s 1 (by linarith), sqPerim_eq _ s 0 (by linarith)] at h1
    refine ⟨by linarith, fun h => ?_⟩
    have := h2 h
    rw [sqPerim_eq _ s 0 (by linarith), sqPerim_eq _ s (-1) (by linarith)] at this
    linarith

theorem c30_equiv : c30 ↔ Blind.c30 := by
  constructor
  · intro H O r hr
    obtain ⟨h1, h2⟩ := H r hr
    rw [circ_eq O (by linarith : (0:ℝ) ≤ r + 1), circ_eq O hr.le]
    refine ⟨by linarith, fun h => ?_⟩
    rw [circ_eq O (by linarith : (0:ℝ) ≤ r - 1)]
    linarith [h2 h]
  · intro H r hr
    obtain ⟨h1, h2⟩ := H 0 r hr
    rw [circ_eq 0 (by linarith : (0:ℝ) ≤ r + 1), circ_eq 0 hr.le] at h1
    refine ⟨by linarith, fun h => ?_⟩
    have := h2 h
    rw [circ_eq 0 hr.le, circ_eq 0 (by linarith : (0:ℝ) ≤ r - 1)] at this
    linarith

theorem c33_equiv : c33 ↔ Blind.c33 := by
  constructor
  · intro H a b c d ha hb hc hd
    have := (H a b c d ha hb hc hd).2
    push_cast at this ⊢
    exact this
  · intro H a b c d ha hb hc hd
    have h2 := H a b c d ha hb hc hd
    refine ⟨?_, ?_⟩
    · rw [Hb.dm _ _ (Nat.mul_pos hb hd)]
      push_cast at h2 ⊢
      exact h2
    · push_cast at h2 ⊢
      exact h2

theorem c35_equiv : c35 ↔ Blind.c35 := Iff.rfl

theorem c39_equiv : c39 ↔ Blind.c39 := by
  constructor
  · intro H f w₁ l₁ l₂ h hw hl₁ hl₂ hh
    rw [stack_eq]
    have := H 0 _ _ Hb.ON_std l₂ l₁ w₁ h hl₂ hl₁ hw hh
    rw [hbv Hb.ON_std hh hl₁.le hw.le hl₂.le le_rfl f] at this
    exact this
  · intro H O u v hON a b c h ha hb hc hh
    rw [hbv hON hh hb.le hc.le ha.le le_rfl (AffineIsometryEquiv.refl ℝ E3)]
    have := H (AffineIsometryEquiv.refl ℝ E3) c b a h hc hb ha hh
    rw [stack_eq] at this
    exact this

theorem c41_equiv : c41 ↔ Blind.c41 := by
  constructor
  · intro H f w l h hw hl hh
    rw [cuboid_eq]
    have := H 0 _ _ Hb.ON_std l w h hl hw hh
    rw [hbv Hb.ON_std hh hw.le hl.le hw.le hl.le f] at this
    rw [show w * l * h = l * w * h by ring]
    exact (vb f hh (fun _ => w / 2) (fun _ => l / 2) continuous_const continuous_const hw.le hw.le hl.le
      hl.le).trans this
  · intro H O u v hON w l h hw hl hh
    rw [hbv hON hh hl.le hw.le hl.le hw.le (AffineIsometryEquiv.refl ℝ E3)]
    have := H (AffineIsometryEquiv.refl ℝ E3) l w h hl hw hh
    rw [cuboid_eq] at this
    rw [show w * l * h = l * w * h by ring]
    exact (vb _ hh (fun _ => l / 2) (fun _ => w / 2) continuous_const continuous_const hl.le hl.le hw.le
      hw.le).symm.trans this

theorem c43_equiv : c43 ↔ Blind.c43 := by
  constructor
  · intro H f a b L ha hb hL
    rw [area_image_frame, trapR_hb, dist_mid f a L hL.le]
    exact H _ _ _ ON' a b L ha hb hL
  · intro H O u v hON a b l ha hb hl
    rw [hbtrap hON ha hb hl]
    have := H (AffineIsometryEquiv.refl ℝ Pt) a b l ha hb hl
    rw [area_image_frame, trapR_hb, dist_mid _ a l hl.le] at this
    exact this

theorem c44_equiv : c44 ↔ Blind.c44 := by
  unfold c44 Blind.c44
  refine forall_congr' fun O => forall_congr' fun r => forall_congr' fun hr => ?_
  rw [circ_eq O hr.le, ball_cb O hr.le, sq]

theorem c45_equiv : c45 ↔ Blind.c45 := by
  unfold c45 Blind.c45
  refine forall_congr' fun O => forall_congr' fun r => forall_congr' fun hr => ?_
  rw [circ_eq O hr.le, ball_cb O hr.le]

theorem c46_equiv : c46 ↔ Blind.c46 := c33_equiv

theorem c50_equiv : c50 ↔ Blind.c50 := by
  constructor
  · intro H f w₁ l₁ w₂ l₂ h hw₁ hl₁ hw₂ hl₂ hh
    rw [stack_eq]
    have := H 0 _ _ Hb.ON_std w₂ l₂ w₁ l₁ h hw₂ hl₂ hw₁ hl₁ hh
    rw [hbv Hb.ON_std hh hl₁.le hw₁.le hl₂.le hw₂.le f] at this
    exact this
  · intro H O u v hON a b c d h ha hb hc hd hh
    rw [hbv hON hh hd.le hc.le hb.le ha.le (AffineIsometryEquiv.refl ℝ E3)]
    have := H (AffineIsometryEquiv.refl ℝ E3) c d a b h hc hd ha hb hh
    rw [stack_eq] at this
    exact this

theorem c08_equiv : c08 ↔ Blind.c08 := Iff.rfl

theorem c09_equiv : c09 ↔ Blind.c09 := by
  constructor
  · intro H n num den hn hd
    obtain ⟨h1, h2, h3⟩ := H n num den hn hd _ _ rfl rfl
    exact ⟨h1.trans h2, h3⟩
  · intro H n num den hn hd D N hD hN
    subst hD hN
    obtain ⟨h1, h3⟩ := H n num den hn hd
    have e : ∑ i, (num i : ℚ) / den i =
        ((∑ i, num i * ∏ j ∈ Finset.univ.erase i, den j : ℕ) : ℚ) / ((∏ i, den i : ℕ) : ℚ) := by
      rw [Finset.sum_congr rfl (fun i _ => h3 i), ← Finset.sum_div, ← Nat.cast_sum]
    exact ⟨e, e ▸ h1, h3⟩

theorem c17_equiv : c17 ↔ Blind.c17 := by
  unfold c17 Blind.c17
  simp only [rect_eq]

theorem c18_equiv : c18 ↔ Blind.c18 := by
  unfold c18 Blind.c18
  simp only [rect_eq]

theorem c20_equiv : c20 ↔ Blind.c20 := Iff.rfl

theorem c31_equiv : c31 ↔ Blind.c31 := Iff.rfl

theorem c37_equiv : c37 ↔ Blind.c37 := by
  constructor
  · intro H f a b L h ha hb hL hh
    rw [wall_eq]
    have := H 0 _ _ Hb.ON_std a b L h ha hb hL hh
    rw [hbv Hb.ON_std hh hL.le hb.le hL.le ha.le f] at this
    exact (vb f hh (fun _ => L / 2) (fun _ => 0) continuous_const continuous_const hL.le hL.le hb.le
      ha.le).trans this
  · intro H O u v hON a b L h ha hb hL hh
    rw [hbv hON hh hL.le hb.le hL.le ha.le (AffineIsometryEquiv.refl ℝ E3)]
    have := H (AffineIsometryEquiv.refl ℝ E3) a b L h ha hb hL hh
    rw [wall_eq] at this
    exact (vb _ hh (fun _ => L / 2) (fun _ => 0) continuous_const continuous_const hL.le hL.le hb.le
      ha.le).symm.trans this

theorem c40_equiv : c40 ↔ Blind.c40 := Iff.rfl

theorem c47_equiv : c47 ↔ Blind.c47 := Iff.rfl

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · intro H p m hp hm x
    rw [show x / 100 * p = x * p / 100 by ring]
    by_cases hx : 0 < x
    · exact H p m x hp hm hx
    · push_neg at hx
      constructor
      · intro h; nlinarith
      · intro h
        have : 0 < m * 100 / p := by positivity
        linarith
  · intro H P C x hP hC _
    rw [show x * P / 100 = x / 100 * P by ring]
    exact H P C hP hC x

end OldestOpen.Listed.r3u15
