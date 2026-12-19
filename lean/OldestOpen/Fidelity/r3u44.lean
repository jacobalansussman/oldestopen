import OldestOpen.Listed.r3u44a
import OldestOpen.Listed.r3u44b
import OldestOpen.Fidelity.r3u44Blind

/-! Fidelity check for unit r3u44: main statements versus blind statements. -/

namespace OldestOpen.Fidelity.r3u44

open MeasureTheory OldestOpen.Euclid Real
open OldestOpen.Listed.r3u44

/-! ### Coordinates: every solid is sent to `ℝ × (ℝ × ℝ)` = (height, (length, width)). -/

abbrev T3 := ℝ × (ℝ × ℝ)

/-- Blind coordinates `(x, y, z) ↦ (z, (y + u, x + v))`. -/
def ΦB (u v : ℝ) : (Fin 3 → ℝ) ≃ᵐ T3 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow.trans
      (MeasurableEquiv.prodComm.trans
        ((MeasurableEquiv.addRight u).prodCongr (MeasurableEquiv.addRight v)))))

lemma ΦB_apply (u v : ℝ) (p : Fin 3 → ℝ) : ΦB u v p = (p 2, (p 1 + u, p 0 + v)) := rfl

lemma ΦB_mp (u v : ℝ) : MeasurePreserving (ΦB u v) := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h2 := volume_preserving_finTwoArrow ℝ
  have h3 := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have h4 := (measurePreserving_add_right (volume : Measure ℝ) u).prod
    (measurePreserving_add_right (volume : Measure ℝ) v)
  have h5 := (MeasurePreserving.id (volume : Measure ℝ)).prod ((h4.comp h3).comp h2)
  exact h5.comp h1

/-- Main half-a coordinates `x ↦ (x 0, (x 1, x 2 + u))` on `E3`. -/
def ΦA (u : ℝ) : Ha.E3 ≃ᵐ T3 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow.trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight u)))))

lemma ΦA_apply (u : ℝ) (x : Ha.E3) : ΦA u x = (x 0, (x 1, x 2 + u)) := rfl

lemma ΦA_mp (u : ℝ) : MeasurePreserving (ΦA u) := by
  have h0 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 := volume_preserving_finTwoArrow ℝ
  have h4 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_add_right (volume : Measure ℝ) u)
  have h5 := (MeasurePreserving.id (volume : Measure ℝ)).prod (h4.comp h2)
  exact (h5.comp h1).comp h0

/-- The frame coordinates of the main half b as a measurable equivalence. -/
noncomputable def crdE (B : OrthonormalBasis (Fin 2) ℝ Pt) (o : Pt) : Pt ≃ᵐ ℝ × ℝ :=
  ((MeasurableEquiv.subRight o).trans B.repr.toHomeomorph.toMeasurableEquiv).trans
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow)

noncomputable def G (B : OrthonormalBasis (Fin 2) ℝ Pt) (o : Pt) : ℝ × Pt ≃ᵐ T3 :=
  (MeasurableEquiv.refl ℝ).prodCongr (crdE B o)

lemma G_apply (B : OrthonormalBasis (Fin 2) ℝ Pt) (o : Pt) (x : ℝ × Pt) :
    G B o x = (x.1, Hb.crd B o x.2) := rfl

lemma G_mp (B : OrthonormalBasis (Fin 2) ℝ Pt) (o : Pt) : MeasurePreserving (G B o) :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod (Hb.crd_mp B o)

lemma vol_eq {X Y : Type*} [MeasureSpace X] [MeasureSpace Y] (e : X ≃ᵐ T3) (e' : Y ≃ᵐ T3)
    (he : MeasurePreserving e) (he' : MeasurePreserving e') (A : Set T3) :
    (volume (e ⁻¹' A)).toReal = (volume (e' ⁻¹' A)).toReal := by
  rw [he.measure_preimage_equiv, he'.measure_preimage_equiv]

lemma dist_crd (B : OrthonormalBasis (Fin 2) ℝ Pt) (c p : Pt) :
    dist p c ^ 2 = (Hb.crd B c p).1 ^ 2 + (Hb.crd B c p).2 ^ 2 := by
  rw [dist_eq_norm, ← B.repr.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

lemma mem_dsol (B : OrthonormalBasis (Fin 2) ℝ Pt) {c : Pt} {h : ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ z ∈ Set.Icc 0 h, 0 ≤ ρ z) (x : ℝ × Pt) :
    x ∈ Hb.dsol c h ρ ↔ x.1 ∈ Set.Icc 0 h ∧
      (Hb.crd B c x.2).1 ^ 2 + (Hb.crd B c x.2).2 ^ 2 ≤ ρ x.1 ^ 2 := by
  simp only [Hb.dsol, Set.mem_ofPred_eq]
  rw [← dist_crd]
  constructor
  · rintro ⟨hz, hd⟩; exact ⟨hz, pow_le_pow_left₀ dist_nonneg hd 2⟩
  · rintro ⟨hz, hd⟩; exact ⟨hz, (pow_le_pow_iff_left₀ dist_nonneg (hρ _ hz) two_ne_zero).1 hd⟩

noncomputable abbrev stdB : OrthonormalBasis (Fin 2) ℝ Pt := EuclideanSpace.basisFun (Fin 2) ℝ

lemma cone_nonneg {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    ∀ z ∈ Set.Icc 0 h, 0 ≤ r * (1 - z / h) := by
  intro z hz
  have : z / h ≤ 1 := (div_le_one hh).2 hz.2
  nlinarith

/-- The round set in common coordinates. -/
def rnd (h : ℝ) (ρ : ℝ → ℝ) : Set T3 := {y | y.1 ∈ Set.Icc 0 h ∧ y.2.1 ^ 2 + y.2.2 ^ 2 ≤ ρ y.1 ^ 2}

lemma dsol_eq (B : OrthonormalBasis (Fin 2) ℝ Pt) {c : Pt} {h : ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ z ∈ Set.Icc 0 h, 0 ≤ ρ z) : Hb.dsol c h ρ = G B c ⁻¹' rnd h ρ := by
  ext x; rw [mem_dsol B hρ]; rfl

/-! ### Circles (half a) -/

lemma pi3_main : c01 ↔ π = 3 := by
  constructor
  · intro H
    have h := (H (15 / π) (by positivity)).1 (by field_simp; ring)
    field_simp at h; linarith
  · intro hp r _
    rw [hp]; constructor <;> intro h <;> linarith

lemma pi3_blind : Blind.c01 ↔ π = 3 := by
  constructor
  · intro H
    have h := (H 5 (by norm_num)).1 (by norm_num)
    simp only [Blind.circ] at h; linarith
  · intro hp r _
    simp only [Blind.circ, hp]; constructor <;> intro h <;> linarith

theorem c01_equiv : c01 ↔ Blind.c01 := pi3_main.trans pi3_blind.symm

theorem c02_equiv : c02 ↔ Blind.c02 := Iff.rfl
theorem c03_equiv : c03 ↔ Blind.c03 := Iff.rfl
theorem c04_equiv : c04 ↔ Blind.c04 := Iff.rfl
theorem c05_equiv : c05 ↔ Blind.c05 := Iff.rfl

lemma seg_set (O u : Pt) (r t : ℝ) :
    {p | p ∈ Metric.closedBall O r ∧ t ≤ inner ℝ (p - O) u} =
      {x : Pt | dist x O ≤ r ∧ t ≤ (x 0 - O 0) * u 0 + (x 1 - O 1) * u 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, PiLp.inner_apply, Fin.sum_univ_two,
    PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> linarith [mul_comm (x 0 - O 0) (u 0),
    mul_comm (x 1 - O 1) (u 1)]

lemma norm_two (u : Pt) : ‖u‖ = 1 ↔ u 0 ^ 2 + u 1 ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

theorem c07_equiv : c07 ↔ Blind.c07 := by
  constructor
  · intro H O r s u0 u1 hr hs hs2 hu
    have h := H O !₂[u0, u1] r (r - s) hr ((norm_two _).2 (by simpa using hu)) (by linarith)
      (by linarith)
    rw [seg_set] at h
    simp only [show r - (r - s) = s by ring, show r ^ 2 - (r - s) ^ 2 = s * (2 * r - s) by ring] at h
    simpa using h
  · intro H O u r t hr hu ht1 ht2
    have h := H O r (r - t) (u 0) (u 1) hr (by linarith) (by linarith) ((norm_two u).1 hu)
    rw [seg_set]
    simp only [show r - (r - t) = t by ring, show (r - t) * (2 * r - (r - t)) = r ^ 2 - t ^ 2 by ring]
      at h
    exact h

lemma annulus_eq (O : Pt) (r R : ℝ) :
    Metric.closedBall O R \ Metric.ball O r = Blind.annulus O r R := by
  ext x; simp [Blind.annulus, Metric.mem_closedBall, Metric.mem_ball, and_comm]

theorem c08_equiv : c08 ↔ Blind.c08 := by
  simp only [c08, Blind.c08, annulus_eq, Blind.circ]

theorem c09_equiv : c09 ↔ Blind.c09 := by
  constructor
  · intro H O r R p₁ q₁ p₂ q₂ p₃ q₃ hr hrR hq₁ hq₂ hq₃ h₁ h₂ h₃
    obtain ⟨e1, e2⟩ := H O r R 0 p₁ q₁ 0 p₂ q₂ 0 p₃ q₃ hr hrR hq₁ hq₂ hq₃
      (by simpa [Blind.circ] using h₁) (by simpa [Blind.circ] using h₂) (by simpa using h₃)
    rw [← annulus_eq]
    refine ⟨?_, ?_⟩
    · rw [e1]; push_cast; ring
    · rw [e2]; push_cast; ring
  · intro H O r R a₁ n₁ d₁ a₂ n₂ d₂ a₃ n₃ d₃ hr hrR hd₁ hd₂ hd₃ h₁ h₂ h₃
    have d₁0 : (d₁ : ℝ) ≠ 0 := by positivity
    have d₂0 : (d₂ : ℝ) ≠ 0 := by positivity
    have d₃0 : (d₃ : ℝ) ≠ 0 := by positivity
    obtain ⟨e1, e2⟩ := H O r R (a₁ * d₁ + n₁) d₁ (a₂ * d₂ + n₂) d₂ (a₃ * d₃ + n₃) d₃ hr hrR hd₁ hd₂ hd₃
      (by rw [Blind.circ, h₁]; push_cast; field_simp)
      (by rw [Blind.circ, h₂]; push_cast; field_simp)
      (by rw [h₃]; push_cast; field_simp)
    rw [annulus_eq]
    refine ⟨?_, ?_⟩
    · rw [e1]; push_cast; ring
    · rw [e2]; push_cast; ring

theorem c19_equiv : c19 ↔ Blind.c19 := Iff.rfl

/-! ### Solids of half a -/

lemma ball_eq (x : Ha.E3) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.closedBall x r)).toReal = Blind.vol3 {p | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ r ^ 2} := by
  rw [Measure.addHaar_closedBall_center volume x r, Blind.vol3,
    ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv]
  congr 2
  ext y
  rw [Set.mem_preimage, mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hr.le,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, Set.mem_ofPred_eq]
  rfl

theorem c21_equiv : c21 ↔ Blind.c21 := by
  constructor
  · intro H d hd
    have h := H 0 (d / 2) (by positivity)
    rw [ball_eq 0 (by positivity)] at h
    rw [← h]; ring
  · intro H x r hr
    rw [ball_eq x hr]
    have h := H (2 * r) (by positivity)
    rwa [show 2 * r / 2 = r by ring] at h

/-- The wall in common coordinates. -/
def wallT (a b h len c : ℝ) : Set T3 :=
  {y | 0 ≤ y.1 ∧ y.1 ≤ h ∧ 0 ≤ y.2.1 ∧ y.2.1 ≤ len ∧ c * y.1 / h ≤ y.2.2 ∧
    y.2.2 ≤ c * y.1 / h + b + (a - b) * y.1 / h}

lemma wall_vol (a b h len o₀ o₁ : ℝ) :
    (volume (Ha.wall a b h len (o₁ - o₀))).toReal = Blind.vol3 (Blind.trapPrism a b h len o₀ o₁) := by
  have e1 : Ha.wall a b h len (o₁ - o₀) = ΦA 0 ⁻¹' wallT a b h len (o₁ - o₀) := by
    ext x; simp [Ha.wall, wallT, ΦA_apply]
  have e2 : Blind.trapPrism a b h len o₀ o₁ = ΦB 0 (-o₀) ⁻¹' wallT a b h len (o₁ - o₀) := by
    ext p
    simp only [Blind.trapPrism, wallT, Set.mem_preimage, ΦB_apply, Set.mem_ofPred_eq, add_zero]
    rw [← mul_div_assoc, ← mul_div_assoc]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h3, h4, h1, h2, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h3, h4, h1, h2, by linarith, by linarith⟩
  rw [e1, e2, Blind.vol3]
  exact vol_eq _ _ (ΦA_mp 0) (ΦB_mp 0 (-o₀)) _

theorem c22_equiv : c22 ↔ Blind.c22 := by
  constructor
  · intro H a b h L o₀ o₁ ha hb hh hL
    rw [← wall_vol]
    have := H 0 (LinearIsometryEquiv.refl ℝ _) a b h L (o₁ - o₀) ha hb hh hL
    rwa [Ha.vol_place _ _ _ (Ha.wall_meas _ _ _ _ _)] at this
  · intro H O L a b h len c ha hb hh hl
    rw [Ha.vol_place _ _ _ (Ha.wall_meas _ _ _ _ _), show c = c - 0 by ring, wall_vol]
    exact H a b h len 0 c ha hb hh hl

theorem c24_equiv : c24 ↔ Blind.c24 := by
  constructor
  · intro H a b d q N L o₀ o₁ ha hb hd hq hN hL
    rw [← wall_vol]
    have := H 0 (LinearIsometryEquiv.refl ℝ _) a b d (o₁ - o₀) q N L ha hb hd hq hN hL
    rwa [Ha.vol_place _ _ _ (Ha.wall_meas _ _ _ _ _)] at this
  · intro H O L a b h c q m len ha hb hh hq hm hl
    rw [Ha.vol_place _ _ _ (Ha.wall_meas _ _ _ _ _), show c = c - 0 by ring, wall_vol]
    exact H a b h q m len 0 c ha hb hh hq hm hl

lemma box_vol (s h : ℝ) :
    (volume (Ha.box s h)).toReal =
      Blind.vol3 {p | 0 ≤ p 0 ∧ p 0 ≤ s ∧ 0 ≤ p 1 ∧ p 1 ≤ s ∧ 0 ≤ p 2 ∧ p 2 ≤ h} := by
  let A : Set T3 := {y | 0 ≤ y.1 ∧ y.1 ≤ h ∧ 0 ≤ y.2.1 ∧ y.2.1 ≤ s ∧ 0 ≤ y.2.2 ∧ y.2.2 ≤ s}
  have e1 : Ha.box s h = ΦA 0 ⁻¹' A := by ext x; simp [Ha.box, A, ΦA_apply]
  have e2 : {p : Fin 3 → ℝ | 0 ≤ p 0 ∧ p 0 ≤ s ∧ 0 ≤ p 1 ∧ p 1 ≤ s ∧ 0 ≤ p 2 ∧ p 2 ≤ h} =
      ΦB 0 0 ⁻¹' A := by
    ext p; simp only [A, Set.mem_preimage, ΦB_apply, Set.mem_ofPred_eq, add_zero]; tauto
  rw [e1, e2, Blind.vol3]
  exact vol_eq _ _ (ΦA_mp 0) (ΦB_mp 0 0) _

theorem c25_equiv : c25 ↔ Blind.c25 := by
  have hm : ∀ s h, MeasurableSet (Ha.box s h) := fun s h => by
    rw [Ha.box_eq]; exact Ha.wall_meas _ _ _ _ _
  constructor
  · intro H s h hs hh
    rw [← box_vol]
    have := H 0 (LinearIsometryEquiv.refl ℝ _) s h hs hh
    rwa [Ha.vol_place _ _ _ (hm _ _)] at this
  · intro H O L s h hs hh
    rw [Ha.vol_place _ _ _ (hm _ _), box_vol]
    exact H s h hs hh

/-! ### Solids of half b -/

lemma cyl_vol (c : Pt) {r h : ℝ} (hr : 0 < r) :
    Hb.vol3 (Hb.cyl c r h) = Blind.vol3 {p | p 0 ^ 2 + p 1 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p 2 ∧ p 2 ≤ h} := by
  have e1 : Hb.cyl c r h = G stdB c ⁻¹' rnd h (fun _ => r) :=
    dsol_eq stdB (fun _ _ => hr.le)
  have e2 : {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p 2 ∧ p 2 ≤ h} =
      ΦB 0 0 ⁻¹' rnd h (fun _ => r) := by
    ext p; simp only [rnd, Set.mem_preimage, ΦB_apply, Set.mem_ofPred_eq, add_zero, Set.mem_Icc]
    rw [add_comm (p 1 ^ 2)]; tauto
  rw [e1, e2, Hb.vol3, Blind.vol3]
  exact vol_eq _ _ (G_mp stdB c) (ΦB_mp 0 0) _

lemma cone_set (r h : ℝ) :
    {p : Fin 3 → ℝ | 0 ≤ p 2 ∧ p 2 ≤ h ∧ p 0 ^ 2 + p 1 ^ 2 ≤ (r * (1 - p 2 / h)) ^ 2} =
      ΦB 0 0 ⁻¹' rnd h (fun z => r * (1 - z / h)) := by
  ext p; simp only [rnd, Set.mem_preimage, ΦB_apply, Set.mem_ofPred_eq, add_zero, Set.mem_Icc]
  rw [add_comm (p 1 ^ 2)]; tauto

lemma cone_vol (c : Pt) {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    Hb.vol3 (Hb.cone c r h) = Blind.vol3 (Blind.cone r h) := by
  rw [Hb.cone, dsol_eq stdB (cone_nonneg hr hh), Blind.cone, cone_set, Hb.vol3, Blind.vol3]
  exact vol_eq _ _ (G_mp stdB c) (ΦB_mp 0 0) _

theorem c26_equiv : c26 ↔ Blind.c26 := by
  constructor
  · intro H r h hr hh; rw [← cyl_vol 0 hr]; exact H 0 r h hr hh
  · intro H c r h hr hh; rw [cyl_vol c hr]; exact H r h hr hh

theorem c30_equiv : c30 ↔ Blind.c30 := by
  constructor
  · intro H r h hr hh; have := H 0 r h hr hh; rw [cone_vol 0 hr hh] at this; exact this
  · intro H c r h hr hh; rw [cone_vol c hr hh]; exact H r h hr hh

theorem c40_equiv : c40 ↔ Blind.c40 := by
  constructor
  · intro H r h hr hh; rw [← cyl_vol 0 hr]; exact H 0 r h hr hh
  · intro H c r h hr hh; rw [cyl_vol c hr]; exact H r h hr hh

lemma halfcone_vol (B : OrthonormalBasis (Fin 2) ℝ Pt) (c : Pt) {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    Hb.vol3 (Hb.halfcone B c r h) = Blind.vol3 (Blind.cone r h ∩ {p | 0 ≤ p 1}) := by
  have e1 : Hb.halfcone B c r h = G B c ⁻¹' (rnd h (fun z => r * (1 - z / h)) ∩ {y | 0 ≤ y.2.1}) := by
    ext x
    simp only [Hb.halfcone, Hb.cone, Set.mem_ofPred_eq, mem_dsol B (cone_nonneg hr hh)]
    rfl
  have e2 : Blind.cone r h ∩ {p | 0 ≤ p 1} =
      ΦB 0 0 ⁻¹' (rnd h (fun z => r * (1 - z / h)) ∩ {y | 0 ≤ y.2.1}) := by
    rw [Set.preimage_inter, Blind.cone, cone_set]
    ext p; simp [ΦB_apply]
  rw [e1, e2, Hb.vol3, Blind.vol3]
  exact vol_eq _ _ (G_mp B c) (ΦB_mp 0 0) _

lemma qcone_vol (B : OrthonormalBasis (Fin 2) ℝ Pt) (c : Pt) {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    Hb.vol3 (Hb.qcone B c r h) = Blind.vol3 (Blind.cone r h ∩ {p | 0 ≤ p 0 ∧ 0 ≤ p 1}) := by
  have e1 : Hb.qcone B c r h =
      G B c ⁻¹' (rnd h (fun z => r * (1 - z / h)) ∩ {y | 0 ≤ y.2.1 ∧ 0 ≤ y.2.2}) := by
    ext x
    simp only [Hb.qcone, Hb.cone, Set.mem_ofPred_eq, mem_dsol B (cone_nonneg hr hh)]
    rfl
  have e2 : Blind.cone r h ∩ {p | 0 ≤ p 0 ∧ 0 ≤ p 1} =
      ΦB 0 0 ⁻¹' (rnd h (fun z => r * (1 - z / h)) ∩ {y | 0 ≤ y.2.1 ∧ 0 ≤ y.2.2}) := by
    rw [Set.preimage_inter, Blind.cone, cone_set]
    ext p; simp [ΦB_apply, and_comm]
  rw [e1, e2, Hb.vol3, Blind.vol3]
  exact vol_eq _ _ (G_mp B c) (ΦB_mp 0 0) _

theorem c39_equiv : c39 ↔ Blind.c39 := by
  constructor
  · rintro ⟨H1, H2, H3⟩ r h hr hh
    refine ⟨?_, ?_, ?_⟩
    · rw [← cone_vol 0 hr hh]; exact H1 0 r h hr hh
    · rw [← halfcone_vol stdB 0 hr hh]; exact H2 stdB 0 r h hr hh
    · rw [← qcone_vol stdB 0 hr hh]; exact H3 stdB 0 r h hr hh
  · intro H
    refine ⟨fun c r h hr hh => ?_, fun B c r h hr hh => ?_, fun B c r h hr hh => ?_⟩
    · rw [cone_vol c hr hh]; exact (H r h hr hh).1
    · rw [halfcone_vol B c hr hh]; exact (H r h hr hh).2.1
    · rw [qcone_vol B c hr hh]; exact (H r h hr hh).2.2

lemma slab_vol (B : OrthonormalBasis (Fin 2) ℝ Pt) (o : Pt) (h : ℝ) (P R : ℝ → ℝ) (Q U : ℝ → ℝ → ℝ)
    (S : Set (Fin 3 → ℝ)) (u v : ℝ) (hS : S = ΦB u v ⁻¹' Hb.box3 h P R Q U) :
    Hb.vol3 (Hb.slab B o h P R Q U) = Blind.vol3 S := by
  rw [show Hb.slab B o h P R Q U = G B o ⁻¹' Hb.box3 h P R Q U from rfl, hS, Hb.vol3, Blind.vol3]
  exact vol_eq _ _ (G_mp B o) (ΦB_mp u v) _

theorem c29_equiv : c29 ↔ Blind.c29 := by
  have key : ∀ (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (a h : ℝ),
      Hb.vol3 (Hb.fangzhui o B a h) = Blind.vol3 {p | 0 ≤ p 2 ∧ p 2 ≤ h ∧
        |p 0| ≤ a * (1 - p 2 / h) / 2 ∧ |p 1| ≤ a * (1 - p 2 / h) / 2} := by
    intro o B a h
    refine slab_vol B o h _ _ _ _ _ (a / 2) (a / 2) ?_
    ext p
    simp only [Hb.box3, Set.mem_preimage, ΦB_apply, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
    constructor
    · rintro ⟨h1, h2, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
      exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
      exact ⟨h1, h2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  constructor
  · intro H a h ha hh; rw [← key 0 stdB]; exact H 0 stdB a h ha hh
  · intro H o B a h ha hh; rw [key]; exact H a h ha hh

theorem c31_equiv : c31 ↔ Blind.c31 := by
  have key : ∀ (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (w l h : ℝ), 0 < w → 0 < h →
      Hb.vol3 (Hb.qiandu o B w l h) = Blind.vol3 {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ l ∧ 0 ≤ p 2 ∧
        p 0 / w + p 2 / h ≤ 1} := by
    intro o B w l h hw hh
    refine slab_vol B o h _ _ _ _ _ 0 0 ?_
    ext p
    simp only [Hb.box3, Set.mem_preimage, ΦB_apply, Set.mem_ofPred_eq, Set.mem_Icc, add_zero]
    have e : p 0 / w + p 2 / h ≤ 1 ↔ p 0 ≤ w * (1 - p 2 / h) := by
      have e' : w * (1 - p 2 / h) = (w * h - w * p 2) / h := by field_simp
      rw [div_add_div _ _ hw.ne' hh.ne', div_le_one (by positivity), e', le_div_iff₀ hh]
      constructor <;> intro k <;> linarith
    rw [e]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have : p 2 ≤ h := by
        have : 0 ≤ w * (1 - p 2 / h) := le_trans h1 h5
        have : p 2 / h ≤ 1 := by nlinarith
        rwa [div_le_one hh] at this
      exact ⟨⟨h4, this⟩, ⟨h2, h3⟩, ⟨h1, h5⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
      exact ⟨h5, h3, h4, h1, h6⟩
  constructor
  · intro H w l h hw hl hh; rw [← key 0 stdB w l h hw hh]; exact H 0 stdB w l h hw hl hh
  · intro H o B w l h hw hl hh; rw [key o B w l h hw hh]; exact H w l h hw hl hh

theorem c32_equiv : c32 ↔ Blind.c32 := by
  have key : ∀ (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (w l h : ℝ),
      Hb.vol3 (Hb.yangma o B w l h) = Blind.vol3 {p | 0 ≤ p 2 ∧ p 2 ≤ h ∧ 0 ≤ p 0 ∧
        p 0 ≤ w * (1 - p 2 / h) ∧ 0 ≤ p 1 ∧ p 1 ≤ l * (1 - p 2 / h)} := by
    intro o B w l h
    refine slab_vol B o h _ _ _ _ _ 0 0 ?_
    ext p
    simp only [Hb.box3, Set.mem_preimage, ΦB_apply, Set.mem_ofPred_eq, Set.mem_Icc, add_zero]
    tauto
  constructor
  · intro H w l h hw hl hh; rw [← key 0 stdB]; exact H 0 stdB w l h hw hl hh
  · intro H o B w l h hw hl hh; rw [key]; exact H w l h hw hl hh

/-! ### Chapters VI-VII -/

lemma ap_closed (a : ℕ → ℚ) (e : ℚ) (h : ∀ k, a (k + 1) = a k + e) : ∀ k : ℕ, a k = a 0 + k * e := by
  intro k; induction k with
  | zero => simp
  | succ k ih => rw [h, ih]; push_cast; ring

theorem c45_equiv : c45 ↔ Blind.c45 := by
  constructor
  · intro H a₀ d h1 h2
    have hs : ∀ k, (fun k : ℕ => a₀ + d - k * d) (k + 1) = (fun k : ℕ => a₀ + d - k * d) k + -d := by
      intro k; push_cast; ring
    obtain ⟨H1, H2⟩ := H (fun k : ℕ => a₀ + d - k * d) (-d) hs (by push_cast; linarith)
      (by push_cast; linarith)
    have := H1 0
    push_cast at this H2
    exact ⟨by linarith, by linarith⟩
  · intro H a e hs h1 h2
    have c := ap_closed a e hs
    rw [c 1, c 2, c 3] at h1
    rw [c 6, c 7, c 8, c 9] at h2
    push_cast at h1 h2
    obtain ⟨H1, H2⟩ := H (a 1) (-e) (by rw [c 1]; push_cast; linarith) (by rw [c 1]; push_cast; linarith)
    refine ⟨fun k => ?_, ?_⟩
    · rw [hs k]; linarith
    · rw [hs 1]; linarith

theorem c46_equiv : c46 ↔ Blind.c46 := by
  constructor
  · intro H a b t ha hb ht; exact H a b ha hb t ht
  · intro H a b ha hb t ht; exact H a b t ha hb ht

theorem c47_equiv : c47 ↔ Blind.c47 := by
  constructor
  · intro H n d f t hn hd hf ht
    obtain ⟨H1, H2⟩ := H n hn d f hd hf
    have hS : 0 < ∑ i, f i / d i :=
      Finset.sum_pos (fun i _ => div_pos (hf i) (hd i)) (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
    have tpos : 0 < t := by
      by_contra h0; push_neg at h0; nlinarith
    have e := (H1 t tpos).1 (by rw [← Finset.mul_sum]; exact ht)
    exact ⟨e, e.trans H2⟩
  · intro H n hn d f hd hf
    have hS : 0 < ∑ i, f i / d i :=
      Finset.sum_pos (fun i _ => div_pos (hf i) (hd i)) (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
    refine ⟨fun t _ => ⟨fun h => (H n d f t hn hd hf (by rw [Finset.mul_sum]; exact h)).1, fun h => ?_⟩,
      (H n d f _ hn hd hf (by field_simp)).2⟩
    rw [← Finset.mul_sum, h]; field_simp

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · intro H a b e f n P ha hb he hf hn hP h1 h2
    obtain ⟨k1, k2, k3, k4⟩ := H a b e f n P ha hb he hf hn hP h1 (by linarith)
    rw [← k1] at k3 k4
    exact ⟨k1, k2, k3, k4⟩
  · intro H a₁ a₂ e f n P ha hb he hf hn hP h1 h2
    obtain ⟨k1, k2, k3, k4⟩ := H a₁ a₂ e f n P ha hb he hf hn hP h1 (by linarith)
    exact ⟨k1, k2, by rw [← k1]; exact k3, by rw [← k1]; exact k4⟩

theorem c50_equiv : c50 ↔ Blind.c50 := by
  constructor
  · rintro ⟨H1, H2⟩
    refine ⟨fun a b e₁ e₂ n P ha hb hab he₁ he₂ hn hP h1 h2 => ?_,
      fun a b f₁ f₂ n P ha hb hab hf₁ hf₂ hn hP h1 h2 => ?_⟩
    · obtain ⟨k1, k2, k3, -⟩ := H1 a b e₁ e₂ n P ha hb hab he₁ he₂ hn hP h1 h2
      rw [← k1] at k3; exact ⟨k1, k2, k3⟩
    · obtain ⟨k1, k2, k3, -⟩ := H2 a b f₁ f₂ n P ha hb hab hf₁ hf₂ hn hP (by linarith) (by linarith)
      rw [← k1] at k3; exact ⟨k1, k2, k3⟩
  · rintro ⟨H1, H2⟩
    refine ⟨fun a b e₁ e₂ n P ha hb hab he₁ he₂ hn hP h1 h2 => ?_,
      fun a b f₁ f₂ n P ha hb hab hf₁ hf₂ hn hP h1 h2 => ?_⟩
    · obtain ⟨k1, k2, k3⟩ := H1 a b e₁ e₂ n P ha hb hab he₁ he₂ hn hP h1 h2
      exact ⟨k1, k2, by rw [← k1]; exact k3, by rw [← k1]; linarith⟩
    · obtain ⟨k1, k2, k3⟩ := H2 a b f₁ f₂ n P ha hb hab hf₁ hf₂ hn hP (by linarith) (by linarith)
      exact ⟨k1, k2, by rw [← k1]; exact k3, by rw [← k1]; linarith⟩

theorem c13_equiv : c13 ↔ Blind.c13 := by
  have key : ∀ m Q u : ℕ, 0 < u →
      (((m * u % Q : ℕ) : ℚ) * ((m * u / Q : ℕ) + 1) / u + ((Q - m * u % Q : ℕ) : ℚ) * (m * u / Q : ℕ) / u = m ↔
        (m * u % Q) * (m * u / Q + 1) + (Q - m * u % Q) * (m * u / Q) = m * u) := by
    intro m Q u hu
    have hu' : (u : ℚ) ≠ 0 := by positivity
    rw [← add_div, div_eq_iff hu', ← Nat.cast_inj (R := ℚ)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  constructor
  · intro H m q u hm hq hu
    obtain ⟨h1, h2⟩ := H m q u hm hq hu
    exact ⟨h1, (key m q u hu).1 h2⟩
  · intro H m q u hm hq hu
    obtain ⟨h1, h2⟩ := H m q u hm hq hu
    exact ⟨h1, (key m q u hu).2 h2⟩

theorem c14_equiv : c14 ↔ Blind.c14 := by
  constructor
  · intro H m q u hm hq hu
    exact H m (q * u) hm (Nat.mul_pos hq hu)
  · intro H m Q hm hQ
    have := H m Q 1 hm hQ one_pos
    rw [Nat.mul_one] at this
    exact this

theorem c16_equiv : c16 ↔ Blind.c16 := by
  constructor
  · intro H n w hw i j
    obtain ⟨k, -, hk⟩ := H n w hw
    rw [hk i, hk j, div_mul_cancel₀ _ (hw i).ne', div_mul_cancel₀ _ (hw j).ne']
  · intro H n w hw
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, one_pos, fun i => i.elim0⟩
    · refine ⟨(∏ k ∈ Finset.univ.erase ⟨0, hn⟩, w k) * w ⟨0, hn⟩,
        mul_pos (Finset.prod_pos fun k _ => hw k) (hw _), fun i => ?_⟩
      rw [← H n w hw i ⟨0, hn⟩]
      exact (mul_div_cancel_right₀ _ (hw i).ne').symm

theorem c17_equiv : c17 ↔ Blind.c17 := Iff.rfl

theorem c37_equiv : c37 ↔ Blind.c37 := Iff.rfl

theorem c38_equiv : c38 ↔ Blind.c38 := Iff.rfl

theorem c41_equiv : c41 ↔ Blind.c41 := Iff.rfl

theorem c42_equiv : c42 ↔ Blind.c42 := Iff.rfl

theorem c43_equiv : c43 ↔ Blind.c43 := Iff.rfl

theorem c48_equiv : c48 ↔ Blind.c48 := by
  have e : ∀ x : ℚ, Hb.tax [2, 3, 4, 5, 6] x = x - x * (1 / 2) * (2 / 3) * (3 / 4) * (4 / 5) * (5 / 6) := by
    intro x; simp only [Hb.tax]; push_cast; ring
  simp only [c48, Blind.c48, e]

end OldestOpen.Fidelity.r3u44
