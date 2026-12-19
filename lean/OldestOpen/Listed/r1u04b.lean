import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r1u04, half b

Conventions (beyond `OldestOpen.Euclid.Basic`):
- The quadratrix of Hippias is placed with its centre `B` at the origin, `BΓ` along the positive x-axis and the
  radius `a`. Its point for the angle `θ ∈ (0, π/2]` is `quadPt a θ`: it lies on the radius making angle `θ` with
  `BΓ`, at height `2aθ/π` (the "symptoma": the height is proportional to the angle). The curve so described only
  serves angles up to a right angle.
- Musical intervals are ratios in `ℚ`; adding intervals is multiplying ratios.
- Solids live in `ℝ × Pt` (height, then position in the base plane) with Lebesgue measure `volume`. The cone (or
  pyramid) over a base `B` in the plane at height `0` with apex at height `h` above the point `c` is `coneOver B c h`:
  the apex together with the points at height `z ∈ [0, h)` whose projection from the apex onto the base plane lies
  in `B`. The cylinder (or prism) with the same base and height is `Set.Icc 0 h ×ˢ B`.
- In the *Meno* the "square" on a line is measured by the square of its length.
- A square `ABCD` in `Pt`: `A ≠ B`, `C - B = D - A` (a parallelogram), `AB = AD` and `AB ⊥ AD`.
-/

namespace OldestOpen.Listed.r1u04

open OldestOpen.Euclid MeasureTheory Real

/-- The point of the quadratrix (radius `a`) belonging to the angle `θ`. -/
noncomputable def quadPt (a θ : ℝ) : ℝ × ℝ := (2 * a * θ / π * Real.cos θ / Real.sin θ, 2 * a * θ / π)

private lemma quadPt_ray (a θ : ℝ) (ha : 0 < a) (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    ∃ r > 0, quadPt a θ = (r * Real.cos θ, r * Real.sin θ) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  refine ⟨2 * a * θ / π / Real.sin θ, by positivity, Prod.ext ?_ ?_⟩
  · dsimp only [quadPt]; ring
  · dsimp only [quadPt]; field_simp

/-- hippias-of-elis-quadratrix-trisection (Proclus, *In Eucl.* 272.7-10): "Others did the same [trisected the
angle] from the quadratrices of Hippias and Nicomedes." Stated: for an angle `φ` (up to a right angle), the point of
the quadratrix at one third of the height of the point on the side of the angle lies on the radius making angle
`φ / 3`. -/
def c26 : Prop :=
  ∀ a φ : ℝ, 0 < a → 0 < φ → φ ≤ π / 2 →
    ∃ θ, 0 < θ ∧ θ ≤ π / 2 ∧ (quadPt a θ).2 = 1 / 3 * (quadPt a φ).2 ∧
      (∃ r > 0, quadPt a θ = (r * Real.cos θ, r * Real.sin θ)) ∧ θ = φ / 3

theorem c26_true : c26 := by
  intro a φ ha h0 h1
  refine ⟨φ / 3, by positivity, by linarith, by simp only [quadPt]; ring,
    quadPt_ray a _ ha (by positivity) (by linarith), rfl⟩

/-- hippias-of-elis-quadratrix-ratio-division (Pappus, *Coll.* IV.70): "Let ΛΘ be an arc of the circle ΚΛΘ, and let
it be required to cut it in a given ratio. ... Through Κ let the quadratrix ΚΑΓ be drawn, and let the perpendicular
ΑΕ be cut at Ζ so that ΑΖ is to ΖΕ as the given ratio ...; let ΖΔ be parallel to ΒΓ, join ΒΔ ... the given ratio is as
the angle ΑΒΔ to the angle ΔΒΓ." Stated: with `A` the point of the curve on the side `BΛ` (angle `φ`) and `Δ` a point
of the curve at height `ZE = n/(m+n) · AE` (so `AZ : ZE = m : n`), such a point exists, it lies on the radius of
angle `θ`, and `(φ - θ) : θ = m : n`. -/
def c27 : Prop :=
  ∀ a φ m n : ℝ, 0 < a → 0 < φ → φ ≤ π / 2 → 0 < m → 0 < n →
    (∃ r > 0, quadPt a φ = (r * Real.cos φ, r * Real.sin φ)) ∧
    (∃ θ, 0 < θ ∧ θ ≤ π / 2 ∧ (quadPt a θ).2 = n / (m + n) * (quadPt a φ).2) ∧
    ∀ θ, 0 < θ → θ ≤ π / 2 → (quadPt a θ).2 = n / (m + n) * (quadPt a φ).2 →
      (∃ r > 0, quadPt a θ = (r * Real.cos θ, r * Real.sin θ)) ∧ (φ - θ) * n = θ * m

theorem c27_true : c27 := by
  intro a φ m n ha h0 h1 hm hn
  have hmn : m + n ≠ 0 := by positivity
  have hle : n / (m + n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨quadPt_ray a φ ha h0 h1, ⟨n / (m + n) * φ, by positivity, ?_, ?_⟩, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hle h0.le]
  · simp only [quadPt]; ring
  · intro θ t0 t1 h
    refine ⟨quadPt_ray a θ ha t0 t1, ?_⟩
    have hk : (2 * a / π) ≠ 0 := by positivity
    have e : θ * (m + n) = n * φ := by
      apply mul_left_cancel₀ hk
      simp only [quadPt] at h
      calc (2 * a / π) * (θ * (m + n)) = (2 * a * θ / π) * (m + n) := by ring
        _ = n / (m + n) * (2 * a * φ / π) * (m + n) := by rw [h]
        _ = n / (m + n) * (m + n) * (2 * a * φ / π) := by ring
        _ = (2 * a / π) * (n * φ) := by rw [div_mul_cancel₀ _ hmn]; ring
    linear_combination (-1 : ℝ) * e

/-- philolaus-fragments-b6a-tones (Philolaus, DK 44 B6a): "the fourth is epitritic (4:3), the fifth hemiolic (3:2),
the octave double (2:1). Thus the octave is five epogdoa (9:8) and two dieses, the fifth three epogdoa and a diesis,
the fourth two epogdoa and a diesis." Stated: there is one interval `d` (the diesis) making all three true. -/
def c28 : Prop :=
  ∃ d : ℚ, (2 : ℚ) = (9 / 8) ^ 5 * d ^ 2 ∧ (3 / 2 : ℚ) = (9 / 8) ^ 3 * d ∧ (4 / 3 : ℚ) = (9 / 8) ^ 2 * d

theorem c28_true : c28 := ⟨256 / 243, by norm_num, by norm_num, by norm_num⟩

/-- Within the decad (the numbers 2 to 10; the unit excluded), `n` is generated by two numbers. -/
def generated (n : ℕ) : Prop := ∃ a ∈ Finset.Icc 2 10, ∃ b ∈ Finset.Icc 2 10, a * b = n

/-- Within the decad, `n` generates a number (times a number of the decad). -/
def generates (n : ℕ) : Prop := ∃ b ∈ Finset.Icc 2 10, n * b ≤ 10

/-- philolaus-fragments-b20 (Lydus, *De mens.* II 12; Anatolius, *De decade* p. 35): "Philolaus rightly called the
number seven motherless; ... the seven alone of the numbers within the decad neither generates nor is generated by
another number except by the unit." -/
def c29 : Prop :=
  ∀ n ∈ Finset.Icc 2 10, (¬ generates n ∧ ¬ generated n ↔ n = 7)

theorem c29_true : c29 := by unfold c29 generates generated; decide

/-- A square `ABCD`: a parallelogram with two adjacent sides equal and perpendicular. -/
def IsSqB (A B C D : Pt) : Prop :=
  A ≠ B ∧ C - B = D - A ∧ dist A B = dist A D ∧ inner ℝ (B - A) (D - A) = 0

private lemma sq_scale (A B C D : Pt) (hs : IsSqB A B C D) (t : ℝ) (ht : 0 < t) :
    IsSqB A (A + t • (B - A)) (A + t • (B - A) + t • (D - A)) (A + t • (D - A)) ∧
      dist A (A + t • (B - A)) = t * dist A B := by
  obtain ⟨hAB, -, hd, hi⟩ := hs
  have hn : ∀ w : Pt, dist A (A + t • w) = t * ‖w‖ := fun w => by
    rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hBA : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
  refine ⟨⟨?_, by abel, ?_, ?_⟩, ?_⟩
  · intro h
    have : t • (B - A) = 0 := by
      have := congrArg (fun x => x - A) h; simpa using this.symm
    rcases smul_eq_zero.mp this with h' | h'
    · exact ht.ne' h'
    · exact hBA h'
  · rw [hn, hn, ← dist_eq_norm, ← dist_eq_norm, dist_comm B, dist_comm D, hd]
  · rw [show A + t • (B - A) - A = t • (B - A) by abel, show A + t • (D - A) - A = t • (D - A) by abel,
      inner_smul_left, inner_smul_right, hi]; simp
  · rw [hn, ← dist_eq_norm, dist_comm]

/-- plato-meno-geometrical-passages-82c-1 (Meno 82c): "Is a square figure one having all these lines equal, four in
number? — Certainly. — And having these lines through the middle equal too? — Yes. — And might there not be such a
figure both larger and smaller? — Certainly." -/
def c31 : Prop :=
  ∀ A B C D : Pt, IsSqB A B C D →
    (dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A) ∧
    dist (midpoint ℝ A B) (midpoint ℝ D C) = dist (midpoint ℝ A D) (midpoint ℝ B C) ∧
    (∃ A' B' C' D' : Pt, IsSqB A' B' C' D' ∧ dist A B < dist A' B') ∧
    (∃ A' B' C' D' : Pt, IsSqB A' B' C' D' ∧ dist A' B' < dist A B)

theorem c31_true : c31 := by
  intro A B C D hs
  have hs' := hs
  obtain ⟨hAB, hC, hd, -⟩ := hs
  have hC' : C = D - A + B := eq_add_of_sub_eq hC
  subst hC'
  have hpos : 0 < dist A B := dist_pos.mpr hAB
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [dist_eq_norm B, show B - (D - A + B) = A - D by abel, ← dist_eq_norm, hd]
  · rw [dist_eq_norm B, show B - (D - A + B) = A - D by abel, ← dist_eq_norm,
      dist_eq_norm (D - A + B), show D - A + B - D = B - A by abel, ← dist_eq_norm, ← hd, dist_comm]
  · rw [dist_eq_norm (D - A + B), show D - A + B - D = B - A by abel, ← dist_eq_norm, dist_comm D, dist_comm B]
    exact hd
  · rw [dist_eq_norm, dist_eq_norm, ← vsub_eq_sub, midpoint_vsub_midpoint, ← vsub_eq_sub (midpoint ℝ A D),
      midpoint_vsub_midpoint]
    simp only [vsub_eq_sub]
    rw [show B - (D - A + B) = A - D by abel, show D - (D - A + B) = A - B by abel, midpoint_self,
      midpoint_self, ← dist_eq_norm, ← dist_eq_norm, hd]
  · obtain ⟨h1, h2⟩ := sq_scale A B _ D hs' 2 (by norm_num)
    exact ⟨_, _, _, _, h1, by rw [h2]; linarith⟩
  · obtain ⟨h1, h2⟩ := sq_scale A B _ D hs' (1 / 2) (by norm_num)
    exact ⟨_, _, _, _, h1, by rw [h2]; linarith⟩

/-- plato-meno-geometrical-passages-82e (Meno 82e-83a): the boy says the side of the double (eight-foot) square is
double the side (four feet): "the double square comes from the double line". Stated: doubling the side doubles the
square. -/
def c32 : Prop := ∀ s : ℝ, 0 < s → (2 * s) ^ 2 = 2 * s ^ 2

theorem c32_false : ¬ c32 := by
  intro h
  have := h 2 (by norm_num)
  norm_num at this

/-- plato-meno-geometrical-passages-83d (Meno 83c-d): "the eight-foot figure is double this one [four feet] and half
of that [sixteen feet] ... must its side not be greater than this one of two feet and less than that of four?" -/
def c33 : Prop := ∀ s : ℝ, 0 ≤ s → s ^ 2 = 8 → 2 < s ∧ s < 4

theorem c33_true : c33 := by
  intro s hs h
  constructor <;> nlinarith

/-- plato-meno-geometrical-passages-85b (Meno 84d-85b): the diagonals of the four four-foot squares cut off halves
and enclose a figure of eight feet; "the double figure is the one on the diagonal". Stated: the square on the
diagonal `BD` of a square is double the square on its side; for a side of two feet it is eight feet. -/
def c34 : Prop :=
  ∀ A B C D : Pt, IsSqB A B C D → dist B D ^ 2 = 2 * dist A B ^ 2 ∧ (dist A B = 2 → dist B D ^ 2 = 8)

theorem c34_true : c34 := by
  intro A B C D ⟨_, _, hd, hi⟩
  have key : dist B D ^ 2 = 2 * dist A B ^ 2 := by
    rw [dist_eq_norm, show B - D = (B - A) - (D - A) by abel, norm_sub_sq_real, hi,
      ← dist_eq_norm, ← dist_eq_norm, dist_comm B, dist_comm D, ← hd]
    ring
  exact ⟨key, fun h => by rw [key, h]; norm_num⟩

/-- The solid cone (or pyramid) over the base `B` (at height 0) with apex at height `h` above `c`. -/
noncomputable def coneOver (B : Set Pt) (c : Pt) (h : ℝ) : Set (ℝ × Pt) :=
  ({x | 0 ≤ x.1} ∩ {x | x.1 < h} ∩ (fun x : ℝ × Pt => c + (1 - x.1 / h)⁻¹ • (x.2 - c)) ⁻¹' B) ∪ {(h, c)}

private lemma meas_cone (B : Set Pt) (c : Pt) (h : ℝ) (hB : MeasurableSet B) :
    MeasurableSet (coneOver B c h) := by
  unfold coneOver
  refine MeasurableSet.union (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (hB.preimage ?_))
    (measurableSet_singleton _)
  · exact measurableSet_le measurable_const measurable_fst
  · exact measurableSet_lt measurable_fst measurable_const
  · fun_prop

private lemma section_eq (B : Set Pt) (c : Pt) {h z : ℝ} (hz0 : 0 ≤ z) (hzh : z < h) :
    Prod.mk z ⁻¹' coneOver B c h = AffineMap.homothety c (1 - z / h) '' B := by
  have hk : (1 - z / h) ≠ 0 := by
    have : z / h < 1 := (div_lt_one (by linarith)).mpr hzh
    linarith
  ext p
  simp only [coneOver, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq,
    Set.mem_singleton_iff, Set.mem_image, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro (⟨⟨_, _⟩, hp⟩ | hp)
    · exact ⟨_, hp, by simp [smul_smul, hk]⟩
    · exact absurd (congrArg Prod.fst hp) (ne_of_lt hzh)
  · rintro ⟨q, hq, rfl⟩
    left
    refine ⟨⟨hz0, hzh⟩, ?_⟩
    convert hq using 1
    simp [smul_smul, hk]

private lemma cone_vol (B : Set Pt) (hB : MeasurableSet B) (c : Pt) (h : ℝ) (hh : 0 < h) :
    3 * volume (coneOver B c h) = volume (Set.Icc (0 : ℝ) h ×ˢ B) := by
  have hsec : ∀ z, volume (Prod.mk z ⁻¹' coneOver B c h) =
      (Set.Ico 0 h).indicator (fun z => ENNReal.ofReal ((1 - z / h) ^ 2) * volume B) z := by
    intro z
    by_cases hz : z ∈ Set.Ico 0 h
    · rw [Set.indicator_of_mem hz, section_eq B c hz.1 hz.2, Measure.addHaar_image_homothety,
        finrank_euclideanSpace_fin, abs_of_nonneg (sq_nonneg _)]
    · rw [Set.indicator_of_notMem hz]
      apply measure_mono_null (t := {c}) _ (measure_singleton c)
      intro p hp
      simp only [coneOver, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq,
        Set.mem_singleton_iff] at hp
      rcases hp with ⟨⟨h0, h1⟩, _⟩ | hp
      · exact absurd ⟨h0, h1⟩ hz
      · exact Set.mem_singleton_iff.mpr (congrArg Prod.snd hp)
  have hI : ∫⁻ z in Set.Ico 0 h, ENNReal.ofReal ((1 - z / h) ^ 2) = ENNReal.ofReal (h / 3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]
      have hderiv : ∀ x ∈ Set.uIcc 0 h,
          HasDerivAt (fun z => -(h / 3) * (1 - z / h) ^ 3) ((1 - x / h) ^ 2) x := by
        intro x _
        have := ((((hasDerivAt_id x).div_const h).const_sub 1).pow 3).const_mul (-(h / 3))
        convert this using 1
        · funext y; rfl
        · simp only [id, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl]
          field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (by apply Continuous.intervalIntegrable; fun_prop)]
      field_simp; ring
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ico_subset_Icc_self
    · exact ae_of_all _ fun _ => sq_nonneg _
  rw [Measure.volume_eq_prod, Measure.prod_apply (meas_cone B c h hB), Measure.prod_prod]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ico, lintegral_mul_const _ (by fun_prop), hI, Real.volume_Icc,
    sub_zero, ← mul_assoc]
  congr 1
  rw [show (3 : ENNReal) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- democritus-mathematical-works-c01 (Archimedes, *Method*, preface): "Democritus first stated, without proof, that
the cone is a third part of the cylinder having the same base and equal height." -/
def c35 : Prop :=
  ∀ (O c : Pt) (r h : ℝ), 0 < r → 0 < h →
    3 * volume (coneOver (Metric.closedBall O r) c h) = volume (Set.Icc (0 : ℝ) h ×ˢ Metric.closedBall O r)

theorem c35_true : c35 := fun _ c _ h _ hh => cone_vol _ Metric.isClosed_closedBall.measurableSet c h hh

/-- democritus-mathematical-works-c02 (Archimedes, *Method*, preface): "... and that the pyramid is a third part of
the prism having the same base and equal height." The base is any rectilinear figure: the convex hull of finitely
many points. -/
def c36 : Prop :=
  ∀ (s : Finset Pt) (c : Pt) (h : ℝ), 0 < h →
    3 * volume (coneOver (convexHull ℝ (s : Set Pt)) c h) =
      volume (Set.Icc (0 : ℝ) h ×ˢ convexHull ℝ (s : Set Pt))

theorem c36_true : c36 := fun s c h hh =>
  cone_vol _ (s.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet c h hh

/-- theaetetus-irrationals-and-regular-solids-147d (Theaetetus 147d): "Theodorus was drawing figures to show us
something about powers: that the power of three feet and of five feet is not commensurable in length with the
one-foot, and so taking each one in turn up to seventeen feet; there he stopped." Stated: for each non-square
`n` from 3 to 17, `√n` is irrational. -/
def c38 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 17 → ¬ IsSquare n → Irrational (√(n : ℝ))

theorem c38_true : c38 := fun _ _ _ hn => irrational_sqrt_natCast_iff.mpr hn

/-- Theaetetus 147e-148a: "we divided all number in two: the one that can come to be equal times equal we likened to
the square and called square and equilateral; the one between, such as three and five and every one that cannot come
to be equal times equal but is either greater times less or less times greater, ... we called oblong." Stated: every
number is either a square or, not being square, a greater times a less. -/
def c39 : Prop := ∀ n : ℕ, 1 ≤ n → IsSquare n ∨ (¬ IsSquare n ∧ ∃ a b : ℕ, b < a ∧ n = a * b)

private lemma sq_or_oblong : c39 := by
  intro n hn
  by_cases h : IsSquare n
  · exact Or.inl h
  · refine Or.inr ⟨h, n, 1, ?_, (mul_one n).symm⟩
    by_contra h1
    exact h ⟨1, by omega⟩

theorem c39_true : c39 := sq_or_oblong

/-- Theaetetus 148a-b: "the lines that square the equilateral plane number we defined as length; those that square
the oblong, powers, as not commensurable in length with the former, but in the planes they have power to produce."
Stated: if `m` is a square and `n` is not, `√n : √m` is irrational and `(√n)² : (√m)²` is rational. -/
def c40 : Prop :=
  ∀ m n : ℕ, 0 < m → IsSquare m → ¬ IsSquare n →
    Irrational (√(n : ℝ) / √(m : ℝ)) ∧ ∃ q : ℚ, (√(n : ℝ)) ^ 2 / (√(m : ℝ)) ^ 2 = q

private lemma lengths_powers : c40 := by
  intro m n hm ⟨k, hk⟩ hn
  subst hk
  have hk0 : k ≠ 0 := by rintro rfl; simp at hm
  have hs : √((k * k : ℕ) : ℝ) = k := by push_cast; exact Real.sqrt_mul_self (Nat.cast_nonneg k)
  refine ⟨?_, ⟨(n : ℚ) / (k * k), ?_⟩⟩
  · rw [hs]; exact (irrational_sqrt_natCast_iff.mpr hn).div_natCast hk0
  · rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl

theorem c40_true : c40 := lengths_powers

/-- Theaetetus 148b: "And the same with solids." Stated: if `k³` is a cube and `n` is not a cube, the cube root of `n`
is incommensurable in length with the cube root of `k³` but commensurable in the cubes. -/
def c41 : Prop :=
  ∀ k n : ℕ, 0 < k → (¬ ∃ j : ℕ, j ^ 3 = n) →
    Irrational ((n : ℝ) ^ ((1 : ℝ) / 3) / ((k : ℝ) ^ 3) ^ ((1 : ℝ) / 3)) ∧
    ∃ q : ℚ, ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 / (((k : ℝ) ^ 3) ^ ((1 : ℝ) / 3)) ^ 3 = q

private lemma cbrt_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma cube_cbrt {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ ((1 : ℝ) / 3) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem c41_true : c41 := by
  intro k n hk hn
  have hkc : ((k : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = k := cube_cbrt (Nat.cast_nonneg k)
  have hc : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = n := cbrt_cube (Nat.cast_nonneg n)
  rw [hkc, hc]
  refine ⟨?_, ⟨(n : ℚ) / (k : ℚ) ^ 3, by push_cast; rfl⟩⟩
  have hirr : Irrational ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
    refine irrational_nrt_of_notint_nrt 3 (n : ℤ) (by rw [hc]; push_cast; rfl) ?_ (by norm_num)
    rintro ⟨y, hy⟩
    have hy0 : (0 : ℝ) ≤ y := hy ▸ Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hy0' : 0 ≤ y := by exact_mod_cast hy0
    have h3 : (y : ℝ) ^ 3 = n := hy ▸ hc
    apply hn ⟨y.toNat, ?_⟩
    have : ((y.toNat : ℤ)) ^ 3 = (n : ℤ) := by rw [Int.toNat_of_nonneg hy0']; exact_mod_cast h3
    exact_mod_cast this
  exact hirr.div_natCast (by omega)

/-- theaetetus-irrationals-and-regular-solids-x-9 (Scholium 62 to Euclid X.9): "This theorem is the discovery of
Theaetetus" — Elements X.9: squares on lines commensurable in length have to one another the ratio of a square number
to a square number, and squares having that ratio have their sides commensurable in length. -/
def c42 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    ((∃ q : ℚ, a / b = q) ↔ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ a ^ 2 / b ^ 2 = (m : ℝ) ^ 2 / (n : ℝ) ^ 2)

theorem c42_true : c42 := by
  intro a b ha hb
  constructor
  · rintro ⟨q, hq⟩
    have hq0 : 0 < q := by
      have : (0 : ℝ) < q := hq ▸ div_pos ha hb
      exact_mod_cast this
    have hnum : 0 < q.num := Rat.num_pos.mpr hq0
    refine ⟨q.num.natAbs, q.den, Int.natAbs_pos.mpr hnum.ne', q.den_pos, ?_⟩
    rw [← div_pow, hq, ← div_pow, Rat.cast_def, Nat.cast_natAbs, Int.cast_abs,
      abs_of_pos (by exact_mod_cast hnum)]
  · rintro ⟨m, n, _, hn, h⟩
    refine ⟨(m : ℚ) / n, ?_⟩
    rw [← div_pow, ← div_pow] at h
    push_cast
    exact (pow_left_inj₀ (div_pos ha hb).le (by positivity) two_ne_zero).mp h

private lemma prime_not_sq (p : ℕ) (hp : p.Prime) : ¬ IsSquare p := by
  rintro ⟨k, rfl⟩
  rcases Nat.prime_mul_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h2 <;> exact Nat.not_prime_one h1

/-- plato-theaetetus-irrationals-passage-147d-a (Theaetetus 147d): "Theodorus was drawing figures to show us that the
power of three feet and of five feet is not commensurable in length with the one-foot." -/
def c46 : Prop := Irrational (√(3 : ℝ)) ∧ Irrational (√(5 : ℝ))

theorem c46_true : c46 := by
  constructor
  · have := irrational_sqrt_natCast_iff.mpr (prime_not_sq 3 (by norm_num))
    simpa using this
  · have := irrational_sqrt_natCast_iff.mpr (prime_not_sq 5 (by norm_num))
    simpa using this

/-- plato-theaetetus-irrationals-passage-147d-b (Theaetetus 147d): "and so taking each one in turn up to the one of
seventeen feet; and there for some reason he stopped." -/
def c47 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 17 → ¬ IsSquare n → Irrational (√(n : ℝ))

theorem c47_true : c47 := fun _ _ _ hn => irrational_sqrt_natCast_iff.mpr hn

/-- plato-theaetetus-irrationals-passage-147d-c (Theaetetus 147d): "since the powers appeared to be infinite in
number." Stated: infinitely many numbers have an irrational side. -/
def c48 : Prop := Set.Infinite {n : ℕ | Irrational (√(n : ℝ))}

theorem c48_true : c48 :=
  Set.Infinite.mono (fun p hp => irrational_sqrt_natCast_iff.mpr (prime_not_sq p hp))
    Nat.infinite_setOfPred_prime

/-- plato-theaetetus-irrationals-passage-147e (Theaetetus 147e-148a): "we divided all number in two: square and
equilateral, what can come to be equal times equal; and oblong, such as three and five, what cannot, but comes to be
greater times less or less times greater." -/
def c49 : Prop := ∀ n : ℕ, 1 ≤ n → IsSquare n ∨ (¬ IsSquare n ∧ ∃ a b : ℕ, b < a ∧ n = a * b)

theorem c49_true : c49 := sq_or_oblong

/-- plato-theaetetus-irrationals-passage-148a (Theaetetus 148a-b): "the lines that square the equilateral plane number
we called length; those that square the oblong, powers, as not commensurable with the former in length but in the
planes they produce." -/
def c50 : Prop :=
  ∀ m n : ℕ, 0 < m → IsSquare m → ¬ IsSquare n →
    Irrational (√(n : ℝ) / √(m : ℝ)) ∧ ∃ q : ℚ, (√(n : ℝ)) ^ 2 / (√(m : ℝ)) ^ 2 = q

theorem c50_true : c50 := lengths_powers

end OldestOpen.Listed.r1u04
