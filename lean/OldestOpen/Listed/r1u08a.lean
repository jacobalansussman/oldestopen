import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r1u08, half a: Aristotle (Topics VIII.3; Nicomachean Ethics V.3-4)

Conventions.
* Magnitudes in the proportion passages are positive reals; "A is to B as C to D" is `A / B = C / D`.
* Topics VIII.3: the parallelogram with vertex `A` and sides `u`, `v` (linearly independent) is
  `{A + s • u + t • v | s, t ∈ [0, 1]}`. The line through `A + r • u` parallel to `v` cuts it into the parts
  with `s ∈ [0, r]` and `s ∈ [r, 1]`; "divides the line and the area alike" is that the two areas are in the
  ratio of the two segments of the side.
* NE V.4: the lines AA, BB, CC are each of length `h`; the part AE taken away and the part CD added are each `e`,
  and CF is the part of CC equal to AE (so of length `e`).
The physical and philosophical claims of Physics VI in this unit have no Lean statement.
-/

namespace OldestOpen.Listed.r1u08

open OldestOpen.Euclid MeasureTheory Set

/-- `aristotle-topics-and-sophistical-refutations-passages-t1` (Topics VIII.3, 158b29-35): "the line cutting
the plane figure parallel to the side divides the line and the area similarly." -/
def c18 : Prop :=
  ∀ (A u v : Pt), LinearIndependent ℝ ![u, v] → ∀ r : ℝ, 0 < r → r < 1 →
    area {p | ∃ s ∈ Icc (0 : ℝ) r, ∃ t ∈ Icc (0 : ℝ) 1, p = A + s • u + t • v} /
      area {p | ∃ s ∈ Icc r 1, ∃ t ∈ Icc (0 : ℝ) 1, p = A + s • u + t • v} =
    dist A (A + r • u) / dist (A + r • u) (A + u)

private def E (p : Pt) : ℝ × ℝ := (p 0, p 1)

private lemma mpE : MeasurePreserving E volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma box_vol (α β : ℝ) :
    volume {x : Pt | x 0 ∈ Icc α β ∧ x 1 ∈ Icc (0 : ℝ) 1} = ENNReal.ofReal (β - α) := by
  have : {x : Pt | x 0 ∈ Icc α β ∧ x 1 ∈ Icc (0 : ℝ) 1} = E ⁻¹' (Icc α β ×ˢ Icc 0 1) := by
    ext x; simp [E]; tauto
  rw [this, mpE.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp

private def L (u v : Pt) : Pt →ₗ[ℝ] Pt where
  toFun x := x 0 • u + x 1 • v
  map_add' x y := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c x := by simp [smul_add, smul_smul]

private lemma L_apply (u v x : Pt) : L u v x = x 0 • u + x 1 • v := rfl

private lemma L_inj {u v : Pt} (h : LinearIndependent ℝ ![u, v]) : Function.Injective (L u v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hx' : x 0 • u + x 1 • v = 0 := hx
  obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.mp h _ _ hx'
  ext i; fin_cases i <;> simp [h0, h1]

private lemma part_area (A u v : Pt) (h : LinearIndependent ℝ ![u, v]) (α β : ℝ) (hab : α ≤ β) :
    area {p | ∃ s ∈ Icc α β, ∃ t ∈ Icc (0 : ℝ) 1, p = A + s • u + t • v} =
      |LinearMap.det (L u v)| * (β - α) := by
  have hset : {p | ∃ s ∈ Icc α β, ∃ t ∈ Icc (0 : ℝ) 1, p = A + s • u + t • v} =
      (fun y => y + A) '' (L u v '' {x : Pt | x 0 ∈ Icc α β ∧ x 1 ∈ Icc (0 : ℝ) 1}) := by
    ext p
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨s • u + t • v, ⟨!₂[s, t], ⟨by simpa using hs, by simpa using ht⟩, ?_⟩, by abel⟩
      simp [L_apply]
    · rintro ⟨y, ⟨x, ⟨hx0, hx1⟩, rfl⟩, rfl⟩
      exact ⟨x 0, hx0, x 1, hx1, by rw [L_apply]; abel⟩
  rw [hset, area, Set.image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap, box_vol]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (by linarith)]

theorem c18_true : c18 := by
  intro A u v h r hr0 hr1
  rw [part_area A u v h 0 r hr0.le, part_area A u v h r 1 hr1.le]
  have hu : u ≠ 0 := h.ne_zero 0
  have hdet : LinearMap.det (L u v) ≠ 0 := by
    have := LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo (L u v) (L_inj h))
    exact this.ne_zero
  have hd1 : dist A (A + r • u) = r * ‖u‖ := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr0.le]
  have hd2 : dist (A + r • u) (A + u) = (1 - r) * ‖u‖ := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, show r • u - u = (r - 1) • u by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have ha : |LinearMap.det (L u v)| ≠ 0 := abs_ne_zero.mpr hdet
  have h1r : 1 - r ≠ 0 := by linarith
  rw [hd1, hd2]
  field_simp
  ring

/-- `aristotle-nicomachean-ethics-proportion-passages-v-3-c` (NE V.3, 1131b5-7): "as the term A is to B,
so will C be to D, and therefore, alternately, as A is to C, so B to D." -/
def c20 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d → a / c = b / d

theorem c20_true : c20 := by
  intro a b c d ha hb hc hd h
  rw [div_eq_div_iff hb.ne' hd.ne'] at h
  rw [div_eq_div_iff hc.ne' hd.ne']
  linarith

/-- `aristotle-nicomachean-ethics-proportion-passages-v-3-d` (NE V.3, 1131b7-14): "so also the whole to the
whole ... in geometric proportion it follows that the whole is to the whole as either part is to the
corresponding part." With A : B = C : D, the whole A + C is to the whole B + D as A to B and as C to D. -/
def c21 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d →
    (a + c) / (b + d) = a / b ∧ (a + c) / (b + d) = c / d

theorem c21_true : c21 := by
  intro a b c d ha hb hc hd h
  have h' := h
  rw [div_eq_div_iff hb.ne' hd.ne'] at h'
  have hbd : b + d ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_eq_div_iff hbd hb.ne']; linarith
  · rw [div_eq_div_iff hbd hd.ne']; linarith

/-- `aristotle-nicomachean-ethics-proportion-passages-v-4-b` (NE V.4, 1132a24-28): "as with a line divided
into unequal parts, he takes away that by which the greater segment exceeds the half and adds it to the
lesser segment": the two parts (positive magnitudes) become equal. -/
def c22 : Prop :=
  ∀ x y : ℝ, 0 < y → y < x →
    x - (x - (x + y) / 2) = y + (x - (x + y) / 2)

theorem c22_true : c22 := by
  intro x y _ _; ring

/-- `aristotle-nicomachean-ethics-proportion-passages-v-4-c` (NE V.4, 1132a29-30): "the equal is a mean
between the greater and the lesser according to arithmetic proportion." The equal (half of the whole
`x + y`) exceeds the lesser by as much as the greater exceeds it. -/
def c23 : Prop :=
  ∀ x y : ℝ, y < x → x - (x + y) / 2 = (x + y) / 2 - y

theorem c23_true : c23 := by
  intro x y _; ring

/-- `aristotle-nicomachean-ethics-proportion-passages-v-4-d` (NE V.4, 1132a32-b5): "when from one of two
equals a part is taken away and added to the other, the other exceeds the first by twice this part; for if
it were taken away and not added, it would exceed by only one. It therefore exceeds the mean by one, and the
mean exceeds that from which it was taken by one. By this we shall know what to take from the one having
more and what to add to the one having less: the amount by which the mean exceeds the lesser is to be added
to the lesser, and the amount by which it is exceeded is to be taken from the greatest." -/
def c24 : Prop :=
  ∀ h e : ℝ, 0 < e → e < h →
    (h + e) - (h - e) = 2 * e ∧ (h + e) - h = e ∧ h - (h - e) = e ∧
    (h - e) + (h - (h - e)) = h ∧ (h + e) - ((h + e) - h) = h

theorem c24_true : c24 := by
  intro h e _ _; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- `aristotle-nicomachean-ethics-proportion-passages-v-4-e` (NE V.4, 1132b6-9): "let the lines AA, BB, CC
be equal to one another; from AA let AE be taken away, and to CC let CD be added, so that the whole DCC
exceeds EA by CD and CF; therefore it exceeds BB by CD." Here EA is the remainder of AA. -/
def c25 : Prop :=
  ∀ h e : ℝ, 0 < e → e < h →
    let AA := h; let BB := h; let CC := h; let AE := e; let CD := e; let CF := AE
    (CD + CC) - (AA - AE) = CD + CF ∧ (CD + CC) - BB = CD

theorem c25_true : c25 := by
  intro h e _ _; simp only; constructor <;> ring

end OldestOpen.Listed.r1u08
