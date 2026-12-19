import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Unit r3u34, half a: Hero, Dioptra ch. 21-37; Hero, Mechanics I.2-8

Conventions.
- Plane geometry is in `OldestOpen.Euclid.Pt`; areas are `OldestOpen.Euclid.area` (Lebesgue measure) of the actual
  region. A triangle or a convex quadrilateral is the convex hull of its vertices.
- "The rectangle contained by X, Y" is any rectangle `PQRS` (`PQ = RS`, right angles at `P`, `Q`, as in
  `Euclid.BookI`) with `PQ = X`, `PS = Y`. "The square on X" is the number `X²` (the area of any square on `X`,
  `BookI.Prop47to48Aux.area_square_on`).
- A right trapezium `ABCD` has the parallel sides `AB`, `DC` pointing the same way (`SameRay`, so the figure is not
  crossed) and the side `AD` at right angles to `AB`; "the perpendicular on the parallel sides" is `AD`.
- "Part" (μέρος) is a submultiple `1/n` with `n ≥ 2`.
- Space is `EuclideanSpace ℝ (Fin 3)`. Planes at right angles (Euclid XI def. 4): every line drawn in one plane at
  right angles to the common section is at right angles to the other plane (`Ha.PlanesPerp`). The plane "through"
  two parallel lines (the plumb lines from `A` and `Λ`) is the affine span of two points on each.
- The length of an arc is its one-dimensional Hausdorff measure. A semicircle is the half of a circle on one side
  of a diameter (`Ha.semi c e`: centre `c`, diameter through `e`, the half to the left of the ray `c → e`; every
  semicircle has this form).
- A point moving uniformly on a line that is itself carried uniformly is, at the fraction `t` of the common time,
  at `A + t (B - A) + t (C - A)`.
-/

namespace OldestOpen.Listed.r3u34

open OldestOpen.Euclid OldestOpen.Euclid.BookI EuclideanGeometry MeasureTheory
open scoped Real NNReal ENNReal

namespace Ha

/-- Three-dimensional space. -/
abbrev P3 := EuclideanSpace ℝ (Fin 3)

/-- Planes at right angles (Euclid XI def. 4): the lines drawn in `P` at right angles to the common section are at
right angles to `Q`. -/
def PlanesPerp (P Q : AffineSubspace ℝ P3) : Prop :=
  ∀ v ∈ P.direction, (∀ w ∈ (P ⊓ Q).direction, inner ℝ v w = 0) → ∀ w ∈ Q.direction, inner ℝ v w = 0

/-- The semicircle with centre `c` on the diameter through `e`, on the left of the ray `c → e`. -/
def semi (c e : Pt) : Set Pt :=
  {p | dist p c = dist e c ∧ 0 ≤ Prop43to46Aux.det2 (e - c) (p - c)}

/-- Multiplication by the complex number `z` (coordinates). -/
noncomputable def cmul (z x : Pt) : Pt := !₂[z 0 * x 0 - z 1 * x 1, z 1 * x 0 + z 0 * x 1]

/-- The complex quotient `u / w` (coordinates). -/
noncomputable def cdiv (u w : Pt) : Pt :=
  !₂[(u 0 * w 0 + u 1 * w 1) / (w 0 ^ 2 + w 1 ^ 2), (u 1 * w 0 - u 0 * w 1) / (w 0 ^ 2 + w 1 ^ 2)]

lemma cmul0 (z x : Pt) : cmul z x 0 = z 0 * x 0 - z 1 * x 1 := by simp [cmul]
lemma cmul1 (z x : Pt) : cmul z x 1 = z 1 * x 0 + z 0 * x 1 := by simp [cmul]
lemma cdiv0 (u w : Pt) : cdiv u w 0 = (u 0 * w 0 + u 1 * w 1) / (w 0 ^ 2 + w 1 ^ 2) := by simp [cdiv]
lemma cdiv1 (u w : Pt) : cdiv u w 1 = (u 1 * w 0 - u 0 * w 1) / (w 0 ^ 2 + w 1 ^ 2) := by simp [cdiv]

lemma dist_cmul_sq (z c c' p q : Pt) :
    dist (c + cmul z (p - c')) (c + cmul z (q - c')) ^ 2 = (z 0 ^ 2 + z 1 ^ 2) * dist p q ^ 2 := by
  rw [Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord]
  simp only [PiLp.add_apply, PiLp.sub_apply, cmul0, cmul1]; ring

lemma lip (c c' z : Pt) (K : ℝ≥0) (hz : z 0 ^ 2 + z 1 ^ 2 = (K : ℝ) ^ 2) :
    LipschitzWith K (fun p => c + cmul z (p - c')) :=
  LipschitzWith.of_dist_le_mul fun p q => le_of_eq (by
    apply (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1
    rw [dist_cmul_sq, hz, mul_pow])

lemma maps_semi {α e β d : Pt} (hd : d ≠ β) (he : e ≠ α) {q : Pt} (hq : q ∈ semi β d) :
    α + cmul (cdiv (e - α) (d - β)) (q - β) ∈ semi α e := by
  obtain ⟨h1, h2⟩ := hq
  have hN : 0 < (d - β) 0 ^ 2 + (d - β) 1 ^ 2 := by
    have := Prop43to46Aux.nsq_pos hd.symm; simpa using this
  have hU : 0 < (e - α) 0 ^ 2 + (e - α) 1 ^ 2 := by
    have := Prop43to46Aux.nsq_pos he.symm; simpa using this
  have h1' : dist q β ^ 2 = dist d β ^ 2 := by rw [h1]
  rw [Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord] at h1'
  simp only [PiLp.sub_apply] at hN hU
  refine ⟨?_, ?_⟩
  · apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
    rw [Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord]
    simp only [PiLp.add_apply, PiLp.sub_apply, cmul0, cmul1, cdiv0, cdiv1]
    field_simp
    linear_combination ((e 0 - α 0) ^ 2 + (e 1 - α 1) ^ 2) * ((d 0 - β 0) ^ 2 + (d 1 - β 1) ^ 2) * h1'
  · have key : Prop43to46Aux.det2 (e - α) (α + cmul (cdiv (e - α) (d - β)) (q - β) - α) =
        ((e 0 - α 0) ^ 2 + (e 1 - α 1) ^ 2) / ((d 0 - β 0) ^ 2 + (d 1 - β 1) ^ 2) *
          Prop43to46Aux.det2 (d - β) (q - β) := by
      simp only [Prop43to46Aux.det2, PiLp.add_apply, PiLp.sub_apply, cmul0, cmul1, cdiv0, cdiv1]
      field_simp
      ring
    rw [key]
    exact mul_nonneg (div_nonneg hU.le hN.le) h2

lemma cancel (α β u w p : Pt) (hu : u 0 ^ 2 + u 1 ^ 2 ≠ 0) (hw : w 0 ^ 2 + w 1 ^ 2 ≠ 0) :
    α + cmul (cdiv u w) ((β + cmul (cdiv w u) (p - α)) - β) = p := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.sub_apply, cmul0, cmul1, cdiv0, cdiv1]
    field_simp
    ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.sub_apply, cmul0, cmul1, cdiv0, cdiv1]
    field_simp
    ring

lemma area_T0 : area Prop39to42Aux.T0 = 1 / 2 := by
  have h : AffineIndependent ℝ ![Prop39to42Aux.e₀, 0, Prop39to42Aux.e₁] := by
    rw [Prop43to46Aux.affInd_iff]; simp [Prop43to46Aux.det2]
  rw [Prop39to42Aux.T0, Prop43to46Aux.area_tri h]; simp [Prop43to46Aux.det2]

open Prop39to42Aux in
lemma trap_std (l : ℝ) (hl : 0 < l) :
    area (convexHull ℝ {0, e₀, l • e₀ + e₁, e₁}) = (1 + l) * area T0 := by
  set T2 : Set Pt := convexHull ℝ {e₀, e₁, l • e₀ + e₁} with hT2
  have hT2a : area T2 = l * area T0 := by
    rw [hT2, Prop39to42Aux.area_tri]; congr 1; simp [cross, abs_of_pos hl]
  have hU : convexHull ℝ {0, e₀, l • e₀ + e₁, e₁} = T0 ∪ T2 := by
    apply Set.Subset.antisymm
    · have hS : convexHull ℝ ({0, e₀, l • e₀ + e₁, e₁} : Set Pt) ⊆
          {x : Pt | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 ≤ 1 + (l - 1) * x 1} := by
        apply convexHull_min
        · intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp [hl.le]
        · intro x hx y hy a b ha hb hab
          simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
          obtain ⟨h1, h2, h3, h4⟩ := hx
          obtain ⟨k1, k2, k3, k4⟩ := hy
          refine ⟨by positivity, by positivity, by nlinarith, by nlinarith⟩
      intro x hx
      obtain ⟨h1, h2, h3, h4⟩ := hS hx
      by_cases hxy : x 0 + x 1 ≤ 1
      · exact Or.inl (T0_expl ⟨h1, h2, hxy⟩)
      · right
        push Not at hxy
        rw [hT2, tri_eq]
        refine ⟨!₂[1 - x 1, (x 0 + x 1 - 1) / l], T0_expl ⟨?_, ?_, ?_⟩, ?_⟩
        · simp; linarith
        · simp; apply div_nonneg <;> linarith
        · have : (x 0 + x 1 - 1) / l ≤ x 1 := by rw [div_le_iff₀ hl]; nlinarith
          simp; linarith
        · ext i; fin_cases i
          · simp [aff_apply]; field_simp; ring
          · simp [aff_apply]
    · apply Set.union_subset
      · exact convexHull_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
      · exact convexHull_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
  have hhalf : T2 ⊆ {x : Pt | 1 ≤ x 0 + x 1} := by
    apply convexHull_min
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl <;> simp [hl.le]
    · intro y hy z hz a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
      nlinarith
  have hnull : volume (T0 ∩ T2) = 0 := by
    apply measure_mono_null _ volume_line
    rintro x ⟨hx0, hx2⟩
    have h1 : x 0 + x 1 ≤ 1 := T0_sub_half hx0
    have h2 : 1 ≤ x 0 + x 1 := hhalf hx2
    have hx : x = AffineMap.lineMap e₀ e₁ (x 1) := by
      ext i; fin_cases i <;> simp [AffineMap.lineMap_apply] <;> linarith
    rw [hx]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hm2 : NullMeasurableSet T2 volume :=
    ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet
  have hsum : area (T0 ∪ T2) = area T0 + area T2 := by
    unfold area
    rw [measure_union₀ hm2 hnull, ENNReal.toReal_add volume_T0_lt_top.ne
      ((Set.toFinite _).isCompact_convexHull ℝ).measure_lt_top.ne]
  rw [hU, hsum, hT2a]; ring

lemma inf_span_perp {a d n w : P3} (hn : n ≠ 0) (han : inner ℝ a n = 0) (hdn : inner ℝ d n = 0)
    (hind : ∀ x y : ℝ, x • a = y • d → x = 0)
    (hw1 : w ∈ Submodule.span ℝ {a, n}) (hw2 : w ∈ Submodule.span ℝ {d, n}) : inner ℝ a w = 0 := by
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 hw1
  obtain ⟨x', y', h⟩ := Submodule.mem_span_pair.1 hw2
  have hnn : inner ℝ n n ≠ 0 := inner_self_ne_zero.2 hn
  have hy : y' = y := by
    have := congrArg (fun v => inner ℝ v n) h
    simp only [inner_add_left, real_inner_smul_left, hdn, han, mul_zero, zero_add] at this
    exact mul_right_cancel₀ hnn this
  subst hy
  have hx : x • a = x' • d := (add_right_cancel h).symm
  have := hind x x' hx
  subst this
  simp [inner_add_right, real_inner_smul_right, han]

lemma not_perp {P Q : AffineSubspace ℝ P3} {a d n w0 : P3} (hn : n ≠ 0) (han : inner ℝ a n = 0)
    (hdn : inner ℝ d n = 0) (hind : ∀ x y : ℝ, x • a = y • d → x = 0)
    (hP : P.direction ≤ Submodule.span ℝ {a, n}) (hQ : Q.direction ≤ Submodule.span ℝ {d, n})
    (ha : a ∈ P.direction) (hw0 : w0 ∈ Q.direction) (hne : inner ℝ a w0 ≠ 0) : ¬ PlanesPerp P Q := by
  intro h
  apply hne
  refine h a ha (fun w hw => ?_) w0 hw0
  have hw' := AffineSubspace.direction_inf P Q hw
  exact inf_span_perp hn han hdn hind (hP hw'.1) (hQ hw'.2)

lemma dir_le {s : Set P3} {p : P3} (hp : p ∈ s) {S : Submodule ℝ P3} (h : ∀ q ∈ s, q - p ∈ S) :
    (affineSpan ℝ s).direction ≤ S := by
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hp, Submodule.span_le]
  rintro _ ⟨q, hq, rfl⟩
  exact h q hq

lemma vsub_mem_dir {s : Set P3} {p q : P3} (hp : p ∈ s) (hq : q ∈ s) :
    p - q ∈ (affineSpan ℝ s).direction := by
  rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hp hq

lemma dsq (X Y : P3) : dist X Y ^ 2 = inner ℝ (X - Y) (X - Y) := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]

end Ha

/-! ## Hero, Dioptra -/

/-- `hero-dioptra-c23-tri` (ch. 23): "The triangles are measured by multiplying together the sides about the right
angle and taking half of the product." -/
def c04 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A B C = π / 2 →
    area (convexHull ℝ {A, B, C}) = dist B A * dist B C / 2

theorem c04_true : c04 := by
  intro A B C hT hB
  rw [Prop43to46Aux.area_tri hT]
  have hp := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord A B C).1 hB
  have key : |Prop43to46Aux.det2 (B - A) (C - A)| = dist B A * dist B C := by
    apply (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).1
    rw [sq_abs, mul_pow, Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord]
    simp only [Prop43to46Aux.det2, PiLp.sub_apply]
    linear_combination (-((A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1))) * hp
  rw [key]

/-- `hero-dioptra-c23-trap` (ch. 23): "and the (right) trapezia: half of the two parallel sides together, times the
perpendicular on them, e.g. half of `KϠ, AΛ` times `KΛ`." -/
def c05 : Prop :=
  ∀ A B C D : Pt, A ≠ B → D ≠ C → A ≠ D → SameRay ℝ (B - A) (C - D) → ∠ D A B = π / 2 →
    area (convexHull ℝ {A, B, C, D}) = (dist A B + dist D C) / 2 * dist A D

theorem c05_true : c05 := by
  intro A B C D hAB hDC hAD hray hA
  obtain ⟨r₁, r₂, h1, h2, hr⟩ :=
    hray.exists_pos (sub_ne_zero.2 hAB.symm) (sub_ne_zero.2 hDC.symm)
  set l := r₁ / r₂ with hl
  have hlpos : 0 < l := div_pos h1 h2
  have hCD : C - D = l • (B - A) := by
    rw [hl, div_eq_inv_mul, mul_smul, hr, smul_smul, inv_mul_cancel₀ h2.ne', one_smul]
  have hC : C = l • (B - A) + (D - A) + A := by
    rw [← sub_add_cancel C D, hCD]; abel
  have himg : convexHull ℝ ({A, B, C, D} : Set Pt) =
      Prop39to42Aux.aff A (B - A) (D - A) '' convexHull ℝ
        {0, Prop39to42Aux.e₀, l • Prop39to42Aux.e₀ + Prop39to42Aux.e₁, Prop39to42Aux.e₁} := by
    rw [AffineMap.image_convexHull]
    congr 1
    simp [Set.image_insert_eq, Prop39to42Aux.aff_apply, hC]
  have hdc : dist D C = l * dist A B := by
    rw [dist_eq_norm, dist_eq_norm, ← neg_sub, norm_neg, hCD, norm_smul, Real.norm_of_nonneg hlpos.le,
      norm_sub_rev]
  have hp := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord D A B).1 hA
  have key : |Prop39to42Aux.cross (B - A) (D - A)| = dist A B * dist A D := by
    apply (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).1
    rw [sq_abs, mul_pow, Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord]
    simp only [Prop39to42Aux.cross, PiLp.sub_apply]
    linear_combination (-((D 0 - A 0) * (B 0 - A 0) + (D 1 - A 1) * (B 1 - A 1))) * hp
  rw [himg, Prop39to42Aux.area_aff_image, Ha.trap_std l hlpos, key, Ha.area_T0, hdc]
  ring

/-- `hero-dioptra-c26-tri` (ch. 26): "For the rectangle contained by `AB, MN` is double the triangle `ABM`" (`MN`
the perpendicular from `M` to `AB`). -/
def c10 : Prop :=
  ∀ A B M N : Pt, AffineIndependent ℝ ![A, B, M] → N ∈ line[ℝ, A, B] → inner ℝ (M - N) (B - A) = 0 →
    ∀ P Q R S : Pt, dist P Q = dist A B → dist P S = dist M N → dist P Q = dist R S →
      ∠ S P Q = π / 2 → ∠ P Q R = π / 2 →
      area (convexHull ℝ {P, Q, R, S}) = 2 * area (convexHull ℝ {A, B, M})

theorem c10_true : c10 := by
  intro A B M N hT hN hperp P Q R S hPQ hPS h1 hP hQ
  rw [Prop47to48Aux.area_rectangle h1 hP hQ, hPQ, hPS, Prop43to46Aux.area_tri hT]
  obtain ⟨t, rfl⟩ := Prop43to46Aux.mem_line_iff.1 hN
  rw [Prop43to46Aux.inner2] at hperp
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hperp
  have key : |Prop43to46Aux.det2 (B - A) (M - A)| = dist A B * dist M (A + t • (B - A)) := by
    apply (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).1
    rw [sq_abs, mul_pow, Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord]
    simp only [Prop43to46Aux.det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-((M 0 - (A 0 + t * (B 0 - A 0))) * (B 0 - A 0) +
      (M 1 - (A 1 + t * (B 1 - A 1))) * (B 1 - A 1))) * hperp
  rw [← key]; ring

/-- `hero-dioptra-c27-sq` (ch. 27): "Let `HK` be some part of `ZH` and `HΛ` the same part of `ΘH` (on `ZH`, `ΘH`
produced beyond `H`), and let `KΛ` be joined; then `KΛ` will be the same part of `ΘZ`. And the triangle `ZHΘ` has to
the triangle `HKΛ` the ratio that the square on `ZH` has to the square on `HK`, because `ΘZ` becomes parallel to
`KΛ`; e.g. if `ZH` is five times `HK`, the triangle `ZHΘ` will be twenty-five times the triangle `HKΛ`." -/
def c12 : Prop :=
  ∀ (Z H Θ : Pt) (n : ℕ), 2 ≤ n → AffineIndependent ℝ ![Z, H, Θ] →
    let K := H + (1 / (n : ℝ)) • (H - Z)
    let Λ := H + (1 / (n : ℝ)) • (H - Θ)
    dist K Λ = dist Θ Z / n ∧ (line[ℝ, Θ, Z]).Parallel (line[ℝ, K, Λ]) ∧
      area (convexHull ℝ {Z, H, Θ}) / area (convexHull ℝ {H, K, Λ}) = dist Z H ^ 2 / dist H K ^ 2 ∧
      (n = 5 → area (convexHull ℝ {Z, H, Θ}) = 25 * area (convexHull ℝ {H, K, Λ}))

theorem c12_true : c12 := by
  intro Z H Θ n hn hT
  dsimp only
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set c : ℝ := 1 / (n : ℝ) with hc
  have hcpos : 0 < c := by positivity
  have hKL : H + c • (H - Z) - (H + c • (H - Θ)) = c • (Θ - Z) := by
    simp only [smul_sub]; abel
  have hd := (Prop43to46Aux.affInd_iff).1 hT
  have hkey : Prop43to46Aux.det2 (H + c • (H - Z) - H) (H + c • (H - Θ) - H) =
      -(c ^ 2) * Prop43to46Aux.det2 (H - Z) (Θ - Z) := by
    simp only [Prop43to46Aux.det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hT2 : AffineIndependent ℝ ![H, H + c • (H - Z), H + c • (H - Θ)] := by
    rw [Prop43to46Aux.affInd_iff, hkey]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hcpos.ne')) hd
  have hA2 : area (convexHull ℝ {H, H + c • (H - Z), H + c • (H - Θ)}) =
      c ^ 2 * area (convexHull ℝ {Z, H, Θ}) := by
    rw [Prop43to46Aux.area_tri hT2, Prop43to46Aux.area_tri hT, hkey, abs_mul, abs_neg,
      abs_of_pos (pow_pos hcpos 2)]
    ring
  have hHK : dist H (H + c • (H - Z)) = c * dist Z H := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hcpos.le,
      ← dist_eq_norm, dist_comm]
  have hZH : 0 < dist Z H := by
    rw [dist_pos]; intro h; apply hd; rw [h]; simp [Prop43to46Aux.det2]
  have hApos : 0 < area (convexHull ℝ {Z, H, Θ}) := by
    rw [Prop43to46Aux.area_tri hT]; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dist_eq_norm, hKL, norm_smul, Real.norm_of_nonneg hcpos.le, ← dist_eq_norm, hc]; ring
  · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair,
      vsub_eq_sub, vsub_eq_sub, hKL, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hcpos.ne')]
  · rw [hA2, hHK]
    field_simp
  · intro h5
    rw [hA2, hc, h5]; norm_num; ring

/-- `hero-dioptra-c30` (ch. 30): "The sides of a triangle being given, to find its area ... the side of the product
of the square on `ΘΓ` (the half perimeter) and the square on `EH` is the area; and it equals the product of
`ΓΘ, ΘB` (the excess of the half perimeter over `BΓ`) with `ΓE, EB` (the excesses over `AB` and `AΓ`)." -/
def c13 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    let a := dist B C
    let b := dist C A
    let c := dist A B
    let s := (a + b + c) / 2
    area (convexHull ℝ {A, B, C}) = Real.sqrt (s * (s - a) * (s - b) * (s - c))

theorem c13_true : c13 := by
  intro A B C hT
  dsimp only
  rw [Prop43to46Aux.area_tri hT]
  have e : ∀ a b c : ℝ, (a + b + c) / 2 * ((a + b + c) / 2 - a) * ((a + b + c) / 2 - b) *
      ((a + b + c) / 2 - c) = (2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - (a ^ 2) ^ 2 -
        (b ^ 2) ^ 2 - (c ^ 2) ^ 2) / 16 := by intro a b c; ring
  rw [e, Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord]
  have key : ∀ x : ℝ, x = (Prop43to46Aux.det2 (B - A) (C - A) / 2) ^ 2 →
      |Prop43to46Aux.det2 (B - A) (C - A)| / 2 = Real.sqrt x := by
    intro x hx; rw [hx, Real.sqrt_sq_eq_abs, abs_div, abs_two]
  apply key
  simp only [Prop43to46Aux.det2, PiLp.sub_apply]
  ring

/-- `hero-dioptra-c33` (ch. 33): "Let two straight lines `AB, ΓΔ` in a plane cut one another not at right angles, and
let the angle `AEΔ` be obtuse; let `EZ` be set up from `E` at right angles to the plane through `AB, ΓΔ` ... the
angle `AEΓ` is the inclination of the plane through `EA, EZ` to that through `ΓE, EZ`, and it is acute: so the said
planes are not at right angles to one another. Let two equal lines `AE, EΔ` be cut off, `AΔ` joined and the
perpendicular `EH` drawn to it; then `AH` equals `HΔ`, and each is greater than `HE`; so it is possible to fit from
`H` a line `HZ` equal to `AH`. Let (`AZ`, `ΔZ`) be produced to `Λ`, `K` with `KZ, ZΛ` each equal to `AZ`, and let
`AM, ΔN, KΞ, ΛO` be drawn through `A, Δ, K, Λ` parallel to `EZ` ... since the three `AH, HΔ, HZ` are equal, `AΛ`
is at right angles to `ΔK`. ... and the planes through the strings are not at right angles to one another, I mean
that through `AM, ΛO` to that through `ΔN, KΞ`: for they have been shown to be inclined in the acute angle `AEΓ`."
-/
def c14 : Prop :=
  ∀ (A C D E n : Ha.P3), Sbtw ℝ C E D → A ∉ line[ℝ, C, D] → n ≠ 0 →
    inner ℝ n (A - E) = 0 → inner ℝ n (D - E) = 0 → π / 2 < ∠ A E D →
    (∠ A E C < π / 2 ∧
      ¬ Ha.PlanesPerp (affineSpan ℝ {E, A, E + n}) (affineSpan ℝ {E, C, E + n})) ∧
    (dist A E = dist E D → ∀ H : Ha.P3, H ∈ line[ℝ, A, D] → inner ℝ (E - H) (D - A) = 0 →
      dist A H = dist H D ∧ dist H E < dist A H ∧
      (∃ Z ∈ line[ℝ, E, E + n], dist H Z = dist A H) ∧
      ∀ Z ∈ line[ℝ, E, E + n], dist H Z = dist A H →
        ∠ A Z D = π / 2 ∧
        ¬ Ha.PlanesPerp (affineSpan ℝ {A, A + n, Z + (Z - A), Z + (Z - A) + n})
          (affineSpan ℝ {D, D + n, Z + (Z - D), Z + (Z - D) + n}))

theorem c14_true : c14 := by
  intro A C D E n hsb hAl hn hnA hnD hobt
  have hCED : ∠ C E D = π := hsb.angle₁₂₃_eq_pi
  have hEl : E ∈ line[ℝ, C, D] := hsb.wbtw.mem_affineSpan
  have hDl : D ∈ line[ℝ, C, D] := right_mem_affineSpan_pair _ _ _
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hE⟩, hEC, hED⟩ := hsb
  have ht1' : t ≠ 1 := by
    rintro rfl; apply hED; rw [← hE, AffineMap.lineMap_apply_one]
  have ht0' : t ≠ 0 := by
    rintro rfl; apply hEC; rw [← hE, AffineMap.lineMap_apply_zero]
  have h1t : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm ht1')
  have hCE1 : (1 - t) • (C - E) = (-t) • (D - E) := by
    rw [← hE, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; module
  set k : ℝ := (1 - t)⁻¹ * (-t) with hk
  have hkneg : k < 0 := mul_neg_of_pos_of_neg (inv_pos.2 (by
    rcases lt_or_eq_of_le ht1 with h | h
    · linarith
    · exact absurd h ht1')) (by
    rcases lt_or_eq_of_le ht0 with h | h
    · linarith
    · exact absurd h.symm ht0')
  have hCE : C - E = k • (D - E) := by
    rw [hk, mul_smul, ← hCE1, smul_smul, inv_mul_cancel₀ h1t, one_smul]
  -- vectors from `E`
  obtain ⟨a, rfl⟩ : ∃ a, A = E + a := ⟨A - E, by abel⟩
  obtain ⟨d, rfl⟩ : ∃ d, D = E + d := ⟨D - E, by abel⟩
  have ha' : E + a - E = a := add_sub_cancel_left E a
  have hd' : E + d - E = d := add_sub_cancel_left E d
  rw [ha'] at hnA
  rw [hd'] at hnD hCE
  have han : inner ℝ a n = 0 := by rw [real_inner_comm]; exact hnA
  have hdn : inner ℝ d n = 0 := by rw [real_inner_comm]; exact hnD
  have hq : inner ℝ a d < 0 := by
    have h := hobt
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, ha', hd'] at h
    exact InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.2 h
  have hind : ∀ x y : ℝ, x • a = y • d → x = 0 := by
    intro x y hxy
    by_contra hx
    apply hAl
    have : E + a = AffineMap.lineMap E (E + d) (y / x) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hd', div_eq_inv_mul, mul_smul, ← hxy,
        smul_smul, inv_mul_cancel₀ hx, one_smul, add_comm]
    rw [this]
    exact AffineMap.lineMap_mem _ hEl hDl
  have hspan : ∀ (u v : Ha.P3) (x y : ℝ), x • u + y • v ∈ Submodule.span ℝ {u, v} := fun u v x y =>
    Submodule.mem_span_pair.2 ⟨x, y, rfl⟩
  have hda : inner ℝ d a = inner ℝ a d := real_inner_comm _ _
  have hna : inner ℝ n a = 0 := by rw [real_inner_comm]; exact han
  have hnd : inner ℝ n d = 0 := by rw [real_inner_comm]; exact hdn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := angle_add_angle_eq_pi_of_angle_eq_pi (E + a) hCED
    linarith
  · apply Ha.not_perp (a := a) (d := d) (w0 := C - E) hn han hdn hind
    · apply Ha.dir_le (p := E) (by simp)
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · simp
      · rw [ha']; simpa using hspan a n 1 0
      · rw [add_sub_cancel_left]; simpa using hspan a n 0 1
    · apply Ha.dir_le (p := E) (by simp)
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · simp
      · rw [hCE]; simpa using hspan d n k 0
      · rw [add_sub_cancel_left]; simpa using hspan d n 0 1
    · have := Ha.vsub_mem_dir (s := {E, E + a, E + n}) (p := E + a) (q := E) (by simp) (by simp)
      rwa [ha'] at this
    · exact Ha.vsub_mem_dir (by simp) (by simp)
    · rw [hCE, real_inner_smul_right]
      exact (mul_pos_of_neg_of_neg hkneg hq).ne'
  · intro hAE H hH hperp
    have hdd : inner ℝ d d = inner ℝ a a := by
      rw [dist_eq_norm, dist_eq_norm, ha', norm_sub_rev, hd'] at hAE
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hAE]
    have hnn : 0 < inner ℝ n n := real_inner_self_pos.2 hn
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hH
    have hHv : AffineMap.lineMap (E + a) (E + d) r = E + (a + r • (d - a)) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
    rw [hHv] at hperp ⊢
    have hr : r = 1 / 2 := by
      have e1 : E - (E + (a + r • (d - a))) = -(a + r • (d - a)) := by abel
      have e2 : E + d - (E + a) = d - a := by abel
      rw [e1, e2] at hperp
      simp only [inner_neg_left, inner_add_left, inner_sub_left, inner_sub_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hda, hdd] at hperp
      have hpos : 0 < inner ℝ a a - inner ℝ a d := by
        have := real_inner_self_nonneg (x := a); linarith
      have : (inner ℝ a a - inner ℝ a d) * (2 * r - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    subst hr
    have eAH : E + a - (E + (a + (1 / 2 : ℝ) • (d - a))) = (-(1 / 2 : ℝ)) • (d - a) := by module
    have eHD : E + (a + (1 / 2 : ℝ) • (d - a)) - (E + d) = (-(1 / 2 : ℝ)) • (d - a) := by module
    have eHE : E + (a + (1 / 2 : ℝ) • (d - a)) - E = (1 / 2 : ℝ) • (a + d) := by module
    have hAH2 : dist (E + a) (E + (a + (1 / 2 : ℝ) • (d - a))) ^ 2 =
        (inner ℝ a a - inner ℝ a d) / 2 := by
      rw [Ha.dsq, eAH]
      simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hda, hdd]
      ring
    have hHE2 : dist (E + (a + (1 / 2 : ℝ) • (d - a))) E ^ 2 = (inner ℝ a a + inner ℝ a d) / 2 := by
      rw [Ha.dsq, eHE]
      simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hda, hdd]
      ring
    -- distance from `H` to a point `E + s n` of the perpendicular
    have hHZ2 : ∀ s : ℝ, dist (E + (a + (1 / 2 : ℝ) • (d - a))) (AffineMap.lineMap E (E + n) s) ^ 2 =
        (inner ℝ a a + inner ℝ a d) / 2 + s ^ 2 * inner ℝ n n := by
      intro s
      have e : E + (a + (1 / 2 : ℝ) • (d - a)) - AffineMap.lineMap E (E + n) s =
          (1 / 2 : ℝ) • (a + d) - s • n := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
      rw [Ha.dsq, e]
      simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hda, hdd, han, hna, hdn, hnd]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dist_eq_norm, dist_eq_norm, eAH, eHD]
    · apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
      rw [hAH2, hHE2]; linarith
    · refine ⟨AffineMap.lineMap E (E + n) (Real.sqrt (-inner ℝ a d / inner ℝ n n)),
        AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩
      apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
      rw [hHZ2, hAH2, Real.sq_sqrt (div_nonneg (by linarith) hnn.le)]
      field_simp
      ring
    · intro Z hZ hHZ
      obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hZ
      have hs : s ^ 2 * inner ℝ n n = -inner ℝ a d := by
        have h : dist (E + (a + (1 / 2 : ℝ) • (d - a))) (AffineMap.lineMap E (E + n) s) ^ 2 =
            dist (E + a) (E + (a + (1 / 2 : ℝ) • (d - a))) ^ 2 := by rw [hHZ]
        rw [hHZ2, hAH2] at h
        linarith
      have hZv : AffineMap.lineMap E (E + n) s = E + s • n := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, add_comm]
      rw [hZv]
      refine ⟨?_, ?_⟩
      · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
          vsub_eq_sub, vsub_eq_sub]
        have e1 : E + a - (E + s • n) = a - s • n := by abel
        have e2 : E + d - (E + s • n) = d - s • n := by abel
        rw [e1, e2]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          han, hna, hdn, hnd]
        linarith
      · apply Ha.not_perp (a := a) (d := d) (w0 := (2 * s) • n - (2 : ℝ) • d) hn han hdn hind
        · apply Ha.dir_le (p := E + a) (by simp)
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · simp
          · rw [add_sub_cancel_left]; simpa using hspan a n 0 1
          · convert hspan a n (-2) (2 * s) using 1; module
          · convert hspan a n (-2) (2 * s + 1) using 1; module
        · apply Ha.dir_le (p := E + d) (by simp)
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · simp
          · rw [add_sub_cancel_left]; simpa using hspan d n 0 1
          · convert hspan d n (-2) (2 * s) using 1; module
          · convert hspan d n (-2) (2 * s + 1) using 1; module
        · have h1 := Ha.vsub_mem_dir
            (s := {E + a, E + a + n, E + s • n + (E + s • n - (E + a)),
              E + s • n + (E + s • n - (E + a)) + n})
            (p := E + s • n + (E + s • n - (E + a))) (q := E + a) (by simp) (by simp)
          have h2 := Ha.vsub_mem_dir
            (s := {E + a, E + a + n, E + s • n + (E + s • n - (E + a)),
              E + s • n + (E + s • n - (E + a)) + n})
            (p := E + a + n) (q := E + a) (by simp) (by simp)
          have := Submodule.add_mem _ (Submodule.smul_mem _ (-(1 / 2 : ℝ)) h1) (Submodule.smul_mem _ s h2)
          convert this using 1; module
        · convert Ha.vsub_mem_dir
            (s := {E + d, E + d + n, E + s • n + (E + s • n - (E + d)),
              E + s • n + (E + s • n - (E + d)) + n})
            (p := E + s • n + (E + s • n - (E + d))) (q := E + d) (by simp) (by simp) using 1
          module
        · simp only [inner_sub_right, real_inner_smul_right, han]
          intro h; linarith

section Div

open Filter Topology
private lemma null_lin (L : Pt →ₗ[ℝ] ℝ) (hL : L ≠ 0) (c : ℝ) : volume {x : Pt | L x = c} = 0 := by
  by_cases h : ∃ p, L p = c
  · obtain ⟨p, hp⟩ := h
    have : {x : Pt | L x = c} = (fun x => x + (-p)) ⁻¹' (LinearMap.ker L : Set Pt) := by
      ext x
      show L x = c ↔ L (x + -p) = 0
      rw [map_add, map_neg, hp, ← sub_eq_add_neg, sub_eq_zero]
    rw [this, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume _ (fun h => hL (LinearMap.ker_eq_top.1 h))
  · push_neg at h
    have : {x : Pt | L x = c} = ∅ := by ext x; simp [h x]
    rw [this, measure_empty]

private lemma div_ivt (F : Set Pt) (hF : MeasurableSet F) (hA : 0 < area F) (φ : Pt → ℝ)
    (hφ : Measurable φ) (hnull : ∀ c, volume {x | φ x = c} = 0) (lo hi : ℝ) (hlh : lo < hi)
    (h0 : volume {x ∈ F | φ x < lo} = 0) (h1 : volume {x ∈ F | φ x < hi} = volume F)
    (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ t 0 = lo ∧ t (Fin.last n) = hi ∧
      ∀ i : Fin n, area {x ∈ F | t i.castSucc ≤ φ x ∧ φ x < t i.succ} = w i / (∑ j, w j) * area F := by
  have hfin : volume F ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hA).2.ne
  have hms : ∀ t, MeasurableSet {x ∈ F | φ x < t} := fun t =>
    hF.inter (measurableSet_lt hφ measurable_const)
  have hfs : ∀ s : Set Pt, s ⊆ F → volume s ≠ ⊤ := fun s hs =>
    ne_top_of_le_ne_top hfin (measure_mono hs)
  set G : ℝ → ℝ := fun t => (volume {x ∈ F | φ x < t}).toReal with hG
  have hstrip : ∀ a b, a ≤ b → G b - G a = area {x ∈ F | a ≤ φ x ∧ φ x < b} := by
    intro a b hab
    have he : {x ∈ F | a ≤ φ x ∧ φ x < b} = {x ∈ F | φ x < b} \ {x ∈ F | φ x < a} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_diff, not_and, not_lt]
      constructor
      · rintro ⟨hx, h1, h2⟩; exact ⟨⟨hx, h2⟩, fun _ => h1⟩
      · rintro ⟨⟨hx, h2⟩, h1⟩; exact ⟨hx, h1 hx, h2⟩
    have hsub : {x ∈ F | φ x < a} ⊆ {x ∈ F | φ x < b} := fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 hab⟩
    rw [area, he, measure_diff hsub (hms a).nullMeasurableSet (hfs _ fun x hx => hx.1),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (hfs _ fun x hx => hx.1)]
  have hmono : Monotone G := fun a b hab =>
    ENNReal.toReal_mono (hfs _ fun x hx => hx.1) (measure_mono fun x hx => ⟨hx.1, lt_of_lt_of_le hx.2 hab⟩)
  have hcont : Continuous G := by
    rw [Metric.continuous_iff]
    intro t ε hε
    set s : ℝ → Set Pt := fun r => {x ∈ F | |φ x - t| ≤ r} with hs
    have hT := tendsto_measure_biInter_gt (μ := volume) (s := s) (a := (0 : ℝ))
      (fun r _ => by
        exact (hF.inter (measurableSet_le (continuous_abs.measurable.comp (hφ.sub measurable_const))
          measurable_const)).nullMeasurableSet)
      (fun i j _ hij x hx => ⟨hx.1, le_trans hx.2 hij⟩) ⟨1, one_pos, hfs _ fun x hx => hx.1⟩
    have hI : volume (⋂ r > (0 : ℝ), s r) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (hnull t)
      simp only [Set.mem_iInter] at hx
      show φ x = t
      by_contra hne
      have hp : 0 < |φ x - t| := abs_pos.2 (sub_ne_zero.2 hne)
      have := (hx (|φ x - t| / 2) (by linarith)).2
      linarith
    rw [hI] at hT
    have hε2 : (0 : ENNReal) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by linarith)
    obtain ⟨r, hr, hr0⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) _ hε2).and self_mem_nhdsWithin |>.exists
    refine ⟨r, hr0, fun u hu => ?_⟩
    rw [Real.dist_eq] at hu ⊢
    have hbound : ∀ a b, a ≤ b → (a = t ∨ b = t) → b - a < r → G b - G a ≤ ε / 2 := by
      intro a b hab hab' hbr
      rw [hstrip a b hab]
      have hsub : {x ∈ F | a ≤ φ x ∧ φ x < b} ⊆ s r := by
        intro x hx
        refine ⟨hx.1, ?_⟩
        rw [abs_le]
        rcases hab' with h | h <;> subst h <;> constructor <;> linarith [hx.2.1, hx.2.2]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_trans (measure_mono hsub) hr)
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    rcases le_total u t with h | h
    · have := hbound u t h (Or.inr rfl) (by rw [abs_lt] at hu; linarith)
      have := hmono h
      rw [abs_lt]; constructor <;> linarith
    · have := hbound t u h (Or.inl rfl) (by rw [abs_lt] at hu; linarith)
      have := hmono h
      rw [abs_lt]; constructor <;> linarith
  -- targets
  set W := ∑ j, w j with hW
  set A := area F with hAdef
  let w' : ℕ → ℝ := fun j => if h : j < n then w ⟨j, h⟩ else 0
  have hw'0 : ∀ j, 0 ≤ w' j := fun j => by
    simp only [w']; split_ifs with h
    · exact (hw _).le
    · exact le_rfl
  have hWr : W = ∑ j ∈ Finset.range n, w' j := by
    rw [hW, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w', j.isLt]
  have hWpos : 0 < W := Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let c : ℕ → ℝ := fun i => (∑ j ∈ Finset.range i, w' j) / W * A
  have hc0 : c 0 = 0 := by simp [c]
  have hcn : c n = A := by simp only [c]; rw [← hWr, div_self hWpos.ne', one_mul]
  have hcsucc : ∀ i : Fin n, c (i + 1) - c i = w i / W * A := by
    intro i
    simp only [c, Finset.sum_range_succ]
    simp only [w', i.isLt, dite_true, Fin.eta]
    ring
  have hcle : ∀ i ≤ n, 0 ≤ c i ∧ c i ≤ A := by
    intro i hi
    have hA0 : 0 ≤ A := hA.le
    have hs0 : 0 ≤ ∑ j ∈ Finset.range i, w' j := Finset.sum_nonneg fun j _ => hw'0 j
    have hsW : ∑ j ∈ Finset.range i, w' j ≤ W := by
      rw [hWr]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun j _ _ => hw'0 j
    refine ⟨by positivity, ?_⟩
    calc c i = (∑ j ∈ Finset.range i, w' j) / W * A := rfl
      _ ≤ W / W * A := by gcongr
      _ = A := by rw [div_self hWpos.ne', one_mul]
  have hGlo : G lo = 0 := by simp only [G, h0, ENNReal.toReal_zero]
  have hGhi : G hi = A := by simp only [G, h1, A, area]
  have hex : ∀ i : Fin (n + 1), ∃ s, G s = c i ∧ (i = 0 → s = lo) ∧ (i = Fin.last n → s = hi) := by
    intro i
    have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    by_cases hi0 : i = 0
    · subst hi0
      exact ⟨lo, by rw [hGlo]; simp [hc0], fun _ => rfl, fun h => absurd h hne⟩
    by_cases hil : i = Fin.last n
    · subst hil
      exact ⟨hi, by rw [hGhi]; simp [hcn], fun h => absurd h.symm hne, fun _ => rfl⟩
    have hmem : c i ∈ Set.Icc (G lo) (G hi) := by
      rw [hGlo, hGhi]; exact hcle i (Nat.lt_succ_iff.1 i.isLt)
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hlh.le hcont.continuousOn hmem
    exact ⟨s, hs, fun h => absurd h hi0, fun h => absurd h hil⟩
  choose t ht using hex
  have hlt : ∀ i : Fin n, t i.castSucc < t i.succ := by
    intro i
    by_contra hle
    push_neg at hle
    have h1 := hmono hle
    rw [(ht _).1, (ht _).1] at h1
    have h2 := hcsucc i
    simp only [Fin.coe_castSucc, Fin.val_succ] at h1
    have : 0 < w i / W * A := by have := hw i; positivity
    linarith
  refine ⟨t, Fin.strictMono_iff_lt_succ.2 hlt, (ht 0).2.1 rfl, (ht _).2.2 rfl, fun i => ?_⟩
  rw [← hstrip _ _ (hlt i).le, (ht _).1, (ht _).1]
  simp only [Fin.coe_castSucc, Fin.val_succ]
  exact hcsucc i

/-- `hero-dioptra-c24-div` (ch. 24): "this measurement is useful when one must also divide the area into the given
parts. Let it be required to divide it into seven equal parts by parallel lines ..." (the seven equal parts are the
example; the claim is for any given parts, as positive weights `w`). Any field (bounded, measurable, of positive area)
and any direction `v` of the parallels: there are parallel lines `⟪x, v⟫ = t i`, the outer ones enclosing the field,
cutting off strips whose areas are as the given parts. -/
def c07 : Prop :=
  ∀ (F : Set Pt), MeasurableSet F → Bornology.IsBounded F → 0 < area F → ∀ (v : Pt), v ≠ 0 →
    ∀ (n : ℕ) (w : Fin n → ℝ), 0 < n → (∀ i, 0 < w i) →
    ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧
      F ⊆ {x | t 0 ≤ inner ℝ x v ∧ inner ℝ x v < t (Fin.last n)} ∧
      ∀ i : Fin n, area {x ∈ F | t i.castSucc ≤ inner ℝ x v ∧ inner ℝ x v < t i.succ}
        = w i / (∑ j, w j) * area F

theorem c07_true : c07 := by
  intro F hF hb hA v hv n w hn hw
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  set R := |C| * ‖v‖ with hR
  have hR0 : 0 ≤ R := by positivity
  have hxv : ∀ x ∈ F, |inner ℝ x v| ≤ R := fun x hx =>
    le_trans (abs_real_inner_le_norm x v)
      (mul_le_mul_of_nonneg_right (le_trans (hC x hx) (le_abs_self C)) (norm_nonneg v))
  let L : Pt →ₗ[ℝ] ℝ :=
    { toFun := fun x => inner ℝ x v
      map_add' := fun x y => inner_add_left x y v
      map_smul' := fun c x => real_inner_smul_left x v c }
  have hL : L ≠ 0 := by
    intro h
    have : L v = 0 := by rw [h]; rfl
    exact hv (inner_self_eq_zero.1 this)
  obtain ⟨t, hmono, ht0, htl, hpart⟩ := div_ivt F hF hA (fun x => inner ℝ x v)
    (continuous_id.inner continuous_const).measurable (fun c => null_lin L hL c) (-R) (R + 1)
    (by linarith)
    (by
      have : {x ∈ F | inner ℝ x v < -R} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro hx; linarith [(abs_le.1 (hxv x hx)).1]
      rw [this, measure_empty])
    (by
      congr 1; ext x
      simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
      intro hx; linarith [(abs_le.1 (hxv x hx)).2])
    n hn w hw
  refine ⟨t, hmono, fun x hx => ?_, hpart⟩
  rw [ht0, htl]
  exact ⟨(abs_le.1 (hxv x hx)).1, by linarith [(abs_le.1 (hxv x hx)).2]⟩

/-- `hero-dioptra-c26` (ch. 26): "To divide the given area through the given point into the given parts ... and so
we shall divide the area into the given parts from the point `M`." Any field, any point `M`, any given parts
(positive weights): there are rays from `M` at angles `α 0 < ... < α n = α 0 + 2π` whose sectors cut the field in
parts with areas as the weights. -/
def c09 : Prop :=
  ∀ (F : Set Pt), (MeasurableSet F ∧ Bornology.IsBounded F ∧ 0 < area F) →
    ∀ (M : Pt) (n : ℕ) (w : Fin n → ℝ), 0 < n → (∀ i, 0 < w i) →
    ∃ α : Fin (n + 1) → ℝ, StrictMono α ∧ α (Fin.last n) = α 0 + 2 * Real.pi ∧
      ∀ i : Fin n,
        area {x ∈ F | x ≠ M ∧ ∃ k : ℤ,
            α i.castSucc ≤ Complex.arg ⟨(x - M) 0, (x - M) 1⟩ + 2 * Real.pi * k ∧
            Complex.arg ⟨(x - M) 0, (x - M) 1⟩ + 2 * Real.pi * k < α i.succ}
          = w i / (∑ j, w j) * area F

theorem c09_true : c09 := by
  rintro F ⟨hF, -, hA⟩ M n w hn hw
  set φ : Pt → ℝ := fun x => Complex.arg ⟨(x - M) 0, (x - M) 1⟩ with hφdef
  have hcoord : ∀ i, Continuous (fun x : Pt => (x - M) i) := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_id.sub continuous_const)
  have hφm : Measurable φ := by
    have he : (fun x : Pt => (⟨(x - M) 0, (x - M) 1⟩ : ℂ)) =
        fun x => (((x - M) 0 : ℝ) : ℂ) + (((x - M) 1 : ℝ) : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    have hc : Continuous (fun x : Pt => (⟨(x - M) 0, (x - M) 1⟩ : ℂ)) := by
      rw [he]
      exact (Complex.continuous_ofReal.comp (hcoord 0)).add
        ((Complex.continuous_ofReal.comp (hcoord 1)).mul continuous_const)
    exact Complex.measurable_arg.comp hc.measurable
  have hnull : ∀ θ, volume {x | φ x = θ} = 0 := by
    intro θ
    let L : Pt →ₗ[ℝ] ℝ :=
      { toFun := fun x => x 0 * Real.sin θ - x 1 * Real.cos θ
        map_add' := fun x y => by simp only [PiLp.add_apply]; ring
        map_smul' := fun c x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hL : L ≠ 0 := by
      intro h
      have h0 : L (EuclideanSpace.single 0 1) = 0 := by rw [h]; rfl
      have h1 : L (EuclideanSpace.single 1 1) = 0 := by rw [h]; rfl
      simp [L] at h0 h1
      have := Real.sin_sq_add_cos_sq θ
      rw [h0, h1] at this; norm_num at this
    refine measure_mono_null (fun x hx => ?_) (null_lin L hL (L M))
    simp only [Set.mem_setOf_eq] at hx ⊢
    show x 0 * Real.sin θ - x 1 * Real.cos θ = M 0 * Real.sin θ - M 1 * Real.cos θ
    set z : ℂ := ⟨(x - M) 0, (x - M) 1⟩ with hz
    have hre : z.re = x 0 - M 0 := by simp [z]
    have him : z.im = x 1 - M 1 := by simp [z]
    by_cases h0 : z = 0
    · have a := congrArg Complex.re h0; have b := congrArg Complex.im h0
      simp only [Complex.zero_re, Complex.zero_im] at a b
      rw [hre] at a; rw [him] at b
      have : x 0 = M 0 := by linarith
      have : x 1 = M 1 := by linarith
      simp [*]
    · have hz0 : 0 < ‖z‖ := norm_pos_iff.2 h0
      have hs := Complex.sin_arg z
      have hc := Complex.cos_arg h0
      have : φ x = z.arg := rfl
      rw [← hx, this, hs, hc, hre, him]
      field_simp
      ring
  have hlt : ∀ x, φ x ≤ Real.pi := fun x => Complex.arg_le_pi _
  have hgt : ∀ x, -Real.pi < φ x := fun x => Complex.neg_pi_lt_arg _
  obtain ⟨α, hmono, h0, hl, hpart⟩ := div_ivt F hF hA φ hφm hnull (-Real.pi) Real.pi
    (by linarith [Real.pi_pos])
    (by
      have : {x ∈ F | φ x < -Real.pi} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _; exact (hgt x).le
      rw [this, measure_empty])
    (by
      have : {x ∈ F | φ x < Real.pi} = F \ {x | φ x = Real.pi} := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_diff]
        exact ⟨fun h => ⟨h.1, h.2.ne⟩, fun h => ⟨h.1, lt_of_le_of_ne (hlt x) h.2⟩⟩
      rw [this, measure_diff_null (hnull _)])
    n hn w hw
  refine ⟨α, hmono, by rw [hl, h0]; ring, fun i => ?_⟩
  rw [← hpart i]
  have hbd : ∀ j, -Real.pi ≤ α j ∧ α j ≤ Real.pi := by
    intro j
    rw [← h0, ← hl]
    exact ⟨hmono.monotone (Fin.zero_le j), hmono.monotone (Fin.le_last j)⟩
  set N : Set Pt := {M} ∪ {x | φ x = Real.pi} with hN
  have hN0 : volume N = 0 := by
    rw [hN]; exact measure_union_null (measure_singleton M) (hnull _)
  have hS : {x ∈ F | x ≠ M ∧ ∃ k : ℤ, α i.castSucc ≤ φ x + 2 * Real.pi * k ∧
        φ x + 2 * Real.pi * k < α i.succ} \ N =
      {x ∈ F | α i.castSucc ≤ φ x ∧ φ x < α i.succ} \ N := by
    ext x
    simp only [Set.mem_diff, Set.mem_setOf_eq, hN, Set.mem_union, Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨⟨hx, hxM, k, hk1, hk2⟩, hnM, hnπ⟩
      refine ⟨⟨hx, ?_⟩, hnM, hnπ⟩
      have hlt' : φ x < Real.pi := lt_of_le_of_ne (hlt x) hnπ
      have hk : k = 0 := by
        rcases lt_trichotomy k 0 with h | h | h
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
          nlinarith [Real.pi_pos, (hbd i.castSucc).1]
        · exact h
        · have : (1 : ℝ) ≤ k := by exact_mod_cast h
          nlinarith [Real.pi_pos, (hbd i.succ).2, hgt x]
      subst hk; simpa using And.intro hk1 hk2
    · rintro ⟨⟨hx, h1, h2⟩, hnM, hnπ⟩
      exact ⟨⟨hx, hnM, 0, by simpa using h1, by simpa using h2⟩, hnM, hnπ⟩
  simp only [area]
  rw [← measure_diff_null hN0, hS, measure_diff_null hN0]

end Div

/-! ## Hero, Mechanics -/

/-- `hero-mechanica-i-4` (I.4): "making the diameter `γε` twice the diameter `ζδ`, the arc `εζγ` will be double the
arc `ζηδ`, for Archimedes has already proved this" (the arcs are the semicircles on those diameters). -/
def c20 : Prop :=
  ∀ α e β d : Pt, d ≠ β → dist e α = 2 * dist d β → μH[1] (Ha.semi α e) = 2 * μH[1] (Ha.semi β d)

theorem c20_true : c20 := by
  intro α e β d hd hrad
  have hdb : 0 < dist d β := dist_pos.2 hd
  have he : e ≠ α := by intro h; rw [h, dist_self] at hrad; linarith
  have hN : 0 < (d - β) 0 ^ 2 + (d - β) 1 ^ 2 := by
    have := Prop43to46Aux.nsq_pos hd.symm; simpa using this
  have hU : 0 < (e - α) 0 ^ 2 + (e - α) 1 ^ 2 := by
    have := Prop43to46Aux.nsq_pos he.symm; simpa using this
  have hUN : (e - α) 0 ^ 2 + (e - α) 1 ^ 2 = 4 * ((d - β) 0 ^ 2 + (d - β) 1 ^ 2) := by
    have h : dist e α ^ 2 = (2 * dist d β) ^ 2 := by rw [hrad]
    rw [mul_pow, Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord] at h
    simp only [PiLp.sub_apply]; linarith
  have hz1 : (Ha.cdiv (e - α) (d - β)) 0 ^ 2 + (Ha.cdiv (e - α) (d - β)) 1 ^ 2 = ((2 : ℝ≥0) : ℝ) ^ 2 := by
    rw [Ha.cdiv0, Ha.cdiv1]
    field_simp
    simp only [NNReal.coe_ofNat]
    linear_combination ((d - β) 0 ^ 2 + (d - β) 1 ^ 2) * hUN
  have hz2 : (Ha.cdiv (d - β) (e - α)) 0 ^ 2 + (Ha.cdiv (d - β) (e - α)) 1 ^ 2 =
      ((2⁻¹ : ℝ≥0) : ℝ) ^ 2 := by
    rw [Ha.cdiv0, Ha.cdiv1, NNReal.coe_inv, NNReal.coe_ofNat]
    field_simp
    linear_combination (-(e - α) 0 ^ 2 - (e - α) 1 ^ 2) * hUN
  have hf := Ha.lip α β (Ha.cdiv (e - α) (d - β)) 2 hz1
  have hg := Ha.lip β α (Ha.cdiv (d - β) (e - α)) 2⁻¹ hz2
  have s1 : Ha.semi α e ⊆ (fun p => α + Ha.cmul (Ha.cdiv (e - α) (d - β)) (p - β)) '' Ha.semi β d := by
    intro p hp
    exact ⟨_, Ha.maps_semi he hd hp, Ha.cancel α β (e - α) (d - β) p hU.ne' hN.ne'⟩
  have s2 : Ha.semi β d ⊆ (fun p => β + Ha.cmul (Ha.cdiv (d - β) (e - α)) (p - α)) '' Ha.semi α e := by
    intro p hp
    exact ⟨_, Ha.maps_semi hd he hp, Ha.cancel β α (d - β) (e - α) p hN.ne' hU.ne'⟩
  have i1 : μH[1] (Ha.semi α e) ≤ 2 * μH[1] (Ha.semi β d) := by
    calc μH[1] (Ha.semi α e) ≤ μH[1] (_ '' Ha.semi β d) := measure_mono s1
      _ ≤ ((2 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Ha.semi β d) := hf.hausdorffMeasure_image_le zero_le_one _
      _ = 2 * μH[1] (Ha.semi β d) := by rw [ENNReal.rpow_one]; rfl
  have i2 : μH[1] (Ha.semi β d) ≤ 2⁻¹ * μH[1] (Ha.semi α e) := by
    calc μH[1] (Ha.semi β d) ≤ μH[1] (_ '' Ha.semi α e) := measure_mono s2
      _ ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Ha.semi α e) := hg.hausdorffMeasure_image_le zero_le_one _
      _ = 2⁻¹ * μH[1] (Ha.semi α e) := by rw [ENNReal.rpow_one, ENNReal.coe_inv_two]
  apply le_antisymm i1
  calc 2 * μH[1] (Ha.semi β d) ≤ 2 * (2⁻¹ * μH[1] (Ha.semi α e)) := by gcongr
    _ = μH[1] (Ha.semi α e) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- `hero-mechanica-i-8` (I.8): "Take a rectangle `αβδγ` with the diagonal `αδ`; let the point `α` run uniformly on
`αβ`, and let `αβ` move uniformly along `αγ, βδ`, always parallel to `γδ`, the time in which the point reaches `β`
being equal to the time in which the line reaches `γδ`. I say that the point covers two unequal lines in the same
time ... the point is always on the diagonal `αδ` ... the two lines `αδ` and `αβ` are different." -/
def c25 : Prop :=
  ∀ A B C : Pt, A ≠ B → A ≠ C → ∠ B A C = π / 2 →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, A + t • (B - A) + t • (C - A) ∈ segment ℝ A (B + (C - A))) ∧
      A + (1 : ℝ) • (B - A) + (1 : ℝ) • (C - A) = B + (C - A) ∧ dist A (B + (C - A)) ≠ dist A B

theorem c25_true : c25 := by
  intro A B C hAB hAC hA
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [segment_eq_image_lineMap]
    refine ⟨t, ht, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
  · simp only [one_smul]; abel
  · intro h
    have hp := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord B A C).1 hA
    have h2 : dist A (B + (C - A)) ^ 2 = dist A B ^ 2 := by rw [h]
    rw [Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord] at h2
    simp only [PiLp.add_apply, PiLp.sub_apply] at h2
    have := Prop43to46Aux.nsq_pos hAC
    nlinarith

end OldestOpen.Listed.r3u34
