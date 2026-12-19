import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u44, half b: *Jiuzhang suanshu* V (after 9) - VII (after 6)

Conventions (not fixed by the rules):
* Space is `ℝ × Pt`: the first coordinate is the height, the second the position in the horizontal plane `Pt`
  (`OldestOpen.Euclid.Basic`); volume is Lebesgue measure (`Hb.vol3`). Every solid can be moved so that its
  height is vertical, so this loses no generality; the base may sit anywhere and in any orientation in the plane.
* A frame of the plane is a point `o` and an orthonormal basis `B`; `Hb.crd B o p` are the coordinates of `p`
  relative to `o` along `B 0` (first) and `B 1` (second). A solid "with rectangular horizontal sections" is
  `Hb.slab B o h P R Q U`: at height `z ∈ [0, h]` it holds the points whose first coordinate lies in `[P z, R z]`
  and whose second coordinate `r` lies in `[Q z s, U z s]` (`s` the first coordinate). Each named solid below is
  the convex hull of its vertices, written by its horizontal sections (these are the Minkowski combinations of
  bottom and top). The first coordinate runs along the length (袤), the second along the width (廣).
* The named solids follow Liu Hui's descriptions: the 方亭 and 方錐 are regular (top square / apex centred above
  the base), the 壍堵 is half a box cut along a diagonal plane (ridge above a side of its base), the 陽馬 has its
  apex above a corner of its base. Where the problem's words do not fix the position, it is left free: the 鼈臑 is
  spanned by a lower edge along the width and an upper edge along the length, at any offsets; the 芻甍's ridge and
  the 芻童's top lie anywhere at the height. The 羡除 is the convex hull of three parallel horizontal edges in two
  vertical planes: the top front edge (上廣), the bottom front edge (下廣) below it at the depth (深), and the far
  edge (末廣, no depth) at the top level at the length (袤) away, each at any offset along its own line.
* Round solids are right: the cylinder, cone and frustum have a vertical axis through the centre `c`; the half and
  quarter heaps (c39) are the cone cut by one vertical plane through the axis, or by two perpendicular ones, and
  their "lower circumference" is the arc only (Liu Hui: 依垣之周半於全周).
* Rules with fractions are stated over `ℚ`.
-/

namespace OldestOpen.Listed.r3u44

open MeasureTheory Set Real OldestOpen.Euclid

namespace Hb

/-- Volume of a solid. -/
noncomputable def vol3 (S : Set (ℝ × Pt)) : ℝ := (volume S).toReal

/-- Coordinates of `p` relative to `o` along `B 0` and `B 1`. -/
noncomputable def crd (B : OrthonormalBasis (Fin 2) ℝ Pt) (o p : Pt) : ℝ × ℝ :=
  MeasurableEquiv.finTwoArrow (WithLp.ofLp (B.repr (p - o)))

/-- The solid whose section at height `z ∈ [0,h]` is `{P z ≤ s ≤ R z, Q z s ≤ r ≤ U z s}` in frame coordinates. -/
noncomputable def slab (B : OrthonormalBasis (Fin 2) ℝ Pt) (o : Pt) (h : ℝ) (P R : ℝ → ℝ) (Q U : ℝ → ℝ → ℝ) : Set (ℝ × Pt) :=
  {x | x.1 ∈ Icc 0 h ∧ (crd B o x.2).1 ∈ Icc (P x.1) (R x.1) ∧
    (crd B o x.2).2 ∈ Icc (Q x.1 (crd B o x.2).1) (U x.1 (crd B o x.2).1)}

/-- The same solid in coordinates. -/
noncomputable def box3 (h : ℝ) (P R : ℝ → ℝ) (Q U : ℝ → ℝ → ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {x | x.1 ∈ Icc 0 h ∧ x.2.1 ∈ Icc (P x.1) (R x.1) ∧ x.2.2 ∈ Icc (Q x.1 x.2.1) (U x.1 x.2.1)}

/-- A solid with round horizontal sections: at height `z ∈ [0,h]` the closed disc of centre `c`, radius `ρ z`. -/
noncomputable def dsol (c : Pt) (h : ℝ) (ρ : ℝ → ℝ) : Set (ℝ × Pt) := {x | x.1 ∈ Icc 0 h ∧ dist x.2 c ≤ ρ x.1}

/-- 圓堢壔: the cylinder of radius `r`, height `h`. -/
noncomputable def cyl (c : Pt) (r h : ℝ) : Set (ℝ × Pt) := dsol c h (fun _ => r)

/-- 圓錐: the right cone of base radius `r`, height `h`. -/
noncomputable def cone (c : Pt) (r h : ℝ) : Set (ℝ × Pt) := dsol c h (fun z => r * (1 - z / h))

/-- 圓亭: the frustum of a right cone, lower radius `r₁`, upper radius `r₂`, height `h`. -/
noncomputable def rfrust (c : Pt) (r₁ r₂ h : ℝ) : Set (ℝ × Pt) := dsol c h (fun z => r₁ + (r₂ - r₁) * (z / h))

/-- A heap against a wall: the half of the cone on one side of a vertical plane through its axis. -/
noncomputable def halfcone (B : OrthonormalBasis (Fin 2) ℝ Pt) (c : Pt) (r h : ℝ) : Set (ℝ × Pt) :=
  {x | x ∈ cone c r h ∧ 0 ≤ (crd B c x.2).1}

/-- A heap in an inner corner: the quarter of the cone between two perpendicular vertical planes through its axis. -/
noncomputable def qcone (B : OrthonormalBasis (Fin 2) ℝ Pt) (c : Pt) (r h : ℝ) : Set (ℝ × Pt) :=
  {x | x ∈ cone c r h ∧ 0 ≤ (crd B c x.2).1 ∧ 0 ≤ (crd B c x.2).2}

/-- 方亭: lower square side `a`, upper square side `b` centred above it, height `h`. -/
noncomputable def fangting (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (a b h : ℝ) : Set (ℝ × Pt) :=
  slab B o h (fun z => (a - b) / 2 * (z / h)) (fun z => (a - b) / 2 * (z / h) + (a + (b - a) * (z / h)))
    (fun z _ => (a - b) / 2 * (z / h)) (fun z _ => (a - b) / 2 * (z / h) + (a + (b - a) * (z / h)))

/-- 方錐: square base of side `a`, apex at height `h` above its centre. -/
noncomputable def fangzhui (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (a h : ℝ) : Set (ℝ × Pt) :=
  slab B o h (fun z => a / 2 * (z / h)) (fun z => a / 2 * (z / h) + a * (1 - z / h))
    (fun z _ => a / 2 * (z / h)) (fun z _ => a / 2 * (z / h) + a * (1 - z / h))

/-- 壍堵: base rectangle width `w`, length `l`; its ridge (length `l`) at height `h` above one long side. -/
noncomputable def qiandu (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (w l h : ℝ) : Set (ℝ × Pt) :=
  slab B o h (fun _ => 0) (fun _ => l) (fun _ _ => 0) (fun z _ => w * (1 - z / h))

/-- 陽馬: base rectangle width `w`, length `l`; apex at height `h` above the corner `o`. -/
noncomputable def yangma (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (w l h : ℝ) : Set (ℝ × Pt) :=
  slab B o h (fun _ => 0) (fun z => l * (1 - z / h)) (fun _ _ => 0) (fun z _ => w * (1 - z / h))

/-- 鼈臑: the tetrahedron spanned by a lower edge of width `w` (no length) at height 0 and an upper edge of length
`l` (no width) at height `h`, the two edges along the width and the length directions and placed anywhere: in frame
coordinates (length, width) the lower edge runs from `(x₀, y₀)` along the width, the upper from `(x₁, y₁)` along the
length. -/
noncomputable def bienao (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (w l h x₀ y₀ x₁ y₁ : ℝ) : Set (ℝ × Pt) :=
  slab B o h (fun z => (1 - z / h) * x₀ + z / h * x₁) (fun z => (1 - z / h) * x₀ + z / h * x₁ + l * (z / h))
    (fun z _ => (1 - z / h) * y₀ + z / h * y₁) (fun z _ => (1 - z / h) * y₀ + z / h * y₁ + w * (1 - z / h))

/-- 羡除: top front width `a`, bottom front width `b`, end width `c`, depth `d`, length `l` (heights measured
from the bottom front edge); the three edges run along the width, starting at `u₁`, `u₂`, `u₃` (any positions). -/
noncomputable def xianchu (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (a b c d l u₁ u₂ u₃ : ℝ) : Set (ℝ × Pt) :=
  slab B o d (fun _ => 0) (fun z => l * (z / d))
    (fun z s => (z / d - s / l) * u₁ + (1 - z / d) * u₂ + s / l * u₃)
    (fun z s => (z / d - s / l) * u₁ + (1 - z / d) * u₂ + s / l * u₃ +
      ((z / d - s / l) * a + (1 - z / d) * b + s / l * c))

/-- 芻甍: base width `w`, length `L`; ridge of length `l` (along the length) at height `h`, starting anywhere at
`(x₁, y₁)` in frame coordinates. -/
noncomputable def chumeng (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (w L l h x₁ y₁ : ℝ) : Set (ℝ × Pt) :=
  slab B o h (fun z => z / h * x₁) (fun z => z / h * x₁ + (L + (l - L) * (z / h)))
    (fun z _ => z / h * y₁) (fun z _ => z / h * y₁ + w * (1 - z / h))

/-- 芻童: lower length `L₀`, width `W₀`; upper length `L₁`, width `W₁`, its corner anywhere at `(x₁, y₁)` in frame
coordinates; height `h`. -/
noncomputable def chutong (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (L₀ W₀ L₁ W₁ h x₁ y₁ : ℝ) : Set (ℝ × Pt) :=
  slab B o h (fun z => z / h * x₁) (fun z => z / h * x₁ + (L₀ + (L₁ - L₀) * (z / h)))
    (fun z _ => z / h * y₁) (fun z _ => z / h * y₁ + (W₀ + (W₁ - W₀) * (z / h)))

/-- Gold carried through gates, the gate `n` taking `1/n` of what is then carried: the total tax. -/
def tax : List ℕ → ℚ → ℚ
  | [], _ => 0
  | n :: ns, x => x / n + tax ns (x - x / n)

/-! ### Measure lemmas -/

lemma crd_mp (B : OrthonormalBasis (Fin 2) ℝ Pt) (o : Pt) : MeasurePreserving (crd B o) := by
  have h1 := measurePreserving_sub_right (volume : Measure Pt) o
  have h2 := B.repr.measurePreserving
  have h3 := PiLp.volume_preserving_ofLp (Fin 2)
  have h4 := volume_preserving_finTwoArrow ℝ
  exact h4.comp (h3.comp (h2.comp h1))

lemma lint_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (hf.continuousOn.integrableOn_Icc)
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall h0))]

lemma int_lin (α β p q : ℝ) : ∫ s in p..q, (α + β * s) = α * (q - p) + β * (q ^ 2 - p ^ 2) / 2 := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]; ring

lemma int_quad {f : ℝ → ℝ} (a b c h : ℝ) (hf : ∀ z, f z = a + b * z + c * z ^ 2) :
    ∫ z in (0:ℝ)..h, f z = a * h + b * h ^ 2 / 2 + c * h ^ 3 / 3 := by
  rw [show f = fun z => a + b * z + c * z ^ 2 from funext hf]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  simp only [smul_eq_mul]; push_cast; ring

lemma tb {z h : ℝ} (hh : 0 < h) (hz : z ∈ Icc 0 h) : 0 ≤ z / h ∧ z / h ≤ 1 :=
  ⟨div_nonneg hz.1 hh.le, (div_le_one hh).2 hz.2⟩

lemma box3_closed {h : ℝ} {P R : ℝ → ℝ} {Q U : ℝ → ℝ → ℝ} (hP : Continuous P) (hR : Continuous R)
    (hQ : Continuous fun p : ℝ × ℝ => Q p.1 p.2) (hU : Continuous fun p : ℝ × ℝ => U p.1 p.2) :
    IsClosed (box3 h P R Q U) := by
  have hq : Continuous fun x : ℝ × (ℝ × ℝ) => Q x.1 x.2.1 :=
    hQ.comp (continuous_fst.prodMk continuous_snd.fst)
  have hu : Continuous fun x : ℝ × (ℝ × ℝ) => U x.1 x.2.1 :=
    hU.comp (continuous_fst.prodMk continuous_snd.fst)
  have e : box3 h P R Q U = {x | x.1 ∈ Icc 0 h} ∩ (({x | P x.1 ≤ x.2.1} ∩ {x | x.2.1 ≤ R x.1}) ∩
      ({x | Q x.1 x.2.1 ≤ x.2.2} ∩ {x | x.2.2 ≤ U x.1 x.2.1})) := by
    ext x; simp only [box3, mem_ofPred_eq, mem_inter_iff, mem_Icc]
  rw [e]
  exact (isClosed_Icc.preimage continuous_fst).inter
    (((isClosed_le (hP.comp continuous_fst) continuous_snd.fst).inter
      (isClosed_le continuous_snd.fst (hR.comp continuous_fst))).inter
    ((isClosed_le hq continuous_snd.snd).inter (isClosed_le continuous_snd.snd hu)))

lemma vol_box3 {h : ℝ} {P R : ℝ → ℝ} {Q U : ℝ → ℝ → ℝ} (α β : ℝ → ℝ) (hh : 0 ≤ h)
    (hP : Continuous P) (hR : Continuous R)
    (hQ : Continuous fun p : ℝ × ℝ => Q p.1 p.2) (hU : Continuous fun p : ℝ × ℝ => U p.1 p.2)
    (hα : Continuous α) (hβ : Continuous β)
    (hPR : ∀ z ∈ Icc 0 h, P z ≤ R z) (hQU : ∀ z ∈ Icc 0 h, ∀ s ∈ Icc (P z) (R z), Q z s ≤ U z s)
    (hαβ : ∀ z s, U z s - Q z s = α z + β z * s) :
    (volume (box3 h P R Q U)).toReal =
      ∫ z in (0:ℝ)..h, (α z * (R z - P z) + β z * (R z ^ 2 - P z ^ 2) / 2) := by
  have hm : MeasurableSet (box3 h P R Q U) := (box3_closed hP hR hQ hU).measurableSet
  have inner : ∀ z, ∫ s in (P z)..(R z), (U z s - Q z s) =
      α z * (R z - P z) + β z * (R z ^ 2 - P z ^ 2) / 2 := by
    intro z; simp_rw [hαβ]; exact int_lin _ _ _ _
  have Anon : ∀ z ∈ Icc 0 h, 0 ≤ α z * (R z - P z) + β z * (R z ^ 2 - P z ^ 2) / 2 := by
    intro z hz; rw [← inner]
    exact intervalIntegral.integral_nonneg (hPR z hz) (fun s hs => sub_nonneg.2 (hQU z hz s hs))
  have key : ∀ z, volume (Prod.mk z ⁻¹' box3 h P R Q U) =
      (Icc 0 h).indicator (fun z => ENNReal.ofReal
        (α z * (R z - P z) + β z * (R z ^ 2 - P z ^ 2) / 2)) z := by
    intro z
    by_cases hz : z ∈ Icc 0 h
    · rw [Set.indicator_of_mem hz]
      have hq : Continuous fun s => Q z s := hQ.comp (continuous_const.prodMk continuous_id)
      have hu : Continuous fun s => U z s := hU.comp (continuous_const.prodMk continuous_id)
      have hm2 : MeasurableSet {y : ℝ × ℝ | y.1 ∈ Icc (P z) (R z) ∧ y.2 ∈ Icc (Q z y.1) (U z y.1)} := by
        apply IsClosed.measurableSet
        have e : {y : ℝ × ℝ | y.1 ∈ Icc (P z) (R z) ∧ y.2 ∈ Icc (Q z y.1) (U z y.1)} =
            {y | y.1 ∈ Icc (P z) (R z)} ∩ ({y | Q z y.1 ≤ y.2} ∩ {y | y.2 ≤ U z y.1}) := by
          ext y; simp only [mem_ofPred_eq, mem_inter_iff, mem_Icc]
        rw [e]
        exact (isClosed_Icc.preimage continuous_fst).inter
          ((isClosed_le (hq.comp continuous_fst) continuous_snd).inter
            (isClosed_le continuous_snd (hu.comp continuous_fst)))
      have e1 : Prod.mk z ⁻¹' box3 h P R Q U =
          {y : ℝ × ℝ | y.1 ∈ Icc (P z) (R z) ∧ y.2 ∈ Icc (Q z y.1) (U z y.1)} := by
        ext y; simp only [box3, mem_preimage, mem_ofPred_eq, hz, true_and]
      rw [e1, Measure.volume_eq_prod, Measure.prod_apply hm2]
      have sec : ∀ s, volume (Prod.mk s ⁻¹'
          {y : ℝ × ℝ | y.1 ∈ Icc (P z) (R z) ∧ y.2 ∈ Icc (Q z y.1) (U z y.1)}) =
          (Icc (P z) (R z)).indicator (fun s => ENNReal.ofReal (U z s - Q z s)) s := by
        intro s
        by_cases hs : s ∈ Icc (P z) (R z)
        · rw [Set.indicator_of_mem hs]
          have : Prod.mk s ⁻¹' {y : ℝ × ℝ | y.1 ∈ Icc (P z) (R z) ∧ y.2 ∈ Icc (Q z y.1) (U z y.1)} =
              Icc (Q z s) (U z s) := by
            ext r; simp only [mem_preimage, mem_ofPred_eq, hs, true_and]
          rw [this, Real.volume_Icc]
        · rw [Set.indicator_of_notMem hs]
          have : Prod.mk s ⁻¹' {y : ℝ × ℝ | y.1 ∈ Icc (P z) (R z) ∧ y.2 ∈ Icc (Q z y.1) (U z y.1)} = ∅ := by
            ext r; simp only [mem_preimage, mem_ofPred_eq, hs, false_and, mem_empty_iff_false]
          rw [this, measure_empty]
      simp_rw [sec]
      rw [lintegral_indicator measurableSet_Icc, lint_Icc (hPR z hz) (show Continuous fun s => U z s - Q z s from hu.sub hq)
        (fun s hs => sub_nonneg.2 (hQU z hz s hs)), inner]
    · rw [Set.indicator_of_notMem hz]
      have : Prod.mk z ⁻¹' box3 h P R Q U = ∅ := by
        ext y; simp only [box3, mem_preimage, mem_ofPred_eq, hz, false_and, mem_empty_iff_false]
      rw [this, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  simp_rw [key]
  rw [lintegral_indicator measurableSet_Icc, lint_Icc hh (by fun_prop) Anon,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hh Anon)]

theorem vol3_slab {B : OrthonormalBasis (Fin 2) ℝ Pt} {o : Pt} {h : ℝ} {P R : ℝ → ℝ} {Q U : ℝ → ℝ → ℝ}
    (α β : ℝ → ℝ) {V : ℝ} (hh : 0 ≤ h) (hP : Continuous P) (hR : Continuous R)
    (hQ : Continuous fun p : ℝ × ℝ => Q p.1 p.2) (hU : Continuous fun p : ℝ × ℝ => U p.1 p.2)
    (hα : Continuous α) (hβ : Continuous β)
    (hPR : ∀ z ∈ Icc 0 h, P z ≤ R z) (hQU : ∀ z ∈ Icc 0 h, ∀ s ∈ Icc (P z) (R z), Q z s ≤ U z s)
    (hαβ : ∀ z s, U z s - Q z s = α z + β z * s)
    (hV : ∫ z in (0:ℝ)..h, (α z * (R z - P z) + β z * (R z ^ 2 - P z ^ 2) / 2) = V) :
    vol3 (slab B o h P R Q U) = V := by
  have hm : MeasurableSet (box3 h P R Q U) := (box3_closed hP hR hQ hU).measurableSet
  have mp : MeasurePreserving (Prod.map id (crd B o)) (volume : Measure (ℝ × Pt))
      (volume : Measure (ℝ × (ℝ × ℝ))) := (MeasurePreserving.id volume).prod (crd_mp B o)
  unfold vol3
  rw [show slab B o h P R Q U = Prod.map id (crd B o) ⁻¹' box3 h P R Q U from rfl,
    mp.measure_preimage hm.nullMeasurableSet, vol_box3 α β hh hP hR hQ hU hα hβ hPR hQU hαβ, hV]

theorem vol3_dsol {c : Pt} {h : ℝ} {ρ : ℝ → ℝ} {V : ℝ} (hh : 0 ≤ h) (hρ : Continuous ρ)
    (h0 : ∀ z ∈ Icc 0 h, 0 ≤ ρ z) (hV : ∫ z in (0:ℝ)..h, π * ρ z ^ 2 = V) : vol3 (dsol c h ρ) = V := by
  have hm : MeasurableSet (dsol c h ρ) := by
    apply IsClosed.measurableSet
    exact (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (continuous_snd.dist continuous_const) (hρ.comp continuous_fst))
  unfold vol3
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have key : ∀ z, volume (Prod.mk z ⁻¹' dsol c h ρ) =
      (Icc 0 h).indicator (fun z => ENNReal.ofReal (π * ρ z ^ 2)) z := by
    intro z
    by_cases hz : z ∈ Icc 0 h
    · rw [Set.indicator_of_mem hz]
      have : Prod.mk z ⁻¹' dsol c h ρ = Metric.closedBall c (ρ z) := by
        ext p; simp only [dsol, mem_preimage, mem_ofPred_eq, hz, true_and, Metric.mem_closedBall]
      rw [this, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (h0 z hz),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; ring
    · rw [Set.indicator_of_notMem hz]
      have : Prod.mk z ⁻¹' dsol c h ρ = ∅ := by
        ext p; simp only [dsol, mem_preimage, mem_ofPred_eq, hz, false_and, mem_empty_iff_false]
      rw [this, measure_empty]
  simp_rw [key]
  rw [lintegral_indicator measurableSet_Icc, lint_Icc hh (by fun_prop) (fun z _ => by positivity),
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hh (fun z _ => by positivity)), hV]

lemma cone_vol : vol3 (cone 0 1 1) = π / 3 := by
  refine vol3_dsol zero_le_one (by fun_prop) (fun z hz => ?_) ?_
  · obtain ⟨t0, t1⟩ := tb one_pos hz; (try dsimp only); nlinarith
  · refine (int_quad π (-2 * π) π 1 ?_).trans ?_
    · intro z; (try dsimp only); ring
    · ring

lemma pi_ne_three_aux {x : ℝ} (hx : π * (π - 3) = x) (h0 : x = 0) : False := by
  rw [h0] at hx
  rcases mul_eq_zero.1 hx with h | h
  · linarith [pi_pos]
  · linarith [pi_gt_three]

/-! ### Algebra lemmas -/

lemma tax_eq : ∀ (ns : List ℕ), (∀ n ∈ ns, 2 ≤ n) → ∀ x : ℚ,
    tax ns x = x * (1 - (ns.map (fun n : ℕ => (n : ℚ) - 1)).prod / (ns.map (fun n : ℕ => (n : ℚ))).prod) ∧
    0 < (ns.map (fun n : ℕ => (n : ℚ) - 1)).prod ∧
    (ns.map (fun n : ℕ => (n : ℚ) - 1)).prod ≤ (ns.map (fun n : ℕ => (n : ℚ))).prod
  | [], _, x => by simp [tax]
  | n :: ns, hns, x => by
    have hn : (2 : ℚ) ≤ n := by exact_mod_cast hns n (by simp)
    obtain ⟨e, hq, hqp⟩ := tax_eq ns (fun m hm => hns m (by simp [hm])) (x - x / n)
    have hp : 0 < (ns.map (fun n : ℕ => (n : ℚ))).prod := lt_of_lt_of_le hq hqp
    have hp' := hp.ne'
    have hn' : (n : ℚ) ≠ 0 := by positivity
    simp only [tax, List.map_cons, List.prod_cons]
    refine ⟨?_, by nlinarith, by nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ (n:ℚ) - 1) (sub_nonneg.2 hqp)]⟩
    rw [e]
    field_simp <;> ring

/-- Proportional distribution of `G` by the weights `hh i / f i`: it exhausts `G` and gives every unit the same
`share * f / hh`. -/
private lemma distrib (n : ℕ) (hh f : Fin n → ℚ) (G : ℚ) (hn : 0 < n) (hhh : ∀ i, 0 < hh i)
    (hf : ∀ i, 0 < f i) :
    (∑ i, G * (hh i / f i) / ∑ j, hh j / f j) = G ∧
    ∀ i j, G * (hh i / f i) / (∑ k, hh k / f k) * f i / hh i
      = G * (hh j / f j) / (∑ k, hh k / f k) * f j / hh j := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS : 0 < ∑ j, hh j / f j := Finset.sum_pos (fun i _ => div_pos (hhh i) (hf i)) Finset.univ_nonempty
  have key : ∀ k, G * (hh k / f k) / (∑ j, hh j / f j) * f k / hh k = G / ∑ j, hh j / f j := by
    intro k; have := (hhh k).ne'; have := (hf k).ne'; field_simp
  refine ⟨?_, fun i j => by rw [key i, key j]⟩
  rw [← Finset.sum_div, ← Finset.mul_sum]; field_simp

end Hb

/-- `jiuzhang-suanshu-rule-yuanbaodao` (V, after 9). "The rule: multiply the circumference by itself, multiply by
the height, divide by 12." (Volume of a cylinder.) -/
def c26 : Prop :=
  ∀ (c : Pt) (r h : ℝ), 0 < r → 0 < h → Hb.vol3 (Hb.cyl c r h) = (2 * π * r) ^ 2 * h / 12

theorem c26_false : ¬ c26 := by
  intro H
  have h1 := H 0 1 1 one_pos one_pos
  have h2 : Hb.vol3 (Hb.cyl 0 1 1) = π := by
    refine Hb.vol3_dsol zero_le_one continuous_const (fun _ _ => zero_le_one) ?_
    simp
  rw [h2] at h1
  exact Hb.pi_ne_three_aux rfl (by linear_combination (-3) * h1)

/-- `jiuzhang-suanshu-rule-fangting` (V, after 10). "The rule: multiply the upper and lower squares' sides
together, and each by itself; add them; multiply by the height; divide by 3." (Square frustum.) -/
def c27 : Prop :=
  ∀ (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (a b h : ℝ), 0 < a → 0 < b → a ≠ b → 0 < h →
    Hb.vol3 (Hb.fangting o B a b h) = (a * b + a ^ 2 + b ^ 2) * h / 3

theorem c27_true : c27 := by
  intro o B a b h ha hb _ hh
  have hh' := hh.ne'
  refine Hb.vol3_slab (fun z => a + (b - a) * (z / h)) (fun _ => 0) hh.le (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ (fun z s => by (try dsimp only); ring) ?_
  · intro z hz; obtain ⟨t0, t1⟩ := Hb.tb hh hz; (try dsimp only); nlinarith
  · intro z hz s _; obtain ⟨t0, t1⟩ := Hb.tb hh hz; (try dsimp only); nlinarith
  · refine (Hb.int_quad (a ^ 2) (2 * a * (b - a) / h) ((b - a) ^ 2 / h ^ 2) h ?_).trans ?_
    · intro z; field_simp <;> ring
    · field_simp <;> ring

/-- `jiuzhang-suanshu-rule-yuanting` (V, after 11). "The rule: multiply the upper and lower circumferences
together, and each by itself; add them; multiply by the height; divide by 36." (Circular frustum.) -/
def c28 : Prop :=
  ∀ (c : Pt) (r₁ r₂ h : ℝ), 0 < r₁ → 0 < r₂ → r₁ ≠ r₂ → 0 < h →
    Hb.vol3 (Hb.rfrust c r₁ r₂ h) =
      ((2 * π * r₂) * (2 * π * r₁) + (2 * π * r₂) ^ 2 + (2 * π * r₁) ^ 2) * h / 36

theorem c28_false : ¬ c28 := by
  intro H
  have h1 := H 0 2 1 1 two_pos one_pos (by norm_num) one_pos
  have h2 : Hb.vol3 (Hb.rfrust 0 2 1 1) = 7 * π / 3 := by
    refine Hb.vol3_dsol zero_le_one (by fun_prop) (fun z hz => ?_) ?_
    · obtain ⟨t0, t1⟩ := Hb.tb one_pos hz; (try dsimp only); nlinarith
    · refine (Hb.int_quad (4 * π) (-4 * π) π 1 ?_).trans ?_
      · intro z; (try dsimp only); ring
      · ring
  rw [h2] at h1
  exact Hb.pi_ne_three_aux rfl (by linear_combination (-9 / 7) * h1)

/-- `jiuzhang-suanshu-rule-fangzhui` (V, after 12). "The rule: multiply the side of the lower square by itself,
multiply by the height, divide by 3." (Square pyramid.) -/
def c29 : Prop :=
  ∀ (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (a h : ℝ), 0 < a → 0 < h →
    Hb.vol3 (Hb.fangzhui o B a h) = a ^ 2 * h / 3

theorem c29_true : c29 := by
  intro o B a h ha hh
  have hh' := hh.ne'
  refine Hb.vol3_slab (fun z => a * (1 - z / h)) (fun _ => 0) hh.le (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ (fun z s => by (try dsimp only); ring) ?_
  · intro z hz; obtain ⟨t0, t1⟩ := Hb.tb hh hz; (try dsimp only); nlinarith
  · intro z hz s _; obtain ⟨t0, t1⟩ := Hb.tb hh hz; (try dsimp only); nlinarith
  · refine (Hb.int_quad (a ^ 2) (-2 * a ^ 2 / h) (a ^ 2 / h ^ 2) h ?_).trans ?_
    · intro z; field_simp <;> ring
    · field_simp <;> ring

/-- `jiuzhang-suanshu-rule-yuanzhui` (V, after 13). "The rule: multiply the lower circumference by itself,
multiply by the height, divide by 36." (Cone.) -/
def c30 : Prop :=
  ∀ (c : Pt) (r h : ℝ), 0 < r → 0 < h → Hb.vol3 (Hb.cone c r h) = (2 * π * r) ^ 2 * h / 36

theorem c30_false : ¬ c30 := by
  intro H
  have h1 := H 0 1 1 one_pos one_pos
  rw [Hb.cone_vol] at h1
  exact Hb.pi_ne_three_aux rfl (by linear_combination (-9) * h1)

/-- `jiuzhang-suanshu-rule-qiandu` (V, after 14). "The rule: multiply the width and length together, multiply by
the height, divide by 2." -/
def c31 : Prop :=
  ∀ (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (w l h : ℝ), 0 < w → 0 < l → 0 < h →
    Hb.vol3 (Hb.qiandu o B w l h) = w * l * h / 2

theorem c31_true : c31 := by
  intro o B w l h hw hl hh
  have hh' := hh.ne'
  refine Hb.vol3_slab (fun z => w * (1 - z / h)) (fun _ => 0) hh.le (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ (fun z s => by (try dsimp only); ring) ?_
  · intro z _; exact hl.le
  · intro z hz s _; obtain ⟨t0, t1⟩ := Hb.tb hh hz; (try dsimp only); nlinarith
  · refine (Hb.int_quad (w * l) (-(w * l) / h) 0 h ?_).trans ?_
    · intro z; field_simp <;> ring
    · field_simp <;> ring

/-- `jiuzhang-suanshu-rule-yangma` (V, after 15). "The rule: multiply the width and length together, multiply by
the height, divide by 3." -/
def c32 : Prop :=
  ∀ (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (w l h : ℝ), 0 < w → 0 < l → 0 < h →
    Hb.vol3 (Hb.yangma o B w l h) = w * l * h / 3

theorem c32_true : c32 := by
  intro o B w l h hw hl hh
  have hh' := hh.ne'
  refine Hb.vol3_slab (fun z => w * (1 - z / h)) (fun _ => 0) hh.le (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ (fun z s => by (try dsimp only); ring) ?_
  · intro z hz; obtain ⟨t0, t1⟩ := Hb.tb hh hz; (try dsimp only); nlinarith
  · intro z hz s _; obtain ⟨t0, t1⟩ := Hb.tb hh hz; (try dsimp only); nlinarith
  · refine (Hb.int_quad (w * l) (-2 * w * l / h) (w * l / h ^ 2) h ?_).trans ?_
    · intro z; field_simp <;> ring
    · field_simp <;> ring

/-- `jiuzhang-suanshu-rule-bienao` (V, after 16). "The rule: multiply the width and length together, multiply by
the height, divide by 6." (Lower edge of width `w`, upper edge of length `l`, at any offsets.) -/
def c33 : Prop :=
  ∀ (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (w l h x₀ y₀ x₁ y₁ : ℝ), 0 < w → 0 < l → 0 < h →
    Hb.vol3 (Hb.bienao o B w l h x₀ y₀ x₁ y₁) = w * l * h / 6

theorem c33_true : c33 := by
  intro o B w l h x₀ y₀ x₁ y₁ hw hl hh
  have hh' := hh.ne'
  refine Hb.vol3_slab (fun z => w * (1 - z / h)) (fun _ => 0) hh.le (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ (fun z s => by (try dsimp only); ring) ?_
  · intro z hz; obtain ⟨t0, t1⟩ := Hb.tb hh hz; (try dsimp only); nlinarith
  · intro z hz s _; obtain ⟨t0, t1⟩ := Hb.tb hh hz; (try dsimp only); nlinarith
  · refine (Hb.int_quad 0 (w * l / h) (-(w * l) / h ^ 2) h ?_).trans ?_
    · intro z; field_simp <;> ring
    · field_simp <;> ring

/-- `jiuzhang-suanshu-rule-xianchu` (V, after 17). "The rule: add the three widths, multiply by the depth, again
multiply by the length, divide by 6." -/
def c34 : Prop :=
  ∀ (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (a b c d l u₁ u₂ u₃ : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    0 < l → Hb.vol3 (Hb.xianchu o B a b c d l u₁ u₂ u₃) = (a + b + c) * d * l / 6

theorem c34_true : c34 := by
  intro o B a b c d l u₁ u₂ u₃ ha hb hc hd hl
  have hd' := hd.ne'
  have hl' := hl.ne'
  refine Hb.vol3_slab (fun z => z / d * a + (1 - z / d) * b) (fun _ => (c - a) / l) hd.le (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_
    (fun z s => by field_simp <;> ring) ?_
  · intro z hz; obtain ⟨t0, t1⟩ := Hb.tb hd hz; (try dsimp only); nlinarith
  · intro z hz s hs
    have ht := Hb.tb hd hz
    (try dsimp only at hs ⊢)
    have h1 : 0 ≤ s / l := div_nonneg hs.1 hl.le
    have h2 : s / l ≤ z / d := by rw [div_le_iff₀ hl]; linarith [hs.2, mul_comm l (z / d)]
    have : 0 ≤ (z / d - s / l) * a + (1 - z / d) * b + s / l * c := by
      have := mul_nonneg (sub_nonneg.2 h2) ha.le
      have := mul_nonneg (sub_nonneg.2 ht.2) hb.le
      have := mul_nonneg h1 hc.le
      linarith
    linarith
  · refine (Hb.int_quad 0 (l * b / d) (l * ((a + c) / 2 - b) / d ^ 2) d ?_).trans ?_
    · intro z; field_simp <;> ring
    · field_simp <;> ring

/-- `jiuzhang-suanshu-rule-chumeng` (V, after 18). "The rule: double the lower length, add the upper length,
multiply by the width, again multiply by the height, divide by 6." -/
def c35 : Prop :=
  ∀ (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (w L l h x₁ y₁ : ℝ), 0 < w → 0 < L → 0 < l → 0 < h →
    Hb.vol3 (Hb.chumeng o B w L l h x₁ y₁) = (2 * L + l) * w * h / 6

theorem c35_true : c35 := by
  intro o B w L l h x₁ y₁ hw hL hl hh
  have hh' := hh.ne'
  refine Hb.vol3_slab (fun z => w * (1 - z / h)) (fun _ => 0) hh.le (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ (fun z s => by (try dsimp only); ring) ?_
  · intro z hz; obtain ⟨t0, t1⟩ := Hb.tb hh hz; (try dsimp only); nlinarith
  · intro z hz s _; obtain ⟨t0, t1⟩ := Hb.tb hh hz; (try dsimp only); nlinarith
  · refine (Hb.int_quad (w * L) (w * (l - 2 * L) / h) (-(w * (l - L)) / h ^ 2) h ?_).trans ?_
    · intro z; field_simp <;> ring
    · field_simp <;> ring

/-- `jiuzhang-suanshu-rule-chutong` (V, after 18). "The chutong, the curved pond, the basin pond and the dark
valley all have the same rule. The rule: double the upper length, add the lower length; also double the lower
length, add the upper length; multiply each by its width; add; multiply by the height or depth; divide each by 6."
-/
def c36 : Prop :=
  ∀ (o : Pt) (B : OrthonormalBasis (Fin 2) ℝ Pt) (L₀ W₀ L₁ W₁ h x₁ y₁ : ℝ), 0 < L₀ → 0 < W₀ → 0 < L₁ →
    0 < W₁ → 0 < h → Hb.vol3 (Hb.chutong o B L₀ W₀ L₁ W₁ h x₁ y₁) = ((2 * L₁ + L₀) * W₁ + (2 * L₀ + L₁) * W₀) * h / 6

theorem c36_true : c36 := by
  intro o B L₀ W₀ L₁ W₁ h x₁ y₁ hL₀ hW₀ hL₁ hW₁ hh
  have hh' := hh.ne'
  refine Hb.vol3_slab (fun z => W₀ + (W₁ - W₀) * (z / h)) (fun _ => 0) hh.le (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ (fun z s => by (try dsimp only); ring) ?_
  · intro z hz; obtain ⟨t0, t1⟩ := Hb.tb hh hz; (try dsimp only); nlinarith
  · intro z hz s _; obtain ⟨t0, t1⟩ := Hb.tb hh hz; (try dsimp only); nlinarith
  · refine (Hb.int_quad (L₀ * W₀) ((L₀ * (W₁ - W₀) + W₀ * (L₁ - L₀)) / h)
      ((L₁ - L₀) * (W₁ - W₀) / h ^ 2) h ?_).trans ?_
    · intro z; field_simp <;> ring
    · field_simp <;> ring

/-- `jiuzhang-suanshu-rule-futu` (V, after 23). Carrying earth: "Multiply the chi of one basket by the steps of the
daily march for the dividend; of the round trip, 2 steps up and down the ramp count as 5 on the flat; set out the
fixed round-trip steps, add a tenth and the 30 steps between loading and unloading for the divisor; divide: the
chi one man delivers. Divide the volume by what one man delivers: the number of men." With basket `v`, daily march
`D`, flat steps `f` and ramp steps `r` of a round trip, the effective round trip is `T`; the earth per man `e` is
to the basket as the march to `T`, and the men `n` deliver the volume `V`. -/
def c37 : Prop :=
  ∀ v D f r V e n : ℚ, 0 < v → 0 < D → 0 < f → 0 < r → 0 < V → 0 < e → 0 < n →
    let T := (f + r * 5 / 2) * (1 + 1 / 10) + 30
    (e / v = D / T → e = v * D / T) ∧ (n * e = V → n = V / e)

theorem c37_true : c37 := by
  intro v D f r V e n hv _ _ _ _ he _
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [mul_div_assoc, ← h]; field_simp
  · rw [← h]; field_simp

/-- `jiuzhang-suanshu-rule-zaitu` (V, after 24). Carting earth: "Multiply the chi of one cart by the steps of the
daily march for the dividend; set out the round-trip steps, add 1 li [300 steps] between loading and unloading,
multiply by the 6 men of a cart for the divisor; divide: the chi one man delivers. Divide the volume by it: the
number of men." -/
def c38 : Prop :=
  ∀ v D t V e n : ℚ, 0 < v → 0 < D → 0 < t → 0 < V → 0 < e → 0 < n →
    (e / v = D / ((t + 300) * 6) → e = v * D / ((t + 300) * 6)) ∧ (n * e = V → n = V / e)

theorem c38_true : c38 := by
  intro v D t V e n hv _ _ _ he _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [mul_div_assoc, ← h]; field_simp
  · rw [← h]; field_simp

/-- `jiuzhang-suanshu-rule-weisu` (V, after 25). "Grain heaped on flat ground: multiply the lower circumference
by itself, multiply by the height, divide by 36. Heaped against a wall: divide by 18. Heaped against an inner
corner: divide by 9." -/
def c39 : Prop :=
  (∀ (c : Pt) (r h : ℝ), 0 < r → 0 < h → Hb.vol3 (Hb.cone c r h) = (2 * π * r) ^ 2 * h / 36) ∧
  (∀ (B : OrthonormalBasis (Fin 2) ℝ Pt) (c : Pt) (r h : ℝ), 0 < r → 0 < h →
    Hb.vol3 (Hb.halfcone B c r h) = (π * r) ^ 2 * h / 18) ∧
  (∀ (B : OrthonormalBasis (Fin 2) ℝ Pt) (c : Pt) (r h : ℝ), 0 < r → 0 < h →
    Hb.vol3 (Hb.qcone B c r h) = (π * r / 2) ^ 2 * h / 9)

theorem c39_false : ¬ c39 := by
  intro H
  have h1 := H.1 0 1 1 one_pos one_pos
  rw [Hb.cone_vol] at h1
  exact Hb.pi_ne_three_aux rfl (by linear_combination (-9) * h1)

/-- `jiuzhang-suanshu-rule-yuanqun` (V, after 28). "The rule: set out the volume of the grain in chi, multiply
by 12, divide by the height, extract the square root of the result: that is the circumference." -/
def c40 : Prop :=
  ∀ (c : Pt) (r h : ℝ), 0 < r → 0 < h → 2 * π * r = Real.sqrt (12 * Hb.vol3 (Hb.cyl c r h) / h)

theorem c40_false : ¬ c40 := by
  intro H
  have h1 := H 0 1 1 one_pos one_pos
  have h2 : Hb.vol3 (Hb.cyl 0 1 1) = π := by
    refine Hb.vol3_dsol zero_le_one continuous_const (fun _ _ => zero_le_one) ?_
    simp
  rw [h2] at h1
  have h3 := congrArg (· ^ 2) h1
  rw [Real.sq_sqrt (by positivity)] at h3
  exact Hb.pi_ne_three_aux rfl (by linear_combination h3 / 4)

/-- `jiuzhang-suanshu-rule-junshu` (VI, after 1). "Divide each county's households by its days of travel for the
weights; add them for the divisor; multiply the carts levied by each unadded weight for its dividend; divide:
carts." With households `hh i`, travel days `d i`, the levy of `N` carts distributed by the weights `hh i / d i`
is exhausted and every household gives the same cart-days. (The fractional-cart rounding and the conversion to
grain are not stated.) -/
def c41 : Prop :=
  ∀ (n : ℕ) (hh d : Fin n → ℚ) (N : ℚ), 0 < n → (∀ i, 0 < hh i) → (∀ i, 0 < d i) → 0 < N →
    (∑ i, N * (hh i / d i) / ∑ j, hh j / d j) = N ∧
    ∀ i j, N * (hh i / d i) / (∑ k, hh k / d k) * d i / hh i
      = N * (hh j / d j) / (∑ k, hh k / d k) * d j / hh j

theorem c41_true : c41 := fun n hh d N hn hhh hd _ => Hb.distrib n hh d N hn hhh hd

/-- `jiuzhang-suanshu-rule-junfu-1` (VI, after 2). "Multiply the hire per li by the li to the depot, divide by the
25 hu of a cart, add the price of 1 hu: the cost of delivering 1 hu. Divide each county's households by it for the
weights; distribute the grain levied by them." The distribution exhausts the levy `G` and every household pays the
same. -/
def c42 : Prop :=
  ∀ (n : ℕ) (hh L q : Fin n → ℚ) (p G : ℚ), 0 < n → (∀ i, 0 < hh i) → (∀ i, 0 ≤ L i) →
    (∀ i, 0 < q i) → 0 < p → 0 < G →
    let f := fun i => p * L i / 25 + q i
    (∑ i, G * (hh i / f i) / ∑ j, hh j / f j) = G ∧
    ∀ i j, G * (hh i / f i) / (∑ k, hh k / f k) * f i / hh i
      = G * (hh j / f j) / (∑ k, hh k / f k) * f j / hh j

theorem c42_true : c42 := by
  intro n hh L q p G hn hhh hL hq hp _ f
  refine Hb.distrib n hh f G hn hhh (fun i => ?_)
  have h1 : 0 ≤ p * L i / 25 := div_nonneg (mul_nonneg hp.le (hL i)) (by norm_num)
  have h2 := hq i
  show 0 < p * L i / 25 + q i
  linarith

/-- `jiuzhang-suanshu-rule-junfu-2` (VI, after 3). "Multiply the cart's daily march empty and loaded together for
the divisor; add empty and loaded and multiply by the li of the road for the dividend; divide: days. Add one day
each for loading and unloading, multiply by the 6 men, by the wage, divide by 25 hu, add the price of 1 hu: the
cost of delivering 1 hu. Divide each county's taxpayers by it for the weights; distribute the grain levied by
them." The round trip (loaded out, empty back) takes `L/l + L/e` days; the distribution exhausts the levy and every
taxpayer pays the same. -/
def c43 : Prop :=
  ∀ (n : ℕ) (hh L q : Fin n → ℚ) (e l p G : ℚ), 0 < n → (∀ i, 0 < hh i) → (∀ i, 0 < L i) →
    (∀ i, 0 < q i) → 0 < e → 0 < l → 0 < p → 0 < G →
    let days := fun i => (e + l) * L i / (e * l) + 2
    let f := fun i => days i * 6 * p / 25 + q i
    (∀ i, days i = L i / l + L i / e + 2) ∧
    (∑ i, G * (hh i / f i) / ∑ j, hh j / f j) = G ∧
    ∀ i j, G * (hh i / f i) / (∑ k, hh k / f k) * f i / hh i
      = G * (hh j / f j) / (∑ k, hh k / f k) * f j / hh j

theorem c43_true : c43 := by
  intro n hh L q e l p G hn hhh hL hq he hl hp _ days f
  refine ⟨fun i => ?_, Hb.distrib n hh f G hn hhh (fun i => ?_)⟩
  · show (e + l) * L i / (e * l) + 2 = L i / l + L i / e + 2
    have := he.ne'; have := hl.ne'
    field_simp
  · have h1 : 0 < (e + l) * L i / (e * l) := div_pos (mul_pos (add_pos he hl) (hL i)) (mul_pos he hl)
    have h2 : 0 < ((e + l) * L i / (e * l) + 2) * 6 * p / 25 := by
      have : 0 < (e + l) * L i / (e * l) + 2 := by linarith
      positivity
    have h3 := hq i
    show 0 < ((e + l) * L i / (e * l) + 2) * 6 * p / 25 + q i
    linarith

/-- `jiuzhang-suanshu-rule-jinchui` (VI, after 17). "The rule: subtract the tip's weight from the root's weight;
the remainder is the rate of difference. Set out the root's weight, multiply by the 4 intervals: this is the first
lower share; set it aside and subtract the rate of difference from it successively, each chi making its share.
Set aside the first lower share as divisor; multiply the root's weight, 4 jin, by each listed share as dividend;
divide: jin." -/
def c44 : Prop :=
  ∀ R T : ℚ, 0 < T → T < R → ∀ w : ℕ → ℚ, (∀ k, w (k + 1) - w k = w 1 - w 0) → w 0 = R → w 4 = T →
    ∀ k : ℕ, k ≤ 4 → w k = R * (4 * R - k * (R - T)) / (4 * R)

theorem c44_true : c44 := by
  intro R T hT hTR w hw h0 h4 k _
  have hk : ∀ k : ℕ, w k = w 0 + k * (w 1 - w 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => have := hw k; push_cast; linarith
  have e4 := hk 4
  push_cast at e4
  rw [h4, h0] at e4
  have hδ : w 1 = R + (T - R) / 4 := by linarith
  have hR : R ≠ 0 := by linarith
  rw [hk k, h0, hδ]
  field_simp <;> ring

/-- `jiuzhang-suanshu-rule-zhujie` (VI, after 19). "The rule: divide 4 sheng among the lower 3 nodes for the
lower rate; divide 3 sheng among the upper 4 nodes for the upper rate. Subtract the smaller rate from the greater;
the remainder is the dividend. Set out 4 nodes and 3 nodes, halve each, subtract them from 9 nodes; the remainder
is the divisor. Divide: sheng, the difference between the shares. The lower rate, 1 sheng and a third, is the
content of the second node from the bottom." -/
def c45 : Prop :=
  ∀ (a : ℕ → ℚ) (e : ℚ), (∀ k, a (k + 1) = a k + e) → a 1 + a 2 + a 3 = 4 → a 6 + a 7 + a 8 + a 9 = 3 →
    (∀ k, a k - a (k + 1) = (4 / 3 - 3 / 4) / (9 - 4 / 2 - 3 / 2)) ∧ a 2 = 4 / 3

theorem c45_true : c45 := by
  intro a e ha h1 h2
  have hk : ∀ k : ℕ, a k = a 0 + k * e := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [ha k, ih]; push_cast; ring
  rw [hk 1, hk 2, hk 3] at h1
  rw [hk 6, hk 7, hk 8, hk 9] at h2
  push_cast at h1 h2
  have he : e = -7 / 66 := by linarith
  refine ⟨fun k => ?_, ?_⟩
  · rw [ha k, he]; ring
  · rw [hk 2]; push_cast; linarith

/-- `jiuzhang-suanshu-rule-fuyan` (VI, after 20). "The rule: add the numbers of days for the divisor; multiply
the numbers of days together for the dividend; divide: days." (A duck crossing in 7 days and a goose crossing the
other way in 9 days, setting out together, meet when the parts of the way they have covered make up the whole.) -/
def c46 : Prop :=
  ∀ a b : ℚ, 0 < a → 0 < b → ∀ t : ℚ, 0 < t → (t / a + t / b = 1 ↔ t = a * b / (a + b))

theorem c46_true : c46 := by
  intro a b ha hb t _
  rw [div_add_div _ _ ha.ne' hb.ne', div_eq_one_iff_eq (by positivity), eq_div_iff (by positivity)]
  constructor <;> intro h <;> linear_combination h

/-- `jiuzhang-suanshu-rule-chi` (VI, after 26). "The rule: set out for each channel the number of times it fills
the pool in one day; add them for the divisor; take one day for the dividend; divide: days. Another rule: set out
the numbers of days and of fillings; multiply the fillings crosswise by the days and add for the divisor; multiply
the days together for the dividend; divide: days." -/
def c47 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ d f : Fin n → ℚ, (∀ i, 0 < d i) → (∀ i, 0 < f i) →
    (∀ t : ℚ, 0 < t → ((∑ i, t * (f i / d i) = 1) ↔ t = 1 / ∑ i, f i / d i)) ∧
    1 / ∑ i, f i / d i = (∏ i, d i) / ∑ i, f i * ∏ j ∈ Finset.univ.erase i, d j

theorem c47_true : c47 := by
  intro n hn d f hd hf
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS : 0 < ∑ i, f i / d i := Finset.sum_pos (fun i _ => div_pos (hf i) (hd i)) Finset.univ_nonempty
  have hP : 0 < ∏ i, d i := Finset.prod_pos (fun i _ => hd i)
  refine ⟨fun t _ => ?_, ?_⟩
  · rw [← Finset.mul_sum, eq_div_iff hS.ne']
  · have : ∑ i, f i * ∏ j ∈ Finset.univ.erase i, d j = (∏ i, d i) * ∑ i, f i / d i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have := (hd i).ne'
      field_simp <;> ring
    rw [this, ← div_div, div_self hP.ne']

/-- `jiuzhang-suanshu-rule-guan` (VI, after 28). "The rule: set out 1 jin; multiply it by the denominators of
what is taxed, multiplied together, for the dividend. Also multiply together what is not taxed and subtract it
from the product of the denominators; the remainder is the divisor. Divide: jin." (The gold originally carried
through the five gates taking 1/2, 1/3, 1/4, 1/5, 1/6 of what is then carried, when their taxes together come to
1 jin.) -/
def c48 : Prop :=
  ∀ x : ℚ, 0 < x →
    (Hb.tax [2, 3, 4, 5, 6] x = 1 ↔ x = 1 * (2 * 3 * 4 * 5 * 6) / (2 * 3 * 4 * 5 * 6 - 1 * 2 * 3 * 4 * 5))

theorem c48_true : c48 := by
  intro x _
  have e : Hb.tax [2, 3, 4, 5, 6] x = 5 * x / 6 := by simp only [Hb.tax]; push_cast; ring
  rw [e]
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-- `jiuzhang-suanshu-rule-yingbuzu` (VII, after 4). "The rule for excess and deficit: set out the contributions,
put the excess and the deficit each below its contribution; multiply them crosswise with the contributions and add
for the dividend; add excess and deficit for the divisor. Set aside the contributions and subtract the smaller from
the greater; with the remainder divide the divisor and the dividend: the dividend gives the price, the divisor the
number of people. Another rule: add excess and deficit for the dividend; subtract the smaller contribution from the
greater for the divisor; divide: the number of people. Multiply by a contribution, subtract the excess or add the
deficit: the price." -/
def c49 : Prop :=
  ∀ a₁ a₂ e f n P : ℚ, 0 < a₁ → 0 < a₂ → 0 < e → 0 < f → 0 < n → 0 < P →
    n * a₁ = P + e → n * a₂ + f = P →
    n = (e + f) / |a₁ - a₂| ∧ P = (a₁ * f + a₂ * e) / |a₁ - a₂| ∧
    P = (e + f) / |a₁ - a₂| * a₁ - e ∧ P = (e + f) / |a₁ - a₂| * a₂ + f

theorem c49_true : c49 := by
  intro a₁ a₂ e f n P _ _ he hf hn _ h1 h2
  have hd : n * (a₁ - a₂) = e + f := by linear_combination h1 - h2
  have h5 : 0 < a₁ - a₂ := by
    by_contra hc; push_neg at hc
    have := mul_nonpos_of_nonneg_of_nonpos hn.le hc
    linarith
  have hn' : n = (e + f) / |a₁ - a₂| := by
    rw [abs_of_pos h5, eq_div_iff h5.ne']; exact hd
  refine ⟨hn', ?_, ?_, ?_⟩
  · rw [abs_of_pos h5, eq_div_iff h5.ne']; linear_combination a₂ * h1 - a₁ * h2
  · rw [← hn']; linarith
  · rw [← hn']; linarith

/-- `jiuzhang-suanshu-rule-liangying` (VII, after 6). "The rule for two excesses or two deficits: set out the
contributions, put the excesses or deficits each below its contribution; multiply them crosswise with the
contributions, subtract the smaller from the greater, the remainder is the dividend; subtract the smaller of the two
excesses or two deficits from the greater, the remainder is the divisor. Set aside the contributions, subtract the
smaller from the greater; with the remainder divide the divisor and the dividend: the dividend gives the price, the
divisor the number of people. Another rule: subtract the smaller contribution from the greater for the divisor;
subtract the smaller excess or deficit from the greater for the dividend; divide: the number of people; multiply by
a contribution, subtract the excess or add the deficit: the price." -/
def c50 : Prop :=
  (∀ a₁ a₂ e₁ e₂ n P : ℚ, 0 < a₁ → 0 < a₂ → a₁ ≠ a₂ → 0 < e₁ → 0 < e₂ → 0 < n → 0 < P →
    n * a₁ = P + e₁ → n * a₂ = P + e₂ →
    n = |e₁ - e₂| / |a₁ - a₂| ∧ P = |a₁ * e₂ - a₂ * e₁| / |a₁ - a₂| ∧
    P = |e₁ - e₂| / |a₁ - a₂| * a₁ - e₁ ∧ P = |e₁ - e₂| / |a₁ - a₂| * a₂ - e₂) ∧
  (∀ a₁ a₂ f₁ f₂ n P : ℚ, 0 < a₁ → 0 < a₂ → a₁ ≠ a₂ → 0 < f₁ → 0 < f₂ → 0 < n → 0 < P →
    n * a₁ + f₁ = P → n * a₂ + f₂ = P →
    n = |f₁ - f₂| / |a₁ - a₂| ∧ P = |a₁ * f₂ - a₂ * f₁| / |a₁ - a₂| ∧
    P = |f₁ - f₂| / |a₁ - a₂| * a₁ + f₁ ∧ P = |f₁ - f₂| / |a₁ - a₂| * a₂ + f₂)

theorem c50_true : c50 := by
  constructor
  · intro a₁ a₂ e₁ e₂ n P _ _ hne _ _ hn hP h1 h2
    have hd : 0 < |a₁ - a₂| := abs_pos.2 (sub_ne_zero.2 hne)
    have h3 : |e₁ - e₂| = n * |a₁ - a₂| := by
      rw [show e₁ - e₂ = n * (a₁ - a₂) by linear_combination h2 - h1, abs_mul, abs_of_pos hn]
    have h4 : |a₁ * e₂ - a₂ * e₁| = P * |a₁ - a₂| := by
      rw [show a₁ * e₂ - a₂ * e₁ = -(P * (a₁ - a₂)) by linear_combination a₂ * h1 - a₁ * h2, abs_neg,
        abs_mul, abs_of_pos hP]
    have hn' : n = |e₁ - e₂| / |a₁ - a₂| := by rw [h3, mul_div_assoc, div_self hd.ne', mul_one]
    refine ⟨hn', by rw [h4, mul_div_assoc, div_self hd.ne', mul_one], ?_, ?_⟩
    · rw [← hn']; linarith
    · rw [← hn']; linarith
  · intro a₁ a₂ f₁ f₂ n P _ _ hne _ _ hn hP h1 h2
    have hd : 0 < |a₁ - a₂| := abs_pos.2 (sub_ne_zero.2 hne)
    have h3 : |f₁ - f₂| = n * |a₁ - a₂| := by
      rw [show f₁ - f₂ = -(n * (a₁ - a₂)) by linear_combination h1 - h2, abs_neg, abs_mul, abs_of_pos hn]
    have h4 : |a₁ * f₂ - a₂ * f₁| = P * |a₁ - a₂| := by
      rw [show a₁ * f₂ - a₂ * f₁ = P * (a₁ - a₂) by linear_combination a₁ * h2 - a₂ * h1, abs_mul,
        abs_of_pos hP]
    have hn' : n = |f₁ - f₂| / |a₁ - a₂| := by rw [h3, mul_div_assoc, div_self hd.ne', mul_one]
    refine ⟨hn', by rw [h4, mul_div_assoc, div_self hd.ne', mul_one], ?_, ?_⟩
    · rw [← hn']; linarith
    · rw [← hn']; linarith

end OldestOpen.Listed.r3u44
