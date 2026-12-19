import Mathlib

/-!
# Menelaus, *Sphaerica* III.11–14 (Halley's Latin edition, Oxford 1758)

The sphere is the unit sphere of `EuclideanSpace ℝ (Fin 3)`. An arc of a great circle between two points is
measured by the angle between them (`arc`). The spherical angle at a point `v` between the arcs from `v` to `p`
and from `v` to `q` is the angle between the tangent vectors at `v` pointing to `p` and to `q` (`sAngle`).

Definitions relied on (R15):
* `OnArc p q x`: `x` lies strictly inside the minor arc of the great circle from `p` to `q`
  (`x = s • p + t • q` with `s, t > 0`).
* `Triangle a b c`: a spherical triangle, i.e. its three vertices do not lie on one great circle
  (they are linearly independent).
* `IsFoot a b x f`: `f` is the foot of the arc drawn from `x` perpendicular to the great circle `ab`
  (the near foot: `f` is the normalised projection of `x` onto the plane of `a` and `b`).

III.12 is refuted (`prop12_false`): its clause about equal differences fails. III.11, III.13 and III.14 are stated
without a Lean proof; their proofs are given in words in `work/list/lean-out/menelaus-iii-11-14.json`.
-/

namespace OldestOpen.Listed.MenelausIII

open InnerProductGeometry Real
open scoped RealInnerProductSpace

/-- Euclidean 3-space; the sphere is its unit sphere. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `p` lies on the unit sphere. -/
def OnSphere (p : E3) : Prop := ‖p‖ = 1

/-- The arc of a great circle between two points of the sphere, measured by the angle between them. -/
noncomputable def arc (p q : E3) : ℝ := angle p q

/-- The tangent vector at `v` pointing along the great circle towards `p`. -/
noncomputable def tangentToward (v p : E3) : E3 := p - ⟪v, p⟫ • v

/-- The spherical angle at `v` between the arcs `vp` and `vq`. -/
noncomputable def sAngle (v p q : E3) : ℝ := angle (tangentToward v p) (tangentToward v q)

/-- `x` lies strictly inside the minor great-circle arc from `p` to `q`. -/
def OnArc (p q x : E3) : Prop := ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ x = s • p + t • q

/-- `a, b, c` form a spherical triangle: they do not lie on one great circle. -/
def Triangle (a b c : E3) : Prop :=
  ∀ r s t : ℝ, r • a + s • b + t • c = 0 → r = 0 ∧ s = 0 ∧ t = 0

/-- `f` is the foot of the arc drawn from `x` at right angles to the great circle through `a` and `b`. -/
def IsFoot (a b x f : E3) : Prop :=
  OnSphere f ∧ (∃ s t : ℝ, f = s • a + t • b) ∧
    ∃ c : ℝ, 0 < c ∧ ⟪x - c • f, a⟫ = 0 ∧ ⟪x - c • f, b⟫ = 0

/-- **Sphaerica III.11.**
Latin (as far as the scan can be read): "Si trianguli Sphaerici crus alterum majus sit reliquo, sed non majus
quadrante circuli, et in crure illo majore sumantur duo arcus, et a quorum terminis ducantur ad basim arcus
continentes cum ea angulos aequales contento sub basi et crure reliquo; et si arcus sumpti fuerint aequales,
erunt differentiae inter arcus illos ductos inaequales, et differentiarum minor erit ea quae est inter arcus cruri
minori adjacentes: si vero differentiae illae inter arcus ductos fuerint aequales, tum arcus sumpti erunt inaequales,
et major eorum erit qui propior est vertici trianguli. Si alter ex arcubus duobus sumptis una cum differentia arcuum
per terminos ejus ductorum aequalis fuerit alteri arcui una cum differentia arcuum etiam per terminos ejus ductorum
simul sumpta, tum duo arcus illi sumpti erunt inaequales, et eorum major erit qui propior vertici trianguli. Si vero
differentia inter alterum ex arcubus sumptis et excessum quo differunt duo arcus per terminos ejus ducti aequalis
fuerit differentiae inter alterum arcuum et excessum quo differunt arcus etiam per terminos ejusdem ducti, erit arcus
ille qui vertici trianguli adjacet minor altero. Ac universim erit ratio arcus illius qui vertici trianguli propior
sumitur ad arcum reliquum remotius sumptum major ratione quam habet differentia inter arcus per terminos prioris
ductos ad differentiam quae est inter ductos per terminos alterius."
(The opening words are lost in the scan; they are restored from the exposition: triangle ABΓ, leg BΓ greater than
ΓA but not greater than a quadrant.)

English: In a spherical triangle ABΓ let the leg BΓ be greater than the leg ΓA but not greater than a quadrant. On BΓ
take two arcs ΓΔ and ZΘ (ΓΔ at the vertex Γ, ZΘ nearer B), and from Δ, Z, Θ draw arcs ΔE, ZH, ΘK to the base AB
making with it angles equal to the angle at A. Then: if ΓΔ = ZΘ, the differences ΓA − ΔE and ZH − ΘK are unequal
and the former (by the smaller leg) is the smaller; if the differences are equal, ΓΔ > ZΘ; if ΓΔ + (ΓA − ΔE) =
ZΘ + (ZH − ΘK), then ΓΔ > ZΘ; if the differences ΓΔ ∼ (ΓA − ΔE) and ZΘ ∼ (ZH − ΘK) are equal, then ΓΔ < ZΘ; and
always ΓΔ : ZΘ > (ΓA − ΔE) : (ZH − ΘK). The excesses ΓA − ΔE and ZH − ΘK are positive ("the excess by which ΓA
exceeds ΔE"). -/
def Prop11 : Prop :=
  ∀ A B Γ Δ Z Θ E H K : E3,
    OnSphere A → OnSphere B → OnSphere Γ → OnSphere Δ → OnSphere Z → OnSphere Θ →
    OnSphere E → OnSphere H → OnSphere K →
    Triangle A B Γ → arc Γ A < arc B Γ → arc B Γ ≤ π / 2 →
    OnArc B Γ Δ → OnArc B Δ Z → OnArc B Z Θ →
    OnArc B A E → OnArc B A H → OnArc B A K →
    sAngle E Δ B = sAngle A Γ B → sAngle H Z B = sAngle A Γ B → sAngle K Θ B = sAngle A Γ B →
    0 < arc Γ A - arc Δ E ∧ 0 < arc Z H - arc Θ K ∧
    (arc Γ Δ = arc Z Θ → arc Γ A - arc Δ E < arc Z H - arc Θ K) ∧
    (arc Γ A - arc Δ E = arc Z H - arc Θ K → arc Z Θ < arc Γ Δ) ∧
    (arc Γ Δ + (arc Γ A - arc Δ E) = arc Z Θ + (arc Z H - arc Θ K) → arc Z Θ < arc Γ Δ) ∧
    (|arc Γ Δ - (arc Γ A - arc Δ E)| = |arc Z Θ - (arc Z H - arc Θ K)| → arc Γ Δ < arc Z Θ) ∧
    (arc Γ A - arc Δ E) / (arc Z H - arc Θ K) < arc Γ Δ / arc Z Θ

/-- **Sphaerica III.12.**
Latin: "Si trianguli Sphaerici alter angulorum ad basin fuerit acutus, alter vero rectus; neque fuerit latus [angulo]
recto subtensum majus quadrante circuli; et in hoc latere capiantur duo arcus, a quorum terminis ducantur arcus ad
basim normales, atque hi arcus in latere sumpti fuerint aequales: erunt arcus qui inter normales illos intercipiuntur
inaequales; eorumque major adjacebit angulo recto. Evenient autem in hoc casu cetera omnia quae in praecedentibus
descripsimus." The exposition spells out "cetera": "si duo arcus AE, ΓΔ simul sumpti fuerint aequales duobus HK, ZΘ
simul sumptis, erit arcus ΓΔ minor arcu ZΘ: quod si differentia arcuum AE, ΓΔ aequalis fuerit differentiae inter
ΘZ, KH, auferendo scilicet minorem ex majore, erit arcus ΓΔ major arcu ZΘ. Universim vero ratio quam habet arcus AE
ad HK major erit ratione ΓΔ ad ZΘ."

English: In a spherical triangle ABΓ let the angle at B be acute and the angle at A right, and let BΓ (the side
under the right angle) be not greater than a quadrant. On BΓ take arcs ΓΔ and ZΘ (ZΘ nearer B) and from Δ, Z, Θ
draw arcs ΔE, ZH, ΘK perpendicular to the base AB. Then: if ΓΔ = ZΘ, the intercepted base arcs AE and HK are
unequal and AE (next to the right angle) is the greater; if AE + ΓΔ = HK + ZΘ, then ΓΔ < ZΘ; if
|AE − ΓΔ| = |HK − ZΘ|, then ΓΔ > ZΘ; and always AE : HK > ΓΔ : ZΘ. -/
def Prop12 : Prop :=
  ∀ A B Γ Δ Z Θ E H K : E3,
    OnSphere A → OnSphere B → OnSphere Γ → OnSphere Δ → OnSphere Z → OnSphere Θ →
    OnSphere E → OnSphere H → OnSphere K →
    Triangle A B Γ → sAngle B A Γ < π / 2 → sAngle A B Γ = π / 2 → arc B Γ ≤ π / 2 →
    OnArc B Γ Δ → OnArc B Δ Z → OnArc B Z Θ →
    OnArc B A E → OnArc B A H → OnArc B A K →
    IsFoot A B Δ E → IsFoot A B Z H → IsFoot A B Θ K →
    (arc Γ Δ = arc Z Θ → arc H K < arc A E) ∧
    (arc A E + arc Γ Δ = arc H K + arc Z Θ → arc Γ Δ < arc Z Θ) ∧
    (|arc A E - arc Γ Δ| = |arc H K - arc Z Θ| → arc Z Θ < arc Γ Δ) ∧
    arc Γ Δ / arc Z Θ < arc A E / arc H K

/-- **Sphaerica III.13.**
Latin: "Si trianguli non aequilateri majus latus non excedat quadrantem circuli, et capiantur in latere minore duo
arcus, a quorum extremitatibus ducantur arcus ad basim, continentes cum ea angulos aequales angulo quem latus
reliquum cum eadem continet; ducantur etiam ab iisdem punctis alii arcus ad basim normales; tum si arcus intercepti
inter illos qui aequales angulos cum basi constituunt fuerint aequales, inaequales erunt arcus in basi inter normales
intercepti; et eorum major adjacebit lateri trianguli minori. Quod si fuerint duo arcus a basi a normalibus abscissi
aequales inter se, tum arcus intercepti inter eos qui faciunt cum basi angulos aequales erunt inaequales; et eorum
major conterminus erit lateri majori, et evenient cetera accidentia, prout diximus, ad exemplum praecedentium."
Exposition: "Et universim ratio quam habet arcus AE ad EH major erit ratione arcus ΘK ad KΛ ... Unde et ex
praecedente constabit rationem arcus AE ad EH majorem esse ratione arcus ΓΔ ad ΔZ."

English: In a spherical triangle ABΓ let the side AΓ be greater than ΓB and not greater than a quadrant. On the
smaller side BΓ take consecutive arcs ΓΔ, ΔZ; from Δ, Z draw arcs ΔE, ZH to the base AB making with it angles equal to
the angle at A, and from Γ, Δ, Z draw arcs ΓΘ, ΔK, ZΛ perpendicular to the base. Then: if AE = EH, the arcs ΘK,
KΛ between the perpendiculars are unequal and KΛ (towards the smaller side) is the greater; if ΘK = KΛ, then AE > EH
(AE meets the greater side); always AE : EH > ΘK : KΛ; and AE : EH > ΓΔ : ΔZ. The angle at B is assumed not right,
since otherwise all the perpendiculars fall at B and the arcs ΘK, KΛ vanish (R1). The unspecified "cetera
accidentia" are not stated. -/
def Prop13 : Prop :=
  ∀ A B Γ Δ Z E H Θ K Λ : E3,
    OnSphere A → OnSphere B → OnSphere Γ → OnSphere Δ → OnSphere Z → OnSphere E → OnSphere H →
    Triangle A B Γ → arc Γ B < arc A Γ → arc A Γ ≤ π / 2 → sAngle B A Γ ≠ π / 2 →
    OnArc B Γ Δ → OnArc B Δ Z →
    OnArc B A E → OnArc B A H →
    sAngle E Δ B = sAngle A Γ B → sAngle H Z B = sAngle A Γ B →
    IsFoot A B Γ Θ → IsFoot A B Δ K → IsFoot A B Z Λ →
    (arc A E = arc E H → arc Θ K < arc K Λ) ∧
    (arc Θ K = arc K Λ → arc E H < arc A E) ∧
    arc Θ K / arc K Λ < arc A E / arc E H ∧
    arc Γ Δ / arc Δ Z < arc A E / arc E H

/-- **Sphaerica III.14.**
Latin: "Si trianguli Sphaerici latera fuerint inaequalia, nec eorum majus excesserit quadrantem, et a vertice ejus ad
basim ducatur arcus utcunque, modo non minor sit latere trianguli minore; sumptisque in latere minore arcubus,
ducantur per terminos eorum ad basim arcus continentes cum ea angulos aequales angulo quem cum ipsa continet latus
trianguli majus; ducantur etiam per eosdem terminos arcus alii, continentes cum basi angulos aequales [angulo]
quem cum ea continet arcus prius ductus: et evenient eadem quae in praecedentibus propositionibus dicta sunt: et
universim ratio arcuum interceptorum ab iis qui cum basi continent angulos aequales contento sub basi et latere
majore, ubicunque sumantur, major erit ratione arcuum interceptorum ab aliis arcubus, positis scilicet quod in his
rationibus antecedentes sunt arcus illi qui adjacent lateri majori, consequentes vero qui ab eodem remotiores sunt."
Exposition: "dico rationem arcus AH ad arcum HΘ majorem esse ratione arcus ΔK ad KΛ."

English: In a spherical triangle ABΓ let the side AΓ be greater than ΓB and not greater than a quadrant. From Γ draw
any arc ΓΔ to a point Δ of the base AB, not less than ΓB. On the smaller side BΓ take consecutive arcs ΓE, EZ; from
E, Z draw arcs EH, ZΘ to the base making with it angles equal to the angle at A, and arcs EK, ZΛ making with it angles
equal to the angle that ΓΔ makes with the base (at Δ, towards B). Then AH : HΘ > ΔK : KΛ. The vaguer "evenient
eadem quae in praecedentibus" is not stated. -/
def Prop14 : Prop :=
  ∀ A B Γ Δ E Z H Θ K Λ : E3,
    OnSphere A → OnSphere B → OnSphere Γ → OnSphere Δ → OnSphere E → OnSphere Z →
    OnSphere H → OnSphere Θ → OnSphere K → OnSphere Λ →
    Triangle A B Γ → arc Γ B < arc A Γ → arc A Γ ≤ π / 2 →
    OnArc A B Δ → arc Γ B ≤ arc Γ Δ →
    OnArc B Γ E → OnArc B E Z →
    OnArc B A H → OnArc B A Θ → OnArc B A K → OnArc B A Λ →
    sAngle H E B = sAngle A Γ B → sAngle Θ Z B = sAngle A Γ B →
    sAngle K E B = sAngle Δ Γ B → sAngle Λ Z B = sAngle Δ Γ B →
    arc Δ K / arc K Λ < arc A H / arc H Θ

namespace Ha

/-- A point of `E3` from its coordinates. -/
noncomputable def P (x y z : ℝ) : E3 := !₂[x, y, z]

lemma P_apply0 (x y z : ℝ) : P x y z 0 = x := rfl
lemma P_apply1 (x y z : ℝ) : P x y z 1 = y := rfl
lemma P_apply2 (x y z : ℝ) : P x y z 2 = z := rfl

lemma P_ext {x y z x' y' z' : ℝ} (h0 : x = x') (h1 : y = y') (h2 : z = z') :
    P x y z = P x' y' z' := by rw [h0, h1, h2]

lemma smul_P (r x y z : ℝ) : r • P x y z = P (r * x) (r * y) (r * z) := by
  ext i; fin_cases i <;> simp [P]

lemma add_P (x y z x' y' z' : ℝ) : P x y z + P x' y' z' = P (x + x') (y + y') (z + z') := by
  ext i; fin_cases i <;> simp [P]

lemma sub_P (x y z x' y' z' : ℝ) : P x y z - P x' y' z' = P (x - x') (y - y') (z - z') := by
  ext i; fin_cases i <;> simp [P]

lemma P_eq_zero {x y z : ℝ} (h : P x y z = 0) : x = 0 ∧ y = 0 ∧ z = 0 :=
  ⟨by simpa [P] using congrArg (fun v : E3 => v 0) h, by simpa [P] using congrArg (fun v : E3 => v 1) h,
    by simpa [P] using congrArg (fun v : E3 => v 2) h⟩

lemma inner_P (a b c d e f : ℝ) : ⟪P a b c, P d e f⟫ = a * d + b * e + c * f := by
  simp [P, PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma norm_P {x y z : ℝ} (h : x * x + y * y + z * z = 1) : OnSphere (P x y z) := by
  have h2 : ‖P x y z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_P, h]
  have := norm_nonneg (P x y z)
  unfold OnSphere; nlinarith [sq_nonneg (‖P x y z‖ - 1)]

lemma arc_eq {p q : E3} (hp : OnSphere p) (hq : OnSphere q) : arc p q = arccos ⟪p, q⟫ := by
  unfold arc angle; rw [hp, hq]; simp

lemma inner_tangent {v p q : E3} (hv : OnSphere v) :
    ⟪tangentToward v p, tangentToward v q⟫ = ⟪p, q⟫ - ⟪v, p⟫ * ⟪v, q⟫ := by
  unfold tangentToward
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [hv, real_inner_comm p v, real_inner_comm q v]; ring

lemma sAngle_right {v p q : E3} (hv : OnSphere v) (h : ⟪p, q⟫ - ⟪v, p⟫ * ⟪v, q⟫ = 0) :
    sAngle v p q = π / 2 := by
  unfold sAngle
  rw [← inner_eq_zero_iff_angle_eq_pi_div_two, inner_tangent hv, h]

lemma sAngle_acute {v p q : E3} (hv : OnSphere v) (h : 0 < ⟪p, q⟫ - ⟪v, p⟫ * ⟪v, q⟫) :
    sAngle v p q < π / 2 := by
  rw [← inner_tangent hv] at h
  have hu : tangentToward v p ≠ 0 := fun h0 => by simp [h0] at h
  have hw : tangentToward v q ≠ 0 := fun h0 => by simp [h0] at h
  unfold sAngle angle
  rw [arccos_lt_pi_div_two]
  exact div_pos h (mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hw))

/-! The counterexample to III.12. Put B at the pole (0,0,1), the base AB on the meridian through (1,0,0) and the
side BΓ on the meridian of longitude β with cos β = 84/205, sin β = 187/205 (so the angle at B is β, acute). The
points Θ, Z, Δ, Γ of BΓ lie at polar distances with sines 39/89, 140/221, 2337/2465, 4100/4181; their feet on the
base are K, H, E, A. Then ΓΔ = HK and AE = ZΘ, so |AE − ΓΔ| = |HK − ZΘ|, yet ΓΔ < ZΘ. -/

noncomputable def pB : E3 := P 0 0 1
noncomputable def pA : E3 := P (80 / 89) 0 (39 / 89)
noncomputable def pG : E3 := P (1680 / 4181) (3740 / 4181) (819 / 4181)
noncomputable def pD : E3 := P (4788 / 12325) (627 / 725) (784 / 2465)
noncomputable def pZ : E3 := P (2352 / 9061) (308 / 533) (171 / 221)
noncomputable def pT : E3 := P (3276 / 18245) (7293 / 18245) (80 / 89)
noncomputable def pE : E3 := P (171 / 221) 0 (140 / 221)
noncomputable def pH : E3 := P (784 / 2465) 0 (2337 / 2465)
noncomputable def pK : E3 := P (819 / 4181) 0 (4100 / 4181)

lemma onArc_P {px py pz qx qy qz x y z : ℝ} (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h0 : x = s * px + t * qx) (h1 : y = s * py + t * qy) (h2 : z = s * pz + t * qz) :
    OnArc (P px py pz) (P qx qy qz) (P x y z) :=
  ⟨s, t, hs, ht, by rw [smul_P, smul_P, add_P]; exact P_ext h0 h1 h2⟩

lemma isFoot_P {ax ay az bx by_ bz xx xy xz fx fy fz : ℝ} (s t c : ℝ)
    (hf : fx * fx + fy * fy + fz * fz = 1)
    (h0 : fx = s * ax + t * bx) (h1 : fy = s * ay + t * by_) (h2 : fz = s * az + t * bz) (hc : 0 < c)
    (ha : (xx - c * fx) * ax + (xy - c * fy) * ay + (xz - c * fz) * az = 0)
    (hb : (xx - c * fx) * bx + (xy - c * fy) * by_ + (xz - c * fz) * bz = 0) :
    IsFoot (P ax ay az) (P bx by_ bz) (P xx xy xz) (P fx fy fz) :=
  ⟨norm_P hf, ⟨s, t, by rw [smul_P, smul_P, add_P]; exact P_ext h0 h1 h2⟩, c, hc,
    by rw [smul_P, sub_P, inner_P]; exact ha, by rw [smul_P, sub_P, inner_P]; exact hb⟩

end Ha

open Ha in
/-- III.12 is false: the clause "if the difference of AE and ΓΔ equals the difference of ZΘ and KH, then ΓΔ is
greater than ZΘ" fails (the other clauses are true). -/
theorem prop12_false : ¬ Prop12 := by
  intro h
  have sA : OnSphere pA := norm_P (by norm_num)
  have sB : OnSphere pB := norm_P (by norm_num)
  have sG : OnSphere pG := norm_P (by norm_num)
  have sD : OnSphere pD := norm_P (by norm_num)
  have sZ : OnSphere pZ := norm_P (by norm_num)
  have sT : OnSphere pT := norm_P (by norm_num)
  have sE : OnSphere pE := norm_P (by norm_num)
  have sH : OnSphere pH := norm_P (by norm_num)
  have sK : OnSphere pK := norm_P (by norm_num)
  have tri : Triangle pA pB pG := by
    intro r s t hrst
    simp only [pA, pB, pG, smul_P, add_P] at hrst
    obtain ⟨h0, h1, h2⟩ := P_eq_zero hrst
    have ht : t = 0 := by linarith
    subst ht
    have hr : r = 0 := by linarith
    subst hr
    exact ⟨rfl, by linarith, rfl⟩
  have angB : sAngle pB pA pG < π / 2 :=
    sAngle_acute sB (by simp only [pA, pB, pG, inner_P]; norm_num)
  have angA : sAngle pA pB pG = π / 2 :=
    sAngle_right sA (by simp only [pA, pB, pG, inner_P]; norm_num)
  have hBG : arc pB pG ≤ π / 2 := by
    rw [arc_eq sB sG, arccos_le_pi_div_two]; simp only [pB, pG, inner_P]; norm_num
  have aD : OnArc pB pG pD := onArc_P (31717 / 246500) (238317 / 246500) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have aZ : OnArc pB pD pZ := onArc_P (17051 / 30381) (20300 / 30381) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have aT : OnArc pB pZ pT := onArc_P (4531 / 12460) (8619 / 12460) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have aE : OnArc pB pA pE := onArc_P (4531 / 17680) (15219 / 17680) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have aH : OnArc pB pA pH := onArc_P (9774 / 12325) (4361 / 12325) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have aK : OnArc pB pA pK := onArc_P (296059 / 334480) (72891 / 334480) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have fE : IsFoot pA pB pD pE := isFoot_P (15219 / 17680) (4531 / 17680) (364 / 725) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have fH : IsFoot pA pB pZ pH := isFoot_P (4361 / 12325) (9774 / 12325) (435 / 533) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have fK : IsFoot pA pB pT pK := isFoot_P (72891 / 334480) (296059 / 334480) (16724 / 18245) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, -, h3, -⟩ := h pA pB pG pD pZ pT pE pH pK sA sB sG sD sZ sT sE sH sK tri angB angA hBG
    aD aZ aT aE aH aK fE fH fK
  have hAE : arc pA pE = arc pZ pT := by
    rw [arc_eq sA sE, arc_eq sZ sT]; simp only [pA, pE, pZ, pT, inner_P]; norm_num
  have hGD : arc pG pD = arc pH pK := by
    rw [arc_eq sG sD, arc_eq sH sK]; simp only [pG, pD, pH, pK, inner_P]; norm_num
  have hlt : arc pG pD < arc pZ pT := by
    rw [arc_eq sG sD, arc_eq sZ sT]
    simp only [pG, pD, pZ, pT, inner_P]
    exact arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have := h3 (by rw [hAE, ← hGD, abs_sub_comm])
  linarith

end OldestOpen.Listed.MenelausIII
