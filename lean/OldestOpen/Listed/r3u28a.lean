import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Theodosius, *Spherics* I.6 (converse) – II.6 (unit r3u28, half a)

Conventions (rule R15: the objects are defined as Theodosius defines them).
* Space is `EuclideanSpace ℝ (Fin 3)`. A sphere has centre `O` and radius `R > 0` (Def. 1, 2); its surface is
  `Metric.sphere O R`.
* A circle (in space) is given by its centre `c`, radius `ρ > 0` and a nonzero normal `n` of its plane:
  `Circ c ρ n = {X | ⟪X - c, n⟫ = 0 ∧ dist X c = ρ}`. A "circle in the sphere" is one lying on the surface
  (`InSph`). Statements quantify over all such descriptions, so "the centre of the circle" is `c`.
* A "greatest" (great) circle is a circle in the sphere whose radius is at least that of every circle in the
  sphere (`IsGreat`).
* A pole of a circle in the sphere (Def. 5): a point of the surface from which all straight lines to the
  circumference are equal (`IsPole`).
* A straight line is perpendicular ("right") to a circle when it is perpendicular to every straight line in the
  circle's plane. Two circles cut at right angles when their planes are perpendicular (normals orthogonal).
  Parallel circles: their planes do not meet. The distance of a circle from the centre is the perpendicular
  distance from `O` to its plane, `|⟪O - c, n⟫| / ‖n‖`.
* A circle bisects another (`Bisects`) when they have exactly two common points and these are the ends of a
  diameter of the second (their midpoint is its centre). Two circles touch (`Touch`) when they have exactly one
  common point. Circles said to cut, bisect or touch one another are distinct (rule R1).
* "The side of the square inscribed in a great circle" is `√2 · R` (Euclid IV.6).
* Problems (I.20, I.21): the library's `Constructible` is planar, so these assert that the required circle or
  point exists. I.18, I.19 ("to set out a straight line equal to ...") are plane constructions: the distances
  the proof transfers are copied into the plane as given points, and the ends of the line set out must be
  `Constructible` from them (rule R6).
* I.22: "a straight line in the sphere" is a chord, its ends on the surface; a line "through the centre" is a
  line `DΔ` through `O`; "cuts" in the converse means it meets the chord within it (rule R18).
-/

namespace OldestOpen.Listed.r3u28

open RealInnerProductSpace

namespace Ha

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The plane through `c` with normal `n`. -/
def Pl (c n : E) : Set E := {X | ⟪X - c, n⟫ = 0}

/-- The circle with centre `c`, radius `ρ`, in the plane through `c` with normal `n`. -/
def Circ (c : E) (ρ : ℝ) (n : E) : Set E := {X | ⟪X - c, n⟫ = 0 ∧ dist X c = ρ}

/-- A circle in the sphere (centre `O`, radius `R`): a genuine circle lying on the surface. -/
def InSph (O : E) (R : ℝ) (c : E) (ρ : ℝ) (n : E) : Prop :=
  0 < ρ ∧ n ≠ 0 ∧ Circ c ρ n ⊆ Metric.sphere O R

/-- A greatest circle in the sphere: no circle in the sphere is larger. -/
def IsGreat (O : E) (R : ℝ) (c : E) (ρ : ℝ) (n : E) : Prop :=
  InSph O R c ρ n ∧ ∀ (c' : E) (ρ' : ℝ) (n' : E), InSph O R c' ρ' n' → ρ' ≤ ρ

/-- Def. 5: a pole of a circle in the sphere. -/
def IsPole (O : E) (R : ℝ) (c : E) (ρ : ℝ) (n : E) (P : E) : Prop :=
  dist P O = R ∧ ∃ k : ℝ, ∀ X ∈ Circ c ρ n, dist P X = k

/-- The first circle bisects the second. -/
def Bisects (c₁ : E) (ρ₁ : ℝ) (n₁ c₂ : E) (ρ₂ : ℝ) (n₂ : E) : Prop :=
  ∃ A B : E, A ≠ B ∧ Circ c₁ ρ₁ n₁ ∩ Circ c₂ ρ₂ n₂ = {A, B} ∧ midpoint ℝ A B = c₂

/-- Two circles touch: exactly one common point. -/
def Touch (c₁ : E) (ρ₁ : ℝ) (n₁ c₂ : E) (ρ₂ : ℝ) (n₂ : E) : Prop :=
  ∃ X : E, Circ c₁ ρ₁ n₁ ∩ Circ c₂ ρ₂ n₂ = {X}

/-- Perpendicular distance from `O` to the plane through `c` with normal `n`. -/
noncomputable def pdist (O c n : E) : ℝ := |⟪O - c, n⟫| / ‖n‖

/-- `v` is perpendicular to everything perpendicular to `n` (i.e. `v` lies along `n`). -/
def Par (v n : E) : Prop := ∀ u : E, ⟪u, n⟫ = 0 → ⟪v, u⟫ = 0

lemma ic {x y : E} (h : ⟪x, y⟫ = 0) : ⟪y, x⟫ = 0 := (real_inner_comm x y).trans h

lemma par_zero (n : E) : Par 0 n := fun u _ => inner_zero_left u

lemma eq_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  have := (sq_eq_sq_iff_abs_eq_abs a b).mp h
  rwa [abs_of_nonneg ha, abs_of_nonneg hb] at this

lemma nsq (t : ℝ) (n : E) : ‖t • n‖ ^ 2 = t ^ 2 * ‖n‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

lemma exists_perp (a b : E) : ∃ d : E, d ≠ 0 ∧ ⟪d, a⟫ = 0 ∧ ⟪d, b⟫ = 0 := by
  set K : Submodule ℝ E := Submodule.span ℝ (Set.range ![a, b])
  have h1 : Module.finrank ℝ K ≤ 2 := by
    have := finrank_range_le_card (R := ℝ) ![a, b]
    rwa [Fintype.card_fin] at this
  have h2 := Submodule.finrank_add_finrank_orthogonal K
  have h3 : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hne : Kᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have ha : a ∈ K := Submodule.subset_span ⟨0, rfl⟩
  have hb : b ∈ K := Submodule.subset_span ⟨1, rfl⟩
  exact ⟨d, hd0, (real_inner_comm a d).trans ((Submodule.mem_orthogonal K d).mp hd a ha),
    (real_inner_comm b d).trans ((Submodule.mem_orthogonal K d).mp hd b hb)⟩

lemma perp2 {a b v g : E} (hind : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0)
    (hva : ⟪v, a⟫ = 0) (hvb : ⟪v, b⟫ = 0) (hga : ⟪g, a⟫ = 0) (hgb : ⟪g, b⟫ = 0)
    (hg : g ≠ 0) : ∃ t : ℝ, v = t • g := by
  set K : Submodule ℝ E := Submodule.span ℝ (Set.range ![a, b])
  have hli : LinearIndependent ℝ ![a, b] := by
    rw [LinearIndependent.pair_iff]; exact hind
  have h1 : Module.finrank ℝ K = 2 := by
    rw [finrank_span_eq_card hli]; simp
  have h2 := Submodule.finrank_add_finrank_orthogonal K
  have h3 : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have h4 : Module.finrank ℝ Kᗮ = 1 := by omega
  have mem : ∀ w : E, ⟪w, a⟫ = 0 → ⟪w, b⟫ = 0 → w ∈ Kᗮ := by
    intro w hwa hwb
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hle : K ≤ (ℝ ∙ w)ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · simp [Submodule.mem_orthogonal_singleton_iff_inner_right, hwa]
      · simp [Submodule.mem_orthogonal_singleton_iff_inner_right, hwb]
    have := hle hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact (real_inner_comm w u).trans this
  have hgK := mem g hga hgb
  have hvK := mem v hva hvb
  have hg' : (⟨g, hgK⟩ : Kᗮ) ≠ 0 := by
    intro h; apply hg; simpa using congrArg Subtype.val h
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨g, hgK⟩ : Kᗮ) hg').mp h4 ⟨v, hvK⟩
  have := congrArg Subtype.val ht
  simp at this
  exact ⟨t, this.symm⟩

lemma par_span {v n : E} (hn : n ≠ 0) (h : Par v n) : ∃ t : ℝ, v = t • n := by
  have hn2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  refine ⟨⟪v, n⟫ / ‖n‖ ^ 2, ?_⟩
  have hwn : ⟪v - (⟪v, n⟫ / ‖n‖ ^ 2) • n, n⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn2, sub_self]
  have hvw := h _ hwn
  have e : ⟪v - (⟪v, n⟫ / ‖n‖ ^ 2) • n, v - (⟪v, n⟫ / ‖n‖ ^ 2) • n⟫ =
      ⟪v, v - (⟪v, n⟫ / ‖n‖ ^ 2) • n⟫
        - (⟪v, n⟫ / ‖n‖ ^ 2) * ⟪n, v - (⟪v, n⟫ / ‖n‖ ^ 2) • n⟫ := by
    rw [← real_inner_smul_left]; exact inner_sub_left _ _ _
  rw [hvw, ic hwn, mul_zero, sub_zero] at e
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp e))

lemma par_sub {a b n : E} (ha : Par a n) (hb : Par b n) : Par (a - b) n := fun u hu => by
  rw [inner_sub_left, ha u hu, hb u hu, sub_zero]

lemma par_smul (t : ℝ) (n : E) : Par (t • n) n := fun u hu => by
  rw [real_inner_smul_left, real_inner_comm, hu, mul_zero]

lemma mem_circ {c n u : E} {ρ r : ℝ} (hun : ⟪u, n⟫ = 0) (h : |r| * ‖u‖ = ρ) :
    c + r • u ∈ Circ c ρ n := by
  refine ⟨?_, ?_⟩
  · rw [add_sub_cancel_left, real_inner_smul_left, hun, mul_zero]
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, h]

lemma const_dist {c n P : E} {ρ k : ℝ} (hρ : 0 < ρ) (hn : n ≠ 0)
    (h : ∀ X ∈ Circ c ρ n, dist X P = k) : Par (c - P) n ∧ ‖c - P‖ ^ 2 + ρ ^ 2 = k ^ 2 := by
  have key : ∀ u : E, u ≠ 0 → ⟪u, n⟫ = 0 → ⟪c - P, u⟫ = 0 ∧ ‖c - P‖ ^ 2 + ρ ^ 2 = k ^ 2 := by
    intro u hu hun
    have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hr0 : 0 < ρ / ‖u‖ := div_pos hρ hu'
    have hru : ρ / ‖u‖ * ‖u‖ = ρ := div_mul_cancel₀ _ hu'.ne'
    have h1 := h _ (mem_circ (c := c) hun (r := ρ / ‖u‖) (by rw [abs_of_pos hr0, hru]))
    have h2 := h _ (mem_circ (c := c) hun (r := -(ρ / ‖u‖)) (by rw [abs_neg, abs_of_pos hr0, hru]))
    rw [dist_eq_norm] at h1 h2
    have e1 : c + (ρ / ‖u‖) • u - P = (c - P) + (ρ / ‖u‖) • u := by abel
    have e2 : c + (-(ρ / ‖u‖)) • u - P = (c - P) - (ρ / ‖u‖) • u := by rw [neg_smul]; abel
    rw [e1] at h1; rw [e2] at h2
    have q1 := congrArg (· ^ 2) h1
    have q2 := congrArg (· ^ 2) h2
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hru] at q1
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hru] at q2
    constructor
    · have : ρ / ‖u‖ * ⟪c - P, u⟫ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hr0.ne'
    · linarith
  obtain ⟨u, hu, hun, -⟩ := exists_perp n n
  refine ⟨fun w hw => ?_, (key u hu hun).2⟩
  by_cases hw0 : w = 0
  · rw [hw0, inner_zero_right]
  · exact (key w hw0 hw).1

lemma dist_sq_of_par {c n P X : E} {ρ : ℝ} (h : Par (c - P) n) (hX : X ∈ Circ c ρ n) :
    dist X P ^ 2 = ‖c - P‖ ^ 2 + ρ ^ 2 := by
  obtain ⟨h1, h2⟩ := hX
  have e : X - P = (c - P) + (X - c) := by abel
  have h3 : ‖X - c‖ = ρ := by rw [← dist_eq_norm]; exact h2
  rw [dist_eq_norm, e, norm_add_sq_real, h (X - c) h1, h3]; ring

lemma kl {O c n : E} {R ρ : ℝ} (h : InSph O R c ρ n) :
    Par (c - O) n ∧ ‖c - O‖ ^ 2 + ρ ^ 2 = R ^ 2 :=
  const_dist h.1 h.2.1 (fun _ hX => h.2.2 hX)

lemma mem_circ_of {O c n X : E} {R ρ : ℝ} (h : InSph O R c ρ n) (hX : ⟪X - c, n⟫ = 0)
    (hXO : dist X O = R) : X ∈ Circ c ρ n := by
  refine ⟨hX, ?_⟩
  have hp := (kl h).1 (X - c) hX
  have e : X - O = (c - O) + (X - c) := by abel
  have h1 : dist X O ^ 2 = ‖c - O‖ ^ 2 + ‖X - c‖ ^ 2 := by
    rw [dist_eq_norm, e, norm_add_sq_real, hp]; ring
  rw [hXO] at h1
  rw [dist_eq_norm]
  exact eq_of_sq (norm_nonneg _) h.1.le (by linarith [(kl h).2])

lemma insph_of {O c n : E} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hn : n ≠ 0) (hp : Par (c - O) n)
    (h : ‖c - O‖ ^ 2 + ρ ^ 2 = R ^ 2) : InSph O R c ρ n := by
  refine ⟨hρ, hn, fun X hX => ?_⟩
  have := dist_sq_of_par hp hX
  exact eq_of_sq dist_nonneg hR.le (by rw [this, h])

lemma great_of {O n : E} {R : ℝ} (hR : 0 < R) (hn : n ≠ 0) : IsGreat O R O R n := by
  refine ⟨⟨hR, hn, fun X hX => hX.2⟩, fun c' ρ' n' h' => ?_⟩
  have := (kl h').2
  nlinarith [h'.1, norm_nonneg (c' - O), sq_nonneg ‖c' - O‖]

lemma great_eq {O c n : E} {R ρ : ℝ} (hR : 0 < R) (h : IsGreat O R c ρ n) : c = O ∧ ρ = R := by
  have h1 := h.2 O R n ⟨hR, h.1.2.1, fun X hX => hX.2⟩
  have h2 := (kl h.1).2
  have h4 := mul_le_mul h1 h1 hR.le (by linarith)
  have h3 : ‖c - O‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖c - O‖]
  refine ⟨?_, eq_of_sq h.1.1.le hR.le (by nlinarith)⟩
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

lemma great_iff {O c n : E} {R ρ : ℝ} (hR : 0 < R) (h : InSph O R c ρ n) :
    IsGreat O R c ρ n ↔ c = O := by
  refine ⟨fun hg => (great_eq hR hg).1, fun hc => ?_⟩
  subst hc
  have h2 := (kl h).2
  simp only [sub_self, norm_zero] at h2
  have : ρ = R := eq_of_sq h.1.le hR.le (by linarith)
  subst this
  exact great_of hR h.2.1

lemma pole_iff {O c n P : E} {R ρ : ℝ} (h : InSph O R c ρ n) :
    IsPole O R c ρ n P ↔ dist P O = R ∧ Par (P - O) n := by
  constructor
  · rintro ⟨hP, k, hk⟩
    refine ⟨hP, ?_⟩
    have h1 := (const_dist h.1 h.2.1 (P := P) (k := k)
      (fun X hX => by rw [dist_comm]; exact hk X hX)).1
    have : P - O = (c - O) - (c - P) := by abel
    rw [this]; exact par_sub (kl h).1 h1
  · rintro ⟨hP, hpar⟩
    refine ⟨hP, Real.sqrt (‖c - P‖ ^ 2 + ρ ^ 2), fun X hX => ?_⟩
    have hcp : Par (c - P) n := by
      have : c - P = (c - O) - (P - O) := by abel
      rw [this]; exact par_sub (kl h).1 hpar
    have := dist_sq_of_par hcp hX
    rw [dist_comm, ← this, Real.sqrt_sq dist_nonneg]

lemma pole_mk {O c n : E} {R ρ : ℝ} (hR : 0 < R) (h : InSph O R c ρ n) :
    IsPole O R c ρ n (O + (R / ‖n‖) • n) := by
  have hn : 0 < ‖n‖ := norm_pos_iff.mpr h.2.1
  rw [pole_iff h]
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR hn), div_mul_cancel₀ _ hn.ne']
  · rw [add_sub_cancel_left]; exact par_smul _ _

/-- If every pole of a circle in the sphere lies on the plane through `O` with normal `g`, then `n ⊥ g`. -/
lemma perp_of_poles {O c n g : E} {R ρ ρG : ℝ} (hR : 0 < R) (h : InSph O R c ρ n)
    (hp : ∀ P, IsPole O R c ρ n P → P ∈ Circ O ρG g) : ⟪n, g⟫ = 0 := by
  have := (hp _ (pole_mk hR h)).1
  have hn : 0 < ‖n‖ := norm_pos_iff.mpr h.2.1
  rw [add_sub_cancel_left, real_inner_smul_left] at this
  exact (mul_eq_zero.mp this).resolve_left (div_pos hR hn).ne'

lemma poles_on {O c n g P : E} {R ρ : ℝ} (h : InSph O R c ρ n) (hng : ⟪n, g⟫ = 0)
    (hP : IsPole O R c ρ n P) : P ∈ Circ O R g := by
  rw [pole_iff h] at hP
  exact ⟨(hP.2 g ((real_inner_comm n g).trans hng)), hP.1⟩

lemma indep_of {a b : E} (hb : b ≠ 0) (h : ∀ k : ℝ, a ≠ k • b) :
    ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0 := by
  intro s t hst
  by_cases hs : s = 0
  · subst hs
    simp only [zero_smul, zero_add, smul_eq_zero] at hst
    exact ⟨rfl, hst.resolve_right hb⟩
  · exfalso; apply h (-t / s)
    have h1 : s • a = -(t • b) := eq_neg_of_add_eq_zero_left hst
    calc a = s⁻¹ • (s • a) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
      _ = (-t / s) • b := by rw [h1, smul_neg, smul_smul, ← neg_smul]; congr 1; ring

lemma indep_orth {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ⟪a, b⟫ = 0) :
    ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0 := by
  intro s t hst
  have e1 := congrArg (fun v => ⟪v, a⟫) hst
  have e2 := congrArg (fun v => ⟪v, b⟫) hst
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left] at e1 e2
  rw [real_inner_comm] at e1
  rw [hab] at e1 e2
  have ha' : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hb' : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  constructor
  · simpa [ha'] using e1
  · simpa [hb'] using e2

lemma circ_smul (c n : E) (ρ k : ℝ) (hk : k ≠ 0) : Circ c ρ (k • n) = Circ c ρ n := by
  ext X; simp only [Circ, Set.mem_setOf_eq, real_inner_smul_right, mul_eq_zero, hk, false_or]

lemma mid_eq (c d : E) (r : ℝ) : midpoint ℝ (c + r • d) (c + (-r) • d) = c := by
  rw [midpoint_eq_smul_add]
  have : c + r • d + (c + (-r) • d) = (2 : ℝ) • c := by rw [neg_smul, two_smul]; abel
  rw [this, smul_smul, invOf_mul_self, one_smul]

lemma inter_two {O c n g d : E} {R ρ : ℝ} (h : InSph O R c ρ n) (hcg : ⟪c - O, g⟫ = 0)
    (hind : ∀ s t : ℝ, s • n + t • g = 0 → s = 0 ∧ t = 0) (hd : d ≠ 0) (hdn : ⟪d, n⟫ = 0)
    (hdg : ⟪d, g⟫ = 0) :
    Circ c ρ n ∩ Circ O R g = {c + (ρ / ‖d‖) • d, c + (-(ρ / ‖d‖)) • d} := by
  have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hr0 : 0 < ρ / ‖d‖ := div_pos h.1 hd'
  have hru : ρ / ‖d‖ * ‖d‖ = ρ := div_mul_cancel₀ _ hd'.ne'
  ext X
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, -⟩
    have hXg : ⟪X - c, g⟫ = 0 := by
      have : X - c = (X - O) - (c - O) := by abel
      rw [this, inner_sub_left, h3, hcg, sub_zero]
    have hdn' : ⟪d, n⟫ = 0 := hdn
    obtain ⟨t, ht⟩ := perp2 hind h1 hXg hdn' hdg hd
    have hX : X = c + t • d := by rw [← ht]; abel
    rw [dist_eq_norm, ht, norm_smul, Real.norm_eq_abs] at h2
    have : |t| = ρ / ‖d‖ := by rw [eq_div_iff hd'.ne']; exact h2
    rcases abs_eq hr0.le |>.mp this with h4 | h4
    · left; rw [hX, h4]
    · right; rw [hX, h4]; exact Set.mem_singleton _
  · intro hX
    have mem : ∀ r : ℝ, |r| = ρ / ‖d‖ → c + r • d ∈ Circ c ρ n ∩ Circ O R g := by
      intro r hr
      have m1 : c + r • d ∈ Circ c ρ n := mem_circ hdn (by rw [hr, hru])
      refine ⟨m1, ?_, h.2.2 m1⟩
      have : c + r • d - O = (c - O) + r • d := by abel
      rw [this, inner_add_left, hcg, real_inner_smul_left, hdg, mul_zero, add_zero]
    rcases hX with hX | hX
    · rw [hX]; exact mem _ (abs_of_pos hr0)
    · rw [hX]; exact mem _ (by rw [abs_neg, abs_of_pos hr0])

/-- A great circle (centre `O`, normal `g`) whose plane contains the centre of a circle in the sphere, with
independent normals, bisects it. -/
lemma bisect_gen {O c n g : E} {R ρ : ℝ} (h : InSph O R c ρ n) (hcg : ⟪c - O, g⟫ = 0)
    (hind : ∀ s t : ℝ, s • n + t • g = 0 → s = 0 ∧ t = 0) : Bisects O R g c ρ n := by
  obtain ⟨d, hd, hdn, hdg⟩ := exists_perp n g
  have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hr0 : 0 < ρ / ‖d‖ := div_pos h.1 hd'
  refine ⟨c + (ρ / ‖d‖) • d, c + (-(ρ / ‖d‖)) • d, ?_, ?_, mid_eq _ _ _⟩
  · intro e
    have e' := congrArg (fun v => v - c) e
    simp only [add_sub_cancel_left] at e'
    have : (2 * (ρ / ‖d‖)) • d = 0 := by
      rw [mul_smul, two_smul]
      nth_rewrite 2 [e']
      rw [neg_smul, add_neg_cancel]
    rcases smul_eq_zero.mp this with h1 | h1
    · linarith
    · exact hd h1
  · rw [Set.inter_comm]; exact inter_two h hcg hind hd hdn hdg

lemma bisect_of_perp {O c n g : E} {R ρ : ℝ} (h : InSph O R c ρ n) (hg : g ≠ 0)
    (hng : ⟪n, g⟫ = 0) : Bisects O R g c ρ n :=
  bisect_gen h ((kl h).1 g (ic hng)) (indep_orth h.2.1 hg hng)

lemma same_plane {c₁ n₁ c₂ n₂ X : E} {k : ℝ} (hk : n₁ = k • n₂) (hk0 : k ≠ 0)
    (hX1 : ⟪X - c₁, n₁⟫ = 0) (hX2 : ⟪X - c₂, n₂⟫ = 0) :
    ∀ Y, ⟪Y - c₁, n₁⟫ = 0 ↔ ⟪Y - c₂, n₂⟫ = 0 := by
  subst hk
  intro Y
  rw [real_inner_smul_right] at hX1
  have hX1' := (mul_eq_zero.mp hX1).resolve_left hk0
  rw [real_inner_smul_right, show Y - c₁ = (Y - X) + (X - c₁) by abel, inner_add_left, hX1', add_zero,
    show Y - c₂ = (Y - X) + (X - c₂) by abel, inner_add_left, hX2, add_zero, mul_eq_zero]
  simp [hk0]

lemma mid_inner {A B c O g : E} (hm : midpoint ℝ A B = c) (hA : ⟪A - O, g⟫ = 0)
    (hB : ⟪B - O, g⟫ = 0) : ⟪c - O, g⟫ = 0 := by
  have hm' : c - A = (⅟2 : ℝ) • (B - A) := by rw [← hm]; exact midpoint_vsub_left A B
  have e : c - O = (⅟2 : ℝ) • ((B - O) - (A - O)) + (A - O) := by
    rw [show (B - O) - (A - O) = B - A by abel, ← hm']; abel
  rw [e, inner_add_left, real_inner_smul_left, inner_sub_left, hA, hB]; simp

lemma circ_eq_of_plane {O c₁ n₁ c₂ n₂ : E} {R ρ₁ ρ₂ : ℝ} (h₁ : InSph O R c₁ ρ₁ n₁)
    (h₂ : InSph O R c₂ ρ₂ n₂) (hpl : ∀ Y, ⟪Y - c₁, n₁⟫ = 0 ↔ ⟪Y - c₂, n₂⟫ = 0) :
    Circ c₁ ρ₁ n₁ = Circ c₂ ρ₂ n₂ := by
  ext Y
  constructor
  · intro hY; exact mem_circ_of h₂ ((hpl Y).mp hY.1) (h₁.2.2 hY)
  · intro hY; exact mem_circ_of h₁ ((hpl Y).mpr hY.1) (h₂.2.2 hY)

lemma mem_circ_refl (O c n Y : E) (ρ : ℝ) :
    O - (Y - O) ∈ Circ c ρ n ↔ Y ∈ Circ (O - (c - O)) ρ n := by
  have e : O - (Y - O) - c = -(Y - (O - (c - O))) := by abel
  simp only [Circ, Set.mem_setOf_eq, dist_eq_norm, e, inner_neg_left, neg_eq_zero, norm_neg]

lemma refl_mem {O c n g Y : E} {R ρ : ℝ} (h : InSph O R c ρ n) (hng : ⟪n, g⟫ = 0) (hg : g ≠ 0)
    (hY : Y ∈ Circ c ρ n) : Y - (2 * ⟪Y - O, g⟫ / ‖g‖ ^ 2) • g ∈ Circ c ρ n := by
  have hcg : ⟪c - O, g⟫ = 0 := (kl h).1 g ((real_inner_comm n g).trans hng)
  have hg2 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  obtain ⟨h1, h2⟩ := hY
  refine ⟨?_, ?_⟩
  · rw [show Y - (2 * ⟪Y - O, g⟫ / ‖g‖ ^ 2) • g - c = (Y - c) - (2 * ⟪Y - O, g⟫ / ‖g‖ ^ 2) • g by abel,
      inner_sub_left, h1, real_inner_smul_left, ic hng]; ring
  · have hYg : ⟪Y - c, g⟫ = ⟪Y - O, g⟫ := by
      rw [show Y - c = (Y - O) - (c - O) by abel, inner_sub_left, hcg, sub_zero]
    rw [dist_eq_norm] at h2 ⊢
    apply eq_of_sq (norm_nonneg _) (h2 ▸ norm_nonneg _)
    rw [show Y - (2 * ⟪Y - O, g⟫ / ‖g‖ ^ 2) • g - c = (Y - c) - (2 * ⟪Y - O, g⟫ / ‖g‖ ^ 2) • g by abel,
      norm_sub_sq_real, real_inner_smul_right, nsq, hYg, ← h2]
    field_simp
    ring

lemma par_planes {c₁ n₁ c₂ n₂ : E} (hn₂ : n₂ ≠ 0) (h : Pl c₁ n₁ ∩ Pl c₂ n₂ = ∅) :
    ∃ k : ℝ, n₁ = k • n₂ := by
  have hn2 : ‖n₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn₂)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = ⟪n₁, n₂⟫ / ‖n₂‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : E, w = n₁ - k • n₂ := ⟨_, rfl⟩
  by_cases hw0 : w = 0
  · exact ⟨k, by rw [hw] at hw0; exact sub_eq_zero.mp hw0⟩
  · exfalso
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0)
    have hwn2 : ⟪w, n₂⟫ = 0 := by
      rw [hw, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hk,
        div_mul_cancel₀ _ hn2, sub_self]
    have hwn1 : ⟪w, n₁⟫ = ‖w‖ ^ 2 := by
      have : n₁ = w + k • n₂ := by rw [hw]; abel
      rw [this, inner_add_right, real_inner_smul_right, hwn2, mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ⟪c₁ - c₂, n₁⟫ / ‖w‖ ^ 2 := ⟨_, rfl⟩
    have hX : c₂ + t • w ∈ Pl c₁ n₁ ∩ Pl c₂ n₂ := by
      refine ⟨?_, ?_⟩
      · show ⟪c₂ + t • w - c₁, n₁⟫ = 0
        rw [show c₂ + t • w - c₁ = t • w - (c₁ - c₂) by abel, inner_sub_left, real_inner_smul_left,
          hwn1, ht, div_mul_cancel₀ _ hw2, sub_self]
      · show ⟪c₂ + t • w - c₂, n₂⟫ = 0
        rw [add_sub_cancel_left, real_inner_smul_left, hwn2, mul_zero]
    rw [h] at hX; exact hX

lemma par_smul_iff {v n : E} {k : ℝ} (hk : k ≠ 0) : Par v (k • n) ↔ Par v n := by
  constructor
  · intro h u hu; exact h u (by rw [real_inner_smul_right, hu, mul_zero])
  · intro h u hu
    rw [real_inner_smul_right] at hu
    exact h u ((mul_eq_zero.mp hu).resolve_left hk)

end Ha

open Ha

/-- theodosius-spherics-i-6-conv (I.6, converse): "We shall show conversely that, of the circles in the
sphere, the greatest pass through the centre of the sphere, and of the others the equal ones are equally
distant from the centre on either side, and the smaller ones farther." -/
def c01 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R →
    (∀ (c : E) (ρ : ℝ) (n : E), IsGreat O R c ρ n → O ∈ Pl c n) ∧
    (∀ (c₁ : E) (ρ₁ : ℝ) (n₁ c₂ : E) (ρ₂ : ℝ) (n₂ : E), InSph O R c₁ ρ₁ n₁ → InSph O R c₂ ρ₂ n₂ →
      ¬ IsGreat O R c₁ ρ₁ n₁ → ¬ IsGreat O R c₂ ρ₂ n₂ →
      (ρ₁ = ρ₂ → pdist O c₁ n₁ = pdist O c₂ n₂) ∧ (ρ₁ < ρ₂ → pdist O c₂ n₂ < pdist O c₁ n₁))

private lemma pdist_eq {O c n : E} {R ρ : ℝ} (h : InSph O R c ρ n) : pdist O c n = ‖c - O‖ := by
  obtain ⟨t, ht⟩ := par_span h.2.1 (kl h).1
  have hn : 0 < ‖n‖ := norm_pos_iff.mpr h.2.1
  have e : O - c = (-t) • n := by rw [neg_smul, ← ht, neg_sub]
  unfold pdist
  rw [e, ht, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_neg, abs_of_nonneg (sq_nonneg ‖n‖), div_eq_iff hn.ne']
  ring

theorem c01_true : c01 := by
  intro O R hR
  refine ⟨fun c ρ n h => ?_, fun c₁ ρ₁ n₁ c₂ ρ₂ n₂ h₁ h₂ _ _ => ?_⟩
  · obtain ⟨hc, -⟩ := great_eq hR h
    subst hc; simp [Pl]
  · rw [pdist_eq h₁, pdist_eq h₂]
    have k1 := (kl h₁).2
    have k2 := (kl h₂).2
    refine ⟨fun he => ?_, fun hl => ?_⟩
    · subst he; exact eq_of_sq (norm_nonneg _) (norm_nonneg _) (by linarith)
    · by_contra hc
      push_neg at hc
      have := mul_self_le_mul_self (norm_nonneg _) hc
      nlinarith [h₁.1, h₂.1]

/-- theodosius-spherics-i-7 (I.7): "If there is a circle in a sphere, and from the centre of the sphere a
straight line is joined to its centre, the line joined is perpendicular to the circle." -/
def c02 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c : E) (ρ : ℝ) (n : E), InSph O R c ρ n → c ≠ O →
    ∀ X ∈ Pl c n, ∀ Y ∈ Pl c n, ⟪c - O, X - Y⟫ = 0

theorem c02_true : c02 := by
  intro O R _ c ρ n h _ X hX Y hY
  have : X - Y = (X - c) - (Y - c) := by abel
  rw [this, inner_sub_right, (kl h).1 _ hX, (kl h).1 _ hY, sub_zero]

/-- theodosius-spherics-i-8 (I.8): "If there is a circle in a sphere, and from the centre of the sphere a
perpendicular is drawn to it and produced both ways, it will fall on the poles of the circle." -/
def c03 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c : E) (ρ : ℝ) (n : E), InSph O R c ρ n →
    ∀ P : E, dist P O = R → (∃ t : ℝ, P = O + t • n) → IsPole O R c ρ n P

theorem c03_true : c03 := by
  intro O R _ c ρ n h P hP ⟨t, ht⟩
  rw [pole_iff h]
  refine ⟨hP, ?_⟩
  rw [ht, add_sub_cancel_left]; exact par_smul _ _

/-- theodosius-spherics-i-9 (I.9): "If there is a circle in a sphere, and from one of its poles a
perpendicular straight line is drawn to it, it will fall on the centre of the circle, and produced further
it will fall on the other pole of the circle." -/
def c04 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c : E) (ρ : ℝ) (n : E), InSph O R c ρ n →
    ∀ P F : E, IsPole O R c ρ n P → F ∈ Pl c n → (∃ t : ℝ, P - F = t • n) →
      F = c ∧ ∃ Q : E, Q ≠ P ∧ (∃ s : ℝ, 1 < s ∧ Q = P + s • (F - P)) ∧ IsPole O R c ρ n Q

theorem c04_true : c04 := by
  intro O R hR c ρ n h P F hP hF ⟨t, ht⟩
  have hn : 0 < ‖n‖ := norm_pos_iff.mpr h.2.1
  have hn2 : 0 < ‖n‖ ^ 2 := pow_pos hn 2
  have hP' := (pole_iff h).mp hP
  obtain ⟨p, hp⟩ := par_span h.2.1 hP'.2
  obtain ⟨a, ha⟩ := par_span h.2.1 (kl h).1
  have k2 := (kl h).2
  rw [ha, nsq] at k2
  have hPO := hP'.1
  have hp2 : p ^ 2 * ‖n‖ ^ 2 = R ^ 2 := by rw [← nsq, ← hp, ← dist_eq_norm, hPO]
  have hPe : P = O + p • n := by rw [← hp]; abel
  have hce : c = O + a • n := by rw [← ha]; abel
  -- F = c
  have hFc : F = c := by
    have e : F - c = (p - a - t) • n := by
      rw [sub_smul, sub_smul, ← ht]; rw [hPe, hce]; abel
    have hF' : ⟪F - c, n⟫ = 0 := hF
    rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq] at hF'
    have : p - a - t = 0 := (mul_eq_zero.mp hF').resolve_right hn2.ne'
    rw [this, zero_smul] at e
    exact sub_eq_zero.mp e
  refine ⟨hFc, O + (-p) • n, ?_, ?_, ?_⟩
  · intro e
    rw [hPe] at e
    have e' : (2 * p) • n = 0 := by
      have := congrArg (fun v => v - O) e
      simp only [add_sub_cancel_left] at this
      rw [mul_smul, two_smul]
      nth_rewrite 2 [← this]
      rw [neg_smul, add_neg_cancel]
    rcases smul_eq_zero.mp e' with h1 | h1
    · have : p = 0 := by linarith
      rw [this] at hp2; nlinarith
    · exact h.2.1 h1
  · have hpa : 0 < p ^ 2 - a ^ 2 := by
      have : (p ^ 2 - a ^ 2) * ‖n‖ ^ 2 = ρ ^ 2 := by nlinarith
      by_contra hc; push_neg at hc
      nlinarith [h.1, mul_nonpos_of_nonpos_of_nonneg hc hn2.le]
    have hpa' : p - a ≠ 0 := by intro e; rw [sub_eq_zero.mp e] at hpa; simp at hpa
    refine ⟨2 * p / (p - a), ?_, ?_⟩
    · have : 2 * p / (p - a) - 1 = (p ^ 2 - a ^ 2) / (p - a) ^ 2 := by
        field_simp; ring
      have : 0 < (p ^ 2 - a ^ 2) / (p - a) ^ 2 := div_pos hpa (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hpa')))
      linarith
    · rw [hFc, hPe, hce]
      have : O + a • n - (O + p • n) = (a - p) • n := by rw [sub_smul]; abel
      rw [this, smul_smul, add_assoc, ← add_smul]
      congr 2
      field_simp; ring
  · rw [pole_iff h]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left]
      apply eq_of_sq (norm_nonneg _) hR.le
      rw [nsq, neg_sq, hp2]
    · rw [add_sub_cancel_left]; exact par_smul _ _

/-- theodosius-spherics-i-10 (I.10): "If there is a circle in a sphere, the straight line drawn through its
poles is perpendicular to the circle, and will pass through its centre and that of the sphere." -/
def c05 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c : E) (ρ : ℝ) (n : E), InSph O R c ρ n →
    ∀ P Q : E, IsPole O R c ρ n P → IsPole O R c ρ n Q → P ≠ Q →
      (∀ X ∈ Pl c n, ∀ Y ∈ Pl c n, ⟪Q - P, X - Y⟫ = 0) ∧
      (∃ s : ℝ, c = P + s • (Q - P)) ∧ (∃ s : ℝ, O = P + s • (Q - P))

theorem c05_true : c05 := by
  intro O R _ c ρ n h P Q hP hQ hPQ
  obtain ⟨p, hp⟩ := par_span h.2.1 ((pole_iff h).mp hP).2
  obtain ⟨q, hq⟩ := par_span h.2.1 ((pole_iff h).mp hQ).2
  obtain ⟨a, ha⟩ := par_span h.2.1 (kl h).1
  have hPe : P = O + p • n := by rw [← hp]; abel
  have hQe : Q = O + q • n := by rw [← hq]; abel
  have hce : c = O + a • n := by rw [← ha]; abel
  have hqp : q - p ≠ 0 := by
    intro e; apply hPQ; rw [hPe, hQe, sub_eq_zero.mp e]
  have hQP : Q - P = (q - p) • n := by rw [hPe, hQe, sub_smul]; abel
  refine ⟨fun X hX Y hY => ?_, ⟨(a - p) / (q - p), ?_⟩, ⟨(-p) / (q - p), ?_⟩⟩
  · have hX' : ⟪X - c, n⟫ = 0 := hX
    have hY' : ⟪Y - c, n⟫ = 0 := hY
    rw [hQP, real_inner_smul_left, show X - Y = (X - c) - (Y - c) by abel, inner_sub_right,
      real_inner_comm, hX', real_inner_comm, hY']; ring
  · rw [hQP, smul_smul, div_mul_cancel₀ _ hqp, hce, hPe, add_assoc, ← add_smul]; congr 2; ring
  · rw [hQP, smul_smul, div_mul_cancel₀ _ hqp, hPe, add_assoc, ← add_smul]; simp

/-- theodosius-spherics-i-11 (I.11): "In a sphere the greatest circles bisect one another." -/
def c06 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c₁ : E) (ρ₁ : ℝ) (n₁ c₂ : E) (ρ₂ : ℝ) (n₂ : E),
    IsGreat O R c₁ ρ₁ n₁ → IsGreat O R c₂ ρ₂ n₂ → Circ c₁ ρ₁ n₁ ≠ Circ c₂ ρ₂ n₂ →
    Bisects c₁ ρ₁ n₁ c₂ ρ₂ n₂ ∧ Bisects c₂ ρ₂ n₂ c₁ ρ₁ n₁

theorem c06_true : c06 := by
  intro O R hR c₁ ρ₁ n₁ c₂ ρ₂ n₂ h₁ h₂ hne
  obtain ⟨e1, f1⟩ := great_eq hR h₁
  obtain ⟨e2, f2⟩ := great_eq hR h₂
  rw [e1, f1] at h₁ hne ⊢
  rw [e2, f2] at h₂ hne ⊢
  have hk : ∀ k : ℝ, n₁ ≠ k • n₂ := by
    intro k hk
    have hk0 : k ≠ 0 := by rintro rfl; exact h₁.1.2.1 (by rw [hk, zero_smul])
    exact hne (by rw [hk, circ_smul _ _ _ _ hk0])
  have hk' : ∀ k : ℝ, n₂ ≠ k • n₁ := by
    intro k hk
    have hk0 : k ≠ 0 := by rintro rfl; exact h₂.1.2.1 (by rw [hk, zero_smul])
    exact hne (by rw [hk, circ_smul _ _ _ _ hk0])
  exact ⟨bisect_gen h₂.1 (by simp) (indep_of h₁.1.2.1 hk'),
    bisect_gen h₁.1 (by simp) (indep_of h₂.1.2.1 hk)⟩

/-- theodosius-spherics-i-12 (I.12): "In a sphere the circles that bisect one another are greatest." -/
def c07 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c₁ : E) (ρ₁ : ℝ) (n₁ c₂ : E) (ρ₂ : ℝ) (n₂ : E),
    InSph O R c₁ ρ₁ n₁ → InSph O R c₂ ρ₂ n₂ → Circ c₁ ρ₁ n₁ ≠ Circ c₂ ρ₂ n₂ →
    Bisects c₁ ρ₁ n₁ c₂ ρ₂ n₂ → Bisects c₂ ρ₂ n₂ c₁ ρ₁ n₁ →
    IsGreat O R c₁ ρ₁ n₁ ∧ IsGreat O R c₂ ρ₂ n₂

theorem c07_true : c07 := by
  intro O R hR c₁ ρ₁ n₁ c₂ ρ₂ n₂ h₁ h₂ hne ⟨A, B, _, hI, hm⟩ ⟨A', B', _, hI', hm'⟩
  rw [Set.inter_comm, hI] at hI'
  have hc : c₁ = c₂ := by
    rcases Set.pair_eq_pair_iff.mp hI' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← hm', ← e1, ← e2, hm]
    · rw [← hm', ← e1, ← e2, midpoint_comm, hm]
  rw [← hc] at h₂ hne ⊢
  have k1 := kl h₁
  have k2 := kl h₂
  have hρ : ρ₁ = ρ₂ := eq_of_sq h₁.1.le h₂.1.le (by linarith [k1.2, k2.2])
  by_cases hcO : c₁ = O
  · exact ⟨(great_iff hR h₁).mpr hcO, (great_iff hR h₂).mpr hcO⟩
  · exfalso
    obtain ⟨a, ha⟩ := par_span h₁.2.1 k1.1
    obtain ⟨b, hb⟩ := par_span h₂.2.1 k2.1
    have ha0 : a ≠ 0 := by
      rintro rfl; apply hcO; rw [zero_smul] at ha; exact sub_eq_zero.mp ha
    have hb0 : b ≠ 0 := by
      rintro rfl; apply hcO; rw [zero_smul] at hb; exact sub_eq_zero.mp hb
    have hn : n₁ = (b / a) • n₂ := by
      calc n₁ = a⁻¹ • (a • n₁) := by rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
        _ = (b / a) • n₂ := by rw [← ha, hb, smul_smul]; congr 1; ring
    apply hne
    rw [hn, circ_smul _ _ _ _ (div_ne_zero hb0 ha0), hρ]

/-- theodosius-spherics-i-13 (I.13): "If in a sphere a greatest circle cuts some one of the circles in the
sphere at right angles, it bisects it and [passes] through its poles." -/
def c08 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (cG : E) (ρG : ℝ) (g c : E) (ρ : ℝ) (n : E),
    IsGreat O R cG ρG g → InSph O R c ρ n → (Circ cG ρG g ∩ Circ c ρ n).Nonempty → ⟪g, n⟫ = 0 →
    Bisects cG ρG g c ρ n ∧ ∀ P, IsPole O R c ρ n P → P ∈ Circ cG ρG g

theorem c08_true : c08 := by
  intro O R hR cG ρG g c ρ n hG h _ hgn
  obtain ⟨e1, f1⟩ := great_eq hR hG
  rw [e1, f1] at hG ⊢
  have hng : ⟪n, g⟫ = 0 := ic hgn
  exact ⟨bisect_of_perp h hG.1.2.1 hng, fun P hP => poles_on h hng hP⟩

/-- theodosius-spherics-i-14 (I.14): "If in a sphere a greatest circle bisects some one of the circles in
the sphere that is not greatest, it cuts it at right angles and [passes] through its poles." -/
def c09 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (cG : E) (ρG : ℝ) (g c : E) (ρ : ℝ) (n : E),
    IsGreat O R cG ρG g → InSph O R c ρ n → ¬ IsGreat O R c ρ n → Bisects cG ρG g c ρ n →
    ⟪g, n⟫ = 0 ∧ ∀ P, IsPole O R c ρ n P → P ∈ Circ cG ρG g

theorem c09_true : c09 := by
  intro O R hR cG ρG g c ρ n hG h hnot ⟨A, B, _, hI, hm⟩
  obtain ⟨e1, f1⟩ := great_eq hR hG
  rw [e1, f1] at hG hI ⊢
  have hA : A ∈ Circ O R g ∩ Circ c ρ n := by rw [hI]; exact Set.mem_insert _ _
  have hB : B ∈ Circ O R g ∩ Circ c ρ n := by
    rw [hI]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hcg := mid_inner hm hA.1.1 hB.1.1
  have hcO : c ≠ O := fun e => hnot ((great_iff hR h).mpr e)
  obtain ⟨a, ha⟩ := par_span h.2.1 (kl h).1
  have ha0 : a ≠ 0 := by
    rintro rfl; apply hcO; rw [zero_smul] at ha; exact sub_eq_zero.mp ha
  rw [ha, real_inner_smul_left] at hcg
  have hng : ⟪n, g⟫ = 0 := (mul_eq_zero.mp hcg).resolve_left ha0
  exact ⟨ic hng, fun P hP => poles_on h hng hP⟩

/-- theodosius-spherics-i-15 (I.15): "If in a sphere a greatest circle cuts some one of the circles in the
sphere through its poles, it both bisects it and cuts it at right angles." -/
def c10 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (cG : E) (ρG : ℝ) (g c : E) (ρ : ℝ) (n : E),
    IsGreat O R cG ρG g → InSph O R c ρ n → (Circ cG ρG g ∩ Circ c ρ n).Nonempty →
    (∀ P, IsPole O R c ρ n P → P ∈ Circ cG ρG g) →
    Bisects cG ρG g c ρ n ∧ ⟪g, n⟫ = 0

theorem c10_true : c10 := by
  intro O R hR cG ρG g c ρ n hG h _ hp
  obtain ⟨e1, f1⟩ := great_eq hR hG
  rw [e1, f1] at hG hp ⊢
  have hng := perp_of_poles hR h hp
  exact ⟨bisect_of_perp h hG.1.2.1 hng, ic hng⟩

/-- theodosius-spherics-i-16 (I.16): "If there is a greatest circle in a sphere, the [straight line] from its
pole [to its circumference] is equal to the side of the square inscribed in the greatest circle." -/
def c11 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c : E) (ρ : ℝ) (n : E), IsGreat O R c ρ n →
    ∀ P, IsPole O R c ρ n P → ∀ X ∈ Circ c ρ n, dist P X = Real.sqrt 2 * R

theorem c11_true : c11 := by
  intro O R hR c ρ n hG P hP X hX
  obtain ⟨e1, f1⟩ := great_eq hR hG
  rw [e1, f1] at hG hP hX
  have hP' := (pole_iff hG.1).mp hP
  have hOP : Par (O - P) n := by
    rw [show O - P = 0 - (P - O) by abel]; exact par_sub (par_zero n) hP'.2
  have h1 := dist_sq_of_par hOP hX
  rw [← dist_eq_norm, dist_comm O P, hP'.1] at h1
  rw [dist_comm]
  apply eq_of_sq dist_nonneg (by positivity)
  rw [h1, mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-- theodosius-spherics-i-17 (I.17): "If there is a circle in a sphere, and the [straight line] from its pole
is equal to the side of the square inscribed in the greatest circle, it too will be greatest." -/
def c12 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c : E) (ρ : ℝ) (n : E), InSph O R c ρ n →
    ∀ P, IsPole O R c ρ n P → (∀ X ∈ Circ c ρ n, dist P X = Real.sqrt 2 * R) → IsGreat O R c ρ n

theorem c12_true : c12 := by
  intro O R hR c ρ n h P hP hd
  have hn : 0 < ‖n‖ := norm_pos_iff.mpr h.2.1
  have hn2 : 0 < ‖n‖ ^ 2 := pow_pos hn 2
  have hP' := (pole_iff h).mp hP
  obtain ⟨p, hp⟩ := par_span h.2.1 hP'.2
  obtain ⟨a, ha⟩ := par_span h.2.1 (kl h).1
  have k2 := (kl h).2
  rw [ha, nsq] at k2
  have hp2 : p ^ 2 * ‖n‖ ^ 2 = R ^ 2 := by rw [← nsq, ← hp, ← dist_eq_norm, hP'.1]
  obtain ⟨u, hu, hun, -⟩ := exists_perp n n
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hX : c + (ρ / ‖u‖) • u ∈ Circ c ρ n :=
    mem_circ hun (by rw [abs_of_pos (div_pos h.1 hu'), div_mul_cancel₀ _ hu'.ne'])
  have hcP : c - P = (a - p) • n := by rw [sub_smul, ← ha, ← hp]; abel
  have h1 := dist_sq_of_par (hcP ▸ par_smul (a - p) n) hX
  rw [dist_comm, hd _ hX, hcP, nsq, mul_pow, Real.sq_sqrt (by norm_num)] at h1
  have hap : a * p * ‖n‖ ^ 2 = 0 := by nlinarith
  have hp0 : p ≠ 0 := by rintro rfl; nlinarith
  have ha0 : a = 0 := by
    rcases mul_eq_zero.mp hap with h3 | h3
    · exact (mul_eq_zero.mp h3).resolve_right hp0
    · exact absurd h3 hn2.ne'
  rw [great_iff hR h]
  rw [ha0, zero_smul] at ha
  exact sub_eq_zero.mp ha

/-- theodosius-spherics-i-18 (I.18): "To set out a straight line equal to the diameter of a given circle in
a sphere." -/
def c13 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c : E) (ρ : ℝ) (n : E), InSph O R c ρ n →
    ∀ A B Γ : E, A ∈ Circ c ρ n → B ∈ Circ c ρ n → Γ ∈ Circ c ρ n → A ≠ B → B ≠ Γ → A ≠ Γ →
    ∀ a b g : OldestOpen.Euclid.Pt, dist a b = dist A B → dist b g = dist B Γ → dist a g = dist A Γ →
      ∃ x y, OldestOpen.Euclid.Constructible {a, b, g} x ∧ OldestOpen.Euclid.Constructible {a, b, g} y ∧
        dist x y = 2 * ρ

/-- Three distinct points of a circle: the centre is `A + s • (B - A) + t • (Γ - A)` with `s, t` solving the
Gram system, so `ρ ^ 2` is determined by the three mutual distances. -/
private lemma c13_gram {c n A B Γ : E} {ρ : ℝ} (hn : n ≠ 0)
    (hA : A ∈ Circ c ρ n) (hB : B ∈ Circ c ρ n) (hΓ : Γ ∈ Circ c ρ n)
    (hAB : A ≠ B) (hBΓ : B ≠ Γ) (hAΓ : A ≠ Γ) :
    ∃ s t : ℝ, s * ‖B - A‖ ^ 2 + t * ⟪B - A, Γ - A⟫ = ‖B - A‖ ^ 2 / 2 ∧
      s * ⟪B - A, Γ - A⟫ + t * ‖Γ - A‖ ^ 2 = ‖Γ - A‖ ^ 2 / 2 ∧
      ρ ^ 2 = s * ‖B - A‖ ^ 2 / 2 + t * ‖Γ - A‖ ^ 2 / 2 ∧
      ‖B - A‖ ^ 2 * ‖Γ - A‖ ^ 2 - ⟪B - A, Γ - A⟫ ^ 2 ≠ 0 := by
  have hw : ‖c - A‖ = ρ := by rw [norm_sub_rev, ← dist_eq_norm]; exact hA.2
  have hwu : ⟪B - A, c - A⟫ = ‖B - A‖ ^ 2 / 2 := by
    have h1 : ‖(B - A) - (c - A)‖ = ρ := by
      rw [show (B - A) - (c - A) = B - c by abel, ← dist_eq_norm]; exact hB.2
    have := norm_sub_sq_real (B - A) (c - A)
    rw [h1, hw] at this; linarith
  have hwv : ⟪Γ - A, c - A⟫ = ‖Γ - A‖ ^ 2 / 2 := by
    have h1 : ‖(Γ - A) - (c - A)‖ = ρ := by
      rw [show (Γ - A) - (c - A) = Γ - c by abel, ← dist_eq_norm]; exact hΓ.2
    have := norm_sub_sq_real (Γ - A) (c - A)
    rw [h1, hw] at this; linarith
  have hU0 : ‖B - A‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm))
  have hD : ‖B - A‖ ^ 2 * ‖Γ - A‖ ^ 2 - ⟪B - A, Γ - A⟫ ^ 2 ≠ 0 := by
    intro hD
    have h0 : ‖(‖B - A‖ ^ 2) • (Γ - A) - ⟪B - A, Γ - A⟫ • (B - A)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
        real_inner_smul_right]
      rw [real_inner_comm (B - A) (Γ - A)]
      linear_combination ‖B - A‖ ^ 2 * hD
    have h1 : (‖B - A‖ ^ 2) • (Γ - A) = ⟪B - A, Γ - A⟫ • (B - A) :=
      sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0))
    have hv : Γ - A = (⟪B - A, Γ - A⟫ / ‖B - A‖ ^ 2) • (B - A) := by
      rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hU0, one_smul]
    obtain ⟨k, hk⟩ : ∃ k : ℝ, Γ - A = k • (B - A) := ⟨_, hv⟩
    have e1 : ⟪Γ - A, c - A⟫ = k * (‖B - A‖ ^ 2 / 2) := by rw [hk, real_inner_smul_left, hwu]
    have e2 : ‖Γ - A‖ ^ 2 = k ^ 2 * ‖B - A‖ ^ 2 := by
      rw [hk, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h3 : k * (k - 1) * ‖B - A‖ ^ 2 = 0 := by linear_combination -e2 + 2 * e1 - 2 * hwv
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hU0) with h | h
    · apply hAΓ; rw [h, zero_smul, sub_eq_zero] at hk; exact hk.symm
    · apply hBΓ; rw [show k = 1 by linarith, one_smul, sub_left_inj] at hk; exact hk.symm
  obtain ⟨s, t, hs1, hs2⟩ : ∃ s t : ℝ, s * ‖B - A‖ ^ 2 + t * ⟪B - A, Γ - A⟫ = ‖B - A‖ ^ 2 / 2 ∧
      s * ⟪B - A, Γ - A⟫ + t * ‖Γ - A‖ ^ 2 = ‖Γ - A‖ ^ 2 / 2 := by
    generalize ‖B - A‖ ^ 2 = U at hD ⊢
    generalize ‖Γ - A‖ ^ 2 = V at hD ⊢
    generalize ⟪B - A, Γ - A⟫ = G at hD ⊢
    have hD' : 2 * (U * V - G ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hD
    refine ⟨V * (U - G) / (2 * (U * V - G ^ 2)), U * (V - G) / (2 * (U * V - G ^ 2)), ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD'] <;> ring
  have hun : ⟪B - A, n⟫ = 0 := by
    rw [show B - A = (B - c) - (A - c) by abel, inner_sub_left, hB.1, hA.1, sub_zero]
  have hvn : ⟪Γ - A, n⟫ = 0 := by
    rw [show Γ - A = (Γ - c) - (A - c) by abel, inner_sub_left, hΓ.1, hA.1, sub_zero]
  have hwn : ⟪c - A, n⟫ = 0 := by
    rw [show c - A = -(A - c) by abel, inner_neg_left, hA.1, neg_zero]
  have hind : ∀ x y : ℝ, x • (B - A) + y • (Γ - A) = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have i1 := congrArg (fun z => ⟪B - A, z⟫) hxy
    have i2 := congrArg (fun z => ⟪Γ - A, z⟫) hxy
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at i1 i2
    rw [real_inner_comm (B - A) (Γ - A)] at i2
    have hx : x * (‖B - A‖ ^ 2 * ‖Γ - A‖ ^ 2 - ⟪B - A, Γ - A⟫ ^ 2) = 0 := by
      linear_combination ‖Γ - A‖ ^ 2 * i1 - ⟪B - A, Γ - A⟫ * i2
    have hy : y * (‖B - A‖ ^ 2 * ‖Γ - A‖ ^ 2 - ⟪B - A, Γ - A⟫ ^ 2) = 0 := by
      linear_combination ‖B - A‖ ^ 2 * i2 - ⟪B - A, Γ - A⟫ * i1
    exact ⟨(mul_eq_zero.mp hx).resolve_right hD, (mul_eq_zero.mp hy).resolve_right hD⟩
  have hva : ⟪c - A - (s • (B - A) + t • (Γ - A)), B - A⟫ = 0 := by
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm (B - A) (c - A), real_inner_comm (B - A) (Γ - A), hwu]
    linarith
  have hvb : ⟪c - A - (s • (B - A) + t • (Γ - A)), Γ - A⟫ = 0 := by
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm (Γ - A) (c - A), hwv]
    linarith
  obtain ⟨k, hk⟩ := perp2 hind hva hvb (ic hun) (ic hvn) hn
  have hdn : ⟪c - A - (s • (B - A) + t • (Γ - A)), n⟫ = 0 := by
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hwn, hun, hvn]; ring
  rw [hk, real_inner_smul_left, real_inner_self_eq_norm_sq] at hdn
  have hk0 : k = 0 := (mul_eq_zero.mp hdn).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  rw [hk0, zero_smul, sub_eq_zero] at hk
  refine ⟨s, t, hs1, hs2, ?_, hD⟩
  have hcc : ⟪c - A, s • (B - A) + t • (Γ - A)⟫ = s * ‖B - A‖ ^ 2 / 2 + t * ‖Γ - A‖ ^ 2 / 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (B - A) (c - A),
      real_inner_comm (Γ - A) (c - A), hwu, hwv]; ring
  rw [← hk, real_inner_self_eq_norm_sq, hw] at hcc
  exact hcc

section c13plane
open OldestOpen.Euclid (Constructible)
open OldestOpen.Euclid.BookI.Prop43to46Aux (C_apex C_inter C_reflect det2 dist_sq2 apex sqrt3_sq)

theorem c13_true : c13 := by
  intro O R _ c ρ n h A B Γ hA hB hΓ hAB hBΓ hAΓ a b g d1 d2 d3
  obtain ⟨s, t, hs1, hs2, hρ, hD⟩ := c13_gram h.2.1 hA hB hΓ hAB hBΓ hAΓ
  have hUc : ‖B - A‖ ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    rw [← dist_eq_norm, dist_comm, ← d1, dist_sq2]
  have hVc : ‖Γ - A‖ ^ 2 = (a 0 - g 0) ^ 2 + (a 1 - g 1) ^ 2 := by
    rw [← dist_eq_norm, dist_comm, ← d3, dist_sq2]
  have hWc : ‖Γ - B‖ ^ 2 = (b 0 - g 0) ^ 2 + (b 1 - g 1) ^ 2 := by
    rw [← dist_eq_norm, dist_comm, ← d2, dist_sq2]
  have hGc : ⟪B - A, Γ - A⟫ = (a 0 - b 0) * (a 0 - g 0) + (a 1 - b 1) * (a 1 - g 1) := by
    have := norm_sub_sq_real (Γ - A) (B - A)
    rw [show Γ - A - (B - A) = Γ - B by abel, hWc, hVc, hUc, real_inner_comm (B - A) (Γ - A)] at this
    linear_combination (1 / 2 : ℝ) * this
  rw [hUc, hGc] at hs1
  rw [hGc, hVc] at hs2
  rw [hUc, hVc] at hρ
  rw [hUc, hVc, hGc] at hD
  have hab : a ≠ b := by
    intro e; apply hAB; rw [e, dist_self] at d1; exact dist_eq_zero.mp d1.symm
  have hag : a ≠ g := by
    intro e; apply hAΓ; rw [e, dist_self] at d3; exact dist_eq_zero.mp d3.symm
  have Ca : Constructible {a, b, g} a := .base (by simp)
  have Cb : Constructible {a, b, g} b := .base (by simp)
  have Cg : Constructible {a, b, g} g := .base (by simp)
  have h3 : (-(Real.sqrt 3 / 2)) ^ 2 = 3 / 4 := by rw [neg_sq, sqrt3_sq]
  have ho : Constructible {a, b, g} (a + s • (b - a) + t • (g - a)) := by
    refine C_inter (C_apex Ca Cb hab sqrt3_sq) (C_apex Ca Cb hab h3) (C_apex Ca Cg hag sqrt3_sq)
      (C_apex Ca Cg hag h3) ?_ ?_ ?_
    · have hdet : det2 (apex a b (-(Real.sqrt 3 / 2)) - apex a b (Real.sqrt 3 / 2))
          (apex a g (-(Real.sqrt 3 / 2)) - apex a g (Real.sqrt 3 / 2)) =
          3 * ((b 0 - a 0) * (g 1 - a 1) - (b 1 - a 1) * (g 0 - a 0)) := by
        have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        simp [apex, det2]
        linear_combination ((b 0 - a 0) * (g 1 - a 1) - (b 1 - a 1) * (g 0 - a 0)) * s3
      rw [hdet]; intro h0; apply hD
      linear_combination (((b 0 - a 0) * (g 1 - a 1) - (b 1 - a 1) * (g 0 - a 0)) / 3) * h0
    · have e : det2 (apex a b (-(Real.sqrt 3 / 2)) - apex a b (Real.sqrt 3 / 2))
          (a + s • (b - a) + t • (g - a) - apex a b (Real.sqrt 3 / 2)) =
          (2 * (Real.sqrt 3 / 2)) * (s * ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) +
            t * ((a 0 - b 0) * (a 0 - g 0) + (a 1 - b 1) * (a 1 - g 1)) -
            ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) / 2) := by
        simp [apex, det2]; ring
      rw [e]; linear_combination (2 * (Real.sqrt 3 / 2)) * hs1
    · have e : det2 (apex a g (-(Real.sqrt 3 / 2)) - apex a g (Real.sqrt 3 / 2))
          (a + s • (b - a) + t • (g - a) - apex a g (Real.sqrt 3 / 2)) =
          (2 * (Real.sqrt 3 / 2)) * (s * ((a 0 - b 0) * (a 0 - g 0) + (a 1 - b 1) * (a 1 - g 1)) +
            t * ((a 0 - g 0) ^ 2 + (a 1 - g 1) ^ 2) - ((a 0 - g 0) ^ 2 + (a 1 - g 1) ^ 2) / 2) := by
        simp [apex, det2]; ring
      rw [e]; linear_combination (2 * (Real.sqrt 3 / 2)) * hs2
  refine ⟨a, (a + s • (b - a) + t • (g - a)) + ((a + s • (b - a) + t • (g - a)) - a), Ca,
    C_reflect Ca ho, ?_⟩
  have hsq : dist a ((a + s • (b - a) + t • (g - a)) + ((a + s • (b - a) + t • (g - a)) - a)) ^ 2 =
      (2 * ρ) ^ 2 := by
    have e : dist a ((a + s • (b - a) + t • (g - a)) + ((a + s • (b - a) + t • (g - a)) - a)) ^ 2 =
        4 * (s * (s * ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) +
          t * ((a 0 - b 0) * (a 0 - g 0) + (a 1 - b 1) * (a 1 - g 1))) +
          t * (s * ((a 0 - b 0) * (a 0 - g 0) + (a 1 - b 1) * (a 1 - g 1)) +
          t * ((a 0 - g 0) ^ 2 + (a 1 - g 1) ^ 2))) := by
      rw [dist_sq2]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]; linear_combination (4 * s) * hs1 + (4 * t) * hs2 - 4 * hρ
  exact (sq_eq_sq₀ dist_nonneg (by linarith [h.1])).mp hsq

end c13plane

/-- theodosius-spherics-i-19 (I.19): "To set out a straight line equal to the diameter of a given sphere."
(As in the proof: `A`, `B` on the surface, `r` the radius of the circle with pole `A` through `B`; a plane
triangle `efg` with `ef = eg = AB`, `fg = 2r` is given; the diameter is constructed from it.) -/
def c14 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ A B : E, dist A O = R → dist B O = R → A ≠ B → B ≠ (2 : ℝ) • O - A →
    ∀ r : ℝ, (∃ c ∈ affineSpan ℝ {x : E | dist x O = R ∧ dist A x = dist A B},
      ∀ x ∈ {x : E | dist x O = R ∧ dist A x = dist A B}, dist x c = r) →
    ∀ e f g : OldestOpen.Euclid.Pt, dist e f = dist A B → dist e g = dist A B → dist f g = 2 * r →
      ∃ x y, OldestOpen.Euclid.Constructible {e, f, g} x ∧ OldestOpen.Euclid.Constructible {e, f, g} y ∧
        dist x y = 2 * R

/-- theodosius-spherics-i-20 (I.20): "Through two given points which are on a spherical surface, to draw a
greatest circle." -/
def c15 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ A B : E, dist A O = R → dist B O = R → A ≠ B →
    ∃ (c : E) (ρ : ℝ) (n : E), IsGreat O R c ρ n ∧ A ∈ Circ c ρ n ∧ B ∈ Circ c ρ n

theorem c15_true : c15 := by
  intro O R hR A B hA hB _
  obtain ⟨n, hn, h1, h2⟩ := exists_perp (A - O) (B - O)
  exact ⟨O, R, n, great_of hR hn, ⟨ic h1, hA⟩, ⟨ic h2, hB⟩⟩

/-- theodosius-spherics-i-20-diam (I.20, in the proof): "If A, B are [the ends of] a diameter of the
sphere, it is clear that infinitely many greatest circles will be drawn through the points A, B." -/
def c16 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ A B : E, dist A O = R → midpoint ℝ A B = O →
    {S : Set E | ∃ (c : E) (ρ : ℝ) (n : E), IsGreat O R c ρ n ∧ S = Circ c ρ n ∧ A ∈ S ∧ B ∈ S}.Infinite

theorem c16_true : c16 := by
  intro O R hR A B hA hm
  have hm' : O - A = (⅟2 : ℝ) • (B - A) := by rw [← hm]; exact midpoint_vsub_left A B
  have hBA : B - A = (2 : ℝ) • (O - A) := by rw [hm', smul_smul, mul_invOf_self, one_smul]
  have hBO : B - O = -(A - O) := by
    rw [show B - O = (B - A) - (O - A) by abel, hBA, two_smul]; abel
  obtain ⟨u, hu, hua, -⟩ := exists_perp (A - O) (A - O)
  obtain ⟨v, hv, hva, hvu⟩ := exists_perp (A - O) u
  have huv : ⟪u, v⟫ = 0 := ic hvu
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hN : ∀ t : ℝ, u + t • v ≠ 0 := by
    intro t e
    have := congrArg (fun w => ⟪w, u⟫) e
    simp only [inner_add_left, real_inner_smul_left, hvu, mul_zero, add_zero, inner_zero_left,
      real_inner_self_eq_norm_sq] at this
    exact hu2 this
  have hWN : ∀ t t' : ℝ, ⟪(t * ‖v‖ ^ 2) • u - ‖u‖ ^ 2 • v, u + t' • v⟫
      = ‖u‖ ^ 2 * ‖v‖ ^ 2 * (t - t') := by
    intro t t'
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hvu, huv]
    ring
  have hW : ∀ t : ℝ, (t * ‖v‖ ^ 2) • u - ‖u‖ ^ 2 • v ≠ 0 := by
    intro t e
    have := congrArg (fun w => ⟪w, v⟫) e
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, huv,
      inner_zero_left, mul_zero, zero_sub, neg_eq_zero] at this
    exact mul_ne_zero hu2 hv2 this
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ => Circ O R (u + t • v)) ?_ ?_
  · intro t t' e
    simp only at e
    have hpos : 0 < ‖(t * ‖v‖ ^ 2) • u - ‖u‖ ^ 2 • v‖ := norm_pos_iff.mpr (hW t)
    have hY : O + (R / ‖(t * ‖v‖ ^ 2) • u - ‖u‖ ^ 2 • v‖) • ((t * ‖v‖ ^ 2) • u - ‖u‖ ^ 2 • v)
        ∈ Circ O R (u + t • v) :=
      mem_circ (by rw [hWN, sub_self, mul_zero])
        (by rw [abs_of_pos (div_pos hR hpos), div_mul_cancel₀ _ hpos.ne'])
    rw [e] at hY
    have h1 := hY.1
    rw [add_sub_cancel_left, real_inner_smul_left, hWN] at h1
    have h2 : t - t' = 0 := by
      rcases mul_eq_zero.mp h1 with h3 | h3
      · exact absurd h3 (div_pos hR hpos).ne'
      · exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hu2 hv2)
    linarith
  · intro t
    simp only [Set.mem_setOf_eq]
    refine ⟨O, R, u + t • v, great_of hR (hN t), rfl, ⟨?_, hA⟩, ⟨?_, ?_⟩⟩
    · rw [inner_add_right, real_inner_smul_right, ic hua, ic hva]; ring
    · rw [hBO, inner_neg_left, inner_add_right, real_inner_smul_right, ic hua, ic hva]; ring
    · rw [dist_eq_norm, hBO, norm_neg, ← dist_eq_norm, hA]

/-- theodosius-spherics-i-21 (I.21): "To find the pole of a given circle in a sphere." -/
def c17 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c : E) (ρ : ℝ) (n : E), InSph O R c ρ n → ∃ P : E, IsPole O R c ρ n P

theorem c17_true : c17 := fun _ _ hR _ _ _ h => ⟨_, pole_mk hR h⟩

/-- theodosius-spherics-i-22 (I.22): "If in a sphere a straight line through the centre bisects some
straight line not through the centre, it will also cut it at right angles; and if it cuts it at right
angles, it will also bisect it." -/
def c18 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ A B D Δ : E, dist A O = R → dist B O = R → A ≠ B →
    O ∉ line[ℝ, A, B] → D ≠ Δ → O ∈ line[ℝ, D, Δ] →
    (midpoint ℝ A B ∈ line[ℝ, D, Δ] → ⟪Δ - D, B - A⟫ = 0) ∧
    (∀ X, X ∈ line[ℝ, D, Δ] → X ∈ segment ℝ A B → ⟪Δ - D, B - A⟫ = 0 → X = midpoint ℝ A B)

private lemma c18_line (P Q X : E) : X ∈ line[ℝ, P, Q] ↔ ∃ s : ℝ, X = P + s • (Q - P) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s, by rw [← hs]; abel⟩
  · rintro ⟨s, hs⟩; exact ⟨s, by rw [hs]; abel⟩

theorem c18_true : c18 := by
  intro O R _ A B D Δ hA hB hAB hO _ hOl
  have hm : midpoint ℝ A B - A = (⅟2 : ℝ) • (B - A) := midpoint_vsub_left A B
  have hmid : midpoint ℝ A B = A + (⅟2 : ℝ) • (B - A) := sub_eq_iff_eq_add'.mp hm
  have nA : ‖A - O‖ = R := by rw [← dist_eq_norm]; exact hA
  have nB : ‖B - O‖ = R := by rw [← dist_eq_norm]; exact hB
  have key : 2 * ⟪A - O, B - A⟫ + ‖B - A‖ ^ 2 = 0 := by
    have h2 := norm_add_sq_real (A - O) (B - A)
    rw [show A - O + (B - A) = B - O by abel, nB, nA] at h2; linarith
  obtain ⟨a, ha⟩ := (c18_line D Δ O).1 hOl
  constructor
  · intro hml
    obtain ⟨b, hb⟩ := (c18_line D Δ _).1 hml
    have hne : b - a ≠ 0 := by
      intro h0
      apply hO
      have : midpoint ℝ A B = O := by rw [hb, ha, show b = a by linarith]
      rw [← this]; exact (c18_line A B _).2 ⟨⅟2, hmid⟩
    have e1 : midpoint ℝ A B - O = (A - O) + (⅟2 : ℝ) • (B - A) := by rw [hmid]; abel
    have e2 : midpoint ℝ A B - O = (b - a) • (Δ - D) := by rw [hb, ha, sub_smul]; abel
    have h3 : ⟪midpoint ℝ A B - O, B - A⟫ = 0 := by
      rw [e1, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, invOf_eq_inv]
      linarith
    rw [e2, real_inner_smul_left] at h3
    exact (mul_eq_zero.mp h3).resolve_left hne
  · intro X hXl hXs hperp
    obtain ⟨b, hb⟩ := (c18_line D Δ X).1 hXl
    rw [segment_eq_image_lineMap] at hXs
    obtain ⟨s, -, hs⟩ := hXs
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hs
    have h3 : ⟪X - O, B - A⟫ = 0 := by
      rw [show X - O = (b - a) • (Δ - D) by rw [hb, ha, sub_smul]; abel, real_inner_smul_left, hperp,
        mul_zero]
    rw [show X - O = (A - O) + s • (B - A) by rw [← hs]; abel, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h3
    have hBA : ‖B - A‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hAB)))
    have hs2 : s = ⅟2 := by
      rw [invOf_eq_inv]
      have h4 : (2 * s - 1) * ‖B - A‖ ^ 2 = 0 := by linear_combination 2 * h3 - key
      have := (mul_eq_zero.mp h4).resolve_right hBA
      linarith
    rw [← hs, hmid, hs2]; abel

/-- theodosius-spherics-i-23 (I.23): "If there is a circle in a sphere, and from the centre of the sphere a
straight line is joined to the centre of the circle, the line joined will be perpendicular to the
circle." -/
def c19 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c : E) (ρ : ℝ) (n : E), InSph O R c ρ n → c ≠ O →
    ∀ X ∈ Pl c n, ∀ Y ∈ Pl c n, ⟪c - O, X - Y⟫ = 0

theorem c19_true : c19 := c02_true

/-- theodosius-spherics-ii-1 (II.1): "In a sphere parallel circles are about the same poles." -/
def c20 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c₁ : E) (ρ₁ : ℝ) (n₁ c₂ : E) (ρ₂ : ℝ) (n₂ : E),
    InSph O R c₁ ρ₁ n₁ → InSph O R c₂ ρ₂ n₂ → Pl c₁ n₁ ∩ Pl c₂ n₂ = ∅ →
    ∀ P : E, IsPole O R c₁ ρ₁ n₁ P ↔ IsPole O R c₂ ρ₂ n₂ P

theorem c20_true : c20 := by
  intro O R _ c₁ ρ₁ n₁ c₂ ρ₂ n₂ h₁ h₂ hpl P
  obtain ⟨k, hk⟩ := par_planes h₂.2.1 hpl
  have hk0 : k ≠ 0 := by rintro rfl; exact h₁.2.1 (by rw [hk, zero_smul])
  rw [pole_iff h₁, pole_iff h₂, hk, par_smul_iff hk0]

/-- theodosius-spherics-ii-2 (II.2): "Circles in a sphere which are about the same poles are parallel." -/
def c21 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c₁ : E) (ρ₁ : ℝ) (n₁ c₂ : E) (ρ₂ : ℝ) (n₂ : E),
    InSph O R c₁ ρ₁ n₁ → InSph O R c₂ ρ₂ n₂ → Circ c₁ ρ₁ n₁ ≠ Circ c₂ ρ₂ n₂ →
    (∀ P : E, IsPole O R c₁ ρ₁ n₁ P ↔ IsPole O R c₂ ρ₂ n₂ P) → Pl c₁ n₁ ∩ Pl c₂ n₂ = ∅

theorem c21_true : c21 := by
  intro O R hR c₁ ρ₁ n₁ c₂ ρ₂ n₂ h₁ h₂ hne hp
  have hP := (hp _).mp (pole_mk hR h₁)
  rw [pole_iff h₂, add_sub_cancel_left] at hP
  have hn1 : 0 < ‖n₁‖ := norm_pos_iff.mpr h₁.2.1
  obtain ⟨k, hk⟩ := par_span h₂.2.1 hP.2
  have hR0 := hR.ne'
  have hn0 := hn1.ne'
  have hn₁ : n₁ = (‖n₁‖ / R * k) • n₂ := by
    rw [mul_smul, ← hk, smul_smul, show ‖n₁‖ / R * (R / ‖n₁‖) = 1 by field_simp, one_smul]
  obtain ⟨k', hk', hk0⟩ : ∃ k' : ℝ, n₁ = k' • n₂ ∧ k' ≠ 0 :=
    ⟨_, hn₁, fun e => h₁.2.1 (by rw [hn₁, e, zero_smul])⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro X ⟨hX1, hX2⟩
  exact hne (circ_eq_of_plane h₁ h₂ (same_plane hk' hk0 hX1 hX2))

/-- theodosius-spherics-ii-3 (II.3): "If in a sphere two circles cut the circumference of some greatest
circle at the same point, having their poles on it, the circles will touch one another." -/
def c22 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (cG : E) (ρG : ℝ) (g c₁ : E) (ρ₁ : ℝ) (n₁ c₂ : E) (ρ₂ : ℝ) (n₂ X : E),
    IsGreat O R cG ρG g → InSph O R c₁ ρ₁ n₁ → InSph O R c₂ ρ₂ n₂ → Circ c₁ ρ₁ n₁ ≠ Circ c₂ ρ₂ n₂ →
    X ∈ Circ cG ρG g → X ∈ Circ c₁ ρ₁ n₁ → X ∈ Circ c₂ ρ₂ n₂ →
    (∀ P, IsPole O R c₁ ρ₁ n₁ P → P ∈ Circ cG ρG g) → (∀ P, IsPole O R c₂ ρ₂ n₂ P → P ∈ Circ cG ρG g) →
    Touch c₁ ρ₁ n₁ c₂ ρ₂ n₂

theorem c22_true : c22 := by
  intro O R hR cG ρG g c₁ ρ₁ n₁ c₂ ρ₂ n₂ X hG h₁ h₂ hne hXG hX1 hX2 hp1 hp2
  obtain ⟨e1, f1⟩ := great_eq hR hG
  rw [e1, f1] at hG hXG hp1 hp2
  have hg := hG.1.2.1
  have hg1 := perp_of_poles hR h₁ hp1
  have hg2 := perp_of_poles hR h₂ hp2
  have hXg : ⟪X - O, g⟫ = 0 := hXG.1
  refine ⟨X, ?_⟩
  ext Y
  constructor
  · rintro ⟨hY1, hY2⟩
    have hY1' : ⟪Y - X, n₁⟫ = 0 := by
      rw [show Y - X = (Y - c₁) - (X - c₁) by abel, inner_sub_left, hY1.1, hX1.1, sub_zero]
    have hY2' : ⟪Y - X, n₂⟫ = 0 := by
      rw [show Y - X = (Y - c₂) - (X - c₂) by abel, inner_sub_left, hY2.1, hX2.1, sub_zero]
    by_cases hk : ∃ k : ℝ, n₁ = k • n₂
    · exfalso
      obtain ⟨k, hk⟩ := hk
      have hk0 : k ≠ 0 := by rintro rfl; exact h₁.2.1 (by rw [hk, zero_smul])
      exact hne (circ_eq_of_plane h₁ h₂ (same_plane hk hk0 hX1.1 hX2.1))
    · push_neg at hk
      obtain ⟨t, ht⟩ := perp2 (indep_of h₂.2.1 hk) hY1' hY2' (ic hg1) (ic hg2) hg
      have hYO : dist Y O = R := h₁.2.2 hY1
      have hXO : dist X O = R := h₁.2.2 hX1
      have h3 := norm_add_sq_real (X - O) (t • g)
      rw [show X - O + t • g = Y - O by rw [← ht]; abel, ← dist_eq_norm, ← dist_eq_norm, hYO, hXO,
        real_inner_smul_right, hXg, nsq] at h3
      have h4 : t ^ 2 * ‖g‖ ^ 2 = 0 := by linarith
      have hg2' : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
      have ht0 : t = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((mul_eq_zero.mp h4).resolve_right hg2')
      rw [ht0, zero_smul, sub_eq_zero] at ht
      exact ht
  · intro hY
    rw [Set.mem_singleton_iff] at hY
    rw [hY]; exact ⟨hX1, hX2⟩

/-- theodosius-spherics-ii-4 (II.4): "If in a sphere two circles touch one another, the greatest circle
drawn through their poles will also pass through their point of contact." -/
def c23 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c₁ : E) (ρ₁ : ℝ) (n₁ c₂ : E) (ρ₂ : ℝ) (n₂ X cG : E) (ρG : ℝ) (g : E),
    InSph O R c₁ ρ₁ n₁ → InSph O R c₂ ρ₂ n₂ → Circ c₁ ρ₁ n₁ ∩ Circ c₂ ρ₂ n₂ = {X} →
    IsGreat O R cG ρG g → (∀ P, IsPole O R c₁ ρ₁ n₁ P → P ∈ Circ cG ρG g) →
    (∀ P, IsPole O R c₂ ρ₂ n₂ P → P ∈ Circ cG ρG g) → X ∈ Circ cG ρG g

theorem c23_true : c23 := by
  intro O R hR c₁ ρ₁ n₁ c₂ ρ₂ n₂ X cG ρG g h₁ h₂ hI hG hp1 hp2
  obtain ⟨e1, f1⟩ := great_eq hR hG
  rw [e1, f1] at hG hp1 hp2 ⊢
  have hg := hG.1.2.1
  have hg1 := perp_of_poles hR h₁ hp1
  have hg2 := perp_of_poles hR h₂ hp2
  have hX : X ∈ Circ c₁ ρ₁ n₁ ∩ Circ c₂ ρ₂ n₂ := by rw [hI]; exact Set.mem_singleton X
  have hσ : X - (2 * ⟪X - O, g⟫ / ‖g‖ ^ 2) • g ∈ Circ c₁ ρ₁ n₁ ∩ Circ c₂ ρ₂ n₂ :=
    ⟨refl_mem h₁ hg1 hg hX.1, refl_mem h₂ hg2 hg hX.2⟩
  rw [hI, Set.mem_singleton_iff, sub_eq_self, smul_eq_zero] at hσ
  have hg2' : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  rcases hσ with h3 | h3
  · refine ⟨?_, h₁.2.2 hX.1⟩
    rcases div_eq_zero_iff.mp h3 with h4 | h4
    · linarith
    · exact absurd h4 hg2'
  · exact absurd h3 hg

/-- theodosius-spherics-ii-5 (II.5): "If in a sphere two circles touch one another, the greatest circle drawn
through the poles of one and the point of contact will also pass through the poles of the other." -/
def c24 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (c₁ : E) (ρ₁ : ℝ) (n₁ c₂ : E) (ρ₂ : ℝ) (n₂ X cG : E) (ρG : ℝ) (g : E),
    InSph O R c₁ ρ₁ n₁ → InSph O R c₂ ρ₂ n₂ → Circ c₁ ρ₁ n₁ ∩ Circ c₂ ρ₂ n₂ = {X} →
    IsGreat O R cG ρG g → (∀ P, IsPole O R c₁ ρ₁ n₁ P → P ∈ Circ cG ρG g) → X ∈ Circ cG ρG g →
    ∀ P, IsPole O R c₂ ρ₂ n₂ P → P ∈ Circ cG ρG g

theorem c24_true : c24 := by
  intro O R hR c₁ ρ₁ n₁ c₂ ρ₂ n₂ X cG ρG g h₁ h₂ hI hG hp1 hXG P hP
  obtain ⟨e1, f1⟩ := great_eq hR hG
  rw [e1, f1] at hG hp1 hXG ⊢
  have hg := hG.1.2.1
  have hg1 := perp_of_poles hR h₁ hp1
  have hXg : ⟪X - O, g⟫ = 0 := hXG.1
  have hX : X ∈ Circ c₁ ρ₁ n₁ ∩ Circ c₂ ρ₂ n₂ := by rw [hI]; exact Set.mem_singleton X
  obtain ⟨d, hd, hd1, hd2⟩ := exists_perp n₁ n₂
  have hd' : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = -2 * ⟪X - O, d⟫ / ‖d‖ ^ 2 := ⟨_, rfl⟩
  have hY : X + t • d ∈ Circ c₁ ρ₁ n₁ ∩ Circ c₂ ρ₂ n₂ := by
    have hYO : dist (X + t • d) O = R := by
      rw [dist_eq_norm]
      apply eq_of_sq (norm_nonneg _) hR.le
      rw [show X + t • d - O = (X - O) + t • d by abel, norm_add_sq_real, real_inner_smul_right, nsq,
        ← dist_eq_norm, h₁.2.2 hX.1, ht]
      field_simp
      ring
    refine ⟨mem_circ_of h₁ ?_ hYO, mem_circ_of h₂ ?_ hYO⟩
    · rw [show X + t • d - c₁ = (X - c₁) + t • d by abel, inner_add_left, hX.1.1, real_inner_smul_left,
        hd1, mul_zero, add_zero]
    · rw [show X + t • d - c₂ = (X - c₂) + t • d by abel, inner_add_left, hX.2.1, real_inner_smul_left,
        hd2, mul_zero, add_zero]
  rw [hI, Set.mem_singleton_iff] at hY
  have h5 := congrArg (fun v => v - X) hY
  simp only [add_sub_cancel_left, sub_self] at h5
  have hXd : ⟪X - O, d⟫ = 0 := by
    rcases smul_eq_zero.mp h5 with h6 | h6
    · rw [ht] at h6
      rcases div_eq_zero_iff.mp h6 with h7 | h7
      · linarith
      · exact absurd h7 hd'
    · exact absurd h6 hd
  have hind : ∀ s t : ℝ, s • n₁ + t • (X - O) = 0 → s = 0 ∧ t = 0 := by
    intro s t hst
    by_cases ht0 : t = 0
    · subst ht0
      simp only [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right h₁.2.1, rfl⟩
    · exfalso
      obtain ⟨a, ha⟩ := par_span h₁.2.1 (kl h₁).1
      have h7 : t • (X - O) = -(s • n₁) := eq_neg_of_add_eq_zero_right hst
      have hXO : X - O = (-s / t) • n₁ := by
        calc X - O = t⁻¹ • (t • (X - O)) := by rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
          _ = (-s / t) • n₁ := by rw [h7, smul_neg, smul_smul, ← neg_smul]; congr 1; ring
      have hXc : X - c₁ = (-s / t - a) • n₁ := by
        rw [sub_smul, ← hXO, ← ha]; abel
      have h8 := hX.1.1
      rw [hXc, real_inner_smul_left, real_inner_self_eq_norm_sq] at h8
      have h9 : -s / t - a = 0 :=
        (mul_eq_zero.mp h8).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr h₁.2.1))
      rw [h9, zero_smul] at hXc
      have h10 := hX.1.2
      rw [dist_eq_norm, hXc, norm_zero] at h10
      linarith [h₁.1]
  obtain ⟨l, hl⟩ := perp2 hind hd1 (ic hXd) (ic hg1) (ic hXg) hg
  have hl0 : l ≠ 0 := by rintro rfl; rw [zero_smul] at hl; exact hd hl
  rw [hl, real_inner_smul_left] at hd2
  exact poles_on h₂ (ic ((mul_eq_zero.mp hd2).resolve_left hl0)) hP

/-- theodosius-spherics-ii-6 (II.6): "If in a sphere a greatest circle touches some one of the circles in
the sphere, it will also touch another equal and parallel to it." -/
def c25 : Prop :=
  ∀ (O : E) (R : ℝ), 0 < R → ∀ (cG : E) (ρG : ℝ) (g c : E) (ρ : ℝ) (n : E),
    IsGreat O R cG ρG g → InSph O R c ρ n → Touch cG ρG g c ρ n →
    ∃ (c' : E) (ρ' : ℝ) (n' : E), InSph O R c' ρ' n' ∧ ρ' = ρ ∧ Pl c n ∩ Pl c' n' = ∅ ∧
      Touch cG ρG g c' ρ' n'

theorem c25_true : c25 := by
  intro O R hR cG ρG g c ρ n hG h ⟨X, hX⟩
  obtain ⟨e1, f1⟩ := great_eq hR hG
  rw [e1, f1] at hG hX ⊢
  have kk := kl h
  refine ⟨O - (c - O), ρ, n, ?_, rfl, ?_, ⟨O - (X - O), ?_⟩⟩
  · apply insph_of hR h.1 h.2.1
    · rw [show O - (c - O) - O = 0 - (c - O) by abel]; exact par_sub (par_zero n) kk.1
    · rw [show O - (c - O) - O = -(c - O) by abel, norm_neg]; exact kk.2
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro Y ⟨hY1, hY2⟩
    have hY1' : ⟪Y - c, n⟫ = 0 := hY1
    have hY2' : ⟪Y - (O - (c - O)), n⟫ = 0 := hY2
    obtain ⟨a, ha⟩ := par_span h.2.1 kk.1
    have h3 : ⟪(2 * a) • n, n⟫ = 0 := by
      rw [show (2 * a) • n = (Y - (O - (c - O))) - (Y - c) by rw [mul_smul, two_smul, ← ha]; abel,
        inner_sub_left, hY1', hY2', sub_zero]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h3
    have ha0 : a = 0 := by
      have := (mul_eq_zero.mp h3).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr h.2.1))
      linarith
    rw [ha0, zero_smul, sub_eq_zero] at ha
    have hXm : X ∈ Circ O R g ∩ Circ c ρ n := by rw [hX]; exact Set.mem_singleton X
    have hX' : O - (X - O) ∈ Circ O R g ∩ Circ c ρ n := by
      refine ⟨(mem_circ_refl O O g X R).mpr ?_, (mem_circ_refl O c n X ρ).mpr ?_⟩
      · rw [sub_self, sub_zero]; exact hXm.1
      · rw [ha, sub_self, sub_zero]; exact ha ▸ hXm.2
    rw [hX, Set.mem_singleton_iff] at hX'
    have h4 : (2 : ℝ) • (X - O) = 0 := by
      rw [two_smul]; nth_rewrite 1 [← hX']; abel
    rcases smul_eq_zero.mp h4 with h5 | h5
    · norm_num at h5
    · have h6 := hXm.1.2
      rw [dist_eq_norm, h5, norm_zero] at h6
      linarith
  · ext Y
    have e1 : Y ∈ Circ O R g ↔ O - (Y - O) ∈ Circ O R g := by
      have := mem_circ_refl O O g Y R
      rw [sub_self, sub_zero] at this; exact this.symm
    rw [Set.mem_inter_iff, e1, ← mem_circ_refl, ← Set.mem_inter_iff, hX, Set.mem_singleton_iff,
      Set.mem_singleton_iff]
    constructor
    · intro e; rw [← e]; abel
    · intro e; rw [e]; abel

end OldestOpen.Listed.r3u28
