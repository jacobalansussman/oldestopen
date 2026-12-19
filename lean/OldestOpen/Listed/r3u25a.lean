import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Hipparchus, *Commentary on Aratus and Eudoxus*; Hypsicles, *Anaphoricus*; Hypsicles, [Euclid] *Elements* XIV
# (unit r3u25, half a)

Conventions.
* Plane geometry is in `OldestOpen.Euclid.Pt`. A regular `n`-gon inscribed in the circle of centre `O`, radius
  `r > 0` (`Ha.RegIn`) has its vertices `P j = O + r (cos (θ + σ 2πj/n), sin (θ + σ 2πj/n))`, `σ = ±1` (the vertices
  in order round the circle, either sense). "The perpendicular from the centre to a side `P₀P₁`" is `OF` with `F` on
  the line `P₀P₁` and `OF ⊥ P₀P₁`. "The line subtending two sides" of the pentagon is `P₀P₂`.
* Celestial sphere (Hipparchus, Hypsicles). Equatorial frame fixed to the stars: the point of the ecliptic at
  longitude `λ` (from the spring equinox, in the order of the signs) is `e(λ) = (cos λ, sin λ cos ε, sin λ sin ε)`,
  `ε` the obliquity. For an observer at latitude `φ` the zenith at sidereal angle `t` is
  `(cos φ cos t, cos φ sin t, sin φ)`; `t` (a `Real.Angle`, a full turn being one day) grows uniformly as the heavens
  turn. `Ha.alt` is the height of `e(λ)` above the horizon plane (`⟨e(λ), zenith⟩`), `Ha.vel` its rate of change.
  `e(λ)` rises at `t` when it is on the horizon and going up, sets when on the horizon and going down. An arc of the
  ecliptic from `λ₁` to `λ₂` (`λ₁` its leading end) rises in the time `τ` when `e(λ₂)` rises `τ` after `e(λ₁)`
  (`Ha.arcRises`), likewise for setting. The signs are the arcs `[kπ/6, (k+1)π/6]`, `k = 0, …, 11` (Aries first).
  Latitudes are `0 ≤ φ` (the equator included), obliquity `0 < ε`, with `φ + ε < π/2` (every point of the ecliptic rises and sets).
* The tropic is the parallel circle at 24° from the equator (Hipparchus I.10.2: "the summer tropic is north of the
  equator by about 24 degrees"); on a sphere of radius `R` its radius is `R cos 24°`. Circles are compared by their
  circumferences.
* Terms "exceeding one another equally" (Hypsicles I–III) are positive reals `t 0 > t 1 > …` with common difference
  `d > 0`, set out from the greatest.
* Regular solids follow Euclid XI defs. 25–28 (as in units r3u03, r3u17): a solid contained by `m` equal regular
  `k`-gons (`Ha.Contained`), inscribed in a sphere when all its vertices lie on it. The circle circumscribing a regular
  `k`-gon of side `s` has radius `s / (2 sin (π/k))` and the perpendicular from its centre to a side is
  `s / (2 tan (π/k))`. Volume is Lebesgue measure; surface is the 2-dimensional Hausdorff measure of the boundary; the
  perpendicular from the centre of the sphere to a face is the distance from the centre to the face. Plane figures
  are measured by `OldestOpen.Euclid.area`.
-/

namespace OldestOpen.Listed.r3u25

open OldestOpen.Euclid EuclideanGeometry Real MeasureTheory

namespace Ha

/-! ### Plane helpers -/

lemma memL {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p a b : V} :
    p ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, p = a + t • (b - a) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩

/-- The point of the circle of centre `O`, radius `r`, at angle `a`. -/
noncomputable def vx (O : Pt) (r a : ℝ) : Pt := O + r • !₂[Real.cos a, Real.sin a]

/-- A regular `n`-gon inscribed in the circle of centre `O`, radius `r`. -/
def RegIn (n : ℕ) (O : Pt) (r : ℝ) (P : Fin n → Pt) : Prop :=
  0 < r ∧ ∃ θ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ j : Fin n, P j = vx O r (θ + σ * (2 * π * ((j : ℕ) : ℝ) / n))

lemma vdist (O : Pt) (r a b : ℝ) : dist (vx O r a) (vx O r b) ^ 2 = r ^ 2 * (2 - 2 * Real.cos (a - b)) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [vx, Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.cos_sub]
  linear_combination r ^ 2 * (Real.sin_sq_add_cos_sq a) + r ^ 2 * (Real.sin_sq_add_cos_sq b)

lemma vrad (O : Pt) (r a : ℝ) (hr : 0 < r) : dist (vx O r a) O = r := by
  rw [EuclideanSpace.dist_eq]
  simp [vx, Fin.sum_univ_two]
  rw [show (|r| * |Real.cos a|) ^ 2 + (|r| * |Real.sin a|) ^ 2 = r ^ 2 by
    rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]; linear_combination r ^ 2 * (Real.sin_sq_add_cos_sq a)]
  exact Real.sqrt_sq hr.le

lemma vside (O : Pt) (r θ σ x : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    dist (vx O r θ) (vx O r (θ + σ * x)) ^ 2 = r ^ 2 * (2 - 2 * Real.cos x) := by
  rw [vdist]; rcases hσ with rfl | rfl <;> simp [Real.cos_neg]

/-- The perpendicular from the centre to a chord. -/
lemma perp {O A B F : Pt} {r : ℝ} (hA : dist A O = r) (hB : dist B O = r) (hAB : A ≠ B)
    (hF : F ∈ line[ℝ, A, B]) (hp : inner ℝ (O - F) (B - A) = 0) :
    dist O F ^ 2 = r ^ 2 - dist A B ^ 2 / 4 := by
  obtain ⟨t, rfl⟩ := memL.1 hF
  set u := O - A
  set w := B - A
  have hu : ‖u‖ = r := by rw [← hA, dist_eq_norm, norm_sub_rev]
  have huw : ‖u - w‖ = r := by
    rw [← hB, dist_eq_norm, norm_sub_rev]; congr 1; simp only [u, w]; abel
  have hw : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB.symm)
  have e1 := norm_sub_sq_real u w
  have e2 : O - (A + t • w) = u - t • w := by simp only [u]; abel
  rw [e2, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq] at hp
  simp only [conj_trivial] at hp
  have hd : dist A B = ‖w‖ := by rw [dist_eq_norm, norm_sub_rev]
  rw [hd, dist_eq_norm, e2, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu]
  rw [hu, huw] at e1
  have hI : inner ℝ u w = ‖w‖ ^ 2 / 2 := by linarith
  have ht : t = 1 / 2 := by
    rw [hI] at hp
    have : ‖w‖ ^ 2 * (1 / 2 - t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  rw [hI, ht]; ring

lemma cos_two_pi_div_five : Real.cos (2 * π / 5) = (√5 - 1) / 4 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  have : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination this / 8

lemma cos_four_pi_div_five : Real.cos (4 * π / 5) = -(1 + √5) / 4 := by
  rw [show 4 * π / 5 = 2 * (2 * π / 5) by ring, Real.cos_two_mul, cos_two_pi_div_five]
  have : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination this / 8

lemma cos_two_pi_div_three : Real.cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = 2 * (π / 3) by ring, Real.cos_two_mul, Real.cos_pi_div_three]; norm_num

/-! ### Celestial sphere -/

/-- Height of the ecliptic point `λ` above the horizon at sidereal angle `t`. -/
noncomputable def alt (φ ε l : ℝ) (t : Real.Angle) : ℝ :=
  Real.cos φ * (Real.cos l * t.cos + Real.sin l * Real.cos ε * t.sin) + Real.sin φ * (Real.sin l * Real.sin ε)

/-- Its rate of change in `t`. -/
noncomputable def vel (φ ε l : ℝ) (t : Real.Angle) : ℝ :=
  Real.cos φ * (-(Real.cos l) * t.sin + Real.sin l * Real.cos ε * t.cos)

def rises (φ ε l : ℝ) (t : Real.Angle) : Prop := alt φ ε l t = 0 ∧ 0 < vel φ ε l t
def sets (φ ε l : ℝ) (t : Real.Angle) : Prop := alt φ ε l t = 0 ∧ vel φ ε l t < 0

/-- The arc from `l₁` to `l₂` rises in the time `τ`. -/
def arcRises (φ ε l₁ l₂ : ℝ) (τ : Real.Angle) : Prop := ∃ s, rises φ ε l₁ s ∧ rises φ ε l₂ (s + τ)
/-- The arc from `l₁` to `l₂` sets in the time `τ`. -/
def arcSets (φ ε l₁ l₂ : ℝ) (τ : Real.Angle) : Prop := ∃ s, sets φ ε l₁ s ∧ sets φ ε l₂ (s + τ)

lemma rises_opp (φ ε l : ℝ) (t : Real.Angle) : sets φ ε (l + π) t ↔ rises φ ε l t := by
  unfold sets rises alt vel
  simp only [Real.cos_add_pi, Real.sin_add_pi]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma sets_opp (φ ε l : ℝ) (t : Real.Angle) : rises φ ε (l + π) t ↔ sets φ ε l t := by
  unfold sets rises alt vel
  simp only [Real.cos_add_pi, Real.sin_add_pi]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma rises_per (φ ε l : ℝ) (t : Real.Angle) : rises φ ε (l + 2 * π) t ↔ rises φ ε l t := by
  unfold rises alt vel; simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma sets_per (φ ε l : ℝ) (t : Real.Angle) : sets φ ε (l + 2 * π) t ↔ sets φ ε l t := by
  unfold sets alt vel; simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma rises_neg (φ ε l : ℝ) (t : Real.Angle) : rises φ ε (-l) t ↔ rises φ ε l (π - t) := by
  unfold rises alt vel
  have hc : (π - t : Real.Angle).cos = -t.cos := by
    rw [sub_eq_add_neg, add_comm, Real.Angle.cos_add_pi, Real.Angle.cos_neg]
  have hs : (π - t : Real.Angle).sin = t.sin := by
    rw [sub_eq_add_neg, add_comm, Real.Angle.sin_add_pi, Real.Angle.sin_neg, neg_neg]
  rw [hc, hs]; simp only [Real.cos_neg, Real.sin_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma arc_neg (φ ε a b : ℝ) (τ : Real.Angle) : arcRises φ ε (-b) (-a) τ ↔ arcRises φ ε a b τ := by
  constructor
  · rintro ⟨s, h1, h2⟩
    rw [rises_neg] at h1 h2
    refine ⟨π - s - τ, ?_, ?_⟩
    · rw [show (π : Real.Angle) - s - τ = π - (s + τ) by abel]; exact h2
    · rw [show (π : Real.Angle) - s - τ + τ = π - s by abel]; exact h1
  · rintro ⟨s, h1, h2⟩
    refine ⟨π - s - τ, ?_, ?_⟩
    · rw [rises_neg, show (π : Real.Angle) - (π - s - τ) = s + τ by abel]; exact h2
    · rw [rises_neg, show (π : Real.Angle) - (π - s - τ + τ) = s by abel]; exact h1

lemma angle_ext {s s' : Real.Angle} (hc : s.cos = s'.cos) (hs : s.sin = s'.sin) : s = s' := by
  rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.1 hc with h | h
  · exact h
  rcases Real.Angle.sin_eq_iff_eq_or_add_eq_pi.1 hs with h' | h'
  · exact h'
  · exfalso; rw [h, neg_add_cancel] at h'; exact Real.Angle.pi_ne_zero h'.symm

/-- A point rises at most once a day. -/
lemma rises_uniq {φ ε l : ℝ} {s s' : Real.Angle} (h : rises φ ε l s) (h' : rises φ ε l s') : s = s' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  unfold alt at h1 h1'
  unfold vel at h2 h2'
  set A := Real.cos φ * Real.cos l
  set B := Real.cos φ * (Real.sin l * Real.cos ε)
  have e1 : A * s.cos + B * s.sin = A * s'.cos + B * s'.sin := by
    simp only [A, B]; linear_combination h1 - h1'
  have d1 : 0 < B * s.cos - A * s.sin := by simp only [A, B]; linarith
  have d2 : 0 < B * s'.cos - A * s'.sin := by simp only [A, B]; linarith
  have c1 := Real.Angle.cos_sq_add_sin_sq s
  have c2 := Real.Angle.cos_sq_add_sin_sq s'
  set x := s.cos; set y := s.sin; set x' := s'.cos; set y' := s'.sin
  have hAB : 0 < A ^ 2 + B ^ 2 := by
    have : (A ^ 2 + B ^ 2) * (x ^ 2 + y ^ 2) = (A * x + B * y) ^ 2 + (B * x - A * y) ^ 2 := by ring
    rw [c1, mul_one] at this; nlinarith
  set w := A * (y - y') - B * (x - x')
  have hx : (A ^ 2 + B ^ 2) * (x - x') = -B * w := by simp only [w]; linear_combination A * e1
  have hy : (A ^ 2 + B ^ 2) * (y - y') = A * w := by simp only [w]; linear_combination B * e1
  have hc : (x + x') * (x - x') + (y + y') * (y - y') = 0 := by linear_combination c1 - c2
  have hw : w * ((B * x - A * y) + (B * x' - A * y')) = 0 := by
    have := congrArg (· * (A ^ 2 + B ^ 2)) hc
    simp only [zero_mul] at this
    linear_combination -this + (x + x') * hx + (y + y') * hy
  have hw0 : w = 0 := by
    rcases mul_eq_zero.1 hw with h | h
    · exact h
    · linarith
  rw [hw0, mul_zero] at hx hy
  apply angle_ext
  · have := (mul_eq_zero.1 hx).resolve_left hAB.ne'; linarith
  · have := (mul_eq_zero.1 hy).resolve_left hAB.ne'; linarith

lemma chain {φ ε a b : ℝ} {s τ : Real.Angle} (h : arcRises φ ε a b τ) (hs : rises φ ε a s) :
    rises φ ε b (s + τ) := by
  obtain ⟨s', h1, h2⟩ := h
  rwa [rises_uniq hs h1]

/-! ### Regular solids (Euclid XI defs. 25–28) -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A face of the convex solid `K`: its section by a supporting plane, spanning a plane. -/
def IsFace (K F : Set E3) : Prop :=
  ∃ (u : E3) (b : ℝ), u ≠ 0 ∧ (∀ x ∈ K, inner ℝ u x ≤ b) ∧ F = {x ∈ K | inner ℝ u x = b} ∧
    Module.finrank ℝ (vectorSpan ℝ F) = 2

/-- The standard convex regular `k`-gon of side `s` in the plane `z = 0`. -/
noncomputable def stdPoly (k : ℕ) (s : ℝ) : Set E3 :=
  convexHull ℝ (Set.range fun j : Fin k =>
    !₂[s / (2 * Real.sin (π / k)) * Real.cos (2 * π * j / k),
      s / (2 * Real.sin (π / k)) * Real.sin (2 * π * j / k), 0])

/-- `F` is an equilateral and equiangular `k`-gon of side `s`. -/
def IsRegPoly (k : ℕ) (s : ℝ) (F : Set E3) : Prop := ∃ e : E3 ≃ᵢ E3, F = e '' stdPoly k s

/-- `K` is a solid contained by `m` equal regular `k`-gons of side `s`. -/
def Contained (K : Set E3) (m k : ℕ) (s : ℝ) : Prop :=
  0 < s ∧ (∃ V : Finset E3, K = convexHull ℝ (V : Set E3)) ∧ (interior K).Nonempty ∧
    ∃ Fs : Finset (Set E3), Fs.card = m ∧ (∀ F, F ∈ Fs ↔ IsFace K F) ∧ ∀ F ∈ Fs, IsRegPoly k s F

/-- Def. XI.25: cube. -/
def Cube (K : Set E3) (s : ℝ) : Prop := Contained K 6 4 s
/-- Def. XI.27: icosahedron. -/
def Icosa (K : Set E3) (s : ℝ) : Prop := Contained K 20 3 s
/-- Def. XI.28: dodecahedron. -/
def Dodeca (K : Set E3) (s : ℝ) : Prop := Contained K 12 5 s

/-- `K` is inscribed in the sphere of centre `c`, radius `R`. -/
def InSphere (K : Set E3) (c : E3) (R : ℝ) : Prop :=
  0 < R ∧ ∀ x ∈ Set.extremePoints ℝ K, dist x c = R

/-- Surface of a solid. -/
noncomputable def surf (K : Set E3) : ℝ := (Measure.hausdorffMeasure 2 (frontier K)).toReal
/-- Volume of a solid. -/
noncomputable def vol (K : Set E3) : ℝ := (volume K).toReal

end Ha

open Ha

/-! ### Hipparchus, *Commentary on Aratus and Eudoxus* -/

/-- `hipparchus-commentary-on-aratus-and-eudoxus-i-9-12` (I.9.12): "For the line of sight is straight, and this
measures the greatest and breadthless circle six times." Stated: a chord of a circle equal to the radius cuts off a
sixth of the circle (its central angle is a sixth of four right angles). -/
def c03 : Prop :=
  ∀ (O A B : Pt) (r : ℝ), 0 < r → dist A O = r → dist B O = r → dist A B = r → ∠ A O B = 2 * π / 6

theorem c03_true : c03 := by
  intro O A B r hr hA hB hAB
  have hl := EuclideanGeometry.law_cos A O B
  rw [hA, hB, hAB] at hl
  have hc : Real.cos (∠ A O B) = 1 / 2 := by
    have : r * r * (1 - 2 * Real.cos (∠ A O B)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · nlinarith
    · linarith
  rw [show 2 * π / 6 = π / 3 by ring]
  apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [hc, Real.cos_pi_div_three]

/-- `hipparchus-commentary-on-aratus-and-eudoxus-i-9-12b` (I.9.12): "and each day and night a semicircle of the
zodiac rises and one sets, the sun being carried on the breadthless circle through the middle of the signs."
Stated: with the sun at the ecliptic point `λ`, during the night (from its setting to its rising) the semicircle from
`λ + π` to `λ + 2π` rises and the semicircle from `λ` to `λ + π` sets, and during the day (from its rising to its
setting) the semicircle from `λ` to `λ + π` rises and the one from `λ + π` to `λ + 2π` sets. -/
def c04 : Prop :=
  ∀ φ ε : ℝ, 0 ≤ φ → 0 < ε → φ + ε < π / 2 → ∀ (l : ℝ) (s τ : Real.Angle),
    (sets φ ε l s → rises φ ε l (s + τ) →
      arcRises φ ε (l + π) (l + 2 * π) τ ∧ arcSets φ ε l (l + π) τ) ∧
    (rises φ ε l s → sets φ ε l (s + τ) →
      arcRises φ ε l (l + π) τ ∧ arcSets φ ε (l + π) (l + 2 * π) τ)

theorem c04_true : c04 := by
  intro φ ε _ _ _ l s τ
  refine ⟨fun h1 h2 => ⟨⟨s, (sets_opp φ ε l s).2 h1, (rises_per φ ε l _).2 h2⟩,
    ⟨s, h1, (rises_opp φ ε l _).2 h2⟩⟩, fun h1 h2 => ⟨⟨s, h1, (sets_opp φ ε l _).2 h2⟩,
    ⟨s, (rises_opp φ ε l s).2 h1, (sets_per φ ε l _).2 h2⟩⟩⟩

/-- `hipparchus-commentary-on-aratus-and-eudoxus-i-9-15` (I.9.15): "Nor does this seem to me well said, that the
tropics are much smaller than the equator and the zodiac; for they fall short of them by less than an eleventh part."
Stated with the tropic at 24° from the equator, on a sphere of radius `R`: the circumference of the tropic is less
than that of the equator (a great circle, as is the zodiac), and the difference is less than an eleventh of it. -/
def c05 : Prop :=
  ∀ R : ℝ, 0 < R →
    0 < 2 * π * R - 2 * π * (R * Real.cos (24 * π / 180)) ∧
    2 * π * R - 2 * π * (R * Real.cos (24 * π / 180)) < 2 * π * R / 11

theorem c05_true : c05 := by
  intro R hR
  have hp := Real.pi_pos
  have hp2 := Real.pi_lt_d2
  have h1 : Real.cos (24 * π / 180) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith) (by positivity : (0:ℝ) < 24 * π / 180)
    rwa [Real.cos_zero] at this
  have h2 : 10 / 11 < Real.cos (24 * π / 180) := by
    have := Real.one_sub_sq_div_two_le_cos (x := 24 * π / 180)
    nlinarith
  have hRp : 0 < 2 * π * R := by positivity
  constructor <;> nlinarith

/-- `hipparchus-commentary-on-aratus-and-eudoxus-ii-1-4` (II.1.4): "First he is ignorant in supposing that it suffices
for knowing the hour of the night to reckon how many signs are still left until the sun's rising; this would be so if
each of the signs rose in an equal time. But since there turns out to be a great difference in the risings of the
twelve signs, ..." Stated (the mathematical clause): the twelve signs do not all rise in equal times. -/
def c06 : Prop :=
  ∀ φ ε : ℝ, 0 ≤ φ → 0 < ε → φ + ε < π / 2 →
    ¬ ∃ τ : Real.Angle, ∀ k : ℕ, k < 12 → arcRises φ ε (k * (π / 6)) ((k + 1) * (π / 6)) τ

private lemma Ha.c06_core (s c e : ℝ) (hsc : s ^ 2 + c ^ 2 = 1)
    (h3 : 3 * s - 4 * s ^ 3 = 1) (he0 : 0 < e) (he1 : e < 1) (h : √3 * s = e * c) : False := by
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (s + 1) * (2 * s - 1) ^ 2 = 0 := by linear_combination -h3
  rcases mul_eq_zero.1 h3' with h1 | h1
  · have hs : s = -1 := by linarith
    subst hs
    have hc : c ^ 2 = 0 := by nlinarith
    have hc0 : c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hc
    rw [hc0, mul_zero] at h
    nlinarith [Real.sqrt_nonneg 3]
  · have hs : s = 1 / 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1; linarith
    subst hs
    have h2 := congrArg (· ^ 2) h
    simp only [mul_pow, hs3] at h2
    have hc : c ^ 2 = 3 / 4 := by linarith
    rw [hc] at h2
    nlinarith

private lemma Ha.c06_zero (ε : ℝ) (hε : 0 < ε) (hφε : (0 : ℝ) + ε < π / 2) :
    ¬ ∃ τ : Real.Angle, ∀ k : ℕ, k < 12 → arcRises 0 ε (k * (π / 6)) ((k + 1) * (π / 6)) τ := by
  rintro ⟨τ, H⟩
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : Real.Angle) = τ := ⟨τ.toReal, τ.coe_toReal⟩
  have hp := Real.pi_pos
  have cε : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cε1 : Real.cos ε < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith) hε
    rwa [Real.cos_zero] at this
  have r0 : rises 0 ε 0 ((-(π / 2) : ℝ) : Real.Angle) := by
    unfold rises alt vel; simp [Real.Angle.cos_coe, Real.Angle.sin_coe]
  have step : ∀ (j : ℕ) (a b : ℝ) (s : Real.Angle), j < 12 → a = j * (π / 6) → b = (j + 1) * (π / 6) →
      rises 0 ε a s → rises 0 ε b (s + (x : Real.Angle)) := by
    intro j a b s hj ha hb hs; subst ha hb; exact chain (H j hj) hs
  have h0 := step 0 0 (π / 6) _ (by norm_num) (by simp) (by simp) r0
  have h1 := step 1 (π / 6) (π / 3) _ (by norm_num) (by push_cast; ring) (by push_cast; ring) h0
  have h2 := step 2 (π / 3) (π / 2) _ (by norm_num) (by push_cast; ring) (by push_cast; ring) h1
  rw [← Real.Angle.coe_add, show -(π / 2) + x = x - π / 2 by ring] at h0
  rw [← Real.Angle.coe_add, ← Real.Angle.coe_add, ← Real.Angle.coe_add,
    show -(π / 2) + x + x + x = 3 * x - π / 2 by ring] at h2
  obtain ⟨a0, -⟩ := h0
  obtain ⟨a2, v2⟩ := h2
  unfold alt at a0 a2
  unfold vel at v2
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
    Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_six,
    Real.sin_pi_div_six, one_mul, zero_mul, mul_zero, add_zero, zero_add, mul_one] at a0 a2 v2
  have c3 : Real.cos (3 * x) = 0 := by
    rcases mul_eq_zero.1 (show Real.cos ε * Real.cos (3 * x) = 0 by linarith) with h | h
    · linarith
    · exact h
  have s3pos : 0 < Real.sin (3 * x) := by nlinarith
  have s3 : Real.sin (3 * x) = 1 := by
    have := Real.sin_sq_add_cos_sq (3 * x)
    rw [c3] at this; nlinarith
  rw [Real.sin_three_mul] at s3
  exact Ha.c06_core (Real.sin x) (Real.cos x) (Real.cos ε) (Real.sin_sq_add_cos_sq x) s3 cε cε1
    (by linarith)

private lemma Ha.c06_pos (φ ε : ℝ) (hφ : 0 < φ) (hε : 0 < ε) (hφε : φ + ε < π / 2) :
    ¬ ∃ τ : Real.Angle, ∀ k : ℕ, k < 12 → arcRises φ ε (k * (π / 6)) ((k + 1) * (π / 6)) τ := by
  rintro ⟨τ, H⟩
  have hp := Real.pi_pos
  have cφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cε : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have sε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have cφε : 0 < Real.cos (φ + ε) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [Real.cos_add] at cφε
  set k := Real.sin φ * Real.sin ε / (Real.cos φ * Real.cos ε) with hk
  have k0 : 0 < k := by positivity
  have k1 : k < 1 := by rw [hk, div_lt_one (by positivity)]; linarith
  -- rising instants of the equinoxes and the summer solstice
  have r0 : rises φ ε 0 ((-(π / 2) : ℝ) : Real.Angle) := by
    unfold rises alt vel; simp [Real.Angle.cos_coe, Real.Angle.sin_coe]; exact cφ
  have rpi : rises φ ε π ((π / 2 : ℝ) : Real.Angle) := by
    unfold rises alt vel; simp [Real.Angle.cos_coe, Real.Angle.sin_coe]; exact cφ
  set a := Real.arcsin k
  have sa : Real.sin a = k := Real.sin_arcsin (by linarith) k1.le
  have ca : 0 < Real.cos a := by
    rw [Real.cos_arcsin]; apply Real.sqrt_pos.2; nlinarith
  have r2 : rises φ ε (π / 2) ((-a : ℝ) : Real.Angle) := by
    unfold rises alt vel
    simp only [Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_neg, Real.sin_neg, sa, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    constructor
    · rw [hk]; field_simp; ring
    · nlinarith [mul_pos cφ cε]
  have step : ∀ (j : ℕ) (x y : ℝ) (s : Real.Angle), j < 12 → x = j * (π / 6) → y = (j + 1) * (π / 6) →
      rises φ ε x s → rises φ ε y (s + τ) := by
    intro j x y s hj hx hy hs; subst hx hy; exact chain (H j hj) hs
  have q1 : rises φ ε (π / 2) ((-(π / 2) : ℝ) + τ + τ + τ) := by
    have h0 := step 0 0 (π / 6) _ (by norm_num) (by simp) (by simp) r0
    have h1 := step 1 (π / 6) (π / 3) _ (by norm_num) (by push_cast; ring) (by push_cast; ring) h0
    exact step 2 (π / 3) (π / 2) _ (by norm_num) (by push_cast; ring) (by push_cast; ring) h1
  have q2 : rises φ ε π ((-a : ℝ) + τ + τ + τ) := by
    have h3 := step 3 (π / 2) (2 * π / 3) _ (by norm_num) (by push_cast; ring) (by push_cast; ring) r2
    have h4 := step 4 (2 * π / 3) (5 * π / 6) _ (by norm_num) (by push_cast; ring) (by push_cast; ring) h3
    exact step 5 (5 * π / 6) π _ (by norm_num) (by push_cast; ring) (by push_cast; ring) h4
  have e1 := rises_uniq q1 r2
  have e2 := rises_uniq q2 rpi
  have e3 : (((-a) + (-a) : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_add]
    calc ((-a : ℝ) : Real.Angle) + ((-a : ℝ) : Real.Angle)
        = (((-(π / 2) : ℝ) : Real.Angle) + τ + τ + τ) + ((-a : ℝ) : Real.Angle) := by rw [e1]
      _ = ((-(π / 2) : ℝ) : Real.Angle) + (((-a : ℝ) : Real.Angle) + τ + τ + τ) := by abel
      _ = ((-(π / 2) : ℝ) : Real.Angle) + ((π / 2 : ℝ) : Real.Angle) := by rw [e2]
      _ = 0 := by rw [← Real.Angle.coe_add]; simp
  have := congrArg Real.Angle.sin e3
  rw [Real.Angle.sin_coe, Real.Angle.sin_zero, show -a + -a = -(2 * a) by ring, Real.sin_neg,
    Real.sin_two_mul, sa] at this
  nlinarith [mul_pos k0 ca]

theorem c06_true : c06 := by
  intro φ ε hφ hε hφε
  rcases hφ.lt_or_eq with hφ | rfl
  · exact Ha.c06_pos φ ε hφ hε hφε
  · exact Ha.c06_zero ε hε hφε

/-! ### Hypsicles, *Anaphoricus* -/

lemma Ha.ap {t : ℕ → ℝ} {d : ℝ} {m : ℕ} (ht : ∀ i, i + 1 < m → t (i + 1) = t i - d) :
    ∀ i, i < m → t i = t 0 - i * d := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih => intro hi; rw [ht i hi, ih (by omega)]; push_cast; ring

lemma Ha.sumId (m : ℕ) : (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring

/-- `hypsicles-anaphoricus-prop1` (Prop. I): "If there are any number of terms exceeding one another equally, set out
in order, even in multitude, the excess by which the sum of the half of their multitude beginning from the greatest
term exceeds the rest is a multiple of the common excess according to the square on half the multitude of the terms
set out." -/
def c07 : Prop :=
  ∀ (n : ℕ) (t : ℕ → ℝ) (d : ℝ), 1 ≤ n → 0 < d → (∀ i, i < 2 * n → 0 < t i) →
    (∀ i, i + 1 < 2 * n → t (i + 1) = t i - d) →
    ∑ i ∈ Finset.range n, t i - ∑ i ∈ Finset.range n, t (n + i) = d * n ^ 2

theorem c07_true : c07 := by
  intro n t d _ _ _ ht
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (g := fun _ => n * d)]
  · simp; ring
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Ha.ap ht i (by omega), Ha.ap ht (n + i) (by omega)]; push_cast; ring

/-- `hypsicles-anaphoricus-prop2` (Prop. II): "If there are any number of terms exceeding one another equally, set out
in order, odd in multitude, beginning from the greatest, the sum of them all is a multiple of the middle term
according to the multitude of the terms set out." -/
def c08 : Prop :=
  ∀ (n : ℕ) (t : ℕ → ℝ) (d : ℝ), 0 < d → (∀ i, i < 2 * n + 1 → 0 < t i) →
    (∀ i, i + 1 < 2 * n + 1 → t (i + 1) = t i - d) →
    ∑ i ∈ Finset.range (2 * n + 1), t i = (2 * n + 1) * t n

theorem c08_true : c08 := by
  intro n t d _ _ ht
  have hs : ∑ i ∈ Finset.range (2 * n + 1), t i = ∑ i ∈ Finset.range (2 * n + 1), (t 0 - i * d) :=
    Finset.sum_congr rfl (fun i hi => Ha.ap ht i (Finset.mem_range.1 hi))
  rw [hs]
  · rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Ha.ap ht n (by omega)]
    have := Ha.sumId (2 * n + 1)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at *
    push_cast at *
    linear_combination (-d / 2) * this

/-- `hypsicles-anaphoricus-prop3` (Prop. III): "If there are any number of terms exceeding one another equally, set
out in order, even in multitude, the sum of them all is a multiple of two taken as conjugates according to half the
multitude of the terms set out." Conjugate terms: the `j`-th from the greatest and the `j`-th from the least. -/
def c09 : Prop :=
  ∀ (n : ℕ) (t : ℕ → ℝ) (d : ℝ), 1 ≤ n → 0 < d → (∀ i, i < 2 * n → 0 < t i) →
    (∀ i, i + 1 < 2 * n → t (i + 1) = t i - d) →
    ∀ j j' : ℕ, j + j' + 1 = 2 * n → ∑ i ∈ Finset.range (2 * n), t i = n * (t j + t j')

theorem c09_true : c09 := by
  intro n t d _ _ _ ht j j' hj
  have hs : ∑ i ∈ Finset.range (2 * n), t i = ∑ i ∈ Finset.range (2 * n), (t 0 - i * d) :=
    Finset.sum_congr rfl (fun i hi => Ha.ap ht i (Finset.mem_range.1 hi))
  rw [hs]
  · rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Ha.ap ht j (by omega), Ha.ap ht j' (by omega)]
    have hsum := Ha.sumId (2 * n)
    have hj' : (j : ℝ) + j' + 1 = 2 * n := by exact_mod_cast hj
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at *
    push_cast at *
    have hj2 : (j' : ℝ) = 2 * n - 1 - j := by linarith
    rw [hj2]
    linear_combination (-d / 2) * hsum

/-- `hypsicles-anaphoricus-c-quadrants` (Prop. IV): "the quadrant [from Capricorn to Aries] rises in an equal time
with the quadrant [from Aries to Cancer], and the quadrant [from Cancer to Libra] in an equal time with the quadrant
[from Libra to Capricorn]; for they are equally distant from the equinoctial [point]." -/
def c10 : Prop :=
  ∀ φ ε : ℝ, 0 ≤ φ → 0 < ε → φ + ε < π / 2 → ∀ τ : Real.Angle,
    (arcRises φ ε (-(π / 2)) 0 τ ↔ arcRises φ ε 0 (π / 2) τ) ∧
    (arcRises φ ε (π / 2) π τ ↔ arcRises φ ε π (3 * π / 2) τ)

theorem c10_true : c10 := by
  intro φ ε _ _ _ τ
  constructor
  · rw [← arc_neg, neg_zero, neg_neg]
  · have hshift : ∀ a b, arcRises φ ε a b τ ↔ arcRises φ ε (a + 2 * π) (b + 2 * π) τ := by
      intro a b; unfold arcRises; simp only [rises_per]
    rw [← arc_neg (a := π / 2), hshift (-π), show -π + 2 * π = π by ring,
      show -(π / 2) + 2 * π = 3 * π / 2 by ring]

/-- `hypsicles-anaphoricus-c-opposite` (after Prop. IV): "the ascension of each sign is equal to the descension of
the sign opposite [to it]." -/
def c12 : Prop :=
  ∀ φ ε : ℝ, 0 ≤ φ → 0 < ε → φ + ε < π / 2 → ∀ (k : ℕ), k < 12 → ∀ τ : Real.Angle,
    arcRises φ ε (k * (π / 6)) ((k + 1) * (π / 6)) τ ↔
      arcSets φ ε (k * (π / 6) + π) ((k + 1) * (π / 6) + π) τ

theorem c12_true : c12 := by
  intro φ ε _ _ _ k _ τ
  unfold arcRises arcSets; simp only [rises_opp]

/-! ### Hypsicles, [Euclid] *Elements* XIV -/

/-- `hypsicles-elements-book-xiv-1` (XIV.1): "The perpendicular drawn from the centre of any circle to the side of the
pentagon inscribed in the same circle is half of the sum of the sides of the hexagon and of the decagon inscribed in
the same circle." -/
def c13 : Prop :=
  ∀ (O : Pt) (r : ℝ) (P : Fin 5 → Pt) (H : Fin 6 → Pt) (D : Fin 10 → Pt) (F : Pt),
    RegIn 5 O r P → RegIn 6 O r H → RegIn 10 O r D →
    F ∈ line[ℝ, P 0, P 1] → inner ℝ (O - F) (P 1 - P 0) = 0 →
    dist O F = (dist (H 0) (H 1) + dist (D 0) (D 1)) / 2

/-- `hypsicles-elements-book-xiv-1-cor` (XIV.1, after the proof): "It is clear from the theorem in the thirteenth
book that the perpendicular drawn from the centre of the circle to the side of the equilateral triangle is half of the
radius of the circle." -/
def c14 : Prop :=
  ∀ (O : Pt) (r : ℝ) (P : Fin 3 → Pt) (F : Pt), RegIn 3 O r P →
    F ∈ line[ℝ, P 0, P 1] → inner ℝ (O - F) (P 1 - P 0) = 0 → dist O F = r / 2

/-- `hypsicles-elements-book-xiv-2-lemma` (XIV.2, lemma): "If an equilateral and equiangular pentagon is inscribed in a
circle, the line subtending two sides and the side of the pentagon together are in square five times the radius." -/
def c17 : Prop :=
  ∀ (O : Pt) (r : ℝ) (P : Fin 5 → Pt), RegIn 5 O r P → dist (P 0) (P 2) ^ 2 + dist (P 0) (P 1) ^ 2 = 5 * r ^ 2

lemma Ha.side5 {O : Pt} {r : ℝ} {P : Fin 5 → Pt} (h : RegIn 5 O r P) :
    dist (P 0) (P 1) ^ 2 = r ^ 2 * ((5 - √5) / 2) ∧ dist (P 0) (P 2) ^ 2 = r ^ 2 * ((5 + √5) / 2) ∧
      dist (P 0) O = r ∧ dist (P 1) O = r := by
  obtain ⟨hr, θ, σ, hσ, hP⟩ := h
  rw [hP 0, hP 1, hP 2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero,
    zero_div, add_zero]
  refine ⟨?_, ?_, vrad _ _ _ hr, vrad _ _ _ hr⟩
  · rw [vside _ _ _ _ _ hσ, show 2 * π * 1 / 5 = 2 * π / 5 by ring, cos_two_pi_div_five]; ring
  · rw [vside _ _ _ _ _ hσ, show 2 * π * 2 / 5 = 4 * π / 5 by ring, cos_four_pi_div_five]; ring

theorem c17_true : c17 := by
  intro O r P h
  obtain ⟨h1, h2, -, -⟩ := Ha.side5 h
  rw [h1, h2]; ring

theorem c13_true : c13 := by
  intro O r P H D F hP hH hD hF hp
  have hr := hP.1
  obtain ⟨h1, -, hA, hB⟩ := Ha.side5 hP
  have s5 : (0:ℝ) < √5 := by positivity
  have q5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : P 0 ≠ P 1 := by
    intro he; rw [he, dist_self] at h1
    have : r ^ 2 * ((5 - √5) / 2) > 0 := by
      apply mul_pos (by positivity); nlinarith
    linarith
  have hOF := perp hA hB hne hF hp
  rw [h1] at hOF
  -- hexagon and decagon sides
  have hH6 : dist (H 0) (H 1) = r := by
    obtain ⟨-, θ, σ, hσ, hP⟩ := hH
    rw [hP 0, hP 1]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, add_zero]
    have := vside O r θ σ (2 * π * 1 / 6) hσ
    rw [show 2 * π * 1 / 6 = π / 3 by ring, Real.cos_pi_div_three] at this
    rw [show 2 * π * 1 / 6 = π / 3 by ring]
    exact (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 (by rw [this]; ring)
  have hD10 : dist (D 0) (D 1) = r * ((√5 - 1) / 2) := by
    obtain ⟨-, θ, σ, hσ, hP⟩ := hD
    rw [hP 0, hP 1]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, add_zero]
    have := vside O r θ σ (2 * π * 1 / 10) hσ
    rw [show 2 * π * 1 / 10 = π / 5 by ring, Real.cos_pi_div_five] at this
    rw [show 2 * π * 1 / 10 = π / 5 by ring]
    have hpos : 0 ≤ r * ((√5 - 1) / 2) := by
      apply mul_nonneg hr.le; nlinarith [Real.sqrt_nonneg 5, show (1:ℝ) ≤ √5 from by
        rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)]
    exact (pow_left_inj₀ dist_nonneg hpos two_ne_zero).1 (by rw [this]; linear_combination (-r ^ 2 / 4) * q5)
  rw [hH6, hD10]
  have hpos : 0 ≤ (r + r * ((√5 - 1) / 2)) / 2 := by nlinarith
  exact (pow_left_inj₀ dist_nonneg hpos two_ne_zero).1 (by rw [hOF]; linear_combination (-r ^ 2 / 16) * q5)

theorem c14_true : c14 := by
  intro O r P F hP hF hp
  obtain ⟨hr, θ, σ, hσ, hPe⟩ := hP
  have hA : dist (P 0) O = r := by rw [hPe 0]; exact vrad _ _ _ hr
  have hB : dist (P 1) O = r := by rw [hPe 1]; exact vrad _ _ _ hr
  have h1 : dist (P 0) (P 1) ^ 2 = 3 * r ^ 2 := by
    rw [hPe 0, hPe 1]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, add_zero]
    rw [vside _ _ _ _ _ hσ, show 2 * π * 1 / 3 = 2 * π / 3 by ring, cos_two_pi_div_three]; ring
  have hne : P 0 ≠ P 1 := by
    intro he; rw [he, dist_self] at h1; nlinarith
  have hOF := perp hA hB hne hF hp
  rw [h1] at hOF
  exact (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 (by rw [hOF]; ring)

/-- `hypsicles-elements-book-xiv-aristaeus` (XIV, p. 6): "The same circle circumscribes both the pentagon of the
dodecahedron and the triangle of the icosahedron inscribed in the same sphere. This is written by Aristaeus in the
work entitled Comparison of the Five Figures." Stated (the mathematical claim): the circles circumscribing the faces
have equal radii. -/
def c15 : Prop :=
  ∀ (K₁ K₂ : Set E3) (s₁ s₂ : ℝ) (O : E3) (R : ℝ), Dodeca K₁ s₁ → Icosa K₂ s₂ →
    InSphere K₁ O R → InSphere K₂ O R →
    s₁ / (2 * Real.sin (π / 5)) = s₂ / (2 * Real.sin (π / 3))

/-- `hypsicles-elements-book-xiv-apollonius` (XIV, pp. 6–8): "[and it is written] by Apollonius in the second edition
of his Comparison of the Dodecahedron with the Icosahedron, that as the surface of the dodecahedron is to the surface
of the icosahedron, so is the dodecahedron itself to the icosahedron, because the perpendicular from the centre of the
sphere to the pentagon of the dodecahedron and to the triangle of the icosahedron is the same." -/
def c16 : Prop :=
  ∀ (K₁ K₂ : Set E3) (s₁ s₂ : ℝ) (O : E3) (R : ℝ), Dodeca K₁ s₁ → Icosa K₂ s₂ →
    InSphere K₁ O R → InSphere K₂ O R →
    (∀ F₁ F₂, IsFace K₁ F₁ → IsFace K₂ F₂ → Metric.infDist O F₁ = Metric.infDist O F₂) ∧
    surf K₁ / surf K₂ = vol K₁ / vol K₂

/-- `hypsicles-elements-book-xiv-2` (XIV.2): "This having been shown, it is to be proved that the same circle
circumscribes both the pentagon of the dodecahedron and the triangle of the icosahedron inscribed in the same
sphere." -/
def c18 : Prop :=
  ∀ (K₁ K₂ : Set E3) (s₁ s₂ : ℝ) (O : E3) (R : ℝ), Dodeca K₁ s₁ → Icosa K₂ s₂ →
    InSphere K₁ O R → InSphere K₂ O R →
    s₁ / (2 * Real.sin (π / 5)) = s₂ / (2 * Real.sin (π / 3))

/-- `hypsicles-elements-book-xiv-3` (XIV.3): "If there is an equilateral and equiangular pentagon and a circle about
it, and a perpendicular is drawn from the centre to one side, thirty times the rectangle contained by one of the sides
and the perpendicular is equal to the surface of the dodecahedron." Stated for the dodecahedron whose faces are such
pentagons (side `s`, perpendicular `s / (2 tan (π/5))`). -/
def c19 : Prop :=
  ∀ (K : Set E3) (s : ℝ), Dodeca K s → surf K = 30 * (s * (s / (2 * Real.tan (π / 5))))

/-- `hypsicles-elements-book-xiv-3-tri` (XIV.3): "Similarly we shall show that, if there is an equilateral triangle
ABΓ and a circle about it, and the centre of the circle is Δ, and ΔE the perpendicular on BΓ, thirty times the
rectangle BΓ, ΔE is equal to the surface of the icosahedron." -/
def c20 : Prop :=
  ∀ (K : Set E3) (s : ℝ), Icosa K s → surf K = 30 * (s * (s / (2 * Real.tan (π / 3))))

/-- `hypsicles-elements-book-xiv-3-cor` (XIV.3): "So that as the surface of the dodecahedron is to the surface of the
icosahedron, so is the rectangle contained by its side and the perpendicular drawn on it from the centre of the circle
about the pentagon to the rectangle contained by the side of the icosahedron and the perpendicular drawn on it from
the centre of the circle about the triangle, the icosahedron and dodecahedron being inscribed in the same sphere." -/
def c21 : Prop :=
  ∀ (K₁ K₂ : Set E3) (s₁ s₂ : ℝ) (O : E3) (R : ℝ), Dodeca K₁ s₁ → Icosa K₂ s₂ →
    InSphere K₁ O R → InSphere K₂ O R →
    surf K₁ / surf K₂ = (s₁ * (s₁ / (2 * Real.tan (π / 5)))) / (s₂ * (s₂ / (2 * Real.tan (π / 3))))

/-- `hypsicles-elements-book-xiv-4` (XIV.4): "This being clear, it is to be proved that as the surface of the
dodecahedron is to the surface of the icosahedron, so is the side of the cube to the side of the icosahedron" (all
inscribed in the same sphere). -/
def c22 : Prop :=
  ∀ (K₁ K₂ K₃ : Set E3) (s₁ s₂ s₃ : ℝ) (O : E3) (R : ℝ), Dodeca K₁ s₁ → Icosa K₂ s₂ → Cube K₃ s₃ →
    InSphere K₁ O R → InSphere K₂ O R → InSphere K₃ O R →
    surf K₁ / surf K₂ = s₃ / s₂

/-- `hypsicles-elements-book-xiv-4-alt-lemma` (XIV.4, second proof, lemma): "Let there be a circle ABΓ, and let AB,
AΓ be sides of an equilateral pentagon inscribed in the circle ABΓ, and let BΓ be joined, and let the centre Δ of the
circle be taken, and from A to Δ let AΔ be joined and produced in a straight line to E, and let ΔZ be half of AΔ, and
let HΓ be three times ΓΘ. I say that the rectangle AZ, BΘ is equal to the pentagon." `H` is where `AE` meets `BΓ`
(the proof's figure; `ΓH = BH`), `Z` lies on `ΔE`, `Θ` on `HΓ`; the pentagon is the region bounded by it. -/
def c23 : Prop :=
  ∀ (O : Pt) (r : ℝ) (P : Fin 5 → Pt) (Z H Θ : Pt), RegIn 5 O r P →
    Z ∈ segment ℝ O (O + (O - P 0)) → dist O Z = dist (P 0) O / 2 →
    H ∈ line[ℝ, P 0, O] → H ∈ line[ℝ, P 1, P 4] →
    Θ ∈ segment ℝ H (P 4) → dist H (P 4) = 3 * dist (P 4) Θ →
    dist (P 0) Z * dist (P 1) Θ = area (convexHull ℝ (Set.range P))

/-- `hypsicles-elements-book-xiv-5` (XIV.5): "It is to be proved that, if any straight line whatever is cut in extreme
and mean ratio, as the line whose square is the square on the whole and the square on the greater segment is to the
line whose square is the square on the whole and the square on the lesser segment, so is the side of the cube to the
side of the icosahedron" (inscribed in the same sphere). -/
def c24 : Prop :=
  ∀ (w g l : ℝ), 0 < l → 0 < g → g + l = w → w / g = g / l →
    ∀ (K₂ K₃ : Set E3) (s₂ s₃ : ℝ) (O : E3) (R : ℝ), Icosa K₂ s₂ → Cube K₃ s₃ →
      InSphere K₂ O R → InSphere K₃ O R →
      s₃ / s₂ = √(w ^ 2 + g ^ 2) / √(w ^ 2 + l ^ 2)

/-- `hypsicles-elements-book-xiv-6` (XIV.6): "And it is to be proved that as the side of the cube is to that of the
icosahedron, so is the solid of the dodecahedron to the solid of the icosahedron" (inscribed in the same sphere). -/
def c25 : Prop :=
  ∀ (K₁ K₂ K₃ : Set E3) (s₁ s₂ s₃ : ℝ) (O : E3) (R : ℝ), Dodeca K₁ s₁ → Icosa K₂ s₂ → Cube K₃ s₃ →
    InSphere K₁ O R → InSphere K₂ O R → InSphere K₃ O R →
    s₃ / s₂ = vol K₁ / vol K₂

end OldestOpen.Listed.r3u25
