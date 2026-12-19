import Mathlib

/-!
# Theodosius: *On Days and Nights* II.17-19, *On Habitations*, *Spherics* I.1-6 (unit r3u27, half b)

Conventions.

*On Days and Nights* (c26-c29). The year is `N + x` revolutions (nychthemera) of the cosmos,
`N` whole and `x` the added part, `0 < x < 1`. Everything (the sun at the same place at the same
moment of the day) recurs after `k` years exactly when `k` years are a whole number of
revolutions: `k * (N + x)` is an integer. "Commensurable with a revolution" means `x / 1` is rational.

*On Habitations* (c30-c37, c41). The cosmos is the unit sphere, in coordinates fixed in the sphere:
`z` toward the north pole, `x` toward the spring equinoctial point. A fixed star of declination `δ`
and right ascension `α` is `(cos δ cos α, cos δ sin α, sin δ)`; the point of the zodiac at longitude
`l` (Cancer at `π/2`) is `(cos l, cos ε sin l, sin ε sin l)`, `ε` the obliquity, `0 < ε < π/2`; the
pole of the zodiac is `(0, -sin ε, cos ε)`. The sphere turns uniformly westward; time is measured by
the angle `θ` turned (one day = `2π`). An observer has latitude `φ` and longitude `ℓ` (east
positive); her zenith is `(cos φ cos ℓ, cos φ sin ℓ, sin φ)` in Earth-fixed coordinates, where the
point `(x,y,z)` of the sphere sits at `(x cos θ + y sin θ, -x sin θ + y cos θ, z)` after turning `θ`.
Its component along the zenith is `alt` and along the observer's east `(-sin ℓ, cos ℓ, 0)` is
`east`; both depend on `θ + ℓ` only:
`alt = cos φ (x cos(θ+ℓ) + y sin(θ+ℓ)) + sin φ z`, `east = y cos(θ+ℓ) - x sin(θ+ℓ)`.
A point is above the horizon when `alt > 0`; it rises at `θ` when it is on the horizon on the
eastern side (`alt = 0`, `east > 0`; then `alt` is increasing) and sets when on the horizon on the
western side. A circle stands upright (perpendicular) to the horizon when its pole lies on the
horizon. The meridian plane is the plane through the zenith and the poles, i.e. `east = 0`.
The time above the horizon in a day is the Lebesgue measure of `{θ ∈ [0, 2π) | alt > 0}`.
The time an arc `AE` of the zodiac takes to rise is the least positive `t` such that `A` rises at
some `θ` and `E` at `θ + t`. "Middle zone" = latitudes between the tropics, `|φ| ≤ ε`.

*Spherics* (c42-c50). Space is `EuclideanSpace ℝ (Fin 3)`. A sphere is the surface
`Metric.sphere c r`, `r > 0`. A plane is an affine subspace with 2-dimensional direction. A plane
cuts the sphere when some point of it lies inside (`dist x c < r`); it touches without cutting when
it meets the surface and no point of it lies inside. A circle in a plane `P` with centre `o ∈ P` and
radius `ρ > 0` is `{x ∈ P | dist x o = ρ}`; a circle on the sphere is a plane section which is such a
circle (`IsSection`). The perpendicular from a point `c` to `P` falls at `f` when `f ∈ P` and `c - f`
is orthogonal to `P` (`IsFoot`); the perpendicular to `P` erected at a point `A ∈ P` is the line
through `A` with direction the orthogonal complement of `P`'s direction. Circles are equal when
their radii are, and the distance of a circle from the centre is that of the foot of the
perpendicular.
-/

namespace OldestOpen.Listed.r3u27

open Real MeasureTheory

namespace Hb

/-- `k` years of `y` revolutions each make a whole number of revolutions. -/
def RecursAfter (y : ℝ) (k : ℕ) : Prop := ∃ n : ℤ, (k : ℝ) * y = n

/-- Component along the zenith of the sphere point `(x,y,z)` after turning `θ`, for latitude `φ`,
longitude `ℓ`. -/
noncomputable def alt (φ ℓ x y z θ : ℝ) : ℝ :=
  cos φ * (x * cos (θ + ℓ) + y * sin (θ + ℓ)) + sin φ * z

/-- Component along the observer's east of the sphere point `(x,y,z)` after turning `θ`. -/
noncomputable def east (ℓ x y θ : ℝ) : ℝ := y * cos (θ + ℓ) - x * sin (θ + ℓ)

/-- The point `(x,y,z)` rises at `θ`. -/
def Rises (φ ℓ x y z θ : ℝ) : Prop := alt φ ℓ x y z θ = 0 ∧ 0 < east ℓ x y θ

/-- The point `(x,y,z)` sets at `θ`. -/
def Sets (φ ℓ x y z θ : ℝ) : Prop := alt φ ℓ x y z θ = 0 ∧ east ℓ x y θ < 0

/-- The star of declination `δ`, right ascension `α` rises at `θ`. -/
def StarRises (φ ℓ δ α θ : ℝ) : Prop := Rises φ ℓ (cos δ * cos α) (cos δ * sin α) (sin δ) θ

/-- The star of declination `δ`, right ascension `α` sets at `θ`. -/
def StarSets (φ ℓ δ α θ : ℝ) : Prop := Sets φ ℓ (cos δ * cos α) (cos δ * sin α) (sin δ) θ

/-- Time in a day the star is above the horizon. -/
noncomputable def dayTime (φ ℓ δ α : ℝ) : ENNReal :=
  volume {θ : ℝ | θ ∈ Set.Ico 0 (2 * π) ∧ 0 < alt φ ℓ (cos δ * cos α) (cos δ * sin α) (sin δ) θ}

/-- Time in a day the star is below the horizon. -/
noncomputable def nightTime (φ ℓ δ α : ℝ) : ENNReal :=
  volume {θ : ℝ | θ ∈ Set.Ico 0 (2 * π) ∧ alt φ ℓ (cos δ * cos α) (cos δ * sin α) (sin δ) θ < 0}

/-- The zodiac point of longitude `l` rises at `θ`. -/
def EclRises (ε φ ℓ l θ : ℝ) : Prop := Rises φ ℓ (cos l) (cos ε * sin l) (sin ε * sin l) θ

/-- The zodiac arc from longitude `a` to longitude `e` takes time `t` to rise. -/
def RiseTime (ε φ ℓ a e t : ℝ) : Prop :=
  0 < t ∧ (∃ θ, EclRises ε φ ℓ a θ ∧ EclRises ε φ ℓ e (θ + t)) ∧
    ∀ θ s, EclRises ε φ ℓ a θ → EclRises ε φ ℓ e (θ + s) → 0 < s → t ≤ s

abbrev Sp := EuclideanSpace ℝ (Fin 3)

/-- A plane: an affine subspace of dimension 2. -/
def IsPlane (P : AffineSubspace ℝ Sp) : Prop := Module.finrank ℝ P.direction = 2

/-- The section of the sphere (centre `c`, radius `r`) by `P` is the circle in `P` with centre `o`
and radius `ρ`. -/
def IsSection (c : Sp) (r : ℝ) (P : AffineSubspace ℝ Sp) (o : Sp) (ρ : ℝ) : Prop :=
  o ∈ P ∧ 0 < ρ ∧ ∀ x ∈ P, (dist x c = r ↔ dist x o = ρ)

/-- The perpendicular from `c` to the plane `P` falls at `f`. -/
def IsFoot (c : Sp) (P : AffineSubspace ℝ Sp) (f : Sp) : Prop :=
  f ∈ P ∧ ∀ v ∈ P.direction, inner ℝ (c - f) v = 0

/-- `h` passes from negative to positive at `t`. -/
private def SUp (h : ℝ → ℝ) (t : ℝ) : Prop :=
  h t = 0 ∧ ∃ δ > 0, (∀ s ∈ Set.Ioo (t - δ) t, h s < 0) ∧ ∀ s ∈ Set.Ioo t (t + δ), 0 < h s

/-- `h` passes from positive to negative at `t`. -/
private def SDown (h : ℝ → ℝ) (t : ℝ) : Prop :=
  h t = 0 ∧ ∃ δ > 0, (∀ s ∈ Set.Ioo (t - δ) t, 0 < h s) ∧ ∀ s ∈ Set.Ioo t (t + δ), h s < 0

/-! The moving Sun (c40): longitude `l0 + μ t` at time `t`, place `spinV t (eclV ε (l0 + μ t))` in
the observer's frame (first coordinate toward the meridian, second east, third the north pole),
altitude `cos φ * first + sin φ * third`; it rises (sets) when the altitude passes from negative to
positive (positive to negative); a day runs from a rising to the next setting with the Sun above in
between. -/

private noncomputable def eclV (ε l : ℝ) : Fin 3 → ℝ := ![cos l, sin l * cos ε, sin l * sin ε]

private noncomputable def spinV (t : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![cos t * p 0 + sin t * p 1, -sin t * p 0 + cos t * p 1, p 2]

private noncomputable def sPos (ε l0 μ t : ℝ) : Fin 3 → ℝ := spinV t (eclV ε (l0 + μ * t))

private noncomputable def sHgt (ε φ l0 μ t : ℝ) : ℝ :=
  cos φ * sPos ε l0 μ t 0 + sin φ * sPos ε l0 μ t 2

private def SDay (ε φ l0 μ a b : ℝ) : Prop :=
  a < b ∧ SUp (sHgt ε φ l0 μ) a ∧ SDown (sHgt ε φ l0 μ) b ∧ ∀ s ∈ Set.Ioo a b, 0 < sHgt ε φ l0 μ s

/-! ### Lemmas -/

lemma rp_aux {x y w₁ w₂ : ℝ} (hG : x * cos w₁ + y * sin w₁ = x * cos w₂ + y * sin w₂)
    (e₁ : 0 < y * cos w₁ - x * sin w₁) (e₂ : 0 < y * cos w₂ - x * sin w₂) :
    ∃ k : ℤ, (k : ℝ) * (2 * π) = w₁ - w₂ := by
  have i1 : (x * cos w₁ + y * sin w₁) ^ 2 + (y * cos w₁ - x * sin w₁) ^ 2 = x ^ 2 + y ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * sin_sq_add_cos_sq w₁
  have i2 : (x * cos w₂ + y * sin w₂) ^ 2 + (y * cos w₂ - x * sin w₂) ^ 2 = x ^ 2 + y ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * sin_sq_add_cos_sq w₂
  have hE : y * cos w₁ - x * sin w₁ = y * cos w₂ - x * sin w₂ := by
    have hsq : (y * cos w₁ - x * sin w₁) ^ 2 = (y * cos w₂ - x * sin w₂) ^ 2 := by
      rw [hG] at i1; linarith
    exact (pow_left_inj₀ e₁.le e₂.le two_ne_zero).1 hsq
  have i3 : (x * cos w₁ + y * sin w₁) * (x * cos w₂ + y * sin w₂)
      + (y * cos w₁ - x * sin w₁) * (y * cos w₂ - x * sin w₂) = (x ^ 2 + y ^ 2) * cos (w₁ - w₂) := by
    rw [cos_sub]; ring
  rw [hG, hE] at i3
  have hpos : 0 < x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x * cos w₂ + y * sin w₂)]
  have : (x ^ 2 + y ^ 2) * cos (w₁ - w₂) = (x ^ 2 + y ^ 2) * 1 := by linear_combination i2 - i3
  have hc := mul_left_cancel₀ hpos.ne' this
  exact (cos_eq_one_iff _).1 hc

/-- Two risings of the same point differ by whole days. -/
lemma rise_period {φ ℓ x y z θ₁ θ₂ : ℝ} (hφ : 0 < cos φ) (h₁ : Rises φ ℓ x y z θ₁)
    (h₂ : Rises φ ℓ x y z θ₂) : ∃ k : ℤ, (k : ℝ) * (2 * π) = θ₁ - θ₂ := by
  obtain ⟨a1, e1⟩ := h₁
  obtain ⟨a2, e2⟩ := h₂
  simp only [alt, east] at a1 a2 e1 e2
  have hG : x * cos (θ₁ + ℓ) + y * sin (θ₁ + ℓ) = x * cos (θ₂ + ℓ) + y * sin (θ₂ + ℓ) :=
    mul_left_cancel₀ hφ.ne' (by linarith)
  obtain ⟨k, hk⟩ := rp_aux hG e1 e2
  exact ⟨k, by rw [hk]; ring⟩

lemma sets_iff {φ ℓ x y z θ : ℝ} : Sets φ ℓ x y z θ ↔ Rises φ ℓ (-x) (-y) (-z) θ := by
  simp only [Sets, Rises, alt, east]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma vol_eq (f : ℝ → ℝ) (hf : ∀ θ, f (θ + π) = - f θ) :
    volume {θ : ℝ | θ ∈ Set.Ico 0 (2 * π) ∧ 0 < f θ}
      = volume {θ : ℝ | θ ∈ Set.Ico 0 (2 * π) ∧ f θ < 0} := by
  have hπ := pi_pos
  set A := {θ : ℝ | θ ∈ Set.Ico 0 (2 * π) ∧ 0 < f θ}
  set B := {θ : ℝ | θ ∈ Set.Ico 0 (2 * π) ∧ f θ < 0}
  have hA := measure_inter_add_sdiff (μ := volume) A (measurableSet_Iio (a := π))
  have hB := measure_inter_add_sdiff (μ := volume) B (measurableSet_Iio (a := π))
  have e1 : B ∩ Set.Iio π = (fun θ => θ + π) ⁻¹' (A \ Set.Iio π) := by
    ext θ
    simp only [A, B, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_Ico, Set.mem_Iio, not_lt]
    rw [hf θ]
    constructor <;> rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ <;>
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  have e2 : B \ Set.Iio π = (fun θ => θ + -π) ⁻¹' (A ∩ Set.Iio π) := by
    ext θ
    have h := hf (θ + -π)
    rw [show θ + -π + π = θ by ring] at h
    simp only [A, B, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_Ico, Set.mem_Iio, not_lt]
    constructor <;> rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ <;>
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  rw [← hA, ← hB, e1, e2, measure_preimage_add_right, measure_preimage_add_right, add_comm]

lemma day_lt (C₁ D₁ C₂ D₂ k₁ k₂ c : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hk₁ : k₁ = -D₁ / C₁) (hk₂ : k₂ = -D₂ / C₂) (h₁ : -1 < k₁) (h₁₂ : k₁ < k₂) (h₂ : k₂ < 1) :
    volume {θ : ℝ | θ ∈ Set.Ico 0 (2 * π) ∧ 0 < C₂ * cos (θ + c) + D₂}
      < volume {θ : ℝ | θ ∈ Set.Ico 0 (2 * π) ∧ 0 < C₁ * cos (θ + c) + D₁} := by
  have hπ := pi_pos
  have p1 : ∀ v, 0 < C₁ * cos v + D₁ ↔ k₁ < cos v := by
    intro v; rw [hk₁, div_lt_iff₀ hC₁, mul_comm]; constructor <;> intro h <;> linarith
  have p2 : ∀ v, 0 < C₂ * cos v + D₂ ↔ k₂ < cos v := by
    intro v; rw [hk₂, div_lt_iff₀ hC₂, mul_comm]; constructor <;> intro h <;> linarith
  set S := {θ : ℝ | θ ∈ Set.Ico 0 (2 * π) ∧ 0 < C₂ * cos (θ + c) + D₂}
  set N := {θ : ℝ | θ ∈ Set.Ico 0 (2 * π) ∧ 0 < C₁ * cos (θ + c) + D₁}
  set m := (k₁ + k₂) / 2
  set t₀ := arccos m - c
  have hc0 : cos (t₀ + c) = m := by
    rw [show t₀ + c = arccos m by simp [t₀]]
    exact cos_arccos (by simp only [m]; linarith) (by simp only [m]; linarith)
  obtain ⟨t₁, ht₁def⟩ : ∃ t₁, t₁ = toIcoMod two_pi_pos 0 t₀ := ⟨_, rfl⟩
  have ht₁ : t₁ ∈ Set.Ico 0 (0 + 2 * π) := ht₁def ▸ toIcoMod_mem_Ico two_pi_pos 0 t₀
  have hc1 : cos (t₁ + c) = m := by
    rw [ht₁def, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul,
      show t₀ - (toIcoDiv two_pi_pos 0 t₀ : ℝ) * (2 * π) + c
        = (t₀ + c) - (toIcoDiv two_pi_pos 0 t₀ : ℝ) * (2 * π) by ring, cos_sub_int_mul_two_pi, hc0]
  set V := {θ : ℝ | k₁ < cos (θ + c)} ∩ {θ : ℝ | cos (θ + c) < k₂}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
  have ht₁V : t₁ ∈ V := ⟨by show k₁ < cos (t₁ + c); rw [hc1]; simp only [m]; linarith,
    by show cos (t₁ + c) < k₂; rw [hc1]; simp only [m]; linarith⟩
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hV t₁ ht₁V
  set b := min (t₁ + η) (2 * π)
  have hb : t₁ < b := lt_min (by linarith) (by simp at ht₁; linarith [ht₁.2])
  set I := Set.Ioo t₁ b
  have hIV : ∀ θ ∈ I, θ ∈ V := by
    intro θ hθ
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := hθ.2; have := min_le_left (t₁ + η) (2 * π)
    constructor <;> linarith [hθ.1]
  have hdisj : Disjoint S I := by
    rw [Set.disjoint_left]
    intro θ hS hI
    have h1 := (p2 _).1 hS.2
    have h2 := (hIV θ hI).2
    simp only [Set.mem_ofPred_eq] at h2
    linarith
  have hsub : S ∪ I ⊆ N := by
    intro θ hθ
    rcases hθ with hS | hI
    · exact ⟨hS.1, (p1 _).2 (lt_trans h₁₂ ((p2 _).1 hS.2))⟩
    · have h0 := ht₁.1
      have h3 := hI.1
      have h4 := hI.2
      have h5 := min_le_right (t₁ + η) (2 * π)
      exact ⟨⟨by linarith, by linarith⟩, (p1 _).2 (hIV θ hI).1⟩
  have hfin : volume S ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := volume (Set.Ico (0 : ℝ) (2 * π)))
    · rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
    · exact measure_mono (fun θ hθ => hθ.1)
  have hI0 : volume I ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  calc volume S < volume S + volume I := ENNReal.lt_add_right hfin hI0
    _ = volume (S ∪ I) := (measure_union hdisj measurableSet_Ioo).symm
    _ ≤ volume N := measure_mono hsub

lemma shift_aux (C₁ D₁ C₂ D₂ k₁ k₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hk₁ : k₁ = -D₁ / C₁) (hk₂ : k₂ = -D₂ / C₂) (h₁ : -1 < k₁) (h₁₂ : k₁ < k₂) (h₂ : k₂ < 1) :
    ∃ x, 0 < x ∧ ∀ u,
      ((C₂ * cos u + D₂ = 0 ∧ sin u < 0) ↔ (C₁ * cos (u - x) + D₁ = 0 ∧ sin (u - x) < 0)) ∧
      ((C₂ * cos u + D₂ = 0 ∧ 0 < sin u) ↔ (C₁ * cos (u + x) + D₁ = 0 ∧ 0 < sin (u + x))) := by
  have e1 : ∀ v, C₁ * cos v + D₁ = 0 ↔ cos v = k₁ := by
    intro v; rw [hk₁, eq_div_iff hC₁.ne', mul_comm]; constructor <;> intro h <;> linarith
  have e2 : ∀ v, C₂ * cos v + D₂ = 0 ↔ cos v = k₂ := by
    intro v; rw [hk₂, eq_div_iff hC₂.ne', mul_comm]; constructor <;> intro h <;> linarith
  set s₁ := √(1 - k₁ ^ 2)
  set s₂ := √(1 - k₂ ^ 2)
  have hs₁ : 0 < s₁ := Real.sqrt_pos.2 (by nlinarith)
  have hs₂ : 0 < s₂ := Real.sqrt_pos.2 (by nlinarith)
  have q₁ : k₁ ^ 2 + s₁ ^ 2 = 1 := by rw [Real.sq_sqrt (by nlinarith)]; ring
  have q₂ : k₂ ^ 2 + s₂ ^ 2 = 1 := by rw [Real.sq_sqrt (by nlinarith)]; ring
  have hx : arccos k₂ < arccos k₁ := arccos_lt_arccos h₁.le h₁₂ h₂.le
  set x := arccos k₁ - arccos k₂
  have hcx : cos x = k₁ * k₂ + s₁ * s₂ := by
    simp only [x, cos_sub, cos_arccos (by linarith : (-1:ℝ) ≤ k₁) (by linarith),
      cos_arccos (by linarith : (-1:ℝ) ≤ k₂) (by linarith), sin_arccos, s₁, s₂]
  have hsx : sin x = s₁ * k₂ - k₁ * s₂ := by
    simp only [x, sin_sub, cos_arccos (by linarith : (-1:ℝ) ≤ k₁) (by linarith),
      cos_arccos (by linarith : (-1:ℝ) ≤ k₂) (by linarith), sin_arccos, s₁, s₂]
  -- the sine of a point with given cosine and given sign
  have sgn : ∀ v k s, cos v = k → k ^ 2 + s ^ 2 = 1 → 0 < s → (sin v < 0 → sin v = -s) ∧
      (0 < sin v → sin v = s) := by
    intro v k s hc hq hs
    have hsq : sin v ^ 2 = s ^ 2 := by
      have := sin_sq_add_cos_sq v; rw [hc] at this; linarith
    have hm : (sin v + s) * (sin v - s) = 0 := by linear_combination hsq
    constructor
    · intro hneg
      rcases mul_eq_zero.1 hm with h | h
      · linarith
      · linarith
    · intro hpos
      rcases mul_eq_zero.1 hm with h | h
      · linarith
      · linarith
  refine ⟨x, by simp only [x]; linarith, fun u => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨ha, hb⟩
    have hc := (e2 u).1 ha
    have hs := (sgn u k₂ s₂ hc q₂ hs₂).1 hb
    refine ⟨(e1 _).2 ?_, ?_⟩
    · rw [cos_sub, hc, hs, hcx, hsx]; linear_combination k₁ * q₂
    · rw [sin_sub, hc, hs, hcx, hsx]; nlinarith
  · rintro ⟨ha, hb⟩
    have hc := (e1 _).1 ha
    have hs := (sgn _ k₁ s₁ hc q₁ hs₁).1 hb
    have hu : u = (u - x) + x := by ring
    refine ⟨(e2 _).2 ?_, ?_⟩
    · rw [hu, cos_add, hc, hs, hcx, hsx]; linear_combination k₂ * q₁
    · rw [hu, sin_add, hc, hs, hcx, hsx]; nlinarith
  · rintro ⟨ha, hb⟩
    have hc := (e2 u).1 ha
    have hs := (sgn u k₂ s₂ hc q₂ hs₂).2 hb
    refine ⟨(e1 _).2 ?_, ?_⟩
    · rw [cos_add, hc, hs, hcx, hsx]; linear_combination k₁ * q₂
    · rw [sin_add, hc, hs, hcx, hsx]; nlinarith
  · rintro ⟨ha, hb⟩
    have hc := (e1 _).1 ha
    have hs := (sgn _ k₁ s₁ hc q₁ hs₁).2 hb
    have hu : u = (u + x) - x := by ring
    refine ⟨(e2 _).2 ?_, ?_⟩
    · rw [hu, cos_sub, hc, hs, hcx, hsx]; linear_combination k₂ * q₁
    · rw [hu, sin_sub, hc, hs, hcx, hsx]; nlinarith

lemma starAlt (φ ℓ δ α θ : ℝ) : alt φ ℓ (cos δ * cos α) (cos δ * sin α) (sin δ) θ
    = cos φ * cos δ * cos (θ + (ℓ - α)) + sin φ * sin δ := by
  simp only [alt]; rw [show θ + (ℓ - α) = (θ + ℓ) - α by ring, cos_sub]; ring

lemma starEast (ℓ δ α θ : ℝ) : east ℓ (cos δ * cos α) (cos δ * sin α) θ
    = -(cos δ * sin (θ + (ℓ - α))) := by
  simp only [east]; rw [show θ + (ℓ - α) = (θ + ℓ) - α by ring, sin_sub]; ring

lemma starRises_iff {φ ℓ δ α θ : ℝ} (hδ : 0 < cos δ) : StarRises φ ℓ δ α θ ↔
    (cos φ * cos δ * cos (θ + (ℓ - α)) + sin φ * sin δ = 0 ∧ sin (θ + (ℓ - α)) < 0) := by
  simp only [StarRises, Rises, starAlt, starEast]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
  · by_contra h; push_neg at h; nlinarith [mul_nonneg hδ.le h]
  · nlinarith [mul_pos hδ (neg_pos.2 h2)]

lemma starSets_iff {φ ℓ δ α θ : ℝ} (hδ : 0 < cos δ) : StarSets φ ℓ δ α θ ↔
    (cos φ * cos δ * cos (θ + (ℓ - α)) + sin φ * sin δ = 0 ∧ 0 < sin (θ + (ℓ - α))) := by
  simp only [StarSets, Sets, starAlt, starEast]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
  · by_contra h; push_neg at h; nlinarith [mul_nonneg hδ.le (neg_nonneg.2 h)]
  · nlinarith [mul_pos hδ h2]

lemma pair {φ₁ φ₂ ℓ δ α : ℝ} (hc₁ : 0 < cos φ₁) (hc₂ : 0 < cos φ₂) (hδ : 0 < cos δ)
    (h₁ : -1 < -(sin φ₁ * sin δ) / (cos φ₁ * cos δ))
    (h₁₂ : -(sin φ₁ * sin δ) / (cos φ₁ * cos δ) < -(sin φ₂ * sin δ) / (cos φ₂ * cos δ))
    (h₂ : -(sin φ₂ * sin δ) / (cos φ₂ * cos δ) < 1) :
    dayTime φ₂ ℓ δ α < dayTime φ₁ ℓ δ α ∧ ∃ x, 0 < x ∧
      (∀ θ, StarRises φ₂ ℓ δ α θ ↔ StarRises φ₁ ℓ δ α (θ - x)) ∧
      (∀ θ, StarSets φ₂ ℓ δ α θ ↔ StarSets φ₁ ℓ δ α (θ + x)) := by
  refine ⟨?_, ?_⟩
  · unfold dayTime; simp only [starAlt]
    exact day_lt _ _ _ _ _ _ _ (mul_pos hc₁ hδ) (mul_pos hc₂ hδ) rfl rfl h₁ h₁₂ h₂
  · obtain ⟨x, hx, hu⟩ := shift_aux _ _ _ _ _ _ (mul_pos hc₁ hδ) (mul_pos hc₂ hδ) rfl rfl h₁ h₁₂ h₂
    refine ⟨x, hx, fun θ => ?_, fun θ => ?_⟩
    · rw [starRises_iff hδ, starRises_iff hδ, show θ - x + (ℓ - α) = θ + (ℓ - α) - x by ring]
      exact (hu _).1
    · rw [starSets_iff hδ, starSets_iff hδ, show θ + x + (ℓ - α) = θ + (ℓ - α) + x by ring]
      exact (hu _).2

lemma ecl_shift (ε ℓ l θ : ℝ) : EclRises ε 0 ℓ (l + π) θ ↔ EclRises ε 0 ℓ l (θ - π) := by
  simp only [EclRises, Rises, alt, east]
  rw [show θ - π + ℓ = (θ + ℓ) - π by ring, cos_add_pi, sin_add_pi, cos_sub_pi, sin_sub_pi,
    cos_zero, sin_zero]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma rt_shift {ε ℓ a e t : ℝ} : RiseTime ε 0 ℓ (a + π) (e + π) t ↔ RiseTime ε 0 ℓ a e t := by
  unfold RiseTime
  constructor
  · rintro ⟨ht, ⟨θ, h1, h2⟩, hmin⟩
    refine ⟨ht, ⟨θ - π, (ecl_shift ε ℓ a θ).1 h1, ?_⟩, fun θ' s h1' h2' hs => ?_⟩
    · have := (ecl_shift ε ℓ e (θ + t)).1 h2
      rw [show θ + t - π = θ - π + t by ring] at this; exact this
    · have k1 : EclRises ε 0 ℓ (a + π) (θ' + π) :=
        (ecl_shift ε ℓ a (θ' + π)).2 (by rw [add_sub_cancel_right]; exact h1')
      have k2 : EclRises ε 0 ℓ (e + π) (θ' + π + s) :=
        (ecl_shift ε ℓ e (θ' + π + s)).2 (by rw [show θ' + π + s - π = θ' + s by ring]; exact h2')
      exact hmin (θ' + π) s k1 k2 hs
  · rintro ⟨ht, ⟨θ, h1, h2⟩, hmin⟩
    have k1 : EclRises ε 0 ℓ (a + π) (θ + π) :=
      (ecl_shift ε ℓ a (θ + π)).2 (by rw [add_sub_cancel_right]; exact h1)
    have k2 : EclRises ε 0 ℓ (e + π) (θ + π + t) :=
      (ecl_shift ε ℓ e (θ + π + t)).2 (by rw [show θ + π + t - π = θ + t by ring]; exact h2)
    refine ⟨ht, ⟨θ + π, k1, k2⟩, fun θ' s h1' h2' hs => ?_⟩
    have k3 := (ecl_shift ε ℓ a θ').1 h1'
    have k4 := (ecl_shift ε ℓ e (θ' + s)).1 h2'
    rw [show θ' + s - π = θ' - π + s by ring] at k4
    exact hmin (θ' - π) s k3 k4 hs

lemma semicircle_time {ε ℓ a t : ℝ} (h : RiseTime ε 0 ℓ a (a + π) t) : t = π := by
  obtain ⟨ht, ⟨θ, h1, h2⟩, hmin⟩ := h
  have hπ := pi_pos
  have h2' := (ecl_shift ε ℓ a (θ + t)).1 h2
  have hle : t ≤ π :=
    hmin θ π h1 ((ecl_shift ε ℓ a (θ + π)).2 (by rw [add_sub_cancel_right]; exact h1)) hπ
  unfold EclRises at h1 h2'
  obtain ⟨k, hk⟩ := rise_period (by simp : (0 : ℝ) < cos 0) h2' h1
  have hk1 : (k : ℝ) ≤ 0 := by nlinarith
  have hk2 : (-1 : ℝ) < k := by nlinarith
  have hk1' : k ≤ 0 := by exact_mod_cast hk1
  have hk2' : -1 < k := by exact_mod_cast hk2
  have : k = 0 := by omega
  subst this
  simp at hk; linarith

/-! Spherics -/

lemma pyth {c f x : Sp} {P : AffineSubspace ℝ Sp} (hf : IsFoot c P f) (hx : x ∈ P) :
    dist x c ^ 2 = dist x f ^ 2 + dist f c ^ 2 := by
  have hv : x - f ∈ P.direction := by
    rw [← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction hx hf.1
  have h0 : inner ℝ (x - f) (f - c) = 0 := by
    rw [← neg_sub c f, inner_neg_right, real_inner_comm, hf.2 _ hv, neg_zero]
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, show x - c = (x - f) + (f - c) by abel,
    norm_add_sq_real, h0]
  ring

lemma foot_exists (c : Sp) {P : AffineSubspace ℝ Sp} {q : Sp} (hq : q ∈ P) : ∃ f, IsFoot c P f := by
  refine ⟨P.direction.starProjection (c - q) + q, ?_, ?_⟩
  · have := AffineSubspace.vadd_mem_of_mem_direction
      (P.direction.starProjection_apply_mem (c - q)) hq
    simpa [vadd_eq_add] using this
  · intro v hv
    have hm := Submodule.sub_starProjection_mem_orthogonal (K := P.direction) (c - q)
    have e : c - (P.direction.starProjection (c - q) + q)
        = (c - q) - P.direction.starProjection (c - q) := by abel
    rw [e]
    exact (Submodule.mem_orthogonal' _ _).1 hm v hv

lemma centre_unique {P : AffineSubspace ℝ Sp} {o f : Sp} {ρ D : ℝ} (ho : o ∈ P) (hf : f ∈ P)
    (hρ : 0 < ρ) (h : ∀ x ∈ P, dist x o = ρ → dist x f ^ 2 = D) : o = f := by
  by_contra hne
  have hw0 : o - f ≠ 0 := sub_ne_zero.2 hne
  have hwn : 0 < ‖o - f‖ := norm_pos_iff.2 hw0
  have hwd : o - f ∈ P.direction := by
    rw [← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction ho hf
  set t := ρ / ‖o - f‖
  have ht : 0 < t := div_pos hρ hwn
  have htw : t * ‖o - f‖ = ρ := div_mul_cancel₀ ρ hwn.ne'
  have mem : ∀ s : ℝ, s • (o - f) + o ∈ P := fun s => by
    have := AffineSubspace.vadd_mem_of_mem_direction (P.direction.smul_mem s hwd) ho
    simpa [vadd_eq_add] using this
  have d1 : dist (t • (o - f) + o) o = ρ := by
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht, htw]
  have d2 : dist ((-t) • (o - f) + o) o = ρ := by
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht, htw]
  have e1 := h _ (mem t) d1
  have e2 := h _ (mem (-t)) d2
  have f1 : dist (t • (o - f) + o) f = (t + 1) * ‖o - f‖ := by
    rw [dist_eq_norm, show t • (o - f) + o - f = (t + 1) • (o - f) by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have f2 : dist ((-t) • (o - f) + o) f = |1 - t| * ‖o - f‖ := by
    rw [dist_eq_norm, show (-t) • (o - f) + o - f = (1 - t) • (o - f) by module, norm_smul,
      Real.norm_eq_abs]
  rw [f1] at e1
  rw [f2, mul_pow, sq_abs] at e2
  have : ((t + 1) * ‖o - f‖) ^ 2 = (1 - t) ^ 2 * ‖o - f‖ ^ 2 := by rw [e1, e2]
  nlinarith [mul_pos ht (mul_pos hwn hwn)]

lemma point_on_circle {P : AffineSubspace ℝ Sp} (hP : IsPlane P) {o : Sp} (ho : o ∈ P) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ x ∈ P, dist x o = ρ := by
  have hne : P.direction ≠ ⊥ := by
    intro h; unfold IsPlane at hP; rw [h, finrank_bot] at hP; norm_num at hP
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  refine ⟨(ρ / ‖v‖) • v + o, ?_, ?_⟩
  · simpa [vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction (P.direction.smul_mem (ρ / ‖v‖) hv) ho
  · rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hρ hvn), div_mul_cancel₀ ρ hvn.ne']

lemma foot_eq_centre {c : Sp} {r : ℝ} {P : AffineSubspace ℝ Sp} {o : Sp} {ρ : ℝ} {f : Sp}
    (hs : IsSection c r P o ρ) (hf : IsFoot c P f) : f = o := by
  refine (centre_unique hs.1 hf.1 hs.2.1 (D := r ^ 2 - dist f c ^ 2) ?_).symm
  intro x hx hxo
  have h1 := (hs.2.2 x hx).2 hxo
  have hp := pyth hf hx
  rw [h1] at hp; linarith

lemma radius_sq {c : Sp} {r : ℝ} {P : AffineSubspace ℝ Sp} {o : Sp} {ρ : ℝ} {f : Sp}
    (hP : IsPlane P) (hs : IsSection c r P o ρ) (hf : IsFoot c P f) :
    ρ ^ 2 + dist c f ^ 2 = r ^ 2 := by
  have hfo := foot_eq_centre hs hf
  obtain ⟨x, hx, hxo⟩ := point_on_circle hP hs.1 hs.2.1
  have hxc := (hs.2.2 x hx).2 hxo
  have hp := pyth hf hx
  rw [hfo] at hp ⊢
  rw [hxc, hxo] at hp
  rw [dist_comm]; linarith

lemma touch_perp {c : Sp} {r : ℝ} {P : AffineSubspace ℝ Sp} {A : Sp} (hr : 0 < r)
    (hno : ∀ x ∈ P, r ≤ dist x c) (hAP : A ∈ P) (hAr : dist A c = r) :
    ∀ v ∈ P.direction, inner ℝ (A - c) v = 0 := by
  intro v hv
  have key : ∀ t : ℝ, 0 ≤ 2 * t * inner ℝ (A - c) v + t ^ 2 * ‖v‖ ^ 2 := by
    intro t
    have hm : t • v + A ∈ P := by
      simpa [vadd_eq_add] using
        AffineSubspace.vadd_mem_of_mem_direction (P.direction.smul_mem t hv) hAP
    have h1 := hno _ hm
    rw [dist_eq_norm, show t • v + A - c = (A - c) + t • v by abel] at h1
    rw [dist_eq_norm] at hAr
    have h2 : r ^ 2 ≤ ‖(A - c) + t • v‖ ^ 2 := by nlinarith
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      hAr] at h2
    linarith
  set w := inner ℝ (A - c) v
  set N := ‖v‖ ^ 2
  have hN : 0 ≤ N := by positivity
  have hN1 : 0 < N + 1 := by linarith
  have hk := key (-w / (N + 1))
  have e : (N + 1) ^ 2 * (2 * (-w / (N + 1)) * w + (-w / (N + 1)) ^ 2 * N) = -(w ^ 2) * (N + 2) := by
    field_simp; ring
  have h3 : 0 ≤ -(w ^ 2) * (N + 2) := by rw [← e]; exact mul_nonneg (sq_nonneg _) hk
  have : w ^ 2 = 0 := by nlinarith [sq_nonneg w, mul_nonneg (sq_nonneg w) hN]
  exact pow_eq_zero_iff two_ne_zero |>.1 this

end Hb

open Hb

/-! ## On Days and Nights -/

/-- theodosius-on-days-and-nights-ii-17. "If the year does not contain whole revolutions, but the part
added to the whole revolutions is commensurable with a revolution, things will not happen in the
same way in the following years, but after some years everything will happen in the same way." -/
def c26 : Prop :=
  ∀ (N : ℕ) (x : ℝ), 0 < x → x < 1 → (∃ q : ℚ, (q : ℝ) = x) →
    ¬ RecursAfter (N + x) 1 ∧ ∃ k : ℕ, 0 < k ∧ RecursAfter (N + x) k

theorem c26_true : c26 := by
  intro N x hx0 hx1 ⟨q, hq⟩
  subst hq
  refine ⟨?_, q.den, q.den_pos, ?_⟩
  · rintro ⟨n, hn⟩
    have h1 : (0 : ℝ) < (n : ℝ) - (N : ℝ) := by push_cast at hn; linarith
    have h2 : (n : ℝ) - (N : ℝ) < 1 := by push_cast at hn; linarith
    have h1' : (0 : ℤ) < n - N := by exact_mod_cast h1
    have h2' : n - N < (1 : ℤ) := by exact_mod_cast h2
    omega
  · refine ⟨q.den * N + q.num, ?_⟩
    have h : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    push_cast; linarith

/-- theodosius-on-days-and-nights-ii-17-cal. "Thus according to Callippus, since the year appears to
him to be 365 days and a fourth part of a revolution besides, since the fourth part is added,
after four years everything will happen in the same way." -/
def c27 : Prop := RecursAfter (365 + 1 / 4) 4

theorem c27_true : c27 := ⟨1461, by norm_num⟩

/-- theodosius-on-days-and-nights-ii-18. "Again according to Meton and Euctemon, since the year
appears to them to be 365 days and five nineteenths of a revolution besides, after nineteen years
everything will be the same." -/
def c28 : Prop := RecursAfter (365 + 5 / 19) 19

theorem c28_true : c28 := ⟨6940, by norm_num⟩

/-- theodosius-on-days-and-nights-ii-19. "If the part added to the whole revolutions is
incommensurable with a revolution, everything will never be the same, that is, the sun will never be
restored to the same place." -/
def c29 : Prop :=
  ∀ (N : ℕ) (x : ℝ), 0 < x → x < 1 → Irrational x → ∀ k : ℕ, 0 < k → ¬ RecursAfter (N + x) k

theorem c29_true : c29 := by
  intro N x _ _ hx k hk ⟨n, hn⟩
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  apply hx
  refine ⟨(n : ℚ) / k - N, ?_⟩
  push_cast
  field_simp
  linarith

/-! ## On Habitations -/

/-- theodosius-on-habitations-1. "For those who live under the north pole, the same hemisphere of the
cosmos is always visible, and the same hemisphere is always hidden; and no star sets or rises for
them, but those in the visible hemisphere are always visible, those in the hidden one always
hidden." (For every star, a point of the unit sphere: above the horizon at one moment means above at
every moment, likewise below; and its altitude never passes from negative to positive or from
positive to negative.) -/
def c30 : Prop :=
  ∀ ℓ x y z, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
    (∀ θ θ', (0 < alt (π / 2) ℓ x y z θ → 0 < alt (π / 2) ℓ x y z θ') ∧
      (alt (π / 2) ℓ x y z θ < 0 → alt (π / 2) ℓ x y z θ' < 0)) ∧
    ∀ θ, ¬ SUp (alt (π / 2) ℓ x y z) θ ∧ ¬ SDown (alt (π / 2) ℓ x y z) θ

theorem c30_true : c30 := by
  intro ℓ x y z _
  have e : alt (π / 2) ℓ x y z = fun _ => z := by
    funext θ; simp only [alt, cos_pi_div_two, sin_pi_div_two, zero_mul, one_mul, zero_add]
  rw [e]
  refine ⟨fun θ θ' => ⟨id, id⟩, fun θ => ⟨?_, ?_⟩⟩
  · rintro ⟨h0, δ, hδ, h1, -⟩
    have := h1 (θ - δ / 2) ⟨by linarith, by linarith⟩
    simp only at h0 this; linarith
  · rintro ⟨h0, δ, hδ, h1, -⟩
    have := h1 (θ - δ / 2) ⟨by linarith, by linarith⟩
    simp only at h0 this; linarith

/-- theodosius-on-habitations-2. "For those who live under the equator all the stars will both set
and rise, and will be borne an equal time above the horizon and below the horizon." (Stars other
than the poles.) -/
def c31 : Prop :=
  ∀ ℓ δ α, -(π / 2) < δ → δ < π / 2 →
    (∃ θ, StarRises 0 ℓ δ α θ) ∧ (∃ θ, StarSets 0 ℓ δ α θ) ∧ dayTime 0 ℓ δ α = nightTime 0 ℓ δ α

theorem c31_true : c31 := by
  intro ℓ δ α h1 h2
  have hδ : 0 < cos δ := cos_pos_of_mem_Ioo ⟨h1, h2⟩
  refine ⟨⟨α - ℓ - π / 2, ?_⟩, ⟨α - ℓ + π / 2, ?_⟩, ?_⟩
  · rw [starRises_iff hδ, show α - ℓ - π / 2 + (ℓ - α) = -(π / 2) by ring]
    simp
  · rw [starSets_iff hδ, show α - ℓ + π / 2 + (ℓ - α) = π / 2 by ring]
    simp
  · unfold dayTime nightTime
    apply vol_eq (fun θ => alt 0 ℓ (cos δ * cos α) (cos δ * sin α) (sin δ) θ)
    intro θ
    simp only [alt, cos_zero, sin_zero, one_mul, zero_mul, add_zero]
    rw [show θ + π + ℓ = (θ + ℓ) + π by ring, cos_add_pi, sin_add_pi]
    ring

/-- theodosius-on-habitations-3. "For every place on the middle zone the circle of the zodiac at some
time stands upright to the horizon." -/
def c32 : Prop :=
  ∀ ε φ ℓ, 0 < ε → ε < π / 2 → |φ| ≤ ε → ∃ θ, alt φ ℓ 0 (-sin ε) (cos ε) θ = 0

theorem c32_true : c32 := by
  intro ε φ ℓ he1 he2 hφ
  have hπ := pi_pos
  rw [abs_le] at hφ
  set f := fun θ => alt φ ℓ 0 (-sin ε) (cos ε) θ
  have hfc : Continuous f := by simp only [f, alt]; fun_prop
  have hfa : f (-(π / 2) - ℓ) = sin (φ + ε) := by
    simp only [f, alt]
    rw [show -(π / 2) - ℓ + ℓ = -(π / 2) by ring, cos_neg, sin_neg, cos_pi_div_two,
      sin_pi_div_two, sin_add]
    ring
  have hfb : f (π / 2 - ℓ) = -sin (ε - φ) := by
    simp only [f, alt]
    rw [show π / 2 - ℓ + ℓ = π / 2 by ring, cos_pi_div_two, sin_pi_div_two, sin_sub]
    ring
  have ha : 0 ≤ f (-(π / 2) - ℓ) := by
    rw [hfa]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hb : f (π / 2 - ℓ) ≤ 0 := by
    rw [hfb, neg_nonpos]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' (by linarith : -(π / 2) - ℓ ≤ π / 2 - ℓ)
    hfc.continuousOn ⟨hb, ha⟩
  exact ⟨θ, hθ⟩

/-- theodosius-on-habitations-4. "For those for whom the point at the zenith is as far from the pole
as the tropic is from the equator, six signs set and rise at the same time." (At some moment the
whole zodiac lies in the horizon.) -/
def c33 : Prop :=
  ∀ ε ℓ, 0 < ε → ε < π / 2 →
    ∃ θ, ∀ l, alt (π / 2 - ε) ℓ (cos l) (cos ε * sin l) (sin ε * sin l) θ = 0

theorem c33_true : c33 := by
  intro ε ℓ _ _
  refine ⟨-(π / 2) - ℓ, fun l => ?_⟩
  simp only [alt]
  rw [show -(π / 2) - ℓ + ℓ = -(π / 2) by ring, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two,
    cos_pi_div_two_sub, sin_pi_div_two_sub]
  ring

/-- theodosius-on-habitations-5. "For those who live under the equator, when the circle of the
zodiac touches the tropics at the horizon, the meridian bisects the semicircle of the zodiac above
the earth, and the zodiac then stands upright to the horizon." (Hypothesis: the solstitial point,
longitude `π/2`, is on the horizon. Conclusions: the pole of the zodiac is on the horizon, and the
equinoctial points, the midpoints between the solstices, lie in the meridian plane.) -/
def c34 : Prop :=
  ∀ ε ℓ θ, 0 < ε → ε < π / 2 →
    alt 0 ℓ (cos (π / 2)) (cos ε * sin (π / 2)) (sin ε * sin (π / 2)) θ = 0 →
    alt 0 ℓ 0 (-sin ε) (cos ε) θ = 0 ∧ east ℓ (cos 0) (cos ε * sin 0) θ = 0 ∧
      east ℓ (cos π) (cos ε * sin π) θ = 0

theorem c34_true : c34 := by
  intro ε ℓ θ he1 he2 h
  have hc : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, he2⟩
  simp only [alt, east, cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two, cos_pi, sin_pi] at h ⊢
  have hs : sin (θ + ℓ) = 0 := by
    have : cos ε * sin (θ + ℓ) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hc.ne'
  rw [hs]
  refine ⟨by ring, by ring, by ring⟩

/-- theodosius-on-habitations-6. "For those who live under the equator all the semicircles of the
zodiac rise in equal time, and likewise the opposite arcs." -/
def c35 : Prop :=
  ∀ ε ℓ, 0 < ε → ε < π / 2 →
    (∀ a a' t t', RiseTime ε 0 ℓ a (a + π) t → RiseTime ε 0 ℓ a' (a' + π) t' → t = t') ∧
    (∀ a e t t', RiseTime ε 0 ℓ a e t → RiseTime ε 0 ℓ (a + π) (e + π) t' → t = t')

theorem c35_true : c35 := by
  intro ε ℓ _ _
  refine ⟨fun a a' t t' h h' => by rw [semicircle_time h, semicircle_time h'], ?_⟩
  intro a e t t' h h'
  have h'' := rt_shift.1 h'
  exact le_antisymm
    (by obtain ⟨θ, h1, h2⟩ := h''.2.1; exact h.2.2 θ t' h1 h2 h''.1)
    (by obtain ⟨θ, h1, h2⟩ := h.2.1; exact h''.2.2 θ t h1 h2 h.1)

/-- theodosius-on-habitations-7. "For those whose horizons differ only in this, that they lie more
toward the east, the fixed stars neither rise together nor set together, but by as much as they rise
earlier for those who live toward the east, by so much they also set earlier." (Longitudes `ℓ` and
`ℓ' = ℓ + d`, `0 < d < π`.) -/
def c36 : Prop :=
  ∀ φ ℓ ℓ' δ α, -(π / 2) < φ → φ < π / 2 → 0 < ℓ' - ℓ → ℓ' - ℓ < π →
    (∀ θ, StarRises φ ℓ δ α θ → ¬ StarRises φ ℓ' δ α θ) ∧
    (∀ θ, StarSets φ ℓ δ α θ → ¬ StarSets φ ℓ' δ α θ) ∧
    (∀ θ, StarRises φ ℓ δ α θ ↔ StarRises φ ℓ' δ α (θ - (ℓ' - ℓ))) ∧
    (∀ θ, StarSets φ ℓ δ α θ ↔ StarSets φ ℓ' δ α (θ - (ℓ' - ℓ)))

theorem c36_true : c36 := by
  intro φ ℓ ℓ' δ α h1 h2 hd1 hd2
  have hφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hπ := pi_pos
  have shR : ∀ x y z θ, Rises φ ℓ x y z θ ↔ Rises φ ℓ' x y z (θ - (ℓ' - ℓ)) := by
    intro x y z θ
    simp only [Rises, alt, east]
    rw [show θ - (ℓ' - ℓ) + ℓ' = θ + ℓ by ring]
  have shS : ∀ x y z θ, Sets φ ℓ x y z θ ↔ Sets φ ℓ' x y z (θ - (ℓ' - ℓ)) := by
    intro x y z θ
    simp only [Sets, alt, east]
    rw [show θ - (ℓ' - ℓ) + ℓ' = θ + ℓ by ring]
  have noint : ∀ k : ℤ, (k : ℝ) * (2 * π) = ℓ' - ℓ → False := by
    intro k hk
    have a1 : (0 : ℝ) < k := by nlinarith
    have a2 : (k : ℝ) < 1 := by nlinarith
    have b1 : (0 : ℤ) < k := by exact_mod_cast a1
    have b2 : k < (1 : ℤ) := by exact_mod_cast a2
    omega
  refine ⟨fun θ hr hr' => ?_, fun θ hs hs' => ?_, fun θ => shR _ _ _ θ, fun θ => shS _ _ _ θ⟩
  · obtain ⟨k, hk⟩ := rise_period hφ hr' ((shR _ _ _ θ).1 hr)
    exact noint k (by rw [hk]; ring)
  · obtain ⟨k, hk⟩ := rise_period hφ (sets_iff.1 hs') (sets_iff.1 ((shS _ _ _ θ).1 hs))
    exact noint k (by rw [hk]; ring)

/-- theodosius-on-habitations-8. "For those who live under the same meridian, the fixed stars which
are between the always-visible circle and the equator are borne a longer time above the horizon for
those who live toward the north than for those toward the south, and by as much as they rise earlier
for those toward the north, by so much they set later; those between the always-hidden circle and
the equator are borne a longer time above the horizon for those toward the south, and by as much as
they rise earlier for those toward the south, by so much they set later; and the stars on the
equator rise and set together." (Latitudes `0 ≤ φS < φN < π/2`, the southern place possibly on
the equator; the circles are the larger always-
visible and always-hidden circles, those of the northern horizon.) -/
def c37 : Prop :=
  ∀ φS φN ℓ, 0 ≤ φS → φS < φN → φN < π / 2 →
    (∀ δ α, 0 < δ → δ < π / 2 - φN →
      dayTime φS ℓ δ α < dayTime φN ℓ δ α ∧ ∃ x, 0 < x ∧
        (∀ θ, StarRises φS ℓ δ α θ ↔ StarRises φN ℓ δ α (θ - x)) ∧
        (∀ θ, StarSets φS ℓ δ α θ ↔ StarSets φN ℓ δ α (θ + x))) ∧
    (∀ δ α, -(π / 2 - φN) < δ → δ < 0 →
      dayTime φN ℓ δ α < dayTime φS ℓ δ α ∧ ∃ x, 0 < x ∧
        (∀ θ, StarRises φN ℓ δ α θ ↔ StarRises φS ℓ δ α (θ - x)) ∧
        (∀ θ, StarSets φN ℓ δ α θ ↔ StarSets φS ℓ δ α (θ + x))) ∧
    (∀ α θ, (StarRises φS ℓ 0 α θ ↔ StarRises φN ℓ 0 α θ) ∧
      (StarSets φS ℓ 0 α θ ↔ StarSets φN ℓ 0 α θ))

theorem c37_true : c37 := by
  intro φS φN ℓ hS hSN hN
  have hπ := pi_pos
  have cS : 0 < cos φS := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cN : 0 < cos φN := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sS : 0 ≤ sin φS := sin_nonneg_of_nonneg_of_le_pi hS (by linarith)
  have sN : 0 < sin φN := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sd : 0 < sin φN * cos φS - cos φN * sin φS := by
    rw [← sin_sub]; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨fun δ α h1 h2 => ?_, fun δ α h1 h2 => ?_, fun α θ => ?_⟩
  · have cd : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have sdl : 0 < sin δ := sin_pos_of_pos_of_lt_pi h1 (by linarith)
    have hsum : 0 < cos φN * cos δ - sin φN * sin δ := by
      rw [← cos_add]; exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    apply pair cN cS cd
    · rw [neg_div, neg_lt_neg_iff, div_lt_one (mul_pos cN cd)]; linarith
    · rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (mul_pos cS cd) (mul_pos cN cd)]
      nlinarith [mul_pos (mul_pos sdl cd) sd]
    · have : 0 ≤ sin φS * sin δ / (cos φS * cos δ) :=
        div_nonneg (mul_nonneg sS sdl.le) (mul_pos cS cd).le
      rw [neg_div]; linarith
  · have cd : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have sdl : sin δ < 0 := by
      have := sin_pos_of_pos_of_lt_pi (by linarith : 0 < -δ) (by linarith)
      rw [sin_neg] at this; linarith
    have hdif : 0 < cos φN * cos δ + sin φN * sin δ := by
      rw [← cos_sub]; exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    apply pair cS cN cd
    · have : 0 ≤ -(sin φS * sin δ) / (cos φS * cos δ) :=
        div_nonneg (by nlinarith) (mul_pos cS cd).le
      linarith
    · rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (mul_pos cN cd) (mul_pos cS cd)]
      nlinarith [mul_pos (mul_pos (neg_pos.2 sdl) cd) sd]
    · have : -1 < sin φN * sin δ / (cos φN * cos δ) := by
        rw [lt_div_iff₀ (mul_pos cN cd)]; linarith
      rw [neg_div]; linarith
  · have h0 : (0 : ℝ) < cos 0 := by simp
    rw [starRises_iff h0, starRises_iff h0, starSets_iff h0, starSets_iff h0]
    simp only [cos_zero, sin_zero, mul_one, mul_zero, add_zero]
    have key : ∀ a b : ℝ, 0 < a → 0 < b → ∀ u : ℝ, (a * u = 0 ↔ b * u = 0) := by
      intro a b ha hb u
      rw [mul_eq_zero, mul_eq_zero]
      simp [ha.ne', hb.ne']
    rw [key _ _ cS cN]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- theodosius-on-habitations-11. "For those whose habitation lies toward the south, the sun is
borne a shorter time above the horizon than for those who live under the north pole, and their day
is shorter." (The Sun moving uniformly, `0 < μ < 1`; every day at a place of latitude `|φ| < π/2`
is shorter than every day under the north pole.) -/
def c40 : Prop :=
  ∀ ε φ l0 μ : ℝ, 0 < ε → ε < π / 2 → 0 < μ → μ < 1 → |φ| < π / 2 →
    ∀ a b a' b', SDay ε φ l0 μ a b → SDay ε (π / 2) l0 μ a' b' → b - a < b' - a'

/-- theodosius-on-habitations-12. "For those for whom the point at the zenith is as far from the
visible pole as the tropic is from the equator, at the summer solstice the time of a night and a day
together is borne above the horizon, and the day is of thirty days; at the winter solstice the time
of a night and a day together is borne below the horizon; and the remaining days have every ratio to
the remaining nights." (Stated: the mathematical clauses. The sun at the summer tropic, declination
`ε`, is never below the horizon in a whole revolution; at the winter tropic, `-ε`, never above; and
for every positive ratio some declination between the tropics gives that ratio of day to night. The
"thirty days" rests on the twilight convention and the sun's motion and is not stated.) -/
def c41 : Prop :=
  ∀ ε ℓ α, 0 < ε → ε < π / 2 →
    (∀ θ, 0 ≤ alt (π / 2 - ε) ℓ (cos ε * cos α) (cos ε * sin α) (sin ε) θ) ∧
    (∀ θ, alt (π / 2 - ε) ℓ (cos (-ε) * cos α) (cos (-ε) * sin α) (sin (-ε)) θ ≤ 0) ∧
    (∀ q : ℝ, 0 < q → ∃ δ, -ε < δ ∧ δ < ε ∧
      dayTime (π / 2 - ε) ℓ δ α = ENNReal.ofReal q * nightTime (π / 2 - ε) ℓ δ α)

/-! ## Spherics -/

/-- theodosius-spherics-i-1. "If a spherical surface is cut by a plane, the line produced on the
surface of the sphere is the circumference of a circle." -/
def c42 : Prop :=
  ∀ (c : Sp) (r : ℝ) (P : AffineSubspace ℝ Sp), 0 < r → IsPlane P → (∃ x ∈ P, dist x c < r) →
    ∃ o ρ, IsSection c r P o ρ

theorem c42_true : c42 := by
  intro c r P hr _ ⟨q, hqP, hqc⟩
  obtain ⟨f, hf⟩ := foot_exists c hqP
  have hp := pyth hf hqP
  have hd : dist f c ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (dist q f), dist_nonneg (x := q) (y := c)]
  refine ⟨f, √(r ^ 2 - dist f c ^ 2), hf.1, Real.sqrt_pos.2 (by linarith), fun x hx => ?_⟩
  have hp2 := pyth hf hx
  constructor
  · intro h
    rw [h] at hp2
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist x f)]
    congr 1; linarith
  · intro h
    have h1 : dist x f ^ 2 = r ^ 2 - dist f c ^ 2 := by rw [h, Real.sq_sqrt (by linarith)]
    have h2 : dist x c ^ 2 = r ^ 2 := by linarith
    exact (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 h2

/-- theodosius-spherics-i-1-por1. "From this it is manifest that a circle through the centre of the
sphere has the same centre as the sphere." -/
def c43 : Prop :=
  ∀ (c : Sp) (r : ℝ) (P : AffineSubspace ℝ Sp) (o : Sp) (ρ : ℝ), 0 < r → IsPlane P → c ∈ P →
    IsSection c r P o ρ → o = c

theorem c43_true : c43 := by
  intro c r P o ρ _ _ hc hs
  exact (foot_eq_centre hs ⟨hc, fun v _ => by simp⟩).symm

/-- theodosius-spherics-i-1-por2. "From this it is manifest that if there is a circle in a sphere,
the perpendicular drawn from the centre of the sphere to it falls on the centre of the circle." -/
def c44 : Prop :=
  ∀ (c : Sp) (r : ℝ) (P : AffineSubspace ℝ Sp) (o : Sp) (ρ : ℝ) (f : Sp), 0 < r → IsPlane P →
    IsSection c r P o ρ → IsFoot c P f → f = o

theorem c44_true : c44 := fun _ _ _ _ _ _ _ _ hs hf => foot_eq_centre hs hf

/-- theodosius-spherics-i-2. "To find the centre of a given sphere." (Following the construction:
cut the sphere by a plane, take the centre `D` of the section, erect the perpendicular to the plane
at `D`, meeting the surface at `E`, `Z`; the midpoint of `EZ` is the centre.) -/
def c45 : Prop :=
  ∀ (c : Sp) (r : ℝ) (P : AffineSubspace ℝ Sp) (o : Sp) (ρ : ℝ) (e z : Sp), 0 < r → IsPlane P →
    IsSection c r P o ρ → dist e c = r → dist z c = r → e ≠ z →
    (∀ v ∈ P.direction, inner ℝ (e - o) v = 0) → (∀ v ∈ P.direction, inner ℝ (z - o) v = 0) →
    midpoint ℝ e z = c

theorem c45_true : c45 := by
  intro c r P o ρ e z _ hP hs he hz hez hpe hpz
  obtain ⟨f, hf⟩ := foot_exists c hs.1
  have hfo := foot_eq_centre hs hf
  subst hfo
  have hK : Module.finrank ℝ (P.direction)ᗮ = 1 := by
    have := P.direction.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at this
    unfold IsPlane at hP
    omega
  have ha : e - f ∈ (P.direction)ᗮ := (Submodule.mem_orthogonal' _ _).2 hpe
  have hb : z - f ∈ (P.direction)ᗮ := (Submodule.mem_orthogonal' _ _).2 hpz
  have hk : c - f ∈ (P.direction)ᗮ := (Submodule.mem_orthogonal' _ _).2 hf.2
  have hwK : e - z ∈ (P.direction)ᗮ := by
    have := (P.direction)ᗮ.sub_mem ha hb
    rwa [sub_sub_sub_cancel_right] at this
  have hw0 : (⟨e - z, hwK⟩ : (P.direction)ᗮ) ≠ 0 := by
    intro h; apply hez
    have := congrArg Subtype.val h
    simpa [sub_eq_zero] using this
  have hspan := (finrank_eq_one_iff_of_ne_zero' _ hw0).1 hK
  obtain ⟨s, hs'⟩ := hspan ⟨e - f, ha⟩
  obtain ⟨m, hm⟩ := hspan ⟨c - f, hk⟩
  have hs'' : s • (e - z) = e - f := by simpa using congrArg Subtype.val hs'
  have hm'' : m • (e - z) = c - f := by simpa using congrArg Subtype.val hm
  have hwn : 0 < ‖e - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hez)
  have d1 : dist e c = |s - m| * ‖e - z‖ := by
    rw [dist_eq_norm, show e - c = (s - m) • (e - z) by rw [sub_smul, hs'', hm'']; abel,
      norm_smul, Real.norm_eq_abs]
  have d2 : dist z c = |s - 1 - m| * ‖e - z‖ := by
    rw [dist_eq_norm, show z - c = (s - 1 - m) • (e - z) by
      rw [sub_smul, sub_smul, one_smul, hs'', hm'']; abel, norm_smul, Real.norm_eq_abs]
  have habs : |s - m| = |s - 1 - m| := by
    have := he.trans hz.symm
    rw [d1, d2] at this
    exact mul_right_cancel₀ hwn.ne' this
  rcases abs_eq_abs.1 habs with h | h
  · linarith
  · have hm2 : m = s - 1 / 2 := by linarith
    have key : (⅟2 : ℝ) • (e + z) - c
        = (e - f - s • (e - z)) - ((c - f) - m • (e - z)) - (m - (s - 1 / 2)) • (e - z) := by
      simp only [invOf_eq_inv]; module
    rw [midpoint_eq_smul_add, ← sub_eq_zero, key, hs'', hm'', hm2]
    simp

/-- theodosius-spherics-i-2-por. "From this it is manifest that if there is a circle in a sphere,
and a straight line is set up from its centre at right angles to its plane, the centre of the sphere
is on the line set up." -/
def c46 : Prop :=
  ∀ (c : Sp) (r : ℝ) (P : AffineSubspace ℝ Sp) (o : Sp) (ρ : ℝ) (L : AffineSubspace ℝ Sp),
    0 < r → IsPlane P → IsSection c r P o ρ → o ∈ L → L.direction = (P.direction)ᗮ → c ∈ L

theorem c46_true : c46 := by
  intro c r P o ρ L _ _ hs hoL hL
  obtain ⟨f, hf⟩ := foot_exists c hs.1
  have hfo := foot_eq_centre hs hf
  subst hfo
  have hmem : c - f ∈ L.direction := by rw [hL]; exact (Submodule.mem_orthogonal' _ _).2 hf.2
  simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hmem hoL

/-- theodosius-spherics-i-3. "A sphere does not touch a plane which does not cut it at more points
than one." -/
def c47 : Prop :=
  ∀ (c : Sp) (r : ℝ) (P : AffineSubspace ℝ Sp), 0 < r → IsPlane P → (∀ x ∈ P, r ≤ dist x c) →
    ((P : Set Sp) ∩ Metric.sphere c r).Subsingleton

theorem c47_true : c47 := by
  intro c r P hr _ hno A ⟨hAP, hAs⟩ B ⟨hBP, hBs⟩
  by_contra hne
  rw [Metric.mem_sphere, dist_eq_norm] at hAs hBs
  have hmP : (1 / 2 : ℝ) • (B - A) + A ∈ P := by
    have hd : B - A ∈ P.direction := by
      rw [← vsub_eq_sub]; exact AffineSubspace.vsub_mem_direction hBP hAP
    simpa [vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction (P.direction.smul_mem (1 / 2) hd) hAP
  have h0 := hno _ hmP
  have h1 : (1 / 2 : ℝ) • (B - A) + A - c = (1 / 2 : ℝ) • ((A - c) + (B - c)) := by module
  rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    at h0
  have hab : (A - c) - (B - c) = A - B := by abel
  have hpos : 0 < ‖A - B‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hpl := parallelogram_law_with_norm ℝ (A - c) (B - c)
  rw [hab, hAs, hBs] at hpl
  nlinarith [norm_nonneg ((A - c) + (B - c))]

/-- theodosius-spherics-i-4. "If a sphere touches a plane which does not cut it, the straight line
joined from the centre of the sphere to the point of contact is perpendicular to the plane." -/
def c48 : Prop :=
  ∀ (c : Sp) (r : ℝ) (P : AffineSubspace ℝ Sp) (A : Sp), 0 < r → IsPlane P →
    (∀ x ∈ P, r ≤ dist x c) → A ∈ P → dist A c = r → ∀ v ∈ P.direction, inner ℝ (A - c) v = 0

theorem c48_true : c48 := fun _ _ _ _ hr _ hno hAP hAr => touch_perp hr hno hAP hAr

/-- theodosius-spherics-i-5. "If a sphere touches a plane which does not cut it, and from the point
of contact a straight line is set up at right angles to the plane, the centre of the sphere will be
on the line set up." -/
def c49 : Prop :=
  ∀ (c : Sp) (r : ℝ) (P : AffineSubspace ℝ Sp) (A : Sp) (L : AffineSubspace ℝ Sp), 0 < r →
    IsPlane P → (∀ x ∈ P, r ≤ dist x c) → A ∈ P → dist A c = r → A ∈ L →
    L.direction = (P.direction)ᗮ → c ∈ L

theorem c49_true : c49 := by
  intro c r P A L hr _ hno hAP hAr hAL hL
  have h := touch_perp hr hno hAP hAr
  have hmem : c - A ∈ L.direction := by
    rw [hL]
    refine (Submodule.mem_orthogonal' _ _).2 fun v hv => ?_
    rw [← neg_sub A c, inner_neg_left, h v hv, neg_zero]
  simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hmem hAL

/-- theodosius-spherics-i-6. "Of the circles in a sphere, those through the centre of the sphere are
greatest; of the others, those equally distant from the centre on either side are equal, and those
farther away are smaller." -/
def c50 : Prop :=
  ∀ (c : Sp) (r : ℝ) (P₁ P₂ : AffineSubspace ℝ Sp) (o₁ o₂ : Sp) (ρ₁ ρ₂ : ℝ) (f₁ f₂ : Sp), 0 < r →
    IsPlane P₁ → IsPlane P₂ → IsSection c r P₁ o₁ ρ₁ → IsSection c r P₂ o₂ ρ₂ →
    IsFoot c P₁ f₁ → IsFoot c P₂ f₂ →
    (c ∈ P₁ → ρ₂ ≤ ρ₁) ∧ (dist c f₁ = dist c f₂ → ρ₁ = ρ₂) ∧ (dist c f₁ < dist c f₂ → ρ₂ < ρ₁)

theorem c50_true : c50 := by
  intro c r P₁ P₂ o₁ o₂ ρ₁ ρ₂ f₁ f₂ _ hP₁ hP₂ hs₁ hs₂ hf₁ hf₂
  have r1 := radius_sq hP₁ hs₁ hf₁
  have r2 := radius_sq hP₂ hs₂ hf₂
  have p1 := hs₁.2.1
  have p2 := hs₂.2.1
  refine ⟨fun hc => ?_, fun hd => ?_, fun hd => ?_⟩
  · have e1 := foot_eq_centre hs₁ hf₁
    have e2 := foot_eq_centre hs₁ (⟨hc, fun v _ => by simp⟩ : IsFoot c P₁ c)
    have : dist c f₁ = 0 := by rw [e1, ← e2, dist_self]
    rw [this] at r1
    nlinarith [sq_nonneg (dist c f₂)]
  · rw [hd] at r1
    have : ρ₁ ^ 2 = ρ₂ ^ 2 := by linarith
    exact (pow_left_inj₀ p1.le p2.le two_ne_zero).1 this
  · have hd2 : dist c f₁ ^ 2 < dist c f₂ ^ 2 := by nlinarith [dist_nonneg (x := c) (y := f₁)]
    nlinarith

end OldestOpen.Listed.r3u27
