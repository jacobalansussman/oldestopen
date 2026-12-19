import Mathlib

/-!
# Theodosius, *On Days and Nights* (unit r3u27, half a)

Conventions (for c11, c12, c13; the moving-Sun records c01-c10, c14-c25 have their own model below):
* The celestial sphere is the unit sphere, in equatorial coordinates fixed on the sphere:
  x toward the spring equinoctial point, z toward the north (visible) pole.
  The point of the ecliptic (solar circle) at longitude `l` (in the order of the signs,
  Cancer at `π/2`, Libra at `π`, Capricorn at `3π/2`) is
  `(cos l, cos ε * sin l, sin ε * sin l)`, `ε` the obliquity.
* The sphere turns uniformly westward; time is measured by the angle `θ` turned.
  After turning `θ`, a fixed-sphere point `(x,y,z)` sits at
  `(x cos θ + y sin θ, -x sin θ + y cos θ, z)` in the observer's frame, whose zenith is
  `(cos φ, 0, sin φ)` (`φ` the latitude) and whose east is the `+y` side.
* A point rises at `θ` when it is on the horizon on the eastern side, and sets when on the
  horizon on the western side. The time an arc `AE` takes to rise is the least positive `t`
  such that `A` rises at some `θ` and `E` rises at `θ + t`; likewise for setting.
* The sphere is oblique, in the northern hemisphere, with the whole ecliptic rising and
  setting: `0 < ε < π/2`, `0 < φ`, `φ + ε < π/2`.
-/

namespace OldestOpen.Listed.r3u27

open Real

namespace Ha

/-- Altitude coordinate (dot product with the zenith) of the ecliptic point of longitude `l`
after the sphere has turned by `θ`. -/
noncomputable def alt (ε φ l θ : ℝ) : ℝ :=
  cos φ * (cos l * cos θ + cos ε * sin l * sin θ) + sin φ * (sin ε * sin l)

/-- East coordinate of the ecliptic point of longitude `l` after the sphere has turned by `θ`. -/
noncomputable def east (ε l θ : ℝ) : ℝ :=
  -(cos l) * sin θ + cos ε * sin l * cos θ

/-- The ecliptic point of longitude `l` rises at time `θ`. -/
def Rises (ε φ l θ : ℝ) : Prop := alt ε φ l θ = 0 ∧ 0 < east ε l θ

/-- The ecliptic point of longitude `l` sets at time `θ`. -/
def Sets (ε φ l θ : ℝ) : Prop := alt ε φ l θ = 0 ∧ east ε l θ < 0

/-- The ecliptic arc from longitude `a` to longitude `e` takes time `t` to rise. -/
def RiseTime (ε φ a e t : ℝ) : Prop :=
  0 < t ∧ (∃ θ, Rises ε φ a θ ∧ Rises ε φ e (θ + t)) ∧
    ∀ θ s, Rises ε φ a θ → Rises ε φ e (θ + s) → 0 < s → t ≤ s

/-- The ecliptic arc from longitude `a` to longitude `e` takes time `t` to set. -/
def SetTime (ε φ a e t : ℝ) : Prop :=
  0 < t ∧ (∃ θ, Sets ε φ a θ ∧ Sets ε φ e (θ + t)) ∧
    ∀ θ s, Sets ε φ a θ → Sets ε φ e (θ + s) → 0 < s → t ≤ s

/-- An oblique northern sphere in which the whole ecliptic rises and sets. -/
def Oblique (ε φ : ℝ) : Prop := 0 < ε ∧ ε < π / 2 ∧ 0 < φ ∧ φ + ε < π / 2

end Ha

open Ha

/-- theodosius-on-days-and-nights-ii-l1 (II, assumpta, p.110): "If from the semicircle after
Cancer an arc is cut off [beginning at Cancer], it rises in more time than it sets." -/
def c11 : Prop :=
  ∀ ε φ : ℝ, Oblique ε φ → ∀ e : ℝ, π / 2 < e → e ≤ 3 * π / 2 →
    ∃ t t' : ℝ, RiseTime ε φ (π / 2) e t ∧ SetTime ε φ (π / 2) e t' ∧ t' < t

/-- theodosius-on-days-and-nights-ii-l2 (II, assumpta, p.112): "If from the semicircle after
Capricorn an arc is cut off [beginning at Capricorn], it sets in more time than it rises." -/
def c12 : Prop :=
  ∀ ε φ : ℝ, Oblique ε φ → ∀ e : ℝ, 3 * π / 2 < e → e ≤ 5 * π / 2 →
    ∃ t t' : ℝ, RiseTime ε φ (3 * π / 2) e t ∧ SetTime ε φ (3 * π / 2) e t' ∧ t < t'

/-- theodosius-on-days-and-nights-ii-l3 (II, assumpta, p.114): "If equal arcs diametrically
opposite are taken, ΠΘ in the semicircle after Cancer and EZ in that after Capricorn, ΠΘ rises
in more time than EZ, and again EZ sets in more time than ΠΘ." -/
def c13 : Prop :=
  ∀ ε φ : ℝ, Oblique ε φ → ∀ a e : ℝ, π / 2 ≤ a → a < e → e ≤ 3 * π / 2 →
    ∃ t₁ t₂ s₁ s₂ : ℝ,
      RiseTime ε φ a e t₁ ∧ RiseTime ε φ (a + π) (e + π) t₂ ∧ t₂ < t₁ ∧
      SetTime ε φ a e s₁ ∧ SetTime ε φ (a + π) (e + π) s₂ ∧ s₁ < s₂

/-! ## The moving Sun (I.8 - II.16: c01-c10, c14-c25)

Same sphere and coordinates as above (`x` toward the spring equinoctial point, `z` toward the
north pole; after turning `t` the point `(x,y,z)` sits at `(x cos t + y sin t, -x sin t + y cos t, z)`,
zenith `(cos φ, 0, sin φ)`, east the `+y` side, the meridian the plane `y = 0`). The Sun moves
uniformly in the order of the signs: at time `t` its longitude is `l0 + μ t` (`0 < μ < 1`; longitudes
are real numbers, and `l0` is arbitrary), and its place is `spinV t (eclV ε (l0 + μ t))`. It rises
(sets) at `t` when its altitude passes from negative to positive (positive to negative) at `t`.
A day runs from a rising to the next setting with the Sun above the horizon in between, a night the
reverse; "day and night together" runs from a rising to the next rising, "night and day together"
from a setting to the next setting. Midday (midnight) is the midpoint of the day (night). "While the
Sun traverses the arc from `lo` to `hi`" means its longitude stays in `[lo, hi]`. The year is `2π/μ`;
it consists of whole revolutions when it is a whole multiple of `2π`. Of two points on the horizon
the higher (more northern) has the larger third coordinate. The sphere is oblique:
`0 < ε`, `0 < φ`, `φ + ε < π/2`.
-/

namespace Ha

private noncomputable def eclV (ε l : ℝ) : Fin 3 → ℝ := ![cos l, sin l * cos ε, sin l * sin ε]

private noncomputable def spinV (t : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![cos t * p 0 + sin t * p 1, -sin t * p 0 + cos t * p 1, p 2]

/-- `h` passes from negative to positive at `t`. -/
private def SUp (h : ℝ → ℝ) (t : ℝ) : Prop :=
  h t = 0 ∧ ∃ δ > 0, (∀ s ∈ Set.Ioo (t - δ) t, h s < 0) ∧ ∀ s ∈ Set.Ioo t (t + δ), 0 < h s

/-- `h` passes from positive to negative at `t`. -/
private def SDown (h : ℝ → ℝ) (t : ℝ) : Prop :=
  h t = 0 ∧ ∃ δ > 0, (∀ s ∈ Set.Ioo (t - δ) t, 0 < h s) ∧ ∀ s ∈ Set.Ioo t (t + δ), h s < 0

private def sLon (l0 μ t : ℝ) : ℝ := l0 + μ * t

private noncomputable def sPos (ε l0 μ t : ℝ) : Fin 3 → ℝ := spinV t (eclV ε (sLon l0 μ t))

private noncomputable def sHgt (ε φ l0 μ t : ℝ) : ℝ :=
  cos φ * sPos ε l0 μ t 0 + sin φ * sPos ε l0 μ t 2

private def SRises (ε φ l0 μ t : ℝ) : Prop := SUp (sHgt ε φ l0 μ) t

private def SSets (ε φ l0 μ t : ℝ) : Prop := SDown (sHgt ε φ l0 μ) t

private def SDay (ε φ l0 μ a b : ℝ) : Prop :=
  a < b ∧ SRises ε φ l0 μ a ∧ SSets ε φ l0 μ b ∧ ∀ s ∈ Set.Ioo a b, 0 < sHgt ε φ l0 μ s

private def SNight (ε φ l0 μ a b : ℝ) : Prop :=
  a < b ∧ SSets ε φ l0 μ a ∧ SRises ε φ l0 μ b ∧ ∀ s ∈ Set.Ioo a b, sHgt ε φ l0 μ s < 0

private def SDayNight (ε φ l0 μ a b : ℝ) : Prop :=
  ∃ m, SDay ε φ l0 μ a m ∧ SNight ε φ l0 μ m b

private def SNightDay (ε φ l0 μ a b : ℝ) : Prop :=
  ∃ m, SNight ε φ l0 μ a m ∧ SDay ε φ l0 μ m b

private def SDuring (l0 μ a b lo hi : ℝ) : Prop := lo ≤ sLon l0 μ a ∧ sLon l0 μ b ≤ hi

private def SObl (ε φ μ : ℝ) : Prop := 0 < ε ∧ 0 < φ ∧ φ + ε < π / 2 ∧ 0 < μ ∧ μ < 1

private noncomputable def sYear (μ : ℝ) : ℝ := 2 * π / μ

private def SSolstice (l0 μ t : ℝ) : Prop := ∃ k : ℤ, sLon l0 μ t = π / 2 + k * π

private def SCardinal (l0 μ t : ℝ) : Prop := ∃ k : ℤ, sLon l0 μ t = k * (π / 2)

/-- No day equals an adjacent night while the Sun is in `[lo, hi]`. -/
private def SNoEquinox (ε φ l0 μ lo hi : ℝ) : Prop :=
  ∀ a b c, SDay ε φ l0 μ a b →
    ¬ ((SNight ε φ l0 μ b c ∧ SDuring l0 μ a c lo hi ∧ c - b = b - a) ∨
      (SNight ε φ l0 μ c a ∧ SDuring l0 μ c b lo hi ∧ a - c = b - a))

private lemma lon_year {l0 μ : ℝ} (hμ : μ ≠ 0) (t : ℝ) :
    sLon l0 μ (t + sYear μ) = sLon l0 μ t + 2 * π := by
  have : μ * (2 * π / μ) = 2 * π := by field_simp
  simp only [sLon, sYear]; rw [mul_add, this]; ring

private lemma ecl_two_pi (ε l : ℝ) : eclV ε (l + 2 * π) = eclV ε l := by
  simp only [eclV, cos_add_two_pi, sin_add_two_pi]

private lemma spin_nat (t : ℝ) (n : ℕ) (p : Fin 3 → ℝ) : spinV (t + 2 * π * n) p = spinV t p := by
  simp only [spinV]
  rw [show t + 2 * π * n = t + n * (2 * π) by ring, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

private lemma pos_year {ε l0 μ : ℝ} (hμ : μ ≠ 0) {n : ℕ} (hn : sYear μ = 2 * π * n) (t : ℝ) :
    sPos ε l0 μ (t + sYear μ) = sPos ε l0 μ t := by
  simp only [sPos]; rw [lon_year hμ, ecl_two_pi]; nth_rewrite 1 [hn]; rw [spin_nat]

private lemma up_shift {h : ℝ → ℝ} {Y : ℝ} (hp : ∀ t, h (t + Y) = h t) (a : ℝ) :
    SUp h (a + Y) ↔ SUp h a := by
  have hp' : ∀ t, h (t - Y) = h t := fun t => by rw [← hp (t - Y), sub_add_cancel]
  unfold SUp
  rw [hp]
  constructor
  · rintro ⟨h0, δ, hδ, h1, h2⟩
    refine ⟨h0, δ, hδ, fun s hs => ?_, fun s hs => ?_⟩
    · rw [← hp s]; exact h1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [← hp s]; exact h2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rintro ⟨h0, δ, hδ, h1, h2⟩
    refine ⟨h0, δ, hδ, fun s hs => ?_, fun s hs => ?_⟩
    · rw [← hp' s]; exact h1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [← hp' s]; exact h2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma down_shift {h : ℝ → ℝ} {Y : ℝ} (hp : ∀ t, h (t + Y) = h t) (a : ℝ) :
    SDown h (a + Y) ↔ SDown h a := by
  have hp' : ∀ t, h (t - Y) = h t := fun t => by rw [← hp (t - Y), sub_add_cancel]
  unfold SDown
  rw [hp]
  constructor
  · rintro ⟨h0, δ, hδ, h1, h2⟩
    refine ⟨h0, δ, hδ, fun s hs => ?_, fun s hs => ?_⟩
    · rw [← hp s]; exact h1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [← hp s]; exact h2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rintro ⟨h0, δ, hδ, h1, h2⟩
    refine ⟨h0, δ, hδ, fun s hs => ?_, fun s hs => ?_⟩
    · rw [← hp' s]; exact h1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [← hp' s]; exact h2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma hgt_year {ε φ l0 μ : ℝ} (hμ : μ ≠ 0) {n : ℕ} (hn : sYear μ = 2 * π * n) (t : ℝ) :
    sHgt ε φ l0 μ (t + sYear μ) = sHgt ε φ l0 μ t := by
  simp only [sHgt]; rw [pos_year hμ hn]

private lemma day_year {ε φ l0 μ : ℝ} (hμ : μ ≠ 0) {n : ℕ} (hn : sYear μ = 2 * π * n) (a b : ℝ) :
    SDay ε φ l0 μ (a + sYear μ) (b + sYear μ) ↔ SDay ε φ l0 μ a b := by
  have hp := hgt_year (ε := ε) (φ := φ) (l0 := l0) hμ hn
  have hp' : ∀ t, sHgt ε φ l0 μ (t - sYear μ) = sHgt ε φ l0 μ t :=
    fun t => by rw [← hp (t - sYear μ), sub_add_cancel]
  unfold SDay SRises SSets
  rw [up_shift hp, down_shift hp]
  constructor
  · rintro ⟨hab, hr, hs, hpos⟩
    refine ⟨by linarith, hr, hs, fun s hs' => ?_⟩
    rw [← hp s]; exact hpos _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  · rintro ⟨hab, hr, hs, hpos⟩
    refine ⟨by linarith, hr, hs, fun s hs' => ?_⟩
    rw [← hp' s]; exact hpos _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩

private lemma night_year {ε φ l0 μ : ℝ} (hμ : μ ≠ 0) {n : ℕ} (hn : sYear μ = 2 * π * n) (a b : ℝ) :
    SNight ε φ l0 μ (a + sYear μ) (b + sYear μ) ↔ SNight ε φ l0 μ a b := by
  have hp := hgt_year (ε := ε) (φ := φ) (l0 := l0) hμ hn
  have hp' : ∀ t, sHgt ε φ l0 μ (t - sYear μ) = sHgt ε φ l0 μ t :=
    fun t => by rw [← hp (t - sYear μ), sub_add_cancel]
  unfold SNight SRises SSets
  rw [up_shift hp, down_shift hp]
  constructor
  · rintro ⟨hab, hr, hs, hpos⟩
    refine ⟨by linarith, hr, hs, fun s hs' => ?_⟩
    rw [← hp s]; exact hpos _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  · rintro ⟨hab, hr, hs, hpos⟩
    refine ⟨by linarith, hr, hs, fun s hs' => ?_⟩
    rw [← hp' s]; exact hpos _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩

end Ha

open Ha

/-- theodosius-on-days-and-nights-i-8a (I.8): "While the Sun traverses the semicircle of the
equator [sc. of the zodiac cut off by the equator] toward the summer tropic, the shortest day is
greater than the longest night." (Every day exceeds every night with the Sun in `[0, π]`.) -/
def c01 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → ∀ a b c d, SDay ε φ l0 μ a b → SNight ε φ l0 μ c d →
    SDuring l0 μ a b 0 π → SDuring l0 μ c d 0 π → d - c < b - a

/-- theodosius-on-days-and-nights-i-8b (I.8 end): "Similarly, while the Sun traverses the
semicircle toward the winter tropic, the longest day is less than the shortest night." -/
def c02 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → ∀ a b c d, SDay ε φ l0 μ a b → SNight ε φ l0 μ c d →
    SDuring l0 μ a b π (2 * π) → SDuring l0 μ c d π (2 * π) → b - a < d - c

/-- theodosius-on-days-and-nights-i-9 (I.9): "The Sun going from the winter solstice, if two risings
occur, an upper and a lower, the setting after the upper rising will be higher than the setting
after the lower, and the setting before the upper rising higher than that before the lower." -/
def c03 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → ∀ r₁ r₂ s₁ s₂ u₁ u₂,
    SDay ε φ l0 μ r₁ s₁ → SDay ε φ l0 μ r₂ s₂ → SNight ε φ l0 μ u₁ r₁ → SNight ε φ l0 μ u₂ r₂ →
    SDuring l0 μ u₁ s₁ (3 * π / 2) (5 * π / 2) → SDuring l0 μ u₂ s₂ (3 * π / 2) (5 * π / 2) →
    sPos ε l0 μ r₂ 2 < sPos ε l0 μ r₁ 2 →
      sPos ε l0 μ s₂ 2 < sPos ε l0 μ s₁ 2 ∧ sPos ε l0 μ u₂ 2 < sPos ε l0 μ u₁ 2

/-- theodosius-on-days-and-nights-i-10a (I.10): "The Sun going from the summer solstice, if two
settings occur, an upper and a lower, the rising after the upper setting will be higher than the
rising after the lower." -/
def c04 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → ∀ s₁ s₂ r₁ r₂, SNight ε φ l0 μ s₁ r₁ → SNight ε φ l0 μ s₂ r₂ →
    SDuring l0 μ s₁ r₁ (π / 2) (3 * π / 2) → SDuring l0 μ s₂ r₂ (π / 2) (3 * π / 2) →
    sPos ε l0 μ s₂ 2 < sPos ε l0 μ s₁ 2 → sPos ε l0 μ r₂ 2 < sPos ε l0 μ r₁ 2

/-- theodosius-on-days-and-nights-i-11 (I.11): "The Sun going from the summer solstice, if neither a
setting nor a rising falls on the equator, there will be no equinox." -/
def c05 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ →
    (∀ t, π / 2 ≤ sLon l0 μ t → sLon l0 μ t ≤ 3 * π / 2 →
      (SRises ε φ l0 μ t ∨ SSets ε φ l0 μ t) → sPos ε l0 μ t 2 ≠ 0) →
    SNoEquinox ε φ l0 μ (π / 2) (3 * π / 2)

/-- theodosius-on-days-and-nights-i-12a (I.12): "The Sun going from the winter solstice, if neither a
rising nor a setting falls on the equator, there will be no equinox." -/
def c06 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ →
    (∀ t, 3 * π / 2 ≤ sLon l0 μ t → sLon l0 μ t ≤ 5 * π / 2 →
      (SRises ε φ l0 μ t ∨ SSets ε φ l0 μ t) → sPos ε l0 μ t 2 ≠ 0) →
    SNoEquinox ε φ l0 μ (3 * π / 2) (5 * π / 2)

/-- theodosius-on-days-and-nights-ii-1 (II.1): "While the Sun traverses the quadrant after Cancer,
the sum of night and day is unequal to the next sum, and the earlier are always greater than the
later." -/
def c07 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → ∀ a b c d, SNightDay ε φ l0 μ a b → SNightDay ε φ l0 μ c d →
    SDuring l0 μ a b (π / 2) π → SDuring l0 μ c d (π / 2) π → a < c → d - c < b - a

/-- theodosius-on-days-and-nights-ii-2 (II.2): "While the Sun traverses the quadrant after Libra,
the sums of night and day are unequal, and the earlier are smaller than the later." -/
def c08 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → ∀ a b c d, SNightDay ε φ l0 μ a b → SNightDay ε φ l0 μ c d →
    SDuring l0 μ a b π (3 * π / 2) → SDuring l0 μ c d π (3 * π / 2) → a < c → b - a < d - c

/-- theodosius-on-days-and-nights-ii-3 (II.3): "While the Sun traverses the quadrant after
Capricorn, the sums of day and night are unequal, and the earlier are greater than the later." -/
def c09 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → ∀ a b c d, SDayNight ε φ l0 μ a b → SDayNight ε φ l0 μ c d →
    SDuring l0 μ a b (3 * π / 2) (2 * π) → SDuring l0 μ c d (3 * π / 2) (2 * π) → a < c →
    d - c < b - a

/-- theodosius-on-days-and-nights-ii-4 (II.4): "While the Sun traverses the quadrant after Aries,
the sums of day and night are unequal, and the earlier [are smaller than] the later." (The OCR
breaks off after "priores posteri-"; the direction is that of the proof and of II.3 mirrored.) -/
def c10 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → ∀ a b c d, SDayNight ε φ l0 μ a b → SDayNight ε φ l0 μ c d →
    SDuring l0 μ a b 0 (π / 2) → SDuring l0 μ c d 0 (π / 2) → a < c → b - a < d - c

/-- theodosius-on-days-and-nights-ii-7 (II.7): "Days and nights [sums of a day and a night] equally
distant from the equator are equal, whether the Sun traverses the semicircle after Cancer or that
after Capricorn." (Sums of the same kind lying symmetrically about the equinoctial point `c`.) -/
def c14 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → ∀ c : ℝ, c = π ∨ c = 2 * π → ∀ a₁ b₁ a₂ b₂,
    SDuring l0 μ a₁ b₁ (c - π / 2) (c + π / 2) → SDuring l0 μ a₂ b₂ (c - π / 2) (c + π / 2) →
    sLon l0 μ a₂ + sLon l0 μ b₁ = 2 * c →
    ((SDayNight ε φ l0 μ a₁ b₁ → SDayNight ε φ l0 μ a₂ b₂ → b₂ - a₂ = b₁ - a₁) ∧
     (SNightDay ε φ l0 μ a₁ b₁ → SNightDay ε φ l0 μ a₂ b₂ → b₂ - a₂ = b₁ - a₁))

/-- theodosius-on-days-and-nights-ii-8 (II.8): "The sum of a day and a night equally distant from
either solstice equals the sum of a night and a day on the other side." -/
def c15 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → ∀ c : ℝ, c = π / 2 ∨ c = 3 * π / 2 → ∀ a₁ b₁ a₂ b₂,
    SDayNight ε φ l0 μ a₁ b₁ → SNightDay ε φ l0 μ a₂ b₂ → sLon l0 μ a₂ + sLon l0 μ b₁ = 2 * c →
    b₂ - a₂ = b₁ - a₁

/-- theodosius-on-days-and-nights-ii-9 (II.9): "If a solstice falls at midday, the Sun at midday is
on the meridian." -/
def c16 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → ∀ a b, SDay ε φ l0 μ a b → SSolstice l0 μ ((a + b) / 2) →
    sPos ε l0 μ ((a + b) / 2) 1 = 0

/-- theodosius-on-days-and-nights-ii-10 (II.10): "In no other revolution will the Sun be on the
meridian at midday or midnight; going from the summer solstice it makes midday and midnight between
the eastern semicircle and the meridian." -/
def c17 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ →
    (∀ a b, SDay ε φ l0 μ a b → ¬ SSolstice l0 μ ((a + b) / 2) → sPos ε l0 μ ((a + b) / 2) 1 ≠ 0) ∧
    (∀ a b, SNight ε φ l0 μ a b → ¬ SSolstice l0 μ ((a + b) / 2) →
      sPos ε l0 μ ((a + b) / 2) 1 ≠ 0) ∧
    (∀ a b, (SDay ε φ l0 μ a b ∨ SNight ε φ l0 μ a b) → π / 2 < sLon l0 μ a →
      sLon l0 μ b < 3 * π / 2 → 0 < sPos ε l0 μ ((a + b) / 2) 1)

/-- theodosius-on-days-and-nights-ii-11 (II.11): "Going from the winter to the summer solstice, the
Sun makes midday and midnight between the western semicircle and the meridian." -/
def c18 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ →
    ∀ a b, (SDay ε φ l0 μ a b ∨ SNight ε φ l0 μ a b) → 3 * π / 2 < sLon l0 μ a →
      sLon l0 μ b < 5 * π / 2 → sPos ε l0 μ ((a + b) / 2) 1 < 0

/-- theodosius-on-days-and-nights-ii-12 (II.12): "If the Sun makes the summer solstice as it rises,
at midday it will not be on the meridian but between the meridian and the east." -/
def c19 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → ∀ a b, SDay ε φ l0 μ a b → sLon l0 μ a = π / 2 →
    0 < sPos ε l0 μ ((a + b) / 2) 1

/-- theodosius-on-days-and-nights-ii-13 (II.13): "If the Sun makes the winter solstice as it rises,
the contrary; and if the solstice falls before midday, midday [and midnight] are not on the meridian
but between it and the eastern semicircle." -/
def c20 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ →
    (∀ a b, SDay ε φ l0 μ a b → sLon l0 μ a = 3 * π / 2 → sPos ε l0 μ ((a + b) / 2) 1 < 0) ∧
    (∀ a b s, SDay ε φ l0 μ a b → a < s → s < (a + b) / 2 → sLon l0 μ s = π / 2 →
      0 < sPos ε l0 μ ((a + b) / 2) 1 ∧
        ∀ c, SNight ε φ l0 μ b c → 0 < sPos ε l0 μ ((b + c) / 2) 1)

/-- theodosius-on-days-and-nights-ii-14 (II.14): "If the summer solstice falls after midday, midday
is not on the meridian but between the western semicircle and the meridian, and so too midnight." -/
def c21 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → ∀ a b s, SDay ε φ l0 μ a b → (a + b) / 2 < s → s < b →
    sLon l0 μ s = π / 2 →
    sPos ε l0 μ ((a + b) / 2) 1 < 0 ∧ ∀ c, SNight ε φ l0 μ c a → sPos ε l0 μ ((c + a) / 2) 1 < 0

/-- theodosius-on-days-and-nights-ii-15 (II.15): "If the year consists of whole revolutions, the
days and nights of every year are equal in magnitude and number." (Each year's days and nights are
the previous year's shifted by a year.) -/
def c22 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → (∃ n : ℕ, sYear μ = 2 * π * n) →
    ∀ a b, (SDay ε φ l0 μ a b ↔ SDay ε φ l0 μ (a + sYear μ) (b + sYear μ)) ∧
      (SNight ε φ l0 μ a b ↔ SNight ε φ l0 μ (a + sYear μ) (b + sYear μ))

theorem c22_true : c22 := by
  rintro ε φ l0 μ ⟨-, -, -, hμ, -⟩ ⟨n, hn⟩ a b
  exact ⟨(day_year hμ.ne' hn a b).symm, (night_year hμ.ne' hn a b).symm⟩

/-- theodosius-on-days-and-nights-ii-15 (II.15): "Then the solstices, risings and settings fall at
the same points of the horizon and of the solar circle each year." -/
def c23 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → (∃ n : ℕ, sYear μ = 2 * π * n) → ∀ t,
    (SRises ε φ l0 μ t → SRises ε φ l0 μ (t + sYear μ) ∧ sPos ε l0 μ (t + sYear μ) = sPos ε l0 μ t ∧
      eclV ε (sLon l0 μ (t + sYear μ)) = eclV ε (sLon l0 μ t)) ∧
    (SSets ε φ l0 μ t → SSets ε φ l0 μ (t + sYear μ) ∧ sPos ε l0 μ (t + sYear μ) = sPos ε l0 μ t ∧
      eclV ε (sLon l0 μ (t + sYear μ)) = eclV ε (sLon l0 μ t)) ∧
    (SSolstice l0 μ t → SSolstice l0 μ (t + sYear μ) ∧ sPos ε l0 μ (t + sYear μ) = sPos ε l0 μ t)

theorem c23_true : c23 := by
  rintro ε φ l0 μ ⟨-, -, -, hμ, -⟩ ⟨n, hn⟩ t
  have hp := hgt_year (ε := ε) (φ := φ) (l0 := l0) hμ.ne' hn
  have he : eclV ε (sLon l0 μ (t + sYear μ)) = eclV ε (sLon l0 μ t) := by
    rw [lon_year hμ.ne', ecl_two_pi]
  refine ⟨fun h => ⟨(up_shift hp t).2 h, pos_year hμ.ne' hn t, he⟩,
    fun h => ⟨(down_shift hp t).2 h, pos_year hμ.ne' hn t, he⟩, fun h => ⟨?_, pos_year hμ.ne' hn t⟩⟩
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 2, by rw [lon_year hμ.ne', hk]; push_cast; ring⟩

/-- theodosius-on-days-and-nights-ii-15 (II.15): "Then also the Sun reaches the tropics and the
equinoctial points at the same hour each year." -/
def c24 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → (∃ n : ℕ, sYear μ = 2 * π * n) → ∀ t, SCardinal l0 μ t →
    SCardinal l0 μ (t + sYear μ) ∧ ∀ p, spinV (t + sYear μ) p = spinV t p

theorem c24_true : c24 := by
  rintro ε φ l0 μ ⟨-, -, -, hμ, -⟩ ⟨n, hn⟩ t ⟨k, hk⟩
  refine ⟨⟨k + 4, by rw [lon_year hμ.ne', hk]; push_cast; ring⟩, fun p => ?_⟩
  rw [hn, spin_nat]

/-- theodosius-on-days-and-nights-ii-16 (II.16): "If the year does not consist of whole revolutions
but a part is added, the days and nights of consecutive years are not equal in magnitude, nor do the
solstices, risings and settings fall at the same points, nor the tropics and equinoxes at the same
hour." -/
def c25 : Prop :=
  ∀ ε φ l0 μ : ℝ, SObl ε φ μ → (∃ n : ℕ, ∃ f : ℝ, 0 < f ∧ f < 1 ∧ sYear μ = 2 * π * (n + f)) →
    ¬ (∀ a b, SDay ε φ l0 μ a b ↔ SDay ε φ l0 μ (a + sYear μ) (b + sYear μ)) ∧
    ¬ (∀ a b, SNight ε φ l0 μ a b ↔ SNight ε φ l0 μ (a + sYear μ) (b + sYear μ)) ∧
    (∀ t, SRises ε φ l0 μ t → sPos ε l0 μ (t + sYear μ) ≠ sPos ε l0 μ t) ∧
    (∀ t, SSets ε φ l0 μ t → sPos ε l0 μ (t + sYear μ) ≠ sPos ε l0 μ t) ∧
    (∀ t, SSolstice l0 μ t → sPos ε l0 μ (t + sYear μ) ≠ sPos ε l0 μ t) ∧
    (∀ t, SCardinal l0 μ t → ∃ p, spinV (t + sYear μ) p ≠ spinV t p)

end OldestOpen.Listed.r3u27
