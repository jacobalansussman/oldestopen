import Mathlib

/-!
# r3u27, independent statements (Theodosius, *On days and nights*, *On habitations*, *Spherics* I.1-6)

Statements only. Conventions not fixed by the rules:

* Celestial sphere: the unit sphere about the origin in `V3 := Fin 3 → ℝ`, axis the third coordinate, north pole
  `(0,0,1)`. Zodiac (solar circle) `ecl ε l = (cos l, sin l cos ε, sin l sin ε)`, obliquity `ε`; longitude in the
  order of the signs: Aries `0`, Cancer `π/2` (summer tropic), Libra `π`, Capricorn `3π/2` (winter tropic). Its pole
  is `nrm ε`. The horizon of latitude `φ` has normal (zenith) `(cos φ, 0, sin φ)`; altitude `alt φ p`; visible means
  altitude `> 0`. The daily rotation turns the sphere by `t` (`spin t`), one revolution taking `2π`; it carries
  points westward. The meridian is the plane of the second coordinate `= 0`; "between the meridian and the eastern
  semicircle" (above or below the earth) is second coordinate `> 0`, the western side `< 0`. Of two points on the
  horizon the "higher" (more northern) is the one with the larger third coordinate.
* The Sun (On days and nights, Habitations 11-12): at time `t` its longitude is `l0 + μ t` (uniform motion in the
  order of the signs, `0 < μ < 1`), its place `spin t (ecl ε (l0 + μ t))`. It rises (sets) at `t` when its altitude
  passes from negative to positive (positive to negative) at `t`. A day is the time from a rising to the next
  setting with the Sun above the horizon in between; a night the reverse. "Night and day together" is a night with
  the following day (setting to the next setting); "day and night together" a day with the following night (rising
  to the next rising). Midday (midnight) is the midpoint of the day (night). "While the Sun traverses the arc from
  longitude `lo` to `hi`" means its longitude lies in `[lo, hi]` throughout (longitudes are real numbers; since `l0`
  is arbitrary this covers every year). The year is the time `2π/μ` in which the Sun goes round its circle; it
  "consists of whole revolutions" when it is a whole multiple of `2π`, and the "added part" is the remainder. The
  cosmos of On days and nights is `Oblique`: `0 < ε`, `0 < φ`, `φ + ε < π/2` (oblique horizon cutting both tropics).
* Rising (setting) time of a zodiac arc: the least turn taking it from lying wholly in the closed invisible
  hemisphere to lying wholly in the closed visible one (and conversely). Arcs of fixed stars rise and set with the
  sphere only.
* II.10 (c10): the OCR shows "priores posterioribus minores" (earlier sums smaller). II.7 (c14): "days and nights
  equally distant from the equator" are sums of a day and a night of the same kind whose arcs lie symmetrically
  about the equinoctial point (`lon a₂ + lon b₁ = 2c`); II.8 (c15) likewise about a solstice, day-and-night against
  night-and-day. II.l1-2 (c11, c12) are stated for any arc of the semicircle.
* Habitations: "under the equator" `φ = 0`, "under the pole" `φ = π/2`. Places on one meridian, "more northern"
  `φ₁` and "more southern" `φ₂`, `0 ≤ φ₂ < φ₁ < π/2`; "the always-visible circle" in Props. 8-9 is the greater one
  (that of the northern place; the proof of Prop. 8 says so, and ΔΚΛ of Prop. 9 is read the same way). A place
  further east by `θ` (`0 < θ < π`) sees the sky at `spin (t + θ)`. The middle zone is `|φ| ≤ ε`. The poles are not
  stars (Prop. 2). Prop. 12: only the statement that the summer (winter) tropic lies wholly above (below) the horizon
  is stated (with the Sun on the tropic for a whole revolution, R8); the "thirty days" (twilight) and "every ratio"
  clauses are physical / not one-meaning and are left out.
* Spherics: space `E3`; the sphere centre `O`, radius `r > 0`; a plane is given by a point `A` and a normal `n ≠ 0`;
  it cuts the sphere when some point of it lies strictly inside; a circle on the sphere is the section by a cutting
  plane; its centre `C` and radius `ρ` are such that the section is the set of points of the plane at distance `ρ`
  from `C`. The distance of a circle from the centre is the perpendicular distance of its plane.
-/

namespace OldestOpen.Listed.r3u27.Blind

open Real MeasureTheory Set

abbrev V3 := Fin 3 → ℝ

/-- The point of the zodiac at longitude `l`. -/
noncomputable def ecl (ε l : ℝ) : V3 := ![cos l, sin l * cos ε, sin l * sin ε]

/-- The pole of the zodiac. -/
noncomputable def nrm (ε : ℝ) : V3 := ![0, -sin ε, cos ε]

/-- The daily rotation by `t`. -/
noncomputable def spin (t : ℝ) (p : V3) : V3 :=
  ![cos t * p 0 + sin t * p 1, -sin t * p 0 + cos t * p 1, p 2]

/-- Altitude above the horizon of latitude `φ` (also: the component along the zenith). -/
noncomputable def alt (φ : ℝ) (p : V3) : ℝ := cos φ * p 0 + sin φ * p 2

/-- A unit vector (a star). -/
def Unit3 (p : V3) : Prop := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1

/-- `h` passes from negative to positive at `t`. -/
def UpAt (h : ℝ → ℝ) (t : ℝ) : Prop :=
  h t = 0 ∧ ∃ δ > 0, (∀ s ∈ Ioo (t - δ) t, h s < 0) ∧ ∀ s ∈ Ioo t (t + δ), 0 < h s

/-- `h` passes from positive to negative at `t`. -/
def DownAt (h : ℝ → ℝ) (t : ℝ) : Prop :=
  h t = 0 ∧ ∃ δ > 0, (∀ s ∈ Ioo (t - δ) t, 0 < h s) ∧ ∀ s ∈ Ioo t (t + δ), h s < 0

/-- The arc of the zodiac from longitude `a` to `b`. -/
noncomputable def zArc (ε a b : ℝ) : Set V3 := ecl ε '' Icc a b

/-- Rising time of a set of fixed points. -/
noncomputable def riseT (φ : ℝ) (A : Set V3) : ℝ :=
  sInf {T : ℝ | 0 ≤ T ∧ ∃ t₀ : ℝ, (∀ x ∈ A, alt φ (spin t₀ x) ≤ 0) ∧ ∀ x ∈ A, 0 ≤ alt φ (spin (t₀ + T) x)}

/-- Setting time of a set of fixed points. -/
noncomputable def setT (φ : ℝ) (A : Set V3) : ℝ :=
  sInf {T : ℝ | 0 ≤ T ∧ ∃ t₀ : ℝ, (∀ x ∈ A, 0 ≤ alt φ (spin t₀ x)) ∧ ∀ x ∈ A, alt φ (spin (t₀ + T) x) ≤ 0}

/-- Time in one revolution during which the star `p` is above the horizon of latitude `φ`. -/
noncomputable def visT (φ : ℝ) (p : V3) : ℝ :=
  (volume {t ∈ Ico 0 (2 * π) | 0 < alt φ (spin t p)}).toReal

/-- Time in one revolution during which the star `p` is below the horizon. -/
noncomputable def invT (φ : ℝ) (p : V3) : ℝ :=
  (volume {t ∈ Ico 0 (2 * π) | alt φ (spin t p) < 0}).toReal

/-- Altitude of the star `p` at time `t` for the horizon of latitude `φ` lying `θ` further east. -/
noncomputable def starH (φ θ : ℝ) (p : V3) (t : ℝ) : ℝ := alt φ (spin (t + θ) p)

/-- A passage of the star `p` above the horizon from rising `r` to setting `s`. -/
def StarDay (φ : ℝ) (p : V3) (r s : ℝ) : Prop :=
  r < s ∧ UpAt (starH φ 0 p) r ∧ DownAt (starH φ 0 p) s ∧ ∀ u ∈ Ioo r s, 0 < starH φ 0 p u

/-- Data of the moving Sun: obliquity, latitude, longitude at time `0`, speed. -/
structure Sky where
  ε : ℝ
  φ : ℝ
  l0 : ℝ
  μ : ℝ

namespace Sky

variable (S : Sky)

def lon (t : ℝ) : ℝ := S.l0 + S.μ * t

noncomputable def pos (t : ℝ) : V3 := spin t (ecl S.ε (S.lon t))

noncomputable def hgt (t : ℝ) : ℝ := alt S.φ (S.pos t)

def Rises (t : ℝ) : Prop := UpAt S.hgt t

def Sets (t : ℝ) : Prop := DownAt S.hgt t

def Day (a b : ℝ) : Prop := a < b ∧ S.Rises a ∧ S.Sets b ∧ ∀ s ∈ Ioo a b, 0 < S.hgt s

def Night (a b : ℝ) : Prop := a < b ∧ S.Sets a ∧ S.Rises b ∧ ∀ s ∈ Ioo a b, S.hgt s < 0

/-- Day and night together (rising to the next rising). -/
def DayNight (a b : ℝ) : Prop := ∃ m, S.Day a m ∧ S.Night m b

/-- Night and day together (setting to the next setting). -/
def NightDay (a b : ℝ) : Prop := ∃ m, S.Night a m ∧ S.Day m b

/-- During `[a, b]` the Sun's longitude stays in `[lo, hi]` (longitude increases). -/
def During (a b lo hi : ℝ) : Prop := lo ≤ S.lon a ∧ S.lon b ≤ hi

def Oblique : Prop := 0 < S.ε ∧ 0 < S.φ ∧ S.φ + S.ε < π / 2 ∧ 0 < S.μ ∧ S.μ < 1

noncomputable def year : ℝ := 2 * π / S.μ

def Solstice (t : ℝ) : Prop := ∃ k : ℤ, S.lon t = π / 2 + k * π

/-- At the tropics or the equinoctial points. -/
def Cardinal (t : ℝ) : Prop := ∃ k : ℤ, S.lon t = k * (π / 2)

/-- Everything recurs after `k` years. -/
def Recurs (k : ℕ) : Prop := ∀ t, S.pos (t + k * S.year) = S.pos t

end Sky

open Sky

/-! ## On days and nights -/

/-- c01 (I.8): Sun in the semicircle from the equator towards the summer tropic: every day exceeds every night. -/
def c01 : Prop :=
  ∀ S : Sky, S.Oblique → ∀ a b c d, S.Day a b → S.Night c d → S.During a b 0 π → S.During c d 0 π →
    d - c < b - a

/-- c02 (I.8 end): in the semicircle towards the winter tropic every day is less than every night. -/
def c02 : Prop :=
  ∀ S : Sky, S.Oblique → ∀ a b c d, S.Day a b → S.Night c d → S.During a b π (2 * π) →
    S.During c d π (2 * π) → b - a < d - c

/-- c03 (I.9): from the winter solstice, of an upper rising `r₁` and a lower `r₂`, the setting after the upper
is higher than that after the lower, and the setting before the upper higher than that before the lower. -/
def c03 : Prop :=
  ∀ S : Sky, S.Oblique → ∀ r₁ r₂ s₁ s₂ u₁ u₂, S.Day r₁ s₁ → S.Day r₂ s₂ → S.Night u₁ r₁ → S.Night u₂ r₂ →
    S.During u₁ s₁ (3 * π / 2) (5 * π / 2) → S.During u₂ s₂ (3 * π / 2) (5 * π / 2) →
    S.pos r₂ 2 < S.pos r₁ 2 → S.pos s₂ 2 < S.pos s₁ 2 ∧ S.pos u₂ 2 < S.pos u₁ 2

/-- c04 (I.10, first part): from the summer solstice, of an upper setting and a lower, the rising after the
upper is higher than the rising after the lower. -/
def c04 : Prop :=
  ∀ S : Sky, S.Oblique → ∀ s₁ s₂ r₁ r₂, S.Night s₁ r₁ → S.Night s₂ r₂ →
    S.During s₁ r₁ (π / 2) (3 * π / 2) → S.During s₂ r₂ (π / 2) (3 * π / 2) →
    S.pos s₂ 2 < S.pos s₁ 2 → S.pos r₂ 2 < S.pos r₁ 2

/-- No day equals an adjacent night within the half-year `[lo, hi]`. -/
def NoEquinox (S : Sky) (lo hi : ℝ) : Prop :=
  ∀ a b c, S.Day a b →
    ¬ ((S.Night b c ∧ S.During a c lo hi ∧ c - b = b - a) ∨ (S.Night c a ∧ S.During c b lo hi ∧ a - c = b - a))

/-- c05 (I.11): from the summer solstice, if no rising or setting falls on the equator, there is no equinox. -/
def c05 : Prop :=
  ∀ S : Sky, S.Oblique →
    (∀ t, π / 2 ≤ S.lon t → S.lon t ≤ 3 * π / 2 → (S.Rises t ∨ S.Sets t) → S.pos t 2 ≠ 0) →
    NoEquinox S (π / 2) (3 * π / 2)

/-- c06 (I.12, first part): the same from the winter solstice. -/
def c06 : Prop :=
  ∀ S : Sky, S.Oblique →
    (∀ t, 3 * π / 2 ≤ S.lon t → S.lon t ≤ 5 * π / 2 → (S.Rises t ∨ S.Sets t) → S.pos t 2 ≠ 0) →
    NoEquinox S (3 * π / 2) (5 * π / 2)

/-- c07 (II.1): quadrant after Cancer: nights-and-days unequal, earlier greater than later. -/
def c07 : Prop :=
  ∀ S : Sky, S.Oblique → ∀ a b c d, S.NightDay a b → S.NightDay c d → S.During a b (π / 2) π →
    S.During c d (π / 2) π → a < c → d - c < b - a

/-- c08 (II.2): quadrant after Libra: nights-and-days unequal, earlier smaller than later. -/
def c08 : Prop :=
  ∀ S : Sky, S.Oblique → ∀ a b c d, S.NightDay a b → S.NightDay c d → S.During a b π (3 * π / 2) →
    S.During c d π (3 * π / 2) → a < c → b - a < d - c

/-- c09 (II.3): quadrant after Capricorn: days-and-nights unequal, earlier greater than later. -/
def c09 : Prop :=
  ∀ S : Sky, S.Oblique → ∀ a b c d, S.DayNight a b → S.DayNight c d → S.During a b (3 * π / 2) (2 * π) →
    S.During c d (3 * π / 2) (2 * π) → a < c → d - c < b - a

/-- c10 (II.4): quadrant after Aries: days-and-nights unequal, earlier smaller than later (as the OCR reads). -/
def c10 : Prop :=
  ∀ S : Sky, S.Oblique → ∀ a b c d, S.DayNight a b → S.DayNight c d → S.During a b 0 (π / 2) →
    S.During c d 0 (π / 2) → a < c → b - a < d - c

/-- c11 (II, lemma 1): an arc of the semicircle after Cancer rises in more time than it sets. -/
def c11 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → 0 < φ → φ + ε < π / 2 → ∀ a b, π / 2 ≤ a → a < b → b ≤ 3 * π / 2 →
    setT φ (zArc ε a b) < riseT φ (zArc ε a b)

/-- c12 (II, lemma 2): an arc of the semicircle after Capricorn sets in more time than it rises. -/
def c12 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → 0 < φ → φ + ε < π / 2 → ∀ a b, 3 * π / 2 ≤ a → a < b → b ≤ 5 * π / 2 →
    riseT φ (zArc ε a b) < setT φ (zArc ε a b)

/-- c13 (II, lemma 3): of equal, diametrically opposite arcs, `HΘ` (after Cancer) rises in more time than `EZ`
(after Capricorn), and `EZ` sets in more time than `HΘ`. -/
def c13 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → 0 < φ → φ + ε < π / 2 → ∀ a d, 0 < d → π / 2 ≤ a → a + d ≤ 3 * π / 2 →
    riseT φ (zArc ε (a + π) (a + π + d)) < riseT φ (zArc ε a (a + d)) ∧
    setT φ (zArc ε a (a + d)) < setT φ (zArc ε (a + π) (a + π + d))

/-- c14 (II.7): days-and-nights equally distant from the equator (symmetric about the equinoctial point `c`, in the
semicircle after Cancer, `c = π`, or after Capricorn, `c = 2π`) are equal; the same for nights-and-days. -/
def c14 : Prop :=
  ∀ S : Sky, S.Oblique → ∀ c : ℝ, c = π ∨ c = 2 * π → ∀ a₁ b₁ a₂ b₂,
    S.During a₁ b₁ (c - π / 2) (c + π / 2) → S.During a₂ b₂ (c - π / 2) (c + π / 2) →
    S.lon a₂ + S.lon b₁ = 2 * c →
    ((S.DayNight a₁ b₁ → S.DayNight a₂ b₂ → b₂ - a₂ = b₁ - a₁) ∧
     (S.NightDay a₁ b₁ → S.NightDay a₂ b₂ → b₂ - a₂ = b₁ - a₁))

/-- c15 (II.8): a day-and-night and a night-and-day equally distant from a solstice `c` are equal. -/
def c15 : Prop :=
  ∀ S : Sky, S.Oblique → ∀ c : ℝ, c = π / 2 ∨ c = 3 * π / 2 → ∀ a₁ b₁ a₂ b₂,
    S.DayNight a₁ b₁ → S.NightDay a₂ b₂ → S.lon a₂ + S.lon b₁ = 2 * c → b₂ - a₂ = b₁ - a₁

/-- c16 (II.9): if a solstice falls at midday, the Sun at midday is on the meridian. -/
def c16 : Prop :=
  ∀ S : Sky, S.Oblique → ∀ a b, S.Day a b → S.Solstice ((a + b) / 2) → S.pos ((a + b) / 2) 1 = 0

/-- c17 (II.10): in no other revolution is the Sun on the meridian at midday or midnight; going from the summer
solstice, midday and midnight fall between the eastern semicircle and the meridian. -/
def c17 : Prop :=
  ∀ S : Sky, S.Oblique →
    (∀ a b, S.Day a b → ¬ S.Solstice ((a + b) / 2) → S.pos ((a + b) / 2) 1 ≠ 0) ∧
    (∀ a b, S.Night a b → ¬ S.Solstice ((a + b) / 2) → S.pos ((a + b) / 2) 1 ≠ 0) ∧
    (∀ a b, (S.Day a b ∨ S.Night a b) → π / 2 < S.lon a → S.lon b < 3 * π / 2 → 0 < S.pos ((a + b) / 2) 1)

/-- c18 (II.11): going from the winter to the summer solstice, midday and midnight fall between the western
semicircle and the meridian. -/
def c18 : Prop :=
  ∀ S : Sky, S.Oblique →
    ∀ a b, (S.Day a b ∨ S.Night a b) → 3 * π / 2 < S.lon a → S.lon b < 5 * π / 2 → S.pos ((a + b) / 2) 1 < 0

/-- c19 (II.12): if the Sun makes the summer solstice as it rises, at midday it is east of the meridian. -/
def c19 : Prop :=
  ∀ S : Sky, S.Oblique → ∀ a b, S.Day a b → S.lon a = π / 2 → 0 < S.pos ((a + b) / 2) 1

/-- c20 (II.13): if it makes the winter solstice as it rises, at midday it is west of the meridian; if it makes
the summer solstice before midday, midday and (the following) midnight are east of the meridian. -/
def c20 : Prop :=
  ∀ S : Sky, S.Oblique →
    (∀ a b, S.Day a b → S.lon a = 3 * π / 2 → S.pos ((a + b) / 2) 1 < 0) ∧
    (∀ a b s, S.Day a b → a < s → s < (a + b) / 2 → S.lon s = π / 2 →
      0 < S.pos ((a + b) / 2) 1 ∧ ∀ c, S.Night b c → 0 < S.pos ((b + c) / 2) 1)

/-- c21 (II.14): if the summer solstice falls after midday, midday and (the preceding) midnight are west of the
meridian. -/
def c21 : Prop :=
  ∀ S : Sky, S.Oblique → ∀ a b s, S.Day a b → (a + b) / 2 < s → s < b → S.lon s = π / 2 →
    S.pos ((a + b) / 2) 1 < 0 ∧ ∀ c, S.Night c a → S.pos ((c + a) / 2) 1 < 0

/-- c22 (II.15): if the year is whole revolutions, the days and nights of every year are equal in magnitude and
number (each year's days and nights are the previous year's, shifted by a year). -/
def c22 : Prop :=
  ∀ S : Sky, S.Oblique → (∃ n : ℕ, S.year = 2 * π * n) →
    ∀ a b, (S.Day a b ↔ S.Day (a + S.year) (b + S.year)) ∧ (S.Night a b ↔ S.Night (a + S.year) (b + S.year))

/-- c23 (II.15): then solstices, risings and settings fall at the same points of the horizon and the solar circle. -/
def c23 : Prop :=
  ∀ S : Sky, S.Oblique → (∃ n : ℕ, S.year = 2 * π * n) → ∀ t,
    (S.Rises t → S.Rises (t + S.year) ∧ S.pos (t + S.year) = S.pos t ∧
      ecl S.ε (S.lon (t + S.year)) = ecl S.ε (S.lon t)) ∧
    (S.Sets t → S.Sets (t + S.year) ∧ S.pos (t + S.year) = S.pos t ∧
      ecl S.ε (S.lon (t + S.year)) = ecl S.ε (S.lon t)) ∧
    (S.Solstice t → S.Solstice (t + S.year) ∧ S.pos (t + S.year) = S.pos t)

/-- c24 (II.15): then the Sun reaches the tropics and the equinoctial points at the same hour each year. -/
def c24 : Prop :=
  ∀ S : Sky, S.Oblique → (∃ n : ℕ, S.year = 2 * π * n) → ∀ t, S.Cardinal t →
    S.Cardinal (t + S.year) ∧ ∀ p, spin (t + S.year) p = spin t p

/-- c25 (II.16): if a part is added to the whole revolutions, days and nights of consecutive years are not equal,
solstices, risings and settings do not fall at the same points, nor the tropics and equinoxes at the same hour. -/
def c25 : Prop :=
  ∀ S : Sky, S.Oblique → (∃ n : ℕ, ∃ f : ℝ, 0 < f ∧ f < 1 ∧ S.year = 2 * π * (n + f)) →
    ¬ (∀ a b, S.Day a b ↔ S.Day (a + S.year) (b + S.year)) ∧
    ¬ (∀ a b, S.Night a b ↔ S.Night (a + S.year) (b + S.year)) ∧
    (∀ t, S.Rises t → S.pos (t + S.year) ≠ S.pos t) ∧ (∀ t, S.Sets t → S.pos (t + S.year) ≠ S.pos t) ∧
    (∀ t, S.Solstice t → S.pos (t + S.year) ≠ S.pos t) ∧
    (∀ t, S.Cardinal t → ∃ p, spin (t + S.year) p ≠ spin t p)

/-- c26 (II.17): if the added part is commensurable with a revolution, things do not recur the next year but do
after some number of years. -/
def c26 : Prop :=
  ∀ S : Sky, S.Oblique → (∃ n : ℕ, ∃ f : ℚ, 0 < f ∧ f < 1 ∧ S.year = 2 * π * (n + (f : ℝ))) →
    ¬ S.Recurs 1 ∧ ∃ k : ℕ, 2 ≤ k ∧ S.Recurs k

/-- c27 (II.17, example): a year of `365 1/4` revolutions: everything recurs after four years. -/
def c27 : Prop :=
  ∀ S : Sky, S.Oblique → S.year = 2 * π * (365 + 1 / 4) → S.Recurs 4

/-- c28 (II.18): a year of `365 5/19` revolutions: everything recurs after nineteen years. -/
def c28 : Prop :=
  ∀ S : Sky, S.Oblique → S.year = 2 * π * (365 + 5 / 19) → S.Recurs 19

/-- c29 (II.19): if the added part is incommensurable with a revolution, nothing ever recurs: the Sun never comes
back to the same position when it is again at the same point of its circle. -/
def c29 : Prop :=
  ∀ S : Sky, S.Oblique → (∃ n : ℕ, ∃ f : ℝ, Irrational f ∧ 0 < f ∧ f < 1 ∧ S.year = 2 * π * (n + f)) →
    ∀ t (k : ℤ), k ≠ 0 → S.pos (t + k * S.year) ≠ S.pos t

/-! ## On habitations -/

/-- c30 (Prop. 1): under the north pole one hemisphere is always visible, the other always hidden; no star rises
or sets. -/
def c30 : Prop :=
  ∀ p : V3, Unit3 p →
    (0 < p 2 → ∀ t, 0 < alt (π / 2) (spin t p)) ∧ (p 2 < 0 → ∀ t, alt (π / 2) (spin t p) < 0) ∧
    ∀ t, ¬ UpAt (starH (π / 2) 0 p) t ∧ ¬ DownAt (starH (π / 2) 0 p) t

/-- c31 (Prop. 2): under the equator all stars rise and set and are as long above as below the horizon. -/
def c31 : Prop :=
  ∀ p : V3, Unit3 p → p 2 ^ 2 < 1 →
    (∃ t, UpAt (starH 0 0 p) t) ∧ (∃ t, DownAt (starH 0 0 p) t) ∧ visT 0 p = invT 0 p

/-- c32 (Prop. 3): at every place of the middle zone the zodiac is at some time perpendicular to the horizon. -/
def c32 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| ≤ ε → ∃ t, alt φ (spin t (nrm ε)) = 0

/-- c33 (Prop. 4): where the zenith is as far from the pole as the tropic from the equator, six signs rise and six
set at the same moment. -/
def c33 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 → ∃ t₀ a δ : ℝ, 0 < δ ∧ (∀ l, alt (π / 2 - ε) (spin t₀ (ecl ε l)) = 0) ∧
    ∀ s ∈ Ioo 0 δ,
      (∀ l ∈ Ioo a (a + π), alt (π / 2 - ε) (spin (t₀ - s) (ecl ε l)) < 0 ∧
        0 < alt (π / 2 - ε) (spin (t₀ + s) (ecl ε l))) ∧
      (∀ l ∈ Ioo (a + π) (a + 2 * π), 0 < alt (π / 2 - ε) (spin (t₀ - s) (ecl ε l)) ∧
        alt (π / 2 - ε) (spin (t₀ + s) (ecl ε l)) < 0)

/-- c34 (Prop. 5): under the equator, when the contacts of the zodiac with the tropics are on the horizon, the
meridian bisects the zodiac's semicircle above the horizon, and the zodiac is perpendicular to the horizon. -/
def c34 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 → ∀ t, alt 0 (spin t (ecl ε (π / 2))) = 0 →
    (∀ l, (l = 0 ∨ l = π) → 0 < alt 0 (spin t (ecl ε l)) → spin t (ecl ε l) 1 = 0) ∧
    alt 0 (spin t (nrm ε)) = 0

/-- c35 (Prop. 6): under the equator all semicircles of the zodiac rise in equal times, and so do opposite arcs. -/
def c35 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    (∀ a b, riseT 0 (zArc ε a (a + π)) = riseT 0 (zArc ε b (b + π))) ∧
    ∀ a d, 0 < d → d < π → riseT 0 (zArc ε a (a + d)) = riseT 0 (zArc ε (a + π) (a + π + d))

/-- c36 (Prop. 7): for horizons differing only in lying further east (by `θ`), fixed stars neither rise nor set
together; they rise earlier for the eastern place, and set earlier by the same interval. -/
def c36 : Prop :=
  ∀ φ θ : ℝ, |φ| < π / 2 → 0 < θ → θ < π → ∀ p : V3, Unit3 p →
    (∀ t, UpAt (starH φ 0 p) t → ¬ UpAt (starH φ θ p) t) ∧
    (∀ t, DownAt (starH φ 0 p) t → ¬ DownAt (starH φ θ p) t) ∧
    ∀ r s, StarDay φ p r s → UpAt (starH φ θ p) (r - θ) ∧ DownAt (starH φ θ p) (s - θ)

/-- c37 (Prop. 8): on one meridian, stars between the (greater) always-visible circle and the equator stay longer
above the horizon for the northern place, rising earlier and setting later by as much; stars between the
equator and the always-hidden circle stay longer for the southern; stars on the equator rise and set together. -/
def c37 : Prop :=
  ∀ φ₁ φ₂ : ℝ, 0 ≤ φ₂ → φ₂ < φ₁ → φ₁ < π / 2 → ∀ p : V3, Unit3 p → |p 2| < cos φ₁ →
    ∀ r₁ s₁ r₂ s₂, StarDay φ₁ p r₁ s₁ → StarDay φ₂ p r₂ s₂ → (Ioo r₁ s₁ ∩ Ioo r₂ s₂).Nonempty →
      (0 < p 2 → s₂ - r₂ < s₁ - r₁ ∧ r₁ < r₂ ∧ s₁ - s₂ = r₂ - r₁) ∧
      (p 2 < 0 → s₁ - r₁ < s₂ - r₂ ∧ r₂ < r₁ ∧ s₂ - s₁ = r₁ - r₂) ∧
      (p 2 = 0 → r₁ = r₂ ∧ s₁ = s₂)

/-- c38 (Prop. 9, end): stars between the equator and the circle ΔΚΛ stay longer above the horizon for the more
northern place; those between the always-hidden circle and the equator for the more southern. -/
def c38 : Prop :=
  ∀ φ₁ φ₂ : ℝ, 0 ≤ φ₂ → φ₂ < φ₁ → φ₁ < π / 2 → ∀ p : V3, Unit3 p →
    (0 < p 2 → p 2 < cos φ₁ → visT φ₂ p < visT φ₁ p) ∧ (p 2 < 0 → -cos φ₁ < p 2 → visT φ₁ p < visT φ₂ p)

/-- c40 (Prop. 11): at places south of the north pole the Sun stays above the horizon (the day lasts) a shorter
time than under the pole. -/
def c40 : Prop :=
  ∀ S : Sky, 0 < S.ε → S.ε < π / 2 → 0 < S.μ → S.μ < 1 → |S.φ| < π / 2 →
    ∀ a b a' b', S.Day a b → ({ S with φ := π / 2 } : Sky).Day a' b' → b - a < b' - a'

/-- c41 (Prop. 12, mathematical part): where the zenith is as far from the visible pole as the tropic from the
equator, the summer tropic is wholly above the horizon (touching it) and the winter tropic wholly below. -/
def c41 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 → ∀ t,
    0 ≤ alt (π / 2 - ε) (spin t (ecl ε (π / 2))) ∧ alt (π / 2 - ε) (spin t (ecl ε (3 * π / 2))) ≤ 0

/-! ## Spherics I.1-6 -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane through `A` with normal `n`. -/
def plane (A n : E3) : Set E3 := {x | inner ℝ (x - A) n = 0}

/-- The plane cuts the sphere `(O, r)`. -/
def Cuts (O : E3) (r : ℝ) (A n : E3) : Prop := ∃ x ∈ plane A n, dist x O < r

/-- The section of the sphere by the plane is the circle in the plane with centre `C`, radius `ρ`. -/
def SectionCircle (O : E3) (r : ℝ) (A n C : E3) (ρ : ℝ) : Prop :=
  C ∈ plane A n ∧ 0 < ρ ∧ Metric.sphere O r ∩ plane A n = {x | x ∈ plane A n ∧ dist x C = ρ}

/-- c42 (I.1): a plane section of a spherical surface is the circumference of a circle. -/
def c42 : Prop :=
  ∀ (O : E3) (r : ℝ), 0 < r → ∀ A n : E3, n ≠ 0 → Cuts O r A n → ∃ C ρ, SectionCircle O r A n C ρ

/-- c43 (I.1 por. 1): a circle through the centre of the sphere has the same centre as the sphere. -/
def c43 : Prop :=
  ∀ (O : E3) (r : ℝ), 0 < r → ∀ A n : E3, n ≠ 0 → O ∈ plane A n → ∀ C ρ, SectionCircle O r A n C ρ → C = O

/-- c44 (I.1 por. 2): the perpendicular from the sphere's centre to a circle on it falls on the circle's centre. -/
def c44 : Prop :=
  ∀ (O : E3) (r : ℝ), 0 < r → ∀ A n : E3, n ≠ 0 → Cuts O r A n → ∀ C ρ, SectionCircle O r A n C ρ →
    ∀ E ∈ plane A n, ∀ k : ℝ, O - E = k • n → E = C

/-- c45 (I.2): to find the centre of a sphere: cut it by a plane, take the centre `D` of the section, erect the
perpendicular at `D`, meeting the sphere at `E`, `Z`; the midpoint of `EZ` is the centre. -/
def c45 : Prop :=
  ∀ (O : E3) (r : ℝ), 0 < r → ∀ A n : E3, n ≠ 0 → Cuts O r A n → ∀ D ρ, SectionCircle O r A n D ρ →
    ∀ (e z : ℝ), e ≠ z → D + e • n ∈ Metric.sphere O r → D + z • n ∈ Metric.sphere O r →
      midpoint ℝ (D + e • n) (D + z • n) = O

/-- c46 (I.2 por.): the perpendicular to the plane of a circle on a sphere at its centre passes through the
sphere's centre. -/
def c46 : Prop :=
  ∀ (O : E3) (r : ℝ), 0 < r → ∀ A n : E3, n ≠ 0 → Cuts O r A n → ∀ C ρ, SectionCircle O r A n C ρ →
    ∃ k : ℝ, O = C + k • n

/-- c47 (I.3): a sphere touches a plane not cutting it in at most one point. -/
def c47 : Prop :=
  ∀ (O : E3) (r : ℝ), 0 < r → ∀ A n : E3, n ≠ 0 → ¬ Cuts O r A n →
    (Metric.sphere O r ∩ plane A n).Subsingleton

/-- c48 (I.4): if a sphere touches a plane at `P` without cutting it, `OP` is perpendicular to the plane. -/
def c48 : Prop :=
  ∀ (O : E3) (r : ℝ), 0 < r → ∀ A n : E3, n ≠ 0 → ¬ Cuts O r A n → ∀ P ∈ Metric.sphere O r ∩ plane A n,
    ∀ x ∈ plane A n, inner ℝ (x - P) (O - P) = 0

/-- c49 (I.5): if a sphere touches a plane at `P` without cutting it, the perpendicular to the plane at `P` passes
through the centre. -/
def c49 : Prop :=
  ∀ (O : E3) (r : ℝ), 0 < r → ∀ A n : E3, n ≠ 0 → ¬ Cuts O r A n → ∀ P ∈ Metric.sphere O r ∩ plane A n,
    ∃ k : ℝ, O = P + k • n

/-- Perpendicular distance from `O` to the plane through `A` with normal `n`. -/
noncomputable def pdist (O A n : E3) : ℝ := |inner ℝ (O - A) n| / ‖n‖

/-- c50 (I.6): circles through the centre are greatest; of the others, those equally distant from the centre are
equal, those farther smaller. -/
def c50 : Prop :=
  ∀ (O : E3) (r : ℝ), 0 < r → ∀ A₁ n₁ C₁ A₂ n₂ C₂ : E3, ∀ ρ₁ ρ₂ : ℝ, n₁ ≠ 0 → n₂ ≠ 0 →
    Cuts O r A₁ n₁ → Cuts O r A₂ n₂ → SectionCircle O r A₁ n₁ C₁ ρ₁ → SectionCircle O r A₂ n₂ C₂ ρ₂ →
    (O ∈ plane A₁ n₁ → ρ₂ ≤ ρ₁) ∧
    (pdist O A₁ n₁ = pdist O A₂ n₂ → ρ₁ = ρ₂) ∧
    (pdist O A₁ n₁ < pdist O A₂ n₂ → ρ₂ < ρ₁)

end OldestOpen.Listed.r3u27.Blind
