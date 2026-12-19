import Mathlib

/-!
# r3u31 (Geminus, Introduction to the Phenomena): independent statements

Conventions (the rules do not fix these):
* The cosmos is the unit sphere in `ℝ × ℝ × ℝ`; the `z`-axis points to the north celestial pole.
  The equator is `z = 0`; a parallel is a set `z = const` on the sphere.
* The observer's horizon at latitude `φ` is the great circle perpendicular to the zenith
  `zen φ = (cos φ, 0, sin φ)`; a point is above the earth when `alt φ p > 0`.
* The cosmos turns east to west: `rot t` turns the sphere about the polar axis by `t`;
  one revolution is `2π`, and time is measured by the angle turned. The eastern half of the
  horizon is `y > 0` (there points go up). A point rises at `t` when `rot t p` is on the eastern
  horizon, and sets when it is on the western horizon.
* The ecliptic with obliquity `ε` is `ecl ε l = (cos l, cos ε sin l, sin ε sin l)`, `l` the
  longitude from Aries 1; increasing `l` is the order of the signs (west to east). Sign `k`
  (0 Aries, 1 Taurus, ..., 11 Pisces) is `[kπ/6, (k+1)π/6]`. The tropical points are `l = π/2`
  (Cancer 1) and `3π/2` (Capricorn 1), the equinoctial points `0` and `π`.
* A day (night) of the sun at a point is the measure of the turning times in one revolution
  when the point is above (below) the horizon (the sun is held fixed for the day).
* "Our latitude" (`Std ε φ`): `0 < φ` and `φ + ε < π/2` (north of the equator, south of where
  the summer tropic becomes ever-visible), so every ecliptic point rises and sets.
* The arctic circle at latitude `φ` is the parallel `z = cos φ` (tangent to the horizon); the
  size of the parallel `z = c` is its radius `√(1 - c²)`.
* The rising (setting) time of an ecliptic arc from `a` to `b` is the least non-negative turning
  from the rising (setting) of `a` to that of `b`.
* "Middle time" (c27, c28) is read as strictly between the least and greatest time among the
  twelve signs.
-/

namespace OldestOpen.Listed.r3u31.Blind

open Real MeasureTheory Set

noncomputable section

abbrev P3 := ℝ × ℝ × ℝ

def onSphere (p : P3) : Prop := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1

noncomputable def dot (p q : P3) : ℝ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

/-- the daily turning of the cosmos, east to west -/
noncomputable def rot (t : ℝ) (p : P3) : P3 :=
  (cos t * p.1 + sin t * p.2.1, -sin t * p.1 + cos t * p.2.1, p.2.2)

noncomputable def zen (φ : ℝ) : P3 := (cos φ, 0, sin φ)

/-- height above the horizon of latitude `φ` (sign only matters) -/
noncomputable def alt (φ : ℝ) (p : P3) : ℝ := dot (zen φ) p

def risesAt (φ : ℝ) (p : P3) (t : ℝ) : Prop := alt φ (rot t p) = 0 ∧ 0 < (rot t p).2.1
def setsAt (φ : ℝ) (p : P3) (t : ℝ) : Prop := alt φ (rot t p) = 0 ∧ (rot t p).2.1 < 0

noncomputable def dayLen (φ : ℝ) (p : P3) : ℝ :=
  (volume {t : ℝ | t ∈ Ico 0 (2 * π) ∧ 0 < alt φ (rot t p)}).toReal
noncomputable def nightLen (φ : ℝ) (p : P3) : ℝ :=
  (volume {t : ℝ | t ∈ Ico 0 (2 * π) ∧ alt φ (rot t p) < 0}).toReal

/-- the point of the parallel of declination `δ` on the meridian -/
noncomputable def par (δ : ℝ) : P3 := (cos δ, 0, sin δ)

def parallel (c : ℝ) : Set P3 := {p | onSphere p ∧ p.2.2 = c}
noncomputable def radius (c : ℝ) : ℝ := √(1 - c ^ 2)
def horizon (φ : ℝ) : Set P3 := {p | onSphere p ∧ alt φ p = 0}

noncomputable def ecl (ε l : ℝ) : P3 := (cos l, cos ε * sin l, sin ε * sin l)

def signI (k : Fin 12) : Set ℝ := Icc ((k : ℕ) * π / 6) (((k : ℕ) + 1) * π / 6)

def Std (ε φ : ℝ) : Prop := 0 < ε ∧ 0 < φ ∧ φ + ε < π / 2

noncomputable def riseTime (φ ε a b : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ ∃ t, risesAt φ (ecl ε a) t ∧ risesAt φ (ecl ε b) (t + s)}
noncomputable def setTime (φ ε a b : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ ∃ t, setsAt φ (ecl ε a) t ∧ setsAt φ (ecl ε b) (t + s)}

noncomputable def signRise (φ ε : ℝ) (k : Fin 12) : ℝ :=
  riseTime φ ε ((k : ℕ) * π / 6) (((k : ℕ) + 1) * π / 6)
noncomputable def signSet (φ ε : ℝ) (k : Fin 12) : ℝ :=
  setTime φ ε ((k : ℕ) * π / 6) (((k : ℕ) + 1) * π / 6)

def risePlace (φ : ℝ) (p : P3) : Set P3 := {q | ∃ t, risesAt φ p t ∧ q = rot t p}
def setPlace (φ : ℝ) (p : P3) : Set P3 := {q | ∃ t, setsAt φ p t ∧ q = rot t p}

/-- tips of the shadow of a unit gnomon standing on the horizon plane, over a day -/
def shadowLine (φ : ℝ) (p : P3) : Set P3 :=
  {x | ∃ t, 0 < alt φ (rot t p) ∧ x = -(alt φ (rot t p))⁻¹ • rot t p}

def declSet (ε : ℝ) (k : Fin 12) : Set ℝ := (fun l => (ecl ε l).2.2) '' signI k
def risePlaces (φ ε : ℝ) (k : Fin 12) : Set P3 := ⋃ l ∈ signI k, risePlace φ (ecl ε l)
def setPlaces (φ ε : ℝ) (k : Fin 12) : Set P3 := ⋃ l ∈ signI k, setPlace φ (ecl ε l)
def dayLens (φ ε : ℝ) (k : Fin 12) : Set ℝ := (fun l => dayLen φ (ecl ε l)) '' signI k
def nightLens (φ ε : ℝ) (k : Fin 12) : Set ℝ := (fun l => nightLen φ (ecl ε l)) '' signI k
def shadows (φ ε : ℝ) (k : Fin 12) : Set (Set P3) := (fun l => shadowLine φ (ecl ε l)) '' signI k

/-- the reflection about the tropical points carries sign `j` onto sign `k` (equal distance
from the tropical points) -/
def reflOnto (j k : Fin 12) : Prop :=
  ((↑) : ℝ → Real.Angle) '' ((fun l => π - l) '' signI j) = ((↑) : ℝ → Real.Angle) '' signI k

def syzList : List (ℕ × ℕ) := [(2, 3), (1, 4), (0, 5), (11, 6), (10, 7), (9, 8)]
def isSyz (j k : Fin 12) : Prop := ((j : ℕ), (k : ℕ)) ∈ syzList ∨ ((k : ℕ), (j : ℕ)) ∈ syzList

/-- the claims of 2.44-45 for a pair of signs -/
def syzProps (φ ε : ℝ) (j k : Fin 12) : Prop :=
  risePlaces φ ε j = risePlaces φ ε k ∧ setPlaces φ ε j = setPlaces φ ε k ∧
  declSet ε j = declSet ε k ∧ reflOnto j k ∧ dayLens φ ε j = dayLens φ ε k ∧
  nightLens φ ε j = nightLens φ ε k ∧ shadows φ ε j = shadows φ ε k

/-- 2.40-42: Aries (north of the equator) and Libra (south) are not between the same parallels
and rise and set at different places (sign interiors; their first points lie on the equator). -/
def c01 : Prop := ∀ ε φ, Std ε φ →
  (∀ l ∈ Ioo 0 (π / 6), 0 < (ecl ε l).2.2) ∧ (∀ l ∈ Ioo π (7 * π / 6), (ecl ε l).2.2 < 0) ∧
  (∀ a ∈ Ioo 0 (π / 6), ∀ b ∈ Ioo π (7 * π / 6),
    Disjoint (risePlace φ (ecl ε a)) (risePlace φ (ecl ε b)) ∧
    Disjoint (setPlace φ (ecl ε a)) (setPlace φ (ecl ε b)))

/-- 2.44-45: the true syzygies are exactly the six pairs (signs between the same parallels), and
each pair rises and sets at the same places, is equidistant from the tropical points, has equal
days and nights and the same gnomon lines. -/
def c02 : Prop := ∀ ε φ, Std ε φ →
  (∀ j k : Fin 12, j ≠ k → (declSet ε j = declSet ε k ↔ isSyz j k)) ∧
  (∀ j k : Fin 12, isSyz j k → syzProps φ ε j k)

/-- 4.3-4 -/
def c03 : Prop :=
  (∃ φ ∈ Icc (-(π / 2)) (π / 2), alt φ (0, 0, 1) < 0 ∧ 0 < alt φ (0, 0, -1)) ∧
  (∃ φ ∈ Icc (-(π / 2)) (π / 2), alt φ (0, 0, 1) = 0 ∧ alt φ (0, 0, -1) = 0)

/-- 5.10: equator greatest, tropics next, arctic circles least (our latitude). -/
def c04 : Prop := ∀ ε φ, Std ε φ →
  radius (sin ε) < radius 0 ∧ radius (-sin ε) < radius 0 ∧
  radius (cos φ) < radius (sin ε) ∧ radius (cos φ) < radius (-sin ε) ∧
  radius (-cos φ) < radius (sin ε) ∧ radius (-cos φ) < radius (-sin ε)

/-- 5.19-22: the summer tropic is cut unequally, more above; more unequal northward until wholly
above, less unequal southward until bisected. -/
def c05 : Prop := ∀ ε, 0 < ε → ε < π / 2 →
  (∀ φ, Std ε φ → nightLen φ (par ε) < dayLen φ (par ε)) ∧
  StrictMonoOn (fun φ => dayLen φ (par ε) - nightLen φ (par ε)) (Icc 0 (π / 2 - ε)) ∧
  (∃ φ, 0 < φ ∧ φ < π / 2 ∧ dayLen φ (par ε) = 2 * π) ∧
  dayLen 0 (par ε) = nightLen 0 (par ε)

/-- 5.26 -/
def c06 : Prop := ∀ φ ∈ Ioo (-(π / 2)) (π / 2), dayLen φ (par 0) = π ∧ nightLen φ (par 0) = π

/-- 5.27 -/
def c07 : Prop := ∀ ε φ, Std ε φ →
  dayLen φ (par (-ε)) < nightLen φ (par (-ε)) ∧
  dayLen φ (par ε) = nightLen φ (par (-ε)) ∧ nightLen φ (par ε) = dayLen φ (par (-ε)) ∧
  sSup (range fun l => dayLen φ (ecl ε l)) = sSup (range fun l => nightLen φ (ecl ε l)) ∧
  sInf (range fun l => dayLen φ (ecl ε l)) = sInf (range fun l => nightLen φ (ecl ε l))

/-- 5.30-36 -/
def c08 : Prop := ∀ ε, 0 < ε → ε < π / 2 →
  StrictMonoOn (fun φ => radius (cos φ)) (Icc 0 (π / 2)) ∧
  (∃ φ₀ ∈ Ioo 0 (π / 2), parallel (cos φ₀) = parallel (sin ε) ∧
    ∀ φ ∈ Ioo φ₀ (π / 2), radius (sin ε) < radius (cos φ)) ∧
  (parallel (cos (π / 2)) = horizon (π / 2) ∧ parallel (cos (π / 2)) = parallel 0 ∧
    radius (cos (π / 2)) = radius 0) ∧
  (alt 0 (0, 0, 1) = 0 ∧ alt 0 (0, 0, -1) = 0 ∧ radius (cos 0) = 0)

/-- 5.40 -/
def c09 : Prop := ∀ ε φ, 0 < ε → ε < π / 2 → 0 < φ → φ < π / 2 →
  radius (sin ε) < radius (cos φ) →
  cos φ < sin ε ∧ 0 < cos φ ∧ -cos φ < 0 ∧ -sin ε < -cos φ

/-- 5.44 -/
def c10 : Prop := ∀ δ ∈ Ioo (-(π / 2)) (π / 2), dayLen 0 (par δ) = nightLen 0 (par δ)

/-- 5.47-48: tropic-equator distance is `ε` at every latitude; tropic-arctic and
arctic-pole distances vary. -/
def c11 : Prop := ∀ ε, 0 < ε → ε < π / 2 →
  (∃ φ₁ ∈ Ioo 0 (π / 2), ∃ φ₂ ∈ Ioo 0 (π / 2), |π / 2 - φ₁ - ε| ≠ |π / 2 - φ₂ - ε|) ∧
  (∃ φ₁ ∈ Ioo 0 (π / 2), ∃ φ₂ ∈ Ioo 0 (π / 2), π / 2 - (π / 2 - φ₁) ≠ π / 2 - (π / 2 - φ₂))

/-- 5.50: colures (great circles through the poles and the tropical, resp. equinoctial points)
have unseen parts, the equator, tropics, ecliptic and arctic circle are seen whole, and the
colures cut the ecliptic into four equal parts. -/
def c12 : Prop := ∀ ε φ, Std ε φ →
  (∃ p, onSphere p ∧ p.1 = 0 ∧ ∀ t, alt φ (rot t p) < 0) ∧
  (∃ p, onSphere p ∧ p.2.1 = 0 ∧ ∀ t, alt φ (rot t p) < 0) ∧
  (∀ p, onSphere p → (p.2.2 = 0 ∨ p.2.2 = sin ε ∨ p.2.2 = -sin ε ∨ p.2.2 = cos φ ∨
      ∃ l, p = ecl ε l) → ∃ t, 0 ≤ alt φ (rot t p)) ∧
  {l | l ∈ Ico 0 (2 * π) ∧ (ecl ε l).1 = 0} = {π / 2, 3 * π / 2} ∧
  {l | l ∈ Ico 0 (2 * π) ∧ (ecl ε l).2.1 = 0} = {0, π} ∧
  arccos (dot (ecl ε 0) (ecl ε (π / 2))) = arccos (dot (ecl ε (π / 2)) (ecl ε π)) ∧
  arccos (dot (ecl ε (π / 2)) (ecl ε π)) = arccos (dot (ecl ε π) (ecl ε (3 * π / 2))) ∧
  arccos (dot (ecl ε π) (ecl ε (3 * π / 2))) = arccos (dot (ecl ε (3 * π / 2)) (ecl ε 0))

/-- 5.52 -/
def c13 : Prop := ∀ ε, 0 < ε → ε < π / 2 →
  radius (sin ε) = radius (-sin ε) ∧
  range (ecl ε) ∩ parallel (sin ε) = {ecl ε (π / 2)} ∧
  range (ecl ε) ∩ parallel (-sin ε) = {ecl ε (3 * π / 2)} ∧
  range (ecl ε) ∩ parallel 0 = {ecl ε 0, ecl ε π} ∧ ecl ε π = -ecl ε 0

/-- observer at latitude `φ`, longitude `ℓ`: the sky is turned by `t + ℓ` at time `t` -/
def horizonAt (φ ℓ t : ℝ) : Set P3 := {p | onSphere p ∧ alt φ (rot (t + ℓ) p) = 0}
noncomputable def dayLenAt (φ ℓ : ℝ) (p : P3) : ℝ :=
  (volume {t : ℝ | t ∈ Ico 0 (2 * π) ∧ 0 < alt φ (rot (t + ℓ) p)}).toReal
/-- upper (`up`) or lower half of the meridian (circle through zenith and poles) -/
def meridian (φ ℓ t : ℝ) (up : Bool) : Set P3 :=
  {p | onSphere p ∧ ∃ a b : ℝ, (if up then 0 ≤ a else a ≤ 0) ∧
    rot (t + ℓ) p = a • zen φ + b • ((0, 0, 1) : P3)}
def shadowLineAt (φ ℓ : ℝ) (p : P3) : Set P3 :=
  {x | ∃ t, 0 < alt φ (rot (t + ℓ) p) ∧ x = -(alt φ (rot (t + ℓ) p))⁻¹ • rot (t + ℓ) p}

/-- 5.60: on the same parallel, different horizons, same day lengths, different beginnings of
days. -/
def c14 : Prop := ∀ φ ∈ Ioo (-(π / 2)) (π / 2), ∀ ℓ ℓ' : ℝ, (ℓ : Real.Angle) ≠ ℓ' →
  (∀ t, horizonAt φ ℓ t ≠ horizonAt φ ℓ' t) ∧
  (∀ p, dayLenAt φ ℓ p = dayLenAt φ ℓ' p) ∧
  (∀ p t, risesAt φ p (t + ℓ) → ¬ risesAt φ p (t + ℓ'))

/-- 5.66-67: north-south the meridian stays the same; east-west it changes. -/
def c15 : Prop := ∀ φ ∈ Ioo (-(π / 2)) (π / 2), ∀ ℓ t,
  (∀ φ' ∈ Ioo (-(π / 2)) (π / 2), meridian φ ℓ t true = meridian φ' ℓ t true) ∧
  (∀ ℓ' : ℝ, (ℓ : Real.Angle) ≠ ℓ' → meridian φ ℓ t true ≠ meridian φ ℓ' t true)

/-- 6.3-4: equal arcs of the ecliptic (the sun's daily arcs) do not rise in equal times. -/
def c16 : Prop := ∀ ε φ, Std ε φ → ∀ d ∈ Ioo 0 (π / 6),
  ∃ a b, riseTime φ ε a (a + d) ≠ riseTime φ ε b (b + d)

/-- 6.13-17 -/
def c17 : Prop := ∀ ε, 0 < ε → ε < π / 2 →
  (∃ φ ∈ Ioo 0 (π / 2), dayLen φ (ecl ε (π / 2)) = 2 * π) ∧
  (∃ φ ∈ Ioo 0 (π / 2), {l | l ∈ Ico 0 (2 * π) ∧ dayLen φ (ecl ε l) = 2 * π} =
      Icc (π / 2 - π / 12) (π / 2 + π / 12)) ∧
  (∃ φ ∈ Ioo 0 (π / 2), {l | l ∈ Ico 0 (2 * π) ∧ dayLen φ (ecl ε l) = 2 * π} =
      Icc (π / 2 - π / 6) (π / 2 + π / 6)) ∧
  (∀ l ∈ Ioo 0 π, ∀ t, 0 < alt (π / 2) (rot t (ecl ε l))) ∧
  (∀ l ∈ Ioo π (2 * π), ∀ t, alt (π / 2) (rot t (ecl ε l)) < 0) ∧
  horizon (π / 2) = parallel 0

/-- 6.24-28 -/
def c18 : Prop := ∀ ε, 0 < ε → ε < π / 2 →
  (∀ φ, Std ε φ →
    (∀ δ ∈ Ioc 0 ε, nightLen φ (par δ) < dayLen φ (par δ)) ∧
    (∀ δ ∈ Ico (-ε) 0, dayLen φ (par δ) < nightLen φ (par δ))) ∧
  (∀ δ ∈ Icc (-ε) ε, dayLen 0 (par δ) = nightLen 0 (par δ)) ∧
  (∀ t p, rot (t + 2 * π) p = rot t p)

/-- 6.39 -/
def c19 : Prop := ∀ ε φ, 0 < ε → ε < π / 2 → φ ∈ Ioo (-(π / 2)) (π / 2) → ∀ a b,
  dayLen φ (ecl ε b) - dayLen φ (ecl ε a) = nightLen φ (ecl ε a) - nightLen φ (ecl ε b)

/-- 6.40-43 -/
def c20 : Prop := ∀ ε φ, Std ε φ →
  (∀ l ∈ Ioo 0 π, nightLen φ (ecl ε l) < dayLen φ (ecl ε l)) ∧
  (∀ l ∈ Ioo π (2 * π), dayLen φ (ecl ε l) < nightLen φ (ecl ε l)) ∧
  StrictMonoOn (fun l => dayLen φ (ecl ε l)) (Icc (3 * π / 2) (5 * π / 2)) ∧
  StrictMonoOn (fun l => nightLen φ (ecl ε l)) (Icc (π / 2) (3 * π / 2))

/-- 6.44 (the view reported): the days in Cancer are the longest, the nights in Capricorn the
longest. -/
def c21 : Prop := ∀ ε φ, Std ε φ →
  (∀ l ∈ Ioo (π / 2) (2 * π / 3), ∀ l' ∈ Ico 0 (2 * π) \ Icc (π / 2) (2 * π / 3),
    dayLen φ (ecl ε l') < dayLen φ (ecl ε l)) ∧
  (∀ l ∈ Ioo (3 * π / 2) (5 * π / 3), ∀ l' ∈ Ico 0 (2 * π) \ Icc (3 * π / 2) (5 * π / 3),
    nightLen φ (ecl ε l') < nightLen φ (ecl ε l))

/-- 6.45-50 -/
def c22 : Prop := ∀ ε φ, Std ε φ →
  (∀ j k : Fin 12, isSyz j k → dayLens φ ε j = dayLens φ ε k ∧ nightLens φ ε j = nightLens φ ε k) ∧
  syzProps φ ε 2 3 ∧
  (reflOnto 8 9 ∧ declSet ε 8 = declSet ε 9 ∧ dayLens φ ε 8 = dayLens φ ε 9 ∧
    nightLens φ ε 8 = nightLens φ ε 9)

/-- 7.1-3 -/
def c23 : Prop := ∀ φ ∈ Ioo (-(π / 2)) (π / 2), ∀ p : P3,
  (∀ t, (rot t p).2.2 = p.2.2 ∧ (rot t p).1 ^ 2 + (rot t p).2.1 ^ 2 = p.1 ^ 2 + p.2.1 ^ 2) ∧
  (∀ t t', risesAt φ p t → risesAt φ p t' → rot t p = rot t' p) ∧
  (∀ t t', setsAt φ p t → setsAt φ p t' → rot t p = rot t' p)

/-- 7.4-6 -/
def c24 : Prop := ∀ ε φ, Std ε φ →
  (∃ a b, ¬ (risePlace φ (ecl ε a) = risePlace φ (ecl ε b))) ∧
  (∃ a b, ¬ (setPlace φ (ecl ε a) = setPlace φ (ecl ε b))) ∧
  (⋃ l, risePlace φ (ecl ε l)) =
    {q | onSphere q ∧ alt φ q = 0 ∧ 0 < q.2.1 ∧ -sin ε ≤ q.2.2 ∧ q.2.2 ≤ sin ε} ∧
  (⋃ l, risePlace φ (ecl ε l)) = ⋃ l ∈ Icc (π / 2) (3 * π / 2), risePlace φ (ecl ε l)

/-- 7.9-11 (first clause; "upright / oblique" is left as too vague) -/
def c25 : Prop := ∀ ε φ, Std ε φ →
  (∃ j k : Fin 12, signRise φ ε j ≠ signRise φ ε k) ∧
  (∃ j k : Fin 12, signSet φ ε j ≠ signSet φ ε k)

/-- 7.13-17: in each night a semicircle rises and one sets; Aries-Virgo rises faster than
Libra-Pisces. -/
def c26 : Prop := ∀ ε φ, Std ε φ →
  (∀ l, riseTime φ ε (l + π) (l + 2 * π) = nightLen φ (ecl ε l)) ∧
  (∀ l, setTime φ ε l (l + π) = nightLen φ (ecl ε l)) ∧
  riseTime φ ε 0 π < riseTime φ ε π (2 * π)

def Longest (f : Fin 12 → ℝ) (k : Fin 12) : Prop := ∀ j, j ≠ k → f j < f k
def Least (f : Fin 12 → ℝ) (k : Fin 12) : Prop := ∀ j, j ≠ k → f k < f j
def Middle (f : Fin 12 → ℝ) (k : Fin 12) : Prop := (∃ j, f j < f k) ∧ ∃ j, f k < f j

/-- 7.18-22 (the ancients' view) -/
def c27 : Prop := ∀ ε φ, Std ε φ →
  Longest (signRise φ ε) 6 ∧ Longest (signSet φ ε) 0 ∧
  Least (signRise φ ε) 0 ∧ Least (signSet φ ε) 6 ∧
  Middle (signRise φ ε) 3 ∧ Middle (signSet φ ε) 9 ∧
  Middle (signRise φ ε) 9 ∧ Middle (signSet φ ε) 3

/-- 7.23-31 -/
def c28 : Prop := ∀ ε φ, Std ε φ →
  declSet ε 2 = declSet ε 3 ∧ dayLens φ ε 2 = dayLens φ ε 3 ∧ declSet ε 8 = declSet ε 9 ∧
  signRise φ ε 5 = signRise φ ε 6 ∧ signSet φ ε 11 = signSet φ ε 0 ∧
  (∀ j, j ≠ 5 → j ≠ 6 → signRise φ ε j < signRise φ ε 6) ∧
  (∀ j, j ≠ 11 → j ≠ 0 → signSet φ ε j < signSet φ ε 0) ∧
  signRise φ ε 11 = signRise φ ε 0 ∧ signSet φ ε 5 = signSet φ ε 6 ∧
  (∀ j, j ≠ 11 → j ≠ 0 → signRise φ ε 0 < signRise φ ε j) ∧
  (∀ j, j ≠ 5 → j ≠ 6 → signSet φ ε 6 < signSet φ ε j) ∧
  Middle (signRise φ ε) 2 ∧ Middle (signRise φ ε) 3 ∧
  Middle (signSet φ ε) 8 ∧ Middle (signSet φ ε) 9 ∧
  Middle (signRise φ ε) 8 ∧ Middle (signRise φ ε) 9 ∧
  Middle (signSet φ ε) 2 ∧ Middle (signSet φ ε) 3

/-- 7.32 -/
def c29 : Prop := ∀ ε φ, Std ε φ → ∀ a b, a < b → b < a + 2 * π →
  riseTime φ ε a b = setTime φ ε (π - b) (π - a) ∧
  riseTime φ ε a b = riseTime φ ε (-b) (-a) ∧ setTime φ ε a b = setTime φ ε (-b) (-a)

/-- 7.37 -/
def c30 : Prop := ∀ ε φ, Std ε φ → ∀ k : Fin 12,
  ((∀ j, signRise φ ε j ≤ signRise φ ε k) → ∀ j, signSet φ ε k ≤ signSet φ ε j) ∧
  ((∀ j, signRise φ ε k ≤ signRise φ ε j) → ∀ j, signSet φ ε j ≤ signSet φ ε k)

/-- 8.44-45: `F` full (30-day) and `H` hollow (29-day) months making up a period of `F + H`
months of mean length `m`. (That the month exceeds 29 1/2 days is empirical.) -/
def c32 : Prop := ∀ (F H : ℕ) (m : ℝ), 0 < F + H → (30 * F + 29 * H : ℝ) = (F + H) * m →
  (m = 29.5 → F = H) ∧ (29.5 < m → H < F)

/-- true morning rising / evening setting / morning setting / evening rising of a star `q` with
the sun at ecliptic longitude `s` -/
def MR (φ ε : ℝ) (q : P3) (s : ℝ) : Prop := ∃ t, risesAt φ q t ∧ risesAt φ (ecl ε s) t
def ES (φ ε : ℝ) (q : P3) (s : ℝ) : Prop := ∃ t, setsAt φ q t ∧ setsAt φ (ecl ε s) t
def MS (φ ε : ℝ) (q : P3) (s : ℝ) : Prop := ∃ t, setsAt φ q t ∧ risesAt φ (ecl ε s) t
def ER (φ ε : ℝ) (q : P3) (s : ℝ) : Prop := ∃ t, risesAt φ q t ∧ setsAt φ (ecl ε s) t

/-- 13.29 -/
def c45 : Prop := ∀ ε φ, Std ε φ →
  (∀ l s, (MR φ ε (ecl ε l) s ↔ ES φ ε (ecl ε l) s) ∧ (MS φ ε (ecl ε l) s ↔ ER φ ε (ecl ε l) s)) ∧
  (∀ q, onSphere q → (∀ l, q ≠ ecl ε l) → (∃ t, risesAt φ q t) →
    ¬ (∀ s, MR φ ε q s ↔ ES φ ε q s) ∧ ¬ (∀ s, MS φ ε q s ↔ ER φ ε q s))

/-- 14.1-3 -/
def c46 : Prop := ∀ φ, 0 < φ → φ < π / 2 → ∀ p, onSphere p →
  (p.2.2 = 0 → dayLen φ p = nightLen φ p) ∧ (0 < p.2.2 → nightLen φ p < dayLen φ p) ∧
  (p.2.2 < 0 → dayLen φ p < nightLen φ p)

noncomputable def firstSet (φ : ℝ) (p : P3) (t : ℝ) : ℝ := sInf {s | 0 < s ∧ setsAt φ p (t + s)}
noncomputable def firstRise (φ : ℝ) (p : P3) (t : ℝ) : ℝ := sInf {s | 0 < s ∧ risesAt φ p (t + s)}

/-- 14.4-8 (Aratus' example of Taurus and Auriga is left out: it depends on star positions) -/
def c47 : Prop := ∀ φ, 0 < φ → φ < π / 2 →
  (∀ p q t, onSphere p → onSphere q → risesAt φ p t → risesAt φ q t → p.2.2 < q.2.2 →
    firstSet φ p t < firstSet φ q t) ∧
  (∀ p q t, onSphere p → onSphere q → setsAt φ p t → setsAt φ q t → q.2.2 < p.2.2 →
    firstRise φ p t < firstRise φ q t) ∧
  (∃ p q t s, onSphere p ∧ onSphere q ∧ 0 < s ∧ risesAt φ p t ∧ risesAt φ q (t + s) ∧
    t + firstSet φ p t = t + s + firstSet φ q (t + s)) ∧
  (∃ p q t s, onSphere p ∧ onSphere q ∧ 0 < s ∧ risesAt φ p t ∧ risesAt φ q (t + s) ∧
    t + s + firstSet φ q (t + s) < t + firstSet φ p t) ∧
  (∃ p q t s, onSphere p ∧ onSphere q ∧ 0 < s ∧ setsAt φ p t ∧ setsAt φ q (t + s) ∧
    t + firstRise φ p t = t + s + firstRise φ q (t + s)) ∧
  (∃ p q t s, onSphere p ∧ onSphere q ∧ 0 < s ∧ setsAt φ p t ∧ setsAt φ q (t + s) ∧
    t + s + firstRise φ q (t + s) < t + firstRise φ p t)

/-- 16.13-18 (eclipse sizes and the 400-stade tolerances are physical and left out) -/
def c48 : Prop := ∀ ε, 0 < ε → ε < π / 2 → ∀ φ ∈ Ioo (-(π / 2)) (π / 2),
  (∀ ℓ ℓ' : ℝ, (ℓ : Real.Angle) ≠ ℓ' →
    (∀ p, dayLenAt φ ℓ p = dayLenAt φ ℓ' p) ∧ (∀ p, shadowLineAt φ ℓ p = shadowLineAt φ ℓ' p) ∧
    (∀ p t, risesAt φ p (t + ℓ) → ¬ risesAt φ p (t + ℓ'))) ∧
  (∀ φ' ∈ Ioo (-(π / 2)) (π / 2), φ ≠ φ' → ∀ ℓ,
    (∃ l, dayLenAt φ ℓ (ecl ε l) ≠ dayLenAt φ' ℓ (ecl ε l)) ∧
    (∃ l, shadowLineAt φ ℓ (ecl ε l) ≠ shadowLineAt φ' ℓ (ecl ε l)) ∧
    (∀ t b, meridian φ ℓ t b = meridian φ' ℓ t b))

/-- 18.12 -/
def c50 : Prop := ∀ a b c : ℕ, 0 < a → a < b → b < c → b - a = c - b → a + c = 2 * b

end

end OldestOpen.Listed.r3u31.Blind
