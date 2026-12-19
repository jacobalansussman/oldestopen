import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u30, blind statements

Conventions not fixed by the rules:

* Santong calendar (c01–c04): the constants are those of Hanshu 21: 中法 140530, 元法 4617, 月法 2392,
  日法 81, 章歲 19, 章月 235, and the planets' (見復數 = 見中法, 歲數) pairs.  In c01 the `k`-th appearance
  falls `k · 歲數 / 見復數` years after the epoch, and year `Y` is the interval `(Y-1, Y]`.
* Canon (c14, c15): a note is given by its sounding length, measured to the end of the canon; an interval is
  the ratio longer : shorter (fourth 4/3, fifth 3/2, octave 2, tone 9/8, leimma 256/243).
* Celestial sphere (Manilius, Geminus, Strabo 2.5.43): the unit sphere in `Fin 3 → ℝ`, the earth a point at
  its centre, the axis the `z`-axis, one revolution every 24 equinoctial hours (westward).  An observer at
  latitude `φ` has zenith `(cos φ, 0, sin φ)` and the east point `(0,1,0)`.  The ecliptic is the great circle of
  obliquity `ε` (`0 < ε < π/2`), longitude `l` measured from the vernal equinox; the twelve signs are the
  closed twelfths `[kπ/6, (k+1)π/6]`, Aries = 0, Cancer = 3, Libra = 6, Capricorn = 9.  The sun keeps its
  longitude through one day.  Day length = Lebesgue measure of the hours in `[0,24)` with the sun strictly
  above the horizon.  Manilius' solstices at 8° of the signs (III.257) are taken as the solstitial points.
  "Our" latitudes are `0 < φ`; where days must be neither 0 nor 24 hours, `|φ| < π/2 - ε`.
* Rising: the ecliptic point on the horizon with the preceding longitudes above it (descending: below).
* Eccentric (c42, c43): plane `ℂ`, zodiac centre `0`, sun circle centre `c`, radius `R`; uniform motion makes
  the time of a season proportional to the arc (angle about `c`) lying in that quadrant.  In c43 the
  displacement of the eccentre toward the Aries–Gemini quadrant (Geminus' figure) is a hypothesis.
* Solids (c19, c20): any similar copy of the standard cube, tetrahedron, octahedron, icosahedron; vertices
  are extreme points, faces the 2-dimensional exposed faces.  "Equal angles" of the pyramid is read as the
  same number of angles (four).
-/

namespace OldestOpen.Listed.r3u30.Blind

open Real EuclideanGeometry MeasureTheory
open OldestOpen.Euclid (Pt area Constructible)

/-! ## Santong calendar -/

/-- (見復數, 歲數) of Jupiter, Venus, Saturn, Mars, Mercury. -/
def planetCycles : List (ℕ × ℕ) :=
  [(1583, 1728), (2161, 3456), (4175, 4320), (6469, 13824), (29041, 9216)]

def c01 : Prop :=
  ∀ p ∈ planetCycles, ∀ Y : ℕ,
    ((Finset.Icc 1 (Y * p.1)).filter (fun k => k * p.2 ≤ Y * p.1)).card = Y * p.1 / p.2 ∧
    (Y * p.1 % p.2 < p.1 →
      (Y : ℚ) - 1 < ((Y * p.1 / p.2 : ℕ) : ℚ) * p.2 / p.1 ∧
        ((Y * p.1 / p.2 : ℕ) : ℚ) * p.2 / p.1 ≤ Y) ∧
    (p.1 ≤ Y * p.1 % p.2 ∧ Y * p.1 % p.2 < 2 * p.1 →
      (Y : ℚ) - 2 < ((Y * p.1 / p.2 : ℕ) : ℚ) * p.2 / p.1 ∧
        ((Y * p.1 / p.2 : ℕ) : ℚ) * p.2 / p.1 ≤ Y - 1) ∧
    (2 * p.1 ≤ Y * p.1 % p.2 →
      (Y : ℚ) - 3 < ((Y * p.1 / p.2 : ℕ) : ℚ) * p.2 / p.1 ∧
        ((Y * p.1 / p.2 : ℕ) : ℚ) * p.2 / p.1 ≤ Y - 2)

/-- Leap months by the end of year `k` of the 19-year 章: 235k/19 − 12k. -/
def c02 : Prop :=
  (∀ p ∈ [(3, 1), (6, 2), (9, 3), (11, 4), (14, 5), (17, 6), (19, 7)],
      235 * p.1 / 19 - 12 * p.1 = p.2) ∧
  (Finset.Icc 1 19).filter (fun k => 235 * (k - 1) / 19 - 12 * (k - 1) < 235 * k / 19 - 12 * k) =
    {3, 6, 9, 11, 14, 17, 19}

def c03 : Prop :=
  (∀ n : ℕ, 2597 ≤ n * 140530 % 4617 → (n + 1) * 140530 / 4617 - n * 140530 / 4617 = 31) ∧
  (∀ n : ℕ, 38 ≤ n * 2392 % 81 → (n + 1) * 2392 / 81 - n * 2392 / 81 = 30)

def c04 : Prop :=
  ∀ a b c d e f : ℕ, 0 < c → 0 < f →
    ((a : ℚ) + b / c) * ((d : ℚ) + e / f) = (((a * c + b) * (d * f + e) : ℕ) : ℚ) / ((c * f : ℕ) : ℚ)

/-! ## Strabo -/

def c08 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 →
    ¬ (dist A B < dist A C ∨ dist A B < dist B C)

/-! ## Thrasyllus -/

def c14 : Prop :=
  ∀ L : ℝ, 0 < L →
    let prosl := L; let hyp := 2 * L / 3; let mese := L / 2; let neteD := L / 3
    let hyper := 3 * L / 4; let neteH := L / 4
    mese / neteD = 3 / 2 ∧ hyp / neteD = 2 ∧ prosl / neteD = 3 ∧ hyp / mese = 4 / 3 ∧
    prosl / mese = 2 ∧ prosl / hyp = 3 / 2 ∧ hyp - mese = mese - neteD ∧
    neteD / neteH = 4 / 3 ∧ mese / neteH = 2 ∧ hyp / neteH = 8 / 3 ∧ hyper / neteH = 3 ∧
    prosl / neteH = 4 ∧ prosl / hyper = 4 / 3 ∧ hyper / mese = 3 / 2 ∧ hyper / hyp = 9 / 8 ∧
    hyper - hyp = neteD - neteH

def c15 : Prop :=
  (4 / 3 : ℝ) = (9 / 8) ^ 2 * (256 / 243) ∧
  (∀ x : ℝ, 0 < x → (x + x / 8) / x = 9 / 8 ∧ x / (x - x / 9) = 9 / 8) ∧
  ∀ L : ℝ, 0 < L →
    (L / 3) / (L / 4 * (9 / 8) ^ 2) = 256 / 243 ∧
    (L / 2) / (L / 3 * (9 / 8) ^ 3) = 256 / 243 ∧
    (2 * L / 3) / (L / 2 * (9 / 8) ^ 2) = 256 / 243 ∧
    (L * 8 / 9) / (2 * L / 3 * (9 / 8) ^ 2) = 256 / 243

/-! ## Timaeus Locrus -/

def c16 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a / b = b / c →
    b / a = c / b ∧ a / b = b / c ∧ b / c = a / b

def c18 : Prop :=
  (∀ P Q R : Pt, Q ≠ R → ∠ P Q R = π / 2 → dist P Q ^ 2 = 3 * dist Q R ^ 2 →
    ∃ S : Pt, dist P R = dist R S ∧ dist R S = dist S P ∧ Q ∈ line[ℝ, R, S] ∧ ∠ P Q S = π / 2 ∧
      dist R Q = dist Q S ∧ area (convexHull ℝ {P, Q, R}) = area (convexHull ℝ {P, Q, S})) ∧
  (∀ P Q R : Pt, Q ≠ R → ∠ P Q R = π / 2 → dist P Q ^ 2 = 3 * dist Q R ^ 2 →
    dist P Q ≠ dist Q R ∧ dist Q R ≠ dist P R ∧ dist P Q ≠ dist P R) ∧
  (∀ P Q R : Pt, Q ≠ R → ∠ P Q R = π / 2 → dist P Q = dist Q R → dist P R ≠ dist P Q)

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def p3 (a b c : ℝ) : E3 := !₂[a, b, c]

/-- `K` is a similar copy of `M`. -/
def IsSimilarCopy (K M : Set E3) : Prop :=
  ∃ (f : E3 ≃ᵃⁱ[ℝ] E3) (s : ℝ), 0 < s ∧ K = (fun x => f (s • x)) '' M

/-- Faces: 2-dimensional exposed faces. -/
def faces (K : Set E3) : Set (Set E3) :=
  {F | IsExposed ℝ K F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2}

def EquilateralFaces (K : Set E3) : Prop :=
  ∀ F ∈ faces K, ∃ a b c : E3, F = convexHull ℝ {a, b, c} ∧ dist a b = dist b c ∧
    dist b c = dist c a ∧ 0 < dist a b

noncomputable def cubeModel : Set E3 :=
  convexHull ℝ {x | ∃ a b c : ℝ, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ (c = 0 ∨ c = 1) ∧ x = p3 a b c}

noncomputable def tetraModel : Set E3 :=
  convexHull ℝ {p3 1 1 1, p3 1 (-1) (-1), p3 (-1) 1 (-1), p3 (-1) (-1) 1}

noncomputable def octaModel : Set E3 :=
  convexHull ℝ {p3 1 0 0, p3 (-1) 0 0, p3 0 1 0, p3 0 (-1) 0, p3 0 0 1, p3 0 0 (-1)}

noncomputable def icosaModel : Set E3 :=
  convexHull ℝ {x | ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧ (b = goldenRatio ∨ b = -goldenRatio) ∧
    (x = p3 0 a b ∨ x = p3 a b 0 ∨ x = p3 b 0 a)}

def IsSquare (A B C D : Pt) : Prop :=
  0 < dist A B ∧ dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A ∧
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

def c19 : Prop :=
  (∀ A B C D : Pt, IsSquare A B C D →
    let O := midpoint ℝ A C
    let V : Fin 4 → Pt := ![A, B, C, D]
    let T : Fin 4 → Set Pt := fun i => convexHull ℝ {O, V i, V (i + 1)}
    (∀ i, ∠ (V i) O (V (i + 1)) = π / 2 ∧ dist O (V i) = dist O (V (i + 1))) ∧
    (⋃ i, T i) = convexHull ℝ {A, B, C, D} ∧ ∀ i j, i ≠ j → area (T i ∩ T j) = 0) ∧
  ∀ K, IsSimilarCopy K cubeModel → (faces K).ncard = 6 ∧ (Set.extremePoints ℝ K).ncard = 8

def c20 : Prop :=
  (∀ A B C : Pt, 0 < dist A B → dist A B = dist B C → dist B C = dist C A →
    let G := Finset.univ.centroid ℝ ![A, B, C]
    let V : Fin 6 → Pt := ![A, B, B, C, C, A]
    let M : Fin 6 → Pt := ![midpoint ℝ A B, midpoint ℝ A B, midpoint ℝ B C, midpoint ℝ B C,
      midpoint ℝ C A, midpoint ℝ C A]
    let T : Fin 6 → Set Pt := fun i => convexHull ℝ {G, V i, M i}
    (∀ i, ∠ G (M i) (V i) = π / 2 ∧ dist (V i) (M i) ^ 2 = 3 * dist G (M i) ^ 2) ∧
    (⋃ i, T i) = convexHull ℝ {A, B, C} ∧ ∀ i j, i ≠ j → area (T i ∩ T j) = 0) ∧
  (∀ K, IsSimilarCopy K tetraModel →
    EquilateralFaces K ∧ (faces K).ncard = 4 ∧ (Set.extremePoints ℝ K).ncard = 4) ∧
  (∀ K, IsSimilarCopy K octaModel →
    EquilateralFaces K ∧ (faces K).ncard = 8 ∧ (Set.extremePoints ℝ K).ncard = 6) ∧
  (∀ K, IsSimilarCopy K icosaModel →
    EquilateralFaces K ∧ (faces K).ncard = 20 ∧ (Set.extremePoints ℝ K).ncard = 12)

/-! ## Celestial sphere -/

def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Ecliptic point of longitude `l`. -/
noncomputable def ecl (ε l : ℝ) : Fin 3 → ℝ := ![cos l, sin l * cos ε, sin l * sin ε]

/-- Unit tangent to the ecliptic at longitude `l` (direction of increasing longitude). -/
noncomputable def eclT (ε l : ℝ) : Fin 3 → ℝ := ![-sin l, cos l * cos ε, cos l * sin ε]

/-- Position at hour `t` of the sky point `p` (westward diurnal rotation). -/
noncomputable def rot (t : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![cos (2 * π * t / 24) * p 0 + sin (2 * π * t / 24) * p 1,
    -sin (2 * π * t / 24) * p 0 + cos (2 * π * t / 24) * p 1, p 2]

noncomputable def zen (φ : ℝ) : Fin 3 → ℝ := ![cos φ, 0, sin φ]

def above (φ t : ℝ) (p : Fin 3 → ℝ) : Prop := 0 < dot3 (rot t p) (zen φ)

noncomputable def upTime (φ : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (volume {t ∈ Set.Ico (0 : ℝ) 24 | above φ t p}).toReal

noncomputable def dayLen (ε φ l : ℝ) : ℝ := upTime φ (ecl ε l)

def ascends (ε φ t l : ℝ) : Prop :=
  dot3 (rot t (ecl ε l)) (zen φ) = 0 ∧ dot3 (rot t (eclT ε l)) (zen φ) < 0

def descends (ε φ t l : ℝ) : Prop :=
  dot3 (rot t (ecl ε l)) (zen φ) = 0 ∧ 0 < dot3 (rot t (eclT ε l)) (zen φ)

noncomputable def signArc (k : Fin 12) : Set ℝ := Set.Icc (((k : ℕ) : ℝ) * π / 6) ((((k : ℕ) : ℝ) + 1) * π / 6)

noncomputable def riseTime (ε φ : ℝ) (k : Fin 12) : ℝ :=
  (volume {t ∈ Set.Ico (0 : ℝ) 24 | ∃ l ∈ signArc k, ascends ε φ t l}).toReal

noncomputable def setTime (ε φ : ℝ) (k : Fin 12) : ℝ :=
  (volume {t ∈ Set.Ico (0 : ℝ) 24 | ∃ l ∈ signArc k, descends ε φ t l}).toReal

/-- On the upper meridian. -/
def culm (t : ℝ) (p : Fin 3 → ℝ) : Prop := rot t p 1 = 0 ∧ 0 < rot t p 0

/-- On the lower meridian. -/
def lowCulm (t : ℝ) (p : Fin 3 → ℝ) : Prop := rot t p 1 = 0 ∧ rot t p 0 < 0

/-- The declinations (heights `z`) swept by a sign: the parallels that contain it. -/
noncomputable def declSet (ε : ℝ) (k : Fin 12) : Set ℝ := (fun l => ecl ε l 2) '' signArc k

def c11 : Prop :=
  (∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| ≤ π / 2 →
    (∃ l, sin φ < ecl ε l 2) → (∃ l, ecl ε l 2 < sin φ) → |φ| < ε) ∧
  ∀ ε φ l : ℝ, 0 < ε → ε < π / 4 → |φ| ≤ π / 2 → (∀ t, above φ t (ecl ε l)) →
    ∀ u : Fin 3 → ℝ, dot3 u (zen φ) = 0 → u ≠ 0 →
      ∃ t c : ℝ, 0 < c ∧
        -(rot t (ecl ε l) - dot3 (rot t (ecl ε l)) (zen φ) • zen φ) = c • u

def c21 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| < π / 2 - ε → ∀ k, riseTime ε φ k = 2

def c22 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| < π / 2 - ε →
    ∃ t₁ l₁ t₂ l₂ : ℝ, ascends ε φ t₁ l₁ ∧ ascends ε φ t₂ l₂ ∧
      |dot3 (rot t₁ (eclT ε l₁)) (zen φ)| ≠ |dot3 (rot t₂ (eclT ε l₂)) (zen φ)|

def c23 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → 0 < φ → φ < π / 2 →
    (∀ l, dayLen ε φ l ≤ dayLen ε φ (π / 2)) ∧ (∀ l, dayLen ε φ (3 * π / 2) ≤ dayLen ε φ l) ∧
    dayLen ε φ (π / 2) - 12 = 12 - dayLen ε φ (3 * π / 2) ∧
    dayLen ε φ 0 = 12 ∧ dayLen ε φ π = 12

def c24 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| < π / 2 → ∀ l, 24 - dayLen ε φ l = dayLen ε φ (l + π)

def c25 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → 0 < φ → φ < π / 2 → ∃ l₁ l₂, dayLen ε φ l₁ ≠ dayLen ε φ l₂

def c26 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| ≤ π / 2 → |φ| ≠ π / 2 - ε → ∀ t,
    (volume {l ∈ Set.Ico (0 : ℝ) (2 * π) | above φ t (ecl ε l)}).toReal = π

def c27 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → 0 < φ → φ < π / 2 - ε →
    (∃ l₁ l₂, dayLen ε φ l₁ ≠ dayLen ε φ l₂) ∧ ¬ ∀ k, riseTime ε φ k = 2

def c28 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → 0 < φ → φ < π / 2 → ∀ l ∈ Set.Ico (0 : ℝ) (2 * π),
    (dayLen ε φ l = 12 ↔ (l = 0 ∨ l = π)) ∧ ((l = 0 ∨ l = π) → ecl ε l 2 = 0)

def c29 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → 0 < φ → φ < π / 2 - ε →
    StrictMonoOn (dayLen ε φ) (Set.Icc (-(π / 2)) (π / 2)) ∧
    StrictAntiOn (dayLen ε φ) (Set.Icc (π / 2) (3 * π / 2)) ∧
    dayLen ε φ (π / 2) = 24 - dayLen ε φ (3 * π / 2) ∧ dayLen ε φ (3 * π / 2) = 24 - dayLen ε φ (π / 2)

def c31 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    (∃ φ₁ φ₂ l, |φ₁| < π / 2 ∧ |φ₂| < π / 2 ∧ dayLen ε φ₁ l ≠ dayLen ε φ₂ l) ∧
    ∃ φ₁ φ₂, |φ₁| < π / 2 ∧ |φ₂| < π / 2 ∧
      dayLen ε φ₁ (π / 2) - dayLen ε φ₁ (3 * π / 2) ≠ dayLen ε φ₂ (π / 2) - dayLen ε φ₂ (3 * π / 2)

def c32 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 → dot3 (zen 0) ![0, 0, 1] = 0 ∧ ∀ k, riseTime ε 0 k = 2

def c33 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 → ∀ l, dayLen ε 0 l = 12

def c34 : Prop :=
  (∀ φ₁ φ₂ : ℝ, |φ₁| ≤ π / 2 → |φ₂| ≤ π / 2 → Real.arccos (dot3 (zen φ₁) (zen φ₂)) = |φ₁ - φ₂|) ∧
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → φ ≠ 0 → |φ| < π / 2 → ∃ l₁ l₂, dayLen ε φ l₁ ≠ dayLen ε φ l₂

def c35 : Prop :=
  ∀ φ : ℝ, 0 < φ → φ < π / 2 → ∀ p q : Fin 3 → ℝ, dot3 p p = 1 → dot3 q q = 1 → p 2 < q 2 →
    upTime φ p ≤ upTime φ q

def c36 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    (∀ p : Fin 3 → ℝ, dot3 p p = 1 → p 2 < 0 → AntitoneOn (fun φ => upTime φ p) (Set.Icc 0 (π / 2))) ∧
    (∃ φ, 0 < φ ∧ φ < π / 2 ∧ ∃ k, ∀ l ∈ signArc k, ∀ t, ¬ above φ t (ecl ε l)) ∧
    ∀ φ₁ φ₂ : ℝ, ∀ k, 0 ≤ φ₁ → φ₁ ≤ φ₂ → φ₂ ≤ π / 2 →
      (∀ l ∈ signArc k, ∀ t, ¬ above φ₁ t (ecl ε l)) → ∀ l ∈ signArc k, ∀ t, ¬ above φ₂ t (ecl ε l)

def c37 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    (∀ l ∈ Set.Ioo 0 π, ∀ t, above (π / 2) t (ecl ε l)) ∧
    (∀ l ∈ Set.Ioo π (2 * π), ∀ t, ¬ above (π / 2) t (ecl ε l)) ∧
    (∀ l ∈ Set.Ioo 0 π, dayLen ε (π / 2) l = 24) ∧ ∀ l ∈ Set.Ioo π (2 * π), dayLen ε (π / 2) l = 0

/-- The observer at the pole sees half of the sphere (surface measure). -/
def c38 : Prop :=
  (volume : Measure E3).toSphere {p | 0 < (p : E3) 2} = (volume : Measure E3).toSphere Set.univ / 2

def c39 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| < π / 2 - ε → ∀ k, setTime ε φ k = riseTime ε φ (k + 6)

def c40 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| < π / 2 - ε → ∀ ls t₀, ascends ε φ t₀ ls →
    ∀ h, 0 ≤ h → h ≤ dayLen ε φ ls → ascends ε φ (t₀ + h) (ls + (10 * h + 5 * h) * π / 180)

def c41 : Prop :=
  ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| < π / 2 →
    (⨆ l, dayLen ε φ l) = (⨆ l, 24 - dayLen ε φ l) ∧ (⨅ l, dayLen ε φ l) = (⨅ l, 24 - dayLen ε φ l)

/-! ## Eccentric sun -/

def quadrant : Fin 4 → Set ℂ :=
  ![{z | 0 ≤ z.re ∧ 0 ≤ z.im}, {z | z.re ≤ 0 ∧ 0 ≤ z.im}, {z | z.re ≤ 0 ∧ z.im ≤ 0},
    {z | 0 ≤ z.re ∧ z.im ≤ 0}]

/-- Angle (about the sun circle's centre) of the arc lying under zodiac quadrant `q`
(0: Aries–Gemini, 1: Cancer–Virgo, 2: Libra–Sagittarius, 3: Capricorn–Pisces). -/
noncomputable def sunArc (c : ℂ) (R : ℝ) (q : Fin 4) : ℝ :=
  (volume {θ ∈ Set.Ico (0 : ℝ) (2 * π) | c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ quadrant q}).toReal

def c42 : Prop :=
  (∀ R : ℝ, 0 < R → ∀ q, sunArc 0 R q = π / 2) ∧
  ∀ R₁ R₂ : ℝ, 0 < R₁ → 0 < R₂ → ∀ q, sunArc 0 R₁ q = sunArc 0 R₂ q

def c43 : Prop :=
  (∀ (c : ℂ) (R : ℝ), c ≠ 0 → ‖c‖ < R → ¬ ∀ q, sunArc c R q = π / 2) ∧
  ∀ (c : ℂ) (R : ℝ), 0 < c.re → 0 < c.im → ‖c‖ < R →
    (∀ q, q ≠ 0 → sunArc c R q < sunArc c R 0) ∧ ∀ q, q ≠ 2 → sunArc c R 2 < sunArc c R q

/-! ## Geminus on the signs -/

def c44 : Prop :=
  ∀ ε φ t : ℝ, 0 < ε → ε < π / 2 → |φ| < π / 2 → ∀ k : Fin 12,
    (∃ l ∈ signArc k, ascends ε φ t l) ↔ (∃ l ∈ signArc (k + 6), descends ε φ t l)

noncomputable def signPt (O : ℂ) (r α : ℝ) (k : Fin 12) : ℂ :=
  O + (r : ℂ) * Complex.exp (((α + ((k : ℕ) : ℝ) * π / 6 : ℝ) : ℂ) * Complex.I)

def c45 : Prop :=
  (∀ (O : ℂ) (r α : ℝ), 0 < r → ∀ k : Fin 12,
    dist (signPt O r α k) (signPt O r α (k + 4)) = dist (signPt O r α (k + 4)) (signPt O r α (k + 8)) ∧
    dist (signPt O r α (k + 4)) (signPt O r α (k + 8)) = dist (signPt O r α (k + 8)) (signPt O r α k) ∧
    ∠ (signPt O r α k) O (signPt O r α (k + 4)) = 2 * π / 3) ∧
  (Finset.univ.image (fun k : Fin 12 => ({k, k + 4, k + 8} : Finset (Fin 12)))).card = 4

def c46 : Prop :=
  ∀ n ∈ ({3, 4, 6, 8, 12} : Finset ℕ), ∀ O A : Pt, O ≠ A →
    ∃ P : ℕ → Pt, (∀ i < n, Constructible {O, A} (P i) ∧ dist (P i) O = dist A O ∧
      ∠ (P i) O (P ((i + 1) % n)) = 2 * π / n) ∧ Set.InjOn P (Set.Iio n)

def c47 : Prop :=
  (∀ (O : ℂ) (r α : ℝ), 0 < r → ∀ k : Fin 12,
    dist (signPt O r α k) (signPt O r α (k + 3)) = dist (signPt O r α (k + 3)) (signPt O r α (k + 6)) ∧
    dist (signPt O r α (k + 3)) (signPt O r α (k + 6)) = dist (signPt O r α (k + 6)) (signPt O r α (k + 9)) ∧
    dist (signPt O r α (k + 6)) (signPt O r α (k + 9)) = dist (signPt O r α (k + 9)) (signPt O r α k) ∧
    ∠ (signPt O r α (k + 9)) (signPt O r α k) (signPt O r α (k + 3)) = π / 2 ∧
    ∠ (signPt O r α k) O (signPt O r α (k + 3)) = π / 2) ∧
  (Finset.univ.image (fun k : Fin 12 => ({k, k + 3, k + 6, k + 9} : Finset (Fin 12)))).card = 3

def c48 : Prop :=
  (∀ ε φ t : ℝ, 0 < ε → ε < π / 2 → |φ| < π / 2 - ε → descends ε φ t (3 * π / 2) →
    culm t (ecl ε 0) ∧ ascends ε φ t (π / 2) ∧ lowCulm t (ecl ε π)) ∧
  (∀ ε φ : ℝ, 0 < ε → ε < π / 2 → |φ| < π / 2 - ε →
    ∃ t la lm : ℝ, ascends ε φ t la ∧ culm t (ecl ε lm) ∧ ∀ n : ℤ, la - lm ≠ π / 2 + 2 * π * n) ∧
  ∀ φ tc : ℝ, ∀ p : Fin 3 → ℝ, |φ| < π / 2 → culm tc p → ∀ s, above φ (tc + s) p ↔ above φ (tc - s) p

/-- The ancients' syzygies (signs between the same parallels). -/
def c49 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    declSet ε 2 = declSet ε 4 ∧ declSet ε 1 = declSet ε 5 ∧ declSet ε 0 = declSet ε 6 ∧
    declSet ε 11 = declSet ε 7 ∧ declSet ε 10 = declSet ε 8 ∧
    (∀ j, j ≠ 3 → declSet ε j ≠ declSet ε 3) ∧ (∀ j, j ≠ 9 → declSet ε j ≠ declSet ε 9) ∧
    (∀ j, ∀ x ∈ declSet ε j, ∃ y ∈ declSet ε 3, x ≤ y) ∧
    (∀ j, ∀ x ∈ declSet ε j, ∃ y ∈ declSet ε 9, y ≤ x)

def c50 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    (∀ l ∈ Set.Ico (0 : ℝ) (2 * π), l ≠ π / 2 → ecl ε l 2 < ecl ε (π / 2) 2) ∧
    (∀ l ∈ Set.Ico (0 : ℝ) (2 * π), l ≠ 3 * π / 2 → ecl ε (3 * π / 2) 2 < ecl ε l 2) ∧
    (∀ s ∈ Set.Icc 0 (π / 6), dot3 (ecl ε (π / 2 - s)) (ecl ε (π / 2)) =
      dot3 (ecl ε (π / 2 + s)) (ecl ε (π / 2))) ∧
    (∀ s ∈ Set.Icc 0 (π / 6), dot3 (ecl ε (3 * π / 2 - s)) (ecl ε (3 * π / 2)) =
      dot3 (ecl ε (3 * π / 2 + s)) (ecl ε (3 * π / 2))) ∧
    declSet ε 2 = declSet ε 3 ∧ declSet ε 8 = declSet ε 9 ∧
    ∀ φ s : ℝ, |φ| < π / 2 → s ∈ Set.Icc 0 (π / 6) →
      dayLen ε φ (π / 2 - s) = dayLen ε φ (π / 2 + s) ∧
      dayLen ε φ (3 * π / 2 - s) = dayLen ε φ (3 * π / 2 + s)

end OldestOpen.Listed.r3u30.Blind
