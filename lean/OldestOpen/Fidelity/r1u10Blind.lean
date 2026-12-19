import Mathlib

/-!
# r1u10, independent statements (Aristoxenus, *Elementa harmonica*; Autolycus, *On risings and settings*)

Conventions.
* Music, additive model (Aristoxenus measures intervals as magnitudes): a pitch is a real number measured
  in tones; an interval is a difference of pitches. Fourth = 5/2, fifth = 7/2 where the claim does not itself
  concern their sizes; where it does, the fourth `F` and fifth `V` are parameters and the tone is `V - F`.
* c01 concerns the size of the fourth in tones; it is stated with the usual frequency ratios
  (fourth 4/3, fifth 3/2, tone = their quotient), with "half a tone" the square root of the tone ratio.
* A scale is a strictly increasing `p : ℤ → ℝ`. Law of continuity (Greek inclusive counting): from each note,
  the fourth note in order (3 steps up) is a fourth above, or the fifth note (4 steps up) is a fifth above.
* A chromatic or enharmonic shade: pyknon parts `a ≤ b ≤ 1/2`, remainder of the fourth `c = 5/2 - a - b`
  (the mese–lichanos interval) with `a + b < c`; its incomposite steps are `a, b, c` and the tone `1`.
* "The diatonic" in c17, c18, c22 is the tense diatonic: steps `1/2` and `1`.
* Shades (parhypate, lichanos above hypate, in tones): enharmonic (1/4,1/2), soft chromatic (1/3,2/3),
  hemiolic chromatic (3/8,3/4), tonic chromatic (1/2,1), soft diatonic (1/2,5/4), tense diatonic (1/2,3/2).
* c38: the celestial sphere in `ℝ³`, the horizon the plane through the centre with normal `n`, the daily
  motion a family of rotations `R t`; a point rises at `t₀` when its height `⟪R t p, n⟫` passes from negative
  to positive there, and sets when it passes from positive to negative.
-/

namespace OldestOpen.Listed.r1u10.Blind

/-- Interval between consecutive notes `i` and `i+1`. -/
def step (p : ℤ → ℝ) (i : ℤ) : ℝ := p (i + 1) - p i

/-- Law of continuity. -/
def LawOfContinuity (p : ℤ → ℝ) : Prop :=
  StrictMono p ∧ ∀ i : ℤ, p (i + 3) - p i = 5 / 2 ∨ p (i + 4) - p i = 7 / 2

/-- All incomposite steps lie in `S`. -/
def StepsIn (p : ℤ → ℝ) (S : Set ℝ) : Prop := ∀ i, step p i ∈ S

/-- A chromatic or enharmonic shade with pyknon parts `a`, `b`. -/
def PyknonShade (a b : ℝ) : Prop := 0 < a ∧ a ≤ b ∧ b ≤ 1 / 2 ∧ a + b < 5 / 2 - a - b

/-- Incomposite steps of that shade. -/
noncomputable def shadeSteps (a b : ℝ) : Set ℝ := {a, b, 5 / 2 - a - b, 1}

/-- c01: the tone is the excess of the fifth over the fourth; the fourth is two tones and a half. -/
def c01 : Prop :=
  let tone : ℝ := (3 / 2) / (4 / 3)
  tone = 9 / 8 ∧ (4 / 3 : ℝ) = tone ^ 2 * Real.sqrt tone

/-- c02: in the disjunct octave hypate, parhypate, lichanos, mese | paramese, trite, paranete, nete (two
tetrachords of the same division, a tone between), nete–mese, paranete–lichanos, trite–parhypate and
paramese–hypate are all fifths, though bounded by notes of different function. -/
def c02 : Prop :=
  ∀ F T x y : ℝ, 0 < T → 0 < x → x < y → y < F →
    let hypate := (0 : ℝ); let parhypate := x; let lichanos := y; let mese := F
    let paramese := F + T; let trite := F + T + x; let paranete := F + T + y; let nete := F + T + F
    nete - mese = F + T ∧ paranete - lichanos = F + T ∧ trite - parhypate = F + T ∧
      paramese - hypate = F + T

/-- Shades as (name index, parhypate, lichanos); index 5 is the tense diatonic. -/
def shades : List (ℕ × ℚ × ℚ) :=
  [(0, 1/4, 1/2), (1, 1/3, 2/3), (2, 3/8, 3/4), (3, 1/2, 1), (4, 1/2, 5/4), (5, 1/2, 3/2)]

/-- c03: hypate–parhypate is equal to or smaller than parhypate–lichanos, never larger; parhypate–lichanos
equals lichanos–mese in the tense diatonic, is smaller in all the others, and is larger when the tensest
diatonic lichanos is taken with a parhypate lower than the semitone one. -/
def c03 : Prop :=
  (∀ s ∈ shades, s.2.1 ≤ s.2.2 - s.2.1) ∧
  (∀ s ∈ shades, s.1 = 5 → s.2.2 - s.2.1 = 5/2 - s.2.2) ∧
  (∀ s ∈ shades, s.1 ≠ 5 → s.2.2 - s.2.1 < 5/2 - s.2.2) ∧
  (∀ p ∈ ({1/4, 1/3, 3/8} : Set ℚ), (3/2 : ℚ) - p > 5/2 - 3/2)

/-- c04: a ditone below a given note by concords: up a fourth, down a fifth, up a fourth, down a fifth;
for a ditone above, the reverse. -/
def c04 : Prop :=
  ∀ x F V : ℝ, x + F - V + F - V = x - 2 * (V - F) ∧ x - F + V - F + V = x + 2 * (V - F)

/-- c05: if a discord taken by concords is subtracted from a concord, the remainder is taken by concords;
example: the excess of the fourth over the ditone, reached from the top of the fourth by
up a fourth, down a fifth, up a fourth, down a fifth. -/
def c05 : Prop :=
  (∀ F V c d : ℝ, c ∈ ({F, V, F + V} : Set ℝ) → d ∈ AddSubgroup.closure ({F, V} : Set ℝ) →
      c - d ∈ AddSubgroup.closure ({F, V} : Set ℝ)) ∧
  ∀ x F V : ℝ, (x + F) + F - V + F - V = x + (F - 2 * (V - F))

/-- c06: take a fourth `[0, F]`, mark ditones by concords from both ends (`2T` and `F - 2T`), add a fourth
above the upper ditone's lower end and a fourth below the lower ditone's upper end. If the extremes concord
at a fifth, the excess of the fourth over the ditone is half a tone and the fourth is five semitones. -/
def c06 : Prop :=
  ∀ F V : ℝ,
    let T := V - F
    let lo := 2 * T - F
    let hi := (F - 2 * T) + F
    hi - lo = V → F - 2 * T = T / 2 ∧ F = 5 * (T / 2)

/-- c07: the extremes of that system cannot concord at the fourth or the octave, given that the fourth is
more than two tones and less than three; they lie strictly between the fourth and the octave. -/
def c07 : Prop :=
  ∀ F V : ℝ,
    let T := V - F
    let lo := 2 * T - F
    let hi := (F - 2 * T) + F
    2 * T < F → F < 3 * T →
      hi - lo ≠ F ∧ hi - lo ≠ F + V ∧ F < hi - lo ∧ hi - lo < F + V

/-- c12: each genus has at most as many sizes of incomposite intervals as the fifth contains (the three parts
of the fourth and the tone), and sometimes fewer. -/
def c12 : Prop :=
  (∀ a b c : ℝ, ({a, b, c, 1} : Set ℝ).ncard ≤ 4) ∧
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 5 / 2 ∧ ({a, b, c, 1} : Set ℝ).ncard < 4

/-- c13: in chromatic and enharmonic, a pyknon is not placed next to a pyknon, neither whole nor part:
no three consecutive steps are pyknon parts. -/
def c13 : Prop :=
  ∀ a b : ℝ, PyknonShade a b → ∀ p : ℤ → ℝ, LawOfContinuity p → StepsIn p (shadeSteps a b) →
    ¬ ∃ i, step p i ∈ ({a, b} : Set ℝ) ∧ step p (i + 1) ∈ ({a, b} : Set ℝ) ∧
      step p (i + 2) ∈ ({a, b} : Set ℝ)

/-- c15: two ditones (mese–lichanos intervals) are not placed in succession. -/
def c15 : Prop :=
  ∀ a b : ℝ, PyknonShade a b → ∀ p : ℤ → ℝ, LawOfContinuity p → StepsIn p (shadeSteps a b) →
    ¬ ∃ i, step p i = 5 / 2 - a - b ∧ step p (i + 1) = 5 / 2 - a - b

/-- Chromatic and enharmonic shades as (pyknon part, lichanos above hypate):
0 enharmonic, 1 soft, 2 hemiolic, 3 tonic chromatic. -/
def pyknonShades : List (ℕ × ℚ × ℚ) :=
  [(0, 1/4, 1/2), (1, 1/3, 2/3), (2, 3/8, 3/4), (3, 1/2, 1)]

/-- c16: in enharmonic and chromatic a second tone is not placed above the disjunctive tone. With hypate `0`,
parhypate `a`, lichanos `l`, mese `5/2`, paramese `7/2` and an added note `9/2`, the added note is neither a
fourth above the fourth note below it (lichanos) nor a fifth above the fifth note below it (parhypate):
enharmonic lichanos is four tones off, soft and hemiolic lichanos more than a fifth, tonic lichanos a fifth. -/
def c16 : Prop :=
  (∀ s ∈ pyknonShades, (9/2 : ℚ) - s.2.2 ≠ 5/2 ∧ (9/2 : ℚ) - s.2.1 ≠ 7/2) ∧
  (∀ s ∈ pyknonShades, s.1 = 0 → (9/2 : ℚ) - s.2.2 = 4) ∧
  (∀ s ∈ pyknonShades, (s.1 = 1 ∨ s.1 = 2) → (9/2 : ℚ) - s.2.2 > 7/2) ∧
  (∀ s ∈ pyknonShades, s.1 = 3 → (9/2 : ℚ) - s.2.2 = 7/2)

/-- c17: in the diatonic three tones may stand in succession, but not four. -/
def c17 : Prop :=
  (∃ p : ℤ → ℝ, LawOfContinuity p ∧ StepsIn p {1 / 2, 1} ∧
      ∃ i, step p i = 1 ∧ step p (i + 1) = 1 ∧ step p (i + 2) = 1) ∧
  ∀ p : ℤ → ℝ, LawOfContinuity p → StepsIn p {1 / 2, 1} →
    ¬ ∃ i, step p i = 1 ∧ step p (i + 1) = 1 ∧ step p (i + 2) = 1 ∧ step p (i + 3) = 1

/-- c18: in the diatonic two semitones are not consecutive. -/
def c18 : Prop :=
  ∀ p : ℤ → ℝ, LawOfContinuity p → StepsIn p {1 / 2, 1} →
    ¬ ∃ i, step p i = 1 / 2 ∧ step p (i + 1) = 1 / 2

/-- c19: a pyknon is placed next to a ditone both above and below. -/
def c19 : Prop :=
  ∀ a b : ℝ, PyknonShade a b → ∃ p : ℤ → ℝ, LawOfContinuity p ∧ StepsIn p (shadeSteps a b) ∧
    ∃ i, step p i = a ∧ step p (i + 1) = b ∧ step p (i + 2) = 5 / 2 - a - b ∧
      step p (i + 3) = a ∧ step p (i + 4) = b

/-- c22: in the diatonic a semitone is not sung on both sides of one tone, but is on both sides of two or of
three tones. -/
def c22 : Prop :=
  (∀ p : ℤ → ℝ, LawOfContinuity p → StepsIn p {1 / 2, 1} →
    ¬ ∃ i, step p i = 1 / 2 ∧ step p (i + 1) = 1 ∧ step p (i + 2) = 1 / 2) ∧
  (∃ p : ℤ → ℝ, LawOfContinuity p ∧ StepsIn p {1 / 2, 1} ∧
    ∃ i, step p i = 1 / 2 ∧ step p (i + 1) = 1 ∧ step p (i + 2) = 1 ∧ step p (i + 3) = 1 / 2) ∧
  (∃ p : ℤ → ℝ, LawOfContinuity p ∧ StepsIn p {1 / 2, 1} ∧
    ∃ i, step p i = 1 / 2 ∧ step p (i + 1) = 1 ∧ step p (i + 2) = 1 ∧ step p (i + 3) = 1 ∧
      step p (i + 4) = 1 / 2)

/-- c30: the diatonic is composed of two sizes of incomposite (tense diatonic: three equal, one unequal),
three when the parhypate is lowered (lichanos kept tensest), four when all differ (soft diatonic). -/
def c30 : Prop :=
  ({1 / 2, 1, 1, 1} : Set ℝ).ncard = 2 ∧
  (∀ x : ℝ, 0 < x → x < 1 / 2 → ({x, 3 / 2 - x, 1, 1} : Set ℝ).ncard = 3) ∧
  ({1 / 2, 3 / 4, 5 / 4, 1} : Set ℝ).ncard = 4

/-- c31: chromatic and enharmonic are composed of three sizes (pyknon part, tone, mese–lichanos interval)
when the pyknon parts are equal, four when they are unequal. -/
def c31 : Prop :=
  ∀ a b : ℝ, PyknonShade a b →
    (a = b → (shadeSteps a b).ncard = 3) ∧ (a ≠ b → (shadeSteps a b).ncard = 4)

/-- c32: chromatic and enharmonic are never made of only two sizes. -/
def c32 : Prop :=
  ∀ a b : ℝ, PyknonShade a b → 3 ≤ (shadeSteps a b).ncard

/-- c33: the (enharmonic) fourth has exactly three species: the arrangements of its parts
(diesis, diesis, ditone). -/
def c33 : Prop :=
  {l : List ℚ | l.Perm [1/4, 1/4, 2]}.ncard = 3

/-- Three-dimensional space for the celestial sphere. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `p` rises at `t₀` under the motion `R`, horizon normal `n`. -/
def Rises (R : ℝ → E3 ≃ₗᵢ[ℝ] E3) (n p : E3) (t₀ : ℝ) : Prop :=
  @inner ℝ _ _ (R t₀ p) n = 0 ∧ ∃ ε > 0,
    (∀ t, t₀ - ε < t → t < t₀ → @inner ℝ _ _ (R t p) n < 0) ∧
    (∀ t, t₀ < t → t < t₀ + ε → 0 < @inner ℝ _ _ (R t p) n)

/-- `p` sets at `t₀`. -/
def Sets (R : ℝ → E3 ≃ₗᵢ[ℝ] E3) (n p : E3) (t₀ : ℝ) : Prop :=
  @inner ℝ _ _ (R t₀ p) n = 0 ∧ ∃ ε > 0,
    (∀ t, t₀ - ε < t → t < t₀ → 0 < @inner ℝ _ _ (R t p) n) ∧
    (∀ t, t₀ < t → t < t₀ + ε → @inner ℝ _ _ (R t p) n < 0)

/-- c38: diametrically opposite points of the zodiac rise and set together: when one sets, the opposite
one rises (and conversely). -/
def c38 : Prop :=
  ∀ (R : ℝ → E3 ≃ₗᵢ[ℝ] E3) (n z p : E3) (t₀ : ℝ), ‖p‖ = 1 → @inner ℝ _ _ p z = 0 →
    (Sets R n p t₀ ↔ Rises R n (-p) t₀) ∧ (Rises R n p t₀ ↔ Sets R n (-p) t₀)

end OldestOpen.Listed.r1u10.Blind
