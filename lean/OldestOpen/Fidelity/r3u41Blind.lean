import Mathlib

/-!
# Unit r3u41 — blind restatement (fidelity check)

Nicomachus (*Introduction*, *Manual of Harmonics*), *Theologumena arithmeticae*, Theon of Smyrna.
Statements only.

Conventions (not fixed by the rules):
* Musical intervals are ratios of pitch (string-length ratios inverted), composed by multiplication:
  octave `2`, fifth `3/2`, fourth `4/3`, tone `9/8` (the text's "epogdoic", Theon: fifth over fourth).
  The "so-called semitone" of the diatonic tetrachord (Nicomachus c.12: the fourth is two tones and a
  so-called semitone; Philolaus' diesis, glossed by Nicomachus as that semitone; Plato's leimma in Theon)
  is `256/243`.
* A scale is given as its list of successive steps (lowest first); `pitch l k` is the ratio of note `k`
  (0-based) to the lowest note.
* Nicomachus' old heptachord: two conjunct diatonic tetrachords `S T T | S T T`; Pythagoras' octachord
  `S T T T S T T` (Nicomachus c.7, Theon's eight-string lyre).
* The Greater Perfect System (Nicomachus c.11): steps in the order he lists them, from proslambanomenos.
* In the *Theologumena* the monad is not a number; "other numbers" are those `≥ 3` beside the dyad.
* "Numbers" are positive naturals; sides of figurate numbers may be the unit (Theon's `1, 2, 4`).
-/

namespace OldestOpen.Listed.r3u41.Blind

open Finset

/-! ## Musical conventions -/

def tone : ℚ := 9 / 8
def semitone : ℚ := 256 / 243
def pitch (l : List ℚ) (k : ℕ) : ℚ := (l.take k).prod

def heptachord : List ℚ := [semitone, tone, tone, semitone, tone, tone]
def octachord : List ℚ := [semitone, tone, tone, tone, semitone, tone, tone]
/-- Nicomachus c.11, proslambanomenos to nete hyperbolaion. -/
def greaterSystem : List ℚ :=
  [tone, semitone, tone, tone, semitone, tone, tone, tone, semitone, tone, tone, semitone, tone, tone]

/-- the window of `n` steps starting at step `i`. -/
def window (l : List ℚ) (i n : ℕ) : List ℚ := (l.drop i).take n

/-! ## Nicomachus, *Introduction to Arithmetic* -/

/-- II.28.1-2: the fourth (subcontrary) mean `a < b < c` with `c : a = (b - a) : (c - b)`; e.g. 3, 5, 6
(both ratios double); peculiar to it, greatest × mean is double of mean × least. -/
def c01 : Prop :=
  (6 * (6 - 5) = 3 * (5 - 3) ∧ 6 = 2 * 3 ∧ 5 - 3 = 2 * (6 - 5) ∧ 6 * 5 = 2 * (5 * 3)) ∧
  ∀ a b c : ℕ, 0 < a → a < b → b < c → c * (c - b) = a * (b - a) → c * b = 2 * (b * a)

/-- II.28.3-5: the fifth mean `b : a = (b - a) : (c - b)`, e.g. 2, 4, 5; peculiar to it, greatest × mean is
double of greatest × least. The sixth mean `c : b = (b - a) : (c - b)`, e.g. 1, 4, 6 (ratios hemiolic).
(The historical report is not stated.) -/
def c02 : Prop :=
  (4 * (5 - 4) = 2 * (4 - 2) ∧ 5 * 4 = 2 * (5 * 2)) ∧
  (∀ a b c : ℕ, 0 < a → a < b → b < c → b * (c - b) = a * (b - a) → c * b = 2 * (c * a)) ∧
  (6 * (6 - 4) = 4 * (4 - 1) ∧ 2 * 6 = 3 * 4 ∧ 2 * (4 - 1) = 3 * (6 - 4))

/-- solid number: product of three numbers (each at least 2). -/
def IsSolid (n : ℕ) : Prop := ∃ x y z : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ n = x * y * z

/-- II.29: when between solid extremes `a < c` two means are found, `H` harmonic and `A` arithmetic, the
geometric proportion appears: `c : H = A : a`, i.e. product of means = product of extremes. -/
def c03 : Prop :=
  ∀ a H A c : ℕ, IsSolid a → IsSolid c → 0 < a → a < H → H < c → a < A → A < c →
    2 * A = a + c → (H - a) * c = (c - H) * a →
      a * c = A * H ∧ (c : ℚ) / H = A / a

/-! ## Nicomachus, *Manual of Harmonics* -/

/-- c.3: in the old heptachord the mese (4th of 7 notes) is a fourth from both extremes. (The planetary
comparison is not stated.) -/
def c04 : Prop :=
  heptachord.length + 1 = 7 ∧ 3 + 1 = 4 ∧ 7 - 3 = 4 ∧
  pitch heptachord 3 = 4 / 3 ∧ pitch heptachord 6 / pitch heptachord 3 = 4 / 3

/-- c.5: two conjunct fourths do not make the octave (double ratio); with the eighth note inserted a tone
above mese and a semitone below the (old) paramese, the extremes make the octave. -/
def c05 : Prop :=
  (4 / 3 : ℚ) * (4 / 3) ≠ 2 ∧
  octachord[3]! = tone ∧ octachord[4]! = semitone ∧ pitch octachord 7 = 2

/-- c.7: diatonic progression semitone, tone, tone = fourth (4:3); adding the disjunctive tone, the fifth of
three tones and a semitone; then semitone, tone, tone, another fourth (4:3). -/
def c07 : Prop :=
  pitch octachord 3 = 4 / 3 ∧ pitch octachord 4 = 3 / 2 ∧
  pitch octachord 7 / pitch octachord 4 = 4 / 3

/-- c.7: in the heptachord all notes four apart sound the fourth, the semitone taking first, middle and third
place; in the octachord all notes five apart sound the fifth, the semitone taking all four places. -/
def c08 : Prop :=
  (∀ i ≤ 3, pitch heptachord (i + 3) / pitch heptachord i = 4 / 3) ∧
  (∀ i ≤ 3, (window heptachord i 3).count semitone = 1) ∧
  (∀ p < 3, ∃ i ≤ 3, (window heptachord i 3).idxOf semitone = p) ∧
  (∀ i ≤ 3, pitch octachord (i + 4) / pitch octachord i = 3 / 2) ∧
  (∀ i ≤ 3, (window octachord i 4).count semitone = 1) ∧
  (∀ p < 4, ∃ i ≤ 3, (window octachord i 4).idxOf semitone = p)

/-- c.9 (Philolaus): octave = five 9:8 and two dieses; fifth = three 9:8 and a diesis; fourth = two 9:8 and a
diesis (diesis = so-called semitone). -/
def c09 : Prop :=
  tone ^ 5 * semitone ^ 2 = 2 ∧ tone ^ 3 * semitone = 3 / 2 ∧ tone ^ 2 * semitone = 4 / 3

/-- c.11: the diagram spans the double octave, of fourfold ratio. (The voice is not stated.) -/
def c10 : Prop := (2 : ℚ) * 2 = 4 ∧ greaterSystem.prod = 4

/-- c.11: the fifteen notes with their steps; the whole is twice the octave, fourfold. -/
def c11 : Prop :=
  greaterSystem.length + 1 = 15 ∧ greaterSystem.count tone = 10 ∧
  greaterSystem.count semitone = 4 ∧ greaterSystem.prod = 4 ∧ pitch greaterSystem 7 = 2

/-- c.11: the synemmenon tetrachord: trite a semitone above mese (note 7), paranete a tone above, nete a tone
above, in unison with paranete diezeugmenon (note 10). -/
def c12 : Prop :=
  pitch greaterSystem 7 * semitone * tone * tone = pitch greaterSystem 10

/-- notes of a tetrachord from the lowest; diesis `d` is half a semitone (`d * d = semitone`). -/
noncomputable def diatonicNotes : List ℝ :=
  [1, (semitone : ℝ), (semitone : ℝ) * tone, 4 / 3]
noncomputable def chromaticNotes : List ℝ :=
  [1, (semitone : ℝ), (semitone : ℝ) * semitone, 4 / 3]
noncomputable def enharmonicNotes : List ℝ :=
  [1, Real.sqrt semitone, Real.sqrt semitone * Real.sqrt semitone, 4 / 3]

/-- c.12: the genera differ only in the two middle notes: outer notes fixed; in the chromatic only the third
note differs from the diatonic, its second coinciding with the diatonic second and the enharmonic third; in
the enharmonic both middle notes differ from the diatonic. (Chromatic = semitone, semitone, trihemitone;
enharmonic = diesis, diesis, ditone, the dieses together a semitone, c.12. The "only one semitone" shift is
Aristoxenian and not stated.) -/
def c13 : Prop :=
  diatonicNotes[0]! = chromaticNotes[0]! ∧ diatonicNotes[0]! = enharmonicNotes[0]! ∧
  diatonicNotes[3]! = chromaticNotes[3]! ∧ diatonicNotes[3]! = enharmonicNotes[3]! ∧
  chromaticNotes[1]! = diatonicNotes[1]! ∧ chromaticNotes[2]! ≠ diatonicNotes[2]! ∧
  chromaticNotes[1]! = enharmonicNotes[2]! ∧
  enharmonicNotes[1]! ≠ diatonicNotes[1]! ∧ enharmonicNotes[2]! ≠ diatonicNotes[2]!

/-- c.12: fourth = two tones and a semitone, fifth = three tones and a semitone; the octave is not six tones
but five tones and two so-called semitones, which are not true halves of a tone. -/
def c14 : Prop :=
  tone ^ 2 * semitone = 4 / 3 ∧ tone ^ 3 * semitone = 3 / 2 ∧
  tone ^ 6 ≠ 2 ∧ tone ^ 5 * semitone ^ 2 = 2 ∧ semitone * semitone ≠ tone

/-! ## *Theologumena arithmeticae* -/

/-- p.7-8: the dyad added to itself equals its product with itself; for the others the product exceeds the
sum. -/
def c15 : Prop := 2 + 2 = 2 * 2 ∧ ∀ n : ℕ, 3 ≤ n → n + n < n * n

/-- p.10: 16 = 2·2·2·2 = 4·4; the squares before it have perimeter greater than area, after it smaller, it
alone equal. -/
def c16 : Prop :=
  16 = 2 * 2 * 2 * 2 ∧ 16 = 4 * 4 ∧
  ∀ s : ℕ, 1 ≤ s → (s < 4 → s * s < 4 * s) ∧ (4 < s → 4 * s < s * s) ∧ (4 * s = s * s ↔ s = 4)

/-- p.11-12: every even number can be divided into equal and into unequal parts; only the dyad cannot be
divided into unequal parts. -/
def c17 : Prop :=
  ∀ n : ℕ, Even n → 2 ≤ n →
    (∃ a, 0 < a ∧ a + a = n) ∧ ((∃ a b, 0 < a ∧ 0 < b ∧ a ≠ b ∧ a + b = n) ↔ n ≠ 2)

/-- p.9: the dyad is double the monad and the next number is hemiolic to it; these are the first of the
multiple and of the superparticular ratios. -/
def c18 : Prop :=
  (2 : ℚ) / 1 = 2 ∧ (3 : ℚ) / 2 = 1 + 1 / 2 ∧
  (∀ n : ℕ, 2 ≤ n → (2 : ℚ) ≤ n) ∧ (∀ n : ℕ, 2 ≤ n → ((n : ℚ) + 1) / n ≤ 3 / 2)

/-- p.23: the square on 4 has area equal to perimeter; before it the perimeter is greater, after it smaller. -/
def c19 : Prop :=
  4 * 4 = 4 * 4 ∧
  ∀ s : ℕ, 1 ≤ s → (s < 4 → s * s < 4 * s) ∧ (4 < s → 4 * s < s * s) ∧ (4 * s = s * s ↔ s = 4)

/-- p.42-43: six is the first perfect number, its parts a sixth 1, a third 2, a half 3; alone within the decad
it equals its parts. -/
def c20 : Prop :=
  Nat.Perfect 6 ∧ Nat.properDivisors 6 = {6 / 6, 6 / 3, 6 / 2} ∧ 1 + 2 + 3 = 6 ∧
  (∀ n, 0 < n → n < 6 → ¬ Nat.Perfect n) ∧ (∀ n, 1 ≤ n → n ≤ 10 → (Nat.Perfect n ↔ n = 6))

/-- p.43: six is the product of the first even and first odd numbers; its parts 1, 2, 3 are in arithmetic
proportion. -/
def c21 : Prop :=
  6 = 2 * 3 ∧ (∀ n, 2 ≤ n → Even n → 2 ≤ n) ∧ (∀ n, 2 ≤ n → Odd n → 3 ≤ n) ∧
  Nat.properDivisors 6 = {1, 2, 3} ∧ 2 - 1 = 3 - 2

/-- p.48-49: six are the edges of the pyramid, the faces of the cube, the vertices of the octahedron
(combinatorial models: tetrahedron on 4 vertices, edges = vertex pairs; cube `{0,1}³`, faces = vertex sets
with one coordinate fixed; octahedron vertices `±eᵢ`). The garbled continuation is not stated. -/
def c22 : Prop :=
  ((univ : Finset (Fin 4)).powersetCard 2).card = 6 ∧
  ((univ : Finset (Fin 3 × Bool)).image
      (fun p => (univ : Finset (Fin 3 → Bool)).filter (fun v => v p.1 = p.2))).card = 6 ∧
  ((univ : Finset (Fin 3 × Bool)).image
      (fun p => (Pi.single p.1 (if p.2 then (1 : ℤ) else -1) : Fin 3 → ℤ))).card = 6

def IsCube (n : ℕ) : Prop := ∃ m, m ^ 3 = n

/-- p.68: in every geometric progression from the monad, among the first seven places only the 1st and 7th
are always both cube and square, the 3rd and 5th always square only, the 2nd and 6th neither; cubes fall
in the fourth places (1st, 4th, 7th). Place `k` holds `r ^ (k - 1)`, ratio `r ≥ 2`. -/
def c23 : Prop :=
  ∀ k, 1 ≤ k → k ≤ 7 →
    ((∀ r : ℕ, 2 ≤ r → IsSquare (r ^ (k - 1)) ∧ IsCube (r ^ (k - 1))) ↔ k = 1 ∨ k = 7) ∧
    ((∀ r : ℕ, 2 ≤ r → IsSquare (r ^ (k - 1))) ↔ k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) ∧
    ((∀ r : ℕ, 2 ≤ r → IsCube (r ^ (k - 1))) ↔ k = 1 ∨ k = 4 ∨ k = 7)

/-- evenly-even (in actuality): a power of two other than the dyad (Nicomachus I.8; the dyad is even only
potentially, *Theol.* p.11). -/
def EvenlyEven (n : ℕ) : Prop := ∃ k, 2 ≤ k ∧ n = 2 ^ k

/-- p.71: eight is the first cube in actuality and the only evenly-even number within the decad. -/
def c24 : Prop :=
  IsCube 8 ∧ (∀ n, 2 ≤ n → n < 8 → ¬ IsCube n) ∧
  ∀ n, 3 ≤ n → n ≤ 10 → (EvenlyEven n ↔ n = 8)

def incompCount (n : ℕ) : ℕ := ((Icc 1 n).filter (fun k => k = 1 ∨ k.Prime)).card
def compCount (n : ℕ) : ℕ := ((Icc 1 n).filter (fun k => 2 ≤ k ∧ ¬ k.Prime)).card

/-- p.83-84 (Speusippus): 10 is the first number with equally many incomposite and composite numbers up to
it; no smaller number has this; some larger, e.g. 12, do. -/
def c25 : Prop :=
  incompCount 10 = compCount 10 ∧ (∀ n, 1 ≤ n → n < 10 → incompCount n ≠ compCount n) ∧
  incompCount 12 = compCount 12

/-- p.87: from equilateral triangles three solids are formed (pyramid, octahedron, icosahedron: 3, 4, 5 at a
vertex), from squares only the cube (3 at a vertex). Reading: at a solid angle at least three faces meet and
their plane angles sum to less than four right angles (Euclid XI.21, XIII.18). -/
def c26 : Prop :=
  {q : ℕ | 3 ≤ q ∧ q * 60 < 360} = {3, 4, 5} ∧ {q : ℕ | 3 ≤ q ∧ q * 90 < 360} = {3}

/-! ## Theon of Smyrna, *Expositio* -/

/-- p.19: the monad multiplied by itself any number of times remains the monad. -/
def c27 : Prop := ∀ n : ℕ, (1 : ℕ) ^ n = 1

/-- p.22-23: numbers from the unit increase by equal excess, but the ratios of successive terms decrease:
double, hemiolic, epitrite, epitetartic, epipemptic, and so on. -/
def c28 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (n + 1) - n = 1) ∧
  ((2 : ℚ) / 1 = 2 ∧ (3 : ℚ) / 2 = 3 / 2 ∧ (4 : ℚ) / 3 = 4 / 3 ∧ (5 : ℚ) / 4 = 5 / 4 ∧ (6 : ℚ) / 5 = 6 / 5) ∧
  ∀ n : ℕ, 1 ≤ n → ((n : ℚ) + 2) / (n + 1) < ((n : ℚ) + 1) / n

/-- p.23: even and odd numbers alternate. -/
def c29 : Prop := ∀ n : ℕ, Even n ↔ ¬ Even (n + 1)

/-- p.23-24: primes (measured by the unit alone), e.g. 3, 5, 7, 11, 13, 17; only odd numbers are prime, the
even numbers being measured by numbers greater than the unit, except the dyad, measured by the unit alone. -/
def c30 : Prop :=
  (Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 13 ∧ Nat.Prime 17) ∧
  (∀ n, Nat.Prime n → Odd n ∨ n = 2) ∧
  (∀ n, Even n → 2 < n → ∃ m, 1 < m ∧ m < n ∧ m ∣ n) ∧ Nat.Prime 2

/-- p.24: 8 is measured by 2 and 4, 9 by 3, 10 by 2 and 5, but they have the unit as common measure with
one another and with the primes (3). -/
def c31 : Prop :=
  (2 ∣ 8 ∧ 4 ∣ 8 ∧ 3 ∣ 9 ∧ 2 ∣ 10 ∧ 5 ∣ 10) ∧
  Nat.Coprime 8 9 ∧ Nat.Coprime 8 10 ∧ Nat.Coprime 9 10 ∧
  Nat.Coprime 8 3 ∧ Nat.Coprime 9 3 ∧ Nat.Coprime 10 3

/-- p.26-27: heteromecic numbers (sides differing by one) are all even. -/
def c32 : Prop := ∀ n : ℕ, 1 ≤ n → Even (n * (n + 1))

/-- p.28-30: two successive squares have the heteromecic between them as geometric mean; two successive
heteromecic numbers do not have the square between them in proportion. -/
def c33 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n * n) * ((n + 1) * (n + 1)) = (n * (n + 1)) ^ 2 ∧
    (n * (n + 1)) * ((n + 1) * (n + 2)) ≠ ((n + 1) * (n + 1)) ^ 2

def Hetero (n : ℕ) : Prop := ∃ a, 1 ≤ a ∧ n = a * (a + 1)
def Promecic (n : ℕ) : Prop := ∃ a b, 1 ≤ a ∧ a < b ∧ n = a * b

/-- p.30-31: every heteromecic number is promecic, not conversely; 24 = 6×4 promecic; 12 = 3×4 = 2×6 is
heteromecic and promecic; 40 = 4×10 = 5×8 = 2×20 is only promecic. -/
def c34 : Prop :=
  (∀ n, Hetero n → Promecic n) ∧ ¬ (∀ n, Promecic n → Hetero n) ∧
  (24 = 6 * 4 ∧ Promecic 24) ∧ (12 = 3 * 4 ∧ 12 = 2 * 6 ∧ Hetero 12 ∧ Promecic 12) ∧
  (40 = 4 * 10 ∧ 40 = 5 * 8 ∧ 40 = 2 * 20 ∧ Promecic 40 ∧ ¬ Hetero 40)

/-- p.34: squares are alternately odd and even. -/
def c35 : Prop := ∀ n : ℕ, 1 ≤ n → (Even (n ^ 2) ↔ ¬ Even ((n + 1) ^ 2))

/-- the `k`-th `m`-gonal number. -/
def polygonal (m k : ℕ) : ℕ := k + (m - 2) * (k * (k - 1) / 2)

/-- p.34: gnomons from the unit exceeding each other by 2 sum to squares, by 3 to pentagons, by 4 to
hexagons; always the difference of the gnomons is two less than the number of angles. -/
def c36 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, ∑ i ∈ range k, (1 + d * i) = polygonal (d + 2) k

/-- p.34-35: in multiple progressions from the unit, every second term is a square, every third a cube,
every sixth both, the latter cubes with square sides and squares with cube sides. -/
def c37 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ j : ℕ,
    IsSquare (r ^ (2 * j)) ∧ IsCube (r ^ (3 * j)) ∧
    (r ^ (6 * j) = (r ^ (2 * j)) ^ 3 ∧ IsSquare (r ^ (2 * j))) ∧
    (r ^ (6 * j) = (r ^ (3 * j)) ^ 2 ∧ IsCube (r ^ (3 * j)))

/-- p.35-36: every square has a third or, a unit removed, has one; and a fourth or, a unit removed, has
one; precisely: (minus one has a third, itself a fourth, as 4) or (minus one a fourth, itself a third, as 9)
or (itself both, as 36) or (neither, minus one both, as 25). -/
def c38 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (3 ∣ n ^ 2 ∨ 3 ∣ n ^ 2 - 1) ∧ (4 ∣ n ^ 2 ∨ 4 ∣ n ^ 2 - 1) ∧
    ((3 ∣ n ^ 2 - 1 ∧ 4 ∣ n ^ 2) ∨ (4 ∣ n ^ 2 - 1 ∧ 3 ∣ n ^ 2) ∨ (3 ∣ n ^ 2 ∧ 4 ∣ n ^ 2) ∨
      (¬ 3 ∣ n ^ 2 ∧ ¬ 4 ∣ n ^ 2 ∧ 3 ∣ n ^ 2 - 1 ∧ 4 ∣ n ^ 2 - 1))

def SimilarPlane (m n : ℕ) : Prop :=
  ∃ x y u v : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ u ∧ 1 ≤ v ∧ m = x * y ∧ n = u * v ∧ x * v = u * y
def SimilarSolid (m n : ℕ) : Prop :=
  ∃ x y z u v w : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧
    m = x * y * z ∧ n = u * v * w ∧ u * y = x * v ∧ u * z = x * w

/-- p.36: 6 (3 by 2) and 24 (6 by 4) are similar since 6 : 3 = 4 : 2; all squares are similar to all
squares, all cubes to all cubes. -/
def c39 : Prop :=
  (6 = 3 * 2 ∧ 24 = 6 * 4 ∧ 6 * 2 = 3 * 4 ∧ SimilarPlane 6 24) ∧
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → SimilarPlane (a * a) (b * b)) ∧
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → SimilarSolid (a ^ 3) (b ^ 3))

/-- the triangle of side `k`: rows of `1, 2, …, k` units. -/
def triArray (k : ℕ) : Finset (ℕ × ℕ) := (range k ×ˢ range k).filter (fun p => p.2 ≤ p.1)

/-- p.37-38: each triangle has as many units in its side as the last gnomon added, and is made of as many
gnomons: 1+2 = 3 (side 2), 3+3 = 6 (side 3), 6+4 = 10 (side 4), 10+5 = 15 (side 5). -/
def c40 : Prop :=
  (∀ k : ℕ, 1 ≤ k → (triArray k).card = ∑ g ∈ Icc 1 k, g ∧ (Icc 1 k).card = k ∧
      k ∈ Icc 1 k ∧ ∀ g ∈ Icc 1 k, g ≤ k) ∧
  (1 + 2 = 3 ∧ 3 + 3 = 6 ∧ 6 + 4 = 10 ∧ 10 + 5 = 15) ∧
  ((triArray 2).card = 3 ∧ (triArray 3).card = 6 ∧ (triArray 4).card = 10 ∧ (triArray 5).card = 15)

/-- side and diameter numbers: side `1`, diameter `1`; new side = side + diameter, new diameter =
diameter + 2·side. -/
def sideDiam : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => ((sideDiam n).1 + (sideDiam n).2, (sideDiam n).2 + 2 * (sideDiam n).1)

/-- p.43-45: the square on the diameter is alternately one less and one more than double the square on the
side (beginning with one less); what the one diameter lacks in square, the next exceeds, so over all they
are double in square. -/
def c41 : Prop :=
  (∀ n, (sideDiam n).2 ^ 2 = 2 * (sideDiam n).1 ^ 2 + (-1) ^ (n + 1)) ∧
  ∀ n, (sideDiam n).2 ^ 2 + (sideDiam (n + 1)).2 ^ 2 =
    2 * ((sideDiam n).1 ^ 2 + (sideDiam (n + 1)).1 ^ 2)

/-- p.45: add the doubles from the unit until the sum is prime, multiply it by the last term: the result is
perfect. -/
def c42 : Prop :=
  ∀ k : ℕ, Nat.Prime (∑ i ∈ range (k + 1), 2 ^ i) →
    Nat.Perfect ((∑ i ∈ range (k + 1), 2 ^ i) * 2 ^ k)

/-- p.51: in the (eight-string) lyre, notes fourth in order sound the fourth, fifth the fifth, and eighth,
embracing both, the octave (hypate to nete). -/
def c43 : Prop :=
  pitch octachord 3 = 4 / 3 ∧ pitch octachord 4 = 3 / 2 ∧ pitch octachord 7 = 2 ∧
  (4 / 3 : ℚ) * (3 / 2) = 2

/-- p.53: the tone is the excess of the fifth over the fourth; the semitone is not half a tone, the tone
(9:8) not being divisible into two equal parts. -/
def c44 : Prop :=
  (3 / 2 : ℚ) / (4 / 3) = 9 / 8 ∧ ∀ q : ℚ, q * q ≠ 9 / 8

/-- p.53: the tone, sesquioctave, cannot be divided into two equal parts at all, nor any other
superparticular interval. -/
def c45 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ q : ℚ, q * q ≠ ((n : ℚ) + 1) / n

/-- p.58-59: the tetraktys 1, 2, 3, 4 contains the ratios 4:3, 3:2, 2:1, 3:1, 4:1. -/
def c46 : Prop :=
  ∀ r ∈ ({4 / 3, 3 / 2, 2, 3, 4} : Finset ℚ),
    ∃ a ∈ ({1, 2, 3, 4} : Finset ℕ), ∃ b ∈ ({1, 2, 3, 4} : Finset ℕ), r = (a : ℚ) / b

/-- p.63-65: four octaves, a fifth and a tone (= 27:1). -/
def c47 : Prop := (2 : ℚ) ^ 4 * (3 / 2) * (9 / 8) = 27

/-- p.66-67: the fifth differs from the fourth by a tone; the octave is composed of fourth and fifth. (The
primacy of the fourth is not stated.) -/
def c48 : Prop := (3 / 2 : ℚ) / (4 / 3) = 9 / 8 ∧ (4 / 3 : ℚ) * (3 / 2) = 2

/-- p.67: the fourth is more than two tones and less than three; Plato: two tones and the leimma 256:243,
whose excess is 13. (Aristoxenus' view is reported, not stated.) -/
def c49 : Prop :=
  tone ^ 2 < 4 / 3 ∧ (4 / 3 : ℚ) < tone ^ 3 ∧ tone ^ 2 * (256 / 243) = 4 / 3 ∧ 256 - 243 = 13

/-- p.69-70: the leimma 256:243 is less than a semitone: the semitone of the sesquioctave tone being (by the
text) the sesquisixteenth, while 13 is contained in 243 more than eighteen times, a smaller part than a
sixteenth. (Also stated with the exact half-tone.) -/
def c50 : Prop :=
  (256 / 243 : ℚ) < 17 / 16 ∧ 18 * 13 < 243 ∧ (1 / 18 : ℚ) < 1 / 16 ∧ (13 / 243 : ℚ) < 1 / 16 ∧
  (256 / 243 : ℚ) ^ 2 < 9 / 8

end OldestOpen.Listed.r3u41.Blind
