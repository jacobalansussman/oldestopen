import Mathlib

/-!
Conventions (half a of unit r3u41: Nicomachus, Introduction to Arithmetic, Manual of
Harmonics, and the Theologumena arithmeticae).
* "Numbers" are positive whole numbers; the monad is not counted among numbers where the
  text says so (the "other" numbers of c15 are those ≥ 2, the first odd number of c21 is 3).
* Musical intervals are ratios in ℚ, compounded by multiplication. The tone is 9:8
  (Nicomachus' epogdoic); the "so-called semitone" (Philolaus' diesis) is the leimma 256:243,
  the excess of the fourth 4:3 over two tones, as Nicomachus (c.12) and Philolaus use it.
* Scales are lists of steps from the lowest note upward:
  heptachord (two conjunct diatonic tetrachords) S T T S T T;
  Pythagorean octachord S T T T S T T; the fifteen-note system of c.11 as Nicomachus lists it.
* In c13 the genera are compared additively, in units of the semitone (diatonic 1, 2, 2;
  chromatic 1, 1, 3; enharmonic 1/2, 1/2, 4), as the text itself adds them.
* Regular solids (c22) are given by standard vertex coordinates in ℤ³: the tetrahedron by four
  alternate vertices of the cube (every two of its vertices are joined by an edge), the cube by
  (±1, ±1, ±1) with its faces the vertex sets on which one coordinate is fixed, the octahedron
  by (±1,0,0), (0,±1,0), (0,0,±1).
* Evenly-even (c24) is Nicomachus' sense, a power of two reached by halving down to the
  monad; the dyad is excluded, since the text calls it even only potentially.
-/

namespace OldestOpen.Listed.r3u41

namespace Ha

inductive Step
  | tone
  | semi
  deriving DecidableEq

/-- tone 9:8, so-called semitone (leimma) 256:243. -/
def Step.val : Step → ℚ
  | .tone => 9 / 8
  | .semi => 256 / 243

/-- The ratio compounded from a list of steps. -/
def ratio (l : List Step) : ℚ := (l.map Step.val).prod

/-- `n` consecutive steps starting after the `i`-th. -/
def window (l : List Step) (i n : ℕ) : List Step := (l.drop i).take n

def heptachord : List Step := [.semi, .tone, .tone, .semi, .tone, .tone]
def octachord : List Step := [.semi, .tone, .tone, .tone, .semi, .tone, .tone]
/-- proslambanomenos ... nete hyperbolaion, c.11. -/
def greaterSystem : List Step :=
  [.tone, .semi, .tone, .tone, .semi, .tone, .tone, .tone, .semi, .tone, .tone, .semi, .tone,
    .tone]

/-- Solid number: a product of three numbers (Nicomachus' 6 = 1 × 2 × 3 counts). -/
def IsSolid (n : ℕ) : Prop := ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ n = x * y * z

/-- Positions of the notes of a tetrachord, in semitones above its lowest note. -/
def pos (steps : List ℚ) (k : ℕ) : ℚ := (steps.take k).sum
def dia : List ℚ := [1, 2, 2]
def chr : List ℚ := [1, 1, 3]
def enh : List ℚ := [1 / 2, 1 / 2, 4]

def coord : Fin 3 → ℤ × ℤ × ℤ → ℤ
  | 0, v => v.1
  | 1, v => v.2.1
  | 2, v => v.2.2

def tetraV : Finset (ℤ × ℤ × ℤ) := {(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)}
def cubeV : Finset (ℤ × ℤ × ℤ) :=
  ({1, -1} : Finset ℤ) ×ˢ (({1, -1} : Finset ℤ) ×ˢ ({1, -1} : Finset ℤ))
def cubeFaces : Finset (Finset (ℤ × ℤ × ℤ)) :=
  ((Finset.univ : Finset (Fin 3)) ×ˢ ({1, -1} : Finset ℤ)).image
    (fun p => cubeV.filter (fun v => coord p.1 v = p.2))
def octaV : Finset (ℤ × ℤ × ℤ) :=
  {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)}

/-- The `k`-th place of every geometric progression 1, r, r², … (r ≥ 2) holds a square. -/
def sqPlace (k : ℕ) : Prop := ∀ r : ℕ, 2 ≤ r → IsSquare (r ^ (k - 1))
/-- The `k`-th place of every geometric progression from the monad holds a cube. -/
def cubePlace (k : ℕ) : Prop := ∀ r : ℕ, 2 ≤ r → ∃ m : ℕ, r ^ (k - 1) = m ^ 3

def EvenlyEven (n : ℕ) : Prop := ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k

/-- incomposites (the monad and the primes) among 1, …, n. -/
def incomp (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => k = 1 ∨ k.Prime)).card
/-- composites among 1, …, n. -/
def comp (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => 2 ≤ k ∧ ¬ k.Prime)).card

lemma sq_yes (e : ℕ) (he : Even e) : ∀ r : ℕ, 2 ≤ r → IsSquare (r ^ e) := by
  obtain ⟨j, rfl⟩ := he
  intro r _
  exact ⟨r ^ j, pow_add r j j⟩

lemma cube_yes (e : ℕ) (he : 3 ∣ e) : ∀ r : ℕ, 2 ≤ r → ∃ m : ℕ, r ^ e = m ^ 3 := by
  obtain ⟨j, rfl⟩ := he
  intro r _
  exact ⟨r ^ j, by rw [← pow_mul, mul_comm]⟩

lemma notSq (n : ℕ) (h : ∀ m ≤ n, m * m ≠ n) : ¬ IsSquare n := by
  rintro ⟨m, hm⟩
  exact h m (hm ▸ Nat.le_mul_self m) hm.symm

lemma notCube (n : ℕ) (h : ∀ m ≤ n, m ^ 3 ≠ n) : ¬ ∃ m : ℕ, n = m ^ 3 := by
  rintro ⟨m, hm⟩
  exact h m (hm ▸ Nat.le_self_pow (by norm_num) m) hm.symm

end Ha

open Ha

/-- nicomachus-introduction-to-arithmetic-ii-28-1 (Intro. Arith. II.28.1-2). "The fourth,
called subcontrary, is when in three terms as the greatest is to the least, so the difference
of the lesser is to that of the greater, as 3, 5, 6 ... Its peculiarity: the product of the
greater and the mean is double the product of the mean and the least." -/
def c01 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → b < c → c * (c - b) = (b - a) * a → c * b = 2 * (b * a)

theorem c01_false : ¬ c01 := by
  intro h
  have := h 2 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- nicomachus-introduction-to-arithmetic-ii-28-4 (Intro. Arith. II.28.3-5). "The fifth is when
in three terms as the mean is to the least, so their difference is to that of the greatest over
the mean, as 2, 4, 5 ... its peculiarity is that the product of the greatest and the mean is
double the product of the greatest and the least." (The history of the means that follows is
not mathematics.) -/
def c02 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → b < c → b * (c - b) = (b - a) * a → c * b = 2 * (c * a)

theorem c02_false : ¬ c02 := by
  intro h
  have := h 3 9 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- nicomachus-introduction-to-arithmetic-ii-29-1 (Intro. Arith. II.29.1-3). "When, of two
extremes both solid, two terms are found between them such that one keeps the harmonic
proportion with the extremes and the other the arithmetic, the geometric necessarily appears:
as the greatest to the third from it, so the second to the fourth, the product of the means
being equal to that of the extremes; the arithmetic mean exceeds and is exceeded by the same
difference, and the sum of the extremes is double the mean; the harmonic exceeds and is
exceeded by the same part of the extremes, and the product of the mean and the sum of the
extremes is double that of the extremes." -/
def c03 : Prop :=
  ∀ a H A c : ℕ, 0 < a → a < H → H < c → a < A → A < c → IsSolid a → IsSolid c →
    A - a = c - A → c * (H - a) = a * (c - H) →
    c * a = A * H ∧ a + c = 2 * A ∧ H * (a + c) = 2 * (a * c)

theorem c03_true : c03 := by
  intro a H A c _ haH hHc haA hAc _ _ hA hH
  have hA' : a + c = 2 * A := by omega
  zify [haH.le, hHc.le] at hH
  have hA'' : (a : ℤ) + c = 2 * A := by exact_mod_cast hA'
  refine ⟨?_, hA', ?_⟩
  · have : (2 : ℤ) * (c * a) = 2 * (A * H) := by linear_combination (-1 : ℤ) * hH + (H : ℤ) * hA''
    have : (c : ℤ) * a = A * H := by linarith
    exact_mod_cast this
  · have : (H : ℤ) * (a + c) = 2 * (a * c) := by linear_combination hH
    exact_mod_cast this

/-- nicomachus-manual-of-harmonics-n03 (Manual c.3). "The mese, from the middlemost [string],
the Sun's, lying fourth on either side, stands a fourth from both extremes in the old
seven-stringed lyre, just as the Sun among the seven planets is fourth from either side,
being the middlemost." The planetary order is not stated. -/
def c04 : Prop :=
  (∀ p : ℕ, 1 ≤ p → p ≤ 7 → (7 + 1 - p = p ↔ p = 4)) ∧
    ratio (heptachord.take 3) = 4 / 3 ∧ ratio (heptachord.drop 3) = 4 / 3

theorem c04_true : c04 := by
  refine ⟨fun p h1 h7 => by omega, ?_, ?_⟩ <;>
    norm_num [ratio, heptachord, Step.val]

/-- nicomachus-manual-of-harmonics-n09 (Manual c.5). "The octave, having the double ratio,
could not arise from the two tetrachords; so Pythagoras inserted an eighth note between mese and
paramese, a whole tone from mese and a semitone from [the old] paramese, so that the old
paramese is third from nete and the inserted note fourth from nete, sounding the fourth with
it." -/
def c05 : Prop :=
  (4 / 3 : ℚ) * (4 / 3) ≠ 2 ∧
    (4 / 3 : ℚ) * Step.val .tone * (4 / 3) = 2 ∧
    Step.val .semi * Step.val .tone * Step.val .tone = 4 / 3

theorem c05_true : c05 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num [Step.val]

/-- nicomachus-manual-of-harmonics-n16 (Manual c.7). "The diatonic goes semitone, then tone,
then tone; this is the fourth, a system of two tones and the so-called semitone. Then, with
another tone added, the one inserted, the fifth arises, a system of three tones and a semitone.
Then semitone, tone, tone, another fourth, that is another epitrite." -/
def c07 : Prop :=
  ratio [.semi, .tone, .tone] = 4 / 3 ∧ ratio [.semi, .tone, .tone, .tone] = 3 / 2

theorem c07_true : c07 := by
  refine ⟨?_, ?_⟩ <;> norm_num [ratio, Step.val]

/-- nicomachus-manual-of-harmonics-n17 (Manual c.7). "So in the older heptachord all notes
fourth from one another, from the lowest, sound the fourth, the semitone taking in turn the
first, the middle and the third place in the tetrachord; in the Pythagorean octachord all notes
fifth from one another sound the fifth, the semitone moving step by step through the four
places." -/
def c08 : Prop :=
  (∀ i < 4, ratio (window heptachord i 3) = 4 / 3) ∧
    (∀ i < 4, (window heptachord i 3).count .semi = 1) ∧
    (∀ j < 3, ∃ i < 4, (window heptachord i 3)[j]? = some .semi) ∧
    (∀ i < 4, ratio (window octachord i 4) = 3 / 2) ∧
    (∀ i < 4, (window octachord i 4).count .semi = 1) ∧
    (∀ j < 4, ∃ i < 4, (window octachord i 4)[j]? = some .semi)

theorem c08_true : c08 := by
  refine ⟨?_, by decide, by decide, ?_, by decide, by decide⟩ <;>
  · intro i hi
    interval_cases i <;> norm_num [ratio, window, heptachord, octachord, Step.val]

/-- nicomachus-manual-of-harmonics-n25 (Manual c.9, Philolaus fr. 6). "The octave is double;
so the harmonia is five epogdoa and two dieses; the fifth three epogdoa and a diesis, the
fourth two epogdoa and a diesis." -/
def c09 : Prop :=
  (9 / 8 : ℚ) ^ 5 * (256 / 243) ^ 2 = 2 ∧ (9 / 8 : ℚ) ^ 3 * (256 / 243) = 3 / 2 ∧
    (9 / 8 : ℚ) ^ 2 * (256 / 243) = 4 / 3

theorem c09_true : c09 := by norm_num [c09]

/-- nicomachus-manual-of-harmonics-n30 (Manual c.11). "The compass of the diagram in the
diatonic genus is the double octave, of fourfold extent; so much the trained voice covers
without danger." Only the ratio is stated. -/
def c10 : Prop := (2 : ℚ) * 2 = 4

theorem c10_true : c10 := by norm_num [c10]

/-- nicomachus-manual-of-harmonics-n33 (Manual c.11). "... so that there are eight-note systems
on either side of the mese, which is truly middle, lying eighth from either side among fifteen
notes, and the whole diagram is the double octave, twice double, that is fourfold; the order of
the names: proslambanomenos, then after a tone hypate hypaton, after a semitone parhypate
hypaton, after a tone lichanos hypaton, after another tone hypate meson, after a semitone
parhypate meson, after a tone lichanos meson, after another tone mese, paramese after a tone,
trite diezeugmenon after a semitone, after a tone paranete diezeugmenon, after another nete
diezeugmenon, after a semitone trite hyperbolaion, after a tone paranete hyperbolaion, after a
tone nete hyperbolaion." -/
def c11 : Prop :=
  greaterSystem.length + 1 = 15 ∧ 7 + 1 = 8 ∧ greaterSystem.length - 7 + 1 = 8 ∧
    ratio (greaterSystem.take 7) = 2 ∧ ratio (greaterSystem.drop 7) = 2 ∧
    ratio greaterSystem = 4

theorem c11_true : c11 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> norm_num [ratio, greaterSystem, Step.val]

/-- nicomachus-manual-of-harmonics-n34 (Manual c.11). "Between the meson and diezeugmenon
tetrachords another, the synemmenon, is inserted, with its trite a semitone from mese, then
after a tone its paranete, then after another tone the nete synemmenon, in unison with the
paranete diezeugmenon; so there are five tetrachords in all." -/
def c12 : Prop :=
  ratio [.semi, .tone, .tone] = ratio [.tone, .semi, .tone] ∧ ratio [.semi, .tone, .tone] = 4 / 3

theorem c12_true : c12 := by
  refine ⟨?_, ?_⟩ <;> norm_num [ratio, Step.val]

/-- nicomachus-manual-of-harmonics-n40 (Manual c.12). "The variations of the genera take place
not in the four notes of the fourth but only in the two middle ones. In the chromatic the third
note is changed from the diatonic, while the second stays the same as the diatonic and is in
unison with the enharmonic third. In the enharmonic both middle notes are changed from the
diatonic ... the chromatic departs by only one semitone from the diatonic. The outer notes of
the tetrachord are called fixed, for they change in none of the genera; the middle ones movable
in the enharmonic; in the chromatic the second is both movable and not: it does not change
against the diatonic but changes against the enharmonic." -/
def c13 : Prop :=
  (pos dia 0 = pos chr 0 ∧ pos chr 0 = pos enh 0) ∧
    (pos dia 3 = pos chr 3 ∧ pos chr 3 = pos enh 3) ∧
    pos chr 2 ≠ pos dia 2 ∧ pos chr 1 = pos dia 1 ∧ pos chr 1 = pos enh 2 ∧
    pos enh 1 ≠ pos dia 1 ∧ pos enh 2 ≠ pos dia 2 ∧ pos dia 2 - pos chr 2 = 1 ∧
    pos chr 1 ≠ pos enh 1

theorem c13_true : c13 := by
  norm_num [c13, pos, dia, chr, enh]

/-- nicomachus-manual-of-harmonics-n41 (Manual c.12). "The octave, the fourth being two tones
and a semitone and the fifth three tones and a semitone, is not six tones, as the moderns think,
but five tones and two so-called semitones; if these were truly halves of tones, nothing would
prevent their making a tone and the octave being six tones ... Philolaus: harmonia is five
epogdoa and two dieses." -/
def c14 : Prop :=
  (9 / 8 : ℚ) ^ 2 * (256 / 243) = 4 / 3 ∧ (9 / 8 : ℚ) ^ 3 * (256 / 243) = 3 / 2 ∧
    (9 / 8 : ℚ) ^ 5 * (256 / 243) ^ 2 = 2 ∧ (256 / 243 : ℚ) ^ 2 ≠ 9 / 8 ∧
    (9 / 8 : ℚ) ^ 6 ≠ 2

theorem c14_true : c14 := by norm_num [c14]

/-- nicomachus-theologumena-arithmeticae-dyad-1 (De Falco p. 7). "The dyad added to itself is
equal to its product with itself: its sum and its multiplication make the same, 4; yet in the
others the multiplication is greater than the sum." -/
def c15 : Prop := 2 + 2 = 2 * 2 ∧ ∀ n : ℕ, 2 ≤ n → n ≠ 2 → n + n < n * n

theorem c15_true : c15 := by
  refine ⟨rfl, fun n h1 h2 => ?_⟩
  have : 3 ≤ n := by omega
  nlinarith

/-- nicomachus-theologumena-arithmeticae-dyad-16 (De Falco p. 10). "16, being twice two twice
and this twice, its plane being four times four ... the squares before it have perimeters
greater than their areas, those after it smaller, and it alone equal." -/
def c16 : Prop :=
  16 = 2 * 2 * 2 * 2 ∧ 16 = 4 * 4 ∧
    ∀ s : ℕ, 1 ≤ s → (4 * s = s * s ↔ s = 4) ∧ (s < 4 → s * s < 4 * s) ∧
      (4 < s → 4 * s < s * s)

theorem c16_true : c16 := by
  refine ⟨rfl, rfl, fun s hs => ⟨⟨fun h => ?_, fun h => h ▸ rfl⟩, fun h => ?_, fun h => ?_⟩⟩
  · exact (Nat.eq_of_mul_eq_mul_right (by omega : 0 < s) h).symm
  · exact Nat.mul_lt_mul_of_pos_right h (by omega)
  · exact Nat.mul_lt_mul_of_pos_right h (by omega)

/-- nicomachus-theologumena-arithmeticae-dyad-even (De Falco p. 12). "Every even number can be
divided both into equal and into unequal parts, but the dyad alone cannot be divided into
unequal parts." -/
def c17 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n →
    (∃ a, 1 ≤ a ∧ a + a = n) ∧ ((∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a ≠ b ∧ a + b = n) ↔ n ≠ 2)

theorem c17_true : c17 := by
  intro n h2 ⟨k, hk⟩
  refine ⟨⟨k, by omega, hk.symm⟩, ⟨fun ⟨a, b, ha, hb, hab, h⟩ => by omega, fun h => ?_⟩⟩
  exact ⟨1, n - 1, le_rfl, by omega, by omega, by omega⟩

/-- nicomachus-theologumena-arithmeticae-dyad-ratios (De Falco p. 9). "It begins relation,
either by its ratio to the monad, which is double, or by that to the number after it, which is
hemiolic; and these are the roots of the ratios proceeding without limit on either side, so
that it is the same for the multiples and the superparticulars." -/
def c18 : Prop :=
  (2 : ℚ) / 1 = 2 ∧ (3 : ℚ) / 2 = 1 + 1 / 2 ∧ (∀ m : ℕ, 2 ≤ m → (2 : ℚ) / 1 ≤ m) ∧
    ∀ n : ℕ, 2 ≤ n → ((n : ℚ) + 1) / n ≤ 3 / 2

theorem c18_true : c18 := by
  refine ⟨by norm_num, by norm_num, fun m hm => ?_, fun n hn => ?_⟩
  · have : (2 : ℚ) ≤ m := by exact_mod_cast hm
    simpa using this
  · have h : (2 : ℚ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by linarith)]
    linarith

/-- nicomachus-theologumena-arithmeticae-tetrad-justice (De Falco p. 29). "It is called justice,
as Anatolius says, since the square on it, that is the area, is equal to the perimeter; for those
before it the perimeter is greater than the area of the square, for those after it the perimeter
is smaller than the area, and for it equal." -/
def c19 : Prop :=
  4 * 4 = 4 * 4 ∧ ∀ s : ℕ, 1 ≤ s → (s < 4 → s * s < 4 * s) ∧ (4 < s → 4 * s < s * s)

theorem c19_true : c19 := by
  refine ⟨rfl, fun s hs => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact Nat.mul_lt_mul_of_pos_right h (by omega)
  · exact Nat.mul_lt_mul_of_pos_right h (by omega)

/-- nicomachus-theologumena-arithmeticae-hexad-perfect (De Falco pp. 42-48). "The hexad is the
first perfect number, for it is numbered by its own parts, having a sixth, a third and a half
... it alone of those within the decad is equal to its parts." -/
def c20 : Prop :=
  Nat.properDivisors 6 = {1, 2, 3} ∧ ∑ i ∈ Nat.properDivisors 6, i = 6 ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 10 → (∑ i ∈ Nat.properDivisors n, i = n ↔ n = 6)

theorem c20_true : c20 := by unfold c20; decide

/-- nicomachus-theologumena-arithmeticae-hexad-2x3 (De Falco p. 43). "It arises from the first
even and odd numbers by multiplication ... its parts also have an arithmetic proportion, as
1, 2, 3." -/
def c21 : Prop :=
  6 = 2 * 3 ∧ (∀ n : ℕ, 2 ≤ n → Even n → 2 ≤ n) ∧ Even 2 ∧ (∀ n : ℕ, 2 ≤ n → Odd n → 3 ≤ n) ∧
    Odd 3 ∧ Nat.properDivisors 6 = {1, 2, 3} ∧ 2 - 1 = 3 - 2

theorem c21_true : c21 := by
  refine ⟨rfl, fun n h _ => h, by decide, fun n h ho => ?_, by decide, by decide, rfl⟩
  obtain ⟨k, rfl⟩ := ho
  omega

/-- nicomachus-theologumena-arithmeticae-hexad-solids (De Falco pp. 48-49). "Therefore so many
[six] are the sides of the pyramid, so many the planes of the cube, so many the angles of the
octahedron." (The continuation about the dodecahedron and the others is garbled.) -/
def c22 : Prop :=
  (tetraV.powersetCard 2).card = 6 ∧ cubeFaces.card = 6 ∧ octaV.card = 6

theorem c22_true : c22 := by unfold c22; decide

/-- nicomachus-theologumena-arithmeticae-hebdomad-places (De Falco p. 68). "In the proportional
progressions of every kind from the monad, only the first and seventh places admit cubes and
squares together, squares alone the fifth and third, the second and sixth neither ... the cubes
are produced in the fourth places." -/
def c23 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
    ((sqPlace k ∧ cubePlace k ↔ k = 1 ∨ k = 7) ∧
      (sqPlace k ∧ ¬ cubePlace k ↔ k = 3 ∨ k = 5) ∧
      (¬ sqPlace k ∧ ¬ cubePlace k ↔ k = 2 ∨ k = 6) ∧
      (cubePlace k ↔ k = 1 ∨ k = 4 ∨ k = 7))

theorem c23_true : c23 := by
  have S : ∀ k, 1 ≤ k → k ≤ 7 → (sqPlace k ↔ k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) := by
    intro k h1 h7
    interval_cases k
    · exact iff_of_true (sq_yes _ (by decide)) (by norm_num)
    · exact iff_of_false (fun H => notSq (2 ^ (2 - 1)) (by decide) (H 2 le_rfl)) (by norm_num)
    · exact iff_of_true (sq_yes _ (by decide)) (by norm_num)
    · exact iff_of_false (fun H => notSq (2 ^ (4 - 1)) (by decide) (H 2 le_rfl)) (by norm_num)
    · exact iff_of_true (sq_yes _ (by decide)) (by norm_num)
    · exact iff_of_false (fun H => notSq (2 ^ (6 - 1)) (by decide) (H 2 le_rfl)) (by norm_num)
    · exact iff_of_true (sq_yes _ (by decide)) (by norm_num)
  have C : ∀ k, 1 ≤ k → k ≤ 7 → (cubePlace k ↔ k = 1 ∨ k = 4 ∨ k = 7) := by
    intro k h1 h7
    interval_cases k
    · exact iff_of_true (cube_yes _ (by decide)) (by norm_num)
    · exact iff_of_false (fun H => notCube (2 ^ (2 - 1)) (by decide) (H 2 le_rfl)) (by norm_num)
    · exact iff_of_false (fun H => notCube (2 ^ (3 - 1)) (by decide) (H 2 le_rfl)) (by norm_num)
    · exact iff_of_true (cube_yes _ (by decide)) (by norm_num)
    · exact iff_of_false (fun H => notCube (2 ^ (5 - 1)) (by decide) (H 2 le_rfl)) (by norm_num)
    · exact iff_of_false (fun H => notCube (2 ^ (6 - 1)) (by decide) (H 2 le_rfl)) (by norm_num)
    · exact iff_of_true (cube_yes _ (by decide)) (by norm_num)
  intro k h1 h7
  rw [S k h1 h7, C k h1 h7]
  interval_cases k <;> simp

/-- nicomachus-theologumena-arithmeticae-octad-cube (De Falco p. 71). "We said the octad is the
first cube in actuality and the only evenly-even number within the decad." -/
def c24 : Prop :=
  (8 = 2 ^ 3 ∧ ∀ m : ℕ, 2 ≤ m → 8 ≤ m ^ 3) ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 10 → (EvenlyEven n ↔ n = 8)

theorem c24_false : ¬ c24 := by
  intro h
  have := (h.2 4 (by norm_num) (by norm_num)).1 ⟨2, le_rfl, rfl⟩
  norm_num at this

/-- nicomachus-theologumena-arithmeticae-speusippus-primes (De Falco pp. 83-84, Speusippus).
"It must have equal numbers of the primes and incomposites and of the secondary and composites;
ten has them equal, and no other number less than ten has this property, though a greater one
perhaps does (for 12 does, and some others), but ten is their root." -/
def c25 : Prop :=
  incomp 10 = comp 10 ∧ (∀ n : ℕ, 1 ≤ n → n < 10 → incomp n ≠ comp n) ∧
    incomp 12 = comp 12 ∧ ∃ n : ℕ, 12 < n ∧ incomp n = comp n

theorem c25_true : c25 := by
  refine ⟨by decide, by decide, by decide, 14, by norm_num, by decide⟩

end OldestOpen.Listed.r3u41
