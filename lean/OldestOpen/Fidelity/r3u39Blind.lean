import OldestOpen.Euclid.Basic

/-!
# Unit r3u39 — blind restatement (fidelity check)

Statements only. Conventions not fixed by the rules:
* "Numbers" are positive naturals. A square of "n feet" has side `√n` (the foot-square has side 1); its side is
  commensurable with the foot side iff `√n` is rational.
* Oblong (προμήκης) in the Theaetetus commentary: a positive number that is not equal-times-equal (not a square);
  "unequal times unequal" is stated separately where the text says it.
* Nicomachus' kinds of even numbers: even-times-even (`ETE`) is his halving definition (halving down to the unit,
  every quotient before the unit even); even-times-odd (`ETO`) is an even number whose half is odd; odd-times-even
  (`OTE`) is divisible by 4 and not halvable down to the unit.
* For Nicomachus' parts of a number `N`: the part named `d` (`d ∣ N`) has value `N / d`.
* c07 is stated with areas of rectangles and squares as products of their sides.
-/

namespace OldestOpen.Listed.r3u39.Blind

open EuclideanGeometry Real OldestOpen.Euclid

/-- Not equal-times-equal (oblong in the commentary's sense). -/
def Oblong (n : ℕ) : Prop := 0 < n ∧ ¬ ∃ m, m * m = n

/-- c03: 7 + 8 = 15, 9 + 6 = 15, and the nine palaces 1..9 can be arranged so that the four lines through the
centre (two cardinal, two corner) each sum to 15 (the text gives no arrangement; this is our reading). -/
def c03 : Prop :=
  7 + 8 = 15 ∧ 9 + 6 = 15 ∧
  ∃ f : Fin 3 → Fin 3 → ℕ, Function.Injective (fun p : Fin 3 × Fin 3 => f p.1 p.2) ∧
    (∀ i j, 1 ≤ f i j ∧ f i j ≤ 9) ∧
    f 0 1 + f 1 1 + f 2 1 = 15 ∧ f 1 0 + f 1 1 + f 1 2 = 15 ∧
    f 0 0 + f 1 1 + f 2 2 = 15 ∧ f 0 2 + f 1 1 + f 2 0 = 15

/-- c04: the 3- and 5-foot squares are incommensurable in side with the foot-square, and so every non-square
power from 3 up to 17 feet. -/
def c04 : Prop :=
  Irrational (√3) ∧ Irrational (√5) ∧
  ∀ n : ℕ, 3 ≤ n → n ≤ 17 → Oblong n → Irrational (√(n : ℝ))

/-- c05: every number is commensurable with every number, the unit being their least common measure. -/
def c05 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → (1 ∣ a ∧ 1 ∣ b) ∧ ∀ d, 0 < d → d ∣ a → d ∣ b → 1 ≤ d

/-- c06: 3, 5, 6 are oblong and 4, 9, 16 square; squares of oblong area have sides incommensurable with the foot
side (areas commensurable), squares of square area have commensurable sides. -/
def c06 : Prop :=
  Oblong 3 ∧ Oblong 5 ∧ Oblong 6 ∧ (∃ m, m * m = 4) ∧ (∃ m, m * m = 9) ∧ (∃ m, m * m = 16) ∧
  ∀ n : ℕ, 0 < n → (∃ q : ℚ, ((n : ℝ) / 1) = q) ∧
    (Oblong n → Irrational (√(n : ℝ))) ∧ ((∃ m, m * m = n) → ∃ q : ℚ, √(n : ℝ) = q)

/-- c07: the side of a square determines its area; one side of a rectangle does not determine the other, but
together with the area it does. -/
def c07 : Prop :=
  (∀ s t : ℝ, 0 < s → s = t → s * s = t * t) ∧
  (∀ a : ℝ, 0 < a → ∃ b b' : ℝ, 0 < b ∧ 0 < b' ∧ b ≠ b') ∧
  (∀ a b b' : ℝ, 0 < a → 0 < b → 0 < b' → a * b = a * b' → b = b')

/-- c08: the 2-foot square is incommensurable in side with the foot-square; the square on the diagonal of a
square is double the square on its side. -/
def c08 : Prop :=
  Irrational (√2) ∧
  ∀ A B C : Pt, A ≠ B → ∠ A B C = π / 2 → dist B C = dist A B → dist A C ^ 2 = 2 * dist A B ^ 2

/-- c09: 2, 6, 8, 10, 12, 14, 15 are not equal-times-equal but divide into equal parts; 6 into two threes or
three twos. -/
def c09 : Prop :=
  (∀ n ∈ ({2, 6, 8, 10, 12, 14, 15} : Finset ℕ), Oblong n ∧ ∃ k m, 2 ≤ k ∧ 1 ≤ m ∧ k * m = n) ∧
  6 = 2 * 3 ∧ 6 = 3 * 2

/-- c10: A, Z, Θ on a line with AZ = 3·ZΘ (three squares on ZH = ZΘ laid in a row), Δ the midpoint of AΘ,
K on the semicircle on AΘ with ZK perpendicular to AΘ: the square on ZK equals the rectangle AH (area of the
actual region), and ZK is incommensurable with the foot side ZΘ (our reading of "ἀσύμμετρον"). -/
def c10 : Prop :=
  ∀ A Z Θ H K : Pt, Sbtw ℝ A Z Θ → dist A Z = 3 * dist Z Θ →
    ∠ H Z A = π / 2 → dist Z H = dist Z Θ →
    dist (midpoint ℝ A Θ) K = dist (midpoint ℝ A Θ) A → ∠ K Z Θ = π / 2 →
    dist Z K ^ 2 = area (convexHull ℝ {A, Z, H, A + (H - Z)}) ∧ Irrational (dist Z K / dist Z Θ)

/-- c11: the numbers between successive squares are oblong, unequal times unequal. -/
def c11 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → n ^ 2 < m → m < (n + 1) ^ 2 → Oblong m ∧ ∃ a b, a ≠ b ∧ a * b = m

/-- c12: all the square areas are commensurable with one another and with the foot-square; some have sides
commensurable with the foot side, the rest not. -/
def c12 : Prop :=
  (∀ n m : ℕ, 0 < n → 0 < m → ∃ q : ℚ, (n : ℝ) / m = q) ∧
  (∀ n : ℕ, 0 < n → ((∃ k, k * k = n) → ∃ q : ℚ, √(n : ℝ) = q) ∧ (Oblong n → Irrational (√(n : ℝ)))) ∧
  (∃ n : ℕ, 0 < n ∧ ∃ q : ℚ, √(n : ℝ) = q) ∧ (∃ n : ℕ, 0 < n ∧ Irrational (√(n : ℝ)))

open Classical in
/-- Oblong numbers strictly between `n²` and `(n+1)²`. -/
noncomputable def oblongBetween (n : ℕ) : ℕ :=
  ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter (fun m => ¬ ∃ k, k * k = m)).card

/-- c13: two oblongs between 1 and 4, four between 4 and 9, each interval two more than the one before. -/
def c13 : Prop :=
  oblongBetween 1 = 2 ∧ oblongBetween 2 = 4 ∧ ∀ n, 1 ≤ n → oblongBetween (n + 1) = oblongBetween n + 2

/-- c14: the 6-, 7- and following powers up to 17 feet, except 9 and 16, are commensurable with the foot-square
in area but not in side. -/
def c14 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 17 → n ≠ 9 → n ≠ 16 → (∃ q : ℚ, (n : ℝ) / 1 = q) ∧ Irrational (√(n : ℝ))

/-- c15: the tone is 9 : 8; doubled, 16 and 18, whose middle 17 divides them unequally; the tone does not
divide into equal semitones. -/
def c15 : Prop :=
  2 * 8 = 16 ∧ 2 * 9 = 18 ∧ (18 : ℚ) / 16 = 9 / 8 ∧ (17 : ℚ) / 16 ≠ 18 / 17 ∧
  ¬ ∃ q : ℚ, 0 < q ∧ q * q = 9 / 8

/-- c16: every number is square or oblong; also every number is even or odd, and every number other than the
unit is prime or composite. -/
def c16 : Prop :=
  (∀ n : ℕ, 0 < n → (∃ m, m * m = n) ∨ Oblong n) ∧
  (∀ n : ℕ, 0 < n → Even n ∨ Odd n) ∧
  (∀ n : ℕ, 2 ≤ n → n.Prime ∨ ∃ d, 1 < d ∧ d < n ∧ d ∣ n)

/-- c17: an equilateral plane figure need not be a square (equilateral triangles); a quadrilateral with four
equal sides and four equal angles is a square (its angles are right). -/
def c17 : Prop :=
  (∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ dist A B = dist B C ∧ dist B C = dist C A) ∧
  ∀ A B C D : Pt, dist A B = dist B C → dist B C = dist C D → dist C D = dist D A → 0 < dist A B →
    ∠ D A B = ∠ A B C → ∠ A B C = ∠ B C D → ∠ B C D = ∠ C D A →
    ∠ D A B ≠ 0 → ∠ D A B ≠ π → ∠ D A B = π / 2

/-- c18: cubes of 2, 3, 4 solid feet are commensurable with the unit cube in solid but not in side; 8 and 27
have sides 2 and 3. -/
def c18 : Prop :=
  (∀ n ∈ ({2, 3, 4} : Finset ℕ), ¬ ∃ q : ℚ, q ^ 3 = n) ∧
  2 * 2 = 4 ∧ 2 * 4 = 8 ∧ 3 * 3 = 9 ∧ 3 * 9 = 27

/-- c19: lines making a cubic number into a cube are commensurable in length with the unit; those not doing so
are incommensurable in length. -/
def c19 : Prop :=
  ∀ n : ℕ, 0 < n → ((∃ m : ℕ, m ^ 3 = n) → ∃ q : ℚ, q ^ 3 = n) ∧ ((¬ ∃ m : ℕ, m ^ 3 = n) → ¬ ∃ q : ℚ, q ^ 3 = n)

/-- c20: every number is half the sum of the numbers equally distant on each side, as far as possible; the unit
is half of its one neighbour. -/
def c20 : Prop :=
  (∀ n k : ℕ, 0 < k → k < n → 2 * n = (n - k) + (n + k)) ∧ 2 * 1 = 2

/-- Even-times-even (Nicomachus' definition): halving repeatedly reaches the unit, every quotient before it even. -/
def ETE (n : ℕ) : Prop := 1 < n ∧ ∀ j, 2 ^ j ∣ n → n / 2 ^ j ≠ 1 → Even (n / 2 ^ j)

/-- Even-times-odd: even with odd half. -/
def ETO (n : ℕ) : Prop := Even n ∧ Odd (n / 2)

/-- Odd-times-even: halvable more than once but not down to the unit. -/
def OTE (n : ℕ) : Prop := 4 ∣ n ∧ ∃ m, Odd m ∧ 1 < m ∧ m ∣ n

/-- c21: every part (other than the whole-named unit) of an even-times-even number is even-times-even in name and
in value, never of another kind. -/
def c21 : Prop :=
  ∀ N, ETE N → ∀ d, d ∣ N → 1 < d → d < N →
    ETE d ∧ ETE (N / d) ∧ ¬ ETO d ∧ ¬ OTE d ∧ ¬ ETO (N / d) ∧ ¬ OTE (N / d)

/-- c22: doubling from the unit gives all and only the even-times-even numbers. -/
def c22 : Prop := ∀ n, ETE n ↔ ∃ k, 1 ≤ k ∧ n = 2 ^ k

/-- c23: in the series 1, 2, …, 2ⁿ every part of 2ⁿ is named by a term and has another term as value, in
reciprocal pairs; with an even number of terms the two middle terms answer each other, with an odd number the one
middle term answers itself. -/
def c23 : Prop :=
  ∀ n : ℕ, (∀ d, d ∣ 2 ^ n → ∃ k ≤ n, d = 2 ^ k ∧ 2 ^ n / d = 2 ^ (n - k)) ∧
    (Odd n → 2 ^ n / 2 ^ ((n - 1) / 2) = 2 ^ ((n + 1) / 2) ∧ 2 ^ n / 2 ^ ((n + 1) / 2) = 2 ^ ((n - 1) / 2)) ∧
    (Even n → 2 ^ n / 2 ^ (n / 2) = 2 ^ (n / 2))

/-- c24: the terms of the doubling series added together equal the next term less one, hence odd. -/
def c24 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n ∧ Odd (∑ i ∈ Finset.range n, 2 ^ i)

/-- c25: in the series 1, …, 2ⁿ the product of the extremes equals that of each equidistant pair, and with an
odd number of terms the square of the middle. -/
def c25 : Prop :=
  ∀ n : ℕ, (∀ i ≤ n, 2 ^ i * 2 ^ (n - i) = 1 * 2 ^ n) ∧ (Even n → 1 * 2 ^ n = 2 ^ (n / 2) * 2 ^ (n / 2))

/-- c26: every part of an even-times-odd number has name and value of opposite parity (e.g. 18). -/
def c26 : Prop :=
  (∀ n, 0 < n → ETO n → ∀ d, d ∣ n → (Even d ↔ Odd (n / d))) ∧
  18 / 2 = 9 ∧ 18 / 3 = 6 ∧ 18 / 6 = 3 ∧ 18 / 9 = 2

/-- c27: the even-times-odd numbers are the doubles of the odd numbers in order (6, 10, …, 30, …); successive
ones differ by 4, three numbers lying between, since their odd generators differ by 2. -/
def c27 : Prop :=
  (∀ n, 0 < n → (ETO n ↔ ∃ k, n = 2 * (2 * k + 1))) ∧
  (List.range 7).map (fun k => 2 * (2 * (k + 1) + 1)) = [6, 10, 14, 18, 22, 26, 30] ∧
  ∀ k, 2 * (2 * (k + 1) + 1) = 2 * (2 * k + 1) + 4 ∧
    (Finset.Ioo (2 * (2 * k + 1)) (2 * (2 * (k + 1) + 1))).card = 3

/-- c28: in the series of even-times-odd numbers the middle term is half the sum of the extremes, or the two
middle terms together equal the extremes. -/
def c28 : Prop :=
  let a : ℕ → ℕ := fun k => 2 * (2 * k + 1)
  ∀ i j, a i + a (i + 2 * j) = 2 * a (i + j) ∧ a i + a (i + 2 * j + 1) = a (i + j) + a (i + j + 1)

/-- c29: 24, 28, 40 can be halved more than once (24 even further) but never down to the unit. -/
def c29 : Prop := (∀ n ∈ ({24, 28, 40} : Finset ℕ), OTE n ∧ ¬ ∃ k, n = 2 ^ k) ∧ 8 ∣ 24

/-- c30: multiplying the odd numbers from 3 by the even-times-even numbers from 4 yields only odd-times-even
numbers (3·4 = 12, …). -/
def c30 : Prop :=
  (∀ k j : ℕ, 1 ≤ k → 2 ≤ j → OTE ((2 * k + 1) * 2 ^ j)) ∧
  (3 * 4 = 12 ∧ 3 * 8 = 24 ∧ 3 * 16 = 48 ∧ 3 * 32 = 96) ∧
  (5 * 4 = 20 ∧ 5 * 8 = 40 ∧ 5 * 16 = 80 ∧ 5 * 32 = 160) ∧
  (7 * 4 = 28 ∧ 7 * 8 = 56 ∧ 7 * 16 = 112 ∧ 7 * 32 = 224)

/-- c31: in the table `(2i+3)·2^(j+2)`, along the odd factor the middle is half the extremes (or two means sum to
the extremes); along the power the product of extremes equals the square of the mean (or product of the means). -/
def c31 : Prop :=
  let T : ℕ → ℕ → ℕ := fun i j => (2 * i + 3) * 2 ^ (j + 2)
  ∀ i j a m,
    T a j + T (a + 2 * m) j = 2 * T (a + m) j ∧ T a j + T (a + 2 * m + 1) j = T (a + m) j + T (a + m + 1) j ∧
    T i a * T i (a + 2 * m) = T i (a + m) ^ 2 ∧ T i a * T i (a + 2 * m + 1) = T i (a + m) * T i (a + m + 1)

/-- c32: 3, 5, 7, 11, 13, 17, 19, 23, 29, 31 are odd and prime, measured by the unit alone. -/
def c32 : Prop := ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), Odd p ∧ p.Prime

/-- c33: 9, 15, 21, 25, 27, 33, 35, 39 are odd and composite; 9 has a third, 15 a third and fifth, 21 a seventh
and third, 25 a fifth. -/
def c33 : Prop :=
  (∀ n ∈ ({9, 15, 21, 25, 27, 33, 35, 39} : Finset ℕ), Odd n ∧ 1 < n ∧ ¬ n.Prime) ∧
  3 ∣ 9 ∧ 3 ∣ 15 ∧ 5 ∣ 15 ∧ 7 ∣ 21 ∧ 3 ∣ 21 ∧ 5 ∣ 25

/-- c34: 9 and 25 are each composite but prime to one another. -/
def c34 : Prop := Odd 9 ∧ Odd 25 ∧ ¬ (9 : ℕ).Prime ∧ ¬ (25 : ℕ).Prime ∧ Nat.Coprime 9 25

/-- c35: sieve: an odd `p ≥ 3` measures, among the following odd numbers, exactly `p·3, p·5, p·7, …`, skipping
`p − 1` odd numbers each time (3 skips two, 5 four, 7 six); the odd numbers never measured are prime, the rest
composite. -/
def c35 : Prop :=
  (∀ p : ℕ, Odd p → 3 ≤ p →
    (∀ n, (Odd n ∧ p < n ∧ p ∣ n) ↔ ∃ m, n = p * (2 * m + 3)) ∧
    ∀ m, ((Finset.Ioo (p * (2 * m + 1)) (p * (2 * m + 3))).filter Odd).card = p - 1) ∧
  ∀ n : ℕ, Odd n → 3 ≤ n → (n.Prime ↔ ¬ ∃ p, Odd p ∧ 3 ≤ p ∧ p < n ∧ p ∣ n)

/-- c36: the k-th odd number from 3 (namely 2k+1) measures in order the odd numbers (2k+1)·3, (2k+1)·5, …,
skipping 2k odd numbers between successive ones. -/
def c36 : Prop :=
  ∀ k m : ℕ, 1 ≤ k →
    ((Finset.Ioo ((2 * k + 1) * (2 * m + 1)) ((2 * k + 1) * (2 * m + 3))).filter Odd).card = 2 * k

/-- Repeated mutual subtraction of `a, b` ends at `r`. -/
inductive Anth : ℕ → ℕ → ℕ → Prop
  | eq (a : ℕ) : Anth a a a
  | left {a b r : ℕ} : a < b → Anth a (b - a) r → Anth a b r
  | right {a b r : ℕ} : b < a → Anth (a - b) b r → Anth a b r

/-- c37: for two odd numbers, mutual subtraction ends; if at the unit they are prime to each other, otherwise at
an odd number which is their common measure. -/
def c37 : Prop :=
  ∀ a b : ℕ, Odd a → Odd b → (∃ r, Anth a b r) ∧
    ∀ r, Anth a b r → (r = 1 → Nat.Coprime a b) ∧ (r ≠ 1 → ¬ Nat.Coprime a b ∧ Odd r ∧ r ∣ a ∧ r ∣ b)

/-- c38: one perfect number among the units (6), one among the tens (28), one among the hundreds (496), a fourth
among the thousands (8128). -/
def c38 : Prop :=
  (∀ n, (n.Perfect ∧ n < 10) ↔ n = 6) ∧ (∀ n, (n.Perfect ∧ 10 ≤ n ∧ n < 100) ↔ n = 28) ∧
  (∀ n, (n.Perfect ∧ 100 ≤ n ∧ n < 1000) ↔ n = 496) ∧ (∀ n, (n.Perfect ∧ 1000 ≤ n ∧ n < 10000) ↔ n = 8128)

/-- c39: perfect numbers end alternately in 6 and 8, and are all even. -/
def c39 : Prop :=
  (∀ k, Nat.nth Nat.Perfect k % 10 = if Even k then 6 else 8) ∧ ∀ n : ℕ, n.Perfect → Even n

/-- c40: summing the doubles from 1, whenever the sum is prime, multiplied by the last term added it gives a
perfect number; this omits no perfect number and yields no other. -/
def c40 : Prop :=
  ∀ n : ℕ, n.Perfect ↔ ∃ k, 1 ≤ k ∧ (∑ i ∈ Finset.range k, 2 ^ i).Prime ∧ n = (∑ i ∈ Finset.range k, 2 ^ i) * 2 ^ (k - 1)

/-- c41: any quantity compared with another is equal or unequal, and not both. -/
def c41 : Prop := ∀ a b : ℝ, 0 < a → 0 < b → (a = b ∨ a ≠ b) ∧ ¬ (a = b ∧ a ≠ b)

/-- The five kinds of the greater (`a`) to the less (`b`). -/
def Multiple (a b : ℕ) : Prop := b < a ∧ b ∣ a
def Superparticular (a b : ℕ) : Prop := b < a ∧ a < 2 * b ∧ (a - b) ∣ b
def Superpartient (a b : ℕ) : Prop := b < a ∧ a < 2 * b ∧ ¬ (a - b) ∣ b
def MultSuperparticular (a b : ℕ) : Prop := 2 * b < a ∧ ¬ b ∣ a ∧ (a % b) ∣ b
def MultSuperpartient (a b : ℕ) : Prop := 2 * b < a ∧ ¬ b ∣ a ∧ ¬ (a % b) ∣ b

/-- c42: the greater of two unequal numbers stands to the less in exactly one of the five kinds. -/
def c42 : Prop :=
  ∀ a b : ℕ, 0 < b → b < a →
    (Multiple a b ∨ Superparticular a b ∨ Superpartient a b ∨ MultSuperparticular a b ∨ MultSuperpartient a b) ∧
    ¬ (Multiple a b ∧ Superparticular a b) ∧ ¬ (Multiple a b ∧ Superpartient a b) ∧
    ¬ (Multiple a b ∧ MultSuperparticular a b) ∧ ¬ (Multiple a b ∧ MultSuperpartient a b) ∧
    ¬ (Superparticular a b ∧ Superpartient a b) ∧ ¬ (Superparticular a b ∧ MultSuperparticular a b) ∧
    ¬ (Superparticular a b ∧ MultSuperpartient a b) ∧ ¬ (Superpartient a b ∧ MultSuperparticular a b) ∧
    ¬ (Superpartient a b ∧ MultSuperpartient a b) ∧ ¬ (MultSuperparticular a b ∧ MultSuperpartient a b)

/-- c43: the doubles of the series are all the evens; triples every third (3 … 24) alternately odd and even;
quadruples every fourth (4 … 32), all even; quintuples every fifth, alternately odd and even like the triples. -/
def c43 : Prop :=
  (∀ m : ℕ, (∃ n, 1 ≤ n ∧ m = 2 * n) ↔ (0 < m ∧ Even m)) ∧
  (List.range 8).map (fun i => 3 * (i + 1)) = [3, 6, 9, 12, 15, 18, 21, 24] ∧
  (List.range 8).map (fun i => 4 * (i + 1)) = [4, 8, 12, 16, 20, 24, 28, 32] ∧
  ∀ n : ℕ, 1 ≤ n →
    3 * (n + 1) = 3 * n + 3 ∧ (Odd (3 * n) ↔ Odd n) ∧
    4 * (n + 1) = 4 * n + 4 ∧ Even (4 * n) ∧
    5 * (n + 1) = 5 * n + 5 ∧ (Odd (5 * n) ↔ Odd n)

/-- c44: among the evens all are double, every other one quadruple, one in three sextuple, one in four octuple,
and so on: `2k` is `2m`-fold of a number iff `m ∣ k`. -/
def c44 : Prop := ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ((∃ n, 1 ≤ n ∧ 2 * k = 2 * m * n) ↔ m ∣ k)

/-- c45: sesquialter pairs are exactly the triples from 3 against the evens from 2 in order; sesquitertian pairs
the quadruples from 4 against the triples from 3. -/
def c45 : Prop :=
  (∀ a b : ℕ, 0 < a → 0 < b → (2 * a = 3 * b ↔ ∃ k, 1 ≤ k ∧ a = 3 * k ∧ b = 2 * k)) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → (3 * a = 4 * b ↔ ∃ k, 1 ≤ k ∧ a = 4 * k ∧ b = 3 * k))

/-- c46: superparticular pairs with part `1/n` are exactly `k(n+1) : kn`; the roots are adjacent numbers, the k-th
terms leave `k − 1` numbers between; the naming part is the lesser term of the root. -/
def c46 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ a b : ℕ, 0 < b → (n * a = (n + 1) * b ↔ ∃ k, 1 ≤ k ∧ a = k * (n + 1) ∧ b = k * n)) ∧
    ∀ k, 1 ≤ k → (Finset.Ioo (k * n) (k * (n + 1))).card = k - 1

/-- c47: in the multiplication table `i·j`, row k is k times row 1 with differences (k−1)·1, (k−1)·2, …; row 3 to
row 2 is sesquialter and row 4 to row 3 sesquitertian, with differences 1, 2, 3, …. -/
def c47 : Prop :=
  ∀ k j : ℕ, 1 ≤ k → 1 ≤ j →
    k * j = k * (1 * j) ∧ k * j - 1 * j = (k - 1) * j ∧
    2 * (3 * j) = 3 * (2 * j) ∧ 3 * j - 2 * j = j ∧ 3 * (4 * j) = 4 * (3 * j) ∧ 4 * j - 3 * j = j

/-- c48: the corner numbers 1 and 100 and 10 and 10: the product of the former equals the square of the latter. -/
def c48 : Prop := 1 * 1 = 1 ∧ 10 * 10 = 100 ∧ 1 * 10 = 10 ∧ 10 * 1 = 10 ∧ 1 * 100 = 10 * 10

/-- c49: the diagonal numbers are squares, those beside heteromecic with sides differing by one; two consecutive
squares and twice the oblong between make a square, and two adjacent oblongs and twice the square between. -/
def c49 : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∃ m, n ^ 2 + (n + 1) ^ 2 + 2 * (n * (n + 1)) = m ^ 2) ∧
  (∀ n : ℕ, 2 ≤ n → ∃ m, (n - 1) * n + n * (n + 1) + 2 * n ^ 2 = m ^ 2)

/-- c50: superpartients cannot begin from two halves (whole + two halves is double); they begin from two thirds,
then two fifths, sevenths, ninths; two quarters are a half and two sixths a third. -/
def c50 : Prop :=
  (1 : ℚ) + 2 * (1 / 2) = 2 ∧ (2 : ℚ) / 4 = 1 / 2 ∧ (2 : ℚ) / 6 = 1 / 3 ∧
  ∀ m : ℕ, 1 ≤ m → ¬ ∃ n : ℕ, (2 : ℚ) / (2 * m + 1) = 1 / n

end OldestOpen.Listed.r3u39.Blind
