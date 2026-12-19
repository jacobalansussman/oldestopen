import Mathlib

/-!
# Unit r4u09, independent statements (Diophantus, Arithmetica II-VI; On Polygonal Numbers)

Conventions (not fixed by the rules):
* Diophantus computes with fractions throughout the Arithmetica, so its "numbers" are positive
  rationals (R2), and "a square" is the square of a rational (`IsSquare` over `ℚ`; a zero
  remainder in a degenerate case is not used to refute a rule, R8).
* "Two consecutive squares" (squares "ex ordine") are the squares of `m` and `m + 1`, as Diophantus
  uses them with an indeterminate `m` (V.3: `(x+3)^2`, `(x+4)^2`).
* In a ratio "of a square to a square", `u : v` with `u * t^2 = v * s^2` for positive `s, t`.
* A right triangle is three positive rationals `a, b, c` with `a^2 + b^2 = c^2`; its area is `a*b/2`.
* On Polygonal Numbers works with whole numbers; we use `ℤ` so that `(a - 4)^2` and `(d - 2)^2` make
  sense for small `a`, `d` (the square of the number "less by four", read as a signed difference).
  The polygonal number with `a` angles and side `n` is the usual figurate number
  `n + (a - 2) * n * (n - 1) / 2` (Diophantus' preface: 3 triangular, 4 square, 5 pentagonal, each
  of side 2). Sides start at 2 (the first polygonal after unity has side 2).
* An arithmetic progression "of any number of terms" has at least three terms (cf. R18), increasing,
  with positive terms; it is written `u 0 < u 1 < ... < u (k-1)`.
* Where Tannery's Latin rests on an editor's insertion (II.31 Ba, V.16 `<cuborum>`), the note says so.
-/

namespace OldestOpen.Listed.r4u09.Blind

/-- Polygonal number with `a` angles and side `n`. -/
def polygonal (a n : ℤ) : ℤ := n + (a - 2) * (n * (n - 1) / 2)

/-- II.6 diorism: the square of the difference must be less than the difference plus the given
excess (of the difference of the squares over the difference). Necessity only. -/
def c01 : Prop :=
  ∀ d e x y : ℚ, 0 < d → 0 < e → 0 < x → x < y → y - x = d →
    (y ^ 2 - x ^ 2) - (y - x) = e → d ^ 2 < d + e

/-- II.7 diorism: difference of squares = 3 × difference + 10 forces
(difference)^2 < 3 × difference + 10. -/
def c02 : Prop :=
  ∀ x y : ℚ, 0 < x → x < y → y ^ 2 - x ^ 2 = 3 * (y - x) + 10 →
    (y - x) ^ 2 < 3 * (y - x) + 10

/-- II.10: sides `x` and `x + k` with `k^2` less than (not exceeding nor equal to, as the
manuscripts have it) the given difference `D` give a positive solution. -/
def c03 : Prop :=
  ∀ D k : ℚ, 0 < D → 0 < k → k ^ 2 < D → ∃ x : ℚ, 0 < x ∧ (x + k) ^ 2 - x ^ 2 = D

/-- II.11 double equation: if the difference of the greater `U` and the lesser `V` is `p*q`,
equating the square of half the difference of `p, q` to the lesser is the same as equating the
square of half their sum to the greater. -/
def c04 : Prop :=
  ∀ U V p q : ℚ, 0 < p → 0 < q → V < U → U - V = p * q →
    (V = ((p - q) / 2) ^ 2 ↔ U = ((p + q) / 2) ^ 2)

/-- II.24: a root equals a root (equal squares have equal positive sides). -/
def c05 : Prop := ∀ a b : ℚ, 0 < a → 0 < b → a ^ 2 = b ^ 2 → a = b

/-- II.26: greater = 4 × smaller − 1 ⇒ product + smaller is a square. -/
def c06 : Prop := ∀ x y : ℚ, 0 < x → x < y → y = 4 * x - 1 → IsSquare (x * y + x)

/-- II.27: greater = 4 × smaller + 1 ⇒ product − smaller is a square. -/
def c07 : Prop := ∀ x y : ℚ, 0 < x → y = 4 * x + 1 → IsSquare (x * y - x)

/-- II.30: for any two numbers, sum of squares ± twice the product is a square. -/
def c08 : Prop :=
  ∀ a b : ℚ, 0 < a → 0 < b →
    IsSquare (a ^ 2 + b ^ 2 + 2 * (a * b)) ∧ IsSquare (a ^ 2 + b ^ 2 - 2 * (a * b))

/-- II.31: if one number is double the other, sum of squares ± twice the product is a square.
(Bachet's added "and twice the product is a square" is not in the manuscripts; omitted.) -/
def c09 : Prop :=
  ∀ a b : ℚ, 0 < b → a = 2 * b →
    IsSquare (a ^ 2 + b ^ 2 + 2 * (a * b)) ∧ IsSquare (a ^ 2 + b ^ 2 - 2 * (a * b))

/-- II.32: larger = 2 × smaller + 1 ⇒ smaller² + larger is a square. -/
def c10 : Prop := ∀ x y : ℚ, 0 < x → y = 2 * x + 1 → IsSquare (x ^ 2 + y)

/-- II.33: larger = 2 × smaller − 1 ⇒ smaller² − larger is a square. -/
def c11 : Prop := ∀ x y : ℚ, 0 < x → x < y → y = 2 * x - 1 → IsSquare (x ^ 2 - y)

/-- II.34: `N = d * q`; the square of half (greater − lesser of divisor and quotient), plus `N`,
is a square. -/
def c12 : Prop :=
  ∀ N d q : ℚ, 0 < N → 0 < d → 0 < q → N = d * q →
    IsSquare (((max d q - min d q) / 2) ^ 2 + N)

/-- III.10: the product of two squares is a square. -/
def c13 : Prop :=
  ∀ a b : ℚ, 0 < a → 0 < b → IsSquare a → IsSquare b → IsSquare (a * b)

/-- III.11: ((n + 1)/2)^2 − n is a square. -/
def c14 : Prop := ∀ n : ℚ, 0 < n → IsSquare (((n + 1) / 2) ^ 2 - n)

/-- III.12: two squares with difference 48 can be found in infinitely many ways
("easy" is not stated). -/
def c15 : Prop :=
  Set.Infinite {p : ℚ × ℚ | 0 < p.2 ∧ IsSquare p.1 ∧ IsSquare p.2 ∧ p.1 - p.2 = 48}

/-- III.15: for two consecutive squares, product + sum is a square. -/
def c16 : Prop :=
  ∀ m : ℚ, 0 < m → IsSquare (m ^ 2 * (m + 1) ^ 2 + (m ^ 2 + (m + 1) ^ 2))

/-- III.15 aliter: `y = 4x + 3` ⇒ `y + 1 : x + 1` is as a square to a square. -/
def c17 : Prop :=
  ∀ x y : ℚ, 0 < x → y = 4 * x + 3 →
    ∃ s t : ℚ, 0 < s ∧ 0 < t ∧ (y + 1) * t ^ 2 = (x + 1) * s ^ 2

/-- III.16: `y = 4x − 3` ⇒ `y − 1 : x − 1` is as a square to a square (the numbers diminished
by unity are numbers, so `x > 1`). -/
def c18 : Prop :=
  ∀ x y : ℚ, 1 < x → y = 4 * x - 3 →
    ∃ s t : ℚ, 0 < s ∧ 0 < t ∧ (y - 1) * t ^ 2 = (x - 1) * s ^ 2

/-- III.17: `y = 4x − 1` ⇒ product + smaller is a square. -/
def c19 : Prop := ∀ x y : ℚ, 0 < x → x < y → y = 4 * x - 1 → IsSquare (x * y + x)

/-- III.18: `a = 4b − 4` ⇒ product − greater (`a`) is a square. -/
def c20 : Prop := ∀ a b : ℚ, 0 < b → b < a → a = 4 * b - 4 → IsSquare (a * b - a)

/-- III.19: in every right triangle, hypotenuse² ± twice the product of the legs is a square. -/
def c21 : Prop :=
  ∀ a b c : ℚ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 →
    IsSquare (c ^ 2 + 2 * (a * b)) ∧ IsSquare (c ^ 2 - 2 * (a * b))

/-- III.19: 65 splits naturally (in whole numbers) into two squares in exactly two ways, 16 + 49
and 64 + 1; 65 = 13 × 5 and each of 13, 5 is a sum of two squares. -/
def c22 : Prop :=
  {p : ℕ × ℕ | 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 65} = {(1, 8), (4, 7)} ∧
    65 = 13 * 5 ∧ 13 = 2 ^ 2 + 3 ^ 2 ∧ 5 = 1 ^ 2 + 2 ^ 2

/-- IV.14: the sum of the three differences of three unequal numbers is twice the difference of
the greatest and least. -/
def c23 : Prop :=
  ∀ a b c : ℚ, 0 < c → c < b → b < a → (a - b) + (b - c) + (a - c) = 2 * (a - c)

/-- IV.19: `x, x + 2, 4x + 4` solve "product of any two plus 1 is a square" for every `x`. -/
def c24 : Prop :=
  ∀ x : ℚ, 0 < x →
    IsSquare (x * (x + 2) + 1) ∧ IsSquare (x * (4 * x + 4) + 1) ∧
      IsSquare ((x + 2) * (4 * x + 4) + 1)

/-- IV.19: four times the product of two numbers plus the square of their difference is a square. -/
def c25 : Prop := ∀ a b : ℚ, 0 < a → 0 < b → IsSquare (4 * (a * b) + (a - b) ^ 2)

/-- IV.21: three numbers in proportion: product of extremes = square of the mean. -/
def c26 : Prop :=
  ∀ a b c : ℚ, 0 < a → 0 < b → 0 < c → a / b = b / c → a * c = b ^ 2

/-- IV.28 aliter: a square split into its root and the remainder gives two numbers whose product
plus sum is a cube (the remainder is a number, so the root exceeds 1). -/
def c27 : Prop :=
  ∀ x : ℚ, 1 < x → ∃ r : ℚ, x * (x ^ 2 - x) + (x + (x ^ 2 - x)) = r ^ 3

/-- IV.29: square + its root + 1/4 is a square whose root minus 1/2 is the first root. -/
def c28 : Prop :=
  ∀ s : ℚ, 0 < s → ∃ r : ℚ, 0 < r ∧ r ^ 2 = s ^ 2 + s + 1 / 4 ∧ r - 1 / 2 = s

/-- IV.31: `3x + 18 = 5x^2` is not rational; 5 is a square plus unity; and in general
`a x^2 = b x + c` has a (positive) rational root only if `a*c + (b/2)^2` is a square. -/
def c29 : Prop :=
  (¬ ∃ x : ℚ, 3 * x + 18 = 5 * x ^ 2) ∧ (5 : ℚ) = 2 ^ 2 + 1 ∧
    ∀ a b c : ℚ, 0 < a → 0 < b → 0 < c →
      (∃ x : ℚ, 0 < x ∧ a * x ^ 2 = b * x + c) → IsSquare (a * c + (b / 2) ^ 2)

/-- IV.38: every triangular number taken 8 times, plus 1, is a square. -/
def c30 : Prop := ∀ n : ℕ, 1 ≤ n → IsSquare (8 * (n * (n + 1) / 2) + 1)

/-- V.3, quoted porism, literally: if two numbers each, and their product, plus the same given
number make squares, they arise from two consecutive squares (each is a consecutive square less
the given number). Stated as the text has it. -/
def c31 : Prop :=
  ∀ a x y : ℚ, 0 < a → 0 < x → 0 < y →
    IsSquare (x + a) → IsSquare (y + a) → IsSquare (x * y + a) →
      ∃ m : ℚ, 0 < m ∧
        ((x + a = m ^ 2 ∧ y + a = (m + 1) ^ 2) ∨ (y + a = m ^ 2 ∧ x + a = (m + 1) ^ 2))

/-- V.5, quoted porism: with two consecutive squares `A, B`, `C = 2(A + B) + 2` is the greatest
of three numbers such that the product of any two plus their sum, or plus the remaining one,
is a square. -/
def c32 : Prop :=
  ∀ m : ℚ, 0 < m →
    let A := m ^ 2
    let B := (m + 1) ^ 2
    let C := 2 * (A + B) + 2
    A < C ∧ B < C ∧
      IsSquare (A * B + (A + B)) ∧ IsSquare (A * B + C) ∧
      IsSquare (A * C + (A + C)) ∧ IsSquare (A * C + B) ∧
      IsSquare (B * C + (B + C)) ∧ IsSquare (B * C + A)

/-- V.7: hypotenuse² ± four times the area of a right triangle is a square. -/
def c33 : Prop :=
  ∀ a b c : ℚ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 →
    IsSquare (c ^ 2 + 4 * (a * b / 2)) ∧ IsSquare (c ^ 2 - 4 * (a * b / 2))

/-- V.11 diorism (as written): to divide unity into three numbers each of which plus the given
number is a square, the given number must be neither 2 nor 2 increased by eights. -/
def c34 : Prop :=
  ∀ a : ℕ, 0 < a →
    (∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1 ∧
        IsSquare (x + a) ∧ IsSquare (y + a) ∧ IsSquare (z + a)) →
      ¬ ∃ k : ℕ, a = 2 + 8 * k

/-- V.16, quoted porism: the difference of any two cubes is a sum of two cubes
(reading with the editor's supplement `<cuborum>`). -/
def c35 : Prop :=
  ∀ a b : ℚ, 0 < b → b < a → ∃ c e : ℚ, 0 < c ∧ 0 < e ∧ a ^ 3 - b ^ 3 = c ^ 3 + e ^ 3

/-- V.21: from any right triangle, (leg/other leg)^2 is a square which plus 1 is a square. -/
def c36 : Prop :=
  ∀ a b c : ℚ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 →
    IsSquare (a ^ 2 / b ^ 2) ∧ IsSquare (a ^ 2 / b ^ 2 + 1)

/-- VI.12 first lemma: if the greater is twice the smaller, twice their product is a square and
exceeds the difference of their squares by a square. -/
def c37 : Prop :=
  ∀ m n : ℚ, 0 < n → m = 2 * n →
    IsSquare (2 * (m * n)) ∧ m ^ 2 - n ^ 2 < 2 * (m * n) ∧
      IsSquare (2 * (m * n) - (m ^ 2 - n ^ 2))

/-- VI.12 second lemma: given two numbers whose sum is a square, infinitely many squares can be
found each of which times the one plus the other is a square. -/
def c38 : Prop :=
  ∀ p q : ℚ, 0 < p → 0 < q → IsSquare (p + q) →
    Set.Infinite {s : ℚ | 0 < s ∧ IsSquare s ∧ IsSquare (s * p + q)}

/-- VI.14: `15 z^2 − 36 = □` is impossible, and 15 is not a sum of two squares. -/
def c39 : Prop :=
  (¬ ∃ z y : ℚ, 0 < z ∧ 15 * z ^ 2 - 36 = y ^ 2) ∧ ¬ ∃ u v : ℚ, 15 = u ^ 2 + v ^ 2

/-- VI.19: the right triangle formed from the odd number `2x + 1`. -/
def c40 : Prop :=
  ∀ x : ℚ, 0 < x →
    (2 * x + 1) ^ 2 + (2 * x ^ 2 + 2 * x) ^ 2 = (2 * x ^ 2 + 2 * x + 1) ^ 2

/-- VI.22: a right triangle with perimeter `p` and area `A` exists only if
`((p^2 + 4A)/2)^2 − 8 p^2 A` is a square. -/
def c41 : Prop :=
  ∀ p A : ℚ, 0 < p → 0 < A →
    (∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧
        a + b + c = p ∧ a * b / 2 = A) →
      IsSquare (((p ^ 2 + 4 * A) / 2) ^ 2 - 8 * (p ^ 2 * A))

/-- Polygonal Numbers, preface (numbers fixed by the author's proof, R17): every polygonal number
times 8(a − 2), plus (a − 4)^2, is a square. The announced methods are not stated. -/
def c42 : Prop :=
  ∀ a n : ℤ, 3 ≤ a → 2 ≤ n → IsSquare (8 * (a - 2) * polygonal a n + (a - 4) ^ 2)

/-- Prop. 1: three numbers in arithmetic progression: 8 · greatest · middle + least² =
(greatest + 2 · middle)². -/
def c43 : Prop :=
  ∀ a b c : ℤ, 0 < c → c < b → b < a → a - b = b - c →
    8 * a * b + c ^ 2 = (a + 2 * b) ^ 2

/-- Prop. 2: greatest − least = common difference × (number of terms − 1). -/
def c44 : Prop :=
  ∀ (k : ℕ) (u : ℕ → ℤ) (d : ℤ), 3 ≤ k → 0 < d → 0 < u 0 →
    (∀ i, i + 1 < k → u (i + 1) - u i = d) → u (k - 1) - u 0 = ((k : ℤ) - 1) * d

/-- Prop. 3: (greatest + least) × number of terms = 2 × sum. -/
def c45 : Prop :=
  ∀ (k : ℕ) (u : ℕ → ℤ) (d : ℤ), 3 ≤ k → 0 < d → 0 < u 0 →
    (∀ i, i + 1 < k → u (i + 1) - u i = d) →
      (u 0 + u (k - 1)) * k = 2 * ∑ i ∈ Finset.range k, u i

/-- Prop. 4: numbers from unity with difference `d`, `m` terms counting unity, sum `S`:
`8 d S + (d − 2)^2` is a square whose root less 2 is `d` times a number which plus 1 is `2m`. -/
def c46 : Prop :=
  ∀ (d : ℤ) (m : ℕ), 1 ≤ d → 2 ≤ m →
    ∃ R : ℤ, 0 < R ∧
      8 * d * (∑ i ∈ Finset.range m, (1 + (i : ℤ) * d)) + (d - 2) ^ 2 = R ^ 2 ∧
      R - 2 = d * (2 * (m : ℤ) - 1)

/-- Lemma deferred in Prop. 4: if `C = A * B` then `A^2 * B^2 = C^2`. -/
def c47 : Prop := ∀ A B C : ℤ, 0 < A → 0 < B → C = A * B → A ^ 2 * B ^ 2 = C ^ 2

/-- Prop. 5: the sum of numbers from unity in difference `d` is polygonal with `d + 2` angles and
side the number of terms counting unity. -/
def c48 : Prop :=
  ∀ (d : ℤ) (m : ℕ), 1 ≤ d → 2 ≤ m →
    ∑ i ∈ Finset.range m, (1 + (i : ℤ) * d) = polygonal (d + 2) m

/-- Hypsicles' definition, thereby proved: difference 1 gives triangles, 2 squares, 3 pentagons;
angles = difference + 2, side = number of terms counting unity. -/
def c49 : Prop :=
  (∀ (d : ℤ) (m : ℕ), 1 ≤ d → 2 ≤ m →
      ∑ i ∈ Finset.range m, (1 + (i : ℤ) * d) = polygonal (d + 2) m) ∧
    ∀ m : ℕ, 2 ≤ m →
      ∑ i ∈ Finset.range m, (1 + (i : ℤ)) = polygonal 3 m ∧
      ∑ i ∈ Finset.range m, (1 + (i : ℤ) * 2) = polygonal 4 m ∧
      ∑ i ∈ Finset.range m, (1 + (i : ℤ) * 3) = polygonal 5 m

/-- Difference 1: the sums are triangular, their sides are the greatest terms, and greatest term ×
(greatest + 1) is twice the triangle. -/
def c50 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ∑ i ∈ Finset.range m, (1 + (i : ℤ)) = polygonal 3 m ∧
      1 + ((m : ℤ) - 1) = m ∧ (m : ℤ) * (m + 1) = 2 * polygonal 3 m

end OldestOpen.Listed.r4u09.Blind
