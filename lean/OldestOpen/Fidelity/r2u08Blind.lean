import Mathlib

/-!
Blind statements for unit r2u08 (Euclid, Elements VIII.20 - X.3, Heiberg).

Conventions:
* "Number" (ἀριθμός) is a positive natural number (R2). Where admitting the unit as a
  number would refute the classical theorem on a technicality (R8, and VII def. 2:
  a number is a multitude of units), the given numbers are taken ≥ 2:
  IX.16-IX.19 (c25-c28), and in the definitions of even-times-even / even-times-odd
  (VII defs. 8-9) the measuring number and the "according to" number are numbers
  (≥ 2, so an odd one is ≥ 3); in IX.33 the "odd half" is accordingly an odd number ≥ 3.
* Plane / solid numbers have positive sides; similar = sides proportional (VII def. 21).
* A ratio of numbers a:b = c:d is a * d = b * c.
* "Continued proportion" a_0, ..., a_n: a_i * a_(i+2) = a_(i+1)^2; "from the unit": a_0 = 1,
  and the numbers of the proportion are a_1, ..., a_n ("third from the unit" = a_2).
* Magnitudes (Book X) are positive reals; commensurable = having a common measure
  (X def. 1); "in square" = the squares are commensurable.
-/

namespace OldestOpen.Listed.r2u08.Blind

/-- n is a square number. -/
def IsSq (n : ℕ) : Prop := ∃ m, 0 < m ∧ n = m * m
/-- n is a cube number. -/
def IsCube (n : ℕ) : Prop := ∃ m, 0 < m ∧ n = m * m * m

/-- similar plane numbers (VII defs. 16, 21). -/
def SimPlane (n m : ℕ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a * b ∧ m = c * d ∧ a * d = b * c

/-- similar solid numbers (VII defs. 17, 21). -/
def SimSolid (n m : ℕ) : Prop :=
  ∃ a b c d e f : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    n = a * b * c ∧ m = d * e * f ∧ a * e = b * d ∧ b * f = c * e

/-- a_0, ..., a_n are positive and in continued proportion. -/
def ContProp (a : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ i ≤ n, 0 < a i) ∧ ∀ i, i + 2 ≤ n → a i * a (i + 2) = a (i + 1) * a (i + 1)

/-- continued proportion from the unit. -/
def FromUnit (a : ℕ → ℕ) (n : ℕ) : Prop := ContProp a n ∧ a 0 = 1

/-- even-times-even (VII def. 8): measured by an even number according to an even number. -/
def EvenTimesEven (n : ℕ) : Prop := ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ Even a ∧ Even b ∧ n = a * b
/-- even-times-odd (VII def. 9): measured by an even number according to an odd number. -/
def EvenTimesOdd (n : ℕ) : Prop := ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ Even a ∧ Odd b ∧ n = a * b

/-- VIII.20 -/
def c01 : Prop := ∀ A B : ℕ, 0 < A → 0 < B →
  (∃ c, 0 < c ∧ A * B = c * c) → SimPlane A B

/-- VIII.21 -/
def c02 : Prop := ∀ A B : ℕ, 0 < A → 0 < B →
  (∃ c d, 0 < c ∧ 0 < d ∧ A * d = c * c ∧ c * B = d * d) → SimSolid A B

/-- VIII.22 -/
def c03 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a * c = b * b → IsSq a → IsSq c

/-- VIII.23 -/
def c04 : Prop := ∀ a : ℕ → ℕ, ContProp a 3 → IsCube (a 0) → IsCube (a 3)

/-- VIII.24 -/
def c05 : Prop := ∀ A B p q : ℕ, 0 < A → 0 < B → IsSq p → IsSq q →
  A * q = B * p → IsSq A → IsSq B

/-- VIII.25 -/
def c06 : Prop := ∀ A B p q : ℕ, 0 < A → 0 < B → IsCube p → IsCube q →
  A * q = B * p → IsCube A → IsCube B

/-- VIII.26 -/
def c07 : Prop := ∀ A B : ℕ, SimPlane A B → ∃ p q, IsSq p ∧ IsSq q ∧ A * q = B * p

/-- VIII.27 -/
def c08 : Prop := ∀ A B : ℕ, SimSolid A B → ∃ p q, IsCube p ∧ IsCube q ∧ A * q = B * p

/-- IX.1 -/
def c09 : Prop := ∀ A B : ℕ, SimPlane A B → IsSq (A * B)

/-- IX.2 -/
def c10 : Prop := ∀ A B : ℕ, 0 < A → 0 < B → IsSq (A * B) → SimPlane A B

/-- IX.3 -/
def c11 : Prop := ∀ A : ℕ, IsCube A → IsCube (A * A)

/-- IX.4 -/
def c12 : Prop := ∀ A B : ℕ, IsCube A → IsCube B → IsCube (A * B)

/-- IX.5 -/
def c13 : Prop := ∀ A B : ℕ, 0 < B → IsCube A → IsCube (A * B) → IsCube B

/-- IX.6 -/
def c14 : Prop := ∀ A : ℕ, 0 < A → IsCube (A * A) → IsCube A

/-- IX.7 (composite: measured by some number other than itself and the unit, VII def. 13;
solid: product of three numbers, VII def. 17). -/
def c15 : Prop := ∀ A B : ℕ, 0 < B → (∃ d, 1 < d ∧ d < A ∧ d ∣ A) →
  ∃ x y z, 0 < x ∧ 0 < y ∧ 0 < z ∧ A * B = x * y * z

/-- IX.8 -/
def c16 : Prop := ∀ (a : ℕ → ℕ) (n : ℕ), FromUnit a n → ∀ i, 1 ≤ i → i ≤ n →
  (2 ∣ i → IsSq (a i)) ∧ (3 ∣ i → IsCube (a i)) ∧ (6 ∣ i → IsSq (a i) ∧ IsCube (a i))

/-- IX.9 -/
def c17 : Prop := ∀ (a : ℕ → ℕ) (n : ℕ), 1 ≤ n → FromUnit a n →
  (IsSq (a 1) → ∀ i, 1 ≤ i → i ≤ n → IsSq (a i)) ∧
  (IsCube (a 1) → ∀ i, 1 ≤ i → i ≤ n → IsCube (a i))

/-- IX.10 -/
def c18 : Prop := ∀ (a : ℕ → ℕ) (n : ℕ), 1 ≤ n → FromUnit a n →
  (¬ IsSq (a 1) → ∀ i, 1 ≤ i → i ≤ n → IsSq (a i) → 2 ∣ i) ∧
  (¬ IsCube (a 1) → ∀ i, 1 ≤ i → i ≤ n → IsCube (a i) → 3 ∣ i)

/-- IX.11 -/
def c19 : Prop := ∀ (a : ℕ → ℕ) (n : ℕ), FromUnit a n → ∀ i j, 1 ≤ i → i < j → j ≤ n →
  ∃ k, 1 ≤ k ∧ k ≤ n ∧ a j = a i * a k

/-- IX.11 porism: the quotient is the term as far back from the measured as the measurer
is from the unit. -/
def c20 : Prop := ∀ (a : ℕ → ℕ) (n : ℕ), FromUnit a n → ∀ i j, 1 ≤ i → i < j → j ≤ n →
  a j = a i * a (j - i)

/-- IX.12 -/
def c21 : Prop := ∀ (a : ℕ → ℕ) (n : ℕ), 1 ≤ n → FromUnit a n →
  ∀ p, p.Prime → p ∣ a n → p ∣ a 1

/-- IX.13 (the unit a_0 is included among the terms). -/
def c22 : Prop := ∀ (a : ℕ → ℕ) (n : ℕ), 1 ≤ n → FromUnit a n → (a 1).Prime →
  ∀ d, d ∣ a n → ∃ i, i ≤ n ∧ d = a i

/-- IX.14 -/
def c23 : Prop := ∀ (P : Finset ℕ) (A : ℕ), (∀ p ∈ P, p.Prime) →
  IsLeast {m : ℕ | 0 < m ∧ ∀ p ∈ P, p ∣ m} A →
  ∀ q, q.Prime → q ∣ A → q ∈ P

/-- IX.15 -/
def c24 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a * c = b * b →
  (∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x * b = y * a → y * c = z * b → a ≤ x) →
  Nat.Coprime (a + b) c ∧ Nat.Coprime (a + c) b ∧ Nat.Coprime (b + c) a

/-- IX.16 (numbers ≥ 2, see header). -/
def c25 : Prop := ∀ A B : ℕ, 2 ≤ A → 2 ≤ B → Nat.Coprime A B →
  ¬ ∃ D, 0 < D ∧ A * D = B * B

/-- IX.17 (numbers ≥ 2, see header). -/
def c26 : Prop := ∀ (a : ℕ → ℕ) (n : ℕ), 1 ≤ n → ContProp a n → (∀ i ≤ n, 2 ≤ a i) →
  Nat.Coprime (a 0) (a n) → ¬ ∃ D, 0 < D ∧ a 0 * D = a 1 * a n

/-- IX.18: a third proportional is impossible when A, B are prime to one another;
otherwise it is possible exactly when A measures the square of B. -/
def c27 : Prop := ∀ A B : ℕ, 2 ≤ A → 2 ≤ B →
  (Nat.Coprime A B → ¬ ∃ D, 0 < D ∧ A * D = B * B) ∧
  (¬ Nat.Coprime A B → (A ∣ B * B → ∃ D, 0 < D ∧ A * D = B * B) ∧
    (¬ A ∣ B * B → ¬ ∃ D, 0 < D ∧ A * D = B * B))

/-- IX.19, all four cases as the text argues them (R7: the case "not in continued
proportion, extremes prime" is asserted impossible as in the text). -/
def c28 : Prop := ∀ A B C : ℕ, 2 ≤ A → 2 ≤ B → 2 ≤ C →
  (A * C = B * B → Nat.Coprime A C → ¬ ∃ E, 0 < E ∧ A * E = B * C) ∧
  (A * C ≠ B * B → Nat.Coprime A C → ¬ ∃ E, 0 < E ∧ A * E = B * C) ∧
  (A * C = B * B → ¬ Nat.Coprime A C → (A ∣ B * C ↔ ∃ E, 0 < E ∧ A * E = B * C)) ∧
  (A * C ≠ B * B → ¬ Nat.Coprime A C → (A ∣ B * C ↔ ∃ E, 0 < E ∧ A * E = B * C))

/-- IX.20 -/
def c29 : Prop := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∃ p, p.Prime ∧ p ∉ S

/-- IX.21 -/
def c30 : Prop := ∀ (n : ℕ) (f : Fin n → ℕ), (∀ i, 0 < f i ∧ Even (f i)) → Even (∑ i, f i)

/-- IX.22 -/
def c31 : Prop := ∀ (n : ℕ) (f : Fin n → ℕ), (∀ i, Odd (f i)) → Even n → Even (∑ i, f i)

/-- IX.23 -/
def c32 : Prop := ∀ (n : ℕ) (f : Fin n → ℕ), (∀ i, Odd (f i)) → Odd n → Odd (∑ i, f i)

/-- IX.24 -/
def c33 : Prop := ∀ a b : ℕ, 0 < b → b < a → Even a → Even b → Even (a - b)
/-- IX.25 -/
def c34 : Prop := ∀ a b : ℕ, 0 < b → b < a → Even a → Odd b → Odd (a - b)
/-- IX.26 -/
def c35 : Prop := ∀ a b : ℕ, 0 < b → b < a → Odd a → Odd b → Even (a - b)
/-- IX.27 -/
def c36 : Prop := ∀ a b : ℕ, 0 < b → b < a → Odd a → Even b → Odd (a - b)
/-- IX.28 -/
def c37 : Prop := ∀ a b : ℕ, 0 < b → Odd a → Even b → Even (a * b)
/-- IX.29 -/
def c38 : Prop := ∀ a b : ℕ, Odd a → Odd b → Odd (a * b)
/-- IX.30 -/
def c39 : Prop := ∀ a b : ℕ, 0 < b → Odd a → Even b → a ∣ b → a ∣ b / 2
/-- IX.31 -/
def c40 : Prop := ∀ a b : ℕ, 0 < b → Odd a → Nat.Coprime a b → Nat.Coprime a (2 * b)

/-- IX.32: the numbers doubled from the dyad (4, 8, 16, ...) are even-times-even only. -/
def c41 : Prop := ∀ k : ℕ, 2 ≤ k → EvenTimesEven (2 ^ k) ∧ ¬ EvenTimesOdd (2 ^ k)

/-- IX.33 (the half is an odd number, ≥ 3; see header). -/
def c42 : Prop := ∀ h : ℕ, 3 ≤ h → Odd h → EvenTimesOdd (2 * h) ∧ ¬ EvenTimesEven (2 * h)

/-- IX.34 (R8: the number is even, as "its half" presupposes; the dyad itself counts among
the numbers doubled from the dyad). -/
def c43 : Prop := ∀ n : ℕ, 0 < n → Even n → (∀ k, 1 ≤ k → n ≠ 2 ^ k) → ¬ Odd (n / 2) →
  EvenTimesEven n ∧ EvenTimesOdd n

/-- IX.35 -/
def c44 : Prop := ∀ (a : ℕ → ℕ) (n : ℕ), 1 ≤ n → ContProp a n → a 0 < a 1 →
  (a 1 - a 0) * (∑ i ∈ Finset.range n, a i) = (a n - a 0) * a 0

/-- IX.36 (R8: the sum includes the unit, 1 + 2 + ... + 2^k). -/
def c45 : Prop := ∀ k : ℕ, (∑ i ∈ Finset.range (k + 1), 2 ^ i).Prime →
  Nat.Perfect ((∑ i ∈ Finset.range (k + 1), 2 ^ i) * 2 ^ k)

/-- Commensurable magnitudes (X def. 1): measured by a common measure. -/
def Comm (x y : ℝ) : Prop := ∃ m : ℝ, 0 < m ∧ ∃ p q : ℕ, x = p * m ∧ y = q * m

/-- X def. 3 (statement after the definitions): for a given line, infinitely many lines are
commensurable with it in length, infinitely many in square only (incommensurable in length
only), and infinitely many incommensurable also in square. -/
def c46 : Prop := ∀ l : ℝ, 0 < l →
  {x : ℝ | 0 < x ∧ Comm x l}.Infinite ∧
  {x : ℝ | 0 < x ∧ ¬ Comm x l ∧ Comm (x ^ 2) (l ^ 2)}.Infinite ∧
  {x : ℝ | 0 < x ∧ ¬ Comm (x ^ 2) (l ^ 2)}.Infinite

/-- X.1: from the greater more than half is taken away (the remainder staying a magnitude),
and so on; some remainder is less than the lesser. -/
def c47 : Prop := ∀ (a b : ℝ) (r : ℕ → ℝ), 0 < b → b < a → r 0 = a →
  (∀ n, 0 < r (n + 1) ∧ r (n + 1) < r n / 2) → ∃ n, r n < b

/-- X.1, addendum: the same when halves are taken away. -/
def c48 : Prop := ∀ (a b : ℝ) (r : ℕ → ℝ), 0 < b → b < a → r 0 = a →
  (∀ n, r (n + 1) = r n / 2) → ∃ n, r n < b

/-- X.2: anthyphairesis x_0 = a, x_1 = b, x_(n+2) = remainder of x_n after taking away
x_(n+1) as often as possible; if no remainder ever measures the one before it, a and b are
incommensurable. -/
def c49 : Prop := ∀ (a b : ℝ) (x : ℕ → ℝ), 0 < b → b < a → x 0 = a → x 1 = b →
  (∀ n, x (n + 2) = x n - ⌊x n / x (n + 1)⌋ * x (n + 1)) →
  (∀ n, 0 < x (n + 2) ∧ ¬ ∃ k : ℕ, x (n + 1) = k * x (n + 2)) →
  ¬ Comm a b

/-- X.3: two commensurable magnitudes have a greatest common measure. -/
def c50 : Prop := ∀ a b : ℝ, 0 < a → 0 < b → Comm a b →
  ∃ m, IsGreatest {m : ℝ | 0 < m ∧ ∃ p q : ℕ, a = p * m ∧ b = q * m} m

end OldestOpen.Listed.r2u08.Blind
