import Mathlib

/-!
Blind statements for unit r2u07 (Euclid, Elements VII.10 - VIII.19).

Conventions:
* "Numbers" are positive naturals (R2). Exception: c23 (VII.32) uses `2 ≤ n`, Euclid's own
  definition of number (VII def. 2, a multitude of units); for the unit the claim would fail
  on a technicality (R8, R12).
* "x measures y" is `x ∣ y`; "x measures y k times" is `y = k * x`.
* Equality of ratios of numbers is equality of the rational quotients (VII def. 20).
* "a is part of b" (VII def. 3): `a < b ∧ a ∣ b`; "parts" (def. 4): `a < b ∧ ¬ a ∣ b`;
  "the same parts/part" means the same ratio.
* Prime = `Nat.Prime`; prime to one another = `Nat.Coprime`; composite = `1 < n ∧ ¬ n.Prime`.
* Numbers in continued proportion: `f : Fin (n+1) → ℕ` with all consecutive ratios equal;
  extremes are `f 0` and `f (Fin.last n)`.
* "Least of those having the same ratio": no positive tuple in the same ratios has a smaller
  term in any place.
* "Find" (a problem in numbers) is stated as existence.
* Compound ratio = product of the ratios; duplicate/triplicate ratio = square/cube.
* VIII.6 "no one measures any other" is read as: no earlier term measures a later one (R8; for a
  decreasing progression a later term may measure an earlier, e.g. 8, 4, 2).
* "There is one mean"/"two means fall" are stated as existence.
-/

namespace OldestOpen.Listed.r2u07.Blind

def Pos {n : ℕ} (f : Fin n → ℕ) : Prop := ∀ i, 0 < f i

def SameRatios {n : ℕ} (f g : Fin n → ℕ) : Prop :=
  ∀ i j, ((f i : ℕ) : ℚ) / f j = ((g i : ℕ) : ℚ) / g j

def LeastInRatio {n : ℕ} (f : Fin n → ℕ) : Prop :=
  Pos f ∧ ∀ g : Fin n → ℕ, Pos g → SameRatios f g → ∀ i, f i ≤ g i

def ContProp {n : ℕ} (f : Fin (n+1) → ℕ) : Prop :=
  ∀ i j : Fin n, ((f i.castSucc : ℕ) : ℚ) / f i.succ = ((f j.castSucc : ℕ) : ℚ) / f j.succ

def IsPart (a b : ℕ) : Prop := a < b ∧ a ∣ b
def IsParts (a b : ℕ) : Prop := a < b ∧ ¬ a ∣ b

def IsLCM (a b m : ℕ) : Prop :=
  0 < m ∧ a ∣ m ∧ b ∣ m ∧ ∀ k, 0 < k → a ∣ k → b ∣ k → m ≤ k

/-- VII.10 (the first assumed less than the third, as "whatever parts or part the first is of
the third" presupposes). -/
def c01 : Prop := ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
  IsParts a b → IsParts c d → (a : ℚ) / b = (c : ℚ) / d → a < c →
  ((IsPart a c ∧ IsPart b d) ∨ (IsParts a c ∧ IsParts b d)) ∧ (a : ℚ) / c = (b : ℚ) / d

/-- VII.11 -/
def c02 : Prop := ∀ a b c d : ℕ, 0 < c → 0 < d → c < a → d < b →
  (a : ℚ) / b = (c : ℚ) / d → ((a - c : ℕ) : ℚ) / (b - d : ℕ) = (a : ℚ) / b

/-- VII.12 -/
def c03 : Prop := ∀ (n : ℕ) (a b : Fin n → ℕ), Pos a → Pos b →
  (∀ i j, ((a i : ℕ) : ℚ) / b i = ((a j : ℕ) : ℚ) / b j) →
  ∀ i, ((a i : ℕ) : ℚ) / b i = ((∑ k, a k : ℕ) : ℚ) / (∑ k, b k : ℕ)

/-- VII.13 -/
def c04 : Prop := ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
  (a : ℚ) / b = (c : ℚ) / d → (a : ℚ) / c = (b : ℚ) / d

/-- VII.14 -/
def c05 : Prop := ∀ (n : ℕ) (a b : Fin (n+1) → ℕ), Pos a → Pos b →
  (∀ i : Fin n, ((a i.castSucc : ℕ) : ℚ) / a i.succ = ((b i.castSucc : ℕ) : ℚ) / b i.succ) →
  ((a 0 : ℕ) : ℚ) / a (Fin.last n) = ((b 0 : ℕ) : ℚ) / b (Fin.last n)

/-- VII.15 -/
def c06 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
  (∃ k, a = k * 1 ∧ c = k * b) → ∃ m, b = m * 1 ∧ c = m * a

/-- VII.16 -/
def c07 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → a * b = b * a

/-- VII.17 -/
def c08 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
  ((a * b : ℕ) : ℚ) / (a * c : ℕ) = (b : ℚ) / c

/-- VII.18 -/
def c09 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
  ((b * a : ℕ) : ℚ) / (c * a : ℕ) = (b : ℚ) / c

/-- VII.19 (both directions stated). -/
def c10 : Prop := ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
  ((a : ℚ) / b = (c : ℚ) / d → a * d = b * c) ∧ (a * d = b * c → (a : ℚ) / b = (c : ℚ) / d)

/-- VII.20: the least measure the others the same number of times, antecedent the antecedent
(the greater the greater, the less the less). -/
def c11 : Prop := ∀ a b : ℕ, LeastInRatio ![a, b] → ∀ c d : ℕ, 0 < c → 0 < d →
  (a : ℚ) / b = (c : ℚ) / d → ∃ k, c = k * a ∧ d = k * b

/-- VII.21 -/
def c12 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → LeastInRatio ![a, b]

/-- VII.22 -/
def c13 : Prop := ∀ a b : ℕ, LeastInRatio ![a, b] → Nat.Coprime a b

/-- VII.23 -/
def c14 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
  Nat.Coprime a b → c ∣ a → Nat.Coprime c b

/-- VII.24 -/
def c15 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
  Nat.Coprime a c → Nat.Coprime b c → Nat.Coprime (a * b) c

/-- VII.25 -/
def c16 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → Nat.Coprime (a * a) b

/-- VII.26 -/
def c17 : Prop := ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
  Nat.Coprime a c → Nat.Coprime a d → Nat.Coprime b c → Nat.Coprime b d →
  Nat.Coprime (a * b) (c * d)

/-- VII.27 -/
def c18 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
  Nat.Coprime (a * a) (b * b) ∧ Nat.Coprime (a * (a * a)) (b * (b * b)) ∧
  ∀ k, 1 ≤ k → Nat.Coprime (a ^ k) (b ^ k)

/-- VII.28 -/
def c19 : Prop := ∀ a b : ℕ, 0 < a → 0 < b →
  (Nat.Coprime a b → Nat.Coprime (a + b) a ∧ Nat.Coprime (a + b) b) ∧
  ((Nat.Coprime (a + b) a ∨ Nat.Coprime (a + b) b) → Nat.Coprime a b)

/-- VII.29 -/
def c20 : Prop := ∀ p a : ℕ, 0 < a → p.Prime → ¬ p ∣ a → Nat.Coprime p a

/-- VII.30 -/
def c21 : Prop := ∀ a b p : ℕ, 0 < a → 0 < b → p.Prime → p ∣ a * b → p ∣ a ∨ p ∣ b

/-- VII.31 -/
def c22 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → ∃ p, p.Prime ∧ p ∣ n

/-- VII.32 (number = at least two, VII def. 2). -/
def c23 : Prop := ∀ n : ℕ, 2 ≤ n → n.Prime ∨ ∃ p, p.Prime ∧ p ∣ n

/-- VII.33 -/
def c24 : Prop := ∀ (n : ℕ) (f : Fin n → ℕ), Pos f → ∃ g, SameRatios f g ∧ LeastInRatio g

/-- VII.34 -/
def c25 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → ∃ m, IsLCM a b m

/-- VII.35 -/
def c26 : Prop := ∀ a b m k : ℕ, 0 < a → 0 < b → 0 < k →
  a ∣ k → b ∣ k → IsLCM a b m → m ∣ k

/-- VII.36 -/
def c27 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ∃ m, 0 < m ∧ a ∣ m ∧ b ∣ m ∧ c ∣ m ∧
  ∀ k, 0 < k → a ∣ k → b ∣ k → c ∣ k → m ≤ k

/-- VII.37: the part named by `b` is a number `c` with `a = b * c`. -/
def c28 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → b ∣ a → ∃ c, 0 < c ∧ a = b * c

/-- VII.38 -/
def c29 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a = b * c → b ∣ a

/-- VII.39: parts given by their names `b i`. -/
def c30 : Prop := ∀ (n : ℕ) (b : Fin n → ℕ), Pos b → ∃ m, 0 < m ∧ (∀ i, ∃ c, 0 < c ∧ m = b i * c) ∧
  ∀ k, 0 < k → (∀ i, ∃ c, 0 < c ∧ k = b i * c) → m ≤ k

/-- VIII.1 -/
def c31 : Prop := ∀ (n : ℕ) (f : Fin (n+1) → ℕ), Pos f → ContProp f →
  Nat.Coprime (f 0) (f (Fin.last n)) → LeastInRatio f

/-- VIII.2 -/
def c32 : Prop := ∀ (n a b : ℕ), 0 < a → 0 < b → ∃ f : Fin (n+1) → ℕ, Pos f ∧
  (∀ i : Fin n, ((f i.castSucc : ℕ) : ℚ) / f i.succ = (a : ℚ) / b) ∧ LeastInRatio f

/-- VIII.2 porism -/
def c33 : Prop :=
  (∀ f : Fin 3 → ℕ, ContProp f → LeastInRatio f → IsSquare (f 0) ∧ IsSquare (f 2)) ∧
  (∀ f : Fin 4 → ℕ, ContProp f → LeastInRatio f → (∃ k, f 0 = k ^ 3) ∧ ∃ k, f 3 = k ^ 3)

/-- VIII.3 -/
def c34 : Prop := ∀ (n : ℕ) (f : Fin (n+1) → ℕ), ContProp f → LeastInRatio f →
  Nat.Coprime (f 0) (f (Fin.last n))

/-- VIII.4 -/
def c35 : Prop := ∀ (n : ℕ) (a b : Fin n → ℕ), Pos a → Pos b → (∀ i, Nat.Coprime (a i) (b i)) →
  ∃ f : Fin (n+1) → ℕ, Pos f ∧
    (∀ i : Fin n, ((f i.castSucc : ℕ) : ℚ) / f i.succ = ((a i : ℕ) : ℚ) / b i) ∧
    ∀ g : Fin (n+1) → ℕ, Pos g →
      (∀ i : Fin n, ((g i.castSucc : ℕ) : ℚ) / g i.succ = ((a i : ℕ) : ℚ) / b i) →
      ∀ j, f j ≤ g j

/-- VIII.5 -/
def c36 : Prop := ∀ c d e f : ℕ, 0 < c → 0 < d → 0 < e → 0 < f →
  ((c * d : ℕ) : ℚ) / (e * f : ℕ) = ((c : ℚ) / e) * ((d : ℚ) / f)

/-- VIII.6 (no earlier term measures a later one). -/
def c37 : Prop := ∀ (n : ℕ) (f : Fin (n+2) → ℕ), Pos f → ContProp f → ¬ f 0 ∣ f 1 →
  ∀ i j, i < j → ¬ f i ∣ f j

/-- VIII.7 -/
def c38 : Prop := ∀ (n : ℕ) (f : Fin (n+2) → ℕ), Pos f → ContProp f →
  f 0 ∣ f (Fin.last (n+1)) → f 0 ∣ f 1

/-- VIII.8 -/
def c39 : Prop := ∀ (m : ℕ) (f : Fin (m+2) → ℕ), Pos f → ContProp f → ∀ c d : ℕ, 0 < c → 0 < d →
  ((f 0 : ℕ) : ℚ) / f (Fin.last (m+1)) = (c : ℚ) / d →
  ∃ g : Fin (m+2) → ℕ, Pos g ∧ ContProp g ∧ g 0 = c ∧ g (Fin.last (m+1)) = d

/-- VIII.9 -/
def c40 : Prop := ∀ (m : ℕ) (f : Fin (m+2) → ℕ), Pos f → ContProp f →
  Nat.Coprime (f 0) (f (Fin.last (m+1))) →
  (∃ g : Fin (m+2) → ℕ, Pos g ∧ ContProp g ∧ g 0 = 1 ∧ g (Fin.last (m+1)) = f 0) ∧
  (∃ g : Fin (m+2) → ℕ, Pos g ∧ ContProp g ∧ g 0 = 1 ∧ g (Fin.last (m+1)) = f (Fin.last (m+1)))

/-- VIII.10 -/
def c41 : Prop := ∀ (m a b : ℕ) (g h : Fin (m+2) → ℕ), 0 < a → 0 < b →
  Pos g → ContProp g → g 0 = 1 → g (Fin.last (m+1)) = a →
  Pos h → ContProp h → h 0 = 1 → h (Fin.last (m+1)) = b →
  ∃ f : Fin (m+2) → ℕ, Pos f ∧ ContProp f ∧ f 0 = a ∧ f (Fin.last (m+1)) = b

/-- VIII.11 -/
def c42 : Prop := ∀ c d : ℕ, 0 < c → 0 < d →
  (∃ x : ℕ, 0 < x ∧ ((c * c : ℕ) : ℚ) / x = (x : ℚ) / (d * d : ℕ)) ∧
  ((c * c : ℕ) : ℚ) / (d * d : ℕ) = ((c : ℚ) / d) ^ 2

/-- VIII.12 -/
def c43 : Prop := ∀ c d : ℕ, 0 < c → 0 < d →
  (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ ((c * c * c : ℕ) : ℚ) / x = (x : ℚ) / y ∧
    (x : ℚ) / y = (y : ℚ) / (d * d * d : ℕ)) ∧
  ((c * c * c : ℕ) : ℚ) / (d * d * d : ℕ) = ((c : ℚ) / d) ^ 3

/-- VIII.13 -/
def c44 : Prop := ∀ (n : ℕ) (f : Fin (n+1) → ℕ), Pos f → ContProp f →
  ContProp (fun i => f i * f i) ∧ ContProp (fun i => f i * (f i * f i)) ∧
  ∀ k, 1 ≤ k → ContProp (fun i => f i ^ k)

/-- VIII.14 -/
def c45 : Prop := ∀ c d : ℕ, 0 < c → 0 < d →
  (c * c ∣ d * d → c ∣ d) ∧ (c ∣ d → c * c ∣ d * d)

/-- VIII.15 -/
def c46 : Prop := ∀ c d : ℕ, 0 < c → 0 < d →
  (c * c * c ∣ d * d * d → c ∣ d) ∧ (c ∣ d → c * c * c ∣ d * d * d)

/-- VIII.16 -/
def c47 : Prop := ∀ c d : ℕ, 0 < c → 0 < d →
  (¬ c * c ∣ d * d → ¬ c ∣ d) ∧ (¬ c ∣ d → ¬ c * c ∣ d * d)

/-- VIII.17 -/
def c48 : Prop := ∀ c d : ℕ, 0 < c → 0 < d →
  (¬ c * c * c ∣ d * d * d → ¬ c ∣ d) ∧ (¬ c ∣ d → ¬ c * c * c ∣ d * d * d)

/-- VIII.18: similar plane numbers `p*q`, `r*s` with `p : q = r : s` (VII def. 21);
corresponding sides `p`, `r`. -/
def c49 : Prop := ∀ p q r s : ℕ, 0 < p → 0 < q → 0 < r → 0 < s →
  (p : ℚ) / q = (r : ℚ) / s →
  (∃ x : ℕ, 0 < x ∧ ((p * q : ℕ) : ℚ) / x = (x : ℚ) / (r * s : ℕ)) ∧
  ((p * q : ℕ) : ℚ) / (r * s : ℕ) = ((p : ℚ) / r) ^ 2

/-- VIII.19: similar solid numbers `p*q*t`, `r*s*u` with sides proportional. -/
def c50 : Prop := ∀ p q t r s u : ℕ, 0 < p → 0 < q → 0 < t → 0 < r → 0 < s → 0 < u →
  (p : ℚ) / q = (r : ℚ) / s → (q : ℚ) / t = (s : ℚ) / u →
  (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ ((p * q * t : ℕ) : ℚ) / x = (x : ℚ) / y ∧
    (x : ℚ) / y = (y : ℚ) / (r * s * u : ℕ)) ∧
  ((p * q * t : ℕ) : ℚ) / (r * s * u : ℕ) = ((p : ℚ) / r) ^ 3

end OldestOpen.Listed.r2u07.Blind
