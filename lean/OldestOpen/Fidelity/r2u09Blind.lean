import Mathlib
import OldestOpen.Euclid.Basic

/-!
Blind statements for unit r2u09 (Euclid, Elements X.3 porism - X.40, Heiberg).

Conventions:
* Magnitudes and lines are positive reals (R2); a line "found" or "made" in Book X is asserted
  only to exist as a magnitude (as in the earlier Book X units).
* Commensurable = having a common measure (X def. 1); "in square" = the squares commensurable;
  "in square only" = commensurable in square, not in length.
* `ρ` is the assigned rational line (X def. 3). A line is rational if commensurable with `ρ`
  in length or in square (i.e. its square is commensurable with ρ²); an area is rational if
  commensurable with ρ²; irrational = not rational (X def. 4).
* The rectangle contained by lines x, y is the magnitude x * y; the square on x is x ^ 2.
* Medial line (named in X.21): the side of a square equal to the rectangle contained by rational
  lines commensurable in square only. Medial area: an area equal to the square on a medial line.
  Naming clauses ("let it be called ...") are posits and are not stated.
* "Exceeds in square by the square on a line commensurable (with itself)" without "in length"
  (X.22-type wording, c22, c41) is read as in length, as in the parallel propositions.
* X.23 (c28): "commensurable" with a medial line is read as Euclid's proof takes it, in length
  or in square only, i.e. commensurable in square.
* Similar plane numbers have positive sides (R2), as in r2u08.
* c06: the porism speaks of the similar figure similarly described; stated for the square.
-/

namespace OldestOpen.Listed.r2u09.Blind

open OldestOpen.Euclid

/-- m measures a. -/
def Measures (m a : ℝ) : Prop := ∃ k : ℕ, a = k * m

/-- g is a greatest common measure of the magnitudes in s. -/
def GCM (g : ℝ) (s : Set ℝ) : Prop :=
  IsGreatest {m : ℝ | 0 < m ∧ ∀ a ∈ s, Measures m a} g

/-- Commensurable magnitudes (X def. 1). -/
def Comm (x y : ℝ) : Prop := ∃ m : ℝ, 0 < m ∧ ∃ p q : ℕ, x = p * m ∧ y = q * m

/-- x has to y the ratio of a number to a number. -/
def RatioNum (x y : ℝ) : Prop := ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ x * q = y * p

/-- x has to y the ratio of a square number to a square number. -/
def SqRatio (x y : ℝ) : Prop := ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ x * (q ^ 2 : ℕ) = y * (p ^ 2 : ℕ)

/-- commensurable in square only. -/
def CommSqOnly (x y : ℝ) : Prop := Comm (x ^ 2) (y ^ 2) ∧ ¬ Comm x y

/-- rational line relative to ρ. -/
def RatLine (ρ x : ℝ) : Prop := 0 < x ∧ Comm (x ^ 2) (ρ ^ 2)

/-- rational area relative to ρ. -/
def RatArea (ρ A : ℝ) : Prop := 0 < A ∧ Comm A (ρ ^ 2)

/-- medial line relative to ρ. -/
def Medial (ρ m : ℝ) : Prop :=
  0 < m ∧ ∃ x y, RatLine ρ x ∧ RatLine ρ y ∧ CommSqOnly x y ∧ m ^ 2 = x * y

/-- medial area relative to ρ. -/
def MedialArea (ρ A : ℝ) : Prop := ∃ m, Medial ρ m ∧ A = m ^ 2

/-- square number (positive). -/
def IsSq (n : ℕ) : Prop := ∃ m, 0 < m ∧ n = m * m

/-- similar plane numbers. -/
def SimPlane (n m : ℕ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a * b ∧ m = c * d ∧ a * d = b * c

/-- X.3 porism -/
def c01 : Prop := ∀ a b m g : ℝ, 0 < a → 0 < b → 0 < m → GCM g {a, b} →
  Measures m a → Measures m b → Measures m g

/-- X.4 -/
def c02 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → Comm a b → Comm b c → Comm a c →
  ∃ g, GCM g {a, b, c}

/-- X.4 porism and its extension to more magnitudes. -/
def c03 : Prop :=
  (∀ a b c m g : ℝ, 0 < a → 0 < b → 0 < c → 0 < m → GCM g {a, b, c} →
    Measures m a → Measures m b → Measures m c → Measures m g) ∧
  (∀ (n : ℕ) (f : Fin (n + 1) → ℝ), (∀ i, 0 < f i) → (∀ i j, Comm (f i) (f j)) →
    ∃ g, GCM g (Set.range f)) ∧
  (∀ (n : ℕ) (f : Fin (n + 1) → ℝ) (m g : ℝ), (∀ i, 0 < f i) → 0 < m →
    GCM g (Set.range f) → (∀ i, Measures m (f i)) → Measures m g)

/-- X.5 -/
def c04 : Prop := ∀ a b : ℝ, 0 < a → 0 < b → Comm a b → RatioNum a b

/-- X.6 -/
def c05 : Prop := ∀ a b : ℝ, 0 < a → 0 < b → RatioNum a b → Comm a b

/-- X.6 porism -/
def c06 : Prop := ∀ (D E : ℕ) (A : ℝ), 0 < D → 0 < E → 0 < A →
  ∃ F : ℝ, 0 < F ∧ A / F = (D : ℝ) / E ∧
    ∀ B : ℝ, 0 < B → A * F = B ^ 2 → A / F = A ^ 2 / B ^ 2 ∧ (D : ℝ) / E = A ^ 2 / B ^ 2

/-- X.7 -/
def c07 : Prop := ∀ a b : ℝ, 0 < a → 0 < b → ¬ Comm a b → ¬ RatioNum a b

/-- X.8 -/
def c08 : Prop := ∀ a b : ℝ, 0 < a → 0 < b → ¬ RatioNum a b → ¬ Comm a b

/-- X.9 -/
def c09 : Prop := ∀ a b : ℝ, 0 < a → 0 < b →
  (Comm a b → SqRatio (a ^ 2) (b ^ 2)) ∧ (SqRatio (a ^ 2) (b ^ 2) → Comm a b) ∧
  (¬ Comm a b → ¬ SqRatio (a ^ 2) (b ^ 2)) ∧ (¬ SqRatio (a ^ 2) (b ^ 2) → ¬ Comm a b)

/-- X.9 porism (with the bracketed continuation). -/
def c10 : Prop :=
  (∀ a b : ℝ, 0 < a → 0 < b → Comm a b → Comm (a ^ 2) (b ^ 2)) ∧
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Comm (a ^ 2) (b ^ 2) ∧ ¬ Comm a b) ∧
  (∀ a b : ℝ, 0 < a → 0 < b → Comm (a ^ 2) (b ^ 2) → ¬ SqRatio (a ^ 2) (b ^ 2) → ¬ Comm a b) ∧
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ¬ Comm a b ∧ Comm (a ^ 2) (b ^ 2)) ∧
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ¬ Comm a b ∧ ¬ Comm (a ^ 2) (b ^ 2)) ∧
  (∀ a b : ℝ, 0 < a → 0 < b → ¬ Comm (a ^ 2) (b ^ 2) → ¬ Comm a b)

/-- X.9 lemma -/
def c11 : Prop := ∀ m n : ℕ, 0 < m → 0 < n →
  (SimPlane m n → SqRatio m n) ∧ (SqRatio m n → SimPlane m n) ∧
  (¬ SimPlane m n → ¬ SqRatio m n)

/-- X.10 -/
def c12 : Prop := ∀ a : ℝ, 0 < a → ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
  CommSqOnly a b ∧ ¬ Comm (a ^ 2) (c ^ 2)

/-- X.11 -/
def c13 : Prop := ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d →
  (Comm a b → Comm c d) ∧ (¬ Comm a b → ¬ Comm c d)

/-- X.12 -/
def c14 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → Comm a c → Comm b c → Comm a b

/-- X.13 -/
def c15 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → Comm a b → ¬ Comm a c → ¬ Comm b c

/-- X.13 lemma -/
def c16 : Prop := ∀ a b : ℝ, 0 < b → b < a → ∃ c : ℝ, 0 < c ∧ a ^ 2 = b ^ 2 + c ^ 2

/-- X.14 -/
def c17 : Prop := ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d →
  (∀ e : ℝ, 0 < e → a ^ 2 = b ^ 2 + e ^ 2 → Comm e a →
    ∃ f : ℝ, 0 < f ∧ c ^ 2 = d ^ 2 + f ^ 2 ∧ Comm f c) ∧
  (∀ e : ℝ, 0 < e → a ^ 2 = b ^ 2 + e ^ 2 → ¬ Comm e a →
    ∃ f : ℝ, 0 < f ∧ c ^ 2 = d ^ 2 + f ^ 2 ∧ ¬ Comm f c)

/-- X.15 -/
def c18 : Prop := ∀ a b : ℝ, 0 < a → 0 < b →
  (Comm a b → Comm (a + b) a ∧ Comm (a + b) b) ∧
  (Comm (a + b) a ∨ Comm (a + b) b → Comm a b)

/-- X.16 -/
def c19 : Prop := ∀ a b : ℝ, 0 < a → 0 < b →
  (¬ Comm a b → ¬ Comm (a + b) a ∧ ¬ Comm (a + b) b) ∧
  (¬ Comm (a + b) a ∨ ¬ Comm (a + b) b → ¬ Comm a b)

/-- X.16 lemma: parallelogram ACDE applied to AB, deficient by the square CB·CD on CB. -/
def c20 : Prop := ∀ (A B C D : Pt) (t : ℝ), A ≠ B → 0 < t → t < 1 →
  C = A + t • (B - A) → EuclideanGeometry.angle B C D = Real.pi / 2 → dist C D = dist C B →
  area (convexHull ℝ {A, C, D, A + (D - C)}) = dist A C * dist C B

/-- X.17 -/
def c21 : Prop := ∀ a b : ℝ, 0 < b → b < a →
  (∀ x y : ℝ, 0 < x → 0 < y → x + y = a → x * y = b ^ 2 / 4 → Comm x y →
    ∃ e : ℝ, 0 < e ∧ a ^ 2 = b ^ 2 + e ^ 2 ∧ Comm e a) ∧
  (∀ e : ℝ, 0 < e → a ^ 2 = b ^ 2 + e ^ 2 → Comm e a →
    ∀ x y : ℝ, 0 < x → 0 < y → x + y = a → x * y = b ^ 2 / 4 → Comm x y)

/-- X.18 -/
def c22 : Prop := ∀ a b : ℝ, 0 < b → b < a →
  (∀ x y : ℝ, 0 < x → 0 < y → x + y = a → x * y = b ^ 2 / 4 → ¬ Comm x y →
    ∃ e : ℝ, 0 < e ∧ a ^ 2 = b ^ 2 + e ^ 2 ∧ ¬ Comm e a) ∧
  (∀ e : ℝ, 0 < e → a ^ 2 = b ^ 2 + e ^ 2 → ¬ Comm e a →
    ∀ x y : ℝ, 0 < x → 0 < y → x + y = a → x * y = b ^ 2 / 4 → ¬ Comm x y)

/-- X.19 -/
def c23 : Prop := ∀ ρ x y : ℝ, 0 < ρ → RatLine ρ x → RatLine ρ y → Comm x y →
  RatArea ρ (x * y)

/-- X.20 -/
def c24 : Prop := ∀ ρ A x w : ℝ, 0 < ρ → RatArea ρ A → RatLine ρ x → 0 < w → x * w = A →
  RatLine ρ w ∧ Comm w x

/-- X.21 -/
def c25 : Prop := ∀ ρ x y : ℝ, 0 < ρ → RatLine ρ x → RatLine ρ y → CommSqOnly x y →
  ¬ Comm (x * y) (ρ ^ 2) ∧ ∀ m : ℝ, 0 < m → m ^ 2 = x * y → ¬ RatLine ρ m

/-- X.21 lemma -/
def c26 : Prop := ∀ a b : ℝ, 0 < a → 0 < b → a / b = a ^ 2 / (a * b)

/-- X.22 -/
def c27 : Prop := ∀ ρ m x w : ℝ, 0 < ρ → Medial ρ m → RatLine ρ x → 0 < w → x * w = m ^ 2 →
  RatLine ρ w ∧ ¬ Comm w x

/-- X.23 -/
def c28 : Prop := ∀ ρ m n : ℝ, 0 < ρ → Medial ρ m → 0 < n → Comm (n ^ 2) (m ^ 2) → Medial ρ n

/-- X.23 porism -/
def c29 : Prop := ∀ ρ A B : ℝ, 0 < ρ → MedialArea ρ A → 0 < B → Comm B A →
  MedialArea ρ B ∧
  ∀ a b : ℝ, 0 < a → 0 < b → a ^ 2 = A → b ^ 2 = B → Comm (a ^ 2) (b ^ 2) ∧ Medial ρ b

/-- X.24 -/
def c30 : Prop := ∀ ρ x y : ℝ, 0 < ρ → Medial ρ x → Medial ρ y → Comm x y →
  MedialArea ρ (x * y)

/-- X.25 -/
def c31 : Prop := ∀ ρ x y : ℝ, 0 < ρ → Medial ρ x → Medial ρ y → CommSqOnly x y →
  RatArea ρ (x * y) ∨ MedialArea ρ (x * y)

/-- X.26 -/
def c32 : Prop := ∀ ρ A B : ℝ, 0 < ρ → MedialArea ρ A → MedialArea ρ B → B < A →
  ¬ RatArea ρ (A - B)

/-- X.27 -/
def c33 : Prop := ∀ ρ : ℝ, 0 < ρ → ∃ x y : ℝ, Medial ρ x ∧ Medial ρ y ∧ CommSqOnly x y ∧
  RatArea ρ (x * y)

/-- X.28 -/
def c34 : Prop := ∀ ρ : ℝ, 0 < ρ → ∃ x y : ℝ, Medial ρ x ∧ Medial ρ y ∧ CommSqOnly x y ∧
  MedialArea ρ (x * y)

/-- X.28 lemma 1 -/
def c35 : Prop := ∃ a b : ℕ, IsSq a ∧ IsSq b ∧ IsSq (a + b)

/-- X.28 lemma 1, closing remark: AB = p, BC = q of like parity, CD = (p - q)/2, BD = q + CD. -/
def c36 : Prop := ∀ p q : ℕ, 0 < q → q < p → p % 2 = q % 2 →
  (q + (p - q) / 2) ^ 2 - ((p - q) / 2) ^ 2 = p * q ∧
  (SimPlane p q → IsSq ((q + (p - q) / 2) ^ 2 - ((p - q) / 2) ^ 2)) ∧
  (¬ SimPlane p q → ¬ IsSq ((q + (p - q) / 2) ^ 2 - ((p - q) / 2) ^ 2))

/-- X.28 lemma 2 -/
def c37 : Prop := ∃ a b : ℕ, IsSq a ∧ IsSq b ∧ ¬ IsSq (a + b)

/-- X.29 -/
def c38 : Prop := ∀ ρ : ℝ, 0 < ρ → ∃ x y : ℝ, RatLine ρ x ∧ RatLine ρ y ∧ CommSqOnly x y ∧
  y < x ∧ ∃ e : ℝ, 0 < e ∧ x ^ 2 = y ^ 2 + e ^ 2 ∧ Comm e x

/-- X.30 -/
def c39 : Prop := ∀ ρ : ℝ, 0 < ρ → ∃ x y : ℝ, RatLine ρ x ∧ RatLine ρ y ∧ CommSqOnly x y ∧
  y < x ∧ ∃ e : ℝ, 0 < e ∧ x ^ 2 = y ^ 2 + e ^ 2 ∧ ¬ Comm e x

/-- X.31 -/
def c40 : Prop := ∀ ρ : ℝ, 0 < ρ → ∃ x y : ℝ, Medial ρ x ∧ Medial ρ y ∧ CommSqOnly x y ∧
  RatArea ρ (x * y) ∧ y < x ∧ ∃ e : ℝ, 0 < e ∧ x ^ 2 = y ^ 2 + e ^ 2 ∧ Comm e x

/-- X.32 -/
def c41 : Prop := ∀ ρ : ℝ, 0 < ρ → ∃ x y : ℝ, Medial ρ x ∧ Medial ρ y ∧ CommSqOnly x y ∧
  MedialArea ρ (x * y) ∧ y < x ∧ ∃ e : ℝ, 0 < e ∧ x ^ 2 = y ^ 2 + e ^ 2 ∧ Comm e x

/-- X.32 lemma: right angle at A, AD perpendicular to BC. -/
def c42 : Prop := ∀ (A B C D : Pt) (t : ℝ), A ≠ B → A ≠ C →
  EuclideanGeometry.angle B A C = Real.pi / 2 → D = B + t • (C - B) →
  @inner ℝ Pt _ (A - D) (C - B) = 0 →
  dist C B * dist B D = dist B A ^ 2 ∧ dist B C * dist C D = dist C A ^ 2 ∧
  dist B D * dist D C = dist A D ^ 2 ∧ dist B C * dist A D = dist B A * dist A C

/-- X.33 -/
def c43 : Prop := ∀ ρ : ℝ, 0 < ρ → ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ¬ Comm (x ^ 2) (y ^ 2) ∧
  RatArea ρ (x ^ 2 + y ^ 2) ∧ MedialArea ρ (x * y)

/-- X.34 -/
def c44 : Prop := ∀ ρ : ℝ, 0 < ρ → ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ¬ Comm (x ^ 2) (y ^ 2) ∧
  MedialArea ρ (x ^ 2 + y ^ 2) ∧ RatArea ρ (x * y)

/-- X.35 -/
def c45 : Prop := ∀ ρ : ℝ, 0 < ρ → ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ¬ Comm (x ^ 2) (y ^ 2) ∧
  MedialArea ρ (x ^ 2 + y ^ 2) ∧ MedialArea ρ (x * y) ∧ ¬ Comm (x * y) (x ^ 2 + y ^ 2)

/-- X.36 -/
def c46 : Prop := ∀ ρ x y : ℝ, 0 < ρ → RatLine ρ x → RatLine ρ y → CommSqOnly x y →
  ¬ RatLine ρ (x + y)

/-- X.37 -/
def c47 : Prop := ∀ ρ x y : ℝ, 0 < ρ → Medial ρ x → Medial ρ y → CommSqOnly x y →
  RatArea ρ (x * y) → ¬ RatLine ρ (x + y)

/-- X.38 -/
def c48 : Prop := ∀ ρ x y : ℝ, 0 < ρ → Medial ρ x → Medial ρ y → CommSqOnly x y →
  MedialArea ρ (x * y) → ¬ RatLine ρ (x + y)

/-- X.39 -/
def c49 : Prop := ∀ ρ x y : ℝ, 0 < ρ → 0 < x → 0 < y → ¬ Comm (x ^ 2) (y ^ 2) →
  RatArea ρ (x ^ 2 + y ^ 2) → MedialArea ρ (x * y) → ¬ RatLine ρ (x + y)

/-- X.40 -/
def c50 : Prop := ∀ ρ x y : ℝ, 0 < ρ → 0 < x → 0 < y → ¬ Comm (x ^ 2) (y ^ 2) →
  MedialArea ρ (x ^ 2 + y ^ 2) → RatArea ρ (x * y) → ¬ RatLine ρ (x + y)

end OldestOpen.Listed.r2u09.Blind
