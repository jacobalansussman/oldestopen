import Mathlib
import OldestOpen.Euclid.Basic

/-!
Blind statements for unit r1u09 (statements only, no proofs).
Conventions:
* Lengths and areas in ℝ; a "cord produces an area" = the square on that cord.
* `RightTri a b c`: every triangle with legs `a`, `b` meeting at `A` and third side `c`
  has a right angle at `A` (the cord-stretching claims).
* Squaring rules of the Śulbasūtras are stated as exact equalities, as the texts claim.
* c44/c45: points are `ℝ × ℝ`; a line is a coefficient triple `(a,b,c)` with `(a,b) ≠ 0`;
  lengths drawn at a given angle `θ` to a line are the signed perpendicular distance divided
  by `sin θ`; a "conic given in position" is the zero set of a nonzero polynomial of degree ≤ 2.
-/

namespace OldestOpen.Listed.r1u09.Blind

open EuclideanGeometry Real OldestOpen.Euclid

def RightTri (a b c : ℝ) : Prop :=
  ∀ A B C : Pt, dist A B = a → dist A C = b → dist B C = c → ∠ B A C = π / 2

/-- `baudhayana-sulbasutra-5-6`, the independent statement. -/
def c02 : Prop :=
  ∀ A : ℝ, 15 / 2 ≤ A → (15 / 2 : ℝ) * (1 + 2 * ((A - 15 / 2) / 15)) = A

/-- `manava-sulbasutra-1-8a`, the independent statement. -/
def c05 : Prop :=
  ∀ s : ℝ, 0 < s → π * (s / 2 + (s * √2 / 2 - s / 2) / 3) ^ 2 = s ^ 2

def c06 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist A B = 3 → dist B C = 1 → dist A C ^ 2 = 10

def c07 : Prop :=
  ∀ l b : ℝ, dist (!₂[0, 0] : Pt) !₂[l, b] = √(l * l + b * b)

def c08 : Prop :=
  ∀ s : ℝ, 0 < s →
    (√(s ^ 2 + s ^ 2)) ^ 2 = 2 * s ^ 2 ∧
    (√((√(s ^ 2 + s ^ 2)) ^ 2 + (√(s ^ 2 + s ^ 2)) ^ 2)) ^ 2 = 4 * s ^ 2 ∧
    (2 * s) ^ 2 = 4 * s ^ 2

def c09 : Prop := ∀ d : ℝ, 0 < d → π * d = (3 + 1 / 5) * d

/-- Read as: the square on 7/10 of the diameter equals the circle. -/
def c10 : Prop := ∀ d : ℝ, 0 < d → (d - 3 * (d / 10)) ^ 2 = π * (d / 2) ^ 2

def c12 : Prop := ∀ m : ℝ, 0 < m → √(m ^ 2 + m ^ 2) = m + (m / 2 - (m / 2) / 6)

/-- Āpastamba 1.2: cord L + L/2, mark at the last third less its sixth (5L/12). -/
def c13 : Prop :=
  ∀ L : ℝ, 0 < L → RightTri L (L / 2 - (L / 2) / 6) (L + L / 2 - (L / 2 - (L / 2) / 6))

def c14 : Prop := ∀ L : ℝ, 0 < L → RightTri L (3 * L / 4) (L + L / 4)

def c15 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2

def c16 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist A B = dist B C → dist A C ^ 2 = 2 * dist A B ^ 2

def c18 : Prop :=
  ∀ (s : ℝ) (A B C : Pt), 0 < s → ∠ A B C = π / 2 → dist A B = s →
    dist B C = √(s ^ 2 + s ^ 2) → dist A C ^ 2 = 3 * s ^ 2

def c19 : Prop :=
  ∀ s : ℝ, 0 < s →
    (√(3 * s ^ 2) / 3) ^ 2 = s ^ 2 / 3 ∧ (√(3 * s ^ 2) / 3) ^ 2 = (√(3 * s ^ 2)) ^ 2 / 9

def c20 : Prop :=
  ∀ (a b : ℝ) (A B C : Pt), 0 < b → b ≤ a → ∠ A B C = π / 2 → dist A B = a →
    dist B C = b → dist A C ^ 2 = a ^ 2 + b ^ 2

def c21 : Prop :=
  ∀ (a b : ℝ) (A B P : Pt), 0 < b → b < a → ∠ A B P = π / 2 → dist A B = b →
    dist A P = a → dist B P ^ 2 = a ^ 2 - b ^ 2

def c22 : Prop :=
  ∀ A B P : Pt, ∠ A B P = π / 2 → dist A B = 1 → dist A P = 2 → dist B P ^ 2 = 3

/-- Rectangle a × b (b < a): square b², halves of the rest on two sides, corner filled and removed. -/
def c23 : Prop :=
  ∀ a b : ℝ, 0 < b → b < a →
    b ^ 2 + 2 * (b * ((a - b) / 2)) = a * b ∧
    (b + (a - b) / 2) ^ 2 - ((a - b) / 2) ^ 2 = a * b

def c24 : Prop :=
  ∀ s : ℝ, 0 < s → π * (s / 2 + (s * √2 / 2 - s / 2) / 3) ^ 2 = s ^ 2

def c25 : Prop := ∀ d : ℝ, 0 < d → (d - 2 * (d / 15)) ^ 2 = π * (d / 2) ^ 2

def c26 : Prop := ∀ s x : ℝ, 0 < s → 0 < x → (s + x) ^ 2 = s ^ 2 + 2 * (s * x) + x ^ 2

/-- Soma altar: 36-cord plus 18; mark 15 from the west end; the śroṇi is at a right angle. -/
def c27 : Prop := RightTri 36 15 (36 + 18 - 15)

def c28 : Prop := RightTri 4 3 5 ∧ RightTri (3 * 4) (3 * 3) (3 * 5) ∧ RightTri (4 * 4) (4 * 3) (4 * 5)

def c29 : Prop := RightTri 12 5 13 ∧ RightTri (2 * 12) (2 * 5) (2 * 13)

def c30 : Prop := RightTri 15 8 17

def c31 : Prop := RightTri 12 35 37

/-- The trapezium (west 30, east 24, length 36) has the area of the 27 × 36 rectangle. -/
def c32 : Prop :=
  area (convexHull ℝ {!₂[-15, 0], !₂[15, 0], !₂[12, 36], !₂[-12, 36]} : Set Pt) =
    area (convexHull ℝ {!₂[-15, 0], !₂[12, 0], !₂[12, 36], !₂[-15, 36]} : Set Pt) ∧
  area (convexHull ℝ {!₂[-15, 0], !₂[15, 0], !₂[12, 36], !₂[-12, 36]} : Set Pt) = 27 * 36

def c33 : Prop := ∀ n : ℝ, 8 ≤ n → 7 * (1 + (n - 7) / 7) = n

def c35 : Prop := ∀ v : ℝ, 0 < v → 7 * (√(v / 7)) ^ 2 = v

def c36 : Prop :=
  ∀ A : ℝ, 0 < A →
    area (convexHull ℝ {!₂[√(2 * A) / 2, √(2 * A)], !₂[0, 0], !₂[√(2 * A), 0]} : Set Pt) = A

def c37 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    area (convexHull ℝ {!₂[a / 2, 0], !₂[a, b / 2], !₂[a / 2, b], !₂[0, b / 2]} : Set Pt) =
      a * b / 2

def c38 : Prop := ∀ n : ℕ, n + 1 ≠ n ∧ (0 < n → n - 1 ≠ n)

def c39 : Prop := ∀ L x : ℝ, 0 < x → L + x ≠ L ∧ L - x ≠ L

/-- Thymaridas: x₀ = (Σ_{i=1}^{n-1}(x₀ + xᵢ) − Σ xᵢ)/(n − 2); the rest by subtraction. -/
def c40 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ x : ℕ → ℝ,
    x 0 = ((∑ i ∈ Finset.Ico 1 n, (x 0 + x i)) - ∑ i ∈ Finset.range n, x i) / ((n : ℝ) - 2) ∧
    ∀ i ∈ Finset.Ico 1 n, x i = (x 0 + x i) - x 0

def c41 : Prop :=
  let x : Fin 4 → ℚ := ![73, 7, 17, 23]
  (∑ i, x i / 2 = 60) ∧ (∀ i j, (x i / 2) / (x j / 2) = x i / x j) ∧
    ∀ k : ℚ, 0 < k → ∀ i j, (k * x i) / (k * x j) = x i / x j

def IsLine (l : ℝ × ℝ × ℝ) : Prop := (l.1, l.2.1) ≠ (0, 0)

def SameLine (l m : ℝ × ℝ × ℝ) : Prop := ∃ t : ℝ, t ≠ 0 ∧ m = t • l

noncomputable def lineVal (l : ℝ × ℝ × ℝ) (P : ℝ × ℝ) : ℝ :=
  (l.1 * P.1 + l.2.1 * P.2 + l.2.2) / √(l.1 ^ 2 + l.2.1 ^ 2)

def IsConic (K : Set (ℝ × ℝ)) : Prop :=
  ∃ A B C D E F : ℝ, (A, B, C, D, E, F) ≠ 0 ∧
    K = {P | A * P.1 ^ 2 + B * P.1 * P.2 + C * P.2 ^ 2 + D * P.1 + E * P.2 + F = 0}

def c44 : Prop :=
  ∀ l : Fin 3 → ℝ × ℝ × ℝ, (∀ i, IsLine (l i)) → (∀ i j, i ≠ j → ¬ SameLine (l i) (l j)) →
  ∀ θ : Fin 3 → ℝ, (∀ i, 0 < θ i ∧ θ i < π) → ∀ k : ℝ, 0 < k →
    ∃ K, IsConic K ∧
      {P | (lineVal (l 0) P / sin (θ 0)) * (lineVal (l 1) P / sin (θ 1)) =
        k * (lineVal (l 2) P / sin (θ 2)) ^ 2} ⊆ K

def c45 : Prop :=
  ∀ l : Fin 4 → ℝ × ℝ × ℝ, (∀ i, IsLine (l i)) → (∀ i j, i ≠ j → ¬ SameLine (l i) (l j)) →
  ∀ θ : Fin 4 → ℝ, (∀ i, 0 < θ i ∧ θ i < π) → ∀ k : ℝ, 0 < k →
    ∃ K, IsConic K ∧
      {P | (lineVal (l 0) P / sin (θ 0)) * (lineVal (l 1) P / sin (θ 1)) =
        k * ((lineVal (l 2) P / sin (θ 2)) * (lineVal (l 3) P / sin (θ 3)))} ⊆ K

def c46 : Prop :=
  ∀ n : ℕ, (Even n ↔ ∃ m, n = m + m) ∧ (¬ Even n ↔ ∃ m, n = m + 1 + m)

end OldestOpen.Listed.r1u09.Blind
