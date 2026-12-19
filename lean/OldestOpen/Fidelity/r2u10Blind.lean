import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Blind statements for unit r2u10 (Euclid, *Elements* X.41 – X.86)

Conventions (not fixed by the rules):
- Book X is about magnitudes, not placed figures: a line is a positive real (its length), the square on a line `x`
  is `x ^ 2` and the rectangle contained by `x, y` is `x * y`. A line "cut" at a point is described by the lengths
  of its parts. Only the figure lemma after X.53 (`c15`) is stated with placed figures and Lebesgue area.
- `ρ > 0` is the assigned rational line (Def. X.3), a free parameter of every statement.
- Commensurable in length: `x = q * y` with `q : ℚ`; in square: `x ^ 2 = q * y ^ 2`. Unqualified "commensurable"
  of lines (X.68 – X.70) is commensurable in length (Def. X.1); areas are commensurable when `A = q * B`.
- Rational line (Def. X.3): commensurable with `ρ` in length or in square only, i.e. commensurable in square with
  `ρ`. Irrational line (Def. X.3): incommensurable with `ρ` in square. Rational area: commensurable with `ρ ^ 2`.
- Medial area (X.21): a rectangle contained by rational lines commensurable in square only; medial line: a line
  whose square is a medial area.
- The six additive irrationals (X.36 – X.41) are `IsAdd ρ k` for `k = 1, …, 6` (binomial, first bimedial, second
  bimedial, major, side of a rational plus a medial area, side of the sum of two medials), each the sum of two
  terms satisfying `AddCond ρ k`, worded as in X.36 – X.41.
- Orders of binomials / apotomes (Defs. II, III): relative to a rational line `σ` ("the line set out"); the terms
  are rational (relative to `ρ`). In X.54 – X.65 `σ` is the rational line containing the area / receiving the
  application, as the proofs say; in X.48 – X.53, X.66, X.72-note, X.85, X.86 the order is relative to `ρ`.
- "Divided at one point only" (X.42 – X.47): two decompositions into terms of the kind agree up to swapping.
- "Only one line can be annexed" (X.79 – X.84): two annexes satisfying the stated conditions are equal.
- "To find" (X.48 – X.53, X.85, X.86): from a given rational line `PQ` one can construct with straightedge and
  compass two points whose distance is a line of the required kind (relative to `ρ = dist P Q`).
- "Let it be called …" (names in X.41, X.73 – X.78) is a posit and is not stated; only the irrationality is.
-/

namespace OldestOpen.Listed.r2u10.Blind

open OldestOpen.Euclid EuclideanGeometry

/-- commensurable in length -/
def CommLen (x y : ℝ) : Prop := ∃ q : ℚ, x = q * y
/-- commensurable in square -/
def CommSq (x y : ℝ) : Prop := ∃ q : ℚ, x ^ 2 = q * y ^ 2
/-- commensurable in square only -/
def CommSqOnly (x y : ℝ) : Prop := CommSq x y ∧ ¬ CommLen x y
/-- commensurable areas -/
def CommA (A B : ℝ) : Prop := ∃ q : ℚ, A = q * B

def RatLine (ρ x : ℝ) : Prop := 0 < x ∧ CommSq x ρ
def IrrLine (ρ x : ℝ) : Prop := 0 < x ∧ ¬ CommSq x ρ
def RatArea (ρ A : ℝ) : Prop := 0 < A ∧ ∃ q : ℚ, A = q * ρ ^ 2
def MedArea (ρ A : ℝ) : Prop :=
  ∃ a b, RatLine ρ a ∧ RatLine ρ b ∧ CommSqOnly a b ∧ A = a * b
def MedLine (ρ x : ℝ) : Prop := 0 < x ∧ MedArea ρ (x ^ 2)

/-- Conditions on the two terms of the additive irrationals X.36 – X.41. -/
def AddCond (ρ : ℝ) : ℕ → ℝ → ℝ → Prop
  | 1, x, y => RatLine ρ x ∧ RatLine ρ y ∧ CommSqOnly x y
  | 2, x, y => MedLine ρ x ∧ MedLine ρ y ∧ CommSqOnly x y ∧ RatArea ρ (x * y)
  | 3, x, y => MedLine ρ x ∧ MedLine ρ y ∧ CommSqOnly x y ∧ MedArea ρ (x * y)
  | 4, x, y => 0 < x ∧ 0 < y ∧ ¬ CommSq x y ∧ RatArea ρ (x ^ 2 + y ^ 2) ∧ MedArea ρ (x * y)
  | 5, x, y => 0 < x ∧ 0 < y ∧ ¬ CommSq x y ∧ MedArea ρ (x ^ 2 + y ^ 2) ∧ RatArea ρ (x * y)
  | 6, x, y => 0 < x ∧ 0 < y ∧ ¬ CommSq x y ∧ MedArea ρ (x ^ 2 + y ^ 2) ∧ MedArea ρ (x * y) ∧
      ¬ CommA (x * y) (x ^ 2 + y ^ 2)
  | _, _, _ => False

/-- `z` is an additive irrational of kind `k`. -/
def IsAdd (ρ : ℝ) (k : ℕ) (z : ℝ) : Prop := ∃ x y, AddCond ρ k x y ∧ z = x + y

/-- Order conditions of Defs. II / III, for terms `x > y`, relative to the line `σ`. -/
def OrdCond (σ : ℝ) : ℕ → ℝ → ℝ → Prop
  | 1, x, y => CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ∧ CommLen x σ
  | 2, x, y => CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ∧ CommLen y σ
  | 3, x, y => CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ∧ ¬ CommLen x σ ∧ ¬ CommLen y σ
  | 4, x, y => ¬ CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ∧ CommLen x σ
  | 5, x, y => ¬ CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ∧ CommLen y σ
  | 6, x, y => ¬ CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ∧ ¬ CommLen x σ ∧ ¬ CommLen y σ
  | _, _, _ => False

/-- `w` is a binomial of order `k` relative to `σ` (terms rational relative to `ρ`). -/
def BinOrd (ρ σ : ℝ) (k : ℕ) (w : ℝ) : Prop :=
  ∃ x y, w = x + y ∧ y < x ∧ RatLine ρ x ∧ RatLine ρ y ∧ CommSqOnly x y ∧ OrdCond σ k x y

/-- `w` is an apotome of order `k` relative to `σ`. -/
def ApoOrd (ρ σ : ℝ) (k : ℕ) (w : ℝ) : Prop :=
  ∃ x y, w = x - y ∧ y < x ∧ RatLine ρ x ∧ RatLine ρ y ∧ CommSqOnly x y ∧ OrdCond σ k x y

/-- Uniqueness of the division (X.42 – X.47). -/
def UniqueDiv (k : ℕ) : Prop :=
  ∀ ρ > 0, ∀ x y x' y' : ℝ, AddCond ρ k x y → AddCond ρ k x' y' → x + y = x' + y' →
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x')

/-- "To find" a binomial / apotome of the given kind by straightedge and compass. -/
def Findable (P : ℝ → ℝ → Prop) : Prop :=
  ∀ A B : Pt, A ≠ B → ∃ R S : Pt, Constructible {A, B} R ∧ Constructible {A, B} S ∧
    P (dist A B) (dist R S)

/-- X.41 (the naming is a posit and is not stated). -/
def c01 : Prop :=
  ∀ ρ > 0, ∀ x y : ℝ, 0 < x → 0 < y → ¬ CommSq x y → MedArea ρ (x ^ 2 + y ^ 2) → MedArea ρ (x * y) →
    ¬ CommA (x * y) (x ^ 2 + y ^ 2) → IrrLine ρ (x + y)

/-- Lemma before X.42. `AB` has length `L`, `AD = d`, `AC = c`; the order A, D, C, B is the proof's figure
("let DC be subtracted in common"). Both cuts unequal. -/
def c02 : Prop :=
  ∀ L c d : ℝ, 0 < d → d < c → c < L → c ≠ L / 2 → d ≠ L / 2 → c > L - d →
    c ^ 2 + (L - c) ^ 2 > d ^ 2 + (L - d) ^ 2

def c03 : Prop := UniqueDiv 1
def c04 : Prop := UniqueDiv 2
def c05 : Prop := UniqueDiv 3
def c06 : Prop := UniqueDiv 4
def c07 : Prop := UniqueDiv 5
def c08 : Prop := UniqueDiv 6

def c09 : Prop := Findable (fun ρ w => BinOrd ρ ρ 1 w)
def c10 : Prop := Findable (fun ρ w => BinOrd ρ ρ 2 w)
def c11 : Prop := Findable (fun ρ w => BinOrd ρ ρ 3 w)
def c12 : Prop := Findable (fun ρ w => BinOrd ρ ρ 4 w)
def c13 : Prop := Findable (fun ρ w => BinOrd ρ ρ 5 w)
def c14 : Prop := Findable (fun ρ w => BinOrd ρ ρ 6 w)

/-- Lemma after X.53. Squares `AB` (side `a`, vertices A, D, B, Z) and `BΓ` (side `b`, vertices B, E, Γ, H) with
`DB, BE` in a straight line (and so `ZB, BH`); the completed parallelogram `AΓ` has vertices A, P, Γ, Q. -/
def c15 : Prop :=
  ∀ (B u v : Pt) (a b : ℝ), 0 < a → 0 < b → ‖u‖ = 1 → ‖v‖ = 1 → @inner ℝ Pt _ u v = 0 →
    let D := B - a • u
    let Z := B + a • v
    let A := B - a • u + a • v
    let E := B + b • u
    let H := B - b • v
    let C := B + b • u - b • v
    let P := B + b • u + a • v
    let Q := B - a • u - b • v
    let sqAB := convexHull ℝ ({A, D, B, Z} : Set Pt)
    let sqBC := convexHull ℝ ({B, E, C, H} : Set Pt)
    let pAC := convexHull ℝ ({A, P, C, Q} : Set Pt)
    let rDH := convexHull ℝ ({D, B, H, Q} : Set Pt)
    let rDC := convexHull ℝ ({D, E, C, Q} : Set Pt)
    (dist A P = dist P C ∧ dist P C = dist C Q ∧ dist C Q = dist Q A ∧ ∠ A P C = Real.pi / 2) ∧
    area sqAB / area rDH = area rDH / area sqBC ∧
    area pAC / area rDC = area rDC / area sqBC

/-- X.54 – X.59: area contained by a rational line `σ` and a binomial of order `k` (relative to `σ`). -/
def SideOfArea (k : ℕ) : Prop :=
  ∀ ρ > 0, ∀ σ w : ℝ, RatLine ρ σ → BinOrd ρ σ k w → IsAdd ρ k (Real.sqrt (σ * w))

def c16 : Prop := SideOfArea 1
def c17 : Prop := SideOfArea 2
def c18 : Prop := SideOfArea 3
def c19 : Prop := SideOfArea 4
def c20 : Prop := SideOfArea 5
def c21 : Prop := SideOfArea 6

/-- Lemma after X.59. -/
def c22 : Prop := ∀ x y : ℝ, 0 < x → 0 < y → x ≠ y → x ^ 2 + y ^ 2 > 2 * (x * y)

/-- X.60 – X.65: the square on an irrational of kind `k` applied to a rational line `σ`. -/
def Applied (k : ℕ) : Prop :=
  ∀ ρ > 0, ∀ σ z : ℝ, RatLine ρ σ → IsAdd ρ k z → BinOrd ρ σ k (z ^ 2 / σ)

def c23 : Prop := Applied 1
def c24 : Prop := Applied 2
def c25 : Prop := Applied 3
def c26 : Prop := Applied 4
def c27 : Prop := Applied 5
def c28 : Prop := Applied 6

/-- X.66 (order relative to the assigned rational line `ρ`). -/
def c29 : Prop :=
  ∀ ρ > 0, ∀ z z' : ℝ, IsAdd ρ 1 z → 0 < z' → CommLen z' z →
    IsAdd ρ 1 z' ∧ ∀ k, BinOrd ρ ρ k z → BinOrd ρ ρ k z'

/-- X.67 -/
def c30 : Prop :=
  ∀ ρ > 0, ∀ z z' : ℝ, (IsAdd ρ 2 z ∨ IsAdd ρ 3 z) → 0 < z' → CommLen z' z →
    (IsAdd ρ 2 z' ∨ IsAdd ρ 3 z') ∧ (IsAdd ρ 2 z → IsAdd ρ 2 z') ∧ (IsAdd ρ 3 z → IsAdd ρ 3 z')

/-- X.68 – X.70 ("commensurable" = in length, Def. X.1). -/
def CommKeeps (k : ℕ) : Prop :=
  ∀ ρ > 0, ∀ z z' : ℝ, IsAdd ρ k z → 0 < z' → CommLen z' z → IsAdd ρ k z'

def c31 : Prop := CommKeeps 4
def c32 : Prop := CommKeeps 5
def c33 : Prop := CommKeeps 6

/-- X.71 -/
def c34 : Prop :=
  ∀ ρ > 0, ∀ A B : ℝ, RatArea ρ A → MedArea ρ B →
    let s := Real.sqrt (A + B)
    IsAdd ρ 1 s ∨ IsAdd ρ 2 s ∨ IsAdd ρ 4 s ∨ IsAdd ρ 5 s

/-- X.72 -/
def c35 : Prop :=
  ∀ ρ > 0, ∀ A B : ℝ, MedArea ρ A → MedArea ρ B → ¬ CommA A B →
    let s := Real.sqrt (A + B)
    IsAdd ρ 3 s ∨ IsAdd ρ 6 s

/-- Note after X.72: the conclusion and every premise given with "since". -/
def c36 : Prop :=
  ∀ ρ > 0,
    -- the medial and the six irrationals are all different
    (∀ z k, MedLine ρ z → ¬ IsAdd ρ k z) ∧ (∀ z i j, IsAdd ρ i z → IsAdd ρ j z → i = j) ∧
    -- square on a medial applied to a rational line: rational breadth, incommensurable in length with it
    (∀ σ z, RatLine ρ σ → MedLine ρ z → RatLine ρ (z ^ 2 / σ) ∧ ¬ CommLen (z ^ 2 / σ) σ) ∧
    -- square on the k-th irrational applied to a rational line: the k-th binomial
    (∀ σ z k, RatLine ρ σ → IsAdd ρ k z → BinOrd ρ σ k (z ^ 2 / σ)) ∧
    -- the breadths differ from the first (rational) and from one another (order)
    (∀ σ w k, RatLine ρ σ → BinOrd ρ σ k w → ¬ RatLine ρ w) ∧
    (∀ σ w i j, RatLine ρ σ → BinOrd ρ σ i w → BinOrd ρ σ j w → i = j)

/-- X.73 -/
def c37 : Prop :=
  ∀ ρ > 0, ∀ x y : ℝ, RatLine ρ x → RatLine ρ y → y < x → CommSqOnly y x → IrrLine ρ (x - y)

/-- X.74 -/
def c38 : Prop :=
  ∀ ρ > 0, ∀ x y : ℝ, MedLine ρ x → MedLine ρ y → y < x → CommSqOnly y x → RatArea ρ (y * x) →
    IrrLine ρ (x - y)

/-- X.75 -/
def c39 : Prop :=
  ∀ ρ > 0, ∀ x y : ℝ, MedLine ρ x → MedLine ρ y → y < x → CommSqOnly y x → MedArea ρ (y * x) →
    IrrLine ρ (x - y)

/-- X.76 -/
def c40 : Prop :=
  ∀ ρ > 0, ∀ x y : ℝ, 0 < y → y < x → ¬ CommSq y x → RatArea ρ (x ^ 2 + y ^ 2) → MedArea ρ (x * y) →
    IrrLine ρ (x - y)

/-- X.77 -/
def c41 : Prop :=
  ∀ ρ > 0, ∀ x y : ℝ, 0 < y → y < x → ¬ CommSq y x → MedArea ρ (x ^ 2 + y ^ 2) →
    RatArea ρ (2 * (x * y)) → IrrLine ρ (x - y)

/-- X.78 -/
def c42 : Prop :=
  ∀ ρ > 0, ∀ x y : ℝ, 0 < y → y < x → ¬ CommSq y x → MedArea ρ (x ^ 2 + y ^ 2) →
    MedArea ρ (2 * (x * y)) → ¬ CommA (x ^ 2 + y ^ 2) (2 * (x * y)) → IrrLine ρ (x - y)

/-- Subtractive irrationals X.73 – X.78 (`z = x - y`, `y` the part subtracted). -/
def IsApotome (ρ z : ℝ) : Prop :=
  ∃ x y, RatLine ρ x ∧ RatLine ρ y ∧ y < x ∧ CommSqOnly y x ∧ z = x - y
def IsMedApo1 (ρ z : ℝ) : Prop :=
  ∃ x y, MedLine ρ x ∧ MedLine ρ y ∧ y < x ∧ CommSqOnly y x ∧ RatArea ρ (y * x) ∧ z = x - y
def IsMedApo2 (ρ z : ℝ) : Prop :=
  ∃ x y, MedLine ρ x ∧ MedLine ρ y ∧ y < x ∧ CommSqOnly y x ∧ MedArea ρ (y * x) ∧ z = x - y
def IsMinor (ρ z : ℝ) : Prop :=
  ∃ x y, 0 < y ∧ y < x ∧ ¬ CommSq y x ∧ RatArea ρ (x ^ 2 + y ^ 2) ∧ MedArea ρ (x * y) ∧ z = x - y
def IsRatMedWhole (ρ z : ℝ) : Prop :=
  ∃ x y, 0 < y ∧ y < x ∧ ¬ CommSq y x ∧ MedArea ρ (x ^ 2 + y ^ 2) ∧ RatArea ρ (2 * (x * y)) ∧ z = x - y
def IsMedMedWhole (ρ z : ℝ) : Prop :=
  ∃ x y, 0 < y ∧ y < x ∧ ¬ CommSq y x ∧ MedArea ρ (x ^ 2 + y ^ 2) ∧ MedArea ρ (2 * (x * y)) ∧
    ¬ CommA (x ^ 2 + y ^ 2) (2 * (x * y)) ∧ z = x - y

/-- X.79 – X.84: given the kind of `z`, at most one annex `y` with the stated conditions (whole `z + y`). -/
def OneAnnex (Kind : ℝ → ℝ → Prop) (Ann : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ ρ > 0, ∀ z : ℝ, Kind ρ z → ∀ y₁ y₂ : ℝ, Ann ρ z y₁ → Ann ρ z y₂ → y₁ = y₂

def c43 : Prop := OneAnnex IsApotome
  (fun ρ z y => RatLine ρ y ∧ CommSqOnly y (z + y))
def c44 : Prop := OneAnnex IsMedApo1
  (fun ρ z y => MedLine ρ y ∧ CommSqOnly y (z + y) ∧ RatArea ρ (y * (z + y)))
def c45 : Prop := OneAnnex IsMedApo2
  (fun ρ z y => MedLine ρ y ∧ CommSqOnly y (z + y) ∧ MedArea ρ (y * (z + y)))
def c46 : Prop := OneAnnex IsMinor
  (fun ρ z y => 0 < y ∧ ¬ CommSq y (z + y) ∧ RatArea ρ ((z + y) ^ 2 + y ^ 2) ∧
    MedArea ρ (2 * ((z + y) * y)))
def c47 : Prop := OneAnnex IsRatMedWhole
  (fun ρ z y => 0 < y ∧ ¬ CommSq y (z + y) ∧ MedArea ρ ((z + y) ^ 2 + y ^ 2) ∧
    RatArea ρ (2 * ((z + y) * y)))
def c48 : Prop := OneAnnex IsMedMedWhole
  (fun ρ z y => 0 < y ∧ ¬ CommSq y (z + y) ∧ MedArea ρ ((z + y) ^ 2 + y ^ 2) ∧
    MedArea ρ (2 * ((z + y) * y)) ∧ ¬ CommA (2 * ((z + y) * y)) ((z + y) ^ 2 + y ^ 2))

def c49 : Prop := Findable (fun ρ w => ApoOrd ρ ρ 1 w)
def c50 : Prop := Findable (fun ρ w => ApoOrd ρ ρ 2 w)

end OldestOpen.Listed.r2u10.Blind
