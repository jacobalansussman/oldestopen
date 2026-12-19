import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Blind statements for unit r3u01 (Euclid, *Elements* X.87 – X.115, XI.1 – XI.19)

Conventions (not fixed by the rules):
- Book X: a line is a positive real (its length); the square on `x` is `x ^ 2`, the rectangle on `x, y` is
  `x * y`. `ρ > 0` is the assigned rational line (Def. X.3), a free parameter.
- Commensurable in length: `x = q * y`, `q : ℚ`; in square: `x ^ 2 = q * y ^ 2`. Unqualified "commensurable"
  of lines is in length (Def. X.1). Areas are commensurable when `A = q * B`.
- Rational line: commensurable in square with `ρ`; irrational: not. Rational area: commensurable with `ρ ^ 2`.
  Medial area (X.21): rectangle on rational lines commensurable in square only; medial line: its square medial.
- Additive irrationals X.36 – X.41: `IsAdd ρ k`; subtractive irrationals X.73 – X.78: `IsSub ρ k` (`k = 1`
  apotome, `2` first apotome of a medial, `3` second apotome of a medial, `4` minor, `5` the line making with a
  rational area a medial whole, `6` the line making with a medial area a medial whole), `z = x - y`, `y < x`,
  the terms satisfying the conditions of the corresponding additive kind.
- Orders of apotomes (Def. X.III): relative to a rational line `σ`. In X.91 – X.102 `σ` is the rational line
  containing the area / receiving the application (as in the proofs); in X.87 – X.90, X.103, X.104, X.112,
  X.113 the order is relative to `ρ`.
- "To find" (X.87 – X.90): from a given rational line `PQ` two straight-edge-and-compass constructible points
  whose distance is a line of the kind (relative to `ρ = dist P Q`).
- X.115: kinds of the new irrationals are fixed by the proof: kind 0 is the medial, a line is of kind `n + 1` when
  its square applied to some rational line gives a breadth of kind `n`. "None the same as any preceding": not
  rational, not any of the twelve binomial/apotome kinds, not of any earlier kind.
- Book XI: space is `E3`; a plane is an affine subspace with 2-dimensional direction, a straight line one with
  1-dimensional direction; finite segments are `segment ℝ`. Line at right angles to a plane (Def. XI.3): meets it
  and is orthogonal to every line in it. Plane at right angles to a plane (Def. XI.4): they cut, and the lines in
  the first plane at right angles to the common section are at right angles to the second. Parallel planes
  (Def. XI.8): they do not meet. Parallel lines (Def. I.23): distinct lines with the same direction (equivalently
  coplanar and not meeting).
- XI.10 (R8): the lines are parallel in the same sense (as in the proof's figure), else the angles are only equal
  or supplementary.
- Constructions in space (XI.11, XI.12): `Con3 S` is the closure of `S` under intersecting two constructed
  lines, a constructed line with a circle (centre constructed, radius a constructed distance, in the plane of the
  line and the centre), and two such circles in a plane through three constructed points. XI.12 follows the proof
  in using an arbitrary point taken off the plane.
-/

namespace OldestOpen.Listed.r3u01.Blind

open OldestOpen.Euclid EuclideanGeometry

/-! ## Book X -/

def CommLen (x y : ℝ) : Prop := ∃ q : ℚ, x = q * y
def CommSq (x y : ℝ) : Prop := ∃ q : ℚ, x ^ 2 = q * y ^ 2
def CommSqOnly (x y : ℝ) : Prop := CommSq x y ∧ ¬ CommLen x y
def CommA (A B : ℝ) : Prop := ∃ q : ℚ, A = q * B

def RatLine (ρ x : ℝ) : Prop := 0 < x ∧ CommSq x ρ
def IrrLine (ρ x : ℝ) : Prop := 0 < x ∧ ¬ CommSq x ρ
def RatArea (ρ A : ℝ) : Prop := 0 < A ∧ ∃ q : ℚ, A = q * ρ ^ 2
def MedArea (ρ A : ℝ) : Prop :=
  ∃ a b, RatLine ρ a ∧ RatLine ρ b ∧ CommSqOnly a b ∧ A = a * b
def MedLine (ρ x : ℝ) : Prop := 0 < x ∧ MedArea ρ (x ^ 2)

/-- Conditions on the two terms (X.36 – X.41, X.73 – X.78). -/
def TermCond (ρ : ℝ) : ℕ → ℝ → ℝ → Prop
  | 1, x, y => RatLine ρ x ∧ RatLine ρ y ∧ CommSqOnly x y
  | 2, x, y => MedLine ρ x ∧ MedLine ρ y ∧ CommSqOnly x y ∧ RatArea ρ (x * y)
  | 3, x, y => MedLine ρ x ∧ MedLine ρ y ∧ CommSqOnly x y ∧ MedArea ρ (x * y)
  | 4, x, y => 0 < x ∧ 0 < y ∧ ¬ CommSq x y ∧ RatArea ρ (x ^ 2 + y ^ 2) ∧ MedArea ρ (x * y)
  | 5, x, y => 0 < x ∧ 0 < y ∧ ¬ CommSq x y ∧ MedArea ρ (x ^ 2 + y ^ 2) ∧ RatArea ρ (2 * (x * y))
  | 6, x, y => 0 < x ∧ 0 < y ∧ ¬ CommSq x y ∧ MedArea ρ (x ^ 2 + y ^ 2) ∧ MedArea ρ (2 * (x * y)) ∧
      ¬ CommA (x ^ 2 + y ^ 2) (2 * (x * y))
  | _, _, _ => False

def IsAdd (ρ : ℝ) (k : ℕ) (z : ℝ) : Prop := ∃ x y, TermCond ρ k x y ∧ z = x + y
def IsSub (ρ : ℝ) (k : ℕ) (z : ℝ) : Prop := ∃ x y, TermCond ρ k x y ∧ y < x ∧ z = x - y

/-- Order conditions (Defs. X.II / X.III) for terms `x > y`, relative to the line `σ`. -/
def OrdCond (σ : ℝ) : ℕ → ℝ → ℝ → Prop
  | 1, x, y => CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ∧ CommLen x σ
  | 2, x, y => CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ∧ CommLen y σ
  | 3, x, y => CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ∧ ¬ CommLen x σ ∧ ¬ CommLen y σ
  | 4, x, y => ¬ CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ∧ CommLen x σ
  | 5, x, y => ¬ CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ∧ CommLen y σ
  | 6, x, y => ¬ CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ∧ ¬ CommLen x σ ∧ ¬ CommLen y σ
  | _, _, _ => False

/-- `w` is an apotome of order `k` relative to `σ`. -/
def ApoOrd (ρ σ : ℝ) (k : ℕ) (w : ℝ) : Prop :=
  ∃ x y, w = x - y ∧ y < x ∧ TermCond ρ 1 x y ∧ OrdCond σ k x y

def Findable (P : ℝ → ℝ → Prop) : Prop :=
  ∀ A B : Pt, A ≠ B → ∃ R S : Pt, Constructible {A, B} R ∧ Constructible {A, B} S ∧
    P (dist A B) (dist R S)

/-- X.87 – X.90 -/
def c01 : Prop := Findable (fun ρ w => ApoOrd ρ ρ 3 w)
def c02 : Prop := Findable (fun ρ w => ApoOrd ρ ρ 4 w)
def c03 : Prop := Findable (fun ρ w => ApoOrd ρ ρ 5 w)
def c04 : Prop := Findable (fun ρ w => ApoOrd ρ ρ 6 w)

/-- X.91 – X.96 -/
def SideOfArea (k : ℕ) : Prop :=
  ∀ ρ > 0, ∀ σ w : ℝ, RatLine ρ σ → ApoOrd ρ σ k w → IsSub ρ k (Real.sqrt (σ * w))

def c05 : Prop := SideOfArea 1
def c06 : Prop := SideOfArea 2
def c07 : Prop := SideOfArea 3
def c08 : Prop := SideOfArea 4
def c09 : Prop := SideOfArea 5
def c10 : Prop := SideOfArea 6

/-- X.97 – X.102 -/
def Applied (k : ℕ) : Prop :=
  ∀ ρ > 0, ∀ σ z : ℝ, RatLine ρ σ → IsSub ρ k z → ApoOrd ρ σ k (z ^ 2 / σ)

def c11 : Prop := Applied 1
def c12 : Prop := Applied 2
def c13 : Prop := Applied 3
def c14 : Prop := Applied 4
def c15 : Prop := Applied 5
def c16 : Prop := Applied 6

/-- X.103 -/
def c17 : Prop :=
  ∀ ρ > 0, ∀ z z' : ℝ, IsSub ρ 1 z → 0 < z' → CommLen z' z →
    IsSub ρ 1 z' ∧ ∀ k, ApoOrd ρ ρ k z → ApoOrd ρ ρ k z'

/-- X.104 -/
def c18 : Prop :=
  ∀ ρ > 0, ∀ z z' : ℝ, (IsSub ρ 2 z ∨ IsSub ρ 3 z) → 0 < z' → CommLen z' z →
    (IsSub ρ 2 z' ∨ IsSub ρ 3 z') ∧ (IsSub ρ 2 z → IsSub ρ 2 z') ∧ (IsSub ρ 3 z → IsSub ρ 3 z')

/-- X.105 – X.107 -/
def CommKeeps (k : ℕ) : Prop :=
  ∀ ρ > 0, ∀ z z' : ℝ, IsSub ρ k z → 0 < z' → CommLen z' z → IsSub ρ k z'

def c19 : Prop := CommKeeps 4
def c20 : Prop := CommKeeps 5
def c21 : Prop := CommKeeps 6

/-- X.108 -/
def c22 : Prop :=
  ∀ ρ > 0, ∀ A B : ℝ, RatArea ρ A → MedArea ρ B → B < A →
    IsSub ρ 1 (Real.sqrt (A - B)) ∨ IsSub ρ 4 (Real.sqrt (A - B))

/-- X.109 -/
def c23 : Prop :=
  ∀ ρ > 0, ∀ A B : ℝ, MedArea ρ A → RatArea ρ B → B < A →
    IsSub ρ 2 (Real.sqrt (A - B)) ∨ IsSub ρ 5 (Real.sqrt (A - B))

/-- X.110 -/
def c24 : Prop :=
  ∀ ρ > 0, ∀ A B : ℝ, MedArea ρ A → MedArea ρ B → ¬ CommA B A → B < A →
    IsSub ρ 3 (Real.sqrt (A - B)) ∨ IsSub ρ 6 (Real.sqrt (A - B))

/-- X.111 -/
def c25 : Prop := ∀ ρ > 0, ∀ z : ℝ, IsSub ρ 1 z → ¬ IsAdd ρ 1 z

/-- Note after X.111 (the cited enunciation only). -/
def c26 : Prop :=
  ∀ ρ > 0, (∀ z k, MedLine ρ z → ¬ IsSub ρ k z) ∧ (∀ z i j, IsSub ρ i z → IsSub ρ j z → i = j)

/-- X.112 -/
def c27 : Prop :=
  ∀ ρ > 0, ∀ σ x y : ℝ, RatLine ρ σ → TermCond ρ 1 x y → y < x →
    ∃ x' y', σ ^ 2 / (x + y) = x' - y' ∧ y' < x' ∧ TermCond ρ 1 x' y' ∧
      CommLen x' x ∧ CommLen y' y ∧ x' / y' = x / y ∧ ∀ k, OrdCond ρ k x y → OrdCond ρ k x' y'

/-- X.113 -/
def c28 : Prop :=
  ∀ ρ > 0, ∀ σ x y : ℝ, RatLine ρ σ → TermCond ρ 1 x y → y < x →
    ∃ x' y', σ ^ 2 / (x - y) = x' + y' ∧ y' < x' ∧ TermCond ρ 1 x' y' ∧
      CommLen x' x ∧ CommLen y' y ∧ x' / y' = x / y ∧ ∀ k, OrdCond ρ k x y → OrdCond ρ k x' y'

/-- X.114 -/
def c29 : Prop :=
  ∀ ρ > 0, ∀ x y x' y' : ℝ, TermCond ρ 1 x y → y < x → TermCond ρ 1 x' y' → y' < x' →
    CommLen x' x → CommLen y' y → x' / y' = x / y → RatLine ρ (Real.sqrt ((x - y) * (x' + y')))

/-- Porism after X.114 -/
def c30 : Prop := ∀ ρ > 0, ∃ a b : ℝ, IrrLine ρ a ∧ IrrLine ρ b ∧ RatArea ρ (a * b)

/-- Kinds of the irrationals of X.115. -/
def NewKind (ρ : ℝ) : ℕ → ℝ → Prop
  | 0, z => MedLine ρ z
  | n + 1, z => 0 < z ∧ ∃ σ, RatLine ρ σ ∧ NewKind ρ n (z ^ 2 / σ)

/-- X.115 -/
def c31 : Prop :=
  ∀ ρ > 0, ∀ σ A : ℝ, RatLine ρ σ → MedLine ρ A → ∀ x : ℕ → ℝ, x 0 = A →
    (∀ n, x (n + 1) = Real.sqrt (σ * x n)) →
    Function.Injective x ∧
    ∀ n ≥ 1, IrrLine ρ (x n) ∧ (∀ k, ¬ IsAdd ρ k (x n) ∧ ¬ IsSub ρ k (x n)) ∧
      ∀ m < n, ¬ NewKind ρ m (x n)

/-! ## Book XI -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- inner product -/
noncomputable def ip (u v : E3) : ℝ := @inner ℝ E3 _ u v

def IsPlane (P : AffineSubspace ℝ E3) : Prop := Module.finrank ℝ P.direction = 2
def IsLine (L : AffineSubspace ℝ E3) : Prop := Module.finrank ℝ L.direction = 1

/-- Def. XI.3 -/
def PerpTo (L P : AffineSubspace ℝ E3) : Prop :=
  (∃ x, x ∈ L ∧ x ∈ P) ∧ ∀ u ∈ L.direction, ∀ v ∈ P.direction, ip (u) (v) = 0

/-- Def. XI.4 -/
def PlanePerp (Q P : AffineSubspace ℝ E3) : Prop :=
  Q ≠ P ∧ (∃ x, x ∈ Q ∧ x ∈ P) ∧
    ∀ u ∈ Q.direction, (∀ w ∈ (Q ⊓ P).direction, ip (u) (w) = 0) → ∀ v ∈ P.direction, ip (u) (v) = 0

/-- Parallel straight lines -/
def ParLines (L M : AffineSubspace ℝ E3) : Prop :=
  IsLine L ∧ IsLine M ∧ L ≠ M ∧ L.Parallel M

/-- Constructions in space. -/
inductive Con3 (S : Set E3) : E3 → Prop
  | base {p} : p ∈ S → Con3 S p
  | lineLine {a b c d p} : Con3 S a → Con3 S b → Con3 S c → Con3 S d → a ≠ b → c ≠ d →
      affineSpan ℝ {a, b} ≠ affineSpan ℝ {c, d} → p ∈ affineSpan ℝ {a, b} → p ∈ affineSpan ℝ {c, d} →
      Con3 S p
  | lineCircle {a b c d e p} : Con3 S a → Con3 S b → Con3 S c → Con3 S d → Con3 S e → a ≠ b →
      p ∈ affineSpan ℝ {a, b} → dist p c = dist d e → Con3 S p
  | circleCircle {c₁ c₂ f d₁ e₁ d₂ e₂ p} : Con3 S c₁ → Con3 S c₂ → Con3 S f → Con3 S d₁ → Con3 S e₁ →
      Con3 S d₂ → Con3 S e₂ → ¬ Collinear ℝ {c₁, c₂, f} → p ∈ affineSpan ℝ {c₁, c₂, f} →
      dist p c₁ = dist d₁ e₁ → dist p c₂ = dist d₂ e₂ → Con3 S p

/-- XI.1 -/
def c32 : Prop :=
  ∀ P : AffineSubspace ℝ E3, IsPlane P → ∀ p q : E3, p ≠ q → ∀ a ∈ segment ℝ p q, ∀ b ∈ segment ℝ p q,
    a ≠ b → segment ℝ a b ⊆ P → segment ℝ p q ⊆ P

/-- XI.2 -/
def c33 : Prop :=
  (∀ a b c d e : E3, a ≠ b → c ≠ d → ¬ Collinear ℝ {a, b, c, d} → e ∈ openSegment ℝ a b →
    e ∈ openSegment ℝ c d →
    ∃ P : AffineSubspace ℝ E3, IsPlane P ∧ segment ℝ a b ⊆ P ∧ segment ℝ c d ⊆ P) ∧
  (∀ a b c : E3, ¬ Collinear ℝ {a, b, c} →
    ∃ P : AffineSubspace ℝ E3, IsPlane P ∧ convexHull ℝ {a, b, c} ⊆ P)

/-- XI.3 -/
def c34 : Prop :=
  ∀ P Q : AffineSubspace ℝ E3, IsPlane P → IsPlane Q → P ≠ Q → (∃ x, x ∈ P ∧ x ∈ Q) → IsLine (P ⊓ Q)

/-- XI.4 -/
def c35 : Prop :=
  ∀ O E A C : E3, A ≠ O → C ≠ O → E ≠ O → ¬ Collinear ℝ {A, O, C} →
    ip (E - O) (A - O) = 0 → ip (E - O) (C - O) = 0 →
    PerpTo (affineSpan ℝ {O, E}) (affineSpan ℝ {O, A, C})

/-- XI.5 -/
def c36 : Prop :=
  ∀ O A B C D : E3, A ≠ O → B ≠ O → C ≠ O → D ≠ O →
    ip (A - O) (B - O) = 0 → ip (A - O) (C - O) = 0 → ip (A - O) (D - O) = 0 → Coplanar ℝ {O, B, C, D}

/-- XI.6 -/
def c37 : Prop :=
  ∀ P L M : AffineSubspace ℝ E3, IsPlane P → IsLine L → IsLine M → L ≠ M → PerpTo L P → PerpTo M P →
    ParLines L M

/-- XI.7 -/
def c38 : Prop :=
  ∀ L M : AffineSubspace ℝ E3, ParLines L M → ∀ a ∈ L, ∀ b ∈ M,
    ∃ P : AffineSubspace ℝ E3, IsPlane P ∧ L ≤ P ∧ M ≤ P ∧ segment ℝ a b ⊆ P

/-- XI.8 -/
def c39 : Prop :=
  ∀ P L M : AffineSubspace ℝ E3, IsPlane P → ParLines L M → PerpTo L P → PerpTo M P

/-- XI.9 -/
def c40 : Prop :=
  ∀ L M N : AffineSubspace ℝ E3, ParLines L N → ParLines M N →
    ¬ (∃ P : AffineSubspace ℝ E3, IsPlane P ∧ L ≤ P ∧ M ≤ P ∧ N ≤ P) → ParLines L M

/-- XI.10 -/
def c41 : Prop :=
  ∀ A B C D E F : E3, ¬ Collinear ℝ {A, B, C} → ¬ Coplanar ℝ {A, B, C, D, E, F} →
    (∃ s : ℝ, 0 < s ∧ A - B = s • (D - E)) → (∃ t : ℝ, 0 < t ∧ C - B = t • (F - E)) →
    ∠ A B C = ∠ D E F

/-- XI.11 -/
def c42 : Prop :=
  ∀ A B C D : E3, ¬ Collinear ℝ {B, C, D} → A ∉ affineSpan ℝ {B, C, D} →
    ∃ F, Con3 {A, B, C, D} F ∧ F ∈ affineSpan ℝ {B, C, D} ∧
      ∀ v ∈ (affineSpan ℝ {B, C, D}).direction, ip (A - F) (v) = 0

/-- XI.12 -/
def c43 : Prop :=
  ∀ A B C D E : E3, ¬ Collinear ℝ {B, C, D} → A ∈ affineSpan ℝ {B, C, D} → E ∉ affineSpan ℝ {B, C, D} →
    ∃ F, Con3 {A, B, C, D, E} F ∧ F ≠ A ∧
      ∀ v ∈ (affineSpan ℝ {B, C, D}).direction, ip (F - A) (v) = 0

/-- XI.13 -/
def c44 : Prop :=
  ∀ P : AffineSubspace ℝ E3, IsPlane P → ∀ A X Y : E3, A ∈ P → X ∉ P → Y ∉ P →
    Disjoint (segment ℝ X Y) (P : Set E3) →
    PerpTo (affineSpan ℝ {A, X}) P → PerpTo (affineSpan ℝ {A, Y}) P →
    affineSpan ℝ {A, X} = affineSpan ℝ {A, Y}

/-- XI.14 -/
def c45 : Prop :=
  ∀ L P Q : AffineSubspace ℝ E3, IsLine L → IsPlane P → IsPlane Q → P ≠ Q → PerpTo L P → PerpTo L Q →
    Disjoint (P : Set E3) Q

/-- XI.15 -/
def c46 : Prop :=
  ∀ A B C D E F : E3, ¬ Collinear ℝ {A, B, C} → ¬ Collinear ℝ {D, E, F} →
    ParLines (affineSpan ℝ {A, B}) (affineSpan ℝ {D, E}) →
    ParLines (affineSpan ℝ {B, C}) (affineSpan ℝ {E, F}) → E ∉ affineSpan ℝ {A, B, C} →
    Disjoint (affineSpan ℝ {A, B, C} : Set E3) (affineSpan ℝ {D, E, F})

/-- XI.16 -/
def c47 : Prop :=
  ∀ P Q R : AffineSubspace ℝ E3, IsPlane P → IsPlane Q → IsPlane R → Disjoint (P : Set E3) Q →
    (∃ x, x ∈ P ∧ x ∈ R) → (∃ x, x ∈ Q ∧ x ∈ R) → ParLines (P ⊓ R) (Q ⊓ R)

/-- XI.17 -/
def c48 : Prop :=
  ∀ P₁ P₂ P₃ : AffineSubspace ℝ E3, IsPlane P₁ → IsPlane P₂ → IsPlane P₃ →
    Disjoint (P₁ : Set E3) P₂ → Disjoint (P₂ : Set E3) P₃ → Disjoint (P₁ : Set E3) P₃ →
    ∀ A X B C Y D : E3, A ∈ P₁ → X ∈ P₂ → B ∈ P₃ → C ∈ P₁ → Y ∈ P₂ → D ∈ P₃ →
    Collinear ℝ {A, X, B} → Collinear ℝ {C, Y, D} →
    dist A X / dist X B = dist C Y / dist Y D

/-- XI.18 -/
def c49 : Prop :=
  ∀ L P : AffineSubspace ℝ E3, IsLine L → IsPlane P → PerpTo L P →
    ∀ Q : AffineSubspace ℝ E3, IsPlane Q → L ≤ Q → PlanePerp Q P

/-- XI.19 -/
def c50 : Prop :=
  ∀ P Q R : AffineSubspace ℝ E3, IsPlane P → IsPlane Q → IsPlane R → Q ≠ R → (∃ x, x ∈ Q ∧ x ∈ R) →
    PlanePerp Q P → PlanePerp R P → PerpTo (Q ⊓ R) P

end OldestOpen.Listed.r3u01.Blind
