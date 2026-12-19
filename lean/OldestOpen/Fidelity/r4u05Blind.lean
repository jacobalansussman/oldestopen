import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r4u05, independent (blind) statements

Conventions not fixed by the rules:

* Apollonius, *Cutting off of a Ratio* II (Halley's Latin). Two given lines meet at `M`; the given point `Γ` is
  on the first and `Z` on the second (in the Anakephalaiosis the first given point is called `E`; we still call it
  `Γ`). Every point of the plane is `M + p•(Γ - M) + q•(Z - M)`; the given point `H` has coordinates `(p, q)`.
  A line through `H` meets the first line in `A = M + a•(Γ - M)` and the second in `B = M + b•(Z - M)`; it cuts off
  the ratio `ZB : ΓA`. The cases ("modi") are told apart by where `A` and `B` fall, read off from the text's
  descriptions and the limits it gives (the figures are not in our text):
  - Locus 13: `0 < p`, `0 < q`, and `HZ` meets the first line between `M` and `Γ` (`p + q < 1`).
    Case 5: `A` beyond `M` from `Γ` (`a < 0`), `B` between `M` and `Z`.
  - Locus 14: the parallel through `H` to `MZ` falls short of `Γ` (`0 < p < 1`), the parallel to `MΓ` beyond `Z`
    (`1 < q`); `Θ` = meet of `HZ` with the first line, at `aΘ = -p/(q-1)`; `E` = foot of the first parallel (`a = p`).
    Case 1: `1 < a`, `q < b`; case 2: `p < a < 1`, `q < b`; case 3: `0 < a < p`, `b < 0`;
    case 4: `aΘ < a < 0`, `0 < b < 1`; case 5: `a < aΘ`, `1 < b < q`.
  - Anakephalaiosis: both parallels through `H` fall beyond the given points (`1 < p`, `1 < q`); `N` = meet of
    `HZ` with the first line (`aN = -p/(q-1)`). Case 1: `p < a`, `q < b`; case 2: `1 < a < p`, `b < 0`;
    case 3: `0 < a < 1`, `b < 0`; case 4: `a < 0`, `0 < b < 1`; case 5: `a < aN`, `1 < b < q`.
  In Locus 14, cases 2 and 5, the text phrases the extremal ratio through the auxiliary ratio `ΘK : ΓA`
  (`ΘK ∥ MZ`), which is a fixed multiple of `ZB : ΓA`; we state the extremum for `ZB : ΓA`.
  A given ratio is given as `dist n₁ n₂ / dist o₁ o₂`; "given in position" (constructible) is relative to the data
  `{M, Γ, Z, H, n₁, n₂, o₁, o₂}`.
* Hero (via an-Nayrizi), Elements II: a "rectangle contained by" two lines and a "square on" a line are taken as
  products of lengths.
-/

namespace OldestOpen.Listed.r4u05.Blind

open OldestOpen.Euclid EuclideanGeometry Real

/-! ## Apollonius, Cutting off of a Ratio II -/

/-- The point with parameter `a` on the line `MΓ`. -/
def onL (M Γ : Pt) (a : ℝ) : Pt := M + a • (Γ - M)

/-- The line through `H` meeting the first line at parameter `a` and the second at parameter `b`. -/
def Through (M Γ Z H : Pt) (a b : ℝ) : Prop :=
  onL M Γ a ≠ onL M Z b ∧ Collinear ℝ {onL M Γ a, onL M Z b, H}

/-- The ratio `ZB : ΓA` cut off. -/
noncomputable def cut (M Γ Z : Pt) (a b : ℝ) : ℝ := dist Z (onL M Z b) / dist Γ (onL M Γ a)

/-- The frame: `M, Γ, Z` not on a line, `H = (p, q)`. -/
def Frame (M Γ Z H : Pt) (p q : ℝ) : Prop :=
  AffineIndependent ℝ ![M, Γ, Z] ∧ H = M + p • (Γ - M) + q • (Z - M)

/-- Data for a given ratio, and constructibility of the cutting line from all data. -/
def GivenRatio (n₁ n₂ o₁ o₂ : Pt) : Prop := n₁ ≠ n₂ ∧ o₁ ≠ o₂

def Data (M Γ Z H n₁ n₂ o₁ o₂ : Pt) : Set Pt := {M, Γ, Z, H, n₁, n₂, o₁, o₂}

def Loc13 (p q : ℝ) : Prop := 0 < p ∧ 0 < q ∧ p + q < 1
def Loc14 (p q : ℝ) : Prop := 0 < p ∧ p < 1 ∧ 1 < q
def Recap (p q : ℝ) : Prop := 1 < p ∧ 1 < q

/-- The point of the first line met by `HZ` (Locus 14 and the recapitulation). -/
noncomputable def aZ (p q : ℝ) : ℝ := -p / (q - 1)

def L13c5 (a b : ℝ) : Prop := a < 0 ∧ 0 < b ∧ b < 1
def L14c1 (q a b : ℝ) : Prop := 1 < a ∧ q < b
def L14c2 (p q a b : ℝ) : Prop := p < a ∧ a < 1 ∧ q < b
def L14c3 (p a b : ℝ) : Prop := 0 < a ∧ a < p ∧ b < 0
def L14c4 (p q a b : ℝ) : Prop := aZ p q < a ∧ a < 0 ∧ 0 < b ∧ b < 1
def L14c5 (p q a b : ℝ) : Prop := a < aZ p q ∧ 1 < b ∧ b < q
def Rc1 (p q a b : ℝ) : Prop := p < a ∧ q < b
def Rc2 (p a b : ℝ) : Prop := 1 < a ∧ a < p ∧ b < 0
def Rc3 (a b : ℝ) : Prop := 0 < a ∧ a < 1 ∧ b < 0
def Rc4 (a b : ℝ) : Prop := a < 0 ∧ 0 < b ∧ b < 1
def Rc5 (p q a b : ℝ) : Prop := a < aZ p q ∧ 1 < b ∧ b < q

/-- A constructible line through `H` of the given case cutting the given ratio. -/
def Solves (M Γ Z H n₁ n₂ o₁ o₂ : Pt) (case : ℝ → ℝ → Prop) : Prop :=
  ∃ a b, case a b ∧ Through M Γ Z H a b ∧ cut M Γ Z a b = dist n₁ n₂ / dist o₁ o₂ ∧
    Constructible (Data M Γ Z H n₁ n₂ o₁ o₂) (onL M Γ a) ∧
    Constructible (Data M Γ Z H n₁ n₂ o₁ o₂) (onL M Z b)

/-- Some line of the case cuts the given ratio. -/
def Cuts (M Γ Z H : Pt) (case : ℝ → ℝ → Prop) (k : ℝ) : Prop :=
  ∃ a b, case a b ∧ Through M Γ Z H a b ∧ cut M Γ Z a b = k

/-- The values of `a` of the lines of a case cutting ratio `k` (each line is fixed by `a`). -/
def solSet (M Γ Z H : Pt) (case : ℝ → ℝ → Prop) (k : ℝ) : Set ℝ :=
  {a | ∃ b, case a b ∧ Through M Γ Z H a b ∧ cut M Γ Z a b = k}

/-- c01. Locus 13, case 5: for a given ratio less than `ZM : MΓ` the line is given (constructible). -/
def c01 : Prop := ∀ (M Γ Z H n₁ n₂ o₁ o₂ : Pt) (p q : ℝ), Frame M Γ Z H p q → Loc13 p q →
  GivenRatio n₁ n₂ o₁ o₂ → dist n₁ n₂ / dist o₁ o₂ < dist Z M / dist M Γ →
  Solves M Γ Z H n₁ n₂ o₁ o₂ L13c5

/-- c02. Locus 13, case 5: the ratio cut off is less than `ZM : MΓ`. -/
def c02 : Prop := ∀ (M Γ Z H : Pt) (p q a b : ℝ), Frame M Γ Z H p q → Loc13 p q →
  L13c5 a b → Through M Γ Z H a b → cut M Γ Z a b < dist Z M / dist M Γ

/-- c03. Locus 14, case 1: no limits. -/
def c03 : Prop := ∀ (M Γ Z H n₁ n₂ o₁ o₂ : Pt) (p q : ℝ), Frame M Γ Z H p q → Loc14 p q →
  GivenRatio n₁ n₂ o₁ o₂ → Solves M Γ Z H n₁ n₂ o₁ o₂ (L14c1 q)

/-- c04. Locus 14, case 2: whenever the problem is possible the line is given (constructible). -/
def c04 : Prop := ∀ (M Γ Z H n₁ n₂ o₁ o₂ : Pt) (p q : ℝ), Frame M Γ Z H p q → Loc14 p q →
  GivenRatio n₁ n₂ o₁ o₂ → Cuts M Γ Z H (L14c2 p q) (dist n₁ n₂ / dist o₁ o₂) →
  Solves M Γ Z H n₁ n₂ o₁ o₂ (L14c2 p q)

/-- c05. Locus 14, case 2: with `ΘA` a mean proportional between `ΘΓ` and `ΘE`, the line `HA` cuts the least
ratio among the lines of this case, and a greater ratio is cut by two lines, one on each side of `HA`. -/
def c05 : Prop := ∀ (M Γ Z H : Pt) (p q a₀ : ℝ), Frame M Γ Z H p q → Loc14 p q →
  aZ p q < a₀ → (a₀ - aZ p q) ^ 2 = (1 - aZ p q) * (p - aZ p q) →
  ∃ b₀, L14c2 p q a₀ b₀ ∧ Through M Γ Z H a₀ b₀ ∧
    (∀ a b, L14c2 p q a b → Through M Γ Z H a b → a ≠ a₀ → cut M Γ Z a₀ b₀ < cut M Γ Z a b) ∧
    (∀ k, cut M Γ Z a₀ b₀ < k →
      (∃ a ∈ solSet M Γ Z H (L14c2 p q) k, a < a₀) ∧ (∃ a ∈ solSet M Γ Z H (L14c2 p q) k, a₀ < a))

/-- c06. Locus 14, case 3: for a given ratio greater than `ZM : MΓ` the line is given. -/
def c06 : Prop := ∀ (M Γ Z H n₁ n₂ o₁ o₂ : Pt) (p q : ℝ), Frame M Γ Z H p q → Loc14 p q →
  GivenRatio n₁ n₂ o₁ o₂ → dist Z M / dist M Γ < dist n₁ n₂ / dist o₁ o₂ →
  Solves M Γ Z H n₁ n₂ o₁ o₂ (L14c3 p)

/-- c07. Locus 14, case 3: the ratio cut off is greater than `ZM : MΓ`. -/
def c07 : Prop := ∀ (M Γ Z H : Pt) (p q a b : ℝ), Frame M Γ Z H p q → Loc14 p q →
  L14c3 p a b → Through M Γ Z H a b → dist Z M / dist M Γ < cut M Γ Z a b

/-- c08. Locus 14, case 4: for a given ratio less than `ZM : MΓ` the line is given. -/
def c08 : Prop := ∀ (M Γ Z H n₁ n₂ o₁ o₂ : Pt) (p q : ℝ), Frame M Γ Z H p q → Loc14 p q →
  GivenRatio n₁ n₂ o₁ o₂ → dist n₁ n₂ / dist o₁ o₂ < dist Z M / dist M Γ →
  Solves M Γ Z H n₁ n₂ o₁ o₂ (L14c4 p q)

/-- c09. Locus 14, case 4: the ratio cut off is less than `ZM : MΓ`. -/
def c09 : Prop := ∀ (M Γ Z H : Pt) (p q a b : ℝ), Frame M Γ Z H p q → Loc14 p q →
  L14c4 p q a b → Through M Γ Z H a b → cut M Γ Z a b < dist Z M / dist M Γ

/-- c10. Locus 14, case 5: whenever the problem is possible the line is given. -/
def c10 : Prop := ∀ (M Γ Z H n₁ n₂ o₁ o₂ : Pt) (p q : ℝ), Frame M Γ Z H p q → Loc14 p q →
  GivenRatio n₁ n₂ o₁ o₂ → Cuts M Γ Z H (L14c5 p q) (dist n₁ n₂ / dist o₁ o₂) →
  Solves M Γ Z H n₁ n₂ o₁ o₂ (L14c5 p q)

/-- c11. Locus 14, case 5: with `ΘB` (on the first line, beyond `Θ`) a mean proportional between `ΘΓ` and `ΘE`,
`HB` cuts the greatest ratio among the lines of this case; a smaller ratio is cut by two lines, one each side. -/
def c11 : Prop := ∀ (M Γ Z H : Pt) (p q a₀ : ℝ), Frame M Γ Z H p q → Loc14 p q →
  a₀ < aZ p q → (aZ p q - a₀) ^ 2 = (1 - aZ p q) * (p - aZ p q) →
  ∃ b₀, L14c5 p q a₀ b₀ ∧ Through M Γ Z H a₀ b₀ ∧
    (∀ a b, L14c5 p q a b → Through M Γ Z H a b → a ≠ a₀ → cut M Γ Z a b < cut M Γ Z a₀ b₀) ∧
    (∀ k, 0 < k → k < cut M Γ Z a₀ b₀ →
      (∃ a ∈ solSet M Γ Z H (L14c5 p q) k, a < a₀) ∧ (∃ a ∈ solSet M Γ Z H (L14c5 p q) k, a₀ < a))

/-- c12. Recapitulation, cases 1 and 2: case 1 has no limits; in case 2, with `NΘ` a mean proportional between
`NM` (`M` here the foot of the parallel, `a = p`) and `NE`, the line through `Θ` cuts the least ratio; an equal
ratio is cut by one line only, a less by none, a greater by two. -/
def c12 : Prop := ∀ (M Γ Z H : Pt) (p q : ℝ), Frame M Γ Z H p q → Recap p q →
  (∀ k, 0 < k → Cuts M Γ Z H (Rc1 p q) k) ∧
  ∀ a₀, aZ p q < a₀ → (a₀ - aZ p q) ^ 2 = (p - aZ p q) * (1 - aZ p q) →
    ∃ b₀, Rc2 p a₀ b₀ ∧ Through M Γ Z H a₀ b₀ ∧
      IsLeast {r | Cuts M Γ Z H (Rc2 p) r} (cut M Γ Z a₀ b₀) ∧
      (solSet M Γ Z H (Rc2 p) (cut M Γ Z a₀ b₀)).ncard = 1 ∧
      (∀ k, k < cut M Γ Z a₀ b₀ → solSet M Γ Z H (Rc2 p) k = ∅) ∧
      (∀ k, cut M Γ Z a₀ b₀ < k → (solSet M Γ Z H (Rc2 p) k).ncard = 2)

/-- c13. Recapitulation, cases 3 and 4: case 3 cuts ratios greater, case 4 less, than `ZM : ME`, and every such
given ratio is cut by a line of that case. -/
def c13 : Prop := ∀ (M Γ Z H : Pt) (p q : ℝ), Frame M Γ Z H p q → Recap p q →
  (∀ a b, Rc3 a b → Through M Γ Z H a b → dist Z M / dist M Γ < cut M Γ Z a b) ∧
  (∀ k, dist Z M / dist M Γ < k → Cuts M Γ Z H Rc3 k) ∧
  (∀ a b, Rc4 a b → Through M Γ Z H a b → cut M Γ Z a b < dist Z M / dist M Γ) ∧
  (∀ k, 0 < k → k < dist Z M / dist M Γ → Cuts M Γ Z H Rc4 k)

/-- c14. Recapitulation, case 5: with `NΘ` a mean proportional between `MN` and `NE` (`Θ` beyond `N`), `HΘ`
cuts the greatest ratio; an equal ratio is cut by one line only, a greater by none, a less by two. -/
def c14 : Prop := ∀ (M Γ Z H : Pt) (p q : ℝ), Frame M Γ Z H p q → Recap p q →
  ∀ a₀, a₀ < aZ p q → (aZ p q - a₀) ^ 2 = (p - aZ p q) * (1 - aZ p q) →
    ∃ b₀, Rc5 p q a₀ b₀ ∧ Through M Γ Z H a₀ b₀ ∧
      IsGreatest {r | Cuts M Γ Z H (Rc5 p q) r} (cut M Γ Z a₀ b₀) ∧
      (solSet M Γ Z H (Rc5 p q) (cut M Γ Z a₀ b₀)).ncard = 1 ∧
      (∀ k, cut M Γ Z a₀ b₀ < k → solSet M Γ Z H (Rc5 p q) k = ∅) ∧
      (∀ k, 0 < k → k < cut M Γ Z a₀ b₀ → (solSet M Γ Z H (Rc5 p q) k).ncard = 2)

/-! ## Hypsicles, polygonal numbers (quoted by Diophantus) -/

/-- The `n`-th polygonal number with `a` angles, built by gnomons: `P 1 = 1`, each new gnomon adds
`1 + (a - 2)·(side so far)`. -/
def polygonal (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => polygonal a n + (1 + (a - 2) * n)

/-- c30. Numbers from 1 in equal difference `d`: the sum of `n` of them is the polygonal number with `d + 2`
angles and side `n` (triangular for `d = 1`, square for `2`, pentagonal for `3`). -/
def c30 : Prop := ∀ d n : ℕ, 1 ≤ d → 1 ≤ n →
  ∑ i ∈ Finset.range n, (1 + i * d) = polygonal (d + 2) n

/-! ## Hero, in an-Nayrizi's commentary on Euclid -/

def Tri (a b c : Pt) : Prop := AffineIndependent ℝ ![a, b, c]

/-- c33. On a given line `ab` an isosceles triangle (two equal sides) can be constructed, by producing `ab`
equally both ways and drawing circles about `a` and `b`. -/
def c33 : Prop := ∀ a b : Pt, a ≠ b → ∃ g d z : Pt,
  Constructible {a, b} g ∧ Constructible {a, b} d ∧ Constructible {a, b} z ∧
  Sbtw ℝ g a b ∧ Sbtw ℝ a b d ∧ dist g a = dist a b ∧ dist b d = dist a b ∧
  dist z a = dist a d ∧ dist z b = dist b g ∧
  Tri a b z ∧ dist z a = dist z b ∧ dist z a ≠ dist a b

/-- c34. On a given line a scalene triangle with the given line shorter than one remaining side, longer than the
other. -/
def c34 : Prop := ∀ a b : Pt, a ≠ b → ∃ h : Pt, Constructible {a, b} h ∧ Tri a b h ∧
  dist a b < dist a h ∧ dist b h < dist a b

/-- c35. On a given line a scalene triangle with the given line shorter than each of the other sides. -/
def c35 : Prop := ∀ a b : Pt, a ≠ b → ∃ t : Pt, Constructible {a, b} t ∧ Tri a b t ∧
  dist a b < dist a t ∧ dist a b < dist b t ∧ dist a t ≠ dist b t

/-- c36. On a given line a scalene triangle with the given line longer than each of the other sides. -/
def c36 : Prop := ∀ a b : Pt, a ≠ b → ∃ z : Pt, Constructible {a, b} z ∧ Tri a b z ∧
  dist a z < dist a b ∧ dist b z < dist a b ∧ dist a z ≠ dist b z

/-- c37. Perpendicular at the endpoint `a` of `ab`: take `g` on `ab`, `gd ⊥ ab` with `gd = ag`, `de ⊥ gd`, the
bisector of angle `agd` meeting `de` at `e`; then `ae ⊥ ab`. -/
def c37 : Prop := ∀ a b : Pt, a ≠ b → ∃ g d e : Pt,
  Constructible {a, b} g ∧ Constructible {a, b} d ∧ Constructible {a, b} e ∧
  Sbtw ℝ a g b ∧ ∠ a g d = π / 2 ∧ dist g d = dist a g ∧ ∠ g d e = π / 2 ∧ ∠ a g e = ∠ e g d ∧
  ∠ e a b = π / 2

/-- c38. If the bisector `ad` of angle `bag` of triangle `abg` makes `gd > db`, then `ga > ab`. -/
def c38 : Prop := ∀ a b g d : Pt, Tri a b g → Sbtw ℝ b d g → ∠ b a d = ∠ d a g →
  dist d b < dist g d → dist a b < dist g a

/-- c39. Elements I.19: in triangle `abg`, if angle `abg` > angle `agb` then `ag > ab`. -/
def c39 : Prop := ∀ a b g : Pt, Tri a b g → ∠ a g b < ∠ a b g → dist a b < dist a g

/-- The two triangles `abg`, `dez` with `ab = de`, `ag = dz`, and angle `bag` greater than angle `edz`. -/
def Pair (a b g d e z : Pt) : Prop :=
  Tri a b g ∧ Tri d e z ∧ dist a b = dist d e ∧ dist a g = dist d z ∧ ∠ e d z < ∠ b a g

noncomputable def triArea (a b c : Pt) : ℝ := area (convexHull ℝ {a, b, c})

/-- c40. Included angles together equal to two right angles: the triangles are equal. -/
def c40 : Prop := ∀ a b g d e z : Pt, Pair a b g d e z → ∠ b a g + ∠ e d z = π →
  triArea a b g = triArea d e z

/-- c41. Together less than two right angles: the triangle with the greater angle is greater. -/
def c41 : Prop := ∀ a b g d e z : Pt, Pair a b g d e z → ∠ b a g + ∠ e d z < π →
  triArea d e z < triArea a b g

/-- c42. Together greater than two right angles: the triangle with the smaller angle is greater. -/
def c42 : Prop := ∀ a b g d e z : Pt, Pair a b g d e z → π < ∠ b a g + ∠ e d z →
  triArea a b g < triArea d e z

/-- c43. In triangle `abg`, `de ∥ bg` (`d` on `ab`, `e` on `ag`); the line from `a` to the midpoint `z` of `bg`
cuts `de` at `h`; then `dh = he`. -/
def c43 : Prop := ∀ a b g d e z h : Pt, Tri a b g → Sbtw ℝ a d b → Sbtw ℝ a e g →
  (line[ℝ, d, e]).Parallel line[ℝ, b, g] → z = midpoint ℝ b g → h ∈ line[ℝ, a, z] → h ∈ line[ℝ, d, e] →
  dist d h = dist h e

/-- c44. `ab ∥ gd`; `ad`, `bg`, `ez` (`e` on `ab`, `z` on `gd`) cross at `h` between the parallels. Then
`ah ≷ hd` according as `bh ≷ hg`; and if `gz = zd` then `ae = eb`. -/
def c44 : Prop := ∀ a b g d e z h : Pt, a ≠ b → g ≠ d → (line[ℝ, a, b]).Parallel line[ℝ, g, d] →
  line[ℝ, a, b] ≠ line[ℝ, g, d] → Sbtw ℝ a h d → Sbtw ℝ b h g → Sbtw ℝ e h z →
  e ∈ line[ℝ, a, b] → z ∈ line[ℝ, g, d] →
  (dist h d < dist a h → dist h g < dist b h) ∧ (dist a h = dist h d → dist b h = dist h g) ∧
  (dist a h < dist h d → dist b h < dist h g) ∧
  (dist g z = dist z d → dist a e = dist e b)

/-- c45. Parallelogram with opposite corners `a`, `b` (other corners `c`, `c'`); `h` inside, with
`h = a + s•(c - a) + t•(c' - a)`. If the two complements about `h` are equal, `a`, `h`, `b` are on a line. -/
def c45 : Prop := ∀ (a c c' b h : Pt) (s t : ℝ), Tri a c c' → b = c + c' - a →
  0 < s → s < 1 → 0 < t → t < 1 → h = a + s • (c - a) + t • (c' - a) →
  area ((fun x : ℝ × ℝ => a + x.1 • (c - a) + x.2 • (c' - a)) '' (Set.Icc s 1 ×ˢ Set.Icc 0 t)) =
    area ((fun x : ℝ × ℝ => a + x.1 • (c - a) + x.2 • (c' - a)) '' (Set.Icc 0 s ×ˢ Set.Icc t 1)) →
  Collinear ℝ {a, h, b}

/-- c46. Right angle at `a` in triangle `abg`; squares `abez` (`z` next to `a`) and `agth` (`t` next to `a`)
drawn outward. The lines `eg`, `hb` and the perpendicular from `a` to `bg` meet in one point. -/
def c46 : Prop := ∀ a b g e z h t : Pt, Tri a b g → ∠ b a g = π / 2 →
  ∠ z a b = π / 2 → dist a z = dist a b → e = b + (z - a) → (line[ℝ, a, b]).SOppSide z g →
  ∠ t a g = π / 2 → dist a t = dist a g → h = g + (t - a) → (line[ℝ, a, g]).SOppSide t b →
  ∃ m : Pt, m ∈ line[ℝ, e, g] ∧ m ∈ line[ℝ, h, b] ∧ @inner ℝ _ _ (m - a) (g - b) = 0

/-- c47. Converse of I.47: if the squares on `ab`, `bg` equal the square on `ag`, the angle `abg` is right. -/
def c47 : Prop := ∀ a b g : Pt, Tri a b g → dist a b ^ 2 + dist b g ^ 2 = dist a g ^ 2 → ∠ a b g = π / 2

/-- c48. Elements II.2: `g` on `ab`: `ab² = ab·bg + ab·ag`. -/
def c48 : Prop := ∀ a b g : Pt, Sbtw ℝ a g b →
  dist a b ^ 2 = dist a b * dist b g + dist a b * dist a g

/-- c49. Elements II.3: `ab·bg = ag·gb + gb²`. -/
def c49 : Prop := ∀ a b g : Pt, Sbtw ℝ a g b →
  dist a b * dist b g = dist a g * dist g b + dist g b ^ 2

/-- c50. Elements II.4: `ab² = ag² + gb² + 2·ag·gb`. -/
def c50 : Prop := ∀ a b g : Pt, Sbtw ℝ a g b →
  dist a b ^ 2 = dist a g ^ 2 + dist g b ^ 2 + 2 * (dist a g * dist g b)

end OldestOpen.Listed.r4u05.Blind
