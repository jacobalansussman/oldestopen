import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r2u03, independent statements (Euclid, *Data* 32–81)

Conventions.
* Plane `Pt`, `area` from `OldestOpen.Euclid.Basic`.
* "Given" (Data defs. 1–4) is read as *determined by the data*: a statement "if A, B are given then C is
  given" says that any two configurations (unprimed and primed) satisfying the hypotheses and agreeing in
  every given datum also agree in C. Objects given in position (points, lines) are fixed parameters shared by
  both configurations; a line "given in position" in a conclusion means both configurations yield the same line.
* A rectilinear figure is a strictly convex polygon `P : Fin (n+3) → Pt` (vertices in cyclic order); its
  `i`-th side is `P i P (i+1)`, its area the measure of its convex hull. "Given in form" (def. 3): two figures
  have the same form when their corresponding angles are equal and corresponding sides proportional
  (`SameForm`). A figure "on" a straight line has that line as its side `P 0 P 1`.
* "The triangle is given in form" as a conclusion: the triangles are similar under some vertex correspondence
  (`Similar3`), the triangle as a figure being given in form.
* A parallelogram `a b c d` (cyclic order) has `a, b, d` not collinear and `c - b = d - a`; its angle is the
  angle at `a`, its sides `ab`, `ad`. Its area is the measure of the convex hull of its vertices; likewise a
  triangle. Squares and rectangles on given segments that are not part of the figure are measured as
  `dist^2` and products of lengths.
* The angle that a straight line `XY` makes with a line through `p, q` is the unoriented angle between the
  vectors `Y - X` and `q - p`. In c02 "the angles" made with the parallels are the pair of supplementary
  angles, so the claim is that the angle is determined up to its supplement.
* c05, c07: the added line is attached at the end named in the proof (at the given point in c05, at the end on the first
  parallel in c07).
* c27, c28: the applied parallelogram is `A E F G` on `AE ⊂ AB` (resp. on `AE ⊃ AB`), the deficiency /
  excess the parallelogram on `EB` (resp. `BE`) sharing the side `EF`.
* c29: the gnomon is the difference between the parallelogram and a similar one about the same diagonal
  (image under a homothety centred at `A`); breadths `BE`, `DG`.
* c47: "a given figure" is read as a figure given in form (the proof uses only its form).
* c48: "equiangular" means the remaining angles agree in some order.
-/

namespace OldestOpen.Listed.r2u03.Blind

open EuclideanGeometry OldestOpen.Euclid

/-- Side `i` of a polygon. -/
noncomputable def side {n : ℕ} (P : Fin (n + 3) → Pt) (i : Fin (n + 3)) : ℝ := dist (P i) (P (i + 1))

/-- Angle at vertex `i` of a polygon. -/
noncomputable def vangle {n : ℕ} (P : Fin (n + 3) → Pt) (i : Fin (n + 3)) : ℝ := ∠ (P (i - 1)) (P i) (P (i + 1))

/-- Same form (Data def. 3): equal corresponding angles and proportional corresponding sides. -/
def SameForm {n : ℕ} (P Q : Fin (n + 3) → Pt) : Prop :=
  (∀ i, vangle P i = vangle Q i) ∧ ∃ k : ℝ, 0 < k ∧ ∀ i, side Q i = k * side P i

/-- Two triangles similar under some correspondence of vertices. -/
def Similar3 (P Q : Fin 3 → Pt) : Prop := ∃ σ : Equiv.Perm (Fin 3), SameForm (n := 0) P (Q ∘ σ)

/-- A strictly convex polygon. -/
def ConvexPoly {n : ℕ} (P : Fin (n + 3) → Pt) : Prop :=
  ∀ i, P i ≠ P (i + 1) ∧ ∀ j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
    (line[ℝ, P i, P (i + 1)]).SSameSide (P j) (P k)

/-- Area of a convex polygon. -/
noncomputable def polyArea {n : ℕ} (P : Fin (n + 3) → Pt) : ℝ := area (convexHull ℝ (Set.range P))

/-- A triangle. -/
def Tri (a b c : Pt) : Prop := AffineIndependent ℝ ![a, b, c]

noncomputable def triArea (a b c : Pt) : ℝ := area (convexHull ℝ {a, b, c})

/-- A parallelogram `a b c d`. -/
def Pgram (a b c d : Pt) : Prop := AffineIndependent ℝ ![a, b, d] ∧ c -ᵥ b = d -ᵥ a

noncomputable def pArea (a b c d : Pt) : ℝ := area (convexHull ℝ {a, b, c, d})

/-- Angle made by the straight line `XY` with the line through `p, q`. -/
noncomputable def dirAngle (X Y p q : Pt) : ℝ := InnerProductGeometry.angle (Y -ᵥ X) (q -ᵥ p)

/-- Two distinct parallel lines `p₁q₁`, `p₂q₂`. -/
def ParPair (p₁ q₁ p₂ q₂ : Pt) : Prop :=
  p₁ ≠ q₁ ∧ p₂ ≠ q₂ ∧ (line[ℝ, p₁, q₁]).Parallel (line[ℝ, p₂, q₂]) ∧ line[ℝ, p₁, q₁] ≠ line[ℝ, p₂, q₂]

/-- Data 32. -/
def c01 : Prop :=
  ∀ p₁ q₁ p₂ q₂ : Pt, ParPair p₁ q₁ p₂ q₂ →
  ∀ X Y X' Y' : Pt, X ∈ line[ℝ, p₁, q₁] → Y ∈ line[ℝ, p₂, q₂] → X' ∈ line[ℝ, p₁, q₁] →
    Y' ∈ line[ℝ, p₂, q₂] → dirAngle X Y p₁ q₁ = dirAngle X' Y' p₁ q₁ → dist X Y = dist X' Y'

/-- Data 33. -/
def c02 : Prop :=
  ∀ p₁ q₁ p₂ q₂ : Pt, ParPair p₁ q₁ p₂ q₂ →
  ∀ X Y X' Y' : Pt, X ∈ line[ℝ, p₁, q₁] → Y ∈ line[ℝ, p₂, q₂] → X' ∈ line[ℝ, p₁, q₁] →
    Y' ∈ line[ℝ, p₂, q₂] → dist X Y = dist X' Y' →
    dirAngle X Y p₁ q₁ = dirAngle X' Y' p₁ q₁ ∨ dirAngle X Y p₁ q₁ = Real.pi - dirAngle X' Y' p₁ q₁

/-- Data 34. -/
def c03 : Prop :=
  ∀ p₁ q₁ p₂ q₂ A : Pt, ParPair p₁ q₁ p₂ q₂ → A ∉ line[ℝ, p₁, q₁] → A ∉ line[ℝ, p₂, q₂] →
  ∀ X Y X' Y' : Pt, X ∈ line[ℝ, p₁, q₁] → Y ∈ line[ℝ, p₂, q₂] → X' ∈ line[ℝ, p₁, q₁] →
    Y' ∈ line[ℝ, p₂, q₂] → Collinear ℝ {A, X, Y} → Collinear ℝ {A, X', Y'} →
    dist A X / dist X Y = dist A X' / dist X' Y'

/-- Data 35. -/
def c04 : Prop :=
  ∀ p q A : Pt, p ≠ q → A ∉ line[ℝ, p, q] → ∀ r : ℝ, 0 < r →
  ∀ Y Z Y' Z' : Pt, Y ∈ line[ℝ, p, q] → Y' ∈ line[ℝ, p, q] → Sbtw ℝ A Z Y → Sbtw ℝ A Z' Y' →
    dist A Z / dist Z Y = r → dist A Z' / dist Z' Y' = r →
    AffineSubspace.mk' Z (line[ℝ, p, q]).direction = AffineSubspace.mk' Z' (line[ℝ, p, q]).direction

/-- Data 36. -/
def c05 : Prop :=
  ∀ p q A : Pt, p ≠ q → A ∉ line[ℝ, p, q] → ∀ r : ℝ, 0 < r →
  ∀ Y E Y' E' : Pt, Y ∈ line[ℝ, p, q] → Y' ∈ line[ℝ, p, q] → Sbtw ℝ E A Y → Sbtw ℝ E' A Y' →
    dist A E / dist A Y = r → dist A E' / dist A Y' = r →
    AffineSubspace.mk' E (line[ℝ, p, q]).direction = AffineSubspace.mk' E' (line[ℝ, p, q]).direction

/-- Data 37. -/
def c06 : Prop :=
  ∀ p₁ q₁ p₂ q₂ : Pt, ParPair p₁ q₁ p₂ q₂ → ∀ r : ℝ, 0 < r →
  ∀ X Y Z X' Y' Z' : Pt, X ∈ line[ℝ, p₁, q₁] → Y ∈ line[ℝ, p₂, q₂] → X' ∈ line[ℝ, p₁, q₁] →
    Y' ∈ line[ℝ, p₂, q₂] → Sbtw ℝ X Z Y → Sbtw ℝ X' Z' Y' →
    dist X Z / dist Z Y = r → dist X' Z' / dist Z' Y' = r →
    AffineSubspace.mk' Z (line[ℝ, p₁, q₁]).direction = AffineSubspace.mk' Z' (line[ℝ, p₁, q₁]).direction

/-- Data 38. -/
def c07 : Prop :=
  ∀ p₁ q₁ p₂ q₂ : Pt, ParPair p₁ q₁ p₂ q₂ → ∀ r : ℝ, 0 < r →
  ∀ X Y W X' Y' W' : Pt, X ∈ line[ℝ, p₁, q₁] → Y ∈ line[ℝ, p₂, q₂] → X' ∈ line[ℝ, p₁, q₁] →
    Y' ∈ line[ℝ, p₂, q₂] → Sbtw ℝ W X Y → Sbtw ℝ W' X' Y' →
    dist X W / dist X Y = r → dist X' W' / dist X' Y' = r →
    AffineSubspace.mk' W (line[ℝ, p₁, q₁]).direction = AffineSubspace.mk' W' (line[ℝ, p₁, q₁]).direction

/-- Data 39. -/
def c08 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' →
    dist a b = dist a' b' → dist b c = dist b' c' → dist c a = dist c' a' →
    Similar3 ![a, b, c] ![a', b', c']

/-- Data 40. -/
def c09 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' →
    ∠ b a c = ∠ b' a' c' → ∠ a b c = ∠ a' b' c' → ∠ a c b = ∠ a' c' b' →
    Similar3 ![a, b, c] ![a', b', c']

/-- Data 41. -/
def c10 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' →
    ∠ b a c = ∠ b' a' c' → dist a b / dist a c = dist a' b' / dist a' c' →
    Similar3 ![a, b, c] ![a', b', c']

/-- Data 42. -/
def c11 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' →
    dist a b / dist b c = dist a' b' / dist b' c' → dist b c / dist c a = dist b' c' / dist c' a' →
    dist c a / dist a b = dist c' a' / dist a' b' →
    Similar3 ![a, b, c] ![a', b', c']

/-- Data 43 (right angle at `a`, acute angle at `b`). -/
def c12 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' →
    ∠ b a c = Real.pi / 2 → ∠ b' a' c' = Real.pi / 2 →
    dist b a / dist b c = dist b' a' / dist b' c' →
    Similar3 ![a, b, c] ![a', b', c']

/-- Data 44 (given angle at `a`, sides about the angle at `b`). -/
def c13 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' →
    ∠ b a c = ∠ b' a' c' → dist b a / dist b c = dist b' a' / dist b' c' →
    Similar3 ![a, b, c] ![a', b', c']

/-- Data 45. -/
def c14 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' →
    ∠ b a c = ∠ b' a' c' →
    (dist a b + dist a c) / dist b c = (dist a' b' + dist a' c') / dist b' c' →
    Similar3 ![a, b, c] ![a', b', c']

/-- Data 46. -/
def c15 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' →
    ∠ b a c = ∠ b' a' c' →
    (dist b a + dist b c) / dist a c = (dist b' a' + dist b' c') / dist a' c' →
    Similar3 ![a, b, c] ![a', b', c']

/-- Data 47 (division by the diagonals from vertex `0`). -/
def c16 : Prop :=
  ∀ (n : ℕ) (P Q : Fin (n + 3) → Pt), ConvexPoly P → ConvexPoly Q → SameForm P Q →
    ∀ i : Fin (n + 3), 1 ≤ i.val → i.val ≤ n + 1 →
      SameForm (n := 0) ![P 0, P i, P (i + 1)] ![Q 0, Q i, Q (i + 1)]

/-- Data 48. -/
def c17 : Prop :=
  ∀ a b c d a' b' c' d' : Pt, Tri a b c → Tri a b d → Tri a' b' c' → Tri a' b' d' →
    SameForm (n := 0) ![a, b, c] ![a', b', c'] → SameForm (n := 0) ![a, b, d] ![a', b', d'] →
    triArea a b c / triArea a b d = triArea a' b' c' / triArea a' b' d'

/-- Data 49. -/
def c18 : Prop :=
  ∀ (n m : ℕ) (P P' : Fin (n + 3) → Pt) (Q Q' : Fin (m + 3) → Pt),
    ConvexPoly P → ConvexPoly P' → ConvexPoly Q → ConvexPoly Q' →
    P 0 = Q 0 → P 1 = Q 1 → P' 0 = Q' 0 → P' 1 = Q' 1 → SameForm P P' → SameForm Q Q' →
    polyArea P / polyArea Q = polyArea P' / polyArea Q'

/-- Data 50. -/
def c19 : Prop :=
  ∀ (n : ℕ) (P Q P' Q' : Fin (n + 3) → Pt),
    ConvexPoly P → ConvexPoly P' → ConvexPoly Q → ConvexPoly Q' → SameForm P Q → SameForm P' Q' →
    side P 0 / side Q 0 = side P' 0 / side Q' 0 →
    polyArea P / polyArea Q = polyArea P' / polyArea Q'

/-- Data 51. -/
def c20 : Prop :=
  ∀ (n m : ℕ) (P P' : Fin (n + 3) → Pt) (Q Q' : Fin (m + 3) → Pt),
    ConvexPoly P → ConvexPoly P' → ConvexPoly Q → ConvexPoly Q' → SameForm P P' → SameForm Q Q' →
    side P 0 / side Q 0 = side P' 0 / side Q' 0 →
    polyArea P / polyArea Q = polyArea P' / polyArea Q'

/-- Data 52. -/
def c21 : Prop :=
  ∀ (n : ℕ) (P P' : Fin (n + 3) → Pt), ConvexPoly P → ConvexPoly P' → SameForm P P' →
    side P 0 = side P' 0 → polyArea P = polyArea P'

/-- Data 53. -/
def c22 : Prop :=
  ∀ (n m : ℕ) (P P' : Fin (n + 3) → Pt) (Q Q' : Fin (m + 3) → Pt),
    ConvexPoly P → ConvexPoly P' → ConvexPoly Q → ConvexPoly Q' → SameForm P P' → SameForm Q Q' →
    ∀ i j, side P i / side Q j = side P' i / side Q' j →
    ∀ k l, side P k / side Q l = side P' k / side Q' l

/-- Data 54. -/
def c23 : Prop :=
  ∀ (n m : ℕ) (P P' : Fin (n + 3) → Pt) (Q Q' : Fin (m + 3) → Pt),
    ConvexPoly P → ConvexPoly P' → ConvexPoly Q → ConvexPoly Q' → SameForm P P' → SameForm Q Q' →
    polyArea P / polyArea Q = polyArea P' / polyArea Q' →
    ∀ k l, side P k / side Q l = side P' k / side Q' l

/-- Data 55. -/
def c24 : Prop :=
  ∀ (n : ℕ) (P P' : Fin (n + 3) → Pt), ConvexPoly P → ConvexPoly P' → SameForm P P' →
    polyArea P = polyArea P' → ∀ i, side P i = side P' i

/-- Data 56. -/
def c25 : Prop :=
  ∀ a b c d e f g h : Pt, Pgram a b c d → Pgram e f g h → ∠ d a b = ∠ h e f →
    ∀ X : ℝ, 0 < X → dist a d / X = pArea a b c d / pArea e f g h →
      dist a b / dist e f = dist e h / X

/-- Data 57. -/
def c26 : Prop :=
  ∀ a b c d a' b' c' d' : Pt, Pgram a b c d → Pgram a' b' c' d' →
    dist a b = dist a' b' → ∠ d a b = ∠ d' a' b' → pArea a b c d = pArea a' b' c' d' →
    dist a d = dist a' d'

/-- Data 58. -/
def c27 : Prop :=
  ∀ A B E F A' B' E' F' : Pt, Sbtw ℝ A E B → Sbtw ℝ A' E' B' → Tri E B F → Tri E' B' F' →
    SameForm (n := 1) ![E, B, ((F -ᵥ E) +ᵥ B), F] ![E', B', ((F' -ᵥ E') +ᵥ B'), F'] →
    dist A B = dist A' B' →
    pArea A E F ((F -ᵥ E) +ᵥ A) = pArea A' E' F' ((F' -ᵥ E') +ᵥ A') →
    dist E B = dist E' B' ∧ dist E F = dist E' F'

/-- Data 59. -/
def c28 : Prop :=
  ∀ A B E F A' B' E' F' : Pt, Sbtw ℝ A B E → Sbtw ℝ A' B' E' → Tri B E F → Tri B' E' F' →
    SameForm (n := 1) ![B, E, F, ((F -ᵥ E) +ᵥ B)] ![B', E', F', ((F' -ᵥ E') +ᵥ B')] →
    dist A B = dist A' B' →
    pArea A E F ((F -ᵥ E) +ᵥ A) = pArea A' E' F' ((F' -ᵥ E') +ᵥ A') →
    dist B E = dist B' E' ∧ dist E F = dist E' F'

/-- Data 60. -/
def c29 : Prop :=
  ∀ A B C D A' B' C' D' : Pt, Pgram A B C D → Pgram A' B' C' D' →
    SameForm (n := 1) ![A, B, C, D] ![A', B', C', D'] → pArea A B C D = pArea A' B' C' D' →
    ∀ t t' : ℝ,
      let E := AffineMap.lineMap A B t; let F := AffineMap.lineMap A C t; let G := AffineMap.lineMap A D t
      let E' := AffineMap.lineMap A' B' t'; let F' := AffineMap.lineMap A' C' t'
      let G' := AffineMap.lineMap A' D' t'
      -- increased
      ((1 < t → 1 < t' →
        area (convexHull ℝ {A, E, F, G} \ convexHull ℝ {A, B, C, D}) =
          area (convexHull ℝ {A', E', F', G'} \ convexHull ℝ {A', B', C', D'}) →
        dist B E = dist B' E' ∧ dist D G = dist D' G') ∧
      -- diminished
      (0 < t → t < 1 → 0 < t' → t' < 1 →
        area (convexHull ℝ {A, B, C, D} \ convexHull ℝ {A, E, F, G}) =
          area (convexHull ℝ {A', B', C', D'} \ convexHull ℝ {A', E', F', G'}) →
        dist B E = dist B' E' ∧ dist D G = dist D' G'))

/-- Data 61. -/
def c30 : Prop :=
  ∀ (n : ℕ) (P P' : Fin (n + 3) → Pt) (c d c' d' : Pt), ConvexPoly P → ConvexPoly P' →
    Pgram (P 0) (P 1) c d → Pgram (P' 0) (P' 1) c' d' → SameForm P P' →
    ∠ d (P 0) (P 1) = ∠ d' (P' 0) (P' 1) →
    polyArea P / pArea (P 0) (P 1) c d = polyArea P' / pArea (P' 0) (P' 1) c' d' →
    SameForm (n := 1) ![P 0, P 1, c, d] ![P' 0, P' 1, c', d']

/-- Data 62. -/
def c31 : Prop :=
  ∀ (n : ℕ) (P P' : Fin (n + 3) → Pt) (c d e f c' d' e' f' : Pt), ConvexPoly P → ConvexPoly P' →
    Pgram c d e f → Pgram c' d' e' f' → SameForm P P' →
    side P 0 / dist c d = side P' 0 / dist c' d' → ∠ f c d = ∠ f' c' d' →
    polyArea P / pArea c d e f = polyArea P' / pArea c' d' e' f' →
    SameForm (n := 1) ![c, d, e, f] ![c', d', e', f']

/-- Data 63. -/
def c32 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' → SameForm (n := 0) ![a, b, c] ![a', b', c'] →
    dist a b ^ 2 / triArea a b c = dist a' b' ^ 2 / triArea a' b' c' ∧
    dist b c ^ 2 / triArea a b c = dist b' c' ^ 2 / triArea a' b' c' ∧
    dist c a ^ 2 / triArea a b c = dist c' a' ^ 2 / triArea a' b' c'

/-- Data 64 (obtuse angle at `a`). -/
def c33 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' → Real.pi / 2 < ∠ b a c → ∠ b a c = ∠ b' a' c' →
    (dist b c ^ 2 - (dist a b ^ 2 + dist a c ^ 2)) / triArea a b c =
      (dist b' c' ^ 2 - (dist a' b' ^ 2 + dist a' c' ^ 2)) / triArea a' b' c'

/-- Data 65 (acute angle at `a`). -/
def c34 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' → ∠ b a c < Real.pi / 2 → ∠ b a c = ∠ b' a' c' →
    (dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2) / triArea a b c =
      (dist a' b' ^ 2 + dist a' c' ^ 2 - dist b' c' ^ 2) / triArea a' b' c'

/-- Data 66. -/
def c35 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' → ∠ b a c = ∠ b' a' c' →
    dist a b * dist a c / triArea a b c = dist a' b' * dist a' c' / triArea a' b' c'

/-- Data 67. -/
def c36 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' → ∠ b a c = ∠ b' a' c' →
    ((dist a b + dist a c) ^ 2 - dist b c ^ 2) / triArea a b c =
      ((dist a' b' + dist a' c') ^ 2 - dist b' c' ^ 2) / triArea a' b' c'

/-- Data 68. -/
def c37 : Prop :=
  ∀ a b c d e f g h a' b' c' d' e' f' g' h' : Pt,
    Pgram a b c d → Pgram e f g h → Pgram a' b' c' d' → Pgram e' f' g' h' →
    ∠ d a b = ∠ h e f → ∠ d' a' b' = ∠ h' e' f' →
    pArea a b c d / pArea e f g h = pArea a' b' c' d' / pArea e' f' g' h' →
    dist a b / dist e f = dist a' b' / dist e' f' →
    dist a d / dist e h = dist a' d' / dist e' h'

/-- Data 69. -/
def c38 : Prop :=
  ∀ a b c d e f g h a' b' c' d' e' f' g' h' : Pt,
    Pgram a b c d → Pgram e f g h → Pgram a' b' c' d' → Pgram e' f' g' h' →
    ∠ d a b = ∠ d' a' b' → ∠ h e f = ∠ h' e' f' →
    pArea a b c d / pArea e f g h = pArea a' b' c' d' / pArea e' f' g' h' →
    dist a b / dist e f = dist a' b' / dist e' f' →
    dist a d / dist e h = dist a' d' / dist e' h'

/-- Data 70. -/
def c39 : Prop :=
  ∀ a b c d e f g h a' b' c' d' e' f' g' h' : Pt,
    Pgram a b c d → Pgram e f g h → Pgram a' b' c' d' → Pgram e' f' g' h' →
    ((∠ d a b = ∠ h e f ∧ ∠ d' a' b' = ∠ h' e' f') ∨ (∠ d a b = ∠ d' a' b' ∧ ∠ h e f = ∠ h' e' f')) →
    dist a b / dist e f = dist a' b' / dist e' f' → dist a d / dist e h = dist a' d' / dist e' h' →
    pArea a b c d / pArea e f g h = pArea a' b' c' d' / pArea e' f' g' h'

/-- Data 71. -/
def c40 : Prop :=
  ∀ a b c d e f a' b' c' d' e' f' : Pt, Tri a b c → Tri d e f → Tri a' b' c' → Tri d' e' f' →
    ((∠ b a c = ∠ e d f ∧ ∠ b' a' c' = ∠ e' d' f') ∨ (∠ b a c = ∠ b' a' c' ∧ ∠ e d f = ∠ e' d' f')) →
    dist a b / dist d e = dist a' b' / dist d' e' → dist a c / dist d f = dist a' c' / dist d' f' →
    triArea a b c / triArea d e f = triArea a' b' c' / triArea d' e' f'

/-- Data 72 (lines `ap`, `dq` from the vertices to the bases `bc`, `ef`). -/
def c41 : Prop :=
  ∀ a b c d e f p q a' b' c' d' e' f' p' q' : Pt,
    Tri a b c → Tri d e f → Tri a' b' c' → Tri d' e' f' →
    p ∈ line[ℝ, b, c] → q ∈ line[ℝ, e, f] → p' ∈ line[ℝ, b', c'] → q' ∈ line[ℝ, e', f'] →
    ((dirAngle p a b c = dirAngle q d e f ∧ dirAngle p' a' b' c' = dirAngle q' d' e' f') ∨
      (dirAngle p a b c = dirAngle p' a' b' c' ∧ dirAngle q d e f = dirAngle q' d' e' f')) →
    dist b c / dist e f = dist b' c' / dist e' f' → dist a p / dist d q = dist a' p' / dist d' q' →
    triArea a b c / triArea d e f = triArea a' b' c' / triArea d' e' f'

/-- Data 73. -/
def c42 : Prop :=
  ∀ a b c d e f g h a' b' c' d' e' f' g' h' : Pt,
    Pgram a b c d → Pgram e f g h → Pgram a' b' c' d' → Pgram e' f' g' h' →
    ((∠ d a b = ∠ h e f ∧ ∠ d' a' b' = ∠ h' e' f') ∨ (∠ d a b = ∠ d' a' b' ∧ ∠ h e f = ∠ h' e' f')) →
    ∀ X X' : ℝ, 0 < X → 0 < X' →
    dist a b / dist e f = dist e h / X → dist a' b' / dist e' f' = dist e' h' / X' →
    dist a d / X = dist a' d' / X' →
    pArea a b c d / pArea e f g h = pArea a' b' c' d' / pArea e' f' g' h'

/-- Data 74. -/
def c43 : Prop :=
  ∀ a b c d e f g h a' b' c' d' e' f' g' h' : Pt,
    Pgram a b c d → Pgram e f g h → Pgram a' b' c' d' → Pgram e' f' g' h' →
    ((∠ d a b = ∠ h e f ∧ ∠ d' a' b' = ∠ h' e' f') ∨ (∠ d a b = ∠ d' a' b' ∧ ∠ h e f = ∠ h' e' f')) →
    pArea a b c d / pArea e f g h = pArea a' b' c' d' / pArea e' f' g' h' →
    ∀ X X' : ℝ, 0 < X → 0 < X' →
    dist a b / dist e f = dist e h / X → dist a' b' / dist e' f' = dist e' h' / X' →
    dist a d / X = dist a' d' / X'

/-- Data 75. -/
def c44 : Prop :=
  ∀ a b c d e f a' b' c' d' e' f' : Pt, Tri a b c → Tri d e f → Tri a' b' c' → Tri d' e' f' →
    ((∠ b a c = ∠ e d f ∧ ∠ b' a' c' = ∠ e' d' f') ∨ (∠ b a c = ∠ b' a' c' ∧ ∠ e d f = ∠ e' d' f')) →
    triArea a b c / triArea d e f = triArea a' b' c' / triArea d' e' f' →
    ∀ X X' : ℝ, 0 < X → 0 < X' →
    dist a b / dist d e = dist d f / X → dist a' b' / dist d' e' = dist d' f' / X' →
    dist a c / X = dist a' c' / X'

/-- Data 76 (vertex `a`, base `bc`, foot `h`). -/
def c45 : Prop :=
  ∀ a b c h a' b' c' h' : Pt, Tri a b c → Tri a' b' c' → SameForm (n := 0) ![a, b, c] ![a', b', c'] →
    h ∈ line[ℝ, b, c] → inner ℝ (a -ᵥ h) (c -ᵥ b) = 0 →
    h' ∈ line[ℝ, b', c'] → inner ℝ (a' -ᵥ h') (c' -ᵥ b') = 0 →
    dist a h / dist b c = dist a' h' / dist b' c'

/-- Data 77. -/
def c46 : Prop :=
  ∀ (n m : ℕ) (P P' : Fin (n + 3) → Pt) (Q Q' : Fin (m + 3) → Pt),
    ConvexPoly P → ConvexPoly P' → ConvexPoly Q → ConvexPoly Q' → SameForm P P' → SameForm Q Q' →
    polyArea P / polyArea Q = polyArea P' / polyArea Q' →
    ∀ k l, side P k / side Q l = side P' k / side Q' l

/-- Data 78 (rectangle `c d e f`, side `P 0 P 1` of the figure to side `cd`). -/
def c47 : Prop :=
  ∀ (n : ℕ) (P P' : Fin (n + 3) → Pt) (c d e f c' d' e' f' : Pt), ConvexPoly P → ConvexPoly P' →
    SameForm P P' → Pgram c d e f → Pgram c' d' e' f' → ∠ f c d = Real.pi / 2 →
    ∠ f' c' d' = Real.pi / 2 →
    polyArea P / pArea c d e f = polyArea P' / pArea c' d' e' f' →
    side P 0 / dist c d = side P' 0 / dist c' d' →
    SameForm (n := 1) ![c, d, e, f] ![c', d', e', f']

/-- Data 79. -/
def c48 : Prop :=
  ∀ a b c d e f h k : Pt, Tri a b c → Tri d e f → ∠ b a c = ∠ e d f →
    h ∈ line[ℝ, b, c] → inner ℝ (a -ᵥ h) (c -ᵥ b) = 0 →
    k ∈ line[ℝ, e, f] → inner ℝ (d -ᵥ k) (f -ᵥ e) = 0 →
    dist b c / dist a h = dist e f / dist d k →
    (∠ a b c = ∠ d e f ∧ ∠ a c b = ∠ d f e) ∨ (∠ a b c = ∠ d f e ∧ ∠ a c b = ∠ d e f)

/-- Data 80. -/
def c49 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' → ∠ b a c = ∠ b' a' c' →
    dist a b * dist a c / dist b c ^ 2 = dist a' b' * dist a' c' / dist b' c' ^ 2 →
    Similar3 ![a, b, c] ![a', b', c']

/-- Data 81. -/
def c50 : Prop :=
  ∀ a b c d e f a' b' c' d' e' f' : ℝ,
    0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    0 < a' → 0 < b' → 0 < c' → 0 < d' → 0 < e' → 0 < f' →
    a / b = b / c → d / e = e / f → a' / b' = b' / c' → d' / e' = e' / f' →
    (a / d = a' / d' → c / f = c' / f' → b / e = b' / e') ∧
    (a / d = a' / d' → b / e = b' / e' → c / f = c' / f')

end OldestOpen.Listed.r2u03.Blind
