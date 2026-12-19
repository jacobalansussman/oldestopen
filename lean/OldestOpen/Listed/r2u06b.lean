import Mathlib
import OldestOpen.Euclid.BookI
import OldestOpen.Euclid.BookII

/-!
# Euclid, *Elements* VI.20 porism 2 – VII.9 (unit r2u06, half b)

Conventions.
* Plane geometry is in `OldestOpen.Euclid.Pt`; area is Lebesgue measure (`OldestOpen.Euclid.area`).
* A rectilineal figure is `BookI.RectilinealFigure`: a nonempty finite union of non-degenerate triangles. Given
  rectilineal figures in constructions are given by their triangles (`figOf L`, vertices `vertsOf L`).
* Two figures are *similar* when one is the image of the other under a similarity of the plane, a bijection
  multiplying all distances by one `k > 0` (`SimMap k f`). The figure "similar and similarly described" on the
  straight line `f A f B` to a figure `F` on its side `AB` is `f '' F`; its side homologous to `AB` is `f A f B`.
  A *side* `AB` of a figure is a segment with distinct ends lying in the figure's boundary.
* A parallelogram `ABCD` is `convexHull ℝ {A, B, C, D}` with `C = B + (D - A)`; `A, B, D` not on a line.
* VI.24: the parallelograms about the diameter `AC` through `K = A + t (C - A)` (`0 < t < 1`) are those cut off by
  the parallels to the sides through `K`: `AEKF` with `E = A + t (B - A)`, `F = A + t (D - A)`, and `KGCH` with
  `G = C + (1 - t) (B - C)`, `H = C + (1 - t) (D - C)`.
* VI.26: "similarly situated, with a common angle": the similarity fixes the common vertex `A` and takes the sides
  `AE`, `AF` of the part to the sides `AB`, `AD` of the whole.
* VI.27: `AB` bisected at `C`, the figure on the half is the parallelogram on `CB` with side `CD`. A parallelogram
  applied to `AB` at `X` falls short by a parallelogram on `XB` similar and similarly situated to the one on `CB`
  (common angle at `B`): its other side is `CD` scaled by `XB : CB`.
* VI.28/29: the given parallelogram is `PQRS`; the defect (excess) is similar to it with `P Q` going to the side of
  the defect (excess) on the given line, and the given points are `A, B`, the vertices of the given figure and of
  `PQRS`.
* VI.32 (rule R8): "corresponding sides parallel" is read as in Euclid's figure, where the triangles are placed so
  that the corresponding sides point the same way (`C - D` a positive multiple of `B - A`, `E - D` of `C - A`).
  With parallel lines only, the claim fails when one pair points opposite ways.
* VI.33: the arc on which an angle with vertex `Z` and arms through the points `B`, `C` of the circle stands is the
  arc cut off by `BC` on the side away from `Z`; its magnitude is its 1-dimensional Hausdorff measure.
* Book VII: numbers are positive naturals. `a` is a *part* of `b` (the `n`-th part) when `a * n = b`, `1 < n`; `a` is
  *parts* of `b` (`m` `n`-th parts) when `b = n q`, `a = m q` for a number `q`, `1 < m < n`, and `a` does not measure
  `b` (Defs. VII.3–4, `IsMParts`; VII.4 itself keeps the ratio form `IsParts`).
  The anthyphairesis of VII.1–2 is `anth a b`: if `b` measures `a`, `b`; otherwise continue with `b` and the
  remainder that repeated subtraction of `b` from `a` leaves (`a % b`). "Not prime to one another" (Def. VII.12) is
  that the greatest common divisor is not `1`.
-/

namespace OldestOpen.Listed.r2u06

open EuclideanGeometry OldestOpen.Euclid OldestOpen.Euclid.BookI MeasureTheory

/-- A similarity of the plane with ratio `k`. -/
def SimMap (k : ℝ) (f : Pt ≃ Pt) : Prop := 0 < k ∧ ∀ x y : Pt, dist (f x) (f y) = k * dist x y

/-- `F` is similar to `G`: some similarity carries `F` onto `G`. -/
def Similar (F G : Set Pt) : Prop := ∃ (k : ℝ) (f : Pt ≃ Pt), SimMap k f ∧ f '' F = G

/-- `AB` is a side of the figure `F`. -/
def IsSide (F : Set Pt) (A B : Pt) : Prop := A ≠ B ∧ segment ℝ A B ⊆ frontier F

/-- The rectilineal figure made of the triangles in `L`. -/
def figOf (L : List (Pt × Pt × Pt)) : Set Pt := ⋃ t ∈ L, convexHull ℝ {t.1, t.2.1, t.2.2}

/-- The vertices of the triangles in `L`. -/
def vertsOf (L : List (Pt × Pt × Pt)) : Set Pt := {p | ∃ t ∈ L, p = t.1 ∨ p = t.2.1 ∨ p = t.2.2}

/-- `L` is a nonempty list of non-degenerate triangles. -/
def Nondeg (L : List (Pt × Pt × Pt)) : Prop :=
  L ≠ [] ∧ ∀ t ∈ L, AffineIndependent ℝ ![t.1, t.2.1, t.2.2]

/-- `euclid-elements-vi-20-por2` (Elements VI.20, second porism). "And if we take a third proportional X to AB, ZH,
BA has to X a ratio duplicate of that which AB has to ZH. But the polygon has to the polygon ... a ratio duplicate of
that which the corresponding side has to the corresponding side, that is AB to ZH ... so that it is manifest
generally that, if three straight lines be proportional, as the first is to the third, so is the figure on the first
to the similar and similarly described figure on the second." All three clauses (rule R10): the third proportional
`x` to `a, b` has `a : x` the square of `a : b`; similar figures are as the squares of corresponding sides; the
general conclusion. -/
def c26 : Prop :=
  (∀ a b x : ℝ, 0 < a → 0 < b → 0 < x → a / b = b / x → a / x = (a / b) ^ 2) ∧
  (∀ (F : Set Pt) (A B : Pt) (k : ℝ) (f : Pt ≃ Pt), RectilinealFigure F → IsSide F A B → SimMap k f →
    area F / area (f '' F) = (dist A B / dist (f A) (f B)) ^ 2) ∧
  (∀ (F : Set Pt) (A B : Pt) (k : ℝ) (f : Pt ≃ Pt) (X : ℝ),
    RectilinealFigure F → IsSide F A B → SimMap k f → 0 < X →
    dist A B / dist (f A) (f B) = dist (f A) (f B) / X →
    area F / area (f '' F) = dist A B / X)

/-- `euclid-elements-vi-21` (Elements VI.21). "Figures which are similar to the same rectilineal figure are also
similar to one another." -/
def c27 : Prop :=
  ∀ P Q R : Set Pt, RectilinealFigure P → RectilinealFigure Q → RectilinealFigure R →
    Similar P R → Similar Q R → Similar P Q

/-- `euclid-elements-vi-22` (Elements VI.22). "If four straight lines be proportional, the rectilineal figures
similar and similarly described upon them will also be proportional; and, if the rectilineal figures similar and
similarly described upon them be proportional, the straight lines will themselves also be proportional."
The lines are `AB`, `f A f B`, `EZ`, `g E g Z`. -/
def c28 : Prop :=
  ∀ (F₁ F₃ : Set Pt) (A B E Z : Pt) (k l : ℝ) (f g : Pt ≃ Pt),
    RectilinealFigure F₁ → RectilinealFigure F₃ → IsSide F₁ A B → IsSide F₃ E Z → SimMap k f → SimMap l g →
    (dist A B / dist (f A) (f B) = dist E Z / dist (g E) (g Z) ↔
      area F₁ / area (f '' F₁) = area F₃ / area (g '' F₃))

/-- `euclid-elements-vi-22-lem` (Elements VI.22, lemma). "But that, if rectilineal figures be equal and similar,
their corresponding sides are equal to one another, we will prove thus." -/
def c29 : Prop :=
  ∀ (F : Set Pt) (A B : Pt) (k : ℝ) (f : Pt ≃ Pt),
    RectilinealFigure F → IsSide F A B → SimMap k f → area (f '' F) = area F → dist (f A) (f B) = dist A B

/-- `euclid-elements-vi-23` (Elements VI.23). "Equiangular parallelograms have to one another the ratio compounded
of the ratios of their sides." -/
def c30 : Prop :=
  ∀ A B C D E F G H : Pt,
    AffineIndependent ℝ ![A, B, D] → C = B + (D - A) → AffineIndependent ℝ ![E, F, H] → G = F + (H - E) →
    ∠ B A D = ∠ F E H →
    area (convexHull ℝ {A, B, C, D}) / area (convexHull ℝ {E, F, G, H}) =
      (dist A B / dist E F) * (dist A D / dist E H)

/-- `euclid-elements-vi-24` (Elements VI.24). "In any parallelogram the parallelograms about the diameter are
similar both to the whole and to one another." -/
def c31 : Prop :=
  ∀ (A B C D : Pt) (t : ℝ), AffineIndependent ℝ ![A, B, D] → C = B + (D - A) → 0 < t → t < 1 →
    let K := A + t • (C - A)
    let E := A + t • (B - A)
    let F := A + t • (D - A)
    let G := C + (1 - t) • (B - C)
    let H := C + (1 - t) • (D - C)
    Similar (convexHull ℝ {A, E, K, F}) (convexHull ℝ {A, B, C, D}) ∧
      Similar (convexHull ℝ {K, G, C, H}) (convexHull ℝ {A, B, C, D}) ∧
      Similar (convexHull ℝ {A, E, K, F}) (convexHull ℝ {K, G, C, H})

/-- `euclid-elements-vi-25` (Elements VI.25). "To construct one and the same figure similar to a given rectilineal
figure and equal to another given rectilineal figure." -/
def c32 : Prop :=
  ∀ L M : List (Pt × Pt × Pt), Nondeg L → Nondeg M →
    ∃ (k : ℝ) (f : Pt ≃ Pt), SimMap k f ∧
      (∀ p ∈ vertsOf L, Constructible (vertsOf L ∪ vertsOf M) (f p)) ∧ area (f '' figOf L) = area (figOf M)

/-- `euclid-elements-vi-26` (Elements VI.26). "If from a parallelogram there be taken away a parallelogram similar
and similarly situated to the whole and having a common angle with it, it is about the same diameter with the
whole." -/
def c33 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, D] → C = B + (D - A) → Sbtw ℝ A E B → Sbtw ℝ A F D →
    (∃ (k : ℝ) (f : Pt ≃ Pt), SimMap k f ∧
      f '' convexHull ℝ {A, E, E + (F - A), F} = convexHull ℝ {A, B, C, D} ∧ f A = A ∧ f E = B ∧ f F = D) →
    E + (F - A) ∈ line[ℝ, A, C]

/-- `euclid-elements-vi-27` (Elements VI.27). "Of all the parallelograms applied to the same straight line and
deficient by parallelogrammic figures similar and similarly situated to that described on the half of the straight
line, that parallelogram is greatest which is applied to the half and is similar to the defect." Both clauses
(rule R10): the parallelogram applied to the half is similar to its defect, and it is the greatest. -/
def c34 : Prop :=
  ∀ A B D : Pt, AffineIndependent ℝ ![midpoint ℝ A B, B, D] →
    let C := midpoint ℝ A B
    Similar (convexHull ℝ {A, C, D, A + (D - C)}) (convexHull ℝ {C, B, B + (D - C), D}) ∧
    ∀ X : Pt, Sbtw ℝ A X B → X ≠ C →
      let Y := X + (dist X B / dist C B) • (D - C)
      area (convexHull ℝ {A, X, Y, A + (Y - X)}) < area (convexHull ℝ {A, C, D, A + (D - C)})

/-- `euclid-elements-vi-28` (Elements VI.28). "To a given straight line to apply a parallelogram equal to a given
rectilineal figure and deficient by a parallelogrammic figure similar to a given one: thus the given rectilineal
figure must not be greater than the parallelogram described on the half and similar to the defect." -/
def c35 : Prop :=
  ∀ (A B P Q R S : Pt) (L : List (Pt × Pt × Pt)), A ≠ B → Nondeg L →
    AffineIndependent ℝ ![P, Q, S] → R = Q + (S - P) →
    let Given : Set Pt := {A, B, P, Q, R, S} ∪ vertsOf L
    let Bound : Prop := ∀ (k : ℝ) (f : Pt ≃ Pt), SimMap k f → f P = midpoint ℝ A B → f Q = B →
      area (figOf L) ≤ area (f '' convexHull ℝ {P, Q, R, S})
    let Applied : Pt → Pt → Prop := fun X Y => Sbtw ℝ A X B ∧
      (∃ (k : ℝ) (f : Pt ≃ Pt), SimMap k f ∧ f P = X ∧ f Q = B ∧ f S = Y ∧
        f '' convexHull ℝ {P, Q, R, S} = convexHull ℝ {X, B, B + (Y - X), Y}) ∧
      area (convexHull ℝ {A, X, Y, A + (Y - X)}) = area (figOf L)
    (Bound → ∃ X Y : Pt, Constructible Given X ∧ Constructible Given Y ∧ Applied X Y) ∧
      (∀ X Y : Pt, Applied X Y → Bound)

/-- `euclid-elements-vi-29` (Elements VI.29). "To a given straight line to apply a parallelogram equal to a given
rectilineal figure and exceeding by a parallelogrammic figure similar to a given one." -/
def c36 : Prop :=
  ∀ (A B P Q R S : Pt) (L : List (Pt × Pt × Pt)), A ≠ B → Nondeg L →
    AffineIndependent ℝ ![P, Q, S] → R = Q + (S - P) →
    ∃ X Y : Pt, Constructible ({A, B, P, Q, R, S} ∪ vertsOf L) X ∧
      Constructible ({A, B, P, Q, R, S} ∪ vertsOf L) Y ∧ Sbtw ℝ A B X ∧
      (∃ (k : ℝ) (f : Pt ≃ Pt), SimMap k f ∧ f P = B ∧ f Q = X ∧ f S = B + (Y - X) ∧
        f '' convexHull ℝ {P, Q, R, S} = convexHull ℝ {B, X, Y, B + (Y - X)}) ∧
      area (convexHull ℝ {A, X, Y, A + (Y - X)}) = area (figOf L)

/-- `euclid-elements-vi-30` (Elements VI.30). "To cut a given finite straight line in extreme and mean ratio."
(Def. VI.3: as the whole is to the greater segment, so is the greater to the less.) -/
def c37 : Prop :=
  ∀ A B : Pt, A ≠ B → ∃ C : Pt, Constructible {A, B} C ∧ Sbtw ℝ A C B ∧
    dist A B / dist A C = dist A C / dist C B

/-- `euclid-elements-vi-31` (Elements VI.31). "In right-angled triangles the figure on the side subtending the right
angle is equal to the similar and similarly described figures on the sides containing the right angle." -/
def c38 : Prop :=
  ∀ (A B C : Pt) (F : Set Pt) (k l : ℝ) (f g : Pt ≃ Pt),
    AffineIndependent ℝ ![A, B, C] → ∠ B A C = Real.pi / 2 → RectilinealFigure F → IsSide F B C →
    SimMap k f → f B = B → f C = A → SimMap l g → g B = A → g C = C →
    area F = area (f '' F) + area (g '' F)

/-- `euclid-elements-vi-32` (Elements VI.32). "If two triangles having two sides proportional to two sides be placed
together at one angle so that their corresponding sides are also parallel, the remaining sides of the triangles will
be in a straight line." Triangles `ABC`, `DCE`, `BA : AC = CD : DE`, `AB ∥ DC`, `AC ∥ DE` (same sense, rule R8). -/
def c39 : Prop :=
  ∀ A B C D E : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, C, E] →
    dist B A / dist A C = dist C D / dist D E →
    (∃ r : ℝ, 0 < r ∧ C - D = r • (B - A)) → (∃ r : ℝ, 0 < r ∧ E - D = r • (C - A)) → Sbtw ℝ B C E

/-- The arc of the circle about `O` of radius `r` cut off by the chord `BC` on the side away from `Z`: the arc on
which an angle with vertex `Z` (the centre, or a point of the circumference) and arms through `B`, `C` stands. -/
def arcAway (O : Pt) (r : ℝ) (B C Z : Pt) : Set Pt := {X | dist X O = r ∧ (line[ℝ, B, C]).SOppSide X Z}

/-- `euclid-elements-vi-33` (Elements VI.33). "In equal circles angles have the same ratio as the circumferences on
which they stand, whether they stand at the centres or at the circumferences." Angles at the centres are proper
angles (the centre off the chord); angles at the circumferences are any, on whichever arc they stand (rule R3). -/
def c40 : Prop :=
  ∀ (O O' : Pt) (r : ℝ), 0 < r →
    (∀ B C E F : Pt, dist B O = r → dist C O = r → dist E O' = r → dist F O' = r → B ≠ C → E ≠ F →
      O ∉ line[ℝ, B, C] → O' ∉ line[ℝ, E, F] →
      ∠ B O C / ∠ E O' F = (Measure.hausdorffMeasure 1 (arcAway O r B C O)).toReal /
        (Measure.hausdorffMeasure 1 (arcAway O' r E F O')).toReal) ∧
    (∀ A B C D E F : Pt, dist A O = r → dist B O = r → dist C O = r →
      dist D O' = r → dist E O' = r → dist F O' = r →
      A ≠ B → A ≠ C → B ≠ C → D ≠ E → D ≠ F → E ≠ F →
      ∠ B A C / ∠ E D F = (Measure.hausdorffMeasure 1 (arcAway O r B C A)).toReal /
        (Measure.hausdorffMeasure 1 (arcAway O' r E F D)).toReal)

/-- Anthyphairesis: the first remainder (starting with `b`) that measures the one before it. -/
def anth : ℕ → ℕ → ℕ
  | a, 0 => a
  | a, b + 1 => if (b + 1) ∣ a then b + 1 else anth (b + 1) (a % (b + 1))
termination_by _ b => b
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

/-- `a` is the `n`-th part of `b`. -/
def IsPart (a b n : ℕ) : Prop := 1 < n ∧ a * n = b

/-- `a` is `m` `n`-th parts of `b` and does not measure it. -/
def IsParts (a b m n : ℕ) : Prop := 0 < m ∧ m < n ∧ a * n = m * b ∧ ¬ a ∣ b

/-- `a` is `m` `n`-th parts of `b` in the sense of Def. VII.4 read literally (rule R12): `b` is `n` times a number
`q` and `a` is `m` times the same `q`, `1 < m < n`, and `a` does not measure `b` (`m` does not measure `n`). -/
def IsMParts (a b m n : ℕ) : Prop := 1 < m ∧ m < n ∧ ¬ m ∣ n ∧ ∃ q, 0 < q ∧ a = m * q ∧ b = n * q

/-- `euclid-elements-vii-1` (Elements VII.1). "Two unequal numbers being set out, and the less being continually
subtracted in turn from the greater, if the number which is left never measures the one before it until an unit is
left, the original numbers will be prime to one another." -/
def c41 : Prop := ∀ a b : ℕ, 0 < b → b < a → anth a b = 1 → Nat.Coprime a b

/-- `euclid-elements-vii-2` (Elements VII.2). "Given two numbers not prime to one another, to find their greatest
common measure." The number the anthyphairesis reaches measures both and is the greatest that does. -/
def c42 : Prop :=
  ∀ a b : ℕ, 0 < b → b ≤ a → ¬ Nat.Coprime a b →
    anth a b ∣ a ∧ anth a b ∣ b ∧ ∀ e : ℕ, e ∣ a → e ∣ b → e ≤ anth a b

/-- `euclid-elements-vii-2-por` (Elements VII.2, porism). "From this it is manifest that, if a number measure two
numbers, it will also measure their greatest common measure." -/
def c43 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → (d ∣ a ∧ d ∣ b ∧ ∀ e : ℕ, e ∣ a → e ∣ b → e ≤ d) →
    c ∣ a → c ∣ b → c ∣ d

/-- `euclid-elements-vii-3` (Elements VII.3). "Given three numbers not prime to one another, to find their greatest
common measure." Euclid takes `D`, the greatest common measure of `A`, `B` (VII.2), then that of `D` and `C`. -/
def c44 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Nat.gcd (Nat.gcd a b) c ≠ 1 →
    let D := anth (max a b) (min a b)
    let E := anth (max D c) (min D c)
    E ∣ a ∧ E ∣ b ∧ E ∣ c ∧ ∀ e : ℕ, e ∣ a → e ∣ b → e ∣ c → e ≤ E

/-- `euclid-elements-vii-4` (Elements VII.4). "Any number is either a part or parts of any number, the less of the
greater." -/
def c45 : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → (∃ n, IsPart a b n) ∨ (∃ m n, IsParts a b m n)

/-- `euclid-elements-vii-5` (Elements VII.5). "If a number be part of a number, and another be the same part of
another, the sum will also be the same part of the sum that the one is of the one." -/
def c46 : Prop :=
  ∀ a b c d n : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → IsPart a b n → IsPart c d n → IsPart (a + c) (b + d) n

/-- `euclid-elements-vii-6` (Elements VII.6). "If a number be parts of a number, and another be the same parts of
another, the sum will also be the same parts of the sum that the one is of the one." -/
def c47 : Prop :=
  ∀ a b c d m n : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → IsMParts a b m n → IsMParts c d m n →
    IsMParts (a + c) (b + d) m n

/-- `euclid-elements-vii-7` (Elements VII.7). "If a number be that part of a number, which a number subtracted is of
a number subtracted, the remainder will also be the same part of the remainder that the whole is of the whole." -/
def c48 : Prop :=
  ∀ a b c d n : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → IsPart a b n → IsPart c d n → c < a → d < b →
    IsPart (a - c) (b - d) n

/-- `euclid-elements-vii-8` (Elements VII.8). "If a number be the same parts of a number that a subtracted number is
of a subtracted number, the remainder will also be the same parts of the remainder that the whole is of the
whole." -/
def c49 : Prop :=
  ∀ a b c d m n : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → IsMParts a b m n → IsMParts c d m n → c < a → d < b →
    IsMParts (a - c) (b - d) m n

/-- `euclid-elements-vii-9` (Elements VII.9). "If a number be a part of a number, and another be the same part of
another, alternately also, whatever part or parts the first is of the third, the same part, or the same parts,
will the second also be of the fourth." -/
def c50 : Prop :=
  ∀ a b c d n : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → IsPart a b n → IsPart c d n →
    (∀ k, IsPart a c k → IsPart b d k) ∧ (∀ m k, IsMParts a c m k → IsMParts b d m k)

/-! ## Proofs -/

private lemma vol_iso (g : Pt ≃ᵢ Pt) (S : Set Pt) : volume (g '' S) = volume S := by
  set h := g.toRealAffineIsometryEquiv with hh
  set L := h.linearIsometryEquiv
  have hfx : ∀ x : Pt, g x = L x + h 0 := by
    intro x
    have e := h.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at e
    rw [← e, hh, IsometryEquiv.coeFn_toRealAffineIsometryEquiv]
  have himg : g '' S = (fun y => y + h 0) '' (L '' S) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => hfx x
  have hL : volume (L '' S) = volume S := by
    have hpre : L '' S = L.symm ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨L.symm x, hx, by simp⟩
    rw [hpre]
    have hmp : MeasurePreserving L.symm.toHomeomorph.toMeasurableEquiv volume volume :=
      L.symm.measurePreserving
    exact hmp.measure_preimage_equiv S
  rw [himg, Set.image_add_right, measure_preimage_add_right, hL]

private lemma area_sim {k : ℝ} {f : Pt ≃ Pt} (hf : SimMap k f) (S : Set Pt) :
    area (f '' S) = k ^ 2 * area S := by
  obtain ⟨hk, hd⟩ := hf
  let g : Pt ≃ᵢ Pt :=
    { toFun := fun x => k⁻¹ • f x
      invFun := fun y => f.symm (k • y)
      left_inv := fun x => by simp [smul_smul, mul_inv_cancel₀ hk.ne']
      right_inv := fun y => by simp [smul_smul, inv_mul_cancel₀ hk.ne']
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        show dist (k⁻¹ • f x) (k⁻¹ • f y) = dist x y
        rw [dist_smul₀, hd, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk), ← mul_assoc,
          inv_mul_cancel₀ hk.ne', one_mul] }
  have himg : f '' S = (fun v => k • v) '' (g '' S) := by
    rw [Set.image_image]
    refine Set.image_congr fun x _ => ?_
    show f x = k • (k⁻¹ • f x)
    rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  have hv : volume (f '' S) = ENNReal.ofReal (k ^ 2) * volume S := by
    rw [himg, Set.image_smul, Measure.addHaar_smul, vol_iso, Prop43to46Aux.finrank_Pt, abs_pow, abs_of_pos hk]
  unfold area
  rw [hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]

private lemma rf_area_pos {F : Set Pt} (hF : RectilinealFigure F) : 0 < area F := by
  obtain ⟨L, hL, hind, rfl⟩ := hF
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil L hL
  have hsub : convexHull ℝ {t.1, t.2.1, t.2.2} ⊆ ⋃ s ∈ L, convexHull ℝ ({s.1, s.2.1, s.2.2} : Set Pt) :=
    Set.subset_iUnion₂ (s := fun s (_ : s ∈ L) => convexHull ℝ ({s.1, s.2.1, s.2.2} : Set Pt)) t ht
  have hc : IsCompact (⋃ s ∈ L, convexHull ℝ ({s.1, s.2.1, s.2.2} : Set Pt)) :=
    (List.finite_toSet L).isCompact_biUnion fun s _ =>
      Set.Finite.isCompact_convexHull (𝕜 := ℝ) (s := ({s.1, s.2.1, s.2.2} : Set Pt)) (Set.toFinite _)
  have hpos : 0 < area (convexHull ℝ {t.1, t.2.1, t.2.2}) := by
    rw [Prop43to46Aux.area_tri (hind t ht)]
    exact div_pos (abs_pos.2 (Prop43to46Aux.affInd_iff.1 (hind t ht))) two_pos
  exact lt_of_lt_of_le hpos (ENNReal.toReal_mono hc.measure_lt_top.ne (measure_mono hsub))

private lemma sim_symm {k : ℝ} {f : Pt ≃ Pt} (h : SimMap k f) : SimMap k⁻¹ f.symm := by
  refine ⟨inv_pos.2 h.1, fun x y => ?_⟩
  have e := h.2 (f.symm x) (f.symm y)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
  rw [e, ← mul_assoc, inv_mul_cancel₀ h.1.ne', one_mul]

private lemma sim_trans {k l : ℝ} {f g : Pt ≃ Pt} (hf : SimMap k f) (hg : SimMap l g) :
    SimMap (l * k) (f.trans g) :=
  ⟨mul_pos hg.1 hf.1, fun x y => by simp only [Equiv.trans_apply]; rw [hg.2, hf.2, mul_assoc]⟩

private lemma similar_symm {F G : Set Pt} (h : Similar F G) : Similar G F := by
  obtain ⟨k, f, hf, rfl⟩ := h
  exact ⟨k⁻¹, f.symm, sim_symm hf, f.symm_image_image F⟩

private lemma similar_trans {F G H : Set Pt} (h1 : Similar F G) (h2 : Similar G H) : Similar F H := by
  obtain ⟨k, f, hf, rfl⟩ := h1
  obtain ⟨l, g, hg, rfl⟩ := h2
  exact ⟨l * k, f.trans g, sim_trans hf hg, by rw [Equiv.coe_trans, Set.image_comp]⟩

theorem c26_true : c26 := by
  refine ⟨fun a b x ha hb hx h => ?_, fun F A B k f hF hAB hf => ?_, ?_⟩
  · rw [div_eq_div_iff hb.ne' hx.ne'] at h
    rw [div_pow, div_eq_div_iff hx.ne' (by positivity)]
    linear_combination -a * h
  · have hk := hf.1
    have hd : 0 < dist A B := dist_pos.2 hAB.1
    have ha := rf_area_pos hF
    rw [area_sim hf, hf.2, div_pow, mul_pow,
      div_eq_div_iff (mul_pos (pow_pos hk 2) ha).ne' (mul_pos (pow_pos hk 2) (pow_pos hd 2)).ne']
    ring
  intro F A B k f X hF hAB hf hX h
  have hk := hf.1
  have hd : 0 < dist A B := dist_pos.2 hAB.1
  have ha := rf_area_pos hF
  rw [hf.2] at h
  rw [area_sim hf]
  have hX' : X = k ^ 2 * dist A B := by
    rw [div_eq_div_iff (by positivity) hX.ne'] at h
    have e : dist A B * X = dist A B * (k ^ 2 * dist A B) := by rw [h]; ring
    exact mul_left_cancel₀ hd.ne' e
  rw [hX', div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem c27_true : c27 := fun _ _ _ _ _ _ h1 h2 => similar_trans h1 (similar_symm h2)

theorem c28_true : c28 := by
  intro F₁ F₃ A B E Z k l f g hF₁ hF₃ hAB hEZ hf hg
  have hk := hf.1
  have hl := hg.1
  have d1 : 0 < dist A B := dist_pos.2 hAB.1
  have d2 : 0 < dist E Z := dist_pos.2 hEZ.1
  have a1 := rf_area_pos hF₁
  have a3 := rf_area_pos hF₃
  have e1 : dist A B / dist (f A) (f B) = k⁻¹ := by rw [hf.2]; field_simp
  have e2 : dist E Z / dist (g E) (g Z) = l⁻¹ := by rw [hg.2]; field_simp
  have e3 : area F₁ / area (f '' F₁) = (k ^ 2)⁻¹ := by rw [area_sim hf]; field_simp
  have e4 : area F₃ / area (g '' F₃) = (l ^ 2)⁻¹ := by rw [area_sim hg]; field_simp
  rw [e1, e2, e3, e4, inv_inj, inv_inj, sq_eq_sq₀ hk.le hl.le]

theorem c29_true : c29 := by
  intro F A B k f hF hAB hf h
  have a := rf_area_pos hF
  rw [area_sim hf] at h
  have hk2 : k ^ 2 = 1 := by
    have e : (k ^ 2 - 1) * area F = 0 := by rw [sub_mul, one_mul, h, sub_self]
    rcases mul_eq_zero.1 e with h1 | h1
    · linarith
    · linarith
  have hk1 : k = 1 := by nlinarith [hf.1]
  rw [hf.2, hk1, one_mul]

theorem c30_true : c30 := by
  intro A B C D E F G H h1 hC h2 hG hang
  rw [Prop43to46Aux.area_pgram hC, Prop43to46Aux.area_pgram hG]
  have d2 := Prop43to46Aux.affInd_iff.1 h2
  have s1 := Prop43to46Aux.norm_mul_sin (B - A) (D - A)
  have s2 := Prop43to46Aux.norm_mul_sin (F - E) (H - E)
  set σ := Real.sin (InnerProductGeometry.angle (F - E) (H - E)) with hσdef
  have hs : Real.sin (InnerProductGeometry.angle (B - A) (D - A)) = σ := by
    unfold EuclideanGeometry.angle at hang
    simp only [vsub_eq_sub] at hang
    rw [hang]
  rw [hs] at s1
  have hne : ‖F - E‖ * ‖H - E‖ * σ ≠ 0 := by rw [s2]; exact abs_ne_zero.2 d2
  rw [← s1, ← s2, dist_comm A B, dist_eq_norm B A, dist_comm A D, dist_eq_norm D A, dist_comm E F,
    dist_eq_norm F E, dist_comm E H, dist_eq_norm H E]
  have hσ : σ ≠ 0 := right_ne_zero_of_mul hne
  have hFE : ‖F - E‖ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hHE : ‖H - E‖ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  field_simp

private lemma hom_pt (c : ℝ) (hc : c ≠ 0) (O P : Pt) : O + c⁻¹ • ((O + c • (P - O)) - O) = P := by
  simp [smul_smul, hc]

private noncomputable def homE (O : Pt) (c : ℝ) (hc : c ≠ 0) : Pt ≃ Pt where
  toFun x := O + c • (x - O)
  invFun y := O + c⁻¹ • (y - O)
  left_inv x := hom_pt c hc O x
  right_inv y := by
    have e := hom_pt c⁻¹ (inv_ne_zero hc) O y
    rwa [inv_inv] at e

private lemma homE_apply (O : Pt) (c : ℝ) (hc : c ≠ 0) (x : Pt) : homE O c hc x = O + c • (x - O) := rfl

private lemma homE_sim (O : Pt) (c : ℝ) (hc : 0 < c) : SimMap c (homE O c hc.ne') := by
  refine ⟨hc, fun x y => ?_⟩
  rw [homE_apply, homE_apply, dist_eq_norm, dist_eq_norm]
  have e : O + c • (x - O) - (O + c • (y - O)) = c • (x - y) := by module
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hc]

private lemma homE_hull (O : Pt) (c : ℝ) (hc : c ≠ 0) (p q r s : Pt) :
    homE O c hc '' convexHull ℝ {p, q, r, s} =
      convexHull ℝ {homE O c hc p, homE O c hc q, homE O c hc r, homE O c hc s} := by
  have he : ⇑(homE O c hc) = ⇑(AffineMap.homothety O c) := by
    funext x
    rw [homE_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  rw [he, AffineMap.image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton]

theorem c31_true : c31 := by
  intro A B C D t _ _ ht0 ht1
  dsimp only
  have ht : t ≠ 0 := ht0.ne'
  have ht' : (1 - t) ≠ 0 := (sub_pos.2 ht1).ne'
  have s1 : Similar (convexHull ℝ {A, A + t • (B - A), A + t • (C - A), A + t • (D - A)})
      (convexHull ℝ {A, B, C, D}) := by
    refine ⟨t⁻¹, homE A t⁻¹ (inv_ne_zero ht), homE_sim A t⁻¹ (inv_pos.2 ht0), ?_⟩
    rw [homE_hull]
    simp only [homE_apply, hom_pt t ht, sub_self, smul_zero, add_zero]
  have s2 : Similar (convexHull ℝ {A + t • (C - A), C + (1 - t) • (B - C), C, C + (1 - t) • (D - C)})
      (convexHull ℝ {A, B, C, D}) := by
    have hK : A + t • (C - A) = C + (1 - t) • (A - C) := by module
    rw [hK]
    refine ⟨(1 - t)⁻¹, homE C (1 - t)⁻¹ (inv_ne_zero ht'), homE_sim C (1 - t)⁻¹ (inv_pos.2 (sub_pos.2 ht1)), ?_⟩
    rw [homE_hull]
    simp only [homE_apply, hom_pt (1 - t) ht', sub_self, smul_zero, add_zero]
  exact ⟨s1, s2, similar_trans s1 (similar_symm s2)⟩

theorem c33_true : c33 := by
  intro A B C D E F hind hC hE hF ⟨k, f, hf, _, hA, hfE, hfF⟩
  have hAB : A ≠ B := fun h => by
    have := hind.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    simp [h] at this
  have hAD : A ≠ D := fun h => by
    have := hind.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
    simp [h] at this
  obtain ⟨s, ⟨hs0, -⟩, rfl⟩ := hE.wbtw
  obtain ⟨r, ⟨hr0, -⟩, rfl⟩ := hF.wbtw
  have h1 := hf.2 A (AffineMap.lineMap A B s)
  rw [hA, hfE, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hs0] at h1
  have h2 := hf.2 A (AffineMap.lineMap A D r)
  rw [hA, hfF, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hr0] at h2
  have e1 : (k * s - 1) * dist A B = 0 := by linear_combination -h1
  have e2 : (k * r - 1) * dist A D = 0 := by linear_combination -h2
  have k1 : k * s = 1 := by
    rcases mul_eq_zero.1 e1 with h | h
    · linarith
    · exact absurd (dist_eq_zero.1 h) hAB
  have k2 : k * r = 1 := by
    rcases mul_eq_zero.1 e2 with h | h
    · linarith
    · exact absurd (dist_eq_zero.1 h) hAD
  have hsr : r = s := by
    have := hf.1
    have e : k * (r - s) = 0 := by linear_combination k2 - k1
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · linarith
  subst hsr
  have e : AffineMap.lineMap A B r + (AffineMap.lineMap A D r - A) = AffineMap.lineMap A C r := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hC]
    module
  rw [e]
  exact AffineMap.lineMap_mem_affineSpan_pair r A C

private lemma det2_smul (a b : ℝ) (u v : Pt) :
    Prop43to46Aux.det2 (a • u) (b • v) = a * b * Prop43to46Aux.det2 u v := by
  simp only [Prop43to46Aux.det2, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma transl_hull (v p q r s : Pt) :
    Equiv.addRight v '' convexHull ℝ {p, q, r, s} = convexHull ℝ {p + v, q + v, r + v, s + v} := by
  have he : ⇑(Equiv.addRight v) = ⇑((AffineEquiv.constVAdd ℝ Pt v).toAffineMap) := by
    funext x
    simp only [Equiv.coe_addRight, AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply, vadd_eq_add,
      add_comm]
  rw [he, AffineMap.image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton, AffineEquiv.coe_toAffineMap,
    AffineEquiv.constVAdd_apply, vadd_eq_add, add_comm v]

theorem c34_true : c34 := by
  intro A B D hind
  dsimp only
  refine ⟨?_, fun X hX hXC => ?_⟩
  · have hCv : midpoint ℝ A B = A + (1 / 2 : ℝ) • (B - A) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    refine ⟨1, Equiv.addRight (midpoint ℝ A B - A), ⟨one_pos, fun x y => by simp⟩, ?_⟩
    rw [transl_hull]
    have p1 : A + (midpoint ℝ A B - A) = midpoint ℝ A B := by abel
    have p2 : midpoint ℝ A B + (midpoint ℝ A B - A) = B := by rw [hCv]; module
    have p3 : D + (midpoint ℝ A B - A) = B + (D - midpoint ℝ A B) := by rw [hCv]; module
    have p4 : A + (D - midpoint ℝ A B) + (midpoint ℝ A B - A) = D := by abel
    rw [p1, p2, p3, p4]
  have hAB : A ≠ B := hX.left_ne_right
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hX.wbtw
  set C := midpoint ℝ A B with hCdef
  have hCv : C = A + (1 / 2 : ℝ) • (B - A) := by
    rw [hCdef, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hXv : AffineMap.lineMap A B s = A + s • (B - A) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  rw [hXv] at hXC ⊢
  have hN : 0 < ‖B - A‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB.symm)
  have hXB : dist (A + s • (B - A)) B = (1 - s) * ‖B - A‖ := by
    rw [dist_eq_norm, show A + s • (B - A) - B = (s - 1) • (B - A) by module, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (by linarith), neg_sub]
  have hCB : dist C B = (1 / 2) * ‖B - A‖ := by
    rw [dist_eq_norm, show C - B = (-(1 / 2) : ℝ) • (B - A) by rw [hCv]; module, norm_smul, Real.norm_eq_abs]
    norm_num
  have hc : dist (A + s • (B - A)) B / dist C B = 2 * (1 - s) := by
    rw [hXB, hCB]; field_simp
  rw [hc]
  set X' := A + s • (B - A) with hX'
  set Y := X' + (2 * (1 - s)) • (D - C) with hY
  rw [Prop43to46Aux.area_pgram (a := A) (b := X') (c := Y) (d := A + (Y - X')) (by abel),
    Prop43to46Aux.area_pgram (a := A) (b := C) (c := D) (d := A + (D - C)) (by abel)]
  have e1 : X' - A = s • (B - A) := by rw [hX']; abel
  have e2 : A + (Y - X') - A = (2 * (1 - s)) • (D - C) := by rw [hY]; abel
  have e3 : C - A = (1 / 2 : ℝ) • (B - A) := by rw [hCv]; abel
  have e4 : A + (D - C) - A = (1 : ℝ) • (D - C) := by rw [one_smul]; abel
  rw [e1, e2, e3, e4, det2_smul, det2_smul]
  have hδ : Prop43to46Aux.det2 (B - A) (D - C) ≠ 0 := by
    have h := Prop43to46Aux.affInd_iff.1 hind
    rw [show B - C = (1 / 2 : ℝ) • (B - A) by rw [hCv]; module, show D - C = (1 : ℝ) • (D - C) by
      rw [one_smul], det2_smul] at h
    intro h0; apply h; rw [h0]; ring
  have hs : s ≠ 1 / 2 := by
    intro h; apply hXC; rw [hX', h, hCv]
  have hsq : 0 < (s - 1 / 2) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hs)))
  rw [abs_mul, abs_mul (1 / 2 * 1), abs_of_nonneg (by nlinarith : 0 ≤ s * (2 * (1 - s)))]
  have hδ' : 0 < |Prop43to46Aux.det2 (B - A) (D - C)| := abs_pos.2 hδ
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 * 1)]
  exact mul_lt_mul_of_pos_right (by nlinarith) hδ'

theorem c37_true : c37 := by
  intro A B hAB
  obtain ⟨H, hc, hs, he⟩ := OldestOpen.Euclid.BookII.Prop11_true A B hAB
  refine ⟨H, hc, hs, ?_⟩
  have h1 : 0 < dist A H := dist_pos.2 hs.left_ne
  have h2 : 0 < dist H B := dist_pos.2 hs.ne_right
  rw [div_eq_div_iff h1.ne' h2.ne', he]
  ring

theorem c38_true : c38 := by
  intro A B C F k l f g _ hang hF hBC hf hfB hfC hg hgB hgC
  have hPy := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B A C).2 hang
  have h1 := hf.2 B C
  rw [hfB, hfC] at h1
  have h2 := hg.2 B C
  rw [hgB, hgC] at h2
  have hd : 0 < dist B C := dist_pos.2 hBC.1
  rw [h1, dist_comm C A, h2] at hPy
  have hkl : k ^ 2 + l ^ 2 = 1 := by
    have e : (k ^ 2 + l ^ 2 - 1) * dist B C ^ 2 = 0 := by linear_combination -hPy
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · exact absurd h (by positivity)
  rw [area_sim hf, area_sim hg]
  linear_combination (-area F) * hkl

theorem c39_true : c39 := by
  intro A B C D E h1 _ hr ⟨r, hr0, hDC⟩ ⟨m, hm0, hDE⟩
  have hAB : A ≠ B := fun h => by
    have := h1.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    simp [h] at this
  have hAC : A ≠ C := fun h => by
    have := h1.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
    simp [h] at this
  have hBC : B ≠ C := fun h => by
    have := h1.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
    simp [h] at this
  have nBA : 0 < ‖B - A‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB.symm)
  have nCA : 0 < ‖C - A‖ := norm_pos_iff.2 (sub_ne_zero.2 hAC.symm)
  have e1 : dist B A = ‖B - A‖ := dist_eq_norm _ _
  have e2 : dist A C = ‖C - A‖ := by rw [dist_comm, dist_eq_norm]
  have e3 : dist C D = r * ‖B - A‖ := by
    rw [dist_eq_norm, hDC, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
  have e4 : dist D E = m * ‖C - A‖ := by
    rw [dist_comm, dist_eq_norm, hDE, norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
  rw [e1, e2, e3, e4, div_eq_div_iff nCA.ne' (by positivity)] at hr
  have hrm : r = m := by
    have e : (m - r) * (‖B - A‖ * ‖C - A‖) = 0 := by linear_combination hr
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · exact absurd h (by positivity)
  subst hrm
  have hE : E = C + r • (C - B) := by
    have e5 : E = D + r • (C - A) := by rw [← hDE]; abel
    have e6 : D = C - r • (B - A) := by rw [← hDC]; abel
    rw [e5, e6]; module
  have hpos : 0 < 1 + r := by linarith
  refine ⟨⟨(1 + r)⁻¹, ⟨by positivity, ?_⟩, ?_⟩, hBC.symm, ?_⟩
  · rw [show (1 + r)⁻¹ = 1 / (1 + r) by ring]
    exact (div_le_one hpos).2 (by linarith)
  · rw [AffineMap.lineMap_apply, hE, vsub_eq_sub, vadd_eq_add,
      show C + r • (C - B) - B = (1 + r) • (C - B) by module, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    abel
  · intro h
    rw [← h] at hE
    have h' : r • (C - B) = 0 := by
      calc r • (C - B) = (C + r • (C - B)) - C := by abel
        _ = 0 := by rw [← hE, sub_self]
    rcases smul_eq_zero.1 h' with h0 | h0
    · linarith
    · exact hBC (sub_eq_zero.1 h0).symm

private lemma anth_eq_gcd : ∀ b a : ℕ, anth a b = Nat.gcd a b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a
    cases b with
    | zero => simp [anth]
    | succ b =>
      rw [anth]
      split_ifs with h
      · exact (Nat.gcd_eq_right h).symm
      · rw [ih _ (Nat.mod_lt _ (Nat.succ_pos _)), Nat.gcd_comm a (b + 1), Nat.gcd_rec (b + 1) a]
        exact Nat.gcd_comm _ _

private lemma anth_max_min (a b : ℕ) : anth (max a b) (min a b) = Nat.gcd a b := by
  rw [anth_eq_gcd]
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.gcd_comm]
  · rw [max_eq_left h, min_eq_right h]

theorem c41_true : c41 := by
  intro a b _ _ h
  rw [anth_eq_gcd] at h
  exact h

theorem c42_true : c42 := by
  intro a b hb _ _
  rw [anth_eq_gcd]
  exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _, fun e h1 h2 =>
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hb) (Nat.dvd_gcd h1 h2)⟩

theorem c43_true : c43 := by
  intro a b c d ha _ _ ⟨h1, h2, h3⟩ hca hcb
  have hg : Nat.gcd a b ≤ d := h3 _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hd : d ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
  have e : d = Nat.gcd a b := le_antisymm (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) hd) hg
  rw [e]
  exact Nat.dvd_gcd hca hcb

theorem c44_true : c44 := by
  intro a b c _ _ hc _
  dsimp only
  rw [anth_max_min, anth_max_min]
  exact ⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _),
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _), Nat.gcd_dvd_right _ _,
    fun e h1 h2 h3 => Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hc) (Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3)⟩

theorem c45_true : c45 := by
  intro a b ha hab
  by_cases h : a ∣ b
  · obtain ⟨n, rfl⟩ := h
    left
    refine ⟨n, ?_, rfl⟩
    rcases Nat.lt_or_ge 1 n with h | h
    · exact h
    · interval_cases n <;> simp at hab
  · right
    exact ⟨a, b, ha, hab, rfl, h⟩

private lemma parts_dvd {a b a' b' m n : ℕ} (h : a * n = m * b) (h' : a' * n = m * b') (ha' : 0 < a')
    (hm : 0 < m) (hd : a' ∣ b') : a ∣ b := by
  obtain ⟨j, rfl⟩ := hd
  have hn : n = m * j := by
    apply Nat.eq_of_mul_eq_mul_left ha'
    rw [h']; ring
  refine ⟨j, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hm
  rw [← h, hn]; ring

theorem c46_true : c46 := by
  intro a b c d n _ _ _ _ ⟨hn, h1⟩ ⟨_, h2⟩
  exact ⟨hn, by rw [← h1, ← h2]; ring⟩

theorem c47_true : c47 := by
  intro a b c d m n _ _ _ _ ⟨hm, hmn, hd, q, hq, ha, hb⟩ ⟨_, _, _, r, hr, hc, hd'⟩
  exact ⟨hm, hmn, hd, q + r, by omega, by rw [ha, hc]; ring, by rw [hb, hd']; ring⟩

theorem c48_true : c48 := by
  intro a b c d n _ _ _ _ ⟨hn, h1⟩ ⟨_, h2⟩ _ _
  exact ⟨hn, by rw [Nat.sub_mul, h1, h2]⟩

theorem c49_true : c49 := by
  intro a b c d m n _ _ _ _ ⟨hm, hmn, hd, q, hq, ha, hb⟩ ⟨_, _, _, r, hr, hc, hd'⟩ hca _
  subst ha hb hc hd'
  have hrq : r < q := by
    by_contra h
    have := Nat.mul_le_mul_left m (not_lt.1 h)
    omega
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hrq
  refine ⟨hm, hmn, hd, s + 1, by omega, ?_, ?_⟩
  · rw [show m * (r + s + 1) = m * r + m * (s + 1) by ring, Nat.add_sub_cancel_left]
  · rw [show n * (r + s + 1) = n * r + n * (s + 1) by ring, Nat.add_sub_cancel_left]

theorem c50_true : c50 := by
  intro a b c d n _ _ _ _ ⟨hn, h1⟩ ⟨_, h2⟩
  refine ⟨fun k ⟨hk, h3⟩ => ⟨hk, ?_⟩, fun m k ⟨hm, hmk, hd, q, hq, ha, hc⟩ =>
    ⟨hm, hmk, hd, q * n, Nat.mul_pos hq (by omega), ?_, ?_⟩⟩
  · rw [← h1, ← h2, ← h3]; ring
  · rw [← h1, ha]; ring
  · rw [← h2, hc]; ring

end OldestOpen.Listed.r2u06
