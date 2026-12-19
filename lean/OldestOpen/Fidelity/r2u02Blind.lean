import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r2u02: independent (blind) statements

Pseudo-Aristotle *On indivisible lines* (only the mathematical content of c01–c03, c09, c10),
Crantor's arrangement of numbers (c13), Euclid's conics as cited by Archimedes (c15–c19),
Euclid's *Data* props. 1–31 (c20–c50), with "given" read by rule R14.
-/

namespace OldestOpen.Listed.r2u02.Blind

open OldestOpen.Euclid EuclideanGeometry

/-! ## Ps.-Aristotle, mathematical content -/

/-- c01: every segment can be cut into equal and into unequal parts; a length made of an odd number `n`
of equal units, bisected, has its point of bisection strictly inside one unit. -/
def c01 : Prop :=
  (∀ A B : Pt, A ≠ B →
      (∃ M : Pt, Sbtw ℝ A M B ∧ dist A M = dist M B) ∧
      (∃ M : Pt, Sbtw ℝ A M B ∧ dist A M ≠ dist M B)) ∧
  (∀ (n : ℕ) (u : ℝ), Odd n → 0 < u →
      ∃ k : ℕ, k < n ∧ (k : ℝ) * u < (n : ℝ) * u / 2 ∧ (n : ℝ) * u / 2 < ((k : ℝ) + 1) * u)

/-- c02: a length of an odd number of units, bisected, cuts a unit; a length of an even number of
units can be divided into unequal parts at a point that cuts a unit. -/
def c02 : Prop :=
  (∀ (n : ℕ) (u : ℝ), Odd n → 0 < u →
      ∃ k : ℕ, k < n ∧ (k : ℝ) * u < (n : ℝ) * u / 2 ∧ (n : ℝ) * u / 2 < ((k : ℝ) + 1) * u) ∧
  (∀ (n : ℕ) (u : ℝ), Even n → 0 < n → 0 < u →
      ∃ x : ℝ, 0 < x ∧ x < (n : ℝ) * u ∧ x ≠ (n : ℝ) * u / 2 ∧
        ∃ k : ℕ, k < n ∧ (k : ℝ) * u < x ∧ x < ((k : ℝ) + 1) * u)

/-- c03: in uniform motion over length `L` in time `T`, half the time covers half the length and less
time covers less than half; if `L` is an odd number of units, the half-way point is inside the middle
unit. -/
def c03 : Prop :=
  (∀ L T : ℝ, 0 < L → 0 < T →
      (L / T) * (T / 2) = L / 2 ∧ ∀ t : ℝ, 0 ≤ t → t < T / 2 → (L / T) * t < L / 2) ∧
  (∀ (n : ℕ) (u : ℝ), Odd n → 0 < u →
      (((n : ℝ) - 1) / 2) * u < (n : ℝ) * u / 2 ∧ (n : ℝ) * u / 2 < (((n : ℝ) + 1) / 2) * u)

/-- c09: two distinct straight lines meet in at most one point. -/
def c09 : Prop :=
  ∀ a b c d : Pt, a ≠ b → c ≠ d → line[ℝ, a, b] ≠ line[ℝ, c, d] →
    ∀ p q : Pt, p ∈ line[ℝ, a, b] → p ∈ line[ℝ, c, d] →
      q ∈ line[ℝ, a, b] → q ∈ line[ℝ, c, d] → p = q

/-- c10: a straight line touching a circle (meeting it without entering it) touches at only one point. -/
def c10 : Prop :=
  ∀ (O : Pt) (r : ℝ) (a b : Pt), 0 < r → a ≠ b →
    (∀ x ∈ line[ℝ, a, b], r ≤ dist x O) →
    ∀ p q : Pt, p ∈ line[ℝ, a, b] → q ∈ line[ℝ, a, b] → dist p O = r → dist q O = r → p = q

/-! ## Crantor -/

/-- c13: Crantor's arrangement: after the common unit, the even column `2, 4, 8` stands opposite the
odd column `3, 9, 27`; plane opposite plane (`2·2` and `3·3`), squares opposite squares (`4`, `9`),
cubes opposite cubes (`8`, `27`); and after the unit he takes `8` and next `27`. -/
def c13 : Prop :=
  let ev : ℕ → ℕ := fun k => 2 ^ k
  let od : ℕ → ℕ := fun k => 3 ^ k
  ev 0 = 1 ∧ od 0 = 1 ∧
  (∀ k, 1 ≤ k → k ≤ 3 → Even (ev k) ∧ Odd (od k)) ∧
  (∃ a b c d : ℕ, 1 < a ∧ 1 < b ∧ 1 < c ∧ 1 < d ∧ ev 2 = a * b ∧ od 2 = c * d) ∧
  (∃ a b : ℕ, ev 2 = a ^ 2 ∧ od 2 = b ^ 2) ∧
  (∃ a b : ℕ, ev 3 = a ^ 3 ∧ od 3 = b ^ 3) ∧
  ev 3 = 8 ∧ od 3 = 27

/-! ## Conics -/

/-- Signed side of `X` relative to the line from `P` towards `Q` (a cross product). -/
noncomputable def side (P Q X : Pt) : ℝ :=
  (Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0)

/-- The line `PQ` touches the curve `C` at `P`: near `P` the curve lies on one side of the line. -/
def TangentAt (C : Set Pt) (P Q : Pt) : Prop :=
  P ∈ C ∧ P ≠ Q ∧ ∃ ε > 0,
    (∀ X ∈ C, dist X P < ε → 0 ≤ side P Q X) ∨ (∀ X ∈ C, dist X P < ε → side P Q X ≤ 0)

/-- A section of a cone: focus–directrix curve (parabola, ellipse, hyperbola with both branches)
or a circle. -/
def IsConic (C : Set Pt) : Prop :=
  (∃ (F D₀ n : Pt) (e : ℝ), 0 < e ∧ ‖n‖ = 1 ∧ inner ℝ (F - D₀) n ≠ 0 ∧
      C = {X | dist X F = e * |inner ℝ (X - D₀) n|}) ∨
  (∃ (O : Pt) (r : ℝ), 0 < r ∧ C = Metric.sphere O r)

/-- The parabola with focus `F` and directrix through `D₀` with unit normal `n` (the axis direction). -/
def parabola (F D₀ n : Pt) : Set Pt := {X | dist X F = |inner ℝ (X - D₀) n|}

/-- Data of a genuine parabola. -/
def ParData (F D₀ n : Pt) : Prop := ‖n‖ = 1 ∧ inner ℝ (F - D₀) n ≠ 0

/-- `X` lies on the diameter through `B` (the line through `B` parallel to the axis). -/
def OnDiam (n B X : Pt) : Prop := ∃ t : ℝ, X = B + t • n

/-- c15: a diameter through `B` bisects the chords parallel to the tangent at `B`, and conversely a
chord it bisects is parallel to that tangent. -/
def c15 : Prop :=
  ∀ F D₀ n B B' A Γ Δ : Pt, ParData F D₀ n →
    TangentAt (parabola F D₀ n) B B' →
    A ∈ parabola F D₀ n → Γ ∈ parabola F D₀ n → A ≠ Γ →
    Δ ∈ line[ℝ, A, Γ] → OnDiam n B Δ →
    ((∃ s : ℝ, Γ - A = s • (B' - B)) → dist A Δ = dist Δ Γ) ∧
    (dist A Δ = dist Δ Γ → ∃ s : ℝ, Γ - A = s • (B' - B))

/-- c16: with `AΓ` parallel to the tangent at `B` meeting the diameter `BΔ` at `Δ`, and the tangent at
`Γ` meeting the diameter at `E`, `BΔ = BE`. -/
def c16 : Prop :=
  ∀ F D₀ n B B' A Γ Δ E : Pt, ParData F D₀ n →
    TangentAt (parabola F D₀ n) B B' →
    A ∈ parabola F D₀ n → Γ ∈ parabola F D₀ n → A ≠ Γ →
    (∃ s : ℝ, Γ - A = s • (B' - B)) →
    Δ ∈ line[ℝ, A, Γ] → OnDiam n B Δ →
    TangentAt (parabola F D₀ n) Γ E → OnDiam n B E →
    dist B Δ = dist B E

/-- c17: with `AΔ`, `KZ` parallel to the tangent at `B` (`Δ`, `Z` on the diameter through `B`),
`BΔ : BZ = AΔ² : KZ²`. (The text writes `ΕΖ` for `KZ`; `E` is not in this figure.) -/
def c17 : Prop :=
  ∀ F D₀ n B B' A Δ K Z : Pt, ParData F D₀ n →
    TangentAt (parabola F D₀ n) B B' →
    A ∈ parabola F D₀ n → K ∈ parabola F D₀ n →
    OnDiam n B Δ → OnDiam n B Z → A ≠ Δ → K ≠ Z →
    (∃ s : ℝ, Δ - A = s • (B' - B)) → (∃ s : ℝ, Z - K = s • (B' - B)) →
    dist B Δ * dist K Z ^ 2 = dist B Z * dist A Δ ^ 2

/-- c18 (Apollonius III.17): tangents `TA`, `TB` from one point to any conic; chords parallel to them
cutting each other at `X`: the rectangles under the segments are as the squares on the tangents,
the chord parallel to `TA` answering to `TA²`. -/
def c18 : Prop :=
  ∀ (C : Set Pt) (T A B P₁ P₂ Q₁ Q₂ X : Pt), IsConic C →
    TangentAt C A T → TangentAt C B T → A ≠ B → line[ℝ, T, A] ≠ line[ℝ, T, B] →
    P₁ ∈ C → P₂ ∈ C → P₁ ≠ P₂ → (∃ s : ℝ, P₂ - P₁ = s • (A - T)) →
    Q₁ ∈ C → Q₂ ∈ C → Q₁ ≠ Q₂ → (∃ s : ℝ, Q₂ - Q₁ = s • (B - T)) →
    Wbtw ℝ P₁ X P₂ → Wbtw ℝ Q₁ X Q₂ →
    dist X P₁ * dist X P₂ * dist T B ^ 2 = dist X Q₁ * dist X Q₂ * dist T A ^ 2

/-- c19: parameter of a diameter of a parabola. Reconstructed figure: `M` the parameter of the axis
(latus rectum), `ΔZ` the diameter from `Δ`, ordinates parallel to the tangent at `Δ` (the direction
`AE`), `AZ` an ordinate from `A` on the section, `AK` perpendicular to the diameter; if
`N : M = AZ² : AK²`, every ordinate `QV` satisfies `QV² = N · ΔV`. -/
def c19 : Prop :=
  ∀ (F D₀ n Δ Δ' A Z K : Pt) (N : ℝ), ParData F D₀ n →
    TangentAt (parabola F D₀ n) Δ Δ' →
    A ∈ parabola F D₀ n → OnDiam n Δ Z → OnDiam n Δ K → A ≠ Z → A ≠ K →
    (∃ s : ℝ, Z - A = s • (Δ' - Δ)) → inner ℝ (A - K) n = 0 →
    0 < N → N * dist A K ^ 2 = (2 * |inner ℝ (F - D₀) n|) * dist A Z ^ 2 →
    ∀ Q V : Pt, Q ∈ parabola F D₀ n → OnDiam n Δ V → (∃ s : ℝ, V - Q = s • (Δ' - Δ)) →
      dist Q V ^ 2 = N * dist Δ V

/-! ## Euclid, *Data* (R14) -/

/-- A length given in magnitude: the distance of two constructible points. -/
def GLen (S : Set Pt) (x : ℝ) : Prop :=
  ∃ p q : Pt, Constructible S p ∧ Constructible S q ∧ dist p q = x

/-- A given ratio: the ratio of two positive given lengths. -/
def GRatio (S : Set Pt) (r : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ GLen S a ∧ GLen S b ∧ r = a / b

/-- Def. 11: `A` exceeds `B` by a given more than in a ratio: removing a given `d` leaves a remainder
in given ratio to `B`. -/
def ExG (S : Set Pt) (A B : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ d < A ∧ GLen S d ∧ GRatio S ((A - d) / B)

/-- A straight line given in position. -/
def GLine (S : Set Pt) (l : AffineSubspace ℝ Pt) : Prop :=
  ∃ p q : Pt, Constructible S p ∧ Constructible S q ∧ p ≠ q ∧ l = line[ℝ, p, q]

/-- A given angle. -/
def GAngle (S : Set Pt) (θ : ℝ) : Prop :=
  ∃ a b c : Pt, Constructible S a ∧ Constructible S b ∧ Constructible S c ∧ a ≠ b ∧ c ≠ b ∧
    ∠ a b c = θ

/-- Prop. 1. -/
def c20 : Prop := ∀ (S : Set Pt) (A B : ℝ), 0 < A → 0 < B → GLen S A → GLen S B → GRatio S (A / B)

/-- Prop. 2. -/
def c21 : Prop := ∀ (S : Set Pt) (A B : ℝ), 0 < A → 0 < B → GLen S A → GRatio S (A / B) → GLen S B

/-- Prop. 3. -/
def c22 : Prop :=
  ∀ (S : Set Pt) (l : List ℝ), l ≠ [] → (∀ x ∈ l, 0 < x ∧ GLen S x) → GLen S l.sum

/-- Prop. 4. -/
def c23 : Prop := ∀ (S : Set Pt) (A B : ℝ), 0 < B → B < A → GLen S A → GLen S B → GLen S (A - B)

/-- Prop. 5. -/
def c24 : Prop := ∀ (S : Set Pt) (A B : ℝ), 0 < B → B < A → GRatio S (A / B) → GRatio S (A / (A - B))

/-- Prop. 6. -/
def c25 : Prop :=
  ∀ (S : Set Pt) (A B : ℝ), 0 < A → 0 < B → GRatio S (A / B) →
    GRatio S ((A + B) / A) ∧ GRatio S ((A + B) / B)

/-- Prop. 7. -/
def c26 : Prop :=
  ∀ (S : Set Pt) (x y : ℝ), 0 < x → 0 < y → GLen S (x + y) → GRatio S (x / y) → GLen S x ∧ GLen S y

/-- Prop. 8. -/
def c27 : Prop :=
  ∀ (S : Set Pt) (A B C : ℝ), 0 < A → 0 < B → 0 < C → GRatio S (A / B) → GRatio S (C / B) →
    GRatio S (A / C)

/-- Prop. 9 (two or more magnitudes). -/
def c28 : Prop :=
  ∀ (S : Set Pt) (k : ℕ) (a b : Fin k → ℝ), 2 ≤ k → (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    (∀ i j, GRatio S (a i / a j)) → (∀ i, GRatio S (a i / b i)) → ∀ i j, GRatio S (b i / b j)

/-- Prop. 10 (`A = AB`, `B = BΓ`, sum `AΓ`). -/
def c29 : Prop :=
  ∀ (S : Set Pt) (A B : ℝ), 0 < A → 0 < B →
    (ExG S A B → ExG S (A + B) B) ∧
    (ExG S (A + B) B → ExG S A B ∨ ∃ x : ℝ, 0 < x ∧ GRatio S (B / x) ∧ GLen S (A + x))

/-- Prop. 11. -/
def c30 : Prop :=
  ∀ (S : Set Pt) (A B : ℝ), 0 < A → 0 < B →
    (ExG S A B → ExG S A (A + B)) ∧ (ExG S A (A + B) → ExG S A B)

/-- Exceeding by a given (Def. 9) either way, or equal. -/
def EqOrDiffG (S : Set Pt) (x z : ℝ) : Prop :=
  x = z ∨ (z < x ∧ GLen S (x - z)) ∨ (x < z ∧ GLen S (z - x))

/-- Prop. 12. -/
def c31 : Prop :=
  ∀ (S : Set Pt) (x y z : ℝ), 0 < x → 0 < y → 0 < z → GLen S (x + y) → GLen S (y + z) →
    EqOrDiffG S x z

/-- Prop. 13. -/
def c32 : Prop :=
  ∀ (S : Set Pt) (x y z : ℝ), 0 < x → 0 < y → 0 < z → GRatio S (x / y) → ExG S y z → ExG S x z

/-- Given ratio, or one exceeds the other by a given more than in ratio. -/
def RatOrExG (S : Set Pt) (x y : ℝ) : Prop := GRatio S (x / y) ∨ ExG S x y ∨ ExG S y x

/-- Prop. 14. -/
def c33 : Prop :=
  ∀ (S : Set Pt) (A B d e : ℝ), 0 < A → 0 < B → 0 < d → 0 < e → GRatio S (A / B) →
    GLen S d → GLen S e → RatOrExG S (A + d) (B + e)

/-- Prop. 15. -/
def c34 : Prop :=
  ∀ (S : Set Pt) (A B d e : ℝ), 0 < d → d < A → 0 < e → e < B → GRatio S (A / B) →
    GLen S d → GLen S e → RatOrExG S (A - d) (B - e)

/-- Prop. 16: subtract the given `d` from `C`, add the given `e` to `A`. -/
def c35 : Prop :=
  ∀ (S : Set Pt) (A C d e : ℝ), 0 < A → 0 < d → d < C → 0 < e → GRatio S (A / C) →
    GLen S d → GLen S e → ExG S (A + e) (C - d)

/-- Prop. 17. -/
def c36 : Prop :=
  ∀ (S : Set Pt) (x y z : ℝ), 0 < x → 0 < y → 0 < z → ExG S x y → ExG S z y → RatOrExG S x z

/-- Prop. 18. -/
def c37 : Prop :=
  ∀ (S : Set Pt) (x y z : ℝ), 0 < x → 0 < y → 0 < z → ExG S x y → ExG S x z → RatOrExG S y z

/-- Prop. 19. -/
def c38 : Prop :=
  ∀ (S : Set Pt) (x y z : ℝ), 0 < x → 0 < y → 0 < z → ExG S x y → ExG S y z → ExG S x z

/-- Prop. 20. -/
def c39 : Prop :=
  ∀ (S : Set Pt) (A C a c : ℝ), 0 < a → a < A → 0 < c → c < C → GLen S A → GLen S C →
    GRatio S (a / c) → RatOrExG S (A - a) (C - c)

/-- Prop. 21. -/
def c40 : Prop :=
  ∀ (S : Set Pt) (A C a c : ℝ), 0 < A → 0 < C → 0 < a → 0 < c → GLen S A → GLen S C →
    GRatio S (a / c) → RatOrExG S (A + a) (C + c)

/-- Prop. 22. -/
def c41 : Prop :=
  ∀ (S : Set Pt) (A B D : ℝ), 0 < A → 0 < B → 0 < D → GRatio S (A / D) → GRatio S (B / D) →
    GRatio S ((A + B) / D)

/-- Prop. 23: wholes `a₁ + a₂`, `c₁ + c₂`; the parts in given but different ratios. -/
def c42 : Prop :=
  ∀ (S : Set Pt) (a₁ a₂ c₁ c₂ : ℝ), 0 < a₁ → 0 < a₂ → 0 < c₁ → 0 < c₂ →
    GRatio S ((a₁ + a₂) / (c₁ + c₂)) → GRatio S (a₁ / c₁) → GRatio S (a₂ / c₂) →
    a₁ / c₁ ≠ a₂ / c₂ →
    ∀ x ∈ [a₁, a₂, c₁, c₂, a₁ + a₂, c₁ + c₂], ∀ y ∈ [a₁, a₂, c₁, c₂, a₁ + a₂, c₁ + c₂],
      GRatio S (x / y)

/-- Prop. 24. -/
def c43 : Prop :=
  ∀ (S : Set Pt) (A B C : ℝ), 0 < A → 0 < B → 0 < C → A / B = B / C → GRatio S (A / C) →
    GRatio S (A / B)

/-- Prop. 25 (straight lines). -/
def c44 : Prop :=
  ∀ (S : Set Pt) (l m : AffineSubspace ℝ Pt), GLine S l → GLine S m → l ≠ m →
    ∀ p : Pt, p ∈ l → p ∈ m → Constructible S p

/-- Prop. 26. -/
def c45 : Prop :=
  ∀ (S : Set Pt) (A B : Pt), Constructible S A → Constructible S B → A ≠ B →
    GLine S line[ℝ, A, B] ∧ GLen S (dist A B)

/-- Prop. 27. -/
def c46 : Prop :=
  ∀ (S : Set Pt) (P Q : Pt), P ≠ Q → GLine S line[ℝ, P, Q] → GLen S (dist P Q) →
    Constructible S P → Constructible S Q

/-- Prop. 28. -/
def c47 : Prop :=
  ∀ (S : Set Pt) (P : Pt) (l m : AffineSubspace ℝ Pt), Constructible S P → GLine S l →
    P ∈ m → m.Parallel l → GLine S m

/-- Prop. 29. -/
def c48 : Prop :=
  ∀ (S : Set Pt) (l : AffineSubspace ℝ Pt) (P Q R : Pt), GLine S l → Constructible S P → P ∈ l →
    Q ≠ P → R ∈ l → R ≠ P → GAngle S (∠ Q P R) → GLine S line[ℝ, P, Q]

/-- Prop. 30. -/
def c49 : Prop :=
  ∀ (S : Set Pt) (l : AffineSubspace ℝ Pt) (A X R : Pt), Constructible S A → GLine S l →
    X ∈ l → X ≠ A → R ∈ l → R ≠ X → GAngle S (∠ A X R) → GLine S line[ℝ, A, X]

/-- Prop. 31. -/
def c50 : Prop :=
  ∀ (S : Set Pt) (l : AffineSubspace ℝ Pt) (A X : Pt), Constructible S A → GLine S l →
    X ∈ l → X ≠ A → GLen S (dist A X) → GLine S line[ℝ, A, X]

end OldestOpen.Listed.r2u02.Blind
