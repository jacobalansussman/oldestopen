import Mathlib
import OldestOpen.Euclid.Basic

/-!
Blind statements for unit r4u02: Apollonius, *De sectione rationis* (Halley 1706),
Book I Loci 4-7 and Book II Locus 1 (statements only, no proofs).

Conventions (Book I, Loci 4-7):
* Two lines meet at `E`; `Z ≠ E` is the given point on one of them (`ℓZ`, the line EZ); the other
  line `ℓE` is the line through `E` and a point `W` (W any point of it on H's side). The three
  points are not collinear. Points of `ℓZ` are `Lp E Z x` (E at 0, Z at 1), points of `ℓE` are
  `Lp E W y`. Every point of the plane is `H = E + p (Z - E) + q (W - E)`; choosing `W` on H's side
  gives `q > 0`. The parallel through `H` to `ℓE` meets `ℓZ` at `Lp E Z p` (the source's Λ, K or Θ).
  Locus 4: `p < 0` (H in an angle on the far side of ℓE from Z); Locus 5: `p = 1` (the parallel
  falls on Z); Locus 6: `p > 1` (beyond Z); Locus 7: `0 < p < 1` (between E and Z).
* A line through `H` meeting `ℓZ` at `X = Lp E Z x` and `ℓE` at `Y = Lp E W y` cuts off the
  ratio `EY : ZX` (segment from E first, as in the source). It is identified by `x`.
* Segments "from Z": `Ioi 1` = on the ray from Z away from E (ZA, ZΓ); `Ioo 0 1` = on ZE between
  Z and E; `Iio 0` = beyond E (ZB, ZΔ, ZA past E). Segments "from E": `Ioi 0` = on H's side of ℓZ,
  `Iio 0` = the other side. A case of the source is a pair of these.
* A given ratio is the ratio of two given segments `M₁M₂ : N₁N₂`; a construction asserts that
  every solution point is Constructible from `E, Z, W, H, M₁, M₂, N₁, N₂`.
* "Lines nearer E": the line whose point on ℓE is nearer to E. "Lines nearer HK" (extremal line):
  lines on the same side of K whose point on ℓZ is nearer to K.
* "Applied to a line deficient / exceeding by a square": the point lies strictly between / outside
  the ends of that line, with the stated rectangle equality. The auxiliary point (ZM, ZΔ of the
  source) on ℓZ at distance `t` from Z, away from E, is `Out E Z t`; toward E, `In E Z t`; its
  side is the one the source's figure and proof give.
* "Only one line" for every given ratio: the solution set is a singleton.

Book II, Locus 1: lines meet at `M`; `Γ ≠ M` on one, `Z ≠ M` on the other; `H = M + α(Γ-M) +
β(Z-M)` with `α, β < 0` (H in the angle between the rays from M away from Γ and away from Z). The
cutting line meets the lines at `N = Lp M Γ n`, `P = Lp M Z s`; the ratio is `ΓN : ZP`. Rays from
Γ: ΓA (`n > 1`, away from M), ΓM (`0 < n < 1`), ΓB (`n < 0`, beyond M); likewise from Z: ZE
(`s > 1`), ZM (`0 < s < 1`), ZΔ (`s < 0`).
-/

namespace OldestOpen.Listed.r4u02.Blind

open OldestOpen.Euclid

noncomputable section

/-- Point of the line AB with parameter t (A at 0, B at 1). -/
def Lp (A B : Pt) (t : ℝ) : Pt := A + t • (B - A)

/-- The given point H. -/
def Hp (E Z W : Pt) (p q : ℝ) : Pt := E + p • (Z - E) + q • (W - E)

/-- Book I configuration. -/
def Cfg (E Z W : Pt) (q : ℝ) : Prop := AffineIndependent ℝ ![E, Z, W] ∧ 0 < q

/-- The line through H meets ℓZ at parameter x and ℓE at parameter y. -/
def Cut (E Z W : Pt) (p q x y : ℝ) : Prop :=
  Collinear ℝ ({Lp E Z x, Hp E Z W p q, Lp E W y} : Set Pt)

/-- The ratio EY : ZX cut off. -/
def rat (E Z W : Pt) (x y : ℝ) : ℝ := dist E (Lp E W y) / dist Z (Lp E Z x)

/-- x gives a line through H cutting from the rays Rx, Ry the ratio r. -/
def Sol (E Z W : Pt) (p q : ℝ) (Rx Ry : Set ℝ) (r x : ℝ) : Prop :=
  x ∈ Rx ∧ ∃ y ∈ Ry, Cut E Z W p q x y ∧ rat E Z W x y = r

def sols (E Z W : Pt) (p q : ℝ) (Rx Ry : Set ℝ) (r : ℝ) : Set ℝ := {x | Sol E Z W p q Rx Ry r x}

/-- The problem for a given ratio: property `P` of the solution set, and every solution is
constructible. -/
def Problem (E Z W : Pt) (p q : ℝ) (Rx Ry : Set ℝ) (P : ℝ → Set ℝ → Prop) : Prop :=
  ∀ M₁ M₂ N₁ N₂ : Pt, M₁ ≠ M₂ → N₁ ≠ N₂ →
    P (dist M₁ M₂ / dist N₁ N₂) (sols E Z W p q Rx Ry (dist M₁ M₂ / dist N₁ N₂)) ∧
    ∀ x ∈ sols E Z W p q Rx Ry (dist M₁ M₂ / dist N₁ N₂),
      Constructible {E, Z, W, Hp E Z W p q, M₁, M₂, N₁, N₂} (Lp E Z x)

def Unique1 : ℝ → Set ℝ → Prop := fun _ s => ∃ x, s = {x}

/-- Lines nearer E (their point on ℓE nearer E) cut off smaller ratios. -/
def NearerSmaller (E Z W : Pt) (p q : ℝ) (Rx Ry : Set ℝ) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℝ, x₁ ∈ Rx → y₁ ∈ Ry → x₂ ∈ Rx → y₂ ∈ Ry →
    Cut E Z W p q x₁ y₁ → Cut E Z W p q x₂ y₂ →
    dist E (Lp E W y₁) < dist E (Lp E W y₂) → rat E Z W x₁ y₁ < rat E Z W x₂ y₂

/-- Lines nearer E cut off greater ratios. -/
def NearerGreater (E Z W : Pt) (p q : ℝ) (Rx Ry : Set ℝ) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℝ, x₁ ∈ Rx → y₁ ∈ Ry → x₂ ∈ Rx → y₂ ∈ Ry →
    Cut E Z W p q x₁ y₁ → Cut E Z W p q x₂ y₂ →
    dist E (Lp E W y₁) < dist E (Lp E W y₂) → rat E Z W x₂ y₂ < rat E Z W x₁ y₁

/-- Point of ℓZ at distance t from Z, away from E. -/
def Out (E Z : Pt) (t : ℝ) : Pt := Lp E Z (1 + t / dist E Z)

/-- Point of ℓZ at distance t from Z, toward E. -/
def In (E Z : Pt) (t : ℝ) : Pt := Lp E Z (1 - t / dist E Z)

/-- The line through H and `Lp E Z k` cuts off a greater ratio than any other line through H
meeting the rays Rx, Ry; of two on the same side, the nearer cuts off the greater. -/
def MaxAt (E Z W : Pt) (p q : ℝ) (Rx Ry : Set ℝ) (k : ℝ) : Prop :=
  k ∈ Rx ∧ (∃ yk ∈ Ry, Cut E Z W p q k yk ∧
    ∀ x y, x ∈ Rx → y ∈ Ry → Cut E Z W p q x y → x ≠ k → rat E Z W x y < rat E Z W k yk) ∧
  ∀ x₁ y₁ x₂ y₂ : ℝ, x₁ ∈ Rx → y₁ ∈ Ry → x₂ ∈ Rx → y₂ ∈ Ry →
    Cut E Z W p q x₁ y₁ → Cut E Z W p q x₂ y₂ →
    (k < x₁ ∧ x₁ < x₂ ∨ x₂ < x₁ ∧ x₁ < k) → rat E Z W x₂ y₂ < rat E Z W x₁ y₁

/-- Same with "smaller". -/
def MinAt (E Z W : Pt) (p q : ℝ) (Rx Ry : Set ℝ) (k : ℝ) : Prop :=
  k ∈ Rx ∧ (∃ yk ∈ Ry, Cut E Z W p q k yk ∧
    ∀ x y, x ∈ Rx → y ∈ Ry → Cut E Z W p q x y → x ≠ k → rat E Z W k yk < rat E Z W x y) ∧
  ∀ x₁ y₁ x₂ y₂ : ℝ, x₁ ∈ Rx → y₁ ∈ Ry → x₂ ∈ Rx → y₂ ∈ Ry →
    Cut E Z W p q x₁ y₁ → Cut E Z W p q x₂ y₂ →
    (k < x₁ ∧ x₁ < x₂ ∨ x₂ < x₁ ∧ x₁ < k) → rat E Z W x₁ y₁ < rat E Z W x₂ y₂

/-- Composition when the line at `k` cuts off the greatest ratio: equal, that line alone;
greater, impossible; less, two lines, one on each side of K. -/
def ComposeMax (E Z W : Pt) (p q : ℝ) (Rx Ry : Set ℝ) (k : ℝ) : Prop :=
  ∀ yk, Cut E Z W p q k yk → Problem E Z W p q Rx Ry (fun r s =>
    (r = rat E Z W k yk → s = {k}) ∧ (rat E Z W k yk < r → s = ∅) ∧
    (r < rat E Z W k yk → ∃ a b, a < k ∧ k < b ∧ s = {a, b}))

/-- Composition when the line at `k` cuts off the least ratio. -/
def ComposeMin (E Z W : Pt) (p q : ℝ) (Rx Ry : Set ℝ) (k : ℝ) : Prop :=
  ∀ yk, Cut E Z W p q k yk → Problem E Z W p q Rx Ry (fun r s =>
    (r = rat E Z W k yk → s = {k}) ∧ (r < rat E Z W k yk → s = ∅) ∧
    (rat E Z W k yk < r → ∃ a b, a < k ∧ k < b ∧ s = {a, b}))

/-- `Lp E Z k` is a mean proportional EK between EΘ and EZ (Θ = Lp E Z p). -/
def MeanProp (E Z : Pt) (p k : ℝ) : Prop :=
  dist E (Lp E Z k) ^ 2 = dist E (Lp E Z p) * dist E Z

/-- Loci 6, 7: finding the limiting ratio (σ = 1: K on the ray EZ; σ = -1: beyond E).
Analysis: if ΘM (M on ℓZ toward E from Z) is bisected at K and ΘE·ZM = ΘK·KM, then EK is a mean
proportional between EΘ and EZ. Synthesis: with EK that mean proportional and KM = ΘK (M on the
other side of K), ΘE·ZM = MK·KΘ, and HK cuts off EY : ZK = ΘH : ZM. -/
def LimitConstr (E Z W : Pt) (p q σ : ℝ) : Prop :=
  (∀ k m : ℝ, m < 1 → k = (p + m) / 2 →
    dist (Lp E Z p) E * dist Z (Lp E Z m) = dist (Lp E Z p) (Lp E Z k) * dist (Lp E Z k) (Lp E Z m) →
    MeanProp E Z p k) ∧
  ∀ k : ℝ, 0 < σ * k → MeanProp E Z p k →
    dist (Lp E Z p) E * dist Z (Lp E Z (2 * k - p)) =
        dist (Lp E Z (2 * k - p)) (Lp E Z k) * dist (Lp E Z k) (Lp E Z p) ∧
    ∀ y, Cut E Z W p q k y →
      rat E Z W k y = dist (Lp E Z p) (Hp E Z W p q) / dist Z (Lp E Z (2 * k - p))

/-! ## Book I, Locus 4 (p < 0) -/

/-- Case 1 (EΔ, ZA): reduced to a deficient application; one line; nearer E, greater ratio. -/
def c01 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → p < 0 →
    Problem E Z W p q (Set.Ioi 1) (Set.Ioi 0) Unique1 ∧
    NearerGreater E Z W p q (Set.Ioi 1) (Set.Ioi 0) ∧
    ∀ r x, Sol E Z W p q (Set.Ioi 1) (Set.Ioi 0) r x →
      Sbtw ℝ (Lp E Z p) (Lp E Z x) (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      dist (Lp E Z p) (Lp E Z x) * dist (Lp E Z x) (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) =
        dist (Lp E Z p) E * dist Z (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r))

/-- Case 1: the application is always possible, since ΛZ·ZD > ΛE·ZD. -/
def c02 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → p < 0 → ∀ r : ℝ, 0 < r →
    dist (Lp E Z p) E * dist Z (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) <
      dist (Lp E Z p) Z * dist Z (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
    ∃ K : Pt, Sbtw ℝ (Lp E Z p) K (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      dist (Lp E Z p) K * dist K (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) =
        dist (Lp E Z p) E * dist Z (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r))

/-- Case 2 (EΔ, ZE): exceeding application, the point between E and Z; one line; nearer E,
smaller ratio. -/
def c03 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → p < 0 →
    Problem E Z W p q (Set.Ioo 0 1) (Set.Ioi 0) Unique1 ∧
    NearerSmaller E Z W p q (Set.Ioo 0 1) (Set.Ioi 0) ∧
    ∀ r x, Sol E Z W p q (Set.Ioo 0 1) (Set.Ioi 0) r x →
      ¬ Wbtw ℝ (Lp E Z p) (Lp E Z x) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      dist (Lp E Z p) (Lp E Z x) * dist (Lp E Z x) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) =
        dist Z (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) * dist E (Lp E Z p) ∧
      Sbtw ℝ E (Lp E Z x) Z

/-- Case 3 (EΓ, ZB): deficient application, the point between E and K (K = foot of the
parallel), since ME·EK > MZ·EK; one line; nearer E, smaller ratio. -/
def c04 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → p < 0 →
    Problem E Z W p q (Set.Iio 0) (Set.Iio 0) Unique1 ∧
    NearerSmaller E Z W p q (Set.Iio 0) (Set.Iio 0) ∧
    ∀ r x, Sol E Z W p q (Set.Iio 0) (Set.Iio 0) r x →
      Sbtw ℝ (Lp E Z p) (Lp E Z x) (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      dist (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) (Lp E Z x) * dist (Lp E Z x) (Lp E Z p) =
        dist E (Lp E Z p) * dist (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) Z ∧
      Sbtw ℝ E (Lp E Z x) (Lp E Z p) ∧
      dist (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) Z * dist E (Lp E Z p) <
        dist (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) E * dist E (Lp E Z p)

/-- Case 4 (EΔ, ZB): exceeding application; one line; nearer E, smaller ratio. -/
def c05 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → p < 0 →
    Problem E Z W p q (Set.Iio 0) (Set.Ioi 0) Unique1 ∧
    NearerSmaller E Z W p q (Set.Iio 0) (Set.Ioi 0) ∧
    ∀ r x, Sol E Z W p q (Set.Iio 0) (Set.Ioi 0) r x →
      ¬ Wbtw ℝ (Lp E Z p) (Lp E Z x) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      dist (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) (Lp E Z x) * dist (Lp E Z x) (Lp E Z p) =
        dist E (Lp E Z p) * dist Z (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r))

/-- Locus 4 summary: possible in every case, for every ratio, in one way only. -/
def c06 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → p < 0 →
    Problem E Z W p q (Set.Ioi 1) (Set.Ioi 0) Unique1 ∧
    Problem E Z W p q (Set.Ioo 0 1) (Set.Ioi 0) Unique1 ∧
    Problem E Z W p q (Set.Iio 0) (Set.Iio 0) Unique1 ∧
    Problem E Z W p q (Set.Iio 0) (Set.Ioi 0) Unique1

/-! ## Locus 5 (p = 1) -/

/-- Case 1 (ΓZ, EA): exceeding application; one line; nearer E, smaller ratio. -/
def c07 : Prop :=
  ∀ (E Z W : Pt) (q : ℝ), Cfg E Z W q →
    Problem E Z W 1 q (Set.Ioi 1) (Set.Ioi 0) Unique1 ∧
    NearerSmaller E Z W 1 q (Set.Ioi 1) (Set.Ioi 0) ∧
    ∀ r x, Sol E Z W 1 q (Set.Ioi 1) (Set.Ioi 0) r x →
      ¬ Wbtw ℝ Z (Lp E Z x) (Out E Z (dist Z (Hp E Z W 1 q) / r)) ∧
      dist Z (Lp E Z x) * dist (Lp E Z x) (Out E Z (dist Z (Hp E Z W 1 q) / r)) =
        dist E Z * dist Z (Out E Z (dist Z (Hp E Z W 1 q) / r))

/-- Case 2 (EZ, EB): exceeding application, the point between E and Z; one line; nearer E,
smaller ratio. -/
def c08 : Prop :=
  ∀ (E Z W : Pt) (q : ℝ), Cfg E Z W q →
    Problem E Z W 1 q (Set.Ioo 0 1) (Set.Iio 0) Unique1 ∧
    NearerSmaller E Z W 1 q (Set.Ioo 0 1) (Set.Iio 0) ∧
    ∀ r x, Sol E Z W 1 q (Set.Ioo 0 1) (Set.Iio 0) r x →
      ¬ Wbtw ℝ Z (Lp E Z x) (Out E Z (dist Z (Hp E Z W 1 q) / r)) ∧
      dist (Out E Z (dist Z (Hp E Z W 1 q) / r)) (Lp E Z x) * dist (Lp E Z x) Z =
        dist E Z * dist Z (Out E Z (dist Z (Hp E Z W 1 q) / r)) ∧
      Sbtw ℝ E (Lp E Z x) Z

/-- Case 3 (EA, ZΔ): reduced to applying AZ·ZE to ZA deficient by a square. -/
def c09 : Prop :=
  ∀ (E Z W : Pt) (q : ℝ), Cfg E Z W q →
    ∀ r x, Sol E Z W 1 q (Set.Iio 0) (Set.Ioi 0) r x →
      Sbtw ℝ Z (Lp E Z x) (In E Z (dist Z (Hp E Z W 1 q) / r)) ∧
      dist Z (Lp E Z x) * dist (Lp E Z x) (In E Z (dist Z (Hp E Z W 1 q) / r)) =
        dist (In E Z (dist Z (Hp E Z W 1 q) / r)) Z * dist Z E

/-- Case 3 is not always possible: it fails when AZ·ZE exceeds the square on half of AZ. -/
def c10 : Prop :=
  ∀ (E Z W : Pt) (q : ℝ), Cfg E Z W q →
    (∀ r : ℝ, 0 < r →
      (dist (In E Z (dist Z (Hp E Z W 1 q) / r)) Z / 2) ^ 2 <
        dist (In E Z (dist Z (Hp E Z W 1 q) / r)) Z * dist Z E →
      sols E Z W 1 q (Set.Iio 0) (Set.Ioi 0) r = ∅) ∧
    ∃ r : ℝ, 0 < r ∧ sols E Z W 1 q (Set.Iio 0) (Set.Ioi 0) r = ∅

/-- Case 3, the limit: if ZA is bisected at K with AZ·ZE = ZK·KA then EK = ZE; and with EK = ZE
(K beyond E), HK cuts off EΘ : ZK = HZ : ZA where ZA = 2 ZK. -/
def c11 : Prop :=
  ∀ (E Z W : Pt) (q : ℝ), Cfg E Z W q →
    (∀ d : ℝ, 0 < d →
      dist (In E Z d) Z * dist Z E = dist Z (midpoint ℝ Z (In E Z d)) * dist (midpoint ℝ Z (In E Z d)) (In E Z d) →
      dist E (midpoint ℝ Z (In E Z d)) = dist Z E) ∧
    ∀ y, Cut E Z W 1 q (-1) y →
      rat E Z W (-1) y = dist (Hp E Z W 1 q) Z / dist Z (In E Z (2 * dist Z (Lp E Z (-1))))

/-- Case 3: HK (EK = ZE) cuts off the greatest ratio; nearer HK, greater; greatest = ZH : 4ZE. -/
def c12 : Prop :=
  ∀ (E Z W : Pt) (q : ℝ), Cfg E Z W q →
    MaxAt E Z W 1 q (Set.Iio 0) (Set.Ioi 0) (-1) ∧
    ∀ y, Cut E Z W 1 q (-1) y → rat E Z W (-1) y = dist Z (Hp E Z W 1 q) / (4 * dist Z E)

/-- Case 3 composition. -/
def c13 : Prop :=
  ∀ (E Z W : Pt) (q : ℝ), Cfg E Z W q → ComposeMax E Z W 1 q (Set.Iio 0) (Set.Ioi 0) (-1)

/-- Locus 5 summary: numbers of lines in cases 1, 2, 3. -/
def c14 : Prop :=
  ∀ (E Z W : Pt) (q : ℝ), Cfg E Z W q → ∀ r : ℝ, 0 < r →
    let r₀ := dist Z (Hp E Z W 1 q) / (4 * dist Z E)
    let n := fun (Rx Ry : Set ℝ) => (sols E Z W 1 q Rx Ry r).ncard
    (r = r₀ → n (Set.Ioi 1) (Set.Ioi 0) = 1 ∧ n (Set.Ioo 0 1) (Set.Iio 0) = 1 ∧
      n (Set.Iio 0) (Set.Ioi 0) = 1) ∧
    (r₀ < r → n (Set.Ioi 1) (Set.Ioi 0) = 1 ∧ n (Set.Ioo 0 1) (Set.Iio 0) = 1 ∧
      n (Set.Iio 0) (Set.Ioi 0) = 0) ∧
    (r < r₀ → n (Set.Ioi 1) (Set.Ioi 0) = 1 ∧ n (Set.Ioo 0 1) (Set.Iio 0) = 1 ∧
      n (Set.Iio 0) (Set.Ioi 0) = 2)

/-! ## Locus 6 (p > 1); Θ = Lp E Z p -/

/-- Case 1 (ΓZ, EA): exceeding application; one line; nearer E, smaller ratio. -/
def c15 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    Problem E Z W p q (Set.Ioi 1) (Set.Ioi 0) Unique1 ∧
    NearerSmaller E Z W p q (Set.Ioi 1) (Set.Ioi 0) ∧
    ∀ r x, Sol E Z W p q (Set.Ioi 1) (Set.Ioi 0) r x →
      ¬ Wbtw ℝ (Lp E Z p) (Lp E Z x) (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      dist E (Lp E Z p) * dist Z (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) =
        dist (Lp E Z p) (Lp E Z x) * dist (Lp E Z x) (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r))

/-- Case 2 (ΓZ, EB): reduced to applying ΘE·ZM to ΘM deficient by a square. -/
def c16 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    ∀ r x, Sol E Z W p q (Set.Ioi 1) (Set.Iio 0) r x →
      Sbtw ℝ (Lp E Z p) (Lp E Z x) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      dist E (Lp E Z p) * dist (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) Z =
        dist (Lp E Z p) (Lp E Z x) * dist (Lp E Z x) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r))

/-- Case 2 not always possible: it fails when ΘE·ZM exceeds the square on half of ΘM. -/
def c17 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    (∀ r : ℝ, 0 < r →
      (dist (Lp E Z p) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) / 2) ^ 2 <
        dist (Lp E Z p) E * dist Z (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) →
      sols E Z W p q (Set.Ioi 1) (Set.Iio 0) r = ∅) ∧
    ∃ r : ℝ, 0 < r ∧ sols E Z W p q (Set.Ioi 1) (Set.Iio 0) r = ∅

/-- Case 2, the limit: EK mean proportional between EΘ, EZ; KM = ΘK; join HK; ΘK > KZ. -/
def c18 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    LimitConstr E Z W p q 1 ∧
    ∀ k : ℝ, 0 < k → MeanProp E Z p k → dist (Lp E Z k) Z < dist (Lp E Z p) (Lp E Z k)

/-- Case 2: HK cuts off the least ratio among lines through H meeting EB, ZΓ; nearer, smaller. -/
def c19 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    ∀ k : ℝ, 0 < k → MeanProp E Z p k → MinAt E Z W p q (Set.Ioi 1) (Set.Iio 0) k

/-- Case 2 composition. -/
def c20 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    ∀ k : ℝ, 0 < k → MeanProp E Z p k → ComposeMin E Z W p q (Set.Ioi 1) (Set.Iio 0) k

/-- The least ratio = ΘH : (ΘE + EZ - √(4 ΘE·EZ)). -/
def c21 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    ∀ k : ℝ, 0 < k → MeanProp E Z p k → ∀ y, Cut E Z W p q k y →
      rat E Z W k y = dist (Lp E Z p) (Hp E Z W p q) /
        (dist (Lp E Z p) E + dist E Z - Real.sqrt (4 * (dist (Lp E Z p) E * dist E Z)))

/-- Case 3 (ZE, EB): exceeding application, the point between E and Z; one line; the other
lines' ratios compare as stated (nearer E, smaller). -/
def c22 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    Problem E Z W p q (Set.Ioo 0 1) (Set.Iio 0) Unique1 ∧
    NearerSmaller E Z W p q (Set.Ioo 0 1) (Set.Iio 0) ∧
    ∀ r x, Sol E Z W p q (Set.Ioo 0 1) (Set.Iio 0) r x →
      ¬ Wbtw ℝ (Lp E Z p) (Lp E Z x) (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      dist (Lp E Z p) E * dist Z (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) =
        dist (Lp E Z p) (Lp E Z x) * dist (Lp E Z x) (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      Sbtw ℝ E (Lp E Z x) Z

/-- Case 4 (EA, ZΔ): reduced to applying ZM·ΘE to ΘM deficient by a square. -/
def c23 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    ∀ r x, Sol E Z W p q (Set.Iio 0) (Set.Ioi 0) r x →
      Sbtw ℝ (Lp E Z p) (Lp E Z x) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      dist Z (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) * dist (Lp E Z p) E =
        dist (Lp E Z p) (Lp E Z x) * dist (Lp E Z x) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r))

/-- Case 4 not always possible; it is done singly when ΘM is bisected at the point found. -/
def c24 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    (∃ r : ℝ, 0 < r ∧ sols E Z W p q (Set.Iio 0) (Set.Ioi 0) r = ∅) ∧
    ∀ r : ℝ, 0 < r →
      dist (Lp E Z p) (midpoint ℝ (Lp E Z p) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r))) *
          dist (midpoint ℝ (Lp E Z p) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)))
            (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) =
        dist Z (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) * dist (Lp E Z p) E →
      ∃ a, sols E Z W p q (Set.Iio 0) (Set.Ioi 0) r = {a} ∧
        Lp E Z a = midpoint ℝ (Lp E Z p) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r))

/-- Case 4, the limit: EA mean proportional between ΘE, EZ (beyond E); MA = ΘA; join HA. -/
def c25 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p → LimitConstr E Z W p q (-1)

/-- Case 4: HA cuts off the greatest ratio among lines through H meeting ZΔ, EA; nearer, greater. -/
def c26 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    ∀ k : ℝ, k < 0 → MeanProp E Z p k → MaxAt E Z W p q (Set.Iio 0) (Set.Ioi 0) k

/-- Case 4 composition. -/
def c27 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    ∀ k : ℝ, k < 0 → MeanProp E Z p k → ComposeMax E Z W p q (Set.Iio 0) (Set.Ioi 0) k

/-- The greatest ratio = ΘH : (ΘE + EZ + √(4 ΘE·EZ)). -/
def c28 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    ∀ k : ℝ, k < 0 → MeanProp E Z p k → ∀ y, Cut E Z W p q k y →
      rat E Z W k y = dist (Lp E Z p) (Hp E Z W p q) /
        (dist (Lp E Z p) E + dist E Z + Real.sqrt (4 * (dist (Lp E Z p) E * dist E Z)))

/-- Counts per case (cases 1, 3, 2, 4) against the least ratio of case 2 and the greatest of
case 4 (Loci 6 and 7). -/
def Counts (E Z W : Pt) (p q : ℝ) (R1 R2 R3 R4 : Set ℝ × Set ℝ) : Prop :=
  ∀ k₁ k₂ y₁ y₂ : ℝ, 0 < k₁ → k₂ < 0 → MeanProp E Z p k₁ → MeanProp E Z p k₂ →
    Cut E Z W p q k₁ y₁ → Cut E Z W p q k₂ y₂ →
    let rmin := rat E Z W k₁ y₁
    let rmax := rat E Z W k₂ y₂
    rmax < rmin ∧ ∀ r : ℝ, 0 < r →
      let n := fun (R : Set ℝ × Set ℝ) => (sols E Z W p q R.1 R.2 r).ncard
      (r = rmin → n R1 = 1 ∧ n R3 = 1 ∧ n R2 = 1 ∧ n R4 = 0) ∧
      (rmax < r ∧ r < rmin → n R1 = 1 ∧ n R3 = 1 ∧ n R2 = 0 ∧ n R4 = 0) ∧
      (rmin < r → n R1 = 1 ∧ n R3 = 1 ∧ n R2 = 2 ∧ n R4 = 0) ∧
      (r = rmax → n R1 = 1 ∧ n R3 = 1 ∧ n R2 = 0 ∧ n R4 = 1) ∧
      (r < rmax → n R1 = 1 ∧ n R3 = 1 ∧ n R2 = 0 ∧ n R4 = 2)

/-- Locus 6 summary. -/
def c29 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 1 < p →
    Counts E Z W p q (Set.Ioi 1, Set.Ioi 0) (Set.Ioi 1, Set.Iio 0) (Set.Ioo 0 1, Set.Iio 0)
      (Set.Iio 0, Set.Ioi 0)

/-! ## Locus 7 (0 < p < 1) -/

/-- Case 1 (ZΓ, EA): exceeding application; one line. -/
def c30 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 →
    Problem E Z W p q (Set.Ioi 1) (Set.Ioi 0) Unique1 ∧
    ∀ r x, Sol E Z W p q (Set.Ioi 1) (Set.Ioi 0) r x →
      ¬ Wbtw ℝ (Lp E Z p) (Lp E Z x) (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      dist E (Lp E Z p) * dist (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) Z =
        dist (Lp E Z p) (Lp E Z x) * dist (Lp E Z x) (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r))

/-- Case 2 (ZE, EA): KZ > ZM, and EΘ·ZM applied to ΘM deficient by a square. -/
def c31 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 →
    ∀ r x, Sol E Z W p q (Set.Ioo 0 1) (Set.Ioi 0) r x →
      dist Z (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) < dist (Lp E Z x) Z ∧
      Sbtw ℝ (Lp E Z p) (Lp E Z x) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      dist E (Lp E Z p) * dist Z (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) =
        dist (Lp E Z x) (Lp E Z p) * dist (Lp E Z x) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r))

/-- Case 2 possible only within limits. -/
def c32 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 →
    (∃ r : ℝ, 0 < r ∧ sols E Z W p q (Set.Ioo 0 1) (Set.Ioi 0) r = ∅) ∧
    ∃ r : ℝ, 0 < r ∧ (sols E Z W p q (Set.Ioo 0 1) (Set.Ioi 0) r).Nonempty

/-- Case 2, the limit: EK mean proportional between ZE, EΘ; KM = ΘK; join HK. -/
def c33 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 → LimitConstr E Z W p q 1

/-- Case 2: the least ratio among lines through H meeting EA, ZE; nearer, smaller. -/
def c34 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 →
    ∀ k : ℝ, 0 < k → MeanProp E Z p k → MinAt E Z W p q (Set.Ioo 0 1) (Set.Ioi 0) k

/-- Case 2 composition. -/
def c35 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 →
    ∀ k : ℝ, 0 < k → MeanProp E Z p k → ComposeMin E Z W p q (Set.Ioo 0 1) (Set.Ioi 0) k

/-- The least ratio = ΘH : (ZE + ΘE - √(4 ZE·ΘE)). -/
def c36 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 →
    ∀ k : ℝ, 0 < k → MeanProp E Z p k → ∀ y, Cut E Z W p q k y →
      rat E Z W k y = dist (Lp E Z p) (Hp E Z W p q) /
        (dist Z E + dist (Lp E Z p) E - Real.sqrt (4 * (dist Z E * dist (Lp E Z p) E)))

/-- Case 3 (EB, ZE): exceeding application; one line. -/
def c37 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 →
    Problem E Z W p q (Set.Ioo 0 1) (Set.Iio 0) Unique1 ∧
    ∀ r x, Sol E Z W p q (Set.Ioo 0 1) (Set.Iio 0) r x →
      ¬ Wbtw ℝ (Lp E Z p) (Lp E Z x) (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      dist (Lp E Z p) E * dist (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) Z =
        dist (Out E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) (Lp E Z x) * dist (Lp E Z x) (Lp E Z p)

/-- Case 4 (EA, ZΔ): ΘE·ZM applied to ΘM deficient by a square. -/
def c38 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 →
    ∀ r x, Sol E Z W p q (Set.Iio 0) (Set.Ioi 0) r x →
      Sbtw ℝ (Lp E Z p) (Lp E Z x) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) ∧
      dist (Lp E Z p) E * dist Z (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r)) =
        dist (Lp E Z p) (Lp E Z x) * dist (Lp E Z x) (In E Z (dist (Lp E Z p) (Hp E Z W p q) / r))

/-- Case 4 possible only within limits. -/
def c39 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 →
    (∃ r : ℝ, 0 < r ∧ sols E Z W p q (Set.Iio 0) (Set.Ioi 0) r = ∅) ∧
    ∃ r : ℝ, 0 < r ∧ (sols E Z W p q (Set.Iio 0) (Set.Ioi 0) r).Nonempty

/-- Case 4, the limit: EK mean proportional between ZE, EΘ (beyond E); KM = KΘ; join KH. -/
def c40 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 → LimitConstr E Z W p q (-1)

/-- Case 4: HK cuts off the greatest ratio among lines through H meeting ZΔ, EA; nearer, greater. -/
def c41 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 →
    ∀ k : ℝ, k < 0 → MeanProp E Z p k → MaxAt E Z W p q (Set.Iio 0) (Set.Ioi 0) k

/-- Case 4 composition. -/
def c42 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 →
    ∀ k : ℝ, k < 0 → MeanProp E Z p k → ComposeMax E Z W p q (Set.Iio 0) (Set.Ioi 0) k

/-- The greatest ratio = ΘH : (ZE + ΘE + √(4 ZE·ΘE)). -/
def c43 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 →
    ∀ k : ℝ, k < 0 → MeanProp E Z p k → ∀ y, Cut E Z W p q k y →
      rat E Z W k y = dist (Lp E Z p) (Hp E Z W p q) /
        (dist Z E + dist (Lp E Z p) E + Real.sqrt (4 * (dist Z E * dist (Lp E Z p) E)))

/-- Locus 7 summary. -/
def c44 : Prop :=
  ∀ (E Z W : Pt) (p q : ℝ), Cfg E Z W q → 0 < p → p < 1 →
    Counts E Z W p q (Set.Ioi 1, Set.Ioi 0) (Set.Ioo 0 1, Set.Ioi 0) (Set.Ioo 0 1, Set.Iio 0)
      (Set.Iio 0, Set.Ioi 0)

/-! ## Book II, Locus 1 -/

def H2 (M Γ Z : Pt) (α β : ℝ) : Pt := M + α • (Γ - M) + β • (Z - M)

def Cfg2 (M Γ Z : Pt) (α β : ℝ) : Prop := AffineIndependent ℝ ![M, Γ, Z] ∧ α < 0 ∧ β < 0

def Cut2 (M Γ Z : Pt) (α β n s : ℝ) : Prop :=
  Collinear ℝ ({Lp M Γ n, H2 M Γ Z α β, Lp M Z s} : Set Pt)

def Sol2 (M Γ Z : Pt) (α β : ℝ) (Rn Rs : Set ℝ) (r n : ℝ) : Prop :=
  n ∈ Rn ∧ ∃ s ∈ Rs, Cut2 M Γ Z α β n s ∧ dist Γ (Lp M Γ n) / dist Z (Lp M Z s) = r

def Problem2 (M Γ Z : Pt) (α β : ℝ) (Rn Rs : Set ℝ) (P : ℝ → Set ℝ → Prop) : Prop :=
  ∀ A₁ A₂ B₁ B₂ : Pt, A₁ ≠ A₂ → B₁ ≠ B₂ →
    P (dist A₁ A₂ / dist B₁ B₂) {n | Sol2 M Γ Z α β Rn Rs (dist A₁ A₂ / dist B₁ B₂) n} ∧
    ∀ n, Sol2 M Γ Z α β Rn Rs (dist A₁ A₂ / dist B₁ B₂) n →
      Constructible {M, Γ, Z, H2 M Γ Z α β, A₁, A₂, B₁, B₂} (Lp M Γ n)

/-- Case 1 (ΓB, ZE): one line, found through Θ (ΓH ∩ ΔE) and KΛ ∥ AB, where ΓN : ΘN' = ΓH : HΘ. -/
def c45 : Prop :=
  ∀ (M Γ Z : Pt) (α β : ℝ), Cfg2 M Γ Z α β →
    Problem2 M Γ Z α β (Set.Iio 0) (Set.Ioi 1) Unique1 ∧
    ∀ θ, Collinear ℝ ({Γ, H2 M Γ Z α β, Lp M Z θ} : Set Pt) →
      ∀ n t : ℝ, n ≠ 1 →
        Collinear ℝ ({Lp M Γ n, H2 M Γ Z α β, Lp M Z θ + t • (Γ - M)} : Set Pt) →
        dist Γ (Lp M Γ n) / dist (Lp M Z θ) (Lp M Z θ + t • (Γ - M)) =
          dist Γ (H2 M Γ Z α β) / dist (H2 M Γ Z α β) (Lp M Z θ)

/-- Case 2 (ΓB, ZM): needs the ratio greater than ΓM : MZ; then one line. -/
def c46 : Prop :=
  ∀ (M Γ Z : Pt) (α β : ℝ), Cfg2 M Γ Z α β →
    Problem2 M Γ Z α β (Set.Iio 0) (Set.Ioo 0 1) (fun r s =>
      (s.Nonempty → dist Γ M / dist M Z < r) ∧ (dist Γ M / dist M Z < r → ∃ x, s = {x}))

/-- Case 2: the given ratio must be greater than ΓM : MZ. -/
def c47 : Prop :=
  ∀ (M Γ Z : Pt) (α β : ℝ), Cfg2 M Γ Z α β →
    ∀ r n, Sol2 M Γ Z α β (Set.Iio 0) (Set.Ioo 0 1) r n → dist Γ M / dist M Z < r

/-- Case 3 (ΓA, ZΔ): one line. -/
def c48 : Prop :=
  ∀ (M Γ Z : Pt) (α β : ℝ), Cfg2 M Γ Z α β →
    Problem2 M Γ Z α β (Set.Ioi 1) (Set.Iio 0) Unique1

/-- Case 4 (ΓM, ZΔ): needs the ratio less than ΓM : MZ; then solvable, the point between Θ and M. -/
def c49 : Prop :=
  ∀ (M Γ Z : Pt) (α β : ℝ), Cfg2 M Γ Z α β →
    Problem2 M Γ Z α β (Set.Ioo 0 1) (Set.Iio 0) (fun r s =>
      (s.Nonempty → r < dist Γ M / dist M Z) ∧ (r < dist Γ M / dist M Z → s.Nonempty)) ∧
    ∀ θ, Collinear ℝ ({Γ, H2 M Γ Z α β, Lp M Z θ} : Set Pt) →
      ∀ n s : ℝ, n ∈ Set.Ioo 0 1 → s < 0 → Cut2 M Γ Z α β n s →
        Sbtw ℝ (Lp M Z θ) (Lp M Z s) M

/-- Case 4: the given ratio must be less than ΓM : MZ. -/
def c50 : Prop :=
  ∀ (M Γ Z : Pt) (α β : ℝ), Cfg2 M Γ Z α β →
    ∀ r n, Sol2 M Γ Z α β (Set.Ioo 0 1) (Set.Iio 0) r n → r < dist Γ M / dist M Z

end

end OldestOpen.Listed.r4u02.Blind
