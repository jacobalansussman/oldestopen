import Mathlib
import OldestOpen.Euclid.Basic

/-!
Blind statements for unit r1u07 (Aristotle). Statements only.
Conventions:
* Plane points are `Pt` from `OldestOpen.Euclid.Basic`; space points are `E3`.
* Magnitudes (lengths, times) are positive reals; ratios a:b = c:d are written a*d = b*c.
* Greek "number" (arithmos) is a natural number ≥ 2; the unit is 1 and is not a number.
* Rainbow (Meteor. III.5): K is the observer and the centre of the circle/sphere on which
  the reflecting point M lies, H the sun.  For c07/c08 the observer is at the origin of a
  horizontal plane, the sun has elevation θ, the rainbow circle has its centre at distance
  c from K on the anti-solar axis and radius ρ; the point at angle φ on the circle has
  height ρ sin φ cos θ - c sin θ.  The visible part is measured by its angle.
-/

namespace OldestOpen.Listed.r1u07.Blind

open EuclideanGeometry OldestOpen.Euclid

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- signed area (cross product) of u, v in the plane, used to fix a side of a line -/
noncomputable def cross (u v : Pt) : ℝ := u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0

/-- c02: on one semicircle (one side of HK) of the circle about K through M, only one
point M' gives M'H : M'K = MH : MK. -/
def c02 : Prop :=
  ∀ H K M M' : Pt, H ≠ K → dist K M' = dist K M →
    0 < cross (K - H) (M - H) → 0 < cross (K - H) (M' - H) →
    dist M' H * dist M K = dist M H * dist M' K → M' = M

/-- c03: MH subtends the greater angle of triangle KMH (the angle at K), so MH > MK. -/
def c03 : Prop :=
  ∀ H K M : Pt, ∠ H K M > ∠ K H M → dist M H > dist M K

/-- c04: the construction of D, B, F and P (P on HK produced beyond K) can be made. -/
def c04 : Prop :=
  ∀ H K M : Pt, H ≠ K → 0 < dist M K → dist M K < dist M H →
    ∃ d b f : ℝ, ∃ P : Pt, 0 < d ∧ 0 < b ∧ 0 < f ∧
      d * dist M K = b * dist M H ∧ (b + f) * b = d * d ∧
      (∃ t : ℝ, 0 < t ∧ P = K + t • (K - H)) ∧ f * dist K P = b * dist K H

/-- c05: with that construction, F:KH = B:KP = D:PM, and the circle about P with radius PM
passes through exactly the points X with XH : XK = MH : MK. -/
def c05 : Prop :=
  ∀ H K M P : Pt, ∀ d b f : ℝ, H ≠ K → 0 < dist M K → dist M K < dist M H →
    0 < d → 0 < b → 0 < f → d * dist M K = b * dist M H → (b + f) * b = d * d →
    (∃ t : ℝ, 0 < t ∧ P = K + t • (K - H)) → f * dist K P = b * dist K H →
    f * dist P M = d * dist K H ∧
    ∀ X : Pt, (dist X H * dist M K = dist M H * dist X K ↔ dist X P = dist M P)

/-- foot of the perpendicular from X to the line HK, in space -/
noncomputable def foot (H K X : E3) : E3 :=
  H + (@inner ℝ _ _ (X - H) (K - H) / ‖K - H‖ ^ 2) • (K - H)

/-- c06: rotating the triangle HMK about the axis HK, the perpendiculars from M all fall
on one point O of the axis and are equal, so O is the centre of the circle. -/
def c06 : Prop :=
  ∀ H K M M' : E3, H ≠ K → dist M' H = dist M H → dist M' K = dist M K →
    foot H K M' = foot H K M ∧ dist M' (foot H K M') = dist M (foot H K M)

/-- angles φ ∈ [0, 2π) of the rainbow circle that lie above the horizon -/
def arcAbove (c ρ θ : ℝ) : Set ℝ :=
  {φ | φ ∈ Set.Ico 0 (2 * Real.pi) ∧ 0 < ρ * Real.sin φ * Real.cos θ - c * Real.sin θ}

/-- c07: sun on the horizon: the horizon cuts off a semicircle; sun higher: always less. -/
def c07 : Prop :=
  ∀ c ρ : ℝ, 0 < c → 0 < ρ →
    MeasureTheory.volume (arcAbove c ρ 0) = ENNReal.ofReal Real.pi ∧
    ∀ θ, 0 < θ → θ ≤ Real.pi / 2 →
      MeasureTheory.volume (arcAbove c ρ θ) < ENNReal.ofReal Real.pi

/-- c08: when the sun is higher the centre is below the horizon and the visible part is
less than a semicircle, and the higher the sun (meridian = highest) the smaller it is. -/
def c08 : Prop :=
  ∀ c ρ : ℝ, 0 < c → 0 < ρ →
    (∀ θ, 0 < θ → θ ≤ Real.pi / 2 →
      -c * Real.sin θ < 0 ∧
      MeasureTheory.volume (arcAbove c ρ θ) < ENNReal.ofReal Real.pi) ∧
    ∀ θ₁ θ₂, 0 ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ Real.pi / 2 →
      MeasureTheory.volume (arcAbove c ρ θ₂) ≤ MeasureTheory.volume (arcAbove c ρ θ₁)

/-- c09: subtracting a number (≥ 2) or a unit from a (greater) number leaves a number. -/
def c09 : Prop :=
  ∀ n m : ℕ, 2 ≤ n → (2 ≤ m ∨ m = 1) → m < n → 2 ≤ n - m

/-- c10: an equilateral rectangle (square) equals an oblong one exactly when its side is
the mean proportional. -/
def c10 : Prop :=
  ∀ a b s : ℝ, 0 < a → 0 < b → 0 < s → (s ^ 2 = a * b ↔ a / s = s / b)

/-- c11: if the triangle has angles equal to two right angles, the (convex) quadrilateral
has four right angles. -/
def c11 : Prop :=
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C + ∠ A B C + ∠ B C A = Real.pi) →
  ∀ A B C D X : Pt, AffineIndependent ℝ ![A, B, C] → Sbtw ℝ A X C → Sbtw ℝ B X D →
    ∠ D A B + ∠ A B C + ∠ B C D + ∠ C D A = 2 * Real.pi

/-- c12: the advanced leg HB is the hypotenuse, its square is the square on the upright
leg HA plus that on AB, so it cannot equal HA. -/
def c12 : Prop :=
  ∀ H A B : Pt, ∠ H A B = Real.pi / 2 → A ≠ B →
    dist H B ^ 2 = dist H A ^ 2 + dist A B ^ 2 ∧ dist H B ≠ dist H A

/-- c13: with one leg upright, an unbent advanced leg would be greater (the hypotenuse). -/
def c13 : Prop :=
  ∀ H A B : Pt, ∠ H A B = Real.pi / 2 → A ≠ B → dist H A < dist H B

/-- c14: two sides of the bend are greater than the one. -/
def c14 : Prop :=
  ∀ A B C : Pt, ¬ Collinear ℝ {A, B, C} → dist A C < dist A B + dist B C

/-- c15: no point is next to a point (on a line). -/
def c15 : Prop := ∀ x y : ℝ, x < y → ∃ z, x < z ∧ z < y

/-- `aristotle-physics-mathematical-passages-iii-6-same-ratio`, the independent statement. -/
def c19 : Prop :=
  ∀ M q : ℝ, 0 < M → 0 < q → q < 1 →
    ∀ n : ℕ, ∑ k ∈ Finset.range n, q * (1 - q) ^ k * M < M

/-- `aristotle-physics-mathematical-passages-iii-6-same-amount`, the independent statement. -/
def c20 : Prop := ∀ M a : ℝ, 0 < M → 0 < a → ∃ n : ℕ, M ≤ n * a

/-- `aristotle-physics-mathematical-passages-iii-6-addition-bounded`, the independent statement. -/
def c21 : Prop :=
  ∀ M q : ℝ, 0 < M → 0 < q → q < 1 →
    (∀ n : ℕ, ∑ k ∈ Finset.range n, q * (1 - q) ^ k * M
        < ∑ k ∈ Finset.range (n + 1), q * (1 - q) ^ k * M) ∧
    (∃ B : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, q * (1 - q) ^ k * M ≤ B) ∧
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, M * (1 - q) ^ n < ε

/-- `aristotle-physics-mathematical-passages-iii-7-number-magnitude`, the independent statement. -/
def c22 : Prop :=
  (∃ u : ℕ, 0 < u ∧ ∀ n : ℕ, 0 < n → u ≤ n) ∧ (∀ n : ℕ, ∃ m : ℕ, n < m) ∧
  ∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ y < x

/-- `aristotle-physics-mathematical-passages-iii-7-same-ratio-cut`, the independent statement. -/
def c24 : Prop :=
  ∀ M a b : ℝ, 0 < M → 0 < a → 0 < b →
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + y = M ∧ x * b = y * a

/-- `aristotle-physics-mathematical-passages-vi-1-not-next`, the independent statement. -/
def c26 : Prop := ∀ x y : ℝ, x < y → ∃ z, x < z ∧ z < y

end OldestOpen.Listed.r1u07.Blind
