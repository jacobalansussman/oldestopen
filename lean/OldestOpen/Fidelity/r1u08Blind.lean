import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r1u08, blind statements

Conventions.
- Plane geometry in `OldestOpen.Euclid.Pt`; area is `OldestOpen.Euclid.area` (Lebesgue measure).
- A square `a b c d` (corners in order) is `IsSq a b c d`: `a ≠ b`, `b - a ⟂ d - a`, `‖b - a‖ = ‖d - a‖`,
  `c = b + d - a`. A rectangle drops the equal-sides condition.
- Ratios of magnitudes are quotients of positive reals.
- Quadratrix (c27–c29): side `a`, centre of the quarter circle at the origin, the base line (AΔ / ΓΔ) is the
  x-axis. At time `t ∈ [0,1)` the turning radius makes angle `(π/2)(1-t)` with the base and the moving line
  is at height `a(1-t)`. Arc lengths are radius times angle. The end point Θ of the curve on the base is taken
  as the limit of the curve's points, since the motion does not itself produce it.
- Sulbasutra cord procedures (c32, c35) are stated as the facts about the cord triangle that fix the corner.
- c50 is read as: the side of the paitrki altar is a third of the side of the square equal to the mahavedi.
- Records with no def: c01–c17, c19, c26, c30, c34.
-/

namespace OldestOpen.Listed.r1u08.Blind

open OldestOpen.Euclid EuclideanGeometry Real Filter Topology

/-- Square with corners `a b c d` in order. -/
def IsSq (a b c d : Pt) : Prop :=
  a ≠ b ∧ inner ℝ (b - a) (d - a) = 0 ∧ ‖b - a‖ = ‖d - a‖ ∧ c = b + d - a

/-- Rectangle with corners `a b c d` in order. -/
def IsRect (a b c d : Pt) : Prop :=
  a ≠ b ∧ a ≠ d ∧ inner ℝ (b - a) (d - a) = 0 ∧ c = b + d - a

/-- c18: a line parallel to a side of a parallelogram cuts the other side and the area in the same ratio. -/
def c18 : Prop :=
  ∀ (a b d : Pt) (lam : ℝ), AffineIndependent ℝ ![a, b, d] → 0 < lam → lam < 1 →
    let c := b + d - a
    let e := a + lam • (b - a)
    let f := d + lam • (b - a)
    area (convexHull ℝ {a, e, f, d}) * dist e b = area (convexHull ℝ {e, b, c, f}) * dist a e

/-- c20: alternation. -/
def c20 : Prop :=
  ∀ A B C D : ℝ, 0 < A → 0 < B → 0 < C → 0 < D → A / B = C / D → A / C = B / D

/-- c21: whole to whole as each to each. -/
def c21 : Prop :=
  ∀ A B C D : ℝ, 0 < A → 0 < B → 0 < C → 0 < D → A / B = C / D →
    (A + C) / (B + D) = A / B ∧ (A + C) / (B + D) = C / D

/-- c22: moving the excess of the greater part over the half to the smaller part equalises them. -/
def c22 : Prop :=
  ∀ x y : ℝ, 0 < y → y < x →
    x - (x - (x + y) / 2) = y + (x - (x + y) / 2)

/-- c23: the equal (the half) is the arithmetic mean of the greater and the lesser. -/
def c23 : Prop :=
  ∀ x y : ℝ, 0 < y → y < x → x - (x + y) / 2 = (x + y) / 2 - y

/-- c24: taking `p` from one of two equals and adding it to the other, the other exceeds the first by
twice `p` and the mean (the original equal) by `p`. -/
def c24 : Prop :=
  ∀ m p : ℝ, 0 < p → p < m → (m + p) - (m - p) = 2 * p ∧ (m + p) - m = p

/-- c25: equal lines AA, BB, CC of length `l`; AE = p taken from AA, CD = p added to CC (CF = p);
DCC exceeds EA by CD and CF, and exceeds BB by CD. -/
def c25 : Prop :=
  ∀ l p : ℝ, 0 < p → p < l →
    let EA := l - p
    let DCC := l + p
    let CD := p
    let CF := p
    DCC - EA = CD + CF ∧ DCC - l = CD

/-- c27: principal property of the quadratrix: whole arc : arc EΔ = BA : ZΘ. -/
def c27 : Prop :=
  ∀ (a t r : ℝ) (Z : ℝ × ℝ), 0 < a → 0 ≤ t → t < 1 → 0 < r →
    let φ := (π / 2) * (1 - t)
    Z = (r * cos φ, r * sin φ) → Z.2 = a * (1 - t) →
    (a * (π / 2)) / (a * φ) = a / Z.2

/-- The quadratrix point at angle `φ ∈ (0, π/2]`: its distance from the centre along the base. -/
noncomputable def quadX (a φ : ℝ) : ℝ := (a * φ / (π / 2)) * (cos φ / sin φ)

/-- c28: arc ΔEB : BΓ = BΓ : ΓΘ, Θ the end of the quadratrix on the base. -/
def c28 : Prop :=
  ∀ a θ : ℝ, 0 < a → Tendsto (quadX a) (𝓝[>] 0) (𝓝 θ) →
    (a * (π / 2)) / a = a / θ

/-- c29: the third proportional to ΘΓ, ΓB equals the arc BEΔ, four times it is the circumference, and
circumference times radius is twice the circle. -/
def c29 : Prop :=
  ∀ a θ : ℝ, 0 < a → Tendsto (quadX a) (𝓝[>] 0) (𝓝 θ) →
    a ^ 2 / θ = a * (π / 2) ∧ 4 * (a ^ 2 / θ) = 2 * π * a ∧
    ∀ c : Pt, (2 * π * a) * a = 2 * area (Metric.ball c a)

/-- `baudhayana-sulbasutra-1-4`, the independent statement. -/
def c31 : Prop :=
  ∀ O E : Pt, O ≠ E →
    ∃ c₁ c₂ c₃ c₄ v : Pt,
      Constructible {O, E} c₁ ∧ Constructible {O, E} c₂ ∧
      Constructible {O, E} c₃ ∧ Constructible {O, E} c₄ ∧
      inner ℝ v (E - O) = 0 ∧ ‖v‖ = ‖E - O‖ ∧
      c₁ = O + (E - O) + v ∧ c₂ = O + (E - O) - v ∧ c₃ = O - (E - O) - v ∧ c₄ = O - (E - O) + v

/-- `baudhayana-sulbasutra-1-5`, the independent statement. -/
def c32 : Prop :=
  ∀ (W E P : Pt) (s : ℝ), 0 < s → dist W E = s → dist E P = 3 / 4 * s → dist W P = 5 / 4 * s →
    ∠ W E P = π / 2

/-- `baudhayana-sulbasutra-1-6`, the independent statement. -/
def c33 : Prop :=
  ∀ W E P Q : Pt, W ≠ E → P ≠ Q →
    ∃ c₁ c₂ c₃ c₄ v : Pt,
      Constructible {W, E, P, Q} c₁ ∧ Constructible {W, E, P, Q} c₂ ∧
      Constructible {W, E, P, Q} c₃ ∧ Constructible {W, E, P, Q} c₄ ∧
      inner ℝ v (E - W) = 0 ∧ ‖v‖ = dist P Q / 2 ∧
      c₁ = E + v ∧ c₂ = E - v ∧ c₃ = W - v ∧ c₄ = W + v

/-- `baudhayana-sulbasutra-1-8`, the independent statement. -/
def c35 : Prop :=
  ∀ (W E P : Pt) (s : ℝ), 0 < s → dist W E = s → dist E P = 5 / 12 * s → dist W P = 13 / 12 * s →
    ∠ W E P = π / 2

/-- `baudhayana-sulbasutra-1-9`, the independent statement. -/
def c36 : Prop :=
  ∀ a b c d : Pt, IsSq a b c d → dist a c ^ 2 = 2 * dist a b ^ 2

/-- `baudhayana-sulbasutra-1-10`, the independent statement. -/
def c37 : Prop :=
  ∀ a b c d : Pt, IsRect a b c d → dist a d ^ 2 = 2 * dist a b ^ 2 → dist a c ^ 2 = 3 * dist a b ^ 2

/-- `baudhayana-sulbasutra-1-11`, the independent statement. -/
def c38 : Prop :=
  ∀ s T t : ℝ, 0 < s → 0 < T → 0 < t → T ^ 2 = 3 * s ^ 2 → t ^ 2 = s ^ 2 / 3 → t ^ 2 = T ^ 2 / 9

/-- `baudhayana-sulbasutra-1-12`, the independent statement. -/
def c39 : Prop :=
  ∀ a b c d : Pt, IsRect a b c d → dist a c ^ 2 = dist a b ^ 2 + dist a d ^ 2

/-- `baudhayana-sulbasutra-1-13`, the independent statement. -/
def c40 : Prop :=
  ∀ p ∈ [((3 : ℕ), (4 : ℕ)), (12, 5), (15, 8), (7, 24), (12, 35), (15, 36)],
    ∃ c : ℕ, p.1 ^ 2 + p.2 ^ 2 = c ^ 2

/-- `baudhayana-sulbasutra-2-1`, the independent statement. -/
def c41 : Prop :=
  ∀ (a b c d : Pt) (l : ℝ), IsSq a b c d → 0 < l → l ≤ dist a b →
    let p := a + (l / dist a b) • (d - a)
    let q := p + (b - a)
    dist a q ^ 2 = dist a b ^ 2 + l ^ 2

/-- `baudhayana-sulbasutra-2-2`, the independent statement. -/
def c42 : Prop :=
  ∀ (b q x : Pt) (l L : ℝ), 0 < l → l < L → dist b q = l → inner ℝ (x - q) (b - q) = 0 → dist b x = L →
    dist q x ^ 2 = L ^ 2 - l ^ 2

/-- `baudhayana-sulbasutra-2-3`, the independent statement. -/
def c43 : Prop :=
  ∀ a b c d : Pt, IsSq a b c d →
    let m := midpoint ℝ a c
    area (convexHull ℝ {a, c, c + (d - m), a + (d - m)}) = area (convexHull ℝ {a, b, c, d})

/-- `baudhayana-sulbasutra-2-5`, the independent statement. -/
def c44 : Prop :=
  ∀ L b : ℝ, 0 < b → b < L → L * b = (b + (L - b) / 2) ^ 2 - ((L - b) / 2) ^ 2

/-- `baudhayana-sulbasutra-2-7`, the independent statement. -/
def c45 : Prop :=
  ∀ (a b c d : Pt) (s : ℝ), IsSq a b c d → 0 < s → dist a b ^ 2 = 2 * s ^ 2 →
    let m := midpoint ℝ a b
    dist m c = dist m d ∧ area (convexHull ℝ {m, c, d}) = s ^ 2

/-- `baudhayana-sulbasutra-2-8`, the independent statement. -/
def c46 : Prop :=
  ∀ (a b c d : Pt) (s : ℝ), IsRect a b c d → 0 < s → dist a b * dist a d = 2 * s ^ 2 →
    let p := midpoint ℝ a b
    let q := midpoint ℝ b c
    let r := midpoint ℝ c d
    let u := midpoint ℝ d a
    dist p q = dist q r ∧ dist q r = dist r u ∧ dist r u = dist u p ∧
      area (convexHull ℝ {p, q, r, u}) = s ^ 2

/-- `baudhayana-sulbasutra-2-9`, the independent statement. -/
def c47 : Prop :=
  ∀ s : ℝ, 0 < s → π * (s / 2 + (s * √2 / 2 - s / 2) / 3) ^ 2 = s ^ 2

/-- `baudhayana-sulbasutra-2-10`, the independent statement. -/
def c48 : Prop :=
  ∀ d : ℝ, 0 < d →
    (d * (1 - 28 / (8 * 29) - 1 / (8 * 29 * 6) + 1 / (8 * 29 * 6 * 8))) ^ 2 = π * (d / 2) ^ 2

/-- `baudhayana-sulbasutra-2-11`, the independent statement. -/
def c49 : Prop :=
  ∀ d : ℝ, 0 < d → (13 / 15 * d) ^ 2 ≠ π * (d / 2) ^ 2

/-- `baudhayana-sulbasutra-3-11`, the independent statement. -/
def c50 : Prop :=
  ∀ M S t : ℝ, 0 < M → 0 < S → S ^ 2 = M → t = S / 3 → t ^ 2 = M / 9

end OldestOpen.Listed.r1u08.Blind
