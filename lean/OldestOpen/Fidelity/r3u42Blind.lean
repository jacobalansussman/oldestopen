import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u42, blind statements (Theon of Smyrna, *Expositio*; Adrastus' fragments in Theon)

Statements only; no proofs.

Conventions not fixed by the rules:
* Plane figures live in `Pt` (OldestOpen.Euclid.Basic); space figures in `E3 := EuclideanSpace ℝ (Fin 3)`,
  volumes are Lebesgue measure (`vol`).
* Solids whose volumes are compared by ratio only (cube, cylinder, sphere, similar solids) are placed about the
  origin / axes; Lebesgue measure is isometry invariant, so nothing is lost.
* The circumference of a circle of diameter `d` is `π * d`; the surface of a sphere of radius `s` is the derivative
  in `s` of the volume of the ball of radius `s` (Minkowski content), so its quarter is compared with a disk area.
* Musical ratios are ratios of numbers in ℚ; string lengths in c09 are rationals, with nete hyperbolaion 10368,
  mese its double (octave) and proslambanomenos its quadruple (double octave, the whole string).
* On a sphere with centre `O`, a great circle with normal `n` is `{P | dist P O = ρ ∧ ⟪P - O, n⟫ = 0}`;
  the height of `P` over the plane with normal `u` is `⟪P - O, u⟫`. "Two circles bisect each other" means they
  meet in exactly one pair of diametrically opposite points.
* A body moving uniformly on a circle is `t ↦ centre + R * exp ((α + ω t) i)` in ℂ.
* c20/c21/c22/c40/c43 follow the source's numbers (circumference = 3 1/7 diameters, so 14:11, which is false
  exactly; foot = 16 · 12 = 192 grain diameters; earth diameter 80182 stades).
* c39 reads "three times and about a seventh more" as Archimedes' bounds 3 < π < 3 1/7 (rule R8).
-/

namespace OldestOpen.Listed.r3u42.Blind

open Real EuclideanGeometry OldestOpen.Euclid MeasureTheory
open scoped Pointwise

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume of a solid (Lebesgue measure, as a real). -/
noncomputable def vol (s : Set E3) : ℝ := (volume s).toReal

/-! ## Arithmetic and harmonics -/

/-- Superparticular (epimorios): `a` exceeds `b` by the `k`-th part of `b`. -/
def Superparticular (a b k : ℕ) : Prop := 0 < b ∧ b < a ∧ 2 ≤ k ∧ (a - b) * k = b

/-- Pythmen: `a : b` is in least terms, the terms prime to one another. -/
def Pythmen (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ ∀ c d : ℕ, 0 < c → 0 < d → a * d = b * c → a ≤ c ∧ b ≤ d

/-- The tone (9:8) cannot be halved: no rational square root; the base 9:8 differs by an indivisible unit;
216:243 has excess 27, not split equally but into 13 and 14. -/
def c01 : Prop :=
  (¬ ∃ q : ℚ, 0 < q ∧ q ^ 2 = 9 / 8) ∧
  (9 - 8 = 1 ∧ Pythmen 9 8 ∧ ¬ ∃ m : ℕ, 8 < m ∧ m < 9) ∧
  (243 * 8 = 216 * 9 ∧ 243 - 216 = 27 ∧ (¬ ∃ m : ℕ, 216 < m ∧ m < 243 ∧ m - 216 = 243 - m) ∧ 13 + 14 = 27)

/-- Proportion example: as 2 to 1, so 8 to 4. -/
def c02 : Prop := (2 : ℚ) / 1 = 8 / 4

/-- Consonances: 3:2 and 4:3 superparticular; triple = octave and fifth, quadruple = double octave;
fourth = two tones and a leimma; fifth = three tones and a leimma; octave = fifth and fourth. -/
def c03 : Prop :=
  Superparticular 3 2 2 ∧ Superparticular 4 3 3 ∧
  (3 : ℚ) = 2 * (3 / 2) ∧ (4 : ℚ) = 2 * 2 ∧
  (4 / 3 : ℚ) = (9 / 8) ^ 2 * (256 / 243) ∧ (3 / 2 : ℚ) = (9 / 8) ^ 3 * (256 / 243) ∧
  (2 : ℚ) = (3 / 2) * (4 / 3)

/-- Superparticular examples. -/
def c04 : Prop :=
  Superparticular 4 3 3 ∧ Superparticular 6 4 2 ∧ Superparticular 3 2 2 ∧ Superparticular 5 4 4 ∧
  Superparticular 10 8 4

/-- Multiples: double first and least, increasing without end; superparticulars: 3:2 first and greatest,
decreasing without end (the half the greatest part). -/
def c05 : Prop :=
  (∀ n : ℕ, 2 ≤ n → (2 : ℚ) ≤ n) ∧ (∀ m n : ℕ, 2 ≤ m → m < n → (m : ℚ) < n) ∧
  (∀ n : ℕ, 2 ≤ n → ((n : ℚ) + 1) / n ≤ 3 / 2) ∧
  (∀ m n : ℕ, 2 ≤ m → m < n → ((n : ℚ) + 1) / n < ((m : ℚ) + 1) / m) ∧
  (∀ n : ℕ, 2 ≤ n → (1 : ℚ) / n ≤ 1 / 2)

/-- Pythmenes: k:1 for k-fold ratios, (k+1):k for superparticulars; 4:2, 6:3 double; infinitely many in
greater terms. -/
def c06 : Prop :=
  (∀ k : ℕ, 2 ≤ k → Pythmen k 1 ∧ ∀ N : ℕ, ∃ c d : ℕ, N < d ∧ c = k * d) ∧
  (∀ k : ℕ, 2 ≤ k → Pythmen (k + 1) k ∧ ∀ N : ℕ, ∃ c d : ℕ, N < d ∧ c * k = d * (k + 1)) ∧
  4 = 2 * 2 ∧ 6 = 2 * 3

/-- Means in order that are not proportional; 1, 2, 4 proportional. -/
def c07 : Prop :=
  (1 : ℚ) / 2 ≠ 2 / 3 ∧ (2 : ℚ) / 3 ≠ 3 / 4 ∧ 2 * 2 ≠ 1 * 3 ∧
  (∀ n : ℕ, 3 ≤ n → n ≤ 5 → n * n ≠ 1 * 10) ∧ (1 : ℚ) / 2 = 2 / 4

/-- Thrasyllus' examples: geometric 3, 6, 12; harmonic 6, 8, 12 (the same third part of the extremes). -/
def c08 : Prop :=
  (6 : ℚ) / 3 = 12 / 6 ∧ (8 : ℚ) - 6 = 6 / 3 ∧ (12 : ℚ) - 8 = 12 / 3

/-- Filling the tetrachords: adding an eighth lowers a tone, removing a ninth raises a tone; fourth = two tones
and leimma; starting from 10368 all the numbers are whole. -/
def c09 : Prop :=
  (∀ L : ℝ, 0 < L → (L + L / 8) / L = 9 / 8 ∧ L / (L - L / 9) = 9 / 8) ∧
  (4 / 3 : ℚ) / (9 / 8) ^ 2 = 256 / 243 ∧
  (let N : ℚ := 10368
   let dh := 9 / 8 * N; let th := 9 / 8 * dh; let nd := 4 / 3 * N; let ch := 8 / 9 * nd
   let pd := 9 / 8 * nd; let td := 9 / 8 * pd; let ts := 9 / 8 * td; let me := 2 * N
   let ms := 8 / 9 * me; let cd := 8 / 9 * ms; let dm := 9 / 8 * me; let pm := 9 / 8 * dm
   let hm := 4 / 3 * me; let cm := 8 / 9 * hm; let hh := 9 / 8 * hm; let ph := 9 / 8 * hh
   let pr := 4 * N; let hy := 8 / 9 * pr
   (∀ x ∈ [dh, th, nd, ch, pd, td, ts, me, ms, cd, dm, pm, hm, cm, hh, ph, pr, hy], ∃ n : ℕ, x = n) ∧
   nd / th = 256 / 243 ∧ me / ts = 256 / 243 ∧ hm / pm = 256 / 243 ∧ hy / ph = 256 / 243 ∧
   4 / 3 * pd = me ∧ 4 / 3 * hm = hy)

/-- 5 is the arithmetic mean of any two numbers summing to 10. -/
def c10 : Prop :=
  (∀ a b : ℕ, 0 < a → 0 < b → a + b = 10 → (a : ℤ) - 5 = 5 - b) ∧
  9 + 1 = 10 ∧ 8 + 2 = 10 ∧ 7 + 3 = 10 ∧ 6 + 4 = 10

/-- Generated within the decad: a product of two numbers (each ≥ 2). -/
def Generated (n : ℕ) : Prop := ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = n
/-- Generates within the decad: times some number ≥ 2 gives a number ≤ 10. -/
def Generates (n : ℕ) : Prop := ∃ m : ℕ, 2 ≤ m ∧ n * m ≤ 10

def c11 : Prop :=
  (∀ n : ℕ, 2 ≤ n → n ≤ 10 → (¬ Generates n ∧ ¬ Generated n ↔ n = 7)) ∧
  (2 * 2 = 4 ∧ 4 * 2 = 8) ∧ (2 * 3 = 6 ∧ ¬ Generates 6) ∧ (¬ Generated 3 ∧ ¬ Generated 5) ∧
  3 * 3 = 9 ∧ 3 * 2 = 6 ∧ 5 * 2 = 10

/-- Adrastus' rule: first, first + second, first + 2·second + third. -/
def adrastus (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.1, t.1 + t.2.1, t.1 + 2 * t.2.1 + t.2.2)

def c12 : Prop :=
  (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a * c = b * b → a * (a + 2 * b + c) = (a + b) * (a + b)) ∧
  (∀ n : ℕ, adrastus^[n] (1, 1, 1) = (1, n + 1, (n + 1) ^ 2))

/-- Resolution: least; middle − least; greatest − least − 2·(middle − least). The middle term of a geometric
triple is the second; the least and greatest are the outer two. -/
def resolve (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (min t.1 t.2.2, t.2.1 - min t.1 t.2.2, max t.1 t.2.2 - min t.1 t.2.2 - 2 * (t.2.1 - min t.1 t.2.2))

def c13 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → b < c → a * c = b * b →
    (0 < (resolve (a, b, c)).2.1 ∧ 0 < (resolve (a, b, c)).2.2 ∧
      (resolve (a, b, c)).1 * (resolve (a, b, c)).2.2 = (resolve (a, b, c)).2.1 * (resolve (a, b, c)).2.1 ∧
      adrastus (resolve (a, b, c)) = (a, b, c)) ∧
    ∃ n : ℕ, 0 < (resolve^[n] (a, b, c)).1 ∧ (resolve^[n] (a, b, c)).1 = (resolve^[n] (a, b, c)).2.1 ∧
      (resolve^[n] (a, b, c)).2.1 = (resolve^[n] (a, b, c)).2.2

/-- Arithmetic mean: twice the mean is the sum of the extremes; 3, 2, 1. -/
def c14 : Prop :=
  (∀ a b c : ℕ, 0 < c → c < b → b < a → a - b = b - c → a + c = 2 * b) ∧ 3 - 2 = 2 - 1 ∧ 3 + 1 = 2 * 2

/-- Geometric proportion: product of extremes = square of mean; 1, 2, 4 with differences also double. -/
def c15 : Prop :=
  (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → (b : ℚ) / a = c / b → a * c = b * b) ∧
  (4 : ℚ) / 2 = 2 ∧ (2 : ℚ) / 1 = 2 ∧ ((4 : ℚ) - 2) / (2 - 1) = 2 ∧ 1 * 4 = 2 * 2

/-- Harmonic proportion: first : third = excess of first : excess of second; then the mean exceeds and is
exceeded by the same part of the extremes, and (sum of extremes)·mean = 2·(product of extremes). -/
def c16 : Prop :=
  (∀ a b c : ℕ, 0 < c → c < b → b < a → (a : ℚ) / c = ((a : ℚ) - b) / ((b : ℚ) - c) →
     ((a : ℚ) - b) / a = ((b : ℚ) - c) / c ∧ ((a : ℚ) + c) * b = 2 * (a * c)) ∧
  (6 : ℚ) / 2 = 3 ∧ ((6 : ℚ) - 3) / (3 - 2) = 3 ∧ (6 : ℚ) - 3 = 6 / 2 ∧ (3 : ℚ) - 2 = 2 / 2 ∧
  ((6 : ℚ) + 2) * 3 = 2 * (6 * 2)

/-- Mean proportional by the semicircle (either of the two intersections). -/
def c17 : Prop :=
  ∀ A B C : Pt, Sbtw ℝ A B C →
    ∃ D : Pt, Constructible {A, B, C} D ∧ dist D (midpoint ℝ A C) = dist A C / 2 ∧
      @inner ℝ Pt _ (D -ᵥ B) (C -ᵥ A) = 0 ∧ D ≠ B ∧ ∠ A D C = π / 2 ∧
      dist A B / dist B D = dist B D / dist B C

/-! ## Spherical earth, water, circle and sphere measures -/

/-- From the centre `K`, the foot `B` of the perpendicular on a plane is nearer than any other point of it. -/
def c38 : Prop :=
  ∀ (P : AffineSubspace ℝ E3) (K B A : E3), Module.finrank ℝ P.direction = 2 → B ∈ P → A ∈ P → A ≠ B →
    (∀ v ∈ P.direction, @inner ℝ E3 _ (K - B) v = 0) → dist K B < dist K A

def c19 : Prop := c38

/-- Sphere surface of radius `s`, as the derivative of ball volume. -/
noncomputable def sphereSurface (s : ℝ) : ℝ :=
  deriv (fun x : ℝ => vol (Metric.closedBall (0 : E3) x)) s

/-- Rectangle of diameter and straightened circumference = 4 × (quarter of the sphere) = 4 × circle. -/
def c41 : Prop :=
  ∀ (O : Pt) (d : ℝ), 0 < d →
    d * (π * d) = 4 * (sphereSurface (d / 2) / 4) ∧ sphereSurface (d / 2) / 4 = area (Metric.closedBall O (d / 2))

def c20 : Prop :=
  c41 ∧
  (∀ d : ℝ, 0 < d → π * d = (3 + 1 / 7) * d) ∧
  (∀ (O : Pt) (d : ℝ), 0 < d → d ^ 2 / area (Metric.closedBall O (d / 2)) = 14 / 11) ∧
  ((3 + 1 / 7 : ℚ) * 7 = 22 ∧ (22 : ℚ) / 4 = 11 / 2 ∧ (7 : ℚ) * 7 = 49 ∧ (7 : ℚ) * (11 / 2) = 77 / 2 ∧
    2 * (49 : ℚ) = 98 ∧ 2 * (77 / 2 : ℚ) = 77 ∧ Nat.gcd 98 77 = 7 ∧ 98 = 7 * 14 ∧ 77 = 7 * 11)

/-- Cube on the diameter, cylinder on the circle (height the diameter), inscribed sphere. -/
def cube (d : ℝ) : Set E3 := {x | ∀ i, |x i| ≤ d / 2}
def cyl (d : ℝ) : Set E3 := {x | x 0 ^ 2 + x 1 ^ 2 ≤ (d / 2) ^ 2 ∧ |x 2| ≤ d / 2}

def c42 : Prop :=
  ∀ d : ℝ, 0 < d →
    vol (cube d) / vol (cyl d) = 14 / 11 ∧ vol (cyl d) = 3 / 2 * vol (Metric.closedBall (0 : E3) (d / 2))

def c21 : Prop :=
  c42 ∧ ∀ d : ℝ, 0 < d → vol (Metric.closedBall (0 : E3) (d / 2)) / vol (cube d) = (7 + 1 / 3) / 14

/-- Spherical mountain of height (diameter) 10 stades to the earth (diameter 80182) is less than 1/64000 of a
grain to the sphere of a foot (192 grain diameters). -/
def c43 : Prop :=
  ∀ g : ℝ, 0 < g →
    vol (Metric.closedBall (0 : E3) (10 / 2)) / vol (Metric.closedBall (0 : E3) (80182 / 2)) <
      (vol (Metric.closedBall (0 : E3) (g / 2)) / 64000) / vol (Metric.closedBall (0 : E3) (192 * g / 2))

def c22 : Prop := c43

/-- Archimedes: circumference more than three diameters, by at most a seventh; earth's diameter
252000 / (3 1/7) ≈ 80182 stades. -/
def c39 : Prop :=
  (3 < π ∧ π < 3 + 1 / 7) ∧ |(252000 : ℚ) / (3 + 1 / 7) - 80182| ≤ 1 / 2

/-- 1/40 grain to foot exceeds 10 stades to the earth's diameter; so the similar solids likewise. -/
def c40 : Prop :=
  (10 : ℚ) / 80182 < (1 / 40) / 192 ∧
  ∀ (X : Set E3) (g : ℝ), 0 < g → MeasurableSet X → 0 < volume X → volume X < ⊤ →
    vol ((10 : ℝ) • X) / vol ((80182 : ℝ) • X) < vol ((g / 40) • X) / vol ((192 * g) • X)

/-! ## Spherics -/

def greatCircle (O : E3) (ρ : ℝ) (n : E3) : Set E3 := {P | dist P O = ρ ∧ @inner ℝ E3 _ (P - O) n = 0}
def height (O u P : E3) : ℝ := @inner ℝ E3 _ (P - O) u
def antipode (O P : E3) : E3 := O + O - P
def Bisect (O : E3) (ρ : ℝ) (n m : E3) : Prop :=
  ∃ p : E3, greatCircle O ρ n ∩ greatCircle O ρ m = {p, antipode O p}

/-- Every point turned about a fixed axis keeps its height and its distance from the axis (a circle in a plane
perpendicular to the axis). -/
def c44 : Prop :=
  ∀ (O u P : E3) (f : E3 ≃ᵃⁱ[ℝ] E3), u ≠ 0 → f O = O → f (O + u) = O + u →
    height O u (f P) = height O u P ∧
    dist (f P) (O + (height O u P / ‖u‖ ^ 2) • u) = dist P (O + (height O u P / ‖u‖ ^ 2) • u)

/-- Zodiac: an oblique great circle touches two opposite parallels (tropics) at one point each and bisects the
equator. -/
def ZodiacFacts (O u n : E3) (ρ : ℝ) : Prop :=
  (∃ h : ℝ, 0 < h ∧ h < ρ ∧ (∀ P ∈ greatCircle O ρ n, |height O u P| ≤ h) ∧
    (∃! P, P ∈ greatCircle O ρ n ∧ height O u P = h) ∧ (∃! P, P ∈ greatCircle O ρ n ∧ height O u P = -h)) ∧
  Bisect O ρ u n

def c45 : Prop :=
  ∀ (O u n : E3) (ρ : ℝ), 0 < ρ → ‖u‖ = 1 → LinearIndependent ℝ ![u, n] → @inner ℝ E3 _ u n ≠ 0 →
    ZodiacFacts O u n ρ

/-- Horizon bisects equator and zodiac; antipodal stars have opposite heights over it. -/
def c46 : Prop :=
  ∀ (O : E3) (ρ : ℝ) (h e z : E3), 0 < ρ → LinearIndependent ℝ ![h, e] → LinearIndependent ℝ ![h, z] →
    Bisect O ρ h e ∧ Bisect O ρ h z ∧ ∀ P, height O h (antipode O P) = - height O h P

/-- Horizon bisects the meridian (great circle through both poles, perpendicular to the horizon). -/
def c47 : Prop :=
  ∀ (O : E3) (ρ : ℝ) (h m u : E3), 0 < ρ → h ≠ 0 → m ≠ 0 → u ≠ 0 →
    @inner ℝ E3 _ m u = 0 → @inner ℝ E3 _ m h = 0 → Bisect O ρ h m

def c24 : Prop := c46 ∧ c47

/-- Middle circle of the zodiac as in c45; circles parallel to it, off its plane, are smaller. -/
def c48 : Prop :=
  ∀ (O u n : E3) (ρ : ℝ), 0 < ρ → ‖u‖ = 1 → ‖n‖ = 1 → LinearIndependent ℝ ![u, n] → @inner ℝ E3 _ u n ≠ 0 →
    ZodiacFacts O u n ρ ∧
    ∀ c : ℝ, c ≠ 0 → ∀ P : E3, dist P O = ρ → height O n P = c → dist P (O + c • n) < ρ

/-- Parallel circles; the equator greatest and bisecting the sphere; the zodiac as in c45. -/
def c23 : Prop :=
  c44 ∧
  (∀ (O u : E3) (ρ : ℝ), 0 < ρ → ‖u‖ = 1 →
    (∀ c : ℝ, c ≠ 0 → ∀ P : E3, dist P O = ρ → height O u P = c → dist P (O + c • u) < ρ) ∧
    volume {P | P ∈ Metric.closedBall O ρ ∧ 0 < height O u P} =
      volume {P | P ∈ Metric.closedBall O ρ ∧ height O u P < 0}) ∧
  c45

/-! ## Eccentric and epicycle -/

/-- Epicycle centre uniform on the concentric (radius `R`), the sun uniform on the epicycle (radius `r`) in the
same time in the opposite sense: the sun traces an eccentric circle equal to the concentric. -/
def c30 : Prop :=
  ∀ (R r ω α ψ : ℝ), 0 < r → 0 < R → ω ≠ 0 →
    ∃ K : ℂ, ‖K‖ = r ∧
      Set.range (fun t : ℝ => (R : ℂ) * Complex.exp (((α + ω * t : ℝ) : ℂ) * Complex.I) +
        (r : ℂ) * Complex.exp (((α + ω * t + (ψ - ω * t) : ℝ) : ℂ) * Complex.I)) = Metric.sphere K R

/-- Conversely, uniform motion on an eccentric is uniform motion on an epicycle (radius the eccentricity) whose
centre moves uniformly on the concentric in the same time. -/
def c31 : Prop :=
  ∀ (K : ℂ) (R ω α : ℝ), K ≠ 0 → 0 < R → ω ≠ 0 →
    ∃ β : ℝ, ∀ t : ℝ,
      ‖(K + (R : ℂ) * Complex.exp (((α + ω * t : ℝ) : ℂ) * Complex.I)) -
        (R : ℂ) * Complex.exp (((β + ω * t : ℝ) : ℂ) * Complex.I)‖ = ‖K‖

/-- The mechanical-sphere version gives the same path as c30. -/
def c33 : Prop := c30

/-- Seen from the centre `0`, a body moving on an epicycle (centre `d`, radius `r`) advances on the far arc,
goes back on the near arc, and is stationary at the tangent points. -/
def c35 : Prop :=
  ∀ d r : ℝ, 0 < r → r < d → ∀ t : ℝ,
    let P : ℝ → ℂ := fun s => (d : ℂ) + (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)
    let f : ℝ → ℝ := fun s => Complex.arg (P s)
    (d ^ 2 - r ^ 2 < ‖P t‖ ^ 2 → 0 < deriv f t) ∧ (‖P t‖ ^ 2 < d ^ 2 - r ^ 2 → deriv f t < 0) ∧
    (‖P t‖ ^ 2 = d ^ 2 - r ^ 2 → deriv f t = 0)

/-- Greatest and least distance from `θ` of the points of the circle with centre `X` and radius `a`. -/
def Extremes (θ X : Pt) (a gr le : ℝ) : Prop :=
  (∀ P : Pt, dist P X = a → le ≤ dist θ P ∧ dist θ P ≤ gr) ∧
  (∃ P : Pt, dist P X = a ∧ dist θ P = gr) ∧ (∃ P : Pt, dist P X = a ∧ dist θ P = le)

/-- Mean distance = half the sum of greatest and least, attained where epicycle (or eccentric) meets the
concentric; both hypotheses give the same greatest, least and mean. -/
def c36 : Prop :=
  ∀ (θ M K : Pt) (R r : ℝ), 0 < r → r < R → dist θ M = R → dist θ K = r →
    Extremes θ M r (R + r) (R - r) ∧ Extremes θ K R (R + r) (R - r) ∧
    (∃ P : Pt, dist P M = r ∧ dist θ P = ((R + r) + (R - r)) / 2) ∧
    (∀ P : Pt, dist P M = r → dist θ P = R → dist θ P = ((R + r) + (R - r)) / 2) ∧
    (∃ P : Pt, dist P K = R ∧ dist θ P = ((R + r) + (R - r)) / 2) ∧
    (∀ P : Pt, dist P K = R → dist θ P = R → dist θ P = ((R + r) + (R - r)) / 2)

/-- Shadow (umbra) of the opaque ball `(O, r)` lit by the ball `(L, R)`: points outside it hidden from every
point of the light. -/
def shadow (L : E3) (R : ℝ) (O : E3) (r : ℝ) : Set E3 :=
  {P | P ∉ Metric.closedBall O r ∧
    ∀ X ∈ Metric.closedBall L R, ∃ Y ∈ segment ℝ X P, Y ∈ Metric.closedBall O r}

def c37 : Prop :=
  ∀ (L O : E3) (R r : ℝ), 0 < R → 0 < r → R + r < dist L O →
    (R = r → (shadow L R O r).Nonempty ∧ ¬ Bornology.IsBounded (shadow L R O r) ∧
      ∀ P ∈ shadow L R O r, Metric.infDist P (line[ℝ, L, O] : Set E3) ≤ r) ∧
    (R < r → ¬ Bornology.IsBounded (shadow L R O r) ∧
      ∀ M : ℝ, ∃ P ∈ shadow L R O r, M < Metric.infDist P (line[ℝ, L, O] : Set E3)) ∧
    (r < R → (shadow L R O r).Nonempty ∧ Bornology.IsBounded (shadow L R O r))

/-- Uniform motion on a circle concentric with the observer crosses each quadrant in the same time. -/
def c49 : Prop :=
  ∀ (θ : ℂ) (R ω α : ℝ), 0 < R → 0 < ω → ∀ t : ℝ,
    (θ + (R : ℂ) * Complex.exp (((α + ω * (t + π / (2 * ω)) : ℝ) : ℂ) * Complex.I)) - θ =
      Complex.I * ((θ + (R : ℂ) * Complex.exp (((α + ω * t : ℝ) : ℂ) * Complex.I)) - θ)

/-- The four arcs make up 365 1/4; on an eccentric the point on `θM` produced beyond `M` is farthest from `θ`,
the one beyond `θ` nearest. -/
def c50 : Prop :=
  ((94 + 1 / 2) + (92 + 1 / 2) + (88 + 1 / 8) + (90 + 1 / 8) : ℚ) = 365 + 1 / 4 ∧
  ∀ (θ M N X : Pt) (R : ℝ), θ ≠ M → dist θ M < R → dist N M = R → dist X M = R →
    Sbtw ℝ θ M N → Sbtw ℝ X θ M →
    ∀ P : Pt, dist P M = R → dist θ X ≤ dist θ P ∧ dist θ P ≤ dist θ N

end

end OldestOpen.Listed.r3u42.Blind
