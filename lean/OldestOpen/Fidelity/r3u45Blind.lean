import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u45, blind statements

Conventions not fixed by the rules:
- Jiuzhang rules computing with fractions are stated over `ℚ`; geometry in `Pt` (Euclid/Basic.lean).
- c02: columns j = 1 (right), 2 (middle), 3 (left) read `aⱼ x + bⱼ y + cⱼ z = dⱼ`; "multiply through and
  subtract directly until the head is gone" is `a₁ · M − a₂ · R`. The claim: with nonzero pivots the procedure's
  outputs are exactly the solution.
- c10: the town is a square of side `x` with gates at the midpoints; the compass fixes its orientation, so it is
  placed with centre at the origin, north up. Tree `k` north of the north gate, walker `l` south of the south gate
  then `m` west; the sight line grazes the north-west corner.
- Pingala: `Syl.g` (guru), `Syl.l` (laghu); the prastara of n+1 syllables joins g to every row of the n-table,
  then (separately) l; rows counted from 1.
- c30/c31: lengths in actus; 1 iugerum = 2 square actus (240 × 120 feet, actus = 120 feet).
- Sectio canonis: an interval is a ratio of two unequal numbers, greater to lesser; "multiple" is k : 1 with
  k ≥ 2; "superparticular" is (n+1) : n with n ≥ 2 (a "part" is a proper part; the double is multiple). "B
  compounded twice from C makes D" means C : B = B : D. In c43–c50 the physical premises (which intervals are
  consonant, what the octave is composed of) are hypotheses; intervals there are ratios in `ℚ`.
-/

namespace OldestOpen.Listed.r3u45.Blind

open OldestOpen.Euclid EuclideanGeometry

/-! ## Jiuzhang suanshu -/

/-- VII: excess (or deficit) against an exact case: people = excess (deficit) / difference of rates;
price = exact rate × people. -/
def c01 : Prop :=
  ∀ a b n p e : ℚ, 0 < a → 0 < b → 0 < n → 0 < p → 0 < e → a ≠ b →
    (a * n = p + e ∨ a * n = p - e) → b * n = p →
    n = e / |a - b| ∧ p = b * n

/-- VIII.1: fangcheng elimination for three unknowns. -/
def c02 : Prop :=
  ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℚ,
    let b₂' := a₁ * b₂ - a₂ * b₁
    let c₂' := a₁ * c₂ - a₂ * c₁
    let d₂' := a₁ * d₂ - a₂ * d₁
    let b₃' := a₁ * b₃ - a₃ * b₁
    let c₃' := a₁ * c₃ - a₃ * c₁
    let d₃' := a₁ * d₃ - a₃ * d₁
    let fa := b₂' * c₃' - b₃' * c₂'
    let sh := b₂' * d₃' - b₃' * d₂'
    let Y := (fa * d₂' - c₂' * sh) / b₂'
    let X := (fa * d₁ - c₁ * sh - b₁ * Y) / a₁
    a₁ ≠ 0 → b₂' ≠ 0 → fa ≠ 0 →
    ∀ x y z : ℚ,
      (a₁ * x + b₁ * y + c₁ * z = d₁ ∧ a₂ * x + b₂ * y + c₂ * z = d₂ ∧ a₃ * x + b₃ * y + c₃ * z = d₃) ↔
      (x = X / fa ∧ y = Y / fa ∧ z = sh / fa)

/-- VIII.2: what is "reduced" is "added", what is "added" is "reduced". -/
def c03 : Prop :=
  ∀ s k c : ℚ, (s - k = c → s = c + k) ∧ (s + k = c → s = c - k)

/-- VIII.3: rules of positive and negative. -/
def c04 : Prop :=
  ∀ a b p : ℚ, 0 < p →
    -- subtraction
    (((0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) → |a - b| = abs (|a| - |b|)) ∧
    (((0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) → |a - b| = |a| + |b|) ∧
    (0 - p = -p) ∧ (0 - (-p) = p) ∧
    -- addition
    (((0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) → |a + b| = abs (|a| - |b|)) ∧
    (((0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) → |a + b| = |a| + |b|) ∧
    (0 + p = p) ∧ (0 + (-p) = -p)

/-- IX.3: gougu. -/
def c06 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B C A = Real.pi / 2 →
    dist A B = Real.sqrt (dist C A ^ 2 + dist C B ^ 2) ∧
    dist C A = Real.sqrt (dist A B ^ 2 - dist C B ^ 2) ∧
    dist C B = Real.sqrt (dist A B ^ 2 - dist C A ^ 2)

/-- IX.6: gou `CA` (half the pond side), gu `CB` (depth), xian `AB` (reed); excess `d = AB − CB`. -/
def c07 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B C A = Real.pi / 2 →
    let d := dist A B - dist C B
    dist C B = (dist C A ^ 2 - d ^ 2) / (2 * d) ∧ dist A B = dist C B + d

/-- IX.15: square in a right triangle at the right angle has side `ab/(a+b)`. -/
def c08 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = Real.pi / 2 →
    ∀ P Q R : Pt, P ∈ segment ℝ C A → Q ∈ segment ℝ C B → R ∈ segment ℝ A B → P ≠ C →
      dist C P = dist C Q → R -ᵥ P = Q -ᵥ C →
      dist C P = dist C A * dist C B / (dist C A + dist C B)

/-- IX.16: diameter of the inscribed circle = 2ab/(a+b+c). -/
def c09 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = Real.pi / 2 →
    ∀ (O : Pt) (r : ℝ), O ∈ interior (convexHull ℝ {A, B, C}) →
      Metric.infDist O (line[ℝ, A, B] : Set Pt) = r →
      Metric.infDist O (line[ℝ, B, C] : Set Pt) = r →
      Metric.infDist O (line[ℝ, C, A] : Set Pt) = r →
      2 * r = 2 * (dist C A * dist C B) / (dist C A + dist C B + dist A B)

/-- IX.20: the side `x` of the town satisfies `x² + (k + l) x = 2 k m`. -/
def c10 : Prop :=
  ∀ k l m x : ℝ, 0 < k → 0 < l → 0 < m → 0 < x →
    Collinear ℝ ({((0 : ℝ), x / 2 + k), (-(x / 2), x / 2), (-m, -(x / 2) - l)} : Set (ℝ × ℝ)) →
    x ^ 2 + (k + l) * x = 2 * k * m

/-! ## Zhoubi suanjing -/

/-- Gou 3, gu 4, jing 5; the two squares together make 25. -/
def c11 : Prop :=
  ∀ A B C : Pt, ∠ B C A = Real.pi / 2 → dist C A = 3 → dist C B = 4 →
    dist A B = 5 ∧ dist C A ^ 2 + dist C B ^ 2 = 25

/-- Seven heng: concentric circles, consecutive radii differing by the interval `d`; the k-th heng's diameter is
the inner diameter plus k times the doubled interval. -/
def c13 : Prop :=
  ∀ r d : ℝ, 0 < r → 0 < d → ∀ k : ℕ, k ≤ 6 →
    2 * (r + k * d) = 2 * r + k * (2 * d)

/-! ## Pingala -/

inductive Syl | g | l
  deriving DecidableEq, Fintype

/-- The prastara. -/
def prastara : ℕ → List (List Syl)
  | 0 => [[]]
  | n + 1 => (prastara n).map (· ++ [Syl.g]) ++ (prastara n).map (· ++ [Syl.l])

/-- Nasta: halve; even gives l, odd (after adding one) gives g. -/
def nasta : ℕ → ℕ → List Syl
  | 0, _ => []
  | n + 1, k => if k % 2 = 0 then Syl.l :: nasta n (k / 2) else Syl.g :: nasta n ((k + 1) / 2)

/-- Uddista: from the last syllable back, starting at one; double at l, double and subtract one at g. -/
def uddista : List Syl → ℕ
  | [] => 1
  | s :: w => if s = Syl.l then 2 * uddista w else 2 * uddista w - 1

/-- Sankhya: halve marking 2 (then square), subtract one marking 0 (then double). -/
def sankhya : ℕ → ℕ
  | 0 => 1
  | n + 1 => if (n + 1) % 2 = 0 then sankhya ((n + 1) / 2) ^ 2 else 2 * sankhya n
termination_by n => n
decreasing_by all_goals omega

def c15 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (prastara n).Nodup ∧ ∀ w : List Syl, w ∈ prastara n ↔ w.length = n

def c16 : Prop := Fintype.card (Fin 3 → Syl) = 8

def c17 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ 2 ^ n → (prastara n)[k - 1]? = some (nasta n k)

def c18 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ w ∈ prastara n, uddista w = (prastara n).idxOf w + 1

def c19 : Prop := ∀ n : ℕ, 1 ≤ n → sankhya n = Fintype.card (Fin n → Syl)

def c20 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ Finset.Icc 1 n, Fintype.card (Fin k → Syl) = 2 * Fintype.card (Fin n → Syl) - 2

/-! ## Caraka -/

/-- `caraka-samhita-combinations-of-tastes-and-humours-26-14`, the independent statement. -/
def c21 : Prop :=
  ((Finset.univ : Finset (Fin 6)).powerset.filter (·.Nonempty)).card = 63

/-- `caraka-samhita-combinations-of-tastes-and-humours-26-21`, the independent statement. -/
def c22 : Prop :=
  ((Finset.univ : Finset (Fin 6)).powersetCard 5).card = 6 ∧
    ∀ s ∈ (Finset.univ : Finset (Fin 6)).powersetCard 5, ∃! t : Fin 6, s = Finset.univ.erase t

/-! ## Siculus Flaccus -/

/-- One iugerum in square actus. -/
def iugerum : ℝ := 2

/-- `siculus-flaccus-de-condicionibus-agrorum-c1-7`, the independent statement. -/
def c30 : Prop :=
  ∀ A B D : Pt, dist A B = 10 → dist A D = 10 → ∠ B A D = Real.pi / 2 →
    area (convexHull ℝ {A, B, B + (D - A), D}) = 50 * iugerum

def c31 : Prop := c30

/-! ## Euclid, Sectio canonis -/

def multipleN (B C : ℕ) : Prop := ∃ k, 2 ≤ k ∧ B = k * C
def superparticularN (B C : ℕ) : Prop := ∃ n, 2 ≤ n ∧ n * B = (n + 1) * C
/-- `f 0, …, f m` in continued proportion. -/
def contProp (f : ℕ → ℕ) (m : ℕ) : Prop := ∀ i, i + 2 ≤ m → f i * f (i + 2) = f (i + 1) ^ 2
/-- `k` mean proportionals fall between `x` and `y`. -/
def means (k x y : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, f 0 = x ∧ f (k + 1) = y ∧ (∀ i ≤ k + 1, 0 < f i) ∧ contProp f (k + 1)

def multipleQ (r : ℚ) : Prop := ∃ k : ℕ, 2 ≤ k ∧ r = k
def superparticularQ (r : ℚ) : Prop := ∃ n : ℕ, 2 ≤ n ∧ r = ((n : ℚ) + 1) / n

def c32 : Prop :=
  ∀ B C D : ℕ, 0 < C → C < B → 0 < D → C * D = B * B → multipleN B C → multipleN D C

def c33 : Prop :=
  ∀ B C D : ℕ, 0 < C → C < B → 0 < D → C * D = B * B → multipleN D C → multipleN B C

def c34 : Prop :=
  ∀ (f : ℕ → ℕ) (m : ℕ), 2 ≤ m → (∀ i ≤ m, 0 < f i) → contProp f m → f 0 ∣ f m →
    ∀ i ≤ m, f 0 ∣ f i

def c35 : Prop :=
  ∀ B C : ℕ, 0 < C → superparticularN B C → ∀ k, 1 ≤ k → ¬ means k C B

def c36 : Prop :=
  ∀ a b p q : ℕ, 0 < a → 0 < b → 0 < p → 0 < q → Nat.Coprime a b → a * q = b * p →
    ∀ k, means k a b → means k p q

def c37 : Prop :=
  ∀ B C D : ℕ, 0 < C → C < B → 0 < D → C * D = B * B → ¬ multipleN B C →
    ¬ multipleN D C ∧ ¬ superparticularN D C

def c38 : Prop :=
  ∀ B C D : ℕ, 0 < C → C < B → 0 < D → C * D = B * B → ¬ multipleN D C → ¬ multipleN B C

/-- The double is composed of the hemiolic and the epitritic, the two largest superparticulars. -/
def c39 : Prop :=
  (∀ A B C : ℕ, 0 < C → 2 * A = 3 * B → 3 * B = 4 * C → A = 2 * C) ∧
  superparticularQ (3 / 2) ∧ superparticularQ (4 / 3) ∧
  (∀ r : ℚ, superparticularQ r → r ≤ 3 / 2 ∧ (r ≠ 3 / 2 → r ≤ 4 / 3))

def c40 : Prop := ∀ A B C : ℕ, 0 < C → A = 2 * B → 2 * B = 3 * C → A = 3 * C

def c41 : Prop := ∀ A B C : ℕ, 0 < B → 2 * A = 3 * B → 3 * C = 4 * B → 8 * A = 9 * C

def c42 : Prop :=
  ∀ f : ℕ → ℕ, 0 < f 0 → (∀ i < 6, 8 * f (i + 1) = 9 * f i) → 2 * f 0 < f 6

/-- The octave is multiple, given that the double octave is consonant (multiple or superparticular). -/
def c43 : Prop :=
  ∀ o : ℚ, 1 < o → (multipleQ (o ^ 2) ∨ superparticularQ (o ^ 2)) → multipleQ o

/-- The fourth (and likewise the fifth) is superparticular: it is consonant and its double is dissonant
(not multiple). -/
def c44 : Prop :=
  ∀ r : ℚ, 1 < r → ¬ multipleQ (r ^ 2) → (multipleQ r ∨ superparticularQ r) → superparticularQ r

/-- The octave is double: it is multiple and composed of the fifth and the fourth, both superparticular. -/
def c45 : Prop :=
  ∀ o f t : ℚ, multipleQ o → superparticularQ f → superparticularQ t → o = f * t → o = 2

def c46 : Prop :=
  ∀ o f t : ℚ, o = 2 → superparticularQ f → superparticularQ t → o = f * t → t < f →
    f = 3 / 2 ∧ t = 4 / 3

def c47 : Prop := ∀ o f : ℚ, o = 2 → f = 3 / 2 → o * f = 3

def c48 : Prop := ∀ o : ℚ, o = 2 → o * o = 4

def c49 : Prop := ∀ f t tone : ℚ, f = 3 / 2 → t = 4 / 3 → tone * t = f → tone = 9 / 8

def c50 : Prop := ∀ o tone : ℚ, o = 2 → tone = 9 / 8 → o < tone ^ 6

end OldestOpen.Listed.r3u45.Blind
