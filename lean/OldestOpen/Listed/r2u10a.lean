import Mathlib
import OldestOpen.Euclid.BookI

/-!
Euclid, Elements X.41 - X.62 with the lemmas (claims c01-c25 of unit r2u10, half a).

Conventions (Book X):
* Lines and areas are magnitudes, positive reals (R2). The square on a line `x` has size `x ^ 2` and the
  rectangle contained by `x`, `y` has size `x * y` (as in our Book II; `BookI.Prop47to48Aux.area_rectangle`
  proves every such rectangle region has that area). Only the lemma to X.53, which speaks of placed figures,
  is stated with regions and `area`.
* Commensurable (X def. 1): `Comm x y` iff `x = q * y` for a positive rational `q` (for positive magnitudes the
  same as having a common measure). "Commensurable in square": `Comm (x^2) (y^2)`.
* `ρ` is the rational line set out (X def. 3). A rational line is one commensurable with `ρ` in length or in
  square (`RatLine`); an irrational line is a positive line that is not rational. A rational area is one
  commensurable with the square on `ρ` (X def. 4).
* A medial area is an area equal to a rectangle contained by rational lines commensurable in square only, a
  medial line one whose square is a medial area (X.21).
* The six irrationals by addition (X.36 - X.41) are given by their two terms (`BinTerms`, ...); the six binomials
  (X second definitions) by their greater and lesser terms, the greater exceeding the lesser in square by the
  square on a line `g` commensurable (first-third) or incommensurable (fourth-sixth) in length with the greater.
* "The rational line" to which an area is applied or by which it is contained (X.54 - X.62) is a line `r`
  commensurable in length with `ρ`: Euclid's proofs take it as the line set out, and the kind of a binomial is
  relative to it. (With `r` rational only in square the claims fail; e.g. `√2 * (3 + √5)` has no binomial side.)
* "Divided at one point only" (X.42 - X.47): any two splittings into terms of the kind have the same terms,
  in either order.
* "To find" (X.48 - X.53) is a straightedge-and-compass construction (R6) from the two ends `O`, `E` of the
  rational line set out: points `A`, `C`, `B` with `C` strictly between `A` and `B`, `AC` the greater and `CB` the
  lesser term.
-/

namespace OldestOpen.Listed.r2u10

open Real EuclideanGeometry OldestOpen.Euclid

/-- Commensurable (X def. 1). -/
def Comm (x y : ℝ) : Prop := ∃ q : ℚ, 0 < q ∧ x = q * y

/-- Rational line with respect to the line `ρ` set out (X def. 3). -/
def RatLine (ρ x : ℝ) : Prop := 0 < x ∧ Comm (x ^ 2) (ρ ^ 2)

/-- Rational area (X def. 4). -/
def RatArea (ρ A : ℝ) : Prop := 0 < A ∧ Comm A (ρ ^ 2)

/-- Medial area (X.21): contained by rational lines commensurable in square only. -/
def MedialArea (ρ A : ℝ) : Prop :=
  ∃ x y, RatLine ρ x ∧ RatLine ρ y ∧ ¬ Comm x y ∧ A = x * y

/-- Medial line (X.21): the side of a medial area. -/
def MedialLine (ρ x : ℝ) : Prop := 0 < x ∧ MedialArea ρ (x ^ 2)

/-- Terms of a binomial (X.36): rational lines commensurable in square only. -/
def BinTerms (ρ a b : ℝ) : Prop := RatLine ρ a ∧ RatLine ρ b ∧ ¬ Comm a b

/-- Terms of a first bimedial (X.37): medial, commensurable in square only, containing a rational rectangle. -/
def FirstBimedTerms (ρ a b : ℝ) : Prop :=
  MedialLine ρ a ∧ MedialLine ρ b ∧ Comm (a ^ 2) (b ^ 2) ∧ ¬ Comm a b ∧ RatArea ρ (a * b)

/-- Terms of a second bimedial (X.38): medial, commensurable in square only, containing a medial rectangle. -/
def SecondBimedTerms (ρ a b : ℝ) : Prop :=
  MedialLine ρ a ∧ MedialLine ρ b ∧ Comm (a ^ 2) (b ^ 2) ∧ ¬ Comm a b ∧ MedialArea ρ (a * b)

/-- Terms of a major (X.39): incommensurable in square, sum of squares rational, rectangle medial. -/
def MajorTerms (ρ a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ¬ Comm (a ^ 2) (b ^ 2) ∧ RatArea ρ (a ^ 2 + b ^ 2) ∧ MedialArea ρ (a * b)

/-- Terms of the side of a rational plus a medial area (X.40): incommensurable in square, sum of squares
medial, rectangle rational. -/
def RatMedTerms (ρ a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ¬ Comm (a ^ 2) (b ^ 2) ∧ MedialArea ρ (a ^ 2 + b ^ 2) ∧ RatArea ρ (a * b)

/-- Terms of the side of the sum of two medial areas (X.41): incommensurable in square, sum of squares medial,
rectangle medial and incommensurable with the sum of squares. -/
def TwoMedTerms (ρ a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ¬ Comm (a ^ 2) (b ^ 2) ∧ MedialArea ρ (a ^ 2 + b ^ 2) ∧ MedialArea ρ (a * b) ∧
    ¬ Comm (a ^ 2 + b ^ 2) (a * b)

/-- First binomial with greater term `a`, lesser `b` (X def. II.1). -/
def FirstBin (ρ a b : ℝ) : Prop :=
  BinTerms ρ a b ∧ b < a ∧ (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ Comm g a) ∧ Comm a ρ
/-- Second binomial (X def. II.2). -/
def SecondBin (ρ a b : ℝ) : Prop :=
  BinTerms ρ a b ∧ b < a ∧ (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ Comm g a) ∧ Comm b ρ
/-- Third binomial (X def. II.3). -/
def ThirdBin (ρ a b : ℝ) : Prop :=
  BinTerms ρ a b ∧ b < a ∧ (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ Comm g a) ∧ ¬ Comm a ρ ∧ ¬ Comm b ρ
/-- Fourth binomial (X def. II.4). -/
def FourthBin (ρ a b : ℝ) : Prop :=
  BinTerms ρ a b ∧ b < a ∧ (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ ¬ Comm g a) ∧ Comm a ρ
/-- Fifth binomial (X def. II.5). -/
def FifthBin (ρ a b : ℝ) : Prop :=
  BinTerms ρ a b ∧ b < a ∧ (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ ¬ Comm g a) ∧ Comm b ρ
/-- Sixth binomial (X def. II.6). -/
def SixthBin (ρ a b : ℝ) : Prop :=
  BinTerms ρ a b ∧ b < a ∧ (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ ¬ Comm g a) ∧ ¬ Comm a ρ ∧ ¬ Comm b ρ

/-! ## Statements -/

/-- euclid-elements-x-41 (X.41): "If two straight lines incommensurable in square be added together, making the
sum of the squares on them medial, and the rectangle contained by them medial and also incommensurable with the
sum of the squares on them, the whole straight line is irrational; and let it be called the side of the sum of two
medial areas." -/
def c01 : Prop := ∀ ρ a b : ℝ, 0 < ρ → TwoMedTerms ρ a b → ¬ RatLine ρ (a + b)

/-- euclid-elements-x-41-lem (lemma after X.41): "Let a straight line AB be set out and let the whole be cut
into unequal parts at each of the points C, D, and let AC be supposed greater than DB; I say that the squares on
AC, CB are greater than the squares on AD, DB." With `x = AD`, `y = DC`, `z = CB` (the order A, D, C, B of
Euclid's figure, which his proof uses in subtracting the common DC). -/
def c02 : Prop := ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y ≠ z → x ≠ y + z → y + z < x + y →
  x ^ 2 + (y + z) ^ 2 < (x + y) ^ 2 + z ^ 2

/-- euclid-elements-x-42 (X.42): "A binomial straight line is divided into its terms at one point only." -/
def c03 : Prop := ∀ ρ a b c d : ℝ, 0 < ρ → BinTerms ρ a b → BinTerms ρ c d → a + b = c + d →
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- euclid-elements-x-43 (X.43): "A first bimedial straight line is divided at one point only." -/
def c04 : Prop := ∀ ρ a b c d : ℝ, 0 < ρ → FirstBimedTerms ρ a b → FirstBimedTerms ρ c d → a + b = c + d →
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- euclid-elements-x-44 (X.44): "A second bimedial straight line is divided at one point only." -/
def c05 : Prop := ∀ ρ a b c d : ℝ, 0 < ρ → SecondBimedTerms ρ a b → SecondBimedTerms ρ c d → a + b = c + d →
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- euclid-elements-x-45 (X.45): "A major straight line is divided at the same point only." -/
def c06 : Prop := ∀ ρ a b c d : ℝ, 0 < ρ → MajorTerms ρ a b → MajorTerms ρ c d → a + b = c + d →
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- euclid-elements-x-46 (X.46): "The side of a rational plus a medial area is divided at one point only." -/
def c07 : Prop := ∀ ρ a b c d : ℝ, 0 < ρ → RatMedTerms ρ a b → RatMedTerms ρ c d → a + b = c + d →
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- euclid-elements-x-47 (X.47): "The side of the sum of two medial areas is divided at one point only." -/
def c08 : Prop := ∀ ρ a b c d : ℝ, 0 < ρ → TwoMedTerms ρ a b → TwoMedTerms ρ c d → a + b = c + d →
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- euclid-elements-x-48 (X.48): "To find the first binomial straight line." -/
def c09 : Prop := ∀ O E : Pt, O ≠ E → ∃ A C B : Pt, Constructible {O, E} A ∧ Constructible {O, E} C ∧
  Constructible {O, E} B ∧ Sbtw ℝ A C B ∧ FirstBin (dist O E) (dist A C) (dist C B)

/-- euclid-elements-x-49 (X.49): "To find the second binomial straight line." -/
def c10 : Prop := ∀ O E : Pt, O ≠ E → ∃ A C B : Pt, Constructible {O, E} A ∧ Constructible {O, E} C ∧
  Constructible {O, E} B ∧ Sbtw ℝ A C B ∧ SecondBin (dist O E) (dist A C) (dist C B)

/-- euclid-elements-x-50 (X.50): "To find the third binomial straight line." -/
def c11 : Prop := ∀ O E : Pt, O ≠ E → ∃ A C B : Pt, Constructible {O, E} A ∧ Constructible {O, E} C ∧
  Constructible {O, E} B ∧ Sbtw ℝ A C B ∧ ThirdBin (dist O E) (dist A C) (dist C B)

/-- euclid-elements-x-51 (X.51): "To find the fourth binomial straight line." -/
def c12 : Prop := ∀ O E : Pt, O ≠ E → ∃ A C B : Pt, Constructible {O, E} A ∧ Constructible {O, E} C ∧
  Constructible {O, E} B ∧ Sbtw ℝ A C B ∧ FourthBin (dist O E) (dist A C) (dist C B)

/-- euclid-elements-x-52 (X.52): "To find the fifth binomial straight line." -/
def c13 : Prop := ∀ O E : Pt, O ≠ E → ∃ A C B : Pt, Constructible {O, E} A ∧ Constructible {O, E} C ∧
  Constructible {O, E} B ∧ Sbtw ℝ A C B ∧ FifthBin (dist O E) (dist A C) (dist C B)

/-- euclid-elements-x-53 (X.53): "To find the sixth binomial straight line." -/
def c14 : Prop := ∀ O E : Pt, O ≠ E → ∃ A C B : Pt, Constructible {O, E} A ∧ Constructible {O, E} C ∧
  Constructible {O, E} B ∧ Sbtw ℝ A C B ∧ SixthBin (dist O E) (dist A C) (dist C B)

/-- euclid-elements-x-53-lem (lemma after X.53): "Let there be two squares AB, BC, and let them be placed so that
DB is in a straight line with BE; therefore FB is also in a straight line with BG. Let the parallelogram AC be
completed; I say that AC is a square, that DG is a mean proportional between AB, BC, and further that DC is a mean
proportional between AC, CB." The squares meet at `B`, with orthonormal directions `u`, `v`: square AB has
corners `B, D, A, F` (side `p`), square BC corners `B, E, C, G` (side `q`), placed on opposite sides as in the
figure; the completed parallelogram AC has corners `A, Θ, C, K`; DG is the rectangle `D, B, G, K` and DC the
rectangle `D, E, C, K`. Squares and rectangles are regions (convex hulls), compared by `area`. -/
def c15 : Prop := ∀ (B u v D F A E G C Θ K : Pt) (p q : ℝ), 0 < p → 0 < q → ‖u‖ = 1 → ‖v‖ = 1 →
  inner ℝ u v = 0 →
  D = B - p • u → F = B + p • v → A = B - p • u + p • v →
  E = B + q • u → G = B - q • v → C = B + q • u - q • v →
  Θ = B + q • u + p • v → K = B - p • u - q • v →
  Sbtw ℝ F B G ∧
  (dist A Θ = dist Θ C ∧ dist Θ C = dist C K ∧ dist C K = dist K A ∧
    ∠ K A Θ = π / 2 ∧ ∠ A Θ C = π / 2 ∧ ∠ Θ C K = π / 2 ∧ ∠ C K A = π / 2) ∧
  area (convexHull ℝ {B, D, A, F}) / area (convexHull ℝ {D, B, G, K}) =
    area (convexHull ℝ {D, B, G, K}) / area (convexHull ℝ {B, E, C, G}) ∧
  area (convexHull ℝ {A, Θ, C, K}) / area (convexHull ℝ {D, E, C, K}) =
    area (convexHull ℝ {D, E, C, K}) / area (convexHull ℝ {B, E, C, G})

/-- euclid-elements-x-54 (X.54): "If an area be contained by a rational straight line and the first binomial, the
side of the area is the irrational straight line which is called binomial." -/
def c16 : Prop := ∀ ρ r a b x : ℝ, 0 < ρ → Comm r ρ → FirstBin ρ a b → 0 < x → x ^ 2 = r * (a + b) →
  ∃ c d, BinTerms ρ c d ∧ x = c + d

/-- euclid-elements-x-55 (X.55): "If an area be contained by a rational straight line and the second binomial,
the side of the area is the irrational straight line which is called first bimedial." -/
def c17 : Prop := ∀ ρ r a b x : ℝ, 0 < ρ → Comm r ρ → SecondBin ρ a b → 0 < x → x ^ 2 = r * (a + b) →
  ∃ c d, FirstBimedTerms ρ c d ∧ x = c + d

/-- euclid-elements-x-56 (X.56): "If an area be contained by a rational straight line and the third binomial, the
side of the area is the irrational straight line called second bimedial." -/
def c18 : Prop := ∀ ρ r a b x : ℝ, 0 < ρ → Comm r ρ → ThirdBin ρ a b → 0 < x → x ^ 2 = r * (a + b) →
  ∃ c d, SecondBimedTerms ρ c d ∧ x = c + d

/-- euclid-elements-x-57 (X.57): "If an area be contained by a rational straight line and the fourth binomial,
the side of the area is the irrational straight line called major." -/
def c19 : Prop := ∀ ρ r a b x : ℝ, 0 < ρ → Comm r ρ → FourthBin ρ a b → 0 < x → x ^ 2 = r * (a + b) →
  ∃ c d, MajorTerms ρ c d ∧ x = c + d

/-- euclid-elements-x-58 (X.58): "If an area be contained by a rational straight line and the fifth binomial, the
side of the area is the irrational straight line called the side of a rational plus a medial area." -/
def c20 : Prop := ∀ ρ r a b x : ℝ, 0 < ρ → Comm r ρ → FifthBin ρ a b → 0 < x → x ^ 2 = r * (a + b) →
  ∃ c d, RatMedTerms ρ c d ∧ x = c + d

/-- euclid-elements-x-59 (X.59): "If an area be contained by a rational straight line and the sixth binomial, the
side of the area is the irrational straight line called the side of the sum of two medial areas." -/
def c21 : Prop := ∀ ρ r a b x : ℝ, 0 < ρ → Comm r ρ → SixthBin ρ a b → 0 < x → x ^ 2 = r * (a + b) →
  ∃ c d, TwoMedTerms ρ c d ∧ x = c + d

/-- euclid-elements-x-59-lem (lemma after X.59): "If a straight line be cut into unequal parts, the squares on
the unequal parts are greater than twice the rectangle contained by the unequal parts." -/
def c22 : Prop := ∀ x y : ℝ, 0 < x → 0 < y → x ≠ y → 2 * (x * y) < x ^ 2 + y ^ 2

/-- euclid-elements-x-60 (X.60): "The square on the binomial straight line applied to a rational straight line
produces as breadth the first binomial." -/
def c23 : Prop := ∀ ρ a b r w : ℝ, 0 < ρ → BinTerms ρ a b → Comm r ρ → r * w = (a + b) ^ 2 →
  ∃ e f, FirstBin ρ e f ∧ w = e + f

/-- euclid-elements-x-61 (X.61): "The square on the first bimedial straight line applied to a rational straight
line produces as breadth the second binomial." -/
def c24 : Prop := ∀ ρ a b r w : ℝ, 0 < ρ → FirstBimedTerms ρ a b → Comm r ρ → r * w = (a + b) ^ 2 →
  ∃ e f, SecondBin ρ e f ∧ w = e + f

/-- euclid-elements-x-62 (X.62): "The square on the second bimedial straight line applied to a rational straight
line produces as breadth the third binomial." -/
def c25 : Prop := ∀ ρ a b r w : ℝ, 0 < ρ → SecondBimedTerms ρ a b → Comm r ρ → r * w = (a + b) ^ 2 →
  ∃ e f, ThirdBin ρ e f ∧ w = e + f

/-! ## Rational reals -/

private def Q (r : ℝ) : Prop := ∃ q : ℚ, r = q

private lemma Q.add {x y : ℝ} (hx : Q x) (hy : Q y) : Q (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; ring⟩
private lemma Q.sub {x y : ℝ} (hx : Q x) (hy : Q y) : Q (x - y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a - b, by push_cast; ring⟩
private lemma Q.mul {x y : ℝ} (hx : Q x) (hy : Q y) : Q (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, by push_cast; ring⟩
private lemma Q.div {x y : ℝ} (hx : Q x) (hy : Q y) : Q (x / y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a / b, by push_cast; ring⟩
private lemma Q.pow {x : ℝ} (hx : Q x) (n : ℕ) : Q (x ^ n) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨a ^ n, by push_cast; ring⟩
private lemma Q.abs {x : ℝ} (hx : Q x) : Q |x| := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨|a|, by push_cast; ring⟩
private lemma Q.nat (n : ℕ) : Q n := ⟨n, by push_cast; ring⟩
private lemma Q.one : Q 1 := ⟨1, by norm_num⟩
private lemma Q.two : Q 2 := ⟨2, by norm_num⟩
private lemma Q.four : Q 4 := ⟨4, by norm_num⟩

private lemma comm_iff {x y : ℝ} (hy : 0 < y) : Comm x y ↔ 0 < x ∧ Q (x / y) := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have : (0 : ℝ) < q := by exact_mod_cast hq
    exact ⟨mul_pos this hy, q, by field_simp⟩
  · rintro ⟨hx, q, hq⟩
    have hq' : (0 : ℝ) < q := by rw [← hq]; positivity
    exact ⟨q, by exact_mod_cast hq', by rw [← hq]; field_simp⟩

private lemma notQ_of_notComm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : ¬ Comm x y) : ¬ Q (x / y) :=
  fun hq => h ((comm_iff hy).2 ⟨hx, hq⟩)

private lemma rl_iff {ρ x : ℝ} (hρ : 0 < ρ) : RatLine ρ x ↔ 0 < x ∧ Q ((x / ρ) ^ 2) := by
  unfold RatLine
  rw [comm_iff (by positivity), div_pow]
  constructor
  · rintro ⟨hx, -, h⟩; exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, by positivity, h⟩

private lemma ra_iff {ρ A : ℝ} (hρ : 0 < ρ) : RatArea ρ A ↔ 0 < A ∧ Q (A / ρ ^ 2) := by
  unfold RatArea
  rw [comm_iff (by positivity)]
  constructor
  · rintro ⟨hx, -, h⟩; exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, hx, h⟩

private lemma ma_iff {ρ A : ℝ} (hρ : 0 < ρ) :
    MedialArea ρ A ↔ 0 < A ∧ Q ((A / ρ ^ 2) ^ 2) ∧ ¬ Q (A / ρ ^ 2) := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    obtain ⟨hx0, hxq⟩ := (rl_iff hρ).1 hx
    obtain ⟨hy0, hyq⟩ := (rl_iff hρ).1 hy
    have hn := notQ_of_notComm hx0 hy0 hxy
    refine ⟨mul_pos hx0 hy0, ?_, ?_⟩
    · have : (x * y / ρ ^ 2) ^ 2 = (x / ρ) ^ 2 * (y / ρ) ^ 2 := by field_simp
      rw [this]; exact hxq.mul hyq
    · intro h; apply hn
      have : x / y = (x * y / ρ ^ 2) / (y / ρ) ^ 2 := by field_simp
      rw [this]; exact h.div hyq
  · rintro ⟨hA, h2, h1⟩
    refine ⟨ρ, A / ρ, (rl_iff hρ).2 ⟨hρ, ?_⟩, (rl_iff hρ).2 ⟨by positivity, ?_⟩, ?_, by field_simp⟩
    · rw [div_self hρ.ne']; exact Q.one.pow 2
    · have : (A / ρ / ρ) ^ 2 = (A / ρ ^ 2) ^ 2 := by ring
      rw [this]; exact h2
    · intro h
      obtain ⟨-, hq⟩ := (comm_iff (by positivity)).1 h
      apply h1
      have : A / ρ ^ 2 = 1 / (ρ / (A / ρ)) := by field_simp
      rw [this]; exact Q.one.div hq

/-! ## Core lemmas -/

private lemma K1 {x y : ℝ} (hx : Q (x ^ 2)) (hy : Q (y ^ 2)) (hy' : ¬ Q y) (h : Q (x - y)) : x = y := by
  by_contra hne
  apply hy'
  have hr : x - y ≠ 0 := sub_ne_zero.2 hne
  have : y = (x ^ 2 - y ^ 2 - (x - y) ^ 2) / (2 * (x - y)) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hr)]; ring
  rw [this]; exact ((hx.sub hy).sub (h.pow 2)).div (Q.two.mul h)

private lemma pair_eq {a b c d : ℝ} (h1 : a + b = c + d) (h2 : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have : (a - c) * (a - d) = 0 := by linear_combination a * h1 - h2
  rcases mul_eq_zero.1 this with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

private lemma coreA {S P S' P' : ℝ} (hT : S + 2 * P = S' + 2 * P') (hS : Q S) (hS' : Q S')
    (hP : Q (P ^ 2)) (hP' : Q (P' ^ 2)) (hn : ¬ Q P') : P = P' :=
  K1 hP hP' hn (by
    have : P - P' = (S' - S) / 2 := by linarith
    rw [this]; exact (hS'.sub hS).div Q.two)

private lemma coreB {S P S' P' : ℝ} (hT : S + 2 * P = S' + 2 * P') (hP : Q P) (hP' : Q P')
    (hS : Q (S ^ 2)) (hS' : Q (S' ^ 2)) (hn : ¬ Q S') : P = P' := by
  have : S = S' := K1 hS hS' hn (by
    have : S - S' = 2 * P' - 2 * P := by linarith
    rw [this]; exact (Q.two.mul hP').sub (Q.two.mul hP))
  linarith

private lemma coreC {S P S' P' : ℝ} (hT : S + 2 * P = S' + 2 * P') (hS : Q (S ^ 2)) (hP : Q (P ^ 2))
    (hS' : Q (S' ^ 2)) (hP' : Q (P' ^ 2)) (hn : ¬ Q (S' * P')) (h0 : 0 ≤ S - 2 * P)
    (h0' : 0 ≤ S' - 2 * P') : P = P' := by
  have h2 : (S + 2 * P) ^ 2 = (S' + 2 * P') ^ 2 := by rw [hT]
  have hSP : S * P = S' * P' := K1 (by rw [mul_pow]; exact hS.mul hP) (by rw [mul_pow]; exact hS'.mul hP') hn (by
    have : S * P - S' * P' = ((S' ^ 2 + 4 * P' ^ 2) - (S ^ 2 + 4 * P ^ 2)) / 4 := by
      linear_combination h2 / 4
    rw [this]; exact ((hS'.add (Q.four.mul hP')).sub (hS.add (Q.four.mul hP))).div Q.four)
  have hsq : (S - 2 * P) ^ 2 = (S' - 2 * P') ^ 2 := by
    linear_combination (S + 2 * P + S' + 2 * P') * hT - 8 * hSP
  have := (pow_left_inj₀ h0 h0' two_ne_zero).1 hsq
  linarith

private lemma sumT {ρ a b c d : ℝ} (hρ : 0 < ρ) (h : a + b = c + d) :
    (a ^ 2 + b ^ 2) / ρ ^ 2 + 2 * (a * b / ρ ^ 2) = (c ^ 2 + d ^ 2) / ρ ^ 2 + 2 * (c * d / ρ ^ 2) := by
  have e : ∀ x y : ℝ, (x ^ 2 + y ^ 2) / ρ ^ 2 + 2 * (x * y / ρ ^ 2) = (x + y) ^ 2 / ρ ^ 2 := by
    intro x y; field_simp; ring
  rw [e, e, h]

private lemma gap {ρ a b : ℝ} (hρ : 0 < ρ) : 0 ≤ (a ^ 2 + b ^ 2) / ρ ^ 2 - 2 * (a * b / ρ ^ 2) := by
  have : (a ^ 2 + b ^ 2) / ρ ^ 2 - 2 * (a * b / ρ ^ 2) = (a - b) ^ 2 / ρ ^ 2 := by field_simp; ring
  rw [this]; positivity

/-! ## Facts about the kinds of terms -/

private lemma bin_basic {ρ a b : ℝ} (hρ : 0 < ρ) (h : BinTerms ρ a b) :
    0 < a ∧ 0 < b ∧ Q ((a / ρ) ^ 2) ∧ Q ((b / ρ) ^ 2) ∧ ¬ Q (a / b) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨ha, hA⟩ := (rl_iff hρ).1 h1
  obtain ⟨hb, hB⟩ := (rl_iff hρ).1 h2
  exact ⟨ha, hb, hA, hB, notQ_of_notComm ha hb h3⟩

private lemma ne_of_notQ {a b : ℝ} (hb : 0 < b) (h : ¬ Q (a / b)) : a ≠ b := by
  rintro rfl; apply h; rw [div_self hb.ne']; exact Q.one

private lemma bin_facts {ρ a b : ℝ} (hρ : 0 < ρ) (h : BinTerms ρ a b) :
    0 < a ∧ 0 < b ∧ Q ((a ^ 2 + b ^ 2) / ρ ^ 2) ∧ Q ((a * b / ρ ^ 2) ^ 2) ∧ ¬ Q (a * b / ρ ^ 2) ∧
      Q (a ^ 2 / b ^ 2) ∧ a ≠ b := by
  obtain ⟨ha, hb, hA, hB, hn⟩ := bin_basic hρ h
  refine ⟨ha, hb, ?_, ?_, ?_, ?_, ne_of_notQ hb hn⟩
  · have : (a ^ 2 + b ^ 2) / ρ ^ 2 = (a / ρ) ^ 2 + (b / ρ) ^ 2 := by field_simp
    rw [this]; exact hA.add hB
  · have : (a * b / ρ ^ 2) ^ 2 = (a / ρ) ^ 2 * (b / ρ) ^ 2 := by field_simp
    rw [this]; exact hA.mul hB
  · intro hq; apply hn
    have : a / b = (a * b / ρ ^ 2) / (b / ρ) ^ 2 := by field_simp
    rw [this]; exact hq.div hB
  · have : a ^ 2 / b ^ 2 = (a / ρ) ^ 2 / (b / ρ) ^ 2 := by field_simp
    rw [this]; exact hA.div hB

/-- Common part of the two bimedials: medial terms commensurable in square only. -/
private lemma bimed_common {ρ a b : ℝ} (hρ : 0 < ρ) (ha : MedialLine ρ a) (hb : MedialLine ρ b)
    (hc : Comm (a ^ 2) (b ^ 2)) (hn : ¬ Comm a b) :
    0 < a ∧ 0 < b ∧ Q (((a ^ 2 + b ^ 2) / ρ ^ 2) ^ 2) ∧ ¬ Q ((a ^ 2 + b ^ 2) / ρ ^ 2) ∧
      Q (a ^ 2 / b ^ 2) ∧ ¬ Q (a / b) ∧ Q ((b ^ 2 / ρ ^ 2) ^ 2) ∧ a ≠ b := by
  obtain ⟨ha0, hma⟩ := ha
  obtain ⟨hb0, hmb⟩ := hb
  obtain ⟨-, hB2, hB1⟩ := (ma_iff hρ).1 hmb
  obtain ⟨-, hk⟩ := (comm_iff (by positivity)).1 hc
  have hk0 : 0 < a ^ 2 / b ^ 2 := by positivity
  have hnab := notQ_of_notComm ha0 hb0 hn
  have hS : (a ^ 2 + b ^ 2) / ρ ^ 2 = (a ^ 2 / b ^ 2 + 1) * (b ^ 2 / ρ ^ 2) := by field_simp
  refine ⟨ha0, hb0, ?_, ?_, hk, hnab, hB2, ne_of_notQ hb0 hnab⟩
  · rw [hS, mul_pow]; exact ((hk.add Q.one).pow 2).mul hB2
  · intro hq; apply hB1
    have : b ^ 2 / ρ ^ 2 = (a ^ 2 + b ^ 2) / ρ ^ 2 / (a ^ 2 / b ^ 2 + 1) := by
      rw [hS]; field_simp
    rw [this]; exact hq.div (hk.add Q.one)

private lemma fbm_facts {ρ a b : ℝ} (hρ : 0 < ρ) (h : FirstBimedTerms ρ a b) :
    0 < a ∧ 0 < b ∧ Q (((a ^ 2 + b ^ 2) / ρ ^ 2) ^ 2) ∧ ¬ Q ((a ^ 2 + b ^ 2) / ρ ^ 2) ∧
      Q (a * b / ρ ^ 2) ∧ Q (a ^ 2 / b ^ 2) ∧ a ≠ b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ha, hb, hS2, hS, hk, -, -, hne⟩ := bimed_common hρ h1 h2 h3 h4
  exact ⟨ha, hb, hS2, hS, ((ra_iff hρ).1 h5).2, hk, hne⟩

private lemma sbm_facts {ρ a b : ℝ} (hρ : 0 < ρ) (h : SecondBimedTerms ρ a b) :
    0 < a ∧ 0 < b ∧ Q (((a ^ 2 + b ^ 2) / ρ ^ 2) ^ 2) ∧ ¬ Q ((a ^ 2 + b ^ 2) / ρ ^ 2) ∧
      Q ((a * b / ρ ^ 2) ^ 2) ∧ ¬ Q (a * b / ρ ^ 2) ∧ ¬ Q ((a ^ 2 + b ^ 2) / ρ ^ 2 * (a * b / ρ ^ 2)) ∧
      Q (a ^ 2 / b ^ 2) ∧ a ≠ b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ha, hb, hS2, hS, hk, hnab, hB2, hne⟩ := bimed_common hρ h1 h2 h3 h4
  obtain ⟨-, hP2, hP⟩ := (ma_iff hρ).1 h5
  refine ⟨ha, hb, hS2, hS, hP2, hP, ?_, hk, hne⟩
  intro hq; apply hnab
  have : a / b = (a ^ 2 + b ^ 2) / ρ ^ 2 * (a * b / ρ ^ 2) /
      ((a ^ 2 / b ^ 2 + 1) * (b ^ 2 / ρ ^ 2) ^ 2) := by field_simp
  rw [this]; exact hq.div ((hk.add Q.one).mul hB2)

private lemma major_facts {ρ a b : ℝ} (hρ : 0 < ρ) (h : MajorTerms ρ a b) :
    0 < a ∧ 0 < b ∧ Q ((a ^ 2 + b ^ 2) / ρ ^ 2) ∧ Q ((a * b / ρ ^ 2) ^ 2) ∧ ¬ Q (a * b / ρ ^ 2) := by
  obtain ⟨ha, hb, -, h4, h5⟩ := h
  obtain ⟨-, hP2, hP⟩ := (ma_iff hρ).1 h5
  exact ⟨ha, hb, ((ra_iff hρ).1 h4).2, hP2, hP⟩

private lemma rm_facts {ρ a b : ℝ} (hρ : 0 < ρ) (h : RatMedTerms ρ a b) :
    0 < a ∧ 0 < b ∧ Q (((a ^ 2 + b ^ 2) / ρ ^ 2) ^ 2) ∧ ¬ Q ((a ^ 2 + b ^ 2) / ρ ^ 2) ∧
      Q (a * b / ρ ^ 2) := by
  obtain ⟨ha, hb, -, h4, h5⟩ := h
  obtain ⟨-, hS2, hS⟩ := (ma_iff hρ).1 h4
  exact ⟨ha, hb, hS2, hS, ((ra_iff hρ).1 h5).2⟩

private lemma tm_facts {ρ a b : ℝ} (hρ : 0 < ρ) (h : TwoMedTerms ρ a b) :
    0 < a ∧ 0 < b ∧ Q (((a ^ 2 + b ^ 2) / ρ ^ 2) ^ 2) ∧ Q ((a * b / ρ ^ 2) ^ 2) ∧ ¬ Q (a * b / ρ ^ 2) ∧
      ¬ Q ((a ^ 2 + b ^ 2) / ρ ^ 2 * (a * b / ρ ^ 2)) := by
  obtain ⟨ha, hb, -, h4, h5, h6⟩ := h
  obtain ⟨-, hS2, -⟩ := (ma_iff hρ).1 h4
  obtain ⟨-, hP2, hP⟩ := (ma_iff hρ).1 h5
  refine ⟨ha, hb, hS2, hP2, hP, ?_⟩
  intro hq
  apply notQ_of_notComm (by positivity) (by positivity) h6
  have : (a ^ 2 + b ^ 2) / (a * b) = (a ^ 2 + b ^ 2) / ρ ^ 2 * (a * b / ρ ^ 2) / (a * b / ρ ^ 2) ^ 2 := by
    field_simp
  rw [this]; exact hq.div hP2

private lemma finish {ρ a b c d : ℝ} (hρ : 0 < ρ) (hs : a + b = c + d) (h : a * b / ρ ^ 2 = c * d / ρ ^ 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  pair_eq hs ((div_left_inj₀ (by positivity)).1 h)

/-! ## Proofs: X.41, the lemmas, X.42 - X.47 -/

theorem c01_true : c01 := by
  intro ρ a b hρ h hr
  obtain ⟨ha, hb, hS2, hP2, hP, -⟩ := tm_facts hρ h
  obtain ⟨-, hq⟩ := (rl_iff hρ).1 hr
  have e : (a ^ 2 + b ^ 2) / ρ ^ 2 - (-2 * (a * b / ρ ^ 2)) = ((a + b) / ρ) ^ 2 := by field_simp; ring
  have hy : Q ((-2 * (a * b / ρ ^ 2)) ^ 2) := by
    rw [show (-2 * (a * b / ρ ^ 2)) ^ 2 = 4 * (a * b / ρ ^ 2) ^ 2 by ring]; exact Q.four.mul hP2
  have hy' : ¬ Q (-2 * (a * b / ρ ^ 2)) := by
    intro h; apply hP
    have : a * b / ρ ^ 2 = -2 * (a * b / ρ ^ 2) / (-2) := by field_simp
    rw [this]; exact h.div ⟨-2, by norm_num⟩
  have := K1 hS2 hy hy' (by rw [e]; exact hq)
  have : 0 < (a ^ 2 + b ^ 2) / ρ ^ 2 := by positivity
  have : 0 < a * b / ρ ^ 2 := by positivity
  linarith

theorem c02_true : c02 := by
  intro x y z hx hy hz _ _ h
  nlinarith

theorem c22_true : c22 := by
  intro x y hx hy h
  have : 0 < (x - y) ^ 2 := by have := sub_ne_zero.2 h; positivity
  nlinarith

theorem c03_true : c03 := by
  intro ρ a b c d hρ h1 h2 hs
  obtain ⟨-, -, hS, hP, -, -, -⟩ := bin_facts hρ h1
  obtain ⟨-, -, hS', hP', hn', -, -⟩ := bin_facts hρ h2
  exact finish hρ hs (coreA (sumT hρ hs) hS hS' hP hP' hn')

theorem c04_true : c04 := by
  intro ρ a b c d hρ h1 h2 hs
  obtain ⟨-, -, hS, -, hP, -, -⟩ := fbm_facts hρ h1
  obtain ⟨-, -, hS', hn', hP', -, -⟩ := fbm_facts hρ h2
  exact finish hρ hs (coreB (sumT hρ hs) hP hP' hS hS' hn')

theorem c05_true : c05 := by
  intro ρ a b c d hρ h1 h2 hs
  obtain ⟨-, -, hS, -, hP, -, -, -, -⟩ := sbm_facts hρ h1
  obtain ⟨-, -, hS', -, hP', -, hn', -, -⟩ := sbm_facts hρ h2
  exact finish hρ hs (coreC (sumT hρ hs) hS hP hS' hP' hn' (gap hρ) (gap hρ))

theorem c06_true : c06 := by
  intro ρ a b c d hρ h1 h2 hs
  obtain ⟨-, -, hS, hP, -⟩ := major_facts hρ h1
  obtain ⟨-, -, hS', hP', hn'⟩ := major_facts hρ h2
  exact finish hρ hs (coreA (sumT hρ hs) hS hS' hP hP' hn')

theorem c07_true : c07 := by
  intro ρ a b c d hρ h1 h2 hs
  obtain ⟨-, -, hS, -, hP⟩ := rm_facts hρ h1
  obtain ⟨-, -, hS', hn', hP'⟩ := rm_facts hρ h2
  exact finish hρ hs (coreB (sumT hρ hs) hP hP' hS hS' hn')

theorem c08_true : c08 := by
  intro ρ a b c d hρ h1 h2 hs
  obtain ⟨-, -, hS, hP, -, -⟩ := tm_facts hρ h1
  obtain ⟨-, -, hS', hP', -, hn'⟩ := tm_facts hρ h2
  exact finish hρ hs (coreC (sumT hρ hs) hS hP hS' hP' hn' (gap hρ) (gap hρ))


/-! ## Proofs: X.54 - X.59 -/

private lemma kit {ρ r a b g x : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hab : a ^ 2 = b ^ 2 + g ^ 2) (hx : 0 < x) (hx2 : x ^ 2 = r * (a + b)) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ x = c + d ∧
      c ^ 2 / ρ ^ 2 = r / ρ * (a / ρ) * (1 + g / a) / 2 ∧
      d ^ 2 / ρ ^ 2 = r / ρ * (a / ρ) * (1 - g / a) / 2 ∧
      c * d / ρ ^ 2 = r / ρ * (b / ρ) / 2 ∧
      (c ^ 2 + d ^ 2) / ρ ^ 2 = r / ρ * (a / ρ) ∧
      c / d = b / ρ / (a / ρ * (1 - g / a)) ∧
      c ^ 2 / d ^ 2 = (1 + g / a) / (1 - g / a) ∧ 0 < 1 - g / a ∧ 0 < g / a := by
  have hga : g < a := by nlinarith
  have hag : 0 < a - g := sub_pos.2 hga
  have h1 : 0 ≤ r * (a + g) / 2 := by positivity
  have h2 : 0 ≤ r * (a - g) / 2 := by positivity
  have hc2 : √(r * (a + g) / 2) ^ 2 = r * (a + g) / 2 := Real.sq_sqrt h1
  have hd2 : √(r * (a - g) / 2) ^ 2 = r * (a - g) / 2 := Real.sq_sqrt h2
  have hc : 0 < √(r * (a + g) / 2) := Real.sqrt_pos.2 (by positivity)
  have hd : 0 < √(r * (a - g) / 2) := Real.sqrt_pos.2 (by positivity)
  have hcd : √(r * (a + g) / 2) * √(r * (a - g) / 2) = r * b / 2 := by
    rw [← Real.sqrt_mul h1, show r * (a + g) / 2 * (r * (a - g) / 2) = (r * b / 2) ^ 2 by
      linear_combination (r ^ 2 / 4) * hab, Real.sqrt_sq (by positivity)]
  generalize √(r * (a + g) / 2) = c at *
  generalize √(r * (a - g) / 2) = d at *
  have hx' : x = c + d := by
    have : x ^ 2 = (c + d) ^ 2 := by rw [hx2]; linear_combination (-1 : ℝ) * hc2 - hd2 - 2 * hcd
    exact (pow_left_inj₀ hx.le (by positivity) two_ne_zero).1 this
  have key : c * (a - g) = b * d := by
    have : r * (c * (a - g) - b * d) = 0 := by linear_combination (-2 * c) * hd2 + (2 * d) * hcd
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hgne : a - g ≠ 0 := hag.ne'
  refine ⟨c, d, hc, hd, hx', ?_, ?_, ?_, ?_, ?_, ?_, ?_, by positivity⟩
  · rw [hc2]; field_simp
  · rw [hd2]; field_simp
  · rw [hcd]; field_simp
  · rw [hc2, hd2]; field_simp; ring
  · have e1 : b / ρ / (a / ρ * (1 - g / a)) = b / (a - g) := by field_simp
    rw [e1, div_eq_div_iff hd.ne' hgne]; exact key
  · rw [hc2, hd2]; field_simp
  · rw [sub_pos, div_lt_one ha]; exact hga

private lemma notCommSq {c d l : ℝ} (hc : 0 < c) (hd : 0 < d) (hl1 : 0 < 1 - l)
    (E6 : c ^ 2 / d ^ 2 = (1 + l) / (1 - l)) (hln : ¬ Q l) : ¬ Comm (c ^ 2) (d ^ 2) := by
  intro h
  obtain ⟨-, hq⟩ := (comm_iff (by positivity)).1 h
  rw [E6] at hq
  apply hln
  have hne : 1 - l ≠ 0 := hl1.ne'
  have hk1 : (1 + l) / (1 - l) - 1 = 2 * l / (1 - l) := by field_simp; ring
  have hk2 : (1 + l) / (1 - l) + 1 = 2 / (1 - l) := by field_simp; ring
  have e : l = ((1 + l) / (1 - l) - 1) / ((1 + l) / (1 - l) + 1) := by rw [hk1, hk2]; field_simp
  rw [e]; exact (hq.sub Q.one).div (hq.add Q.one)

theorem c16_true : c16 := by
  intro ρ r a b x hρ hr h hx hx2
  obtain ⟨hbt, -, ⟨g, hg, hab, hgc⟩, haρ⟩ := h
  obtain ⟨ha, hb, hA, hB, hn⟩ := bin_basic hρ hbt
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨c, d, hc, hd, rfl, E1, E2, E3, E4, E5, E6, hl1, hl0⟩ := kit hρ hr0 ha hb hg hab hx hx2
  have hl := ((comm_iff ha).1 hgc).2
  have hα := ((comm_iff hρ).1 haρ).2
  rw [show a / b = a / ρ / (b / ρ) by field_simp] at hn
  have hα0 : 0 < a / ρ := by positivity
  have hκ0 : 0 < r / ρ := by positivity
  generalize a / ρ = α at *
  generalize b / ρ = β at *
  generalize r / ρ = κ at *
  generalize g / a = l at *
  refine ⟨c, d, ⟨(rl_iff hρ).2 ⟨hc, ?_⟩, (rl_iff hρ).2 ⟨hd, ?_⟩, ?_⟩, rfl⟩
  · rw [div_pow, E1]; exact ((hκ.mul hα).mul (Q.one.add hl)).div Q.two
  · rw [div_pow, E2]; exact ((hκ.mul hα).mul (Q.one.sub hl)).div Q.two
  · intro h
    obtain ⟨-, hq⟩ := (comm_iff hd).1 h
    rw [E5] at hq
    apply hn
    have hne : 1 - l ≠ 0 := hl1.ne'
    have hβ : Q β := by
      have e : β = β / (α * (1 - l)) * (α * (1 - l)) := by field_simp
      rw [e]; exact hq.mul (hα.mul (Q.one.sub hl))
    exact hα.div hβ

theorem c17_true : c17 := by
  intro ρ r a b x hρ hr h hx hx2
  obtain ⟨hbt, -, ⟨g, hg, hab, hgc⟩, hbρ⟩ := h
  obtain ⟨ha, hb, hA, hB, hn⟩ := bin_basic hρ hbt
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨c, d, hc, hd, rfl, E1, E2, E3, E4, E5, E6, hl1, hl0⟩ := kit hρ hr0 ha hb hg hab hx hx2
  have hl := ((comm_iff ha).1 hgc).2
  have hβ := ((comm_iff hρ).1 hbρ).2
  rw [show a / b = a / ρ / (b / ρ) by field_simp] at hn
  have hα0 : 0 < a / ρ := by positivity
  have hβ0 : 0 < b / ρ := by positivity
  have hκ0 : 0 < r / ρ := by positivity
  generalize a / ρ = α at *
  generalize b / ρ = β at *
  generalize r / ρ = κ at *
  generalize g / a = l at *
  have hne : 1 - l ≠ 0 := hl1.ne'
  refine ⟨c, d, ⟨⟨hc, (ma_iff hρ).2 ⟨by positivity, ?_, ?_⟩⟩, ⟨hd, (ma_iff hρ).2 ⟨by positivity, ?_, ?_⟩⟩,
    (comm_iff (by positivity)).2 ⟨by positivity, by rw [E6]; exact (Q.one.add hl).div (Q.one.sub hl)⟩, ?_,
    (ra_iff hρ).2 ⟨by positivity, by rw [E3]; exact (hκ.mul hβ).div Q.two⟩⟩, rfl⟩
  · rw [E1, show (κ * α * (1 + l) / 2) ^ 2 = (κ * (1 + l) / 2) ^ 2 * α ^ 2 by ring]
    exact (((hκ.mul (Q.one.add hl)).div Q.two).pow 2).mul hA
  · rw [E1]; intro h; apply hn
    have e : α = κ * α * (1 + l) / 2 / (κ * (1 + l) / 2) := by field_simp
    rw [e]; exact (h.div ((hκ.mul (Q.one.add hl)).div Q.two)).div hβ
  · rw [E2, show (κ * α * (1 - l) / 2) ^ 2 = (κ * (1 - l) / 2) ^ 2 * α ^ 2 by ring]
    exact (((hκ.mul (Q.one.sub hl)).div Q.two).pow 2).mul hA
  · rw [E2]; intro h; apply hn
    have e : α = κ * α * (1 - l) / 2 / (κ * (1 - l) / 2) := by field_simp
    rw [e]; exact (h.div ((hκ.mul (Q.one.sub hl)).div Q.two)).div hβ
  · intro h
    obtain ⟨-, hq⟩ := (comm_iff hd).1 h
    rw [E5] at hq
    apply hn
    have e : α = β / (β / (α * (1 - l))) / (1 - l) := by field_simp
    rw [e]; exact ((hβ.div hq).div (Q.one.sub hl)).div hβ

theorem c18_true : c18 := by
  intro ρ r a b x hρ hr h hx hx2
  obtain ⟨hbt, -, ⟨g, hg, hab, hgc⟩, haρ, hbρ⟩ := h
  obtain ⟨ha, hb, hA, hB, hn⟩ := bin_basic hρ hbt
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨c, d, hc, hd, rfl, E1, E2, E3, E4, E5, E6, hl1, hl0⟩ := kit hρ hr0 ha hb hg hab hx hx2
  have hl := ((comm_iff ha).1 hgc).2
  have hαn := notQ_of_notComm ha hρ haρ
  have hβn := notQ_of_notComm hb hρ hbρ
  rw [show a / b = a / ρ / (b / ρ) by field_simp] at hn
  have hα0 : 0 < a / ρ := by positivity
  have hβ0 : 0 < b / ρ := by positivity
  have hκ0 : 0 < r / ρ := by positivity
  generalize a / ρ = α at *
  generalize b / ρ = β at *
  generalize r / ρ = κ at *
  generalize g / a = l at *
  have hne : 1 - l ≠ 0 := hl1.ne'
  refine ⟨c, d, ⟨⟨hc, (ma_iff hρ).2 ⟨by positivity, ?_, ?_⟩⟩, ⟨hd, (ma_iff hρ).2 ⟨by positivity, ?_, ?_⟩⟩,
    (comm_iff (by positivity)).2 ⟨by positivity, by rw [E6]; exact (Q.one.add hl).div (Q.one.sub hl)⟩, ?_,
    (ma_iff hρ).2 ⟨by positivity, ?_, ?_⟩⟩, rfl⟩
  · rw [E1, show (κ * α * (1 + l) / 2) ^ 2 = (κ * (1 + l) / 2) ^ 2 * α ^ 2 by ring]
    exact (((hκ.mul (Q.one.add hl)).div Q.two).pow 2).mul hA
  · rw [E1]; intro h; apply hαn
    have e : α = κ * α * (1 + l) / 2 / (κ * (1 + l) / 2) := by field_simp
    rw [e]; exact h.div ((hκ.mul (Q.one.add hl)).div Q.two)
  · rw [E2, show (κ * α * (1 - l) / 2) ^ 2 = (κ * (1 - l) / 2) ^ 2 * α ^ 2 by ring]
    exact (((hκ.mul (Q.one.sub hl)).div Q.two).pow 2).mul hA
  · rw [E2]; intro h; apply hαn
    have e : α = κ * α * (1 - l) / 2 / (κ * (1 - l) / 2) := by field_simp
    rw [e]; exact h.div ((hκ.mul (Q.one.sub hl)).div Q.two)
  · intro h
    obtain ⟨-, hq⟩ := (comm_iff hd).1 h
    rw [E5] at hq
    apply hn
    have e : α / β = 1 / (β / (α * (1 - l)) * (1 - l)) := by field_simp
    rw [e]; exact Q.one.div (hq.mul (Q.one.sub hl))
  · rw [E3, show (κ * β / 2) ^ 2 = (κ / 2) ^ 2 * β ^ 2 by ring]
    exact ((hκ.div Q.two).pow 2).mul hB
  · rw [E3]; intro h; apply hβn
    have e : β = κ * β / 2 * 2 / κ := by field_simp
    rw [e]; exact (h.mul Q.two).div hκ

theorem c19_true : c19 := by
  intro ρ r a b x hρ hr h hx hx2
  obtain ⟨hbt, -, ⟨g, hg, hab, hgc⟩, haρ⟩ := h
  obtain ⟨ha, hb, hA, hB, hn⟩ := bin_basic hρ hbt
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨c, d, hc, hd, rfl, E1, E2, E3, E4, E5, E6, hl1, hl0⟩ := kit hρ hr0 ha hb hg hab hx hx2
  have hln := notQ_of_notComm hg ha hgc
  have hα := ((comm_iff hρ).1 haρ).2
  rw [show a / b = a / ρ / (b / ρ) by field_simp] at hn
  have hα0 : 0 < a / ρ := by positivity
  have hβ0 : 0 < b / ρ := by positivity
  have hκ0 : 0 < r / ρ := by positivity
  generalize a / ρ = α at *
  generalize b / ρ = β at *
  generalize r / ρ = κ at *
  generalize g / a = l at *
  refine ⟨c, d, ⟨hc, hd, notCommSq hc hd hl1 E6 hln, (ra_iff hρ).2 ⟨by positivity, by rw [E4]; exact hκ.mul hα⟩,
    (ma_iff hρ).2 ⟨by positivity, ?_, ?_⟩⟩, rfl⟩
  · rw [E3, show (κ * β / 2) ^ 2 = (κ / 2) ^ 2 * β ^ 2 by ring]
    exact ((hκ.div Q.two).pow 2).mul hB
  · rw [E3]; intro h; apply hn
    have e : β = κ * β / 2 * 2 / κ := by field_simp
    have hβ : Q β := by rw [e]; exact (h.mul Q.two).div hκ
    exact hα.div hβ

theorem c20_true : c20 := by
  intro ρ r a b x hρ hr h hx hx2
  obtain ⟨hbt, -, ⟨g, hg, hab, hgc⟩, hbρ⟩ := h
  obtain ⟨ha, hb, hA, hB, hn⟩ := bin_basic hρ hbt
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨c, d, hc, hd, rfl, E1, E2, E3, E4, E5, E6, hl1, hl0⟩ := kit hρ hr0 ha hb hg hab hx hx2
  have hln := notQ_of_notComm hg ha hgc
  have hβ := ((comm_iff hρ).1 hbρ).2
  rw [show a / b = a / ρ / (b / ρ) by field_simp] at hn
  have hα0 : 0 < a / ρ := by positivity
  have hβ0 : 0 < b / ρ := by positivity
  have hκ0 : 0 < r / ρ := by positivity
  generalize a / ρ = α at *
  generalize b / ρ = β at *
  generalize r / ρ = κ at *
  generalize g / a = l at *
  refine ⟨c, d, ⟨hc, hd, notCommSq hc hd hl1 E6 hln, (ma_iff hρ).2 ⟨by positivity, ?_, ?_⟩,
    (ra_iff hρ).2 ⟨by positivity, by rw [E3]; exact (hκ.mul hβ).div Q.two⟩⟩, rfl⟩
  · rw [E4, mul_pow]; exact (hκ.pow 2).mul hA
  · rw [E4]; intro h; apply hn
    have e : α = κ * α / κ := by field_simp
    have hα : Q α := by rw [e]; exact h.div hκ
    exact hα.div hβ

theorem c21_true : c21 := by
  intro ρ r a b x hρ hr h hx hx2
  obtain ⟨hbt, -, ⟨g, hg, hab, hgc⟩, haρ, hbρ⟩ := h
  obtain ⟨ha, hb, hA, hB, hn⟩ := bin_basic hρ hbt
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨c, d, hc, hd, rfl, E1, E2, E3, E4, E5, E6, hl1, hl0⟩ := kit hρ hr0 ha hb hg hab hx hx2
  have hln := notQ_of_notComm hg ha hgc
  have hαn := notQ_of_notComm ha hρ haρ
  have hβn := notQ_of_notComm hb hρ hbρ
  have e0 : (c ^ 2 + d ^ 2) / (c * d) = (c ^ 2 + d ^ 2) / ρ ^ 2 / (c * d / ρ ^ 2) := by field_simp
  rw [show a / b = a / ρ / (b / ρ) by field_simp] at hn
  have hα0 : 0 < a / ρ := by positivity
  have hβ0 : 0 < b / ρ := by positivity
  have hκ0 : 0 < r / ρ := by positivity
  generalize a / ρ = α at *
  generalize b / ρ = β at *
  generalize r / ρ = κ at *
  generalize g / a = l at *
  refine ⟨c, d, ⟨hc, hd, notCommSq hc hd hl1 E6 hln, (ma_iff hρ).2 ⟨by positivity, ?_, ?_⟩,
    (ma_iff hρ).2 ⟨by positivity, ?_, ?_⟩, ?_⟩, rfl⟩
  · rw [E4, mul_pow]; exact (hκ.pow 2).mul hA
  · rw [E4]; intro h; apply hαn
    have e : α = κ * α / κ := by field_simp
    rw [e]; exact h.div hκ
  · rw [E3, show (κ * β / 2) ^ 2 = (κ / 2) ^ 2 * β ^ 2 by ring]
    exact ((hκ.div Q.two).pow 2).mul hB
  · rw [E3]; intro h; apply hβn
    have e : β = κ * β / 2 * 2 / κ := by field_simp
    rw [e]; exact (h.mul Q.two).div hκ
  · intro h
    obtain ⟨-, hq⟩ := (comm_iff (by positivity)).1 h
    rw [e0, E4, E3] at hq
    apply hn
    have e : α / β = κ * α / (κ * β / 2) / 2 := by field_simp
    rw [e]; exact hq.div Q.two

/-! ## Proofs: X.60 - X.62 -/

private lemma breadth {ρ a b r w : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hk : Q (a ^ 2 / b ^ 2)) (hr : 0 < r) (hw : r * w = (a + b) ^ 2) :
    ∃ e f : ℝ, 0 < e ∧ 0 < f ∧ w = e + f ∧ f < e ∧ (∃ g, 0 < g ∧ e ^ 2 = f ^ 2 + g ^ 2 ∧ Comm g e) ∧
      e / ρ = (a ^ 2 + b ^ 2) / ρ ^ 2 / (r / ρ) ∧ f / ρ = 2 * (a * b / ρ ^ 2) / (r / ρ) ∧
      e / f = (a ^ 2 + b ^ 2) / ρ ^ 2 / (2 * (a * b / ρ ^ 2)) := by
  have hab2 : a ^ 2 - b ^ 2 ≠ 0 := by
    intro h; apply hne; exact (pow_left_inj₀ ha.le hb.le two_ne_zero).1 (by linarith)
  have hsq : 0 < (a - b) ^ 2 := by have := sub_ne_zero.2 hne; positivity
  have hg0 : 0 < |a ^ 2 - b ^ 2| / r := div_pos (abs_pos.2 hab2) hr
  refine ⟨(a ^ 2 + b ^ 2) / r, 2 * (a * b) / r, by positivity, by positivity, ?_, ?_,
    ⟨|a ^ 2 - b ^ 2| / r, hg0, ?_, (comm_iff (by positivity)).2 ⟨hg0, ?_⟩⟩, ?_, ?_, ?_⟩
  · have : w = (a + b) ^ 2 / r := by rw [eq_div_iff hr.ne']; linarith [hw]
    rw [this]; ring
  · exact (div_lt_div_iff_of_pos_right hr).2 (by nlinarith)
  · rw [div_pow, div_pow, div_pow, sq_abs]; field_simp; ring
  · have e1 : |a ^ 2 - b ^ 2| / r / ((a ^ 2 + b ^ 2) / r) = |a ^ 2 / b ^ 2 - 1| / (a ^ 2 / b ^ 2 + 1) := by
      rw [show a ^ 2 / b ^ 2 - 1 = (a ^ 2 - b ^ 2) / b ^ 2 by field_simp, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < b ^ 2)]
      field_simp
    rw [e1]; exact ((hk.sub Q.one).abs).div (hk.add Q.one)
  · field_simp
  · field_simp
  · field_simp

theorem c23_true : c23 := by
  intro ρ a b r w hρ h hr hw
  obtain ⟨ha, hb, hS, hP2, hP, hk, hne⟩ := bin_facts hρ h
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨e, f, he, hf, rfl, hlt, hg, Ee, Ef, Eef⟩ := breadth hρ ha hb hne hk hr0 hw
  have hS0 : 0 < (a ^ 2 + b ^ 2) / ρ ^ 2 := by positivity
  have hP0 : 0 < a * b / ρ ^ 2 := by positivity
  have hκ0 : 0 < r / ρ := by positivity
  generalize (a ^ 2 + b ^ 2) / ρ ^ 2 = S at *
  generalize a * b / ρ ^ 2 = P at *
  generalize r / ρ = κ at *
  refine ⟨e, f, ⟨⟨(rl_iff hρ).2 ⟨he, by rw [Ee]; exact (hS.div hκ).pow 2⟩,
    (rl_iff hρ).2 ⟨hf, by rw [Ef, div_pow, mul_pow]; exact ((Q.two.pow 2).mul hP2).div (hκ.pow 2)⟩, ?_⟩,
    hlt, hg, (comm_iff hρ).2 ⟨he, by rw [Ee]; exact hS.div hκ⟩⟩, rfl⟩
  intro h
  obtain ⟨-, hq⟩ := (comm_iff hf).1 h
  rw [Eef] at hq
  apply hP
  have e1 : P = S / (2 * (S / (2 * P))) := by field_simp
  rw [e1]; exact hS.div (Q.two.mul hq)

theorem c24_true : c24 := by
  intro ρ a b r w hρ h hr hw
  obtain ⟨ha, hb, hS2, hSn, hP, hk, hne⟩ := fbm_facts hρ h
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨e, f, he, hf, rfl, hlt, hg, Ee, Ef, Eef⟩ := breadth hρ ha hb hne hk hr0 hw
  have hS0 : 0 < (a ^ 2 + b ^ 2) / ρ ^ 2 := by positivity
  have hP0 : 0 < a * b / ρ ^ 2 := by positivity
  have hκ0 : 0 < r / ρ := by positivity
  generalize (a ^ 2 + b ^ 2) / ρ ^ 2 = S at *
  generalize a * b / ρ ^ 2 = P at *
  generalize r / ρ = κ at *
  refine ⟨e, f, ⟨⟨(rl_iff hρ).2 ⟨he, by rw [Ee, div_pow]; exact hS2.div (hκ.pow 2)⟩,
    (rl_iff hρ).2 ⟨hf, by rw [Ef]; exact ((Q.two.mul hP).div hκ).pow 2⟩, ?_⟩,
    hlt, hg, (comm_iff hρ).2 ⟨hf, by rw [Ef]; exact (Q.two.mul hP).div hκ⟩⟩, rfl⟩
  intro h
  obtain ⟨-, hq⟩ := (comm_iff hf).1 h
  rw [Eef] at hq
  apply hSn
  have e1 : S = S / (2 * P) * (2 * P) := by field_simp
  rw [e1]; exact hq.mul (Q.two.mul hP)

theorem c25_true : c25 := by
  intro ρ a b r w hρ h hr hw
  obtain ⟨ha, hb, hS2, hSn, hP2, hPn, hSPn, hk, hne⟩ := sbm_facts hρ h
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨e, f, he, hf, rfl, hlt, hg, Ee, Ef, Eef⟩ := breadth hρ ha hb hne hk hr0 hw
  have hS0 : 0 < (a ^ 2 + b ^ 2) / ρ ^ 2 := by positivity
  have hP0 : 0 < a * b / ρ ^ 2 := by positivity
  have hκ0 : 0 < r / ρ := by positivity
  generalize (a ^ 2 + b ^ 2) / ρ ^ 2 = S at *
  generalize a * b / ρ ^ 2 = P at *
  generalize r / ρ = κ at *
  refine ⟨e, f, ⟨⟨(rl_iff hρ).2 ⟨he, by rw [Ee, div_pow]; exact hS2.div (hκ.pow 2)⟩,
    (rl_iff hρ).2 ⟨hf, by rw [Ef, div_pow, mul_pow]; exact ((Q.two.pow 2).mul hP2).div (hκ.pow 2)⟩, ?_⟩,
    hlt, hg, ?_, ?_⟩, rfl⟩
  · intro h
    obtain ⟨-, hq⟩ := (comm_iff hf).1 h
    rw [Eef] at hq
    apply hSPn
    have e1 : S * P = S / (2 * P) * 2 * P ^ 2 := by field_simp
    rw [e1]; exact (hq.mul Q.two).mul hP2
  · intro h
    obtain ⟨-, hq⟩ := (comm_iff hρ).1 h
    rw [Ee] at hq
    apply hSn
    have e1 : S = S / κ * κ := by field_simp
    rw [e1]; exact hq.mul hκ
  · intro h
    obtain ⟨-, hq⟩ := (comm_iff hρ).1 h
    rw [Ef] at hq
    apply hPn
    have e1 : P = 2 * P / κ * κ / 2 := by field_simp
    rw [e1]; exact (hq.mul hκ).div Q.two


/-! ## Proofs: X.48 - X.53 (constructions) -/

open OldestOpen.Euclid.BookI.Prop43to46Aux in
private lemma cgrid {S : Set Pt} {O E W : Pt} (hO : Constructible S O) (hE : Constructible S E)
    (hW : Constructible S W) (k m : ℕ) :
    Constructible S (O + (k : ℝ) • (E - O) + (m : ℝ) • (W - O)) := by
  induction m with
  | zero =>
    induction k with
    | zero => simpa using hO
    | succ k ih =>
      have ih' : Constructible S (O + (k : ℝ) • (E - O)) := by simpa using ih
      have := C_trans hO hE ih'
      convert this using 1; push_cast; module
  | succ m ih =>
    have := C_trans hO hW ih
    convert this using 1; push_cast; module

private lemma clen {S : Set Pt} {O E W : Pt} (hOE : O ≠ E) (hO : Constructible S O) (hE : Constructible S E)
    (hW : Constructible S W) (hperp : inner ℝ (E - O) (W - O) = 0) (hn : ‖W - O‖ = ‖E - O‖) (k m : ℕ) :
    Constructible S (O + √((k : ℝ) ^ 2 + (m : ℝ) ^ 2) • (E - O)) := by
  refine Constructible.lineCircle hO hE hO (cgrid hO hE hW k m) hOE ?_ ?_
  · rw [show O + √((k : ℝ) ^ 2 + (m : ℝ) ^ 2) • (E - O) =
        AffineMap.lineMap O E (√((k : ℝ) ^ 2 + (m : ℝ) ^ 2)) by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [dist_eq_norm, dist_eq_norm,
      show O + √((k : ℝ) ^ 2 + (m : ℝ) ^ 2) • (E - O) - O = √((k : ℝ) ^ 2 + (m : ℝ) ^ 2) • (E - O) by abel,
      show O + (k : ℝ) • (E - O) + (m : ℝ) • (W - O) - O = (k : ℝ) • (E - O) + (m : ℝ) • (W - O) by abel]
    have h1 : ‖(k : ℝ) • (E - O) + (m : ℝ) • (W - O)‖ ^ 2 = ((k : ℝ) ^ 2 + (m : ℝ) ^ 2) * ‖E - O‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hperp, hn,
        Real.norm_natCast, Real.norm_natCast]
      ring
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (norm_nonneg (_ + _)), h1,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

private lemma build (O E : Pt) (hOE : O ≠ E) (k1 m1 k2 m2 : ℕ) (h1 : 0 < k1 ^ 2 + m1 ^ 2)
    (h2 : 0 < k2 ^ 2 + m2 ^ 2) :
    ∃ A C B : Pt, Constructible {O, E} A ∧ Constructible {O, E} C ∧ Constructible {O, E} B ∧
      Sbtw ℝ A C B ∧ dist A C = √(((k1 ^ 2 + m1 ^ 2 : ℕ)) : ℝ) * dist O E ∧
      dist C B = √(((k2 ^ 2 + m2 ^ 2 : ℕ)) : ℝ) * dist O E := by
  obtain ⟨D, -, hD, -, hOD, -, -, hang, -, -, -⟩ := OldestOpen.Euclid.BookI.Prop46_true O E hOE
  have hO : Constructible {O, E} O := .base (by simp)
  have hE : Constructible {O, E} E := .base (by simp)
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at hang
  have hn : ‖D - O‖ = ‖E - O‖ := by rw [← dist_eq_norm, ← dist_eq_norm, dist_comm D O, hOD, dist_comm]
  have c1 : ((k1 ^ 2 + m1 ^ 2 : ℕ) : ℝ) = (k1 : ℝ) ^ 2 + (m1 : ℝ) ^ 2 := by push_cast; ring
  have c2 : ((k2 ^ 2 + m2 ^ 2 : ℕ) : ℝ) = (k2 : ℝ) ^ 2 + (m2 : ℝ) ^ 2 := by push_cast; ring
  have hs1 : 0 < √((k1 : ℝ) ^ 2 + (m1 : ℝ) ^ 2) := Real.sqrt_pos.2 (by rw [← c1]; exact_mod_cast h1)
  have hs2 : 0 < √((k2 : ℝ) ^ 2 + (m2 : ℝ) ^ 2) := Real.sqrt_pos.2 (by rw [← c2]; exact_mod_cast h2)
  have hC := clen hOE hO hE hD hang hn k1 m1
  have hX := clen hOE hO hE hD hang hn k2 m2
  have hB := OldestOpen.Euclid.BookI.Prop43to46Aux.C_trans hO hX hC
  rw [c1, c2]
  generalize √((k1 : ℝ) ^ 2 + (m1 : ℝ) ^ 2) = s1 at *
  generalize √((k2 : ℝ) ^ 2 + (m2 : ℝ) ^ 2) = s2 at *
  have he : E - O ≠ 0 := sub_ne_zero.2 hOE.symm
  refine ⟨O, _, _, hO, hC, hB, ⟨⟨s1 / (s1 + s2), ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩, ?_⟩,
    ?_, ?_⟩, ?_, ?_⟩
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      show O + s1 • (E - O) + (O + s2 • (E - O) - O) - O = (s1 + s2) • (E - O) by module, smul_smul,
      div_mul_cancel₀ _ (by positivity : s1 + s2 ≠ 0)]
    abel
  · intro h
    have : s1 • (E - O) = 0 := by simpa using h
    rcases smul_eq_zero.1 this with h' | h'
    · linarith
    · exact he h'
  · intro h
    have : s2 • (E - O) = 0 := by
      have h' := congrArg (fun X => X - (O + s1 • (E - O))) h
      simp only [sub_self] at h'
      rw [h']; abel
    rcases smul_eq_zero.1 this with h' | h'
    · linarith
    · exact he h'
  · rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs1.le]
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs2.le, dist_comm, dist_eq_norm]

private lemma not_sq (n b : ℕ) (hb : n < b * b) (h : ∀ r < b, r * r ≠ n) : ¬ IsSquare n := by
  rintro ⟨r, hr⟩
  by_cases hrb : r < b
  · exact h r hrb hr.symm
  · have : b * b ≤ r * r := Nat.mul_le_mul (not_lt.1 hrb) (not_lt.1 hrb)
    omega

private lemma Qsqrt_iff {m n : ℕ} (hn : 0 < n) : Q (√(m : ℝ) / √(n : ℝ)) ↔ IsSquare (m * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have key : √(m : ℝ) / √(n : ℝ) * n = √(((m * n : ℕ)) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), div_mul_eq_mul_div, div_eq_iff hs0.ne', mul_assoc,
      Real.mul_self_sqrt hn'.le]
  constructor
  · intro h
    by_contra hns
    obtain ⟨q, hq⟩ := h.mul (Q.nat n)
    rw [key] at hq
    exact (irrational_sqrt_natCast_iff.2 hns) ⟨q, hq.symm⟩
  · rintro ⟨t, ht⟩
    have : √(m : ℝ) / √(n : ℝ) = (t : ℝ) / n := by
      rw [eq_div_iff hn'.ne', key, ht]; push_cast; exact Real.sqrt_mul_self (Nat.cast_nonneg _)
    rw [this]; exact (Q.nat t).div (Q.nat n)

private lemma comm_sqrt {ρ : ℝ} (hρ : 0 < ρ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Comm (√(m : ℝ) * ρ) (√(n : ℝ) * ρ) ↔ IsSquare (m * n) := by
  have hm' : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hn' : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [comm_iff (by positivity), mul_div_mul_right _ _ hρ.ne', Qsqrt_iff hn]
  exact ⟨fun h => h.2, fun h => ⟨by positivity, h⟩⟩

private lemma comm_sqrt_one {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 0 < m) :
    Comm (√(m : ℝ) * ρ) ρ ↔ IsSquare m := by
  have := comm_sqrt hρ hm one_pos
  simpa using this

private lemma kind_base {ρ : ℝ} (hρ : 0 < ρ) (m1 m2 m3 : ℕ) (h2 : 0 < m2) (h3 : 0 < m3) (hsum : m1 = m2 + m3)
    (hab : ¬ IsSquare (m1 * m2)) :
    BinTerms ρ (√(m1 : ℝ) * ρ) (√(m2 : ℝ) * ρ) ∧ √(m2 : ℝ) * ρ < √(m1 : ℝ) * ρ ∧ 0 < √(m3 : ℝ) * ρ ∧
      (√(m1 : ℝ) * ρ) ^ 2 = (√(m2 : ℝ) * ρ) ^ 2 + (√(m3 : ℝ) * ρ) ^ 2 := by
  have h1 : 0 < m1 := by omega
  have rl : ∀ m : ℕ, 0 < m → RatLine ρ (√(m : ℝ) * ρ) := fun m hm =>
    (rl_iff hρ).2 ⟨mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hm)) hρ, by
      rw [mul_div_assoc, div_self hρ.ne', mul_one, Real.sq_sqrt (Nat.cast_nonneg _)]; exact Q.nat m⟩
  refine ⟨⟨rl m1 h1, rl m2 h2, fun h => hab ((comm_sqrt hρ h1 h2).1 h)⟩,
    mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast (by omega : m2 < m1))) hρ,
    mul_pos (Real.sqrt_pos.2 (by exact_mod_cast h3)) hρ, ?_⟩
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), hsum]
  push_cast; ring

theorem c09_true : c09 := by
  intro O E hOE
  have hρ : 0 < dist O E := dist_pos.2 hOE
  obtain ⟨A, C, B, hA, hC, hB, hs, h1, h2⟩ := build O E hOE 3 0 2 1 (by norm_num) (by norm_num)
  refine ⟨A, C, B, hA, hC, hB, hs, ?_⟩
  rw [h1, h2]
  obtain ⟨hbt, hlt, hg, hsq⟩ := kind_base hρ (3 ^ 2 + 0 ^ 2) (2 ^ 2 + 1 ^ 2) 4 (by norm_num) (by norm_num)
    (by norm_num) (not_sq _ 7 (by norm_num) (by decide))
  exact ⟨hbt, hlt, ⟨_, hg, hsq, (comm_sqrt hρ (by norm_num) (by norm_num)).2 ⟨6, by norm_num⟩⟩,
    (comm_sqrt_one hρ (by norm_num)).2 ⟨3, by norm_num⟩⟩

theorem c10_true : c10 := by
  intro O E hOE
  have hρ : 0 < dist O E := dist_pos.2 hOE
  obtain ⟨A, C, B, hA, hC, hB, hs, h1, h2⟩ := build O E hOE 3 3 4 0 (by norm_num) (by norm_num)
  refine ⟨A, C, B, hA, hC, hB, hs, ?_⟩
  rw [h1, h2]
  obtain ⟨hbt, hlt, hg, hsq⟩ := kind_base hρ (3 ^ 2 + 3 ^ 2) (4 ^ 2 + 0 ^ 2) 2 (by norm_num) (by norm_num)
    (by norm_num) (not_sq _ 17 (by norm_num) (by decide))
  exact ⟨hbt, hlt, ⟨_, hg, hsq, (comm_sqrt hρ (by norm_num) (by norm_num)).2 ⟨6, by norm_num⟩⟩,
    (comm_sqrt_one hρ (by norm_num)).2 ⟨4, by norm_num⟩⟩

theorem c11_true : c11 := by
  intro O E hOE
  have hρ : 0 < dist O E := dist_pos.2 hOE
  obtain ⟨A, C, B, hA, hC, hB, hs, h1, h2⟩ := build O E hOE 3 3 3 1 (by norm_num) (by norm_num)
  refine ⟨A, C, B, hA, hC, hB, hs, ?_⟩
  rw [h1, h2]
  obtain ⟨hbt, hlt, hg, hsq⟩ := kind_base hρ (3 ^ 2 + 3 ^ 2) (3 ^ 2 + 1 ^ 2) 8 (by norm_num) (by norm_num)
    (by norm_num) (not_sq _ 14 (by norm_num) (by decide))
  exact ⟨hbt, hlt, ⟨_, hg, hsq, (comm_sqrt hρ (by norm_num) (by norm_num)).2 ⟨12, by norm_num⟩⟩,
    fun h => not_sq _ 5 (by norm_num) (by decide) ((comm_sqrt_one hρ (by norm_num)).1 h),
    fun h => not_sq _ 4 (by norm_num) (by decide) ((comm_sqrt_one hρ (by norm_num)).1 h)⟩

theorem c12_true : c12 := by
  intro O E hOE
  have hρ : 0 < dist O E := dist_pos.2 hOE
  obtain ⟨A, C, B, hA, hC, hB, hs, h1, h2⟩ := build O E hOE 2 0 1 1 (by norm_num) (by norm_num)
  refine ⟨A, C, B, hA, hC, hB, hs, ?_⟩
  rw [h1, h2]
  obtain ⟨hbt, hlt, hg, hsq⟩ := kind_base hρ (2 ^ 2 + 0 ^ 2) (1 ^ 2 + 1 ^ 2) 2 (by norm_num) (by norm_num)
    (by norm_num) (not_sq _ 3 (by norm_num) (by decide))
  exact ⟨hbt, hlt, ⟨_, hg, hsq,
    fun h => not_sq _ 3 (by norm_num) (by decide) ((comm_sqrt hρ (by norm_num) (by norm_num)).1 h)⟩,
    (comm_sqrt_one hρ (by norm_num)).2 ⟨2, by norm_num⟩⟩

theorem c13_true : c13 := by
  intro O E hOE
  have hρ : 0 < dist O E := dist_pos.2 hOE
  obtain ⟨A, C, B, hA, hC, hB, hs, h1, h2⟩ := build O E hOE 1 1 1 0 (by norm_num) (by norm_num)
  refine ⟨A, C, B, hA, hC, hB, hs, ?_⟩
  rw [h1, h2]
  obtain ⟨hbt, hlt, hg, hsq⟩ := kind_base hρ (1 ^ 2 + 1 ^ 2) (1 ^ 2 + 0 ^ 2) 1 (by norm_num) (by norm_num)
    (by norm_num) (not_sq _ 2 (by norm_num) (by decide))
  exact ⟨hbt, hlt, ⟨_, hg, hsq,
    fun h => not_sq _ 2 (by norm_num) (by decide) ((comm_sqrt hρ (by norm_num) (by norm_num)).1 h)⟩,
    (comm_sqrt_one hρ (by norm_num)).2 ⟨1, by norm_num⟩⟩

theorem c14_true : c14 := by
  intro O E hOE
  have hρ : 0 < dist O E := dist_pos.2 hOE
  obtain ⟨A, C, B, hA, hC, hB, hs, h1, h2⟩ := build O E hOE 2 1 1 1 (by norm_num) (by norm_num)
  refine ⟨A, C, B, hA, hC, hB, hs, ?_⟩
  rw [h1, h2]
  obtain ⟨hbt, hlt, hg, hsq⟩ := kind_base hρ (2 ^ 2 + 1 ^ 2) (1 ^ 2 + 1 ^ 2) 3 (by norm_num) (by norm_num)
    (by norm_num) (not_sq _ 4 (by norm_num) (by decide))
  exact ⟨hbt, hlt, ⟨_, hg, hsq,
    fun h => not_sq _ 4 (by norm_num) (by decide) ((comm_sqrt hρ (by norm_num) (by norm_num)).1 h)⟩,
    fun h => not_sq _ 3 (by norm_num) (by decide) ((comm_sqrt_one hρ (by norm_num)).1 h),
    fun h => not_sq _ 2 (by norm_num) (by decide) ((comm_sqrt_one hρ (by norm_num)).1 h)⟩

/-! ## Proof: the lemma to X.53 -/

open OldestOpen.Euclid.BookI.Prop47to48Aux in
theorem c15_true : c15 := by
  intro B u v D F A E G C Θ K p q hp hq hu hv huv hD hF hA hE hG hC hΘ hK
  subst hD hF hA hE hG hC hΘ hK
  have hi : ∀ a b c d : ℝ, inner ℝ (a • u + b • v) (c • u + d • v) = a * c + b * d := by
    intro a b c d
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hv, huv, real_inner_comm u v]
    ring
  have hdist : ∀ (X Y : Pt) (a b s : ℝ), 0 ≤ s → X - Y = a • u + b • v → a ^ 2 + b ^ 2 = s ^ 2 →
      dist X Y = s := by
    intro X Y a b s hs h hab
    rw [dist_eq_norm, h, norm_eq_sqrt_real_inner, hi, ← sq, ← sq, hab, Real.sqrt_sq hs]
  have hang : ∀ (X Y Z : Pt) (a b c d : ℝ), X - Y = a • u + b • v → Z - Y = c • u + d • v →
      a * c + b * d = 0 → ∠ X Y Z = π / 2 := by
    intro X Y Z a b c d h1 h2 h3
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, vsub_eq_sub,
      vsub_eq_sub, h1, h2, hi, h3]
  have hpq : 0 < p + q := by positivity
  -- the completed parallelogram AC is a square of side p + q
  have d1 := hdist (B - p • u + p • v) (B + q • u + p • v) (-(p + q)) 0 (p + q) hpq.le (by module) (by ring)
  have d2 := hdist (B + q • u + p • v) (B + q • u - q • v) 0 (p + q) (p + q) hpq.le (by module) (by ring)
  have d3 := hdist (B + q • u - q • v) (B - p • u - q • v) (p + q) 0 (p + q) hpq.le (by module) (by ring)
  have d4 := hdist (B - p • u - q • v) (B - p • u + p • v) 0 (-(p + q)) (p + q) hpq.le (by module) (by ring)
  have a1 := hang (B - p • u - q • v) (B - p • u + p • v) (B + q • u + p • v) 0 (-(p + q)) (p + q) 0
    (by module) (by module) (by ring)
  have a2 := hang (B - p • u + p • v) (B + q • u + p • v) (B + q • u - q • v) (-(p + q)) 0 0 (-(p + q))
    (by module) (by module) (by ring)
  have a3 := hang (B + q • u + p • v) (B + q • u - q • v) (B - p • u - q • v) 0 (p + q) (-(p + q)) 0
    (by module) (by module) (by ring)
  have a4 := hang (B + q • u - q • v) (B - p • u - q • v) (B - p • u + p • v) (p + q) 0 0 (p + q)
    (by module) (by module) (by ring)
  refine ⟨⟨⟨p / (p + q), ⟨by positivity, (div_le_one hpq).2 (by linarith)⟩, ?_⟩, ?_, ?_⟩,
    ⟨by rw [d1, d2], by rw [d2, d3], by rw [d3, d4], a1, a2, a3, a4⟩, ?_, ?_⟩
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      show B - q • v - (B + p • v) = (-(p + q)) • v by module, smul_smul,
      show p / (p + q) * -(p + q) = -p by field_simp]
    module
  · intro h
    have := hdist (B + p • v) B 0 p p hp.le (by module) (by ring)
    rw [← h, dist_self] at this; linarith
  · intro h
    have := hdist B (B - q • v) 0 q q hq.le (by module) (by ring)
    rw [← h, dist_self] at this; linarith
  · -- square AB = {B, D, A, F}, rectangle DG = {D, B, G, K}, square BC = {B, E, C, G}
    have sAB := area_rectangle
      ((hdist B (B - p • u) p 0 p hp.le (by module) (by ring)).trans
        (hdist (B - p • u + p • v) (B + p • v) (-p) 0 p hp.le (by module) (by ring)).symm)
      (hang (B + p • v) B (B - p • u) 0 p (-p) 0 (by module) (by module) (by ring))
      (hang B (B - p • u) (B - p • u + p • v) p 0 0 p (by module) (by module) (by ring))
    have sDG := area_rectangle
      ((hdist (B - p • u) B (-p) 0 p hp.le (by module) (by ring)).trans
        (hdist (B - q • v) (B - p • u - q • v) p 0 p hp.le (by module) (by ring)).symm)
      (hang (B - p • u - q • v) (B - p • u) B 0 (-q) p 0 (by module) (by module) (by ring))
      (hang (B - p • u) B (B - q • v) (-p) 0 0 (-q) (by module) (by module) (by ring))
    have sBC := area_rectangle
      ((hdist B (B + q • u) (-q) 0 q hq.le (by module) (by ring)).trans
        (hdist (B + q • u - q • v) (B - q • v) q 0 q hq.le (by module) (by ring)).symm)
      (hang (B - q • v) B (B + q • u) 0 (-q) q 0 (by module) (by module) (by ring))
      (hang B (B + q • u) (B + q • u - q • v) (-q) 0 0 (-q) (by module) (by module) (by ring))
    rw [sAB, sDG, sBC, hdist B (B - p • u) p 0 p hp.le (by module) (by ring),
      hdist B (B + p • v) 0 (-p) p hp.le (by module) (by ring),
      hdist (B - p • u) B (-p) 0 p hp.le (by module) (by ring),
      hdist (B - p • u) (B - p • u - q • v) 0 q q hq.le (by module) (by ring),
      hdist B (B + q • u) (-q) 0 q hq.le (by module) (by ring),
      hdist B (B - q • v) 0 q q hq.le (by module) (by ring)]
    field_simp
  · -- square AC = {A, Θ, C, K}, rectangle DC = {D, E, C, K}
    have sAC := area_rectangle (d1.trans d3.symm) a1 a2
    have sDC := area_rectangle
      ((hdist (B - p • u) (B + q • u) (-(p + q)) 0 (p + q) hpq.le (by module) (by ring)).trans d3.symm)
      (hang (B - p • u - q • v) (B - p • u) (B + q • u) 0 (-q) (p + q) 0 (by module) (by module) (by ring))
      (hang (B - p • u) (B + q • u) (B + q • u - q • v) (-(p + q)) 0 0 (-q) (by module) (by module) (by ring))
    have sBC := area_rectangle
      ((hdist B (B + q • u) (-q) 0 q hq.le (by module) (by ring)).trans
        (hdist (B + q • u - q • v) (B - q • v) q 0 q hq.le (by module) (by ring)).symm)
      (hang (B - q • v) B (B + q • u) 0 (-q) q 0 (by module) (by module) (by ring))
      (hang B (B + q • u) (B + q • u - q • v) (-q) 0 0 (-q) (by module) (by module) (by ring))
    rw [sAC, sDC, sBC, d1, hdist (B - p • u + p • v) (B - p • u - q • v) 0 (p + q) (p + q) hpq.le (by module) (by ring),
      hdist (B - p • u) (B + q • u) (-(p + q)) 0 (p + q) hpq.le (by module) (by ring),
      hdist (B - p • u) (B - p • u - q • v) 0 q q hq.le (by module) (by ring),
      hdist B (B + q • u) (-q) 0 q hq.le (by module) (by ring),
      hdist B (B - q • v) 0 q q hq.le (by module) (by ring)]
    field_simp

end OldestOpen.Listed.r2u10
