import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u48, independent statements (Euclid *Catoptrica*, Cleonides, Hiranyakesin Sulbasutra)

Conventions not fixed by the rules:

* Catoptrica. Euclid's figures lie in a plane through the eye and (for spherical mirrors) the
  centre, so mirrors are lines and circles in `Pt`. A visual ray from the eye `E` meets the mirror
  at `M` and is reflected to `X` when it makes equal angles with the normal at `M` and `E`, `X` are
  not strictly on the same side of the normal (`Reflects`). The image of `X` lies where the visual
  ray `EM` meets the perpendicular from `X` to the mirror (the cathetus; for a sphere the line from
  the centre), as the text's postulate says (gr45 l. 1722-1724). The concave mirror of Props. 26
  is the open semicircle on one side of the drawn diameter. "Right appears left" for a plane mirror
  is stated as: the image is the mirror reflection of the object; for the convex mirror the
  left/right clause has no fixed mathematical content and only the distance clause is stated.
* Cleonides. Pitches are in twelfths of a tone. Tetrachords (low to high): enharmonic 3,3,24;
  chromatic (tonic) 6,6,18; diatonic (syntonic) 6,12,12. The Greater Perfect System has notes
  0 proslambanomenos, 1 hypate hypaton, 2 parhypate hypaton, 3 lichanos hypaton, 4 hypate meson,
  5 parhypate meson, 6 lichanos meson, 7 mese, 8 paramese, 9 trite diezeugmenon,
  10 paranete diezeugmenon, 11 nete diezeugmenon, 12 trite hyperbolaion, 13 paranete hyperbolaion,
  14 nete hyperbolaion; the 18-note system adds 15 trite, 16 paranete, 17 nete synemmenon.
  A species of an interval is the sequence of steps between consecutive notes it spans.
  Composite / incomposite (c15) is read inside a tetrachord (the disjunctive tone is not counted).
  Barypycni, mesopycni, oxypycni are the notes Cleonides lists in sec. 4 (gr45 l. 323-345).
* Sulbasutra. A square or rectangle is given by its four vertices in order; its region is their
  convex hull. "The area a cord produces" is the area of a square on it (`SqOf`). A karani (a side
  producing a multiple of an area) is a length whose square has that multiple. The mark of 1.4 is
  read as a sixth of the last third (5/12 of the length, as the Pythagorean data require).
  In 2.8 and 2.39 the cord is stretched by the same mark (15, resp. 2.5) and the stake is fixed at
  the 12 (resp. 2, 1.5) mark on that piece.
-/

namespace OldestOpen.Listed.r3u48.Blind

open OldestOpen.Euclid EuclideanGeometry Real

/-! ## Catoptrica -/

/-- A visual ray from `E` to the mirror point `M` is reflected to `X`, the normal at `M` passing
through `N`: equal angles with the normal, and `E`, `X` not strictly on one side of the normal. -/
def Reflects (E M X N : Pt) : Prop :=
  E ≠ M ∧ X ≠ M ∧ ∠ E M N = ∠ X M N ∧ ¬ (line[ℝ, M, N]).SSameSide E X

/-- Plane mirror on the line `PQ`: `I` is where `E` sees the image of `X`. -/
def PlaneImage (P Q E X I : Pt) : Prop :=
  ∃ M N : Pt, M ∈ line[ℝ, P, Q] ∧ N ≠ M ∧ inner ℝ (N - M) (Q - P) = 0 ∧
    (line[ℝ, P, Q]).SSameSide N E ∧ Reflects E M X N ∧ inner ℝ (M - E) (Q - P) ≠ 0 ∧
    I ∈ line[ℝ, E, M] ∧ inner ℝ (I - X) (Q - P) = 0

/-- Prop. 19: in plane mirrors right appears left (the image is the reflection of the object), the
image is equal to the object, and its distance from the mirror equals the object's. -/
def c01 : Prop :=
  ∀ P Q E X₁ X₂ I₁ I₂ : Pt, P ≠ Q →
    (line[ℝ, P, Q]).SSameSide E X₁ → (line[ℝ, P, Q]).SSameSide E X₂ →
    PlaneImage P Q E X₁ I₁ → PlaneImage P Q E X₂ I₂ →
    (dist I₁ P = dist X₁ P ∧ dist I₁ Q = dist X₁ Q ∧ I₁ ≠ X₁) ∧
    (dist I₂ P = dist X₂ P ∧ dist I₂ Q = dist X₂ Q ∧ I₂ ≠ X₂) ∧
    dist I₁ I₂ = dist X₁ X₂ ∧
    Metric.infDist I₁ (line[ℝ, P, Q] : Set Pt) = Metric.infDist X₁ (line[ℝ, P, Q] : Set Pt)

/-- Convex spherical mirror (centre `O`, radius `r`): `I` is where `E` sees the image of `X`. -/
def ConvexImage (O : Pt) (r : ℝ) (E X I : Pt) : Prop :=
  ∃ M : Pt, dist M O = r ∧ π / 2 < ∠ E M O ∧ π / 2 < ∠ X M O ∧ Reflects E M X O ∧
    E ≠ M ∧ X ≠ O ∧ line[ℝ, E, M] ≠ line[ℝ, O, X] ∧ I ∈ line[ℝ, E, M] ∧ I ∈ line[ℝ, O, X]

/-- Prop. 20 (distance clause): in convex mirrors the image is nearer the mirror than the object. -/
def c02 : Prop :=
  ∀ (O : Pt) (r : ℝ) (E X I : Pt), 0 < r → r < dist E O → r < dist X O →
    ConvexImage O r E X I → |dist I O - r| < dist X O - r

/-- Prop. 24: concave mirror, eye at the centre: every reflected visual ray returns to the eye. -/
def c06 : Prop :=
  ∀ (O : Pt) (r : ℝ) (M X : Pt), 0 < r → dist M O = r → Reflects O M X O → ∠ X M O = 0

/-- Prop. 26: concave semicircular mirror on the side of `C` of the diameter `AB`, `OC` the
perpendicular radius; with the eye inside on one side of `OC`, nothing on that side lying on the
diameter or beyond it is seen. -/
def c08 : Prop :=
  ∀ (O A B C E X : Pt) (r : ℝ), 0 < r → dist A O = r → O = midpoint ℝ A B → dist C O = r →
    ∠ A O C = π / 2 → dist E O < r → ¬ (line[ℝ, A, B]).SOppSide E C →
    ¬ E ∈ line[ℝ, O, C] → (line[ℝ, O, C]).SSameSide X E → ¬ (line[ℝ, A, B]).SSameSide X C →
    ¬ ∃ M : Pt, dist M O = r ∧ (line[ℝ, A, B]).SSameSide M C ∧ Reflects E M X O

/-! ## Cleonides -/

inductive Genus | enh | chr | dia
  deriving DecidableEq

/-- Steps of a tetrachord, low to high, in twelfths of a tone. -/
def tetra : Genus → List ℕ
  | .enh => [3, 3, 24]
  | .chr => [6, 6, 18]
  | .dia => [6, 12, 12]

/-- The 14 steps of the Greater Perfect System. -/
def steps (g : Genus) : List ℕ := [12] ++ tetra g ++ tetra g ++ [12] ++ tetra g ++ tetra g

/-- Pitches of the 18 notes (indices as in the header). -/
def pitches (g : Genus) : List ℕ :=
  (steps g).scanl (· + ·) 0 ++ ((tetra g).scanl (· + ·) 72).tail

/-- Steps of the span of `n` steps from note `i`. -/
def window (g : Genus) (i n : ℕ) : List ℕ := ((steps g).drop i).take n

/-- The species of an interval of `n` steps and total size `tot`. -/
def species (g : Genus) (n tot : ℕ) : Finset (List ℕ) :=
  ((Finset.range 15).filter (fun i => i + n ≤ 14 ∧ (window g i n).sum = tot)).image
    (fun i => window g i n)

def bary : Finset ℕ := {1, 4, 7, 8, 11}
def meso : Finset ℕ := {2, 5, 9, 12}
def oxy : Finset ℕ := {3, 6, 10, 13}

/-- Sec. 4: eight notes are fixed in every genus; all the others move. -/
def c14 : Prop :=
  ∀ i < 18, ((pitches .enh)[i]! = (pitches .chr)[i]! ∧ (pitches .chr)[i]! = (pitches .dia)[i]!)
    ↔ i ∈ ({0, 1, 4, 7, 17, 8, 11, 14} : Finset ℕ)

def incomp (g : Genus) (s : ℕ) : Prop := s ∈ tetra g
def comp (g : Genus) (s : ℕ) : Prop :=
  s ∈ [(tetra g)[0]! + (tetra g)[1]!, (tetra g)[1]! + (tetra g)[2]!, (tetra g).sum]

/-- Sec. 5: composite and incomposite intervals. -/
def c15 : Prop :=
  comp .enh 6 ∧ incomp .chr 6 ∧ incomp .dia 6 ∧ comp .chr 12 ∧ incomp .dia 12 ∧
  incomp .chr 18 ∧ comp .dia 18 ∧ incomp .enh 24 ∧ comp .chr 24 ∧ comp .dia 24 ∧
  (∀ g s, s < 6 → (incomp g s ∨ comp g s) → incomp g s ∧ ¬ comp g s) ∧
  (∀ g s, 24 < s → (incomp g s ∨ comp g s) → comp g s ∧ ¬ incomp g s)

/-- Sec. 9: rearranging the same parts gives a new figure exactly when some parts are unequal. -/
def c16 : Prop :=
  ∀ l : List ℕ, (∃ l' : List ℕ, List.Perm l' l ∧ l' ≠ l) ↔ ∃ a ∈ l, ∃ b ∈ l, a ≠ b

/-- The fourth has three species, bounded by barypycni, mesopycni, oxypycni. -/
def c17 : Prop :=
  ∀ g, species g 3 30 = {window g 1 3, window g 2 3, window g 3 3} ∧ (species g 3 30).card = 3 ∧
    (window g 1 3).sum = 30 ∧ (window g 2 3).sum = 30 ∧ (window g 3 3).sum = 30 ∧
    1 ∈ bary ∧ 4 ∈ bary ∧ 2 ∈ meso ∧ 5 ∈ meso ∧ 3 ∈ oxy ∧ 6 ∈ oxy

/-- Diatonic fourths: semitone lowest, highest, between the tones (same notes as before). -/
def c18 : Prop :=
  window .dia 1 3 = [6, 12, 12] ∧ window .dia 2 3 = [12, 12, 6] ∧ window .dia 3 3 = [12, 6, 12]

/-- The fifth has four species. -/
def c19 : Prop :=
  ∀ g, species g 4 42 = {window g 4 4, window g 5 4, window g 6 4, window g 7 4} ∧
    (species g 4 42).card = 4 ∧ window g 0 4 = window g 7 4 ∧
    4 ∈ bary ∧ 8 ∈ bary ∧ 5 ∈ meso ∧ 9 ∈ meso ∧ 6 ∈ oxy ∧ 10 ∈ oxy ∧ 7 ∈ bary ∧ 11 ∈ bary ∧
    (window g 4 4)[3]! = 12 ∧ (window g 5 4)[2]! = 12 ∧ (window g 6 4)[1]! = 12 ∧
    (window g 7 4)[0]! = 12

/-- Diatonic fifths as printed: semitone lowest, highest, second from top, lowest. -/
def c20 : Prop :=
  ∃ s₁ ∈ species .dia 4 42, ∃ s₂ ∈ species .dia 4 42, ∃ s₃ ∈ species .dia 4 42,
    ∃ s₄ ∈ species .dia 4 42,
    [s₁, s₂, s₃, s₄].Nodup ∧ s₁[0]! = 6 ∧ s₂[3]! = 6 ∧ s₃[2]! = 6 ∧ s₄[0]! = 6

/-- The octave has seven species (k-th from note k; the seventh also from proslambanomenos).
The text calls the seventh bounded by barypycni (mese to nete hyperbolaion), stated as written. -/
def c21 : Prop :=
  (∀ g, species g 7 72 = (Finset.Icc 1 7).image (fun k => window g k 7) ∧
    (species g 7 72).card = 7 ∧ window g 0 7 = window g 7 7) ∧
  (1 ∈ bary ∧ 8 ∈ bary ∧ 2 ∈ meso ∧ 9 ∈ meso ∧ 3 ∈ oxy ∧ 10 ∈ oxy ∧ 4 ∈ bary ∧ 11 ∈ bary ∧
    5 ∈ meso ∧ 12 ∈ meso ∧ 6 ∈ oxy ∧ 13 ∈ oxy ∧ 7 ∈ bary ∧ 14 ∈ bary) ∧
  (∀ g, g ≠ .dia → (∀ k ∈ Finset.Icc 1 6, (window g k 7)[7 - k]! = 12) ∧ (window g 7 7)[0]! = 12)

/-- Diatonic octave species by semitone positions (p-th from below, q-th from above). -/
def c22 : Prop :=
  ∀ k ∈ Finset.Icc 1 7,
    let pq : ℕ × ℕ := [(1, 4), (3, 1), (2, 2), (1, 3), (4, 1), (3, 2), (2, 3)][k - 1]!
    (window .dia k 7)[pq.1 - 1]! = 6 ∧ (window .dia k 7)[7 - pq.2]! = 6

/-! ## Sulbasutra -/

def IsRect (a b c d : Pt) : Prop :=
  a ≠ b ∧ b ≠ c ∧ ∠ d a b = π / 2 ∧ ∠ a b c = π / 2 ∧ ∠ b c d = π / 2 ∧ ∠ c d a = π / 2

def IsSq (a b c d : Pt) : Prop := IsRect a b c d ∧ dist a b = dist b c

def quad (a b c d : Pt) : Set Pt := convexHull ℝ {a, b, c, d}

/-- `Q` is the region of a square of side `s`. -/
def SqOf (s : ℝ) (Q : Set Pt) : Prop :=
  ∃ a b c d, IsSq a b c d ∧ dist a b = s ∧ Q = quad a b c d

/-- `Q` is the region of a rectangle with sides `s`, `t`. -/
def RectOf (s t : ℝ) (Q : Set Pt) : Prop :=
  ∃ a b c d, IsRect a b c d ∧ dist a b = s ∧ dist b c = t ∧ Q = quad a b c d

/-- 1.2-9: pieces 13/12 and 5/12 of the length give right angles at the ends of the line. -/
def c23 : Prop :=
  ∀ A B C D : Pt, A ≠ B →
    (dist B C = 5 / 12 * dist A B → dist A C = 13 / 12 * dist A B → ∠ A B C = π / 2) ∧
    (dist A D = 5 / 12 * dist A B → dist B D = 13 / 12 * dist A B → ∠ B A D = π / 2)

/-- 1.11: length plus its fourth is the diagonal, three fourths the transverse side. -/
def c24 : Prop :=
  ∀ A B C : Pt, A ≠ B → dist A C = 5 / 4 * dist A B → dist B C = 3 / 4 * dist A B →
    ∠ A B C = π / 2

/-- 1.13: the diagonal of an oblong produces what both sides produce. -/
def c25 : Prop :=
  ∀ a b c d : Pt, IsRect a b c d → dist b c < dist a b →
    ∀ Q Q₁ Q₂, SqOf (dist a c) Q → SqOf (dist a b) Q₁ → SqOf (dist b c) Q₂ →
      area Q = area Q₁ + area Q₂

/-- 1.15: the diagonal of a square produces twice its area. -/
def c26 : Prop :=
  ∀ a b c d : Pt, IsSq a b c d → ∀ Q, SqOf (dist a c) Q → area Q = 2 * area (quad a b c d)

/-- 1.20-22: a square of side the measure laid out on the east-west line (`W`, `E` the middles of
its west and east sides). -/
def c27 : Prop :=
  ∀ W E : Pt, W ≠ E → ∃ S₁ S₂ A₁ A₂ : Pt,
    Constructible ({W, E} : Set Pt) S₁ ∧ Constructible ({W, E} : Set Pt) S₂ ∧
    Constructible ({W, E} : Set Pt) A₁ ∧ Constructible ({W, E} : Set Pt) A₂ ∧
    IsSq S₁ S₂ A₂ A₁ ∧ midpoint ℝ S₁ S₂ = W ∧ midpoint ℝ A₁ A₂ = E

/-- 1.24: short side the measure, long side its double-maker: the diagonal is the triple-maker. -/
def c28 : Prop :=
  ∀ a b c d : Pt, IsRect a b c d → ∀ Q₀ Q₁ Q₂, SqOf (dist b c) Q₀ → SqOf (dist a b) Q₁ →
    area Q₁ = 2 * area Q₀ → SqOf (dist a c) Q₂ → area Q₂ = 3 * area Q₀

/-- 1.25: a ninth part (by side, a third) of the triple-maker is the third-maker. -/
def c29 : Prop :=
  ∀ (m t : ℝ) (Q₀ Q₃ Q : Set Pt), 0 < m → 0 < t → SqOf m Q₀ → SqOf t Q₃ →
    area Q₃ = 3 * area Q₀ → SqOf (t / 3) Q → area Q = area Q₃ / 9 ∧ area Q = area Q₀ / 3

/-- 1.26: two equal squares combine into the square on the diagonal. -/
def c30 : Prop :=
  ∀ a b c d : Pt, IsSq a b c d → ∀ Q₁ Q₂ Q, SqOf (dist a b) Q₁ → SqOf (dist a b) Q₂ →
    SqOf (dist a c) Q → area Q = area Q₁ + area Q₂

/-- 1.27-29: combining unequal squares. Larger square `pqrs`, smaller side `b`; the rectangle
`pqut` cut off with `b`; its diagonal `pu` produces both. -/
def c31 : Prop :=
  ∀ (p q r s t u : Pt) (b : ℝ), IsSq p q r s → 0 < b → b < dist p q →
    t ∈ segment ℝ p s → dist p t = b → u ∈ segment ℝ q r → dist q u = b →
    ∀ Qb Q, SqOf b Qb → SqOf (dist p u) Q → area Q = area (quad p q r s) + area Qb

/-- 1.30-31: removing a square: the side `pq` laid from `p` onto `tu` falls at `x`; `tx`
produces the difference. -/
def c32 : Prop :=
  ∀ (p q r s t u x : Pt) (b : ℝ), IsSq p q r s → 0 < b → b < dist p q →
    t ∈ segment ℝ p s → dist p t = b → u ∈ segment ℝ q r → dist q u = b →
    x ∈ segment ℝ t u → dist p x = dist p q →
    ∀ Qb Q, SqOf b Qb → SqOf (dist t x) Q → area Q = area (quad p q r s) - area Qb

/-- 1.32-35: with the four-maker and the transverse side producing one purusa, the cut part and
the transverse side together produce what the four-maker produces; the cut part three. -/
def c33 : Prop :=
  ∀ (p q r s t u x : Pt) (b : ℝ), IsSq p q r s → 0 < b → b < dist p q →
    t ∈ segment ℝ p s → dist p t = b → u ∈ segment ℝ q r → dist q u = b →
    x ∈ segment ℝ t u → dist p x = dist p q →
    ∀ Qb Q, SqOf b Qb → area (quad p q r s) = 4 * area Qb → SqOf (dist t x) Q →
      area Q + area Qb = area (quad p q r s) ∧ area Q = 3 * area Qb

/-- 1.36-38: a rectangle can be turned into a square of equal area. -/
def c34 : Prop :=
  ∀ a b c d : Pt, IsRect a b c d → ∃ e f g h : Pt,
    Constructible ({a, b, c, d} : Set Pt) e ∧ Constructible ({a, b, c, d} : Set Pt) f ∧
    Constructible ({a, b, c, d} : Set Pt) g ∧ Constructible ({a, b, c, d} : Set Pt) h ∧
    IsSq e f g h ∧ area (quad e f g h) = area (quad a b c d)

/-- 1.40-44: circling the square with half-side plus a third of the excess is not exact. -/
def c35 : Prop :=
  ∀ a b c d : Pt, IsSq a b c d →
    let O := midpoint ℝ a c
    let r := dist a b / 2 + (dist O a - dist a b / 2) / 3
    area (Metric.closedBall O r) ≠ area (quad a b c d)

/-- 1.45: the square with side 13/15 of the diameter is not exactly the circle. -/
def c36 : Prop :=
  ∀ (O : Pt) (d : ℝ) (Q : Set Pt), 0 < d → SqOf (13 / 15 * d) Q →
    area Q ≠ area (Metric.closedBall O (d / 2))

/-- 1.50: a cord of n measures makes n rows of n squares. -/
def c37 : Prop :=
  ∀ (n : ℕ) (u : ℝ) (Q Q₁ : Set Pt), 0 < n → 0 < u → SqOf (n * u) Q → SqOf u Q₁ →
    area Q = (n * n : ℕ) * area Q₁

/-- 1.54-55: the excess goes on the two sides and its square in the corner. -/
def c38 : Prop :=
  ∀ (a b : ℝ) (Q Qa R Qb : Set Pt), 0 < a → 0 < b → SqOf (a + b) Q → SqOf a Qa → RectOf a b R →
    SqOf b Qb → area Q = area Qa + 2 * area R + area Qb

/-- 2.7-8: the somic vedi (unit `p`): spine 36; pieces 15 and 39 give the sronis 15 from the west
end (west side 30); reversed, the stake at 12 on the 15-piece gives the amsas (east side 24). -/
def c39 : Prop :=
  ∀ (p : ℝ) (W E : Pt), 0 < p → dist W E = 36 * p →
    (∀ S, dist W S = 15 * p → dist E S = 39 * p → ∠ E W S = π / 2) ∧
    (∀ S A, dist E S = 15 * p → dist W S = 39 * p → A ∈ segment ℝ E S → dist E A = 12 * p →
      ∠ W E A = π / 2) ∧
    (∀ S₁ S₂, S₁ ≠ S₂ → dist W S₁ = 15 * p → dist E S₁ = 39 * p → dist W S₂ = 15 * p →
      dist E S₂ = 39 * p → dist S₁ S₂ = 30 * p) ∧
    (∀ S₁ S₂ A₁ A₂, S₁ ≠ S₂ → dist E S₁ = 15 * p → dist W S₁ = 39 * p → dist E S₂ = 15 * p →
      dist W S₂ = 39 * p → A₁ ∈ segment ℝ E S₁ → dist E A₁ = 12 * p →
      A₂ ∈ segment ℝ E S₂ → dist E A₂ = 12 * p → dist A₁ A₂ = 24 * p)

/-- The somic vedi with unit `p`: corners `S₁ S₂` (west), `A₁ A₂` (east). -/
def SomicVedi (p : ℝ) (S₁ S₂ A₁ A₂ : Pt) : Prop :=
  ∃ W E : Pt, dist W E = 36 * p ∧ ∠ E W S₁ = π / 2 ∧ ∠ E W S₂ = π / 2 ∧
    dist W S₁ = 15 * p ∧ dist W S₂ = 15 * p ∧ S₁ ≠ S₂ ∧ ∠ W E A₁ = π / 2 ∧ ∠ W E A₂ = π / 2 ∧
    dist E A₁ = 12 * p ∧ dist E A₂ = 12 * p ∧ A₁ ≠ A₂ ∧ (line[ℝ, W, E]).SSameSide S₁ A₁

/-- 2.17-18: the cut-and-turned great vedi is a rectangle 36 by 27 (the stated area is garbled). -/
def c40 : Prop :=
  ∀ (p : ℝ) (S₁ S₂ A₁ A₂ : Pt) (R : Set Pt), 0 < p → SomicVedi p S₁ S₂ A₁ A₂ →
    RectOf (36 * p) (27 * p) R → area (quad S₁ S₂ A₂ A₁) = area R

/-- 2.19-21: with the third-maker of the prakrama as unit the vedi is a third. -/
def c41 : Prop :=
  ∀ (u v : ℝ) (S₁ S₂ A₁ A₂ T₁ T₂ B₁ B₂ : Pt), 0 < u → 0 < v → 3 * v ^ 2 = u ^ 2 →
    SomicVedi u S₁ S₂ A₁ A₂ → SomicVedi v T₁ T₂ B₁ B₂ →
    area (quad T₁ T₂ B₂ B₁) = area (quad S₁ S₂ A₂ A₁) / 3

/-- 2.25-26: with the double-maker of the prakrama as unit the vedi is twice as large. -/
def c42 : Prop :=
  ∀ (u v : ℝ) (S₁ S₂ A₁ A₂ T₁ T₂ B₁ B₂ : Pt), 0 < u → 0 < v → v ^ 2 = 2 * u ^ 2 →
    SomicVedi u S₁ S₂ A₁ A₂ → SomicVedi v T₁ T₂ B₁ B₂ →
    area (quad T₁ T₂ B₂ B₁) = 2 * area (quad S₁ S₂ A₂ A₁)

/-- 2.39: the vedi in aratnis (6 long, 4 west, 3 east), cord 9: pieces 2.5 and 6.5, stake at 2
(sronis); reversed, stake at 1.5 (amsas). -/
def c43 : Prop :=
  ∀ (a : ℝ) (W E : Pt), 0 < a → dist W E = 6 * a →
    (∀ S T, dist W S = 5 / 2 * a → dist E S = 13 / 2 * a → T ∈ segment ℝ W S → dist W T = 2 * a →
      ∠ E W T = π / 2) ∧
    (∀ S A, dist E S = 5 / 2 * a → dist W S = 13 / 2 * a → A ∈ segment ℝ E S →
      dist E A = 3 / 2 * a → ∠ W E A = π / 2) ∧
    (∀ S₁ S₂ T₁ T₂, S₁ ≠ S₂ → dist W S₁ = 5 / 2 * a → dist E S₁ = 13 / 2 * a →
      dist W S₂ = 5 / 2 * a → dist E S₂ = 13 / 2 * a → T₁ ∈ segment ℝ W S₁ → dist W T₁ = 2 * a →
      T₂ ∈ segment ℝ W S₂ → dist W T₂ = 2 * a → dist T₁ T₂ = 4 * a) ∧
    (∀ S₁ S₂ A₁ A₂, S₁ ≠ S₂ → dist E S₁ = 5 / 2 * a → dist W S₁ = 13 / 2 * a →
      dist E S₂ = 5 / 2 * a → dist W S₂ = 13 / 2 * a → A₁ ∈ segment ℝ E S₁ →
      dist E A₁ = 3 / 2 * a → A₂ ∈ segment ℝ E S₂ → dist E A₂ = 3 / 2 * a → dist A₁ A₂ = 3 * a)

/-- 3.14-15: for an n-fold altar (n ≥ 8), adding a seventh of the excess over seven to each of the
seven purusas makes n purusas. -/
def c44 : Prop :=
  ∀ n : ℕ, 8 ≤ n → (7 : ℚ) * (1 + ((n : ℚ) - 7) / 7) = n

/-- 3.16-21: the purusa square laid out on the east-west line (as in c27). -/
def c45 : Prop :=
  ∀ W E : Pt, W ≠ E → ∃ S₁ S₂ A₁ A₂ : Pt,
    Constructible ({W, E} : Set Pt) S₁ ∧ Constructible ({W, E} : Set Pt) S₂ ∧
    Constructible ({W, E} : Set Pt) A₁ ∧ Constructible ({W, E} : Set Pt) A₂ ∧
    IsSq S₁ S₂ A₂ A₁ ∧ midpoint ℝ S₁ S₂ = W ∧ midpoint ℝ A₁ A₂ = E

/-- 3.29: the seven-purusa altar laid out with the side producing a seventh of the vidha `V`
(in purusas of side `u`) has area `V` purusas. -/
def c46 : Prop :=
  ∀ (V u v : ℝ) (R : Set Pt) (c : Pt), 0 < V → 0 < u → 0 < v → v ^ 2 = V * u ^ 2 / 7 →
    MeasurableSet R → area R = 7 * u ^ 2 →
    area (AffineMap.homothety c (v / u) '' R) = V * u ^ 2

/-- 4.24-25: the prauga is half the square of twice the altar's area. -/
def c47 : Prop :=
  ∀ S₁ S₂ A₂ A₁ : Pt, IsSq S₁ S₂ A₂ A₁ →
    area (convexHull ℝ {S₁, S₂, midpoint ℝ A₁ A₂}) = area (quad S₁ S₂ A₂ A₁) / 2

/-- 4.28-29: the double prauga (side midpoints joined) is half the rectangle. -/
def c48 : Prop :=
  ∀ a b c d : Pt, IsRect a b c d →
    area (convexHull ℝ {midpoint ℝ a b, midpoint ℝ b c, midpoint ℝ c d, midpoint ℝ d a}) =
      area (quad a b c d) / 2

end OldestOpen.Listed.r3u48.Blind
