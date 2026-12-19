import Mathlib
import OldestOpen.Euclid.BookI

/-!
Unit r2u10, half b: Euclid, Elements X.63 - X.86 (claims c26 - c50).

Conventions.
* Lines and areas are positive reals. `ρ` is the rational line set out (Def. X.3); every notion is relative
  to it. `IsQ r`: `r` is a rational number.
* Commensurable (Def. X.1): the ratio is rational (`CommL` for lines, `CommA` for areas). Commensurable in
  square (Def. X.2): the squares are commensurable (`CommSq`). Bare "commensurable" (X.68 - X.70) is
  commensurable in length, by Def. X.1 (rule R12).
* Rational line (Def. X.3): commensurable with `ρ` in length or in square only, i.e. `IsQ ((x/ρ)^2)`.
  Rational area (Def. X.4): commensurable with the square on `ρ`. Irrational line: not rational.
* Medial area (X.21): a rectangle contained by rational lines commensurable in square only; medial line: the
  side of a square equal to a medial area.
* The six irrationals by addition (X.36 - X.41) as Euclid defines them: binomial, first and second bimedial,
  major, side of a rational plus a medial area (`RatMed`), side of the sum of two medial areas (`TwoMed`).
  The two parts of the sum are not ordered.
* Binomial of order `k` (Defs. II.1 - 6 after X.47): terms `a > b`, `a^2 = b^2 + d^2`, with `d` commensurable
  (orders 1-3) or incommensurable (orders 4-6) in length with `a`, and `a` (orders 1, 4), `b` (orders 2, 5),
  or neither (orders 3, 6) commensurable in length with the rational line set out. Apotomes of order `k`
  (Defs. III after X.84) likewise, with whole `a` and annex `b`.
* "Applied to a rational line" (X.63 - X.65, X.72 note): the square is applied to any line `σ` rational
  relative to `ρ`, and the order of the breadth is taken relative to `σ`, the line set out in Euclid's proofs.
  A line rational relative to `ρ` gives the same rational lines and areas, so the breadth is a binomial in
  either sense.
* X.73 - X.78: "let it be called ..." is a name; the claim stated is that the remainder is irrational.
* X.79 - X.84 "only one line can be annexed": to a line that has such an annex, there is exactly one.
* X.85, X.86 "to find" is a straightedge-and-compass construction (R6): from the two ends `O`, `E` of the
  rational line set out one constructs two points whose distance is an apotome of that order relative to
  `OE` (the lines found here are `(3 - √5)·OE` and `(3√2 - 4)·OE`).
-/

macro "qeqB" : tactic => `(tactic| first | ring1 | (field_simp; done) | (field_simp; ring1))

open Real

namespace OldestOpen.Listed.r2u10

namespace HalfB

/-- `r` is a rational number. -/
def IsQ (r : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = r

/-- Def. X.3: `x` is rational relative to the line `ρ` set out (commensurable with it in length or in
square only). -/
def RatLine (ρ x : ℝ) : Prop := IsQ ((x / ρ) ^ 2)

/-- Def. X.4: the area `A` is rational (commensurable with the square on `ρ`). -/
def RatArea (ρ A : ℝ) : Prop := IsQ (A / ρ ^ 2)

/-- Def. X.1: the lines `x`, `y` are commensurable (in length). -/
def CommL (x y : ℝ) : Prop := IsQ (x / y)

/-- Def. X.2: the lines `x`, `y` are commensurable in square. -/
def CommSq (x y : ℝ) : Prop := IsQ (x ^ 2 / y ^ 2)

/-- Def. X.1 for areas: the areas `A`, `B` are commensurable. -/
def CommA (A B : ℝ) : Prop := IsQ (A / B)

/-- X.21: a medial area, the rectangle contained by rational lines commensurable in square only. -/
def MedArea (ρ A : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ RatLine ρ a ∧ RatLine ρ b ∧ CommSq a b ∧ ¬ CommL a b ∧ A = a * b

/-- X.21: a medial line, the side of a square equal to a medial area. -/
def Medial (ρ x : ℝ) : Prop := 0 < x ∧ MedArea ρ (x ^ 2)

/-- X.36: the binomial, the sum of two rational lines commensurable in square only. -/
def Binomial (ρ x : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ RatLine ρ a ∧ RatLine ρ b ∧ CommSq a b ∧ ¬ CommL a b ∧ x = a + b

/-- X.37: the first bimedial, the sum of two medial lines commensurable in square only containing a rational
rectangle. -/
def FirstBimedial (ρ x : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Medial ρ a ∧ Medial ρ b ∧ CommSq a b ∧ ¬ CommL a b ∧
    RatArea ρ (a * b) ∧ x = a + b

/-- X.38: the second bimedial, the sum of two medial lines commensurable in square only containing a medial
rectangle. -/
def SecondBimedial (ρ x : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Medial ρ a ∧ Medial ρ b ∧ CommSq a b ∧ ¬ CommL a b ∧
    MedArea ρ (a * b) ∧ x = a + b

/-- X.39: the major, the sum of two lines incommensurable in square, the sum of their squares rational, the
rectangle medial. -/
def Major (ρ x : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ¬ CommSq a b ∧ RatArea ρ (a ^ 2 + b ^ 2) ∧ MedArea ρ (a * b) ∧ x = a + b

/-- X.40: the side of a rational plus a medial area: two lines incommensurable in square, the sum of their
squares medial, the rectangle rational. -/
def RatMed (ρ x : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ¬ CommSq a b ∧ MedArea ρ (a ^ 2 + b ^ 2) ∧ RatArea ρ (a * b) ∧ x = a + b

/-- X.41: the side of the sum of two medial areas: two lines incommensurable in square, the sum of their
squares medial, the rectangle medial and incommensurable with the sum of the squares. -/
def TwoMed (ρ x : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ¬ CommSq a b ∧ MedArea ρ (a ^ 2 + b ^ 2) ∧ MedArea ρ (a * b) ∧
    ¬ CommA (a * b) (a ^ 2 + b ^ 2) ∧ x = a + b

/-- The condition for order `k` (1 - 6): `c` "the excess in square is the square on a line commensurable in
length with the greater term", `A` "the greater term is commensurable in length with the line set out",
`B` "the lesser term is". -/
def OrdCond : ℕ → Prop → Prop → Prop → Prop
  | 1, c, A, _ => c ∧ A
  | 2, c, _, B => c ∧ B
  | 3, c, A, B => c ∧ ¬ A ∧ ¬ B
  | 4, c, A, _ => ¬ c ∧ A
  | 5, c, _, B => ¬ c ∧ B
  | 6, c, A, B => ¬ c ∧ ¬ A ∧ ¬ B
  | _, _, _, _ => False

/-- The order condition for terms `a > b` with `a^2 = b^2 + d^2`, relative to the line `ρ` set out. -/
def BinCond (ρ : ℝ) (k : ℕ) (a b d : ℝ) : Prop := OrdCond k (CommL d a) (CommL a ρ) (CommL b ρ)

/-- Defs. II: `x` is the binomial of order `k` (first, ..., sixth). -/
def BinOrd (ρ : ℝ) (k : ℕ) (x : ℝ) : Prop :=
  ∃ a b d : ℝ, 0 < b ∧ b < a ∧ 0 < d ∧ RatLine ρ a ∧ RatLine ρ b ∧ CommSq a b ∧ ¬ CommL a b ∧
    x = a + b ∧ a ^ 2 = b ^ 2 + d ^ 2 ∧ BinCond ρ k a b d

/-- Defs. III: `x` is the apotome of order `k` (whole `a`, annex `b`). -/
def ApoOrd (ρ : ℝ) (k : ℕ) (x : ℝ) : Prop :=
  ∃ a b d : ℝ, 0 < b ∧ b < a ∧ 0 < d ∧ RatLine ρ a ∧ RatLine ρ b ∧ CommSq a b ∧ ¬ CommL a b ∧
    x = a - b ∧ a ^ 2 = b ^ 2 + d ^ 2 ∧ BinCond ρ k a b d

/-- The seven irrationals: 0 medial, 1 binomial, 2 first bimedial, 3 second bimedial, 4 major,
5 side of a rational plus a medial area, 6 side of the sum of two medial areas. -/
def Cls (ρ : ℝ) : ℕ → ℝ → Prop
  | 0, x => Medial ρ x
  | 1, x => Binomial ρ x
  | 2, x => FirstBimedial ρ x
  | 3, x => SecondBimedial ρ x
  | 4, x => Major ρ x
  | 5, x => RatMed ρ x
  | 6, x => TwoMed ρ x
  | _, _ => False

/-- X.79: `b` annexed to `x` is rational and commensurable in square only with the whole `x + b`. -/
def AnnexApo (ρ x b : ℝ) : Prop :=
  0 < b ∧ RatLine ρ (x + b) ∧ RatLine ρ b ∧ CommSq (x + b) b ∧ ¬ CommL (x + b) b

/-- X.80: `b` is medial, commensurable in square only with the whole, containing with it a rational
rectangle. -/
def AnnexMed1 (ρ x b : ℝ) : Prop :=
  0 < b ∧ Medial ρ (x + b) ∧ Medial ρ b ∧ CommSq (x + b) b ∧ ¬ CommL (x + b) b ∧
    RatArea ρ ((x + b) * b)

/-- X.81: as X.80 with a medial rectangle. -/
def AnnexMed2 (ρ x b : ℝ) : Prop :=
  0 < b ∧ Medial ρ (x + b) ∧ Medial ρ b ∧ CommSq (x + b) b ∧ ¬ CommL (x + b) b ∧
    MedArea ρ ((x + b) * b)

/-- X.82: `b` incommensurable in square with the whole, squares together rational, twice the rectangle
medial. -/
def AnnexMinor (ρ x b : ℝ) : Prop :=
  0 < b ∧ ¬ CommSq (x + b) b ∧ RatArea ρ ((x + b) ^ 2 + b ^ 2) ∧ MedArea ρ (2 * ((x + b) * b))

/-- X.83: squares together medial, twice the rectangle rational. -/
def AnnexRM (ρ x b : ℝ) : Prop :=
  0 < b ∧ ¬ CommSq (x + b) b ∧ MedArea ρ ((x + b) ^ 2 + b ^ 2) ∧ RatArea ρ (2 * ((x + b) * b))

/-- X.84: squares together medial, twice the rectangle medial and incommensurable with the squares. -/
def AnnexMM (ρ x b : ℝ) : Prop :=
  0 < b ∧ ¬ CommSq (x + b) b ∧ MedArea ρ ((x + b) ^ 2 + b ^ 2) ∧ MedArea ρ (2 * ((x + b) * b)) ∧
    ¬ CommA (2 * ((x + b) * b)) ((x + b) ^ 2 + b ^ 2)

/-! ### Helper lemmas -/

private lemma isQ_of_eq {x y : ℝ} (h : IsQ x) (e : x = y) : IsQ y := e ▸ h
private lemma isQ_one : IsQ 1 := ⟨1, by norm_num⟩
private lemma isQ_two : IsQ 2 := ⟨2, by norm_num⟩
private lemma isQ_add {x y : ℝ} : IsQ x → IsQ y → IsQ (x + y) := by
  rintro ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, by push_cast; ring⟩
private lemma isQ_sub {x y : ℝ} : IsQ x → IsQ y → IsQ (x - y) := by
  rintro ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p - q, by push_cast; ring⟩
private lemma isQ_mul {x y : ℝ} : IsQ x → IsQ y → IsQ (x * y) := by
  rintro ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p * q, by push_cast; ring⟩
private lemma isQ_div {x y : ℝ} : IsQ x → IsQ y → IsQ (x / y) := by
  rintro ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p / q, by push_cast; ring⟩
private lemma isQ_neg {x : ℝ} : IsQ x → IsQ (-x) := by
  rintro ⟨p, rfl⟩; exact ⟨-p, by push_cast; ring⟩
private lemma isQ_pow {x : ℝ} (n : ℕ) : IsQ x → IsQ (x ^ n) := by
  rintro ⟨p, rfl⟩; exact ⟨p ^ n, by push_cast; ring⟩
private lemma isQ_abs {x : ℝ} : IsQ |x| ↔ IsQ x := by
  rcases abs_choice x with h | h
  · rw [h]
  · rw [h]; exact ⟨fun h => isQ_of_eq (isQ_neg h) (by ring), isQ_neg⟩
private lemma nq_of_irr {x : ℝ} (h : Irrational x) : ¬ IsQ x := fun ⟨q, hq⟩ => h ⟨q, hq⟩

/-- If `u^2`, `v^2`, `u + v` are rational and `u + v ≠ 0`, then `u` is rational. -/
private lemma f1 {u v : ℝ} (hu : IsQ (u ^ 2)) (hv : IsQ (v ^ 2)) (h : IsQ (u + v)) (h0 : u + v ≠ 0) :
    IsQ u := by
  have h1 : IsQ (u - v) := isQ_of_eq (isQ_div (isQ_sub hu hv) h) (by qeqB)
  exact isQ_of_eq (isQ_div (isQ_add h h1) isQ_two) (by ring)

private lemma eq_of_f1 {s s' : ℝ} (hs : IsQ (s ^ 2)) (hs' : IsQ (s' ^ 2)) (hn : ¬ IsQ s)
    (hd : IsQ (s - s')) : s = s' := by
  by_contra hne
  exact hn (f1 hs (isQ_of_eq hs' (by ring) : IsQ ((-s') ^ 2)) (isQ_of_eq hd (by ring))
    (fun h => hne (by linarith)))

/-- Uniqueness of the terms of a difference `u - v` with `u^2, v^2` rational and `u v` irrational. -/
private lemma core2 {u v u' v' : ℝ} (hu : 0 < u) (hv : 0 < v) (hu' : 0 < u') (hv' : 0 < v')
    (h1 : IsQ (u ^ 2)) (h2 : IsQ (v ^ 2)) (h3 : IsQ (u' ^ 2)) (h4 : IsQ (v' ^ 2))
    (h5 : ¬ IsQ (u * v)) (h : u - v = u' - v') : u = u' := by
  have hsq : (u - v) ^ 2 = (u' - v') ^ 2 := by rw [h]
  have e : u * v = u' * v' :=
    eq_of_f1 (isQ_of_eq (isQ_mul h1 h2) (by ring)) (isQ_of_eq (isQ_mul h3 h4) (by ring)) h5
      (isQ_of_eq (isQ_div (isQ_sub (isQ_add h1 h2) (isQ_add h3 h4)) isQ_two)
        (by linear_combination (1 / 2 : ℝ) * hsq))
  have hp : (u + v) ^ 2 = (u' + v') ^ 2 := by linear_combination (u - v + (u' - v')) * h + 4 * e
  have hs : u + v = u' + v' := by nlinarith
  linarith

private lemma eq_of_sum {x b b' : ℝ} (hx : 0 < x) (hb : 0 < b) (hb' : 0 < b')
    (h : (x + b) ^ 2 + b ^ 2 = (x + b') ^ 2 + b' ^ 2) : b = b' := by nlinarith

private lemma eq_of_prod {x b b' : ℝ} (hx : 0 < x) (hb : 0 < b) (hb' : 0 < b')
    (h : (x + b) * b = (x + b') * b') : b = b' := by nlinarith

private lemma nq_mul {ρ a b : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (hrb : RatLine ρ b) (hn : ¬ CommL a b) :
    ¬ IsQ (a / ρ * (b / ρ)) := by
  intro h; apply hn
  have := hρ.ne'; have := hb.ne'
  exact isQ_of_eq (isQ_div h hrb) (by qeqB)

private lemma nq_prod {s t : ℝ} (hs : IsQ (s ^ 2)) (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hn : ¬ IsQ (s / t)) :
    ¬ IsQ (s * t) := by
  intro h; exact hn (isQ_of_eq (isQ_div hs h) (by qeqB))

private lemma med_char {ρ A : ℝ} (hρ : 0 < ρ) (h : MedArea ρ A) :
    0 < A ∧ IsQ ((A / ρ ^ 2) ^ 2) ∧ ¬ IsQ (A / ρ ^ 2) := by
  obtain ⟨a, b, ha, hb, h1, h2, -, h4, rfl⟩ := h
  have hρ0 := hρ.ne'; have hb0 := hb.ne'
  exact ⟨mul_pos ha hb, isQ_of_eq (isQ_mul h1 h2) (by ring),
    fun h => h4 (isQ_of_eq (isQ_div h h2) (by qeqB))⟩

private lemma med_mk {ρ A : ℝ} (hρ : 0 < ρ) (hA : 0 < A) (h1 : IsQ ((A / ρ ^ 2) ^ 2))
    (h2 : ¬ IsQ (A / ρ ^ 2)) : MedArea ρ A := by
  have hρ0 := hρ.ne'; have hA0 := hA.ne'
  exact ⟨ρ, A / ρ, hρ, div_pos hA hρ, isQ_of_eq isQ_one (by qeqB), isQ_of_eq h1 (by qeqB),
    isQ_of_eq (isQ_div isQ_one h1) (by qeqB),
    fun h => h2 (isQ_of_eq (isQ_div isQ_one h) (by qeqB)), by qeqB⟩

private lemma med_of_comm {ρ A X : ℝ} (hρ : 0 < ρ) (h : MedArea ρ A) (hX : 0 < X)
    (hq : IsQ (X / A)) : MedArea ρ X := by
  obtain ⟨hA, h1, h2⟩ := med_char hρ h
  have hρ0 := hρ.ne'; have hA0 := hA.ne'; have hX0 := hX.ne'
  exact med_mk hρ hX (isQ_of_eq (isQ_mul (isQ_pow 2 hq) h1) (by qeqB))
    (fun h3 => h2 (isQ_of_eq (isQ_div h3 hq) (by qeqB)))

private lemma med_sum {ρ a b : ℝ} (hρ : 0 < ρ) (ha : Medial ρ a) (hb : 0 < b) (h : CommSq a b) :
    MedArea ρ (a ^ 2 + b ^ 2) := by
  have ha1 := ha.1
  have ha0 := ha.1.ne'; have hb0 := hb.ne'
  exact med_of_comm hρ ha.2 (by positivity)
    (isQ_of_eq (isQ_add isQ_one (isQ_div isQ_one h)) (by qeqB))

private lemma commSq_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    CommSq a b ↔ IsQ ((a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2)) := by
  have ha0 := ha.ne'; have hb0 := hb.ne'
  have hS : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hr : a ^ 2 / b ^ 2 + 1 ≠ 0 := by positivity
  unfold CommSq
  constructor
  · intro h; exact isQ_of_eq (isQ_div (isQ_sub h isQ_one) (isQ_add h isQ_one)) (by qeqB)
  · intro h
    have e1 : 1 - (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) = 2 * b ^ 2 / (a ^ 2 + b ^ 2) := by qeqB
    have e2 : 1 + (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) = 2 * a ^ 2 / (a ^ 2 + b ^ 2) := by qeqB
    have := isQ_div (isQ_add isQ_one h) (isQ_sub isQ_one h)
    rw [e1, e2] at this
    exact isQ_of_eq this (by qeqB)

private lemma part_ratio {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : CommSq u v) :
    IsQ (u ^ 2 / (u ^ 2 + v ^ 2)) ∧ IsQ (v ^ 2 / (u ^ 2 + v ^ 2)) := by
  have hu0 := hu.ne'; have hv0 := hv.ne'
  have hr : u ^ 2 / v ^ 2 + 1 ≠ 0 := by positivity
  have hS : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  exact ⟨isQ_of_eq (isQ_div h (isQ_add h isQ_one)) (by qeqB),
    isQ_of_eq (isQ_div isQ_one (isQ_add h isQ_one)) (by qeqB)⟩

/-! Ratios of the sum of the squares to twice the rectangle. -/

private lemma nq_SP_rat {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b)
    (hs : IsQ ((a ^ 2 + b ^ 2) / σ ^ 2)) (hp : ¬ IsQ (a * b / σ ^ 2)) :
    ¬ IsQ ((a ^ 2 + b ^ 2) / (2 * (a * b))) := by
  intro h; apply hp
  have := hσ.ne'; have := ha.ne'; have := hb.ne'
  have : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  exact isQ_of_eq (isQ_div hs (isQ_mul isQ_two h)) (by qeqB)

private lemma nq_SP_ratP {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b)
    (hs : ¬ IsQ ((a ^ 2 + b ^ 2) / σ ^ 2)) (hp : IsQ (a * b / σ ^ 2)) :
    ¬ IsQ ((a ^ 2 + b ^ 2) / (2 * (a * b))) := by
  intro h; apply hs
  have := hσ.ne'; have := ha.ne'; have := hb.ne'
  exact isQ_of_eq (isQ_mul h (isQ_mul isQ_two hp)) (by qeqB)

private lemma nq_SP {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : CommSq a b) (hn : ¬ CommL a b) :
    ¬ IsQ ((a ^ 2 + b ^ 2) / (2 * (a * b))) := by
  intro hq; apply hn
  have := ha.ne'; have := hb.ne'
  have : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  exact isQ_of_eq (isQ_div (isQ_add h isQ_one) (isQ_mul isQ_two hq)) (by qeqB)

private lemma nq_SP_inc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : ¬ CommA (a * b) (a ^ 2 + b ^ 2)) :
    ¬ IsQ ((a ^ 2 + b ^ 2) / (2 * (a * b))) := by
  intro h; apply hc
  have := ha.ne'; have := hb.ne'
  have : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  exact isQ_of_eq (isQ_div isQ_one (isQ_mul isQ_two h)) (by qeqB)

/-! Transfer to another rational line `σ`. -/

section transfer
variable {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hs : RatLine ρ σ)
include hρ hσ hs

private lemma tr_line {a : ℝ} (h : RatLine ρ a) : RatLine σ a := by
  have := hρ.ne'; have := hσ.ne'
  exact isQ_of_eq (isQ_div h hs) (by qeqB)

private lemma tr_area {A : ℝ} (h : RatArea ρ A) : RatArea σ A := by
  have := hρ.ne'; have := hσ.ne'
  exact isQ_of_eq (isQ_div h hs) (by qeqB)

private lemma tr_med {A : ℝ} (h : MedArea ρ A) : MedArea σ A := by
  obtain ⟨hA, h1, h2⟩ := med_char hρ h
  have := hρ.ne'; have := hσ.ne'
  refine med_mk hσ hA (isQ_of_eq (isQ_div h1 (isQ_pow 2 hs)) (by qeqB)) ?_
  intro h3; exact h2 (isQ_of_eq (isQ_mul h3 hs) (by qeqB))

private lemma tr_medial {a : ℝ} (h : Medial ρ a) : Medial σ a := ⟨h.1, tr_med hρ hσ hs h.2⟩

private lemma tr_cls (k : ℕ) (x : ℝ) (h : Cls ρ k x) : Cls σ k x := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · exact tr_medial hρ hσ hs h
  · obtain ⟨a, b, ha, hb, h1, h2, h3, h4, h5⟩ := h
    exact ⟨a, b, ha, hb, tr_line hρ hσ hs h1, tr_line hρ hσ hs h2, h3, h4, h5⟩
  · obtain ⟨a, b, ha, hb, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨a, b, ha, hb, tr_medial hρ hσ hs h1, tr_medial hρ hσ hs h2, h3, h4,
      tr_area hρ hσ hs h5, h6⟩
  · obtain ⟨a, b, ha, hb, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨a, b, ha, hb, tr_medial hρ hσ hs h1, tr_medial hρ hσ hs h2, h3, h4,
      tr_med hρ hσ hs h5, h6⟩
  · obtain ⟨a, b, ha, hb, h3, h4, h5, h6⟩ := h
    exact ⟨a, b, ha, hb, h3, tr_area hρ hσ hs h4, tr_med hρ hσ hs h5, h6⟩
  · obtain ⟨a, b, ha, hb, h3, h4, h5, h6⟩ := h
    exact ⟨a, b, ha, hb, h3, tr_med hρ hσ hs h4, tr_area hρ hσ hs h5, h6⟩
  · obtain ⟨a, b, ha, hb, h3, h4, h5, h6, h7⟩ := h
    exact ⟨a, b, ha, hb, h3, tr_med hρ hσ hs h4, tr_med hρ hσ hs h5, h6, h7⟩
  · exact (h : False).elim

end transfer

/-! The breadth of the square applied to a rational line. -/

private lemma breadth {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (k : ℕ)
    (hS : IsQ (((a ^ 2 + b ^ 2) / σ ^ 2) ^ 2)) (hP : IsQ ((a * b / σ ^ 2) ^ 2))
    (hSP : ¬ IsQ ((a ^ 2 + b ^ 2) / (2 * (a * b))))
    (hk : OrdCond k (CommSq a b) (IsQ ((a ^ 2 + b ^ 2) / σ ^ 2)) (IsQ (2 * (a * b) / σ ^ 2))) :
    BinOrd σ k ((a + b) ^ 2 / σ) := by
  have hσ0 := hσ.ne'; have ha0 := ha.ne'; have hb0 := hb.ne'
  have hS0 : 0 < a ^ 2 + b ^ 2 := by positivity
  have hS0' := hS0.ne'
  have hd0 : a ^ 2 - b ^ 2 ≠ 0 := by
    intro h; apply hab
    have : (a - b) * (a + b) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  have hlt : 2 * (a * b) < a ^ 2 + b ^ 2 := by
    have : 0 < (a - b) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hab)))
    nlinarith
  refine ⟨(a ^ 2 + b ^ 2) / σ, 2 * (a * b) / σ, |a ^ 2 - b ^ 2| / σ, by positivity,
    div_lt_div_of_pos_right hlt hσ, div_pos (abs_pos.mpr hd0) hσ, ?_, ?_, ?_, ?_, by ring, ?_, ?_⟩
  · exact isQ_of_eq hS (by ring)
  · exact isQ_of_eq (isQ_mul (isQ_pow 2 isQ_two) hP) (by ring)
  · exact isQ_of_eq (isQ_div hS (isQ_mul (isQ_pow 2 isQ_two) hP)) (by qeqB)
  · intro h; exact hSP (isQ_of_eq h (by qeqB))
  · simp only [div_pow, sq_abs]; ring
  · have e1 : CommL (|a ^ 2 - b ^ 2| / σ) ((a ^ 2 + b ^ 2) / σ) ↔ CommSq a b := by
      rw [commSq_iff ha hb, ← isQ_abs]
      unfold CommL
      rw [abs_div, abs_of_pos hS0]
      constructor <;> intro h <;> exact isQ_of_eq h (by qeqB)
    have e2 : CommL ((a ^ 2 + b ^ 2) / σ) σ ↔ IsQ ((a ^ 2 + b ^ 2) / σ ^ 2) := by
      unfold CommL; rw [div_div, ← pow_two]
    have e3 : CommL (2 * (a * b) / σ) σ ↔ IsQ (2 * (a * b) / σ ^ 2) := by
      unfold CommL; rw [div_div, ← pow_two]
    unfold BinCond; rw [e1, e2, e3]; exact hk

private lemma ne_of_ncs {a b : ℝ} (ha : 0 < a) (h : ¬ CommSq a b) : a ≠ b := by
  rintro rfl; exact h ⟨1, by rw [div_self (by positivity)]; norm_num⟩

private lemma ne_of_ncl {a b : ℝ} (ha : 0 < a) (h : ¬ CommL a b) : a ≠ b := by
  rintro rfl; exact h ⟨1, by rw [div_self ha.ne']; norm_num⟩

private lemma brd_med {σ x : ℝ} (hσ : 0 < σ) (h : Medial σ x) :
    RatLine σ (x ^ 2 / σ) ∧ ¬ CommL (x ^ 2 / σ) σ := by
  obtain ⟨-, h1, h2⟩ := med_char hσ h.2
  exact ⟨isQ_of_eq h1 (by ring), fun h3 => h2 (isQ_of_eq h3 (by ring))⟩

private lemma brd_bin {σ x : ℝ} (hσ : 0 < σ) (h : Binomial σ x) : BinOrd σ 1 (x ^ 2 / σ) := by
  obtain ⟨a, b, ha, hb, h1, h2, h3, h4, rfl⟩ := h
  have hp : ¬ IsQ (a * b / σ ^ 2) := fun hq => nq_mul hσ hb h2 h4 (isQ_of_eq hq (by ring))
  have hs : IsQ ((a ^ 2 + b ^ 2) / σ ^ 2) := isQ_of_eq (isQ_add h1 h2) (by ring)
  exact breadth hσ ha hb (ne_of_ncl ha h4) 1 (isQ_pow 2 hs) (isQ_of_eq (isQ_mul h1 h2) (by ring))
    (nq_SP_rat hσ ha hb hs hp) ⟨h3, hs⟩

private lemma brd_fb {σ x : ℝ} (hσ : 0 < σ) (h : FirstBimedial σ x) : BinOrd σ 2 (x ^ 2 / σ) := by
  obtain ⟨a, b, ha, hb, h1, -, h3, h4, h5, rfl⟩ := h
  obtain ⟨-, hS, hSn⟩ := med_char hσ (med_sum hσ h1 hb h3)
  exact breadth hσ ha hb (ne_of_ncl ha h4) 2 hS (isQ_pow 2 h5) (nq_SP_ratP hσ ha hb hSn h5)
    ⟨h3, isQ_of_eq (isQ_mul isQ_two h5) (by ring)⟩

private lemma brd_sb {σ x : ℝ} (hσ : 0 < σ) (h : SecondBimedial σ x) : BinOrd σ 3 (x ^ 2 / σ) := by
  obtain ⟨a, b, ha, hb, h1, -, h3, h4, h5, rfl⟩ := h
  obtain ⟨-, hS, hSn⟩ := med_char hσ (med_sum hσ h1 hb h3)
  obtain ⟨-, hP, hPn⟩ := med_char hσ h5
  exact breadth hσ ha hb (ne_of_ncl ha h4) 3 hS hP (nq_SP ha hb h3 h4)
    ⟨h3, hSn, fun h => hPn (isQ_of_eq (isQ_div h isQ_two) (by ring))⟩

private lemma brd_maj {σ x : ℝ} (hσ : 0 < σ) (h : Major σ x) : BinOrd σ 4 (x ^ 2 / σ) := by
  obtain ⟨a, b, ha, hb, h3, h4, h5, rfl⟩ := h
  obtain ⟨-, hP, hPn⟩ := med_char hσ h5
  exact breadth hσ ha hb (ne_of_ncs ha h3) 4 (isQ_pow 2 h4) hP (nq_SP_rat hσ ha hb h4 hPn) ⟨h3, h4⟩

private lemma brd_rm {σ x : ℝ} (hσ : 0 < σ) (h : RatMed σ x) : BinOrd σ 5 (x ^ 2 / σ) := by
  obtain ⟨a, b, ha, hb, h3, h4, h5, rfl⟩ := h
  obtain ⟨-, hS, hSn⟩ := med_char hσ h4
  exact breadth hσ ha hb (ne_of_ncs ha h3) 5 hS (isQ_pow 2 h5) (nq_SP_ratP hσ ha hb hSn h5)
    ⟨h3, isQ_of_eq (isQ_mul isQ_two h5) (by ring)⟩

private lemma brd_tm {σ x : ℝ} (hσ : 0 < σ) (h : TwoMed σ x) : BinOrd σ 6 (x ^ 2 / σ) := by
  obtain ⟨a, b, ha, hb, h3, h4, h5, h6, rfl⟩ := h
  obtain ⟨-, hS, hSn⟩ := med_char hσ h4
  obtain ⟨-, hP, hPn⟩ := med_char hσ h5
  exact breadth hσ ha hb (ne_of_ncs ha h3) 6 hS hP (nq_SP_inc ha hb h6)
    ⟨h3, hSn, fun h => hPn (isQ_of_eq (isQ_div h isQ_two) (by ring))⟩

private lemma cls_bin {σ : ℝ} (hσ : 0 < σ) {k : ℕ} {x : ℝ} (h1 : 1 ≤ k) (h6 : k ≤ 6)
    (h : Cls σ k x) : BinOrd σ k (x ^ 2 / σ) := by
  interval_cases k
  · exact brd_bin hσ h
  · exact brd_fb hσ h
  · exact brd_sb hσ h
  · exact brd_maj hσ h
  · exact brd_rm hσ h
  · exact brd_tm hσ h

private lemma bin_irr {σ w : ℝ} (hσ : 0 < σ) (k : ℕ) (hw : RatLine σ w) : ¬ BinOrd σ k w := by
  rintro ⟨a, b, d, hb, hba, -, h1, h2, -, h4, rfl, -, -⟩
  exact nq_mul hσ hb h2 h4 (isQ_of_eq (isQ_div (isQ_sub hw (isQ_add h1 h2)) isQ_two) (by ring))

private lemma ord_unique {i j : ℕ} {c A B : Prop} (hAB : ¬ (A ∧ B)) (hi : OrdCond i c A B)
    (hj : OrdCond j c A B) : i = j := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | _ | _ | j <;>
    first
    | rfl
    | exact (hi : False).elim
    | exact (hj : False).elim
    | (simp only [OrdCond] at hi hj; tauto)

private lemma bin_uniq {σ w : ℝ} (hσ : 0 < σ) {i j : ℕ} (hi : BinOrd σ i w) (hj : BinOrd σ j w) :
    i = j := by
  obtain ⟨a, b, d, hb, hba, hd, h1, h2, h3, h4, rfl, h5, h6⟩ := hi
  obtain ⟨a', b', d', hb', hba', hd', h1', h2', -, -, he, h5', h6'⟩ := hj
  have hσ0 := hσ.ne'
  have e : a * b / σ ^ 2 = a' * b' / σ ^ 2 :=
    eq_of_f1 (isQ_of_eq (isQ_mul h1 h2) (by ring)) (isQ_of_eq (isQ_mul h1' h2') (by ring))
      (fun hq => nq_mul hσ hb h2 h4 (isQ_of_eq hq (by ring)))
      (isQ_of_eq (isQ_div (isQ_sub (isQ_add h1' h2') (isQ_add h1 h2)) isQ_two)
        (by linear_combination (-(a + b + a' + b') / (2 * σ ^ 2)) * he))
  have e' : a * b = a' * b' := (div_left_inj' (pow_ne_zero 2 hσ0)).mp e
  have hm : a - b = a' - b' := by nlinarith
  have ha : a = a' := by linarith
  have hb2 : b = b' := by linarith
  subst ha hb2
  have hdd : d = d' := by nlinarith
  subst hdd
  exact ord_unique (fun ⟨p, q⟩ => h4 (isQ_of_eq (isQ_div p q) (by qeqB))) h6 h6'

private lemma cls_disj {ρ : ℝ} (hρ : 0 < ρ) {i j : ℕ} {x : ℝ} (hi : Cls ρ i x) (hj : Cls ρ j x) :
    i = j := by
  have key : ∀ k, Cls ρ k x → k = 0 ∨ (1 ≤ k ∧ k ≤ 6) := by
    intro k hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | k
    · left; rfl
    all_goals first | (right; omega) | exact (hk : False).elim
  rcases key i hi with rfl | ⟨hi1, hi6⟩ <;> rcases key j hj with rfl | ⟨hj1, hj6⟩
  · rfl
  · exact absurd (cls_bin hρ hj1 hj6 hj) (bin_irr hρ j (brd_med hρ hi).1)
  · exact absurd (cls_bin hρ hi1 hi6 hi) (bin_irr hρ i (brd_med hρ hj).1)
  · exact bin_uniq hρ (cls_bin hρ hi1 hi6 hi) (cls_bin hρ hj1 hj6 hj)

/-! Scaling by a rational factor. -/

private lemma sc_setup {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : CommL y x) :
    ∃ q, IsQ q ∧ 0 < q ∧ y = q * x :=
  ⟨y / x, hc, div_pos hy hx, by field_simp⟩

private lemma sc_line {ρ q a : ℝ} (hq : IsQ q) (h : RatLine ρ a) : RatLine ρ (q * a) :=
  isQ_of_eq (isQ_mul (isQ_pow 2 hq) h) (by ring)

private lemma sc_area {ρ q A : ℝ} (hq : IsQ q) (h : RatArea ρ A) : RatArea ρ (q ^ 2 * A) :=
  isQ_of_eq (isQ_mul (isQ_pow 2 hq) h) (by ring)

private lemma sc_med {ρ q A : ℝ} (hρ : 0 < ρ) (hq : IsQ q) (hq0 : 0 < q) (h : MedArea ρ A) :
    MedArea ρ (q ^ 2 * A) := by
  have hA := (med_char hρ h).1
  have := hA.ne'
  exact med_of_comm hρ h (by positivity) (isQ_of_eq (isQ_pow 2 hq) (by qeqB))

private lemma sc_medial {ρ q a : ℝ} (hρ : 0 < ρ) (hq : IsQ q) (hq0 : 0 < q) (h : Medial ρ a) :
    Medial ρ (q * a) := by
  have := h.1
  exact ⟨by positivity, by rw [mul_pow]; exact sc_med hρ hq hq0 h.2⟩

private lemma sc_cs {q a b : ℝ} (hq0 : q ≠ 0) : CommSq (q * a) (q * b) ↔ CommSq a b := by
  unfold CommSq; rw [mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hq0)]

private lemma sc_cl {q a b : ℝ} (hq0 : q ≠ 0) : CommL (q * a) (q * b) ↔ CommL a b := by
  unfold CommL; rw [mul_div_mul_left _ _ hq0]

private lemma sc_ca {q A B : ℝ} (hq0 : q ≠ 0) : CommA (q ^ 2 * A) (q ^ 2 * B) ↔ CommA A B := by
  unfold CommA; rw [mul_div_mul_left _ _ (pow_ne_zero 2 hq0)]

private lemma sc_cl1 {q a ρ : ℝ} (hρ : ρ ≠ 0) (hq : IsQ q) (hq0 : q ≠ 0) :
    CommL (q * a) ρ ↔ CommL a ρ := by
  unfold CommL
  exact ⟨fun h => isQ_of_eq (isQ_div h hq) (by qeqB), fun h => isQ_of_eq (isQ_mul hq h) (by ring)⟩

/-! Decomposition of a sum of two areas into the squares and rectangle of two lines. -/

private lemma decomp {P Q : ℝ} (hQ : 0 < Q) (hPQ : Q < P) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ √(P + Q) = u + v ∧ u ^ 2 + v ^ 2 = P ∧ u * v = Q / 2 := by
  have hr : √(P + Q) ^ 2 = P + Q := Real.sq_sqrt (by linarith)
  have ht : √(P - Q) ^ 2 = P - Q := Real.sq_sqrt (by linarith)
  have htr : √(P - Q) < √(P + Q) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have ht0 : 0 ≤ √(P - Q) := Real.sqrt_nonneg _
  refine ⟨(√(P + Q) + √(P - Q)) / 2, (√(P + Q) - √(P - Q)) / 2, by linarith, by linarith, by ring,
    ?_, ?_⟩
  · linear_combination (1 / 2 : ℝ) * hr + (1 / 2 : ℝ) * ht
  · linear_combination (1 / 4 : ℝ) * hr - (1 / 4 : ℝ) * ht

private lemma two_med_aux {ρ P Q : ℝ} (hρ : 0 < ρ) (hP : MedArea ρ P) (hQ : MedArea ρ Q)
    (hn : ¬ IsQ (P / Q)) (hlt : Q < P) :
    SecondBimedial ρ √(P + Q) ∨ TwoMed ρ √(P + Q) := by
  obtain ⟨hQ0, -, -⟩ := med_char hρ hQ
  obtain ⟨hP0, -, -⟩ := med_char hρ hP
  have := hP0.ne'; have := hQ0.ne'
  obtain ⟨u, v, hu, hv, hx, hS, hR⟩ := decomp hQ0 hlt
  have := hu.ne'; have := hv.ne'
  rw [hx]
  have hm : MedArea ρ (u * v) := by
    rw [hR]; exact med_of_comm hρ hQ (by positivity) (isQ_of_eq (isQ_div isQ_one isQ_two) (by qeqB))
  by_cases hc : CommSq u v
  · left
    obtain ⟨r1, r2⟩ := part_ratio hu hv hc
    rw [hS] at r1 r2
    refine ⟨u, v, hu, hv, ⟨hu, med_of_comm hρ hP (by positivity) r1⟩,
      ⟨hv, med_of_comm hρ hP (by positivity) r2⟩, hc, ?_, hm, rfl⟩
    intro hl; apply hn
    refine isQ_of_eq (isQ_div (isQ_div hl isQ_two) r1) ?_
    rw [show Q = 2 * (u * v) by linarith]
    qeqB
  · right
    refine ⟨u, v, hu, hv, hc, by rw [hS]; exact hP, hm, ?_, rfl⟩
    intro hca; apply hn
    refine isQ_of_eq (isQ_div isQ_one (isQ_mul isQ_two hca)) ?_
    rw [← hS, show Q = 2 * (u * v) by linarith]
    qeqB

end HalfB

open HalfB

/-! ### The claims -/

/-- **euclid-elements-x-63** (Heiberg X.63). "The square on the major, applied to a rational line, produces
as breadth the fourth binomial." -/
def c26 : Prop :=
  ∀ ρ σ x : ℝ, 0 < ρ → 0 < σ → RatLine ρ σ → Major ρ x → BinOrd σ 4 (x ^ 2 / σ)

theorem c26_true : c26 := fun _ _ _ hρ hσ hs h =>
  brd_maj hσ (tr_cls hρ hσ hs 4 _ h)

/-- **euclid-elements-x-64** (Heiberg X.64). "The square on the side of a rational plus a medial area,
applied to a rational line, produces as breadth the fifth binomial." -/
def c27 : Prop :=
  ∀ ρ σ x : ℝ, 0 < ρ → 0 < σ → RatLine ρ σ → RatMed ρ x → BinOrd σ 5 (x ^ 2 / σ)

theorem c27_true : c27 := fun _ _ _ hρ hσ hs h =>
  brd_rm hσ (tr_cls hρ hσ hs 5 _ h)

/-- **euclid-elements-x-65** (Heiberg X.65). "The square on the side of the sum of two medial areas,
applied to a rational line, produces as breadth the sixth binomial." -/
def c28 : Prop :=
  ∀ ρ σ x : ℝ, 0 < ρ → 0 < σ → RatLine ρ σ → TwoMed ρ x → BinOrd σ 6 (x ^ 2 / σ)

theorem c28_true : c28 := fun _ _ _ hρ hσ hs h =>
  brd_tm hσ (tr_cls hρ hσ hs 6 _ h)

/-- **euclid-elements-x-66** (Heiberg X.66). "A line commensurable in length with the binomial is itself
binomial and the same in order." -/
def c29 : Prop :=
  ∀ ρ x y : ℝ, 0 < ρ → 0 < y → Binomial ρ x → CommL y x →
    Binomial ρ y ∧ ∀ k, BinOrd ρ k x → BinOrd ρ k y

theorem c29_true : c29 := by
  intro ρ x y hρ hy hx hc
  have hx0 : 0 < x := by obtain ⟨a, b, ha, hb, -, -, -, -, rfl⟩ := hx; positivity
  obtain ⟨q, hq, hq0, rfl⟩ := sc_setup hx0 hy hc
  refine ⟨?_, fun k hk => ?_⟩
  · obtain ⟨a, b, ha, hb, h1, h2, h3, h4, rfl⟩ := hx
    exact ⟨q * a, q * b, by positivity, by positivity, sc_line hq h1, sc_line hq h2,
      (sc_cs hq0.ne').mpr h3, fun h => h4 ((sc_cl hq0.ne').mp h), by ring⟩
  · obtain ⟨a, b, d, hb, hba, hd, h1, h2, h3, h4, rfl, h5, h6⟩ := hk
    refine ⟨q * a, q * b, q * d, by positivity, mul_lt_mul_of_pos_left hba hq0, by positivity,
      sc_line hq h1, sc_line hq h2, (sc_cs hq0.ne').mpr h3, fun h => h4 ((sc_cl hq0.ne').mp h),
      by ring, by rw [mul_pow, mul_pow, mul_pow, h5]; ring, ?_⟩
    unfold BinCond at h6 ⊢
    rwa [sc_cl hq0.ne', sc_cl1 hρ.ne' hq hq0.ne', sc_cl1 hρ.ne' hq hq0.ne']

/-- **euclid-elements-x-67** (Heiberg X.67). "A line commensurable in length with the bimedial is itself
bimedial and the same in order." -/
def c30 : Prop :=
  ∀ ρ x y : ℝ, 0 < ρ → 0 < y → CommL y x →
    (FirstBimedial ρ x → FirstBimedial ρ y) ∧ (SecondBimedial ρ x → SecondBimedial ρ y)

theorem c30_true : c30 := by
  intro ρ x y hρ hy hc
  constructor
  · intro hx
    obtain ⟨a, b, ha, hb, h1, h2, h3, h4, h5, rfl⟩ := hx
    obtain ⟨q, hq, hq0, rfl⟩ := sc_setup (by positivity) hy hc
    refine ⟨q * a, q * b, by positivity, by positivity, sc_medial hρ hq hq0 h1,
      sc_medial hρ hq hq0 h2, (sc_cs hq0.ne').mpr h3, fun h => h4 ((sc_cl hq0.ne').mp h), ?_, by ring⟩
    rw [show q * a * (q * b) = q ^ 2 * (a * b) by ring]; exact sc_area hq h5
  · intro hx
    obtain ⟨a, b, ha, hb, h1, h2, h3, h4, h5, rfl⟩ := hx
    obtain ⟨q, hq, hq0, rfl⟩ := sc_setup (by positivity) hy hc
    refine ⟨q * a, q * b, by positivity, by positivity, sc_medial hρ hq hq0 h1,
      sc_medial hρ hq hq0 h2, (sc_cs hq0.ne').mpr h3, fun h => h4 ((sc_cl hq0.ne').mp h), ?_, by ring⟩
    rw [show q * a * (q * b) = q ^ 2 * (a * b) by ring]; exact sc_med hρ hq hq0 h5

/-- **euclid-elements-x-68** (Heiberg X.68). "A line commensurable with the major is itself major." -/
def c31 : Prop := ∀ ρ x y : ℝ, 0 < ρ → 0 < y → Major ρ x → CommL y x → Major ρ y

theorem c31_true : c31 := by
  intro ρ x y hρ hy hx hc
  obtain ⟨a, b, ha, hb, h3, h4, h5, rfl⟩ := hx
  obtain ⟨q, hq, hq0, rfl⟩ := sc_setup (by positivity) hy hc
  refine ⟨q * a, q * b, by positivity, by positivity, fun h => h3 ((sc_cs hq0.ne').mp h), ?_, ?_, by ring⟩
  · rw [show (q * a) ^ 2 + (q * b) ^ 2 = q ^ 2 * (a ^ 2 + b ^ 2) by ring]; exact sc_area hq h4
  · rw [show q * a * (q * b) = q ^ 2 * (a * b) by ring]; exact sc_med hρ hq hq0 h5

/-- **euclid-elements-x-69** (Heiberg X.69). "A line commensurable with the side of a rational plus a medial
area is itself the side of a rational plus a medial area." -/
def c32 : Prop := ∀ ρ x y : ℝ, 0 < ρ → 0 < y → RatMed ρ x → CommL y x → RatMed ρ y

theorem c32_true : c32 := by
  intro ρ x y hρ hy hx hc
  obtain ⟨a, b, ha, hb, h3, h4, h5, rfl⟩ := hx
  obtain ⟨q, hq, hq0, rfl⟩ := sc_setup (by positivity) hy hc
  refine ⟨q * a, q * b, by positivity, by positivity, fun h => h3 ((sc_cs hq0.ne').mp h), ?_, ?_, by ring⟩
  · rw [show (q * a) ^ 2 + (q * b) ^ 2 = q ^ 2 * (a ^ 2 + b ^ 2) by ring]; exact sc_med hρ hq hq0 h4
  · rw [show q * a * (q * b) = q ^ 2 * (a * b) by ring]; exact sc_area hq h5

/-- **euclid-elements-x-70** (Heiberg X.70). "A line commensurable with the side of the sum of two medial
areas is itself the side of the sum of two medial areas." -/
def c33 : Prop := ∀ ρ x y : ℝ, 0 < ρ → 0 < y → TwoMed ρ x → CommL y x → TwoMed ρ y

theorem c33_true : c33 := by
  intro ρ x y hρ hy hx hc
  obtain ⟨a, b, ha, hb, h3, h4, h5, h6, rfl⟩ := hx
  obtain ⟨q, hq, hq0, rfl⟩ := sc_setup (by positivity) hy hc
  have e1 : (q * a) ^ 2 + (q * b) ^ 2 = q ^ 2 * (a ^ 2 + b ^ 2) := by ring
  have e2 : q * a * (q * b) = q ^ 2 * (a * b) := by ring
  refine ⟨q * a, q * b, by positivity, by positivity, fun h => h3 ((sc_cs hq0.ne').mp h), ?_, ?_, ?_,
    by ring⟩
  · rw [e1]; exact sc_med hρ hq hq0 h4
  · rw [e2]; exact sc_med hρ hq hq0 h5
  · rw [e1, e2]; exact fun h => h6 ((sc_ca hq0.ne').mp h)

/-- **euclid-elements-x-71** (Heiberg X.71). "When a rational and a medial area are added, four irrational
lines arise: either a binomial, or a first bimedial, or a major, or the side of a rational plus a medial
area." Stated: the side of the square equal to the sum is irrational and is one of the four. -/
def c34 : Prop :=
  ∀ ρ A B : ℝ, 0 < ρ → 0 < A → RatArea ρ A → MedArea ρ B →
    ¬ RatLine ρ √(A + B) ∧
    (Binomial ρ √(A + B) ∨ FirstBimedial ρ √(A + B) ∨ Major ρ √(A + B) ∨ RatMed ρ √(A + B))

theorem c34_true : c34 := by
  intro ρ A B hρ hA0 hA hB
  have hρ0 := hρ.ne'
  have hA0' := hA0.ne'
  obtain ⟨hB0, -, hBn⟩ := med_char hρ hB
  have hB0' := hB0.ne'
  refine ⟨?_, ?_⟩
  · intro h; apply hBn
    unfold RatLine at h
    have e : (√(A + B) / ρ) ^ 2 = (A + B) / ρ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [e] at h
    exact isQ_of_eq (isQ_sub h hA) (by ring)
  have hAB : A ≠ B := by rintro rfl; exact hBn hA
  rcases lt_or_gt_of_ne hAB with h | h
  · obtain ⟨u, v, hu, hv, hx, hS, hP⟩ := decomp hA0 h
    have := hu.ne'; have := hv.ne'
    rw [add_comm B A] at hx
    rw [hx]
    have hrect : RatArea ρ (u * v) := by
      rw [hP]; exact isQ_of_eq (isQ_div hA isQ_two) (by ring)
    by_cases hc : CommSq u v
    · right; left
      obtain ⟨r1, r2⟩ := part_ratio hu hv hc
      rw [hS] at r1 r2
      have mu : Medial ρ u := ⟨hu, med_of_comm hρ hB (by positivity) r1⟩
      have mv : Medial ρ v := ⟨hv, med_of_comm hρ hB (by positivity) r2⟩
      refine ⟨u, v, hu, hv, mu, mv, hc, ?_, hrect, rfl⟩
      intro hl
      exact (med_char hρ mu.2).2.2 (isQ_of_eq (isQ_mul hl hrect) (by qeqB))
    · right; right; right
      exact ⟨u, v, hu, hv, hc, by rw [hS]; exact hB, hrect, rfl⟩
  · obtain ⟨u, v, hu, hv, hx, hS, hP⟩ := decomp hB0 h
    have := hu.ne'; have := hv.ne'
    rw [hx]
    by_cases hc : CommSq u v
    · left
      obtain ⟨r1, r2⟩ := part_ratio hu hv hc
      rw [hS] at r1 r2
      have l1 : RatLine ρ u := isQ_of_eq (isQ_mul r1 hA) (by qeqB)
      have l2 : RatLine ρ v := isQ_of_eq (isQ_mul r2 hA) (by qeqB)
      refine ⟨u, v, hu, hv, l1, l2, hc, ?_, rfl⟩
      intro hl; apply hBn
      refine isQ_of_eq (isQ_mul isQ_two (isQ_mul hl l2)) ?_
      rw [show B = 2 * (u * v) by linarith]
      qeqB
    · right; right; left
      refine ⟨u, v, hu, hv, hc, by rw [hS]; exact hA, ?_, rfl⟩
      rw [hP]
      exact med_of_comm hρ hB (by positivity) (isQ_of_eq (isQ_div isQ_one isQ_two) (by qeqB))

/-- **euclid-elements-x-72** (Heiberg X.72). "When two medial areas incommensurable with one another are
added, the remaining two irrational lines arise: either a second bimedial or the side of the sum of two
medial areas." Stated: the side of the square equal to the sum is irrational and is one of the two. -/
def c35 : Prop :=
  ∀ ρ B C : ℝ, 0 < ρ → MedArea ρ B → MedArea ρ C → ¬ CommA B C →
    ¬ RatLine ρ √(B + C) ∧ (SecondBimedial ρ √(B + C) ∨ TwoMed ρ √(B + C))

theorem c35_true : c35 := by
  intro ρ B C hρ hB hC hn
  obtain ⟨hB0, hB2, hBn⟩ := med_char hρ hB
  obtain ⟨hC0, hC2, -⟩ := med_char hρ hC
  have := hρ.ne'; have := hB0.ne'; have := hC0.ne'
  refine ⟨?_, ?_⟩
  · intro h
    unfold RatLine at h
    have e : (√(B + C) / ρ) ^ 2 = B / ρ ^ 2 + C / ρ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    rw [e] at h
    exact hBn (f1 hB2 hC2 h (by positivity))
  · have hBC : B ≠ C := by rintro rfl; exact hn ⟨1, by rw [div_self hB0.ne']; norm_num⟩
    rcases lt_or_gt_of_ne hBC with h | h
    · rw [add_comm]
      exact two_med_aux hρ hC hB (fun hq => hn (isQ_of_eq (isQ_div isQ_one hq) (by qeqB))) h
    · exact two_med_aux hρ hB hC hn h

/-- **euclid-elements-x-72-note** (Heiberg, after X.72). "The binomial and the irrationals after it are
the same neither as the medial nor as one another. For the square on a medial applied to a rational line
produces as breadth a rational line incommensurable in length with the line to which it is applied; the
square on the binomial ... the first binomial; on the first bimedial ... the second binomial; on the second
bimedial ... the third; on the major ... the fourth; on the side of a rational plus a medial area ... the
fifth; on the side of the sum of two medial areas ... the sixth. These breadths differ from the first and
from one another: from the first because it is rational, from one another because they are not the same
in order; so that the irrationals themselves differ from one another." Stated with every clause: the seven
breadths, the rational breadth is no binomial, a binomial has one order, and no line is in two of the seven
classes `Cls`. -/
def c36 : Prop :=
  ∀ ρ σ : ℝ, 0 < ρ → 0 < σ → RatLine ρ σ →
    (∀ x, Medial ρ x → RatLine σ (x ^ 2 / σ) ∧ ¬ CommL (x ^ 2 / σ) σ) ∧
    (∀ k x, 1 ≤ k → k ≤ 6 → Cls ρ k x → BinOrd σ k (x ^ 2 / σ)) ∧
    (∀ k w, RatLine σ w → ¬ BinOrd σ k w) ∧
    (∀ i j w, BinOrd σ i w → BinOrd σ j w → i = j) ∧
    (∀ i j x, Cls ρ i x → Cls ρ j x → i = j)

theorem c36_true : c36 := by
  intro ρ σ hρ hσ hs
  exact ⟨fun x hx => brd_med hσ (tr_medial hρ hσ hs hx),
    fun k x h1 h6 hx => cls_bin hσ h1 h6 (tr_cls hρ hσ hs k x hx),
    fun k w hw => bin_irr hσ k hw, fun i j w hi hj => bin_uniq hσ hi hj,
    fun i j x hi hj => cls_disj hρ hi hj⟩

/-- **euclid-elements-x-73** (Heiberg X.73). "If from a rational line a rational line be subtracted which
is commensurable in square only with the whole, the remainder is irrational; let it be called apotome." -/
def c37 : Prop :=
  ∀ ρ a b : ℝ, 0 < ρ → 0 < b → b < a → RatLine ρ a → RatLine ρ b → CommSq a b → ¬ CommL a b →
    ¬ RatLine ρ (a - b)

theorem c37_true : c37 := by
  intro ρ a b hρ hb hba h1 h2 _ h4 h
  exact nq_mul hρ hb h2 h4 (isQ_of_eq (isQ_div (isQ_sub (isQ_add h1 h2) h) isQ_two) (by ring))

/-- **euclid-elements-x-74** (Heiberg X.74). "If from a medial line a medial line be subtracted which is
commensurable in square only with the whole and contains with the whole a rational rectangle, the remainder
is irrational; let it be called first apotome of a medial." -/
def c38 : Prop :=
  ∀ ρ a b : ℝ, 0 < ρ → 0 < b → b < a → Medial ρ a → Medial ρ b → CommSq a b → ¬ CommL a b →
    RatArea ρ (a * b) → ¬ RatLine ρ (a - b)

theorem c38_true : c38 := by
  intro ρ a b hρ hb hba h1 _ h3 _ h5 h
  exact (med_char hρ (med_sum hρ h1 hb h3)).2.2
    (isQ_of_eq (isQ_add h (isQ_mul isQ_two h5)) (by ring))

/-- **euclid-elements-x-75** (Heiberg X.75). "If from a medial line a medial line be subtracted which is
commensurable in square only with the whole and contains with the whole a medial rectangle, the remainder
is irrational; let it be called second apotome of a medial." -/
def c39 : Prop :=
  ∀ ρ a b : ℝ, 0 < ρ → 0 < b → b < a → Medial ρ a → Medial ρ b → CommSq a b → ¬ CommL a b →
    MedArea ρ (a * b) → ¬ RatLine ρ (a - b)

theorem c39_true : c39 := by
  intro ρ a b hρ hb hba h1 _ h3 _ h5 h
  obtain ⟨-, hs2, hs⟩ := med_char hρ (med_sum hρ h1 hb h3)
  obtain ⟨-, hp2, -⟩ := med_char hρ h5
  have hne : ((a - b) / ρ) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero (sub_ne_zero.mpr hba.ne') hρ.ne')
  exact hs (f1 (v := -(2 * (a * b / ρ ^ 2))) hs2
    (isQ_of_eq (isQ_mul (isQ_pow 2 isQ_two) hp2) (by ring)) (isQ_of_eq h (by ring))
    (by rw [show (a ^ 2 + b ^ 2) / ρ ^ 2 + -(2 * (a * b / ρ ^ 2)) = ((a - b) / ρ) ^ 2 by ring]; exact hne))

/-- **euclid-elements-x-76** (Heiberg X.76). "If from a line a line be subtracted which is incommensurable
in square with the whole and makes with the whole the squares on them added together rational, but the
rectangle contained by them medial, the remainder is irrational; let it be called minor." -/
def c40 : Prop :=
  ∀ ρ a b : ℝ, 0 < ρ → 0 < b → b < a → ¬ CommSq a b → RatArea ρ (a ^ 2 + b ^ 2) →
    MedArea ρ (a * b) → ¬ RatLine ρ (a - b)

theorem c40_true : c40 := by
  intro ρ a b hρ hb hba _ h4 h5 h
  exact (med_char hρ h5).2.2 (isQ_of_eq (isQ_div (isQ_sub h4 h) isQ_two) (by ring))

/-- **euclid-elements-x-77** (Heiberg X.77). "If from a line a line be subtracted which is incommensurable
in square with the whole and makes with the whole the sum of the squares on them medial, but twice the
rectangle contained by them rational, the remainder is irrational; let it be called that which produces
with a rational area a medial whole." -/
def c41 : Prop :=
  ∀ ρ a b : ℝ, 0 < ρ → 0 < b → b < a → ¬ CommSq a b → MedArea ρ (a ^ 2 + b ^ 2) →
    RatArea ρ (2 * (a * b)) → ¬ RatLine ρ (a - b)

theorem c41_true : c41 := by
  intro ρ a b hρ hb hba _ h4 h5 h
  exact (med_char hρ h4).2.2 (isQ_of_eq (isQ_add h h5) (by ring))

/-- **euclid-elements-x-78** (Heiberg X.78). "If from a line a line be subtracted which is incommensurable
in square with the whole and makes with the whole the sum of the squares on them medial, twice the rectangle
contained by them medial, and further the squares on them incommensurable with twice the rectangle, the
remainder is irrational; let it be called that which produces with a medial area a medial whole." -/
def c42 : Prop :=
  ∀ ρ a b : ℝ, 0 < ρ → 0 < b → b < a → ¬ CommSq a b → MedArea ρ (a ^ 2 + b ^ 2) →
    MedArea ρ (2 * (a * b)) → ¬ CommA (a ^ 2 + b ^ 2) (2 * (a * b)) → ¬ RatLine ρ (a - b)

theorem c42_true : c42 := by
  intro ρ a b hρ hb hba _ h4 h5 _ h
  obtain ⟨-, hs2, hs⟩ := med_char hρ h4
  obtain ⟨-, hp2, -⟩ := med_char hρ h5
  have hne : ((a - b) / ρ) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero (sub_ne_zero.mpr hba.ne') hρ.ne')
  exact hs (f1 (v := -(2 * (a * b) / ρ ^ 2)) hs2 (isQ_of_eq hp2 (by ring)) (isQ_of_eq h (by ring))
    (by rw [show (a ^ 2 + b ^ 2) / ρ ^ 2 + -(2 * (a * b) / ρ ^ 2) = ((a - b) / ρ) ^ 2 by ring]; exact hne))

/-- **euclid-elements-x-79** (Heiberg X.79). "To an apotome only one rational line can be annexed which is
commensurable in square only with the whole." -/
def c43 : Prop := ∀ ρ x : ℝ, 0 < ρ → 0 < x → (∃ b, AnnexApo ρ x b) → ∃! b, AnnexApo ρ x b

theorem c43_true : c43 := by
  rintro ρ x hρ hx ⟨b, hb⟩
  refine ⟨b, hb, fun b' hb' => ?_⟩
  obtain ⟨hb0, h1, h2, -, h4⟩ := hb
  obtain ⟨hb0', h1', h2', -, h4'⟩ := hb'
  have hρ0 := hρ.ne'
  have e := core2 (u := (x + b') / ρ) (v := b' / ρ) (u' := (x + b) / ρ) (v' := b / ρ)
    (by positivity) (by positivity) (by positivity) (by positivity) h1' h2' h1 h2
    (nq_mul hρ hb0' h2' h4') (by ring)
  have := (div_left_inj' hρ0).mp e
  linarith

/-- **euclid-elements-x-80** (Heiberg X.80). "To a first apotome of a medial only one medial line can be
annexed which is commensurable in square only with the whole and contains with the whole a rational
rectangle." -/
def c44 : Prop := ∀ ρ x : ℝ, 0 < ρ → 0 < x → (∃ b, AnnexMed1 ρ x b) → ∃! b, AnnexMed1 ρ x b

theorem c44_true : c44 := by
  rintro ρ x hρ hx ⟨b, hb⟩
  refine ⟨b, hb, fun b' hb' => ?_⟩
  obtain ⟨hb0, h1, -, h3, -, h5⟩ := hb
  obtain ⟨hb0', h1', -, h3', -, h5'⟩ := hb'
  have hρ0 := hρ.ne'
  obtain ⟨-, hs2, -⟩ := med_char hρ (med_sum hρ h1 hb0 h3)
  obtain ⟨-, hs2', hsn'⟩ := med_char hρ (med_sum hρ h1' hb0' h3')
  have e := eq_of_f1 hs2' hs2 hsn' (isQ_of_eq (isQ_mul isQ_two (isQ_sub h5' h5)) (by ring))
  exact eq_of_sum hx hb0' hb0 ((div_left_inj' (pow_ne_zero 2 hρ0)).mp e)

/-- **euclid-elements-x-81** (Heiberg X.81). "To a second apotome of a medial only one medial line can be
annexed which is commensurable in square only with the whole and contains with the whole a medial
rectangle." -/
def c45 : Prop := ∀ ρ x : ℝ, 0 < ρ → 0 < x → (∃ b, AnnexMed2 ρ x b) → ∃! b, AnnexMed2 ρ x b

theorem c45_true : c45 := by
  rintro ρ x hρ hx ⟨b, hb⟩
  refine ⟨b, hb, fun b' hb' => ?_⟩
  obtain ⟨hb0, h1, -, h3, -, h5⟩ := hb
  obtain ⟨hb0', h1', -, h3', h4', h5'⟩ := hb'
  have hρ0 := hρ.ne'
  obtain ⟨-, hs2, -⟩ := med_char hρ (med_sum hρ h1 hb0 h3)
  obtain ⟨-, hs2', -⟩ := med_char hρ (med_sum hρ h1' hb0' h3')
  obtain ⟨-, hp2, -⟩ := med_char hρ h5
  obtain ⟨-, hp2', -⟩ := med_char hρ h5'
  have hab := nq_SP (by positivity) hb0' h3' h4'
  have e := core2 (u := ((x + b') ^ 2 + b' ^ 2) / ρ ^ 2) (v := 2 * ((x + b') * b') / ρ ^ 2)
    (u' := ((x + b) ^ 2 + b ^ 2) / ρ ^ 2) (v' := 2 * ((x + b) * b) / ρ ^ 2)
    (by positivity) (by positivity) (by positivity) (by positivity) hs2'
    (isQ_of_eq (isQ_mul (isQ_pow 2 isQ_two) hp2') (by ring)) hs2
    (isQ_of_eq (isQ_mul (isQ_pow 2 isQ_two) hp2) (by ring))
    (nq_prod hs2' (by positivity) (by positivity) (fun h => hab (isQ_of_eq h (by qeqB)))) (by ring)
  exact eq_of_sum hx hb0' hb0 ((div_left_inj' (pow_ne_zero 2 hρ0)).mp e)

/-- **euclid-elements-x-82** (Heiberg X.82). "To a minor line only one line can be annexed which is
incommensurable in square with the whole and makes with the whole the squares on them added together
rational, but twice the rectangle contained by them medial." -/
def c46 : Prop := ∀ ρ x : ℝ, 0 < ρ → 0 < x → (∃ b, AnnexMinor ρ x b) → ∃! b, AnnexMinor ρ x b

theorem c46_true : c46 := by
  rintro ρ x hρ hx ⟨b, hb⟩
  refine ⟨b, hb, fun b' hb' => ?_⟩
  obtain ⟨hb0, -, h1, h2⟩ := hb
  obtain ⟨hb0', -, h1', h2'⟩ := hb'
  have hρ0 := hρ.ne'
  obtain ⟨-, ht2', htn'⟩ := med_char hρ h2'
  obtain ⟨-, ht2, -⟩ := med_char hρ h2
  have e := eq_of_f1 ht2' ht2 htn' (isQ_of_eq (isQ_sub h1' h1) (by ring))
  have := (div_left_inj' (pow_ne_zero 2 hρ0)).mp e
  exact eq_of_prod hx hb0' hb0 (by linarith)

/-- **euclid-elements-x-83** (Heiberg X.83). "To the line which produces with a rational area a medial
whole only one line can be annexed which is incommensurable in square with the whole and makes with the
whole the sum of the squares on them medial, but twice the rectangle contained by them rational." -/
def c47 : Prop := ∀ ρ x : ℝ, 0 < ρ → 0 < x → (∃ b, AnnexRM ρ x b) → ∃! b, AnnexRM ρ x b

theorem c47_true : c47 := by
  rintro ρ x hρ hx ⟨b, hb⟩
  refine ⟨b, hb, fun b' hb' => ?_⟩
  obtain ⟨hb0, -, h1, h2⟩ := hb
  obtain ⟨hb0', -, h1', h2'⟩ := hb'
  have hρ0 := hρ.ne'
  obtain ⟨-, hs2', hsn'⟩ := med_char hρ h1'
  obtain ⟨-, hs2, -⟩ := med_char hρ h1
  have e := eq_of_f1 hs2' hs2 hsn' (isQ_of_eq (isQ_sub h2' h2) (by ring))
  exact eq_of_sum hx hb0' hb0 ((div_left_inj' (pow_ne_zero 2 hρ0)).mp e)

/-- **euclid-elements-x-84** (Heiberg X.84). "To the line which produces with a medial area a medial whole
only one line can be annexed which is incommensurable in square with the whole and makes with the whole the
sum of the squares on them medial, twice the rectangle contained by them medial, and further incommensurable
with the sum of the squares on them." -/
def c48 : Prop := ∀ ρ x : ℝ, 0 < ρ → 0 < x → (∃ b, AnnexMM ρ x b) → ∃! b, AnnexMM ρ x b

theorem c48_true : c48 := by
  rintro ρ x hρ hx ⟨b, hb⟩
  refine ⟨b, hb, fun b' hb' => ?_⟩
  obtain ⟨hb0, -, h1, h2, -⟩ := hb
  obtain ⟨hb0', -, h1', h2', h3'⟩ := hb'
  have hρ0 := hρ.ne'
  obtain ⟨-, hs2', -⟩ := med_char hρ h1'
  obtain ⟨-, hs2, -⟩ := med_char hρ h1
  obtain ⟨-, hp2', -⟩ := med_char hρ h2'
  obtain ⟨-, hp2, -⟩ := med_char hρ h2
  have : (x + b') ^ 2 + b' ^ 2 ≠ 0 := by positivity
  have : (x + b') * b' ≠ 0 := by positivity
  have e := core2 (u := ((x + b') ^ 2 + b' ^ 2) / ρ ^ 2) (v := 2 * ((x + b') * b') / ρ ^ 2)
    (u' := ((x + b) ^ 2 + b ^ 2) / ρ ^ 2) (v' := 2 * ((x + b) * b) / ρ ^ 2)
    (by positivity) (by positivity) (by positivity) (by positivity) hs2' hp2' hs2 hp2
    (nq_prod hs2' (by positivity) (by positivity)
      (fun h => h3' (isQ_of_eq (isQ_div isQ_one h) (by qeqB)))) (by ring)
  exact eq_of_sum hx hb0' hb0 ((div_left_inj' (pow_ne_zero 2 hρ0)).mp e)

/-! ## X.85, X.86: constructions -/

open OldestOpen.Euclid.BookI.Prop43to46Aux in
private lemma apo_grid {S : Set OldestOpen.Euclid.Pt} {O E W : OldestOpen.Euclid.Pt}
    (hO : OldestOpen.Euclid.Constructible S O) (hE : OldestOpen.Euclid.Constructible S E)
    (hW : OldestOpen.Euclid.Constructible S W) (k m : ℕ) :
    OldestOpen.Euclid.Constructible S (O + (k : ℝ) • (E - O) + (m : ℝ) • (W - O)) := by
  induction m with
  | zero =>
    induction k with
    | zero => simpa using hO
    | succ k ih =>
      have ih' : OldestOpen.Euclid.Constructible S (O + (k : ℝ) • (E - O)) := by simpa using ih
      have := C_trans hO hE ih'
      convert this using 1; push_cast; module
  | succ m ih =>
    have := C_trans hO hW ih
    convert this using 1; push_cast; module

private lemma apo_len {S : Set OldestOpen.Euclid.Pt} {O E W : OldestOpen.Euclid.Pt} (hOE : O ≠ E)
    (hO : OldestOpen.Euclid.Constructible S O) (hE : OldestOpen.Euclid.Constructible S E)
    (hW : OldestOpen.Euclid.Constructible S W) (hperp : inner ℝ (E - O) (W - O) = 0)
    (hn : ‖W - O‖ = ‖E - O‖) (k m : ℕ) :
    OldestOpen.Euclid.Constructible S (O + √((k : ℝ) ^ 2 + (m : ℝ) ^ 2) • (E - O)) := by
  refine OldestOpen.Euclid.Constructible.lineCircle hO hE hO (apo_grid hO hE hW k m) hOE ?_ ?_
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

/-- The point at distance `√(k² + m²)·OE` from `O` along the ray `OE` is constructible. -/
private lemma apo_pt (O E : OldestOpen.Euclid.Pt) (hOE : O ≠ E) (k m : ℕ) :
    OldestOpen.Euclid.Constructible {O, E} (O + √((k : ℝ) ^ 2 + (m : ℝ) ^ 2) • (E - O)) := by
  obtain ⟨D, -, hD, -, hOD, -, -, hang, -, -, -⟩ := OldestOpen.Euclid.BookI.Prop46_true O E hOE
  have hO : OldestOpen.Euclid.Constructible {O, E} O := .base (by simp)
  have hE : OldestOpen.Euclid.Constructible {O, E} E := .base (by simp)
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at hang
  have hn : ‖D - O‖ = ‖E - O‖ := by rw [← dist_eq_norm, ← dist_eq_norm, dist_comm D O, hOD, dist_comm]
  exact apo_len hOE hO hE hD hang hn k m

/-- Two such points are at distance `|s - t|·OE`. -/
private lemma apo_dist (O E : OldestOpen.Euclid.Pt) (s t : ℝ) (h : t < s) :
    dist (O + s • (E - O)) (O + t • (E - O)) = (s - t) * dist O E := by
  rw [dist_eq_norm, show O + s • (E - O) - (O + t • (E - O)) = (s - t) • (E - O) by module, norm_smul,
    Real.norm_of_nonneg (by linarith), ← dist_eq_norm, dist_comm]

private lemma apo1 (ρ : ℝ) (hρ : 0 < ρ) : ApoOrd ρ 1 ((3 - √5) * ρ) := by
  have hρ0 := hρ.ne'
  have h5 : Irrational √(5 : ℝ) := by
    have := Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
    simpa using this
  have hs : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √(5 : ℝ) := by positivity
  have hs0' := hs0.ne'
  have hlt : √(5 : ℝ) < 3 := by nlinarith
  refine ⟨3 * ρ, √5 * ρ, 2 * ρ, by positivity, mul_lt_mul_of_pos_right hlt hρ, by positivity,
    ⟨9, ?_⟩, ⟨5, ?_⟩, ⟨9 / 5, ?_⟩, ?_, by ring, ?_, ?_⟩
  · rw [mul_div_assoc, div_self hρ0]; norm_num
  · rw [mul_div_assoc, div_self hρ0, mul_one, hs]; norm_num
  · rw [mul_pow, mul_pow, hs, mul_div_mul_right _ _ (pow_ne_zero 2 hρ0)]; norm_num
  · intro h
    exact nq_of_irr h5 (isQ_of_eq (isQ_div (⟨3, by norm_num⟩ : IsQ 3) h) (by qeqB))
  · rw [mul_pow, mul_pow, mul_pow, hs]; ring
  · show CommL (2 * ρ) (3 * ρ) ∧ CommL (3 * ρ) ρ
    exact ⟨⟨2 / 3, by rw [mul_div_mul_right _ _ hρ0]; norm_num⟩,
      ⟨3, by rw [mul_div_assoc, div_self hρ0, mul_one]; norm_num⟩⟩

private lemma apo2 (ρ : ℝ) (hρ : 0 < ρ) : ApoOrd ρ 2 ((3 * √2 - 4) * ρ) := by
  have hρ0 := hρ.ne'
  have h2 : Irrational √(2 : ℝ) := irrational_sqrt_two
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √(2 : ℝ) := by positivity
  have hs0' := hs0.ne'
  have hlt : (4 : ℝ) < 3 * √2 := by nlinarith
  refine ⟨3 * √2 * ρ, 4 * ρ, √2 * ρ, by positivity, mul_lt_mul_of_pos_right hlt hρ, by positivity,
    ⟨18, ?_⟩, ⟨16, ?_⟩, ⟨18 / 16, ?_⟩, ?_, by ring, ?_, ?_⟩
  · rw [mul_div_assoc, div_self hρ0, mul_one, mul_pow, hs]; norm_num
  · rw [mul_div_assoc, div_self hρ0]; norm_num
  · rw [mul_pow, mul_pow, mul_pow, hs, mul_div_mul_right _ _ (pow_ne_zero 2 hρ0)]; norm_num
  · intro h
    exact nq_of_irr h2 (isQ_of_eq (isQ_mul (⟨4 / 3, by norm_num⟩ : IsQ (4 / 3)) h) (by qeqB))
  · rw [mul_pow, mul_pow, mul_pow, mul_pow, hs]; ring
  · show CommL (√2 * ρ) (3 * √2 * ρ) ∧ CommL (4 * ρ) ρ
    exact ⟨isQ_of_eq (⟨1 / 3, by norm_num⟩ : IsQ (1 / 3)) (by qeqB),
      ⟨4, by rw [mul_div_assoc, div_self hρ0, mul_one]; norm_num⟩⟩

/-- **euclid-elements-x-85** (Heiberg X.85). "To find the first apotome." From the rational line `OE` set out,
two points constructible by straightedge and compass whose distance is a first apotome (relative to `OE`). -/
def c49 : Prop := ∀ O E : OldestOpen.Euclid.Pt, O ≠ E → ∃ R S : OldestOpen.Euclid.Pt,
  OldestOpen.Euclid.Constructible {O, E} R ∧ OldestOpen.Euclid.Constructible {O, E} S ∧
    ApoOrd (dist O E) 1 (dist R S)

theorem c49_true : c49 := by
  intro O E hOE
  have hρ : 0 < dist O E := dist_pos.2 hOE
  refine ⟨_, _, apo_pt O E hOE 3 0, apo_pt O E hOE 2 1, ?_⟩
  have e1 : √(((3 : ℕ) : ℝ) ^ 2 + ((0 : ℕ) : ℝ) ^ 2) = 3 := by
    rw [show ((3 : ℕ) : ℝ) ^ 2 + ((0 : ℕ) : ℝ) ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e2 : √(((2 : ℕ) : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2) = √5 := by norm_num
  have hs : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlt : √(5 : ℝ) < 3 := by nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  rw [e1, e2, apo_dist O E _ _ hlt]
  exact apo1 _ hρ

/-- **euclid-elements-x-86** (Heiberg X.86). "To find the second apotome." From the rational line `OE` set out,
two points constructible by straightedge and compass whose distance is a second apotome (relative to `OE`). -/
def c50 : Prop := ∀ O E : OldestOpen.Euclid.Pt, O ≠ E → ∃ R S : OldestOpen.Euclid.Pt,
  OldestOpen.Euclid.Constructible {O, E} R ∧ OldestOpen.Euclid.Constructible {O, E} S ∧
    ApoOrd (dist O E) 2 (dist R S)

theorem c50_true : c50 := by
  intro O E hOE
  have hρ : 0 < dist O E := dist_pos.2 hOE
  refine ⟨_, _, apo_pt O E hOE 3 3, apo_pt O E hOE 4 0, ?_⟩
  have e1 : √(((3 : ℕ) : ℝ) ^ 2 + ((3 : ℕ) : ℝ) ^ 2) = 3 * √2 := by
    rw [show ((3 : ℕ) : ℝ) ^ 2 + ((3 : ℕ) : ℝ) ^ 2 = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have e2 : √(((4 : ℕ) : ℝ) ^ 2 + ((0 : ℕ) : ℝ) ^ 2) = 4 := by
    rw [show ((4 : ℕ) : ℝ) ^ 2 + ((0 : ℕ) : ℝ) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : (4 : ℝ) < 3 * √2 := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  rw [e1, e2, apo_dist O E _ _ hlt]
  exact apo2 _ hρ

end OldestOpen.Listed.r2u10
