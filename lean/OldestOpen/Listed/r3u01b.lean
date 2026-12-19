import Mathlib

/-!
Unit r3u01, half b: Euclid, Elements X.111 porism - X.115 and XI.1 - XI.19 (claims c26 - c50).

Conventions, Book X.
* Lines and areas are positive reals. `ρ` is the rational line set out (Def. X.3); every notion is relative
  to it. `IsQ r`: `r` is a rational number.
* Commensurable (Def. X.1): the ratio is rational (`CommL` for lines, `CommA` for areas). Commensurable in
  square (Def. X.2): the squares are commensurable (`CommSq`). Bare "commensurable" is in length (Def. X.1).
* Rational line (Def. X.3): commensurable with `ρ` in length or in square only, i.e. `IsQ ((x/ρ)^2)`.
  Rational area (Def. X.4): commensurable with the square on `ρ`. Irrational line: not rational.
* Medial area (X.21): a rectangle contained by rational lines commensurable in square only; medial line: the
  side of a square equal to a medial area.
* `Cond ρ k a b` (k = 1 .. 6) is the condition on the two lines in X.36 - X.41 and, with `a` the whole and
  `b` the part subtracted, in X.73 - X.78: (1) rational, commensurable in square only; (2) medial,
  commensurable in square only, containing a rational rectangle; (3) the same with a medial rectangle;
  (4) incommensurable in square, sum of squares rational, rectangle medial; (5) incommensurable in square, sum
  of squares medial, twice the rectangle rational; (6) incommensurable in square, sum of squares medial, twice
  the rectangle medial and incommensurable with the sum of squares. (X.40, X.41 say "the rectangle" where
  X.77, X.78 say "twice the rectangle"; the two are equivalent for rational, medial and commensurable.)
  `BCls ρ k x` / `ACls ρ k x`: `x` is the medial (k = 0) or the k-th irrational by addition (binomial, first
  and second bimedial, major, side of a rational plus a medial, side of two medials) / by subtraction
  (apotome, first and second apotome of a medial, minor, side producing with a rational area a medial
  whole, side producing with a medial area a medial whole).
* Terms of a binomial `a + b` / of an apotome `a - b` (whole `a`, annex `b`): `Terms ρ a b`, rational lines
  commensurable in square only with `b < a`. Order `k` (Defs. II after X.47, Defs. III after X.84): with
  `d = √(a² - b²)`, `d` commensurable in length with `a` (orders 1-3) or not (4-6), and `a` (orders 1, 4),
  `b` (orders 2, 5) or neither (orders 3, 6) commensurable in length with `ρ`.
* "Applied to a rational line": the square on `r` applied to `x` gives the breadth `r^2 / x`.
* X.115: the lines are those of Euclid's proof, `x₀` the given medial and `xₙ₊₁` the mean proportional
  between `xₙ` and the rational line `ρ`. Two lines are "the same" irrational when they are of the same kind;
  the kind of `xₙ₊₁` is the one Euclid's proof gives it ("its square applied to the rational line makes the
  breadth `xₙ`"), `Kind ρ n`. "The preceding" are the thirteen irrationals (medial, six by addition, six by
  subtraction).

Conventions, Book XI.
* Space is `EuclideanSpace ℝ (Fin 3)`. A straight line is an affine subspace of dimension 1 (produced
  indefinitely, as Euclid produces his lines in these proofs), a plane one of dimension 2.
* Two lines at right angles: they meet and their directions are orthogonal. A line at right angles to a plane
  (XI Def. 3): it meets the plane and makes right angles with every line in the plane (its direction is
  orthogonal to the plane's direction). A plane at right angles to a plane (XI Def. 4): they cut one another
  and every line drawn in the first plane at right angles to the common section is at right angles to the
  second plane. Parallel lines (I Def. 23): in one plane and not meeting. Parallel planes (XI Def. 8): planes
  that do not meet. Planes "cutting one another": distinct and meeting. Two lines "cutting one another":
  distinct and meeting.
* XI.11, XI.12 ("to draw", "to set up"): no straight-edge-and-compass notion of construction exists for
  space here, so the claim is the existence of the line (R6, mechanical reading).
* XI.10 (R8): the angles are equal when the parallel sides point the same way (`SameRay`), as in Euclid's
  figure; with one pair reversed the angles are supplementary.
-/

macro "qeqR3b" : tactic => `(tactic| first | ring1 | (field_simp; done) | (field_simp; ring1))

open Real Module

namespace OldestOpen.Listed.r3u01

namespace Hb

/-! ### Book X definitions -/

/-- `r` is a rational number. -/
def IsQ (r : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = r

/-- Def. X.3: `x` is rational relative to the line `ρ` set out. -/
def RatLine (ρ x : ℝ) : Prop := IsQ ((x / ρ) ^ 2)

/-- Def. X.4: the area `A` is rational. -/
def RatArea (ρ A : ℝ) : Prop := IsQ (A / ρ ^ 2)

/-- Def. X.1: the lines `x`, `y` are commensurable (in length). -/
def CommL (x y : ℝ) : Prop := IsQ (x / y)

/-- Def. X.2: the lines `x`, `y` are commensurable in square. -/
def CommSq (x y : ℝ) : Prop := IsQ (x ^ 2 / y ^ 2)

/-- Def. X.1 for areas. -/
def CommA (A B : ℝ) : Prop := IsQ (A / B)

/-- X.21: a medial area. -/
def MedArea (ρ A : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ RatLine ρ a ∧ RatLine ρ b ∧ CommSq a b ∧ ¬ CommL a b ∧ A = a * b

/-- X.21: a medial line. -/
def Medial (ρ x : ℝ) : Prop := 0 < x ∧ MedArea ρ (x ^ 2)

/-- The six conditions of X.36 - X.41 and X.73 - X.78 on the two lines. -/
def Cond (ρ : ℝ) : ℕ → ℝ → ℝ → Prop
  | 1, a, b => RatLine ρ a ∧ RatLine ρ b ∧ CommSq a b ∧ ¬ CommL a b
  | 2, a, b => Medial ρ a ∧ Medial ρ b ∧ CommSq a b ∧ ¬ CommL a b ∧ RatArea ρ (a * b)
  | 3, a, b => Medial ρ a ∧ Medial ρ b ∧ CommSq a b ∧ ¬ CommL a b ∧ MedArea ρ (a * b)
  | 4, a, b => ¬ CommSq a b ∧ RatArea ρ (a ^ 2 + b ^ 2) ∧ MedArea ρ (a * b)
  | 5, a, b => ¬ CommSq a b ∧ MedArea ρ (a ^ 2 + b ^ 2) ∧ RatArea ρ (2 * (a * b))
  | 6, a, b => ¬ CommSq a b ∧ MedArea ρ (a ^ 2 + b ^ 2) ∧ MedArea ρ (2 * (a * b)) ∧
      ¬ CommA (2 * (a * b)) (a ^ 2 + b ^ 2)
  | _, _, _ => False

/-- The medial (0) and the six irrationals by addition (X.36 - X.41). -/
def BCls (ρ : ℝ) : ℕ → ℝ → Prop
  | 0, x => Medial ρ x
  | k + 1, x => ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Cond ρ (k + 1) a b ∧ x = a + b

/-- The medial (0) and the six irrationals by subtraction (X.73 - X.78). -/
def ACls (ρ : ℝ) : ℕ → ℝ → Prop
  | 0, x => Medial ρ x
  | k + 1, x => ∃ a b : ℝ, 0 < b ∧ b < a ∧ Cond ρ (k + 1) a b ∧ x = a - b

/-- The terms of a binomial `a + b` or of an apotome `a - b`. -/
def Terms (ρ a b : ℝ) : Prop :=
  0 < b ∧ b < a ∧ RatLine ρ a ∧ RatLine ρ b ∧ CommSq a b ∧ ¬ CommL a b

/-- The order condition: `c` "the excess in square is the square on a line commensurable with the greater",
`A` "the greater term is commensurable with the line set out", `B` "the lesser term is". -/
def OrdCond : ℕ → Prop → Prop → Prop → Prop
  | 1, c, A, _ => c ∧ A
  | 2, c, _, B => c ∧ B
  | 3, c, A, B => c ∧ ¬ A ∧ ¬ B
  | 4, c, A, _ => ¬ c ∧ A
  | 5, c, _, B => ¬ c ∧ B
  | 6, c, A, B => ¬ c ∧ ¬ A ∧ ¬ B
  | _, _, _, _ => False

/-- The binomial `a + b` (or apotome `a - b`) is of order `k`. -/
def Ord (ρ : ℝ) (k : ℕ) (a b : ℝ) : Prop :=
  OrdCond k (CommL (Real.sqrt (a ^ 2 - b ^ 2)) a) (CommL a ρ) (CommL b ρ)

/-- X.115: the lines of Euclid's proof, each the mean proportional between the one before and `ρ`. -/
noncomputable def seq (ρ A : ℝ) : ℕ → ℝ
  | 0 => A
  | n + 1 => Real.sqrt (ρ * seq ρ A n)

/-- X.115: the kind of the `n`-th line: kind 0 is the medial; a line is of kind `n + 1` when its square
applied to the rational line makes a breadth of kind `n`. -/
def Kind (ρ : ℝ) : ℕ → ℝ → Prop
  | 0, y => Medial ρ y
  | n + 1, y => 0 < y ∧ Kind ρ n (y ^ 2 / ρ)

/-- `y = u + w` with `u > 0`, `u²`, `w²` rational and `u w` irrational (a binomial or apotome number). -/
def BA (y : ℝ) : Prop := ∃ u w : ℝ, 0 < u ∧ IsQ (u ^ 2) ∧ IsQ (w ^ 2) ∧ ¬ IsQ (u * w) ∧ y = u + w

/-! ### Book XI definitions -/

/-- Space. -/
abbrev Sp := EuclideanSpace ℝ (Fin 3)

/-- A straight line. -/
def IsLine (L : AffineSubspace ℝ Sp) : Prop := finrank ℝ L.direction = 1

/-- A plane. -/
def IsPlane (P : AffineSubspace ℝ Sp) : Prop := finrank ℝ P.direction = 2

/-- Two figures meet. -/
def Meet (L M : AffineSubspace ℝ Sp) : Prop := ∃ p, p ∈ L ∧ p ∈ M

/-- Two lines at right angles to one another. -/
def RightLL (L M : AffineSubspace ℝ Sp) : Prop := Meet L M ∧ L.direction ⟂ M.direction

/-- XI Def. 3: a line at right angles to a plane. -/
def RightLP (L P : AffineSubspace ℝ Sp) : Prop := Meet L P ∧ L.direction ⟂ P.direction

/-- I Def. 23: parallel lines, in one plane and not meeting. -/
def ParL (L M : AffineSubspace ℝ Sp) : Prop :=
  (∃ P, IsPlane P ∧ L ≤ P ∧ M ≤ P) ∧ ¬ Meet L M

/-- XI Def. 8: parallel planes, which do not meet. -/
def ParP (P Q : AffineSubspace ℝ Sp) : Prop := ¬ Meet P Q

/-- Two planes cut one another. -/
def Cut (P Q : AffineSubspace ℝ Sp) : Prop := P ≠ Q ∧ Meet P Q

/-- XI Def. 4: the plane `Q` is at right angles to the plane `P`. -/
def RightPP (Q P : AffineSubspace ℝ Sp) : Prop :=
  Cut Q P ∧ ∀ M, IsLine M → M ≤ Q → RightLL M (Q ⊓ P) → RightLP M P

/-! ### Book X lemmas -/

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
private lemma isQ_four : IsQ 4 := ⟨4, by norm_num⟩
private lemma isQ_zero : IsQ 0 := ⟨0, by norm_num⟩

private lemma isQ_mul_iff {c x : ℝ} (hc : IsQ c) (hc0 : c ≠ 0) : IsQ (c * x) ↔ IsQ x :=
  ⟨fun h => isQ_of_eq (isQ_div h hc) (by field_simp), fun h => isQ_mul hc h⟩

private lemma f1 {u v : ℝ} (hu : IsQ (u ^ 2)) (hv : IsQ (v ^ 2)) (h : IsQ (u + v)) (h0 : u + v ≠ 0) :
    IsQ u := by
  have h1 : IsQ (u - v) := isQ_of_eq (isQ_div (isQ_sub hu hv) h) (by qeqR3b)
  exact isQ_of_eq (isQ_div (isQ_add h h1) isQ_two) (by ring)

private lemma eq_of_f1 {s s' : ℝ} (hs : IsQ (s ^ 2)) (hs' : IsQ (s' ^ 2)) (hn : ¬ IsQ s)
    (hd : IsQ (s - s')) : s = s' := by
  by_contra hne
  exact hn (f1 hs (isQ_of_eq hs' (by ring) : IsQ ((-s') ^ 2)) (isQ_of_eq hd (by ring))
    (fun h => hne (by linarith)))

/-- Uniqueness of the terms of `u - v` with `u², v²` rational and `u v` irrational. -/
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

private lemma med_char {ρ A : ℝ} (hρ : 0 < ρ) (h : MedArea ρ A) :
    0 < A ∧ IsQ ((A / ρ ^ 2) ^ 2) ∧ ¬ IsQ (A / ρ ^ 2) := by
  obtain ⟨a, b, ha, hb, h1, h2, -, h4, rfl⟩ := h
  have hρ0 := hρ.ne'; have hb0 := hb.ne'
  exact ⟨mul_pos ha hb, isQ_of_eq (isQ_mul h1 h2) (by ring),
    fun h => h4 (isQ_of_eq (isQ_div h h2) (by qeqR3b))⟩

private lemma med1 {X : ℝ} (h : MedArea 1 X) : 0 < X ∧ IsQ (X ^ 2) ∧ ¬ IsQ X := by
  obtain ⟨h1, h2, h3⟩ := med_char one_pos h
  simp only [one_pow, div_one] at h2 h3
  exact ⟨h1, h2, h3⟩

private lemma commSq_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    CommSq a b ↔ IsQ ((a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2)) := by
  have ha0 := ha.ne'; have hb0 := hb.ne'
  have hS : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hr : a ^ 2 / b ^ 2 + 1 ≠ 0 := by positivity
  unfold CommSq
  constructor
  · intro h; exact isQ_of_eq (isQ_div (isQ_sub h isQ_one) (isQ_add h isQ_one)) (by qeqR3b)
  · intro h
    have e1 : 1 - (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) = 2 * b ^ 2 / (a ^ 2 + b ^ 2) := by qeqR3b
    have e2 : 1 + (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) = 2 * a ^ 2 / (a ^ 2 + b ^ 2) := by qeqR3b
    have := isQ_div (isQ_add isQ_one h) (isQ_sub isQ_one h)
    rw [e1, e2] at this
    exact isQ_of_eq this (by qeqR3b)

/-! Scaling to the unit line. -/

private lemma rl_s {ρ x : ℝ} : RatLine 1 (x / ρ) ↔ RatLine ρ x := by simp [RatLine]

private lemma cs_s {ρ x y : ℝ} (hρ : 0 < ρ) : CommSq (x / ρ) (y / ρ) ↔ CommSq x y := by
  unfold CommSq
  have := hρ.ne'
  rw [show (x / ρ) ^ 2 / (y / ρ) ^ 2 = x ^ 2 / y ^ 2 by
    rw [div_pow, div_pow, div_div_div_cancel_right₀ (by positivity)]]

private lemma cl_s {ρ x y : ℝ} (hρ : 0 < ρ) : CommL (x / ρ) (y / ρ) ↔ CommL x y := by
  unfold CommL
  rw [div_div_div_cancel_right₀ hρ.ne']

private lemma ra_s {ρ X Y : ℝ} (e : Y = X / ρ ^ 2) : RatArea 1 Y ↔ RatArea ρ X := by
  simp [RatArea, e]

private lemma ma_s {ρ X Y : ℝ} (hρ : 0 < ρ) (e : Y = X / ρ ^ 2) (h : MedArea ρ X) : MedArea 1 Y := by
  obtain ⟨p, q, hp, hq, h1, h2, h3, h4, rfl⟩ := h
  exact ⟨p / ρ, q / ρ, div_pos hp hρ, div_pos hq hρ, rl_s.2 h1, rl_s.2 h2, (cs_s hρ).2 h3,
    fun h => h4 ((cl_s hρ).1 h), by rw [e]; ring⟩

private lemma med_s {ρ x : ℝ} (hρ : 0 < ρ) (h : Medial ρ x) : Medial 1 (x / ρ) :=
  ⟨div_pos h.1 hρ, ma_s hρ (by ring) h.2⟩

private lemma cond_scale {ρ a b : ℝ} (hρ : 0 < ρ) {k : ℕ} (h : Cond ρ k a b) :
    Cond 1 k (a / ρ) (b / ρ) := by
  have e1 : a / ρ * (b / ρ) = a * b / ρ ^ 2 := by ring
  have e2 : (a / ρ) ^ 2 + (b / ρ) ^ 2 = (a ^ 2 + b ^ 2) / ρ ^ 2 := by ring
  have e3 : 2 * (a / ρ * (b / ρ)) = 2 * (a * b) / ρ ^ 2 := by ring
  have e4 : CommA (2 * (a / ρ * (b / ρ))) ((a / ρ) ^ 2 + (b / ρ) ^ 2) ↔
      CommA (2 * (a * b)) (a ^ 2 + b ^ 2) := by
    unfold CommA; rw [e3, e2, div_div_div_cancel_right₀ (by have := hρ.ne'; positivity)]
  match k, h with
  | 1, h =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨rl_s.2 h1, rl_s.2 h2, (cs_s hρ).2 h3, fun h => h4 ((cl_s hρ).1 h)⟩
  | 2, h =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨med_s hρ h1, med_s hρ h2, (cs_s hρ).2 h3, fun h => h4 ((cl_s hρ).1 h), (ra_s e1).2 h5⟩
  | 3, h =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨med_s hρ h1, med_s hρ h2, (cs_s hρ).2 h3, fun h => h4 ((cl_s hρ).1 h), ma_s hρ e1 h5⟩
  | 4, h =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨fun h => h1 ((cs_s hρ).1 h), (ra_s e2).2 h2, ma_s hρ e1 h3⟩
  | 5, h =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨fun h => h1 ((cs_s hρ).1 h), ma_s hρ e2 h2, (ra_s e3).2 h3⟩
  | 6, h =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨fun h => h1 ((cs_s hρ).1 h), ma_s hρ e2 h2, ma_s hρ e3 h3, fun h => h4 (e4.1 h)⟩

/-- The normal form of the six conditions at the unit line: with `u = A² + B²`, `v = 2AB`. -/
private lemma nfA {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {k : ℕ} (h : Cond 1 k A B) :
    1 ≤ k ∧ k ≤ 6 ∧ IsQ ((A ^ 2 + B ^ 2) ^ 2) ∧ IsQ ((2 * (A * B)) ^ 2) ∧
    ¬ IsQ ((A ^ 2 + B ^ 2) * (2 * (A * B))) ∧
    (IsQ (A ^ 2 + B ^ 2) ↔ (k = 1 ∨ k = 4)) ∧ (IsQ (2 * (A * B)) ↔ (k = 2 ∨ k = 5)) ∧
    (IsQ ((A ^ 2 - B ^ 2) / (A ^ 2 + B ^ 2)) ↔ k ≤ 3) := by
  have hA0 := hA.ne'; have hB0 := hB.ne'
  have hu0 : A ^ 2 + B ^ 2 ≠ 0 := by positivity
  have hv0 : 2 * (A * B) ≠ 0 := by positivity
  have rl : ∀ {x : ℝ}, RatLine 1 x → IsQ (x ^ 2) := fun h => isQ_of_eq h (by simp)
  have ml : ∀ {x : ℝ}, Medial 1 x → IsQ ((x ^ 2) ^ 2) ∧ ¬ IsQ (x ^ 2) := fun h =>
    ⟨(med1 h.2).2.1, (med1 h.2).2.2⟩
  have ra : ∀ {x : ℝ}, RatArea 1 x → IsQ x := fun h => isQ_of_eq h (by simp)
  -- `u` from `B²` and the ratio `A²/B²`
  have uB : ∀ (hβ : IsQ ((B ^ 2) ^ 2)) (hβ' : ¬ IsQ (B ^ 2)) (hr : IsQ (A ^ 2 / B ^ 2)),
      IsQ ((A ^ 2 + B ^ 2) ^ 2) ∧ ¬ IsQ (A ^ 2 + B ^ 2) := by
    intro hβ hβ' hr
    have hr1 : A ^ 2 / B ^ 2 + 1 ≠ 0 := by positivity
    exact ⟨isQ_of_eq (isQ_mul hβ (isQ_pow 2 (isQ_add hr isQ_one))) (by field_simp),
      fun h => hβ' (isQ_of_eq (isQ_div h (isQ_add hr isQ_one)) (by field_simp))⟩
  have dq : ∀ (hr : IsQ (A ^ 2 / B ^ 2)), IsQ ((A ^ 2 - B ^ 2) / (A ^ 2 + B ^ 2)) :=
    fun hr => (commSq_iff hA hB).1 hr
  have dn : ∀ (hr : ¬ IsQ (A ^ 2 / B ^ 2)), ¬ IsQ ((A ^ 2 - B ^ 2) / (A ^ 2 + B ^ 2)) :=
    fun hr h => hr ((commSq_iff hA hB).2 h)
  have v2 : ∀ (hp : IsQ ((A * B) ^ 2)), IsQ ((2 * (A * B)) ^ 2) := fun hp =>
    isQ_of_eq (isQ_mul isQ_four hp) (by ring)
  have nv : ∀ (hp : ¬ IsQ (A * B)), ¬ IsQ (2 * (A * B)) := fun hp h =>
    hp (isQ_of_eq (isQ_div h isQ_two) (by ring))
  have nuv_u : ∀ (hu : IsQ (A ^ 2 + B ^ 2)) (hv : ¬ IsQ (2 * (A * B))),
      ¬ IsQ ((A ^ 2 + B ^ 2) * (2 * (A * B))) := fun hu hv h =>
    hv (isQ_of_eq (isQ_div h hu) (by field_simp))
  have nuv_v : ∀ (hv : IsQ (2 * (A * B))) (hu : ¬ IsQ (A ^ 2 + B ^ 2)),
      ¬ IsQ ((A ^ 2 + B ^ 2) * (2 * (A * B))) := fun hv hu h =>
    hu (isQ_of_eq (isQ_div h hv) (by field_simp))
  match k, h with
  | 1, h =>
    obtain ⟨h1, h2, -, h4⟩ := h
    have hα := rl h1; have hβ := rl h2
    have hu : IsQ (A ^ 2 + B ^ 2) := isQ_add hα hβ
    have hv : ¬ IsQ (2 * (A * B)) := fun h => h4 (isQ_of_eq (isQ_div (isQ_div h isQ_two) hβ)
      (by qeqR3b))
    refine ⟨le_rfl, by norm_num, isQ_pow 2 hu,
      isQ_of_eq (isQ_mul isQ_four (isQ_mul hα hβ)) (by ring), nuv_u hu hv,
      iff_of_true hu (by norm_num), iff_of_false hv (by norm_num), iff_of_true ?_ (by norm_num)⟩
    exact isQ_div (isQ_sub hα hβ) hu
  | 2, h =>
    obtain ⟨-, h2, h3, -, h5⟩ := h
    obtain ⟨hu2, hu⟩ := uB (ml h2).1 (ml h2).2 h3
    have hv : IsQ (2 * (A * B)) := isQ_mul isQ_two (ra h5)
    exact ⟨by norm_num, by norm_num, hu2, isQ_pow 2 hv, nuv_v hv hu, iff_of_false hu (by norm_num),
      iff_of_true hv (by norm_num), iff_of_true (dq h3) (by norm_num)⟩
  | 3, h =>
    obtain ⟨-, h2, h3, h4, h5⟩ := h
    obtain ⟨hu2, hu⟩ := uB (ml h2).1 (ml h2).2 h3
    obtain ⟨-, hp2, hp⟩ := med1 h5
    refine ⟨by norm_num, by norm_num, hu2, v2 hp2, ?_, iff_of_false hu (by norm_num),
      iff_of_false (nv hp) (by norm_num), iff_of_true (dq h3) (by norm_num)⟩
    intro h
    have hr1 : A ^ 2 / B ^ 2 + 1 ≠ 0 := by positivity
    exact h4 (isQ_of_eq (isQ_div (isQ_mul (isQ_div h hu2) (isQ_add h3 isQ_one)) isQ_two)
      (by qeqR3b))
  | 4, h =>
    obtain ⟨h1, h2, h3⟩ := h
    have hu := ra h2
    obtain ⟨-, hp2, hp⟩ := med1 h3
    exact ⟨by norm_num, by norm_num, isQ_pow 2 hu, v2 hp2, nuv_u hu (nv hp),
      iff_of_true hu (by norm_num), iff_of_false (nv hp) (by norm_num), iff_of_false (dn h1) (by norm_num)⟩
  | 5, h =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨-, hu2, hu⟩ := med1 h2
    have hv := ra h3
    exact ⟨by norm_num, by norm_num, hu2, isQ_pow 2 hv, nuv_v hv hu, iff_of_false hu (by norm_num),
      iff_of_true hv (by norm_num), iff_of_false (dn h1) (by norm_num)⟩
  | 6, h =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨-, hu2, hu⟩ := med1 h2
    obtain ⟨-, hv2, hv⟩ := med1 h3
    refine ⟨by norm_num, by norm_num, hu2, hv2, ?_, iff_of_false hu (by norm_num),
      iff_of_false hv (by norm_num), iff_of_false (dn h1) (by norm_num)⟩
    intro h
    exact h4 (isQ_of_eq (isQ_div h hu2) (by field_simp))

/-- A medial number `m` (`m²` rational, `m` irrational) is not of the form `u + w`. -/
private lemma med_ne_pair {m u w : ℝ} (hm2 : IsQ (m ^ 2)) (hm : ¬ IsQ m) (hu : IsQ (u ^ 2))
    (hw : IsQ (w ^ 2)) (huw : ¬ IsQ (u * w)) (h : m = u + w) : False := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm isQ_zero
  have hu' : u = m - w := by linarith
  have h1 : IsQ (m * w) :=
    isQ_of_eq (isQ_div (isQ_sub (isQ_add hm2 hw) hu) isQ_two) (by rw [hu']; ring)
  have h2 : IsQ (m * u) := isQ_of_eq (isQ_sub hm2 h1) (by rw [hu']; ring)
  exact huw (isQ_of_eq (isQ_div (isQ_mul h2 h1) hm2) (by field_simp))

/-- An apotome-type line: normal form of `(x/ρ)²`. -/
private lemma acls_nf {ρ x : ℝ} (hρ : 0 < ρ) {k : ℕ} (h : ACls ρ (k + 1) x) :
    ∃ u v d : ℝ, 0 < u ∧ 0 < v ∧ 0 < d ∧ (x / ρ) ^ 2 = u - v ∧ d ^ 2 = u ^ 2 - v ^ 2 ∧
      IsQ (u ^ 2) ∧ IsQ (v ^ 2) ∧ ¬ IsQ (u * v) ∧ k + 1 ≤ 6 ∧
      (IsQ u ↔ (k + 1 = 1 ∨ k + 1 = 4)) ∧ (IsQ v ↔ (k + 1 = 2 ∨ k + 1 = 5)) ∧
      (IsQ (d / u) ↔ k + 1 ≤ 3) := by
  obtain ⟨a, b, hb, hba, hc, rfl⟩ := h
  have hA : 0 < a / ρ := div_pos (hb.trans hba) hρ
  have hB : 0 < b / ρ := div_pos hb hρ
  have hAB : b / ρ < a / ρ := div_lt_div_of_pos_right hba hρ
  obtain ⟨-, h6, h1, h2, h3, h4, h5, h7⟩ := nfA hA hB (cond_scale hρ hc)
  refine ⟨_, _, (a / ρ) ^ 2 - (b / ρ) ^ 2, by positivity, by positivity, by nlinarith, by ring, by ring,
    h1, h2, h3, h6, h4, h5, h7⟩

private lemma not_BA_med {y m : ℝ} (hy : y ^ 2 = m) (hm2 : IsQ (m ^ 2)) (hm : ¬ IsQ m) : ¬ BA y := by
  rintro ⟨u, w, hu, hu2, hw2, -, rfl⟩
  have hc : IsQ (u ^ 2 + w ^ 2) := isQ_add hu2 hw2
  have hc0 : u ^ 2 + w ^ 2 ≠ 0 := by positivity
  apply hm
  refine isQ_of_eq (isQ_div (isQ_sub (isQ_add hm2 (isQ_pow 2 hc)) (isQ_mul isQ_four (isQ_mul hu2 hw2)))
    (isQ_mul isQ_two hc)) ?_
  rw [← hy]; field_simp; ring

private lemma BA_step {y z : ℝ} (hz : z ^ 2 = y) (h : BA z) : BA y := by
  obtain ⟨u, w, hu, hu2, hw2, huw, rfl⟩ := h
  have hc0 : 0 < u ^ 2 + w ^ 2 := by positivity
  refine ⟨u ^ 2 + w ^ 2, 2 * (u * w), hc0, isQ_pow 2 (isQ_add hu2 hw2),
    isQ_of_eq (isQ_mul isQ_four (isQ_mul hu2 hw2)) (by ring), fun h => huw ?_, by rw [← hz]; ring⟩
  have := hc0.ne'
  exact isQ_of_eq (isQ_div h (isQ_mul isQ_two (isQ_add hu2 hw2))) (by field_simp)

/-- The square on any of the thirteen irrationals, applied to the rational line, makes a rational or a
binomial or apotome breadth. -/
private lemma cls_breadth {ρ x : ℝ} (hρ : 0 < ρ) {k : ℕ} (h : BCls ρ k x ∨ ACls ρ k x) :
    IsQ (((x / ρ) ^ 2) ^ 2) ∨ BA ((x / ρ) ^ 2) := by
  match k, h with
  | 0, h =>
    have hm : Medial ρ x := by rcases h with h | h <;> exact h
    left; exact isQ_of_eq (med_char hρ hm.2).2.1 (by ring)
  | k + 1, Or.inl h =>
    obtain ⟨a, b, ha, hb, hc, rfl⟩ := h
    obtain ⟨-, -, h1, h2, h3, -⟩ := nfA (div_pos ha hρ) (div_pos hb hρ) (cond_scale hρ hc)
    exact Or.inr ⟨_, _, by positivity, h1, h2, h3, by ring⟩
  | k + 1, Or.inr h =>
    obtain ⟨a, b, hb, hba, hc, rfl⟩ := h
    obtain ⟨-, -, h1, h2, h3, -⟩ :=
      nfA (div_pos (hb.trans hba) hρ) (div_pos hb hρ) (cond_scale hρ hc)
    exact Or.inr ⟨_, -(2 * (a / ρ * (b / ρ))), by have := hb.trans hba; positivity, h1,
      isQ_of_eq h2 (by ring), fun h => h3 (isQ_of_eq (isQ_neg h) (by ring)), by ring⟩

private lemma kind_char {ρ : ℝ} (hρ : 0 < ρ) : ∀ (n : ℕ) (y : ℝ), Kind ρ n y →
    0 < y ∧ IsQ ((y / ρ) ^ (2 ^ n * 4)) ∧ ¬ IsQ ((y / ρ) ^ (2 ^ n * 2))
  | 0, y, h => by
    obtain ⟨-, h2, h3⟩ := med_char hρ h.2
    exact ⟨h.1, isQ_of_eq h2 (by ring), fun h' => h3 (isQ_of_eq h' (by ring))⟩
  | n + 1, y, h => by
    obtain ⟨hy, h⟩ := h
    obtain ⟨-, h2, h3⟩ := kind_char hρ n _ h
    have e : y ^ 2 / ρ / ρ = (y / ρ) ^ 2 := by ring
    rw [e, ← pow_mul] at h2 h3
    refine ⟨hy, isQ_of_eq h2 (by ring_nf), fun h' => h3 (isQ_of_eq h' (by ring_nf))⟩

private lemma ord_scale {ρ c a b : ℝ} (hcq : IsQ c) (hc : 0 < c) (ha : 0 < a) (k : ℕ) :
    Ord ρ k (c * a) (c * b) ↔ Ord ρ k a b := by
  have e1 : CommL (Real.sqrt ((c * a) ^ 2 - (c * b) ^ 2)) (c * a) =
      CommL (Real.sqrt (a ^ 2 - b ^ 2)) a := by
    unfold CommL; congr 1
    rw [show (c * a) ^ 2 - (c * b) ^ 2 = c ^ 2 * (a ^ 2 - b ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le, mul_div_mul_left _ _ hc.ne']
  have e2 : ∀ x : ℝ, CommL (c * x) ρ = CommL x ρ := fun x =>
    propext (by unfold CommL; rw [mul_div_assoc]; exact isQ_mul_iff hcq hc.ne')
  unfold Ord; rw [e1, e2, e2]

end Hb

open Hb

/-! ### Book X claims -/

/-- **euclid-elements-x-111-por** (Heiberg X.111, porism). "The apotome and the irrationals after it are
neither the same as the medial nor the same as one another." Stated: no line belongs to two of the seven
classes `ACls ρ k` (k = 0 medial, 1 - 6 apotome, first apotome of a medial, second apotome of a medial, minor,
side producing with a rational area a medial whole, side producing with a medial area a medial whole). -/
def c26 : Prop := ∀ ρ : ℝ, 0 < ρ → ∀ (i j : ℕ) (x : ℝ), ACls ρ i x → ACls ρ j x → i = j

theorem c26_true : c26 := by
  intro ρ hρ i j x hi hj
  have medcase : ∀ k, Medial ρ x → ACls ρ (k + 1) x → False := by
    intro k hm hk
    obtain ⟨-, h2, h3⟩ := med_char hρ hm.2
    obtain ⟨u, v, d, -, -, -, he, -, hu2, hv2, huv, -⟩ := acls_nf hρ hk
    exact med_ne_pair (m := (x / ρ) ^ 2) (u := u) (w := -v) (isQ_of_eq h2 (by ring))
      (fun h => h3 (isQ_of_eq h (by ring))) hu2 (isQ_of_eq hv2 (by ring))
      (fun h => huv (isQ_of_eq (isQ_neg h) (by ring))) (by rw [he]; ring)
  match i, j, hi, hj with
  | 0, 0, _, _ => rfl
  | 0, k + 1, hi, hj => exact (medcase k hi hj).elim
  | k + 1, 0, hi, hj => exact (medcase k hj hi).elim
  | i + 1, j + 1, hi, hj =>
    obtain ⟨u, v, d, hu, hv, hd, he, hd2, hu2, hv2, huv, hi6, a1, a2, a3⟩ := acls_nf hρ hi
    obtain ⟨u', v', d', hu', hv', hd', he', hd2', hu2', hv2', -, hj6, b1, b2, b3⟩ := acls_nf hρ hj
    have huu : u = u' := core2 hu hv hu' hv' hu2 hv2 hu2' hv2' huv (he.symm.trans he')
    have hvv : v = v' := by linarith
    subst huu hvv
    have hdd : d = d' := by
      have : d ^ 2 = d' ^ 2 := hd2.trans hd2'.symm
      exact (pow_left_inj₀ hd.le hd'.le (by norm_num)).1 this
    subst hdd
    have c1 := a1.symm.trans b1
    have c2 := a2.symm.trans b2
    have c3 := a3.symm.trans b3
    have hi5 : i ≤ 5 := by omega
    have hj5 : j ≤ 5 := by omega
    interval_cases i <;> interval_cases j <;> simp_all

/-- **euclid-elements-x-112** (Heiberg X.112). "The square on a rational line, applied to the binomial,
produces as breadth an apotome whose terms are commensurable with the terms of the binomial and moreover in
the same ratio; and moreover the apotome so arising will have the same order as the binomial." -/
def c27 : Prop :=
  ∀ ρ r a b : ℝ, 0 < ρ → 0 < r → RatLine ρ r → Terms ρ a b →
    ∃ a' b' : ℝ, Terms ρ a' b' ∧ r ^ 2 / (a + b) = a' - b' ∧ CommL a' a ∧ CommL b' b ∧
      a' / b' = a / b ∧ ∀ k, Ord ρ k a' b' ↔ Ord ρ k a b

/-- **euclid-elements-x-113** (Heiberg X.113). "The square on a rational line, applied to an apotome,
produces as breadth the binomial whose terms are commensurable with the terms of the apotome and in the same
ratio; and moreover the binomial so arising has the same order as the apotome." -/
def c28 : Prop :=
  ∀ ρ r a b : ℝ, 0 < ρ → 0 < r → RatLine ρ r → Terms ρ a b →
    ∃ a' b' : ℝ, Terms ρ a' b' ∧ r ^ 2 / (a - b) = a' + b' ∧ CommL a' a ∧ CommL b' b ∧
      a' / b' = a / b ∧ ∀ k, Ord ρ k a' b' ↔ Ord ρ k a b

private lemma scaled_terms {ρ r a b : ℝ} (hρ : 0 < ρ) (hrr : RatLine ρ r) (hr : 0 < r)
    (h : Terms ρ a b) :
    0 < r ^ 2 / (a ^ 2 - b ^ 2) ∧ IsQ (r ^ 2 / (a ^ 2 - b ^ 2)) ∧
      Terms ρ (r ^ 2 / (a ^ 2 - b ^ 2) * a) (r ^ 2 / (a ^ 2 - b ^ 2) * b) ∧
      CommL (r ^ 2 / (a ^ 2 - b ^ 2) * a) a ∧ CommL (r ^ 2 / (a ^ 2 - b ^ 2) * b) b ∧
      r ^ 2 / (a ^ 2 - b ^ 2) * a / (r ^ 2 / (a ^ 2 - b ^ 2) * b) = a / b ∧
      ∀ k, Ord ρ k (r ^ 2 / (a ^ 2 - b ^ 2) * a) (r ^ 2 / (a ^ 2 - b ^ 2) * b) ↔ Ord ρ k a b := by
  obtain ⟨hb, hba, ha', hb', hs, hn⟩ := h
  have ha : 0 < a := hb.trans hba
  have hd : 0 < a ^ 2 - b ^ 2 := by nlinarith
  set c := r ^ 2 / (a ^ 2 - b ^ 2) with hc_def
  have hc : 0 < c := by positivity
  have hρ0 := hρ.ne'; have ha0 := ha.ne'; have hb0 := hb.ne'; have hd0 := hd.ne'; have hc0 := hc.ne'
  have hcq : IsQ c := by
    refine isQ_of_eq (isQ_div hrr (isQ_sub ha' hb')) ?_
    rw [hc_def, div_pow, div_pow, div_pow, ← sub_div, div_div_div_cancel_right₀ (by positivity)]
  refine ⟨hc, hcq, ⟨by positivity, by nlinarith, isQ_of_eq (isQ_mul (isQ_pow 2 hcq) ha') (by ring),
    isQ_of_eq (isQ_mul (isQ_pow 2 hcq) hb') (by ring), isQ_of_eq hs (by field_simp),
    fun h => hn (isQ_of_eq h (by field_simp))⟩, isQ_of_eq hcq (by field_simp),
    isQ_of_eq hcq (by field_simp), by field_simp, fun k => ord_scale hcq hc ha k⟩

theorem c27_true : c27 := by
  intro ρ r a b hρ hr hrr h
  obtain ⟨hc, -, h1, h2, h3, h4, h5⟩ := scaled_terms hρ hrr hr h
  obtain ⟨hb, hba, -⟩ := h
  have hd : 0 < a ^ 2 - b ^ 2 := by nlinarith
  refine ⟨_, _, h1, ?_, h2, h3, h4, h5⟩
  have : a + b ≠ 0 := by linarith
  field_simp; ring

theorem c28_true : c28 := by
  intro ρ r a b hρ hr hrr h
  obtain ⟨hc, -, h1, h2, h3, h4, h5⟩ := scaled_terms hρ hrr hr h
  obtain ⟨hb, hba, -⟩ := h
  have hd : 0 < a ^ 2 - b ^ 2 := by nlinarith
  refine ⟨_, _, h1, ?_, h2, h3, h4, h5⟩
  have : a - b ≠ 0 := by linarith
  have : a ^ 2 - b ^ 2 ≠ 0 := hd.ne'
  field_simp; ring

/-- **euclid-elements-x-114** (Heiberg X.114). "If an area be contained by an apotome and the binomial whose
terms are commensurable with the terms of the apotome and in the same ratio, the side of the square equal to
the area is rational." -/
def c29 : Prop :=
  ∀ ρ a b a' b' : ℝ, 0 < ρ → Terms ρ a b → Terms ρ a' b' → CommL a' a → CommL b' b →
    a' / b' = a / b → RatLine ρ (Real.sqrt ((a - b) * (a' + b')))

theorem c29_true : c29 := by
  rintro ρ a b a' b' hρ ⟨hb, hba, ha', hb', -⟩ ⟨hb2, hba2, -⟩ hca _ hr
  have ha : 0 < a := hb.trans hba
  have ha2 : 0 < a' := hb2.trans hba2
  have hρ0 := hρ.ne'; have ha0 := ha.ne'; have hb0 := hb.ne'; have hb20 := hb2.ne'
  have e : b' = a' / a * b := by
    field_simp at hr; field_simp; linarith
  have hX : 0 ≤ (a - b) * (a' + b') := by nlinarith
  unfold RatLine
  rw [div_pow, Real.sq_sqrt hX, e]
  refine isQ_of_eq (isQ_mul hca (isQ_sub ha' hb')) ?_
  field_simp; ring

/-- **euclid-elements-x-114-por** (Heiberg X.114, porism). "And it has become manifest to us through this
also that it is possible for a rational area to be contained by irrational straight lines." -/
def c30 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ¬ RatLine ρ x ∧ ¬ RatLine ρ y ∧ RatArea ρ (x * y)

theorem c30_true : c30 := by
  intro ρ hρ
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hirr : ¬ IsQ (Real.sqrt 2) := fun ⟨q, hq⟩ => irrational_sqrt_two ⟨q, hq⟩
  have hρ0 := hρ.ne'
  refine ⟨ρ * (Real.sqrt 2 - 1), ρ * (Real.sqrt 2 + 1), by nlinarith, by positivity, ?_, ?_, ?_⟩
  · intro h
    unfold RatLine at h
    rw [show (ρ * (Real.sqrt 2 - 1) / ρ) ^ 2 = 3 - 2 * Real.sqrt 2 by
      rw [mul_div_cancel_left₀ _ hρ0]; linear_combination h2] at h
    exact hirr (isQ_of_eq (isQ_div (isQ_sub (⟨3, by norm_num⟩ : IsQ 3) h) isQ_two) (by ring))
  · intro h
    unfold RatLine at h
    rw [show (ρ * (Real.sqrt 2 + 1) / ρ) ^ 2 = 3 + 2 * Real.sqrt 2 by
      rw [mul_div_cancel_left₀ _ hρ0]; linear_combination h2] at h
    exact hirr (isQ_of_eq (isQ_div (isQ_sub h (⟨3, by norm_num⟩ : IsQ 3)) isQ_two) (by ring))
  · unfold RatArea
    rw [show ρ * (Real.sqrt 2 - 1) * (ρ * (Real.sqrt 2 + 1)) / ρ ^ 2 = Real.sqrt 2 ^ 2 - 1 by
      field_simp; ring, h2]
    exact isQ_of_eq isQ_one (by norm_num)

/-- **euclid-elements-x-115** (Heiberg X.115). "From a medial line there arise irrational lines infinite in
number, and none of them is the same as any of the preceding." Stated for the lines of Euclid's proof
(`seq ρ A`): every one is irrational; the `n`-th is of kind `n`; lines of different kinds are never the same
(so the lines are infinitely many and of infinitely many kinds); and none after the given medial is any of
the thirteen preceding irrationals. -/
def c31 : Prop :=
  ∀ ρ A : ℝ, 0 < ρ → Medial ρ A →
    (∀ n, ¬ RatLine ρ (seq ρ A n)) ∧ (∀ n, Kind ρ n (seq ρ A n)) ∧
    (∀ m n y, Kind ρ m y → Kind ρ n y → m = n) ∧
    (∀ n, 1 ≤ n → ∀ k, ¬ BCls ρ k (seq ρ A n) ∧ ¬ ACls ρ k (seq ρ A n))

theorem c31_true : c31 := by
  intro ρ A hρ hA
  have hρ0 := hρ.ne'
  have pos : ∀ n, 0 < seq ρ A n := by
    intro n; induction n with
    | zero => exact hA.1
    | succ n ih => exact Real.sqrt_pos.2 (mul_pos hρ ih)
  have sq : ∀ n, seq ρ A (n + 1) ^ 2 = ρ * seq ρ A n := fun n =>
    Real.sq_sqrt (mul_pos hρ (pos n)).le
  have ystep : ∀ n, (seq ρ A (n + 1) / ρ) ^ 2 = seq ρ A n / ρ := by
    intro n; rw [div_pow, sq]; field_simp
  have inv : ∀ n, ¬ IsQ ((seq ρ A n / ρ) ^ 2) ∧ ¬ BA (seq ρ A n / ρ) := by
    intro n; induction n with
    | zero =>
      obtain ⟨-, h2, h3⟩ := med_char hρ hA.2
      have e : (seq ρ A 0 / ρ) ^ 2 = A ^ 2 / ρ ^ 2 := by simp [seq, div_pow]
      exact ⟨by rw [e]; exact h3, not_BA_med e h2 h3⟩
    | succ n ih =>
      refine ⟨fun h => ih.1 (isQ_pow 2 (by rw [ystep] at h; exact h)), fun h => ih.2 (BA_step (ystep n) h)⟩
  refine ⟨fun n => (inv n).1, ?_, ?_, ?_⟩
  · intro n; induction n with
    | zero => exact hA
    | succ n ih =>
      refine ⟨pos (n + 1), ?_⟩
      rw [sq, mul_div_cancel_left₀ _ hρ0]; exact ih
  · intro m n y hm hn
    have key : ∀ m n, m < n → Kind ρ m y → Kind ρ n y → False := by
      intro m n hlt hm hn
      obtain ⟨-, h1, -⟩ := kind_char hρ m y hm
      obtain ⟨-, -, h2⟩ := kind_char hρ n y hn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      apply h2
      rw [show 2 ^ (m + d + 1) * 2 = (2 ^ m * 4) * 2 ^ d by ring, pow_mul]
      exact isQ_pow _ h1
    rcases lt_trichotomy m n with h | h | h
    · exact (key m n h hm hn).elim
    · exact h
    · exact (key n m h hn hm).elim
  · intro n hn k
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hb : ∀ h : BCls ρ k (seq ρ A (n + 1)) ∨ ACls ρ k (seq ρ A (n + 1)), False := by
      intro h
      rcases cls_breadth hρ h with h | h
      · rw [ystep] at h; exact (inv n).1 h
      · rw [ystep] at h; exact (inv n).2 h
    exact ⟨fun h => hb (Or.inl h), fun h => hb (Or.inr h)⟩

/-! ### Book XI lemmas -/

namespace Hb

private lemma fr3 : finrank ℝ Sp = 3 := finrank_euclideanSpace_fin

private lemma fr_orth (K : Submodule ℝ Sp) : finrank ℝ K + finrank ℝ Kᗮ = 3 := by
  rw [Submodule.finrank_add_finrank_orthogonal, fr3]

private lemma pt_of {L : AffineSubspace ℝ Sp} (h : 0 < finrank ℝ L.direction) : ∃ p, p ∈ L := by
  have hne : L ≠ ⊥ := by
    rintro rfl; rw [AffineSubspace.direction_bot, finrank_bot] at h; exact lt_irrefl 0 h
  exact (AffineSubspace.nonempty_iff_ne_bot L).2 hne

private lemma vec_of {K : Submodule ℝ Sp} (h : 0 < finrank ℝ K) : ∃ v ∈ K, v ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (by rintro rfl; rw [finrank_bot] at h; exact lt_irrefl 0 h)

private lemma ptL {L : AffineSubspace ℝ Sp} (h : IsLine L) : ∃ p, p ∈ L :=
  pt_of (by rw [h]; norm_num)

private lemma ptP {L : AffineSubspace ℝ Sp} (h : IsPlane L) : ∃ p, p ∈ L :=
  pt_of (by rw [h]; norm_num)

private lemma eq_span {K : Submodule ℝ Sp} (h : finrank ℝ K = 1) {v : Sp} (hv : v ∈ K) (h0 : v ≠ 0) :
    K = ℝ ∙ v :=
  (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
    (by rw [finrank_span_singleton h0, h])).symm

private lemma le_of_two {L M : AffineSubspace ℝ Sp} (hL : IsLine L) {p q : Sp} (hpL : p ∈ L)
    (hqL : q ∈ L) (hpq : p ≠ q) (hpM : p ∈ M) (hqM : q ∈ M) : L ≤ M := by
  have hv : q -ᵥ p ∈ L.direction := AffineSubspace.vsub_mem_direction hqL hpL
  have hs := eq_span hL hv (vsub_ne_zero.2 hpq.symm)
  intro r hr
  have hr' : r -ᵥ p ∈ L.direction := AffineSubspace.vsub_mem_direction hr hpL
  rw [hs, Submodule.mem_span_singleton] at hr'
  obtain ⟨t, ht⟩ := hr'
  have : r -ᵥ p ∈ M.direction :=
    ht ▸ Submodule.smul_mem _ t (AffineSubspace.vsub_mem_direction hqM hpM)
  rw [← vsub_vadd r p]; exact AffineSubspace.vadd_mem_of_mem_direction this hpM

private lemma inf_bot {K₁ K₂ : Submodule ℝ Sp} (h1 : finrank ℝ K₁ = 1) (h2 : finrank ℝ K₂ = 1)
    (hne : K₁ ≠ K₂) : K₁ ⊓ K₂ = ⊥ := by
  by_contra hb
  have hpos : 0 < finrank ℝ ↥(K₁ ⊓ K₂) :=
    Nat.pos_of_ne_zero (fun e => hb (Submodule.finrank_eq_zero.1 e))
  have m1 := Submodule.finrank_mono (inf_le_left : K₁ ⊓ K₂ ≤ K₁)
  have m2 := Submodule.finrank_mono (inf_le_right : K₁ ⊓ K₂ ≤ K₂)
  have e1 : K₁ ⊓ K₂ = K₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  have e2 : K₁ ⊓ K₂ = K₂ := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
  exact hne (e1.symm.trans e2)

private lemma sup_eq_plane {L₁ L₂ P : AffineSubspace ℝ Sp} (h1 : IsLine L₁) (h2 : IsLine L₂)
    (hne : L₁ ≠ L₂) (hm : Meet L₁ L₂) (hP : IsPlane P) (hl1 : L₁ ≤ P) (hl2 : L₂ ≤ P) :
    L₁.direction ⊔ L₂.direction = P.direction := by
  obtain ⟨o, ho1, ho2⟩ := hm
  have hd : L₁.direction ≠ L₂.direction := fun e =>
    hne (AffineSubspace.ext_of_direction_eq e ⟨o, ho1, ho2⟩)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq L₁.direction L₂.direction
  rw [inf_bot h1 h2 hd, finrank_bot] at hs
  unfold IsLine at h1 h2; unfold IsPlane at hP
  exact Submodule.eq_of_le_of_finrank_eq
    (sup_le (AffineSubspace.direction_le hl1) (AffineSubspace.direction_le hl2)) (by omega)

private lemma plane_of_ncol {a b c : Sp} (h : ¬ Collinear ℝ {a, b, c}) :
    IsPlane (affineSpan ℝ {a, b, c}) := by
  have hi := affineIndependent_iff_not_collinear_set.2 h
  have := hi.finrank_vectorSpan (n := 2) (by simp)
  have hr : Set.range ![a, b, c] = {a, b, c} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  unfold IsPlane; rw [direction_affineSpan, ← hr]; exact this

private lemma par_dir {L M : AffineSubspace ℝ Sp} (hL : IsLine L) (hM : IsLine M) (h : ParL L M) :
    L.direction = M.direction := by
  obtain ⟨⟨P, hP, hLP, hMP⟩, hn⟩ := h
  by_contra hd
  have hs := Submodule.finrank_sup_add_finrank_inf_eq L.direction M.direction
  rw [inf_bot hL hM hd, finrank_bot] at hs
  have he : L.direction ⊔ M.direction = P.direction := by
    unfold IsLine at hL hM; unfold IsPlane at hP
    exact Submodule.eq_of_le_of_finrank_eq
      (sup_le (AffineSubspace.direction_le hLP) (AffineSubspace.direction_le hMP)) (by omega)
  obtain ⟨p, hp⟩ := ptL hL; obtain ⟨q, hq⟩ := ptL hM
  have hqp : q -ᵥ p ∈ L.direction ⊔ M.direction :=
    he ▸ AffineSubspace.vsub_mem_direction (hMP hq) (hLP hp)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hqp
  refine hn ⟨y +ᵥ p, AffineSubspace.vadd_mem_of_mem_direction hy hp, ?_⟩
  have e : y +ᵥ p = (-z) +ᵥ q := by
    have : y = q -ᵥ p - z := by rw [← hyz]; abel
    rw [this, vadd_eq_add, vadd_eq_add, vsub_eq_sub]; abel
  rw [e]; exact AffineSubspace.vadd_mem_of_mem_direction (M.direction.neg_mem hz) hq

private lemma par_of_dir {L M : AffineSubspace ℝ Sp} (hL : IsLine L) (hM : IsLine M)
    (hd : L.direction = M.direction) (hne : L ≠ M) : ParL L M := by
  refine ⟨?_, fun ⟨r, hr1, hr2⟩ => hne (AffineSubspace.ext_of_direction_eq hd ⟨r, hr1, hr2⟩)⟩
  obtain ⟨o, ho⟩ := ptL hL; obtain ⟨p, hp⟩ := ptL hM
  obtain ⟨v, hv, hv0⟩ := vec_of (K := L.direction) (by rw [hL]; norm_num)
  have hpL : p ∉ L := fun h => hne (AffineSubspace.ext_of_direction_eq hd ⟨p, h, hp⟩)
  have hoo : o ≠ v +ᵥ o := by intro h; apply hv0; simpa using h
  have hvL : v +ᵥ o ∈ L := AffineSubspace.vadd_mem_of_mem_direction hv ho
  have hncol : ¬ Collinear ℝ {o, v +ᵥ o, p} := by
    intro hc
    exact hpL ((affineSpan_pair_le_of_mem_of_mem ho hvL)
      (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hoo))
  have hoP : o ∈ affineSpan ℝ {o, v +ᵥ o, p} := mem_affineSpan ℝ (by simp)
  have hvP : v +ᵥ o ∈ affineSpan ℝ {o, v +ᵥ o, p} := mem_affineSpan ℝ (by simp)
  have hpP : p ∈ affineSpan ℝ {o, v +ᵥ o, p} := mem_affineSpan ℝ (by simp)
  have hvd : v ∈ (affineSpan ℝ {o, v +ᵥ o, p}).direction := by
    simpa using AffineSubspace.vsub_mem_direction hvP hoP
  have hpp : p ≠ v +ᵥ p := by intro h; apply hv0; simpa using h
  exact ⟨_, plane_of_ncol hncol, le_of_two hL ho hvL hoo hoP hvP,
    le_of_two hM hp (AffineSubspace.vadd_mem_of_mem_direction (hd ▸ hv) hp) hpp hpP
      (AffineSubspace.vadd_mem_of_mem_direction hvd hpP)⟩

private lemma inter_line {P Q : AffineSubspace ℝ Sp} (hP : IsPlane P) (hQ : IsPlane Q) (hne : P ≠ Q)
    (hm : Meet P Q) : IsLine (P ⊓ Q) := by
  obtain ⟨o, hoP, hoQ⟩ := hm
  unfold IsLine; rw [AffineSubspace.direction_inf_of_mem_inf (⟨hoP, hoQ⟩ : o ∈ P ⊓ Q)]
  unfold IsPlane at hP hQ
  have hs := Submodule.finrank_sup_add_finrank_inf_eq P.direction Q.direction
  have h3 : finrank ℝ ↥(P.direction ⊔ Q.direction) ≤ 3 := (Submodule.finrank_le _).trans_eq fr3
  have h2 : finrank ℝ ↥(P.direction ⊔ Q.direction) ≠ 2 := by
    intro e
    have e1 := Submodule.eq_of_le_of_finrank_eq (le_sup_left : P.direction ≤ _) (by rw [hP, e])
    have e2 := Submodule.eq_of_le_of_finrank_eq (le_sup_right : Q.direction ≤ _) (by rw [hQ, e])
    exact hne (AffineSubspace.ext_of_direction_eq (e1.trans e2.symm) ⟨o, hoP, hoQ⟩)
  have h2' := Submodule.finrank_mono (le_sup_left : P.direction ≤ P.direction ⊔ Q.direction)
  omega

private lemma meet_of_ortho {L P : AffineSubspace ℝ Sp} (hL : IsLine L) (hP : IsPlane P)
    (h : L.direction ⟂ P.direction) : Meet L P := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq L.direction P.direction
  rw [h.disjoint.eq_bot, finrank_bot] at hs
  have ht : L.direction ⊔ P.direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [fr3]; unfold IsLine at hL; unfold IsPlane at hP; omega)
  obtain ⟨p, hp⟩ := ptL hL; obtain ⟨q, hq⟩ := ptP hP
  obtain ⟨r, hr1, hr2⟩ :=
    AffineSubspace.inter_nonempty_of_nonempty_of_sup_direction_eq_top ⟨p, hp⟩ ⟨q, hq⟩ ht
  exact ⟨r, hr1, hr2⟩

private lemma dir_eq_orth {L P : AffineSubspace ℝ Sp} (hL : IsLine L) (hP : IsPlane P)
    (h : L.direction ⟂ P.direction) : L.direction = P.directionᗮ := by
  have := fr_orth P.direction
  unfold IsLine at hL; unfold IsPlane at hP
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.isOrtho_iff_le.1 h) (by omega)

private lemma plane_eq_orth {L P : AffineSubspace ℝ Sp} (hL : IsLine L) (hP : IsPlane P)
    (h : L.direction ⟂ P.direction) : P.direction = L.directionᗮ := by
  have := fr_orth L.direction
  unfold IsLine at hL; unfold IsPlane at hP
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.isOrtho_iff_le.1 h.symm) (by omega)

private lemma par_planes_dir {P Q : AffineSubspace ℝ Sp} (hP : IsPlane P) (hQ : IsPlane Q)
    (h : ParP P Q) : P.direction = Q.direction := by
  by_contra hne
  obtain ⟨p, hp⟩ := ptP hP; obtain ⟨q, hq⟩ := ptP hQ
  unfold IsPlane at hP hQ
  have hs := Submodule.finrank_sup_add_finrank_inf_eq P.direction Q.direction
  have h3 : finrank ℝ ↥(P.direction ⊔ Q.direction) ≤ 3 := (Submodule.finrank_le _).trans_eq fr3
  have h2 : finrank ℝ ↥(P.direction ⊔ Q.direction) ≠ 2 := by
    intro e
    exact hne ((Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [hP, e])).trans
      (Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [hQ, e])).symm)
  have h2' := Submodule.finrank_mono (le_sup_left : P.direction ≤ P.direction ⊔ Q.direction)
  have ht : P.direction ⊔ Q.direction = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [fr3]; omega)
  obtain ⟨r, h1, h2⟩ :=
    AffineSubspace.inter_nonempty_of_nonempty_of_sup_direction_eq_top ⟨p, hp⟩ ⟨q, hq⟩ ht
  exact h ⟨r, h1, h2⟩

private lemma perp_through {P : AffineSubspace ℝ Sp} (hP : IsPlane P) (x : Sp) :
    ∃ L, IsLine L ∧ x ∈ L ∧ RightLP L P := by
  have hL : IsLine (AffineSubspace.mk' x P.directionᗮ) := by
    have := fr_orth P.direction
    unfold IsLine; unfold IsPlane at hP; rw [AffineSubspace.direction_mk']; omega
  have ho : (AffineSubspace.mk' x P.directionᗮ).direction ⟂ P.direction := by
    rw [AffineSubspace.direction_mk']; exact Submodule.isOrtho_orthogonal_left _
  exact ⟨_, hL, AffineSubspace.self_mem_mk' _ _, meet_of_ortho hL hP ho, ho⟩

/-- In a plane at right angles to `P`, the normal direction of `P` lies. -/
private lemma normal_le {Q P : AffineSubspace ℝ Sp} (hQ : IsPlane Q) (hP : IsPlane P)
    (h : RightPP Q P) : P.directionᗮ ≤ Q.direction := by
  obtain ⟨hcut, hall⟩ := h
  have hT := inter_line hQ hP hcut.1 hcut.2
  obtain ⟨o, hoQ, hoP⟩ := hcut.2
  have hoT : o ∈ Q ⊓ P := ⟨hoQ, hoP⟩
  have hs := Submodule.finrank_sup_add_finrank_inf_eq Q.direction (Q ⊓ P).directionᗮ
  have h3 : finrank ℝ ↥(Q.direction ⊔ (Q ⊓ P).directionᗮ) ≤ 3 := (Submodule.finrank_le _).trans_eq fr3
  have ho := fr_orth (Q ⊓ P).direction
  unfold IsLine at hT; unfold IsPlane at hQ hP
  obtain ⟨w, hwK, hw0⟩ := vec_of (K := Q.direction ⊓ (Q ⊓ P).directionᗮ) (by omega)
  have hwQ : w ∈ Q.direction := hwK.1
  have hwT : w ∈ (Q ⊓ P).directionᗮ := hwK.2
  have hML : IsLine (AffineSubspace.mk' o (ℝ ∙ w)) := by
    unfold IsLine; rw [AffineSubspace.direction_mk']; exact finrank_span_singleton hw0
  have hMQ : AffineSubspace.mk' o (ℝ ∙ w) ≤ Q := by
    intro r hr
    rw [AffineSubspace.mem_mk'] at hr
    rw [← vsub_vadd r o]
    exact AffineSubspace.vadd_mem_of_mem_direction
      ((Submodule.span_singleton_le_iff_mem _ _).2 hwQ hr) hoQ
  have hRL : RightLL (AffineSubspace.mk' o (ℝ ∙ w)) (Q ⊓ P) :=
    ⟨⟨o, AffineSubspace.self_mem_mk' _ _, hoT⟩, by
      rw [AffineSubspace.direction_mk']
      exact Submodule.isOrtho_iff_le.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hwT)⟩
  have hR := (hall _ hML hMQ hRL).2
  rw [AffineSubspace.direction_mk'] at hR
  have he : ℝ ∙ w = P.directionᗮ := by
    have := fr_orth P.direction
    exact Submodule.eq_of_le_of_finrank_eq (Submodule.isOrtho_iff_le.1 hR)
      (by rw [finrank_span_singleton hw0]; omega)
  rw [← he]; exact (Submodule.span_singleton_le_iff_mem _ _).2 hwQ

end Hb

/-! ### Book XI claims -/

/-- **euclid-elements-xi-1** (Heiberg XI.1). "A part of a straight line cannot be in the plane of reference
and a part in a plane more elevated." Stated: if a part (a segment) of a straight line lies in a plane, the
whole line lies in it. -/
def c32 : Prop :=
  ∀ (L P : AffineSubspace ℝ Sp) (p q : Sp), IsLine L → IsPlane P → p ≠ q →
    segment ℝ p q ⊆ (L : Set Sp) → segment ℝ p q ⊆ (P : Set Sp) → (L : Set Sp) ⊆ P

theorem c32_true : c32 := by
  intro L P p q hL _ hpq hsL hsP
  have := le_of_two hL (hsL (left_mem_segment ℝ p q)) (hsL (right_mem_segment ℝ p q)) hpq
    (hsP (left_mem_segment ℝ p q)) (hsP (right_mem_segment ℝ p q))
  exact fun x hx => this hx

/-- **euclid-elements-xi-2** (Heiberg XI.2). "If two straight lines cut one another, they are in one plane,
and every triangle is in one plane." -/
def c33 : Prop :=
  (∀ L M : AffineSubspace ℝ Sp, IsLine L → IsLine M → L ≠ M → Meet L M →
    ∃ P, IsPlane P ∧ L ≤ P ∧ M ≤ P) ∧
  (∀ a b c : Sp, ¬ Collinear ℝ {a, b, c} →
    ∃ P : AffineSubspace ℝ Sp, IsPlane P ∧ convexHull ℝ {a, b, c} ⊆ (P : Set Sp))

theorem c33_true : c33 := by
  refine ⟨?_, fun a b c h => ⟨_, plane_of_ncol h, convexHull_subset_affineSpan _⟩⟩
  intro L M hL hM hne ⟨o, hoL, hoM⟩
  obtain ⟨v, hv, hv0⟩ := vec_of (K := L.direction) (by rw [hL]; norm_num)
  obtain ⟨w, hw, hw0⟩ := vec_of (K := M.direction) (by rw [hM]; norm_num)
  have hpL : v +ᵥ o ∈ L := AffineSubspace.vadd_mem_of_mem_direction hv hoL
  have hqM : w +ᵥ o ∈ M := AffineSubspace.vadd_mem_of_mem_direction hw hoM
  have hop : o ≠ v +ᵥ o := by intro h; apply hv0; simpa using h
  have hoq : o ≠ w +ᵥ o := by intro h; apply hw0; simpa using h
  have hncol : ¬ Collinear ℝ {o, v +ᵥ o, w +ᵥ o} := by
    intro hc
    have hqL : w +ᵥ o ∈ L := (affineSpan_pair_le_of_mem_of_mem hoL hpL)
      (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hop)
    have hML : M ≤ L := le_of_two hM hoM hqM hoq hoL hqL
    exact hne (AffineSubspace.ext_of_direction_eq
      (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hML)
        (by rw [show finrank ℝ M.direction = 1 from hM, show finrank ℝ L.direction = 1 from hL])).symm
      ⟨o, hoL, hoM⟩)
  exact ⟨_, plane_of_ncol hncol, le_of_two hL hoL hpL hop (mem_affineSpan ℝ (by simp))
    (mem_affineSpan ℝ (by simp)), le_of_two hM hoM hqM hoq (mem_affineSpan ℝ (by simp))
    (mem_affineSpan ℝ (by simp))⟩

/-- **euclid-elements-xi-3** (Heiberg XI.3). "If two planes cut one another, their common section is a
straight line." -/
def c34 : Prop :=
  ∀ P Q : AffineSubspace ℝ Sp, IsPlane P → IsPlane Q → Cut P Q → IsLine (P ⊓ Q)

theorem c34_true : c34 := fun _ _ hP hQ h => inter_line hP hQ h.1 h.2

/-- **euclid-elements-xi-4** (Heiberg XI.4). "If a straight line be set up at right angles to two straight
lines which cut one another, at their common point of section, it will also be at right angles to the plane
through them." -/
def c35 : Prop :=
  ∀ (L M N : AffineSubspace ℝ Sp) (o : Sp), IsLine L → IsLine M → IsLine N → L ≠ M →
    o ∈ L → o ∈ M → o ∈ N → N.direction ⟂ L.direction → N.direction ⟂ M.direction →
    ∀ P, IsPlane P → L ≤ P → M ≤ P → RightLP N P

theorem c35_true : c35 := by
  intro L M N o hL hM hN hne hoL hoM hoN h1 h2 P hP hLP hMP
  rw [RightLP, ← sup_eq_plane hL hM hne ⟨o, hoL, hoM⟩ hP hLP hMP]
  exact ⟨⟨o, hoN, hLP hoL⟩, Submodule.isOrtho_sup_right.2 ⟨h1, h2⟩⟩

/-- **euclid-elements-xi-5** (Heiberg XI.5). "If a straight line be set up at right angles to three straight
lines which meet one another, at their common point of section, the three straight lines are in one
plane." -/
def c36 : Prop :=
  ∀ (L₁ L₂ L₃ N : AffineSubspace ℝ Sp) (o : Sp), IsLine L₁ → IsLine L₂ → IsLine L₃ → IsLine N →
    L₁ ≠ L₂ → L₁ ≠ L₃ → L₂ ≠ L₃ → o ∈ L₁ → o ∈ L₂ → o ∈ L₃ → o ∈ N →
    N.direction ⟂ L₁.direction → N.direction ⟂ L₂.direction → N.direction ⟂ L₃.direction →
    ∃ P, IsPlane P ∧ L₁ ≤ P ∧ L₂ ≤ P ∧ L₃ ≤ P

theorem c36_true : c36 := by
  intro L₁ L₂ L₃ N o _ _ _ hN _ _ _ ho1 ho2 ho3 _ h1 h2 h3
  have hP : IsPlane (AffineSubspace.mk' o N.directionᗮ) := by
    have := fr_orth N.direction
    unfold IsPlane; unfold IsLine at hN; rw [AffineSubspace.direction_mk']; omega
  have sub : ∀ L : AffineSubspace ℝ Sp, o ∈ L → N.direction ⟂ L.direction →
      L ≤ AffineSubspace.mk' o N.directionᗮ := by
    intro L ho h r hr
    rw [AffineSubspace.mem_mk']
    exact Submodule.isOrtho_iff_le.1 h.symm (AffineSubspace.vsub_mem_direction hr ho)
  exact ⟨_, hP, sub _ ho1 h1, sub _ ho2 h2, sub _ ho3 h3⟩

/-- **euclid-elements-xi-6** (Heiberg XI.6). "If two straight lines be at right angles to the same plane,
the straight lines will be parallel." -/
def c37 : Prop :=
  ∀ L M P : AffineSubspace ℝ Sp, IsLine L → IsLine M → IsPlane P → L ≠ M →
    RightLP L P → RightLP M P → ParL L M

theorem c37_true : c37 := by
  intro L M P hL hM hP hne h1 h2
  exact par_of_dir hL hM ((dir_eq_orth hL hP h1.2).trans (dir_eq_orth hM hP h2.2).symm) hne

/-- **euclid-elements-xi-7** (Heiberg XI.7). "If two straight lines be parallel and points be taken at random
on each of them, the straight line joining the points is in the same plane with the parallel straight
lines." -/
def c38 : Prop :=
  ∀ L M : AffineSubspace ℝ Sp, IsLine L → IsLine M → ParL L M → ∀ p q : Sp, p ∈ L → q ∈ M →
    ∀ P, IsPlane P → L ≤ P → M ≤ P → line[ℝ, p, q] ≤ P

theorem c38_true : c38 := fun _ _ _ _ _ _ _ hp hq _ _ hLP hMP =>
  affineSpan_pair_le_of_mem_of_mem (hLP hp) (hMP hq)

/-- **euclid-elements-xi-8** (Heiberg XI.8). "If two straight lines be parallel, and one of them be at right
angles to any plane, the remaining one will also be at right angles to the same plane." -/
def c39 : Prop :=
  ∀ L M P : AffineSubspace ℝ Sp, IsLine L → IsLine M → IsPlane P → ParL L M → RightLP L P →
    RightLP M P

theorem c39_true : c39 := by
  intro L M P hL hM hP hpar h
  have hd := par_dir hL hM hpar
  have ho : M.direction ⟂ P.direction := hd ▸ h.2
  exact ⟨meet_of_ortho hM hP ho, ho⟩

/-- **euclid-elements-xi-9** (Heiberg XI.9). "Straight lines which are parallel to the same straight line
and are not in the same plane with it are also parallel to one another." -/
def c40 : Prop :=
  ∀ L M N : AffineSubspace ℝ Sp, IsLine L → IsLine M → IsLine N → ParL L N → ParL M N →
    (¬ ∃ P, IsPlane P ∧ L ≤ P ∧ M ≤ P ∧ N ≤ P) → ParL L M

theorem c40_true : c40 := by
  intro L M N hL hM hN hLN hMN hnot
  have hne : L ≠ M := by
    rintro rfl
    obtain ⟨⟨P, hP, h1, h2⟩, -⟩ := hLN
    exact hnot ⟨P, hP, h1, h1, h2⟩
  exact par_of_dir hL hM ((par_dir hL hN hLN).trans (par_dir hM hN hMN).symm) hne

/-- **euclid-elements-xi-10** (Heiberg XI.10). "If two straight lines meeting one another be parallel to two
straight lines meeting one another not in the same plane, they will contain equal angles." Lines `AB`, `AC`
and `DE`, `DF`, with `AB ∥ DE`, `AC ∥ DF` pointing the same way (Euclid's figure). -/
def c41 : Prop :=
  ∀ A B C D E F : Sp, ¬ Collinear ℝ {A, B, C} → ¬ Collinear ℝ {D, E, F} →
    ParL line[ℝ, A, B] line[ℝ, D, E] → ParL line[ℝ, A, C] line[ℝ, D, F] →
    SameRay ℝ (B -ᵥ A) (E -ᵥ D) → SameRay ℝ (C -ᵥ A) (F -ᵥ D) →
    (¬ ∃ P, IsPlane P ∧ ({A, B, C, D, E, F} : Set Sp) ⊆ (P : Set Sp)) →
    EuclideanGeometry.angle B A C = EuclideanGeometry.angle E D F

theorem c41_true : c41 := by
  intro A B C D E F h1 h2 _ _ s1 s2 _
  have ne : ∀ {X Y Z : Sp}, ¬ Collinear ℝ {X, Y, Z} → Y ≠ X ∧ Z ≠ X := by
    intro X Y Z h
    refine ⟨fun e => h ?_, fun e => h ?_⟩
    · rw [e]; simp [collinear_pair]
    · rw [e]; simp [collinear_pair]
  have sc : ∀ {x y : Sp}, SameRay ℝ x y → x ≠ 0 → y ≠ 0 → ∃ r : ℝ, 0 < r ∧ y = r • x := by
    intro x y h hx hy
    obtain ⟨r₁, r₂, hr₁, hr₂, he⟩ := h.exists_pos hx hy
    refine ⟨r₁ / r₂, div_pos hr₁ hr₂, ?_⟩
    rw [div_eq_inv_mul, mul_smul, he, smul_smul, inv_mul_cancel₀ hr₂.ne', one_smul]
  obtain ⟨r, hr, hE⟩ := sc s1 (vsub_ne_zero.2 (ne h1).1) (vsub_ne_zero.2 (ne h2).1)
  obtain ⟨s, hs, hF⟩ := sc s2 (vsub_ne_zero.2 (ne h1).2) (vsub_ne_zero.2 (ne h2).2)
  simp only [EuclideanGeometry.angle]
  rw [hE, hF, InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hs]

namespace Hb

/-- Straightedge-and-compass constructions in space (XI.11, XI.12): the closure of `S` under meeting two
distinct lines through constructed points, meeting a line with a sphere about a constructed point whose radius
is a constructed distance, and meeting two such spheres within the plane of their centres and a third
constructed point (two circles in a constructed plane). -/
inductive SCon (S : Set Sp) : Sp → Prop
  | base {p} : p ∈ S → SCon S p
  | lineLine {a b c d p} : SCon S a → SCon S b → SCon S c → SCon S d → a ≠ b → c ≠ d →
      affineSpan ℝ {a, b} ≠ affineSpan ℝ {c, d} → p ∈ affineSpan ℝ {a, b} → p ∈ affineSpan ℝ {c, d} →
      SCon S p
  | lineCircle {a b c d e p} : SCon S a → SCon S b → SCon S c → SCon S d → SCon S e → a ≠ b →
      p ∈ affineSpan ℝ {a, b} → dist p c = dist d e → SCon S p
  | circleCircle {c₁ c₂ f d₁ e₁ d₂ e₂ p} : SCon S c₁ → SCon S c₂ → SCon S f → SCon S d₁ → SCon S e₁ →
      SCon S d₂ → SCon S e₂ → ¬ Collinear ℝ {c₁, c₂, f} → p ∈ affineSpan ℝ {c₁, c₂, f} →
      dist p c₁ = dist d₁ e₁ → dist p c₂ = dist d₂ e₂ → SCon S p

private lemma ncol_of {p q f : Sp} (hpq : p ≠ q) (hf : f ∉ line[ℝ, p, q]) : ¬ Collinear ℝ {p, q, f} :=
  fun hc => hf (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq)

private lemma scon_mid {S : Set Sp} {p q f : Sp} (hp : SCon S p) (hq : SCon S q) (hf : SCon S f)
    (hpq : p ≠ q) (hfl : f ∉ line[ℝ, p, q]) : SCon S ((1 / 2 : ℝ) • (q - p) + p) := by
  have hgS : SCon S ((q - f) + p) := by
    refine SCon.circleCircle hq hp hf hp hf hq hf (ncol_of hpq.symm ?_) ?_ ?_ ?_
    · rwa [Set.pair_comm]
    · exact AffineSubspace.vadd_mem_of_mem_direction
        (by rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (by simp) (by simp))
        (mem_affineSpan ℝ (by simp))
    · rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    · rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
  have hfg : f ≠ (q - f) + p := by
    intro h
    apply hfl
    have e : (1 / 2 : ℝ) • (q - p) + p = f := by
      calc (1 / 2 : ℝ) • (q - p) + p = (1 / 2 : ℝ) • (f + ((q - f) + p)) := by module
        _ = (1 / 2 : ℝ) • (f + f) := by rw [← h]
        _ = f := by module
    rw [← e]
    exact AffineSubspace.smul_vsub_vadd_mem _ _ (right_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
  refine SCon.lineLine hp hq hf hgS hpq hfg ?_ ?_ ?_
  · intro h; apply hfl; rw [h]; exact left_mem_affineSpan_pair ℝ _ _
  · exact AffineSubspace.smul_vsub_vadd_mem _ _ (right_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
  · have e : (1 / 2 : ℝ) • (q - p) + p = (1 / 2 : ℝ) • (((q - f) + p) -ᵥ f) +ᵥ f := by
      rw [vsub_eq_sub, vadd_eq_add]; module
    rw [e]
    exact AffineSubspace.smul_vsub_vadd_mem _ _ (right_mem_affineSpan_pair ℝ _ _)
      (left_mem_affineSpan_pair ℝ _ _) (left_mem_affineSpan_pair ℝ _ _)

/-- The foot of the perpendicular from `x` on the line `ab`. -/
private noncomputable def prj (a b x : Sp) : Sp :=
  (@inner ℝ Sp _ (x - a) (b - a) / ‖b - a‖ ^ 2) • (b - a) + a

private lemma prj_orth {a b : Sp} (h : a ≠ b) (x : Sp) :
    @inner ℝ Sp _ (x - prj a b x) (b - a) = 0 := by
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm)
  unfold prj
  rw [show x - ((@inner ℝ Sp _ (x - a) (b - a) / ‖b - a‖ ^ 2) • (b - a) + a)
      = (x - a) - (@inner ℝ Sp _ (x - a) (b - a) / ‖b - a‖ ^ 2) • (b - a) by abel,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 hn), sub_self]

private lemma prj_mem {s : AffineSubspace ℝ Sp} {a b : Sp} (ha : a ∈ s) (hb : b ∈ s) (x : Sp) :
    prj a b x ∈ s :=
  AffineSubspace.smul_vsub_vadd_mem s _ hb ha ha

private lemma scon_prj {S : Set Sp} {a b x : Sp} (ha : SCon S a) (hb : SCon S b) (hx : SCon S x)
    (hab : a ≠ b) : SCon S (prj a b x) := by
  set h := prj a b x with hh
  set c := @inner ℝ Sp _ (x - a) (b - a) / ‖b - a‖ ^ 2 with hc
  have hmem : h ∈ line[ℝ, a, b] :=
    prj_mem (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b) x
  have hor := prj_orth hab x
  rw [← hh] at hor
  have hw : h - b = (c - 1) • (b - a) := by rw [hh]; unfold prj; rw [← hc]; module
  have hb'mem : (h - b) + h ∈ line[ℝ, a, b] :=
    AffineSubspace.vadd_mem_of_mem_direction
      (AffineSubspace.vsub_mem_direction hmem (right_mem_affineSpan_pair ℝ a b)) hmem
  have huw : @inner ℝ Sp _ (h - x) (h - b) = 0 := by
    rw [hw, real_inner_smul_right, show h - x = -(x - h) by abel, inner_neg_left, hor]; simp
  have hd : dist ((h - b) + h) x = dist b x := by
    rw [dist_eq_norm, dist_eq_norm]
    have e1 : (h - b) + h - x = (h - x) + (h - b) := by abel
    have e2 : b - x = (h - x) - (h - b) := by abel
    have s1 := norm_add_sq_real (h - x) (h - b)
    have s2 := norm_sub_sq_real (h - x) (h - b)
    rw [e1, e2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [s1, s2, huw]; ring)
  have hb' : SCon S ((h - b) + h) := SCon.lineCircle ha hb hx hb hx hab hb'mem hd
  by_cases heq : (h - b) + h = b
  · have : h = b := by
      calc h = (1 / 2 : ℝ) • (((h - b) + h) + b) := by module
        _ = (1 / 2 : ℝ) • (b + b) := by rw [heq]
        _ = b := by module
    rw [this]; exact hb
  by_cases hxl : x ∈ line[ℝ, a, b]
  · have hxh : x = h := by
      have hv : x - h ∈ (line[ℝ, a, b]).direction := AffineSubspace.vsub_mem_direction hxl hmem
      rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hv
      obtain ⟨r, hr⟩ := hv
      have : @inner ℝ Sp _ (x - h) (x - h) = 0 := by
        conv_lhs => arg 3; rw [← hr]
        rw [real_inner_smul_right, vsub_eq_sub, show a - b = -(b - a) by abel, inner_neg_right, hor]
        simp
      exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
    rw [← hxh]; exact hx
  · have hm := scon_mid hb hb' hx (Ne.symm heq) (fun hl => hxl
      (affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ a b) hb'mem hl))
    have e : (1 / 2 : ℝ) • ((h - b) + h - b) + b = h := by module
    rwa [e] at hm

private lemma scon_foot {S : Set Sp} {A B C D : Sp} (hA : SCon S A) (hB : SCon S B) (hC : SCon S C)
    (hD : SCon S D) (hn : ¬ Collinear ℝ {B, C, D}) :
    ∃ F, SCon S F ∧ F ∈ affineSpan ℝ {B, C, D} ∧
      ∀ v ∈ (affineSpan ℝ {B, C, D}).direction, @inner ℝ Sp _ (A - F) v = 0 := by
  have hBC : B ≠ C := by
    rintro rfl; apply hn; rw [Set.insert_eq_of_mem (Set.mem_insert _ _)]; exact collinear_pair ℝ B D
  have hDl : D ∉ line[ℝ, B, C] := fun h => hn (collinear_triple_of_mem_affineSpan_pair
    (left_mem_affineSpan_pair ℝ B C) (right_mem_affineSpan_pair ℝ B C) h)
  have hBP : B ∈ affineSpan ℝ {B, C, D} := mem_affineSpan ℝ (by simp)
  have hCP : C ∈ affineSpan ℝ {B, C, D} := mem_affineSpan ℝ (by simp)
  have hDP : D ∈ affineSpan ℝ {B, C, D} := mem_affineSpan ℝ (by simp)
  have hKl : prj B C D ∈ line[ℝ, B, C] :=
    prj_mem (left_mem_affineSpan_pair ℝ B C) (right_mem_affineSpan_pair ℝ B C) D
  have hHl : prj B C A ∈ line[ℝ, B, C] :=
    prj_mem (left_mem_affineSpan_pair ℝ B C) (right_mem_affineSpan_pair ℝ B C) A
  set K := prj B C D with hK
  set H := prj B C A with hH
  have hKS : SCon S K := scon_prj hB hC hD hBC
  have hHS : SCon S H := scon_prj hB hC hA hBC
  have hDK : D ≠ K := fun h => hDl (h ▸ hKl)
  have hQS : SCon S ((D - K) + H) := by
    by_cases hHK : H = K
    · rw [hHK, sub_add_cancel]; exact hD
    refine SCon.circleCircle hHS hD hKS hD hKS hHS hKS ?_ ?_ ?_ ?_
    · rw [Set.pair_comm]
      exact ncol_of hHK (fun h => hDl (affineSpan_pair_le_of_mem_of_mem hHl hKl h))
    · exact AffineSubspace.vadd_mem_of_mem_direction
        (by rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (by simp) (by simp))
        (mem_affineSpan ℝ (by simp))
    · rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    · rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
  have hHQ : H ≠ (D - K) + H := by
    intro h; apply hDK; have := congrArg (· - H) h; simp only [sub_self, add_sub_cancel_right] at this
    exact (sub_eq_zero.1 this.symm)
  have hKP : K ∈ affineSpan ℝ {B, C, D} := prj_mem hBP hCP D
  have hHP : H ∈ affineSpan ℝ {B, C, D} := prj_mem hBP hCP A
  have hQP : (D - K) + H ∈ affineSpan ℝ {B, C, D} :=
    AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction hDP hKP) hHP
  refine ⟨prj H ((D - K) + H) A, scon_prj hHS hQS hA hHQ, prj_mem hHP hQP A, ?_⟩
  set F := prj H ((D - K) + H) A with hF
  have o1 := prj_orth hHQ A
  rw [← hF, add_sub_cancel_right] at o1
  have o2 : @inner ℝ Sp _ (A - H) (C - B) = 0 := prj_orth hBC A
  have o3 : @inner ℝ Sp _ (D - K) (C - B) = 0 := prj_orth hBC D
  obtain ⟨s, hs⟩ : ∃ s : ℝ, F = s • (D - K) + H :=
    ⟨@inner ℝ Sp _ (A - H) (D - K) / ‖D - K‖ ^ 2, by rw [hF]; unfold prj; rw [add_sub_cancel_right]⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, K = t • (C - B) + B :=
    ⟨@inner ℝ Sp _ (D - B) (C - B) / ‖C - B‖ ^ 2, by rw [hK]; rfl⟩
  have h1 : @inner ℝ Sp _ (A - F) (C - B) = 0 := by
    rw [hs, show A - (s • (D - K) + H) = (A - H) - s • (D - K) by abel, inner_sub_left,
      real_inner_smul_left, o2, o3]; ring
  have h2 : @inner ℝ Sp _ (A - F) (D - B) = 0 := by
    rw [show D - B = (D - K) + t • (C - B) by rw [ht]; abel, inner_add_right, real_inner_smul_right,
      o1, h1]; ring
  intro v hv
  have hle : (affineSpan ℝ {B, C, D}).direction ≤ (ℝ ∙ (A - F))ᗮ := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert B _), Submodule.span_le]
    rintro _ ⟨X, hX, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rcases hX with rfl | rfl | rfl
    · simp
    · exact h1
    · exact h2
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hv)

end Hb

/-- **euclid-elements-xi-11** (Heiberg XI.11). "From a given elevated point to draw a straight line
perpendicular to a given plane." Stated as a construction (R6): the plane is given by three points `B, C, D`
not on a line, the elevated point `A` is off it, and the foot `F` of the perpendicular `AF` is constructible
from `A, B, C, D` by straightedge and compass in space (`SCon`). -/
def c42 : Prop :=
  ∀ A B C D : Sp, ¬ Collinear ℝ {B, C, D} → A ∉ affineSpan ℝ {B, C, D} →
    ∃ F, SCon {A, B, C, D} F ∧ F ∈ affineSpan ℝ {B, C, D} ∧
      ∀ v ∈ (affineSpan ℝ {B, C, D}).direction, @inner ℝ Sp _ (A - F) v = 0

theorem c42_true : c42 := fun A B C D hn _ =>
  scon_foot (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp)) hn

/-- **euclid-elements-xi-12** (Heiberg XI.12). "To set up a straight line at right angles to a given plane
from a given point in it." Stated as a construction (R6), with Euclid's "some elevated point" `E` as a given
point off the plane (R17): from `A` in the plane `BCD` a point `F ≠ A`, constructible from `A, B, C, D, E`,
with `AF` at right angles to the plane. -/
def c43 : Prop :=
  ∀ A B C D E : Sp, ¬ Collinear ℝ {B, C, D} → A ∈ affineSpan ℝ {B, C, D} → E ∉ affineSpan ℝ {B, C, D} →
    ∃ F, SCon {A, B, C, D, E} F ∧ F ≠ A ∧
      ∀ v ∈ (affineSpan ℝ {B, C, D}).direction, @inner ℝ Sp _ (F - A) v = 0

theorem c43_true : c43 := by
  intro A B C D E hn hA hE
  obtain ⟨G, hG, hGP, hGo⟩ := scon_foot (S := {A, B, C, D, E}) (A := E) (.base (by simp))
    (.base (by simp)) (.base (by simp)) (.base (by simp)) hn
  have hEG : E ≠ G := fun h => hE (h ▸ hGP)
  by_cases hGA : G = A
  · subst hGA
    exact ⟨E, .base (by simp), hEG, hGo⟩
  have hAS : SCon {A, B, C, D, E} A := .base (by simp)
  have hES : SCon {A, B, C, D, E} E := .base (by simp)
  refine ⟨(E - G) + A, ?_, ?_, fun v hv => by rw [add_sub_cancel_right]; exact hGo v hv⟩
  · refine SCon.circleCircle hAS hES hG hES hG hAS hG ?_ ?_ ?_ ?_
    · rw [Set.pair_comm]
      exact ncol_of (Ne.symm hGA) (fun h => hE (affineSpan_le.2 (by
        rintro _ (rfl | rfl); exacts [hA, hGP]) h))
    · exact AffineSubspace.vadd_mem_of_mem_direction
        (by rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (by simp) (by simp))
        (mem_affineSpan ℝ (by simp))
    · rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    · rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
  · intro h; apply hEG
    have := congrArg (· - A) h; simp only [sub_self, add_sub_cancel_right] at this
    exact sub_eq_zero.1 this

/-- **euclid-elements-xi-13** (Heiberg XI.13). "From the same point two straight lines cannot be set up at
right angles to the same plane on the same side." Stated: if `oB` and `oC`, from a point `o` of the plane,
are both at right angles to it and `B`, `C` are on the same side, the two are the same ray. -/
def c44 : Prop :=
  ∀ (P : AffineSubspace ℝ Sp) (o B C : Sp), IsPlane P → o ∈ P → P.SSameSide B C →
    RightLP line[ℝ, o, B] P → RightLP line[ℝ, o, C] P → SameRay ℝ (B -ᵥ o) (C -ᵥ o)

theorem c44_true : c44 := by
  intro P o B C hP ho hs hB hC
  have hBn : B ∉ P := hs.2.1
  have hCn : C ∉ P := hs.2.2
  have mem_orth : ∀ X : Sp, RightLP line[ℝ, o, X] P → X -ᵥ o ∈ P.directionᗮ := fun X h =>
    Submodule.isOrtho_iff_le.1 h.2 (AffineSubspace.vsub_mem_direction
      (right_mem_affineSpan_pair ℝ o X) (left_mem_affineSpan_pair ℝ o X))
  have hn0 : B -ᵥ o ≠ 0 := vsub_ne_zero.2 (fun e => hBn (e ▸ ho))
  have hK : P.directionᗮ = ℝ ∙ (B -ᵥ o) := by
    have := fr_orth P.direction
    unfold IsPlane at hP
    exact eq_span (by omega) (mem_orth B hB) hn0
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hK ▸ mem_orth C hC)
  obtain ⟨p₂, hp₂, hsr⟩ :=
    ((AffineSubspace.wSameSide_iff_exists_left ho).1 hs.1).resolve_left hBn
  have hy0 : C -ᵥ p₂ ≠ 0 := vsub_ne_zero.2 (fun e => hCn (e ▸ hp₂))
  obtain ⟨r₁, r₂, hr₁, hr₂, he⟩ := hsr.exists_pos hn0 hy0
  have hd : inner ℝ (o -ᵥ p₂) (B -ᵥ o) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (AffineSubspace.vsub_mem_direction ho hp₂) (mem_orth B hB)
  have nn : 0 < inner ℝ (B -ᵥ o) (B -ᵥ o) := real_inner_self_pos.2 hn0
  have key := congrArg (fun x => inner ℝ x (B -ᵥ o)) he
  rw [← vsub_add_vsub_cancel C o p₂, ← ht, real_inner_smul_left, real_inner_smul_left, inner_add_left,
    real_inner_smul_left, hd] at key
  have htp : 0 < t := by
    by_contra hle; push Not at hle
    nlinarith [mul_pos hr₁ nn, mul_nonneg hr₂.le (mul_nonneg (neg_nonneg.2 hle) nn.le)]
  rw [← ht]; exact SameRay.sameRay_pos_smul_right _ htp

/-- **euclid-elements-xi-14** (Heiberg XI.14). "Planes to which the same straight line is at right angles
will be parallel." -/
def c45 : Prop :=
  ∀ L P Q : AffineSubspace ℝ Sp, IsLine L → IsPlane P → IsPlane Q → P ≠ Q → RightLP L P →
    RightLP L Q → ParP P Q

theorem c45_true : c45 := by
  intro L P Q hL hP hQ hne h1 h2 ⟨r, hr1, hr2⟩
  exact hne (AffineSubspace.ext_of_direction_eq
    ((plane_eq_orth hL hP h1.2).trans (plane_eq_orth hL hQ h2.2).symm) ⟨r, hr1, hr2⟩)

/-- **euclid-elements-xi-15** (Heiberg XI.15). "If two straight lines meeting one another be parallel to two
straight lines meeting one another, not being in the same plane, the planes through them are parallel." -/
def c46 : Prop :=
  ∀ L₁ L₂ M₁ M₂ : AffineSubspace ℝ Sp, IsLine L₁ → IsLine L₂ → IsLine M₁ → IsLine M₂ →
    L₁ ≠ L₂ → Meet L₁ L₂ → M₁ ≠ M₂ → Meet M₁ M₂ → ParL L₁ M₁ → ParL L₂ M₂ →
    (¬ ∃ R, IsPlane R ∧ L₁ ≤ R ∧ L₂ ≤ R ∧ M₁ ≤ R ∧ M₂ ≤ R) →
    ∀ P Q, IsPlane P → IsPlane Q → L₁ ≤ P → L₂ ≤ P → M₁ ≤ Q → M₂ ≤ Q → ParP P Q

theorem c46_true : c46 := by
  intro L₁ L₂ M₁ M₂ h1 h2 h3 h4 hL hLm hM hMm hp1 hp2 hnot P Q hP hQ hl1 hl2 hm1 hm2 ⟨r, hrP, hrQ⟩
  have hd : P.direction = Q.direction := by
    rw [← sup_eq_plane h1 h2 hL hLm hP hl1 hl2, ← sup_eq_plane h3 h4 hM hMm hQ hm1 hm2,
      par_dir h1 h3 hp1, par_dir h2 h4 hp2]
  have he : P = Q := AffineSubspace.ext_of_direction_eq hd ⟨r, hrP, hrQ⟩
  subst he
  exact hnot ⟨P, hP, hl1, hl2, hm1, hm2⟩

/-- **euclid-elements-xi-16** (Heiberg XI.16). "If two parallel planes be cut by any plane, their common
sections are parallel." -/
def c47 : Prop :=
  ∀ P Q R : AffineSubspace ℝ Sp, IsPlane P → IsPlane Q → IsPlane R → ParP P Q → Cut P R →
    Cut Q R → ParL (P ⊓ R) (Q ⊓ R)

theorem c47_true : c47 := by
  intro P Q R hP hQ hR hpq hpr hqr
  have l1 := inter_line hP hR hpr.1 hpr.2
  have l2 := inter_line hQ hR hqr.1 hqr.2
  obtain ⟨o, hoP, hoR⟩ := hpr.2
  obtain ⟨o', hoQ, hoR'⟩ := hqr.2
  refine par_of_dir l1 l2 ?_ ?_
  · rw [AffineSubspace.direction_inf_of_mem_inf (⟨hoP, hoR⟩ : o ∈ P ⊓ R),
      AffineSubspace.direction_inf_of_mem_inf (⟨hoQ, hoR'⟩ : o' ∈ Q ⊓ R), par_planes_dir hP hQ hpq]
  · intro e
    have : o ∈ Q ⊓ R := e ▸ (⟨hoP, hoR⟩ : o ∈ P ⊓ R)
    exact hpq ⟨o, hoP, this.1⟩

/-- **euclid-elements-xi-17** (Heiberg XI.17). "If two straight lines be cut by parallel planes, they will be
cut in the same ratios." Planes `P₁, P₂, P₃` cut `AB` at `A, E, B` and `CD` at `C, F, D`;
`AE : EB = CF : FD`. -/
def c48 : Prop :=
  ∀ (P₁ P₂ P₃ : AffineSubspace ℝ Sp) (A E B C F D : Sp), IsPlane P₁ → IsPlane P₂ → IsPlane P₃ →
    ParP P₁ P₂ → ParP P₂ P₃ → ParP P₁ P₃ → A ∈ P₁ → E ∈ P₂ → B ∈ P₃ → C ∈ P₁ → F ∈ P₂ → D ∈ P₃ →
    E ∈ line[ℝ, A, B] → F ∈ line[ℝ, C, D] → dist A E / dist E B = dist C F / dist F D

theorem c48_true : c48 := by
  intro P₁ P₂ P₃ A E B C F D h1 h2 h3 p12 p23 p13 hA hE hB hC hF hD hEl hFl
  have d12 := par_planes_dir h1 h2 p12
  have d13 := par_planes_dir h1 h3 p13
  have ho := fr_orth P₁.direction
  unfold IsPlane at h1
  obtain ⟨n, hn, hn0⟩ := vec_of (K := P₁.directionᗮ) (by omega)
  have z : ∀ {X Y : Sp}, X -ᵥ Y ∈ P₁.direction → inner ℝ (X -ᵥ Y) n = 0 := fun h =>
    Submodule.inner_right_of_mem_orthogonal h hn
  have zAC := z (AffineSubspace.vsub_mem_direction hA hC)
  have zDB := z (d13 ▸ AffineSubspace.vsub_mem_direction hD hB)
  have zFE := z (d12 ▸ AffineSubspace.vsub_mem_direction hF hE)
  obtain ⟨t, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hEl
  obtain ⟨s, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hFl
  have hAB : A ≠ B := fun e => p13 ⟨A, hA, e ▸ hB⟩
  have hCD : C ≠ D := fun e => p13 ⟨C, hC, e ▸ hD⟩
  have hH : inner ℝ (B -ᵥ A) n ≠ 0 := by
    intro h0
    have hK : P₁.directionᗮ = ℝ ∙ n := eq_span (by omega) hn hn0
    have : B -ᵥ A ∈ P₁.direction := by
      rw [← Submodule.orthogonal_orthogonal P₁.direction, hK,
        Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact h0
    exact p13 ⟨B, by rw [← vsub_vadd B A]; exact AffineSubspace.vadd_mem_of_mem_direction this hA, hB⟩
  -- heights
  have eE : inner ℝ (AffineMap.lineMap A B t -ᵥ A) n = t * inner ℝ (B -ᵥ A) n := by
    rw [AffineMap.lineMap_vsub_left, real_inner_smul_left]
  have eF : inner ℝ (AffineMap.lineMap C D s -ᵥ C) n = s * inner ℝ (D -ᵥ C) n := by
    rw [AffineMap.lineMap_vsub_left, real_inner_smul_left]
  have eDC : inner ℝ (D -ᵥ C) n = inner ℝ (B -ᵥ A) n := by
    rw [← vsub_add_vsub_cancel D B C, ← vsub_add_vsub_cancel B A C, inner_add_left, inner_add_left,
      zDB, show inner ℝ (A -ᵥ C) n = 0 from zAC]; ring
  have eFC : inner ℝ (AffineMap.lineMap C D s -ᵥ C) n = t * inner ℝ (B -ᵥ A) n := by
    rw [← vsub_add_vsub_cancel (AffineMap.lineMap C D s) (AffineMap.lineMap A B t) C,
      ← vsub_add_vsub_cancel (AffineMap.lineMap A B t) A C, inner_add_left, inner_add_left, zFE, zAC,
      eE]; ring
  have hst : s = t := by
    rw [eF, eDC] at eFC
    exact mul_right_cancel₀ hH eFC
  subst hst
  rw [dist_comm A, dist_lineMap_left, dist_lineMap_right, dist_comm C, dist_lineMap_left,
    dist_lineMap_right, mul_div_mul_right _ _ (dist_ne_zero.2 hAB),
    mul_div_mul_right _ _ (dist_ne_zero.2 hCD)]

/-- **euclid-elements-xi-18** (Heiberg XI.18). "If a straight line be at right angles to any plane, all the
planes through it will also be at right angles to the same plane." -/
def c49 : Prop :=
  ∀ L P : AffineSubspace ℝ Sp, IsLine L → IsPlane P → RightLP L P →
    ∀ Q, IsPlane Q → L ≤ Q → RightPP Q P

theorem c49_true : c49 := by
  intro L P hL hP h Q hQ hLQ
  obtain ⟨o, hoL, hoP⟩ := h.1
  have hQP : Q ≠ P := by
    rintro rfl
    have h1 : L.direction ≤ Q.direction ⊓ Q.directionᗮ :=
      le_inf (AffineSubspace.direction_le hLQ) (Submodule.isOrtho_iff_le.1 h.2)
    rw [Submodule.inf_orthogonal_eq_bot, le_bot_iff] at h1
    unfold IsLine at hL; rw [h1, finrank_bot] at hL; exact absurd hL (by norm_num)
  have hm : Meet Q P := ⟨o, hLQ hoL, hoP⟩
  refine ⟨⟨hQP, hm⟩, ?_⟩
  intro M hM hMQ hRL
  have hS := inter_line hQ hP hQP hm
  have hSQ : (Q ⊓ P).direction ≤ Q.direction := AffineSubspace.direction_le inf_le_left
  have hSP : (Q ⊓ P).direction ≤ P.direction := AffineSubspace.direction_le inf_le_right
  set K := Q.direction ⊓ (Q ⊓ P).directionᗮ with hK
  have hKb : K ⊓ (Q ⊓ P).direction = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    rw [← Submodule.inf_orthogonal_eq_bot (Q ⊓ P).direction]
    exact ⟨hx.2, hx.1.2⟩
  have hs := Submodule.finrank_sup_add_finrank_inf_eq K (Q ⊓ P).direction
  rw [hKb, finrank_bot] at hs
  have hle : finrank ℝ ↥(K ⊔ (Q ⊓ P).direction) ≤ finrank ℝ Q.direction :=
    Submodule.finrank_mono (sup_le inf_le_left hSQ)
  have hLK : L.direction ≤ K :=
    le_inf (AffineSubspace.direction_le hLQ)
      (Submodule.isOrtho_iff_le.1 (Submodule.IsOrtho.mono_right hSP h.2))
  have hMK : M.direction ≤ K :=
    le_inf (AffineSubspace.direction_le hMQ) (Submodule.isOrtho_iff_le.1 hRL.2)
  have m1 := Submodule.finrank_mono hLK
  unfold IsLine at hL hM hS; unfold IsPlane at hQ
  have e1 : L.direction = K := Submodule.eq_of_le_of_finrank_eq hLK (by omega)
  have e2 : M.direction = K := Submodule.eq_of_le_of_finrank_eq hMK (by omega)
  obtain ⟨o', ho'M, ho'S⟩ := hRL.1
  exact ⟨⟨o', ho'M, (inf_le_right : Q ⊓ P ≤ P) ho'S⟩, by rw [e2, ← e1]; exact h.2⟩

/-- **euclid-elements-xi-19** (Heiberg XI.19). "If two planes which cut one another be at right angles to any
plane, their common section will also be at right angles to the same plane." -/
def c50 : Prop :=
  ∀ Q₁ Q₂ P : AffineSubspace ℝ Sp, IsPlane Q₁ → IsPlane Q₂ → IsPlane P → Cut Q₁ Q₂ →
    RightPP Q₁ P → RightPP Q₂ P → IsLine (Q₁ ⊓ Q₂) ∧ RightLP (Q₁ ⊓ Q₂) P

theorem c50_true : c50 := by
  intro Q₁ Q₂ P h1 h2 hP hc r1 r2
  have hS := inter_line h1 h2 hc.1 hc.2
  obtain ⟨o, ho1, ho2⟩ := hc.2
  have hle : P.directionᗮ ≤ (Q₁ ⊓ Q₂).direction := by
    rw [AffineSubspace.direction_inf_of_mem_inf (⟨ho1, ho2⟩ : o ∈ Q₁ ⊓ Q₂)]
    exact le_inf (normal_le h1 hP r1) (normal_le h2 hP r2)
  have ho := fr_orth P.direction
  have he : P.directionᗮ = (Q₁ ⊓ Q₂).direction := by
    have hS' := hS; unfold IsLine at hS'; unfold IsPlane at hP
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hor : (Q₁ ⊓ Q₂).direction ⟂ P.direction := he ▸ Submodule.isOrtho_orthogonal_left _
  exact ⟨hS, meet_of_ortho hS hP hor, hor⟩

end OldestOpen.Listed.r3u01
