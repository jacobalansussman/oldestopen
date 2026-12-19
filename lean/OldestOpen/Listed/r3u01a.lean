import Mathlib
import OldestOpen.Euclid.BookI

/-!
Unit r3u01, half a: Euclid, Elements X.87 - X.111 (claims c01 - c25).

Conventions (Book X; the same as for X.41 - X.62 in unit r2u10, half a):
* Lines and areas are magnitudes, positive reals (R2). The square on `x` has size `x ^ 2`, the rectangle
  contained by `x`, `y` has size `x * y`.
* Commensurable (X def. 1): `Comm x y` iff `x = q * y` for a positive rational `q`. "Commensurable in square":
  `Comm (x ^ 2) (y ^ 2)`. Bare "commensurable" (X.104 - X.107, X.110) is commensurable in length (R12).
* `ρ` is the rational line set out (X def. 3). A rational line is one commensurable with `ρ` in length or in
  square (`RatLine`); a rational area is one commensurable with the square on `ρ` (X def. 4). A medial area is
  a rectangle contained by rational lines commensurable in square only, a medial line one whose square is a
  medial area (X.21).
* The six irrationals by subtraction (X.73 - X.78) are `a - b` with `b < a`, where `a`, `b` satisfy the
  conditions of the corresponding six by addition: apotome (`BinTerms`), first and second apotome of a medial
  (`FirstBimedTerms`, `SecondBimedTerms`), minor (`MajorTerms`), the line producing with a rational area a medial
  whole (`RatMedTerms`), the line producing with a medial area a medial whole (`TwoMedTerms`). X.76 - X.78 speak
  of "the rectangle" or "twice the rectangle"; being rational, medial or commensurable is the same for both.
* The six apotomes (X defs. III): whole `a`, annex `b` (`FirstOrd` ... `SixthOrd`), `a` exceeding `b` in
  square by the square on a line `g` commensurable (first - third) or incommensurable (fourth - sixth) in length
  with `a`, and `a` (first, fourth), `b` (second, fifth) or neither (third, sixth) commensurable in length with
  `ρ`. The apotome is `a - b`.
* "The rational line" which contains an area or to which an area is applied (X.91 - X.102) is a line `r`
  commensurable in length with `ρ`, the line set out in Euclid's proofs; the order of an apotome is relative to it.
* "To find" (X.87 - X.90) is a straightedge-and-compass construction (R6) from the two ends `O`, `E` of the
  rational line set out: points `A`, `B`, `C` with `B` strictly between `A` and `C`, `AC` the whole, `BC` the
  annex, so that `AB` is the apotome (Euclid's lettering).
* X.108 - X.110: "subtracted" means the subtracted area is the smaller; the claim is the disjunction stated.
* X.111: no line is both an apotome and a binomial.
-/

namespace OldestOpen.Listed.r3u01

open Real EuclideanGeometry OldestOpen.Euclid

macro "qeqR3a" : tactic => `(tactic| first | ring1 | (field_simp; done) | (field_simp; ring1))

namespace Ha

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

/-- Whole `a` and annex `b` of a first apotome (X defs. III.1): `a` exceeds `b` in square by the square on `g`. -/
def FirstOrd (ρ a b : ℝ) : Prop :=
  BinTerms ρ a b ∧ b < a ∧ (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ Comm g a) ∧ Comm a ρ
/-- Whole `a` and annex `b` of a second apotome (X defs. III.2). -/
def SecondOrd (ρ a b : ℝ) : Prop :=
  BinTerms ρ a b ∧ b < a ∧ (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ Comm g a) ∧ Comm b ρ
/-- Whole `a` and annex `b` of a third apotome (X defs. III.3). -/
def ThirdOrd (ρ a b : ℝ) : Prop :=
  BinTerms ρ a b ∧ b < a ∧ (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ Comm g a) ∧ ¬ Comm a ρ ∧ ¬ Comm b ρ
/-- Whole `a` and annex `b` of a fourth apotome (X defs. III.4). -/
def FourthOrd (ρ a b : ℝ) : Prop :=
  BinTerms ρ a b ∧ b < a ∧ (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ ¬ Comm g a) ∧ Comm a ρ
/-- Whole `a` and annex `b` of a fifth apotome (X defs. III.5). -/
def FifthOrd (ρ a b : ℝ) : Prop :=
  BinTerms ρ a b ∧ b < a ∧ (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ ¬ Comm g a) ∧ Comm b ρ
/-- Whole `a` and annex `b` of a sixth apotome (X defs. III.6). -/
def SixthOrd (ρ a b : ℝ) : Prop :=
  BinTerms ρ a b ∧ b < a ∧ (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ ¬ Comm g a) ∧ ¬ Comm a ρ ∧ ¬ Comm b ρ

/-! ## Rational reals -/

def Q (r : ℝ) : Prop := ∃ q : ℚ, r = q

lemma Q.add {x y : ℝ} (hx : Q x) (hy : Q y) : Q (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; ring⟩
lemma Q.sub {x y : ℝ} (hx : Q x) (hy : Q y) : Q (x - y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a - b, by push_cast; ring⟩
lemma Q.mul {x y : ℝ} (hx : Q x) (hy : Q y) : Q (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, by push_cast; ring⟩
lemma Q.div {x y : ℝ} (hx : Q x) (hy : Q y) : Q (x / y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a / b, by push_cast; ring⟩
lemma Q.pow {x : ℝ} (hx : Q x) (n : ℕ) : Q (x ^ n) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨a ^ n, by push_cast; ring⟩
lemma Q.abs {x : ℝ} (hx : Q x) : Q |x| := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨|a|, by push_cast; ring⟩
lemma Q.nat (n : ℕ) : Q n := ⟨n, by push_cast; ring⟩
lemma Q.one : Q 1 := ⟨1, by norm_num⟩
lemma Q.two : Q 2 := ⟨2, by norm_num⟩
lemma Q.four : Q 4 := ⟨4, by norm_num⟩

lemma comm_iff {x y : ℝ} (hy : 0 < y) : Comm x y ↔ 0 < x ∧ Q (x / y) := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have : (0 : ℝ) < q := by exact_mod_cast hq
    exact ⟨mul_pos this hy, q, by field_simp⟩
  · rintro ⟨hx, q, hq⟩
    have hq' : (0 : ℝ) < q := by rw [← hq]; positivity
    exact ⟨q, by exact_mod_cast hq', by rw [← hq]; field_simp⟩

lemma notQ_of_notComm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : ¬ Comm x y) : ¬ Q (x / y) :=
  fun hq => h ((comm_iff hy).2 ⟨hx, hq⟩)

lemma rl_iff {ρ x : ℝ} (hρ : 0 < ρ) : RatLine ρ x ↔ 0 < x ∧ Q ((x / ρ) ^ 2) := by
  unfold RatLine
  rw [comm_iff (by positivity), div_pow]
  constructor
  · rintro ⟨hx, -, h⟩; exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, by positivity, h⟩

lemma ra_iff {ρ A : ℝ} (hρ : 0 < ρ) : RatArea ρ A ↔ 0 < A ∧ Q (A / ρ ^ 2) := by
  unfold RatArea
  rw [comm_iff (by positivity)]
  constructor
  · rintro ⟨hx, -, h⟩; exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, hx, h⟩

lemma ma_iff {ρ A : ℝ} (hρ : 0 < ρ) :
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

/-! ## Facts about the kinds of terms -/

lemma bin_basic {ρ a b : ℝ} (hρ : 0 < ρ) (h : BinTerms ρ a b) :
    0 < a ∧ 0 < b ∧ Q ((a / ρ) ^ 2) ∧ Q ((b / ρ) ^ 2) ∧ ¬ Q (a / b) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨ha, hA⟩ := (rl_iff hρ).1 h1
  obtain ⟨hb, hB⟩ := (rl_iff hρ).1 h2
  exact ⟨ha, hb, hA, hB, notQ_of_notComm ha hb h3⟩

lemma ne_of_notQ {a b : ℝ} (hb : 0 < b) (h : ¬ Q (a / b)) : a ≠ b := by
  rintro rfl; apply h; rw [div_self hb.ne']; exact Q.one

lemma bin_facts {ρ a b : ℝ} (hρ : 0 < ρ) (h : BinTerms ρ a b) :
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
lemma bimed_common {ρ a b : ℝ} (hρ : 0 < ρ) (ha : MedialLine ρ a) (hb : MedialLine ρ b)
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

lemma fbm_facts {ρ a b : ℝ} (hρ : 0 < ρ) (h : FirstBimedTerms ρ a b) :
    0 < a ∧ 0 < b ∧ Q (((a ^ 2 + b ^ 2) / ρ ^ 2) ^ 2) ∧ ¬ Q ((a ^ 2 + b ^ 2) / ρ ^ 2) ∧
      Q (a * b / ρ ^ 2) ∧ Q (a ^ 2 / b ^ 2) ∧ a ≠ b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ha, hb, hS2, hS, hk, -, -, hne⟩ := bimed_common hρ h1 h2 h3 h4
  exact ⟨ha, hb, hS2, hS, ((ra_iff hρ).1 h5).2, hk, hne⟩

lemma sbm_facts {ρ a b : ℝ} (hρ : 0 < ρ) (h : SecondBimedTerms ρ a b) :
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

lemma major_facts {ρ a b : ℝ} (hρ : 0 < ρ) (h : MajorTerms ρ a b) :
    0 < a ∧ 0 < b ∧ Q ((a ^ 2 + b ^ 2) / ρ ^ 2) ∧ Q ((a * b / ρ ^ 2) ^ 2) ∧ ¬ Q (a * b / ρ ^ 2) := by
  obtain ⟨ha, hb, -, h4, h5⟩ := h
  obtain ⟨-, hP2, hP⟩ := (ma_iff hρ).1 h5
  exact ⟨ha, hb, ((ra_iff hρ).1 h4).2, hP2, hP⟩

lemma rm_facts {ρ a b : ℝ} (hρ : 0 < ρ) (h : RatMedTerms ρ a b) :
    0 < a ∧ 0 < b ∧ Q (((a ^ 2 + b ^ 2) / ρ ^ 2) ^ 2) ∧ ¬ Q ((a ^ 2 + b ^ 2) / ρ ^ 2) ∧
      Q (a * b / ρ ^ 2) := by
  obtain ⟨ha, hb, -, h4, h5⟩ := h
  obtain ⟨-, hS2, hS⟩ := (ma_iff hρ).1 h4
  exact ⟨ha, hb, hS2, hS, ((ra_iff hρ).1 h5).2⟩

lemma tm_facts {ρ a b : ℝ} (hρ : 0 < ρ) (h : TwoMedTerms ρ a b) :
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
lemma notCommSq {c d l : ℝ} (hc : 0 < c) (hd : 0 < d) (hl1 : 0 < 1 - l)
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


open OldestOpen.Euclid.BookI.Prop43to46Aux in
lemma cgrid {S : Set Pt} {O E W : Pt} (hO : Constructible S O) (hE : Constructible S E)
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

lemma clen {S : Set Pt} {O E W : Pt} (hOE : O ≠ E) (hO : Constructible S O) (hE : Constructible S E)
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

lemma not_sq (n b : ℕ) (hb : n < b * b) (h : ∀ r < b, r * r ≠ n) : ¬ IsSquare n := by
  rintro ⟨r, hr⟩
  by_cases hrb : r < b
  · exact h r hrb hr.symm
  · have : b * b ≤ r * r := Nat.mul_le_mul (not_lt.1 hrb) (not_lt.1 hrb)
    omega

lemma Qsqrt_iff {m n : ℕ} (hn : 0 < n) : Q (√(m : ℝ) / √(n : ℝ)) ↔ IsSquare (m * n) := by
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

lemma comm_sqrt {ρ : ℝ} (hρ : 0 < ρ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Comm (√(m : ℝ) * ρ) (√(n : ℝ) * ρ) ↔ IsSquare (m * n) := by
  have hm' : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hn' : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [comm_iff (by positivity), mul_div_mul_right _ _ hρ.ne', Qsqrt_iff hn]
  exact ⟨fun h => h.2, fun h => ⟨by positivity, h⟩⟩

lemma comm_sqrt_one {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 0 < m) :
    Comm (√(m : ℝ) * ρ) ρ ↔ IsSquare m := by
  have := comm_sqrt hρ hm one_pos
  simpa using this

lemma kind_base {ρ : ℝ} (hρ : 0 < ρ) (m1 m2 m3 : ℕ) (h2 : 0 < m2) (h3 : 0 < m3) (hsum : m1 = m2 + m3)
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

/-- The claim of X.103 - X.107 for a kind `P` of terms: a line commensurable in length with `a - b`, where
`a`, `b` are terms of kind `P`, is `c - d` for terms `c`, `d` of the same kind. -/
def SameOrder (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ ρ a b y : ℝ, 0 < ρ → P ρ a b → Comm y (a - b) → ∃ c d, P ρ c d ∧ y = c - d

/-! ## New helpers -/

lemma kitA {ρ r a b g x : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hab : a ^ 2 = b ^ 2 + g ^ 2) (hx : 0 < x) (hx2 : x ^ 2 = r * (a - b)) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ d < c ∧ x = c - d ∧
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
  have hrg : 0 < r * g := mul_pos hr hg
  have hdc : d < c := by
    have : d ^ 2 < c ^ 2 := by rw [hc2, hd2]; linarith
    nlinarith
  have hx' : x = c - d := by
    have : x ^ 2 = (c - d) ^ 2 := by rw [hx2]; linear_combination (-1 : ℝ) * hc2 - hd2 + 2 * hcd
    exact (pow_left_inj₀ hx.le (by linarith) two_ne_zero).1 this
  have key : c * (a - g) = b * d := by
    have : r * (c * (a - g) - b * d) = 0 := by linear_combination (-2 * c) * hd2 + (2 * d) * hcd
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hgne : a - g ≠ 0 := hag.ne'
  refine ⟨c, d, hc, hd, hdc, hx', ?_, ?_, ?_, ?_, ?_, ?_, ?_, by positivity⟩
  · rw [hc2]; field_simp
  · rw [hd2]; field_simp
  · rw [hcd]; field_simp
  · rw [hc2, hd2]; field_simp; ring
  · have e1 : b / ρ / (a / ρ * (1 - g / a)) = b / (a - g) := by field_simp
    rw [e1, div_eq_div_iff hd.ne' hgne]; exact key
  · rw [hc2, hd2]; field_simp
  · rw [sub_pos, div_lt_one ha]; exact hga

lemma breadthA {ρ a b r w : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hr : 0 < r) (hw : r * w = (a - b) ^ 2) :
    ∃ e f : ℝ, 0 < e ∧ 0 < f ∧ w = e - f ∧ f < e ∧
      (∃ g, 0 < g ∧ e ^ 2 = f ^ 2 + g ^ 2 ∧ g / e = |a ^ 2 / b ^ 2 - 1| / (a ^ 2 / b ^ 2 + 1)) ∧
      e / ρ = (a ^ 2 + b ^ 2) / ρ ^ 2 / (r / ρ) ∧ f / ρ = 2 * (a * b / ρ ^ 2) / (r / ρ) ∧
      e / f = (a ^ 2 + b ^ 2) / ρ ^ 2 / (2 * (a * b / ρ ^ 2)) := by
  have hab2 : a ^ 2 - b ^ 2 ≠ 0 := by
    intro h; apply hne; exact (pow_left_inj₀ ha.le hb.le two_ne_zero).1 (by linarith)
  have hsq : 0 < (a - b) ^ 2 := by have := sub_ne_zero.2 hne; positivity
  have hg0 : 0 < |a ^ 2 - b ^ 2| / r := div_pos (abs_pos.2 hab2) hr
  refine ⟨(a ^ 2 + b ^ 2) / r, 2 * (a * b) / r, by positivity, by positivity, ?_, ?_,
    ⟨|a ^ 2 - b ^ 2| / r, hg0, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have : w = (a - b) ^ 2 / r := by rw [eq_div_iff hr.ne']; linarith [hw]
    rw [this]; ring
  · exact (div_lt_div_iff_of_pos_right hr).2 (by nlinarith)
  · rw [div_pow, div_pow, div_pow, sq_abs]; field_simp; ring
  · rw [show a ^ 2 / b ^ 2 - 1 = (a ^ 2 - b ^ 2) / b ^ 2 by field_simp, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < b ^ 2)]
    field_simp
  · field_simp
  · field_simp
  · field_simp

lemma breadthA_Q {ρ a b r w : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hk : Q (a ^ 2 / b ^ 2)) (hr : 0 < r) (hw : r * w = (a - b) ^ 2) :
    ∃ e f : ℝ, 0 < e ∧ 0 < f ∧ w = e - f ∧ f < e ∧ (∃ g, 0 < g ∧ e ^ 2 = f ^ 2 + g ^ 2 ∧ Comm g e) ∧
      e / ρ = (a ^ 2 + b ^ 2) / ρ ^ 2 / (r / ρ) ∧ f / ρ = 2 * (a * b / ρ ^ 2) / (r / ρ) ∧
      e / f = (a ^ 2 + b ^ 2) / ρ ^ 2 / (2 * (a * b / ρ ^ 2)) := by
  obtain ⟨e, f, he, hf, hw', hlt, ⟨g, hg, hsq, hge⟩, E1, E2, E3⟩ := breadthA hρ ha hb hne hr hw
  exact ⟨e, f, he, hf, hw', hlt, ⟨g, hg, hsq, (comm_iff he).2 ⟨hg, by
    rw [hge]; exact ((hk.sub Q.one).abs).div (hk.add Q.one)⟩⟩, E1, E2, E3⟩

lemma notQ_ratio {k : ℝ} (hk0 : 0 < k) (hk : ¬ Q k) : ¬ Q (|k - 1| / (k + 1)) := by
  intro ht
  apply hk
  have hk1 : k + 1 ≠ 0 := by positivity
  rcases abs_choice (k - 1) with h | h
  · rw [h] at ht
    have e1 : 1 + (k - 1) / (k + 1) = 2 * k / (k + 1) := by qeqR3a
    have e2 : 1 - (k - 1) / (k + 1) = 2 / (k + 1) := by qeqR3a
    have e : k = (1 + (k - 1) / (k + 1)) / (1 - (k - 1) / (k + 1)) := by
      rw [e1, e2]; qeqR3a
    rw [e]; exact (Q.one.add ht).div (Q.one.sub ht)
  · rw [h] at ht
    have e1 : 1 - -(k - 1) / (k + 1) = 2 * k / (k + 1) := by qeqR3a
    have e2 : 1 + -(k - 1) / (k + 1) = 2 / (k + 1) := by qeqR3a
    have e : k = (1 - -(k - 1) / (k + 1)) / (1 + -(k - 1) / (k + 1)) := by
      rw [e1, e2]; qeqR3a
    rw [e]; exact (Q.one.sub ht).div (Q.one.add ht)

lemma breadthA_N {ρ a b r w : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hk : ¬ Q (a ^ 2 / b ^ 2)) (hr : 0 < r) (hw : r * w = (a - b) ^ 2) :
    ∃ e f : ℝ, 0 < e ∧ 0 < f ∧ w = e - f ∧ f < e ∧ (∃ g, 0 < g ∧ e ^ 2 = f ^ 2 + g ^ 2 ∧ ¬ Comm g e) ∧
      e / ρ = (a ^ 2 + b ^ 2) / ρ ^ 2 / (r / ρ) ∧ f / ρ = 2 * (a * b / ρ ^ 2) / (r / ρ) ∧
      e / f = (a ^ 2 + b ^ 2) / ρ ^ 2 / (2 * (a * b / ρ ^ 2)) := by
  obtain ⟨e, f, he, hf, hw', hlt, ⟨g, hg, hsq, hge⟩, E1, E2, E3⟩ := breadthA hρ ha hb hne hr hw
  exact ⟨e, f, he, hf, hw', hlt, ⟨g, hg, hsq, fun h => notQ_ratio (by positivity) hk (by
    rw [← hge]; exact ((comm_iff he).1 h).2)⟩, E1, E2, E3⟩

lemma tm_facts2 {ρ a b : ℝ} (hρ : 0 < ρ) (h : TwoMedTerms ρ a b) :
    0 < a ∧ 0 < b ∧ Q (((a ^ 2 + b ^ 2) / ρ ^ 2) ^ 2) ∧ ¬ Q ((a ^ 2 + b ^ 2) / ρ ^ 2) ∧
      Q ((a * b / ρ ^ 2) ^ 2) ∧ ¬ Q (a * b / ρ ^ 2) ∧ ¬ Q ((a ^ 2 + b ^ 2) / ρ ^ 2 * (a * b / ρ ^ 2)) := by
  obtain ⟨ha, hb, hS2, hP2, hP, hSP⟩ := tm_facts hρ h
  exact ⟨ha, hb, hS2, ((ma_iff hρ).1 h.2.2.2.1).2.2, hP2, hP, hSP⟩

lemma kn_facts {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : ¬ Comm (a ^ 2) (b ^ 2)) :
    ¬ Q (a ^ 2 / b ^ 2) ∧ a ≠ b := by
  have hkn := notQ_of_notComm (pow_pos ha 2) (pow_pos hb 2) h
  refine ⟨hkn, ?_⟩
  rintro rfl; exact hkn (by rw [div_self (by positivity)]; exact Q.one)

/-! ### Scaling by a rational -/

lemma comm_mul_iff {x y t : ℝ} (ht : t ≠ 0) : Comm (t * x) (t * y) ↔ Comm x y := by
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    have : t * (x - s * y) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 ht
    · linarith
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by ring⟩

lemma comm_qmul {x y : ℝ} {q : ℚ} (hq : 0 < q) : Comm ((q : ℝ) * x) y ↔ Comm x y := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s / q, div_pos hs hq, ?_⟩
    rw [Rat.cast_div]
    field_simp
    linear_combination h
  · rintro ⟨s, hs, rfl⟩; exact ⟨q * s, mul_pos hq hs, by push_cast; ring⟩

lemma rl_scale {ρ x : ℝ} {q : ℚ} (hq : 0 < q) (h : RatLine ρ x) : RatLine ρ ((q : ℝ) * x) := by
  obtain ⟨hx, hc⟩ := h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨mul_pos hq' hx, ?_⟩
  rw [mul_pow, show ((q : ℝ)) ^ 2 = ((q ^ 2 : ℚ) : ℝ) by push_cast; ring]
  exact (comm_qmul (pow_pos hq 2)).2 hc

lemma ra_scale {ρ A : ℝ} {q : ℚ} (hq : 0 < q) (h : RatArea ρ A) : RatArea ρ ((q : ℝ) ^ 2 * A) := by
  obtain ⟨hA, hc⟩ := h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨by positivity, ?_⟩
  rw [show ((q : ℝ)) ^ 2 = ((q ^ 2 : ℚ) : ℝ) by push_cast; ring]
  exact (comm_qmul (pow_pos hq 2)).2 hc

lemma ma_scale {ρ A : ℝ} {q : ℚ} (hq : 0 < q) (h : MedialArea ρ A) :
    MedialArea ρ ((q : ℝ) ^ 2 * A) := by
  obtain ⟨x, y, hx, hy, hn, rfl⟩ := h
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  exact ⟨q * x, q * y, rl_scale hq hx, rl_scale hq hy, fun h => hn ((comm_mul_iff hq').1 h), by ring⟩

lemma ml_scale {ρ x : ℝ} {q : ℚ} (hq : 0 < q) (h : MedialLine ρ x) : MedialLine ρ ((q : ℝ) * x) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  exact ⟨mul_pos hq' h.1, by rw [mul_pow]; exact ma_scale hq h.2⟩

lemma g_scale {a b : ℝ} {q : ℚ} (hq : 0 < q) (T : Prop → Prop)
    (h : ∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ T (Comm g a)) :
    ∃ g, 0 < g ∧ ((q : ℝ) * a) ^ 2 = ((q : ℝ) * b) ^ 2 + g ^ 2 ∧ T (Comm g ((q : ℝ) * a)) := by
  obtain ⟨g, hg, h1, h2⟩ := h
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨q * g, mul_pos (by exact_mod_cast hq) hg, by rw [mul_pow, mul_pow, mul_pow, h1]; ring, ?_⟩
  rwa [comm_mul_iff hq']

lemma bt_scale {ρ a b : ℝ} {q : ℚ} (hq : 0 < q) (h : BinTerms ρ a b) :
    BinTerms ρ ((q : ℝ) * a) ((q : ℝ) * b) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  exact ⟨rl_scale hq h.1, rl_scale hq h.2.1, fun h' => h.2.2 ((comm_mul_iff hq').1 h')⟩

lemma lt_scale {a b : ℝ} {q : ℚ} (hq : 0 < q) (h : b < a) : (q : ℝ) * b < q * a :=
  mul_lt_mul_of_pos_left h (by exact_mod_cast hq)

lemma csq_scale {a b : ℝ} {q : ℚ} (hq : 0 < q) :
    Comm (((q : ℝ) * a) ^ 2) (((q : ℝ) * b) ^ 2) ↔ Comm (a ^ 2) (b ^ 2) := by
  have hq' : (q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hq.ne')
  rw [mul_pow, mul_pow, comm_mul_iff hq']

lemma c_scale {a b : ℝ} {q : ℚ} (hq : 0 < q) :
    Comm ((q : ℝ) * a) ((q : ℝ) * b) ↔ Comm a b :=
  comm_mul_iff (by exact_mod_cast hq.ne')

lemma sum_eq (a b t : ℝ) : (t * a) ^ 2 + (t * b) ^ 2 = t ^ 2 * (a ^ 2 + b ^ 2) := by ring
lemma prod_eq (a b t : ℝ) : t * a * (t * b) = t ^ 2 * (a * b) := by ring

lemma sameOrder_of {P : ℝ → ℝ → ℝ → Prop}
    (h : ∀ (ρ a b : ℝ) (q : ℚ), 0 < ρ → 0 < q → P ρ a b → P ρ ((q : ℝ) * a) ((q : ℝ) * b)) :
    SameOrder P := by
  rintro ρ a b y hρ hP ⟨q, hq, hy⟩
  exact ⟨q * a, q * b, h ρ a b q hρ hq hP, by rw [hy]; ring⟩

/-! ### From areas to terms (X.108 - X.110) -/

lemma terms_of_areas {ρ A B : ℝ} (hρ : 0 < ρ) (hA : 0 < A) (hB : 0 < B) (hBA : B < A)
    (hA2 : Q ((A / ρ ^ 2) ^ 2)) (hB2 : Q ((B / ρ ^ 2) ^ 2)) (hAB : ¬ Q (A / B)) :
    BinTerms ρ (A / ρ) (B / ρ) ∧ B / ρ < A / ρ ∧
      ∃ g, 0 < g ∧ (A / ρ) ^ 2 = (B / ρ) ^ 2 + g ^ 2 := by
  have hlt : B / ρ < A / ρ := div_lt_div_of_pos_right hBA hρ
  have hb0 : 0 < B / ρ := by positivity
  have hd : 0 < (A / ρ) ^ 2 - (B / ρ) ^ 2 := by nlinarith
  refine ⟨⟨(rl_iff hρ).2 ⟨by positivity, by rw [show A / ρ / ρ = A / ρ ^ 2 by qeqR3a]; exact hA2⟩,
    (rl_iff hρ).2 ⟨by positivity, by rw [show B / ρ / ρ = B / ρ ^ 2 by qeqR3a]; exact hB2⟩,
    fun h => hAB ?_⟩, hlt, √((A / ρ) ^ 2 - (B / ρ) ^ 2), Real.sqrt_pos.2 hd, ?_⟩
  · obtain ⟨-, hq⟩ := (comm_iff (by positivity)).1 h
    rwa [show A / ρ / (B / ρ) = A / B by qeqR3a] at hq
  · rw [Real.sq_sqrt hd.le]; ring

/-! ### Constructions (X.87 - X.90) -/

lemma buildA (O E : Pt) (hOE : O ≠ E) (k1 m1 k2 m2 : ℕ) (h2 : 0 < k2 ^ 2 + m2 ^ 2)
    (h12 : k2 ^ 2 + m2 ^ 2 < k1 ^ 2 + m1 ^ 2) :
    ∃ A B C : Pt, Constructible {O, E} A ∧ Constructible {O, E} B ∧ Constructible {O, E} C ∧
      Sbtw ℝ A B C ∧ dist A C = √(((k1 ^ 2 + m1 ^ 2 : ℕ)) : ℝ) * dist O E ∧
      dist B C = √(((k2 ^ 2 + m2 ^ 2 : ℕ)) : ℝ) * dist O E := by
  obtain ⟨D, -, hD, -, hOD, -, -, hang, -, -, -⟩ := OldestOpen.Euclid.BookI.Prop46_true O E hOE
  have hO : Constructible {O, E} O := .base (by simp)
  have hE : Constructible {O, E} E := .base (by simp)
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at hang
  have hn : ‖D - O‖ = ‖E - O‖ := by rw [← dist_eq_norm, ← dist_eq_norm, dist_comm D O, hOD, dist_comm]
  have c1 : ((k1 ^ 2 + m1 ^ 2 : ℕ) : ℝ) = (k1 : ℝ) ^ 2 + (m1 : ℝ) ^ 2 := by push_cast; ring
  have c2 : ((k2 ^ 2 + m2 ^ 2 : ℕ) : ℝ) = (k2 : ℝ) ^ 2 + (m2 : ℝ) ^ 2 := by push_cast; ring
  have hs2 : 0 < √((k2 : ℝ) ^ 2 + (m2 : ℝ) ^ 2) := Real.sqrt_pos.2 (by rw [← c2]; exact_mod_cast h2)
  have hs12 : √((k2 : ℝ) ^ 2 + (m2 : ℝ) ^ 2) < √((k1 : ℝ) ^ 2 + (m1 : ℝ) ^ 2) := by
    rw [← c1, ← c2]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast h12)
  have hA := clen hOE hO hE hD hang hn k1 m1
  have hB := clen hOE hO hE hD hang hn k2 m2
  rw [c1, c2]
  generalize √((k1 : ℝ) ^ 2 + (m1 : ℝ) ^ 2) = s1 at *
  generalize √((k2 : ℝ) ^ 2 + (m2 : ℝ) ^ 2) = s2 at *
  have hs1 : 0 < s1 := by linarith
  have he : E - O ≠ 0 := sub_ne_zero.2 hOE.symm
  refine ⟨_, _, O, hA, hB, hO, ⟨⟨(s1 - s2) / s1, ⟨by
      exact div_nonneg (by linarith) hs1.le, (div_le_one hs1).2 (by linarith)⟩, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      show O - (O + s1 • (E - O)) = (-s1) • (E - O) by module, smul_smul,
      show (s1 - s2) / s1 * -s1 = s2 - s1 by field_simp; ring]
    module
  · intro h
    have : (s2 - s1) • (E - O) = 0 := by
      rw [sub_smul]; have h' := congrArg (fun X => X - O) h; simp only [add_sub_cancel_left] at h'
      rw [h', sub_self]
    rcases smul_eq_zero.1 this with h' | h'
    · linarith
    · exact he h'
  · intro h
    have : s2 • (E - O) = 0 := by
      have h' := congrArg (fun X => X - O) h; simpa using h'
    rcases smul_eq_zero.1 this with h' | h'
    · linarith
    · exact he h'
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs1.le, dist_comm, dist_eq_norm]
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs2.le, dist_comm, dist_eq_norm]

end Ha

open Ha

/-! ## Statements -/

/-- euclid-elements-x-87 (X.87): "To find the third apotome." -/
def c01 : Prop := ∀ O E : Pt, O ≠ E → ∃ A B C : Pt, Constructible {O, E} A ∧ Constructible {O, E} B ∧
  Constructible {O, E} C ∧ Sbtw ℝ A B C ∧ ThirdOrd (dist O E) (dist A C) (dist B C)

/-- euclid-elements-x-88 (X.88): "To find the fourth apotome." -/
def c02 : Prop := ∀ O E : Pt, O ≠ E → ∃ A B C : Pt, Constructible {O, E} A ∧ Constructible {O, E} B ∧
  Constructible {O, E} C ∧ Sbtw ℝ A B C ∧ FourthOrd (dist O E) (dist A C) (dist B C)

/-- euclid-elements-x-89 (X.89): "To find the fifth apotome." -/
def c03 : Prop := ∀ O E : Pt, O ≠ E → ∃ A B C : Pt, Constructible {O, E} A ∧ Constructible {O, E} B ∧
  Constructible {O, E} C ∧ Sbtw ℝ A B C ∧ FifthOrd (dist O E) (dist A C) (dist B C)

/-- euclid-elements-x-90 (X.90): "To find the sixth apotome." -/
def c04 : Prop := ∀ O E : Pt, O ≠ E → ∃ A B C : Pt, Constructible {O, E} A ∧ Constructible {O, E} B ∧
  Constructible {O, E} C ∧ Sbtw ℝ A B C ∧ SixthOrd (dist O E) (dist A C) (dist B C)

/-- euclid-elements-x-91 (X.91): "If an area be contained by a rational straight line and a first apotome, the
side of the area is an apotome." -/
def c05 : Prop := ∀ ρ r a b x : ℝ, 0 < ρ → Comm r ρ → FirstOrd ρ a b → 0 < x → x ^ 2 = r * (a - b) →
  ∃ c d, BinTerms ρ c d ∧ d < c ∧ x = c - d

/-- euclid-elements-x-92 (X.92): "If an area be contained by a rational straight line and a second apotome, the
side of the area is a first apotome of a medial straight line." -/
def c06 : Prop := ∀ ρ r a b x : ℝ, 0 < ρ → Comm r ρ → SecondOrd ρ a b → 0 < x → x ^ 2 = r * (a - b) →
  ∃ c d, FirstBimedTerms ρ c d ∧ d < c ∧ x = c - d

/-- euclid-elements-x-93 (X.93): "If an area be contained by a rational straight line and a third apotome, the
side of the area is a second apotome of a medial straight line." -/
def c07 : Prop := ∀ ρ r a b x : ℝ, 0 < ρ → Comm r ρ → ThirdOrd ρ a b → 0 < x → x ^ 2 = r * (a - b) →
  ∃ c d, SecondBimedTerms ρ c d ∧ d < c ∧ x = c - d

/-- euclid-elements-x-94 (X.94): "If an area be contained by a rational straight line and a fourth apotome, the
side of the area is minor." -/
def c08 : Prop := ∀ ρ r a b x : ℝ, 0 < ρ → Comm r ρ → FourthOrd ρ a b → 0 < x → x ^ 2 = r * (a - b) →
  ∃ c d, MajorTerms ρ c d ∧ d < c ∧ x = c - d

/-- euclid-elements-x-95 (X.95): "If an area be contained by a rational straight line and a fifth apotome, the
side of the area is a straight line which produces with a rational area a medial whole." -/
def c09 : Prop := ∀ ρ r a b x : ℝ, 0 < ρ → Comm r ρ → FifthOrd ρ a b → 0 < x → x ^ 2 = r * (a - b) →
  ∃ c d, RatMedTerms ρ c d ∧ d < c ∧ x = c - d

/-- euclid-elements-x-96 (X.96): "If an area be contained by a rational straight line and a sixth apotome, the
side of the area is a straight line which produces with a medial area a medial whole." -/
def c10 : Prop := ∀ ρ r a b x : ℝ, 0 < ρ → Comm r ρ → SixthOrd ρ a b → 0 < x → x ^ 2 = r * (a - b) →
  ∃ c d, TwoMedTerms ρ c d ∧ d < c ∧ x = c - d

/-- euclid-elements-x-97 (X.97): "The square on an apotome applied to a rational straight line produces as
breadth a first apotome." -/
def c11 : Prop := ∀ ρ a b r w : ℝ, 0 < ρ → BinTerms ρ a b → b < a → Comm r ρ → r * w = (a - b) ^ 2 →
  ∃ e f, FirstOrd ρ e f ∧ w = e - f

/-- euclid-elements-x-98 (X.98): "The square on a first apotome of a medial straight line applied to a rational
straight line produces as breadth a second apotome." -/
def c12 : Prop := ∀ ρ a b r w : ℝ, 0 < ρ → FirstBimedTerms ρ a b → b < a → Comm r ρ → r * w = (a - b) ^ 2 →
  ∃ e f, SecondOrd ρ e f ∧ w = e - f

/-- euclid-elements-x-99 (X.99): "The square on a second apotome of a medial straight line applied to a
rational straight line produces as breadth a third apotome." -/
def c13 : Prop := ∀ ρ a b r w : ℝ, 0 < ρ → SecondBimedTerms ρ a b → b < a → Comm r ρ → r * w = (a - b) ^ 2 →
  ∃ e f, ThirdOrd ρ e f ∧ w = e - f

/-- euclid-elements-x-100 (X.100): "The square on a minor straight line applied to a rational straight line
produces as breadth a fourth apotome." -/
def c14 : Prop := ∀ ρ a b r w : ℝ, 0 < ρ → MajorTerms ρ a b → b < a → Comm r ρ → r * w = (a - b) ^ 2 →
  ∃ e f, FourthOrd ρ e f ∧ w = e - f

/-- euclid-elements-x-101 (X.101): "The square on the straight line which produces with a rational area a
medial whole, if applied to a rational straight line, produces as breadth a fifth apotome." -/
def c15 : Prop := ∀ ρ a b r w : ℝ, 0 < ρ → RatMedTerms ρ a b → b < a → Comm r ρ → r * w = (a - b) ^ 2 →
  ∃ e f, FifthOrd ρ e f ∧ w = e - f

/-- euclid-elements-x-102 (X.102): "The square on the straight line which produces with a medial area a medial
whole, if applied to a rational straight line, produces as breadth a sixth apotome." -/
def c16 : Prop := ∀ ρ a b r w : ℝ, 0 < ρ → TwoMedTerms ρ a b → b < a → Comm r ρ → r * w = (a - b) ^ 2 →
  ∃ e f, SixthOrd ρ e f ∧ w = e - f

/-- euclid-elements-x-103 (X.103): "A straight line commensurable in length with an apotome is an apotome and
the same in order." -/
def c17 : Prop := SameOrder FirstOrd ∧ SameOrder SecondOrd ∧ SameOrder ThirdOrd ∧ SameOrder FourthOrd ∧
  SameOrder FifthOrd ∧ SameOrder SixthOrd

/-- euclid-elements-x-104 (X.104): "A straight line commensurable with an apotome of a medial straight line is
an apotome of a medial straight line and the same in order." -/
def c18 : Prop := SameOrder (fun ρ a b => FirstBimedTerms ρ a b ∧ b < a) ∧
  SameOrder (fun ρ a b => SecondBimedTerms ρ a b ∧ b < a)

/-- euclid-elements-x-105 (X.105): "A straight line commensurable with a minor straight line is minor." -/
def c19 : Prop := SameOrder (fun ρ a b => MajorTerms ρ a b ∧ b < a)

/-- euclid-elements-x-106 (X.106): "A straight line commensurable with that which produces with a rational area a
medial whole is a straight line which produces with a rational area a medial whole." -/
def c20 : Prop := SameOrder (fun ρ a b => RatMedTerms ρ a b ∧ b < a)

/-- euclid-elements-x-107 (X.107): "A straight line commensurable with that which produces with a medial area a
medial whole is itself also a straight line which produces with a medial area a medial whole." -/
def c21 : Prop := SameOrder (fun ρ a b => TwoMedTerms ρ a b ∧ b < a)

/-- euclid-elements-x-108 (X.108): "If from a rational area a medial area be subtracted, the straight line
which produces the remaining area becomes one of two irrational straight lines, either an apotome or a minor
straight line." -/
def c22 : Prop := ∀ ρ R M x : ℝ, 0 < ρ → RatArea ρ R → MedialArea ρ M → M < R → 0 < x → x ^ 2 = R - M →
  (∃ c d, BinTerms ρ c d ∧ d < c ∧ x = c - d) ∨ (∃ c d, MajorTerms ρ c d ∧ d < c ∧ x = c - d)

/-- euclid-elements-x-109 (X.109): "If from a medial area a rational area be subtracted, two other irrational
straight lines arise, either a first apotome of a medial straight line or a straight line which produces with a
rational area a medial whole." -/
def c23 : Prop := ∀ ρ M R x : ℝ, 0 < ρ → MedialArea ρ M → RatArea ρ R → R < M → 0 < x → x ^ 2 = M - R →
  (∃ c d, FirstBimedTerms ρ c d ∧ d < c ∧ x = c - d) ∨ (∃ c d, RatMedTerms ρ c d ∧ d < c ∧ x = c - d)

/-- euclid-elements-x-110 (X.110): "If from a medial area there be subtracted a medial area incommensurable with
the whole, the two remaining irrational straight lines arise, either a second apotome of a medial straight line
or a straight line which produces with a medial area a medial whole." -/
def c24 : Prop := ∀ ρ M N x : ℝ, 0 < ρ → MedialArea ρ M → MedialArea ρ N → ¬ Comm N M → N < M → 0 < x →
  x ^ 2 = M - N →
  (∃ c d, SecondBimedTerms ρ c d ∧ d < c ∧ x = c - d) ∨ (∃ c d, TwoMedTerms ρ c d ∧ d < c ∧ x = c - d)

/-- euclid-elements-x-111 (X.111): "The apotome is not the same with the binomial." -/
def c25 : Prop := ∀ ρ a b c d : ℝ, 0 < ρ → BinTerms ρ a b → b < a → BinTerms ρ c d → a - b ≠ c + d

/-! ## Proofs: X.87 - X.90 -/

theorem c01_true : c01 := by
  intro O E hOE
  have hρ : 0 < dist O E := dist_pos.2 hOE
  obtain ⟨A, B, C, hA, hB, hC, hs, h1, h2⟩ := buildA O E hOE 3 3 3 1 (by norm_num) (by norm_num)
  refine ⟨A, B, C, hA, hB, hC, hs, ?_⟩
  rw [h1, h2]
  obtain ⟨hbt, hlt, hg, hsq⟩ := kind_base hρ (3 ^ 2 + 3 ^ 2) (3 ^ 2 + 1 ^ 2) 8 (by norm_num) (by norm_num)
    (by norm_num) (not_sq _ 14 (by norm_num) (by decide))
  exact ⟨hbt, hlt, ⟨_, hg, hsq, (comm_sqrt hρ (by norm_num) (by norm_num)).2 ⟨12, by norm_num⟩⟩,
    fun h => not_sq _ 5 (by norm_num) (by decide) ((comm_sqrt_one hρ (by norm_num)).1 h),
    fun h => not_sq _ 4 (by norm_num) (by decide) ((comm_sqrt_one hρ (by norm_num)).1 h)⟩

theorem c02_true : c02 := by
  intro O E hOE
  have hρ : 0 < dist O E := dist_pos.2 hOE
  obtain ⟨A, B, C, hA, hB, hC, hs, h1, h2⟩ := buildA O E hOE 2 0 1 1 (by norm_num) (by norm_num)
  refine ⟨A, B, C, hA, hB, hC, hs, ?_⟩
  rw [h1, h2]
  obtain ⟨hbt, hlt, hg, hsq⟩ := kind_base hρ (2 ^ 2 + 0 ^ 2) (1 ^ 2 + 1 ^ 2) 2 (by norm_num) (by norm_num)
    (by norm_num) (not_sq _ 3 (by norm_num) (by decide))
  exact ⟨hbt, hlt, ⟨_, hg, hsq,
    fun h => not_sq _ 3 (by norm_num) (by decide) ((comm_sqrt hρ (by norm_num) (by norm_num)).1 h)⟩,
    (comm_sqrt_one hρ (by norm_num)).2 ⟨2, by norm_num⟩⟩

theorem c03_true : c03 := by
  intro O E hOE
  have hρ : 0 < dist O E := dist_pos.2 hOE
  obtain ⟨A, B, C, hA, hB, hC, hs, h1, h2⟩ := buildA O E hOE 1 1 1 0 (by norm_num) (by norm_num)
  refine ⟨A, B, C, hA, hB, hC, hs, ?_⟩
  rw [h1, h2]
  obtain ⟨hbt, hlt, hg, hsq⟩ := kind_base hρ (1 ^ 2 + 1 ^ 2) (1 ^ 2 + 0 ^ 2) 1 (by norm_num) (by norm_num)
    (by norm_num) (not_sq _ 2 (by norm_num) (by decide))
  exact ⟨hbt, hlt, ⟨_, hg, hsq,
    fun h => not_sq _ 2 (by norm_num) (by decide) ((comm_sqrt hρ (by norm_num) (by norm_num)).1 h)⟩,
    (comm_sqrt_one hρ (by norm_num)).2 ⟨1, by norm_num⟩⟩

theorem c04_true : c04 := by
  intro O E hOE
  have hρ : 0 < dist O E := dist_pos.2 hOE
  obtain ⟨A, B, C, hA, hB, hC, hs, h1, h2⟩ := buildA O E hOE 2 1 1 1 (by norm_num) (by norm_num)
  refine ⟨A, B, C, hA, hB, hC, hs, ?_⟩
  rw [h1, h2]
  obtain ⟨hbt, hlt, hg, hsq⟩ := kind_base hρ (2 ^ 2 + 1 ^ 2) (1 ^ 2 + 1 ^ 2) 3 (by norm_num) (by norm_num)
    (by norm_num) (not_sq _ 4 (by norm_num) (by decide))
  exact ⟨hbt, hlt, ⟨_, hg, hsq,
    fun h => not_sq _ 4 (by norm_num) (by decide) ((comm_sqrt hρ (by norm_num) (by norm_num)).1 h)⟩,
    fun h => not_sq _ 3 (by norm_num) (by decide) ((comm_sqrt_one hρ (by norm_num)).1 h),
    fun h => not_sq _ 2 (by norm_num) (by decide) ((comm_sqrt_one hρ (by norm_num)).1 h)⟩

/-! ## Proofs: X.91 - X.96 -/

theorem c05_true : c05 := by
  intro ρ r a b x hρ hr h hx hx2
  obtain ⟨hbt, -, ⟨g, hg, hab, hgc⟩, haρ⟩ := h
  obtain ⟨ha, hb, hA, hB, hn⟩ := bin_basic hρ hbt
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨c, d, hc, hd, hdc, rfl, E1, E2, E3, E4, E5, E6, hl1, hl0⟩ := kitA hρ hr0 ha hb hg hab hx hx2
  have hl := ((comm_iff ha).1 hgc).2
  have hα := ((comm_iff hρ).1 haρ).2
  rw [show a / b = a / ρ / (b / ρ) by field_simp] at hn
  have hα0 : 0 < a / ρ := by positivity
  have hκ0 : 0 < r / ρ := by positivity
  generalize a / ρ = α at *
  generalize b / ρ = β at *
  generalize r / ρ = κ at *
  generalize g / a = l at *
  refine ⟨c, d, ⟨(rl_iff hρ).2 ⟨hc, ?_⟩, (rl_iff hρ).2 ⟨hd, ?_⟩, ?_⟩, hdc, rfl⟩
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

theorem c06_true : c06 := by
  intro ρ r a b x hρ hr h hx hx2
  obtain ⟨hbt, -, ⟨g, hg, hab, hgc⟩, hbρ⟩ := h
  obtain ⟨ha, hb, hA, hB, hn⟩ := bin_basic hρ hbt
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨c, d, hc, hd, hdc, rfl, E1, E2, E3, E4, E5, E6, hl1, hl0⟩ := kitA hρ hr0 ha hb hg hab hx hx2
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
    (ra_iff hρ).2 ⟨by positivity, by rw [E3]; exact (hκ.mul hβ).div Q.two⟩⟩, hdc, rfl⟩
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

theorem c07_true : c07 := by
  intro ρ r a b x hρ hr h hx hx2
  obtain ⟨hbt, -, ⟨g, hg, hab, hgc⟩, haρ, hbρ⟩ := h
  obtain ⟨ha, hb, hA, hB, hn⟩ := bin_basic hρ hbt
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨c, d, hc, hd, hdc, rfl, E1, E2, E3, E4, E5, E6, hl1, hl0⟩ := kitA hρ hr0 ha hb hg hab hx hx2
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
    (ma_iff hρ).2 ⟨by positivity, ?_, ?_⟩⟩, hdc, rfl⟩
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

theorem c08_true : c08 := by
  intro ρ r a b x hρ hr h hx hx2
  obtain ⟨hbt, -, ⟨g, hg, hab, hgc⟩, haρ⟩ := h
  obtain ⟨ha, hb, hA, hB, hn⟩ := bin_basic hρ hbt
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨c, d, hc, hd, hdc, rfl, E1, E2, E3, E4, E5, E6, hl1, hl0⟩ := kitA hρ hr0 ha hb hg hab hx hx2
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
    (ma_iff hρ).2 ⟨by positivity, ?_, ?_⟩⟩, hdc, rfl⟩
  · rw [E3, show (κ * β / 2) ^ 2 = (κ / 2) ^ 2 * β ^ 2 by ring]
    exact ((hκ.div Q.two).pow 2).mul hB
  · rw [E3]; intro h; apply hn
    have e : β = κ * β / 2 * 2 / κ := by field_simp
    have hβ : Q β := by rw [e]; exact (h.mul Q.two).div hκ
    exact hα.div hβ

theorem c09_true : c09 := by
  intro ρ r a b x hρ hr h hx hx2
  obtain ⟨hbt, -, ⟨g, hg, hab, hgc⟩, hbρ⟩ := h
  obtain ⟨ha, hb, hA, hB, hn⟩ := bin_basic hρ hbt
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨c, d, hc, hd, hdc, rfl, E1, E2, E3, E4, E5, E6, hl1, hl0⟩ := kitA hρ hr0 ha hb hg hab hx hx2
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
    (ra_iff hρ).2 ⟨by positivity, by rw [E3]; exact (hκ.mul hβ).div Q.two⟩⟩, hdc, rfl⟩
  · rw [E4, mul_pow]; exact (hκ.pow 2).mul hA
  · rw [E4]; intro h; apply hn
    have e : α = κ * α / κ := by field_simp
    have hα : Q α := by rw [e]; exact h.div hκ
    exact hα.div hβ

theorem c10_true : c10 := by
  intro ρ r a b x hρ hr h hx hx2
  obtain ⟨hbt, -, ⟨g, hg, hab, hgc⟩, haρ, hbρ⟩ := h
  obtain ⟨ha, hb, hA, hB, hn⟩ := bin_basic hρ hbt
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨c, d, hc, hd, hdc, rfl, E1, E2, E3, E4, E5, E6, hl1, hl0⟩ := kitA hρ hr0 ha hb hg hab hx hx2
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
    (ma_iff hρ).2 ⟨by positivity, ?_, ?_⟩, ?_⟩, hdc, rfl⟩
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


/-! ## Proofs: X.97 - X.99 -/

theorem c11_true : c11 := by
  intro ρ a b r w hρ h _ hr hw
  obtain ⟨ha, hb, hS, hP2, hP, hk, hne⟩ := bin_facts hρ h
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨e, f, he, hf, rfl, hlt, hg, Ee, Ef, Eef⟩ := breadthA_Q hρ ha hb hne hk hr0 hw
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

theorem c12_true : c12 := by
  intro ρ a b r w hρ h _ hr hw
  obtain ⟨ha, hb, hS2, hSn, hP, hk, hne⟩ := fbm_facts hρ h
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨e, f, he, hf, rfl, hlt, hg, Ee, Ef, Eef⟩ := breadthA_Q hρ ha hb hne hk hr0 hw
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

theorem c13_true : c13 := by
  intro ρ a b r w hρ h _ hr hw
  obtain ⟨ha, hb, hS2, hSn, hP2, hPn, hSPn, hk, hne⟩ := sbm_facts hρ h
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨e, f, he, hf, rfl, hlt, hg, Ee, Ef, Eef⟩ := breadthA_Q hρ ha hb hne hk hr0 hw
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



/-! ## Proofs: X.100 - X.102 -/

theorem c14_true : c14 := by
  intro ρ a b r w hρ h _ hr hw
  obtain ⟨ha, hb, hS, hP2, hPn⟩ := major_facts hρ h
  obtain ⟨hkn, hne⟩ := kn_facts ha hb h.2.2.1
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨e, f, he, hf, rfl, hlt, hg, Ee, Ef, Eef⟩ := breadthA_N hρ ha hb hne hkn hr0 hw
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
  apply hPn
  have e1 : P = S / (2 * (S / (2 * P))) := by field_simp
  rw [e1]; exact hS.div (Q.two.mul hq)

theorem c15_true : c15 := by
  intro ρ a b r w hρ h _ hr hw
  obtain ⟨ha, hb, hS2, hSn, hP⟩ := rm_facts hρ h
  obtain ⟨hkn, hne⟩ := kn_facts ha hb h.2.2.1
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨e, f, he, hf, rfl, hlt, hg, Ee, Ef, Eef⟩ := breadthA_N hρ ha hb hne hkn hr0 hw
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

theorem c16_true : c16 := by
  intro ρ a b r w hρ h _ hr hw
  obtain ⟨ha, hb, hS2, hSn, hP2, hPn, hSPn⟩ := tm_facts2 hρ h
  obtain ⟨hkn, hne⟩ := kn_facts ha hb h.2.2.1
  obtain ⟨hr0, hκ⟩ := (comm_iff hρ).1 hr
  obtain ⟨e, f, he, hf, rfl, hlt, hg, Ee, Ef, Eef⟩ := breadthA_N hρ ha hb hne hkn hr0 hw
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

/-! ## Proofs: X.103 - X.107 -/

theorem c17_true : c17 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply sameOrder_of <;>
    rintro ρ a b q hρ hq ⟨h1, h2, h3, h4⟩
  · exact ⟨bt_scale hq h1, lt_scale hq h2, g_scale hq id h3, (comm_qmul hq).2 h4⟩
  · exact ⟨bt_scale hq h1, lt_scale hq h2, g_scale hq id h3, (comm_qmul hq).2 h4⟩
  · exact ⟨bt_scale hq h1, lt_scale hq h2, g_scale hq id h3,
      fun h => h4.1 ((comm_qmul hq).1 h), fun h => h4.2 ((comm_qmul hq).1 h)⟩
  · exact ⟨bt_scale hq h1, lt_scale hq h2, g_scale hq Not h3, (comm_qmul hq).2 h4⟩
  · exact ⟨bt_scale hq h1, lt_scale hq h2, g_scale hq Not h3, (comm_qmul hq).2 h4⟩
  · exact ⟨bt_scale hq h1, lt_scale hq h2, g_scale hq Not h3,
      fun h => h4.1 ((comm_qmul hq).1 h), fun h => h4.2 ((comm_qmul hq).1 h)⟩

theorem c18_true : c18 := by
  refine ⟨?_, ?_⟩ <;> apply sameOrder_of <;> rintro ρ a b q hρ hq ⟨⟨h1, h2, h3, h4, h5⟩, hlt⟩
  · refine ⟨⟨ml_scale hq h1, ml_scale hq h2, (csq_scale hq).2 h3, fun h => h4 ((c_scale hq).1 h), ?_⟩,
      lt_scale hq hlt⟩
    rw [prod_eq]; exact ra_scale hq h5
  · refine ⟨⟨ml_scale hq h1, ml_scale hq h2, (csq_scale hq).2 h3, fun h => h4 ((c_scale hq).1 h), ?_⟩,
      lt_scale hq hlt⟩
    rw [prod_eq]; exact ma_scale hq h5

theorem c19_true : c19 := by
  apply sameOrder_of
  rintro ρ a b q hρ hq ⟨⟨ha, hb, h3, h4, h5⟩, hlt⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨⟨mul_pos hq0 ha, mul_pos hq0 hb, fun h => h3 ((csq_scale hq).1 h), ?_, ?_⟩, lt_scale hq hlt⟩
  · rw [sum_eq]; exact ra_scale hq h4
  · rw [prod_eq]; exact ma_scale hq h5

theorem c20_true : c20 := by
  apply sameOrder_of
  rintro ρ a b q hρ hq ⟨⟨ha, hb, h3, h4, h5⟩, hlt⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨⟨mul_pos hq0 ha, mul_pos hq0 hb, fun h => h3 ((csq_scale hq).1 h), ?_, ?_⟩, lt_scale hq hlt⟩
  · rw [sum_eq]; exact ma_scale hq h4
  · rw [prod_eq]; exact ra_scale hq h5

theorem c21_true : c21 := by
  apply sameOrder_of
  rintro ρ a b q hρ hq ⟨⟨ha, hb, h3, h4, h5, h6⟩, hlt⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq2 : (q : ℝ) ^ 2 ≠ 0 := by positivity
  refine ⟨⟨mul_pos hq0 ha, mul_pos hq0 hb, fun h => h3 ((csq_scale hq).1 h), ?_, ?_, ?_⟩, lt_scale hq hlt⟩
  · rw [sum_eq]; exact ma_scale hq h4
  · rw [prod_eq]; exact ma_scale hq h5
  · rw [sum_eq, prod_eq, comm_mul_iff hq2]; exact h6

/-! ## Proofs: X.108 - X.110 -/

lemma Ha.commSelfR {ρ : ℝ} : Comm ρ ρ := ⟨1, one_pos, by simp⟩

theorem c22_true : c22 := by
  intro ρ R M x hρ hR hM hlt hx hx2
  obtain ⟨hR0, hRq⟩ := (ra_iff hρ).1 hR
  obtain ⟨hM0, hM2, hMn⟩ := (ma_iff hρ).1 hM
  have hAB : ¬ Q (R / M) := fun h => hMn (by
    have e : M / ρ ^ 2 = R / ρ ^ 2 / (R / M) := by qeqR3a
    rw [e]; exact hRq.div h)
  obtain ⟨hbt, hba, g, hg, hsq⟩ := terms_of_areas hρ hR0 hM0 hlt (hRq.pow 2) hM2 hAB
  have hx2' : x ^ 2 = ρ * (R / ρ - M / ρ) := by rw [hx2]; qeqR3a
  have haρ : Comm (R / ρ) ρ := (comm_iff hρ).2 ⟨by positivity, by
    rw [show R / ρ / ρ = R / ρ ^ 2 by qeqR3a]; exact hRq⟩
  by_cases hgc : Comm g (R / ρ)
  · left; exact c05_true ρ ρ (R / ρ) (M / ρ) x hρ commSelfR ⟨hbt, hba, ⟨g, hg, hsq, hgc⟩, haρ⟩ hx hx2'
  · right; exact c08_true ρ ρ (R / ρ) (M / ρ) x hρ commSelfR ⟨hbt, hba, ⟨g, hg, hsq, hgc⟩, haρ⟩ hx hx2'

theorem c23_true : c23 := by
  intro ρ M R x hρ hM hR hlt hx hx2
  obtain ⟨hR0, hRq⟩ := (ra_iff hρ).1 hR
  obtain ⟨hM0, hM2, hMn⟩ := (ma_iff hρ).1 hM
  have hAB : ¬ Q (M / R) := fun h => hMn (by
    have e : M / ρ ^ 2 = M / R * (R / ρ ^ 2) := by qeqR3a
    rw [e]; exact h.mul hRq)
  obtain ⟨hbt, hba, g, hg, hsq⟩ := terms_of_areas hρ hM0 hR0 hlt hM2 (hRq.pow 2) hAB
  have hx2' : x ^ 2 = ρ * (M / ρ - R / ρ) := by rw [hx2]; qeqR3a
  have hbρ : Comm (R / ρ) ρ := (comm_iff hρ).2 ⟨by positivity, by
    rw [show R / ρ / ρ = R / ρ ^ 2 by qeqR3a]; exact hRq⟩
  by_cases hgc : Comm g (M / ρ)
  · left; exact c06_true ρ ρ (M / ρ) (R / ρ) x hρ commSelfR ⟨hbt, hba, ⟨g, hg, hsq, hgc⟩, hbρ⟩ hx hx2'
  · right; exact c09_true ρ ρ (M / ρ) (R / ρ) x hρ commSelfR ⟨hbt, hba, ⟨g, hg, hsq, hgc⟩, hbρ⟩ hx hx2'

theorem c24_true : c24 := by
  intro ρ M N x hρ hM hN hNM hlt hx hx2
  obtain ⟨hM0, hM2, hMn⟩ := (ma_iff hρ).1 hM
  obtain ⟨hN0, hN2, hNn⟩ := (ma_iff hρ).1 hN
  have hAB : ¬ Q (M / N) := fun h => notQ_of_notComm hN0 hM0 hNM (by
    have e : N / M = 1 / (M / N) := by qeqR3a
    rw [e]; exact Q.one.div h)
  obtain ⟨hbt, hba, g, hg, hsq⟩ := terms_of_areas hρ hM0 hN0 hlt hM2 hN2 hAB
  have hx2' : x ^ 2 = ρ * (M / ρ - N / ρ) := by rw [hx2]; qeqR3a
  have haρ : ¬ Comm (M / ρ) ρ := fun h => hMn (by
    obtain ⟨-, hq⟩ := (comm_iff hρ).1 h
    rwa [show M / ρ / ρ = M / ρ ^ 2 by qeqR3a] at hq)
  have hbρ : ¬ Comm (N / ρ) ρ := fun h => hNn (by
    obtain ⟨-, hq⟩ := (comm_iff hρ).1 h
    rwa [show N / ρ / ρ = N / ρ ^ 2 by qeqR3a] at hq)
  by_cases hgc : Comm g (M / ρ)
  · left
    exact c07_true ρ ρ (M / ρ) (N / ρ) x hρ commSelfR ⟨hbt, hba, ⟨g, hg, hsq, hgc⟩, haρ, hbρ⟩ hx hx2'
  · right
    exact c10_true ρ ρ (M / ρ) (N / ρ) x hρ commSelfR ⟨hbt, hba, ⟨g, hg, hsq, hgc⟩, haρ, hbρ⟩ hx hx2'

/-! ## Proof: X.111 -/

theorem c25_true : c25 := by
  intro ρ a b c d hρ hab _ hcd heq
  obtain ⟨ha, hb, hS, hP2, hPn, -, -⟩ := bin_facts hρ hab
  obtain ⟨hc, hd, hS', hP2', -, -, -⟩ := bin_facts hρ hcd
  have key : (a - b) ^ 2 / ρ ^ 2 = (c + d) ^ 2 / ρ ^ 2 := by rw [heq]
  have e1 : (a - b) ^ 2 / ρ ^ 2 = (a ^ 2 + b ^ 2) / ρ ^ 2 - 2 * (a * b / ρ ^ 2) := by ring
  have e2 : (c + d) ^ 2 / ρ ^ 2 = (c ^ 2 + d ^ 2) / ρ ^ 2 + 2 * (c * d / ρ ^ 2) := by ring
  have hsum : a * b / ρ ^ 2 + c * d / ρ ^ 2 =
      ((a ^ 2 + b ^ 2) / ρ ^ 2 - (c ^ 2 + d ^ 2) / ρ ^ 2) / 2 := by linarith
  have hP0 : 0 < a * b / ρ ^ 2 := by positivity
  have hP0' : 0 < c * d / ρ ^ 2 := by positivity
  generalize a * b / ρ ^ 2 = P at *
  generalize c * d / ρ ^ 2 = P' at *
  have ht : Q (P + P') := by rw [hsum]; exact (hS.sub hS').div Q.two
  have hne : P + P' ≠ 0 := (add_pos hP0 hP0').ne'
  apply hPn
  have e : P = ((P + P') ^ 2 + P ^ 2 - P' ^ 2) / (2 * (P + P')) := by qeqR3a
  rw [e]; exact (((ht.pow 2).add hP2).sub hP2').div (Q.two.mul ht)

end OldestOpen.Listed.r3u01
