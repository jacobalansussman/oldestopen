import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
Unit r2u09, half b (Euclid, *Elements* X.21 lemma to X.40).

Conventions.
* Lines and areas are positive reals. Two magnitudes `a`, `b` are commensurable (`commens a b`,
  Def. X.1; "commensurable" without qualification means in length) when `a = q * b` for a
  rational `q`. Lines are commensurable in square when their squares are commensurable.
* Book X is relative to an assigned rational line `ρ > 0` (Def. X.3). A line `x` is rational
  (`ratLine ρ x`) when it is commensurable with `ρ` in length and square or in square only, i.e.
  `x²` is commensurable with `ρ²`; otherwise it is irrational (`irrLine ρ x`). An area is rational
  (`ratArea ρ A`) when it is commensurable with `ρ²` (Def. X.4).
* A medial area (X.21) is one equal to the rectangle contained by rational lines commensurable in
  square only; a medial line (`medialLine ρ x`) is the side of a square equal to a medial area.
* "To find" lines (X.27-35) is a straightedge-and-compass construction from the assigned rational
  line, given as a segment `AB` (`ρ = dist A B`): the found lines are segments between points
  constructible from `{A, B}` (`Found`).
* "Let it be called ..." (X.36-40) is a naming posit and is not stated; the irrationality is.
* Numbers (X.28 lemmas) are positive natural numbers; `m`, `n` are similar plane numbers
  (Def. VII.21) when `m = a b`, `n = c d` with proportional sides `a : b = c : d`.
-/

namespace OldestOpen.Listed.r2u09

open OldestOpen.Euclid OldestOpen.Euclid.BookI.Prop43to46Aux EuclideanGeometry

/-! Book X vocabulary for this half (in its own namespace, to avoid clashes with half a). -/
namespace XB

/-- `a` and `b` are commensurable (in length): `a = q b` with `q` rational. -/
def commens (a b : ℝ) : Prop := ∃ q : ℚ, a = q * b

/-- `x` is a rational line relative to the assigned rational line `ρ`. -/
def ratLine (ρ x : ℝ) : Prop := commens (x ^ 2) (ρ ^ 2)

/-- `x` is an irrational line relative to `ρ`. -/
def irrLine (ρ x : ℝ) : Prop := ¬ commens (x ^ 2) (ρ ^ 2)

/-- `A` is a rational area relative to `ρ`. -/
def ratArea (ρ A : ℝ) : Prop := commens A (ρ ^ 2)

/-- A medial area: the rectangle contained by rational lines commensurable in square only. -/
def medialArea (ρ A : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ratLine ρ a ∧ ratLine ρ b ∧ commens (a ^ 2) (b ^ 2) ∧
    ¬ commens a b ∧ A = a * b

/-- A medial line: the side of a square equal to a medial area. -/
def medialLine (ρ x : ℝ) : Prop := medialArea ρ (x ^ 2)

/-- Two lines with the property `p` can be found (straightedge and compass) from the segment `AB`. -/
def Found (A B : Pt) (p : ℝ → ℝ → Prop) : Prop :=
  ∃ P Q R T : Pt, Constructible {A, B} P ∧ Constructible {A, B} Q ∧ Constructible {A, B} R ∧
    Constructible {A, B} T ∧ P ≠ Q ∧ R ≠ T ∧ p (dist P Q) (dist R T)

/-- Similar plane numbers (Def. VII.21): `m = a b`, `n = c d`, `a : b = c : d`. -/
def simPlane (m n : ℕ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ m = a * b ∧ n = c * d ∧ a * d = b * c

/-! ### Helpers -/

private lemma nsq {n : ℕ} (hn : ¬ IsSquare n) (q : ℚ) : (q : ℝ) ^ 2 ≠ n := by
  intro h
  apply irrational_sqrt_natCast_iff.2 hn
  refine ⟨|q|, ?_⟩
  rw [← h, Real.sqrt_sq_eq_abs]; push_cast; rfl

private lemma nsq2 (q : ℚ) : (q : ℝ) ^ 2 ≠ 2 := by
  have : ¬ IsSquare 2 := by
    rintro ⟨r, hr⟩; have : r ≤ 2 := by nlinarith
    interval_cases r <;> omega
  exact_mod_cast nsq this q
private lemma nsq3 (q : ℚ) : (q : ℝ) ^ 2 ≠ 3 := by
  have : ¬ IsSquare 3 := by
    rintro ⟨r, hr⟩; have : r ≤ 3 := by nlinarith
    interval_cases r <;> omega
  exact_mod_cast nsq this q
private lemma nsq6 (q : ℚ) : (q : ℝ) ^ 2 ≠ 6 := by
  have : ¬ IsSquare 6 := by
    rintro ⟨r, hr⟩; have : r ≤ 6 := by nlinarith
    interval_cases r <;> omega
  exact_mod_cast nsq this q

private lemma medA_iff {ρ A : ℝ} (hρ : 0 < ρ) :
    medialArea ρ A ↔ 0 < A ∧ (∃ q : ℚ, A ^ 2 = q * (ρ ^ 2) ^ 2) ∧ ¬ ratArea ρ A := by
  have hρ2 : ρ ^ 2 ≠ 0 := by positivity
  constructor
  · rintro ⟨a, b, ha, hb, ⟨r, hr⟩, ⟨s, hs⟩, -, hnc, rfl⟩
    refine ⟨mul_pos ha hb, ⟨r * s, by push_cast; rw [mul_pow, hr, hs]; ring⟩, ?_⟩
    rintro ⟨t, ht⟩
    have hs0 : (s : ℝ) ≠ 0 := by
      rintro h; rw [h, zero_mul] at hs; exact (pow_pos hb 2).ne' hs
    apply hnc
    refine ⟨t / s, ?_⟩
    have key : a * (s * ρ ^ 2) = t * ρ ^ 2 * b := by rw [← hs, ← ht]; ring
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hs0]
    apply mul_right_cancel₀ hρ2
    linear_combination key
  · rintro ⟨hA, ⟨q, hq⟩, hnr⟩
    have hq0 : (q : ℝ) ≠ 0 := by
      rintro h; rw [h, zero_mul] at hq; exact (pow_pos hA 2).ne' hq
    refine ⟨ρ, A / ρ, hρ, div_pos hA hρ, ⟨1, by simp⟩, ⟨q, ?_⟩, ⟨1 / q, ?_⟩, ?_, ?_⟩
    · rw [div_pow, hq]; field_simp
    · rw [div_pow, hq]; push_cast; field_simp
    · rintro ⟨t, ht⟩
      apply hnr
      have ht0 : (t : ℝ) ≠ 0 := by rintro h; rw [h, zero_mul] at ht; exact hρ.ne' ht
      have h' : ρ ^ 2 = t * A := by
        field_simp at ht
        linear_combination ht
      refine ⟨1 / t, ?_⟩
      push_cast
      rw [h']; field_simp
    · field_simp

private lemma commens_scale {α β ρ : ℝ} (hρ : ρ ≠ 0) :
    commens (α * ρ) (β * ρ) ↔ commens α β := by
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, mul_right_cancel₀ hρ (by rw [hq]; ring)⟩
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [hq]; ring⟩

private lemma commens_sq_scale {α β ρ : ℝ} (hρ : ρ ≠ 0) :
    commens ((α * ρ) ^ 2) ((β * ρ) ^ 2) ↔ commens (α ^ 2) (β ^ 2) := by
  rw [mul_pow, mul_pow]; exact commens_scale (pow_ne_zero 2 hρ)

private lemma ratLine_of {ρ α : ℝ} (q : ℚ) (h : α ^ 2 = q) : ratLine ρ (α * ρ) :=
  ⟨q, by rw [mul_pow, h]⟩

private lemma ratArea_of {ρ c : ℝ} (q : ℚ) (h : c = q) : ratArea ρ (c * ρ ^ 2) := ⟨q, by rw [h]⟩

private lemma not_ratArea_of {ρ c : ℝ} (hρ : 0 < ρ) (h : ∀ t : ℚ, c ≠ t) : ¬ ratArea ρ (c * ρ ^ 2) := by
  rintro ⟨t, ht⟩
  exact h t (mul_right_cancel₀ (by positivity : ρ ^ 2 ≠ 0) ht)

private lemma medA_of {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (q : ℚ) (hq : c ^ 2 = q)
    (hirr : ∀ t : ℚ, c ≠ t) : medialArea ρ (c * ρ ^ 2) := by
  rw [medA_iff hρ]
  exact ⟨by positivity, ⟨q, by rw [mul_pow, hq]⟩, not_ratArea_of hρ hirr⟩

private lemma medL_of {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (q : ℚ) (hq : (α ^ 2) ^ 2 = q)
    (hirr : ∀ t : ℚ, α ^ 2 ≠ t) : medialLine ρ (α * ρ) := by
  unfold medialLine; rw [mul_pow]; exact medA_of hρ (by positivity) q hq hirr

/-- An area commensurable with a medial area is medial. -/
private lemma medA_commens {ρ A C : ℝ} (hρ : 0 < ρ) (hC : 0 < C) (hA : medialArea ρ A)
    (h : commens C A) : medialArea ρ C := by
  rw [medA_iff hρ] at hA ⊢
  obtain ⟨hA0, ⟨a, ha⟩, hnr⟩ := hA
  obtain ⟨m, rfl⟩ := h
  have hm : (m : ℝ) ≠ 0 := by rintro h; rw [h, zero_mul] at hC; exact lt_irrefl _ hC
  refine ⟨hC, ⟨m ^ 2 * a, by push_cast; rw [mul_pow, ha]; ring⟩, ?_⟩
  rintro ⟨t, ht⟩
  apply hnr
  refine ⟨t / m, ?_⟩
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hm]
  linear_combination ht

/-- The sum of two lines `x = k y` (`k² ∈ ℚ`, `k ∉ ℚ`) is irrational when `y⁴` is commensurable
with `ρ⁴` (X.36-38). -/
private lemma sum_irr {ρ x y : ℝ} (hρ : 0 < ρ) (hx : 0 < x) (hy : 0 < y)
    (hy4 : ∃ b : ℚ, (y ^ 2) ^ 2 = b * (ρ ^ 2) ^ 2) (hsq : commens (x ^ 2) (y ^ 2))
    (hnc : ¬ commens x y) : irrLine ρ (x + y) := by
  rintro ⟨t, ht⟩
  obtain ⟨b, hb⟩ := hy4
  obtain ⟨q, hq⟩ := hsq
  have hb0 : (0 : ℝ) < b := by
    have : (0 : ℝ) < b * (ρ ^ 2) ^ 2 := by rw [← hb]; positivity
    exact pos_of_mul_pos_left this (by positivity)
  have hq0 : (0 : ℝ) < q := by
    have : (0 : ℝ) < q * y ^ 2 := by rw [← hq]; positivity
    exact pos_of_mul_pos_left this (by positivity)
  have key : 4 * b * (q + 1) * x * y ^ 3 = (t ^ 2 - b * (q ^ 2 + 6 * q + 1)) * y ^ 4 := by
    linear_combination b * ((x + y) ^ 2 + t * ρ ^ 2) * ht - t ^ 2 * hb
      - b * (x ^ 2 + q * y ^ 2 + 4 * x * y + 6 * y ^ 2) * hq
  apply hnc
  refine ⟨(t ^ 2 - b * (q ^ 2 + 6 * q + 1)) / (4 * b * (q + 1)), ?_⟩
  push_cast
  have h4 : (4 * b * (q + 1) : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff h4]
  apply mul_right_cancel₀ (pow_ne_zero 3 hy.ne')
  linear_combination key

/-! ### Constructible lengths on the line `AB` -/

private noncomputable def lp (A B : Pt) (s : ℝ) : Pt := A + s • (B - A)

private def CL (A B : Pt) (s : ℝ) : Prop := Constructible {A, B} (lp A B s)

private lemma CL_zero (A B : Pt) : CL A B 0 := by
  have : lp A B 0 = A := by simp [lp]
  unfold CL; rw [this]; exact .base (by simp)

private lemma CL_one (A B : Pt) : CL A B 1 := by
  have : lp A B 1 = B := by simp [lp]
  unfold CL; rw [this]; exact .base (by simp)

private lemma CL_ast {A B : Pt} {a b c : ℝ} (ha : CL A B a) (hb : CL A B b) (hc : CL A B c) :
    CL A B (c + (b - a)) := by
  have := C_trans ha hb hc
  unfold CL; convert this using 1
  apply ext2 <;> simp [lp] <;> ring

private lemma CL_add {A B : Pt} {a b : ℝ} (ha : CL A B a) (hb : CL A B b) : CL A B (a + b) := by
  simpa using CL_ast (CL_zero A B) hb ha

private lemma CL_sub {A B : Pt} {a b : ℝ} (ha : CL A B a) (hb : CL A B b) : CL A B (a - b) := by
  have := CL_ast hb (CL_zero A B) ha
  convert this using 2; ring

private lemma CL_nat (A B : Pt) (n : ℕ) : CL A B n := by
  induction n with
  | zero => simpa using CL_zero A B
  | succ k ih => push_cast; exact CL_add ih (CL_one A B)

private lemma CL_sqrt {A B : Pt} (hAB : A ≠ B) {s : ℝ} (hs : CL A B s) : CL A B (√s) := by
  rcases lt_or_ge s 0 with hneg | hnn
  · rw [Real.sqrt_eq_zero'.2 hneg.le]; exact CL_zero A B
  have hA : Constructible ({A, B} : Set Pt) A := .base (by simp)
  have hB : Constructible ({A, B} : Set Pt) B := .base (by simp)
  have hE : CL A B (-1) := by simpa using CL_sub (CL_zero A B) (CL_one A B)
  have hM := C_mid hE hs
  have hd := nsq_pos hAB
  have hne : lp A B (-1) ≠ lp A B 1 := by
    intro h
    have := dist_eq_zero.2 h
    have h2 := dist_sq2 (lp A B (-1)) (lp A B 1)
    rw [this] at h2; simp [lp] at h2
    nlinarith
  have hN := C_apex hE (CL_one A B) hne sqrt3_sq
  have e3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : (0 : ℝ) < √3 := by positivity
  have es : √s ^ 2 = s := Real.sq_sqrt hnn
  set P : Pt := !₂[A 0 - √s * (B 1 - A 1), A 1 + √s * (B 0 - A 0)] with hPdef
  have hP : Constructible ({A, B} : Set Pt) P := by
    refine Constructible.lineCircle hA hN hM hs ?_ ?_ ?_
    · intro h
      have := dist_eq_zero.2 h
      have h2 := dist_sq2 A (apex (lp A B (-1)) (lp A B 1) (√3 / 2))
      rw [this] at h2; simp [lp, apex] at h2
      nlinarith
    · rw [mem_line_iff]; refine ⟨√s / √3, ?_⟩
      apply ext2 <;> simp [apex, lp, hPdef] <;> field_simp <;> ring
    · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [hPdef, lp]
      linear_combination ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * es
  refine Constructible.lineCircle hA hB hA hP hAB ?_ ?_
  · rw [mem_line_iff]; exact ⟨√s, rfl⟩
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [hPdef, lp]; ring

private lemma found {A B : Pt} (hAB : A ≠ B) {α β : ℝ} (hα : CL A B α) (hβ : CL A B β)
    (ha : 0 < α) (hb : 0 < β) {p : ℝ → ℝ → Prop} (h : p (α * dist A B) (β * dist A B)) :
    Found A B p := by
  have hA : Constructible ({A, B} : Set Pt) A := .base (by simp)
  have hρ : 0 < dist A B := dist_pos.2 hAB
  have hd : ∀ γ : ℝ, 0 < γ → dist A (lp A B γ) = γ * dist A B := by
    intro γ hγ
    rw [dist_comm, dist_eq_norm, lp, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hγ, ← dist_eq_norm, dist_comm]
  refine ⟨A, lp A B α, A, lp A B β, hA, hα, hA, hβ, ?_, ?_, by rw [hd α ha, hd β hb]; exact h⟩
  · intro h'; have := hd α ha; rw [← h', dist_self] at this
    have := mul_pos ha hρ; linarith
  · intro h'; have := hd β hb; rw [← h', dist_self] at this
    have := mul_pos hb hρ; linarith

private lemma pos_of_sq {c : ℝ} {v : ℝ} (hc : 0 < c) (hv : 0 < v) (h : c ^ 2 = v ^ 2) : c = v := by
  nlinarith

/-- Positivity and algebra of `√2`, `√3`. -/
private lemma s2facts : √2 ^ 2 = 2 ∧ (1 : ℝ) < √2 ∧ √2 < 2 := by
  have e : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  refine ⟨e, by nlinarith, by nlinarith⟩

private lemma s3facts : √3 ^ 2 = 3 ∧ (1 : ℝ) < √3 ∧ √3 < 2 := by
  have e : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  refine ⟨e, by nlinarith, by nlinarith⟩

/-- `c * √d` (`c ≠ 0` rational) is not rational, for `d = 2, 3`. -/
private lemma irr_mul {d : ℝ} (hd : ∀ q : ℚ, (q : ℝ) ^ 2 ≠ d) (hsd : √d ^ 2 = d) (c : ℚ) (hc : c ≠ 0)
    (t : ℚ) : (c : ℝ) * √d ≠ t := by
  intro h
  apply hd (t / c)
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  push_cast; rw [← h]; field_simp; linear_combination hsd

/-- `a + b √d` with `b ≠ 0` (rational) is not rational. -/
private lemma irr_add {d : ℝ} (hd : ∀ q : ℚ, (q : ℝ) ^ 2 ≠ d) (hsd : √d ^ 2 = d) (a b : ℚ)
    (hb : b ≠ 0) (t : ℚ) : (a : ℝ) + b * √d ≠ t := by
  intro h
  apply irr_mul hd hsd b hb (t - a)
  push_cast; linarith

end XB

open XB

/-! ### The entries -/

/-- euclid-elements-x-21-lem (Elements X.21, lemma): "If there are two straight lines, as the
first is to the second, so is the square on the first to the rectangle contained by the two
straight lines." -/
def c26 : Prop := ∀ x y : ℝ, 0 < x → 0 < y → x / y = x ^ 2 / (x * y)

theorem c26_true : c26 := by
  intro x y hx hy; field_simp

/-- euclid-elements-x-22 (Elements X.22): "The square on a medial straight line, if applied to a
rational straight line, produces as breadth a straight line rational and incommensurable in
length with that to which it is applied." -/
def c27 : Prop :=
  ∀ ρ x r w : ℝ, 0 < ρ → 0 < x → 0 < r → 0 < w → medialLine ρ x → ratLine ρ r →
    x ^ 2 = r * w → ratLine ρ w ∧ ¬ commens w r

theorem c27_true : c27 := by
  intro ρ x r w hρ hx hr hw hm ⟨s, hs⟩ hxw
  unfold medialLine at hm
  rw [medA_iff hρ] at hm
  obtain ⟨-, ⟨a, ha⟩, hnr⟩ := hm
  have hs0 : (s : ℝ) ≠ 0 := by rintro h; rw [h, zero_mul] at hs; exact (pow_pos hr 2).ne' hs
  have hρ2 : ρ ^ 2 ≠ 0 := by positivity
  refine ⟨⟨a / s, ?_⟩, ?_⟩
  · have key : w ^ 2 * (s * ρ ^ 2) = a * (ρ ^ 2) ^ 2 := by rw [← hs, ← ha, hxw]; ring
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hs0]
    apply mul_right_cancel₀ hρ2
    linear_combination key
  · rintro ⟨m, hm⟩
    apply hnr
    exact ⟨m * s, by rw [hxw, hm]; push_cast; linear_combination (m : ℝ) * hs⟩

/-- euclid-elements-x-23 (Elements X.23): "A straight line commensurable with a medial straight
line is medial." -/
def c28 : Prop :=
  ∀ ρ x y : ℝ, 0 < ρ → 0 < x → 0 < y → medialLine ρ x → commens y x → medialLine ρ y

theorem c28_true : c28 := by
  intro ρ x y hρ hx hy hm ⟨q, hq⟩
  exact medA_commens hρ (by positivity) hm ⟨q ^ 2, by rw [hq]; push_cast; ring⟩

/-- euclid-elements-x-23-por (Elements X.23, porism): "From this it is manifest that an area
commensurable with a medial area is medial." -/
def c29 : Prop :=
  ∀ ρ A C : ℝ, 0 < ρ → 0 < A → 0 < C → medialArea ρ A → commens C A → medialArea ρ C

theorem c29_true : c29 := fun _ _ _ hρ _ hC hA h => medA_commens hρ hC hA h

/-- euclid-elements-x-24 (Elements X.24): "The rectangle contained by medial straight lines
commensurable in length is medial." -/
def c30 : Prop :=
  ∀ ρ x y : ℝ, 0 < ρ → 0 < x → 0 < y → medialLine ρ x → medialLine ρ y → commens x y →
    medialArea ρ (x * y)

theorem c30_true : c30 := by
  intro ρ x y hρ hx hy _ hmy ⟨q, hq⟩
  exact medA_commens hρ (by positivity) hmy ⟨q, by rw [hq]; ring⟩

/-- euclid-elements-x-25 (Elements X.25): "The rectangle contained by medial straight lines
commensurable in square only is either rational or medial." -/
def c31 : Prop :=
  ∀ ρ x y : ℝ, 0 < ρ → 0 < x → 0 < y → medialLine ρ x → medialLine ρ y →
    commens (x ^ 2) (y ^ 2) → ¬ commens x y → ratArea ρ (x * y) ∨ medialArea ρ (x * y)

theorem c31_true : c31 := by
  intro ρ x y hρ hx hy _ hmy ⟨q, hq⟩ _
  unfold medialLine at hmy
  rw [medA_iff hρ] at hmy
  obtain ⟨-, ⟨b, hb⟩, -⟩ := hmy
  by_cases h : ratArea ρ (x * y)
  · exact Or.inl h
  · right
    rw [medA_iff hρ]
    exact ⟨by positivity, ⟨q * b, by push_cast; rw [mul_pow, hq]; linear_combination (q : ℝ) * hb⟩, h⟩

/-- euclid-elements-x-26 (Elements X.26): "A medial area does not exceed a medial area by a
rational area." -/
def c32 : Prop :=
  ∀ ρ A C : ℝ, 0 < ρ → medialArea ρ A → medialArea ρ C → C < A → ¬ ratArea ρ (A - C)

theorem c32_true : c32 := by
  intro ρ A C hρ hA hC hlt ⟨t, ht⟩
  rw [medA_iff hρ] at hA hC
  obtain ⟨-, ⟨a, ha⟩, -⟩ := hA
  obtain ⟨hC0, ⟨c, hc⟩, hnr⟩ := hC
  have ht0 : (0 : ℝ) < t := by
    have : (0 : ℝ) < t * ρ ^ 2 := by rw [← ht]; linarith
    exact pos_of_mul_pos_left this (by positivity)
  have key : 2 * t * C * ρ ^ 2 = (a - c - t ^ 2) * (ρ ^ 2) ^ 2 := by
    linear_combination (-(A + C + t * ρ ^ 2)) * ht + ha - hc
  apply hnr
  refine ⟨(a - c - t ^ 2) / (2 * t), ?_⟩
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  apply mul_right_cancel₀ (by positivity : ρ ^ 2 ≠ 0)
  linear_combination key

/-- euclid-elements-x-27 (Elements X.27): "To find medial straight lines commensurable in square
only which contain a rational rectangle." -/
def c33 : Prop :=
  ∀ A B : Pt, A ≠ B → Found A B (fun x y =>
    medialLine (dist A B) x ∧ medialLine (dist A B) y ∧ commens (x ^ 2) (y ^ 2) ∧
      ¬ commens x y ∧ ratArea (dist A B) (x * y))

theorem c33_true : c33 := by
  intro A B hAB
  have hρ : 0 < dist A B := dist_pos.2 hAB
  obtain ⟨e2, g2, -⟩ := s2facts
  have hu : CL A B √2 := by simpa using CL_sqrt hAB (CL_nat A B 2)
  have ea : √(√2) ^ 2 = √2 := Real.sq_sqrt (by positivity)
  have eb : √(√2 + √2) ^ 2 = √2 + √2 := Real.sq_sqrt (by positivity)
  refine found hAB (α := √(√2)) (β := √(√2 + √2)) (CL_sqrt hAB hu)
    (CL_sqrt hAB (CL_add hu hu)) (by positivity) (by positivity) ?_
  refine ⟨medL_of hρ (by positivity) 2 ?_ ?_, medL_of hρ (by positivity) 8 ?_ ?_, ?_, ?_, ?_⟩
  · rw [ea, e2]; norm_num
  · rw [ea]; intro t ht; exact nsq2 t (by rw [← ht, e2])
  · rw [eb]; push_cast; linear_combination 4 * e2
  · rw [eb]; intro t ht
    have := irr_mul nsq2 e2 2 (by norm_num) t
    push_cast at this; apply this; rw [← ht]; ring
  · rw [commens_sq_scale hρ.ne']; exact ⟨1 / 2, by rw [ea, eb]; push_cast; ring⟩
  · rw [commens_scale hρ.ne']; rintro ⟨q, hq⟩
    have h := congrArg (· ^ 2) hq; simp only [mul_pow, ea, eb] at h
    have h' : (2 * (q : ℝ) ^ 2 - 1) * √2 = 0 := by linear_combination -h
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact nsq2 (2 * q) (by push_cast; linear_combination 2 * h1)
    · linarith
  · rw [show √(√2) * dist A B * (√(√2 + √2) * dist A B)
        = (√(√2) * √(√2 + √2)) * dist A B ^ 2 by ring]
    refine ratArea_of 2 ?_
    push_cast
    apply pos_of_sq (by positivity) (by norm_num)
    rw [mul_pow, ea, eb]; linear_combination 2 * e2

/-- euclid-elements-x-28 (Elements X.28): "To find medial straight lines commensurable in square
only which contain a medial rectangle." -/
def c34 : Prop :=
  ∀ A B : Pt, A ≠ B → Found A B (fun x y =>
    medialLine (dist A B) x ∧ medialLine (dist A B) y ∧ commens (x ^ 2) (y ^ 2) ∧
      ¬ commens x y ∧ medialArea (dist A B) (x * y))

theorem c34_true : c34 := by
  intro A B hAB
  have hρ : 0 < dist A B := dist_pos.2 hAB
  obtain ⟨e2, g2, -⟩ := s2facts
  have hu : CL A B √2 := by simpa using CL_sqrt hAB (CL_nat A B 2)
  have ea : √(√2) ^ 2 = √2 := Real.sq_sqrt (by positivity)
  have eb : √(√2 + √2 + √2) ^ 2 = √2 + √2 + √2 := Real.sq_sqrt (by positivity)
  refine found hAB (α := √(√2)) (β := √(√2 + √2 + √2)) (CL_sqrt hAB hu)
    (CL_sqrt hAB (CL_add (CL_add hu hu) hu)) (by positivity) (by positivity) ?_
  refine ⟨medL_of hρ (by positivity) 2 ?_ ?_, medL_of hρ (by positivity) 18 ?_ ?_, ?_, ?_, ?_⟩
  · rw [ea, e2]; norm_num
  · rw [ea]; intro t ht; exact nsq2 t (by rw [← ht, e2])
  · rw [eb]; push_cast; linear_combination 9 * e2
  · rw [eb]; intro t ht
    have := irr_mul nsq2 e2 3 (by norm_num) t
    push_cast at this; apply this; rw [← ht]; ring
  · rw [commens_sq_scale hρ.ne']; exact ⟨1 / 3, by rw [ea, eb]; push_cast; ring⟩
  · rw [commens_scale hρ.ne']; rintro ⟨q, hq⟩
    have h := congrArg (· ^ 2) hq; simp only [mul_pow, ea, eb] at h
    have h' : (3 * (q : ℝ) ^ 2 - 1) * √2 = 0 := by linear_combination -h
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact nsq3 (3 * q) (by push_cast; linear_combination 3 * h1)
    · linarith
  · rw [show √(√2) * dist A B * (√(√2 + √2 + √2) * dist A B)
        = (√(√2) * √(√2 + √2 + √2)) * dist A B ^ 2 by ring]
    have e6 : (√(√2) * √(√2 + √2 + √2)) ^ 2 = 6 := by
      rw [mul_pow, ea, eb]; linear_combination 3 * e2
    refine medA_of hρ (by positivity) 6 (by rw [e6]; norm_num) ?_
    intro t ht; exact nsq6 t (by rw [← ht, e6])

/-- euclid-elements-x-28-lem1 (Elements X.28, lemma 1): "To find two square numbers such that
their sum is also square." -/
def c35 : Prop := ∃ m n k : ℕ, 0 < m ∧ 0 < n ∧ m ^ 2 + n ^ 2 = k ^ 2

theorem c35_true : c35 := ⟨3, 4, 5, by norm_num, by norm_num, by norm_num⟩

/-- euclid-elements-x-28-lem1b (Elements X.28, lemma 1, end): with numbers `AB`, `BC` both even
or both odd, `AC` their difference bisected at `Δ`: "And it is manifest that two square numbers
have again been found, that on `BΔ` and that on `ΓΔ`, such that their excess, the product of
`AB, BΓ`, is square, when `AB, BΓ` are similar plane numbers; but when they are not similar
plane numbers, two square numbers have been found, that on `BΔ` and that on `ΔΓ`, whose excess,
the product of `AB, BΓ`, is not square." (`m = AB > n = BΓ`, `ΓΔ = (m - n)/2`,
`BΔ = n + ΓΔ`.) -/
def c36 : Prop :=
  ∀ m n : ℕ, 0 < n → n < m → m % 2 = n % 2 →
    (n + (m - n) / 2) ^ 2 - ((m - n) / 2) ^ 2 = m * n ∧
    (simPlane m n → IsSquare ((n + (m - n) / 2) ^ 2 - ((m - n) / 2) ^ 2)) ∧
    (¬ simPlane m n → ¬ IsSquare ((n + (m - n) / 2) ^ 2 - ((m - n) / 2) ^ 2))

theorem c36_true : c36 := by
  intro m n hn hnm hpar
  have hd : (n + (m - n) / 2) ^ 2 - ((m - n) / 2) ^ 2 = m * n := by
    obtain ⟨c, rfl⟩ : ∃ c, m = n + 2 * c := ⟨(m - n) / 2, by omega⟩
    have : (n + 2 * c - n) / 2 = c := by omega
    rw [this, Nat.sub_eq_of_eq_add]; ring
  refine ⟨hd, fun h => ?_, fun h hsq => h ?_⟩
  · rw [hd]
    obtain ⟨a, b, c, d, -, -, -, -, rfl, rfl, had⟩ := h
    exact ⟨a * d, by rw [show a * b * (c * d) = (a * d) * (b * c) by ring, ← had]⟩
  · rw [hd] at hsq
    obtain ⟨k, hk⟩ := hsq
    obtain ⟨u, v, hcop, hu, hv⟩ := Nat.exists_coprime m n
    have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_right m hn
    set g := Nat.gcd m n
    have hgk : g ∣ k := by
      rw [← Nat.pow_dvd_pow_iff two_ne_zero]
      exact ⟨u * v, by rw [sq, ← hk, hu, hv]; ring⟩
    obtain ⟨w, rfl⟩ := hgk
    have huv : u * v = w ^ 2 := by
      rw [hu, hv] at hk
      have : (u * v) * (g * g) = w ^ 2 * (g * g) := by
        calc (u * v) * (g * g) = u * g * (v * g) := by ring
          _ = g * w * (g * w) := hk
          _ = w ^ 2 * (g * g) := by ring
      exact Nat.eq_of_mul_eq_mul_right (by positivity) this
    have hunit : IsUnit (gcd u v) := Nat.isUnit_iff.2 hcop
    have hunit' : IsUnit (gcd v u) := Nat.isUnit_iff.2 hcop.symm
    obtain ⟨s, rfl⟩ := exists_eq_pow_of_mul_eq_pow hunit huv
    obtain ⟨r, rfl⟩ := exists_eq_pow_of_mul_eq_pow hunit' (by rw [mul_comm]; exact huv)
    have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; simp at hu; omega
      · exact h0
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0; simp at hv; omega
      · exact h0
    exact ⟨g * s, s, g * r, r, by positivity, hs, by positivity, hr,
      by rw [hu]; ring, by rw [hv]; ring, by ring⟩

/-- euclid-elements-x-28-lem2 (Elements X.28, lemma 2): "To find two square numbers such that
the number composed of them is not square." -/
def c37 : Prop := ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ¬ IsSquare (m ^ 2 + n ^ 2)

theorem c37_true : c37 := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  rintro ⟨r, hr⟩
  norm_num at hr
  have : r ≤ 2 := by nlinarith
  interval_cases r <;> omega

/-- euclid-elements-x-29 (Elements X.29): "To find two rational straight lines commensurable in
square only such that the square on the greater is greater than the square on the less by the
square on a straight line commensurable in length with the greater." -/
def c38 : Prop :=
  ∀ A B : Pt, A ≠ B → Found A B (fun x y =>
    ratLine (dist A B) x ∧ ratLine (dist A B) y ∧ commens (x ^ 2) (y ^ 2) ∧ ¬ commens x y ∧
      y < x ∧ ∃ z : ℝ, 0 < z ∧ x ^ 2 = y ^ 2 + z ^ 2 ∧ commens z x)

theorem c38_true : c38 := by
  intro A B hAB
  have hρ : 0 < dist A B := dist_pos.2 hAB
  obtain ⟨e3, g3, l3⟩ := s3facts
  refine found hAB (α := 2) (β := √3) (by exact_mod_cast CL_nat A B 2)
    (by simpa using CL_sqrt hAB (CL_nat A B 3)) (by norm_num) (by positivity) ?_
  refine ⟨ratLine_of 4 (by norm_num), ratLine_of 3 (by rw [e3]; norm_num), ?_, ?_, ?_,
    ⟨dist A B, hρ, ?_, ⟨1 / 2, by push_cast; ring⟩⟩⟩
  · rw [commens_sq_scale hρ.ne']; exact ⟨4 / 3, by rw [e3]; push_cast; ring⟩
  · rw [commens_scale hρ.ne']; rintro ⟨q, hq⟩
    have h := congrArg (· ^ 2) hq; simp only [mul_pow, e3] at h
    exact nsq3 (3 * q / 2) (by push_cast; linear_combination (-3 / 4) * h)
  · nlinarith
  · rw [mul_pow, mul_pow, e3]; ring

/-- euclid-elements-x-30 (Elements X.30): "To find two rational straight lines commensurable in
square only such that the square on the greater is greater than the square on the less by the
square on a straight line incommensurable in length with the greater." -/
def c39 : Prop :=
  ∀ A B : Pt, A ≠ B → Found A B (fun x y =>
    ratLine (dist A B) x ∧ ratLine (dist A B) y ∧ commens (x ^ 2) (y ^ 2) ∧ ¬ commens x y ∧
      y < x ∧ ∃ z : ℝ, 0 < z ∧ x ^ 2 = y ^ 2 + z ^ 2 ∧ ¬ commens z x)

theorem c39_true : c39 := by
  intro A B hAB
  have hρ : 0 < dist A B := dist_pos.2 hAB
  obtain ⟨e3, g3, l3⟩ := s3facts
  obtain ⟨e2, g2, l2⟩ := s2facts
  refine found hAB (α := √3) (β := 1) (by simpa using CL_sqrt hAB (CL_nat A B 3))
    (CL_one A B) (by positivity) (by norm_num) ?_
  refine ⟨ratLine_of 3 (by rw [e3]; norm_num), ratLine_of 1 (by norm_num), ?_, ?_, ?_,
    ⟨√2 * dist A B, by positivity, ?_, ?_⟩⟩
  · rw [commens_sq_scale hρ.ne']; exact ⟨3, by rw [e3]; push_cast; ring⟩
  · rw [commens_scale hρ.ne']; rintro ⟨q, hq⟩
    exact nsq3 q (by rw [← e3, hq]; ring)
  · nlinarith
  · rw [mul_pow, mul_pow, mul_pow, e3, e2]; ring
  · rw [commens_scale hρ.ne']; rintro ⟨q, hq⟩
    have h := congrArg (· ^ 2) hq; simp only [mul_pow, e3, e2] at h
    exact nsq6 (3 * q) (by push_cast; linear_combination (-3) * h)

/-- euclid-elements-x-31 (Elements X.31): "To find two medial straight lines commensurable in
square only, containing a rational rectangle, such that the square on the greater is greater
than the square on the less by the square on a straight line commensurable in length with the
greater." -/
def c40 : Prop :=
  ∀ A B : Pt, A ≠ B → Found A B (fun x y =>
    medialLine (dist A B) x ∧ medialLine (dist A B) y ∧ commens (x ^ 2) (y ^ 2) ∧
      ¬ commens x y ∧ ratArea (dist A B) (x * y) ∧
      y < x ∧ ∃ z : ℝ, 0 < z ∧ x ^ 2 = y ^ 2 + z ^ 2 ∧ commens z x)

theorem c40_true : c40 := by
  intro A B hAB
  have hρ : 0 < dist A B := dist_pos.2 hAB
  obtain ⟨e3, g3, -⟩ := s3facts
  have hu : CL A B √3 := by simpa using CL_sqrt hAB (CL_nat A B 3)
  have ea : √(√3 + √3 + √3 + √3) ^ 2 = √3 + √3 + √3 + √3 := Real.sq_sqrt (by positivity)
  have eb : √(√3 + √3 + √3) ^ 2 = √3 + √3 + √3 := Real.sq_sqrt (by positivity)
  have ha : 0 < √(√3 + √3 + √3 + √3) := by positivity
  have hb : 0 < √(√3 + √3 + √3) := by positivity
  refine found hAB (α := √(√3 + √3 + √3 + √3)) (β := √(√3 + √3 + √3))
    (CL_sqrt hAB (CL_add (CL_add (CL_add hu hu) hu) hu))
    (CL_sqrt hAB (CL_add (CL_add hu hu) hu)) ha hb ?_
  refine ⟨medL_of hρ ha 48 ?_ ?_, medL_of hρ hb 27 ?_ ?_, ?_, ?_, ?_, ?_,
    ⟨√(√3 + √3 + √3 + √3) * dist A B / 2, by positivity, ?_, ⟨1 / 2, by push_cast; ring⟩⟩⟩
  · rw [ea]; push_cast; linear_combination 16 * e3
  · rw [ea]; intro t ht
    have := irr_mul nsq3 e3 4 (by norm_num) t
    push_cast at this; apply this; rw [← ht]; ring
  · rw [eb]; push_cast; linear_combination 9 * e3
  · rw [eb]; intro t ht
    have := irr_mul nsq3 e3 3 (by norm_num) t
    push_cast at this; apply this; rw [← ht]; ring
  · rw [commens_sq_scale hρ.ne']; exact ⟨4 / 3, by rw [ea, eb]; push_cast; ring⟩
  · rw [commens_scale hρ.ne']; rintro ⟨q, hq⟩
    have h := congrArg (· ^ 2) hq; simp only [mul_pow, ea, eb] at h
    have h' : (4 - 3 * (q : ℝ) ^ 2) * √3 = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact nsq3 (3 * q / 2) (by push_cast; linear_combination (-3 / 4) * h1)
    · linarith
  · rw [show √(√3 + √3 + √3 + √3) * dist A B * (√(√3 + √3 + √3) * dist A B)
        = (√(√3 + √3 + √3 + √3) * √(√3 + √3 + √3)) * dist A B ^ 2 by ring]
    refine ratArea_of 6 ?_
    push_cast
    apply pos_of_sq (by positivity) (by norm_num)
    rw [mul_pow, ea, eb]; linear_combination 12 * e3
  · apply mul_lt_mul_of_pos_right _ hρ
    apply lt_of_pow_lt_pow_left₀ 2 ha.le
    rw [ea, eb]; linarith
  · rw [mul_pow, mul_pow, div_pow, mul_pow, ea, eb]; ring

/-- euclid-elements-x-32 (Elements X.32): "To find two medial straight lines commensurable in
square only, containing a medial rectangle, such that the square on the greater is greater than
the square on the less by the square on a straight line commensurable with the greater." -/
def c41 : Prop :=
  ∀ A B : Pt, A ≠ B → Found A B (fun x y =>
    medialLine (dist A B) x ∧ medialLine (dist A B) y ∧ commens (x ^ 2) (y ^ 2) ∧
      ¬ commens x y ∧ medialArea (dist A B) (x * y) ∧
      y < x ∧ ∃ z : ℝ, 0 < z ∧ x ^ 2 = y ^ 2 + z ^ 2 ∧ commens z x)

theorem c41_true : c41 := by
  intro A B hAB
  have hρ : 0 < dist A B := dist_pos.2 hAB
  obtain ⟨e2, g2, -⟩ := s2facts
  have hu : CL A B √2 := by simpa using CL_sqrt hAB (CL_nat A B 2)
  have ea : √(√2 + √2 + √2 + √2) ^ 2 = √2 + √2 + √2 + √2 := Real.sq_sqrt (by positivity)
  have eb : √(√2 + √2 + √2) ^ 2 = √2 + √2 + √2 := Real.sq_sqrt (by positivity)
  have ha : 0 < √(√2 + √2 + √2 + √2) := by positivity
  have hb : 0 < √(√2 + √2 + √2) := by positivity
  refine found hAB (α := √(√2 + √2 + √2 + √2)) (β := √(√2 + √2 + √2))
    (CL_sqrt hAB (CL_add (CL_add (CL_add hu hu) hu) hu))
    (CL_sqrt hAB (CL_add (CL_add hu hu) hu)) ha hb ?_
  refine ⟨medL_of hρ ha 32 ?_ ?_, medL_of hρ hb 18 ?_ ?_, ?_, ?_, ?_, ?_,
    ⟨√(√2 + √2 + √2 + √2) * dist A B / 2, by positivity, ?_, ⟨1 / 2, by push_cast; ring⟩⟩⟩
  · rw [ea]; push_cast; linear_combination 16 * e2
  · rw [ea]; intro t ht
    have := irr_mul nsq2 e2 4 (by norm_num) t
    push_cast at this; apply this; rw [← ht]; ring
  · rw [eb]; push_cast; linear_combination 9 * e2
  · rw [eb]; intro t ht
    have := irr_mul nsq2 e2 3 (by norm_num) t
    push_cast at this; apply this; rw [← ht]; ring
  · rw [commens_sq_scale hρ.ne']; exact ⟨4 / 3, by rw [ea, eb]; push_cast; ring⟩
  · rw [commens_scale hρ.ne']; rintro ⟨q, hq⟩
    have h := congrArg (· ^ 2) hq; simp only [mul_pow, ea, eb] at h
    have h' : (4 - 3 * (q : ℝ) ^ 2) * √2 = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact nsq3 (3 * q / 2) (by push_cast; linear_combination (-3 / 4) * h1)
    · linarith
  · rw [show √(√2 + √2 + √2 + √2) * dist A B * (√(√2 + √2 + √2) * dist A B)
        = (√(√2 + √2 + √2 + √2) * √(√2 + √2 + √2)) * dist A B ^ 2 by ring]
    have e24 : (√(√2 + √2 + √2 + √2) * √(√2 + √2 + √2)) ^ 2 = 24 := by
      rw [mul_pow, ea, eb]; linear_combination 12 * e2
    refine medA_of hρ (by positivity) 24 (by rw [e24]; norm_num) ?_
    intro t ht; exact nsq6 (t / 2) (by push_cast; rw [← ht]; linear_combination e24 / 4)
  · apply mul_lt_mul_of_pos_right _ hρ
    apply lt_of_pow_lt_pow_left₀ 2 ha.le
    rw [ea, eb]; linarith
  · rw [mul_pow, mul_pow, div_pow, mul_pow, ea, eb]; ring

private lemma pyth_alg (a0 a1 u0 u1 r : ℝ) (E0 : a0 * u0 + a1 * u1 = a0 ^ 2 + a1 ^ 2)
    (E1 : r * (u0 ^ 2 + u1 ^ 2) = a0 * u0 + a1 * u1) :
    (u0 ^ 2 + u1 ^ 2) * (r ^ 2 * (u0 ^ 2 + u1 ^ 2)) = (a0 ^ 2 + a1 ^ 2) ^ 2 ∧
    (u0 ^ 2 + u1 ^ 2) * ((1 - r) ^ 2 * (u0 ^ 2 + u1 ^ 2)) = ((u0 - a0) ^ 2 + (u1 - a1) ^ 2) ^ 2 ∧
    (r ^ 2 * (u0 ^ 2 + u1 ^ 2)) * ((1 - r) ^ 2 * (u0 ^ 2 + u1 ^ 2))
      = ((a0 - r * u0) ^ 2 + (a1 - r * u1) ^ 2) ^ 2 ∧
    (u0 ^ 2 + u1 ^ 2) * ((a0 - r * u0) ^ 2 + (a1 - r * u1) ^ 2)
      = (a0 ^ 2 + a1 ^ 2) * ((u0 - a0) ^ 2 + (u1 - a1) ^ 2) := by
  set N := u0 ^ 2 + u1 ^ 2
  set K := a0 ^ 2 + a1 ^ 2
  set p := a0 * u0 + a1 * u1
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (r * N + K) * E1 + (r * N + K) * E0
  · have hY : (u0 - a0) ^ 2 + (u1 - a1) ^ 2 = N - 2 * p + K := by ring
    rw [hY]
    linear_combination ((1 - r) * N + (N - 2 * p + K)) * (E0 - E1)
  · have hY : (a0 - r * u0) ^ 2 + (a1 - r * u1) ^ 2 = K - 2 * r * p + r ^ 2 * N := by ring
    rw [hY]
    linear_combination (r * (1 - r) * N + (K - 2 * r * p + r ^ 2 * N)) * ((1 - 2 * r) * E1 + E0)
  · have hY : (a0 - r * u0) ^ 2 + (a1 - r * u1) ^ 2 = K - 2 * r * p + r ^ 2 * N := by ring
    have hZ : (u0 - a0) ^ 2 + (u1 - a1) ^ 2 = N - 2 * p + K := by ring
    rw [hY, hZ]
    linear_combination (r * N - p) * E1 - (p - K) * E0

/-- euclid-elements-x-32-lem (Elements X.32, lemma): "Let there be a right-angled triangle `ABΓ`
having the angle `A` right, and let the perpendicular `AΔ` be drawn; I say that the rectangle
`ΓB, BΔ` is equal to the square on `BA`, the rectangle `BΓ, ΓΔ` equal to the square on `ΓA`,
the rectangle `BΔ, ΔΓ` equal to the square on `AΔ`, and further the rectangle `BΓ, AΔ` is equal
to the rectangle `BA, AΓ`." -/
def c42 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C = Real.pi / 2 →
    D ∈ line[ℝ, B, C] → inner ℝ (A - D) (C - B) = 0 →
    dist C B * dist B D = dist B A ^ 2 ∧ dist B C * dist C D = dist C A ^ 2 ∧
    dist B D * dist D C = dist A D ^ 2 ∧ dist B C * dist A D = dist B A * dist A C

theorem c42_true : c42 := by
  intro A B C D hT hR hD hP
  obtain ⟨r, rfl⟩ := mem_line_iff.1 hD
  have hR' : (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) = 0 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      inner2] at hR
    simpa using hR
  rw [inner2] at hP; simp at hP
  obtain ⟨h1, h2, h3, h4⟩ := pyth_alg (A 0 - B 0) (A 1 - B 1) (C 0 - B 0) (C 1 - B 1) r
    (by linear_combination -hR') (by linear_combination -hP)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, dist_sq2, dist_sq2, dist_sq2]; simp
    linear_combination h1
  · refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, dist_sq2, dist_sq2, dist_sq2]; simp
    linear_combination h2
  · refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, dist_sq2, dist_sq2, dist_sq2]; simp
    linear_combination h3
  · refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, dist_sq2, dist_sq2, dist_sq2, dist_sq2]; simp
    linear_combination h4

/-- euclid-elements-x-33 (Elements X.33): "To find two straight lines incommensurable in square
which make the sum of the squares on them rational but the rectangle contained by them
medial." -/
def c43 : Prop :=
  ∀ A B : Pt, A ≠ B → Found A B (fun x y =>
    ¬ commens (x ^ 2) (y ^ 2) ∧ ratArea (dist A B) (x ^ 2 + y ^ 2) ∧
      medialArea (dist A B) (x * y))

theorem c43_true : c43 := by
  intro A B hAB
  have hρ : 0 < dist A B := dist_pos.2 hAB
  obtain ⟨e2, g2, l2⟩ := s2facts
  have hu : CL A B √2 := by simpa using CL_sqrt hAB (CL_nat A B 2)
  have h2 : CL A B 2 := by exact_mod_cast CL_nat A B 2
  have ea : √(2 + √2) ^ 2 = 2 + √2 := Real.sq_sqrt (by positivity)
  have eb : √(2 - √2) ^ 2 = 2 - √2 := Real.sq_sqrt (by linarith)
  have ha : 0 < √(2 + √2) := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < √(2 - √2) := Real.sqrt_pos.2 (by linarith)
  refine found hAB (CL_sqrt hAB (CL_add h2 hu)) (CL_sqrt hAB (CL_sub h2 hu)) ha hb ?_
  refine ⟨?_, ?_, ?_⟩
  · rw [commens_sq_scale hρ.ne']; rintro ⟨q, hq⟩
    rw [ea, eb] at hq
    apply irr_add nsq2 e2 ((2 * q - 2) / (1 + q)) (-1) (by norm_num) 0
    have hq1 : (1 + (q : ℝ)) ≠ 0 := by
      intro h; have : (q : ℝ) = -1 := by linarith
      rw [this] at hq; linarith
    push_cast; field_simp; linear_combination -hq
  · rw [show (√(2 + √2) * dist A B) ^ 2 + (√(2 - √2) * dist A B) ^ 2
        = (√(2 + √2) ^ 2 + √(2 - √2) ^ 2) * dist A B ^ 2 by ring]
    exact ratArea_of 4 (by rw [ea, eb]; push_cast; ring)
  · rw [show √(2 + √2) * dist A B * (√(2 - √2) * dist A B)
        = (√(2 + √2) * √(2 - √2)) * dist A B ^ 2 by ring]
    have e : (√(2 + √2) * √(2 - √2)) ^ 2 = 2 := by
      rw [mul_pow, ea, eb]; linear_combination -e2
    refine medA_of hρ (by positivity) 2 (by rw [e]; norm_num) ?_
    intro t ht; exact nsq2 t (by rw [← ht, e])

/-- euclid-elements-x-34 (Elements X.34): "To find two straight lines incommensurable in square
which make the sum of the squares on them medial but the rectangle contained by them
rational." -/
def c44 : Prop :=
  ∀ A B : Pt, A ≠ B → Found A B (fun x y =>
    ¬ commens (x ^ 2) (y ^ 2) ∧ medialArea (dist A B) (x ^ 2 + y ^ 2) ∧
      ratArea (dist A B) (x * y))

theorem c44_true : c44 := by
  intro A B hAB
  have hρ : 0 < dist A B := dist_pos.2 hAB
  obtain ⟨e2, g2, l2⟩ := s2facts
  have hu : CL A B √2 := by simpa using CL_sqrt hAB (CL_nat A B 2)
  have ea : √(√2 + 1) ^ 2 = √2 + 1 := Real.sq_sqrt (by positivity)
  have eb : √(√2 - 1) ^ 2 = √2 - 1 := Real.sq_sqrt (by linarith)
  have ha : 0 < √(√2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < √(√2 - 1) := Real.sqrt_pos.2 (by linarith)
  refine found hAB (CL_sqrt hAB (CL_add hu (CL_one A B))) (CL_sqrt hAB (CL_sub hu (CL_one A B)))
    ha hb ?_
  refine ⟨?_, ?_, ?_⟩
  · rw [commens_sq_scale hρ.ne']; rintro ⟨q, hq⟩
    rw [ea, eb] at hq
    have hq1 : (1 - (q : ℝ)) ≠ 0 := by
      intro h; have : (q : ℝ) = 1 := by linarith
      rw [this] at hq; linarith
    apply irr_add nsq2 e2 ((1 + q) / (1 - q)) 1 (by norm_num) 0
    push_cast; field_simp; linear_combination hq
  · rw [show (√(√2 + 1) * dist A B) ^ 2 + (√(√2 - 1) * dist A B) ^ 2
        = (√(√2 + 1) ^ 2 + √(√2 - 1) ^ 2) * dist A B ^ 2 by ring, ea, eb]
    refine medA_of hρ (by positivity) 8 (by push_cast; linear_combination 4 * e2) ?_
    intro t ht
    have := irr_mul nsq2 e2 2 (by norm_num) t
    push_cast at this; apply this; rw [← ht]; ring
  · rw [show √(√2 + 1) * dist A B * (√(√2 - 1) * dist A B)
        = (√(√2 + 1) * √(√2 - 1)) * dist A B ^ 2 by ring]
    refine ratArea_of 1 ?_
    push_cast
    apply pos_of_sq (by positivity) (by norm_num)
    rw [mul_pow, ea, eb]; linear_combination e2

/-- euclid-elements-x-35 (Elements X.35): "To find two straight lines incommensurable in square
which make the sum of the squares on them medial and the rectangle contained by them medial and
moreover incommensurable with the sum of the squares on them." -/
def c45 : Prop :=
  ∀ A B : Pt, A ≠ B → Found A B (fun x y =>
    ¬ commens (x ^ 2) (y ^ 2) ∧ medialArea (dist A B) (x ^ 2 + y ^ 2) ∧
      medialArea (dist A B) (x * y) ∧ ¬ commens (x * y) (x ^ 2 + y ^ 2))

theorem c45_true : c45 := by
  intro A B hAB
  have hρ : 0 < dist A B := dist_pos.2 hAB
  obtain ⟨e3, g3, l3⟩ := s3facts
  have hu : CL A B √3 := by simpa using CL_sqrt hAB (CL_nat A B 3)
  have ea : √(√3 + 1) ^ 2 = √3 + 1 := Real.sq_sqrt (by positivity)
  have eb : √(√3 - 1) ^ 2 = √3 - 1 := Real.sq_sqrt (by linarith)
  have ha : 0 < √(√3 + 1) := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < √(√3 - 1) := Real.sqrt_pos.2 (by linarith)
  have e : (√(√3 + 1) * √(√3 - 1)) ^ 2 = 2 := by
    rw [mul_pow, ea, eb]; linear_combination e3
  refine found hAB (CL_sqrt hAB (CL_add hu (CL_one A B))) (CL_sqrt hAB (CL_sub hu (CL_one A B)))
    ha hb ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [commens_sq_scale hρ.ne']; rintro ⟨q, hq⟩
    rw [ea, eb] at hq
    have hq1 : (1 - (q : ℝ)) ≠ 0 := by
      intro h; have : (q : ℝ) = 1 := by linarith
      rw [this] at hq; linarith
    apply irr_add nsq3 e3 ((1 + q) / (1 - q)) 1 (by norm_num) 0
    push_cast; field_simp; linear_combination hq
  · rw [show (√(√3 + 1) * dist A B) ^ 2 + (√(√3 - 1) * dist A B) ^ 2
        = (√(√3 + 1) ^ 2 + √(√3 - 1) ^ 2) * dist A B ^ 2 by ring, ea, eb]
    refine medA_of hρ (by positivity) 12 (by push_cast; linear_combination 4 * e3) ?_
    intro t ht
    have := irr_mul nsq3 e3 2 (by norm_num) t
    push_cast at this; apply this; rw [← ht]; ring
  · rw [show √(√3 + 1) * dist A B * (√(√3 - 1) * dist A B)
        = (√(√3 + 1) * √(√3 - 1)) * dist A B ^ 2 by ring]
    refine medA_of hρ (by positivity) 2 (by rw [e]; norm_num) ?_
    intro t ht; exact nsq2 t (by rw [← ht, e])
  · rw [show √(√3 + 1) * dist A B * (√(√3 - 1) * dist A B)
        = (√(√3 + 1) * √(√3 - 1)) * dist A B ^ 2 by ring,
      show (√(√3 + 1) * dist A B) ^ 2 + (√(√3 - 1) * dist A B) ^ 2
        = (√(√3 + 1) ^ 2 + √(√3 - 1) ^ 2) * dist A B ^ 2 by ring, ea, eb,
      commens_scale (by positivity)]
    rintro ⟨q, hq⟩
    have h := congrArg (· ^ 2) hq; simp only [mul_pow, e] at h
    exact nsq6 (6 * q) (by push_cast; linear_combination (-3) * h - 12 * (q : ℝ) ^ 2 * e3)

/-- euclid-elements-x-36 (Elements X.36): "If two rational straight lines commensurable in square
only be added together, the whole is irrational; and let it be called binomial." -/
def c46 : Prop :=
  ∀ ρ x y : ℝ, 0 < ρ → 0 < x → 0 < y → ratLine ρ x → ratLine ρ y →
    commens (x ^ 2) (y ^ 2) → ¬ commens x y → irrLine ρ (x + y)

theorem c46_true : c46 := by
  intro ρ x y hρ hx hy _ ⟨s, hs⟩ hsq hnc
  exact sum_irr hρ hx hy ⟨s ^ 2, by rw [hs]; push_cast; ring⟩ hsq hnc

/-- euclid-elements-x-37 (Elements X.37): "If two medial straight lines commensurable in square
only and containing a rational rectangle be added together, the whole is irrational; and let it
be called a first bimedial." -/
def c47 : Prop :=
  ∀ ρ x y : ℝ, 0 < ρ → 0 < x → 0 < y → medialLine ρ x → medialLine ρ y →
    commens (x ^ 2) (y ^ 2) → ¬ commens x y → ratArea ρ (x * y) → irrLine ρ (x + y)

theorem c47_true : c47 := by
  intro ρ x y hρ hx hy _ hmy hsq hnc _
  unfold medialLine at hmy; rw [medA_iff hρ] at hmy
  exact sum_irr hρ hx hy hmy.2.1 hsq hnc

/-- euclid-elements-x-38 (Elements X.38): "If two medial straight lines commensurable in square
only and containing a medial rectangle be added together, the whole is irrational; and let it
be called a second bimedial." -/
def c48 : Prop :=
  ∀ ρ x y : ℝ, 0 < ρ → 0 < x → 0 < y → medialLine ρ x → medialLine ρ y →
    commens (x ^ 2) (y ^ 2) → ¬ commens x y → medialArea ρ (x * y) → irrLine ρ (x + y)

theorem c48_true : c48 := by
  intro ρ x y hρ hx hy _ hmy hsq hnc _
  unfold medialLine at hmy; rw [medA_iff hρ] at hmy
  exact sum_irr hρ hx hy hmy.2.1 hsq hnc

/-- euclid-elements-x-39 (Elements X.39): "If two straight lines incommensurable in square which
make the sum of the squares on them rational, but the rectangle contained by them medial, be
added together, the whole straight line is irrational; and let it be called major." -/
def c49 : Prop :=
  ∀ ρ x y : ℝ, 0 < ρ → 0 < x → 0 < y → ¬ commens (x ^ 2) (y ^ 2) →
    ratArea ρ (x ^ 2 + y ^ 2) → medialArea ρ (x * y) → irrLine ρ (x + y)

theorem c49_true : c49 := by
  intro ρ x y hρ hx hy _ ⟨a, ha⟩ hm ⟨t, ht⟩
  rw [medA_iff hρ] at hm
  apply hm.2.2
  exact ⟨(t - a) / 2, by push_cast; linear_combination ht / 2 - ha / 2⟩

/-- euclid-elements-x-40 (Elements X.40): "If two straight lines incommensurable in square which
make the sum of the squares on them medial, but the rectangle contained by them rational, be
added together, the whole straight line is irrational; and let it be called the side of a
rational plus a medial area." -/
def c50 : Prop :=
  ∀ ρ x y : ℝ, 0 < ρ → 0 < x → 0 < y → ¬ commens (x ^ 2) (y ^ 2) →
    medialArea ρ (x ^ 2 + y ^ 2) → ratArea ρ (x * y) → irrLine ρ (x + y)

theorem c50_true : c50 := by
  intro ρ x y hρ hx hy _ hm ⟨a, ha⟩ ⟨t, ht⟩
  rw [medA_iff hρ] at hm
  apply hm.2.2
  exact ⟨t - 2 * a, by push_cast; linear_combination ht - 2 * ha⟩

end OldestOpen.Listed.r2u09
