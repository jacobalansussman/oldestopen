import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI
import OldestOpen.Listed.r3u42b

/-!
# Listed claims, unit r3u42, half a (Theon of Smyrna, *Expositio rerum mathematicarum*)

Conventions (definitions relied on, stated once here):
* "Numbers" are positive whole numbers `ℕ`; ratios of numbers are compared in `ℚ` (`a : b` is `a / b`).
  In c11 ("within the decad") the numbers are `2, …, 10`: the unit is not a number (Theon's own usage), and a
  number "generates" when multiplied by a number `≥ 2` it gives a number `≤ 10`; it "is generated" when it is a
  product of two numbers `≥ 2`.
* Musical intervals (c01, c03, c09) are ratios: tone `9 : 8`, leimma `256 : 243`, fourth `4 : 3`, fifth `3 : 2`,
  octave `2 : 1`; composing intervals multiplies ratios. Only the arithmetic of the ratios is stated.
* "Halving the tone" (c01) is dividing the ratio `9 : 8` into two equal ratios, i.e. a ratio of numbers whose
  square is `9 / 8`.
* Adrastus' composition (c12) of a three-term proportion `a, b, c` is `Ha.compose (a, b, c) = (a, a + b, a + 2b + c)`;
  the resolution (c13) `Ha.resolve` takes the least extreme `e`, the middle `m`, the other extreme `f` and gives
  `(e, m - e, f - e - 2 (m - e))`.
* The plane is `OldestOpen.Euclid.Pt`, plane area `OldestOpen.Euclid.area` (Lebesgue measure); constructibility is
  `OldestOpen.Euclid.Constructible`. Space is `Ha.E3 := EuclideanSpace ℝ (Fin 3)`, volume its Lebesgue measure
  `Ha.vol`. A cube of side `d` is the image of `[0, d]³` under a rigid motion (`Ha.IsCube`); a cylinder of radius `r`
  and height `h` the image of `{y₀² + y₁² ≤ r², 0 ≤ y₂ ≤ h}` (`Ha.IsCyl`). The circumference of a circle of radius
  `r` is `2 π r`; "the rectangle contained by" two lines is the product of their lengths, "the square on" a line
  its square.
* Spherics (c23, c24): the sphere has centre `c` and radius `r > 0`; the great circle with pole direction `n ≠ 0` is
  `Ha.GC c r n = {x | dist x c = r ∧ ⟪x - c, n⟫ = 0}`. "Two great circles bisect each other" is stated as: they meet in
  a pair of diametrically opposite points (a diameter halves a circle). "A great circle bisects the sphere": the
  reflection in the centre carries the solid on one side of its plane onto the solid on the other side.
-/

namespace OldestOpen.Listed.r3u42

open OldestOpen.Euclid OldestOpen.Euclid.BookI.Prop43to46Aux EuclideanGeometry Real MeasureTheory

namespace Ha

/-- Adrastus' composition of three terms. -/
def compose (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.1, t.1 + t.2.1, t.1 + 2 * t.2.1 + t.2.2)

/-- Theon's resolution of three terms: least extreme, middle minus it, other extreme minus it and twice that. -/
def resolve (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if t.1 ≤ t.2.2 then (t.1, t.2.1 - t.1, t.2.2 + t.1 - 2 * t.2.1)
  else (t.2.2, t.2.1 - t.2.2, t.1 + t.2.2 - 2 * t.2.1)

/-- Three equal terms (the proportion of equality). -/
def AllEq (t : ℕ × ℕ × ℕ) : Prop := t.1 = t.2.1 ∧ t.2.1 = t.2.2

/-- A number of the decad generates: times some number `≥ 2` it stays within ten. -/
def Gens (n : ℕ) : Prop := ∃ m, m < 11 ∧ 2 ≤ m ∧ n * m ≤ 10

/-- A number of the decad is generated: it is a product of two numbers `≥ 2`. -/
def Gend (n : ℕ) : Prop := ∃ a, a < 11 ∧ ∃ b, b < 11 ∧ 2 ≤ a ∧ 2 ≤ b ∧ a * b = n

/-- A Theon pythmen: `p : q` in least terms, prime to each other; every other pair in the same ratio has larger
terms with a common factor; infinitely many pairs have the ratio. -/
def Pythmen (p q : ℕ) : Prop :=
  Nat.Coprime p q ∧
  (∀ a b : ℕ, 0 < a → 0 < b → a * q = b * p → (a, b) ≠ (p, q) → p < a ∧ q < b ∧ 1 < Nat.gcd a b) ∧
  {x : ℕ × ℕ | 0 < x.2 ∧ x.1 * q = x.2 * p}.Infinite

theorem pythmen_of_coprime {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (h : Nat.Coprime p q) : Pythmen p q := by
  refine ⟨h, ?_, ?_⟩
  · intro a b ha hb hab hne
    have hpa : p ∣ a * q := ⟨b, by rw [hab, mul_comm]⟩
    obtain ⟨t, rfl⟩ := h.dvd_of_dvd_mul_right hpa
    have hb' : b = q * t := by
      apply Nat.eq_of_mul_eq_mul_left hp
      calc p * b = b * p := by ring
        _ = p * t * q := hab.symm
        _ = p * (q * t) := by ring
    subst hb'
    have ht : 0 < t := Nat.pos_of_mul_pos_left ha
    have ht1 : t ≠ 1 := by rintro rfl; exact hne (by simp)
    have ht2 : 2 ≤ t := by omega
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rw [Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one h]; omega
  · refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => (p * (t + 1), q * (t + 1))) ?_ ?_
    · intro s t hst
      have := Nat.eq_of_mul_eq_mul_left hp (Prod.mk.inj hst).1
      omega
    · intro t
      exact ⟨by positivity, by ring⟩

lemma prop_step {a b c : ℕ} (ha : 0 < a) (hb : b * b = a * c) (hac : a < c) : a < b ∧ 2 * b < a + c := by
  constructor
  · by_contra h
    push Not at h
    have : b * b ≤ a * a := Nat.mul_le_mul h h
    nlinarith
  · by_contra h
    push Not at h
    have h1 : (a + c) * (a + c) ≤ (2 * b) * (2 * b) := Nat.mul_le_mul h h
    zify at h1 hb hac
    have : (0 : ℤ) < (c - a) * (c - a) := mul_pos (by linarith) (by linarith)
    nlinarith

lemma resolve_lt {a b c : ℕ} (ha : 0 < a) (hb0 : 0 < b) (hb : b * b = a * c) (hac : a < c) :
    resolve (a, b, c) = (a, b - a, c + a - 2 * b) ∧ 0 < b - a ∧ 0 < c + a - 2 * b ∧
      (b - a) * (b - a) = a * (c + a - 2 * b) := by
  obtain ⟨h1, h2⟩ := prop_step ha hb hac
  refine ⟨by simp [resolve, hac.le], by omega, by omega, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1.le
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h2.le
  have hc : c = a + 2 * d + e := by omega
  subst hc
  have e1 : a + d - a = d := by omega
  have e2 : a + 2 * d + e + a - 2 * (a + d) = e := by omega
  rw [e1, e2]
  nlinarith

lemma resolve_gt {a b c : ℕ} (hc : 0 < c) (hb0 : 0 < b) (hb : b * b = a * c) (hac : c < a) :
    resolve (a, b, c) = (c, b - c, a + c - 2 * b) ∧ 0 < b - c ∧ 0 < a + c - 2 * b ∧
      (b - c) * (b - c) = c * (a + c - 2 * b) := by
  have hb' : b * b = c * a := by rw [hb, mul_comm]
  obtain ⟨-, h1, h2, h3⟩ := resolve_lt hc hb0 hb' hac
  refine ⟨by simp [resolve, not_le.2 hac], h1, by omega, h3⟩

lemma resolve_reach : ∀ s a b c : ℕ, a + c ≤ s → 0 < a → 0 < b → 0 < c → b * b = a * c →
    ∃ n, AllEq (resolve^[n] (a, b, c)) := by
  intro s
  induction s with
  | zero => intro a b c h ha; omega
  | succ s ih =>
    intro a b c hs ha hb0 hc hb
    rcases lt_trichotomy a c with hac | rfl | hac
    · obtain ⟨e, h1, h2, h3⟩ := resolve_lt ha hb0 hb hac
      have := (prop_step ha hb hac).1
      obtain ⟨n, hn⟩ := ih a (b - a) (c + a - 2 * b) (by omega) ha h1 h2 h3
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, e]; exact hn⟩
    · have : b = a := (Nat.mul_self_inj).1 hb
      exact ⟨0, by simp [AllEq, this]⟩
    · obtain ⟨e, h1, h2, h3⟩ := resolve_gt hc hb0 hb hac
      have := (prop_step hc (by rw [hb, mul_comm]) hac).1
      obtain ⟨n, hn⟩ := ih c (b - c) (a + c - 2 * b) (by omega) hc h1 h2 h3
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, e]; exact hn⟩

lemma mid_eq (A C : Pt) : midpoint ℝ A C = (1 / 2 : ℝ) • (A + C) := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume of a solid (Lebesgue measure, as a real number). -/
noncomputable def vol (s : Set E3) : ℝ := (volume s).toReal

/-- The standard cube `[0, d]³`. -/
def stdBox (d : ℝ) : Set E3 := {y | ∀ i, 0 ≤ y i ∧ y i ≤ d}

/-- The standard cylinder: base the disc of radius `r` in the plane `y₂ = 0`, height `h`. -/
def stdCyl (r h : ℝ) : Set E3 := {y | y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 ∧ 0 ≤ y 2 ∧ y 2 ≤ h}

/-- `K` is a cube of side `d` (anywhere in space). -/
def IsCube (K : Set E3) (d : ℝ) : Prop :=
  ∃ (f : E3 ≃ₗᵢ[ℝ] E3) (c : E3), K = (fun y => f y + c) '' stdBox d

/-- `Z` is a cylinder of radius `r` and height `h` (anywhere in space). -/
def IsCyl (Z : Set E3) (r h : ℝ) : Prop :=
  ∃ (f : E3 ≃ₗᵢ[ℝ] E3) (c : E3), Z = (fun y => f y + c) '' stdCyl r h

lemma vol_stdBox {d : ℝ} (hd : 0 ≤ d) : vol (stdBox d) = d ^ 3 := by
  have hs : stdBox d = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Set.Icc 0 (fun _ => d) := by
    ext y
    simp only [stdBox, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [vol, hs, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [Fin.prod_const, ENNReal.toReal_pow, ENNReal.toReal_ofReal hd]

/-- Great circle of the sphere `(c, r)` with pole direction `n`. -/
def GC (c : E3) (r : ℝ) (n : E3) : Set E3 := {x | dist x c = r ∧ inner ℝ (x - c) n = 0}

lemma gc_meet (c : E3) {r : ℝ} (hr : 0 < r) (n m : E3) :
    ∃ x, x ∈ GC c r n ∩ GC c r m ∧ (2 : ℝ) • c - x ∈ GC c r n ∩ GC c r m := by
  let L : E3 →ₗ[ℝ] ℝ × ℝ := (innerSL ℝ n).toLinearMap.prod (innerSL ℝ m).toLinearMap
  have hlt : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ E3 := by simp
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hlt)
  have hvn : inner ℝ v n = 0 := by
    have := congrArg Prod.fst (LinearMap.mem_ker.1 hv)
    simpa [L, real_inner_comm] using this
  have hvm : inner ℝ v m = 0 := by
    have := congrArg Prod.snd (LinearMap.mem_ker.1 hv)
    simpa [L, real_inner_comm] using this
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set k := r / ‖v‖
  have hk : ‖k • v‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; exact div_mul_cancel₀ r hnv.ne'
  have e1 : c + k • v - c = k • v := by abel
  have e2 : (2 : ℝ) • c - (c + k • v) - c = -(k • v) := by module
  refine ⟨c + k • v, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;>
    simp only [dist_eq_norm, e1, e2, norm_neg, hk, inner_neg_left, inner_smul_left, hvn, hvm,
      mul_zero, neg_zero]

lemma gc_antipode {c : E3} {r : ℝ} {n x : E3} (hx : x ∈ GC c r n) : (2 : ℝ) • c - x ∈ GC c r n := by
  have e : (2 : ℝ) • c - x - c = -(x - c) := by module
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm, e, norm_neg, ← dist_eq_norm, h1]
  · rw [e, inner_neg_left, h2, neg_zero]

lemma halves (c : E3) (r : ℝ) (n : E3) :
    (fun x => (2 : ℝ) • c - x) '' {x | dist x c ≤ r ∧ 0 < inner ℝ (x - c) n} =
      {x | dist x c ≤ r ∧ inner ℝ (x - c) n < 0} := by
  have e : ∀ y : E3, (2 : ℝ) • c - y - c = -(y - c) := fun y => by module
  ext x
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm, e, norm_neg, ← dist_eq_norm]; exact h1
    · rw [e, inner_neg_left]; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨(2 : ℝ) • c - x, ⟨?_, ?_⟩, by module⟩
    · rw [dist_eq_norm, e, norm_neg, ← dist_eq_norm]; exact h1
    · rw [e, inner_neg_left]; linarith

lemma greatest {c n x : E3} {r d : ℝ} (hr : 0 < r) (hn : ‖n‖ = 1) (hx : dist x c = r)
    (hd : inner ℝ (x - c) n = d) : dist x (c + d • n) ≤ r := by
  have e : x - (c + d • n) = (x - c) - d • n := by abel
  have h2 : ‖x - (c + d • n)‖ ^ 2 = r ^ 2 - d ^ 2 := by
    rw [e, norm_sub_sq_real, inner_smul_right, hd, norm_smul, Real.norm_eq_abs, hn, ← dist_eq_norm, hx,
      mul_one, sq_abs]
    ring
  rw [dist_eq_norm]
  by_contra h
  push Not at h
  nlinarith [norm_nonneg (x - (c + d • n))]

end Ha

/-- theon-of-smyrna-expositio-b18 (p.70 H.). "That the tone is not divided in two is clear thus. First, the base of
the sesquioctave [9 : 8] has as interval the unit, which is indivisible. Then in numbers the sesquioctave interval is
not always cut into equal parts: for 243 to 216 the excess 27 is not cut into equal parts but into 13 and 14; for
the unit is not divided." -/
def c01 : Prop :=
  (¬ ∃ q : ℚ, 0 < q ∧ q ^ 2 = 9 / 8) ∧
  (9 - 8 = 1 ∧ (0 < 9 ∧ 0 < 8 ∧ Nat.Coprime 9 8 ∧
      ∀ c d : ℕ, 0 < c → 0 < d → 9 * d = 8 * c → 9 ≤ c ∧ 8 ≤ d) ∧ ¬ ∃ m : ℕ, 8 < m ∧ m < 9) ∧
  (243 * 8 = 216 * 9 ∧ 243 - 216 = 27 ∧ (¬ ∃ m : ℕ, 216 < m ∧ m < 243 ∧ m - 216 = 243 - m) ∧ 13 + 14 = 27)

theorem c01_true : c01 := by
  refine ⟨?_, ⟨rfl, ⟨by norm_num, by norm_num, by decide, fun c d _ _ h => by omega⟩,
    by rintro ⟨m, h1, h2⟩; omega⟩, ⟨rfl, rfl, by rintro ⟨m, h1, h2, h3⟩; omega, rfl⟩⟩
  rintro ⟨q, hq, h⟩
  have h2 : (3 / (2 * q) : ℚ) ^ 2 = 2 := by
    rw [div_pow, mul_pow, h]; norm_num
  apply irrational_sqrt_two
  refine ⟨|3 / (2 * q)|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  exact_mod_cast h2

/-- theon-of-smyrna-expositio-c01 (p.73-74 H.). "Ratio is a certain relation to one another of two terms of the same
kind … proportion is a certain relation of ratios to one another, as 2 to 1, so 8 to 4." (Only the example is
mathematics: `2 : 1 = 8 : 4`.) -/
def c02 : Prop := (2 : ℚ) / 1 = 8 / 4

theorem c02_true : c02 := by norm_num [c02]

/-- theon-of-smyrna-expositio-c02 (p.74-75 H.). "The triple is found in the consonance of the octave and fifth, the
quadruple in the double octave … the fourth is composed of two tones and a leimma, the fifth of three tones and a
leimma, the octave of the fifth and the fourth." -/
def c03 : Prop :=
  (0 < 2 ∧ 2 < 3 ∧ 2 ≤ 2 ∧ (3 - 2) * 2 = 2) ∧ (0 < 3 ∧ 3 < 4 ∧ 2 ≤ 3 ∧ (4 - 3) * 3 = 3) ∧
  (3 : ℚ) = 2 * (3 / 2) ∧ (4 : ℚ) = 2 * 2 ∧
  (4 / 3 : ℚ) = (9 / 8) ^ 2 * (256 / 243) ∧ (3 / 2 : ℚ) = (9 / 8) ^ 3 * (256 / 243) ∧
  (2 : ℚ) = (3 / 2) * (4 / 3)

theorem c03_true : c03 := by
  refine ⟨by decide, by decide, ?_⟩
  norm_num

/-- theon-of-smyrna-expositio-c03 (p.76-77 H.). "Superparticular is when the greater exceeds the smaller by a part of
the smaller: as 4 of 3, for it exceeds by the unit, a third of 3; and 6 exceeds 4 by 2, half of 4 … sesquialter, as
3 of 2 and 6 of 4 … sesquitertian, as 4 of 3; sesquiquartan, as 5 of 4 and 10 of 8." -/
def c04 : Prop :=
  ((4 : ℕ) - 3 = 1 ∧ (3 : ℕ) = 3 * 1) ∧ ((6 : ℕ) - 4 = 2 ∧ (4 : ℕ) = 2 * 2) ∧
    ((3 : ℕ) - 2 = 1 ∧ (2 : ℕ) = 2 * 1) ∧ ((5 : ℕ) - 4 = 1 ∧ (4 : ℕ) = 4 * 1) ∧
    ((10 : ℕ) - 8 = 2 ∧ (8 : ℕ) = 4 * 2)

theorem c04_true : c04 := by unfold c04; decide

/-- theon-of-smyrna-expositio-c04 (p.77-78 H.). "Of the multiple ratios the first and least is the double, then the
triple, then the quadruple, and so on without end always greater. Of the superparticulars the first and greatest is
the sesquialter, since the half is the first and greatest part and nearest the whole, then the sesquitertian and the
sesquiquartan, and so on without end always smaller." -/
def c05 : Prop :=
  (∀ k : ℕ, 2 ≤ k → (2 : ℚ) ≤ k) ∧ (∀ k l : ℕ, 2 ≤ k → k < l → (k : ℚ) < l) ∧
    (∀ n : ℕ, 2 ≤ n → ((n : ℚ) + 1) / n ≤ 3 / 2) ∧
    (∀ n m : ℕ, 2 ≤ n → n < m → ((m : ℚ) + 1) / m < ((n : ℚ) + 1) / n) ∧
    (∀ n : ℕ, 2 ≤ n → (1 : ℚ) / n ≤ 1 / 2)

theorem c05_true : c05 := by
  refine ⟨fun k hk => by exact_mod_cast hk, fun k l _ h => by exact_mod_cast h, ?_, ?_, ?_⟩
  · intro n hn
    have : (2 : ℚ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  · intro n m hn hnm
    have h1 : (2 : ℚ) ≤ n := by exact_mod_cast hn
    have h2 : (n : ℚ) < m := by exact_mod_cast hnm
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · intro n hn
    have : (2 : ℚ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- theon-of-smyrna-expositio-c09 (p.80-81 H.). "Of all the ratios named, those in the least numbers prime to each
other are called first and bases (pythmenes) of those of the same kind: of the double ratios the first and base is
2 to 1, after it in greater and composite numbers come the doubles 4 to 2, 6 to 3, and so without end; of the
triple 3 to 1 … likewise with the other multiples; likewise with the superparticulars: of the sesquialter 3 to 2, of
the sesquitertian 4 to 3, of the sesquiquartan 5 to 4, the others in greater and composite terms, infinite in
multitude." -/
def c06 : Prop :=
  (∀ k : ℕ, 2 ≤ k → Ha.Pythmen k 1) ∧ (∀ n : ℕ, 2 ≤ n → Ha.Pythmen (n + 1) n) ∧
    (4 : ℕ) = 2 * 2 ∧ (6 : ℕ) = 2 * 3

theorem c06_true : c06 := by
  refine ⟨fun k hk => Ha.pythmen_of_coprime (by omega) one_pos (Nat.coprime_one_right k),
    fun n hn => Ha.pythmen_of_coprime (by omega) (by omega) ?_, rfl, rfl⟩
  simp [Nat.coprime_self_add_left]

/-- theon-of-smyrna-expositio-c13 (p.84-85 H.). "A mean differs from a proportion: what is in order between need not
be in proportion to the extremes; as 2 is in order the mean of 1 and 3, and 3, 4, 5 [with 2] between 1 and 10 …
none of these is in proportion to the extremes: for 1 is not to 2 in the ratio of 2 to 3; likewise with 2, 3, 4.
But those in the same ratio are also means, as 1, 2, 4." -/
def c07 : Prop :=
  (1 : ℚ) / 2 ≠ 2 / 3 ∧ (2 : ℚ) / 3 ≠ 3 / 4 ∧ 2 * 2 ≠ 1 * 3 ∧
  (∀ n : ℕ, 3 ≤ n → n ≤ 5 → n * n ≠ 1 * 10) ∧ (1 : ℚ) / 2 = 2 / 4

theorem c07_true : c07 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun n h1 h2 => ?_, by norm_num⟩
  interval_cases n <;> norm_num

/-- theon-of-smyrna-expositio-c14 (p.85 H.). "Thrasyllus says there are three primary proportions … geometric, the one
exceeding and exceeded by the same ratio, as double or triple, as 3, 6, 12; harmonic, the one exceeding and exceeded
by the same part of the extremes, as a third or a fourth, as 6, 8, 12." (The arithmetic example is lost.) -/
def c08 : Prop :=
  ((6 : ℕ) = 2 * 3 ∧ (12 : ℕ) = 2 * 6) ∧ ((8 : ℕ) - 6 = 2 ∧ 3 * 2 = 6 ∧ (12 : ℕ) - 8 = 4 ∧ 3 * 4 = 12)

theorem c08_true : c08 := by unfold c08; decide

/-- theon-of-smyrna-expositio-c19 (p.91-93 H.). "Taking an eighth of the length to the end and adding it, we get a note
lower by a tone … taking a ninth and removing it, one higher by a tone … and the remainder [after two tones] is the
leimma, completing the fourth." -/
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

theorem c09_true : c09 := by
  refine ⟨fun L hL => ⟨by field_simp; ring, by field_simp; ring⟩, by norm_num, ?_⟩
  dsimp only
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  exacts [⟨11664, by norm_num⟩, ⟨13122, by norm_num⟩, ⟨13824, by norm_num⟩, ⟨12288, by norm_num⟩,
    ⟨15552, by norm_num⟩, ⟨17496, by norm_num⟩, ⟨19683, by norm_num⟩, ⟨20736, by norm_num⟩,
    ⟨18432, by norm_num⟩, ⟨16384, by norm_num⟩, ⟨23328, by norm_num⟩, ⟨26244, by norm_num⟩,
    ⟨27648, by norm_num⟩, ⟨24576, by norm_num⟩, ⟨31104, by norm_num⟩, ⟨34992, by norm_num⟩,
    ⟨41472, by norm_num⟩, ⟨36864, by norm_num⟩]

/-- theon-of-smyrna-expositio-c24 (p.101 H.). "The five is the mean of the decad: if in any composition you make ten
from two numbers, five is found the mean by arithmetic proportion: as 9 and 1, 8 and 2, 7 and 3, 6 and 4 … exceeding
and exceeded by an equal number." -/
def c10 : Prop :=
  (∀ a b : ℕ, 0 < a → 0 < b → a + b = 10 → (a : ℤ) - 5 = 5 - b) ∧
    (9 : ℕ) + 1 = 10 ∧ (8 : ℕ) + 2 = 10 ∧ (7 : ℕ) + 3 = 10 ∧ (6 : ℕ) + 4 = 10

theorem c10_true : c10 := by
  refine ⟨fun a b _ _ h => by omega, rfl, rfl, rfl, rfl⟩

/-- theon-of-smyrna-expositio-c26 (p.103 H.). "Alone of those within the decad, 7 neither generates another nor is
generated by another … 4 generates 8 with 2 and is generated by 2; 6 is generated by 2 and 3 but generates none in
the decad; 3 and 5 are generated by no pairing, but 3 generates 9 and, with 2, 6, and 5 with 2 generates 10." -/
def c11 : Prop :=
  (∀ n, n < 11 → 2 ≤ n → ((¬ Ha.Gens n ∧ ¬ Ha.Gend n) ↔ n = 7)) ∧
    ((4 : ℕ) * 2 = 8 ∧ (2 : ℕ) * 2 = 4) ∧ ((2 : ℕ) * 3 = 6 ∧ ¬ Ha.Gens 6) ∧
    ¬ Ha.Gend 3 ∧ ¬ Ha.Gend 5 ∧ (3 : ℕ) * 3 = 9 ∧ (3 : ℕ) * 2 = 6 ∧ (5 : ℕ) * 2 = 10

theorem c11_true : c11 := by
  unfold c11 Ha.Gens Ha.Gend
  decide

/-- theon-of-smyrna-expositio-c30 (p.107-108 H.). "Adrastus shows that if three terms are set out in any proportion
and three others are taken from them, one equal to the first, one composed of the first and second, one of the first,
two seconds and the third, the terms so taken will again be in proportion; and from the proportion of equality comes
that in doubles, from that the one in triples, then quadruples … 1, 2, 4 … 1, 3, 9 … 1, 4, 16 … 1, 5, 25, and so on
without end in the successive multiples." -/
def c12 : Prop :=
  (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a * c = b * b →
      let t := Ha.compose (a, b, c); t.1 * t.2.2 = t.2.1 * t.2.1) ∧
    (∀ n : ℕ, 1 ≤ n → Ha.compose (1, n, n ^ 2) = (1, n + 1, (n + 1) ^ 2)) ∧
    Ha.compose (1, 1, 1) = (1, 2, 4) ∧ Ha.compose (1, 2, 4) = (1, 3, 9) ∧
    Ha.compose (1, 3, 9) = (1, 4, 16) ∧ Ha.compose (1, 4, 16) = (1, 5, 25)

theorem c12_true : c12 := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro a b c _ _ _ h
    simp only [Ha.compose]
    have e : a * (a + 2 * b + c) = a * a + 2 * a * b + a * c := by ring
    rw [e, h]; ring
  · intro n _
    simp only [Ha.compose, Prod.mk.injEq, true_and]
    constructor <;> ring

/-- theon-of-smyrna-expositio-c34 (p.110-111 H.). "All such proportions are resolved into the ratio of equality: if
from any proportion of three unequal terms we subtract from the middle the least, from the greatest the least and
twice what was left of the middle, and set the results in order — first the least, then what was left of the middle,
last what was left of the extreme — the proportion so resolved will be resolved into the one before it from which it
was composed. This being done always, the resolution will come at last to the proportion of equality." -/
private def rsv (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (min t.1 t.2.2, t.2.1 - min t.1 t.2.2, max t.1 t.2.2 - min t.1 t.2.2 - 2 * (t.2.1 - min t.1 t.2.2))

private lemma rsv_lt {a b c : ℕ} (ha : 0 < a) (hb0 : 0 < b) (hb : b * b = a * c) (hac : a < c) :
    rsv (a, b, c) = (a, b - a, c + a - 2 * b) := by
  obtain ⟨h1, h2⟩ := Ha.prop_step ha hb hac
  simp only [rsv, min_eq_left hac.le, max_eq_right hac.le, Prod.mk.injEq, true_and]
  omega

private lemma rsv_gt {a b c : ℕ} (hc : 0 < c) (hb0 : 0 < b) (hb : b * b = a * c) (hac : c < a) :
    rsv (a, b, c) = (c, b - c, a + c - 2 * b) := by
  obtain ⟨h1, h2⟩ := Ha.prop_step hc (by rw [hb, mul_comm]) hac
  simp only [rsv, min_eq_right hac.le, max_eq_left hac.le, Prod.mk.injEq, true_and]
  omega

private lemma rsv_reach : ∀ s a b c : ℕ, a + c ≤ s → 0 < a → 0 < b → 0 < c → b * b = a * c →
    ∃ n, 0 < (rsv^[n] (a, b, c)).1 ∧ (rsv^[n] (a, b, c)).1 = (rsv^[n] (a, b, c)).2.1 ∧
      (rsv^[n] (a, b, c)).2.1 = (rsv^[n] (a, b, c)).2.2 := by
  intro s
  induction s with
  | zero => intro a b c h ha; omega
  | succ s ih =>
    intro a b c hs ha hb0 hc hb
    rcases lt_trichotomy a c with hac | rfl | hac
    · obtain ⟨-, h1, h2, h3⟩ := Ha.resolve_lt ha hb0 hb hac
      have := (Ha.prop_step ha hb hac).1
      obtain ⟨n, hn⟩ := ih a (b - a) (c + a - 2 * b) (by omega) ha h1 h2 h3
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, rsv_lt ha hb0 hb hac]; exact hn⟩
    · have : b = a := (Nat.mul_self_inj).1 hb
      exact ⟨0, ha, this.symm, this⟩
    · obtain ⟨-, h1, h2, h3⟩ := Ha.resolve_gt hc hb0 hb hac
      have := (Ha.prop_step hc (by rw [hb, mul_comm]) hac).1
      obtain ⟨n, hn⟩ := ih c (b - c) (a + c - 2 * b) (by omega) hc h1 h2 h3
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, rsv_gt hc hb0 hb hac]; exact hn⟩

/-- The source's resolution, for a proportion written least, middle, greatest (`a < b < c`, `a c = b²`): the
resolved triple is again a proportion of numbers and composes (Adrastus' rule) back into `a, b, c`; and repeating
the resolution reaches three equal numbers. -/
def c13 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → b < c → a * c = b * b →
    (0 < (rsv (a, b, c)).2.1 ∧ 0 < (rsv (a, b, c)).2.2 ∧
      (rsv (a, b, c)).1 * (rsv (a, b, c)).2.2 = (rsv (a, b, c)).2.1 * (rsv (a, b, c)).2.1 ∧
      Ha.compose (rsv (a, b, c)) = (a, b, c)) ∧
    ∃ n : ℕ, 0 < (rsv^[n] (a, b, c)).1 ∧ (rsv^[n] (a, b, c)).1 = (rsv^[n] (a, b, c)).2.1 ∧
      (rsv^[n] (a, b, c)).2.1 = (rsv^[n] (a, b, c)).2.2

theorem c13_true : c13 := by
  intro a b c ha hab hbc hp
  have hb0 : 0 < b := by omega
  have hac : a < c := by omega
  have hb : b * b = a * c := hp.symm
  obtain ⟨-, h1, h2, h3⟩ := Ha.resolve_lt ha hb0 hb hac
  obtain ⟨-, h4⟩ := Ha.prop_step ha hb hac
  refine ⟨?_, rsv_reach (a + c) a b c le_rfl ha hb0 (by omega) hb⟩
  rw [rsv_lt ha hb0 hb hac]
  refine ⟨h1, h2, h3.symm, ?_⟩
  simp only [Ha.compose, Prod.mk.injEq, true_and]
  constructor <;> omega

/-- theon-of-smyrna-expositio-c37 (p.113 H.). "Arithmetic mean is the one exceeding and exceeded by the same number,
as 3, 2, 1 … It happens to this mean to be half of the sum of the extremes: 3 and 1 together make 4, which is double
the mean 2." -/
def c14 : Prop :=
  (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → (a : ℤ) - b = b - c → a + c = 2 * b) ∧
    ((3 : ℕ) - 2 = 1 ∧ (2 : ℕ) - 1 = 1 ∧ (3 : ℕ) + 1 = 4 ∧ (4 : ℕ) = 2 * 2)

theorem c14_true : c14 := by
  refine ⟨fun a b c _ _ _ h => by omega, by decide⟩

/-- theon-of-smyrna-expositio-c38 (p.114 H.). "Geometric mean … exceeding and exceeded by the same ratio, as 1, 2, 4:
4 is double 2 and 2 double 1, and the excesses 1 and 2 are again in double ratio. It happens to this proportion that
the product of the extremes equals the square on the mean: 1 times 4 is 4, and 2 times 2 is 4." -/
def c15 : Prop :=
  (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → (b : ℚ) / a = c / b → a * c = b * b) ∧
    ((4 : ℕ) = 2 * 2 ∧ (2 : ℕ) = 2 * 1 ∧ (4 : ℕ) - 2 = 2 * (2 - 1) ∧ (1 : ℕ) * 4 = 4 ∧ (2 : ℕ) * 2 = 4)

theorem c15_true : c15 := by
  refine ⟨?_, by decide⟩
  intro a b c ha hb hc h
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_eq_div_iff (ne_of_gt ha') (ne_of_gt hb')] at h
  have : (a : ℚ) * c = b * b := by linarith
  exact_mod_cast this

/-- theon-of-smyrna-expositio-c39 (p.114-115 H.). "Harmonic proportion is when, of three terms, as the first is to the
third, so the excess of the first is to the excess of the second: as 6, 3, 2 … It happens to this proportion that the
mean exceeds and is exceeded by the same part of the extremes: 6 exceeds 3 by its half, 2 is exceeded by 3 by its own
half; and the extremes added together and multiplied by the mean are double the product of the extremes: 6 and 2 are
8, times 3 is 24; twice 6 is 12, and 24 is double." -/
def c16 : Prop :=
  ((6 : ℚ) / 2 = (6 - 3) / (3 - 2)) ∧
    (∀ a b c : ℕ, 0 < c → c < b → b < a → (a : ℚ) / c = (a - b) / (b - c) →
      ((a : ℚ) - b) / a = (b - c) / c ∧ (a + c) * b = 2 * (a * c)) ∧
    ((6 : ℚ) - 3 = 6 / 2 ∧ (3 : ℚ) - 2 = 2 / 2) ∧ ((6 : ℕ) + 2) * 3 = 24 ∧ (2 : ℕ) * (6 * 2) = 24

theorem c16_true : c16 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, by norm_num⟩
  intro a b c hc hcb hba h
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have hcb' : (c : ℚ) < b := by exact_mod_cast hcb
  have hba' : (b : ℚ) < a := by exact_mod_cast hba
  rw [div_eq_div_iff (ne_of_gt hc') (by linarith)] at h
  refine ⟨?_, ?_⟩
  · rw [div_eq_div_iff (by linarith) (ne_of_gt hc')]
    linear_combination -h
  · have : ((a : ℚ) + c) * b = 2 * (a * c) := by linear_combination h
    exact_mod_cast this

/-- theon-of-smyrna-expositio-c43 (p.117-118 H.). "Let there be two terms AB, BC whose mean proportional is to be
taken geometrically; let them be set out on a straight line, and about the whole AC let a semicircle be drawn, and
from B let BD be drawn at right angles to AC as far as the circumference; this BD is the mean of AB, BC in geometric
proportion. For when AD, DC are joined, the angle at D is right, since it is in a semicircle … as AB to BD, so DB to
BC." (Either of the two intersections of the perpendicular with the circle may serve.) -/
def c17 : Prop :=
  ∀ A B C : Pt, Sbtw ℝ A B C → ∃ D : Pt, Constructible {A, B, C} D ∧
    dist D (midpoint ℝ A C) = dist A C / 2 ∧ ∠ A B D = π / 2 ∧ ∠ A D C = π / 2 ∧
    dist A B / dist B D = dist B D / dist B C

theorem c17_true : c17 := by
  intro A B C h
  obtain ⟨⟨l, ⟨hl0, hl1⟩, hB⟩, hBA, hBC⟩ := h
  have hl0' : l ≠ 0 := by rintro rfl; rw [AffineMap.lineMap_apply_zero] at hB; exact hBA hB.symm
  have hl1' : l ≠ 1 := by rintro rfl; rw [AffineMap.lineMap_apply_one] at hB; exact hBC hB.symm
  have hAC : A ≠ C := by rintro rfl; rw [AffineMap.lineMap_same_apply] at hB; exact hBA hB.symm
  have hlp : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hl0')
  have hlq : l < 1 := lt_of_le_of_ne hl1 hl1'
  have hB0 : B 0 = A 0 + l * (C 0 - A 0) := by
    rw [← hB]; simp [AffineMap.lineMap_apply]; ring
  have hB1 : B 1 = A 1 + l * (C 1 - A 1) := by
    rw [← hB]; simp [AffineMap.lineMap_apply]; ring
  have hN := nsq_pos hAC
  obtain ⟨t, ht, htp⟩ : ∃ t : ℝ, t ^ 2 = l * (1 - l) ∧ 0 < t :=
    ⟨Real.sqrt (l * (1 - l)), Real.sq_sqrt (by nlinarith), Real.sqrt_pos.2 (by nlinarith)⟩
  have hs : 0 < Real.sqrt 3 / 2 := by positivity
  have hAc : Constructible {A, B, C} A := .base (by simp)
  have hBc : Constructible {A, B, C} B := .base (by simp)
  have hCc : Constructible {A, B, C} C := .base (by simp)
  have hMc : Constructible {A, B, C} ((1 / 2 : ℝ) • (A + C)) := C_mid hAc hCc
  have hEc : Constructible {A, B, C} (apex A C (Real.sqrt 3 / 2)) := C_apex hAc hCc hAC sqrt3_sq
  have hPc := C_trans hMc hEc hBc
  obtain ⟨P, hPdef⟩ : ∃ P, P = B + (apex A C (Real.sqrt 3 / 2) - (1 / 2 : ℝ) • (A + C)) := ⟨_, rfl⟩
  rw [← hPdef] at hPc
  obtain ⟨M, hMdef⟩ : ∃ M : Pt, M = (1 / 2 : ℝ) • (A + C) := ⟨_, rfl⟩
  rw [← hMdef] at hMc
  have hP0 : P 0 = B 0 - Real.sqrt 3 / 2 * (C 1 - A 1) := by rw [hPdef]; simp [apex]; ring
  have hP1 : P 1 = B 1 + Real.sqrt 3 / 2 * (C 0 - A 0) := by rw [hPdef]; simp [apex]; ring
  have hM0 : M 0 = (A 0 + C 0) / 2 := by rw [hMdef]; simp; ring
  have hM1 : M 1 = (A 1 + C 1) / 2 := by rw [hMdef]; simp; ring
  obtain ⟨D, hD0, hD1⟩ : ∃ D : Pt, D 0 = B 0 - t * (C 1 - A 1) ∧ D 1 = B 1 + t * (C 0 - A 0) :=
    ⟨!₂[B 0 - t * (C 1 - A 1), B 1 + t * (C 0 - A 0)], by simp, by simp⟩
  have hBP : B ≠ P := by
    intro h
    have h0 : P 0 = B 0 := by rw [h]
    have h1 : P 1 = B 1 := by rw [h]
    rw [hP0] at h0; rw [hP1] at h1
    have e0 : Real.sqrt 3 / 2 * (C 1 - A 1) = 0 := by linarith
    have e1 : Real.sqrt 3 / 2 * (C 0 - A 0) = 0 := by linarith
    have hu1 : C 1 - A 1 = 0 := (mul_eq_zero.1 e0).resolve_left hs.ne'
    have hu0 : C 0 - A 0 = 0 := (mul_eq_zero.1 e1).resolve_left hs.ne'
    rw [hu0, hu1] at hN; norm_num at hN
  have hmid := Ha.mid_eq A C
  have hdDM : dist D M ^ 2 = ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) / 4 := by
    rw [dist_sq2, hD0, hD1, hM0, hM1, hB0, hB1]
    linear_combination ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ht
  have hdAC : dist A C ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by rw [dist_sq2]; ring
  have hdAB : dist A B ^ 2 = l ^ 2 * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) := by
    rw [dist_sq2, hB0, hB1]; ring
  have hdBC : dist B C ^ 2 = (1 - l) ^ 2 * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) := by
    rw [dist_sq2, hB0, hB1]; ring
  have hdBD : dist B D ^ 2 = l * (1 - l) * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) := by
    rw [dist_sq2, hD0, hD1]; linear_combination ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ht
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · refine Constructible.lineCircle hBc hPc hMc hAc hBP ?_ ?_
    · rw [mem_line_iff]
      refine ⟨t / (Real.sqrt 3 / 2), ext2 ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hD0, hP0]
        field_simp; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hD1, hP1]
        field_simp; ring
    · apply dist_eq_of_sq
      rw [hdDM, dist_sq2, hM0, hM1]; ring
  · rw [hmid, ← hMdef]
    rw [← pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero, div_pow, hdAC, hdDM]; ring
  · apply angle_right_of_inner
    rw [hD0, hD1, hB0, hB1]; ring
  · apply angle_right_of_inner
    rw [hD0, hD1, hB0, hB1]; linear_combination ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ht
  · have h1l : 0 < 1 - l := by linarith
    have h2 : 0 < dist B D ^ 2 := by rw [hdBD]; positivity
    have hpos : 0 < dist B D := by
      refine lt_of_le_of_ne dist_nonneg (fun h0 => ?_)
      rw [← h0] at h2; norm_num at h2
    have hposC : 0 < dist B C := dist_pos.2 hBC
    have hprod : dist A B * dist B C = dist B D * dist B D := by
      rw [← pow_left_inj₀ (mul_nonneg dist_nonneg dist_nonneg) (mul_nonneg dist_nonneg dist_nonneg)
        two_ne_zero, mul_pow, mul_pow, hdAB, hdBC, hdBD]
      ring
    rw [div_eq_div_iff hpos.ne' hposC.ne']
    exact hprod

-- c18, theon-of-smyrna-expositio-e01 (p.120-122 H.): the earth is spherical (risings and settings, lunar eclipses,
-- stars seen by travellers, heavy bodies tending to the centre). Not statable: a claim about the physical world.

/-- theon-of-smyrna-expositio-e03 (p.122-124 H.). "If we suppose the surface of the water to be straight and plane,
as ABC, and from the centre of the earth K draw the perpendicular KB to the middle, and join KA, KC to the ends of the
surface, it is clear that each of KA, KC is greater than KB, and each of the points A, C farther from K than B." (The
mathematical clause; the flow of water is physics.) -/
def c19 : Prop :=
  ∀ A B C K : Pt, A ≠ C → B = midpoint ℝ A C → K ≠ B → inner ℝ (K - B) (C - A) = 0 →
    dist K B < dist K A ∧ dist K B < dist K C

theorem c19_true : c19 := by
  intro A B C K hAC hB _ hK
  rw [Ha.mid_eq] at hB
  subst hB
  rw [inner2] at hK
  have hN := nsq_pos hAC
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hK
  have hA : dist K A ^ 2 = dist K ((1 / 2 : ℝ) • (A + C)) ^ 2 + ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) / 4 := by
    simp only [dist_sq2, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    linear_combination hK
  have hC : dist K C ^ 2 = dist K ((1 / 2 : ℝ) • (A + C)) ^ 2 + ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) / 4 := by
    simp only [dist_sq2, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    linear_combination -hK
  constructor
  · by_contra h; push Not at h
    nlinarith [dist_nonneg (x := K) (y := A), dist_nonneg (x := K) (y := (1 / 2 : ℝ) • (A + C))]
  · by_contra h; push Not at h
    nlinarith [dist_nonneg (x := K) (y := C), dist_nonneg (x := K) (y := (1 / 2 : ℝ) • (A + C))]

/-- Surface of the sphere of radius `s`: the derivative in `s` of the volume of the ball (its Minkowski content). -/
private noncomputable def sphS (s : ℝ) : ℝ :=
  deriv (fun x : ℝ => Ha.vol (Metric.closedBall (0 : Ha.E3) x)) s

/-- theon-of-smyrna-expositio-e08 (p.126-127 H.). "It is shown that the rectangle contained by the diameter and the
circumference of the circle unrolled into a straight line is four times the area of the fourth part of the sphere,
equal to the area of the circle. Hence the square on the diameter is found to have to the area of the circle the
ratio of 14 to 11: since the circumference is three times the diameter and a seventh more, of which the diameter is
7 the circumference is 22, its fourth 5 1/2, so of which the square is 49 the circle is 38 1/2, and doubling because
of the half, the square 98, the circle 77; in least terms prime to each other 14 to 11, the greatest common measure
of both being 7, which measures 98 fourteen times and 77 eleven times." -/
def c20 : Prop :=
  (∀ (O : Pt) (d : ℝ), 0 < d →
    d * (π * d) = 4 * (sphS (d / 2) / 4) ∧ sphS (d / 2) / 4 = area (Metric.closedBall O (d / 2))) ∧
  (∀ d : ℝ, 0 < d → π * d = (3 + 1 / 7) * d) ∧
  (∀ (O : Pt) (d : ℝ), 0 < d → d ^ 2 / area (Metric.closedBall O (d / 2)) = 14 / 11) ∧
  ((3 + 1 / 7 : ℚ) * 7 = 22 ∧ (22 : ℚ) / 4 = 11 / 2 ∧ (7 : ℚ) * 7 = 49 ∧ (7 : ℚ) * (11 / 2) = 77 / 2 ∧
    2 * (49 : ℚ) = 98 ∧ 2 * (77 / 2 : ℚ) = 77 ∧ Nat.gcd 98 77 = 7 ∧ 98 = 7 * 14 ∧ 77 = 7 * 11)

theorem c20_false : ¬ c20 := by
  intro h
  have := h.2.1 1 one_pos
  have hpi := Real.pi_lt_d4
  norm_num at this hpi
  linarith

/-- theon-of-smyrna-expositio-e09 (p.127 H.). "So the cube on the diameter has to the cylinder on the circle the ratio
of 14 to 11; and Archimedes shows the cylinder on the circle is one and a half times the sphere in it; so of which
the cube on the diameter of the circle is 14, of such the cylinder is 11 and the sphere 7 and a third." -/
def c21 : Prop :=
  ∀ (r : ℝ) (K Z : Set Ha.E3) (O : Ha.E3), 0 < r → Ha.IsCube K (2 * r) → Ha.IsCyl Z r (2 * r) →
    Ha.vol K / Ha.vol Z = 14 / 11 ∧ Ha.vol Z = 3 / 2 * Ha.vol (Metric.closedBall O r) ∧
      Ha.vol K / Ha.vol (Metric.closedBall O r) = 14 / (7 + 1 / 3) ∧
      Ha.vol Z / Ha.vol (Metric.closedBall O r) = 11 / (7 + 1 / 3)

theorem c21_false : ¬ c21 := by
  intro h
  have hK : Ha.IsCube (Ha.stdBox 2) (2 * 1) :=
    ⟨LinearIsometryEquiv.refl ℝ Ha.E3, 0, by ext y; simp⟩
  have hZ : Ha.IsCyl ((fun y => LinearIsometryEquiv.refl ℝ Ha.E3 y + 0) '' Ha.stdCyl 1 (2 * 1)) 1 (2 * 1) :=
    ⟨LinearIsometryEquiv.refl ℝ Ha.E3, 0, rfl⟩
  have h3 := (h 1 _ _ 0 one_pos hK hZ).2.2.1
  rw [Ha.vol_stdBox (by norm_num), Ha.vol, EuclideanSpace.volume_closedBall_fin_three] at h3
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d4
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ π * 4 / 3)]
    at h3
  rw [div_eq_div_iff (by positivity) (by norm_num)] at h3
  norm_num at hpi4
  nlinarith

/-- theon-of-smyrna-expositio-e10 (p.127 H.). "Therefore the spherical mountain having a perpendicular of ten stades
has to the whole earth a much smaller ratio than the 64000th part of the millet grain to the sphere on the
foot-diameter." The same claim as Adrastus' a22, stated there as `c43`. -/
def c22 : Prop := c43

theorem c22_true : c22 := c43_true

-- c25, theon-of-smyrna-expositio-e15 (p.132-133 H.): which celestial circles are given in position and magnitude.
-- Not statable: a claim about the physical world (the heavens and the observer's latitude).

/-- theon-of-smyrna-expositio-e13 (p.129-131 H.). "The middle circle [of the parallels], the greatest of all, dividing
the whole sphere in two, is called the equator … obliquely lies the zodiac, itself also a greatest circle, … bisecting
the equator and itself bisected by it." States: every point turned about the poles keeps its plane perpendicular
to the axis and its distance from the pole (`c44`); a parallel circle off the centre is smaller than the sphere's
radius and the equator's plane halves the ball (by volume); the zodiac touches each tropic at one point and bisects
the equator (`c45`). -/
def c23 : Prop :=
  c44 ∧
  (∀ (O u : Ha.E3) (ρ : ℝ), 0 < ρ → ‖u‖ = 1 →
    (∀ c : ℝ, c ≠ 0 → ∀ P : Ha.E3, dist P O = ρ → inner ℝ (P - O) u = c → dist P (O + c • u) < ρ) ∧
    volume {P | P ∈ Metric.closedBall O ρ ∧ 0 < inner ℝ (P - O) u} =
      volume {P | P ∈ Metric.closedBall O ρ ∧ inner ℝ (P - O) u < 0}) ∧
  c45

private lemma smaller {c n x : Ha.E3} {r d : ℝ} (hn : ‖n‖ = 1) (hx : dist x c = r)
    (hd : inner ℝ (x - c) n = d) (hd0 : d ≠ 0) : dist x (c + d • n) < r := by
  have e : x - (c + d • n) = (x - c) - d • n := by abel
  have h2 : ‖x - (c + d • n)‖ ^ 2 = r ^ 2 - d ^ 2 := by
    rw [e, norm_sub_sq_real, inner_smul_right, hd, norm_smul, Real.norm_eq_abs, hn, ← dist_eq_norm, hx,
      mul_one, sq_abs]
    ring
  have hr : 0 ≤ r := hx ▸ dist_nonneg
  have hd2 : 0 < d ^ 2 := by positivity
  rw [dist_eq_norm]
  by_contra h
  push Not at h
  nlinarith [norm_nonneg (x - (c + d • n))]

open scoped Pointwise in
theorem c23_true : c23 := by
  refine ⟨c44_true, fun O u ρ hρ hu => ⟨fun c hc P hP hPc => smaller hu hP hPc hc, ?_⟩, c45_true⟩
  have e : ∀ x : Ha.E3, -(-((2 : ℝ) • O) + x) - O = -(x - O) := fun x => by module
  have hset : {P | P ∈ Metric.closedBall O ρ ∧ inner ℝ (P - O) u < 0} =
      (fun h => -((2 : ℝ) • O) + h) ⁻¹' (-{P | P ∈ Metric.closedBall O ρ ∧ 0 < inner ℝ (P - O) u}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_neg, Metric.mem_closedBall, dist_eq_norm, e,
      norm_neg, inner_neg_left]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [hset, measure_preimage_add, Measure.measure_neg]

/-- theon-of-smyrna-expositio-e14 (p.131-132 H.). "The horizon … a greatest circle likewise, bisects the greatest
circles, the equator and the zodiac; whence of the stars diametrically opposite, always when one is seen rising the
other is seen setting. It also bisects the meridian." Stated as Adrastus' a29 and a30 (`c46 ∧ c47`): the horizon meets every other great
circle in exactly one antipodal pair; when one of two opposite stars is on the horizon rising, the other is on it
setting; the horizon bisects the meridian. -/
def c24 : Prop := c46 ∧ c47

theorem c24_true : c24 := ⟨c46_true, c47_true⟩

end OldestOpen.Listed.r3u42
