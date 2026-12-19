import Mathlib

/-!
# Unit r3u41, half b: Nicomachus (Theol. Arith.) and Theon of Smyrna (Expositio)

Conventions (beyond the rules):
* "Numbers" are positive naturals; the monad is allowed as a side of a plane number where Theon's own
  examples use it (2 = 1·2 is heteromecic).
* Musical intervals are ratios of numbers in ℚ, with the values Theon gives them: fourth 4:3, fifth 3:2,
  octave 2:1, tone 9:8, leimma 256:243. "Dividing an interval into two equal parts" means finding a
  ratio whose square is the interval.
* c26 (regular solids from triangles and squares) is stated as the count of solid angles that k
  equilateral triangles (60° each) or k squares (90° each) can form: at least three faces and
  angle sum less than four right angles (Euclid XI.21, XIII.18 scholium).
* c40: the triangle of side n is the array of points (i, j) with j ≤ i < n; its gnomons are the rows.
* c36: the k-gonal number of side n is n + (k-2)·(n(n-1)/2) (k-2 triangles of side n-1 on a common side).
-/

namespace OldestOpen.Listed.r3u41

namespace Hb

/-- Heteromecic number: product of a number and the next one (Theon). -/
def Het (n : ℕ) : Prop := ∃ a, 1 ≤ a ∧ n = a * (a + 1)

/-- Promecic number: product of two unequal numbers (Theon). -/
def Pro (n : ℕ) : Prop := ∃ a b, 1 ≤ a ∧ a < b ∧ n = a * b

/-- Similar plane numbers: sides proportional, length to length as breadth to breadth. -/
def SimPlane (n m : ℕ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ n = a * b ∧ m = c * d ∧ a * d = c * b

/-- Similar solid numbers: length, breadth and height proportional. -/
def SimSolid (n m : ℕ) : Prop :=
  ∃ a b e c d f : ℕ, 0 < a ∧ 0 < b ∧ 0 < e ∧ 0 < c ∧ 0 < d ∧ 0 < f ∧ n = a * b * e ∧ m = c * d * f ∧
    a * d = c * b ∧ a * f = c * e

/-- The triangle of side `n`: points (i, j) with j ≤ i < n; row i is the i-th gnomon. -/
def fig (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter (fun p => p.2 ≤ p.1)

/-- The k-gonal number of side n. -/
def poly (k n : ℕ) : ℕ := n + (k - 2) * (n * (n - 1) / 2)

/-- Side and diameter numbers: (side, diameter), starting from (1, 1); the new side is side plus
diameter, the new diameter is diameter plus two sides. -/
def sd : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => ((sd n).1 + (sd n).2, (sd n).2 + 2 * (sd n).1)

lemma row (n k : ℕ) (hk : k < n) :
    (fig n).filter (fun p => p.1 = k) = (Finset.range (k + 1)).image (fun j => (k, j)) := by
  ext ⟨a, b⟩
  simp only [fig, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨_, _⟩, hba⟩, rfl⟩
    exact ⟨b, by omega, rfl, rfl⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨⟨⟨hk, by omega⟩, by omega⟩, rfl⟩

lemma row_card (n k : ℕ) (hk : k < n) : ((fig n).filter (fun p => p.1 = k)).card = k + 1 := by
  rw [row n k hk, Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
  simp

lemma card_fig (n : ℕ) : (fig n).card = ∑ k ∈ Finset.range n, (k + 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range n)
    (by intro p hp; simp [fig] at hp ⊢; omega)]
  apply Finset.sum_congr rfl
  intro k hk
  exact row_card n k (Finset.mem_range.mp hk)

lemma col_card (n : ℕ) : ((fig n).filter (fun p => p.2 = 0)).card = n := by
  have : (fig n).filter (fun p => p.2 = 0) = (Finset.range n).image (fun i => (i, 0)) := by
    ext ⟨a, b⟩
    simp only [fig, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, _⟩, rfl⟩
      exact ⟨a, ha, rfl, rfl⟩
    · rintro ⟨i, hi, rfl, rfl⟩
      exact ⟨⟨⟨hi, by omega⟩, by omega⟩, rfl⟩
  rw [this, Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
  simp

lemma odd_sum (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

lemma geom2 (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma sd_key (n : ℕ) : (sd n).2 ^ 2 - 2 * (sd n).1 ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp [sd]
  | succ n ih =>
    show ((sd n).2 + 2 * (sd n).1) ^ 2 - 2 * ((sd n).1 + (sd n).2) ^ 2 = (-1) ^ (n + 1 + 1)
    rw [pow_succ]
    linear_combination (-1 : ℤ) * ih

lemma sd_pair (n : ℕ) :
    (sd n).2 ^ 2 + (sd (n + 1)).2 ^ 2 = 2 * ((sd n).1 ^ 2 + (sd (n + 1)).1 ^ 2) := by
  have h1 := sd_key n
  have h2 := sd_key (n + 1)
  rw [pow_succ] at h2
  linear_combination h1 + h2

lemma no_half_superparticular (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ q : ℚ, q * q = ((n : ℚ) + 1) / n := by
  rintro ⟨q, hq⟩
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have h1 : (q * n) * (q * n) = (n : ℚ) * (n + 1) := by
    rw [show (q * n) * (q * n) = (q * q) * n * n by ring, hq, div_mul_cancel₀ _ hn0]
    ring
  have h2 : IsSquare (((n * (n + 1) : ℕ)) : ℚ) := ⟨q * n, by push_cast; linarith⟩
  rw [Rat.isSquare_natCast_iff] at h2
  obtain ⟨r, hr⟩ := h2
  rcases le_or_gt r n with h | h
  · nlinarith [Nat.mul_le_mul h h]
  · have h' : n + 1 ≤ r := h
    nlinarith [Nat.mul_le_mul h' h']

end Hb

open Hb

/-- nicomachus-theologumena-arithmeticae-decad-solids. "From equilateral triangles three figures are
constructed, pyramid, octahedron, icosahedron ...; from squares the cube." Stated as the count of
solid angles: k ≥ 3 faces meeting at a point with angle sum under four right angles. -/
def c26 : Prop :=
  {k : ℕ | 3 ≤ k ∧ k * 60 < 360} = {3, 4, 5} ∧ {k : ℕ | 3 ≤ k ∧ k * 90 < 360} = {3}

theorem c26_true : c26 := by
  constructor
  · ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> intro h <;> omega
  · ext k; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor <;> intro h <;> omega

/-- theon-of-smyrna-expositio-a01. "However many times we multiply the monad by itself, it remains a
monad: once one is one, and multiplying the monad to infinity it remains a monad." -/
def c27 : Prop := (1 : ℕ) * 1 = 1 ∧ ∀ n : ℕ, (1 : ℕ) ^ n = 1

theorem c27_true : c27 := ⟨rfl, fun n => one_pow n⟩

/-- theon-of-smyrna-expositio-a04. "The terms set out from the monad increase by an equal excess (each
exceeds the previous by a unit), but increasing they diminish the ratios to one another: 2:1 double,
3:2 sesquialter, 4:3 sesquitertian, 5:4 sesquiquartan, 6:5 sesquiquintan; the sesquiquintan is less
than the sesquiquartan, ..., the sesquialter than the double; and the same for the remaining numbers." -/
def c28 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n + 1) - n = 1 ∧ ((n : ℚ) + 1) / n = 1 + 1 / n ∧
    ((n : ℚ) + 2) / (n + 1) < ((n : ℚ) + 1) / n

theorem c28_true : c28 := by
  intro n hn
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  refine ⟨by omega, by field_simp, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) hn']
  nlinarith

/-- theon-of-smyrna-expositio-a05. "The even and the odd alternate with one another, taken one by one." -/
def c29 : Prop := ∀ n : ℕ, 1 ≤ n → (Even n ↔ ¬ Even (n + 1))

theorem c29_true : c29 := by
  intro n _
  rw [Nat.even_add_one, not_not]

/-- theon-of-smyrna-expositio-a06. "Prime and incomposite are those measured by no number but by the
unit alone, as 3, 5, 7, 11, 13, 17 ... Hence only the odd are prime and incomposite; the even are measured
by other numbers, as 4 by 2, 6 by 2 and 3, and the other evens by numbers greater than the unit, except
the dyad: to it alone it happened, as to some odd numbers, to be measured by the unit only." -/
def c30 : Prop :=
  (Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 13 ∧ Nat.Prime 17) ∧
  (∀ p : ℕ, Nat.Prime p → p = 2 ∨ Odd p) ∧
  (4 = 2 * 2 ∧ 6 = 2 * 3 ∧ 6 = 3 * 2) ∧
  (∀ n : ℕ, Even n → 2 < n → ∃ d, 1 < d ∧ d < n ∧ d ∣ n) ∧
  Nat.Prime 2

theorem c30_true : c30 := by
  refine ⟨by norm_num, fun p hp => hp.eq_two_or_odd', by norm_num, ?_, Nat.prime_two⟩
  intro n hn h2
  exact ⟨2, by omega, h2, even_iff_two_dvd.mp hn⟩

/-- theon-of-smyrna-expositio-a07. "Prime to one another are those measured by the unit as common
measure, even if measured by other numbers: 8 is measured by 2 and 4, 9 by 3, 10 by 2 and 5; and they
have the unit as common measure both toward one another and toward the absolute primes." Read as:
the only common measure of 8, 9, 10 together is the unit. -/
def c31 : Prop :=
  ((2 ∣ 8 ∧ 4 ∣ 8) ∧ 3 ∣ 9 ∧ (2 ∣ 10 ∧ 5 ∣ 10)) ∧
  (∀ d : ℕ, d ∣ 8 → d ∣ 9 → d ∣ 10 → d = 1) ∧
  (∀ d : ℕ, d ∣ 3 → d ∣ 8 → d ∣ 9 → d ∣ 10 → d = 1)

theorem c31_true : c31 := by
  have key : ∀ d : ℕ, d ∣ 8 → d ∣ 9 → d = 1 := fun d h8 h9 =>
    Nat.dvd_one.mp ((Nat.dvd_add_right h8).mp (by simpa using h9))
  exact ⟨by norm_num, fun d h8 h9 _ => key d h8 h9, fun d _ h8 h9 _ => key d h8 h9⟩

/-- theon-of-smyrna-expositio-a13. "Heteromecic are those having one side greater than the other by a
unit. The number exceeding an odd number by a unit is even; hence the heteromecic are only even." -/
def c32 : Prop :=
  (∀ n : ℕ, Odd n → Even (n + 1)) ∧ ∀ n : ℕ, 1 ≤ n → Even (n * (n + 1))

theorem c32_true : c32 :=
  ⟨fun n hn => hn.add_one, fun n _ => Nat.even_mul_succ_self n⟩

/-- theon-of-smyrna-expositio-a17. "All squares take the heteromecic numbers between them in geometric
proportion and make them means (1, 2, 4; 4, 6, 9) ... but the heteromecic do not take the squares as
means in proportion: of the successive heteromecic 2 and 6 the square 4 lies between in order but in no
proportion (2, 4, 6: double, then sesquialter); again 6, 9, 12 (sesquialter, sesquitertian); and the
same holds for those that follow." -/
def c33 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n ^ 2 < n * (n + 1) ∧ n * (n + 1) < (n + 1) ^ 2 ∧
      n ^ 2 * (n + 1) ^ 2 = (n * (n + 1)) * (n * (n + 1))) ∧
    (n * (n + 1) < (n + 1) ^ 2 ∧ (n + 1) ^ 2 < (n + 1) * (n + 2) ∧
      n * (n + 1) * ((n + 1) * (n + 2)) ≠ (n + 1) ^ 2 * (n + 1) ^ 2)

theorem c33_true : c33 := by
  intro n hn
  refine ⟨⟨by nlinarith, by nlinarith, by ring⟩, ⟨by nlinarith, by nlinarith, ?_⟩⟩
  intro h
  nlinarith [h, sq_nonneg (n + 1)]

/-- theon-of-smyrna-expositio-a18. "Promecic is the number made by two unequal numbers, as 24 = 6 × 4.
Every heteromecic is promecic, but not conversely. 12 = 3 × 4 = 2 × 6 is heteromecic and promecic;
40 = 4 × 10 = 5 × 8 = 2 × 20 is only promecic." -/
def c34 : Prop :=
  (∀ n, Het n → Pro n) ∧ (∃ n, Pro n ∧ ¬ Het n) ∧ (24 = 6 * 4 ∧ Pro 24) ∧
  (12 = 3 * 4 ∧ 12 = 2 * 6 ∧ Het 12 ∧ Pro 12) ∧
  (40 = 4 * 10 ∧ 40 = 5 * 8 ∧ 40 = 2 * 20 ∧ Pro 40 ∧ ¬ Het 40)

theorem c34_true : c34 := by
  have h40 : ¬ Het 40 := by
    rintro ⟨a, _, h⟩
    have : a ≤ 6 := by nlinarith
    interval_cases a <;> omega
  have p40 : Pro 40 := ⟨4, 10, by norm_num, by norm_num, by norm_num⟩
  refine ⟨?_, ⟨40, p40, h40⟩, ⟨by norm_num, 4, 6, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, ⟨3, by norm_num, by norm_num⟩, ⟨2, 6, by norm_num, by norm_num,
      by norm_num⟩⟩, ⟨by norm_num, by norm_num, by norm_num, p40, h40⟩⟩
  rintro n ⟨a, ha, rfl⟩
  exact ⟨a, a + 1, ha, by omega, rfl⟩

/-- theon-of-smyrna-expositio-a20. "The squares are generated, as said before, from the successive odd
numbers from the monad added together; and it happens to them to be alternately even and odd, just as
every number is alternately even or odd: 1, 4, 9, 16, 25, 36, 49, 64, 81, 100." -/
def c35 : Prop :=
  (∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2) ∧
  (∀ n : ℕ, 1 ≤ n → (Even ((n + 1) ^ 2) ↔ ¬ Even (n ^ 2))) ∧
  [1, 4, 9, 16, 25, 36, 49, 64, 81, 100] = (List.range 10).map (fun i => (i + 1) ^ 2)

theorem c35_true : c35 := by
  refine ⟨odd_sum, fun n _ => ?_, by decide⟩
  simp [Nat.even_pow, Nat.even_add_one]

/-- theon-of-smyrna-expositio-a21. "The gnomons exceeding one another by 2, added from the monad, make
squares; likewise those exceeding by 3 make pentagons, by 4 hexagons; and always the excess of the
gnomons is two less than the number of angles of the polygon made." -/
def c36 : Prop :=
  (∀ n : ℕ, ∑ i ∈ Finset.range n, (1 + 2 * i) = n ^ 2) ∧
  ∀ k : ℕ, 3 ≤ k → ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 + (k - 2) * i) = poly k n

theorem c36_true : c36 := by
  refine ⟨fun n => by simpa [add_comm] using odd_sum n, ?_⟩
  intro k _ n
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_id]
  simp [poly]

/-- theon-of-smyrna-expositio-a22. "Of the multiples from the monad (double, triple and so on), those
skipping one are all squares, those skipping two all cubes, those skipping five cubes and squares at
once, having as cubes square sides and as squares cubic sides. In the doubles: 2; then 4, a square;
8, a cube; 16, a square; 32; 64, square and cube; 128; 256, a square; and so on to infinity; likewise in
the triple, the quintuple and the following multiples." -/
def c37 : Prop :=
  (∀ a : ℕ, 2 ≤ a → ∀ j : ℕ, 1 ≤ j →
    IsSquare (a ^ (2 * j)) ∧ (∃ m, a ^ (3 * j) = m ^ 3) ∧
    (∃ s, a ^ (6 * j) = (s ^ 2) ^ 3) ∧ (∃ c, a ^ (6 * j) = (c ^ 3) ^ 2)) ∧
  (2 ^ 2 = 4 ∧ 4 = 2 * 2 ∧ 2 ^ 3 = 8 ∧ 2 ^ 4 = 16 ∧ 16 = 4 * 4 ∧ 2 ^ 5 = 32 ∧ 2 ^ 6 = 64 ∧
    64 = 8 * 8 ∧ 64 = 4 ^ 3 ∧ 2 ^ 7 = 128 ∧ 2 ^ 8 = 256 ∧ 256 = 16 * 16)

theorem c37_true : c37 := by
  refine ⟨fun a _ j _ => ⟨⟨a ^ j, by rw [two_mul, pow_add]⟩, ⟨a ^ j, by rw [pow_mul']⟩,
    ⟨a ^ j, by rw [pow_mul']; ring⟩, ⟨a ^ j, by rw [pow_mul']; ring⟩⟩, by norm_num⟩

/-- theon-of-smyrna-expositio-a23. "Peculiar to the squares: either to have a third, or after removing a
unit to have a third; and again either to have a quarter, or after removing a unit to have a quarter;
and the one having a third after removing a unit has a quarter, as 4; the one having a quarter after
removing a unit has a third, as 9; or the same has both a third and a quarter, as 36; [or, having
neither of these, after removing a unit has a third]; or having neither a third nor a quarter, after
removing a unit has both, as 25." (The bracketed clause, deleted by Bullialdus, is kept from A.) -/
def c38 : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    ((3 ∣ n ^ 2 ∨ 3 ∣ n ^ 2 - 1) ∧ (4 ∣ n ^ 2 ∨ 4 ∣ n ^ 2 - 1)) ∧
    ((3 ∣ n ^ 2 - 1 ∧ 4 ∣ n ^ 2) ∨ (4 ∣ n ^ 2 - 1 ∧ 3 ∣ n ^ 2) ∨ (3 ∣ n ^ 2 ∧ 4 ∣ n ^ 2) ∨
      (¬ 3 ∣ n ^ 2 ∧ ¬ 4 ∣ n ^ 2 ∧ 3 ∣ n ^ 2 - 1) ∨
      (¬ 3 ∣ n ^ 2 ∧ ¬ 4 ∣ n ^ 2 ∧ 3 ∣ n ^ 2 - 1 ∧ 4 ∣ n ^ 2 - 1))) ∧
  ((3 ∣ 4 - 1 ∧ 4 ∣ 4) ∧ (4 ∣ 9 - 1 ∧ 3 ∣ 9) ∧ (3 ∣ 36 ∧ 4 ∣ 36) ∧
    (¬ 3 ∣ 25 ∧ ¬ 4 ∣ 25 ∧ 3 ∣ 25 - 1 ∧ 4 ∣ 25 - 1))

theorem c38_true : c38 := by
  refine ⟨?_, by decide⟩
  intro n _
  have h12 : n ^ 2 % 12 = 0 ∨ n ^ 2 % 12 = 1 ∨ n ^ 2 % 12 = 4 ∨ n ^ 2 % 12 = 9 := by
    have e : n ^ 2 % 12 = (n % 12) ^ 2 % 12 := Nat.pow_mod n 2 12
    have hr : n % 12 < 12 := Nat.mod_lt _ (by norm_num)
    rw [e]
    generalize n % 12 = r at hr
    interval_cases r <;> simp
  generalize n ^ 2 = s at h12 ⊢
  omega

/-- theon-of-smyrna-expositio-a24. "Similar among plane numbers are all squares to all, and of the
heteromecic those whose sides are proportional: 6 has sides length 3, breadth 2; 24 has length 6,
breadth 4; and as length to length, so breadth to breadth: for as 6 to 3, so 2 to 4 [MS A; the apograph
corrects to 4 to 2]. So 6 and 24 are similar plane numbers. Among solids all cubes are similar to all,
and of the others those with proportional sides." -/
def c39 : Prop :=
  (∀ a c : ℕ, 0 < a → 0 < c → SimPlane (a * a) (c * c)) ∧
  (6 = 3 * 2 ∧ 24 = 6 * 4 ∧ (6 : ℚ) / 3 = 2 / 4 ∧ SimPlane 6 24) ∧
  (∀ a c : ℕ, 0 < a → 0 < c → SimSolid (a * a * a) (c * c * c))

theorem c39_false : ¬ c39 := by
  rintro ⟨_, ⟨_, _, h, _⟩, _⟩
  norm_num at h

/-- theon-of-smyrna-expositio-a25. "Each triangle has as many units in its sides as the gnomon last taken
on, and the whole triangle as many units as the gnomons put together: 1 and 2 make 3, with sides of
two; 3 takes 3 and makes 6, with sides of three; 6 takes 4 and makes 10, with sides of four; 10 takes 5
and makes a triangle with sides of five, from five gnomons." -/
def c40 : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    (fig n).card = ∑ k ∈ Finset.range n, (k + 1) ∧
    ((fig n).filter (fun p => p.1 = n - 1)).card = n ∧
    ((fig n).filter (fun p => p.2 = 0)).card = n) ∧
  ((fig 2).card = 1 + 2 ∧ (fig 3).card = 3 + 3 ∧ (fig 4).card = 6 + 4 ∧ (fig 5).card = 10 + 5)

theorem c40_true : c40 := by
  refine ⟨fun n hn => ⟨card_fig n, by rw [row_card n (n - 1) (by omega)]; omega, col_card n⟩, ?_⟩
  simp only [card_fig, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- theon-of-smyrna-expositio-a32. "And as the addition continues in the same way, the square on the
diameter will be alternately a unit less and a unit more than double the square on the side; and such
sides and diameters are rational. The diameters are alternately, one by one, in power a unit greater
and a unit less than double the sides, evenly; so all the diameters together will be double in power
of all the sides, the alternate more and less by the same unit making equality, so that in all neither
falling short of nor exceeding the double: what the previous diameter lacks in power the next exceeds." -/
def c41 : Prop :=
  (∀ n : ℕ, (sd n).2 ^ 2 = 2 * (sd n).1 ^ 2 + (-1) ^ (n + 1)) ∧
  (∀ n : ℕ, (sd n).2 ^ 2 + (sd (n + 1)).2 ^ 2 = 2 * ((sd n).1 ^ 2 + (sd (n + 1)).1 ^ 2)) ∧
  (∀ m : ℕ, ∑ i ∈ Finset.range (2 * m), (sd i).2 ^ 2 = 2 * ∑ i ∈ Finset.range (2 * m), (sd i).1 ^ 2)

theorem c41_true : c41 := by
  refine ⟨fun n => by linear_combination sd_key n, sd_pair, ?_⟩
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ (fun i => (sd i).1 ^ 2), Finset.sum_range_succ (fun i => (sd i).1 ^ 2)]
    linear_combination ih + sd_pair (2 * m)

/-- theon-of-smyrna-expositio-a33. "If we set out the doubles from the monad and add them until a prime
and incomposite number arises, and multiply the sum by the last of the numbers added, the product will
be perfect" (perfect: equal to its own parts). -/
def c42 : Prop :=
  ∀ k : ℕ, Nat.Prime (∑ i ∈ Finset.range (k + 1), 2 ^ i) →
    Nat.Perfect ((∑ i ∈ Finset.range (k + 1), 2 ^ i) * 2 ^ k)

theorem c42_true : c42 := by
  intro k hp
  set p := ∑ i ∈ Finset.range (k + 1), 2 ^ i with hpdef
  have hg : p + 1 = 2 ^ (k + 1) := geom2 (k + 1)
  have hodd : Odd p := hp.odd_of_ne_two (by
    intro h
    have : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    omega)
  have hcop : Nat.Coprime (2 ^ k) p := (Nat.coprime_two_left.mpr hodd).pow_left k
  have hpos : 0 < p * 2 ^ k := Nat.mul_pos hp.pos (by positivity)
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← ArithmeticFunction.sigma_one_apply,
    mul_comm p, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, ← hpdef,
    ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hp]
  rw [hg]
  ring

/-- theon-of-smyrna-expositio-a42. "The tone is the difference of the first consonances: the fifth
exceeds the fourth by a tone. The semitone is not so called as half a tone, as Aristoxenus thinks, but
as a melodic interval less than the tone." (fourth 4:3, fifth 3:2, tone 9:8; Theon's semitone is the
leimma 256:243, the excess of the fourth over two tones.) The semitone is less than the tone and is not
its half: two of them do not make a tone. -/
def c44 : Prop :=
  ((3 : ℚ) / 2) / (4 / 3) = 9 / 8 ∧ (1 : ℚ) < 256 / 243 ∧ (256 : ℚ) / 243 < 9 / 8 ∧
    (256 : ℚ) / 243 * (256 / 243) ≠ 9 / 8

theorem c44_true : c44 := by unfold c44; norm_num

/-- theon-of-smyrna-expositio-a40. "Of the notes tuned in order, first the fourth in order sound the
consonance called the fourth, then the fifth the fifth, and after these those embracing both consonances,
being eighth from one another, the octave; so named because in the eight-string lyre the first and lowest
note, hypate, was found to hold the same consonance with the last and highest, nete." Read on the
eight-string lyre S T T T S T T (leimma 256:243, tone 9:8) from hypate: the fourth note sounds 4:3, the
fifth 3:2, the eighth (nete) 2:1, and the octave is fourth and fifth together. -/
def c43 : Prop :=
  ([256 / 243, 9 / 8, 9 / 8] : List ℚ).prod = 4 / 3 ∧
  ([256 / 243, 9 / 8, 9 / 8, 9 / 8] : List ℚ).prod = 3 / 2 ∧
  ([256 / 243, 9 / 8, 9 / 8, 9 / 8, 256 / 243, 9 / 8, 9 / 8] : List ℚ).prod = 2 ∧
  (4 / 3 : ℚ) * (3 / 2) = 2

theorem c43_true : c43 := by unfold c43; norm_num

/-- theon-of-smyrna-expositio-b10. "Plato extends the diatonic genus and the size of the system to four
octaves, a fifth and a tone" (his system runs from 1 to 27): four octaves, a fifth and a tone make 27:1. -/
def c47 : Prop := (2 : ℚ) ^ 4 * (3 / 2) * (9 / 8) = 27

theorem c47_true : c47 := by unfold c47; norm_num

/-- theon-of-smyrna-expositio-b01. "The tone, considered in sesquioctave ratio, is shown not to be
divisible at all into two equal parts, just as no other superparticular interval; for 9 cannot be
divided into equals." -/
def c45 : Prop :=
  (¬ ∃ q : ℚ, q * q = 9 / 8) ∧ (∀ n : ℕ, 1 ≤ n → ¬ ∃ q : ℚ, q * q = ((n : ℚ) + 1) / n) ∧ ¬ 2 ∣ 9

theorem c45_true : c45 := by
  refine ⟨?_, no_half_superparticular, by norm_num⟩
  rintro ⟨q, hq⟩
  exact no_half_superparticular 8 (by norm_num) ⟨q, by rw [hq]; norm_num⟩

/-- theon-of-smyrna-expositio-b05. "The tetraktys contains all the consonances: it is made of 1, 2, 3, 4,
and in these numbers are the fourth, the fifth and the octave, and the sesquitertian, sesquialter,
double, triple and quadruple ratios." -/
def c46 : Prop :=
  ∀ r ∈ ({4 / 3, 3 / 2, 2, 3, 4} : Set ℚ),
    ∃ a b : ℕ, a ∈ ({1, 2, 3, 4} : Finset ℕ) ∧ b ∈ ({1, 2, 3, 4} : Finset ℕ) ∧ r = (a : ℚ) / b

theorem c46_true : c46 := by
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨4, 3, by decide, by decide, by norm_num⟩
  · exact ⟨3, 2, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1, by decide, by decide, by norm_num⟩

/-- theon-of-smyrna-expositio-b12. "The most principal of all, he says, is the fourth, for from it the
others are found. The fifth differs from the fourth by a tone; they define the tone as the interval from
the fifth to the fourth. The octave is found from the fourth and the fifth: it is composed of them." -/
def c48 : Prop := ((3 : ℚ) / 2) / (4 / 3) = 9 / 8 ∧ ((4 : ℚ) / 3) * (3 / 2) = 2

theorem c48_true : c48 := by unfold c48; norm_num

/-- theon-of-smyrna-expositio-b13. "All agree that the fourth is more than two tones and less than three;
Aristoxenus says it is composed of two and a half tones, Plato of two tones and the so-called leimma,
in the ratio of 256 to 243; the difference is 13." -/
def c49 : Prop :=
  ((9 : ℚ) / 8) ^ 2 < 4 / 3 ∧ (4 : ℚ) / 3 < (9 / 8) ^ 3 ∧ ((9 : ℚ) / 8) ^ 2 * (256 / 243) = 4 / 3 ∧
    256 - 243 = 13

theorem c49_true : c49 := by unfold c49; norm_num

/-- theon-of-smyrna-expositio-b17. "That this interval of 256 to 243, that is the 13, is less than a
semitone is clear: the tone being sesquioctave, the semitone will be doubled sesquioctave, that is
sesquisixteenth (17:16). And 13 is to 243 in a ratio greater than an eighteenth, which is a smaller
part than a sixteenth." -/
def c50 : Prop :=
  (256 : ℚ) / 243 < 17 / 16 ∧ 18 * 13 < 243 ∧ (1 : ℚ) / 18 < 1 / 16 ∧ ((256 : ℚ) / 243) ^ 2 < 9 / 8

theorem c50_true : c50 := by unfold c50; norm_num

end OldestOpen.Listed.r3u41
