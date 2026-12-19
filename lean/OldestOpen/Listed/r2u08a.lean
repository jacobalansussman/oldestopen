import Mathlib

/-!
Euclid, Elements VIII.20 - IX.16 (claims c01-c25 of unit r2u08, half a).

Conventions (rule R2): "numbers" are positive natural numbers.
* A square number is `k * k`, a cube number is `k * k * k`.
* The ratio `a : b` equals `c : d` when `a * d = b * c`.
* Plane number with sides `a, b` is `a * b`; solid number with sides `a, b, c` is `a * b * c`
  (Elements VII defs. 16-17). Similar plane / solid numbers have their sides proportional
  (VII def. 21): `a : b = c : d`, resp. `a : b = d : e` and `b : c = e : f`.
* "Numbers in continued proportion from the unit" (IX.8 - IX.13): a sequence `s 0 = 1, s 1, ..., s N`
  of positive numbers with `s i : s (i+1) = s (i+1) : s (i+2)`. The unit is `s 0`, so the
  "third from the unit" is `s 2`, the "term after the unit" is `s 1`, the last term is `s N`.
* Composite number (VII def. 13): greater than one and not prime.
* IX.16: Euclid's proof uses that the first number is not the unit (VII def. 2: a number is a
  multitude of units); with the unit the claim fails (1 : b = b : b*b), so by rule R8 both
  numbers are taken to be greater than one.
-/

namespace OldestOpen.Listed.r2u08

/-- Similar plane numbers: `m = a * b`, `n = c * d` with `a : b = c : d`. -/
def HalfA.PlaneSimilar (m n : ℕ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ m = a * b ∧ n = c * d ∧ a * d = b * c

/-- Similar solid numbers: `m = a * b * c`, `n = d * e * f`, `a : b = d : e`, `b : c = e : f`. -/
def HalfA.SolidSimilar (m n : ℕ) : Prop :=
  ∃ a b c d e f : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    m = a * b * c ∧ n = d * e * f ∧ a * e = b * d ∧ b * f = c * e

/-- A cube number. -/
def HalfA.IsCube (n : ℕ) : Prop := ∃ k : ℕ, n = k * k * k

/-- A solid number: the product of three numbers. -/
def HalfA.IsSolid (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = x * y * z

/-- `s 0 = 1, s 1, ..., s N` are numbers in continued proportion beginning from the unit. -/
def HalfA.FromUnit (N : ℕ) (s : ℕ → ℕ) : Prop :=
  s 0 = 1 ∧ (∀ i, i ≤ N → 0 < s i) ∧
    ∀ i, i + 2 ≤ N → s i * s (i + 2) = s (i + 1) * s (i + 1)

open HalfA

/-- euclid-elements-viii-20. "If one mean proportional number falls between two numbers,
the numbers will be similar plane numbers." -/
def c01 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a * b = c * c → PlaneSimilar a b

/-- euclid-elements-viii-21. "If two mean proportional numbers fall between two numbers,
the numbers are similar solid numbers." -/
def c02 : Prop :=
  ∀ a x y b : ℕ, 0 < a → 0 < x → 0 < y → 0 < b → a * y = x * x → x * b = y * y →
    SolidSimilar a b

/-- euclid-elements-viii-22. "If three numbers are in continued proportion, and the first
is square, the third will also be square." -/
def c03 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a * c = b * b → IsSquare a → IsSquare c

/-- euclid-elements-viii-23. "If four numbers are in continued proportion, and the first
is a cube, the fourth will also be a cube." -/
def c04 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → a * c = b * b → b * d = c * c →
    IsCube a → IsCube d

/-- euclid-elements-viii-24. "If two numbers have to one another the ratio which a square
number has to a square number, and the first is square, the second will also be square." -/
def c05 : Prop :=
  ∀ a b u v : ℕ, 0 < a → 0 < b → 0 < u → 0 < v → a * (v * v) = b * (u * u) →
    IsSquare a → IsSquare b

/-- euclid-elements-viii-25. "If two numbers have to one another the ratio which a cube
number has to a cube number, and the first is a cube, the second will also be a cube." -/
def c06 : Prop :=
  ∀ a b u v : ℕ, 0 < a → 0 < b → 0 < u → 0 < v → a * (v * v * v) = b * (u * u * u) →
    IsCube a → IsCube b

/-- euclid-elements-viii-26. "Similar plane numbers have to one another the ratio which a
square number has to a square number." -/
def c07 : Prop :=
  ∀ m n : ℕ, PlaneSimilar m n → ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ m * (v * v) = n * (u * u)

/-- euclid-elements-viii-27. "Similar solid numbers have to one another the ratio which a
cube number has to a cube number." -/
def c08 : Prop :=
  ∀ m n : ℕ, SolidSimilar m n →
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ m * (v * v * v) = n * (u * u * u)

/-- euclid-elements-ix-1. "If two similar plane numbers by multiplying one another make
some number, the product will be square." -/
def c09 : Prop := ∀ m n : ℕ, PlaneSimilar m n → IsSquare (m * n)

/-- euclid-elements-ix-2. "If two numbers by multiplying one another make a square number,
they are similar plane numbers." -/
def c10 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → IsSquare (a * b) → PlaneSimilar a b

/-- euclid-elements-ix-3. "If a cube number by multiplying itself makes some number, the
product will be a cube." -/
def c11 : Prop := ∀ a : ℕ, 0 < a → IsCube a → IsCube (a * a)

/-- euclid-elements-ix-4. "If a cube number by multiplying a cube number makes some number,
the product will be a cube." -/
def c12 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → IsCube a → IsCube b → IsCube (a * b)

/-- euclid-elements-ix-5. "If a cube number by multiplying any number makes a cube, the
multiplied number will also be a cube." -/
def c13 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → IsCube a → IsCube (a * b) → IsCube b

/-- euclid-elements-ix-6. "If a number by multiplying itself makes a cube, it will itself
also be a cube." -/
def c14 : Prop := ∀ a : ℕ, 0 < a → IsCube (a * a) → IsCube a

/-- euclid-elements-ix-7. "If a composite number by multiplying any number makes some
number, the product will be solid." -/
def c15 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → (1 < a ∧ ¬ a.Prime) → IsSolid (a * b)

/-- euclid-elements-ix-8. "If as many numbers as we please beginning from a unit are in
continued proportion, the third from the unit will be square, as will also those which
successively leave out one; the fourth will be a cube, as will also all those which leave
out two; and the seventh will be at once a cube and a square, as will also those which leave
out five." -/
def c16 : Prop :=
  ∀ (N : ℕ) (s : ℕ → ℕ), FromUnit N s → ∀ i, 0 < i → i ≤ N →
    (2 ∣ i → IsSquare (s i)) ∧ (3 ∣ i → IsCube (s i)) ∧
      (6 ∣ i → IsSquare (s i) ∧ IsCube (s i))

/-- euclid-elements-ix-9. "If as many numbers as we please beginning from a unit are in
continued proportion, and the number after the unit is square, all the rest will also be
square; and if the number after the unit is a cube, all the rest will also be cubes." -/
def c17 : Prop :=
  ∀ (N : ℕ) (s : ℕ → ℕ), FromUnit N s →
    (IsSquare (s 1) → ∀ i, 2 ≤ i → i ≤ N → IsSquare (s i)) ∧
    (IsCube (s 1) → ∀ i, 2 ≤ i → i ≤ N → IsCube (s i))

/-- euclid-elements-ix-10. "If as many numbers as we please beginning from a unit are in
continued proportion, and the number after the unit is not square, neither will any other be
square except the third from the unit and all those which leave out one; and if the number
after the unit is not a cube, neither will any other be a cube except the fourth from the unit
and all those which leave out two." -/
def c18 : Prop :=
  ∀ (N : ℕ) (s : ℕ → ℕ), FromUnit N s →
    (¬ IsSquare (s 1) → ∀ i, 1 ≤ i → i ≤ N → IsSquare (s i) → 2 ∣ i) ∧
    (¬ IsCube (s 1) → ∀ i, 1 ≤ i → i ≤ N → IsCube (s i) → 3 ∣ i)

/-- euclid-elements-ix-11. "If as many numbers as we please beginning from a unit are in
continued proportion, the less measures the greater according to some one of the numbers
which have place among the proportional numbers." -/
def c19 : Prop :=
  ∀ (N : ℕ) (s : ℕ → ℕ), FromUnit N s → ∀ i j, i ≤ N → j ≤ N → s i < s j →
    ∃ k, 1 ≤ k ∧ k ≤ N ∧ s j = s i * s k

/-- euclid-elements-ix-11-por. "And it is manifest that, whatever place the measuring number
has, reckoned from the unit, the same place also has the number according to which it
measures, reckoned from the number measured in the direction of the number before it." -/
def c20 : Prop :=
  ∀ (N : ℕ) (s : ℕ → ℕ), FromUnit N s → ∀ i j q, i ≤ N → j ≤ N → s i < s j →
    s i * q = s j → q = s (j - i)

/-- euclid-elements-ix-12. "If as many numbers as we please beginning from a unit are in
continued proportion, by however many prime numbers the last is measured, the next to the
unit will also be measured by the same." -/
def c21 : Prop :=
  ∀ (N : ℕ) (s : ℕ → ℕ), FromUnit N s → ∀ p : ℕ, p.Prime → p ∣ s N → p ∣ s 1

/-- euclid-elements-ix-13. "If as many numbers as we please beginning from a unit are in
continued proportion, and the number after the unit is prime, the greatest will not be
measured by any except those which have a place among the proportional numbers." -/
def c22 : Prop :=
  ∀ (N : ℕ) (s : ℕ → ℕ), FromUnit N s → (s 1).Prime → ∀ d, d ∣ s N → ∃ k, k ≤ N ∧ d = s k

/-- euclid-elements-ix-14. "If a number be the least that is measured by prime numbers, it
will not be measured by any other prime number except those originally measuring it." -/
def c23 : Prop :=
  ∀ (S : Finset ℕ) (n : ℕ), (∀ p ∈ S, p.Prime) →
    IsLeast {m : ℕ | 0 < m ∧ ∀ p ∈ S, p ∣ m} n → ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S

/-- euclid-elements-ix-15. "If three numbers in continued proportion be the least of those
which have the same ratio with them, any two whatever added together will be prime to the
remaining number." -/
def c24 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a * c = b * b →
    (∀ a' b' c' : ℕ, 0 < a' → 0 < b' → 0 < c' → a * b' = b * a' → b * c' = c * b' →
      a ≤ a' ∧ b ≤ b' ∧ c ≤ c') →
    Nat.Coprime (a + b) c ∧ Nat.Coprime (a + c) b ∧ Nat.Coprime (b + c) a

/-- euclid-elements-ix-16. "If two numbers be prime to one another, the second will not be
to any other number as the first is to the second." (Numbers other than the unit; see the
header.) -/
def c25 : Prop :=
  ∀ a b : ℕ, 1 < a → 1 < b → Nat.Coprime a b → ¬ ∃ c : ℕ, 0 < c ∧ a * c = b * b

/-! ### Helper lemmas -/

private lemma ratio_pow {a b p q n : ℕ} (hpq : Nat.Coprime p q) (hq : 0 < q)
    (h : a * p ^ n = b * q ^ n) : ∃ t, a = t * q ^ n ∧ b = t * p ^ n := by
  have h1 : q ^ n ∣ a * p ^ n := ⟨b, by rw [h, mul_comm]⟩
  have h2 : q ^ n ∣ a := (Nat.Coprime.pow n n hpq.symm).dvd_of_dvd_mul_right h1
  obtain ⟨t, rfl⟩ := h2
  refine ⟨t, by ring, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hq n)
  calc q ^ n * b = b * q ^ n := by ring
    _ = q ^ n * t * p ^ n := h.symm
    _ = q ^ n * (t * p ^ n) := by ring

private lemma split (k : ℕ) {a b x : ℕ} (ha : 0 < a) (hx : 0 < x)
    (h : a ^ k * b = x ^ (k + 1)) :
    ∃ t p q, 0 < t ∧ 0 < p ∧ 0 < q ∧ a = t * q ^ (k + 1) ∧ b = t * p ^ (k + 1) := by
  obtain ⟨g, q, p, hg, hcop, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left x ha)
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at ha; exact lt_irrefl _ ha)
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hx; exact lt_irrefl _ hx)
  have h2 : q ^ k * b = p ^ (k + 1) * g := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg k)
    calc g ^ k * (q ^ k * b) = (q * g) ^ k * b := by ring
      _ = (p * g) ^ (k + 1) := h
      _ = g ^ k * (p ^ (k + 1) * g) := by ring
  have h3 : (q * g) * p ^ (k + 1) = b * q ^ (k + 1) := by
    calc (q * g) * p ^ (k + 1) = q * (p ^ (k + 1) * g) := by ring
      _ = q * (q ^ k * b) := by rw [h2]
      _ = b * q ^ (k + 1) := by ring
  obtain ⟨t, ht1, ht2⟩ := ratio_pow hcop.symm hq h3
  have htp : 0 < t := Nat.pos_of_ne_zero (by
    rintro rfl; rw [zero_mul] at ht1; exact (Nat.mul_pos hq hg).ne' ht1)
  exact ⟨t, p, q, htp, hp, hq, ht1, ht2⟩

private lemma root_div {n m d y : ℕ} (hn : n ≠ 0) (hm : 0 < m) (h : m ^ n * d = y ^ n) :
    ∃ j, d = j ^ n := by
  have hdvd : m ^ n ∣ y ^ n := ⟨d, h.symm⟩
  obtain ⟨j, rfl⟩ := (Nat.pow_dvd_pow_iff hn).1 hdvd
  refine ⟨j, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hm n)
  rw [h, mul_pow]

private lemma plane_of_sq {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a * b = r * r) :
    PlaneSimilar a b := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by
    rintro rfl; rw [mul_zero] at h; exact (Nat.mul_pos ha hb).ne' h)
  obtain ⟨t, p, q, ht, hp, hq, rfl, rfl⟩ := split 1 ha hr (by rw [pow_one, h]; ring)
  exact ⟨q, t * q, p, t * p, hq, Nat.mul_pos ht hq, hp, Nat.mul_pos ht hp,
    by ring, by ring, by ring⟩

private lemma cube_of_sq_cube {a j : ℕ} (ha : 0 < a) (h : a * a = j * j * j) :
    ∃ i, a = i * i * i := by
  have hj : 0 < j := Nat.pos_of_ne_zero (by
    rintro rfl
    have h0 : a * a = 0 := by rw [h]
    exact (Nat.mul_pos ha ha).ne' h0)
  obtain ⟨i, hi⟩ := root_div (n := 3) (by norm_num) hj (d := a) (y := a)
    (by calc j ^ 3 * a = (j * j * j) * a := by ring
          _ = a * a * a := by rw [← h]
          _ = a ^ 3 := by ring)
  exact ⟨i, by rw [hi]; ring⟩

private lemma seq_pow {N : ℕ} {s : ℕ → ℕ} (hs : FromUnit N s) :
    ∀ i, i ≤ N → s i = s 1 ^ i := by
  obtain ⟨h0, hpos, hrec⟩ := hs
  have key : ∀ i, i + 1 ≤ N → s i = s 1 ^ i ∧ s (i + 1) = s 1 ^ (i + 1) := by
    intro i
    induction i with
    | zero => intro _; simp [h0]
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨h2, ?_⟩
      have hr := hrec n (by omega)
      have hp : 0 < s 1 ^ n := by rw [← h1]; exact hpos n (by omega)
      rw [h1, h2] at hr
      apply Nat.eq_of_mul_eq_mul_left hp
      show s 1 ^ n * s (n + 2) = s 1 ^ n * s 1 ^ (n + 2)
      rw [hr]; ring
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp [h0]
  · have := (key (i - 1) (by omega)).2
    rwa [Nat.sub_add_cancel hi0] at this

private lemma seq_measure {N : ℕ} {s : ℕ → ℕ} (hs : FromUnit N s) {i j : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) (hlt : s i < s j) : i < j ∧ s j = s i * s (j - i) := by
  have ei := seq_pow hs i hi
  have ej := seq_pow hs j hj
  have hij : i < j := by
    by_contra h
    replace h := not_lt.1 h
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have : j = 0 := by omega
      subst this; exact lt_irrefl _ hlt
    · have ha : 0 < s 1 := hs.2.1 1 (by omega)
      rw [ei, ej] at hlt
      exact absurd hlt (not_lt.2 (Nat.pow_le_pow_right ha h))
  refine ⟨hij, ?_⟩
  rw [ej, ei, seq_pow hs (j - i) (by omega), ← pow_add, Nat.add_sub_cancel' hij.le]

private lemma no_common {x y p : ℕ} (hxy : Nat.Coprime x y) (hp : p.Prime)
    (h1 : p ∣ x) (h2 : p ∣ y) : False := by
  have := Nat.dvd_gcd h1 h2
  rw [hxy.gcd_eq_one] at this
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

/-! ### Resolutions -/

theorem c01_true : c01 := fun _ _ _ ha hb _ h => plane_of_sq ha hb h

theorem c02_true : c02 := by
  intro a x y b ha hx hy hb h1 h2
  have h3 : a ^ 2 * b = x ^ (2 + 1) := by
    apply Nat.eq_of_mul_eq_mul_left hx
    calc x * (a ^ 2 * b) = a * a * (x * b) := by ring
      _ = a * a * (y * y) := by rw [h2]
      _ = (a * y) * (a * y) := by ring
      _ = (x * x) * (x * x) := by rw [h1]
      _ = x * x ^ (2 + 1) := by ring
  obtain ⟨t, p, q, ht, hp, hq, rfl, rfl⟩ := split 2 ha hx h3
  exact ⟨q, q, t * q, p, p, t * p, hq, hq, Nat.mul_pos ht hq, hp, hp, Nat.mul_pos ht hp,
    by ring, by ring, by ring, by ring⟩

theorem c03_true : c03 := by
  rintro a b c ha hb hc h ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  obtain ⟨j, hj⟩ := root_div (n := 2) (by norm_num) hk (d := c) (y := b)
    (by calc k ^ 2 * c = k * k * c := by ring
          _ = b * b := h
          _ = b ^ 2 := by ring)
  exact ⟨j, by rw [hj]; ring⟩

theorem c04_true : c04 := by
  rintro a b c d ha hb hc hd h1 h2 ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have h3 : k * k * k * (k * k * k) * d = b * b * b := by
    apply Nat.eq_of_mul_eq_mul_left hb
    calc b * (k * k * k * (k * k * k) * d) = (k * k * k) * (k * k * k) * (b * d) := by ring
      _ = (k * k * k) * (k * k * k) * (c * c) := by rw [h2]
      _ = (k * k * k * c) * (k * k * k * c) := by ring
      _ = (b * b) * (b * b) := by rw [h1]
      _ = b * (b * b * b) := by ring
  obtain ⟨j, hj⟩ := root_div (n := 3) (by norm_num) (Nat.mul_pos hk hk) (d := d) (y := b)
    (by calc (k * k) ^ 3 * d = k * k * k * (k * k * k) * d := by ring
          _ = b * b * b := h3
          _ = b ^ 3 := by ring)
  exact ⟨j, by rw [hj]; ring⟩

theorem c05_true : c05 := by
  rintro a b u v ha hb hu hv h ⟨k, rfl⟩
  obtain ⟨j, hj⟩ := root_div (n := 2) (by norm_num) hu (d := b) (y := k * v)
    (by calc u ^ 2 * b = b * (u * u) := by ring
          _ = k * k * (v * v) := h.symm
          _ = (k * v) ^ 2 := by ring)
  exact ⟨j, by rw [hj]; ring⟩

theorem c06_true : c06 := by
  rintro a b u v ha hb hu hv h ⟨k, rfl⟩
  obtain ⟨j, hj⟩ := root_div (n := 3) (by norm_num) hu (d := b) (y := k * v)
    (by calc u ^ 3 * b = b * (u * u * u) := by ring
          _ = k * k * k * (v * v * v) := h.symm
          _ = (k * v) ^ 3 := by ring)
  exact ⟨j, by rw [hj]; ring⟩

theorem c07_true : c07 := by
  rintro m n ⟨a, b, c, d, ha, hb, hc, hd, rfl, rfl, h⟩
  refine ⟨b, d, hb, hd, ?_⟩
  calc a * b * (d * d) = b * d * (a * d) := by ring
    _ = b * d * (b * c) := by rw [h]
    _ = c * d * (b * b) := by ring

theorem c08_true : c08 := by
  rintro m n ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, rfl, rfl, h1, h2⟩
  have h3 : a * f = c * d := by
    apply Nat.eq_of_mul_eq_mul_left hb
    calc b * (a * f) = a * (b * f) := by ring
      _ = a * (c * e) := by rw [h2]
      _ = c * (a * e) := by ring
      _ = c * (b * d) := by rw [h1]
      _ = b * (c * d) := by ring
  refine ⟨a, d, ha, hd, ?_⟩
  symm
  calc d * e * f * (a * a * a) = d * (a * e) * (a * f) * a := by ring
    _ = d * (b * d) * (c * d) * a := by rw [h1, h3]
    _ = a * b * c * (d * d * d) := by ring

theorem c09_true : c09 := by
  rintro m n ⟨a, b, c, d, ha, hb, hc, hd, rfl, rfl, h⟩
  refine ⟨a * d, ?_⟩
  calc a * b * (c * d) = (a * d) * (b * c) := by ring
    _ = (a * d) * (a * d) := by rw [h]

theorem c10_true : c10 := by
  rintro a b ha hb ⟨r, hr⟩
  exact plane_of_sq ha hb hr

theorem c11_true : c11 := by
  rintro a _ ⟨k, rfl⟩
  exact ⟨k * k, by ring⟩

theorem c12_true : c12 := by
  rintro a b _ _ ⟨k, rfl⟩ ⟨j, rfl⟩
  exact ⟨k * j, by ring⟩

private lemma cube_cancel {a b : ℕ} (ha : 0 < a) (h1 : IsCube a) (h2 : IsCube (a * b)) :
    IsCube b := by
  obtain ⟨k, rfl⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  obtain ⟨i, hi⟩ := root_div (n := 3) (by norm_num) hk (d := b) (y := j)
    (by calc k ^ 3 * b = k * k * k * b := by ring
          _ = j * j * j := hj
          _ = j ^ 3 := by ring)
  exact ⟨i, by rw [hi]; ring⟩

theorem c13_true : c13 := fun _ _ ha _ h1 h2 => cube_cancel ha h1 h2

theorem c14_true : c14 := by
  rintro a ha ⟨j, hj⟩
  exact cube_of_sq_cube ha hj

theorem c15_true : c15 := by
  intro a b ha hb _
  exact ⟨1, 1, a * b, one_pos, one_pos, Nat.mul_pos ha hb, by ring⟩

theorem c16_true : c16 := by
  intro N s hs i _ hiN
  have e := seq_pow hs i hiN
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, rfl⟩
    exact ⟨s 1 ^ k, by rw [e, two_mul, pow_add]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨s 1 ^ k, by rw [e, show 3 * k = k + k + k by ring, pow_add, pow_add]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨s 1 ^ (3 * k), by rw [e, show 6 * k = 3 * k + 3 * k by ring, pow_add]⟩,
      ⟨s 1 ^ (2 * k), by rw [e, show 6 * k = 2 * k + 2 * k + 2 * k by ring, pow_add, pow_add]⟩⟩

theorem c17_true : c17 := by
  intro N s hs
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩ i _ hiN
    exact ⟨r ^ i, by rw [seq_pow hs i hiN, hr, mul_pow]⟩
  · rintro ⟨r, hr⟩ i _ hiN
    exact ⟨r ^ i, by rw [seq_pow hs i hiN, hr, mul_pow, mul_pow]⟩

theorem c18_true : c18 := by
  intro N s hs
  constructor
  · intro hns i hi1 hiN hsq
    rw [seq_pow hs i hiN] at hsq
    have ha : 0 < s 1 := hs.2.1 1 (by omega)
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' i
    · exact ⟨k, hk⟩
    · exfalso
      apply hns
      obtain ⟨m, hm⟩ := hsq
      obtain ⟨j, hj⟩ := root_div (n := 2) (by norm_num) (pow_pos ha k) (d := s 1) (y := m)
        (by calc (s 1 ^ k) ^ 2 * s 1 = s 1 ^ (2 * k + 1) := by ring
              _ = s 1 ^ i := by rw [hk]
              _ = m * m := hm
              _ = m ^ 2 := by ring)
      exact ⟨j, by rw [hj]; ring⟩
  · intro hnc i hi1 hiN hcube
    rw [seq_pow hs i hiN] at hcube
    have ha : 0 < s 1 := hs.2.1 1 (by omega)
    obtain ⟨m, hm⟩ := hcube
    rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h
    · exact Nat.dvd_of_mod_eq_zero h
    · exfalso
      apply hnc
      obtain ⟨j, hj⟩ := root_div (n := 3) (by norm_num) (pow_pos ha (i / 3)) (d := s 1) (y := m)
        (by calc (s 1 ^ (i / 3)) ^ 3 * s 1 = s 1 ^ (3 * (i / 3) + 1) := by ring
              _ = s 1 ^ i := by rw [show 3 * (i / 3) + 1 = i by omega]
              _ = m * m * m := hm
              _ = m ^ 3 := by ring)
      exact ⟨j, by rw [hj]; ring⟩
    · exfalso
      apply hnc
      obtain ⟨j, hj⟩ := root_div (n := 3) (by norm_num) (pow_pos ha (i / 3))
        (d := s 1 ^ 2) (y := m)
        (by calc (s 1 ^ (i / 3)) ^ 3 * s 1 ^ 2 = s 1 ^ (3 * (i / 3) + 2) := by ring
              _ = s 1 ^ i := by rw [show 3 * (i / 3) + 2 = i by omega]
              _ = m * m * m := hm
              _ = m ^ 3 := by ring)
      exact cube_of_sq_cube ha (by calc s 1 * s 1 = s 1 ^ 2 := by ring
        _ = j ^ 3 := hj
        _ = j * j * j := by ring)

theorem c19_true : c19 := by
  intro N s hs i j hi hj hlt
  obtain ⟨hij, h⟩ := seq_measure hs hi hj hlt
  exact ⟨j - i, by omega, by omega, h⟩

theorem c20_true : c20 := by
  intro N s hs i j q hi hj hlt hq
  obtain ⟨_, h⟩ := seq_measure hs hi hj hlt
  apply Nat.eq_of_mul_eq_mul_left (hs.2.1 i hi)
  rw [hq, h]

theorem c21_true : c21 := by
  intro N s hs p hp hdvd
  rw [seq_pow hs N le_rfl] at hdvd
  exact hp.dvd_of_dvd_pow hdvd

theorem c22_true : c22 := by
  intro N s hs hp d hd
  rw [seq_pow hs N le_rfl] at hd
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
  exact ⟨k, hk, (seq_pow hs k hk).symm⟩

theorem c23_true : c23 := by
  intro S n hS hn q hq hqn
  by_contra hqS
  obtain ⟨m, rfl⟩ := hqn
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    rintro rfl; have := hn.1.1; rw [mul_zero] at this; exact lt_irrefl _ this)
  have hmem : m ∈ {m : ℕ | 0 < m ∧ ∀ p ∈ S, p ∣ m} := by
    refine ⟨hm, fun p hp => ?_⟩
    rcases (hS p hp).dvd_mul.1 (hn.1.2 p hp) with h | h
    · have := (Nat.prime_dvd_prime_iff_eq (hS p hp) hq).1 h
      subst this
      exact absurd hp hqS
    · exact h
  have := hn.2 hmem
  have := hq.two_le
  nlinarith

theorem c24_true : c24 := by
  intro a b c ha hb hc habc hleast
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at ha; exact lt_irrefl _ ha)
  have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hb; exact lt_irrefl _ hb)
  have h1 : x * c = y * y * g := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc g * (x * c) = x * g * c := by ring
      _ = y * g * (y * g) := habc
      _ = g * (y * y * g) := by ring
  have h2 : x ∣ g := by
    have : x ∣ (y * y) * g := ⟨c, h1.symm⟩
    exact (Nat.Coprime.mul_right hxy hxy).dvd_of_dvd_mul_left this
  obtain ⟨e, rfl⟩ := h2
  have he : 0 < e := Nat.pos_of_ne_zero (by
    rintro rfl; rw [mul_zero] at hg; exact lt_irrefl _ hg)
  have hc' : c = y * y * e := by
    apply Nat.eq_of_mul_eq_mul_left hx
    rw [h1]; ring
  subst hc'
  have hle := (hleast (x * x) (x * y) (y * y) (Nat.mul_pos hx hx) (Nat.mul_pos hx hy)
    (Nat.mul_pos hy hy) (by ring) (by ring)).1
  have he1 : e = 1 := by
    have h5 : x * x * e ≤ x * x * 1 := by
      rw [mul_one]; calc x * x * e = x * (x * e) := by ring
        _ ≤ x * x := hle
    have := Nat.le_of_mul_le_mul_left h5 (Nat.mul_pos hx hx)
    omega
  subst he1
  simp only [mul_one]
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have hpy : p ∣ y := (hp.dvd_mul.1 h2).elim id id
    have h3 : p ∣ x * x + y * x - y * x := Nat.dvd_sub h1 (dvd_mul_of_dvd_left hpy x)
    rw [Nat.add_sub_cancel] at h3
    exact no_common hxy hp ((hp.dvd_mul.1 h3).elim id id) hpy
  · apply Nat.coprime_of_dvd
    intro p hp h1 h2
    rcases hp.dvd_mul.1 h2 with hpy | hpx
    · have h3 : p ∣ x * x + y * y - y * y := Nat.dvd_sub h1 (dvd_mul_of_dvd_left hpy y)
      rw [Nat.add_sub_cancel] at h3
      exact no_common hxy hp ((hp.dvd_mul.1 h3).elim id id) hpy
    · have h3 : p ∣ x * x + y * y - x * x := Nat.dvd_sub h1 (dvd_mul_of_dvd_left hpx x)
      rw [Nat.add_sub_cancel_left] at h3
      exact no_common hxy hp hpx ((hp.dvd_mul.1 h3).elim id id)
  · apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have hpx : p ∣ x := (hp.dvd_mul.1 h2).elim id id
    have h3 : p ∣ y * x + y * y - y * x := Nat.dvd_sub h1 (dvd_mul_of_dvd_right hpx y)
    rw [Nat.add_sub_cancel_left] at h3
    exact no_common hxy hp hpx ((hp.dvd_mul.1 h3).elim id id)

theorem c25_true : c25 := by
  rintro a b ha hb hab ⟨c, hc, h⟩
  have hdvd : a ∣ b * b := ⟨c, h.symm⟩
  have := (Nat.Coprime.mul_right hab hab).eq_one_of_dvd hdvd
  omega

end OldestOpen.Listed.r2u08
