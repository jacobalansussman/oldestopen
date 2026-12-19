import Mathlib

/-!
# Unit r4u09, half a: Diophantus, Arithmetica II-IV (Tannery's Latin)

Conventions (not fixed by the rules):
* Diophantus's "numbers" are positive rationals, since he computes with fractions (R2);
  "is a square" means "is the square of a rational". The "consecutive squares" of III.15 and
  the "division of 65 into two squares" of III.19 are about whole numbers (ℕ).
* "Square to square" (III.15, III.16) means a ratio p²:q² of positive whole numbers.
-/

namespace OldestOpen.Listed.r4u09

/-- diophantus-arithmetica-ii-6-dior. II.6: "Find two numbers whose difference is given and the
difference of their squares exceeds their difference by a given number. It is necessary that
the square of their difference be less than the sum of that difference and the given excess." -/
def c01 : Prop :=
  ∀ a b d e : ℚ, 0 < a → 0 < b → 0 < d → 0 < e → b - a = d →
    (b ^ 2 - a ^ 2) - (b - a) = e → d ^ 2 < d + e

theorem c01_true : c01 := by
  intro a b d e ha hb hd he h1 h2
  have hb' : b = a + d := by linarith
  subst hb'
  nlinarith [mul_pos ha hd]

/-- diophantus-arithmetica-ii-7-dior. II.7 (the difference of the squares is 3 times the
difference and 10 more): "It is necessary that the square of their difference be less than the
sum of 3 times the difference and the given 10." -/
def c02 : Prop :=
  ∀ a b d : ℚ, 0 < a → 0 < b → 0 < d → b - a = d →
    b ^ 2 - a ^ 2 = 3 * d + 10 → d ^ 2 < 3 * d + 10

theorem c02_true : c02 := by
  intro a b d ha hb hd h1 h2
  have hb' : b = a + d := by linarith
  subst hb'
  nlinarith [mul_pos ha hd]

/-- diophantus-arithmetica-ii-10-rule. II.10 (two squares with a given difference): "Let the root
of one be x, of the other x plus any number of units, provided their square does not exceed the
given difference [nor equal it]; for thus, one species being left equal to one species, the
problem will be solved." -/
def c03 : Prop :=
  ∀ D k : ℚ, 0 < D → 0 < k → k ^ 2 < D → ∃ x : ℚ, 0 < x ∧ (x + k) ^ 2 - x ^ 2 = D

theorem c03_true : c03 := by
  intro D k hD hk hkD
  refine ⟨(D - k ^ 2) / (2 * k), div_pos (by linarith) (by positivity), ?_⟩
  field_simp
  ring

/-- diophantus-arithmetica-ii-11-rule. II.11, the double equation: "Considering the difference,
seek two numbers whose product makes this difference. Then either the square of half their
difference is equated to the lesser, or the square of half their sum to the greater." -/
def c04 : Prop :=
  ∀ A B p q : ℚ, 0 < A → A < B → 0 < p → 0 < q → B - A = p * q →
    (((p - q) / 2) ^ 2 = A ↔ ((p + q) / 2) ^ 2 = B)

theorem c04_true : c04 := by
  intro A B p q _ _ _ _ h
  have e : ((p + q) / 2) ^ 2 = ((p - q) / 2) ^ 2 + p * q := by ring
  constructor <;> intro h' <;> linarith

/-- diophantus-arithmetica-ii-24-claim. II.24: "121x⁴ = x²; but root is equal to root; so
11x² = x." -/
def c05 : Prop := ∀ a b : ℚ, 0 < a → 0 < b → a ^ 2 = b ^ 2 → a = b

theorem c05_true : c05 := by
  intro a b ha hb h
  nlinarith [mul_pos ha hb]

/-- diophantus-arithmetica-ii-26-lemma. II.26: "If there are two numbers of which the greater is
4 times the lesser less unity, their product plus the lesser makes a square." -/
def c06 : Prop :=
  ∀ x y : ℚ, 0 < x → x < y → y = 4 * x - 1 → ∃ r : ℚ, x * y + x = r ^ 2

theorem c06_true : c06 := by
  intro x y _ _ h; exact ⟨2 * x, by subst h; ring⟩

/-- diophantus-arithmetica-ii-27-lemma. II.27: "If there are two numbers of which the greater is
4 times the lesser plus unity, their product minus the lesser makes a square." -/
def c07 : Prop :=
  ∀ x y : ℚ, 0 < x → x < y → y = 4 * x + 1 → ∃ r : ℚ, x * y - x = r ^ 2

theorem c07_true : c07 := by
  intro x y _ _ h; exact ⟨2 * x, by subst h; ring⟩

/-- diophantus-arithmetica-ii-30-claim. II.30: "Of any two numbers, the sum of the squares,
whether plus or minus twice the product, makes a square." -/
def c08 : Prop :=
  ∀ a b : ℚ, 0 < a → 0 < b →
    (∃ r : ℚ, a ^ 2 + b ^ 2 + 2 * a * b = r ^ 2) ∧ ∃ s : ℚ, a ^ 2 + b ^ 2 - 2 * a * b = s ^ 2

theorem c08_true : c08 := fun a b _ _ => ⟨⟨a + b, by ring⟩, ⟨a - b, by ring⟩⟩

/-- diophantus-arithmetica-ii-31-claim. II.31: "If there are two numbers of which one is double
the other, the sum of their squares, whether minus or plus twice the product, makes a square." -/
def c09 : Prop :=
  ∀ a b : ℚ, 0 < a → 0 < b → b = 2 * a →
    (∃ r : ℚ, a ^ 2 + b ^ 2 + 2 * a * b = r ^ 2) ∧ ∃ s : ℚ, a ^ 2 + b ^ 2 - 2 * a * b = s ^ 2

theorem c09_true : c09 := fun a b _ _ _ => ⟨⟨a + b, by ring⟩, ⟨a - b, by ring⟩⟩

/-- diophantus-arithmetica-ii-32-lemma. II.32: "If a number is double a number plus unity, the
square of the lesser plus the greater makes a square." -/
def c10 : Prop :=
  ∀ x y : ℚ, 0 < x → y = 2 * x + 1 → ∃ r : ℚ, x ^ 2 + y = r ^ 2

theorem c10_true : c10 := by
  intro x y _ h; exact ⟨x + 1, by subst h; ring⟩

/-- diophantus-arithmetica-ii-33-lemma. II.33: "If a number is double a number less unity, the
square of the lesser minus the greater makes a square." -/
def c11 : Prop :=
  ∀ x y : ℚ, 0 < x → x < y → y = 2 * x - 1 → ∃ r : ℚ, x ^ 2 - y = r ^ 2

theorem c11_true : c11 := by
  intro x y _ _ h; exact ⟨x - 1, by subst h; ring⟩

/-- diophantus-arithmetica-ii-34-lemma. II.34: "If a number is divided by some number and we take
the quotient, and subtract the lesser of divisor and quotient from the greater, the square of half
the remainder plus the number first proposed makes a square." -/
def c12 : Prop :=
  ∀ N d q : ℚ, 0 < N → 0 < d → 0 < q → N = d * q →
    ∃ r : ℚ, ((max d q - min d q) / 2) ^ 2 + N = r ^ 2

theorem c12_true : c12 := by
  intro N d q _ _ _ hN
  have hm : (max d q - min d q) ^ 2 = (d - q) ^ 2 := by
    rcases le_total d q with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  refine ⟨(d + q) / 2, ?_⟩
  rw [div_pow, hm, hN]; ring

/-- diophantus-arithmetica-iii-10-claim. III.10: "But if in place of the numbers I find squares,
their product will be a square." -/
def c13 : Prop :=
  ∀ a b : ℚ, 0 < a → 0 < b → (∃ r : ℚ, a = r ^ 2) → (∃ s : ℚ, b = s ^ 2) →
    ∃ t : ℚ, a * b = t ^ 2

theorem c13_true : c13 := by
  rintro a b _ _ ⟨r, rfl⟩ ⟨s, rfl⟩; exact ⟨r * s, by ring⟩

/-- diophantus-arithmetica-iii-11-rule. III.11: "If unity is added to some number, and half the
sum is squared, and from the square so formed we subtract the number first taken, the remainder
will again be a square." -/
def c14 : Prop := ∀ n : ℚ, 0 < n → ∃ r : ℚ, ((n + 1) / 2) ^ 2 - n = r ^ 2

theorem c14_true : c14 := fun n _ => ⟨(n - 1) / 2, by ring⟩

namespace Ha

/-- the smaller root used for c15: 24t - 1/(2t) with t = n + 1 -/
def r15 (n : ℕ) : ℚ := 24 * ((n : ℚ) + 1) - 1 / (2 * ((n : ℚ) + 1))

lemma r15_pos (n : ℕ) : 0 < r15 n := by
  unfold r15
  have ht : (1 : ℚ) ≤ (n : ℚ) + 1 := by have := n.cast_nonneg (α := ℚ); linarith
  have h2 : 1 / (2 * ((n : ℚ) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  linarith

lemma r15_mono : StrictMono r15 := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  unfold r15
  push_cast
  have h1 : 0 < 1 / (2 * ((n : ℚ) + 1)) := by positivity
  have h2 : 1 / (2 * ((n : ℚ) + 1 + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; have := n.cast_nonneg (α := ℚ); linarith
  linarith

end Ha

/-- diophantus-arithmetica-iii-12-claim. III.12: "We shall have to find two squares whose
difference is 48; which is easy and is done in infinitely many ways." -/
def c15 : Prop :=
  Set.Infinite {p : ℚ × ℚ | 0 < p.1 ∧ (∃ r : ℚ, p.1 = r ^ 2) ∧ (∃ s : ℚ, p.2 = s ^ 2) ∧
    p.2 - p.1 = 48}

theorem c15_true : c15 := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (Ha.r15 n ^ 2, Ha.r15 n ^ 2 + 48)) ?_ ?_
  · intro n m h
    simp only [Prod.mk.injEq] at h
    have hn := Ha.r15_pos n
    have hm := Ha.r15_pos m
    have : Ha.r15 n = Ha.r15 m := by nlinarith [h.1, mul_pos hn hm]
    exact Ha.r15_mono.injective this
  · intro n
    refine ⟨by have := Ha.r15_pos n; positivity, ⟨_, rfl⟩,
      ⟨24 * ((n : ℚ) + 1) + 1 / (2 * ((n : ℚ) + 1)), ?_⟩, by ring⟩
    have : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    unfold Ha.r15
    field_simp
    ring

/-- diophantus-arithmetica-iii-15-claim. III.15: "Of any two squares taken in order, the product
plus the sum of both makes a square." Squares "taken in order" are m² and (m+1)² for a positive
rational m, as Diophantus uses them (roots x+3, x+4 in V.3). -/
def c16 : Prop :=
  ∀ m : ℚ, 0 < m → ∃ r : ℚ, m ^ 2 * (m + 1) ^ 2 + (m ^ 2 + (m + 1) ^ 2) = r ^ 2

theorem c16_true : c16 := fun m _ => ⟨m ^ 2 + m + 1, by ring⟩

/-- diophantus-arithmetica-iii-15-lemma. III.15 (other way): "Since, if a number is 4 times a
number plus 3, those numbers, increased by unity, are to one another in the ratio of a square to
a square." -/
def c17 : Prop :=
  ∀ a b : ℚ, 0 < a → 0 < b → a = 4 * b + 3 →
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ (a + 1) / (b + 1) = (p : ℚ) ^ 2 / (q : ℚ) ^ 2

theorem c17_true : c17 := by
  intro a b _ hb h
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  subst h
  have : b + 1 ≠ 0 := by linarith
  field_simp
  push_cast
  ring

/-- diophantus-arithmetica-iii-16-lemma. III.16: "And since, if a number is 4 times a number less
3, those numbers, diminished by unity, are to one another in the ratio of a square number to a
square number [for unity being subtracted from each, the diminutions are 4 and 1 ...]." -/
def c18 : Prop :=
  ∀ a b : ℚ, 0 < a → 1 < b → a = 4 * b - 3 →
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ (a - 1) / (b - 1) = (p : ℚ) ^ 2 / (q : ℚ) ^ 2

theorem c18_true : c18 := by
  intro a b _ hb h
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  subst h
  have : b - 1 ≠ 0 := by linarith
  field_simp
  push_cast
  ring

/-- diophantus-arithmetica-iii-17-lemma. III.17: "Let X₁ = x, X₂ = 4x - 1, since, if a number is
4 times a number less unity, their product plus the lesser makes a square." -/
def c19 : Prop :=
  ∀ x y : ℚ, 0 < x → x < y → y = 4 * x - 1 → ∃ r : ℚ, x * y + x = r ^ 2

theorem c19_true : c19 := by
  intro x y _ _ h; exact ⟨2 * x, by subst h; ring⟩

/-- diophantus-arithmetica-iii-18-lemma. III.18: "Let one be x + 1, the other 4x, since, if a
number is 4 times a number less 4, their product minus the greater makes a square." -/
def c20 : Prop :=
  ∀ a b : ℚ, 0 < b → b < a → a = 4 * b - 4 → ∃ r : ℚ, a * b - a = r ^ 2

theorem c20_true : c20 := by
  intro a b _ _ h; exact ⟨2 * (b - 1), by subst h; ring⟩

/-- diophantus-arithmetica-iii-19-claim. III.19: "Since in every right-angled triangle the square
of the hypotenuse, whether plus or minus twice the product of the sides about the right angle,
makes a square." -/
def c21 : Prop :=
  ∀ a b c : ℚ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 →
    (∃ r : ℚ, c ^ 2 + 2 * a * b = r ^ 2) ∧ ∃ s : ℚ, c ^ 2 - 2 * a * b = s ^ 2

theorem c21_true : c21 := by
  intro a b c _ _ _ h
  exact ⟨⟨a + b, by rw [← h]; ring⟩, ⟨a - b, by rw [← h]; ring⟩⟩

/-- diophantus-arithmetica-iii-19-65. III.19: "But naturally 65 can be divided into two squares in
two ways: into 16 and 49, and otherwise into 64 and 1. This happens because the number 65 is the
product of the factors 13 and 5, each of which is divided into two squares." -/
def c22 : Prop :=
  {p : ℕ × ℕ | 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 65} = {(1, 8), (4, 7)} ∧
    65 = 13 * 5 ∧ (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 13 = a ^ 2 + b ^ 2) ∧
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 5 = a ^ 2 + b ^ 2)

theorem c22_true : c22 := by
  refine ⟨?_, by norm_num, ⟨2, 3, by norm_num⟩, ⟨1, 2, by norm_num⟩⟩
  ext ⟨a, b⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hb : b ≤ 8 := by nlinarith
    have ha : a ≤ 8 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- diophantus-arithmetica-iv-14c. IV.14 (three squares whose sum equals the sum of their
differences): "Since the sum of the differences, of the greatest and middle, of the middle and
least, of the greatest and least, is equal to the sum of the three, but the sum of the differences
is twice the difference of the greatest and least, therefore twice the difference of the greatest
and least is equal to the sum of the three." -/
def c23 : Prop :=
  ∀ a b c : ℚ, 0 < c → c < b → b < a →
    (∃ r : ℚ, a = r ^ 2) → (∃ r : ℚ, b = r ^ 2) → (∃ r : ℚ, c = r ^ 2) →
    (a - b) + (b - c) + (a - c) = 2 * (a - c) ∧
    ((a - b) + (b - c) + (a - c) = a + b + c → 2 * (a - c) = a + b + c)

theorem c23_true : c23 := by
  intro a b c _ _ _ _ _ _
  exact ⟨by ring, fun h => by linarith⟩

/-- diophantus-arithmetica-iv-19. IV.19: "To find three numbers, indeterminately, such that the
product of any two plus unity makes a square." Solution: X₁ = x, X₂ = x + 2, X₃ = 4x + 4, "and x
becomes whatever anyone wishes." -/
def c24 : Prop :=
  ∀ x : ℚ, 0 < x →
    (∃ r : ℚ, x * (x + 2) + 1 = r ^ 2) ∧ (∃ r : ℚ, x * (4 * x + 4) + 1 = r ^ 2) ∧
    ∃ r : ℚ, (x + 2) * (4 * x + 4) + 1 = r ^ 2

theorem c24_true : c24 := fun x _ =>
  ⟨⟨x + 1, by ring⟩, ⟨2 * x + 1, by ring⟩, ⟨2 * x + 3, by ring⟩⟩

/-- diophantus-arithmetica-iv-19c. IV.19: "But of any two numbers, 4 times the product plus the
square of the difference makes a square." -/
def c25 : Prop := ∀ a b : ℚ, 0 < a → 0 < b → ∃ r : ℚ, 4 * (a * b) + (a - b) ^ 2 = r ^ 2

theorem c25_true : c25 := fun a b _ _ => ⟨a + b, by ring⟩

end OldestOpen.Listed.r4u09
