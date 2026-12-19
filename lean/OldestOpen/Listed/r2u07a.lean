import Mathlib

/-!
Unit r2u07, half a: Euclid, Elements VII.10-34.

Conventions.
* Numbers are positive natural numbers (R2), with hypotheses `0 < a` stated explicitly. In VII.32
  (c23) Def. VII.2 ("a number is a multitude composed of units") is used, so the number is `≥ 2`;
  with the unit admitted the claim would fail only on that technicality (R8).
* "Same ratio" / "proportional" (Def. VII.20): the first is the same multiple, or the same part,
  or the same parts of the second that the third is of the fourth. All three cases (and the case
  of equal numbers) are `a = k e, b = n e, c = k f, d = n f`: `e` and `f` are the common
  `n`-th parts of the second and fourth, and the first and third consist of `k` of them.
  This is `SameRatio a b c d`.
* "Part" (Def. VII.3): a less number measuring the greater; "parts" (Def. VII.4): a less number
  not measuring the greater. "The same part / the same parts" adds the same ratio.
* "Prime" (Def. VII.11) is `Nat.Prime`; "prime to one another" (Def. VII.12) is `Nat.Coprime`;
  "composite" (Def. VII.13) is measured by some number (`≥ 2`) less than itself.
* "A multiplies B" (Def. VII.15) is `a * b`.
* "Least of those having the same ratio": every pair (family) in the same ratio has each term at
  least as great.
* "Any number of numbers": a family indexed by `Fin (n + 1)`; a chain `a 0, …, a n` in VII.14.
* "To find" (VII.33, VII.34) is stated as existence of the numbers sought.
-/

namespace OldestOpen.Listed.r2u07

/-- Def. VII.20: `a : b = c : d` for numbers (same multiple, same part, or same parts). -/
def SameRatio (a b c d : ℕ) : Prop :=
  ∃ k n e f : ℕ, 0 < e ∧ 0 < f ∧ a = k * e ∧ b = n * e ∧ c = k * f ∧ d = n * f

/-- Def. VII.3: `a` is a part of `b`. -/
def IsPart (a b : ℕ) : Prop := a < b ∧ a ∣ b

/-- Def. VII.4: `a` is parts of `b`. -/
def IsParts (a b : ℕ) : Prop := a < b ∧ ¬ a ∣ b

/-- `a` is the same part of `b` that `c` is of `d`. -/
def SamePart (a b c d : ℕ) : Prop := IsPart a b ∧ IsPart c d ∧ SameRatio a b c d

/-- `a` is the same parts of `b` that `c` is of `d`. -/
def SameParts (a b c d : ℕ) : Prop := IsParts a b ∧ IsParts c d ∧ SameRatio a b c d

/-- `a, b` are the least of those having the same ratio with them. -/
def IsLeastPair (a b : ℕ) : Prop :=
  ∀ c d : ℕ, 0 < c → 0 < d → SameRatio c d a b → a ≤ c ∧ b ≤ d

/-- Def. VII.13: a composite number. -/
def Composite (a : ℕ) : Prop := ∃ d, 2 ≤ d ∧ d < a ∧ d ∣ a

private lemma same_iff {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    SameRatio a b c d ↔ a * d = b * c := by
  constructor
  · rintro ⟨k, n, e, f, -, -, rfl, rfl, rfl, rfl⟩; ring
  · intro h
    have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
    obtain ⟨k, n, hkn, hk, hn⟩ := Nat.exists_coprime a b
    set g := Nat.gcd a b
    have h1 : k * d = n * c := by
      apply Nat.eq_of_mul_eq_mul_left hg0
      calc g * (k * d) = a * d := by rw [hk]; ring
        _ = b * c := h
        _ = g * (n * c) := by rw [hn]; ring
    have hkc : k ∣ c := hkn.dvd_of_dvd_mul_left ⟨d, by rw [← h1]⟩
    obtain ⟨f, hf⟩ := hkc
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [hk, h0] at ha; simp at ha
      · exact h0
    have hd : d = n * f := by
      apply Nat.eq_of_mul_eq_mul_left hk0
      rw [h1, hf]; ring
    have hf0 : 0 < f := by
      rcases Nat.eq_zero_or_pos f with h0 | h0
      · rw [hf, h0] at hc; simp at hc
      · exact h0
    exact ⟨k, n, g, f, hg0, hf0, hk, hn, hf, hd⟩

/-- euclid-elements-vii-10. "If a number be parts of a number, and another be the same parts of
another, alternately also, whatever parts or part the first is of the third, the same parts or
the same part will the second also be of the fourth." The proof takes the first less than the
third, which the alternation into "part or parts" requires. -/
def c01 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → SameParts a b c d → a < c →
    SameParts a c b d ∨ SamePart a c b d

theorem c01_true : c01 := by
  intro a b c d ha hb hc hd ⟨_, _, hs⟩ hac
  have h := (same_iff ha hb hc).1 hs
  have hs' : SameRatio a c b d := (same_iff ha hc hb).2 (by rw [h, mul_comm])
  have hbd : b < d := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    calc c * b = a * d := by rw [h, mul_comm]
      _ < c * d := Nat.mul_lt_mul_of_pos_right hac hd
  by_cases hdv : a ∣ c
  · right
    obtain ⟨m, hm⟩ := hdv
    refine ⟨⟨hac, ⟨m, hm⟩⟩, ⟨hbd, ⟨m, ?_⟩⟩, hs'⟩
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [h, hm]; ring
  · left
    refine ⟨⟨hac, hdv⟩, ⟨hbd, ?_⟩, hs'⟩
    rintro ⟨m, hm⟩
    apply hdv
    refine ⟨m, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [← h, hm]; ring

/-- euclid-elements-vii-11. "If, as whole is to whole, so is a number subtracted to a number
subtracted, the remainder will also be to the remainder as whole to whole." Wholes `c + r`,
`e + s`; subtracted `c`, `e`; remainders `r`, `s`. -/
def c02 : Prop :=
  ∀ c r e s : ℕ, 0 < c → 0 < r → 0 < e → 0 < s →
    SameRatio (c + r) (e + s) c e → SameRatio r s (c + r) (e + s)

theorem c02_true : c02 := by
  intro c r e s hc hr he hs h
  rw [same_iff (by omega) (by omega) hc] at h
  rw [same_iff hr hs (by omega)]
  nlinarith [h]

/-- euclid-elements-vii-12. "If there be as many numbers as we please in proportion, then, as one
of the antecedents is to one of the consequents, so are all the antecedents to all the
consequents." -/
def c03 : Prop :=
  ∀ (n : ℕ) (a b : Fin (n + 1) → ℕ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    (∀ i j, SameRatio (a i) (b i) (a j) (b j)) →
    ∀ j, SameRatio (a j) (b j) (∑ i, a i) (∑ i, b i)

theorem c03_true : c03 := by
  intro n a b ha hb h j
  have hsa : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  rw [same_iff (ha j) (hb j) hsa, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => (same_iff (ha j) (hb j) (ha i)).1 (h j i))

/-- euclid-elements-vii-13. "If four numbers be proportional, they will also be proportional
alternately." -/
def c04 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → SameRatio a b c d → SameRatio a c b d

theorem c04_true : c04 := by
  intro a b c d ha hb hc _ h
  rw [same_iff ha hb hc] at h
  rw [same_iff ha hc hb, h, mul_comm]

/-- euclid-elements-vii-14. "If there be as many numbers as we please, and others equal to them
in multitude, which taken two and two are in the same ratio, they will also be in the same ratio
ex aequali." -/
def c05 : Prop :=
  ∀ (n : ℕ) (a b : ℕ → ℕ), (∀ i ≤ n, 0 < a i) → (∀ i ≤ n, 0 < b i) →
    (∀ i < n, SameRatio (a i) (a (i + 1)) (b i) (b (i + 1))) →
    SameRatio (a 0) (a n) (b 0) (b n)

theorem c05_true : c05 := by
  intro n a b ha hb h
  have key : ∀ k ≤ n, a 0 * b k = a k * b 0 := by
    intro k
    induction k with
    | zero => intro _; ring
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := (same_iff (ha k (by omega)) (ha (k + 1) hk) (hb k (by omega))).1 (h k (by omega))
      have hp : 0 < a k * b k := Nat.mul_pos (ha k (by omega)) (hb k (by omega))
      apply Nat.eq_of_mul_eq_mul_left hp
      calc a k * b k * (a 0 * b (k + 1)) = (a 0 * b k) * (a k * b (k + 1)) := by ring
        _ = (a k * b 0) * (a (k + 1) * b k) := by rw [h1, h2]
        _ = a k * b k * (a (k + 1) * b 0) := by ring
  rw [same_iff (ha 0 (by omega)) (ha n le_rfl) (hb 0 (by omega))]
  exact key n le_rfl

/-- euclid-elements-vii-15. "If a unit measure any number, and another number measure any other
number the same number of times, alternately also, the unit will measure the third number the
same number of times that the second measures the fourth." -/
def c06 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → (∃ m, a = m * 1 ∧ c = m * b) → ∃ m, b = m * 1 ∧ c = m * a

theorem c06_true : c06 := by
  rintro a b c - - - ⟨m, rfl, rfl⟩
  exact ⟨b, by ring, by ring⟩

/-- euclid-elements-vii-16. "If two numbers by multiplying one another make certain numbers, the
numbers so produced will be equal to one another." -/
def c07 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → a * b = b * a

theorem c07_true : c07 := fun a b _ _ => Nat.mul_comm a b

/-- euclid-elements-vii-17. "If a number by multiplying two numbers make certain numbers, the
numbers so produced will have the same ratio as the numbers multiplied." -/
def c08 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → SameRatio (a * b) (a * c) b c

theorem c08_true : c08 := by
  intro a b c ha hb hc
  rw [same_iff (Nat.mul_pos ha hb) (Nat.mul_pos ha hc) hb]; ring

/-- euclid-elements-vii-18. "If two numbers by multiplying any number make certain numbers, the
numbers so produced will have the same ratio as the multipliers." -/
def c09 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → SameRatio (a * c) (b * c) a b

theorem c09_true : c09 := by
  intro a b c ha hb hc
  rw [same_iff (Nat.mul_pos ha hc) (Nat.mul_pos hb hc) ha]; ring

/-- euclid-elements-vii-19. "If four numbers be proportional, the number produced from the first
and fourth will be equal to the number produced from the second and third; and, if the number
produced from the first and fourth be equal to that produced from the second and third, the four
numbers will be proportional." -/
def c10 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    (SameRatio a b c d → a * d = b * c) ∧ (a * d = b * c → SameRatio a b c d)

theorem c10_true : c10 := fun _ _ _ _ ha hb hc _ =>
  ⟨(same_iff ha hb hc).1, (same_iff ha hb hc).2⟩

private lemma least_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : IsLeastPair a b) :
    Nat.Coprime a b := by
  have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨k, n, _, hk, hn⟩ := Nat.exists_coprime a b
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [hk, h0] at ha; simp at ha
    · exact h0
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [hn, h0] at hb; simp at hb
    · exact h0
  have hs : SameRatio k n a b := ⟨k, n, 1, Nat.gcd a b, one_pos, hg0, by ring, by ring, hk, hn⟩
  have := (h k n hk0 hn0 hs).1
  have hle : k * Nat.gcd a b ≤ k * 1 := by rw [← hk]; simpa using this
  have : Nat.gcd a b ≤ 1 := Nat.le_of_mul_le_mul_left hle hk0
  exact Nat.le_antisymm this hg0

/-- euclid-elements-vii-20. "The least numbers of those which have the same ratio with them
measure those which have the same ratio the same number of times, the greater the greater and
the less the less." -/
def c11 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → IsLeastPair a b →
    ∀ c d : ℕ, 0 < c → 0 < d → SameRatio a b c d → ∃ m, c = m * a ∧ d = m * b

theorem c11_true : c11 := by
  intro a b ha hb hl c d hc hd hs
  have hco := least_coprime ha hb hl
  have h := (same_iff ha hb hc).1 hs
  obtain ⟨m, hm⟩ : a ∣ c := hco.dvd_of_dvd_mul_left ⟨d, by rw [← h]⟩
  refine ⟨m, by rw [hm]; ring, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left ha
  rw [h, hm]; ring

/-- euclid-elements-vii-21. "Numbers prime to one another are the least of those which have the
same ratio with them." -/
def c12 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → IsLeastPair a b

theorem c12_true : c12 := by
  intro a b ha hb hco c d hc hd hs
  have h := (same_iff hc hd ha).1 hs
  have h1 : a ∣ c := hco.dvd_of_dvd_mul_right ⟨d, by rw [h, mul_comm]⟩
  have h2 : b ∣ d := hco.symm.dvd_of_dvd_mul_right ⟨c, by rw [← h, mul_comm]⟩
  exact ⟨Nat.le_of_dvd hc h1, Nat.le_of_dvd hd h2⟩

/-- euclid-elements-vii-22. "The least numbers of those which have the same ratio with them are
prime to one another." -/
def c13 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → IsLeastPair a b → Nat.Coprime a b

theorem c13_true : c13 := fun _ _ ha hb h => least_coprime ha hb h

/-- euclid-elements-vii-23. "If two numbers be prime to one another, the number which measures the
one of them will be prime to the remaining number." -/
def c14 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Nat.Coprime a b → c ∣ a → Nat.Coprime c b

theorem c14_true : c14 := fun _ _ _ _ _ _ h hc => Nat.Coprime.coprime_dvd_left hc h

/-- euclid-elements-vii-24. "If two numbers be prime to any number, their product also will be
prime to the same." -/
def c15 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Nat.Coprime a c → Nat.Coprime b c → Nat.Coprime (a * b) c

theorem c15_true : c15 := fun _ _ _ _ _ _ h1 h2 => Nat.Coprime.mul_left h1 h2

/-- euclid-elements-vii-25. "If two numbers be prime to one another, the product of one of them
into itself will be prime to the remaining one." -/
def c16 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → Nat.Coprime (a * a) b

theorem c16_true : c16 := fun _ _ _ _ h => Nat.Coprime.mul_left h h

/-- euclid-elements-vii-26. "If two numbers be prime to two numbers, both to each, their products
also will be prime to one another." -/
def c17 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    Nat.Coprime a c → Nat.Coprime a d → Nat.Coprime b c → Nat.Coprime b d →
    Nat.Coprime (a * b) (c * d)

theorem c17_true : c17 := fun _ _ _ _ _ _ _ _ hac had hbc hbd =>
  Nat.Coprime.mul_right (Nat.Coprime.mul_left hac hbc) (Nat.Coprime.mul_left had hbd)

/-- euclid-elements-vii-27. "If two numbers be prime to one another, and each by multiplying
itself make a certain number, the products will be prime to one another; and, if the original
numbers by multiplying the products make certain numbers, the latter will also be prime to one
another; and this is always the case with the extremes." -/
def c18 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    Nat.Coprime (a * a) (b * b) ∧ Nat.Coprime (a * (a * a)) (b * (b * b)) ∧
    ∀ n : ℕ, 1 ≤ n → Nat.Coprime (a ^ n) (b ^ n)

theorem c18_true : c18 := by
  intro a b _ _ h
  have h2 : Nat.Coprime (a * a) (b * b) := Nat.Coprime.mul_left (h.mul_right h) (h.mul_right h)
  refine ⟨h2, ?_, fun n _ => Nat.Coprime.pow n n h⟩
  have h3 : Nat.Coprime a (b * (b * b)) := h.mul_right (h.mul_right h)
  exact Nat.Coprime.mul_left h3 (Nat.Coprime.mul_left h3 h3)

/-- euclid-elements-vii-28. "If two numbers be prime to one another, the sum will also be prime to
each of them; and, if the sum of two numbers be prime to any one of them, the original numbers
will also be prime to one another." -/
def c19 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    (Nat.Coprime a b → Nat.Coprime (a + b) a ∧ Nat.Coprime (a + b) b) ∧
    (Nat.Coprime (a + b) a ∨ Nat.Coprime (a + b) b → Nat.Coprime a b)

theorem c19_true : c19 := by
  intro a b _ _
  simp only [Nat.Coprime, Nat.gcd_comm (a + b), Nat.gcd_add_self_right, Nat.gcd_self_add_right]
  rw [Nat.gcd_comm b a]
  tauto

/-- euclid-elements-vii-29. "Any prime number is prime to any number which it does not
measure." -/
def c20 : Prop := ∀ p a : ℕ, Nat.Prime p → 0 < a → ¬ p ∣ a → Nat.Coprime p a

theorem c20_true : c20 := fun _ _ hp _ h => (Nat.Prime.coprime_iff_not_dvd hp).2 h

/-- euclid-elements-vii-30. "If two numbers by multiplying one another make some number, and any
prime number measure the product, it will also measure one of the original numbers." -/
def c21 : Prop :=
  ∀ a b p : ℕ, 0 < a → 0 < b → Nat.Prime p → p ∣ a * b → p ∣ a ∨ p ∣ b

theorem c21_true : c21 := fun _ _ _ _ _ hp h => (Nat.Prime.dvd_mul hp).1 h

/-- euclid-elements-vii-31. "Any composite number is measured by some prime number." -/
def c22 : Prop := ∀ a : ℕ, Composite a → ∃ p, Nat.Prime p ∧ p ∣ a

theorem c22_true : c22 := by
  rintro a ⟨d, hd, hda, -⟩
  exact Nat.exists_prime_and_dvd (by omega)

/-- euclid-elements-vii-32. "Any number either is prime or is measured by some prime number."
(A number, by Def. VII.2, is a multitude of units: `a ≥ 2`.) -/
def c23 : Prop := ∀ a : ℕ, 2 ≤ a → Nat.Prime a ∨ ∃ p, Nat.Prime p ∧ p ∣ a

theorem c23_true : c23 := fun _ h => Or.inr (Nat.exists_prime_and_dvd (by omega))

/-- Same ratio for two families of numbers: `c i : c j = a i : a j` for all `i, j`. -/
def SameRatios {n : ℕ} (c a : Fin (n + 1) → ℕ) : Prop := ∀ i j, SameRatio (c i) (c j) (a i) (a j)

/-- euclid-elements-vii-33. "Given as many numbers as we please, to find the least of those which
have the same ratio with them." -/
def c24 : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℕ), (∀ i, 0 < a i) →
    ∃ b : Fin (n + 1) → ℕ, (∀ i, 0 < b i) ∧ SameRatios b a ∧
      ∀ c : Fin (n + 1) → ℕ, (∀ i, 0 < c i) → SameRatios c a → ∀ i, b i ≤ c i

theorem c24_true : c24 := by
  intro n a ha
  -- products form of `SameRatios`
  have prod : ∀ c : Fin (n + 1) → ℕ, (∀ i, 0 < c i) →
      (SameRatios c a ↔ ∀ i j, c i * a j = c j * a i) := by
    intro c hc
    exact forall_congr' fun i => forall_congr' fun j => same_iff (hc i) (hc j) (ha i)
  have hP : ∃ m, ∃ c : Fin (n + 1) → ℕ, (∀ i, 0 < c i) ∧ SameRatios c a ∧ c 0 = m :=
    ⟨a 0, a, ha, (prod a ha).2 (fun i j => mul_comm _ _), rfl⟩
  classical
  obtain ⟨b, hb, hbs, hb0⟩ := Nat.find_spec hP
  refine ⟨b, hb, hbs, ?_⟩
  intro c hc hcs i
  have hbp := (prod b hb).1 hbs
  have hcp := (prod c hc).1 hcs
  -- b and c are proportional: b i * c 0 = b 0 * c i
  have hbc : ∀ i, b i * c 0 = b 0 * c i := by
    intro i
    apply Nat.eq_of_mul_eq_mul_left (ha 0)
    have e1 := hbp i 0
    have e2 := hcp i 0
    calc a 0 * (b i * c 0) = (b i * a 0) * c 0 := by ring
      _ = (b 0 * a i) * c 0 := by rw [e1]
      _ = b 0 * (c 0 * a i) := by ring
      _ = b 0 * (c i * a 0) := by rw [e2]
      _ = a 0 * (b 0 * c i) := by ring
  have hg0 : 0 < Nat.gcd (b 0) (c 0) := Nat.gcd_pos_of_pos_left _ (hb 0)
  obtain ⟨q, p, hqp, hq, hp⟩ := Nat.exists_coprime (b 0) (c 0)
  set g := Nat.gcd (b 0) (c 0)
  have hbc' : ∀ i, b i * p = q * c i := by
    intro i
    apply Nat.eq_of_mul_eq_mul_left hg0
    calc g * (b i * p) = b i * c 0 := by rw [hp]; ring
      _ = b 0 * c i := hbc i
      _ = g * (q * c i) := by rw [hq]; ring
  have hqd : ∀ i, q ∣ b i := fun i => hqp.dvd_of_dvd_mul_right ⟨c i, hbc' i⟩
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · have := hb 0; rw [hq, h0] at this; simp at this
    · exact h0
  -- the family b / q has the same ratios
  choose d hd using hqd
  have hdpos : ∀ i, 0 < d i := by
    intro i
    rcases Nat.eq_zero_or_pos (d i) with h0 | h0
    · have := hb i; rw [hd i, h0] at this; simp at this
    · exact h0
  have hds : SameRatios d a := by
    refine (prod d hdpos).2 fun i j => ?_
    apply Nat.eq_of_mul_eq_mul_left hq0
    have := hbp i j
    rw [hd i, hd j] at this
    calc q * (d i * a j) = q * d i * a j := by ring
      _ = q * d j * a i := this
      _ = q * (d j * a i) := by ring
  have hmin := Nat.find_min' hP ⟨d, hdpos, hds, rfl⟩
  rw [← hb0] at hmin
  have hq1 : q = 1 := by
    have h1 : q * d 0 ≤ 1 * d 0 := by rw [← hd 0]; simpa using hmin
    have := Nat.le_of_mul_le_mul_right h1 (hdpos 0)
    omega
  have := hbc' i
  rw [hq1, one_mul] at this
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · have := hc 0; rw [hp, h0] at this; simp at this
    · exact h0
  rw [← this]
  exact Nat.le_mul_of_pos_right _ hp0

/-- euclid-elements-vii-34. "Given two numbers, to find the least number which they measure." -/
def c25 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    ∃ m, 0 < m ∧ a ∣ m ∧ b ∣ m ∧ ∀ k, 0 < k → a ∣ k → b ∣ k → m ≤ k

theorem c25_true : c25 := fun a b ha hb =>
  ⟨Nat.lcm a b, Nat.lcm_pos ha hb, Nat.dvd_lcm_left a b, Nat.dvd_lcm_right a b,
    fun _ hk h1 h2 => Nat.le_of_dvd hk (Nat.lcm_dvd h1 h2)⟩

end OldestOpen.Listed.r2u07
