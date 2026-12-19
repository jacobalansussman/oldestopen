import Mathlib

/-!
Unit r2u07, half b: Euclid, Elements VII.35-39 and VIII.1-19.

Conventions.
* Numbers are positive whole numbers (`ℕ` with positivity hypotheses); "measures" is `∣`.
* "Numbers in continued proportion" (`CP a n`): positive terms `a 0, …, a n` with
  `a i : a (i+1) = a (i+1) : a (i+2)`, i.e. `a i * a (i+2) = a (i+1) * a (i+1)`. "Any number"
  of them is taken as at least three (`2 ≤ n`).
* `b` has "the same ratio" as `a` (`SameRatios a b n`): `a i : a (i+1) = b i : b (i+1)` for every
  `i < n`. The `a` are "the least of those having the same ratio" (`LeastCP a n`) when every positive
  `b` with the same ratios has `a i ≤ b i` for each `i`.
* "`k` numbers fall in continued proportion between `x` and `y`" (`Between k x y`): there is a
  `CP` sequence `s 0, …, s (k+1)` with `s 0 = x`, `s (k+1) = y`. A unit is the number `1`.
* "`n` has a part called by the same name as `m`" (`HasPart n m`): `n = m * x` with `x` positive
  (the `m`-th part `x`; for `m = 1` this degenerates to `x = n`).
* The ratio `x : y` is compounded of `a : b` and `c : d` when `x * (b * d) = y * (a * c)`; it is
  the duplicate (triplicate) of `a : b` when `x : y = a² : b²` (`a³ : b³`).
* Similar plane numbers `a b`, `c d` have proportional sides `a : b = c : d`; similar solid numbers
  `a b e`, `c d f` have `a : c = b : d = e : f`. Corresponding sides are `a, c`; `b, d`; `e, f`.
-/

namespace OldestOpen.Listed.r2u07

/-- Positive numbers `a 0, …, a n` in continued proportion. -/
def CP (a : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ i ≤ n, 0 < a i) ∧ ∀ i, i + 2 ≤ n → a i * a (i + 2) = a (i + 1) * a (i + 1)

/-- `b 0, …, b n` have the same successive ratios as `a 0, …, a n`. -/
def SameRatiosB (a b : ℕ → ℕ) (n : ℕ) : Prop := ∀ i < n, a i * b (i + 1) = a (i + 1) * b i

/-- `a 0, …, a n` are the least of those having the same ratio with them. -/
def LeastCP (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ b : ℕ → ℕ, (∀ i ≤ n, 0 < b i) → SameRatiosB a b n → ∀ i ≤ n, a i ≤ b i

/-- `k` numbers fall in continued proportion between `x` and `y`. -/
def Between (k x y : ℕ) : Prop := ∃ s : ℕ → ℕ, CP s (k + 1) ∧ s 0 = x ∧ s (k + 1) = y

/-- `n` has a part called by the same name as `m` (an `m`-th part). -/
def HasPart (n m : ℕ) : Prop := ∃ x, 0 < x ∧ n = m * x

/-- `x : y` is compounded of `a : b` and `c : d`. -/
def Compound (x y a b c d : ℕ) : Prop := x * (b * d) = y * (a * c)

/-- `x : y` is the duplicate of `a : b`. -/
def Dup (x y a b : ℕ) : Prop := x * b ^ 2 = y * a ^ 2

/-- `x : y` is the triplicate of `a : b`. -/
def Trip (x y a b : ℕ) : Prop := x * b ^ 3 = y * a ^ 3

private lemma ratio_step {a : ℕ → ℕ} {n : ℕ} (h : CP a n) :
    ∀ k, k + 1 ≤ n → a (k + 1) * a 0 = a 1 * a k := by
  intro k
  induction k with
  | zero => intro _; ring
  | succ k ih =>
    intro hk
    show a (k + 2) * a 0 = a 1 * a (k + 1)
    have hak : 0 < a k := h.1 k (by omega)
    have h2 := h.2 k (by omega)
    have ih' := ih (by omega)
    apply Nat.eq_of_mul_eq_mul_left hak
    calc a k * (a (k + 2) * a 0) = (a k * a (k + 2)) * a 0 := by ring
      _ = a (k + 1) * (a (k + 1) * a 0) := by rw [h2]; ring
      _ = a (k + 1) * (a 1 * a k) := by rw [ih']
      _ = a k * (a 1 * a (k + 1)) := by ring

/-- Every continued proportion of numbers is `c pᵏ qⁿ⁻ᵏ` with `p, q` coprime. -/
private lemma struct {a : ℕ → ℕ} {n : ℕ} (h : CP a n) :
    ∃ c p q : ℕ, 0 < c ∧ 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧
      ∀ k ≤ n, a k = c * p ^ k * q ^ (n - k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨a 0, 1, 1, h.1 0 le_rfl, one_pos, one_pos, Nat.coprime_one_left 1, ?_⟩
    intro k hk
    obtain rfl : k = 0 := by omega
    simp
  have h0 : 0 < a 0 := h.1 0 (Nat.zero_le _)
  obtain ⟨p, q, hcop, hp, hq⟩ := Nat.exists_coprime (a 1) (a 0)
  generalize Nat.gcd (a 1) (a 0) = g at hp hq
  have h1 : 0 < a 1 := h.1 1 hn
  have gpos : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
  have qpos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
  have ppos : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hp; omega)
  have hstep : ∀ k, k + 1 ≤ n → a (k + 1) * q = p * a k := by
    intro k hk
    apply Nat.eq_of_mul_eq_mul_right gpos
    calc a (k + 1) * q * g = a (k + 1) * a 0 := by rw [hq]; ring
      _ = a 1 * a k := ratio_step h k hk
      _ = p * a k * g := by rw [hp]; ring
  have hpow : ∀ k ≤ n, a k * q ^ k = p ^ k * a 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      calc a (k + 1) * q ^ (k + 1) = (a (k + 1) * q) * q ^ k := by ring
        _ = p * (a k * q ^ k) := by rw [hstep k hk]; ring
        _ = p ^ (k + 1) * a 0 := by rw [ih (by omega)]; ring
  have hdvd : q ^ n ∣ a 0 := by
    have hd : q ^ n ∣ a 0 * p ^ n := ⟨a n, by
      calc a 0 * p ^ n = p ^ n * a 0 := mul_comm _ _
        _ = a n * q ^ n := (hpow n le_rfl).symm
        _ = q ^ n * a n := mul_comm _ _⟩
    exact (Nat.Coprime.pow n n hcop.symm).dvd_of_dvd_mul_right hd
  obtain ⟨c, hc⟩ := hdvd
  have cpos : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hc; omega)
  refine ⟨c, p, q, cpos, ppos, qpos, hcop, fun k hk => ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (pow_pos qpos k)
  calc a k * q ^ k = p ^ k * a 0 := hpow k hk
    _ = p ^ k * (q ^ n * c) := by rw [hc]
    _ = c * p ^ k * q ^ (n - k) * q ^ k := by
      rw [show q ^ n = q ^ (n - k) * q ^ k by rw [← pow_add, Nat.sub_add_cancel hk]]; ring

private lemma geo_CP {c p q : ℕ} (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    CP (fun k => c * p ^ k * q ^ (n - k)) n := by
  refine ⟨fun i _ => by dsimp only; positivity, fun i hi => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = i + 2 + m := ⟨n - (i + 2), by omega⟩
  simp only [show i + 2 + m - i = m + 2 by omega, show i + 2 + m - (i + 2) = m by omega,
    show i + 2 + m - (i + 1) = m + 1 by omega]
  ring

private lemma sr {a b : ℕ → ℕ} {n : ℕ} (ha : ∀ i ≤ n, 0 < a i) (h : SameRatiosB a b n) :
    ∀ k ≤ n, b k * a 0 = a k * b 0 := by
  intro k
  induction k with
  | zero => intro _; ring
  | succ k ih =>
    intro hk
    apply Nat.eq_of_mul_eq_mul_left (ha k (by omega))
    have h1 := h k (by omega)
    have h2 := ih (by omega)
    calc a k * (b (k + 1) * a 0) = (a k * b (k + 1)) * a 0 := by ring
      _ = a (k + 1) * (b k * a 0) := by rw [h1]; ring
      _ = a (k + 1) * (a k * b 0) := by rw [h2]
      _ = a k * (a (k + 1) * b 0) := by ring

private lemma least_of_coprime {a : ℕ → ℕ} {n : ℕ} (ha : ∀ i ≤ n, 0 < a i)
    (hc : Nat.Coprime (a 0) (a n)) : LeastCP a n := by
  intro b hb hs i hi
  have key := sr ha hs
  have hd : a 0 ∣ b 0 := hc.dvd_of_dvd_mul_right ⟨b n, by
    calc b 0 * a n = a n * b 0 := mul_comm _ _
      _ = b n * a 0 := (key n le_rfl).symm
      _ = a 0 * b n := mul_comm _ _⟩
  obtain ⟨e, he⟩ := hd
  have hepos : 1 ≤ e := Nat.pos_of_ne_zero (by
    rintro rfl; have := hb 0 (Nat.zero_le _); simp at he; omega)
  have hki := key i hi
  rw [he] at hki
  have hbi : b i = a i * e :=
    Nat.eq_of_mul_eq_mul_right (ha 0 (Nat.zero_le _)) (by rw [hki]; ring)
  rw [hbi]
  calc a i = a i * 1 := (mul_one _).symm
    _ ≤ a i * e := Nat.mul_le_mul le_rfl hepos

private lemma least_c {a : ℕ → ℕ} {n c p q : ℕ} (hl : LeastCP a n) (hp : 0 < p) (hq : 0 < q)
    (hf : ∀ k ≤ n, a k = c * p ^ k * q ^ (n - k)) : c ≤ 1 := by
  have h := hl (fun k => p ^ k * q ^ (n - k)) (fun i _ => by positivity)
    (fun i hi => by
      show a i * (p ^ (i + 1) * q ^ (n - (i + 1))) = a (i + 1) * (p ^ i * q ^ (n - i))
      rw [hf i hi.le, hf (i + 1) hi]; ring) 0 (Nat.zero_le _)
  rw [hf 0 (Nat.zero_le _)] at h
  simp only [pow_zero, mul_one, one_mul, Nat.sub_zero] at h
  have hqn : 0 < q ^ n := pow_pos hq n
  by_contra hc
  have : 2 * q ^ n ≤ c * q ^ n := Nat.mul_le_mul_right _ (by omega)
  omega

private lemma least_extremes {a : ℕ → ℕ} {n : ℕ} (h : CP a n) (hl : LeastCP a n) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ a 0 = q ^ n ∧ a n = p ^ n := by
  obtain ⟨c, p, q, hc, hp, hq, hcop, hf⟩ := struct h
  have hc1 : c = 1 := by have := least_c hl hp hq hf; omega
  subst hc1
  exact ⟨p, q, hcop, by rw [hf 0 (Nat.zero_le _)]; simp, by rw [hf n le_rfl]; simp⟩

private lemma sr2 {a b p q : ℕ → ℕ} {n : ℕ} (hp : ∀ i < n, 0 < p i)
    (ha : ∀ i < n, a i * q i = a (i + 1) * p i) (hb : ∀ i < n, b i * q i = b (i + 1) * p i) :
    ∀ k ≤ n, b k * a 0 = a k * b 0 := by
  intro k
  induction k with
  | zero => intro _; ring
  | succ k ih =>
    intro hk
    apply Nat.eq_of_mul_eq_mul_right (hp k (by omega))
    have e1 := ha k (by omega)
    have e2 := hb k (by omega)
    have e3 := ih (by omega)
    calc b (k + 1) * a 0 * p k = (b (k + 1) * p k) * a 0 := by ring
      _ = (b k * a 0) * q k := by rw [← e2]; ring
      _ = (a k * b 0) * q k := by rw [e3]
      _ = (a (k + 1) * p k) * b 0 := by rw [← e1]; ring
      _ = a (k + 1) * b 0 * p k := by ring

private lemma no_measure {a : ℕ → ℕ} {n : ℕ} (h : CP a n) (h01 : ¬ a 0 ∣ a 1) (hn : 1 ≤ n) :
    ∀ i j, i < j → j ≤ n → ¬ a i ∣ a j := by
  obtain ⟨c, p, q, hc, hp, hq, hcop, hf⟩ := struct h
  have hq1 : q ≠ 1 := by
    rintro rfl
    apply h01
    rw [hf 0 (Nat.zero_le _), hf 1 hn]
    simp
  intro i j hij hj hd
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = i + d + 1 + m := ⟨n - (i + d + 1), by omega⟩
  rw [hf i (by omega), hf (i + d + 1) hj, show i + d + 1 + m - i = d + 1 + m by omega,
    show i + d + 1 + m - (i + d + 1) = m by omega] at hd
  have h1 : (c * p ^ i * q ^ m) * q ^ (d + 1) ∣ (c * p ^ i * q ^ m) * p ^ (d + 1) := by
    convert hd using 1 <;> ring
  have h2 := (mul_dvd_mul_iff_left (by positivity : c * p ^ i * q ^ m ≠ 0)).mp h1
  have h3 := (Nat.Coprime.pow (d + 1) (d + 1) hcop.symm).eq_one_of_dvd h2
  exact hq1 (by simpa using h3)

private lemma between1_of {x m y : ℕ} (hx : 0 < x) (hm : 0 < m) (hy : 0 < y)
    (h : x * y = m * m) : Between 1 x y := by
  refine ⟨fun i => if i = 0 then x else if i = 1 then m else y, ⟨fun i _ => ?_, fun i hi => ?_⟩,
    by simp, by simp⟩
  · dsimp only; split_ifs <;> assumption
  · obtain rfl : i = 0 := by omega
    simpa using h

private lemma between2_of {x m₁ m₂ y : ℕ} (hx : 0 < x) (h1 : 0 < m₁) (h2 : 0 < m₂) (hy : 0 < y)
    (e1 : x * m₂ = m₁ * m₁) (e2 : m₁ * y = m₂ * m₂) : Between 2 x y := by
  refine ⟨fun i => if i = 0 then x else if i = 1 then m₁ else if i = 2 then m₂ else y,
    ⟨fun i _ => ?_, fun i hi => ?_⟩, by simp, by simp⟩
  · dsimp only; split_ifs <;> assumption
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa using e1
    · simpa using e2

/-- euclid-elements-vii-35. "If two numbers measure any number, the least number measured by them
will also measure the same." -/
def c26 : Prop :=
  ∀ a b n m : ℕ, 0 < a → 0 < b → 0 < n → a ∣ n → b ∣ n →
    IsLeast {k | 0 < k ∧ a ∣ k ∧ b ∣ k} m → m ∣ n

theorem c26_true : c26 := by
  intro a b n m ha hb _ han hbn hm
  have hl : Nat.lcm a b ∣ m := Nat.lcm_dvd hm.1.2.1 hm.1.2.2
  have hle : m ≤ Nat.lcm a b :=
    hm.2 ⟨Nat.lcm_pos ha hb, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
  have : m = Nat.lcm a b := le_antisymm hle (Nat.le_of_dvd hm.1.1 hl)
  rw [this]; exact Nat.lcm_dvd han hbn

/-- euclid-elements-vii-36. "Given three numbers, to find the least number which they measure." -/
def c27 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ∃ m, IsLeast {k | 0 < k ∧ a ∣ k ∧ b ∣ k ∧ c ∣ k} m

theorem c27_true : c27 := by
  intro a b c ha hb hc
  refine ⟨Nat.lcm (Nat.lcm a b) c, ⟨Nat.lcm_pos (Nat.lcm_pos ha hb) hc,
    (Nat.dvd_lcm_left a b).trans (Nat.dvd_lcm_left _ c),
    (Nat.dvd_lcm_right a b).trans (Nat.dvd_lcm_left _ c), Nat.dvd_lcm_right _ c⟩, ?_⟩
  intro k hk
  exact Nat.le_of_dvd hk.1 (Nat.lcm_dvd (Nat.lcm_dvd hk.2.1 hk.2.2.1) hk.2.2.2)

/-- euclid-elements-vii-37. "If a number be measured by any number, the number which is measured will
have a part called by the same name as the measuring number." -/
def c28 : Prop := ∀ n m : ℕ, 0 < n → 0 < m → m ∣ n → HasPart n m

theorem c28_true : c28 := by
  rintro n m hn _ ⟨x, rfl⟩
  exact ⟨x, Nat.pos_of_ne_zero (by rintro rfl; simp at hn), rfl⟩

/-- euclid-elements-vii-38. "If a number have any part whatever, it will be measured by a number
called by the same name as the part." -/
def c29 : Prop := ∀ n m : ℕ, 0 < n → 0 < m → HasPart n m → m ∣ n

theorem c29_true : c29 := by
  rintro n m _ _ ⟨x, _, rfl⟩
  exact dvd_mul_right m x

/-- euclid-elements-vii-39. "To find the number which is the least that will have given parts." The
given parts are named by the numbers of a finite set `s`. -/
def c30 : Prop :=
  ∀ s : Finset ℕ, (∀ x ∈ s, 0 < x) → ∃ m, IsLeast {k | 0 < k ∧ ∀ x ∈ s, HasPart k x} m

theorem c30_true : c30 := by
  intro s hs
  have hpos : 0 < s.lcm id := Nat.pos_of_ne_zero (by
    intro h
    rw [Finset.lcm_eq_zero_iff] at h
    obtain ⟨x, hx, h0⟩ := h
    have := hs x hx; simp at h0; omega)
  refine ⟨s.lcm id, ⟨hpos, fun x hx => ?_⟩, fun k hk => ?_⟩
  · obtain ⟨y, hy⟩ := Finset.dvd_lcm (f := id) hx
    refine ⟨y, Nat.pos_of_ne_zero ?_, by simpa using hy⟩
    rintro rfl; rw [mul_zero] at hy; omega
  · exact Nat.le_of_dvd hk.1 (Finset.lcm_dvd fun x hx => by
      obtain ⟨y, _, hy⟩ := hk.2 x hx
      exact ⟨y, hy⟩)

/-- euclid-elements-viii-1. "If there be as many numbers as we please in continued proportion, and
the extremes of them be prime to one another, the numbers are the least of those which have the same
ratio with them." -/
def c31 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), 2 ≤ n → CP a n → Nat.Coprime (a 0) (a n) → LeastCP a n

theorem c31_true : c31 := fun _ _ _ h hc => least_of_coprime h.1 hc

/-- euclid-elements-viii-2. "To find numbers in continued proportion, as many as may be prescribed,
and the least that are in a given ratio." The given ratio is `x : y`. -/
def c32 : Prop :=
  ∀ x y n : ℕ, 0 < x → 0 < y → 2 ≤ n →
    ∃ a : ℕ → ℕ, CP a n ∧ (∀ i < n, a i * y = a (i + 1) * x) ∧ LeastCP a n

theorem c32_true : c32 := by
  intro x y n hx hy _
  obtain ⟨x', y', hcop, hx', hy'⟩ := Nat.exists_coprime x y
  generalize Nat.gcd x y = g at hx' hy'
  have xpos : 0 < x' := Nat.pos_of_ne_zero (by rintro rfl; simp at hx'; omega)
  have ypos : 0 < y' := Nat.pos_of_ne_zero (by rintro rfl; simp at hy'; omega)
  have hcp := geo_CP one_pos ypos xpos n
  refine ⟨_, hcp, fun i hi => ?_, least_of_coprime hcp.1 ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), by omega⟩
    simp only [show i + 1 + m - i = m + 1 by omega, show i + 1 + m - (i + 1) = m by omega]
    rw [hx', hy']; ring
  · rw [show 1 * y' ^ 0 * x' ^ (n - 0) = x' ^ n by simp,
      show 1 * y' ^ n * x' ^ (n - n) = y' ^ n by simp]
    exact Nat.Coprime.pow n n hcop

/-- euclid-elements-viii-2-por. "From this it is manifest that, if three numbers in continued
proportion be the least of those which have the same ratio with them, the extremes of them are
squares, and, if four numbers, cubes." -/
def c33 : Prop :=
  (∀ a : ℕ → ℕ, CP a 2 → LeastCP a 2 → (∃ r, a 0 = r ^ 2) ∧ ∃ r, a 2 = r ^ 2) ∧
    (∀ a : ℕ → ℕ, CP a 3 → LeastCP a 3 → (∃ r, a 0 = r ^ 3) ∧ ∃ r, a 3 = r ^ 3)

theorem c33_true : c33 := by
  refine ⟨fun a h hl => ?_, fun a h hl => ?_⟩
  · obtain ⟨p, q, _, h0, hn⟩ := least_extremes h hl
    exact ⟨⟨q, h0⟩, ⟨p, hn⟩⟩
  · obtain ⟨p, q, _, h0, hn⟩ := least_extremes h hl
    exact ⟨⟨q, h0⟩, ⟨p, hn⟩⟩

/-- euclid-elements-viii-3. "If as many numbers as we please in continued proportion be the least of
those which have the same ratio with them, the extremes of them are prime to one another." -/
def c34 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), 2 ≤ n → CP a n → LeastCP a n → Nat.Coprime (a 0) (a n)

theorem c34_true : c34 := by
  intro n a _ h hl
  obtain ⟨p, q, hcop, h0, hn⟩ := least_extremes h hl
  rw [h0, hn]; exact Nat.Coprime.pow n n hcop.symm

/-- euclid-elements-viii-4. "Given as many ratios as we please in least numbers, to find numbers in
continued proportion which are the least in the given ratios." The ratios are `p i : q i`, `i < n`,
each in least numbers (coprime); the numbers found are `a 0, …, a n` with `a i : a (i+1) = p i : q i`. -/
def c35 : Prop :=
  ∀ (n : ℕ) (p q : ℕ → ℕ), 1 ≤ n → (∀ i < n, 0 < p i ∧ 0 < q i ∧ Nat.Coprime (p i) (q i)) →
    ∃ a : ℕ → ℕ, (∀ i ≤ n, 0 < a i) ∧ (∀ i < n, a i * q i = a (i + 1) * p i) ∧
      ∀ b : ℕ → ℕ, (∀ i ≤ n, 0 < b i) → (∀ i < n, b i * q i = b (i + 1) * p i) →
        ∀ i ≤ n, a i ≤ b i

theorem c35_true : c35 := by
  classical
  intro n p q _ hpq
  let V : (ℕ → ℕ) → Prop := fun b =>
    (∀ i ≤ n, 0 < b i) ∧ ∀ i < n, b i * q i = b (i + 1) * p i
  have hb0 : V (fun i => (∏ j ∈ Finset.range i, q j) * ∏ j ∈ Finset.Ico i n, p j) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · apply Nat.mul_pos
      · exact Finset.prod_pos fun j hj => (hpq j (by simp at hj; omega)).2.1
      · exact Finset.prod_pos fun j hj => (hpq j (by simp at hj; omega)).1
    · dsimp only
      rw [Finset.prod_range_succ, Finset.prod_eq_prod_Ico_succ_bot hi]; ring
  have hex : ∃ m, ∃ b, V b ∧ b 0 = m := ⟨_, _, hb0, rfl⟩
  obtain ⟨a, ha, ha0⟩ := Nat.find_spec hex
  refine ⟨a, ha.1, ha.2, fun b hb hbr i hi => ?_⟩
  have hmin : a 0 ≤ b 0 := by rw [ha0]; exact Nat.find_min' hex ⟨b, ⟨hb, hbr⟩, rfl⟩
  have key := sr2 (fun i hi => (hpq i hi).1) ha.2 hbr i hi
  apply Nat.le_of_mul_le_mul_right _ (ha.1 0 (Nat.zero_le _))
  calc a i * a 0 ≤ a i * b 0 := Nat.mul_le_mul le_rfl hmin
    _ = b i * a 0 := key.symm

/-- euclid-elements-viii-5. "Plane numbers have to one another the ratio compounded of the ratios
of their sides." The plane numbers are `a b` and `c d`. -/
def c36 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → Compound (a * b) (c * d) a c b d

theorem c36_true : c36 := by
  intro a b c d _ _ _ _; unfold Compound; ring

/-- euclid-elements-viii-6. "If there be as many numbers as we please in continued proportion, and
the first do not measure the second, neither will any other measure any other." Read (as in Euclid's
proof) as: no term measures any later term. -/
def c37 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), 2 ≤ n → CP a n → ¬ a 0 ∣ a 1 →
    ∀ i j, i < j → j ≤ n → ¬ a i ∣ a j

theorem c37_true : c37 := fun _ _ hn h h01 => no_measure h h01 (by omega)

/-- euclid-elements-viii-7. "If there be as many numbers as we please in continued proportion, and
the first measure the last, it will measure the second also." -/
def c38 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), 2 ≤ n → CP a n → a 0 ∣ a n → a 0 ∣ a 1

theorem c38_true : c38 := by
  intro n a hn h hd
  by_contra h01
  exact no_measure h h01 (by omega) 0 n (by omega) le_rfl hd

/-- euclid-elements-viii-8. "If between two numbers there fall numbers in continued proportion with
them, then, however many numbers fall between them in continued proportion, so many will also fall
in continued proportion between the numbers which have the same ratio with the original numbers." -/
def c39 : Prop :=
  ∀ k a b c d : ℕ, 0 < c → 0 < d → a * d = b * c → Between k a b → Between k c d

theorem c39_true : c39 := by
  rintro k a b c d hc hd hr ⟨s, hs, rfl, rfl⟩
  obtain ⟨C, p, q, hC, hp, hq, hcop, hf⟩ := struct hs
  rw [hf 0 (Nat.zero_le _), hf (k + 1) le_rfl] at hr
  simp only [pow_zero, mul_one, Nat.sub_zero, Nat.sub_self] at hr
  have hr2 : q ^ (k + 1) * d = p ^ (k + 1) * c :=
    Nat.eq_of_mul_eq_mul_left hC (by simpa only [mul_assoc] using hr)
  have hdv : q ^ (k + 1) ∣ c :=
    (Nat.Coprime.pow (k + 1) (k + 1) hcop.symm).dvd_of_dvd_mul_left ⟨d, hr2.symm⟩
  obtain ⟨e, rfl⟩ := hdv
  have hd' : d = p ^ (k + 1) * e :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hq (k + 1)) (by rw [hr2]; ring)
  subst hd'
  have he : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  refine ⟨fun i => e * p ^ i * q ^ (k + 1 - i), geo_CP he hp hq (k + 1), ?_, ?_⟩
  · simp only [pow_zero, mul_one, Nat.sub_zero]; ring
  · simp only [Nat.sub_self, pow_zero, mul_one]; ring

/-- euclid-elements-viii-9. "If two numbers be prime to one another, and numbers fall between them
in continued proportion, then, however many numbers fall between them in continued proportion, so
many will also fall between each of them and a unit in continued proportion." -/
def c40 : Prop :=
  ∀ k a b : ℕ, Nat.Coprime a b → Between k a b → Between k 1 a ∧ Between k 1 b

theorem c40_true : c40 := by
  rintro k a b hab ⟨s, hs, rfl, rfl⟩
  obtain ⟨C, p, q, hC, hp, hq, hcop, hf⟩ := struct hs
  have h0 : s 0 = C * q ^ (k + 1) := by rw [hf 0 (Nat.zero_le _)]; simp
  have hN : s (k + 1) = C * p ^ (k + 1) := by rw [hf _ le_rfl]; simp
  rw [h0, hN] at hab ⊢
  have hcc := (hab.coprime_dvd_left (dvd_mul_right C _)).coprime_dvd_right (dvd_mul_right C _)
  have hC1 : C = 1 := by simpa using hcc
  subst hC1
  exact ⟨⟨fun i => 1 * q ^ i * 1 ^ (k + 1 - i), geo_CP one_pos hq one_pos _, by simp, by simp⟩,
    ⟨fun i => 1 * p ^ i * 1 ^ (k + 1 - i), geo_CP one_pos hp one_pos _, by simp, by simp⟩⟩

/-- euclid-elements-viii-10. "If numbers fall between each of two numbers and a unit in continued
proportion, however many numbers fall between each of them and a unit in continued proportion, so
many also will fall between the numbers themselves in continued proportion." -/
def c41 : Prop := ∀ k a b : ℕ, Between k 1 a → Between k 1 b → Between k a b

theorem c41_true : c41 := by
  rintro k a b ⟨s, hs, hs0, rfl⟩ ⟨t, ht, ht0, rfl⟩
  obtain ⟨C, p, q, hC, hp, hq, -, hf⟩ := struct hs
  obtain ⟨D, u, v, hD, hu, hv, -, hg⟩ := struct ht
  have hC1 : C = 1 := by
    rw [hf 0 (Nat.zero_le _)] at hs0; simp at hs0
    exact hs0.1
  have hD1 : D = 1 := by
    rw [hg 0 (Nat.zero_le _)] at ht0; simp at ht0
    exact ht0.1
  have sN : s (k + 1) = p ^ (k + 1) := by rw [hf _ le_rfl, hC1]; simp
  have tN : t (k + 1) = u ^ (k + 1) := by rw [hg _ le_rfl, hD1]; simp
  refine ⟨fun i => 1 * u ^ i * p ^ (k + 1 - i), geo_CP one_pos hu hp _, ?_, ?_⟩
  · rw [sN]; simp
  · rw [tN]; simp

/-- euclid-elements-viii-11. "Between two square numbers there is one mean proportional number, and
the square has to the square the ratio duplicate of that which the side has to the side." -/
def c42 : Prop := ∀ x y : ℕ, 0 < x → 0 < y → Between 1 (x ^ 2) (y ^ 2) ∧ Dup (x ^ 2) (y ^ 2) x y

theorem c42_true : c42 := by
  intro x y hx hy
  exact ⟨between1_of (by positivity) (Nat.mul_pos hx hy) (by positivity) (by ring),
    by unfold Dup; ring⟩

/-- euclid-elements-viii-12. "Between two cube numbers there are two mean proportional numbers, and
the cube has to the cube the ratio triplicate of that which the side has to the side." -/
def c43 : Prop := ∀ x y : ℕ, 0 < x → 0 < y → Between 2 (x ^ 3) (y ^ 3) ∧ Trip (x ^ 3) (y ^ 3) x y

theorem c43_true : c43 := by
  intro x y hx hy
  exact ⟨between2_of (by positivity) (by positivity : 0 < x ^ 2 * y) (by positivity : 0 < x * y ^ 2)
    (by positivity) (by ring) (by ring), by unfold Trip; ring⟩

/-- euclid-elements-viii-13. "If there be as many numbers as we please in continued proportion, and
each by multiplying itself make some number, the products will be proportional; and, if the original
numbers by multiplying the products make certain numbers, the latter will also be proportional;
and this always happens with the extremes" (read, as Heath does, as: so it goes on for every further
power, each formed by multiplying the last products by the original numbers). -/
def c44 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), 2 ≤ n → CP a n →
    CP (fun i => a i * a i) n ∧ CP (fun i => a i * (a i * a i)) n ∧
      ∀ k, 1 ≤ k → CP (fun i => a i ^ k) n

theorem c44_true : c44 := by
  intro n a _ h
  refine ⟨⟨fun i hi => Nat.mul_pos (h.1 i hi) (h.1 i hi), fun i hi => ?_⟩,
    ⟨fun i hi => Nat.mul_pos (h.1 i hi) (Nat.mul_pos (h.1 i hi) (h.1 i hi)), fun i hi => ?_⟩, ?_⟩
  · have e := h.2 i hi
    calc a i * a i * (a (i + 2) * a (i + 2)) = (a i * a (i + 2)) * (a i * a (i + 2)) := by ring
      _ = _ := by rw [e]
  · have e := h.2 i hi
    calc a i * (a i * a i) * (a (i + 2) * (a (i + 2) * a (i + 2)))
        = (a i * a (i + 2)) * ((a i * a (i + 2)) * (a i * a (i + 2))) := by ring
      _ = _ := by rw [e]; ring
  · intro k _
    refine ⟨fun i hi => pow_pos (h.1 i hi) k, fun i hi => ?_⟩
    show a i ^ k * a (i + 2) ^ k = a (i + 1) ^ k * a (i + 1) ^ k
    rw [← mul_pow, ← mul_pow, h.2 i hi]

/-- euclid-elements-viii-14. "If a square measure a square, the side will also measure the side; and,
if the side measure the side, the square will also measure the square." -/
def c45 : Prop := ∀ x y : ℕ, 0 < x → 0 < y → (x ^ 2 ∣ y ^ 2 → x ∣ y) ∧ (x ∣ y → x ^ 2 ∣ y ^ 2)

theorem c45_true : c45 := fun _ _ _ _ =>
  ⟨(Nat.pow_dvd_pow_iff two_ne_zero).mp, fun h => pow_dvd_pow_of_dvd h 2⟩

/-- euclid-elements-viii-15. "If a cube number measure a cube number, the side will also measure the
side; and, if the side measure the side, the cube will also measure the cube." -/
def c46 : Prop := ∀ x y : ℕ, 0 < x → 0 < y → (x ^ 3 ∣ y ^ 3 → x ∣ y) ∧ (x ∣ y → x ^ 3 ∣ y ^ 3)

theorem c46_true : c46 := fun _ _ _ _ =>
  ⟨(Nat.pow_dvd_pow_iff (by norm_num)).mp, fun h => pow_dvd_pow_of_dvd h 3⟩

/-- euclid-elements-viii-16. "If a square number do not measure a square number, neither will the
side measure the side; and, if the side do not measure the side, neither will the square measure the
square." -/
def c47 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → (¬ x ^ 2 ∣ y ^ 2 → ¬ x ∣ y) ∧ (¬ x ∣ y → ¬ x ^ 2 ∣ y ^ 2)

theorem c47_true : c47 := fun _ _ _ _ =>
  ⟨fun h h' => h (pow_dvd_pow_of_dvd h' 2), fun h h' => h ((Nat.pow_dvd_pow_iff two_ne_zero).mp h')⟩

/-- euclid-elements-viii-17. "If a cube number do not measure a cube number, neither will the side
measure the side; and, if the side do not measure the side, neither will the cube measure the
cube." -/
def c48 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → (¬ x ^ 3 ∣ y ^ 3 → ¬ x ∣ y) ∧ (¬ x ∣ y → ¬ x ^ 3 ∣ y ^ 3)

theorem c48_true : c48 := fun _ _ _ _ =>
  ⟨fun h h' => h (pow_dvd_pow_of_dvd h' 3),
    fun h h' => h ((Nat.pow_dvd_pow_iff (by norm_num)).mp h')⟩

/-- euclid-elements-viii-18. "Between two similar plane numbers there is one mean proportional
number; and the plane number has to the plane number the ratio duplicate of that which the
corresponding side has to the corresponding side." Planes `a b`, `c d` with `a : b = c : d`. -/
def c49 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → a * d = b * c →
    Between 1 (a * b) (c * d) ∧ Dup (a * b) (c * d) a c ∧ Dup (a * b) (c * d) b d

theorem c49_true : c49 := by
  intro a b c d ha hb hc hd h
  refine ⟨between1_of (Nat.mul_pos ha hb) (Nat.mul_pos hb hc) (Nat.mul_pos hc hd) ?_, ?_, ?_⟩
  · calc a * b * (c * d) = b * c * (a * d) := by ring
      _ = b * c * (b * c) := by rw [h]
  · unfold Dup
    calc a * b * c ^ 2 = a * c * (b * c) := by ring
      _ = a * c * (a * d) := by rw [h]
      _ = c * d * a ^ 2 := by ring
  · unfold Dup
    calc a * b * d ^ 2 = b * d * (a * d) := by ring
      _ = b * d * (b * c) := by rw [h]
      _ = c * d * b ^ 2 := by ring

/-- euclid-elements-viii-19. "Between two similar solid numbers there fall two mean proportional
numbers; and the solid number has to the similar solid number the ratio triplicate of that which the
corresponding side has to the corresponding side." Solids `a b e`, `c d f` with
`a : c = b : d = e : f`. -/
def c50 : Prop :=
  ∀ a b e c d f : ℕ, 0 < a → 0 < b → 0 < e → 0 < c → 0 < d → 0 < f →
    a * d = b * c → a * f = e * c →
    Between 2 (a * b * e) (c * d * f) ∧ Trip (a * b * e) (c * d * f) a c ∧
      Trip (a * b * e) (c * d * f) b d ∧ Trip (a * b * e) (c * d * f) e f

theorem c50_true : c50 := by
  intro a b e c d f ha hb he hc hd hf h1 h2
  have h3 : b * f = d * e := by
    apply Nat.eq_of_mul_eq_mul_left ha
    calc a * (b * f) = b * (a * f) := by ring
      _ = e * (b * c) := by rw [h2]; ring
      _ = e * (a * d) := by rw [h1]
      _ = a * (d * e) := by ring
  refine ⟨between2_of (by positivity) (by positivity : 0 < b * c * e) (by positivity : 0 < c * d * e)
    (by positivity) ?_ ?_, ?_, ?_, ?_⟩
  · calc a * b * e * (c * d * e) = b * c * e * e * (a * d) := by ring
      _ = b * c * e * e * (b * c) := by rw [h1]
      _ = b * c * e * (b * c * e) := by ring
  · calc b * c * e * (c * d * f) = c * c * d * e * (b * f) := by ring
      _ = c * c * d * e * (d * e) := by rw [h3]
      _ = c * d * e * (c * d * e) := by ring
  · unfold Trip
    calc a * b * e * c ^ 3 = a * c * (b * c) * (e * c) := by ring
      _ = a * c * (a * d) * (a * f) := by rw [h1, h2]
      _ = c * d * f * a ^ 3 := by ring
  · unfold Trip
    calc a * b * e * d ^ 3 = b * d * (a * d) * (d * e) := by ring
      _ = b * d * (b * c) * (b * f) := by rw [h1, h3]
      _ = c * d * f * b ^ 3 := by ring
  · unfold Trip
    calc a * b * e * f ^ 3 = e * f * (a * f) * (b * f) := by ring
      _ = e * f * (e * c) * (d * e) := by rw [h2, h3]
      _ = c * d * f * e ^ 3 := by ring

end OldestOpen.Listed.r2u07
