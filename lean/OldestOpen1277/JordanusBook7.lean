import Mathlib

/-!
# Jordanus de Nemore, *De elementis arithmetice artis*, Book VII (c. 1215–1235 CE)

Formal statements and machine-checked proofs for the closing number-theory propositions of
Book VII (`VII.50–60` in Lefèvre d'Étaples's 1496/1514 editions, corresponding to Busard's
Book VII ending at Euclid IX.36), including the explicit proof that `45045 = 5 * 7 * 9 * 11 * 13`
is odd and abundant using only standard axioms.

Source: J. Faber Stapulensis (Jacques Lefèvre d'Étaples), ed., *Arithmetica decem libris
demonstrata* (Paris, 1496; 2nd ed. 1514, PDF pp. 46–48).
-/

namespace OldestOpen1277.JordanusBook7

/-- An evenly-even number (*pariter par*): a positive power of `2` (`2 ^ k` with `k ≥ 1`). -/
def PariterPar (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k

/-- An oddly-even number (*impariter par*): `2 ^ k * m` with `k ≥ 2` and `m > 1` odd. -/
def ImpariterPar (n : ℕ) : Prop :=
  ∃ k m : ℕ, 2 ≤ k ∧ Odd m ∧ 1 < m ∧ n = 2 ^ k * m

/-- A deficient number (*numerus diminutus*): positive with proper-divisor sum `< n`. -/
def Deficient (n : ℕ) : Prop :=
  0 < n ∧ ∑ d ∈ n.properDivisors, d < n

/-- An abundant number (*numerus abundans*): positive with proper-divisor sum `> n`. -/
def Abundant (n : ℕ) : Prop :=
  0 < n ∧ n < ∑ d ∈ n.properDivisors, d

private lemma geom2 (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

private lemma eq_two_pow_mul_odd : ∀ n : ℕ, 0 < n → ∃ k m : ℕ, n = 2 ^ k * m ∧ Odd m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos
    by_cases he : 2 ∣ n
    · obtain ⟨q, rfl⟩ := he
      have hq : 0 < q := by omega
      have hlt : q < 2 * q := by omega
      obtain ⟨k, m, hqm, hm⟩ := ih q hlt hq
      refine ⟨k + 1, m, ?_, hm⟩
      rw [hqm, pow_succ', mul_assoc]
    · exact ⟨0, n, by simp, ⟨n / 2, by omega⟩⟩

private lemma four_dvd_of_pariter_gt_two {x : ℕ} (hx : PariterPar x) (hgt : 2 < x) : 4 ∣ x := by
  rcases hx with ⟨k, hk, rfl⟩
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk1 : k = 1 := by omega
    subst hk1
    norm_num at hgt
  refine ⟨2 ^ (k - 2), ?_⟩
  have : k = 2 + (k - 2) := by omega
  conv_lhs => rw [this, pow_add]
  norm_num

private lemma four_dvd_of_impariter {x : ℕ} (hx : ImpariterPar x) : 4 ∣ x := by
  rcases hx with ⟨k, m, hk, _, _, rfl⟩
  refine ⟨2 ^ (k - 2) * m, ?_⟩
  have : k = 2 + (k - 2) := by omega
  conv_lhs => rw [this, pow_add]
  ring

private lemma four_dvd_sum_list (L : List ℕ)
    (hL : ∀ x ∈ L, ImpariterPar x ∨ (PariterPar x ∧ 2 < x)) : 4 ∣ L.sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons]
    have hx : 4 ∣ x := by
      rcases hL x (by simp) with h | ⟨h, hgt⟩
      · exact four_dvd_of_impariter h
      · exact four_dvd_of_pariter_gt_two h hgt
    have hxs : 4 ∣ xs.sum := ih (fun y hy => hL y (by simp [hy]))
    exact dvd_add hx hxs

private lemma pos_of_mem_prop50 {x : ℕ} (hx : ImpariterPar x ∨ (PariterPar x ∧ 2 < x)) : 0 < x := by
  rcases hx with ⟨k, m, _, _, hm, rfl⟩ | ⟨_, hgt⟩
  · have : 0 < 2 ^ k := by positivity
    nlinarith
  · omega

/-- **jordanus-vii-50** (VII.50): Any nonempty sum of oddly-even numbers and evenly-even numbers
greater than 2 is either evenly-even or oddly-even. -/
def Prop50 : Prop :=
  ∀ L : List ℕ, L ≠ [] →
    (∀ x ∈ L, ImpariterPar x ∨ (PariterPar x ∧ 2 < x)) →
    PariterPar L.sum ∨ ImpariterPar L.sum

theorem Prop50_true : Prop50 := by
  unfold Prop50
  intro L hne hL
  have h4 : 4 ∣ L.sum := four_dvd_sum_list L hL
  have hpos : 0 < L.sum := by
    cases L with
    | nil => exact absurd rfl hne
    | cons x xs =>
      simp only [List.sum_cons]
      have hx := pos_of_mem_prop50 (hL x (by simp))
      omega
  obtain ⟨k, m, hkm, hm⟩ := eq_two_pow_mul_odd L.sum hpos
  have hk2 : 2 ≤ k := by
    rcases hm with ⟨r, rfl⟩
    rcases h4 with ⟨q, hq⟩
    rw [hkm] at hq
    by_contra hk
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl <;> norm_num at hq <;> omega
  by_cases hm1 : m = 1
  · left
    refine ⟨k, by omega, ?_⟩
    rw [hkm, hm1, mul_one]
  · right
    have hm_gt : 1 < m := by
      rcases hm with ⟨r, rfl⟩
      omega
    exact ⟨k, m, hk2, hm, hm_gt, hkm⟩

/-- **jordanus-vii-51** (VII.51): For every `m ≥ 1`, there exist oddly-even numbers (`12`, `20`)
and `m` evenly-even numbers (`2 ^ (5 + j)`) whose sum is evenly-even (`2 ^ (5 + m)`). -/
def Prop51 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ImpariterPar 12 ∧ ImpariterPar 20 ∧
    (∀ j ∈ Finset.range m, PariterPar (2 ^ (5 + j))) ∧
    PariterPar (12 + 20 + ∑ j ∈ Finset.range m, 2 ^ (5 + j))

theorem Prop51_true : Prop51 := by
  unfold Prop51
  intro m _
  refine ⟨⟨2, 3, by omega, ⟨1, by norm_num⟩, by omega, by norm_num⟩,
    ⟨2, 5, by omega, ⟨2, by norm_num⟩, by omega, by norm_num⟩,
    fun j _ => ⟨5 + j, by omega, rfl⟩, ?_⟩
  refine ⟨5 + m, by omega, ?_⟩
  have hsum : ∀ n : ℕ, 12 + 20 + ∑ j ∈ Finset.range n, 2 ^ (5 + j) = 2 ^ (5 + n) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      have hpow : 2 ^ (5 + (n + 1)) = 2 ^ (5 + n) + 2 ^ (5 + n) := by
        rw [show 5 + (n + 1) = (5 + n) + 1 by omega, pow_succ]
        ring
      omega
  exact hsum m

/-- **jordanus-vii-52** (VII.52): For every `a ≥ 1`, there exist `a` evenly-even numbers
(`2 ^ (6 + j)`) and oddly-even numbers (`12`, `20`) whose sum is oddly-even. -/
def Prop52 : Prop :=
  ∀ a : ℕ, 1 ≤ a →
    ImpariterPar 12 ∧ ImpariterPar 20 ∧
    (∀ j ∈ Finset.range a, PariterPar (2 ^ (6 + j))) ∧
    ImpariterPar (12 + 20 + ∑ j ∈ Finset.range a, 2 ^ (6 + j))

theorem Prop52_true : Prop52 := by
  unfold Prop52
  intro a ha
  refine ⟨⟨2, 3, by omega, ⟨1, by norm_num⟩, by omega, by norm_num⟩,
    ⟨2, 5, by omega, ⟨2, by norm_num⟩, by omega, by norm_num⟩,
    fun j _ => ⟨6 + j, by omega, rfl⟩, ?_⟩
  have hsum : ∀ n : ℕ, 12 + 20 + ∑ j ∈ Finset.range n, 2 ^ (6 + j) =
      2 ^ 5 * (2 ^ (n + 1) - 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      have hp1 : 2 ^ (6 + n) = 2 ^ 5 * 2 ^ (n + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hp2 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
        ring
      rw [hp1, ← Nat.mul_add]
      congr 1
      omega
  have hpow_ge : 4 ≤ 2 ^ (a + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hpow_a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  refine ⟨5, 2 ^ (a + 1) - 1, by omega, ?_, by omega, hsum a⟩
  refine ⟨2 ^ a - 1, ?_⟩
  have hsplit : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
  omega

/-- **jordanus-vii-53** (VII.53): Every prime number is deficient. -/
def Prop53 : Prop :=
  ∀ p : ℕ, Nat.Prime p → Deficient p

theorem Prop53_true : Prop53 := by
  unfold Prop53
  intro p hp
  refine ⟨hp.pos, ?_⟩
  rw [Nat.Prime.properDivisors hp, Finset.sum_singleton]
  exact hp.one_lt

/-- **jordanus-vii-54** (VII.54): Every evenly-even number (`2 ^ k`, `k ≥ 1`) is deficient. -/
def Prop54 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Deficient (2 ^ k)

theorem Prop54_true : Prop54 := by
  unfold Prop54
  intro k _
  refine ⟨by positivity, ?_⟩
  have hsum : ∑ d ∈ (2 ^ k).divisors, d + 1 = 2 ^ (k + 1) := by
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    exact geom2 (k + 1)
  have hsplit := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 2 ^ k)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  omega

/-- **jordanus-vii-55** (VII.55): Every proper multiple of a perfect or abundant number
is abundant. -/
def Prop55 : Prop :=
  ∀ a k : ℕ, 0 < a → 2 ≤ k → (Nat.Perfect a ∨ Abundant a) → Abundant (k * a)

theorem Prop55_true : Prop55 := by
  unfold Prop55
  intro a k ha hk hpa
  have hge : a ≤ ∑ d ∈ a.properDivisors, d := by
    rcases hpa with hperf | hab
    · exact le_of_eq hperf.1.symm
    · exact le_of_lt hab.2
  have hk_pos : 0 < k := by omega
  have hpos : 0 < k * a := Nat.mul_pos hk_pos ha
  refine ⟨hpos, ?_⟩
  have hsub : insert 1 (a.properDivisors.image (k * ·)) ⊆ (k * a).properDivisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_properDivisors.mpr ⟨one_dvd _, by nlinarith⟩
    · rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hd' := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left k hd'.1, by nlinarith⟩
  have h1_not_mem : (1 : ℕ) ∉ a.properDivisors.image (k * ·) := by
    intro h
    rcases Finset.mem_image.mp h with ⟨d, _, hd⟩
    rcases d with _ | d <;> nlinarith
  have hle : ∑ x ∈ insert 1 (a.properDivisors.image (k * ·)), x ≤
      ∑ x ∈ (k * a).properDivisors, x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert h1_not_mem,
    Finset.sum_image (fun x _ y _ h => mul_left_cancel₀ (by omega) h),
    ← Finset.mul_sum] at hle
  nlinarith

/-- **jordanus-vii-56** (VII.56): Every proper divisor of a perfect number is deficient. -/
def Prop56 : Prop :=
  ∀ n a : ℕ, Nat.Perfect n → a ∣ n → a < n → 0 < a → Deficient a

theorem Prop56_true : Prop56 := by
  unfold Prop56
  intro n a hperf hdvd hlt ha
  refine ⟨ha, ?_⟩
  by_contra hnot
  have hge : a ≤ ∑ d ∈ a.properDivisors, d := by omega
  have hpa : Nat.Perfect a ∨ Abundant a := by
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact Or.inl ⟨heq.symm, ha⟩
    · exact Or.inr ⟨ha, hgt⟩
  obtain ⟨k, rfl⟩ := hdvd
  have hk2 : 2 ≤ k := by nlinarith
  have hab : Abundant (k * a) := Prop55_true a k ha hk2 hpa
  have hcomm : k * a = a * k := mul_comm k a
  rw [hcomm] at hab
  exact (ne_of_lt hab.2) hperf.1.symm

/-- **jordanus-vii-57-45045** (VII.57 marginal example): `45045 = 5 * 7 * 9 * 11 * 13` is
odd and abundant, verified via an explicit 7-element subset of its proper divisors
(using only standard axioms). -/
def Prop57_45045 : Prop :=
  5 * 7 * 9 * 11 * 13 = 45045 ∧ Odd 45045 ∧ Abundant 45045

theorem Prop57_45045_true : Prop57_45045 := by
  unfold Prop57_45045
  refine ⟨by norm_num, ⟨22522, by norm_num⟩, ⟨by norm_num, ?_⟩⟩
  let S : Finset ℕ := {15015, 9009, 6435, 5005, 4095, 3465, 3003}
  have hsub : S ⊆ (45045 : ℕ).properDivisors := by
    intro d hd
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨by norm_num, by norm_num⟩
  have hle : ∑ d ∈ S, d ≤ ∑ d ∈ (45045 : ℕ).properDivisors, d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hsum : ∑ d ∈ S, d = 46027 := by
    simp only [S]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton]
    norm_num
  omega

/-- **jordanus-vii-57** (VII.57): For every odd positive integer `a`, there exists an odd
abundant number divisible by `a`. -/
def Prop57 : Prop :=
  ∀ a : ℕ, Odd a → ∃ n : ℕ, Odd n ∧ Abundant n ∧ a ∣ n

theorem Prop57_true : Prop57 := by
  unfold Prop57
  intro a ha
  have h45 := Prop57_45045_true
  by_cases ha1 : a = 1
  · subst ha1
    exact ⟨45045, h45.2.1, h45.2.2, one_dvd 45045⟩
  · have ha2 : 2 ≤ a := by
      rcases ha with ⟨r, rfl⟩
      omega
    refine ⟨a * 45045, ha.mul h45.2.1, ?_, dvd_mul_right a 45045⟩
    exact Prop55_true 45045 a (by norm_num) ha2 (Or.inr h45.2.2)

/-- **jordanus-vii-58** (VII.58): If `a * p` is perfect with `p` prime, and `0 < d < p`
does not divide `a`, then `a * d` is abundant. -/
def Prop58 : Prop :=
  ∀ a p d : ℕ, Nat.Prime p → Nat.Perfect (a * p) → 0 < d → d < p → ¬ d ∣ a → Abundant (a * d)

theorem Prop58_true : Prop58 := by
  unfold Prop58
  intro a p d hp hperf hd_pos hd_lt hd_ndvd
  have ha_pos : 0 < a := by
    have := hperf.2
    rcases a with _ | a
    · simp at this
    · omega
  have hd2 : 2 ≤ d := by
    by_contra h
    have hd1 : d = 1 := by omega
    subst hd1
    exact hd_ndvd (one_dvd a)
  refine ⟨Nat.mul_pos ha_pos hd_pos, ?_⟩
  -- Upper bound on `a * p` via `(a * p).properDivisors ⊆ a.divisors ∪ (p * a.properDivisors)`
  have hcov : (a * p).properDivisors ⊆ a.divisors ∪ a.properDivisors.image (p * ·) := by
    intro x hx
    have hx' := Nat.mem_properDivisors.mp hx
    by_cases hpx : p ∣ x
    · obtain ⟨u, rfl⟩ := hpx
      have hu_dvd : u ∣ a := by
        rcases hx'.1 with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hp0 : p ≠ 0 := hp.ne_zero
        have : p * a = p * (u * q) := by linarith
        exact mul_left_cancel₀ hp0 this
      have hu_lt : u < a := by nlinarith [hp.pos]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,
        Nat.mem_properDivisors.mpr ⟨hu_dvd, hu_lt⟩, rfl⟩)
    · have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hpx).symm
      have hxa : x ∣ a := hcop.dvd_of_dvd_mul_right hx'.1
      exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨hxa, by omega⟩)
  have hle_ap : a * p ≤ ∑ x ∈ a.divisors ∪ a.properDivisors.image (p * ·), x := by
    rw [← hperf.1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => Nat.zero_le _)
  have hunion_le : ∑ x ∈ a.divisors ∪ a.properDivisors.image (p * ·), x ≤
      (∑ x ∈ a.divisors, x) + ∑ x ∈ a.properDivisors.image (p * ·), x := by
    have := Finset.sum_union_inter (s₁ := a.divisors) (s₂ := a.properDivisors.image (p * ·))
      (f := id)
    simp only [id_eq] at this
    omega
  have himg_p : ∑ x ∈ a.properDivisors.image (p * ·), x = p * ∑ u ∈ a.properDivisors, u := by
    rw [Finset.sum_image (fun x _ y _ h => mul_left_cancel₀ hp.ne_zero h), ← Finset.mul_sum]
  have hdiv_a := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := a)
  have hup : a * p ≤ a + (p + 1) * ∑ u ∈ a.properDivisors, u := by
    linarith
  -- Lower bound on `∑ (a * d).properDivisors` via disjoint union `a.divisors ∪ (d * a.properDivisors)`
  have hsub_ad : a.divisors ∪ a.properDivisors.image (d * ·) ⊆ (a * d).properDivisors := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · have hxa : x ∣ a := (Nat.mem_divisors.mp hx1).1
      have hxle : x ≤ a := Nat.le_of_dvd ha_pos hxa
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hxa d, by nlinarith⟩
    · rcases Finset.mem_image.mp hx2 with ⟨u, hu, rfl⟩
      have hu' := Nat.mem_properDivisors.mp hu
      refine Nat.mem_properDivisors.mpr ⟨?_, by nlinarith⟩
      rw [mul_comm a d]
      exact mul_dvd_mul_left d hu'.1
  have hdisj : Disjoint a.divisors (a.properDivisors.image (d * ·)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨u, _, rfl⟩
    have hdu : d * u ∣ a := (Nat.mem_divisors.mp hx1).1
    exact hd_ndvd (dvd_trans (dvd_mul_right d u) hdu)
  have hlow_ad : ∑ x ∈ a.divisors ∪ a.properDivisors.image (d * ·), x ≤
      ∑ x ∈ (a * d).properDivisors, x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_ad (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_union hdisj,
    Finset.sum_image (fun x _ y _ h => mul_left_cancel₀ (by omega) h),
    ← Finset.mul_sum, hdiv_a] at hlow_ad
  -- Combine `hup` and `hlow_ad`
  nlinarith

/-- **jordanus-vii-59** (VII.59): If `a * b` is perfect or abundant and `b` properly divides `c`,
then `a * c` is abundant. -/
def Prop59 : Prop :=
  ∀ a b c : ℕ, (Nat.Perfect (a * b) ∨ Abundant (a * b)) → b ∣ c → b < c → Abundant (a * c)

theorem Prop59_true : Prop59 := by
  unfold Prop59
  intro a b c hpa hdvd hlt
  have hab_pos : 0 < a * b := by
    rcases hpa with hp | ha
    · exact hp.2
    · exact ha.1
  have hb_pos : 0 < b := by
    rcases b with _ | b
    · simp at hab_pos
    · omega
  obtain ⟨k, rfl⟩ := hdvd
  have hk2 : 2 ≤ k := by nlinarith
  have heq : a * (b * k) = k * (a * b) := by ring
  rw [heq]
  exact Prop55_true (a * b) k hab_pos hk2 hpa

/-- **jordanus-vii-60** (VII.60 = Euclid IX.36): If `∑_{i=0}^{k} 2^i = 2^(k+1) - 1` is prime,
then `2^k * ∑_{i=0}^{k} 2^i` is a perfect number. -/
def Prop60 : Prop :=
  ∀ k : ℕ, Nat.Prime (∑ i ∈ Finset.range (k + 1), 2 ^ i) →
    Nat.Perfect (2 ^ k * ∑ i ∈ Finset.range (k + 1), 2 ^ i)

theorem Prop60_true : Prop60 := by
  unfold Prop60
  intro k hp
  set p := ∑ i ∈ Finset.range (k + 1), 2 ^ i with hpdef
  have hg : p + 1 = 2 ^ (k + 1) := geom2 (k + 1)
  have hodd : Odd p := hp.odd_of_ne_two (by
    intro h
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    omega)
  have hcop : Nat.Coprime (2 ^ k) p := (Nat.coprime_two_left.mpr hodd).pow_left k
  have hpos : 0 < 2 ^ k * p := Nat.mul_pos (by positivity) hp.pos
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, ← hpdef,
    ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hp, hg]
  ring

end OldestOpen1277.JordanusBook7
