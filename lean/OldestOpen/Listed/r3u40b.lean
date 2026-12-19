import Mathlib

/-!
# r3u40, half b: Nicomachus, Introduction to Arithmetic II.14-27

Conventions (beyond rules R1-R18):
* "Numbers" are positive naturals. Differences of numbers are taken in `ℤ` where the order of
  the terms is not fixed by the hypotheses.
* A heteromecic (oblong) number is `m * (m + 1)` with `m ≥ 1`.
* Ratios of numbers are stated by cross-multiplication (`x : y = u : v` as `x * v = y * u`).
* Harmonic mean (Nicomachus' definition): `b` is harmonic between `a < c` when the greatest is
  to the least as the excess of the greatest over the mean is to the excess of the mean over the
  least, i.e. `c * (b - a) = a * (c - b)`.
* A continued (geometric) proportion `t 0, t 1, …, t K` of numbers: all terms positive and
  `t i * t (i+2) = t (i+1)^2`; it inserts `K - 1` means between `t 0` and `t K`.
* "Ends in the same" (c29): Greek alphabetic numerals write the units digit last, so the
  ending is the residue mod 10; the sides considered are the units 1..9.
* The cube (c27) is modelled combinatorially: vertices `Bool × Bool × Bool` (corners of the
  cube of side `n`), edges join vertices differing in one coordinate (each of length `n`),
  faces are the six coordinate facets `(i, b)` (each the square of side `n`).
-/

namespace OldestOpen.Listed.r3u40

namespace Hb

/-- Vertices of a cube. -/
abbrev CV := Bool × Bool × Bool

/-- The `i`-th coordinate of a cube vertex. -/
def coord (v : CV) : Fin 3 → Bool
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2

/-- Number of coordinates in which two vertices differ. -/
def ndiff (v w : CV) : ℕ :=
  (if v.1 = w.1 then 0 else 1) + (if v.2.1 = w.2.1 then 0 else 1) +
    (if v.2.2 = w.2.2 then 0 else 1)

/-- The edge graph of the cube. -/
def cubeGraph : SimpleGraph CV where
  Adj v w := ndiff v w = 1
  symm := ⟨fun v w (h : ndiff v w = 1) => by
    show ndiff w v = 1
    unfold ndiff at *
    rcases v with ⟨a, b, c⟩; rcases w with ⟨d, e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp_all⟩
  loopless := ⟨fun v (h : ndiff v v = 1) => by unfold ndiff at h; simp at h⟩

instance : DecidableRel cubeGraph.Adj := fun v w => inferInstanceAs (Decidable (ndiff v w = 1))

/-- The face of the cube where coordinate `i` equals `b`. -/
def face (i : Fin 3) (b : Bool) : Finset CV := Finset.univ.filter (fun v => coord v i = b)

/-- Harmonic mean in Nicomachus' sense. -/
def Harm (a b c : ℤ) : Prop := c * (b - a) = a * (c - b)

/-- A continued proportion of numbers `t 0, …, t K`. -/
def CP (t : ℕ → ℕ) (K : ℕ) : Prop :=
  (∀ i ≤ K, 0 < t i) ∧ ∀ i, i + 2 ≤ K → t i * t (i + 2) = t (i + 1) ^ 2

/-- `t` inserts `K - 1` geometric means between `a` and `b`. -/
def Means (a b K : ℕ) (t : ℕ → ℕ) : Prop := t 0 = a ∧ t K = b ∧ CP t K

lemma cp_ratio {t : ℕ → ℕ} {K : ℕ} (h : CP t K) :
    ∀ j, j + 1 ≤ K → t (j + 1) * t 0 = t j * t 1 := by
  intro j
  induction j with
  | zero => intro _; ring
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h.2 j (by omega)
    have hp : 0 < t j := h.1 j (by omega)
    rw [show j + 1 + 1 = j + 2 from rfl]
    apply Nat.eq_of_mul_eq_mul_left hp
    calc t j * (t (j + 2) * t 0) = (t j * t (j + 2)) * t 0 := by ring
      _ = t (j + 1) ^ 2 * t 0 := by rw [h2]
      _ = t (j + 1) * (t (j + 1) * t 0) := by ring
      _ = t (j + 1) * (t j * t 1) := by rw [h1]
      _ = t j * (t (j + 1) * t 1) := by ring

lemma cp_pow {t : ℕ → ℕ} {K : ℕ} (h : CP t K) :
    ∀ j, j + 1 ≤ K → t 1 ^ (j + 1) = t 0 ^ j * t (j + 1) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := cp_ratio h (j + 1) hj
    calc t 1 ^ (j + 1 + 1) = t 1 ^ (j + 1) * t 1 := pow_succ _ _
      _ = t 0 ^ j * (t (j + 1) * t 1) := by rw [h1]; ring
      _ = t 0 ^ j * (t (j + 1 + 1) * t 0) := by rw [h2]
      _ = t 0 ^ (j + 1) * t (j + 1 + 1) := by ring

lemma cp_rev {t : ℕ → ℕ} {K : ℕ} (h : CP t K) : CP (fun i => t (K - i)) K := by
  refine ⟨fun i hi => h.1 _ (by omega), fun i hi => ?_⟩
  have := h.2 (K - i - 2) (by omega)
  rw [show K - i - 2 + 2 = K - i by omega, show K - i - 2 + 1 = K - (i + 1) by omega] at this
  show t (K - i) * t (K - (i + 2)) = t (K - (i + 1)) ^ 2
  rw [show K - (i + 2) = K - i - 2 by omega, mul_comm]
  exact this

lemma cp_powers {t : ℕ → ℕ} {K : ℕ} (h : CP t K) (hK : 1 ≤ K)
    (hc : Nat.Coprime (t 0) (t K)) : (∃ e, t K = e ^ K) ∧ (∃ f, t 0 = f ^ K) := by
  have key : ∀ s : ℕ → ℕ, CP s K → Nat.Coprime (s 0) (s K) → ∃ e, s K = e ^ K := by
    intro s hs hcs
    obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    have hp := cp_pow hs j le_rfl
    have hcop : Nat.Coprime (s (j + 1)) (s 0 ^ j) := (Nat.Coprime.pow_left j hcs).symm
    have e : s (j + 1) * s 0 ^ j = s 1 ^ (j + 1) := by rw [hp]; ring
    exact exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) e
  refine ⟨key t h hc, ?_⟩
  have := key (fun i => t (K - i)) (cp_rev h) (by simpa using hc.symm)
  simpa using this

lemma no_pow (A m K f e : ℕ) (hA : 1 ≤ A) (hm : 1 ≤ m) (hmK : m < K)
    (h1 : A ^ m = f ^ K) (h2 : (A + 1) ^ m = e ^ K) : False := by
  have hK0 : K ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hf : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · subst h; rw [zero_pow hK0] at h1
      exact absurd h1 (by positivity)
    · exact h
  have hfA : f ≤ A := by
    have : f ^ m ≤ A ^ m := by rw [h1]; exact Nat.pow_le_pow_right hf hmK.le
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hm0).mp this
  have hfe : f + 1 ≤ e := by
    have : f ^ K < e ^ K := by
      rw [← h1, ← h2]; exact Nat.pow_lt_pow_left (by omega) hm0
    exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hK0).mp this
  have s1 : ((A + 1) * f) ^ m ≤ ((f + 1) * A) ^ m := Nat.pow_le_pow_left (by nlinarith) m
  have s2 : f ^ (K - m) < (f + 1) ^ (K - m) := Nat.pow_lt_pow_left (by omega) (by omega)
  have s3 : (f + 1) ^ K ≤ e ^ K := Nat.pow_le_pow_left hfe K
  have hfm : 0 < f ^ m := by positivity
  have eK : f ^ K = f ^ m * f ^ (K - m) := by rw [← pow_add]; congr 1; omega
  have eK' : (f + 1) ^ K = (f + 1) ^ m * (f + 1) ^ (K - m) := by
    rw [← pow_add]; congr 1; omega
  have : (A + 1) ^ m * f ^ m < (A + 1) ^ m * f ^ m := by
    calc (A + 1) ^ m * f ^ m = ((A + 1) * f) ^ m := by rw [mul_pow]
      _ ≤ ((f + 1) * A) ^ m := s1
      _ = (f + 1) ^ m * (f ^ m * f ^ (K - m)) := by rw [mul_pow, h1, eK]
      _ < (f + 1) ^ m * (f ^ m * (f + 1) ^ (K - m)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left s2 hfm) (by positivity)
      _ = f ^ m * (f + 1) ^ K := by rw [eK']; ring
      _ ≤ f ^ m * e ^ K := Nat.mul_le_mul_left _ s3
      _ = (A + 1) ^ m * f ^ m := by rw [← h2]; ring
  exact lt_irrefl _ this

lemma cancel_pow (k s h c : ℕ) (hk : k ≠ 0) (hs : 0 < s) (e : s ^ k * h = c ^ k) :
    ∃ u, h = u ^ k := by
  have hd : s ^ k ∣ c ^ k := ⟨h, e.symm⟩
  obtain ⟨u, rfl⟩ := (Nat.pow_dvd_pow_iff hk).mp hd
  refine ⟨u, Nat.eq_of_mul_eq_mul_left (show 0 < s ^ k by positivity) ?_⟩
  rw [e, mul_pow]

lemma sq_of_cube (x f : ℕ) (hx : 0 < x) (h : x ^ 3 = f ^ 2) : ∃ u, x = u ^ 2 := by
  have : x ^ 2 * x = f ^ 2 := by rw [← h]; ring
  exact cancel_pow 2 x x f two_ne_zero hx this

lemma no_cons_sq (u v : ℕ) (hu : 1 ≤ u) (h : u ^ 2 + 1 = v ^ 2) : False := by
  have h1 : u < v := by
    by_contra hc; push_neg at hc
    have := Nat.mul_le_mul hc hc; nlinarith
  have h2 : (u + 1) * (u + 1) ≤ v * v := Nat.mul_le_mul h1 h1
  nlinarith

lemma no_cons_cube (a b : ℕ) (ha : 1 ≤ a) (h : a ^ 3 + 1 = b ^ 3) : False := by
  have h1 : a < b := by
    by_contra hc; push_neg at hc
    have := Nat.pow_le_pow_left hc 3; omega
  have h2 := Nat.pow_le_pow_left (show a + 1 ≤ b from h1) 3
  nlinarith

lemma cop (n : ℕ) : Nat.Coprime n (n + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)

lemma het_not_sq (m u : ℕ) (hm : 1 ≤ m) (h : m * (m + 1) = u ^ 2) : False := by
  have h1 : m < u := by
    by_contra hc; push_neg at hc
    have := Nat.mul_le_mul hc hc; nlinarith
  have h2 : u < m + 1 := by
    by_contra hc; push_neg at hc
    have := Nat.mul_le_mul hc hc; nlinarith
  omega

lemma het_not_cube (m u : ℕ) (hm : 1 ≤ m) (h : m * (m + 1) = u ^ 3) : False := by
  have hc : Nat.Coprime m (m + 1) := cop m
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc) h
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm)
    (show (m + 1) * m = u ^ 3 by rw [mul_comm]; exact h)
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0; simp at hx; omega
    · exact h0
  exact no_cons_cube x y hx1 (by rw [← hx, ← hy])

lemma sum_shift (T n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * (T + i) + 1) = n * (2 * T + 1) + (∑ i ∈ Finset.range n, i) * 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

lemma sum_odd (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

lemma sum_even (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 2) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

lemma pow_mod_fix (a k : ℕ) (hk : 1 ≤ k) (ha : a * a % 10 = a) (ha' : a < 10) :
    a ^ k % 10 = a := by
  induction k, hk using Nat.le_induction with
  | base => simp; omega
  | succ k _ ih => rw [pow_succ, Nat.mul_mod, ih, Nat.mod_eq_of_lt ha', ha]

/-- Sequence with three entries. -/
def seq3 (x y z : ℕ) : ℕ → ℕ := fun i => if i = 0 then x else if i = 1 then y else z

/-- Sequence with four entries. -/
def seq4 (x y z w : ℕ) : ℕ → ℕ :=
  fun i => if i = 0 then x else if i = 1 then y else if i = 2 then z else w

lemma geom_shift {t : ℕ → ℕ} {p q : ℕ} (h : ∀ i, t (i + 1) * q = t i * p) :
    ∀ i k, t (i + k) * q ^ k = t i * p ^ k := by
  intro i k
  induction k with
  | zero => simp
  | succ k ih =>
    calc t (i + (k + 1)) * q ^ (k + 1) = (t (i + k + 1) * q) * q ^ k := by
          rw [← Nat.add_assoc]; ring
      _ = t (i + k) * q ^ k * p := by rw [h]; ring
      _ = t i * p ^ (k + 1) := by rw [ih]; ring

end Hb

open Hb

/-- nicomachus-introduction-to-arithmetic-ii-15-2. "The squares 1, 4, 9, 16, 25, 36, 49, 64,
… will become solid, three-dimensional, if each is multiplied by its own side: 4, being twice 2,
taken twice again makes 8; 9, being three times 3, increased by 3 makes 27; 16 … by 4 makes 64;
… Each cube, grown from a square multiplied by its own side, will have six faces, each equal to
its parent square, twelve edges, each equal to the side of the parent square, and eight solid
angles, each contained by three edges." The cube of side `n` has its vertex `v` at the point with
coordinates `n` or `0` according to `coord v`; each edge has length `n`. -/
def c27 : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ^ 2 * n = n ^ 3) ∧ 4 * 2 = 8 ∧ 9 * 3 = 27 ∧ 16 * 4 = 64 ∧
    Fintype.card CV = 8 ∧ cubeGraph.edgeFinset.card = 12 ∧
    (∀ n : ℕ, 1 ≤ n → ∀ v w : CV, cubeGraph.Adj v w →
      Real.sqrt (∑ i : Fin 3, ((if coord v i then (n : ℝ) else 0) -
        (if coord w i then (n : ℝ) else 0)) ^ 2) = n) ∧
    Fintype.card (Fin 3 × Bool) = 6 ∧
    (∀ i b, (face i b).card = 4 ∧ ∀ v ∈ face i b, ((face i b).filter (cubeGraph.Adj v)).card = 2) ∧
    ∀ v, cubeGraph.degree v = 3

private lemma c27_edge (n : ℕ) (v w : CV) (h : cubeGraph.Adj v w) :
    Real.sqrt (∑ i : Fin 3, ((if coord v i then (n : ℝ) else 0) -
      (if coord w i then (n : ℝ) else 0)) ^ 2) = n := by
  rcases v with ⟨a, b, c⟩
  rcases w with ⟨d, e, f⟩
  change ndiff _ _ = 1 at h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [ndiff] at h <;>
    simp [coord, Fin.sum_univ_three, neg_sq, Real.sqrt_sq_eq_abs]

theorem c27_true : c27 := by
  have hdeg : ∀ v, cubeGraph.degree v = 3 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    revert v; decide
  refine ⟨fun n _ => by ring, rfl, rfl, rfl, rfl, ?_, fun n _ v w h => c27_edge n v w h, rfl, ?_, hdeg⟩
  · have := cubeGraph.sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    have h8 : Fintype.card CV = 8 := rfl
    omega
  · decide

/-- nicomachus-introduction-to-arithmetic-ii-17-4. "By heaping up, the nature of squares is
produced from the odd numbers from unity, and that of the heteromecic numbers from the even
numbers from the dyad … Unity, multiplied by itself in plane or solid fashion, is not altered,
nor does it move any other number from its original state; such a thing cannot be found in any
other number. The dyad, whether it multiplies itself or another, makes a change." -/
def c28 : Prop :=
  (∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2) ∧
    (∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 2) = n * (n + 1)) ∧
    1 * 1 = 1 ∧ 1 * 1 * 1 = 1 ∧ (∀ m : ℕ, 1 * m = m) ∧
    (∀ k m : ℕ, 2 ≤ k → 1 ≤ m → k * m ≠ m) ∧ (∀ m : ℕ, 1 ≤ m → 2 * m ≠ m)

theorem c28_true : c28 := by
  refine ⟨sum_odd, sum_even, rfl, rfl, one_mul, fun k m hk hm h => ?_, fun m hm => by omega⟩
  nlinarith

/-- nicomachus-introduction-to-arithmetic-ii-17-7. "Those cubes which besides being
equal-times-equal-times-equal always end, in every multiplication, in the same number from which
they began are called spherical or recurrent, such as those from the side 5 and from 6: however
often I increase either, it will always end in the same, that from 6 in 6 and that from 5 in 5
…; so unity too is potentially spherical and recurrent … These numbers alone of the
equal-times-equal return to the same beginning." -/
def c29 : Prop :=
  (∀ k : ℕ, 1 ≤ k → 5 ^ k % 10 = 5 ∧ 6 ^ k % 10 = 6 ∧ 1 ^ k % 10 = 1) ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 9 → (∀ k : ℕ, 1 ≤ k → n ^ k % 10 = n) → n = 1 ∨ n = 5 ∨ n = 6

theorem c29_true : c29 := by
  refine ⟨fun k hk => ⟨pow_mod_fix 5 k hk rfl (by norm_num), pow_mod_fix 6 k hk rfl (by norm_num),
    by simp⟩, fun n h1 h9 h => ?_⟩
  have := h 2 (by norm_num)
  clear h
  interval_cases n <;> simp_all

/-- nicomachus-introduction-to-arithmetic-ii-19-3. "First the first is to the first in the base
multiple ratio (double), the second to the second sesquialter, the third to the third
sesquitertian, the fourth to the fourth sesquiquartan, and so on; and their differences advance
by the natural series from unity, 1 of the first, 2 of the second, 3 of the third. Then if the
second square is compared with the first heteromecic, the third with the second, …, they keep
the same ratios, but the differences begin from the dyad … Further, the squares have among
themselves only odd differences, the heteromecic only even." -/
def c30 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n * (n + 1)) * n = (n + 1) * n ^ 2 ∧ n * (n + 1) = n ^ 2 + n ∧
    (n + 1) ^ 2 * n = (n + 1) * (n * (n + 1)) ∧ (n + 1) ^ 2 = n * (n + 1) + (n + 1) ∧
    (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) ∧ (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1)

theorem c30_true : c30 := by
  intro n _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- nicomachus-introduction-to-arithmetic-ii-19-6. "If we set the first heteromecic as mean of
the first two squares, the second of the next, …, the relations in three terms appear: as 4 to
2, so 2 to 1; as 9 to 6, so 6 to 4; as 16 to 12, so 12 to 9 …: as the greater to the mean, so
the mean to the least, and not in the same ratio but always varied; and in all pairs the product
equals the square, and the extremes once with twice the mean always make a square." -/
def c31 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n + 1) ^ 2 * n ^ 2 = (n * (n + 1)) ^ 2 ∧
    n ^ 2 + (n + 1) ^ 2 + 2 * (n * (n + 1)) = (2 * n + 1) ^ 2 ∧
    ∀ m : ℕ, 1 ≤ m → m ≠ n → (m + 1) * n ≠ (n + 1) * m

theorem c31_true : c31 := by
  intro n _
  refine ⟨by ring, by ring, fun m _ hmn h => hmn ?_⟩
  have h1 : (m + 1) * n = m * n + n := by ring
  have h2 : (n + 1) * m = m * n + m := by ring
  linarith

/-- nicomachus-introduction-to-arithmetic-ii-20-1. "Every square, adding its own side, becomes
heteromecic, or, by Zeus, subtracting its own side." -/
def c32 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∃ m, 1 ≤ m ∧ n ^ 2 + n = m * (m + 1)) ∧ (2 ≤ n → ∃ m, 1 ≤ m ∧ n ^ 2 - n = m * (m + 1))

theorem c32_true : c32 := by
  intro n hn
  refine ⟨⟨n, hn, by ring⟩, fun h2 => ⟨n - 1, by omega, ?_⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show (k + 2) ^ 2 = (k + 2 - 1) * (k + 2 - 1 + 1) + (k + 2) by
    rw [show k + 2 - 1 = k + 1 by omega]; ring]
  omega

/-- nicomachus-introduction-to-arithmetic-ii-20-3. "In the two rows the two kinds share in turn
the same differences, if not the same ratios, and again the same ratios, if not the same
differences: what is between 4 and 2 in double ratio is between 6 and 4 superparticularly; what
is between 9 and 6 sesquialter is between 12 and 9 sesquitertian … And in all the relations the
same difference of the two terms will be a part, differing by unity, of each: of one the half,
of the other the third, or of one the third, of the other the fourth, and so on." -/
def c33 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ((m + 1) ^ 2 = m * (m + 1) + (m + 1) ∧ (m + 1) * (m + 2) = (m + 1) ^ 2 + (m + 1) ∧
      (m + 1) ^ 2 * m = (m + 1) * (m * (m + 1)) ∧
      ((m + 1) * (m + 2)) * (m + 1) = (m + 2) * (m + 1) ^ 2 ∧ (m + 1) * (m + 1) ≠ (m + 2) * m) ∧
    ((m * (m + 1)) * m = (m + 1) * m ^ 2 ∧ (m + 1) ^ 2 * m = (m + 1) * (m * (m + 1)) ∧
      m * (m + 1) - m ^ 2 ≠ (m + 1) ^ 2 - m * (m + 1)) ∧
    (∃ k, 1 ≤ k ∧ m ^ 2 = k * (m * (m + 1) - m ^ 2) ∧ m * (m + 1) = (k + 1) * (m * (m + 1) - m ^ 2)) ∧
    (∃ k, 1 ≤ k ∧ m * (m + 1) = k * ((m + 1) ^ 2 - m * (m + 1)) ∧
      (m + 1) ^ 2 = (k + 1) * ((m + 1) ^ 2 - m * (m + 1)))

theorem c33_true : c33 := by
  intro m hm
  have e1 : m * (m + 1) - m ^ 2 = m := by
    rw [show m * (m + 1) = m ^ 2 + m by ring]; omega
  have e2 : (m + 1) ^ 2 - m * (m + 1) = m + 1 := by
    rw [show (m + 1) ^ 2 = m * (m + 1) + (m + 1) by ring]; omega
  rw [e1, e2]
  refine ⟨⟨by ring, by ring, by ring, by ring, ?_⟩, ⟨by ring, by ring, by omega⟩,
    ⟨m, hm, by ring, by ring⟩, ⟨m, hm, by ring, by ring⟩⟩
  intro h; nlinarith

/-- nicomachus-introduction-to-arithmetic-ii-20-4. "In every proportional series from unity, as
in the double 1, 2, 4, 8, 16, 32, 64, 128, 256, the triple 1, 3, 9, 27, 81, 243, 729, 2187, and
as far as you wish, you will find of necessity all the terms in odd places squares, and no others
by any device, and none in an even place a square." -/
def c34 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ k : ℕ, (IsSquare (r ^ k) ↔ Even k)

theorem c34_false : ¬ c34 := by
  intro h
  have := (h 4 (by norm_num) 1).mp ⟨2, by norm_num⟩
  exact Nat.not_even_one this

/-- nicomachus-introduction-to-arithmetic-ii-20-5. "All the cubes 1, 8, 27, 64, 125, 216 … are
works of the odd numbers, not the even: setting out the continuous odd numbers from unity, the
first makes the first cube, the two after it added together the second, the next three the
third, the next four the fourth, the next five the fifth, the next six the sixth, and so on
forever." -/
def c35 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∑ i ∈ Finset.Ico (∑ j ∈ Finset.range n, j) (∑ j ∈ Finset.range (n + 1), j), (2 * i + 1) = n ^ 3

theorem c35_true : c35 := by
  intro n _
  rw [Finset.sum_range_succ (fun j => j) n, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    sum_shift]
  have hT := Finset.sum_range_id_mul_two n
  set T := ∑ j ∈ Finset.range n, j
  calc n * (2 * T + 1) + T * 2 = n * (T * 2) + n + T * 2 := by ring
    _ = n * (n * (n - 1)) + n + n * (n - 1) := by rw [hT]
    _ = n ^ 3 := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring

/-- nicomachus-introduction-to-arithmetic-ii-23-2. "In this natural series of number, taken
continuously, every term set between two keeps the arithmetic mean with respect to them, for
its differences with those on either side are equal, but the same ratio is not kept … If we
take three or more consecutive terms, the difference of all is unity, the ratios different; if
not consecutive but with equal omissions, one omitted at each place, the difference of all is
the dyad, two omitted the triad, three the tetrad, and so on." -/
def c36 : Prop :=
  ∀ a d i j : ℕ, 1 ≤ a → 1 ≤ d →
    a + (i + 1) * d = (a + i * d) + d ∧
    (i < j → (a + (i + 1) * d) * (a + j * d) ≠ (a + (j + 1) * d) * (a + i * d))

theorem c36_true : c36 := by
  intro a d i j _ hd
  refine ⟨by ring, fun hij h => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
  have key : (a + (i + 1) * d) * (a + (i + k + 1) * d) =
      (a + (i + k + 1 + 1) * d) * (a + i * d) + d * d * (k + 1) := by ring
  have h0 : d * d * (k + 1) = 0 := by linarith
  exact (Nat.mul_pos (Nat.mul_pos hd hd) (Nat.succ_pos k)).ne' h0

/-- nicomachus-introduction-to-arithmetic-ii-23-4. "Peculiar to this mean, and belonging to no
other, is that the mean is half of the sum of the extremes, or equal to it [taken twice],
whether considered conjoined, disjunct or alternately: for the mean with itself, or the means
with one another, equal the sum of the extremes." -/
def c37 : Prop :=
  (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ((b : ℤ) - a = c - b ↔ a + c = 2 * b)) ∧
    (∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      ((b : ℤ) - a = d - c ↔ a + d = b + c) ∧ ((c : ℤ) - a = d - b ↔ a + d = b + c))

theorem c37_true : c37 := by
  refine ⟨fun a b c _ _ _ => ?_, fun a b c d _ _ _ _ => ⟨?_, ?_⟩⟩ <;> constructor <;> intro h <;> omega

/-- nicomachus-introduction-to-arithmetic-ii-23-6. "And, most elegant and unnoticed by most,
the product of the extremes, compared with the square of the mean, is found less than it by the
product of the differences, whether these are units, dyads, triads, tetrads or any number." -/
def c38 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → (b : ℤ) - a = c - b →
    (a : ℤ) * c < b * b ∧ (b : ℤ) * b - a * c = (b - a) * (c - b)

theorem c38_true : c38 := by
  intro a b c ha hab h
  have hc : (c : ℤ) = 2 * b - a := by linarith
  have hab' : (a : ℤ) < b := by exact_mod_cast hab
  rw [hc]
  constructor <;> nlinarith

/-- nicomachus-introduction-to-arithmetic-ii-23-7. "In it [the arithmetic mean] the ratios
between the smaller terms are greater than those between the greater; in the harmonic, it will
be shown, conversely, those between the greater are greater and those between the smaller
smaller; therefore the harmonic mean is opposite to the arithmetic, and the geometric is between
them, having the ratios between the greater and the smaller terms equal." -/
def c39 : Prop :=
  ∀ a b c : ℤ, 0 < a → a < c →
    (a + c = 2 * b → a * c < b * b) ∧ (Harm a b c → b * b < a * c)

theorem c39_true : c39 := by
  intro a b c ha hac
  have hc : 0 < c := by linarith
  have hne : a - c ≠ 0 := by linarith
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : 0 < (a - c) ^ 2 := by positivity
    nlinarith
  · unfold Harm at h
    have e : b * (a + c) = 2 * a * c := by linear_combination h
    by_contra hlt; push_neg at hlt
    have h1 : a * c * (a + c) ^ 2 ≤ b * b * (a + c) ^ 2 :=
      mul_le_mul_of_nonneg_right hlt (sq_nonneg _)
    have h2 : b * b * (a + c) ^ 2 = (2 * a * c) ^ 2 := by rw [← e]; ring
    have h3 : 0 < a * c * (a - c) ^ 2 := by positivity
    nlinarith

/-- nicomachus-introduction-to-arithmetic-ii-24-1. "Let there be set out the numbers from unity
in double ratio, 1, 2, 4, 8, 16, 32, 64, and so on, or in triple 1, 3, 9, 27, 81, 243, or
quadruple, or similarly: in each of these rows three consecutive, or four, or any number taken
will give the geometric proportion among themselves: as the first to the next, so that to the
next, and so on, and mixed: 2, 4, 8, for as 8 to 4, so 4 to 2, and conversely, but they do not
have equal quantity between them; or 2, 4, 8, 16: … as 16 to 4, so 8 to 2; conversely as 2 to 8,
so 4 to 16; disjunctly as 2 to 4, so 8 to 16; and as 16 to 8, so 4 to 2." -/
def c40 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (∀ i j : ℕ, r ^ (i + 1) * r ^ j = r ^ (j + 1) * r ^ i) ∧
    (∀ i : ℕ, r ^ (i + 3) * r ^ i = r ^ (i + 1) * r ^ (i + 2)) ∧
    ∀ i : ℕ, r ^ (i + 1) - r ^ i ≠ r ^ (i + 2) - r ^ (i + 1)

theorem c40_true : c40 := by
  intro r hr
  refine ⟨fun i j => by ring, fun i => by ring, fun i => ?_⟩
  have hx : 0 < r ^ i := by positivity
  rw [show r ^ (i + 1) = r ^ i * r by ring, show r ^ (i + 2) = r ^ i * r * r by ring]
  generalize r ^ i = x at *
  intro h
  have h1 : x ≤ x * r := by nlinarith
  have h2 : x * r ≤ x * r * r := by nlinarith
  zify [h1, h2] at h
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx
  have hr' : (0 : ℤ) < ((r : ℤ) - 1) ^ 2 := by
    have : (1 : ℤ) < r := by exact_mod_cast hr
    positivity
  nlinarith [mul_pos hx' hr']

/-- nicomachus-introduction-to-arithmetic-ii-24-3. "The geometric mean has as peculiar, which
none of the others has, that the differences of the terms are to one another in the same ratio
as the terms, the greater to the smaller, and conversely; further, that in double ratio the
greater terms differ from the smaller by the smaller themselves, and the difference from the
difference by the smaller difference; in triple ratio the terms and the differences differ by
twice the smaller, in quadruple by three times, in quintuple four times, and so on forever." -/
def c41 : Prop :=
  (∀ a b c : ℤ, 0 < a → a < b → b < c →
    (b * b = a * c ↔ (c - b) * b = (b - a) * c) ∧ (b * b = a * c → (c - b) * a = (b - a) * b)) ∧
  ∀ r x : ℤ, 2 ≤ r → 0 < x →
    r * x - x = (r - 1) * x ∧ (r * (r * x) - r * x) - (r * x - x) = (r - 1) * (r * x - x)

theorem c41_true : c41 := by
  refine ⟨fun a b c _ _ _ => ⟨⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩,
    fun h => by linear_combination -h⟩, fun r x _ _ => ⟨by ring, by ring⟩⟩

/-- nicomachus-introduction-to-arithmetic-ii-24-4. "Geometric proportions arise not only in
multiples but in all the superparticular kinds, the superpartient and the mixed, and the
special property of this mean is kept in all: in the conjoined, the product of the extremes
equals the square of the mean; in the disjunct, or in more terms, even if not conjoined but even
in number, the product of the extremes equals the product of the means." -/
def c42 : Prop :=
  (∀ p q : ℕ, 0 < q → q < p → ∃ a b c : ℕ, 0 < a ∧ b * q = a * p ∧ c * q = b * p) ∧
  (∀ (p q : ℕ) (t : ℕ → ℕ), 0 < p → 0 < q → (∀ i, 0 < t i) → (∀ i, t (i + 1) * q = t i * p) →
    (∀ i, t i * t (i + 2) = t (i + 1) * t (i + 1)) ∧
    (∀ i k, t i * t (i + (2 * k + 1)) = t (i + k) * t (i + k + 1))) ∧
  (∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → (a : ℚ) / b = c / d → a * d = b * c)

private lemma c42_three {p q : ℕ} {t : ℕ → ℕ} (hq : 0 < q) (h : ∀ i, t (i + 1) * q = t i * p)
    (i k : ℕ) : t i * t (i + 2 * k) = t (i + k) * t (i + k) := by
  have A := geom_shift h i (2 * k)
  have B := geom_shift h i k
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q ^ (2 * k) by positivity)
  calc t i * t (i + 2 * k) * q ^ (2 * k) = t i * (t (i + 2 * k) * q ^ (2 * k)) := by ring
    _ = (t i * p ^ k) ^ 2 := by rw [A]; ring
    _ = (t (i + k) * q ^ k) ^ 2 := by rw [B]
    _ = t (i + k) * t (i + k) * q ^ (2 * k) := by ring

theorem c42_true : c42 := by
  refine ⟨fun p q hq _ => ⟨q ^ 2, p * q, p ^ 2, by positivity, by ring, by ring⟩,
    fun p q t _ hq _ h => ⟨fun i => by simpa using c42_three hq h i 1, fun i k => ?_⟩,
    fun a b c d _ hb _ hd h => ?_⟩
  · have A := geom_shift h i (2 * k + 1)
    have B := geom_shift h i k
    have C := geom_shift h i (k + 1)
    rw [← Nat.add_assoc] at C
    apply Nat.eq_of_mul_eq_mul_right (show 0 < q ^ (2 * k + 1) by positivity)
    calc t i * t (i + (2 * k + 1)) * q ^ (2 * k + 1)
          = t i * (t (i + (2 * k + 1)) * q ^ (2 * k + 1)) := by ring
      _ = (t i * p ^ k) * (t i * p ^ (k + 1)) := by rw [A]; ring
      _ = (t (i + k) * q ^ k) * (t (i + k + 1) * q ^ (k + 1)) := by rw [B, C]
      _ = t (i + k) * t (i + k + 1) * q ^ (2 * k + 1) := by ring
  · have hb' : (b : ℚ) ≠ 0 := by positivity
    have hd' : (d : ℚ) ≠ 0 := by positivity
    rw [div_eq_div_iff hb' hd'] at h
    have : ((a * d : ℕ) : ℚ) = ((b * c : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this

/-- nicomachus-introduction-to-arithmetic-ii-24-5. "If we set out the common row of the
heteromecic and square numbers, one beside the other, and then, cutting off three at a time from
unity, always taking the last of the former as the beginning of the next, we shall find, from
the multiple relation, that is the double, all the superparticulars appearing in order,
sesquialter, then sesquitertian, then sesquiquartan, and so on." -/
def c43 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n * (n + 1)) * n = (n + 1) * n ^ 2 ∧ (n + 1) ^ 2 * n = (n + 1) * (n * (n + 1))

theorem c43_true : c43 := fun n _ => ⟨by ring, by ring⟩

/-- nicomachus-introduction-to-arithmetic-ii-24-6. "Planes are bound together by one mean,
solids by two proportional means: between two successive squares one only mean is found keeping
the geometric proportion, never more … again between two successive cubes two only proportional
means are found according to the geometric proportion, never more … in cubes, such as 8 and 27,
no longer one but two means are found, 12 and 18." -/
def c44 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∃ t, Means (n ^ 2) ((n + 1) ^ 2) 2 t) ∧
    (∀ t, Means (n ^ 2) ((n + 1) ^ 2) 2 t → t 1 = n * (n + 1)) ∧
    (∀ K, 3 ≤ K → ∀ t, ¬ Means (n ^ 2) ((n + 1) ^ 2) K t) ∧
    (∃ t, Means (n ^ 3) ((n + 1) ^ 3) 3 t) ∧
    (∀ t, Means (n ^ 3) ((n + 1) ^ 3) 3 t → t 1 = n ^ 2 * (n + 1) ∧ t 2 = n * (n + 1) ^ 2) ∧
    (∀ t, ¬ Means (n ^ 3) ((n + 1) ^ 3) 2 t) ∧
    (∀ K, 4 ≤ K → ∀ t, ¬ Means (n ^ 3) ((n + 1) ^ 3) K t)

theorem c44_true : c44 := by
  intro n hn
  have hc2 : Nat.Coprime (n ^ 2) ((n + 1) ^ 2) := Nat.Coprime.pow 2 2 (cop n)
  have hc3 : Nat.Coprime (n ^ 3) ((n + 1) ^ 3) := Nat.Coprime.pow 3 3 (cop n)
  have hnp : 0 < n := hn
  refine ⟨⟨seq3 (n ^ 2) (n * (n + 1)) ((n + 1) ^ 2), rfl, rfl, fun i hi => ?_, fun i hi => ?_⟩,
    fun t ⟨h0, h2, hcp⟩ => ?_, fun K hK t ⟨h0, hKt, hcp⟩ => ?_,
    ⟨seq4 (n ^ 3) (n ^ 2 * (n + 1)) (n * (n + 1) ^ 2) ((n + 1) ^ 3), rfl, rfl,
      fun i hi => ?_, fun i hi => ?_⟩,
    fun t ⟨h0, h3, hcp⟩ => ?_, fun t ⟨h0, h2, hcp⟩ => ?_, fun K hK t ⟨h0, hKt, hcp⟩ => ?_⟩
  · interval_cases i <;> simp [seq3] <;> positivity
  · obtain rfl : i = 0 := by omega
    simp [seq3]; ring
  · have := cp_pow hcp 1 le_rfl
    rw [h0, h2] at this
    exact Nat.pow_left_injective two_ne_zero (show t 1 ^ 2 = (n * (n + 1)) ^ 2 by
      rw [this]; ring)
  · obtain ⟨⟨e, he⟩, ⟨f, hf⟩⟩ := cp_powers hcp (by omega) (by rw [h0, hKt]; exact hc2)
    rw [hKt] at he; rw [h0] at hf
    exact no_pow n 2 K f e hn (by norm_num) (by omega) hf he
  · interval_cases i <;> simp [seq4] <;> positivity
  · have : i ≤ 1 := by omega
    interval_cases i <;> simp [seq4] <;> ring
  · have p := cp_pow hcp 2 le_rfl
    have r := cp_ratio hcp 1 (by norm_num)
    rw [h0, h3] at p
    rw [h0] at r
    have h1 : t 1 = n ^ 2 * (n + 1) := Nat.pow_left_injective (by norm_num : 3 ≠ 0)
      (show t 1 ^ 3 = (n ^ 2 * (n + 1)) ^ 3 by rw [p]; ring)
    refine ⟨h1, ?_⟩
    rw [h1] at r
    apply Nat.eq_of_mul_eq_mul_right (show 0 < n ^ 3 by positivity)
    rw [show (1 : ℕ) + 1 = 2 from rfl] at r
    rw [r]; ring
  · obtain ⟨⟨e, he⟩, ⟨f, hf⟩⟩ := cp_powers hcp (by omega) (by rw [h0, h2]; exact hc3)
    rw [h2] at he; rw [h0] at hf
    obtain ⟨u, hu⟩ := sq_of_cube n f hnp hf
    obtain ⟨v, hv⟩ := sq_of_cube (n + 1) e (by omega) he
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · subst h; simp at hu; omega
      · exact h
    exact no_cons_sq u v hu1 (by rw [← hu, ← hv])
  · obtain ⟨⟨e, he⟩, ⟨f, hf⟩⟩ := cp_powers hcp (by omega) (by rw [h0, hKt]; exact hc3)
    rw [hKt] at he; rw [h0] at hf
    exact no_pow n 3 K f e hn (by norm_num) (by omega) hf he

/-- nicomachus-introduction-to-arithmetic-ii-24-10. "If in general a square takes, that is
multiplies, a square, it always makes a square; but if a square a heteromecic, or a heteromecic
a square, a square is never produced; and if a cube a cube, a cube will always result, but if a
heteromecic a cube or a cube a heteromecic, never a cube; just as, if an even multiplies an
even, an even is always produced, and an odd an odd, always an odd, but if an odd an even or an
even an odd, the product will always be even, never odd." -/
def c45 : Prop :=
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∃ c, a ^ 2 * b ^ 2 = c ^ 2) ∧
  (∀ a m : ℕ, 1 ≤ a → 1 ≤ m → (¬ ∃ c, a ^ 2 * (m * (m + 1)) = c ^ 2) ∧
    ¬ ∃ c, (m * (m + 1)) * a ^ 2 = c ^ 2) ∧
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ∃ c, a ^ 3 * b ^ 3 = c ^ 3) ∧
  (∀ a m : ℕ, 1 ≤ a → 1 ≤ m → (¬ ∃ c, (m * (m + 1)) * a ^ 3 = c ^ 3) ∧
    ¬ ∃ c, a ^ 3 * (m * (m + 1)) = c ^ 3) ∧
  (∀ x y : ℕ, Even x → Even y → Even (x * y)) ∧ (∀ x y : ℕ, Odd x → Odd y → Odd (x * y)) ∧
  (∀ x y : ℕ, Odd x → Even y → Even (x * y) ∧ ¬ Odd (x * y) ∧ Even (y * x) ∧ ¬ Odd (y * x))

theorem c45_true : c45 := by
  refine ⟨fun a b _ _ => ⟨a * b, by ring⟩, fun a m ha hm => ⟨?_, ?_⟩,
    fun a b _ _ => ⟨a * b, by ring⟩, fun a m ha hm => ⟨?_, ?_⟩,
    fun x y hx _ => hx.mul_right y, fun x y hx hy => hx.mul hy, fun x y _ hy => ?_⟩
  · rintro ⟨c, hc⟩
    obtain ⟨u, hu⟩ := cancel_pow 2 a _ c two_ne_zero ha hc
    exact het_not_sq m u hm hu
  · rintro ⟨c, hc⟩
    rw [mul_comm] at hc
    obtain ⟨u, hu⟩ := cancel_pow 2 a _ c two_ne_zero ha hc
    exact het_not_sq m u hm hu
  · rintro ⟨c, hc⟩
    rw [mul_comm] at hc
    obtain ⟨u, hu⟩ := cancel_pow 3 a _ c (by norm_num) ha hc
    exact het_not_cube m u hm hu
  · rintro ⟨c, hc⟩
    obtain ⟨u, hu⟩ := cancel_pow 3 a _ c (by norm_num) ha hc
    exact het_not_cube m u hm hu
  · have h1 : Even (x * y) := hy.mul_left x
    have h2 : Even (y * x) := hy.mul_right x
    exact ⟨h1, Nat.not_odd_iff_even.mpr h1, h2, Nat.not_odd_iff_even.mpr h2⟩

/-- nicomachus-introduction-to-arithmetic-ii-25-2. "It [the harmonic] has a property opposite,
as we said, to the arithmetic: there the ratios were greater in the smaller terms and smaller
in the greater, here conversely greater in the greater and smaller in the smaller … Further, in
the arithmetic the mean is greater and less than those on either side by the same part of
itself, but by different parts of them; in the harmonic conversely: the mean exceeds and is
exceeded by different parts of itself, but always by the same part of the extremes …; the
geometric, as between both, neither in the mean only nor in the extremes only, but in both,
mean and extreme." -/
def c46 : Prop :=
  ∀ a b c : ℤ, 0 < a → a < c →
    (Harm a b c → b * b < a * c ∧ b - a ≠ c - b) ∧
    (b - a = c - b → a * c < b * b ∧ (b - a) * c ≠ (c - b) * a) ∧
    (b * b = a * c → (b - a) * b = (c - b) * a)

theorem c46_true : c46 := by
  intro a b c ha hac
  refine ⟨fun h => ⟨(c39_true a b c ha hac).2 h, fun he => ?_⟩, fun he => ⟨?_, fun h => ?_⟩,
    fun h => by linear_combination h⟩
  · unfold Harm at h
    have : (c - a) * (b - a) = 0 := by linear_combination h - a * he
    rcases mul_eq_zero.mp this with h1 | h1 <;> linarith
  · have hc : c = 2 * b - a := by linarith
    subst hc
    have : b ≠ a := fun e => by subst e; linarith
    have : 0 < (b - a) ^ 2 := by positivity
    nlinarith
  · have : (b - a) * (c - a) = 0 := by linear_combination h - a * he
    rcases mul_eq_zero.mp this with h1 | h1 <;> linarith

/-- nicomachus-introduction-to-arithmetic-ii-25-4. "Further the harmonic has as peculiar
property that the extremes added together and multiplied by the mean make double the product of
the extremes with one another." -/
def c47 : Prop :=
  ∀ a b c : ℤ, 0 < a → a < c → Harm a b c → (a + c) * b = 2 * (a * c)

theorem c47_true : c47 := by
  intro a b c _ _ h
  unfold Harm at h
  linear_combination h

/-- nicomachus-introduction-to-arithmetic-ii-26-1. "The ratios of the musical consonances are
found rather in this mean: the most elementary, the fourth, in sesquitertian ratio, as 4 to 3,
term to term in the double example, or difference to difference in the triple, for of 6 to 2 and
again of 6 to 3 these are the differences; after it the fifth, sesquialter, of 3 to 2 or again
of 6 to 4, term to term; then the octave, compound of both the sesquialter and sesquitertian,
in double ratio, as 6 to 3 in both examples, term to term; or the octave and fifth together,
keeping triple ratio, compound of double and sesquialter, as 6 to 2, term to term, in the triple
example, and again difference to difference in the same, and in the double, greatest term to
its difference from the mean, or difference of the extremes to difference of the smaller; last
the double octave, in quadruple ratio, as the mean of the double example to the difference of the
smaller, or the difference of the extremes of the triple example to that of the smaller." -/
def c48 : Prop :=
  Harm 3 4 6 ∧ Harm 2 3 6 ∧
  (4 : ℚ) / 3 = 1 + 1 / 3 ∧ ((6 : ℚ) - 2) / (6 - 3) = 4 / 3 ∧
  (3 : ℚ) / 2 = 1 + 1 / 2 ∧ (6 : ℚ) / 4 = 3 / 2 ∧
  (3 : ℚ) / 2 * (4 / 3) = 2 ∧ (6 : ℚ) / 3 = 2 ∧
  (2 : ℚ) * (3 / 2) = 3 ∧ (6 : ℚ) / 2 = 3 ∧ ((6 : ℚ) - 3) / (3 - 2) = 3 ∧
  (6 : ℚ) / (6 - 4) = 3 ∧ ((6 : ℚ) - 3) / (4 - 3) = 3 ∧
  (4 : ℚ) / (4 - 3) = 4 ∧ ((6 : ℚ) - 2) / (3 - 2) = 4

theorem c48_true : c48 := by
  unfold c48 Harm
  norm_num

/-- nicomachus-introduction-to-arithmetic-ii-27-1. "So also with two numerical terms, whether
both odd or both even, it is reasonable and at the same time possible, while they remain the
same and are not shifted, to insert a mean fitting each of the three: by the arithmetic,
exceeding and exceeded by an equal amount; by the geometric, differing in like ratio; by the
harmonic, greater and less by the same part of the extremes." -/
def c49 : Prop :=
  ∀ a c : ℕ, 0 < a → a < c → a % 2 = c % 2 →
    (∃ b : ℕ, a + c = 2 * b) ∧ (∃ b : ℕ, b * b = a * c) ∧ (∃ b : ℕ, Harm a b c)

theorem c49_false : ¬ c49 := by
  intro h
  obtain ⟨b, hb⟩ := (h 2 4 (by norm_num) (by norm_num) (by norm_num)).2.1
  have : b ≤ 2 := by nlinarith
  interval_cases b <;> omega

/-- nicomachus-introduction-to-arithmetic-ii-27-6. "The method of forming the terms by art in the
three proportions: for both proposed terms, odd or even, you will find the arithmetic by adding
the extremes and setting half as mean, or by halving the excess of the greater over the less and
adding it to the less; the geometric, by finding the square side of the oblong product of the
extremes, or by halving the ratio the terms have to one another, as double for quadruple; the
harmonic: multiply the difference of the extremes by the less, apply the product to the sum of
the extremes, and add the breadth of the application to the less; the result is the harmonic
mean." -/
def c50 : Prop :=
  ∀ a c : ℕ, 0 < a → a < c →
    (((a : ℝ) + c) / 2 - a = c - ((a : ℝ) + c) / 2 ∧ ((a : ℝ) + c) / 2 = a + ((c : ℝ) - a) / 2) ∧
    (Real.sqrt (a * c) / a = c / Real.sqrt (a * c) ∧ (Real.sqrt (a * c) / a) ^ 2 = (c : ℝ) / a) ∧
    (c : ℝ) * ((a + (c - a) * a / (a + c)) - a) = a * (c - (a + (c - a) * a / (a + c)))

theorem c50_true : c50 := by
  intro a c ha hac
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast (lt_trans ha hac)
  have hs : Real.sqrt (a * c) ^ 2 = (a : ℝ) * c := Real.sq_sqrt (by positivity)
  have hsp : 0 < Real.sqrt ((a : ℝ) * c) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨⟨by ring, by ring⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [div_eq_div_iff ha'.ne' hsp.ne']; nlinarith [hs]
  · rw [div_pow, hs]; field_simp
  · have : (a : ℝ) + c ≠ 0 := by positivity
    field_simp; ring

end OldestOpen.Listed.r3u40
