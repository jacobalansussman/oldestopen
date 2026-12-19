import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u40, half a (Nicomachus, Introduction to Arithmetic I.21 - II.13)

Conventions (beyond the shared rules):
- "Numbers" are positive naturals. A ratio `a : b` of numbers is stated by cross-multiplication.
- Kinds of ratio (Nicomachus I.19-23), `a` the greater term, `b` the lesser:
  superparticular with part the `d`-th (`Ha.SupPart d a b`): `a = b + b/d`;
  superpartient with `m` parts (`Ha.SupPt m a b`): `a = b + m·(b/d)` with `2 ≤ m < d`, `m, d` coprime
  (the parts not reducible to one part);
  multiple superparticular (`Ha.MultSP k d a b`): `a = k·b + b/d`;
  multiple superpartient (`Ha.MultSPt k m d a b`): `a = k·b + m·(b/d)`, `2 ≤ m < d`, coprime.
- The three rules of I.23.6 on a triple `(p, q, r)`: `Ha.T (p, q, r) = (p, p + q, p + 2q + r)`.
- The polygonal number with `k` angles and side `n` (Nicomachus II.8-11, arranged units) is
  `Ha.poly k n = n + (k - 2)·(n(n-1)/2)` (number of units in the figure of side `n`).
- Solid figures (II.13) live in `EuclideanSpace ℝ (Fin 3)`. A square `A B C D` (vertices in order) in space is
  `C = B + D - A`, `AB ⊥ AD` (dot product zero) and `AB = AD > 0`.
- A convex rectilinear figure `V 0, ..., V (n-1)` (counterclockwise) has every other vertex strictly left of each
  side; its "middle" is a point strictly inside (strictly left of every side). (II.7.4, read convexly by R8.)
-/

namespace OldestOpen.Listed.r3u40

open OldestOpen.Euclid

namespace Ha

/-- `a : b` is superparticular with part the `d`-th: `a = b(1 + 1/d)`. -/
def SupPart (d a b : ℕ) : Prop := a * d = b * (d + 1)

/-- `a : b` is superpartient with `m` parts: `a = b(1 + m/d)`, `2 ≤ m < d`, `m, d` coprime. -/
def SupPt (m a b : ℕ) : Prop := 2 ≤ m ∧ ∃ d, m < d ∧ Nat.Coprime m d ∧ a * d = b * (d + m)

/-- `a : b` is `k`-fold superparticular with part the `d`-th: `a = b(k + 1/d)`. -/
def MultSP (k d a b : ℕ) : Prop := a * d = b * (k * d + 1)

/-- `a : b` is `k`-fold superpartient with `m` parts the `d`-ths: `a = b(k + m/d)`. -/
def MultSPt (k m d a b : ℕ) : Prop := 2 ≤ m ∧ m < d ∧ Nat.Coprime m d ∧ a * d = b * (k * d + m)

/-- Nicomachus' three rules (I.23.6): first = first, second = first + second, third = first + 2·second + third. -/
def T (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (x.1, x.1 + x.2.1, x.1 + 2 * x.2.1 + x.2.2)

/-- The reverse rules (II.2): least as first, middle less least as second, greatest less first and twice the second
as third. A triple is `(extreme, middle, extreme)`. -/
def step (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (min x.1 x.2.2, x.2.1 - min x.1 x.2.2, max x.1 x.2.2 - min x.1 x.2.2 - 2 * (x.2.1 - min x.1 x.2.2))

/-- Polygonal number with `k` angles and side `n`. -/
def poly (k n : ℕ) : ℕ := n + (k - 2) * (n * (n - 1) / 2)

/-- Twice the signed area of `o a b` (positive: `b` is left of `o → a`). -/
noncomputable def cross (o a b : Pt) : ℝ := (a 0 - o 0) * (b 1 - o 1) - (a 1 - o 1) * (b 0 - o 0)

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A point of space from coordinates. -/
noncomputable def mk3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

@[simp] theorem mk3_0 (x y z : ℝ) : mk3 x y z 0 = x := rfl
@[simp] theorem mk3_1 (x y z : ℝ) : mk3 x y z 1 = y := rfl
@[simp] theorem mk3_2 (x y z : ℝ) : mk3 x y z 2 = z := rfl

theorem dsq3 (x y : E3) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

theorem dist_of_sq {x y : E3} {c : ℝ} (hc : 0 ≤ c) (h : dist x y ^ 2 = c ^ 2) : dist x y = c :=
  (pow_left_inj₀ dist_nonneg hc two_ne_zero).1 h

/-- Dot product of `B - A` and `D - A`. -/
noncomputable def dot3 (A B D : E3) : ℝ :=
  (B 0 - A 0) * (D 0 - A 0) + (B 1 - A 1) * (D 1 - A 1) + (B 2 - A 2) * (D 2 - A 2)

/-- Square `A B C D` (vertices in order) in space. -/
def IsSq3 (A B C D : E3) : Prop :=
  (∀ i, C i = B i + D i - A i) ∧ 0 < dist A B ∧ dist A D = dist A B ∧ dot3 A B D = 0

/-- Components of `(B - A) × (C - A)`. -/
noncomputable def cr0 (A B C : E3) : ℝ := (B 1 - A 1) * (C 2 - A 2) - (B 2 - A 2) * (C 1 - A 1)
noncomputable def cr1 (A B C : E3) : ℝ := (B 2 - A 2) * (C 0 - A 0) - (B 0 - A 0) * (C 2 - A 2)
noncomputable def cr2 (A B C : E3) : ℝ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

/-- `A + (u + v)/r + t (u × v)` with `u = B - A`, `v = C - A`. -/
noncomputable def apex (r : ℝ) (A B C : E3) (t : ℝ) : E3 :=
  mk3 (A 0 + (B 0 - A 0 + (C 0 - A 0)) / r + t * cr0 A B C)
    (A 1 + (B 1 - A 1 + (C 1 - A 1)) / r + t * cr1 A B C)
    (A 2 + (B 2 - A 2 + (C 2 - A 2)) / r + t * cr2 A B C)

theorem tetA (A B C : E3) (t : ℝ) : dist (apex 3 A B C t) A ^ 2 =
    (2 * dist A B ^ 2 + 2 * dist C A ^ 2 - dist B C ^ 2) / 9 +
      t ^ 2 * (dist A B ^ 2 * dist C A ^ 2 - ((dist A B ^ 2 + dist C A ^ 2 - dist B C ^ 2) / 2) ^ 2) := by
  simp only [dsq3, apex, mk3_0, mk3_1, mk3_2, cr0, cr1, cr2]; ring

theorem tetB (A B C : E3) (t : ℝ) : dist (apex 3 A B C t) B ^ 2 =
    (2 * dist A B ^ 2 - dist C A ^ 2 + 2 * dist B C ^ 2) / 9 +
      t ^ 2 * (dist A B ^ 2 * dist C A ^ 2 - ((dist A B ^ 2 + dist C A ^ 2 - dist B C ^ 2) / 2) ^ 2) := by
  simp only [dsq3, apex, mk3_0, mk3_1, mk3_2, cr0, cr1, cr2]; ring

theorem tetC (A B C : E3) (t : ℝ) : dist (apex 3 A B C t) C ^ 2 =
    (2 * dist C A ^ 2 - dist A B ^ 2 + 2 * dist B C ^ 2) / 9 +
      t ^ 2 * (dist A B ^ 2 * dist C A ^ 2 - ((dist A B ^ 2 + dist C A ^ 2 - dist B C ^ 2) / 2) ^ 2) := by
  simp only [dsq3, apex, mk3_0, mk3_1, mk3_2, cr0, cr1, cr2]; ring

theorem sqA (A B D : E3) (h : ℝ) : dist (apex 2 A B D h) A ^ 2 =
    (dist A B ^ 2 + dist A D ^ 2 + 2 * dot3 A B D) / 4 +
      h ^ 2 * (dist A B ^ 2 * dist A D ^ 2 - dot3 A B D ^ 2) := by
  simp only [dsq3, apex, mk3_0, mk3_1, mk3_2, cr0, cr1, cr2, dot3]; ring

theorem sqB (A B D : E3) (h : ℝ) : dist (apex 2 A B D h) B ^ 2 =
    (dist A B ^ 2 + dist A D ^ 2 - 2 * dot3 A B D) / 4 +
      h ^ 2 * (dist A B ^ 2 * dist A D ^ 2 - dot3 A B D ^ 2) := by
  simp only [dsq3, apex, mk3_0, mk3_1, mk3_2, cr0, cr1, cr2, dot3]; ring

theorem sqD (A B D : E3) (h : ℝ) : dist (apex 2 A B D h) D ^ 2 =
    (dist A B ^ 2 + dist A D ^ 2 - 2 * dot3 A B D) / 4 +
      h ^ 2 * (dist A B ^ 2 * dist A D ^ 2 - dot3 A B D ^ 2) := by
  simp only [dsq3, apex, mk3_0, mk3_1, mk3_2, cr0, cr1, cr2, dot3]; ring

theorem sqC (A B C D : E3) (h : ℝ) (hC : ∀ i, C i = B i + D i - A i) : dist (apex 2 A B D h) C ^ 2 =
    (dist A B ^ 2 + dist A D ^ 2 + 2 * dot3 A B D) / 4 +
      h ^ 2 * (dist A B ^ 2 * dist A D ^ 2 - dot3 A B D ^ 2) := by
  simp only [dsq3, apex, mk3_0, mk3_1, mk3_2, cr0, cr1, cr2, dot3, hC 0, hC 1, hC 2]; ring

theorem cop (a b : ℕ) (u v : ℤ) (h : u * a + v * b = 1) : Nat.Coprime a b :=
  Nat.isCoprime_iff_coprime.mp ⟨u, v, h⟩

theorem cop_succ (n : ℕ) : Nat.Coprime n (n + 1) := cop _ _ (-1) 1 (by push_cast; ring)

theorem gnomon_sum (k n : ℕ) : ∑ i ∈ Finset.range n, ((k - 2) * i + 1) = poly k n := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_id]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, poly]; ring

theorem tri_eq (m : ℕ) : poly 3 m = (m + 1) * m / 2 := by
  have h1 := gnomon_sum 3 m
  have h2 : ∑ i ∈ Finset.range (m + 1), i = ∑ i ∈ Finset.range m, (i + 1) := by
    rw [Finset.sum_range_succ']; simp
  have h3 := Finset.sum_range_id (m + 1)
  simp only [show 3 - 2 = 1 from rfl, one_mul] at h1
  rw [← h1, ← h2, h3]; simp

theorem poly_succ (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) : poly (k + 1) n = poly k n + poly 3 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [tri_eq]
  have : k + 1 - 2 = (k - 2) + 1 := by omega
  simp only [poly, this, Nat.add_sub_cancel]
  rw [Nat.mul_comm (m + 1) m]; ring

theorem chain (n k : ℕ) (x : ℕ → ℕ) (h0 : x 0 = n ^ k) :
    ∀ i, (∀ j < i, n * x (j + 1) = (n + 1) * x j) → n ^ i * x i = (n + 1) ^ i * n ^ k := by
  intro i
  induction i with
  | zero => intro _; simp [h0]
  | succ i ih =>
    intro hs
    calc n ^ (i + 1) * x (i + 1) = n ^ i * (n * x (i + 1)) := by ring
      _ = n ^ i * ((n + 1) * x i) := by rw [hs i (Nat.lt_succ_self i)]
      _ = (n + 1) * (n ^ i * x i) := by ring
      _ = (n + 1) ^ (i + 1) * n ^ k := by rw [ih (fun j hj => hs j (by omega))]; ring

theorem ndvd (n k : ℕ) (hn : 2 ≤ n) : ¬ n ∣ (n + 1) ^ k := fun hd => by
  have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k (cop_succ n)) hd
  omega

theorem step_spec (p m q : ℕ) (hp : 0 < p) (hm : 0 < m) (hq : 0 < q) (h : p * q = m * m)
    (hne : ¬ (p = m ∧ q = m)) :
    0 < (step (p, m, q)).1 ∧ 0 < (step (p, m, q)).2.1 ∧ 0 < (step (p, m, q)).2.2 ∧
      (step (p, m, q)).1 * (step (p, m, q)).2.2 = (step (p, m, q)).2.1 * (step (p, m, q)).2.1 ∧
      (step (p, m, q)).2.1 < m := by
  show 0 < min p q ∧ 0 < m - min p q ∧ 0 < max p q - min p q - 2 * (m - min p q) ∧
    min p q * (max p q - min p q - 2 * (m - min p q)) = (m - min p q) * (m - min p q) ∧ m - min p q < m
  have hxz : min p q * max p q = m * m := by rw [min_mul_max, h]
  have hxle : min p q ≤ max p q := min_le_max
  have hx0 : 0 < min p q := lt_min hp hq
  have hxm : min p q < m := by
    by_contra hc
    push Not at hc
    have hzm : m ≤ max p q := le_trans hc hxle
    have hx : min p q = m := by nlinarith
    have hz : max p q = m := by rw [hx] at hxz; exact Nat.eq_of_mul_eq_mul_left hm hxz
    exact hne ⟨le_antisymm (hz ▸ le_max_left p q) (hx ▸ min_le_left p q),
      le_antisymm (hz ▸ le_max_right p q) (hx ▸ min_le_right p q)⟩
  generalize min p q = x at *
  generalize max p q = z at *
  have hZ : (x : ℤ) * z = m * m := by exact_mod_cast hxz
  have key : (x : ℤ) * (z + x - 2 * m) = (m - x) ^ 2 := by linear_combination hZ
  have hpos : (0 : ℤ) < z + x - 2 * m := by
    have : (0 : ℤ) < (m - x) ^ 2 := by
      have : (0 : ℤ) < m - x := by omega
      positivity
    have hx0' : (0 : ℤ) < x := by exact_mod_cast hx0
    nlinarith
  have hw : ((z - x - 2 * (m - x) : ℕ) : ℤ) = z + x - 2 * m := by omega
  refine ⟨hx0, by omega, by omega, ?_, by omega⟩
  have e : ((x * (z - x - 2 * (m - x)) : ℕ) : ℤ) = (((m - x) * (m - x) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, hw, Nat.cast_sub hxm.le]; linear_combination key
  exact_mod_cast e

theorem reach : ∀ m p q : ℕ, 0 < p → 0 < m → 0 < q → p * q = m * m →
    ∃ k, (step^[k] (p, m, q)).1 = (step^[k] (p, m, q)).2.1 ∧
      (step^[k] (p, m, q)).2.1 = (step^[k] (p, m, q)).2.2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p q hp hm hq h
    by_cases he : p = m ∧ q = m
    · exact ⟨0, by simp [he.1, he.2]⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := step_spec p m q hp hm hq h he
      obtain ⟨k, hk⟩ := ih _ h5 _ _ h1 h2 h3 h4
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- Pyramidal number of side `n`: the triangles of sides `1, ..., n` piled. -/
def pyr (n : ℕ) : ℕ := ((List.range n).map (fun j => poly 3 (j + 1))).sum

end Ha

/-- nicomachus-introduction-to-arithmetic-i-21-1 (I.21.1-2). "An orderly generation of both [superpartient and
subsuperpartient] is found if we set out the even and odd numbers in order from 3 and compare with them the odd
numbers alone, in order, from 5, first to first (5 to 3), second to second (7 to 4), third to third (9 to 5), fourth
to fourth (11 to 6) and so on: the species are shown in order by their bases, superbipartient first, then
supertripartient, superquadripartient, ...; after the bases come the further terms, both terms being doubled, tripled
and so on." The `j`-th pair `2j+3 : j+2` is in lowest terms and is superpartient with `j+1` parts, as is every
multiple of it. -/
def c01 : Prop :=
  ∀ j : ℕ, 1 ≤ j → Nat.Coprime (2 * j + 3) (j + 2) ∧
    ∀ c : ℕ, 1 ≤ c → Ha.SupPt (j + 1) (c * (2 * j + 3)) (c * (j + 2))

theorem c01_true : c01 := by
  intro j hj
  refine ⟨Ha.cop _ _ (-1) 2 (by push_cast; ring), fun c _ => ⟨by omega, j + 2, by omega,
    Ha.cop _ _ (-1) 1 (by push_cast; ring), by ring⟩⟩

/-- nicomachus-introduction-to-arithmetic-i-21-4 (I.21.4). "Note that with two parts over the whole in the greater
the third is understood, with three the fourth, with four the fifth, with five the sixth, and always so:
superbipartient-third, supertripartient-fourth, superquadripartient-fifth, superquintipartient-sixth." In the series
of I.21.1 the term with `m` parts is `2m+1 : m+1`, exceeding the lesser by `m` parts each its `(m+1)`-th, and these
`m` parts cannot be gathered into fewer larger parts (`m` and `m+1` coprime). -/
def c02 : Prop :=
  ∀ m : ℕ, 2 ≤ m → (2 * m + 1) * (m + 1) = (m + 1) * ((m + 1) + m) ∧ Nat.Coprime m (m + 1)

theorem c02_true : c02 := fun m _ => ⟨by ring, Ha.cop_succ m⟩

/-- nicomachus-introduction-to-arithmetic-i-21-5 (I.21.5). "The simple and uncompounded relations of relative
quantity are those already named; the compound ones, interwoven as it were of two into one, are these: as greater
terms the multiple superparticular and the multiple superpartient, as lesser terms those standing against each of
them, named with the prefix sub-." Closing the list of kinds: every ratio of a greater number to a lesser is
multiple, superparticular, superpartient, multiple superparticular or multiple superpartient. -/
def c03 : Prop :=
  ∀ a b : ℕ, 0 < b → b < a →
    (∃ k, 2 ≤ k ∧ a = k * b) ∨ (∃ d, 2 ≤ d ∧ Ha.SupPart d a b) ∨ (∃ m, Ha.SupPt m a b) ∨
      (∃ k d, 2 ≤ k ∧ 2 ≤ d ∧ Ha.MultSP k d a b) ∨ ∃ k m d, 2 ≤ k ∧ Ha.MultSPt k m d a b

theorem c03_true : c03 := by
  intro a b hb hab
  have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb
  obtain ⟨a', b', hcop, ha, hb'⟩ := Nat.exists_coprime a b
  generalize Nat.gcd a b = g at hg0 ha hb'
  subst ha hb'
  have hb0 : 0 < b' := by
    rcases Nat.eq_zero_or_pos b' with h | h
    · simp [h] at hb
    · exact h
  have hlt : b' < a' := Nat.lt_of_mul_lt_mul_right hab
  have hcr : Nat.Coprime (a' % b') b' := by
    unfold Nat.Coprime; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop
  have hdm := Nat.div_add_mod a' b'
  have hml := Nat.mod_lt a' hb0
  generalize a' / b' = q at hdm
  generalize a' % b' = r at hdm hml hcr
  subst hdm
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; omega
    · exact h
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · interval_cases r
    · have hb1 : b' = 1 := (Nat.coprime_zero_left _).1 hcr
      subst hb1
      exact Or.inl ⟨q, by omega, by ring⟩
    · rcases Nat.lt_or_ge q 2 with hq2 | hq2
      · obtain rfl : q = 1 := by omega
        exact Or.inr (Or.inl ⟨b', by omega, by unfold Ha.SupPart; ring⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, b', hq2, by omega, by unfold Ha.MultSP; ring⟩)))
  · rcases Nat.lt_or_ge q 2 with hq2 | hq2
    · obtain rfl : q = 1 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨r, hr2, b', hml, hcr, by ring⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q, r, b', hq2, hr2, hml, hcr, by ring⟩)))

/-- nicomachus-introduction-to-arithmetic-i-22-2 (I.22.2-5). "Examples: 5 of 2 is double sesquialter, 7 of 3 double
sesquitertian, 9 of 4 double sesquiquartan, 11 of 5 double sesquiquintan; and always so, comparing the odd numbers
alone from 5 with the numbers in order from 2, first with first ...; of the evens from 2 those from 5 differing by 5
are double sesquialters ...; the other species begins from the triple sesquialter, as 7 to 2, 14 to 4, and simply
those advancing by 7 to the evens from 2; then 10 to 3 is the first triple sesquitertian, 20 to 6 the second, and
simply the tens in order to the threes in order." -/
def c04 : Prop :=
  (∀ j : ℕ, 1 ≤ j → Ha.MultSP 2 (j + 1) (2 * j + 3) (j + 1)) ∧
  (∀ k : ℕ, 1 ≤ k → Ha.MultSP 2 2 (5 * k) (2 * k)) ∧
  (∀ k : ℕ, 1 ≤ k → Ha.MultSP 3 2 (7 * k) (2 * k)) ∧
  (∀ k : ℕ, 1 ≤ k → Ha.MultSP 3 3 (10 * k) (3 * k))

theorem c04_true : c04 := by
  refine ⟨fun j _ => ?_, fun k _ => ?_, fun k _ => ?_, fun k _ => ?_⟩ <;> simp only [Ha.MultSP] <;> ring

/-- nicomachus-introduction-to-arithmetic-i-22-3 (I.22.3). "If all those differing by 3 from 3 are set out, as 3, 6,
9, 12, 15, 18, 21, and in another row those differing by 7 from 7, as 7, 14, 21, 28, 35, 42, 49, and the greater are
compared with the less, first with first, ..., the second species appears, the double sesquitertians in their order.
Again, if the row of quadruples 4, 8, 12, ..., 32 is set out and beside it the numbers advancing by 9 from 9, as 9,
18, 27, 36, 45, 54, we have the double sesquiquartan." -/
def c05 : Prop :=
  (∀ k : ℕ, 1 ≤ k → Ha.MultSP 2 3 (7 * k) (3 * k)) ∧ (∀ k : ℕ, 1 ≤ k → Ha.MultSP 2 4 (9 * k) (4 * k))

theorem c05_true : c05 := by
  refine ⟨fun k _ => ?_, fun k _ => ?_⟩ <;> simp only [Ha.MultSP] <;> ring

/-- nicomachus-introduction-to-arithmetic-i-22-7 (I.22.7). In the ten-by-ten table (row `i` = `i, 2i, ..., 10i`):
"all compared with the same first row show the species of multiple; each with its neighbour above, beginning from the
second row, all the superparticulars; from the third row, compared with it and its successors, the odd-placed rows
from the fifth show the superpartients; the multiple superparticulars, if from the second row we compare those from
the fifth, first with first ..., with the third those from the seventh, with the fourth those from the ninth." -/
def c06 : Prop :=
  (∀ i j : ℕ, 2 ≤ i → i ≤ 10 → 1 ≤ j → j ≤ 10 → i * j = i * (1 * j)) ∧
  (∀ i j : ℕ, 2 ≤ i → i ≤ 9 → 1 ≤ j → j ≤ 10 → Ha.SupPart i ((i + 1) * j) (i * j)) ∧
  (∀ k j : ℕ, 1 ≤ k → k ≤ 3 → 1 ≤ j → j ≤ 10 → Ha.SupPt (k + 1) ((2 * k + 3) * j) ((k + 2) * j)) ∧
  (∀ k j : ℕ, 1 ≤ k → k ≤ 3 → 1 ≤ j → j ≤ 10 → Ha.MultSP 2 (k + 1) ((2 * k + 3) * j) ((k + 1) * j))

theorem c06_true : c06 := by
  refine ⟨fun i j _ _ _ _ => by ring, fun i j _ _ _ _ => by simp only [Ha.SupPart]; ring,
    fun k j _ _ _ _ => ⟨by omega, k + 2, by omega, Ha.cop _ _ (-1) 1 (by push_cast; ring), by ring⟩,
    fun k j _ _ _ _ => by simp only [Ha.MultSP]; ring⟩

/-- nicomachus-introduction-to-arithmetic-i-23-1 (I.23.1-2). "Its species: double superbipartient, then double
supertripartient, ...; as 8 of 3 is double superbipartient, and 16 of 6, and in general those from 8 differing by 8
of those from 3 differing by 3, rank with rank." -/
def c07 : Prop := ∀ k : ℕ, 1 ≤ k → Ha.MultSPt 2 2 3 (8 * k) (3 * k)

theorem c07_true : c07 := fun k _ => ⟨le_rfl, by norm_num, by norm_num, by ring⟩

/-- nicomachus-introduction-to-arithmetic-i-23-4 (I.23.4-6). "Let equal numbers be set out in three terms, first
units, then twos, then threes, and so on ...; the rules are: make the first equal to the first, the second equal to
the first and second together, the third equal to the first, two seconds and the third; from equality comes at once
the double, from the double the triple, from the triple the quadruple, then the quintuple, in order, forever."
Applying the rules `k` times to `a, a, a` gives `a, (k+1)a, (k+1)²a`. -/
def c08 : Prop := ∀ a k : ℕ, 1 ≤ a → Ha.T^[k] (a, a, a) = (a, (k + 1) * a, (k + 1) ^ 2 * a)

theorem c08_true : c08 := by
  intro a k _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [Ha.T, Prod.mk.injEq]; refine ⟨trivial, by ring, by ring⟩

/-- nicomachus-introduction-to-arithmetic-i-23-7 (I.23.7-9). "From these multiples reversed are born by the same
three rules the superparticulars in order: from the double reversed the sesquialter, from the triple the
sesquitertian, from the quadruple the sesquiquartan, ...; from the superparticulars reversed the superpartients
(from the sesquialter the superbipartient, ...); from them in direct order the multiple superparticulars (from the
sesquialter the double sesquialter, ...)." -/
def c09 : Prop :=
  (∀ n c : ℕ, 2 ≤ n → 1 ≤ c →
    Ha.SupPart n (Ha.T (n ^ 2 * c, n * c, c)).2.1 (Ha.T (n ^ 2 * c, n * c, c)).1 ∧
    Ha.SupPart n (Ha.T (n ^ 2 * c, n * c, c)).2.2 (Ha.T (n ^ 2 * c, n * c, c)).2.1) ∧
  (∀ n c : ℕ, 2 ≤ n → 1 ≤ c →
    Ha.SupPt n (Ha.T ((n + 1) ^ 2 * c, n * (n + 1) * c, n ^ 2 * c)).2.1
      (Ha.T ((n + 1) ^ 2 * c, n * (n + 1) * c, n ^ 2 * c)).1 ∧
    Ha.SupPt n (Ha.T ((n + 1) ^ 2 * c, n * (n + 1) * c, n ^ 2 * c)).2.2
      (Ha.T ((n + 1) ^ 2 * c, n * (n + 1) * c, n ^ 2 * c)).2.1) ∧
  (∀ n c : ℕ, 2 ≤ n → 1 ≤ c →
    Ha.MultSP 2 n (Ha.T (n ^ 2 * c, n * (n + 1) * c, (n + 1) ^ 2 * c)).2.1
      (Ha.T (n ^ 2 * c, n * (n + 1) * c, (n + 1) ^ 2 * c)).1 ∧
    Ha.MultSP 2 n (Ha.T (n ^ 2 * c, n * (n + 1) * c, (n + 1) ^ 2 * c)).2.2
      (Ha.T (n ^ 2 * c, n * (n + 1) * c, (n + 1) ^ 2 * c)).2.1)

theorem c09_true : c09 := by
  refine ⟨fun n c _ _ => ?_, fun n c hn _ => ?_, fun n c _ _ => ?_⟩
  · simp only [Ha.T, Ha.SupPart]; constructor <;> ring
  · simp only [Ha.T, Ha.SupPt]
    exact ⟨⟨hn, n + 1, by omega, Ha.cop_succ n, by ring⟩, ⟨hn, n + 1, by omega, Ha.cop_succ n, by ring⟩⟩
  · simp only [Ha.T, Ha.MultSP]; constructor <;> ring

/-- nicomachus-introduction-to-arithmetic-i-23-13 (I.23.13). From the superparticular triple `(n+1)², n(n+1), n²`
reversed and direct (e.g. 9, 6, 4 giving 9, 15, 25 and 4, 10, 25): "in all the derived triples, and the one from
which both come, the last square remains the same, the first passes into the lesser, and the extremes are always
squares." -/
def c10 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    IsSquare ((n + 1) ^ 2) ∧ IsSquare (n ^ 2) ∧
    IsSquare (Ha.T ((n + 1) ^ 2, n * (n + 1), n ^ 2)).1 ∧
    IsSquare (Ha.T ((n + 1) ^ 2, n * (n + 1), n ^ 2)).2.2 ∧
    IsSquare (Ha.T (n ^ 2, n * (n + 1), (n + 1) ^ 2)).1 ∧
    IsSquare (Ha.T (n ^ 2, n * (n + 1), (n + 1) ^ 2)).2.2 ∧
    (Ha.T ((n + 1) ^ 2, n * (n + 1), n ^ 2)).2.2 = (Ha.T (n ^ 2, n * (n + 1), (n + 1) ^ 2)).2.2 ∧
    (Ha.T (n ^ 2, n * (n + 1), (n + 1) ^ 2)).1 < (Ha.T ((n + 1) ^ 2, n * (n + 1), n ^ 2)).1

theorem c10_true : c10 := by
  intro n hn
  simp only [Ha.T]
  refine ⟨⟨n + 1, by ring⟩, ⟨n, by ring⟩, ⟨n + 1, by ring⟩, ⟨2 * n + 1, by ring⟩, ⟨n, by ring⟩,
    ⟨2 * n + 1, by ring⟩, by ring, by nlinarith⟩

/-- nicomachus-introduction-to-arithmetic-ii-2-1 (II.2). "Given three terms in any relation and proportion, multiple,
superparticular, superpartient or compound, provided the middle is to the less as the greater to the middle, always
subtract the less from the middle and set the less itself as first term, the remainder from the middle as second, and
what is left of the greatest after taking one first and two seconds as third; the resulting terms will be in another
relation prior by nature. Doing the same again you will find three more elementary terms, and so always, until they
are reduced to equality." -/
def c11 : Prop :=
  ∀ p m q : ℕ, 0 < p → 0 < m → 0 < q → p * q = m * m →
    (¬ (p = m ∧ q = m) →
      0 < (Ha.step (p, m, q)).1 ∧ 0 < (Ha.step (p, m, q)).2.1 ∧ 0 < (Ha.step (p, m, q)).2.2 ∧
        (Ha.step (p, m, q)).1 * (Ha.step (p, m, q)).2.2 = (Ha.step (p, m, q)).2.1 * (Ha.step (p, m, q)).2.1) ∧
    ∃ k, (Ha.step^[k] (p, m, q)).1 = (Ha.step^[k] (p, m, q)).2.1 ∧
      (Ha.step^[k] (p, m, q)).2.1 = (Ha.step^[k] (p, m, q)).2.2

theorem c11_true : c11 := by
  intro p m q hp hm hq h
  refine ⟨fun hne => ?_, Ha.reach m p q hp hm hq h⟩
  obtain ⟨h1, h2, h3, h4, _⟩ := Ha.step_spec p m q hp hm hq h hne
  exact ⟨h1, h2, h3, h4⟩

/-- nicomachus-introduction-to-arithmetic-ii-3-1 (II.3.1-2). "Every multiple will lead as many superparticular ratios
of the corresponding name as its place from unity, neither more nor fewer by any device; the doubles beget
sesquialters, the first one, the second two, ...; when the begotten superparticulars equal in number the multiples
that beget them, the number ending them all is found not to admit that part." The `k`-th `n`-fold from unity is
`nᵏ`. -/
def c12 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 1 ≤ k →
    (∃ x : ℕ → ℕ, x 0 = n ^ k ∧ ∀ i < k, n * x (i + 1) = (n + 1) * x i) ∧
    (∀ x : ℕ → ℕ, x 0 = n ^ k → (∀ i < k, n * x (i + 1) = (n + 1) * x i) → ¬ n ∣ x k) ∧
    ¬ ∃ x : ℕ → ℕ, x 0 = n ^ k ∧ ∀ i < k + 1, n * x (i + 1) = (n + 1) * x i

theorem c12_true : c12 := by
  intro n k hn _
  have hpos : 0 < n ^ k := by positivity
  have last : ∀ x : ℕ → ℕ, x 0 = n ^ k → (∀ i < k, n * x (i + 1) = (n + 1) * x i) → x k = (n + 1) ^ k := by
    intro x h0 hs
    have := Ha.chain n k x h0 k hs
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [this, Nat.mul_comm])
  refine ⟨⟨fun i => n ^ (k - i) * (n + 1) ^ i, by simp, fun i hi => ?_⟩, fun x h0 hs => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = i + 1 + j := ⟨k - (i + 1), by omega⟩
    have e1 : i + 1 + j - (i + 1) = j := by omega
    have e2 : i + 1 + j - i = j + 1 := by omega
    simp only [e1, e2]; ring
  · rw [last x h0 hs]; exact Ha.ndvd n k hn
  · rintro ⟨x, h0, hs⟩
    have hk := last x h0 (fun i hi => hs i (by omega))
    have e := hs k (by omega)
    rw [hk, ← pow_succ'] at e
    exact Ha.ndvd n (k + 1) hn ⟨x (k + 1), e.symm⟩

/-- nicomachus-introduction-to-arithmetic-ii-4-2 (II.4). In the diagram of II.3 (top row the `n`-folds `1, n, n², ...`,
each row below the superparticular `(n+1)/n` of the one above, entry `nʲ⁻ⁱ(n+1)ⁱ`): "the rows across, if double,
will have the parallel rows beneath them likewise, and the diagonals the next kind, triples; if the rows are triple,
the diagonals quadruple; if quadruple, quintuple, and so forever." -/
def c13 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ i j : ℕ, i ≤ j → n ^ (j + 1 - i) * (n + 1) ^ i = n * (n ^ (j - i) * (n + 1) ^ i)) ∧
    (∀ i j : ℕ, i ≤ j →
      n ^ ((j + 1) - (i + 1)) * (n + 1) ^ (i + 1) = (n + 1) * (n ^ (j - i) * (n + 1) ^ i))

theorem c13_true : c13 := by
  intro n _
  refine ⟨fun i j hij => ?_, fun i j _ => ?_⟩
  · rw [show j + 1 - i = (j - i) + 1 by omega]; ring
  · rw [Nat.add_sub_add_right]; ring

/-- nicomachus-introduction-to-arithmetic-ii-5-1 (II.5.1-4). "The first two superparticulars taken together make the
first multiple, the double: every double is a system of sesquialter and sesquitertian, and every sesquialter and
sesquitertian compounded give a double; since 3 is sesquialter of 2 and 4 sesquitertian of 3, 4 is double of 2;
again since 6 is double of 3, there is a mean, 4, sesquitertian of the one and sesquialter of the other. From double
and sesquialter compounded a triple necessarily arises (12 of 6 double, 18 of 12 sesquialter, 18 triple of 6; or 9
the sesquialter of 6, and 18 double of 9); into them it is resolved (6 triple of 2 has the mean 3); the triple with
the sesquitertian makes the quadruple, the quadruple with the sesquiquartan the quintuple, and so forever." -/
def c14 : Prop :=
  (∀ x y z : ℕ, 2 * y = 3 * x → 3 * z = 4 * y → z = 2 * x) ∧
  (∀ x y z : ℕ, 3 * y = 4 * x → 2 * z = 3 * y → z = 2 * x) ∧
  (∀ x z : ℕ, 0 < x → z = 2 * x → ∃ y : ℚ, 0 < y ∧ 3 * y = 4 * (x : ℚ) ∧ 2 * (z : ℚ) = 3 * y) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ x y z : ℕ, y = n * x → n * z = (n + 1) * y → z = (n + 1) * x) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ x y z : ℕ, n * y = (n + 1) * x → z = n * y → z = (n + 1) * x) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ x z : ℕ, 0 < x → z = (n + 1) * x → ∃ y : ℕ, 0 < y ∧ y = n * x ∧ n * z = (n + 1) * y)

theorem c14_true : c14 := by
  refine ⟨fun x y z h1 h2 => by omega, fun x y z h1 h2 => by omega, fun x z hx hz => ?_,
    fun n hn x y z h1 h2 => ?_, fun n hn x y z h1 h2 => ?_, fun n hn x z hx hz => ?_⟩
  · refine ⟨4 * x / 3, by positivity, by ring, ?_⟩
    rw [hz]; push_cast; ring
  · subst h1
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by rw [h2]; ring)
  · rw [h2, h1]
  · exact ⟨n * x, by positivity, rfl, by rw [hz]; ring⟩

/-- nicomachus-introduction-to-arithmetic-ii-6-4 (II.6.4-5). "Unity alone of all number, multiplied by itself,
produces nothing more than itself." (The comparison with the point, which added to a point makes nothing greater,
is not mathematics that can be stated.) -/
def c15 : Prop := ∀ n : ℕ, 1 ≤ n → (n * n = n ↔ n = 1)

theorem c15_true : c15 := by
  intro n hn
  constructor
  · intro h; exact Nat.eq_of_mul_eq_mul_left hn (by rw [h, mul_one])
  · rintro rfl; rfl

/-- nicomachus-introduction-to-arithmetic-ii-7-4 (II.7.4). "In plane figures, if straight lines are drawn from the
angles to the middle, every rectilinear figure is resolved into as many triangles as it has sides, while the triangle
treated the same way does not change into anything else but into itself (triangles)." Read for a convex figure with
a point strictly inside (R8): the `n` triangles `O, V i, V (i+1)` are genuine, have disjoint interiors and together
make up the figure. -/
def c16 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (V : Fin n → Pt) (O : Pt),
    (∀ i j, j ≠ i → j ≠ finRotate n i → 0 < Ha.cross (V i) (V (finRotate n i)) (V j)) →
    (∀ i, 0 < Ha.cross (V i) (V (finRotate n i)) O) →
    (∀ i, 0 < Ha.cross O (V i) (V (finRotate n i))) ∧
    (⋃ i, convexHull ℝ {O, V i, V (finRotate n i)}) = convexHull ℝ (Set.range V) ∧
    (∀ i j, i ≠ j → interior (convexHull ℝ {O, V i, V (finRotate n i)}) ∩
      interior (convexHull ℝ {O, V j, V (finRotate n j)}) = ∅)

/-- nicomachus-introduction-to-arithmetic-ii-8-1 (II.8.1-3). "A triangular number is one which, resolved into units,
arranged in a plane, figures an equilateral triangle, as 3, 6, 10, 15, 21, 28 and the following; unity is triangular
potentially, 3 the first in actuality; the sides increase by the consecutive number: the side of the potential first
is unity, of 3 is two, of 6 three, ...; it is produced from the natural series by adding successive numbers from the
beginning, so that the sides of each have as many units as numbers were added to make it." The triangle of side `n`
is the arrangement of units at the lattice points `(i, j)` with `i + j < n` (rows of `n, n-1, ..., 1` units). -/
def c17 : Prop :=
  (∀ n : ℕ, (((Finset.range n) ×ˢ (Finset.range n)).filter fun p : ℕ × ℕ => p.1 + p.2 < n).card =
      ∑ i ∈ Finset.range n, (i + 1)) ∧
  (List.range 7).map (fun i => (((Finset.range (i + 1)) ×ˢ (Finset.range (i + 1))).filter
      fun p : ℕ × ℕ => p.1 + p.2 < i + 1).card) = [1, 3, 6, 10, 15, 21, 28]

private lemma c17_card (n : ℕ) :
    (((Finset.range n) ×ˢ (Finset.range n)).filter fun p : ℕ × ℕ => p.1 + p.2 < n).card =
      ∑ i ∈ Finset.range n, (i + 1) := by
  rw [Finset.card_filter, Finset.sum_product]
  have h2 : ∀ x ∈ Finset.range n, ((Finset.range n).filter (fun y => x + y < n)).card = n - x := by
    intro x hx
    have : (Finset.range n).filter (fun y => x + y < n) = Finset.range (n - x) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; omega
    rw [this, Finset.card_range]
  simp only [Finset.card_filter] at h2
  refine (Finset.sum_congr rfl h2).trans ?_
  refine (Finset.sum_congr rfl fun i hi => ?_).trans (Finset.sum_range_reflect (fun i => i + 1) n)
  simp only [Finset.mem_range] at hi
  show n - i = n - 1 - i + 1
  omega

theorem c17_true : c17 :=
  ⟨c17_card, by simp only [c17_card]; decide⟩

/-- nicomachus-introduction-to-arithmetic-ii-9-1 (II.9.1-4). "The square is 1, 4, 9, 16, 25, 36, 49, 64, 81, 100,
...; its sides advance by the natural series ...; it is produced by adding to unity not the successive numbers but
all those one apart, that is the odd: 1, then 1+3, then 1+3+5, then 1+3+5+7, ...; and the side of each has as many
units as there are numbers added to produce it." -/
def c18 : Prop :=
  (∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = Ha.poly 4 n) ∧
  (List.range 10).map (fun i => Ha.poly 4 (i + 1)) = [1, 4, 9, 16, 25, 36, 49, 64, 81, 100]

theorem c18_true : c18 :=
  ⟨fun n => by simpa using Ha.gnomon_sum 4 n, by decide⟩

/-- nicomachus-introduction-to-arithmetic-ii-10-1 (II.10.1-4). "The pentagonal numbers are 1, 5, 12, 22, 35, 51, 70
...; they are produced by adding the numbers from unity that differ by 3 (1, 4, 7, 10, ...); and the side of each has
as many units as terms were added ...; there will be 22, 35, 51, 70, 92, 117, and so forever." -/
def c19 : Prop :=
  (∀ n : ℕ, ∑ i ∈ Finset.range n, (3 * i + 1) = Ha.poly 5 n) ∧
  (List.range 9).map (fun i => Ha.poly 5 (i + 1)) = [1, 5, 12, 22, 35, 51, 70, 92, 117]

theorem c19_true : c19 :=
  ⟨fun n => by simpa using Ha.gnomon_sum 5 n, by decide⟩

/-- nicomachus-introduction-to-arithmetic-ii-11-1 (II.11.1-4). "Hexagonals 1, 6, 15, 28, 45, 66 come from gnomons
differing by 4: 1, 5, 9, 13, 17, 21; heptagonals have gnomons differing by 5, as 1, 6, 11, 16, 21, 26, 31, 36, and
are 1, 7, 18, 34, 55, 81, 112, 148; octagonals advance by gnomons differing by 6; and universally the gnomons of
each polygon differ by two less than the number of its angles." -/
def c20 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∀ n : ℕ, ∑ i ∈ Finset.range n, ((k - 2) * i + 1) = Ha.poly k n) ∧
  (List.range 6).map (fun i => 4 * i + 1) = [1, 5, 9, 13, 17, 21] ∧
  (List.range 6).map (fun i => Ha.poly 6 (i + 1)) = [1, 6, 15, 28, 45, 66] ∧
  (List.range 8).map (fun i => 5 * i + 1) = [1, 6, 11, 16, 21, 26, 31, 36] ∧
  (List.range 8).map (fun i => Ha.poly 7 (i + 1)) = [1, 7, 18, 34, 55, 81, 112, 148] ∧
  (∀ n : ℕ, ∑ i ∈ Finset.range n, (6 * i + 1) = Ha.poly 8 n)

theorem c20_true : c20 :=
  ⟨fun k _ n => Ha.gnomon_sum k n, by decide, by decide, by decide, by decide,
    fun n => by simpa using Ha.gnomon_sum 8 n⟩

/-- nicomachus-introduction-to-arithmetic-ii-12-2 (II.12.2). "Every square figure divided diagonally is resolved into
two triangles, and every square number is resolved into two consecutive triangular numbers, and so is composed of
two consecutive triangles." -/
def c21 : Prop := ∀ n : ℕ, 2 ≤ n → Ha.poly 4 n = Ha.poly 3 n + Ha.poly 3 (n - 1)

theorem c21_true : c21 := fun n hn => Ha.poly_succ 3 n (by norm_num) (by omega)

/-- nicomachus-introduction-to-arithmetic-ii-12-3 (II.12.3-4). "A triangle joined to any square figure makes a
pentagon, as 1 joined to the square 4 makes the pentagon 5, to the next, 9, the next, 3, makes 12, to 16 the next, 6,
gives 22, to 25 the 10 gives 35, and always so; in the same way triangles added in the same order to pentagons will
produce the hexagons, joined to these the heptagons, then the octagons, forever." -/
def c22 : Prop := ∀ k : ℕ, 4 ≤ k → ∀ n : ℕ, 2 ≤ n → Ha.poly (k + 1) n = Ha.poly k n + Ha.poly 3 (n - 1)

theorem c22_true : c22 := fun k hk n hn => Ha.poly_succ k n (by omega) (by omega)

/-- nicomachus-introduction-to-arithmetic-ii-12-6 (II.12.6-8). "Universally the squares are the sum of the triangles
above them in the same place and of those above these; ... so that each polygon is the sum of the polygon above it of
the same place with one fewer angle and of the triangle one place back." -/
def c23 : Prop := ∀ k : ℕ, 3 ≤ k → ∀ n : ℕ, 2 ≤ n → Ha.poly (k + 1) n = Ha.poly k n + Ha.poly 3 (n - 1)

theorem c23_true : c23 := fun k hk n hn => Ha.poly_succ k n (by omega) (by omega)

/-- nicomachus-introduction-to-arithmetic-ii-13-3 (II.13.3-5). "From an equilateral triangle, if one conceives three
straight lines from the angles, equal in length to the sides of the triangle, converging upward to one and the same
point, a pyramid is completed, contained by four equilateral triangles equal to one another; again from a square
plane, four straight lines equal in length to the sides of the square converging upward to one point complete a
pyramid on a square base, contained by four equilateral triangles and the square." -/
def c24 : Prop :=
  (∀ A B C : Ha.E3, 0 < dist A B → dist B C = dist A B → dist C A = dist A B →
    ∃ D : Ha.E3, dist D A = dist A B ∧ dist D B = dist A B ∧ dist D C = dist A B) ∧
  (∀ A B C D : Ha.E3, Ha.IsSq3 A B C D →
    ∃ E : Ha.E3, dist E A = dist A B ∧ dist E B = dist A B ∧ dist E C = dist A B ∧ dist E D = dist A B)

theorem c24_true : c24 := by
  constructor
  · intro A B C hs hBC hCA
    have hs0 : dist A B ≠ 0 := hs.ne'
    set t := Real.sqrt (8 / 9) / dist A B with ht
    have ht2 : t ^ 2 = 8 / 9 / dist A B ^ 2 := by
      rw [ht, div_pow, Real.sq_sqrt (by norm_num)]
    refine ⟨Ha.apex 3 A B C t, Ha.dist_of_sq hs.le ?_, Ha.dist_of_sq hs.le ?_, Ha.dist_of_sq hs.le ?_⟩
    · rw [Ha.tetA, hBC, hCA, ht2]; field_simp; ring
    · rw [Ha.tetB, hBC, hCA, ht2]; field_simp; ring
    · rw [Ha.tetC, hBC, hCA, ht2]; field_simp; ring
  · rintro A B C D ⟨hC, hs, hAD, hdot⟩
    have hs0 : dist A B ≠ 0 := hs.ne'
    set h := Real.sqrt (1 / 2) / dist A B with hh
    have hh2 : h ^ 2 = 1 / 2 / dist A B ^ 2 := by
      rw [hh, div_pow, Real.sq_sqrt (by norm_num)]
    refine ⟨Ha.apex 2 A B D h, Ha.dist_of_sq hs.le ?_, Ha.dist_of_sq hs.le ?_, Ha.dist_of_sq hs.le ?_,
      Ha.dist_of_sq hs.le ?_⟩
    · rw [Ha.sqA, hAD, hdot, hh2]; field_simp; ring
    · rw [Ha.sqB, hAD, hdot, hh2]; field_simp; ring
    · rw [Ha.sqC A B C D h hC, hAD, hdot, hh2]; field_simp; ring
    · rw [Ha.sqD, hAD, hdot, hh2]; field_simp; ring

/-- nicomachus-introduction-to-arithmetic-ii-13-7 (II.13.7-8). "Those from a triangular base are in order 1, 4, 10,
20, 35, 56, 84 and so on; their generation is the triangles themselves piled on one another, first 1, then 1 and 3,
then 1, 3, 6, then 10 with these, then 15, then 21, then 28, forever; the greatest number is conceived lowest, for it
is the base, the next above it, ..., until unity appears at the vertex." The triangles are `1, 3, 6, 10, 15, 21, 28`
and the pyramids of sides `1..7` (sums of the first triangles) are `1, 4, 10, 20, 35, 56, 84`. -/
def c25 : Prop :=
  (List.range 7).map (fun i => Ha.poly 3 (i + 1)) = [1, 3, 6, 10, 15, 21, 28] ∧
  (List.range 7).map (fun i => Ha.pyr (i + 1)) = [1, 4, 10, 20, 35, 56, 84]

theorem c25_true : c25 := ⟨by decide, by decide⟩

end OldestOpen.Listed.r3u40
