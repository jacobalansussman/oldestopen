import Mathlib
import OldestOpen.Euclid.BookI

/-!
Unit r1u09, half b: Āpastamba Śulbasūtra, Epicharmus, Thymaridas, Aristaeus, Aristoxenus.

Conventions.
* Plane geometry uses `Pt` (the Euclidean plane) and `area` (Lebesgue measure) from `OldestOpen.Euclid.Basic`.
  `cordRight a b c` says: whenever two cords of lengths `a` and `b` meet at a point and the cord joining their far
  ends is `c` (the Śulba "diagonal cord" of the sides `a`, `b`), the angle there is right.
* In `c32` the great altar lies in `ℝ × ℝ`, x measured eastward from the western side, y northward from the
  prsthya (the east-west midline); the western side is 30 long, the eastern 24, the length 36.
* In `c44`/`c45` a line in position is a triple `(a, b, c)` (the line `a x + b y + c = 0`) with `(a, b) ≠ 0`; the
  given lines are distinct (no triple a nonzero multiple of another). A line drawn from `P` to it at a given
  angle `θ` (`0 < θ < π`) is measured by the signed distance `(a x + b y + c) / √(a² + b²)` divided by `sin θ`
  (signed lengths, the reading under which the three- and four-line locus is the classical theorem).
  "Lies on a conic given in position" is read as: all such points lie on one curve
  `A x² + B x y + C y² + D x + E y + F = 0` with the coefficients not all zero.
-/

namespace OldestOpen.Listed.r1u09

open EuclideanGeometry Real
open OldestOpen.Euclid (Pt area)

/-- Two cords of lengths `a`, `b` meeting at `B`, with the cord joining their other ends of length `c`, make a
right angle at `B`. -/
def cordRight (a b c : ℝ) : Prop :=
  ∀ A B C : Pt, dist A B = a → dist B C = b → dist A C = c → ∠ A B C = π / 2

private lemma cordRight_of (a b c : ℝ) (h : a ^ 2 + b ^ 2 = c ^ 2) : cordRight a b c := by
  intro A B C hab hbc hac
  apply (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).1
  rw [dist_comm C B, hab, hbc, hac]
  linear_combination -h

/-- apastamba-sulbasutra-3-9 (ĀpŚus 3.9b): "By whatever amount he increases (the side), he places (a strip of
that width) on its two sides, and the square made by that (amount) at the corner." -/
def c26 : Prop := ∀ a b : ℝ, 0 < a → 0 < b → (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2

theorem c26_true : c26 := fun a b _ _ => by ring

/-- apastamba-sulbasutra-5-2 (ĀpŚus 5.1-5.2a): "Thirty padas is the western breadth, thirty-six the length,
twenty-four the eastern breadth ... Adding eighteen to the cord of thirty-six, he makes a mark at twelve and at
fifteen from the western end; tying the ends to the ends of the prsthya and stretching southward by the
fifteen-mark he fixes a peg ..." The cord of 36 + 18 is split by the mark at 15 into 15 and 36 + 18 - 15, and
cords 36 and 15 with that third side make a right angle. -/
def c27 : Prop := cordRight 36 15 (36 + 18 - 15)

theorem c27_true : c27 := cordRight_of _ _ _ (by norm_num)

/-- apastamba-sulbasutra-5-3 (ĀpŚus 5.3): "For (sides) three and four the diagonal cord is five; with these
trebled the two amsas, with them quadrupled the two sronis." -/
def c28 : Prop :=
  cordRight 3 4 5 ∧ cordRight (3 * 3) (3 * 4) (3 * 5) ∧ cordRight (4 * 3) (4 * 4) (4 * 5)

theorem c28_true : c28 :=
  ⟨cordRight_of _ _ _ (by norm_num), cordRight_of _ _ _ (by norm_num), cordRight_of _ _ _ (by norm_num)⟩

/-- apastamba-sulbasutra-5-4 (ĀpŚus 5.4): "For twelve and five the diagonal cord is thirteen; with these the
amsas, with them doubled the sronis." -/
def c29 : Prop := cordRight 12 5 13 ∧ cordRight (2 * 12) (2 * 5) (2 * 13)

theorem c29_true : c29 := ⟨cordRight_of _ _ _ (by norm_num), cordRight_of _ _ _ (by norm_num)⟩

/-- apastamba-sulbasutra-5-5a (ĀpŚus 5.5a): "For fifteen and eight the diagonal cord is seventeen; with these
the sronis." -/
def c30 : Prop := cordRight 15 8 17

theorem c30_true : c30 := cordRight_of _ _ _ (by norm_num)

/-- apastamba-sulbasutra-5-5b (ĀpŚus 5.5b-5.6): "For twelve and thirty-five the diagonal cord is thirty-seven;
with these the amsas. So many are the layings-out of the altar to be known." -/
def c31 : Prop := cordRight 12 35 37

theorem c31_true : c31 := cordRight_of _ _ _ (by norm_num)

/-- apastamba-sulbasutra-5-7b (ĀpŚus 5.7b): "From the southern amsa he should drop (a line) at twelve onto the
southern sroni; turning the cut piece round he should place it on the north: that is a rectangle; so joined he
should reckon it." The altar is cut along `y = -12`; the cut piece, turned over and moved north, together with
the rest makes the rectangle `[0, 36] × [-12, 15]`. -/
def c32 : Prop :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 36 ∧ |p.2| ≤ 15 - p.1 / 12} =
      {p : ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 36 ∧ |p.2| ≤ 15 - p.1 / 12) ∧ -12 ≤ p.2} ∪
        {p : ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 36 ∧ |p.2| ≤ 15 - p.1 / 12) ∧ p.2 ≤ -12} ∧
    {p : ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 36 ∧ |p.2| ≤ 15 - p.1 / 12) ∧ -12 ≤ p.2} ∪
        (fun p : ℝ × ℝ => (36 - p.1, p.2 + 27)) ''
          {p : ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 36 ∧ |p.2| ≤ 15 - p.1 / 12) ∧ p.2 ≤ -12} =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 36 ∧ -12 ≤ p.2 ∧ p.2 ≤ 15}

theorem c32_true : c32 := by
  refine ⟨?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      by_cases hy : y ≤ -12
      · exact Or.inr ⟨h, hy⟩
      · exact Or.inl ⟨h, by linarith⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro (⟨⟨h0, h1, h2⟩, h3⟩ | ⟨a, b, ⟨⟨h0, h1, h2⟩, h3⟩, rfl, rfl⟩)
      · rw [abs_le] at h2
        exact ⟨h0, h1, h3, by linarith⟩
      · rw [abs_le] at h2
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩
      by_cases hy : y ≤ 15 - x / 12
      · exact Or.inl ⟨⟨h0, h1, abs_le.2 ⟨by linarith, hy⟩⟩, h2⟩
      · refine Or.inr ⟨36 - x, y - 27, ⟨⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩,
          by linarith⟩, by ring, by ring⟩

/-- apastamba-sulbasutra-8-6 (ĀpŚus 8.6a-b): "For (altars) of eight-fold (area) and more, what is in excess of
seven he should divide into seven and add to each purusa, because a change of shape is not enjoined." Seven
purusa-squares each enlarged by a seventh of the excess make up the `n`-fold area (an area, a real number). -/
def c33 : Prop := ∀ n : ℝ, 8 ≤ n → 7 * (1 + (n - 7) / 7) = n

theorem c33_true : c33 := fun n _ => by ring

/-- apastamba-sulbasutra-9-5 (ĀpŚus 9.5): "For (altars) with wings and tail, when the vidha is increased or
decreased, making the side producing a seventh of the vidha stand for the purusa, he should lay out." Seven
squares on that side make up the area `v`. -/
def c35 : Prop := ∀ v : ℝ, 0 < v → 7 * Real.sqrt (v / 7) ^ 2 = v

theorem c35_true : c35 := fun v hv => by
  rw [Real.sq_sqrt (by positivity)]; ring

/-- apastamba-sulbasutra-12-5 (ĀpŚus 12.5): "Making a square ground twice as large as the altar with its aratni
and pradesa, he should draw from the middle of the eastern side to the (western) corners: that is the prauga."
The square `A B C D` (`D = A + C - B`, eastern side `A B`) has area `2 X`; the triangle from the midpoint of `A B`
to the western corners `C`, `D` has area `X`. -/
def c36 : Prop :=
  ∀ (A B C : Pt) (X : ℝ), dist A B = dist B C → ∠ A B C = π / 2 →
    area (convexHull ℝ {A, B, C, A + C - B}) = 2 * X →
    area (convexHull ℝ {midpoint ℝ A B, C, A + C - B}) = X

theorem c36_true : c36 := by
  intro A B C X _ _ hX
  rw [OldestOpen.Euclid.BookI.Prop39to42Aux.area_para] at hX
  rw [OldestOpen.Euclid.BookI.Prop39to42Aux.area_tri]
  have h : OldestOpen.Euclid.BookI.Prop39to42Aux.cross (midpoint ℝ A B - C) (A + C - B - C) =
      OldestOpen.Euclid.BookI.Prop39to42Aux.cross (A - B) (C - B) := by
    simp only [OldestOpen.Euclid.BookI.Prop39to42Aux.cross, midpoint_eq_smul_add, invOf_eq_inv,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h]; linarith

/-- apastamba-sulbasutra-12-9 (ĀpŚus 12.9): "Laying out a rectangle of just that size, he should draw from the
middles of the eastern and western sides to the middles of the southern and northern: that is the double
prauga." The rectangle `A B C D` (`D = A + C - B`) has area `2 X`; the figure on the midpoints of its sides has
area `X`. -/
def c37 : Prop :=
  ∀ (A B C : Pt) (X : ℝ), ∠ A B C = π / 2 →
    area (convexHull ℝ {A, B, C, A + C - B}) = 2 * X →
    area (convexHull ℝ {midpoint ℝ A B, midpoint ℝ B C, midpoint ℝ C (A + C - B),
      midpoint ℝ (A + C - B) A}) = X

theorem c37_true : c37 := by
  intro A B C X _ hX
  rw [OldestOpen.Euclid.BookI.Prop39to42Aux.area_para] at hX
  have hD : midpoint ℝ (A + C - B) A = midpoint ℝ A B + midpoint ℝ C (A + C - B) - midpoint ℝ B C := by
    ext i
    simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  rw [hD, OldestOpen.Euclid.BookI.Prop39to42Aux.area_para]
  have h : OldestOpen.Euclid.BookI.Prop39to42Aux.cross (midpoint ℝ A B - midpoint ℝ B C)
      (midpoint ℝ C (A + C - B) - midpoint ℝ B C) =
      OldestOpen.Euclid.BookI.Prop39to42Aux.cross (A - B) (C - B) / 2 := by
    simp only [OldestOpen.Euclid.BookI.Prop39to42Aux.cross, midpoint_eq_smul_add, invOf_eq_inv,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h, abs_div, abs_two]
  linarith

/-- epicharmus-growing-argument-odd-and-even-pebble (Diogenes Laertius III.11): "If to a number, odd if you
like or even, someone wishes to add a pebble or take one of those there, does it seem to you it would still be
the same? — Not to me." -/
def c38 : Prop := ∀ n : ℕ, n + 1 ≠ n ∧ (1 ≤ n → n - 1 ≠ n)

theorem c38_true : c38 := fun n => ⟨by omega, fun _ => by omega⟩

/-- epicharmus-growing-argument-odd-and-even-cubit (Diogenes Laertius III.11): "Nor, if to a cubit measure one
wishes to add another length or cut off from what was there, would that measure still remain?" -/
def c39 : Prop := ∀ m d : ℝ, 0 < d → m + d ≠ m ∧ m - d ≠ m

theorem c39_true : c39 := fun m d hd => ⟨by linarith, by linarith⟩

/-- thymaridas-epanthema-rule (Iamblichus, In Nic. pp. 88-89 Pistelli): "When given or unknown (quantities)
divide a given (total) and one of them is added to each of the rest, the sum of all these, less the quantity
fixed at the start, for three (quantities) assigns the whole to the one compared, from which what remains for
each of the others is found by subtraction; for four the half, for five the third, for six the fourth, and so
on." Numbers are positive whole numbers. With `n ≥ 3` numbers `x 0, ..., x (n-1)`, `x 0` the compared one,
the sum of the pair sums `x 0 + x i` (`1 ≤ i < n`) less the total, divided by `n - 2`, is `x 0`; each other number
is its pair sum less `x 0`. -/
def c40 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ x : ℕ → ℕ, (∀ i < n, 0 < x i) →
    x 0 = ((∑ i ∈ Finset.Ico 1 n, (x 0 + x i)) - ∑ i ∈ Finset.range n, x i) / (n - 2) ∧
    ∀ i ∈ Finset.Ico 1 n, x i = (x 0 + x i) - x 0

theorem c40_true : c40 := by
  intro n hn x _
  refine ⟨?_, fun i _ => by omega⟩
  have h1 : ∑ i ∈ Finset.Ico 1 n, (x 0 + x i) = (n - 1) * x 0 + ∑ i ∈ Finset.Ico 1 n, x i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have h2 : ∑ i ∈ Finset.range n, x i = x 0 + ∑ i ∈ Finset.Ico 1 n, x i := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n), zero_add]
  rw [h1, h2]
  have h3 : (n - 1) * x 0 + ∑ i ∈ Finset.Ico 1 n, x i - (x 0 + ∑ i ∈ Finset.Ico 1 n, x i) =
      (n - 2) * x 0 := by
    generalize ∑ i ∈ Finset.Ico 1 n, x i = S
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
      show (m + 1) * x 0 + S = m * x 0 + (x 0 + S) by ring, Nat.add_sub_cancel]
  rw [h3, Nat.mul_div_cancel_left _ (by omega : 0 < n - 2)]

/-- The four conditions of Iamblichus's example: first and second twice third and fourth, first and third
three times second and fourth, first and fourth four times second and third, all together five times second
and third. -/
def thymRatios (a b c d : ℚ) : Prop :=
  a + b = 2 * (c + d) ∧ a + c = 3 * (b + d) ∧ a + d = 4 * (b + c) ∧ a + b + c + d = 5 * (b + c)

/-- thymaridas-epanthema-p1-halves (Iamblichus, pp. 92-93): "the halves of the proposed numbers will also show
the same ratios, 36½, 3½, 8½ and 11½, whose total is 60 ... And if we make multiples of the original ones by any
kind of multiple, or superparticular or superpartient (ratio), the results will all contain the same ratios."
The originals are 73, 7, 17, 23. A multiple is a whole number `m ≥ 2`; superparticular and superpartient ratios
`(q + r) : q` (`0 < r < q`) are exactly the rationals strictly between 1 and 2. -/
def c41 : Prop :=
  thymRatios (73 / 2) (7 / 2) (17 / 2) (23 / 2) ∧ (73 / 2 + 7 / 2 + 17 / 2 + 23 / 2 : ℚ) = 60 ∧
    ∀ k : ℚ, ((∃ m : ℕ, 2 ≤ m ∧ k = m) ∨ (1 < k ∧ k < 2)) →
      thymRatios (k * 73) (k * 7) (k * 17) (k * 23)

theorem c41_true : c41 := by
  refine ⟨by norm_num [thymRatios], by norm_num, fun k _ => ?_⟩
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- A line `a x + b y + c = 0`, given by its coefficients, with `(a, b) ≠ 0`. -/
def IsLine (l : ℝ × ℝ × ℝ) : Prop := (l.1, l.2.1) ≠ (0, 0)

/-- `m` is the same line as `l` (a nonzero multiple of it). -/
def SameLine (l m : ℝ × ℝ × ℝ) : Prop := ∃ t : ℝ, t ≠ 0 ∧ m = t • l

/-- Signed distance from `P` to the line `l`. -/
noncomputable def lineVal (l : ℝ × ℝ × ℝ) (P : ℝ × ℝ) : ℝ :=
  (l.1 * P.1 + l.2.1 * P.2 + l.2.2) / √(l.1 ^ 2 + l.2.1 ^ 2)

/-- `K` is the zero set of a nonzero polynomial of degree at most 2 (a conic, possibly degenerate). -/
def IsConic (K : Set (ℝ × ℝ)) : Prop :=
  ∃ A B C D E F : ℝ, (A, B, C, D, E, F) ≠ 0 ∧
    K = {P | A * P.1 ^ 2 + B * P.1 * P.2 + C * P.2 ^ 2 + D * P.1 + E * P.2 + F = 0}

/-- aristaeus-solid-loci-three-line-locus (Pappus VII.36): "If from one point straight lines are drawn at given
angles to three straight lines given in position, and the ratio of the rectangle contained by two of the drawn
lines to the square on the remaining one is given, the point will lie on a solid locus given in position, that
is, on one of the three conic lines." Drawn lines are signed (see the conventions). -/
def c44 : Prop :=
  ∀ l : Fin 3 → ℝ × ℝ × ℝ, (∀ i, IsLine (l i)) → (∀ i j, i ≠ j → ¬ SameLine (l i) (l j)) →
  ∀ θ : Fin 3 → ℝ, (∀ i, 0 < θ i ∧ θ i < π) → ∀ k : ℝ, 0 < k →
    ∃ K, IsConic K ∧
      {P | (lineVal (l 0) P / sin (θ 0)) * (lineVal (l 1) P / sin (θ 1)) =
        k * (lineVal (l 2) P / sin (θ 2)) ^ 2} ⊆ K

private lemma sq_add_sq_pos {a b : ℝ} (h : (a, b) ≠ (0, 0)) : 0 < a ^ 2 + b ^ 2 := by
  by_contra hc
  apply h
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  rw [pow_eq_zero_iff two_ne_zero] at ha hb
  rw [ha, hb]

private lemma two_lin (A0 B0 A1 B1 : ℝ) (h : ∀ t : ℝ, (A0 - t * B0) * (A1 - t * B1) = 0) :
    (A0 = 0 ∧ B0 = 0) ∨ (A1 = 0 ∧ B1 = 0) := by
  have h0 : A0 * A1 = 0 := by linear_combination h 0
  rcases mul_eq_zero.1 h0 with ha | ha
  · subst ha
    by_cases hb : B0 = 0
    · exact Or.inl ⟨rfl, hb⟩
    · have k1 : B0 * (A1 - B1) = 0 := by linear_combination -(h 1)
      have k2 : B0 * (A1 + B1) = 0 := by linear_combination h (-1)
      have e1 := (mul_eq_zero.1 k1).resolve_left hb
      have e2 := (mul_eq_zero.1 k2).resolve_left hb
      exact Or.inr ⟨by linarith, by linarith⟩
  · subst ha
    by_cases hb : B1 = 0
    · exact Or.inr ⟨rfl, hb⟩
    · have k1 : (A0 - B0) * B1 = 0 := by linear_combination -(h 1)
      have k2 : (A0 + B0) * B1 = 0 := by linear_combination h (-1)
      have e1 := (mul_eq_zero.1 k1).resolve_right hb
      have e2 := (mul_eq_zero.1 k2).resolve_right hb
      exact Or.inl ⟨by linarith, by linarith⟩

private lemma same_of_on (a b c a2 b2 c2 px py : ℝ) (hn : 0 < a2 ^ 2 + b2 ^ 2)
    (hP : a2 * px + b2 * py + c2 = 0) (hα : a * px + b * py + c = 0) (hβ : a * b2 - b * a2 = 0)
    (hab : (a, b) ≠ (0, 0)) : SameLine (a2, b2, c2) (a, b, c) := by
  have hn' := hn.ne'
  refine ⟨(a * a2 + b * b2) / (a2 ^ 2 + b2 ^ 2), ?_, ?_⟩
  · intro ht
    apply hab
    have h0 : a * a2 + b * b2 = 0 := by
      rcases div_eq_zero_iff.1 ht with h | h
      · exact h
      · exact absurd h hn'
    have ha : a * (a2 ^ 2 + b2 ^ 2) = 0 := by linear_combination a2 * h0 + b2 * hβ
    have hb : b * (a2 ^ 2 + b2 ^ 2) = 0 := by linear_combination b2 * h0 - a2 * hβ
    rw [(mul_eq_zero.1 ha).resolve_right hn', (mul_eq_zero.1 hb).resolve_right hn']
  · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hn']
      linear_combination b2 * hβ
    · rw [div_mul_eq_mul_div, eq_div_iff hn']
      linear_combination -a2 * hβ
    · rw [div_mul_eq_mul_div, eq_div_iff hn']
      linear_combination (a2 ^ 2 + b2 ^ 2) * hα - (a * a2 + b * b2) * hP + (a2 * py - b2 * px) * hβ

/-- If the product of two linear forms vanishes along a line, one of the two forms is that line. -/
private lemma pair_on_line (a0 b0 c0 a1 b1 c1 a2 b2 c2 : ℝ) (hn : 0 < a2 ^ 2 + b2 ^ 2)
    (h : ∀ x y : ℝ, a2 * x + b2 * y + c2 = 0 → (a0 * x + b0 * y + c0) * (a1 * x + b1 * y + c1) = 0)
    (h0 : (a0, b0) ≠ (0, 0)) (h1 : (a1, b1) ≠ (0, 0)) :
    SameLine (a2, b2, c2) (a0, b0, c0) ∨ SameLine (a2, b2, c2) (a1, b1, c1) := by
  have hn' := hn.ne'
  obtain ⟨px, hpx⟩ : ∃ px : ℝ, px = -c2 * a2 / (a2 ^ 2 + b2 ^ 2) := ⟨_, rfl⟩
  obtain ⟨py, hpy⟩ : ∃ py : ℝ, py = -c2 * b2 / (a2 ^ 2 + b2 ^ 2) := ⟨_, rfl⟩
  have hP : a2 * px + b2 * py + c2 = 0 := by
    have e : a2 * px + b2 * py = -c2 * ((a2 ^ 2 + b2 ^ 2) / (a2 ^ 2 + b2 ^ 2)) := by
      rw [hpx, hpy]; ring
    rw [e, div_self hn']; ring
  have key : ∀ t : ℝ, ((a0 * px + b0 * py + c0) - t * (a0 * b2 - b0 * a2)) *
      ((a1 * px + b1 * py + c1) - t * (a1 * b2 - b1 * a2)) = 0 := by
    intro t
    have := h (px - t * b2) (py + t * a2) (by linear_combination hP)
    linear_combination this
  rcases two_lin _ _ _ _ key with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · exact Or.inl (same_of_on _ _ _ _ _ _ _ _ hn hP hα hβ h0)
  · exact Or.inr (same_of_on _ _ _ _ _ _ _ _ hn hP hα hβ h1)

/-- The coefficient attached to a line drawn at angle `θ`: `1 / (√(a² + b²) sin θ)`, nonzero. -/
private lemma weight_ne {l : ℝ × ℝ × ℝ} (hl : IsLine l) {θ : ℝ} (hθ : 0 < θ ∧ θ < π) :
    (√(l.1 ^ 2 + l.2.1 ^ 2))⁻¹ * (sin θ)⁻¹ ≠ 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hr : 0 < √(l.1 ^ 2 + l.2.1 ^ 2) := Real.sqrt_pos.2 (sq_add_sq_pos hl)
  exact mul_ne_zero (inv_ne_zero hr.ne') (inv_ne_zero hs.ne')

private lemma lineVal_div (l : ℝ × ℝ × ℝ) (θ : ℝ) (P : ℝ × ℝ) :
    lineVal l P / sin θ = (l.1 * P.1 + l.2.1 * P.2 + l.2.2) * ((√(l.1 ^ 2 + l.2.1 ^ 2))⁻¹ * (sin θ)⁻¹) := by
  unfold lineVal; ring

/-- The general locus: `u L₀ L₁ = v L₂ L₃` with `u ≠ 0`, the lines `l 0`, `l 1` not the line `l 2`, lies on a conic. -/
private lemma locus_conic (l0 l1 l2 l3 : ℝ × ℝ × ℝ) (u v : ℝ) (hu : u ≠ 0)
    (h0 : IsLine l0) (h1 : IsLine l1) (h2 : IsLine l2)
    (h02 : ¬ SameLine l2 l0) (h12 : ¬ SameLine l2 l1) :
    IsConic {P : ℝ × ℝ | u * ((l0.1 * P.1 + l0.2.1 * P.2 + l0.2.2) * (l1.1 * P.1 + l1.2.1 * P.2 + l1.2.2)) =
      v * ((l2.1 * P.1 + l2.2.1 * P.2 + l2.2.2) * (l3.1 * P.1 + l3.2.1 * P.2 + l3.2.2))} := by
  obtain ⟨a0, b0, c0⟩ := l0
  obtain ⟨a1, b1, c1⟩ := l1
  obtain ⟨a2, b2, c2⟩ := l2
  obtain ⟨a3, b3, c3⟩ := l3
  dsimp only
  refine ⟨u * (a0 * a1) - v * (a2 * a3), u * (a0 * b1 + a1 * b0) - v * (a2 * b3 + a3 * b2),
    u * (b0 * b1) - v * (b2 * b3), u * (a0 * c1 + a1 * c0) - v * (a2 * c3 + a3 * c2),
    u * (b0 * c1 + b1 * c0) - v * (b2 * c3 + b3 * c2), u * (c0 * c1) - v * (c2 * c3), ?_, ?_⟩
  · intro hz
    simp only [Prod.mk_eq_zero] at hz
    obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hz
    have hfun : ∀ x y : ℝ, a2 * x + b2 * y + c2 = 0 →
        (a0 * x + b0 * y + c0) * (a1 * x + b1 * y + c1) = 0 := by
      intro x y hxy
      have e : u * ((a0 * x + b0 * y + c0) * (a1 * x + b1 * y + c1)) =
          v * ((a2 * x + b2 * y + c2) * (a3 * x + b3 * y + c3)) := by
        linear_combination x ^ 2 * hA + (x * y) * hB + y ^ 2 * hC + x * hD + y * hE + hF
      rw [hxy, zero_mul, mul_zero] at e
      exact (mul_eq_zero.1 e).resolve_left hu
    rcases pair_on_line _ _ _ _ _ _ _ _ _ (sq_add_sq_pos h2) hfun h0 h1 with h | h
    · exact h02 h
    · exact h12 h
  · ext P
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h <;> linear_combination h

theorem c44_true : c44 := by
  intro l hl hd θ hθ k _
  refine ⟨_, locus_conic (l 0) (l 1) (l 2) (l 2)
    (((√((l 0).1 ^ 2 + (l 0).2.1 ^ 2))⁻¹ * (sin (θ 0))⁻¹) *
      ((√((l 1).1 ^ 2 + (l 1).2.1 ^ 2))⁻¹ * (sin (θ 1))⁻¹))
    (k * ((√((l 2).1 ^ 2 + (l 2).2.1 ^ 2))⁻¹ * (sin (θ 2))⁻¹) ^ 2)
    (mul_ne_zero (weight_ne (hl 0) (hθ 0)) (weight_ne (hl 1) (hθ 1)))
    (hl 0) (hl 1) (hl 2) (hd 2 0 (by decide)) (hd 2 1 (by decide)), ?_⟩
  intro P hP
  simp only [Set.mem_setOf_eq, lineVal_div] at hP ⊢
  linear_combination hP

/-- aristaeus-solid-loci-four-line-locus (Pappus VII.36): "If (lines are drawn at given angles) to four (lines
given in position), and the ratio of the rectangle contained by two of them to the rectangle contained by the
other two is given, likewise the point will lie on a conic section given in position." Drawn lines are signed. -/
def c45 : Prop :=
  ∀ l : Fin 4 → ℝ × ℝ × ℝ, (∀ i, IsLine (l i)) → (∀ i j, i ≠ j → ¬ SameLine (l i) (l j)) →
  ∀ θ : Fin 4 → ℝ, (∀ i, 0 < θ i ∧ θ i < π) → ∀ k : ℝ, 0 < k →
    ∃ K, IsConic K ∧
      {P | (lineVal (l 0) P / sin (θ 0)) * (lineVal (l 1) P / sin (θ 1)) =
        k * ((lineVal (l 2) P / sin (θ 2)) * (lineVal (l 3) P / sin (θ 3)))} ⊆ K

theorem c45_true : c45 := by
  intro l hl hd θ hθ k _
  refine ⟨_, locus_conic (l 0) (l 1) (l 2) (l 3)
    (((√((l 0).1 ^ 2 + (l 0).2.1 ^ 2))⁻¹ * (sin (θ 0))⁻¹) *
      ((√((l 1).1 ^ 2 + (l 1).2.1 ^ 2))⁻¹ * (sin (θ 1))⁻¹))
    (k * (((√((l 2).1 ^ 2 + (l 2).2.1 ^ 2))⁻¹ * (sin (θ 2))⁻¹) *
      ((√((l 3).1 ^ 2 + (l 3).2.1 ^ 2))⁻¹ * (sin (θ 3))⁻¹)))
    (mul_ne_zero (weight_ne (hl 0) (hθ 0)) (weight_ne (hl 1) (hθ 1)))
    (hl 0) (hl 1) (hl 2) (hd 2 0 (by decide)) (hd 2 1 (by decide)), ?_⟩
  intro P hP
  simp only [Set.mem_setOf_eq, lineVal_div] at hP ⊢
  linear_combination hP

/-- aristoxenus-on-arithmetic-even-odd (Stobaeus I prooem. 6): "Of numbers, even are those divided into equal
parts, odd those divided into unequal parts and having a middle." For every number `n ≥ 1`. -/
def c46 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Even n ↔ ∃ a, n = a + a) ∧ (Odd n ↔ (¬ ∃ a, n = a + a) ∧ ∃ a, n = a + 1 + a)

theorem c46_true : c46 := by
  intro n _
  refine ⟨Iff.rfl, ?_⟩
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨by rintro ⟨a, ha⟩; omega, k, by ring⟩
  · rintro ⟨_, a, rfl⟩
    exact ⟨a, by ring⟩

end OldestOpen.Listed.r1u09
