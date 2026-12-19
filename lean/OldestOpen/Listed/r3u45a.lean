import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u45, half a: *Jiuzhang suanshu* VII-IX, *Zhoubi suanjing*, Pingala, Caraka

Conventions (beyond the shared rules).
* A right triangle (句股) is three points `A B C` not on a line with `∠ A C B = π / 2`; its legs (句, 股) are
  `CA`, `CB`, its hypotenuse (弦) `AB`.
* The square contained in a right triangle (句中容方) has one vertex at the right angle `C`, the two adjacent
  vertices `P`, `R` on the legs `CA`, `CB`, the fourth `Q` on the hypotenuse; `CPQR` is a parallelogram with
  `CP = CR` (with the right angle at `C` this is a square).
* The circle contained in a right triangle (句中容圓) is a circle of centre `O`, radius `r > 0`, touching each side
  at a point `D`, `E`, `F` of that side (closed segment), the radius to the point of contact being perpendicular
  to the side. (Feet on all three closed sides rule out the excircles.)
* The square town problem (IX.20) is given by its similar-triangle condition: town side `x`, the tree `k` north of
  the north gate, the walker `l` south of the south gate and then `m` west, the line of sight grazing the
  north-west corner: `(x/2) / k = m / (k + x + l)`.
* Fangcheng (VIII.1) is stated for any three columns (equations) with rational entries; 直除 (repeated
  subtraction of the right column until the head vanishes) is the subtraction of the right column multiplied by
  the head of the column worked on.
* Signed numbers (VIII.3) are reals; "same name" means both positive or both negative, and "subtracting from
  nothing" is subtraction from `0`.
* Pingala: a syllable is a `Bool`, `false` = guru (g), `true` = laghu (l); a pattern of `n` syllables is a
  `List Bool` of length `n`, written from the first syllable. The prastara (8.20-22) is read as standard
  (Halayudha): the table for `n + 1` syllables is the table for `n` with g appended to each row, followed by the
  table for `n` with l appended. Row numbers start at 1.
* Caraka: the six tastes are `Fin 6`; a combination (variety) is a nonempty set of tastes. The three humours are
  `Fin 3`, each increased, equal (normal) or decreased.
-/

namespace OldestOpen.Listed.r3u45

open OldestOpen.Euclid EuclideanGeometry Real

namespace Ha

/-- Two-dimensional Parseval for an orthogonal pair `u ⊥ v` (`u ≠ 0`) in the plane. -/
lemma two_dim (u v w : Pt) (huv : inner ℝ u v = 0) (hu : inner ℝ u u ≠ 0) :
    inner ℝ w w * inner ℝ u u * inner ℝ v v =
      inner ℝ w u ^ 2 * inner ℝ v v + inner ℝ w v ^ 2 * inner ℝ u u := by
  have hi : ∀ x y : Pt, inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
    intro x y
    simp [PiLp.inner_apply, Fin.sum_univ_two] <;> ring
  rw [hi] at huv hu
  simp only [hi]
  generalize u 0 = u0 at *
  generalize u 1 = u1 at *
  generalize v 0 = v0 at *
  generalize v 1 = v1 at *
  generalize w 0 = w0 at *
  generalize w 1 = w1 at *
  have e1 : (w0 * w0 + w1 * w1) * (u0 * u0 + u1 * u1) =
      (w0 * u0 + w1 * u1) ^ 2 + (w0 * u1 - w1 * u0) ^ 2 := by ring
  have e2 : (w0 * v0 + w1 * v1) * (u0 * u0 + u1 * u1) =
      (w0 * u0 + w1 * u1) * (u0 * v0 + u1 * v1) + (w0 * u1 - w1 * u0) * (v0 * u1 - v1 * u0) := by ring
  have e3 : (v0 * u1 - v1 * u0) ^ 2 = (u0 * u0 + u1 * u1) * (v0 * v0 + v1 * v1) - (u0 * v0 + u1 * v1) ^ 2 := by
    ring
  rw [huv] at e2 e3
  have e4 : (u0 * u0 + u1 * u1) * ((w0 * v0 + w1 * v1) ^ 2 * (u0 * u0 + u1 * u1) -
      (w0 * u1 - w1 * u0) ^ 2 * (v0 * v0 + v1 * v1)) = 0 := by
    linear_combination ((w0 * v0 + w1 * v1) * (u0 * u0 + u1 * u1) +
      (w0 * u1 - w1 * u0) * (v0 * u1 - v1 * u0)) * e2 + (w0 * u1 - w1 * u0) ^ 2 * e3
  have e5 := sub_eq_zero.1 ((mul_eq_zero.1 e4).resolve_left hu)
  linear_combination (v0 * v0 + v1 * v1) * e1 - e5

lemma ne02 {A B C : Pt} (hT : AffineIndependent ℝ ![A, B, C]) : A ≠ C := by
  simpa using hT.injective.ne (show (0 : Fin 3) ≠ 2 by decide)

lemma ne12 {A B C : Pt} (hT : AffineIndependent ℝ ![A, B, C]) : B ≠ C := by
  simpa using hT.injective.ne (show (1 : Fin 3) ≠ 2 by decide)

lemma orth {A B C : Pt} (h : ∠ A C B = π / 2) : inner ℝ (A - C) (B - C) = 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h
  simpa using h

/-- Pingala's prastara: the table of the patterns of `n` syllables (`false` = g, `true` = l). -/
def prastara : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (prastara n).map (· ++ [false]) ++ (prastara n).map (· ++ [true])

/-- The first `n` binary digits of `k`, lowest first (`true` = 1). -/
def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, k => (k % 2 == 1) :: bits n (k / 2)

/-- Nasta (8.24-25): from the row number `r`, halve; if it halves evenly write l, else add one (and halve) and
write g. -/
def nasta : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, r => if r % 2 = 0 then true :: nasta n (r / 2) else false :: nasta n ((r + 1) / 2)

/-- Uddista (8.26-27): going backwards from the last syllable, starting with 1, double; at g subtract one. -/
def uddista (w : List Bool) : ℕ := w.foldr (fun s v => if s then 2 * v else 2 * v - 1) 1

/-- Sankhya (8.28-31): halve (mark 2), when odd subtract one (mark 0); back up: at 0 double, at a halving
square. -/
def sankhya : ℕ → ℕ
  | 0 => 1
  | n + 1 => if (n + 1) % 2 = 0 then sankhya ((n + 1) / 2) ^ 2 else 2 * sankhya n
decreasing_by all_goals (try simp_wf); all_goals omega

lemma length_prastara (n : ℕ) : (prastara n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prastara, List.length_append, List.length_map, ih, pow_succ]; ring

lemma bits_snoc0 (n : ℕ) : ∀ j, j < 2 ^ n → bits (n + 1) j = bits n j ++ [false] := by
  induction n with
  | zero => intro j hj; rw [pow_zero] at hj; obtain rfl : j = 0 := by omega
            rfl
  | succ n ih =>
    intro j hj
    rw [pow_succ] at hj
    show (j % 2 == 1) :: bits (n + 1) (j / 2) = ((j % 2 == 1) :: bits n (j / 2)) ++ [false]
    rw [ih (j / 2) (by omega)]
    rfl

lemma bits_snoc1 (n : ℕ) : ∀ j, j < 2 ^ n → bits (n + 1) (j + 2 ^ n) = bits n j ++ [true] := by
  induction n with
  | zero => intro j hj; rw [pow_zero] at hj; obtain rfl : j = 0 := by omega
            rfl
  | succ n ih =>
    intro j hj
    rw [pow_succ] at hj ⊢
    show ((j + 2 ^ n * 2) % 2 == 1) :: bits (n + 1) ((j + 2 ^ n * 2) / 2) =
      ((j % 2 == 1) :: bits n (j / 2)) ++ [true]
    rw [show (j + 2 ^ n * 2) % 2 = j % 2 by omega, show (j + 2 ^ n * 2) / 2 = j / 2 + 2 ^ n by omega,
      ih (j / 2) (by omega)]
    rfl

lemma prastara_get (n : ℕ) : ∀ k (h : k < (prastara n).length), (prastara n)[k] = bits n k := by
  induction n with
  | zero =>
    intro k h
    simp only [prastara, List.length_singleton] at h
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    intro k h
    have hk : k < 2 ^ (n + 1) := by rwa [length_prastara] at h
    have hlen := length_prastara n
    simp only [prastara, List.getElem_append, List.getElem_map, List.length_map]
    split_ifs with h1
    · rw [ih, bits_snoc0 n k (by omega)]
    · rw [ih]
      have e : k = (k - (prastara n).length) + 2 ^ n := by omega
      conv_rhs => rw [e]
      rw [bits_snoc1 n _ (by rw [pow_succ] at hk; omega)]

lemma nasta_eq (n : ℕ) : ∀ r, 1 ≤ r → nasta n r = bits n (r - 1) := by
  induction n with
  | zero => intro r _; rfl
  | succ n ih =>
    intro r hr
    show (if r % 2 = 0 then true :: nasta n (r / 2) else false :: nasta n ((r + 1) / 2)) =
      ((r - 1) % 2 == 1) :: bits n ((r - 1) / 2)
    split_ifs with h
    · rw [ih _ (by omega), show r / 2 - 1 = (r - 1) / 2 by omega, show (r - 1) % 2 = 1 by omega]; rfl
    · rw [ih _ (by omega), show (r + 1) / 2 - 1 = (r - 1) / 2 by omega, show (r - 1) % 2 = 0 by omega]; rfl

lemma uddista_bits (n : ℕ) : ∀ k, k < 2 ^ n → uddista (bits n k) = k + 1 := by
  induction n with
  | zero => intro k hk; rw [pow_zero] at hk; obtain rfl : k = 0 := by omega
            rfl
  | succ n ih =>
    intro k hk
    rw [pow_succ] at hk
    show (if (k % 2 == 1) = true then 2 * uddista (bits n (k / 2)) else 2 * uddista (bits n (k / 2)) - 1) = k + 1
    rw [ih (k / 2) (by omega)]
    by_cases h : k % 2 = 1
    · simp [h]; omega
    · simp [h]; omega

lemma sankhya_eq (n : ℕ) : sankhya n = 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [sankhya]
    · rw [sankhya]
      split_ifs with h
      · rw [ih _ (by omega), ← pow_mul]; congr 1; omega
      · rw [ih n (by omega), pow_succ]; ring

lemma mem_prastara (n : ℕ) : ∀ w : List Bool, w ∈ prastara n ↔ w.length = n := by
  induction n with
  | zero => intro w; simp [prastara]
  | succ n ih =>
    intro w
    simp only [prastara, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [hv]
    · intro hw
      have hne : w ≠ [] := by rintro rfl; simp at hw
      have e := List.dropLast_append_getLast hne
      have hL : w.dropLast.length = n := by simp [List.length_dropLast, hw]
      cases hb : w.getLast hne
      · exact Or.inl ⟨w.dropLast, hL, by rw [← hb]; exact e⟩
      · exact Or.inr ⟨w.dropLast, hL, by rw [← hb]; exact e⟩

lemma nodup_prastara (n : ℕ) : (prastara n).Nodup := by
  induction n with
  | zero => simp [prastara]
  | succ n ih =>
    simp only [prastara]
    rw [List.nodup_append]
    refine ⟨ih.map (fun a b h => by simpa using h), ih.map (fun a b h => by simpa using h), ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    have := congrArg List.reverse hxy
    simp at this

/-- A humour's state. -/
inductive St
  | inc
  | eql
  | dec
  deriving DecidableEq, Fintype

/-- How many of the three humours are in state `s`. -/
def cnt (f : Fin 3 → St) (s : St) : ℕ := (Finset.univ.filter (fun i => f i = s)).card

end Ha

/-- jiuzhang-suanshu-rule-shizu (VII, after 8). "Excess and exact, deficit and exact. The rule: take the number of
the excess or of the deficit as dividend; set the contributions, subtract the smaller from the larger, the
remainder is the divisor; dividing gives the number of people. To find the price, multiply the number of people
by the exact contribution." -/
def c01 : Prop :=
  ∀ (n : ℕ) (a b P e : ℚ), 0 < n → 0 < a → 0 < b → 0 < e → a ≠ b → b * n = P →
    (a * n - P = e ∨ P - a * n = e) → (n : ℚ) = e / |a - b| ∧ P = b * n

theorem c01_true : c01 := by
  intro n a b P e hn _ _ he hab hP hx
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have habs : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  refine ⟨?_, hP.symm⟩
  rw [eq_div_iff habs.ne']
  rcases lt_or_gt_of_ne hab with h | h
  · rw [abs_of_neg (by linarith)]
    rcases hx with hx | hx <;> nlinarith
  · rw [abs_of_pos (by linarith)]
    rcases hx with hx | hx <;> nlinarith

/-- jiuzhang-suanshu-rule-fangcheng (VIII.1). "Set up 3 bundles of top grain, 2 of middle, 1 of low, yield 39
dou, on the right; the middle and left columns as the right. With the top grain of the right column multiply
the whole middle column and subtract [the right column] directly. Again multiply the next and also subtract
directly. Then with the middle grain of the middle column that is not exhausted multiply the whole left column
and subtract directly. The low grain of the left column that is not exhausted: the upper is the divisor, the
lower the dividend; the dividend is the yield of the low grain. To find the middle grain, multiply the lower
yield of the middle column by the divisor and remove the yield of the low grain; divide the remainder by the
bundles of middle grain: the yield of the middle grain. To find the top grain, likewise multiply the lower
yield of the right column by the divisor and remove the yields of the low and middle grain; divide the
remainder by the bundles of top grain: the yield of the top grain. Divide each yield by the divisor to get the
dou." Stated for any three columns `(aᵢ, bᵢ, cᵢ; dᵢ)`, right `i = 1`, middle `2`, left `3`, whenever the heads
used as multipliers and the divisor are nonzero. -/
def c02 : Prop :=
  ∀ (a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 x y z B2 C2 D2 B3 C3 D3 F R : ℚ),
    a1 * x + b1 * y + c1 * z = d1 → a2 * x + b2 * y + c2 * z = d2 → a3 * x + b3 * y + c3 * z = d3 →
    B2 = a1 * b2 - a2 * b1 → C2 = a1 * c2 - a2 * c1 → D2 = a1 * d2 - a2 * d1 →
    B3 = a1 * b3 - a3 * b1 → C3 = a1 * c3 - a3 * c1 → D3 = a1 * d3 - a3 * d1 →
    F = B2 * C3 - B3 * C2 → R = B2 * D3 - B3 * D2 →
    a1 ≠ 0 → B2 ≠ 0 → F ≠ 0 →
    z = R / F ∧ y = (F * D2 - C2 * R) / B2 / F ∧
      x = (F * d1 - b1 * ((F * D2 - C2 * R) / B2) - c1 * R) / a1 / F

theorem c02_true : c02 := by
  intro a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 x y z B2 C2 D2 B3 C3 D3 F R h1 h2 h3 hB2 hC2 hD2 hB3 hC3 hD3
    hF hR ha1 hB2z hFz
  have hmid : B2 * y + C2 * z = D2 := by
    rw [hB2, hC2, hD2]; linear_combination a1 * h2 - a2 * h1
  have hleft : B3 * y + C3 * z = D3 := by
    rw [hB3, hC3, hD3]; linear_combination a1 * h3 - a3 * h1
  have hz : F * z = R := by
    rw [hF, hR]; linear_combination B2 * hleft - B3 * hmid
  have hy : (F * D2 - C2 * R) / B2 = F * y := by
    rw [div_eq_iff hB2z]; linear_combination -F * hmid + C2 * hz
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff hFz]; linear_combination hz
  · rw [hy, mul_div_cancel_left₀ _ hFz]
  · rw [hy, div_div, eq_div_iff (mul_ne_zero ha1 hFz)]
    linear_combination F * h1 - c1 * hz

/-- jiuzhang-suanshu-rule-sunyi (VIII.2). "The rule: as fangcheng. 'Reducing' it says add; 'increasing' it says
subtract. Reducing the yield by 1 dou: the yield exceeds 10 dou; increasing the yield by 1 dou: the yield falls
short of 10 dou." -/
def c03 : Prop :=
  ∀ v d c : ℝ, 0 < v → 0 < d → 0 < c →
    (v - d = c → v = c + d ∧ c < v) ∧ (v + d = c → v = c - d ∧ v < c)

theorem c03_true : c03 := by
  intro v d c _ hd _
  constructor <;> intro h <;> constructor <;> linarith

/-- jiuzhang-suanshu-rule-zhengfu (VIII.3). "The rule of positive and negative: same names subtract, different
names add; positive with nothing [to subtract from] make it negative, negative with nothing make it positive.
Different names subtract, same names add; positive with nothing make it positive, negative with nothing make it
negative." (The first sentence is subtraction, the second addition.) The words give the magnitude of each
result (its absolute value) and the name only where a number stands against nothing. -/
def c04 : Prop :=
  ∀ a b p : ℚ, 0 < p →
    (((0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) → |a - b| = abs (|a| - |b|)) ∧
    (((0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) → |a - b| = |a| + |b|) ∧
    (0 - p = -p) ∧ (0 - (-p) = p) ∧
    (((0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) → |a + b| = abs (|a| - |b|)) ∧
    (((0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) → |a + b| = |a| + |b|) ∧
    (0 + p = p) ∧ (0 + (-p) = -p)

theorem c04_true : c04 := by
  intro a b p _
  refine ⟨?_, ?_, by ring, by ring, ?_, ?_, by ring, by ring⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [abs_of_pos h1, abs_of_pos h2]
    · rw [abs_of_neg h1, abs_of_neg h2, show -a - -b = -(a - b) by ring, abs_neg]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [abs_of_pos h1, abs_of_neg h2, abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg h1, abs_of_pos h2, abs_of_neg (by linarith)]; ring
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [abs_of_pos h1, abs_of_neg h2, show a - -b = a + b by ring]
    · rw [abs_of_neg h1, abs_of_pos h2, show -a - b = -(a + b) by ring, abs_neg]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos (by linarith)]
    · rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg (by linarith)]; ring

/-- jiuzhang-suanshu-gougu-theorem (IX, after 3). "Gou and gu: the rule: gou and gu each multiplied by itself,
added, and the square root extracted: the xian. Again, gu multiplied by itself subtracted from xian multiplied
by itself, the root of the remainder extracted: the gou. Again, gou multiplied by itself subtracted from xian
multiplied by itself, the root of the remainder extracted: the gu." -/
def c06 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 →
    dist A B = √(dist C A ^ 2 + dist C B ^ 2) ∧ dist C A = √(dist A B ^ 2 - dist C B ^ 2) ∧
      dist C B = √(dist A B ^ 2 - dist C A ^ 2)

theorem c06_true : c06 := by
  intro A B C _ hang
  have h := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C B).2 hang
  rw [dist_comm A C, dist_comm B C] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [show dist C A ^ 2 + dist C B ^ 2 = dist A B ^ 2 by nlinarith, Real.sqrt_sq dist_nonneg]
  · rw [show dist A B ^ 2 - dist C B ^ 2 = dist C A ^ 2 by nlinarith, Real.sqrt_sq dist_nonneg]
  · rw [show dist A B ^ 2 - dist C A ^ 2 = dist C B ^ 2 by nlinarith, Real.sqrt_sq dist_nonneg]

/-- jiuzhang-suanshu-rule-jia (IX.6, the reed in the pond). "The rule: half the side of the pond multiplied by
itself; subtract from it the 1 chi out of the water multiplied by itself; divide the remainder by twice the part
out of the water: this gives the depth of the water. Add the part out of the water: the length of the reed."
For a square pond of side `s`, a reed rising `d` above the water at the centre that, drawn to the middle of a
side, just reaches the bank: water depth `w`, reed `L = w + d`, `(s/2)² + w² = L²`. -/
def c07 : Prop :=
  ∀ s d w L : ℝ, 0 < s → 0 < d → 0 < w → 0 < L → L = w + d → (s / 2) ^ 2 + w ^ 2 = L ^ 2 →
    w = ((s / 2) ^ 2 - d ^ 2) / (2 * d) ∧ L = w + d

theorem c07_true : c07 := by
  intro s d w L _ hd _ _ hL h
  subst hL
  refine ⟨?_, rfl⟩
  rw [eq_div_iff (by positivity)]
  linear_combination -h

/-- jiuzhang-suanshu-rule-rongfang (IX.15). "The rule: add gou and gu as the divisor; gou times gu as the
dividend; dividing gives the side of the square." The square contained in a right triangle at the right
angle has side `CA·CB / (CA + CB)`. -/
def c08 : Prop :=
  ∀ A B C P Q R : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 →
    Wbtw ℝ C P A → Wbtw ℝ C R B → Wbtw ℝ A Q B → Q - C = (P - C) + (R - C) → dist C P = dist C R → P ≠ C →
    dist C P = dist C A * dist C B / (dist C A + dist C B)

theorem c08_true : c08 := by
  intro A B C P Q R hT hang hP hR hQ hsq heq _
  have hu : A - C ≠ 0 := sub_ne_zero.2 (Ha.ne02 hT)
  have hv : B - C ≠ 0 := sub_ne_zero.2 (Ha.ne12 hT)
  have horth := Ha.orth hang
  obtain ⟨s, ⟨hs0, _⟩, rfl⟩ := hP
  obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := hR
  obtain ⟨q, -, rfl⟩ := hQ
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hsq heq ⊢
  have key : (1 - q - s) • (A - C) + (q - t) • (B - C) = 0 := by
    rw [← sub_eq_zero] at hsq
    rw [← hsq]; module
  have k1 := congrArg (fun z => inner ℝ z (A - C)) key
  have k2 := congrArg (fun z => inner ℝ z (B - C)) key
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_comm (A - C) (B - C),
    horth] at k1 k2
  have huu : inner ℝ (A - C) (A - C) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hu)
  have hvv : inner ℝ (B - C) (B - C) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hv)
  have hs : s = 1 - q := by
    have : (1 - q - s) * inner ℝ (A - C) (A - C) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right huu; linarith
  have ht : t = q := by
    have : (q - t) * inner ℝ (B - C) (B - C) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right hvv; linarith
  have hd : ∀ (x : ℝ) (y : Pt), dist C (x • y + C) = |x| * ‖y‖ := by
    intro x y
    rw [dist_eq_norm, show C - (x • y + C) = -(x • y) by abel, norm_neg, norm_smul, Real.norm_eq_abs]
  rw [hd, hd] at heq
  rw [hd, dist_comm C A, dist_comm C B, dist_eq_norm, dist_eq_norm, abs_of_nonneg hs0]
  rw [abs_of_nonneg hs0, abs_of_nonneg ht0] at heq
  have ha := norm_pos_iff.2 hu
  have hb := norm_pos_iff.2 hv
  rw [eq_div_iff (by positivity)]
  have h' : s * ‖A - C‖ = (1 - s) * ‖B - C‖ := by rw [heq, ht]; congr 1; linarith
  linear_combination ‖A - C‖ * h'

/-- jiuzhang-suanshu-rule-rongyuan (IX.16). "The rule: 8 bu as gou, 15 bu as gu, find the xian; add the three
as the divisor; gou times gu, doubled, as the dividend; dividing gives the diameter." The circle contained in a
right triangle has diameter `2·CA·CB / (CA + CB + AB)`. -/
def c09 : Prop :=
  ∀ (A B C O D E F : Pt) (r : ℝ), AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 → 0 < r →
    Wbtw ℝ B D A → Wbtw ℝ C E A → Wbtw ℝ C F B →
    inner ℝ (O - D) (B - A) = 0 → inner ℝ (O - E) (A - C) = 0 → inner ℝ (O - F) (B - C) = 0 →
    dist O D = r → dist O E = r → dist O F = r →
    2 * r = 2 * (dist C A * dist C B) / (dist C A + dist C B + dist A B)

theorem c09_true : c09 := by
  intro A B C O D E F r hT hang hr hD hE hF hDp hEp hFp hOD hOE hOF
  have hu : A - C ≠ 0 := sub_ne_zero.2 (Ha.ne02 hT)
  have hv : B - C ≠ 0 := sub_ne_zero.2 (Ha.ne12 hT)
  have horth := Ha.orth hang
  have huu : inner ℝ (A - C) (A - C) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.2 hu)
  have hL := Ha.two_dim (A - C) (B - C) (O - C) horth huu
  obtain ⟨d, ⟨hd0, hd1⟩, rfl⟩ := hD
  obtain ⟨e, ⟨he0, he1⟩, rfl⟩ := hE
  obtain ⟨f, ⟨hf0, hf1⟩, rfl⟩ := hF
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hDp hEp hFp hOD hOE hOF
  rw [dist_eq_norm] at hOD hOE hOF
  rw [show O - (d • (A - B) + B) = (O - C) - (B - C) - d • ((A - C) - (B - C)) by module] at hOD hDp
  rw [show O - (e • (A - C) + C) = (O - C) - e • (A - C) by abel] at hOE hEp
  rw [show O - (f • (B - C) + C) = (O - C) - f • (B - C) by abel] at hOF hFp
  rw [show B - A = (B - C) - (A - C) by abel] at hDp
  rw [dist_comm C A, dist_comm C B, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show A - B = (A - C) - (B - C) by abel]
  have ha := norm_pos_iff.2 hu
  have hb := norm_pos_iff.2 hv
  have hc0 := norm_nonneg ((A - C) - (B - C))
  have R1 : r ^ 2 = inner ℝ ((O - C) - e • (A - C)) ((O - C) - e • (A - C)) := by
    rw [← hOE, real_inner_self_eq_norm_sq]
  have R2 : r ^ 2 = inner ℝ ((O - C) - f • (B - C)) ((O - C) - f • (B - C)) := by
    rw [← hOF, real_inner_self_eq_norm_sq]
  have R3 : r ^ 2 = inner ℝ ((O - C) - (B - C) - d • ((A - C) - (B - C)))
      ((O - C) - (B - C) - d • ((A - C) - (B - C))) := by
    rw [← hOD, real_inner_self_eq_norm_sq]
  have ha2 : ‖A - C‖ ^ 2 = inner ℝ (A - C) (A - C) := (real_inner_self_eq_norm_sq _).symm
  have hb2 : ‖B - C‖ ^ 2 = inner ℝ (B - C) (B - C) := (real_inner_self_eq_norm_sq _).symm
  have hc2 : ‖(A - C) - (B - C)‖ ^ 2 = inner ℝ ((A - C) - (B - C)) ((A - C) - (B - C)) :=
    (real_inner_self_eq_norm_sq _).symm
  clear hOD hOE hOF
  generalize A - C = u at *
  generalize B - C = v at *
  generalize O - C = w at *
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm w u, real_inner_comm w v, real_inner_comm u v, horth] at R1 R2 R3 hc2 hEp hFp hDp hL
  generalize ‖u‖ = a at *
  generalize ‖v‖ = b at *
  generalize ‖u - v‖ = c at *
  generalize inner ℝ u u = uu at *
  generalize inner ℝ v v = vv at *
  generalize inner ℝ w w = ww at *
  generalize inner ℝ w u = wu at *
  generalize inner ℝ w v = wv at *
  subst ha2 hb2
  have hwu : wu = e * a ^ 2 := by linear_combination hEp
  have hwv : wv = f * b ^ 2 := by linear_combination hFp
  subst hwu hwv
  have hc : c ^ 2 = a ^ 2 + b ^ 2 := by linear_combination hc2
  have hW : ww = e ^ 2 * a ^ 2 + f ^ 2 * b ^ 2 := by
    have : (ww - (e ^ 2 * a ^ 2 + f ^ 2 * b ^ 2)) * (a ^ 2 * b ^ 2) = 0 := by linear_combination hL
    have := (mul_eq_zero.1 this).resolve_right (by positivity)
    linarith
  have hrf : r ^ 2 = f ^ 2 * b ^ 2 := by linear_combination R1 + hW
  have hre : r ^ 2 = e ^ 2 * a ^ 2 := by linear_combination R2 + hW
  have hEF : e ^ 2 * a ^ 2 = f ^ 2 * b ^ 2 := by linear_combination hrf - hre
  have h1 : d * c ^ 2 = b ^ 2 + e * a ^ 2 - f * b ^ 2 := by linear_combination hDp + d * hc
  have h3 : r ^ 2 = ww + b ^ 2 - 2 * f * b ^ 2 - d ^ 2 * c ^ 2 := by
    linear_combination R3 + 2 * d * h1 - d ^ 2 * hc
  have g1 : (1 - f) ^ 2 * b ^ 2 = d ^ 2 * c ^ 2 := by linear_combination -h3 - hW + hre
  have g2 : (1 - e) ^ 2 * a ^ 2 = (1 - d) ^ 2 * c ^ 2 := by linear_combination -hc + 2 * h1 + g1 + hEF
  have k1 : (1 - f) * b = d * c :=
    (sq_eq_sq₀ (mul_nonneg (by linarith) hb.le) (mul_nonneg hd0 hc0)).1 (by linear_combination g1)
  have k2 : (1 - e) * a = (1 - d) * c :=
    (sq_eq_sq₀ (mul_nonneg (by linarith) ha.le) (mul_nonneg (by linarith) hc0)).1 (by linear_combination g2)
  have re : r = e * a := (sq_eq_sq₀ hr.le (mul_nonneg he0 ha.le)).1 (by linear_combination hre)
  have rf : r = f * b := (sq_eq_sq₀ hr.le (mul_nonneg hf0 hb.le)).1 (by linear_combination hrf)
  have hsum : 2 * r = a + b - c := by linear_combination re + rf - k1 - k2
  rw [eq_div_iff (by linarith)]
  linear_combination (a + b + c) * hsum - hc

/-- jiuzhang-suanshu-rule-congfa (IX.20). "The rule: multiply the paces out of the north gate by the paces walked
west, double it as the dividend; add the paces out of the south gate as the following divisor; extract the root:
the side of the town." (The following divisor is the sum of the north and south paces.) -/
def c10 : Prop :=
  ∀ k l m x : ℝ, 0 < k → 0 < l → 0 < m → 0 < x → (x / 2) / k = m / (k + x + l) →
    x ^ 2 + (k + l) * x = 2 * k * m

theorem c10_true : c10 := by
  intro k l m x hk hl hm hx h
  rw [div_div, div_eq_div_iff (by positivity) (by positivity)] at h
  linear_combination h

/-- zhoubi-suanjing-i-02. "Therefore bend the carpenter's square: let the gou (breadth) be 3, the gu (length) 4,
then the diagonal from corner to corner is 5. ... The two squares together make 25: this is called the
accumulated squares." -/
def c11 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 → dist C A = 3 → dist C B = 4 →
    dist A B = 5 ∧ dist C A ^ 2 + dist C B ^ 2 = 25

theorem c11_true : c11 := by
  intro A B C _ hang h3 h4
  have h := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C B).2 hang
  rw [dist_comm A C, dist_comm B C, h3, h4] at h
  refine ⟨?_, by rw [h3, h4]; norm_num⟩
  have h0 : 0 ≤ dist A B := dist_nonneg
  have : (dist A B - 5) * (dist A B + 5) = 0 := by linear_combination h
  have := (mul_eq_zero.1 this).resolve_right (by linarith)
  linarith

/-- zhoubi-suanjing-i-27. "To know the diameter of the next heng, double [the interval] and add it to the
diameter of the inner heng; double that and add it to the inner heng's diameter [for the third]; the following
heng likewise." `r k` is the radius of the `(k+1)`-th of the seven concentric heng, `d` the interval between
consecutive heng. -/
def c13 : Prop :=
  ∀ (d : ℝ) (r : ℕ → ℝ), 0 < r 0 → 0 < d → (∀ k, r (k + 1) = r k + d) →
    2 * r 1 = 2 * r 0 + 2 * d ∧ 2 * r 2 = 2 * r 0 + 2 * (2 * d) ∧
      ∀ k ≤ 6, 2 * r k = 2 * r 0 + k * (2 * d)

theorem c13_true : c13 := by
  intro d r _ _ hr
  have key : ∀ k : ℕ, r k = r 0 + k * d := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [hr, ih]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [key 1]; push_cast; ring
  · rw [key 2]; push_cast; ring
  · intro k _; rw [key k]; ring

/-- pingala-chandahsastra-8-20-22. "For two [one syllable]: g, l. And combined. Separately the l's combined."
The prastara so built lists every pattern of `n` syllables, each exactly once. -/
def c15 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (Ha.prastara n).Nodup ∧ ∀ w : List Bool, w ∈ Ha.prastara n ↔ w.length = n

theorem c15_true : c15 := fun n _ => ⟨Ha.nodup_prastara n, Ha.mem_prastara n⟩

/-- pingala-chandahsastra-8-23. "The trikas are the Vasus [eight]." -/
def c16 : Prop := (Ha.prastara 3).length = 8

theorem c16_true : c16 := by rw [c16, Ha.length_prastara]; norm_num

/-- pingala-chandahsastra-8-24-25 (nasta). "l at a half; with one added, g." From the row number, the pattern
in that row of the prastara. -/
def c17 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k (hk : k < (Ha.prastara n).length), Ha.nasta n (k + 1) = (Ha.prastara n)[k]

theorem c17_true : c17 := by
  intro n _ k hk
  rw [Ha.prastara_get, Ha.nasta_eq n (k + 1) (by omega)]
  rfl

/-- pingala-chandahsastra-8-26-27 (uddista). "In reverse order, double, [starting with] one at l; then at g one
should subtract one." From a pattern, its row number in the prastara. -/
def c18 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k (hk : k < (Ha.prastara n).length), Ha.uddista ((Ha.prastara n)[k]) = k + 1

theorem c18_true : c18 := by
  intro n _ k hk
  have hk' := hk
  rw [Ha.length_prastara] at hk'
  rw [Ha.prastara_get, Ha.uddista_bits n k hk']

/-- pingala-chandahsastra-8-28-31 (sankhya). "Two at a half; at one, zero; twice at zero; at a half, multiplied
by itself." This computes the number of patterns of `n` syllables. -/
def c19 : Prop := ∀ n : ℕ, 1 ≤ n → Ha.sankhya n = (Ha.prastara n).length

theorem c19_true : c19 := by
  intro n _; rw [Ha.sankhya_eq, Ha.length_prastara]

/-- pingala-chandahsastra-8-32. "Twice, less two, [is the number] of those ending with it": the patterns of
1, 2, ..., `n` syllables together number twice those of `n` syllables less two. -/
def c20 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (Ha.prastara k).length = 2 * (Ha.prastara n).length - 2

theorem c20_true : c20 := by
  intro n hn
  simp only [Ha.length_prastara]
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

/-- `caraka-samhita-combinations-of-tastes-and-humours-26-14`: The nonempty sets of six tastes number 63. -/
def c21 : Prop := (Finset.univ.filter (fun s : Finset (Fin 6) => s.Nonempty)).card = 63

theorem c21_true : c21 := by
  have : Finset.univ.filter (fun s : Finset (Fin 6) => s.Nonempty) = Finset.univ.erase ∅ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      ← Finset.ne_empty_iff_nonempty]
  rw [c21, this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]
  rfl

/-- `caraka-samhita-combinations-of-tastes-and-humours-26-21`: The 5-element sets of six tastes number 6, and each is all the tastes with one left out. -/
def c22 : Prop :=
  ((Finset.univ : Finset (Fin 6)).powersetCard 5).card = 6 ∧
    ∀ s ∈ (Finset.univ : Finset (Fin 6)).powersetCard 5, ∃ t, s = Finset.univ.erase t

theorem c22_true : c22 := by
  refine ⟨by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; rfl, ?_⟩
  intro s hs
  rw [Finset.mem_powersetCard] at hs
  obtain ⟨t, ht⟩ : ∃ t, t ∉ s := by
    by_contra h
    push_neg at h
    have : s = Finset.univ := Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ, Fintype.card_fin] at hs
    exact absurd hs.2 (by decide)
  refine ⟨t, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; rintro rfl; exact ht hx
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hs.2]

/-- `caraka-samhita-combinations-of-tastes-and-humours-17-44`: A state of the three humours (each increased, normal or decreased) has some increased and some decreased exactly when it is one increased, one normal, one decreased; or two increased and one decreased; or one increased and two decreased. -/
def c23 : Prop :=
  ∀ f : Fin 3 → Ha.St, ((∃ i, f i = .inc) ∧ (∃ i, f i = .dec)) ↔
    ((Ha.cnt f .inc = 1 ∧ Ha.cnt f .eql = 1 ∧ Ha.cnt f .dec = 1) ∨ (Ha.cnt f .inc = 2 ∧ Ha.cnt f .dec = 1) ∨
      (Ha.cnt f .inc = 1 ∧ Ha.cnt f .dec = 2))

theorem c23_true : c23 := by
  intro f
  have hf : f = ![f 0, f 1, f 2] := by ext i; fin_cases i <;> rfl
  rw [hf]
  generalize f 0 = a
  generalize f 1 = b
  generalize f 2 = c
  revert a b c
  decide

end OldestOpen.Listed.r3u45
