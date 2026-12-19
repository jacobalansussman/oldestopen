import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Unit r3u39, half a

Conventions (beyond the shared rules):
- Plane figures live in `Pt` (`OldestOpen.Euclid.Basic`); area is Lebesgue measure of the convex hull of the
  vertices. A square `X X' Y' Y` (vertices in order) and a rectangle `P Q R S` are given by equal sides and right
  angles, as in `BookI.Prop47to48Aux.area_square_on` / `area_rectangle`.
- "Oblong number" (προμήκης / ἑτερομήκης, Theaetetus 147e-148a, as the commentary uses it): a positive whole number
  that is not a square but is a product of two unequal factors (`Ha.Oblong`).
- Nicomachus' "even-times-even" (I.8.4): a number that halves, and whose halves halve again, until the halving
  reaches the unit (`Ha.ETE`: `2 ≤ n` and whenever `2^k < n` divides `n`, so does `2^(k+1)`).
- A length `x` whose square (cube) is `n` foot-squares (foot-cubes) is commensurable in length with the foot iff
  `x` is rational in feet; areas/volumes `n` are always commensurable with the unit.
-/

namespace OldestOpen.Listed.r3u39

open EuclideanGeometry OldestOpen.Euclid

namespace Ha

/-- A point of the plane from its coordinates. -/
def P (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

@[simp] theorem P0 (x y : ℝ) : P x y 0 = x := rfl
@[simp] theorem P1 (x y : ℝ) : P x y 1 = y := rfl

theorem dsq (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 :=
  BookI.Prop47to48Aux.dist_sq_coord x y

theorem rt (a b c : Pt) :
    ∠ a b c = Real.pi / 2 ↔ (a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1) = 0 :=
  BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord a b c

theorem dist_of_sq {a b : Pt} {c : ℝ} (hc : 0 ≤ c) (h : dist a b ^ 2 = c ^ 2) : dist a b = c :=
  (pow_left_inj₀ dist_nonneg hc two_ne_zero).1 h

/-- A square `X X' Y' Y`, vertices in order, with positive side. -/
def IsSq (X X' Y' Y : Pt) : Prop :=
  X ≠ Y ∧ dist X X' = dist X' Y' ∧ dist X' Y' = dist Y' Y ∧ dist Y' Y = dist Y X ∧
    ∠ Y X X' = Real.pi / 2 ∧ ∠ X X' Y' = Real.pi / 2 ∧ ∠ X' Y' Y = Real.pi / 2 ∧ ∠ Y' Y X = Real.pi / 2

/-- A rectangle `P Q R S`, vertices in order, with positive sides. -/
def IsRect (P Q R S : Pt) : Prop :=
  0 < dist P Q ∧ 0 < dist P S ∧ dist P Q = dist R S ∧ ∠ S P Q = Real.pi / 2 ∧ ∠ P Q R = Real.pi / 2 ∧
    ∠ Q R S = Real.pi / 2 ∧ ∠ R S P = Real.pi / 2

theorem area_sq {X X' Y' Y : Pt} (h : IsSq X X' Y' Y) :
    area (convexHull ℝ {X, X', Y', Y}) = dist X Y ^ 2 :=
  BookI.Prop47to48Aux.area_square_on h.2

theorem area_rect {P Q R S : Pt} (h : IsRect P Q R S) :
    area (convexHull ℝ {P, Q, R, S}) = dist P Q * dist P S :=
  BookI.Prop47to48Aux.area_rectangle h.2.2.1 h.2.2.2.1 h.2.2.2.2.1

/-- Oblong number: not a square, a product of two unequal numbers. -/
def Oblong (n : ℕ) : Prop := ¬ IsSquare n ∧ ∃ a b : ℕ, a ≠ b ∧ n = a * b

theorem not_sq (m : ℕ) (hm : m ≤ 24) (h : m ∉ ({0, 1, 4, 9, 16} : Finset ℕ)) : ¬ IsSquare m := by
  rintro ⟨r, rfl⟩
  have : r ≤ 4 := by nlinarith
  interval_cases r <;> simp_all

noncomputable instance : DecidablePred Oblong := Classical.decPred _

theorem nsq_between {n m : ℕ} (h1 : n ^ 2 < m) (h2 : m < (n + 1) ^ 2) : ¬ IsSquare m := by
  rintro ⟨r, rfl⟩
  rcases le_or_gt r n with h | h
  · nlinarith [Nat.mul_le_mul h h]
  · have h' : n + 1 ≤ r := h
    nlinarith [Nat.mul_le_mul h' h']

theorem oblong_between {n m : ℕ} (h1 : n ^ 2 < m) (h2 : m < (n + 1) ^ 2) : Oblong m := by
  refine ⟨nsq_between h1 h2, 1, m, ?_, (one_mul m).symm⟩
  rintro rfl
  have : n = 0 := by nlinarith
  subst this
  norm_num at h2

/-- The number of oblong numbers strictly between `n²` and `(n+1)²`. -/
noncomputable def cnt (n : ℕ) : ℕ := ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Oblong).card

theorem cnt_eq (n : ℕ) : cnt n = 2 * n := by
  unfold cnt
  rw [Finset.filter_true_of_mem (fun m hm => oblong_between (Finset.mem_Ioo.1 hm).1 (Finset.mem_Ioo.1 hm).2),
    Nat.card_Ioo]
  have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  rw [this]
  generalize n ^ 2 = s
  omega

/-- Nicomachus' even-times-even number: it halves, its halves halve, ... down to the unit. -/
def ETE (n : ℕ) : Prop := 2 ≤ n ∧ ∀ k : ℕ, 2 ^ k < n → 2 ^ k ∣ n → 2 ^ (k + 1) ∣ n

theorem ete_iff (n : ℕ) : ETE n ↔ ∃ k, 1 ≤ k ∧ n = 2 ^ k := by
  constructor
  · rintro ⟨h2, h⟩
    have key : ∀ k, 2 ^ k ≤ n → 2 ^ k ∣ n := by
      intro k
      induction k with
      | zero => intro _; exact one_dvd _
      | succ k ih =>
        intro hk
        have hlt : 2 ^ k < n := lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)) hk
        exact h k hlt (ih hlt.le)
    set k := Nat.log 2 n with hk
    have hle : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    obtain ⟨c, hc⟩ := key k hle
    have hpos : 0 < 2 ^ k := by positivity
    have hc2 : c < 2 := by
      by_contra hc2
      push Not at hc2
      have : 2 ^ k * 2 ≤ 2 ^ k * c := Nat.mul_le_mul_left _ hc2
      rw [pow_succ] at hlt
      omega
    have hc1 : c = 1 := by
      rcases Nat.lt_or_ge c 1 with h0 | h0
      · have : c = 0 := by omega
        subst this; omega
      · omega
    subst hc1
    refine ⟨k, ?_, by simpa using hc⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hc; simp at hc; omega
    · exact h0
  · rintro ⟨m, hm, rfl⟩
    refine ⟨?_, fun k hk _ => ?_⟩
    · calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    · have : k < m := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hk
      exact pow_dvd_pow 2 this

theorem not_cube {m : ℕ} (h1 : 1 < m) (h2 : m < 8) : ¬ ∃ k : ℕ, m = k ^ 3 := by
  rintro ⟨k, hk⟩
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k <;> simp at hk <;> omega
  · have := Nat.pow_le_pow_left h 3
    rw [← hk] at this
    norm_num at this
    omega

theorem irr_cube (n : ℕ) (hn : ¬ ∃ k : ℕ, n = k ^ 3) (x : ℝ) (hx : 0 < x) (h : x ^ 3 = n) :
    Irrational x := by
  refine irrational_nrt_of_notint_nrt 3 n (by rw [h]; norm_cast) ?_ (by norm_num)
  rintro ⟨y, rfl⟩
  have hy : (0 : ℤ) < y := by exact_mod_cast hx
  have hz : y ^ 3 = (n : ℤ) := by exact_mod_cast h
  apply hn
  refine ⟨y.toNat, ?_⟩
  have : ((n : ℕ) : ℤ) = ((y.toNat ^ 3 : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg hy.le]
    exact hz.symm
  exact_mod_cast this

end Ha

/-! ## Records -/

/-- **qianzaodu-nine-palaces-q03** (Qianzaodu). "Yang takes 7 and yin 8 as the tuan; one yin and one yang together make
fifteen ... yang changes 7 into 9, yin changes 8 into 6, and these also together make fifteen ... therefore Taiyi takes
these numbers to move through the nine palaces, the four cardinal and four corner ones all making fifteen."
The text gives no arrangement; stated as: 7 + 8 = 15, 9 + 6 = 15, and the numbers 1-9 can be placed in the nine
palaces (a 3×3 grid) so that every line of three (the four through the centre and the four sides) sums to 15. -/
def c03 : Prop :=
  7 + 8 = 15 ∧ 9 + 6 = 15 ∧
    ∃ f : Fin 3 → Fin 3 → ℕ, (∀ k : Fin 9, ∃ i j, f i j = k.val + 1) ∧
      (∀ i, f i 0 + f i 1 + f i 2 = 15) ∧ (∀ j, f 0 j + f 1 j + f 2 j = 15) ∧
      f 0 0 + f 1 1 + f 2 2 = 15 ∧ f 0 2 + f 1 1 + f 2 0 = 15

theorem c03_true : c03 :=
  ⟨rfl, rfl, ![![4, 9, 2], ![3, 5, 7], ![8, 1, 6]], by decide, by decide, by decide, by decide, by decide⟩

/-- **anonymous-commentary-on-plato-theaetetus-c25-theodorus** (Anon. in Tht. col. 25-26 on 147d). "Theodorus, setting
out a square of one foot, showed that the three-foot and five-foot squares are not commensurable in length with the
one-foot, and so taking each one by one up to the seventeen-foot." The sides of the 3- and 5-foot squares are irrational
in feet, and so is the side of every non-square n-foot square, 3 ≤ n ≤ 17. -/
def c04 : Prop :=
  Irrational (Real.sqrt 3) ∧ Irrational (Real.sqrt 5) ∧
    ∀ n : ℕ, 3 ≤ n → n ≤ 17 → ¬ IsSquare n → Irrational (Real.sqrt n)

theorem c04_true : c04 := by
  refine ⟨?_, ?_, fun n _ _ h => irrational_sqrt_natCast_iff.2 h⟩
  · simpa using (irrational_sqrt_natCast_iff (n := 3)).2 (Ha.not_sq 3 (by norm_num) (by decide))
  · simpa using (irrational_sqrt_natCast_iff (n := 5)).2 (Ha.not_sq 5 (by norm_num) (by decide))

/-- **anonymous-commentary-on-plato-theaetetus-c26-numbers-commensurable** (col. 26-27). "Every number is commensurable
with every number, for all have the unit as a common measure, the least." -/
def c05 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → (1 ∣ m ∧ 1 ∣ n) ∧ ∀ d : ℕ, 0 < d → d ∣ m → d ∣ n → 1 ≤ d

theorem c05_true : c05 := fun _ _ _ _ => ⟨⟨one_dvd _, one_dvd _⟩, fun _ hd _ _ => hd⟩

/-- **anonymous-commentary-on-plato-theaetetus-c26-powers-lengths** (col. 26). "The squares having an oblong number of
feet, such as the three-foot, five-foot, six-foot, they called powers, being commensurable with the foot-square in area
but not in side; those with a square number (four, nine, sixteen) lengths." The side of an oblong-number square is
irrational in feet while its area is rational; the side of a square-number square is a whole number of feet. -/
def c06 : Prop :=
  ∀ n : ℕ, 0 < n →
    (Ha.Oblong n → Irrational (Real.sqrt n) ∧ ¬ Irrational ((n : ℝ) / 1)) ∧
      (IsSquare n → ∃ k : ℕ, Real.sqrt n = k)

theorem c06_true : c06 := by
  intro n _
  refine ⟨fun h => ⟨irrational_sqrt_natCast_iff.2 h.1, by simpa using Nat.not_irrational n⟩, ?_⟩
  rintro ⟨r, rfl⟩
  exact ⟨r, by push_cast; exact Real.sqrt_mul_self (Nat.cast_nonneg r)⟩

/-- **anonymous-commentary-on-plato-theaetetus-c27-side-area** (col. 27-28). "He who knows the side of a square knows
also the square on it, but he who knows one of the sides of a parallelogram does not know the other, unless he also
knows its area; for then he considers which line applied to the given one produces this area." Parallelogram read as a
right-angled one (the text's AH, built from squares): squares with equal sides have equal areas; two rectangles with
one equal side and equal areas have the other side equal; but one side alone does not fix the other. -/
def c07 : Prop :=
  (∀ X X' Y' Y Z Z' W' W : Pt, Ha.IsSq X X' Y' Y → Ha.IsSq Z Z' W' W → dist X Y = dist Z W →
      area (convexHull ℝ {X, X', Y', Y}) = area (convexHull ℝ {Z, Z', W', W})) ∧
    (∀ P Q R S P' Q' R' S' : Pt, Ha.IsRect P Q R S → Ha.IsRect P' Q' R' S' → dist P Q = dist P' Q' →
      area (convexHull ℝ {P, Q, R, S}) = area (convexHull ℝ {P', Q', R', S'}) → dist P S = dist P' S') ∧
    (∃ P Q R S P' Q' R' S' : Pt, Ha.IsRect P Q R S ∧ Ha.IsRect P' Q' R' S' ∧ dist P Q = dist P' Q' ∧
      dist P S ≠ dist P' S')

theorem c07_true : c07 := by
  refine ⟨fun X X' Y' Y Z Z' W' W h1 h2 he => by rw [Ha.area_sq h1, Ha.area_sq h2, he], ?_, ?_⟩
  · intro P Q R S P' Q' R' S' h1 h2 he ha
    rw [Ha.area_rect h1, Ha.area_rect h2, he] at ha
    exact mul_left_cancel₀ (h2.1.ne') ha
  · have rect : ∀ b : ℝ, 0 < b → Ha.IsRect (Ha.P 0 0) (Ha.P 1 0) (Ha.P 1 b) (Ha.P 0 b) := by
      intro b hb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Ha.dist_of_sq (c := 1) (by norm_num) (by rw [Ha.dsq]; simp)]; norm_num
      · rw [Ha.dist_of_sq (c := b) hb.le (by rw [Ha.dsq]; simp)]; exact hb
      · rw [Ha.dist_of_sq (c := 1) (by norm_num) (by rw [Ha.dsq]; simp),
          Ha.dist_of_sq (c := 1) (by norm_num) (by rw [Ha.dsq]; simp)]
      all_goals rw [Ha.rt]; simp
    refine ⟨_, _, _, _, _, _, _, _, rect 1 one_pos, rect 2 two_pos, rfl, ?_⟩
    intro h
    have h' := congrArg (· ^ 2) h
    simp only [Ha.dsq, Ha.P0, Ha.P1] at h'
    norm_num at h'

/-- **anonymous-commentary-on-plato-theaetetus-c28-two-foot** (col. 28-29). "The two-foot square too is incommensurable
in side with the one-foot; [Theodorus passed it over] because in the Meno it was shown that the square on the diagonal
is double the square on the side." The side √2 is irrational, and for every square ABCD any square on the diagonal AC
has twice the area of any square on the side AB. -/
def c08 : Prop :=
  Irrational (Real.sqrt 2) ∧
    ∀ A B C D U V U' V' : Pt, Ha.IsSq A B C D → Ha.IsSq A U V C → Ha.IsSq A U' V' B →
      area (convexHull ℝ {A, U, V, C}) = 2 * area (convexHull ℝ {A, U', V', B})

theorem c08_true : c08 := by
  refine ⟨irrational_sqrt_two, fun A B C D U V U' V' h h1 h2 => ?_⟩
  rw [Ha.area_sq h1, Ha.area_sq h2]
  have hp := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h.2.2.2.2.2.1
  have e : dist A B = dist B C := h.2.1
  rw [dist_comm C B, ← e] at hp
  nlinarith [hp]

/-- **anonymous-commentary-on-plato-theaetetus-c29-divisible** (col. 29). "[He passed over the two-foot] for even if it
is not contained by equal times equal, it is divided into equal foot-squares. The same will say that he will not set out
the six-foot power either, for it is divisible into two equal three-foot or three two-foot; and clearly he will pass
over the eight-, ten-, twelve-, fourteen- and fifteen-foot too, for each of these, though not equal times equal, can be
divided into equal parts." -/
def c09 : Prop :=
  2 = 2 * 1 ∧ 6 = 2 * 3 ∧ 6 = 3 * 2 ∧
    (∀ n ∈ ({2, 6, 8, 10, 12, 14, 15} : Finset ℕ), ¬ IsSquare n) ∧
    ∀ n ∈ ({6, 8, 10, 12, 14, 15} : Finset ℕ), ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ n = a * b

theorem c09_true : c09 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ha.not_sq _ (by norm_num) (by decide)
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, 3, by norm_num⟩
  · exact ⟨2, 4, by norm_num⟩
  · exact ⟨2, 5, by norm_num⟩
  · exact ⟨2, 6, by norm_num⟩
  · exact ⟨2, 7, by norm_num⟩
  · exact ⟨3, 5, by norm_num⟩

/-- **anonymous-commentary-on-plato-theaetetus-c29-construction-3ft** (col. 29-31). "... the whole AH is a
parallelogram. Again let a line be produced from AZ and let ZΘ equal to ΔZ [= the foot] be cut off, and let AΘ be
bisected at Δ; with centre Δ and radius ΔA let the semicircle AKΘ be drawn, and let ZK be drawn at right angles ...
therefore the square on ZK is equal to the parallelogram AH. So the square on ZK is incommensurable (ἀσύμμετρον) with the
parallelogram AH, which contains three equal foot-squares." Stated with the scribe's word: the rectangle AZHX has
AZ = 3·ZH; Z lies between A and Θ with ZΘ = ZH; Δ is the midpoint of AΘ; K lies on the circle about Δ through A with ZK
perpendicular to AZ. Claimed: ZK² equals the area of AH, and ZK² is incommensurable with that area. -/
def c10 : Prop :=
  ∀ A Z H X Θ Δ K : Pt, 0 < dist Z H → dist A Z = 3 * dist Z H → dist A Z = dist H X →
    ∠ X A Z = Real.pi / 2 → ∠ A Z H = Real.pi / 2 →
    dist Z Θ = dist Z H → dist A Θ = dist A Z + dist Z Θ →
    dist A Δ = dist Δ Θ → dist A Θ = dist A Δ + dist Δ Θ →
    dist Δ K = dist Δ A → ∠ A Z K = Real.pi / 2 →
    dist Z K ^ 2 = area (convexHull ℝ {A, Z, H, X}) ∧
      Irrational (dist Z K ^ 2 / area (convexHull ℝ {A, Z, H, X}))

theorem c10_false : ¬ c10 := by
  intro h
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have d : ∀ (a b : Pt) (c : ℝ), 0 ≤ c → (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = c ^ 2 → dist a b = c :=
    fun a b c hc e => Ha.dist_of_sq hc (by rw [Ha.dsq]; exact e)
  have hZK : dist (Ha.P 3 0) (Ha.P 3 (Real.sqrt 3)) ^ 2 = 3 := by rw [Ha.dsq]; simp [s3]
  have hZH := d (Ha.P 3 0) (Ha.P 3 1) 1 (by norm_num) (by simp)
  have hAZ := d (Ha.P 0 0) (Ha.P 3 0) 3 (by norm_num) (by simp)
  have hHX := d (Ha.P 3 1) (Ha.P 0 1) 3 (by norm_num) (by norm_num)
  have hZT := d (Ha.P 3 0) (Ha.P 4 0) 1 (by norm_num) (by norm_num)
  have hAT := d (Ha.P 0 0) (Ha.P 4 0) 4 (by norm_num) (by norm_num)
  have hAD := d (Ha.P 0 0) (Ha.P 2 0) 2 (by norm_num) (by norm_num)
  have hDT := d (Ha.P 2 0) (Ha.P 4 0) 2 (by norm_num) (by norm_num)
  have hDK := d (Ha.P 2 0) (Ha.P 3 (Real.sqrt 3)) 2 (by norm_num) (by simp [s3]; norm_num)
  have hDA := d (Ha.P 2 0) (Ha.P 0 0) 2 (by norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := h (Ha.P 0 0) (Ha.P 3 0) (Ha.P 3 1) (Ha.P 0 1) (Ha.P 4 0) (Ha.P 2 0)
    (Ha.P 3 (Real.sqrt 3)) (by rw [hZH]; norm_num) (by rw [hAZ, hZH]; norm_num) (by rw [hAZ, hHX])
    (by rw [Ha.rt]; simp) (by rw [Ha.rt]; simp) (by rw [hZT, hZH]) (by rw [hAT, hAZ, hZT]; norm_num)
    (by rw [hAD, hDT]) (by rw [hAT, hAD, hDT]; norm_num) (by rw [hDK, hDA]) (by rw [Ha.rt]; simp)
  rw [← h1, hZK] at h2
  exact h2 ⟨1, by norm_num⟩

/-- **anonymous-commentary-on-plato-theaetetus-c32-between-squares** (col. 32). "The numbers falling between these
squares are oblong, unequal times unequal: between one and four, two and three; between four and nine, five, six,
seven, eight; between nine and sixteen, ten to fifteen." -/
def c11 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → n ^ 2 < m → m < (n + 1) ^ 2 → Ha.Oblong m

theorem c11_true : c11 := fun _ _ _ h1 h2 => Ha.oblong_between h1 h2

/-- **anonymous-commentary-on-plato-theaetetus-c33-areas-commensurable** (col. 33). "Taking squares in place of the
numbers you will find all the plane areas commensurable with one another and with the foot-square, and some of them
also commensurable in their sides (lengths), the rest only in area (powers)." -/
def c12 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    ¬ Irrational ((m : ℝ) / n) ∧ (IsSquare n → ¬ Irrational (Real.sqrt n)) ∧
      (¬ IsSquare n → Irrational (Real.sqrt n))

theorem c12_true : c12 := by
  intro m n _ _
  refine ⟨?_, fun hs hi => (irrational_sqrt_natCast_iff.1 hi) hs, fun hs => irrational_sqrt_natCast_iff.2 hs⟩
  rw [show ((m : ℝ) / n) = (((m : ℚ) / n : ℚ) : ℝ) by push_cast; rfl]
  exact Rat.not_irrational _

/-- **anonymous-commentary-on-plato-theaetetus-c33-oblong-count** (col. 33). "As between one and four there are two
oblong numbers, and between four and nine four, so between each successive pair of squares there are two more than
between the pair before." -/
def c13 : Prop :=
  Ha.cnt 1 = 2 ∧ Ha.cnt 2 = 4 ∧ ∀ n : ℕ, 1 ≤ n → Ha.cnt (n + 1) = Ha.cnt n + 2

theorem c13_true : c13 := by
  refine ⟨by rw [Ha.cnt_eq], by rw [Ha.cnt_eq], fun n _ => ?_⟩
  rw [Ha.cnt_eq, Ha.cnt_eq]; ring

/-- **anonymous-commentary-on-plato-theaetetus-c34-up-to-17** (col. 34 on Tht. 147d). "And so taking each one by one up
to the seventeen-foot: the six-foot, the seven-foot and the rest, except the nine- and sixteen-foot, he showed to be
commensurable with the foot-square in area but not in length." -/
def c14 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 17 → n ≠ 9 → n ≠ 16 → ¬ Irrational (n : ℝ) ∧ Irrational (Real.sqrt n)

theorem c14_true : c14 := by
  intro n h1 h2 h9 h16
  refine ⟨Nat.not_irrational n, irrational_sqrt_natCast_iff.2 ?_⟩
  interval_cases n <;> first | exact absurd rfl h9 | exact absurd rfl h16 | exact Ha.not_sq _ (by norm_num) (by decide)

/-- **anonymous-commentary-on-plato-theaetetus-c34-tone** (col. 34-35). "Some ask why he stopped at the seventeen-foot
... the tone is in sesquioctave ratio (9:8); doubling 8 and 9 gives 16 and 18, whose middle term 17 divides them
unequally, so the tone is not divided into equal semitones." -/
def c15 : Prop :=
  16 = 2 * 8 ∧ 18 = 2 * 9 ∧ (18 : ℚ) / 16 = 9 / 8 ∧ (17 : ℚ) / 16 ≠ 18 / 17 ∧
    ¬ ∃ q : ℚ, 0 < q ∧ q ^ 2 = 9 / 8

theorem c15_true : c15 := by
  refine ⟨rfl, rfl, by norm_num, by norm_num, ?_⟩
  rintro ⟨q, _, hq⟩
  have hr : ((4 * q / 3 : ℚ) : ℝ) ^ 2 = 2 := by
    have : (4 * q / 3) ^ 2 = (2 : ℚ) := by rw [div_pow, mul_pow, hq]; norm_num
    exact_mod_cast this
  have : Real.sqrt 2 = ((|4 * q / 3| : ℚ) : ℝ) := by
    rw [← hr, Real.sqrt_sq_eq_abs]; push_cast; rfl
  exact irrational_sqrt_two ⟨_, this.symm⟩

/-- **anonymous-commentary-on-plato-theaetetus-c37-square-or-oblong** (col. 37-38 on Tht. 147e). "We divided every
number in two: [square and oblong]; one could also divide numbers into even and odd, or prime and composite." Each
dichotomy is exclusive and exhaustive (prime/composite for numbers ≥ 2, since the unit is neither). -/
def c16 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Xor (IsSquare n) (Ha.Oblong n) ∧ Xor (Even n) (Odd n) ∧
      (2 ≤ n → Xor (Nat.Prime n) (∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ n = a * b))

theorem c16_true : c16 := by
  intro n hn
  refine ⟨?_, Nat.even_xor_odd n, fun h2 => ?_⟩
  · by_cases hs : IsSquare n
    · exact Or.inl ⟨hs, fun h => h.1 hs⟩
    · refine Or.inr ⟨⟨hs, 1, n, ?_, (one_mul n).symm⟩, hs⟩
      rintro rfl
      exact hs ⟨1, rfl⟩
  · by_cases hp : Nat.Prime n
    · refine Or.inl ⟨hp, ?_⟩
      rintro ⟨a, b, ha, hb, rfl⟩
      rcases hp.eq_one_or_self_of_dvd a (dvd_mul_right a b) with h | h
      · omega
      · nlinarith
    · refine Or.inr ⟨?_, hp⟩
      obtain ⟨m, hm, hm2, hmn⟩ := Nat.exists_dvd_of_not_prime2 h2 hp
      obtain ⟨k, rfl⟩ := hm
      refine ⟨m, k, hm2, ?_, rfl⟩
      by_contra hk
      push Not at hk
      interval_cases k <;> simp at hmn h2 <;> omega

/-- **anonymous-commentary-on-plato-theaetetus-c40-equilateral** (col. 40). "A figure can be equilateral and plane and
not yet a square, like the plane equilateral triangles; when to these is added having four equal angles and four sides
each equal to each, then it becomes a square." The second sentence is the definition of the square; the claim stated
is that a plane equilateral figure need not be a square: a (non-degenerate) equilateral triangle exists. -/
def c17 : Prop :=
  ∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ dist A B = dist B C ∧ dist B C = dist C A

theorem c17_true : c17 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Pt
  obtain ⟨C, _, h1, h2, h3⟩ := BookI.Prop01_true a b hab
  exact ⟨a, b, C, h1, h2, h3⟩

/-- **anonymous-commentary-on-plato-theaetetus-c42-cubes** (col. 42). "In solids too they came to cubes ... the cubes
of two, three, four solid feet are commensurable with the unit cube in solid but not in side, while the eight-foot
(side two) and the twenty-seven-foot (side three) are commensurable in both." -/
def c18 : Prop :=
  (∀ x : ℝ, 0 < x → (x ^ 3 = 2 ∨ x ^ 3 = 3 ∨ x ^ 3 = 4) → Irrational x ∧ ¬ Irrational (x ^ 3)) ∧
    (∀ x : ℝ, 0 < x → x ^ 3 = 8 → x = 2) ∧ (∀ x : ℝ, 0 < x → x ^ 3 = 27 → x = 3)

theorem c18_true : c18 := by
  refine ⟨?_, fun x hx h => ?_, fun x hx h => ?_⟩
  · intro x hx h
    rcases h with h | h | h
    · exact ⟨Ha.irr_cube 2 (Ha.not_cube (by norm_num) (by norm_num)) x hx (by rw [h]; norm_num),
        by rw [h]; exact_mod_cast Nat.not_irrational 2⟩
    · exact ⟨Ha.irr_cube 3 (Ha.not_cube (by norm_num) (by norm_num)) x hx (by rw [h]; norm_num),
        by rw [h]; exact_mod_cast Nat.not_irrational 3⟩
    · exact ⟨Ha.irr_cube 4 (Ha.not_cube (by norm_num) (by norm_num)) x hx (by rw [h]; norm_num),
        by rw [h]; exact_mod_cast Nat.not_irrational 4⟩
  · exact (pow_left_inj₀ hx.le (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)).1 (by rw [h]; norm_num)
  · exact (pow_left_inj₀ hx.le (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)).1 (by rw [h]; norm_num)

/-- **anonymous-commentary-on-plato-theaetetus-c44-cube-lengths** (col. 44). "In solids, then, the lines that make a
cubic number into a cube are called lengths, being commensurable in length; those that do not, powers, incommensurable
in length but commensurable in their cubes." The edge of a cube of n solid feet is a whole number of feet if n is a
cube number, and irrational otherwise. -/
def c19 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 < x → x ^ 3 = n →
    ((∃ k : ℕ, n = k ^ 3) → ∃ k : ℕ, x = k) ∧ ((¬ ∃ k : ℕ, n = k ^ 3) → Irrational x)

theorem c19_true : c19 := by
  intro n _ x hx h
  refine ⟨?_, fun hn => Ha.irr_cube n hn x hx h⟩
  rintro ⟨k, rfl⟩
  refine ⟨k, (pow_left_inj₀ hx.le (Nat.cast_nonneg k) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_⟩
  rw [h]; push_cast; rfl

/-- **nicomachus-introduction-to-arithmetic-i-8-1** (I.8.1). "Every number is half the sum of the numbers on either
side of it taken together, and likewise of those one beyond on either side, and of those beyond them, as far as is
possible. Unity alone, since it has not two numbers on either side, is half of the one adjacent only." -/
def c20 : Prop :=
  (∀ n k : ℕ, 1 ≤ k → k < n → 2 * n = (n - k) + (n + k)) ∧
    (∀ n : ℕ, 1 ≤ n → (1 ≤ n - 1 ↔ n ≠ 1)) ∧ 2 * 1 = 1 + 1

theorem c20_true : c20 := ⟨fun _ _ _ _ => by omega, fun _ _ => by omega, rfl⟩

/-- **nicomachus-introduction-to-arithmetic-i-8-5** (I.8.5). "It follows that whatever part is taken in it is wholly
even-times-even in its name, and the same is even-times-even in the quantity of units in it, never sharing in the other
kind." For an even-times-even N, the part named by any divisor d > 1 has a name d that is even-times-even and a value
N/d that is even-times-even or (for the N-th part) the unit; and neither name nor value is ever of the other kinds,
even-times-odd (I.9.1: twice an odd number from 3, Nicomachus' series 6, 10, 14, ...) or odd-times-even (I.10.1:
divisible by 4 but not halvable down to the unit). -/
private def c21ETO (n : ℕ) : Prop := ∃ o : ℕ, Odd o ∧ 3 ≤ o ∧ n = 2 * o

private def c21OTE (n : ℕ) : Prop := 4 ∣ n ∧ ∀ k : ℕ, n ≠ 2 ^ k

private theorem c21_not_eto (k : ℕ) : ¬ c21ETO (2 ^ k) := by
  rintro ⟨o, ho, h3, h⟩
  rcases k with _ | k
  · rw [pow_zero] at h; omega
  · rw [pow_succ] at h
    have e : o = 2 ^ k := by omega
    subst e
    rcases k with _ | k
    · simp at h3
    · rw [pow_succ] at ho
      obtain ⟨r, hr⟩ := ho
      omega

private theorem c21_not_ote (k : ℕ) : ¬ c21OTE (2 ^ k) := fun h => h.2 k rfl

def c21 : Prop :=
  ∀ N : ℕ, Ha.ETE N → ∀ d : ℕ, d ∣ N → 1 < d →
    (Ha.ETE d ∧ ¬ c21ETO d ∧ ¬ c21OTE d) ∧ (N / d = 1 ∨ Ha.ETE (N / d)) ∧
      ¬ c21ETO (N / d) ∧ ¬ c21OTE (N / d)

theorem c21_true : c21 := by
  intro N hN d hd h1
  obtain ⟨m, hm, rfl⟩ := (Ha.ete_iff N).1 hN
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp at h1
    · exact h
  rw [Nat.pow_div hi (by norm_num)]
  refine ⟨⟨(Ha.ete_iff _).2 ⟨i, hi1, rfl⟩, c21_not_eto i, c21_not_ote i⟩, ?_, c21_not_eto _, c21_not_ote _⟩
  rcases Nat.eq_zero_or_pos (m - i) with h | h
  · left; rw [h]
  · right; exact (Ha.ete_iff _).2 ⟨m - i, h, rfl⟩

/-- **nicomachus-introduction-to-arithmetic-i-8-6** (I.8.6). "The generation of the even-times-even, so that none
escapes: proceeding from the unit as root in double ratio to infinity, all that arise are even-times-even, and it is
impossible to find others besides these." -/
def c22 : Prop := ∀ n : ℕ, Ha.ETE n ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k

theorem c22_true : c22 := Ha.ete_iff

/-- **nicomachus-introduction-to-arithmetic-i-8-7** (I.8.7-8). "Every part it is found to have is named after one of the
terms within it and contains as many units as another of them, by reciprocal exchange; if the terms from the unit are
even in number, a single middle cannot be found but two, from which the exchange proceeds ...; if odd, the middle is
necessarily one, and it answers to itself, having no partner." For the series 1, 2, ..., 2ⁿ (n + 1 terms): the part of
2ⁿ named by any divisor 2ⁱ has value 2ⁿ⁻ⁱ; with an even number of terms no term pairs with itself and the two middle
terms answer each other; with an odd number the middle term answers itself. -/
def c23 : Prop :=
  ∀ n : ℕ,
    (∀ d : ℕ, d ∣ 2 ^ n → ∃ i, i ≤ n ∧ d = 2 ^ i ∧ 2 ^ n / d = 2 ^ (n - i)) ∧
      (Even (n + 1) → (∀ i, i ≤ n → i ≠ n - i) ∧ 2 ^ n / 2 ^ (n / 2) = 2 ^ (n / 2 + 1)) ∧
      (Odd (n + 1) → 2 ^ n / 2 ^ (n / 2) = 2 ^ (n / 2))

theorem c23_true : c23 := by
  intro n
  refine ⟨fun d hd => ?_, fun he => ?_, fun ho => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    exact ⟨i, hi, rfl, Nat.pow_div hi (by norm_num)⟩
  · obtain ⟨r, hr⟩ := he
    refine ⟨fun i _ => by omega, ?_⟩
    rw [Nat.pow_div (Nat.div_le_self n 2) (by norm_num)]
    congr 1; omega
  · obtain ⟨r, hr⟩ := ho
    rw [Nat.pow_div (Nat.div_le_self n 2) (by norm_num)]
    congr 1; omega

/-- **nicomachus-introduction-to-arithmetic-i-8-10** (I.8.10). "It happens that all the terms set out, added together
in a heap, equal the one after them less a unit, so that the sum, however taken, is necessarily odd ... and this you
will find proceeding to infinity without fail." -/
def c24 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n ∧ Odd (∑ i ∈ Finset.range n, 2 ^ i)

theorem c24_true : c24 := by
  have key : ∀ n : ℕ, (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
  intro n hn
  refine ⟨key n, ?_⟩
  have he : Even (2 ^ n) := (Nat.even_pow.2 ⟨even_two, by omega⟩)
  rw [← key n] at he
  exact Nat.odd_iff.2 (by rcases he with ⟨r, hr⟩; omega)

/-- **nicomachus-introduction-to-arithmetic-i-8-11** (I.8.11-13). "If the terms of the even-times-even set out are even
in number, the product of the extremes will equal the product of the means, and if odd, the product of the extremes
equals the square of the middle; ... and so throughout [for each pair equally distant]." For the series 1, 2, ...,
2^(N-1) of N terms. -/
def c25 : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    (∀ i j : ℕ, i + j = N - 1 → 2 ^ i * 2 ^ j = 2 ^ 0 * 2 ^ (N - 1)) ∧
      (Even N → 2 ^ 0 * 2 ^ (N - 1) = 2 ^ (N / 2 - 1) * 2 ^ (N / 2)) ∧
      (Odd N → 2 ^ 0 * 2 ^ (N - 1) = (2 ^ ((N - 1) / 2)) ^ 2)

theorem c25_true : c25 := by
  intro N hN
  refine ⟨fun i j h => ?_, fun he => ?_, fun ho => ?_⟩
  · rw [← pow_add, ← pow_add, h]; simp
  · rw [← pow_add, ← pow_add]; obtain ⟨r, hr⟩ := he; congr 1; omega
  · rw [← pow_add, ← pow_mul]; obtain ⟨r, hr⟩ := ho; congr 1; omega

end OldestOpen.Listed.r3u39
