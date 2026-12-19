import Mathlib
import OldestOpen.Euclid.BookI
import OldestOpen.Euclid.BookII

/-!
Unit r2u09, half a: Euclid, Elements X.3 porism to X.21.

Conventions.
* Magnitudes (lines, areas, magnitudes in general) are positive reals (R2); a line given only by its size is its
  length. Where a line must be constructed (X.6 porism, X.10, the lemma after X.13) it is a segment of the plane
  `Pt` of `OldestOpen.Euclid.Basic` with constructible ends.
* "`c` measures `a`" (Def. VII.3 used in X): `a` is a whole multiple of `c` (`Measures`).
* Def. X.1: magnitudes are commensurable when they are measured by the same measure (`Comm` for two, a common
  measure `CommonMeasure` of a family for "three commensurable magnitudes"); Def. X.2: lines are commensurable in
  square when their squares are commensurable (`CommSq`).
* The square on a line of length `a` is the magnitude `a ^ 2`, and the rectangle contained by lines `a, b` is
  `a * b`: Book X compares these only through ratios, so only their size matters. The applied parallelogram of the
  lemma before X.17 is stated as an actual region (area = Lebesgue measure); X.17 and X.18 then use its size.
* "Have the ratio of a number to a number": `a : b = m : n` for positive whole numbers `m, n`, i.e. `a n = b m`
  (`NumRatio`); "of a square number to a square number": `a n² = b m²` (`SqNumRatio`). Four magnitudes are
  proportional, `a : b = c : d`, when `a d = b c`.
* Def. X.3/X.4: with an assigned line `ρ` (the "rational" line), a line is rational when it is commensurable with `ρ`
  in length and square or in square only, i.e. commensurable with `ρ` in square (`RatLine`); an area is rational
  when it is commensurable with the square on `ρ` (`RatArea`); "irrational" is the negation.
* "Greatest common measure": a common measure not less than any common measure (`IsGCM`). "To find" for abstract
  magnitudes (X.4) is existence; for lines (X.6 porism, X.10, lemma after X.13) it is constructibility.
* Numbers in the lemma after X.9 are positive whole numbers; a plane number is a product of two numbers (its sides),
  the unit admitted as a side (R8); similar plane numbers have proportional sides.
-/

namespace OldestOpen.Listed.r2u09

open OldestOpen.Euclid EuclideanGeometry Real

/-- `c` measures `a`: `a` is a whole multiple of `c`. -/
def Measures (c a : ℝ) : Prop := ∃ n : ℕ, a = n * c

/-- `c` is a common measure of the magnitudes `x i`. -/
def CommonMeasure {k : ℕ} (c : ℝ) (x : Fin k → ℝ) : Prop := 0 < c ∧ ∀ i, Measures c (x i)

/-- `g` is the greatest common measure of the magnitudes `x i`. -/
def IsGCM {k : ℕ} (g : ℝ) (x : Fin k → ℝ) : Prop :=
  CommonMeasure g x ∧ ∀ c, CommonMeasure c x → c ≤ g

/-- Def. X.1: `a` and `b` are commensurable (in length). -/
def Comm (a b : ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ Measures c a ∧ Measures c b

/-- Def. X.2: lines `a`, `b` are commensurable in square. -/
def CommSq (a b : ℝ) : Prop := Comm (a ^ 2) (b ^ 2)

/-- `a : b` is the ratio of a number to a number. -/
def NumRatio (a b : ℝ) : Prop := ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ a * n = b * m

/-- `a : b` is the ratio of a square number to a square number. -/
def SqNumRatio (a b : ℝ) : Prop := ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ a * (n : ℝ) ^ 2 = b * (m : ℝ) ^ 2

/-- Def. X.3: the line `a` is rational with respect to the assigned line `ρ`. -/
def RatLine (ρ a : ℝ) : Prop := CommSq a ρ

/-- Def. X.4: the area `A` is rational with respect to the assigned line `ρ`. -/
def RatArea (ρ A : ℝ) : Prop := Comm A (ρ ^ 2)

/-- Similar plane numbers: `m = a b`, `n = c d` with `a : b = c : d`. -/
def SimilarPlane (m n : ℕ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ m = a * b ∧ n = c * d ∧ a * d = b * c

/-- Numbers `m : n` in the ratio of a square number to a square number. -/
def SquareRatioN (m n : ℕ) : Prop := ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ m * q ^ 2 = n * p ^ 2

/-! ### Commensurability and rational ratios -/

private lemma pos_of_mul {n : ℕ} {c a : ℝ} (ha : 0 < a) (h : a = n * c) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h, h0] at ha; simp at ha
  · exact h0

private lemma comm_iff_num {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Comm a b ↔ NumRatio a b := by
  constructor
  · rintro ⟨c, hc, ⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨m, n, pos_of_mul ha hm, pos_of_mul hb hn, by rw [hm, hn]; ring⟩
  · rintro ⟨m, n, hm, hn, h⟩
    have hn' : (n : ℝ) ≠ 0 := by positivity
    refine ⟨b / n, by positivity, ⟨m, ?_⟩, ⟨n, ?_⟩⟩
    · rw [mul_div_assoc', eq_div_iff hn']; linear_combination h
    · field_simp

private lemma comm_iff_rat {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Comm a b ↔ ∃ q : ℚ, a / b = q := by
  rw [comm_iff_num ha hb]
  constructor
  · rintro ⟨m, n, -, hn, h⟩
    refine ⟨(m : ℚ) / n, ?_⟩
    push_cast
    rw [div_eq_div_iff hb.ne' (by positivity)]; linear_combination h
  · rintro ⟨q, hq⟩
    have hq0 : 0 < q := by
      have : (0 : ℝ) < q := hq ▸ div_pos ha hb
      exact_mod_cast this
    have hnum := Rat.num_pos.2 hq0
    refine ⟨q.num.toNat, q.den, by omega, q.den_pos, ?_⟩
    have hcast : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum.le
    rw [hcast]
    rw [Rat.cast_def, div_eq_div_iff hb.ne' (by positivity)] at hq
    linear_combination hq

private lemma comm_iff_irr {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Comm a b ↔ ¬ Irrational (a / b) := by
  rw [comm_iff_rat ha hb]
  unfold Irrational
  simp only [not_not, Set.mem_range]
  exact ⟨fun ⟨q, h⟩ => ⟨q, h.symm⟩, fun ⟨q, h⟩ => ⟨q, h.symm⟩⟩

private lemma comm_trans {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : Comm a b)
    (h2 : Comm b c) : Comm a c := by
  rw [comm_iff_rat ha hb] at h1; rw [comm_iff_rat hb hc] at h2; rw [comm_iff_rat ha hc]
  obtain ⟨q1, h1⟩ := h1; obtain ⟨q2, h2⟩ := h2
  refine ⟨q1 * q2, ?_⟩
  push_cast; rw [← h1, ← h2]; field_simp

private lemma comm_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Comm a b) : Comm b a := by
  rw [comm_iff_rat ha hb] at h; rw [comm_iff_rat hb ha]
  obtain ⟨q, h⟩ := h
  exact ⟨q⁻¹, by push_cast; rw [← h, inv_div]⟩

private lemma sq_ratio_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    SqNumRatio (a ^ 2) (b ^ 2) ↔ NumRatio a b := by
  constructor
  · rintro ⟨m, n, hm, hn, h⟩
    refine ⟨m, n, hm, hn, ?_⟩
    have h' : (a * n) ^ 2 = (b * m) ^ 2 := by rw [mul_pow, mul_pow]; exact h
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h'
  · rintro ⟨m, n, hm, hn, h⟩
    exact ⟨m, n, hm, hn, by rw [← mul_pow, ← mul_pow, h]⟩

/-! ### Greatest common measures -/

private lemma core {k : ℕ} (x : Fin (k + 1) → ℝ) (hx : ∀ i, 0 < x i) {u : ℝ}
    (hu : CommonMeasure u x) :
    ∃ G, CommonMeasure G x ∧ ∀ e, CommonMeasure e x → ∃ s : ℕ, 0 < s ∧ G = s * e := by
  obtain ⟨hu0, hN⟩ := hu
  choose N hN using hN
  have hNpos : ∀ i, 0 < N i := fun i => pos_of_mul (hx i) (hN i)
  have hDdvd : ∀ i, Finset.univ.gcd N ∣ N i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hDpos : 0 < Finset.univ.gcd N := by
    apply Nat.pos_of_ne_zero
    intro h
    have h0 := hDdvd 0
    rw [h] at h0
    have := Nat.eq_zero_of_zero_dvd h0
    have := hNpos 0
    omega
  refine ⟨(Finset.univ.gcd N : ℕ) * u, ⟨by positivity, fun i => ?_⟩, fun e ⟨he0, hM⟩ => ?_⟩
  · obtain ⟨t, ht⟩ := hDdvd i
    exact ⟨t, by rw [hN i, ht]; push_cast; ring⟩
  · choose M hM using hM
    have hM0 : 0 < M 0 := pos_of_mul (hx 0) (hM 0)
    have hg0 : 0 < Nat.gcd (N 0) (M 0) := Nat.gcd_pos_of_pos_left _ (hNpos 0)
    have hcop : Nat.Coprime (N 0 / Nat.gcd (N 0) (M 0)) (M 0 / Nat.gcd (N 0) (M 0)) :=
      Nat.coprime_div_gcd_div_gcd hg0
    set g0 := Nat.gcd (N 0) (M 0)
    set P := N 0 / g0
    set Q := M 0 / g0
    have hP : N 0 = P * g0 := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    have hQ : M 0 = Q * g0 := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
    have hQpos : 0 < Q := Nat.div_pos (Nat.gcd_le_right _ hM0) hg0
    have key : (P : ℝ) * u = Q * e := by
      have h := (hN 0).symm.trans (hM 0)
      rw [hP, hQ] at h; push_cast at h
      have : (g0 : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      linear_combination h
    have hdiv : ∀ i, P ∣ N i := fun i => by
      have h1 : ((N i : ℝ) * Q) = M i * P := by
        have hi := (hN i).symm.trans (hM i)
        apply mul_right_cancel₀ hu0.ne'
        linear_combination (Q : ℝ) * hi - (M i : ℝ) * key
      have h2 : N i * Q = M i * P := by exact_mod_cast h1
      exact hcop.dvd_of_dvd_mul_right ⟨M i, by rw [h2, mul_comm]⟩
    obtain ⟨t, ht⟩ : P ∣ Finset.univ.gcd N := Finset.dvd_gcd (fun i _ => hdiv i)
    have htpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h, mul_zero] at ht; omega
      · exact h
    refine ⟨t * Q, Nat.mul_pos htpos hQpos, ?_⟩
    rw [ht]; push_cast
    linear_combination (t : ℝ) * key

private lemma gcm_exists {k : ℕ} (x : Fin (k + 1) → ℝ) (hx : ∀ i, 0 < x i) {u : ℝ}
    (hu : CommonMeasure u x) :
    ∃ G, IsGCM G x ∧ ∀ e, CommonMeasure e x → Measures e G := by
  obtain ⟨G, hG, h⟩ := core x hx hu
  refine ⟨G, ⟨hG, fun e he => ?_⟩, fun e he => ?_⟩
  · obtain ⟨s, hs, hGe⟩ := h e he
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    rw [hGe]; nlinarith [he.1]
  · obtain ⟨s, -, hs⟩ := h e he
    exact ⟨s, hs⟩

private lemma gcm_unique {k : ℕ} {x : Fin k → ℝ} {g G : ℝ} (hg : IsGCM g x) (hG : IsGCM G x) :
    g = G :=
  le_antisymm (hG.2 g hg.1) (hg.2 G hG.1)

/-- euclid-elements-x-3-por, *Elements* X.3 porism: "From this it is manifest that, if a magnitude measures two
magnitudes, it will also measure their greatest common measure." -/
def c01 : Prop :=
  ∀ a b c g : ℝ, 0 < a → 0 < b → IsGCM g ![a, b] → 0 < c → Measures c a → Measures c b → Measures c g

theorem c01_true : c01 := by
  intro a b c g ha hb hg hc hca hcb
  have hx : ∀ i, 0 < (![a, b] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> simp [ha, hb]
  have hcm : CommonMeasure c ![a, b] := ⟨hc, by intro i; fin_cases i <;> simpa⟩
  obtain ⟨G, hG, hmeas⟩ := gcm_exists ![a, b] hx hg.1
  rw [gcm_unique hg hG]; exact hmeas c hcm

/-- euclid-elements-x-4, *Elements* X.4: "Given three commensurable magnitudes, to find their greatest common
measure." Stated: three magnitudes measured by a common measure have a greatest common measure. -/
def c02 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (∃ u, CommonMeasure u ![a, b, c]) → ∃ g, IsGCM g ![a, b, c]

theorem c02_true : c02 := by
  rintro a b c ha hb hc ⟨u, hu⟩
  have hx : ∀ i, 0 < (![a, b, c] : Fin 3 → ℝ) i := by intro i; fin_cases i <;> simp [ha, hb, hc]
  obtain ⟨G, hG, -⟩ := gcm_exists ![a, b, c] hx hu
  exact ⟨G, hG⟩

/-- euclid-elements-x-4-por, *Elements* X.4 porism: "From this it is manifest that, if a magnitude measures three
magnitudes, it will also measure their greatest common measure. Similarly with more magnitudes the greatest common
measure will be found, and the porism will go forward." -/
def c03 : Prop :=
  (∀ a b c d g : ℝ, 0 < a → 0 < b → 0 < c → IsGCM g ![a, b, c] → CommonMeasure d ![a, b, c] →
      Measures d g) ∧
  (∀ (k : ℕ) (x : Fin (k + 1) → ℝ), (∀ i, 0 < x i) → (∃ u, CommonMeasure u x) →
      ∃ g, IsGCM g x ∧ ∀ d, CommonMeasure d x → Measures d g)

theorem c03_true : c03 := by
  refine ⟨fun a b c d g ha hb hc hg hd => ?_, fun k x hx ⟨u, hu⟩ => gcm_exists x hx hu⟩
  have hx : ∀ i, 0 < (![a, b, c] : Fin 3 → ℝ) i := by intro i; fin_cases i <;> simp [ha, hb, hc]
  obtain ⟨G, hG, hmeas⟩ := gcm_exists ![a, b, c] hx hg.1
  rw [gcm_unique hg hG]; exact hmeas d hd

/-- euclid-elements-x-5, *Elements* X.5: "Commensurable magnitudes have to one another the ratio which a number
has to a number." -/
def c04 : Prop := ∀ a b : ℝ, 0 < a → 0 < b → Comm a b → NumRatio a b

theorem c04_true : c04 := fun _ _ ha hb h => (comm_iff_num ha hb).1 h

/-- euclid-elements-x-6, *Elements* X.6: "If two magnitudes have to one another the ratio which a number has to a
number, the magnitudes will be commensurable." -/
def c05 : Prop := ∀ a b : ℝ, 0 < a → 0 < b → NumRatio a b → Comm a b

theorem c05_true : c05 := fun _ _ ha hb h => (comm_iff_num ha hb).2 h

/-! ### Constructions -/

private lemma chord {S : Set Pt} {A B O R : Pt} (hA : Constructible S A) (hB : Constructible S B)
    (hO : Constructible S O) (hR : Constructible S R) (hAB : A ≠ B) (k : ℝ)
    (hOk : O = A + k • (B - A)) (hle : dist A O ^ 2 ≤ dist R O ^ 2) :
    ∃ H, Constructible S H ∧ dist A H ^ 2 = dist R O ^ 2 - dist A O ^ 2 := by
  obtain ⟨F, hF, hFA, hinn⟩ := BookI.Prop11_true A B A hAB (left_mem_affineSpan_pair ℝ A B)
  have hF' : Constructible S F := BookII.constr_trans (by
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl <;> assumption) hF
  have hinn' : inner ℝ (F - A) (B - A) = 0 := by simpa [vsub_eq_sub] using hinn
  have hw : 0 < ‖F - A‖ := norm_pos_iff.2 (sub_ne_zero.2 hFA)
  have hhsq : √(dist R O ^ 2 - dist A O ^ 2) ^ 2 = dist R O ^ 2 - dist A O ^ 2 :=
    Real.sq_sqrt (by linarith)
  set h := √(dist R O ^ 2 - dist A O ^ 2) with hh
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  set c := h / ‖F - A‖ with hc_def
  have hc : ‖c • (F - A)‖ = h := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hw.ne']
  subst hOk
  have hAO : dist A (A + k • (B - A)) = ‖k • (B - A)‖ := by
    rw [dist_eq_norm, show A - (A + k • (B - A)) = -(k • (B - A)) by abel, norm_neg]
  refine ⟨A + c • (F - A), .lineCircle hA hF' hO hR hFA.symm ?_ ?_, ?_⟩
  · exact BookI.Prop43to46Aux.mem_line_iff.2 ⟨c, rfl⟩
  · apply BookI.Prop43to46Aux.dist_eq_of_sq
    rw [dist_eq_norm (A + c • (F - A)),
      show A + c • (F - A) - (A + k • (B - A)) = c • (F - A) - k • (B - A) by abel,
      norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hinn', hc, ← hAO, hhsq]
    ring
  · rw [dist_eq_norm, show A - (A + c • (F - A)) = -(c • (F - A)) by abel, norm_neg, hc, hhsq]

private lemma meanProp {S : Set Pt} {A B P Q : Pt} (hA : Constructible S A) (hB : Constructible S B)
    (hP : Constructible S P) (hQ : Constructible S Q) (hAB : A ≠ B) (hPQ : P ≠ Q) :
    ∃ H, Constructible S H ∧ dist A H ^ 2 = dist A B * dist P Q := by
  have hs : 0 < dist A B := dist_pos.2 hAB
  have hL : 0 < dist P Q := dist_pos.2 hPQ
  have hu : ‖B - A‖ = dist A B := by rw [dist_comm, dist_eq_norm]
  obtain ⟨R, hR, hAR⟩ := BookI.Prop20to23Aux.constructible_transfer hA hP hQ
  obtain ⟨r, hrdef⟩ : ∃ r, r = dist P Q / dist A B := ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ div_pos hL hs
  obtain ⟨Q', hQ'def⟩ : ∃ Q', Q' = A + (-r) • (B - A) := ⟨_, rfl⟩
  have hQ' : Constructible S Q' := by
    refine .lineCircle hA hB hA hR hAB (BookI.Prop43to46Aux.mem_line_iff.2 ⟨-r, hQ'def⟩) ?_
    rw [dist_eq_norm, hQ'def, show A + (-r) • (B - A) - A = (-r) • (B - A) by abel, norm_smul, hu,
      dist_comm R A, hAR, Real.norm_eq_abs, abs_neg, abs_of_pos hr, hrdef, div_mul_cancel₀ _ hs.ne']
  have hQ'B : Q' ≠ B := by
    intro h
    rw [hQ'def] at h
    have h1 := congrArg (· - A) h
    simp only [add_sub_cancel_left] at h1
    have h2 : (-r - 1) • (B - A) = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact hAB (sub_eq_zero.1 h3).symm
  have hO := BookI.Prop09to12Aux.constructible_midpoint hQ' hB hQ'B
  have hOk : midpoint ℝ Q' B = A + ((1 - r) / 2) • (B - A) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, hQ'def]; module
  have hAO : dist A (A + ((1 - r) / 2) • (B - A)) ^ 2 = ((1 - r) / 2) ^ 2 * dist A B ^ 2 := by
    rw [dist_eq_norm, show A - (A + ((1 - r) / 2) • (B - A)) = -(((1 - r) / 2) • (B - A)) by abel,
      norm_neg, norm_smul, hu, mul_pow, Real.norm_eq_abs, sq_abs]
  have hBO : dist B (A + ((1 - r) / 2) • (B - A)) ^ 2 = (1 - (1 - r) / 2) ^ 2 * dist A B ^ 2 := by
    rw [dist_eq_norm, show B - (A + ((1 - r) / 2) • (B - A)) = (1 - (1 - r) / 2) • (B - A) by module,
      norm_smul, hu, mul_pow, Real.norm_eq_abs, sq_abs]
  obtain ⟨H, hH, hdist⟩ := chord hA hB hO hB hAB ((1 - r) / 2) hOk (by
    rw [hOk, hAO, hBO]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith)
  refine ⟨H, hH, ?_⟩
  rw [hdist, hOk, hAO, hBO, hrdef]
  field_simp
  ring

private lemma lattice {S : Set Pt} {A B : Pt} (hA : Constructible S A) (hB : Constructible S B) :
    ∀ n : ℕ, Constructible S (A + (n : ℝ) • (B - A))
  | 0 => by simpa using hA
  | n + 1 => by
    convert BookI.Prop43to46Aux.C_trans hA hB (lattice hA hB n) using 1
    push_cast; module

/-- euclid-elements-x-6-por, *Elements* X.6 porism: "From this it is manifest that, if there are two numbers, as
D, E, and a straight line, as A, it is possible to make, as the number D is to the number E, so the straight line to
a straight line [Z]. And if a mean proportional, as B, is taken between A and Z, as A is to Z, so will be the square
on A to the square on B, that is, as the first to the third, so the figure on the first to the similar and similarly
described figure on the second. But as A is to Z, so is the number D to the number E; therefore it has been made
also, as the number D is to the number E, so the square on the straight line A to the square on the straight line
B." Stated: for numbers `d, e` and a segment `A₁A₂` there are constructible segments `Z₁Z₂`, `B₁B₂` with
`A : Z = d : e`, `B² = A · Z`, and `A² : B² = d : e`. -/
def c06 : Prop :=
  ∀ d e : ℕ, 0 < d → 0 < e → ∀ A₁ A₂ : Pt, A₁ ≠ A₂ →
    ∃ Z₁ Z₂ B₁ B₂ : Pt, Constructible {A₁, A₂} Z₁ ∧ Constructible {A₁, A₂} Z₂ ∧
      Constructible {A₁, A₂} B₁ ∧ Constructible {A₁, A₂} B₂ ∧
      dist A₁ A₂ * e = dist Z₁ Z₂ * d ∧ dist B₁ B₂ ^ 2 = dist A₁ A₂ * dist Z₁ Z₂ ∧
      dist A₁ A₂ ^ 2 * e = dist B₁ B₂ ^ 2 * d

theorem c06_true : c06 := by
  intro d e hd he A B hAB
  have hA : Constructible {A, B} A := .base (by simp)
  have hB : Constructible {A, B} B := .base (by simp)
  have hs : 0 < dist A B := dist_pos.2 hAB
  have hu : ‖B - A‖ = dist A B := by rw [dist_comm, dist_eq_norm]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  obtain ⟨F, hF, hFA, hinn⟩ := BookI.Prop11_true A B A hAB (left_mem_affineSpan_pair ℝ A B)
  have hF' : Constructible {A, B} F := BookII.constr_trans (by
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl <;> assumption) hF
  have hinn' : inner ℝ (F - A) (B - A) = 0 := by simpa [vsub_eq_sub] using hinn
  have hFnot : F ∉ line[ℝ, A, B] := by
    intro hm
    obtain ⟨r, hr⟩ := BookI.Prop43to46Aux.mem_line_iff.1 hm
    rw [hr, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at hinn'
    have : r = 0 := by
      rcases mul_eq_zero.1 hinn' with h | h
      · exact h
      · exact absurd h (by positivity)
    exact hFA (by rw [hr, this, zero_smul, add_zero])
  have hPe := lattice hA hB e
  have hVd := lattice hA hF' d
  have hY := BookI.Prop43to46Aux.C_trans hVd hPe hF'
  set Y := F + (A + (e : ℝ) • (B - A) - (A + (d : ℝ) • (F - A))) with hYdef
  have hYF : Y - F = (e : ℝ) • (B - A) - (d : ℝ) • (F - A) := by rw [hYdef]; abel
  have hFY : F ≠ Y := by
    intro h
    have h0 : Y - F = 0 := by rw [h, sub_self]
    rw [hYF] at h0
    have := congrArg (fun v => inner ℝ v (B - A)) h0
    rw [inner_sub_left ((e : ℝ) • (B - A)) ((d : ℝ) • (F - A)) (B - A), real_inner_smul_left,
      real_inner_smul_left, hinn', real_inner_self_eq_norm_sq, hu, inner_zero_left] at this
    have : (0 : ℝ) < e * dist A B ^ 2 := by positivity
    linarith
  set X := A + ((e : ℝ) / d) • (B - A) with hXdef
  have hX : Constructible {A, B} X := by
    refine .lineLine hA hB hF' hY hAB hFY ?_ (BookI.Prop43to46Aux.mem_line_iff.2 ⟨_, rfl⟩)
      (BookI.Prop43to46Aux.mem_line_iff.2 ⟨1 / d, ?_⟩)
    · intro heq
      exact hFnot (heq ▸ left_mem_affineSpan_pair ℝ F Y)
    · rw [hYF, smul_sub, smul_smul, smul_smul, one_div_mul_cancel hd0, hXdef]
      module
  have hAX : dist A X = (e : ℝ) / d * dist A B := by
    rw [hXdef, dist_eq_norm, show A - (A + ((e : ℝ) / d) • (B - A)) = -(((e : ℝ) / d) • (B - A)) by abel,
      norm_neg, norm_smul, hu, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hAXne : A ≠ X := by
    intro h; rw [← h, dist_self] at hAX
    have : (0 : ℝ) < e / d * dist A B := by positivity
    linarith
  obtain ⟨H, hH, hAH⟩ := meanProp hA hB hA hX hAB hAXne
  refine ⟨A, X, A, H, hA, hX, hA, hH, ?_, ?_, ?_⟩
  · rw [hAX]; field_simp
  · rw [hAH]
  · rw [hAH, hAX]; field_simp

/-- euclid-elements-x-7, *Elements* X.7: "Incommensurable magnitudes do not have to one another the ratio which a
number has to a number." -/
def c07 : Prop := ∀ a b : ℝ, 0 < a → 0 < b → ¬ Comm a b → ¬ NumRatio a b

theorem c07_true : c07 := fun _ _ ha hb h h' => h ((comm_iff_num ha hb).2 h')

/-- euclid-elements-x-8, *Elements* X.8: "If two magnitudes do not have to one another the ratio which a number has
to a number, the magnitudes will be incommensurable." -/
def c08 : Prop := ∀ a b : ℝ, 0 < a → 0 < b → ¬ NumRatio a b → ¬ Comm a b

theorem c08_true : c08 := fun _ _ ha hb h h' => h ((comm_iff_num ha hb).1 h')

/-- euclid-elements-x-9, *Elements* X.9: "The squares on straight lines commensurable in length have to one another
the ratio which a square number has to a square number; and squares which have to one another the ratio which a
square number has to a square number will also have their sides commensurable in length. But the squares on
straight lines incommensurable in length do not have to one another the ratio which a square number has to a
square number; and squares which do not have to one another that ratio will not have their sides commensurable in
length either." -/
def c09 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    (Comm a b → SqNumRatio (a ^ 2) (b ^ 2)) ∧ (SqNumRatio (a ^ 2) (b ^ 2) → Comm a b) ∧
    (¬ Comm a b → ¬ SqNumRatio (a ^ 2) (b ^ 2)) ∧ (¬ SqNumRatio (a ^ 2) (b ^ 2) → ¬ Comm a b)

theorem c09_true : c09 := by
  intro a b ha hb
  have h := (sq_ratio_iff ha hb).trans (comm_iff_num ha hb).symm
  exact ⟨h.2, h.1, fun h1 h2 => h1 (h.1 h2), fun h1 h2 => h1 (h.2 h2)⟩

private lemma comm_commSq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Comm a b) : CommSq a b := by
  unfold CommSq
  rw [comm_iff_rat ha hb] at h; rw [comm_iff_rat (by positivity) (by positivity)]
  obtain ⟨q, hq⟩ := h
  exact ⟨q ^ 2, by push_cast; rw [← hq, div_pow]⟩

private lemma not_comm_sqrt_two : ¬ Comm √2 1 := by
  rw [comm_iff_irr (by positivity) one_pos, div_one, not_not]
  exact irrational_sqrt_two

/-- euclid-elements-x-9-por, *Elements* X.9 porism (bracketed by Heiberg): "And it will be manifest from what has
been proved that straight lines commensurable in length are always commensurable in square also, but those
commensurable in square are not always commensurable in length also ... unless they have the ratio which a square
number has to a square number. I say that straight lines incommensurable in length are not always incommensurable
in square also ... they can, being incommensurable in length, be in square both incommensurable and commensurable.
But straight lines incommensurable in square are always incommensurable in length also." -/
def c10 : Prop :=
  (∀ a b : ℝ, 0 < a → 0 < b → Comm a b → CommSq a b) ∧
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ CommSq a b ∧ ¬ Comm a b) ∧
  (∀ a b : ℝ, 0 < a → 0 < b → CommSq a b → (Comm a b ↔ SqNumRatio (a ^ 2) (b ^ 2))) ∧
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ¬ Comm a b ∧ CommSq a b) ∧
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ¬ Comm a b ∧ ¬ CommSq a b) ∧
  (∀ a b : ℝ, 0 < a → 0 < b → ¬ CommSq a b → ¬ Comm a b)

theorem c10_true : c10 := by
  have hsq : CommSq √2 1 := by
    unfold CommSq
    rw [comm_iff_rat (by positivity) (by positivity)]
    exact ⟨2, by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩
  have hirr4 : Irrational (√(√2) ^ 2) := by
    rw [Real.sq_sqrt (by positivity)]; exact irrational_sqrt_two
  have hs4 : (0 : ℝ) < √(√2) := by positivity
  refine ⟨fun a b ha hb => comm_commSq ha hb, ⟨√2, 1, by positivity, one_pos, hsq, not_comm_sqrt_two⟩,
    fun a b ha hb _ => ((sq_ratio_iff ha hb).trans (comm_iff_num ha hb).symm).symm,
    ⟨√2, 1, by positivity, one_pos, not_comm_sqrt_two, hsq⟩,
    ⟨√(√2), 1, hs4, one_pos, ?_, ?_⟩,
    fun a b ha hb h h' => h (comm_commSq ha hb h')⟩
  · rw [comm_iff_irr hs4 one_pos, div_one, not_not]
    exact hirr4.of_pow
  · unfold CommSq
    rw [comm_iff_irr (by positivity) (by positivity), one_pow, div_one, not_not]
    exact hirr4

/-- euclid-elements-x-9-lem, *Elements* X.9 lemma: "It has been proved in the arithmetical books that similar plane
numbers have to one another the ratio which a square number has to a square number, and that, if two numbers have
to one another the ratio which a square number has to a square number, they are similar plane numbers. And it is
clear from this that numbers which are not similar plane numbers, that is, which do not have their sides
proportional, do not have to one another the ratio which a square number has to a square number." -/
def c11 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    (SimilarPlane m n → SquareRatioN m n) ∧ (SquareRatioN m n → SimilarPlane m n) ∧
    (¬ SimilarPlane m n → ¬ SquareRatioN m n)

private lemma sqratio_similar {m n : ℕ} (hm : 0 < m) (h : SquareRatioN m n) : SimilarPlane m n := by
  obtain ⟨p, q, hp, hq, h⟩ := h
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left _ hp
  have hcop : Nat.Coprime (p / Nat.gcd p q) (q / Nat.gcd p q) := Nat.coprime_div_gcd_div_gcd hg
  set g := Nat.gcd p q
  set p' := p / g
  set q' := q / g
  have hp' : p = p' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have hq' : q = q' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have hp'pos : 0 < p' := Nat.div_pos (Nat.gcd_le_left _ hp) hg
  have hq'pos : 0 < q' := Nat.div_pos (Nat.gcd_le_right _ hq) hg
  have h1 : m * q' ^ 2 = n * p' ^ 2 := by
    rw [hp', hq'] at h
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    calc g ^ 2 * (m * q' ^ 2) = m * (q' * g) ^ 2 := by ring
      _ = n * (p' * g) ^ 2 := h
      _ = g ^ 2 * (n * p' ^ 2) := by ring
  have hdvd : p' ^ 2 ∣ m := (Nat.Coprime.pow 2 2 hcop).dvd_of_dvd_mul_right ⟨n, by rw [h1, mul_comm]⟩
  obtain ⟨t, ht⟩ := hdvd
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at ht; omega
    · exact h0
  have hn : n = t * q' ^ 2 := by
    rw [ht] at h1
    have hp2 : 0 < p' ^ 2 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hp2
    calc p' ^ 2 * n = n * p' ^ 2 := by ring
      _ = p' ^ 2 * t * q' ^ 2 := h1.symm
      _ = p' ^ 2 * (t * q' ^ 2) := by ring
  exact ⟨p' * t, p', q' * t, q', by positivity, hp'pos, by positivity, hq'pos,
    by rw [ht]; ring, by rw [hn]; ring, by ring⟩

theorem c11_true : c11 := by
  intro m n hm hn
  have fwd : SimilarPlane m n → SquareRatioN m n := by
    rintro ⟨a, b, c, d, ha, hb, hc, hd, rfl, rfl, h⟩
    refine ⟨a * b, a * d, by positivity, by positivity, ?_⟩
    have : (a * d) ^ 2 = (a * d) * (b * c) := by rw [h]; ring
    rw [this]; ring
  exact ⟨fwd, sqratio_similar hm, fun h h' => h (sqratio_similar hm h')⟩

private lemma irr_sqrt_two_of {x : ℝ} (hx : 0 < x) (h : x ^ 2 = 2) : Irrational x := by
  have : x = √2 := by rw [← h, Real.sqrt_sq hx.le]
  rw [this]; exact irrational_sqrt_two

/-- euclid-elements-x-10, *Elements* X.10: "To find two straight lines incommensurable with a given straight line,
the one in length only, the other in square also." -/
def c12 : Prop :=
  ∀ A B : Pt, A ≠ B → ∃ C D E F : Pt,
    Constructible {A, B} C ∧ Constructible {A, B} D ∧ Constructible {A, B} E ∧ Constructible {A, B} F ∧
    (¬ Comm (dist C D) (dist A B) ∧ CommSq (dist C D) (dist A B)) ∧
    (¬ Comm (dist E F) (dist A B) ∧ ¬ CommSq (dist E F) (dist A B))

theorem c12_true : c12 := by
  intro A B hAB
  have hA : Constructible {A, B} A := .base (by simp)
  have hB : Constructible {A, B} B := .base (by simp)
  have hs : 0 < dist A B := dist_pos.2 hAB
  have hu : ‖B - A‖ = dist A B := by rw [dist_comm, dist_eq_norm]
  have hC2 : Constructible {A, B} (A + (2 : ℝ) • (B - A)) := by
    refine .lineCircle hA hB hB hA hAB (BookI.Prop43to46Aux.mem_line_iff.2 ⟨2, rfl⟩) ?_
    rw [dist_eq_norm, show A + (2 : ℝ) • (B - A) - B = B - A by module, hu]
  have hAC2 : dist A (A + (2 : ℝ) • (B - A)) = 2 * dist A B := by
    rw [dist_eq_norm, show A - (A + (2 : ℝ) • (B - A)) = -((2 : ℝ) • (B - A)) by abel, norm_neg,
      norm_smul, hu, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hne2 : A ≠ A + (2 : ℝ) • (B - A) := by
    intro h; rw [← h, dist_self] at hAC2; linarith
  obtain ⟨H1, hH1, h1⟩ := meanProp hA hB hA hC2 hAB hne2
  rw [hAC2] at h1
  have hx1 : 0 < dist A H1 := by
    rcases (dist_nonneg : 0 ≤ dist A H1).lt_or_eq with h | h
    · exact h
    · rw [← h] at h1; nlinarith
  have hne1 : A ≠ H1 := dist_pos.1 hx1
  obtain ⟨H2, hH2, h2⟩ := meanProp hA hB hA hH1 hAB hne1
  have hx2 : 0 < dist A H2 := by
    rcases (dist_nonneg : 0 ≤ dist A H2).lt_or_eq with h | h
    · exact h
    · rw [← h] at h2; nlinarith [mul_pos hs hx1]
  have hr1 : (dist A H1 / dist A B) ^ 2 = 2 := by
    rw [div_pow, h1]; field_simp
  have hirr1 : Irrational (dist A H1 / dist A B) := irr_sqrt_two_of (by positivity) hr1
  have hr2 : (dist A H2 / dist A B) ^ 2 = dist A H1 / dist A B := by
    rw [div_pow, h2]; field_simp
  have hirr2 : Irrational ((dist A H2 / dist A B) ^ 2) := by rw [hr2]; exact hirr1
  refine ⟨A, H1, A, H2, hA, hH1, hA, hH2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [comm_iff_irr hx1 hs, not_not]; exact hirr1
  · unfold CommSq
    rw [comm_iff_rat (by positivity) (by positivity)]
    exact ⟨2, by rw [← div_pow, hr1]; norm_num⟩
  · rw [comm_iff_irr hx2 hs, not_not]; exact hirr2.of_pow
  · unfold CommSq
    rw [comm_iff_irr (by positivity) (by positivity), not_not, ← div_pow]; exact hirr2

/-- euclid-elements-x-11, *Elements* X.11: "If four magnitudes are proportional, and the first is commensurable
with the second, the third will also be commensurable with the fourth; and if the first is incommensurable with the
second, the third will also be incommensurable with the fourth." -/
def c13 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a * d = b * c →
    (Comm a b → Comm c d) ∧ (¬ Comm a b → ¬ Comm c d)

theorem c13_true : c13 := by
  intro a b c d ha hb hc hd h
  have hr : a / b = c / d := by rw [div_eq_div_iff hb.ne' hd.ne']; linear_combination h
  rw [comm_iff_rat ha hb, comm_iff_rat hc hd, hr]
  exact ⟨id, id⟩

/-- euclid-elements-x-12, *Elements* X.12: "Magnitudes commensurable with the same magnitude are commensurable
with one another also." -/
def c14 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → Comm a c → Comm b c → Comm a b

theorem c14_true : c14 := fun _ _ _ ha hb hc h1 h2 => comm_trans ha hc hb h1 (comm_symm hb hc h2)

/-- euclid-elements-x-13, *Elements* X.13: "If two magnitudes are commensurable, and one of them is incommensurable
with any magnitude, the remaining one will also be incommensurable with the same." -/
def c15 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → Comm a b → ¬ Comm a c → ¬ Comm b c

theorem c15_true : c15 := fun _ _ _ ha hb hc h1 h2 h3 => h2 (comm_trans ha hb hc h1 h3)

/-- euclid-elements-x-13-lem, *Elements* lemma after X.13: "Given two unequal straight lines, to find by what
[square] the greater is greater in square than the less." Stated: for segments `AB` greater than `CD`, a segment
`PQ` constructible from `A, B, C, D` with `PQ² + CD² = AB²`. -/
def c16 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ D → dist C D < dist A B →
    ∃ P Q : Pt, Constructible {A, B, C, D} P ∧ Constructible {A, B, C, D} Q ∧
      dist P Q ^ 2 + dist C D ^ 2 = dist A B ^ 2

theorem c16_true : c16 := by
  intro A B C D hAB hCD hlt
  have hA : Constructible {A, B, C, D} A := .base (by simp)
  have hB : Constructible {A, B, C, D} B := .base (by simp)
  have hC : Constructible {A, B, C, D} C := .base (by simp)
  have hD : Constructible {A, B, C, D} D := .base (by simp)
  have hs : 0 < dist A B := dist_pos.2 hAB
  have ht : 0 < dist C D := dist_pos.2 hCD
  have hu : ‖B - A‖ = dist A B := by rw [dist_comm, dist_eq_norm]
  obtain ⟨R, hR, hAR⟩ := BookI.Prop20to23Aux.constructible_transfer hA hC hD
  obtain ⟨r, hrdef⟩ : ∃ r, r = dist C D / dist A B := ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ div_pos ht hs
  have hr1 : r < 1 := by rw [hrdef, div_lt_one hs]; exact hlt
  obtain ⟨E, hEdef⟩ : ∃ E, E = A + r • (B - A) := ⟨_, rfl⟩
  have hEA : dist E A = dist C D := by
    rw [dist_eq_norm, hEdef, show A + r • (B - A) - A = r • (B - A) by abel, norm_smul, hu,
      Real.norm_eq_abs, abs_of_pos hr, hrdef, div_mul_cancel₀ _ hs.ne']
  have hE : Constructible {A, B, C, D} E :=
    .lineCircle hA hB hA hR hAB (BookI.Prop43to46Aux.mem_line_iff.2 ⟨r, hEdef⟩)
      (by rw [hEA, dist_comm R A, hAR])
  have hBE : B - E = (1 - r) • (B - A) := by rw [hEdef]; module
  have hEB : E ≠ B := by
    intro h
    have h0 : B - E = 0 := by rw [h, sub_self]
    rw [hBE] at h0
    rcases smul_eq_zero.1 h0 with h3 | h3
    · linarith
    · exact hAB (sub_eq_zero.1 h3).symm
  have hk : -r / (1 - r) * (1 - r) = -r := div_mul_cancel₀ _ (by linarith)
  have hO : A = E + (-r / (1 - r)) • (B - E) := by
    rw [hBE, smul_smul, hk, hEdef]; module
  obtain ⟨H, hH, hdist⟩ := chord hE hB hA hB hEB _ hO (by
    rw [hEA]
    exact pow_le_pow_left₀ ht.le (by rw [dist_comm B A]; exact hlt.le) 2)
  refine ⟨E, H, hE, hH, ?_⟩
  rw [hdist, hEA, dist_comm B A]; ring

/-- euclid-elements-x-14, *Elements* X.14: "If four straight lines are proportional, and the first is greater in
square than the second by the square on a straight line commensurable with itself [in length], the third will also
be greater in square than the fourth by the square on a straight line commensurable with itself [in length]. And,
if the first is greater in square than the second by the square on a straight line incommensurable with itself [in
length], the third will also be greater in square than the fourth by the square on a straight line incommensurable
with itself [in length]." -/
def c17 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a * d = b * c →
    ((∃ x, 0 < x ∧ a ^ 2 = b ^ 2 + x ^ 2 ∧ Comm x a) → ∃ y, 0 < y ∧ c ^ 2 = d ^ 2 + y ^ 2 ∧ Comm y c) ∧
    ((∃ x, 0 < x ∧ a ^ 2 = b ^ 2 + x ^ 2 ∧ ¬ Comm x a) →
      ∃ y, 0 < y ∧ c ^ 2 = d ^ 2 + y ^ 2 ∧ ¬ Comm y c)

theorem c17_true : c17 := by
  intro a b c d ha hb hc hd h
  have hc' : c = c / a * a := by field_simp
  have hd' : d = c / a * b := by
    rw [div_mul_eq_mul_div, eq_div_iff ha.ne']; linear_combination h
  have hk : 0 < c / a := div_pos hc ha
  have key : ∀ x, 0 < x → a ^ 2 = b ^ 2 + x ^ 2 →
      0 < c / a * x ∧ c ^ 2 = d ^ 2 + (c / a * x) ^ 2 ∧ (Comm (c / a * x) c ↔ Comm x a) := by
    intro x hx hxa
    refine ⟨by positivity, ?_, ?_⟩
    · rw [hd', mul_pow, mul_pow]
      conv_lhs => rw [hc', mul_pow, hxa]
      ring
    · rw [comm_iff_rat (by positivity) hc, comm_iff_rat hx ha]
      have : c / a * x / c = x / a := by field_simp
      rw [this]
  constructor
  · rintro ⟨x, hx, hxa, hcm⟩
    obtain ⟨h1, h2, h3⟩ := key x hx hxa
    exact ⟨_, h1, h2, h3.2 hcm⟩
  · rintro ⟨x, hx, hxa, hcm⟩
    obtain ⟨h1, h2, h3⟩ := key x hx hxa
    exact ⟨_, h1, h2, fun h' => hcm (h3.1 h')⟩

private lemma comm_add_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Comm (a + b) a ↔ Comm a b := by
  rw [comm_iff_irr (by positivity) ha, comm_iff_irr ha hb]
  have : (a + b) / a = ((1 : ℚ) : ℝ) + (a / b)⁻¹ := by push_cast; field_simp
  rw [this, irrational_ratCast_add_iff, irrational_inv_iff]

private lemma comm_add_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Comm (a + b) b ↔ Comm a b := by
  rw [comm_iff_irr (by positivity) hb, comm_iff_irr ha hb]
  have : (a + b) / b = a / b + ((1 : ℚ) : ℝ) := by push_cast; field_simp
  rw [this, irrational_add_ratCast_iff]

/-- euclid-elements-x-15, *Elements* X.15: "If two commensurable magnitudes are added together, the whole will also
be commensurable with each of them; and, if the whole is commensurable with one of them, the original magnitudes
will also be commensurable." -/
def c18 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    (Comm a b → Comm (a + b) a ∧ Comm (a + b) b) ∧ (Comm (a + b) a ∨ Comm (a + b) b → Comm a b)

theorem c18_true : c18 := by
  intro a b ha hb
  rw [comm_add_left ha hb, comm_add_right ha hb]
  tauto

/-- euclid-elements-x-16, *Elements* X.16: "If two incommensurable magnitudes are added together, the whole will
also be incommensurable with each of them; and, if the whole is incommensurable with one of them, the original
magnitudes will also be incommensurable." -/
def c19 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    (¬ Comm a b → ¬ Comm (a + b) a ∧ ¬ Comm (a + b) b) ∧
    (¬ Comm (a + b) a ∨ ¬ Comm (a + b) b → ¬ Comm a b)

theorem c19_true : c19 := by
  intro a b ha hb
  rw [comm_add_left ha hb, comm_add_right ha hb]
  tauto

/-- euclid-elements-x-17-lem, *Elements* lemma before X.17: "If to any straight line there is applied a
parallelogram deficient by a square figure, the applied parallelogram is equal to the rectangle contained by the
segments of the straight line resulting from the application." Stated: `C` strictly between `A` and `B`, `CBED` a
square on `CB`, the applied parallelogram `ACDF` (`F - A = D - C`); its area is `AC · CB`. -/
def c20 : Prop :=
  ∀ A B C D E F : Pt, Sbtw ℝ A C B →
    dist C B = dist B E → dist B E = dist E D → dist E D = dist D C →
    ∠ D C B = π / 2 → ∠ C B E = π / 2 → ∠ B E D = π / 2 → ∠ E D C = π / 2 →
    F - A = D - C →
    area (convexHull ℝ {A, C, D, F}) = dist A C * dist C B

theorem c20_true : c20 := by
  intro A B C D E F hS h1 h2 h3 hC _ _ _ hF
  obtain ⟨⟨t, -, hCt⟩, -, hCB⟩ := hS
  have hC0 : C 0 = A 0 + t * (B 0 - A 0) := by rw [← hCt]; simp [AffineMap.lineMap_apply]; ring
  have hC1 : C 1 = A 1 + t * (B 1 - A 1) := by rw [← hCt]; simp [AffineMap.lineMap_apply]; ring
  have ht1 : t ≠ 1 := by rintro rfl; apply hCB; rw [← hCt]; simp
  have hC' := (BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord D C B).1 hC
  have hX : (1 - t) * ((B 0 - A 0) * (D 0 - C 0) + (B 1 - A 1) * (D 1 - C 1)) = 0 := by
    rw [← hC']
    have e0 : B 0 - C 0 = (1 - t) * (B 0 - A 0) := by rw [hC0]; ring
    have e1 : B 1 - C 1 = (1 - t) * (B 1 - A 1) := by rw [hC1]; ring
    rw [e0, e1]; ring
  have hX' := (mul_eq_zero.1 hX).resolve_left (sub_ne_zero.2 (Ne.symm ht1))
  have hperp : (A 0 - C 0) * (D 0 - C 0) + (A 1 - C 1) * (D 1 - C 1) = 0 := by
    have e0 : A 0 - C 0 = -t * (B 0 - A 0) := by rw [hC0]; ring
    have e1 : A 1 - C 1 = -t * (B 1 - A 1) := by rw [hC1]; ring
    rw [e0, e1]; linear_combination (-t) * hX'
  have hF0 : F 0 = A 0 + (D 0 - C 0) := by
    have := congrArg (fun v : Pt => v 0) hF; simp at this; linarith
  have hF1 : F 1 = A 1 + (D 1 - C 1) := by
    have := congrArg (fun v : Pt => v 1) hF; simp at this; linarith
  have hP : ∠ A C D = π / 2 := (BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord A C D).2 hperp
  have hQ : ∠ C D F = π / 2 := by
    rw [BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord, hF0, hF1]
    linear_combination (-1 : ℝ) * hperp
  have hd : dist C D = dist F A := by
    rw [dist_eq_norm F A, hF, ← dist_eq_norm, dist_comm]
  have hset : ({A, C, D, F} : Set Pt) = {C, D, F, A} := by
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hset, BookI.Prop47to48Aux.area_rectangle hd hP hQ, dist_comm C A,
    show dist C D = dist C B by rw [dist_comm, ← h3, ← h2, ← h1]]
  ring

private lemma x17 {a b x : ℝ} (hb : 0 < b) (hab : b < a) (hx : 0 < x) (hxa : x < a)
    (happ : (a - x) * x = b ^ 2 / 4) :
    (Comm (a - x) x ↔ ¬ Irrational (x / a)) ∧
    (∀ y, 0 < y → a ^ 2 = b ^ 2 + y ^ 2 → (Comm y a ↔ ¬ Irrational (x / a))) ∧
    (∃ y, 0 < y ∧ a ^ 2 = b ^ 2 + y ^ 2) := by
  have ha : 0 < a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [comm_iff_irr (by linarith) hx]
    have : (a - x) / x = ((-1 : ℚ) : ℝ) + (x / a)⁻¹ := by push_cast; field_simp; ring
    rw [this, irrational_ratCast_add_iff, irrational_inv_iff]
  · intro y hy hyeq
    have hsq : y ^ 2 = (a - 2 * x) ^ 2 := by linear_combination (-1 : ℝ) * hyeq + 4 * happ
    rw [comm_iff_irr hy ha]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · have : y / a = ((1 : ℚ) : ℝ) + ((-2 : ℚ) : ℝ) * (x / a) := by rw [h]; push_cast; field_simp; ring
      rw [this, irrational_ratCast_add_iff, irrational_ratCast_mul_iff]; norm_num
    · have : y / a = ((-1 : ℚ) : ℝ) + ((2 : ℚ) : ℝ) * (x / a) := by rw [h]; push_cast; field_simp; ring
      rw [this, irrational_ratCast_add_iff, irrational_ratCast_mul_iff]; norm_num
  · have hne : a - 2 * x ≠ 0 := by
      intro h
      have hx2 : x = a / 2 := by linarith
      rw [hx2] at happ
      nlinarith
    refine ⟨|a - 2 * x|, abs_pos.2 hne, ?_⟩
    rw [sq_abs]; linear_combination 4 * happ

/-- euclid-elements-x-17, *Elements* X.17: "If there are two unequal straight lines, and to the greater there is
applied a parallelogram equal to the fourth part of the square on the less and deficient by a square figure, and if
it divides it into parts commensurable in length, then the square on the greater is greater than the square on the
less by the square on a straight line commensurable with the greater in length. And if the square on the greater is
greater than the square on the less by the square on a straight line commensurable with the greater in length, and
there is applied to the greater a parallelogram equal to the fourth part of the square on the less and deficient by
a square figure, then it divides it into parts commensurable in length." Stated with the greater `a`, the less `b`,
and the parts `a - x`, `x` (the applied parallelogram is `(a - x) x` by the preceding lemma). -/
def c21 : Prop :=
  ∀ a b x : ℝ, 0 < b → b < a → 0 < x → x < a → (a - x) * x = b ^ 2 / 4 →
    (Comm (a - x) x → ∃ y, 0 < y ∧ a ^ 2 = b ^ 2 + y ^ 2 ∧ Comm y a) ∧
    ((∃ y, 0 < y ∧ a ^ 2 = b ^ 2 + y ^ 2 ∧ Comm y a) → Comm (a - x) x)

theorem c21_true : c21 := by
  intro a b x hb hab hx hxa happ
  obtain ⟨h1, h2, ⟨y, hy, hyeq⟩⟩ := x17 hb hab hx hxa happ
  refine ⟨fun h => ⟨y, hy, hyeq, (h2 y hy hyeq).2 (h1.1 h)⟩, ?_⟩
  rintro ⟨z, hz, hzeq, hc⟩
  exact h1.2 ((h2 z hz hzeq).1 hc)

/-- euclid-elements-x-18, *Elements* X.18: "If there are two unequal straight lines, and to the greater there is
applied a parallelogram equal to the fourth part of the square on the less and deficient by a square figure, and if
it divides it into parts incommensurable in length, then the square on the greater is greater than the square on
the less by the square on a straight line incommensurable with the greater. And if the square on the greater is
greater than the square on the less by the square on a straight line incommensurable with the greater, and there is
applied to the greater a parallelogram equal to the fourth part of the square on the less and deficient by a square
figure, then it divides it into parts incommensurable in length." -/
def c22 : Prop :=
  ∀ a b x : ℝ, 0 < b → b < a → 0 < x → x < a → (a - x) * x = b ^ 2 / 4 →
    (¬ Comm (a - x) x → ∃ y, 0 < y ∧ a ^ 2 = b ^ 2 + y ^ 2 ∧ ¬ Comm y a) ∧
    ((∃ y, 0 < y ∧ a ^ 2 = b ^ 2 + y ^ 2 ∧ ¬ Comm y a) → ¬ Comm (a - x) x)

theorem c22_true : c22 := by
  intro a b x hb hab hx hxa happ
  obtain ⟨h1, h2, ⟨y, hy, hyeq⟩⟩ := x17 hb hab hx hxa happ
  refine ⟨fun h => ⟨y, hy, hyeq, fun h' => h (h1.2 ((h2 y hy hyeq).1 h'))⟩, ?_⟩
  rintro ⟨z, hz, hzeq, hc⟩ h'
  exact hc ((h2 z hz hzeq).2 (h1.1 h'))

/-- euclid-elements-x-19, *Elements* X.19: "The rectangle contained by rational straight lines commensurable in
length in any of the aforementioned ways is rational." -/
def c23 : Prop :=
  ∀ ρ a b : ℝ, 0 < ρ → 0 < a → 0 < b → RatLine ρ a → RatLine ρ b → Comm a b → RatArea ρ (a * b)

theorem c23_true : c23 := by
  intro ρ a b hρ ha hb h1 h2 h3
  unfold RatLine CommSq at h1 h2; unfold RatArea
  rw [comm_iff_rat (by positivity) (by positivity)] at h2 ⊢
  rw [comm_iff_rat ha hb] at h3
  obtain ⟨q2, h2⟩ := h2; obtain ⟨q3, h3⟩ := h3
  refine ⟨q3 * q2, ?_⟩
  push_cast; rw [← h2, ← h3]; field_simp

/-- euclid-elements-x-20, *Elements* X.20: "If a rational area is applied to a rational straight line, it produces
as breadth a straight line rational and commensurable in length with the straight line to which it is applied." -/
def c24 : Prop :=
  ∀ ρ a w : ℝ, 0 < ρ → 0 < a → 0 < w → RatLine ρ a → RatArea ρ (a * w) → RatLine ρ w ∧ Comm w a

theorem c24_true : c24 := by
  intro ρ a w hρ ha hw h1 h2
  unfold RatLine CommSq at h1 ⊢; unfold RatArea at h2
  rw [comm_iff_rat (by positivity) (by positivity)] at h1 h2 ⊢
  rw [comm_iff_rat hw ha]
  obtain ⟨q1, h1⟩ := h1; obtain ⟨q2, h2⟩ := h2
  refine ⟨⟨(q2 / q1) ^ 2 * q1, ?_⟩, ⟨q2 / q1, ?_⟩⟩
  · push_cast; rw [← h1, ← h2]; field_simp
  · push_cast; rw [← h1, ← h2]; field_simp

/-- euclid-elements-x-21, *Elements* X.21: "The rectangle contained by rational straight lines commensurable in
square only is irrational, and the side of the square equal to it is irrational; let it be called medial." The
naming ("let it be called medial") is a definition, not stated. -/
def c25 : Prop :=
  ∀ ρ a b : ℝ, 0 < ρ → 0 < a → 0 < b → RatLine ρ a → RatLine ρ b → CommSq a b → ¬ Comm a b →
    ¬ RatArea ρ (a * b) ∧ ∀ m : ℝ, 0 < m → m ^ 2 = a * b → ¬ RatLine ρ m

theorem c25_true : c25 := by
  intro ρ a b hρ ha hb _ h2 _ h4
  unfold RatLine CommSq at h2
  rw [comm_iff_rat (by positivity) (by positivity)] at h2
  obtain ⟨q, hq⟩ := h2
  have hq0 : q ≠ 0 := by
    rintro rfl; simp at hq; rcases hq with h | h <;> [exact absurd h (by positivity);
      exact absurd h (by positivity)]
  rw [comm_iff_irr ha hb, not_not] at h4
  have hirr : Irrational (a * b / ρ ^ 2) := by
    have : a * b / ρ ^ 2 = a / b * q := by rw [← hq]; field_simp
    rw [this]; exact h4.mul_ratCast hq0
  have hn : ¬ RatArea ρ (a * b) := by
    unfold RatArea; rw [comm_iff_irr (by positivity) (by positivity), not_not]; exact hirr
  refine ⟨hn, fun m hm hmeq => ?_⟩
  unfold RatLine CommSq; rw [hmeq]; exact hn

end OldestOpen.Listed.r2u09
