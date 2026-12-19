import Mathlib

/-!
Unit r2u05, half b: Euclid, Elements V.1-23 (with the porisms of V.7 and V.19).

Conventions.
* Magnitudes are positive reals (all of one kind, so any two have a ratio).
* "Multiple" follows Def. V.2: the greater measured by the less, i.e. `x = m * y` with a
  whole number `m ≥ 2` (V.6 distinguishes "equal" from "equimultiple", which confirms it).
  "Equimultiples" are multiples by the same `m`.
* "Same ratio" (Def. V.5) is `a / b = c / d`, and "greater ratio" (Def. V.7) is
  `a / b > c / d`; for positive reals these agree with Eudoxus' definitions.
* Componendo (Def. V.14): from `(a + b) : b`, separando (Def. V.15): `a : b`, convertendo
  (Def. V.16): `(a + b) : a`.
* "Any number" of magnitudes: a family indexed by `Fin (n + 1)` (V.1, V.12), or a chain
  `a 0, …, a n` with `n ≥ 2` (V.22).
-/

namespace OldestOpen.Listed.r2u05

/-- `x` is the multiple `m` of `y` (Def. V.2): `m ≥ 2` and `x = m y`. -/
def IsMul (x y : ℝ) (m : ℕ) : Prop := 2 ≤ m ∧ x = m * y

/-- euclid-elements-v-1. "If there be any number of magnitudes whatever which are, respectively,
equimultiples of any magnitudes equal in multitude, then, whatever multiple one of the magnitudes
is of one, that multiple also will all be of all." -/
def c26 : Prop :=
  ∀ (n : ℕ) (a b : Fin (n + 1) → ℝ) (m : ℕ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    (∀ i, IsMul (a i) (b i) m) → IsMul (∑ i, a i) (∑ i, b i) m

theorem c26_true : c26 := by
  intro n a b m _ _ h
  refine ⟨?_, ?_⟩
  · exact (h 0).1
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => (h i).2)

/-- euclid-elements-v-2. "If a first magnitude be the same multiple of a second that a third is
of a fourth, and a fifth also be the same multiple of the second that a sixth is of the fourth,
the sum of the first and fifth will also be the same multiple of the second that the sum of the
third and sixth is of the fourth." -/
def c27 : Prop :=
  ∀ (a b c d e f : ℝ) (m n : ℕ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    IsMul a b m → IsMul c d m → IsMul e b n → IsMul f d n →
    ∃ k, IsMul (a + e) b k ∧ IsMul (c + f) d k

theorem c27_true : c27 := by
  rintro a b c d e f m n - - - - - - ⟨hm, ha⟩ ⟨-, hc⟩ ⟨hn, he⟩ ⟨-, hf⟩
  refine ⟨m + n, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩ <;> push_cast <;> subst_vars <;> ring

/-- euclid-elements-v-3. "If a first magnitude be the same multiple of a second that a third is
of a fourth, and if equimultiples be taken of the first and third, then also ex aequali the
magnitudes taken will be equimultiples respectively, the one of the second and the other of the
fourth." -/
def c28 : Prop :=
  ∀ (a b c d e f : ℝ) (m n : ℕ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    IsMul a b m → IsMul c d m → IsMul e a n → IsMul f c n →
    ∃ k, IsMul e b k ∧ IsMul f d k

theorem c28_true : c28 := by
  rintro a b c d e f m n - - - - - - ⟨hm, ha⟩ ⟨-, hc⟩ ⟨hn, he⟩ ⟨-, hf⟩
  refine ⟨n * m, ⟨by nlinarith, ?_⟩, ⟨by nlinarith, ?_⟩⟩ <;> push_cast <;> subst_vars <;> ring

/-- euclid-elements-v-4. "If a first magnitude have to a second the same ratio as a third to a
fourth, any equimultiples whatever of the first and third will also have the same ratio to any
equimultiples whatever of the second and fourth respectively, taken in corresponding order." -/
def c29 : Prop :=
  ∀ (a b c d : ℝ) (m n : ℕ), 0 < a → 0 < b → 0 < c → 0 < d → 2 ≤ m → 2 ≤ n →
    a / b = c / d → (m * a) / (n * b) = (m * c) / (n * d)

theorem c29_true : c29 := by
  intro a b c d m n _ _ _ _ _ _ h
  rw [mul_div_mul_comm, mul_div_mul_comm, h]

/-- euclid-elements-v-5. "If a magnitude be the same multiple of a magnitude that a part
subtracted is of a part subtracted, the remainder will also be the same multiple of the
remainder that the whole is of the whole." -/
def c30 : Prop :=
  ∀ (a b c d : ℝ) (m : ℕ), 0 < a → 0 < b → 0 < c → 0 < d → c < a → d < b →
    IsMul a b m → IsMul c d m → IsMul (a - c) (b - d) m

theorem c30_true : c30 := by
  rintro a b c d m - - - - - - ⟨hm, ha⟩ ⟨-, hc⟩
  exact ⟨hm, by subst_vars; ring⟩

/-- euclid-elements-v-6. "If two magnitudes be equimultiples of two magnitudes, and any
magnitudes subtracted from them be equimultiples of the same, the remainders also are either
equal to the same or equimultiples of them." -/
def c31 : Prop :=
  ∀ (a b c d e f : ℝ) (m n : ℕ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    c < a → d < b → IsMul a e m → IsMul b f m → IsMul c e n → IsMul d f n →
    (a - c = e ∧ b - d = f) ∨ ∃ k, IsMul (a - c) e k ∧ IsMul (b - d) f k

theorem c31_true : c31 := by
  rintro a b c d e f m n - - - - he - hca - ⟨hm, ha⟩ ⟨-, hb⟩ ⟨hn, hc⟩ ⟨-, hd⟩
  subst ha hb hc hd
  have hnm : n < m := by
    by_contra h
    have : (m : ℝ) ≤ n := by exact_mod_cast not_lt.mp h
    nlinarith
  rcases Nat.lt_or_ge (m - n) 2 with h | h
  · left
    have : (m : ℝ) = n + 1 := by exact_mod_cast (by omega : m = n + 1)
    constructor <;> rw [this] <;> ring
  · right
    refine ⟨m - n, ⟨h, ?_⟩, ⟨h, ?_⟩⟩ <;> rw [Nat.cast_sub hnm.le] <;> ring

/-- euclid-elements-v-7. "Equal magnitudes have to the same the same ratio, as also has the same
to equal magnitudes." -/
def c32 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a = b → a / c = b / c ∧ c / a = c / b

theorem c32_true : c32 := by
  rintro a b c - - - rfl; exact ⟨rfl, rfl⟩

/-- euclid-elements-v-7c. Porism: "From this it is manifest that, if any magnitudes are
proportional, they will also be proportional inversely." -/
def c33 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d → b / a = d / c

theorem c33_true : c33 := by
  intro a b c d _ _ _ _ h
  rw [← inv_div, h, inv_div]

/-- euclid-elements-v-8. "Of unequal magnitudes, the greater has to the same a greater ratio
than the less has; and the same has to the less a greater ratio than it has to the greater." -/
def c34 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → b < a → b / c < a / c ∧ c / a < c / b

theorem c34_true : c34 := by
  intro a b c _ hb hc h
  exact ⟨div_lt_div_of_pos_right h hc, div_lt_div_of_pos_left hc hb h⟩

/-- euclid-elements-v-9. "Magnitudes which have the same ratio to the same are equal to one
another; and magnitudes to which the same has the same ratio are equal." -/
def c35 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (a / c = b / c → a = b) ∧ (c / a = c / b → a = b)

theorem c35_true : c35 := by
  intro a b c ha hb hc
  refine ⟨fun h => ?_, fun h => ?_⟩
  · field_simp at h; linarith
  · rw [div_eq_div_iff ha.ne' hb.ne'] at h; nlinarith

/-- euclid-elements-v-10. "Of magnitudes which have a ratio to the same, that which has a
greater ratio is greater; and that to which the same has a greater ratio is less." -/
def c36 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (b / c < a / c → b < a) ∧ (c / b < c / a → a < b)

theorem c36_true : c36 := by
  intro a b c ha hb hc
  refine ⟨fun h => (div_lt_div_iff_of_pos_right hc).mp h, fun h => ?_⟩
  exact (div_lt_div_iff_of_pos_left hc hb ha).mp h

/-- euclid-elements-v-11. "Ratios which are the same with the same ratio are also the same with
one another." -/
def c37 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = e / f → c / d = e / f → a / b = c / d

theorem c37_true : c37 := by
  intro a b c d e f _ _ _ _ _ _ h1 h2; rw [h1, h2]

/-- euclid-elements-v-12. "If any number of magnitudes be proportional, as one of the
antecedents is to one of the consequents, so will all the antecedents be to all the
consequents." -/
def c38 : Prop :=
  ∀ (n : ℕ) (a b : Fin (n + 1) → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    (∀ i j, a i / b i = a j / b j) → ∀ i, a i / b i = (∑ j, a j) / (∑ j, b j)

theorem c38_true : c38 := by
  intro n a b ha hb h i
  have hs : 0 < ∑ j, b j := Finset.sum_pos (fun j _ => hb j) Finset.univ_nonempty
  have : ∀ j, a j = a i / b i * b j := by
    intro j; rw [h i j]; field_simp [(hb j).ne']
  rw [eq_div_iff hs.ne', Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun j _ => (this j).symm))

/-- euclid-elements-v-13. "If a first magnitude have to a second the same ratio as a third to a
fourth, and the third have to the fourth a greater ratio than a fifth has to a sixth, the first
will also have to the second a greater ratio than the fifth to the sixth." -/
def c39 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = c / d → e / f < c / d → e / f < a / b

theorem c39_true : c39 := by
  intro a b c d e f _ _ _ _ _ _ h1 h2; rwa [h1]

/-- euclid-elements-v-14. "If a first magnitude have to a second the same ratio as a third has
to a fourth, and the first be greater than the third, the second will also be greater than the
fourth; if equal, equal; and if less, less." -/
def c40 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d →
    (c < a → d < b) ∧ (a = c → b = d) ∧ (a < c → b < d)

theorem c40_true : c40 := by
  intro a b c d ha hb hc hd h
  rw [div_eq_div_iff hb.ne' hd.ne'] at h
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · by_contra h2; push_neg at h2; nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]
  · subst h1; exact (mul_left_cancel₀ ha.ne' h).symm
  · by_contra h2; push_neg at h2; nlinarith [mul_le_mul_of_nonneg_left h2 ha.le]

/-- euclid-elements-v-15. "Parts have the same ratio as the same multiples of them taken in
corresponding order." -/
def c41 : Prop :=
  ∀ (a b : ℝ) (m : ℕ), 0 < a → 0 < b → 2 ≤ m → a / b = (m * a) / (m * b)

theorem c41_true : c41 := by
  intro a b m _ _ hm
  have : (m : ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ this]

/-- euclid-elements-v-16. "If four magnitudes be proportional, they will also be proportional
alternately." -/
def c42 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d → a / c = b / d

theorem c42_true : c42 := by
  intro a b c d _ hb hc hd h
  rw [div_eq_div_iff hb.ne' hd.ne'] at h
  rw [div_eq_div_iff hc.ne' hd.ne']; linarith

/-- euclid-elements-v-17. "If magnitudes be proportional componendo, they will also be
proportional separando." -/
def c43 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → (a + b) / b = (c + d) / d → a / b = c / d

theorem c43_true : c43 := by
  intro a b c d _ hb _ hd h
  rw [add_div, add_div, div_self hb.ne', div_self hd.ne'] at h; linarith

/-- euclid-elements-v-18. "If magnitudes be proportional separando, they will also be
proportional componendo." -/
def c44 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d → (a + b) / b = (c + d) / d

theorem c44_true : c44 := by
  intro a b c d _ hb _ hd h
  rw [add_div, add_div, div_self hb.ne', div_self hd.ne', h]

/-- euclid-elements-v-19. "If, as a whole is to a whole, so is a part subtracted to a part
subtracted, the remainder will also be to the remainder as whole to whole." -/
def c45 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → c < a → d < b →
    a / b = c / d → (a - c) / (b - d) = a / b

theorem c45_true : c45 := by
  intro a b c d _ hb _ hd _ hdb h
  rw [div_eq_div_iff hb.ne' hd.ne'] at h
  rw [div_eq_div_iff (by linarith) hb.ne']; linarith

/-- euclid-elements-v-19c. Porism: "From this it is manifest that, if magnitudes be proportional
componendo, they will also be proportional convertendo." -/
def c46 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
    (a + b) / b = (c + d) / d → (a + b) / a = (c + d) / c

theorem c46_true : c46 := by
  intro a b c d ha hb hc hd h
  rw [div_eq_div_iff hb.ne' hd.ne'] at h
  rw [div_eq_div_iff ha.ne' hc.ne']; linarith

/-- euclid-elements-v-20. "If there be three magnitudes, and others equal to them in multitude,
which taken two and two are in the same ratio, and if ex aequali the first be greater than the
third, the fourth will also be greater than the sixth; if equal, equal; and, if less, less." -/
def c47 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = d / e → b / c = e / f →
    (c < a → f < d) ∧ (a = c → d = f) ∧ (a < c → d < f)

/-- euclid-elements-v-21. "If there be three magnitudes, and others equal to them in multitude,
which taken two and two together are in the same ratio, and the proportion of them be
perturbed, then, if ex aequali the first magnitude be greater than the third, the fourth will
also be greater than the sixth; if equal, equal; and if less, less." -/
def c48 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = e / f → b / c = d / e →
    (c < a → f < d) ∧ (a = c → d = f) ∧ (a < c → d < f)

/-- euclid-elements-v-22. "If there be any number of magnitudes whatever, and others equal to
them in multitude, which taken two and two together are in the same ratio, they will also be
in the same ratio ex aequali." -/
def c49 : Prop :=
  ∀ (n : ℕ) (a b : ℕ → ℝ), 2 ≤ n → (∀ i ≤ n, 0 < a i) → (∀ i ≤ n, 0 < b i) →
    (∀ i < n, a i / a (i + 1) = b i / b (i + 1)) → a 0 / a n = b 0 / b n

/-- euclid-elements-v-23. "If there be three magnitudes, and others equal to them in multitude,
which taken two and two together are in the same ratio, and the proportion of them be
perturbed, they will also be in the same ratio ex aequali." -/
def c50 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = e / f → b / c = d / e → a / c = d / f

private lemma exaeq_same {a b c d e f : ℝ} (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (h1 : a / c = d / f) : (c < a → f < d) ∧ (a = c → d = f) ∧ (a < c → d < f) := by
  rw [div_eq_div_iff hc.ne' hf.ne'] at h1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_contra h2; push_neg at h2; nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]
  · subst h; nlinarith [mul_left_cancel₀ hc.ne' (h1.trans (mul_comm d a)).symm]
  · by_contra h2; push_neg at h2; nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]

theorem c50_true : c50 := by
  intro a b c d e f _ hb hc _ he hf h1 h2
  have : a / c = (a / b) * (b / c) := by field_simp
  rw [this, h1, h2]; field_simp

theorem c47_true : c47 := by
  intro a b c d e f _ hb hc _ he hf h1 h2
  apply exaeq_same hb hc he hf
  have : a / c = (a / b) * (b / c) := by field_simp
  rw [this, h1, h2]; field_simp

theorem c48_true : c48 := by
  intro a b c d e f ha hb hc hd he hf h1 h2
  exact exaeq_same hb hc he hf (c50_true a b c d e f ha hb hc hd he hf h1 h2)

theorem c49_true : c49 := by
  intro n a b _ ha hb h
  have key : ∀ k ≤ n, a 0 / a k = b 0 / b k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [div_self (ha 0 (Nat.zero_le _)).ne', div_self (hb 0 (Nat.zero_le _)).ne']
    | succ k ih =>
      intro hk
      have hak := ha k (by omega); have hbk := hb k (by omega)
      have e1 : a 0 / a (k + 1) = a 0 / a k * (a k / a (k + 1)) := by field_simp
      have e2 : b 0 / b (k + 1) = b 0 / b k * (b k / b (k + 1)) := by field_simp
      rw [e1, e2, ih (by omega), h k (by omega)]
  exact key n le_rfl

end OldestOpen.Listed.r2u05
