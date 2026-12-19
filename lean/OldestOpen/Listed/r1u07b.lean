import Mathlib

/-!
Aristotle, Physics VI (unit r1u07, half b).
Conventions: a line or a stretch of time is modelled by ℝ. Motion at constant speed `v > 0`
for time `t` covers distance `v * t`, so a distance `d` takes time `d / v`.
In `c37` the atomic hypothesis is modelled by counting atoms with natural numbers.
-/

namespace OldestOpen.Listed.r1u07

/-- `aristotle-physics-mathematical-passages-vi-1-not-next`: For any two reals a < b there is a real c with a < c < b. -/
def c26 : Prop := ∀ a b : ℝ, a < b → ∃ c, a < c ∧ c < b

theorem c26_true : c26 := fun _ _ h => exists_between h

/-- `aristotle-physics-mathematical-passages-vi-2-faster-more`: For constant speeds vA > vB > 0: in equal positive time A goes farther; an equal positive distance takes A less time; and for any t > 0 there is t' with 0 < t' < t in which A goes farther than B goes in t. -/
def c30 : Prop :=
  ∀ vA vB : ℝ, 0 < vB → vB < vA →
    (∀ t : ℝ, 0 < t → vB * t < vA * t) ∧
    (∀ d : ℝ, 0 < d → d / vA < d / vB) ∧
    (∀ t : ℝ, 0 < t → ∃ t', 0 < t' ∧ t' < t ∧ vB * t < vA * t')

theorem c30_true : c30 := by
  intro vA vB hB h
  have hA : 0 < vA := by linarith
  refine ⟨fun t ht => mul_lt_mul_of_pos_right h ht, fun d hd => ?_, fun t ht => ?_⟩
  · apply div_lt_div_of_pos_left <;> linarith
  · have h1 : vB * t / vA < t := by rw [div_lt_iff₀ hA]; nlinarith
    have h0 : 0 < vB * t / vA := div_pos (mul_pos hB ht) hA
    refine ⟨(vB * t / vA + t) / 2, by linarith, by linarith, ?_⟩
    have e : vA * ((vB * t / vA + t) / 2) = (vB * t + vA * t) / 2 := by
      field_simp
    rw [e]; nlinarith

/-- `aristotle-physics-mathematical-passages-vi-2-faster-equal`: For constant speeds vA > vB > 0 and distance d > 0, d/vA < d/vB. -/
def c31 : Prop := ∀ vA vB d : ℝ, 0 < vB → vB < vA → 0 < d → d / vA < d / vB

theorem c31_true : c31 := by
  intro vA vB d hB h hd
  apply div_lt_div_of_pos_left <;> linarith

/-- `aristotle-physics-mathematical-passages-vi-2-zeno-reply`: For L > 0, speed v > 0 and any division of L into infinitely many positive parts a n summing to L, the times a n / v sum to a finite positive total. -/
def c35 : Prop :=
  ∀ L v : ℝ, 0 < L → 0 < v → ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → HasSum a L →
    ∃ T : ℝ, 0 < T ∧ HasSum (fun n => a n / v) T

theorem c35_true : c35 := fun L v hL hv a _ h => ⟨L / v, div_pos hL hv, h.div_const v⟩

/-- `aristotle-physics-mathematical-passages-vi-2-no-atomic`: There is no natural k with 2k = 3 (two slower atoms cannot each take a whole number of the three time atoms). -/
def c37 : Prop := ¬ ∃ k : ℕ, 2 * k = 3

theorem c37_true : c37 := by
  rintro ⟨k, hk⟩
  omega

end OldestOpen.Listed.r1u07
