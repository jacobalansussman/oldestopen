import Mathlib

/-!
Conventions for this file.
* c33 (Aristoxenus): the fourth in the enharmonic genus is made of three incomposite parts,
  diesis, diesis, ditone. A "species" (arrangement) is a list of the parts, low to high,
  that is a rearrangement (List.Perm) of these three parts.
* c38 (Autolycus): the celestial sphere is centred at the observer in ℝ³; the horizon is the
  plane through the centre orthogonal to `n`; a point `x` is above the earth when `⟪x, n⟫ > 0`.
  The daily revolution is any family of rotations `R t` (linear isometries) about the centre.
  The point diametrically opposite `p` is `-p`. A point "sets" at time `t₀` when it is on the
  horizon then, above it just before and below it just after (for some window); "rises" is the
  reverse.
-/

namespace OldestOpen.Listed.r1u10

/-- The parts of the enharmonic fourth. -/
inductive FourthPart
  | diesis
  | ditone
  deriving DecidableEq

open FourthPart

/-- aristoxenus-elementa-harmonica-b3-species-fourth.
"It must be shown that the fourth has three species: first, that in which the pyknon is at the
bottom; second, that in which a diesis lies on each side of the ditone; third, that in which the
pyknon is at the top of the ditone. That the parts of the fourth cannot be placed relative to
one another in more ways than these is easy to see." -/
def c33 : Prop :=
  (∀ l : List FourthPart, l.Perm [diesis, diesis, ditone] ↔
      l = [diesis, diesis, ditone] ∨ l = [diesis, ditone, diesis] ∨ l = [ditone, diesis, diesis]) ∧
  [diesis, diesis, ditone] ≠ [diesis, ditone, diesis] ∧
  [diesis, diesis, ditone] ≠ [ditone, diesis, diesis] ∧
  [diesis, ditone, diesis] ≠ [ditone, diesis, diesis]

theorem c33_true : c33 := by
  refine ⟨fun l => ⟨fun h => ?_, ?_⟩, by decide, by decide, by decide⟩
  · obtain ⟨a, b, c, rfl⟩ : ∃ a b c, l = [a, b, c] := by
      match l, h.length_eq with
      | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
    revert h
    cases a <;> cases b <;> cases c <;> decide
  · rintro (rfl | rfl | rfl) <;> decide

/-- Three-dimensional space for the celestial sphere. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `p` rises at `t₀` under the motion `R`, horizon normal `n`. -/
def Rises (R : ℝ → E3 ≃ₗᵢ[ℝ] E3) (n p : E3) (t₀ : ℝ) : Prop :=
  @inner ℝ _ _ (R t₀ p) n = 0 ∧ ∃ ε > 0,
    (∀ t, t₀ - ε < t → t < t₀ → @inner ℝ _ _ (R t p) n < 0) ∧
    (∀ t, t₀ < t → t < t₀ + ε → 0 < @inner ℝ _ _ (R t p) n)

/-- `p` sets at `t₀`. -/
def Sets (R : ℝ → E3 ≃ₗᵢ[ℝ] E3) (n p : E3) (t₀ : ℝ) : Prop :=
  @inner ℝ _ _ (R t₀ p) n = 0 ∧ ∃ ε > 0,
    (∀ t, t₀ - ε < t → t < t₀ → 0 < @inner ℝ _ _ (R t p) n) ∧
    (∀ t, t₀ < t → t < t₀ + ε → @inner ℝ _ _ (R t p) n < 0)

/-- autolycus-on-risings-and-settings-i-4-diam.
"Since the stars on the zodiac that are diametrically opposite rise and set in pairs, when A
sets the one diametrically opposite it, Γ, rises." A point of the zodiac: a unit vector
orthogonal to the zodiac's pole `z`. -/
def c38 : Prop :=
  ∀ (R : ℝ → E3 ≃ₗᵢ[ℝ] E3) (n z p : E3) (t₀ : ℝ), ‖p‖ = 1 → @inner ℝ _ _ p z = 0 →
    (Sets R n p t₀ ↔ Rises R n (-p) t₀) ∧ (Rises R n p t₀ ↔ Sets R n (-p) t₀)

theorem c38_true : c38 := by
  intro R n z p t₀ _ _
  have hn : ∀ t, @inner ℝ _ _ (R t (-p)) n = - @inner ℝ _ _ (R t p) n := fun t => by
    rw [map_neg, inner_neg_left]
  simp only [Sets, Rises, hn, neg_eq_zero, neg_lt_zero, neg_pos, and_self]

end OldestOpen.Listed.r1u10
