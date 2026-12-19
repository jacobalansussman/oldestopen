import Mathlib
import OldestOpen.Euclid.BookI

/-!
Unit r2u02, half a: [Aristotle], *On Indivisible Lines*; Crantor (in Plutarch); Euclid's *Conics* (cited by
Archimedes); Euclid's *Data* props. 1–6.

Conventions.
* Plane geometry uses `Pt` and `Constructible` from `OldestOpen.Euclid.Basic`.
* *Indivisible lines* (`c01`, `c03`): a line made of `n` indivisible lines is a length `n * u`, each indivisible of
  length `u > 0`, laid end to end from `0`; "the bisection cuts an indivisible" means the point of bisection lies
  strictly inside one of them.
* Plane, square and cube numbers (`c13`) are as in Euclid VII defs. 16–19: a plane number is a product of two
  numbers (each at least 2), a square a product of a number with itself, a cube `m ^ 3`.
* Parabola (`c15`–`c17`): `parabola O u v` is `{O + t u + t² v}` with `u`, `v` linearly independent (every parabola
  in the plane is of this form, and each such set is a parabola); the diameter (axis) direction is `v`, and "BD
  parallel to the diameter or the diameter itself" says `D = B + r v`. What lies "within" the section is the
  region `{O + t u + s v | t² < s}`. A line through `B` in direction `τ ≠ 0` *touches* the section at `B`
  (Apollonius's definition: it meets the section and, produced, does not fall within it) when `B` is on the
  section and no point `B + s τ` lies within.
* Conic sections (`c18`): an ellipse (circle included) is an affine image `{O + cos θ u + sin θ v}` of the circle,
  within it the image of the open disc; a parabola as above; a hyperbola (one section) is an affine image
  `{O + t u + t⁻¹ v | t > 0}` of a branch of `x y = 1`, within it the image of `{x > 0, x y > 1}`. Touching is
  defined as for the parabola.
* *Data* (`c20`–`c25`): Data def. 1, "given in magnitude are said of figures, lines and angles to which we can
  provide equals"; def. 2, "a ratio is said to be given to which we can provide the same". We take the magnitudes
  to be straight lines and "provide" to mean construct with straightedge and compass from a fixed set `S` of given
  points: a length is `GivenMag S` when it is the distance between two points constructible from `S`, and a ratio
  is `GivenRatio S` when it is the ratio of two positive given lengths.
-/

namespace OldestOpen.Listed.r2u02

open EuclideanGeometry Real
open OldestOpen.Euclid (Pt Constructible)

/-! ### On Indivisible Lines -/

/-- ps-aristotle-on-indivisible-lines-s28 (970a): "Further, if every line except the indivisible one is divided
into equal and unequal parts, [so is] the one of three indivisibles and in general of an odd number, so that the
indivisible is divided." Bisected, a line made of an odd number of equal indivisible lines is cut at a point
strictly inside one of them. -/
def c01 : Prop :=
  ∀ u : ℝ, 0 < u → ∀ n : ℕ, Odd n →
    ∃ k : ℕ, k < n ∧ (k : ℝ) * u < n * u / 2 ∧ n * u / 2 < (k + 1) * u

theorem c01_true : c01 := by
  intro u hu n hn
  obtain ⟨m, rfl⟩ := hn
  refine ⟨m, by omega, ?_, ?_⟩ <;> push_cast <;> nlinarith

/-- ps-aristotle-on-indivisible-lines-s29 (970a): "Likewise also if it is bisected: for every [line] of an odd
number [is cut]. And if not every line is bisected but only the one of an even number, ... the indivisible will be
divided thus too, when the one of an even number is divided into unequal parts." Bisected, a line of an odd number
of indivisibles is cut inside an indivisible; a line of an even number of indivisibles can be divided into unequal
parts at a point inside an indivisible. -/
def c02 : Prop :=
  (∀ (n : ℕ) (u : ℝ), Odd n → 0 < u →
      ∃ k : ℕ, k < n ∧ (k : ℝ) * u < (n : ℝ) * u / 2 ∧ (n : ℝ) * u / 2 < ((k : ℝ) + 1) * u) ∧
  (∀ (n : ℕ) (u : ℝ), Even n → 0 < n → 0 < u →
      ∃ x : ℝ, 0 < x ∧ x < (n : ℝ) * u ∧ x ≠ (n : ℝ) * u / 2 ∧
        ∃ k : ℕ, k < n ∧ (k : ℝ) * u < x ∧ x < ((k : ℝ) + 1) * u)

theorem c02_true : c02 := by
  refine ⟨fun n u hn hu => c01_true u hu n hn, ?_⟩
  intro n u hn hn0 hu
  obtain ⟨m, rfl⟩ := hn
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  refine ⟨u / 2, by positivity, ?_, ?_, 0, hn0, ?_, ?_⟩ <;> push_cast <;> nlinarith

/-- ps-aristotle-on-indivisible-lines-s30 (970a–b): "Again, if what moves traverses, in half the time in which it
traverses the whole, the half, and in less time less than the half, then if the length is composed of an odd number
of indivisibles, the middle indivisible will be cut, since in half the time it traverses the half; for the time and
the line will be divided alike." The point reached at half time lies strictly inside the middle indivisible
(the `k`-th of `2 k + 1`). -/
def c03 : Prop :=
  ∀ u T : ℝ, 0 < u → 0 < T → ∀ n : ℕ, Odd n → ∀ x : ℝ → ℝ,
    x 0 = 0 → x T = n * u → x (T / 2) = x T / 2 → (∀ t, 0 ≤ t → t < T / 2 → x t < x T / 2) →
    ∃ k : ℕ, n = 2 * k + 1 ∧ (k : ℝ) * u < x (T / 2) ∧ x (T / 2) < (k + 1) * u

theorem c03_true : c03 := by
  intro u T hu _ n hn x _ hT hh _
  rw [hh, hT]
  obtain ⟨m, rfl⟩ := hn
  refine ⟨m, rfl, ?_, ?_⟩ <;> push_cast <;> nlinarith

/-! ### Crantor -/

/-- A plane number (Euclid VII def. 16): the product of two numbers. -/
def IsPlane (n : ℕ) : Prop := ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ n = a * b

/-- A cube number (Euclid VII def. 19). -/
def IsCube (n : ℕ) : Prop := ∃ m : ℕ, n = m ^ 3

/-- crantor-commentary-on-the-timaeus-opposites (Plutarch, *De an. procr.* 1022e): "The followers of Crantor are
helped by the positions of the numbers, planes being paired opposite planes, squares opposite squares and cubes
opposite cubes ... placing first the unit, common to both, he takes 8 and next 27." In the two rows of the doubles
`2 ^ k` and the triples `3 ^ k` (`k = 1, 2, 3`), with the unit common to both, opposite terms are both plane or
both not, both square or both not, both cube or both not; the doubles are even and the triples odd (so taken
alternately even and odd), and after the unit come 8 and 27. -/
def c13 : Prop :=
  (2 : ℕ) ^ 0 = 1 ∧ (3 : ℕ) ^ 0 = 1 ∧
  (∀ k ∈ ({1, 2, 3} : Finset ℕ),
    (IsPlane (2 ^ k) ↔ IsPlane (3 ^ k)) ∧ (IsSquare (2 ^ k) ↔ IsSquare (3 ^ k)) ∧
      (IsCube (2 ^ k) ↔ IsCube (3 ^ k))) ∧
  (∀ k ∈ ({1, 2, 3} : Finset ℕ), Even (2 ^ k) ∧ Odd (3 ^ k)) ∧ 2 ^ 3 = 8 ∧ 3 ^ 3 = 27

private lemma not_plane_lt4 {n : ℕ} (hn : n < 4) : ¬ IsPlane n := by
  rintro ⟨a, b, ha, hb, rfl⟩; nlinarith

private lemma not_square {n : ℕ} (h : ∀ r ≤ n, r * r ≠ n) : ¬ IsSquare n := by
  rintro ⟨r, hr⟩
  exact h r (by rw [hr]; exact Nat.le_mul_self r) hr.symm

private lemma not_cube {n : ℕ} (h : ∀ m ≤ n, m ^ 3 ≠ n) : ¬ IsCube n := by
  rintro ⟨m, hm⟩
  exact h m (by rw [hm]; exact Nat.le_self_pow (by norm_num) m) hm.symm

theorem c13_true : c13 := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩
  swap
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> decide
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · refine ⟨iff_of_false (not_plane_lt4 (by norm_num)) (not_plane_lt4 (by norm_num)),
      iff_of_false (not_square (by decide)) (not_square (by decide)),
      iff_of_false (not_cube (by decide)) (not_cube (by decide))⟩
  · refine ⟨iff_of_true ⟨2, 2, by norm_num, by norm_num, by norm_num⟩ ⟨3, 3, by norm_num, by norm_num, by norm_num⟩,
      iff_of_true ⟨2, by norm_num⟩ ⟨3, by norm_num⟩,
      iff_of_false (not_cube (by decide)) (not_cube (by decide))⟩
  · refine ⟨iff_of_true ⟨2, 4, by norm_num, by norm_num, by norm_num⟩ ⟨3, 9, by norm_num, by norm_num, by norm_num⟩,
      iff_of_false (not_square (by decide)) (not_square (by decide)),
      iff_of_true ⟨2, by norm_num⟩ ⟨3, by norm_num⟩⟩

/-! ### Euclid's Conics (cited by Archimedes) -/

/-- The parabola `{O + t u + t² v}` (with `u`, `v` independent). -/
def parabola (O u v : Pt) : Set Pt := {X | ∃ t : ℝ, X = O + t • u + t ^ 2 • v}

/-- The region within the parabola `parabola O u v`. -/
def parabolaWithin (O u v : Pt) : Set Pt := {X | ∃ t s : ℝ, X = O + t • u + s • v ∧ t ^ 2 < s}

/-- The line through `B` in direction `τ` touches the section `K` (with region `I` within it) at `B`: it meets the
section at `B` and, produced either way, does not fall within it. -/
def Touches (K I : Set Pt) (B τ : Pt) : Prop := B ∈ K ∧ τ ≠ 0 ∧ ∀ s : ℝ, B + s • τ ∉ I

/-- euclid-conics-qp-1 (Archimedes, *Quadr. parab.* 1): "If there is a section of a right-angled cone ABΓ, and BΔ
is parallel to the diameter or is itself the diameter, and AΓ is parallel to the line touching the section of the
cone at B, AΔ will be equal to ΔΓ. And if AΔ is equal to ΔΓ, AΓ and the line touching the section of the cone at B
will be parallel." -/
def c15 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] →
  ∀ A B C D τ : Pt, A ∈ parabola O u v → C ∈ parabola O u v → A ≠ C →
    Touches (parabola O u v) (parabolaWithin O u v) B τ → (∃ r : ℝ, D = B + r • v) → D ∈ line[ℝ, A, C] →
    ((∃ k : ℝ, C - A = k • τ) → dist A D = dist D C) ∧ (dist A D = dist D C → ∃ k : ℝ, C - A = k • τ)

/-- euclid-conics-qp-2 (Archimedes, *Quadr. parab.* 2): "If ABΓ is a section of a right-angled cone, BΔ parallel to
the diameter or itself the diameter, AΓ parallel to the line touching the section at B, and EΓ touching the section
of the cone at Γ, BΔ and BE will be equal." (E is where the tangent at Γ meets the line BΔ.) -/
def c16 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] →
  ∀ A B C D E τ σ : Pt, A ∈ parabola O u v → C ∈ parabola O u v → A ≠ C →
    Touches (parabola O u v) (parabolaWithin O u v) B τ → (∃ k : ℝ, C - A = k • τ) →
    (∃ r : ℝ, D = B + r • v) → D ∈ line[ℝ, A, C] →
    Touches (parabola O u v) (parabolaWithin O u v) C σ → (∃ s : ℝ, E = C + s • σ) → (∃ r : ℝ, E = B + r • v) →
    dist B D = dist B E

/-- euclid-conics-qp-3 (Archimedes, *Quadr. parab.* 3): "If ABΓ is a section of a right-angled cone, BΔ parallel to
the diameter or itself the diameter, and some lines AΔ, KZ are drawn parallel to the line touching the section at B,
then as BΔ is to BZ, so in square will AΔ be to KZ." (The text writes "EZ" for the last line; no E is named, and
the line meant is KZ.) -/
def c17 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] →
  ∀ A B D K Z τ : Pt, A ∈ parabola O u v → K ∈ parabola O u v → A ≠ B → K ≠ B →
    Touches (parabola O u v) (parabolaWithin O u v) B τ →
    (∃ r : ℝ, D = B + r • v) → (∃ r : ℝ, Z = B + r • v) →
    (∃ k : ℝ, D - A = k • τ) → (∃ k : ℝ, Z - K = k • τ) →
    dist B D / dist B Z = dist A D ^ 2 / dist K Z ^ 2

/-- `K` is a section of a cone (ellipse, parabola or hyperbola) and `I` the region within it. -/
def ConicSection (K I : Set Pt) : Prop :=
  ∃ O u v : Pt, LinearIndependent ℝ ![u, v] ∧
    ((K = {X | ∃ θ : ℝ, X = O + Real.cos θ • u + Real.sin θ • v} ∧
        I = {X | ∃ x y : ℝ, X = O + x • u + y • v ∧ x ^ 2 + y ^ 2 < 1}) ∨
      (K = parabola O u v ∧ I = parabolaWithin O u v) ∨
      (K = {X | ∃ t : ℝ, 0 < t ∧ X = O + t • u + t⁻¹ • v} ∧
        I = {X | ∃ x y : ℝ, X = O + x • u + y • v ∧ 0 < x ∧ 1 < x * y}))

/-- euclid-conics-con-3a (Archimedes, *Con. et sph.* 3): "If straight lines drawn from the same point touch any
section of a cone, and other straight lines are drawn in the section of the cone parallel to the tangents and cut
one another, the rectangles contained by the segments will have to one another the same ratio as the squares on
the tangents; the rectangle contained by the segments of one line corresponding to the square on the tangent
parallel to it." Tangents `TP`, `TQ` (touching at `P ≠ Q`); chords `A₁A₂ ∥ TP` and `B₁B₂ ∥ TQ` cutting one another at `X` (inside both chords). -/
def c18 : Prop :=
  ∀ K I : Set Pt, ConicSection K I →
  ∀ T P Q A₁ A₂ B₁ B₂ X : Pt, P ≠ Q → T ≠ P → T ≠ Q → Touches K I P (T - P) → Touches K I Q (T - Q) →
    A₁ ∈ K → A₂ ∈ K → A₁ ≠ A₂ → (∃ k : ℝ, A₂ - A₁ = k • (P - T)) →
    B₁ ∈ K → B₂ ∈ K → B₁ ≠ B₂ → (∃ k : ℝ, B₂ - B₁ = k • (Q - T)) →
    Sbtw ℝ A₁ X A₂ → Sbtw ℝ B₁ X B₂ →
    dist X A₁ * dist X A₂ / (dist X B₁ * dist X B₂) = dist T P ^ 2 / dist T Q ^ 2

/-- Signed side of `X` relative to the line from `P` towards `Q` (a cross product). -/
private noncomputable def fdSide (P Q X : Pt) : ℝ :=
  (Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0)

/-- The line `PQ` touches the curve `C` at `P`: near `P` the curve lies on one side of the line. -/
private def fdTangentAt (C : Set Pt) (P Q : Pt) : Prop :=
  P ∈ C ∧ P ≠ Q ∧ ∃ ε > 0,
    (∀ X ∈ C, dist X P < ε → 0 ≤ fdSide P Q X) ∨ (∀ X ∈ C, dist X P < ε → fdSide P Q X ≤ 0)

/-- The parabola with focus `F` and directrix through `D₀` with unit normal `n` (the axis direction). -/
private def fdParabola (F D₀ n : Pt) : Set Pt := {X | dist X F = |inner ℝ (X - D₀) n|}

/-- Data of a genuine parabola. -/
private def fdParData (F D₀ n : Pt) : Prop := ‖n‖ = 1 ∧ inner ℝ (F - D₀) n ≠ 0

/-- `X` lies on the diameter through `B` (the line through `B` parallel to the axis). -/
private def fdOnDiam (n B X : Pt) : Prop := ∃ t : ℝ, X = B + t • n

/-- euclid-conics-con-3b (Archimedes, *Con. et sph.* 3): "Let `N` be to `M` as the square on `AZ` to the square on
`AK`. Then the lines drawn from the section to `ΔZ` parallel to `AE` are equal in square to the rectangles applied
to a line equal to `N`, having as breadth what they cut off from `ΔZ` towards the end `Δ`." Figure (from the
proposition): a parabola with `M` the parameter of the axis (latus rectum, `2 ·` focus–directrix distance), `ΔZ`
the diameter from `Δ`, ordinates parallel to the tangent at `Δ` (the direction `AE`), `AZ` the ordinate from `A`
on the section, `AK` perpendicular to the diameter. Stated in the focus–directrix model. -/
def c19 : Prop :=
  ∀ (F D₀ n Δ Δ' A Z K : Pt) (N : ℝ), fdParData F D₀ n →
    fdTangentAt (fdParabola F D₀ n) Δ Δ' →
    A ∈ fdParabola F D₀ n → fdOnDiam n Δ Z → fdOnDiam n Δ K → A ≠ Z → A ≠ K →
    (∃ s : ℝ, Z - A = s • (Δ' - Δ)) → inner ℝ (A - K) n = 0 →
    0 < N → N * dist A K ^ 2 = (2 * |inner ℝ (F - D₀) n|) * dist A Z ^ 2 →
    ∀ Q V : Pt, Q ∈ fdParabola F D₀ n → fdOnDiam n Δ V → (∃ s : ℝ, V - Q = s • (Δ' - Δ)) →
      dist Q V ^ 2 = N * dist Δ V

private lemma coeff_eq {u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b c d : ℝ}
    (e : a • u + b • v = c • u + d • v) : a = c ∧ b = d := by
  have h0 : (a - c) • u + (b - d) • v = 0 := by
    calc (a - c) • u + (b - d) • v = (a • u + b • v) - (c • u + d • v) := by module
      _ = 0 := by rw [e, sub_self]
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h _ _ h0
  exact ⟨by linarith, by linarith⟩

private lemma decomp {u v : Pt} (h : LinearIndependent ℝ ![u, v]) (x : Pt) :
    ∃ α β : ℝ, x = α • u + β • v := by
  have hs : Submodule.span ℝ (Set.range ![u, v]) = ⊤ :=
    h.span_eq_top_of_card_eq_finrank (by simp)
  have hr : Set.range ![u, v] = {u, v} := by
    ext y
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_insert_iff]
  have hx : x ∈ Submodule.span ℝ ({u, v} : Set Pt) := by rw [← hr, hs]; exact Submodule.mem_top
  obtain ⟨α, β, e⟩ := Submodule.mem_span_pair.1 hx
  exact ⟨α, β, e.symm⟩

/-- The touching line at the point with parameter `b` has direction `u + 2 b v`. -/
private lemma touch_dir {O u v B τ : Pt} (h : LinearIndependent ℝ ![u, v])
    (hT : Touches (parabola O u v) (parabolaWithin O u v) B τ) :
    ∃ b α : ℝ, α ≠ 0 ∧ B = O + b • u + b ^ 2 • v ∧ τ = α • (u + (2 * b) • v) := by
  obtain ⟨⟨b, hB⟩, hτ, hout⟩ := hT
  obtain ⟨α, β, hτe⟩ := decomp h τ
  have hδ : β - 2 * b * α = 0 := by
    by_contra hδ
    have hm : 0 < 2 * α ^ 2 + 1 := by positivity
    have hδ2 : 0 < (β - 2 * b * α) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hδ))
    set s := (β - 2 * b * α) / (2 * α ^ 2 + 1) with hs
    apply hout s
    refine ⟨b + s * α, b ^ 2 + s * β, ?_, ?_⟩
    · rw [hB, hτe]; module
    · have key : s ^ 2 * α ^ 2 < s * (β - 2 * b * α) := by
        rw [← sub_pos]
        have : s * (β - 2 * b * α) - s ^ 2 * α ^ 2 =
            (β - 2 * b * α) ^ 2 * (α ^ 2 + 1) / (2 * α ^ 2 + 1) ^ 2 := by
          have hm' := hm.ne'
          rw [hs]; field_simp; ring
        rw [this]; exact div_pos (mul_pos hδ2 (by positivity)) (by positivity)
      nlinarith [key]
  have hβ : β = 2 * b * α := by linarith
  have hα : α ≠ 0 := by
    rintro rfl; apply hτ; rw [hτe, hβ]; simp
  exact ⟨b, α, hα, hB, by rw [hτe, hβ]; module⟩

private lemma dist_add_smul (B v : Pt) (r : ℝ) : dist B (B + r • v) = |r| * ‖v‖ := by
  rw [dist_eq_norm, show B - (B + r • v) = (-r) • v by module, norm_smul, Real.norm_eq_abs, abs_neg]

theorem c15_true : c15 := by
  intro O u v hli A B C D τ hA hC hAC hT hD hDl
  obtain ⟨b, α, hα, rfl, hτe⟩ := touch_dir hli hT
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨c, rfl⟩ := hC
  obtain ⟨r, hr⟩ := hD
  obtain ⟨ρ, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hDl
  have hac : a ≠ c := by rintro rfl; exact hAC rfl
  have e : (a + ρ * (c - a)) • u + (a ^ 2 + ρ * (c ^ 2 - a ^ 2)) • v = b • u + (b ^ 2 + r) • v := by
    rw [AffineMap.lineMap_apply_module'] at hr
    linear_combination (norm := module) hr
  obtain ⟨hu, -⟩ := coeff_eq hli e
  have hACd : 0 < dist (O + a • u + a ^ 2 • v) (O + c • u + c ^ 2 • v) := dist_pos.2 hAC
  constructor
  · rintro ⟨k, hk⟩
    rw [hτe] at hk
    have e2 : (c - a) • u + (c ^ 2 - a ^ 2) • v = (k * α) • u + (k * α * (2 * b)) • v := by
      linear_combination (norm := module) hk
    obtain ⟨h1, h2⟩ := coeff_eq hli e2
    have h3 : (c - a) * (c + a - 2 * b) = 0 := by linear_combination h2 - 2 * b * h1
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (by linarith : a = c) hac
    have h4 : (c - a) * (2 * ρ - 1) = 0 := by linear_combination 2 * hu - h
    rcases mul_eq_zero.1 h4 with h' | h'
    · exact absurd (by linarith : a = c) hac
    have hρ : ρ = 1 / 2 := by linarith
    rw [dist_left_lineMap, dist_lineMap_right, hρ]; norm_num
  · intro hd
    rw [dist_left_lineMap, dist_lineMap_right] at hd
    have habs : |ρ| = |1 - ρ| := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hd
      exact mul_right_cancel₀ hACd.ne' hd
    have hρ : ρ = 1 / 2 := by
      rcases abs_eq_abs.1 habs with h | h <;> linarith
    have hb : 2 * b = a + c := by rw [hρ] at hu; linarith
    refine ⟨(c - a) / α, ?_⟩
    rw [hτe, smul_smul, div_mul_cancel₀ _ hα, hb]
    module

theorem c16_true : c16 := by
  intro O u v hli A B C D E τ σ hA hC hAC hT hpar hD hDl hTC hE1 hE2
  obtain ⟨b, α, hα, rfl, hτe⟩ := touch_dir hli hT
  obtain ⟨c', γ, hγ, hCe, hσe⟩ := touch_dir hli hTC
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨c, rfl⟩ := hC
  have hcc : c = c' := by
    have e : c • u + c ^ 2 • v = c' • u + c' ^ 2 • v := by
      linear_combination (norm := module) hCe
    exact (coeff_eq hli e).1
  subst c'
  obtain ⟨r, hr⟩ := hD
  obtain ⟨ρ, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hDl
  have hac : a ≠ c := by rintro rfl; exact hAC rfl
  have e : (a + ρ * (c - a)) • u + (a ^ 2 + ρ * (c ^ 2 - a ^ 2)) • v = b • u + (b ^ 2 + r) • v := by
    rw [AffineMap.lineMap_apply_module'] at hr
    linear_combination (norm := module) hr
  obtain ⟨hu, hv⟩ := coeff_eq hli e
  obtain ⟨k, hk⟩ := hpar
  rw [hτe] at hk
  have e2 : (c - a) • u + (c ^ 2 - a ^ 2) • v = (k * α) • u + (k * α * (2 * b)) • v := by
    linear_combination (norm := module) hk
  obtain ⟨h1, h2⟩ := coeff_eq hli e2
  have h3 : (c - a) * (c + a - 2 * b) = 0 := by linear_combination h2 - 2 * b * h1
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd (by linarith : a = c) hac
  have h4 : (c - a) * (2 * ρ - 1) = 0 := by linear_combination 2 * hu - h
  rcases mul_eq_zero.1 h4 with h' | h'
  · exact absurd (by linarith : a = c) hac
  have hρ : ρ = 1 / 2 := by linarith
  have ha : a = 2 * b - c := by linarith
  subst hρ ha
  have hr' : r = (b - c) ^ 2 := by linear_combination -hv
  obtain ⟨s, rfl⟩ := hE1
  obtain ⟨r', hr'e⟩ := hE2
  rw [hσe] at hr'e
  have e3 : (c + s * γ) • u + (c ^ 2 + s * γ * (2 * c)) • v = b • u + (b ^ 2 + r') • v := by
    linear_combination (norm := module) hr'e
  obtain ⟨hu', hv'⟩ := coeff_eq hli e3
  have hr'' : r' = -(b - c) ^ 2 := by linear_combination 2 * c * hu' - hv'
  rw [hr, hσe, hr'e, dist_add_smul, dist_add_smul, hr', hr'', abs_neg]

theorem c17_true : c17 := by
  intro O u v hli A B D K Z τ hA hK hAB hKB hT hD hZ hAD hKZ
  obtain ⟨b, α, hα, rfl, hτe⟩ := touch_dir hli hT
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨κ, rfl⟩ := hK
  obtain ⟨r, rfl⟩ := hD
  obtain ⟨r₂, rfl⟩ := hZ
  obtain ⟨k, hk⟩ := hAD
  obtain ⟨k₂, hk₂⟩ := hKZ
  have hτ0 : τ ≠ 0 := hT.2.1
  have hv0 : v ≠ 0 := by
    intro h; have := LinearIndependent.pair_iff.1 hli 0 1 (by simp [h]); simp at this
  have coeffs : ∀ (x q m : ℝ), O + b • u + b ^ 2 • v + q • v - (O + x • u + x ^ 2 • v) = m • τ →
      b - x = m * α ∧ q = (m * α) ^ 2 := by
    intro x q m hm
    rw [hτe] at hm
    have e : (b - x) • u + (b ^ 2 + q - x ^ 2) • v = (m * α) • u + (m * α * (2 * b)) • v := by
      linear_combination (norm := module) hm
    obtain ⟨h1, h2⟩ := coeff_eq hli e
    refine ⟨h1, ?_⟩
    rw [← h1]; linear_combination h2 - 2 * b * h1
  obtain ⟨h1, hr⟩ := coeffs a r k hk
  obtain ⟨h1', hr₂⟩ := coeffs κ r₂ k₂ hk₂
  have hk₂0 : k₂ ≠ 0 := by
    rintro rfl; apply hKB; have : κ = b := by linarith
    rw [this]
  have hdA : dist (O + a • u + a ^ 2 • v) (O + b • u + b ^ 2 • v + r • v) = |k| * ‖τ‖ := by
    rw [dist_comm, dist_eq_norm, hk, norm_smul, Real.norm_eq_abs]
  have hdK : dist (O + κ • u + κ ^ 2 • v) (O + b • u + b ^ 2 • v + r₂ • v) = |k₂| * ‖τ‖ := by
    rw [dist_comm, dist_eq_norm, hk₂, norm_smul, Real.norm_eq_abs]
  rw [dist_add_smul, dist_add_smul, hdA, hdK, hr, hr₂, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sq_nonneg _)]
  simp only [mul_pow, sq_abs]
  rw [div_eq_div_iff (by simp [hk₂0, hα, hv0]) (by simp [hk₂0, hτ0])]
  ring

/-! ### Euclid's Data -/

/-- A straight line given in magnitude (Data def. 1): one equal to which we can provide, i.e. the distance between
two points constructible from the given points `S`. -/
def GivenMag (S : Set Pt) (x : ℝ) : Prop :=
  ∃ A B : Pt, Constructible S A ∧ Constructible S B ∧ dist A B = x

/-- A given ratio (Data def. 2): one the same as which we can provide, the ratio of two given straight lines. -/
def GivenRatio (S : Set Pt) (r : ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ GivenMag S x ∧ GivenMag S y ∧ r = x / y

/-- euclid-data-prop01: "The ratio of given magnitudes to one another is given." -/
def c20 : Prop :=
  ∀ (S : Set Pt) (a b : ℝ), 0 < a → 0 < b → GivenMag S a → GivenMag S b → GivenRatio S (a / b)

/-- euclid-data-prop02: "If a given magnitude has a given ratio to some other magnitude, that one too is given in
magnitude." -/
def c21 : Prop :=
  ∀ (S : Set Pt) (a b : ℝ), 0 < a → 0 < b → GivenMag S a → GivenRatio S (a / b) → GivenMag S b

/-- euclid-data-prop03: "If any number of given magnitudes are put together, their sum will be given." -/
def c22 : Prop :=
  ∀ (S : Set Pt) (l : List ℝ), l ≠ [] → (∀ x ∈ l, 0 < x ∧ GivenMag S x) → GivenMag S l.sum

/-- euclid-data-prop04: "If a given magnitude is subtracted from a given magnitude, the remainder will be given." -/
def c23 : Prop :=
  ∀ (S : Set Pt) (a c : ℝ), 0 < c → c < a → GivenMag S a → GivenMag S c → GivenMag S (a - c)

/-- euclid-data-prop05: "If a magnitude has a given ratio to some part of itself, it will also have a given ratio
to the remainder." -/
def c24 : Prop :=
  ∀ (S : Set Pt) (x y : ℝ), 0 < y → y < x → GivenRatio S (x / y) → GivenRatio S (x / (x - y))

/-- euclid-data-prop06: "If two magnitudes having a given ratio to one another are put together, the whole will
also have a given ratio to each of them." -/
def c25 : Prop :=
  ∀ (S : Set Pt) (x y : ℝ), 0 < x → 0 < y → GivenRatio S (x / y) →
    GivenRatio S ((x + y) / x) ∧ GivenRatio S ((x + y) / y)

private lemma given_add {S : Set Pt} {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hA : GivenMag S a)
    (hC : GivenMag S c) : GivenMag S (a + c) := by
  obtain ⟨A, B, hA', hB', rfl⟩ := hA
  obtain ⟨C, D, hC', hD', rfl⟩ := hC
  have hAB : A ≠ B := dist_pos.1 ha
  obtain ⟨R, hR, hBR⟩ := OldestOpen.Euclid.BookI.Prop20to23Aux.constructible_transfer hB' hC' hD'
  refine ⟨A, AffineMap.lineMap A B (1 + dist C D / dist A B), hA', ?_, ?_⟩
  · refine Constructible.lineCircle (a := A) (b := B) (c := B) (r := R) hA' hB' hB' hR hAB
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [dist_lineMap_right, dist_comm R B, hBR,
      show (1 : ℝ) - (1 + dist C D / dist A B) = -(dist C D / dist A B) by ring, norm_neg, Real.norm_eq_abs,
      abs_of_pos (div_pos hc ha), div_mul_cancel₀ _ ha.ne']
  · rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_pos (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ ha.ne']

private lemma given_sub {S : Set Pt} {a c : ℝ} (hc : 0 < c) (hlt : c < a) (hA : GivenMag S a)
    (hC : GivenMag S c) : GivenMag S (a - c) := by
  obtain ⟨A, B, hA', hB', rfl⟩ := hA
  obtain ⟨C, D, hC', hD', rfl⟩ := hC
  have ha : 0 < dist A B := hc.trans hlt
  have hAB : A ≠ B := dist_pos.1 ha
  obtain ⟨R, hR, hAR⟩ := OldestOpen.Euclid.BookI.Prop20to23Aux.constructible_transfer hA' hC' hD'
  refine ⟨AffineMap.lineMap A B (dist C D / dist A B), B, ?_, hB', ?_⟩
  · refine Constructible.lineCircle (a := A) (b := B) (c := A) (r := R) hA' hB' hA' hR hAB
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [dist_lineMap_left, dist_comm R A, hAR, Real.norm_eq_abs, abs_of_pos (div_pos hc ha),
      div_mul_cancel₀ _ ha.ne']
  · rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_pos (sub_pos.2 ((div_lt_one ha).2 hlt)), sub_mul, one_mul,
      div_mul_cancel₀ _ ha.ne']

/-- The fourth proportional (Elements VI.12) of given straight lines is given. -/
private lemma given_fourth {S : Set Pt} {a c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hA : GivenMag S a) (hC : GivenMag S c) (hD : GivenMag S d) : GivenMag S (a / c * d) := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hAa⟩ := hA
  obtain ⟨O, P, hO, hP, hOP⟩ := hC
  obtain ⟨D₁, D₂, hD₁, hD₂, hDd⟩ := hD
  have hOPne : O ≠ P := by rintro rfl; rw [dist_self] at hOP; linarith
  obtain ⟨Ra, hRa, hORa⟩ := OldestOpen.Euclid.BookI.Prop20to23Aux.constructible_transfer hO hA₁ hA₂
  obtain ⟨Rd, hRd, hORd⟩ := OldestOpen.Euclid.BookI.Prop20to23Aux.constructible_transfer hO hD₁ hD₂
  rw [hAa] at hORa
  rw [hDd] at hORd
  obtain ⟨w, hw, hwn⟩ := OldestOpen.Euclid.BookI.Prop09to12Aux.exists_apex_vector O P
  have hE := OldestOpen.Euclid.BookI.Prop09to12Aux.constructible_apex hO hP hOPne hw hwn
  set E := midpoint ℝ O P + w with hEdef
  have hun : ‖P - O‖ = c := by rw [← dist_eq_norm, dist_comm, hOP]
  have hw0 : inner ℝ (P - O) w = 0 := by rw [real_inner_comm]; exact hw
  have hwn' : ‖w‖ ^ 2 = 3 / 4 * c ^ 2 := by rw [hwn, hun]
  have hEO : E - O = (1 / 2 : ℝ) • (P - O) + w := by
    rw [hEdef, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hEn : ‖(1 / 2 : ℝ) • (P - O) + w‖ = c := by
    have h2 : ‖(1 / 2 : ℝ) • (P - O) + w‖ ^ 2 = c ^ 2 := by
      rw [norm_add_sq_real, norm_smul, real_inner_smul_left, hw0, hwn', hun, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hc.le).1 h2
  have hOEd : dist O E = c := by rw [dist_comm, dist_eq_norm, hEO, hEn]
  have hOE : O ≠ E := by intro h; rw [h, dist_self] at hOEd; linarith
  set Q := AffineMap.lineMap O P (a / c) with hQdef
  have hQc : Constructible S Q := by
    refine Constructible.lineCircle (a := O) (b := P) (c := O) (r := Ra) hO hP hO hRa hOPne
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [hQdef, dist_lineMap_left, hOP, dist_comm Ra O, hORa, Real.norm_eq_abs, abs_of_pos (div_pos ha hc),
      div_mul_cancel₀ _ hc.ne']
  have hQO : dist Q O = a := by
    rw [hQdef, dist_lineMap_left, hOP, Real.norm_eq_abs, abs_of_pos (div_pos ha hc), div_mul_cancel₀ _ hc.ne']
  set D' := AffineMap.lineMap O E (d / c) with hD'def
  have hD'c : Constructible S D' := by
    refine Constructible.lineCircle (a := O) (b := E) (c := O) (r := Rd) hO hE hO hRd hOE
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [hD'def, dist_lineMap_left, hOEd, dist_comm Rd O, hORd, Real.norm_eq_abs, abs_of_pos (div_pos hd hc),
      div_mul_cancel₀ _ hc.ne']
  have hOD' : dist O D' = d := by
    rw [hD'def, dist_left_lineMap, hOEd, Real.norm_eq_abs, abs_of_pos (div_pos hd hc), div_mul_cancel₀ _ hc.ne']
  have hQv : Q - O = (a / c) • (P - O) := by
    rw [hQdef, AffineMap.lineMap_apply_module', add_sub_cancel_right]
  have hDv : D' - O = (d / c) • ((1 / 2 : ℝ) • (P - O) + w) := by
    rw [hD'def, AffineMap.lineMap_apply_module', add_sub_cancel_right, hEO]
  have hQw : inner ℝ (Q - O) w = 0 := by rw [hQv, real_inner_smul_left, hw0, mul_zero]
  have hDw : inner ℝ (D' - O) w = d / c * (3 / 4 * c ^ 2) := by
    rw [hDv, real_inner_smul_left, inner_add_left, real_inner_smul_left, hw0, real_inner_self_eq_norm_sq, hwn']
    ring
  have hpos : 0 < d / c * (3 / 4 * c ^ 2) := by positivity
  have hQD : Q ≠ D' := by intro h; rw [← h, hQw] at hDw; linarith
  have hD'P : D' ≠ P := by intro h; rw [h, hw0] at hDw; linarith
  have hOD'ne : O ≠ D' := by intro h; rw [← h, dist_self] at hOD'; linarith
  obtain ⟨L₁, hL₁, hQL₁⟩ := OldestOpen.Euclid.BookI.Prop20to23Aux.constructible_transfer hQc hP hD'c
  obtain ⟨L₂, hL₂, hDL₂⟩ := OldestOpen.Euclid.BookI.Prop20to23Aux.constructible_transfer hD'c hP hQc
  have hY : Constructible S (Q + (D' - P)) := by
    refine Constructible.circleCircle hQc hL₁ hD'c hL₂ hQD ?_ ?_
    · rw [dist_comm L₁ Q, hQL₁, dist_eq_norm, dist_eq_norm, show Q + (D' - P) - Q = D' - P by abel,
        norm_sub_rev]
    · rw [dist_comm L₂ D', hDL₂, dist_eq_norm, dist_eq_norm, show Q + (D' - P) - D' = Q - P by abel,
        norm_sub_rev]
  have hQY : Q ≠ Q + (D' - P) := by
    intro h; exact hD'P (by simpa [sub_eq_zero] using h.symm)
  have hne : line[ℝ, O, D'] ≠ line[ℝ, Q, Q + (D' - P)] := by
    intro h
    have hQm : Q ∈ line[ℝ, O, D'] := by rw [h]; exact left_mem_affineSpan_pair ℝ Q _
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hQm
    have h1 : inner ℝ (Q - O) w = t * (d / c * (3 / 4 * c ^ 2)) := by
      rw [← ht, AffineMap.lineMap_apply_module', add_sub_cancel_right, real_inner_smul_left, hDw]
    rw [hQw] at h1
    have ht0 : t = 0 := by
      rcases mul_eq_zero.1 h1.symm with h' | h'
      · exact h'
      · linarith
    rw [ht0, AffineMap.lineMap_apply_zero] at ht
    rw [← ht, dist_self] at hQO
    linarith
  have hX : AffineMap.lineMap O D' (a / c) = AffineMap.lineMap Q (Q + (D' - P)) (a / c) := by
    have hQ' : Q = (a / c) • (P - O) + O := by rw [← hQv]; abel
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', hQ']
    module
  have hXc : Constructible S (AffineMap.lineMap O D' (a / c)) :=
    Constructible.lineLine hO hD'c hQc hY hOD'ne hQY hne (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      (by rw [hX]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _)
  refine ⟨O, _, hO, hXc, ?_⟩
  rw [dist_left_lineMap, hOD', Real.norm_eq_abs, abs_of_pos (div_pos ha hc)]

theorem c20_true : c20 := fun _ a b ha hb hA hB => ⟨a, b, ha, hb, hA, hB, rfl⟩

theorem c21_true : c21 := by
  intro S a b ha hb hA hR
  obtain ⟨x, y, hx, hy, hX, hY, hr⟩ := hR
  have hb' : b = a / x * y := by
    rw [div_eq_div_iff hb.ne' hy.ne'] at hr
    rw [div_mul_eq_mul_div, eq_div_iff hx.ne']
    linear_combination -hr
  rw [hb']
  exact given_fourth ha hx hy hA hX hY

private lemma sum_aux (S : Set Pt) : ∀ l : List ℝ, l ≠ [] → (∀ x ∈ l, 0 < x ∧ GivenMag S x) →
    0 < l.sum ∧ GivenMag S l.sum
  | [], hl, _ => absurd rfl hl
  | [x], _, h => by simpa using h x (by simp)
  | x :: y :: t, _, h => by
    have hx := h x (by simp)
    have ih := sum_aux S (y :: t) (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.sum_cons]
    exact ⟨add_pos hx.1 ih.1, given_add hx.1 ih.1 hx.2 ih.2⟩

theorem c22_true : c22 := fun S l hl h => (sum_aux S l hl h).2

theorem c23_true : c23 := fun _ _ _ hc hlt hA hC => given_sub hc hlt hA hC

theorem c24_true : c24 := by
  intro S x y hy hlt hR
  obtain ⟨p, q, hp, hq, hP, hQ, hr⟩ := hR
  have hx : 0 < x := hy.trans hlt
  rw [div_eq_div_iff hy.ne' hq.ne'] at hr
  have hqp : q < p := by nlinarith
  refine ⟨p, p - q, hp, sub_pos.2 hqp, hP, given_sub hq hqp hP hQ, ?_⟩
  rw [div_eq_div_iff (sub_pos.2 hlt).ne' (sub_pos.2 hqp).ne']
  linear_combination -hr

theorem c25_true : c25 := by
  intro S x y hx hy hR
  obtain ⟨p, q, hp, hq, hP, hQ, hr⟩ := hR
  rw [div_eq_div_iff hy.ne' hq.ne'] at hr
  have hs := given_add hp hq hP hQ
  refine ⟨⟨p + q, p, by positivity, hp, hs, hP, ?_⟩, ⟨p + q, q, by positivity, hq, hs, hQ, ?_⟩⟩
  · rw [div_eq_div_iff hx.ne' hp.ne']; linear_combination -hr
  · rw [div_eq_div_iff hy.ne' hq.ne']; linear_combination hr

end OldestOpen.Listed.r2u02
