import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u09, blind statements (Archimedes: Plane Equilibria, Stomachion, Floating Bodies; Heron on
*Plinthides and Cylinders*)

Conventions (not fixed by the rules):
- A "centre of gravity" of a region is its centroid for Lebesgue measure: `cog s = (vol s)⁻¹ • ∫ x in s, x`.
  Magnitudes are bodies: measurable, bounded, of positive measure. Plane figures live in `Pt`, solids in `E3`.
- "Balance at distances reciprocally proportional" (I.7) is read as: the point dividing the line between the two
  centres reciprocally to the magnitudes is the centre of gravity of the two together (disjoint regions).
- A parabola is `{X | ⟪X - V, w⟫² = c ⟪X - V, u⟫}` (vertex `V`, unit axis `u`, unit `w ⊥ u`, parameter `c > 0`),
  parametrised by `pp s = V + (s²/c) u + s w`. The segment on the chord `pp s₁ pp s₂` (`s₁ < s₂`) is the convex
  hull of the arc; its diameter runs from its vertex `pp ((s₁+s₂)/2)` (where the tangent is parallel to the base)
  to the midpoint of the base. The figure inscribed "in the recognised manner" (II.2 def.) at stage `n ≥ 1` is the
  convex hull of the arc points with parameters dividing `[s₁, s₂]` into `2ⁿ` equal parts (each new triangle on
  the same base and with the same height as its remaining segment).
- Similar segments: one is the image of the other by a similarity of the plane.
- A frustum (τόμος) of a parabolic segment is the outer segment less an inner segment on a parallel chord.
- II.1's "areas that can be applied to a given line" is no restriction (every parabolic segment is quadrable).
- Stomachion: the lemma's "right parallelogram" is a square, as the proof assumes ("being supposed equilateral",
  half-right angles); the scribe's "ΓΧ = ΧΒ" in the proof (for ΓΧ = ΧΗ) is a proof step, not part of the claim.
- Floating Bodies: a right-angled conoid is a paraboloid of revolution; a segment is cut off by a plane not
  parallel to the axis; its vertex is the point of contact of the parallel tangent plane, its axis the line from
  the vertex parallel to the conoid's axis to the cutting plane (On Conoids, defs.). Tangent to a parabola: a line
  not parallel to the axis meeting the curve in that one point only.
- Heron I.26: the numbers as transmitted (211875 : 67441, 197888 : 62351); Tannery emends.
-/

namespace OldestOpen.Listed.r3u09.Blind

open EuclideanGeometry MeasureTheory OldestOpen.Euclid Real

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Centre of gravity (centroid) of a region. -/
noncomputable def cog {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
  ((volume s).toReal)⁻¹ • ∫ x in s, x

/-- A magnitude: measurable, bounded, positive measure. -/
def Body {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  MeasurableSet s ∧ Bornology.IsBounded s ∧ 0 < volume s

def Tri (a b c : Pt) : Prop := AffineIndependent ℝ ![a, b, c]

/-- Similar triangles under the correspondence `a ↦ a'`, `b ↦ b'`, `c ↦ c'`. -/
def SimTri (a b c a' b' c' : Pt) : Prop :=
  ∠ b a c = ∠ b' a' c' ∧ ∠ a b c = ∠ a' b' c' ∧ ∠ a c b = ∠ a' c' b'

/-- Points similarly situated (I.11): lines to the equal angles make equal angles with homologous sides. -/
def SimSit (a b c p a' b' c' p' : Pt) : Prop :=
  ∠ p a b = ∠ p' a' b' ∧ ∠ p a c = ∠ p' a' c' ∧ ∠ p b a = ∠ p' b' a' ∧ ∠ p b c = ∠ p' b' c' ∧
    ∠ p c a = ∠ p' c' a' ∧ ∠ p c b = ∠ p' c' b'

/-- Orthonormal pair (axis direction, perpendicular direction). -/
def Frame (u w : Pt) : Prop := ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ inner ℝ u w = 0

/-- Point of the parabola with parameter `s`. -/
noncomputable def pp (V u w : Pt) (c s : ℝ) : Pt := V + (s ^ 2 / c) • u + s • w

/-- The parabola as a set. -/
def parabola (V u w : Pt) (c : ℝ) : Set Pt := {X | inner ℝ (X - V) w ^ 2 = c * inner ℝ (X - V) u}

/-- Parabolic segment on the chord `pp s₁ pp s₂`. -/
noncomputable def pseg (V u w : Pt) (c s₁ s₂ : ℝ) : Set Pt :=
  convexHull ℝ (pp V u w c '' Set.Icc s₁ s₂)

/-- Vertex of the segment. -/
noncomputable def pvert (V u w : Pt) (c s₁ s₂ : ℝ) : Pt := pp V u w c ((s₁ + s₂) / 2)

/-- Midpoint of the base of the segment (other end of the diameter). -/
noncomputable def pmid (V u w : Pt) (c s₁ s₂ : ℝ) : Pt :=
  midpoint ℝ (pp V u w c s₁) (pp V u w c s₂)

/-- `k`-th angle of the stage-`n` figure inscribed in the recognised manner. -/
noncomputable def fpt (V u w : Pt) (c s₁ s₂ : ℝ) (n k : ℕ) : Pt :=
  pp V u w c (s₁ + k * (s₂ - s₁) / 2 ^ n)

/-- The stage-`n` figure inscribed in the recognised manner. -/
noncomputable def pfig (V u w : Pt) (c s₁ s₂ : ℝ) (n : ℕ) : Set Pt :=
  convexHull ℝ (fpt V u w c s₁ s₂ n '' {k | k ≤ 2 ^ n})

/-- A parabolic segment with its data. -/
def PSeg (V u w : Pt) (c s₁ s₂ : ℝ) : Prop := Frame u w ∧ 0 < c ∧ s₁ < s₂

/-- Two plane sets are similar. -/
def Similar (S T : Set Pt) : Prop :=
  ∃ f : Pt → Pt, ∃ k : ℝ, 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧ f '' S = T

/-- Square with vertices `p q r s` in cyclic order. -/
def Square (p q r s : Pt) : Prop :=
  p ≠ q ∧ dist p q = dist q r ∧ dist q r = dist r s ∧ dist r s = dist s p ∧
    ∠ p q r = π / 2 ∧ ∠ q r s = π / 2 ∧ ∠ r s p = π / 2 ∧ ∠ s p q = π / 2

/-- Right-angled conoid (paraboloid of revolution), surface and solid. -/
def conoidSurf (V u : E3) (c : ℝ) : Set E3 :=
  {X | ‖X - V‖ ^ 2 - inner ℝ (X - V) u ^ 2 = c * inner ℝ (X - V) u}

def conoidSolid (V u : E3) (c : ℝ) : Set E3 :=
  {X | ‖X - V‖ ^ 2 - inner ℝ (X - V) u ^ 2 ≤ c * inner ℝ (X - V) u}

/-- Segment cut from the conoid by the plane `⟪X, n⟫ = d`, `⟪n, u⟫ > 0`. -/
def conoidSeg (V u : E3) (c : ℝ) (n : E3) (d : ℝ) : Set E3 :=
  conoidSolid V u c ∩ {X | inner ℝ X n ≤ d}

/-- `T` is the vertex and `B` the foot of the axis of that segment. -/
def SegAxis (V u : E3) (c : ℝ) (n : E3) (d : ℝ) (T B : E3) : Prop :=
  T ∈ conoidSurf V u c ∧ (∀ X ∈ conoidSurf V u c, inner ℝ T n ≤ inner ℝ X n) ∧ inner ℝ T n < d ∧
    (∃ t : ℝ, B = T + t • u) ∧ inner ℝ B n = d

/-! ## Plane Equilibria I -/

/-- `archimedes-on-the-equilibrium-of-planes-i-7`, the independent statement. -/
def c01 : Prop :=
  ∀ (s t : Set Pt) (C : Pt), Body s → Body t → Disjoint s t → Irrational (area s / area t) →
    Sbtw ℝ (cog s) C (cog t) → dist C (cog s) / dist C (cog t) = area t / area s → cog (s ∪ t) = C

/-- `archimedes-on-the-equilibrium-of-planes-i-8`, the independent statement. -/
def c02 : Prop :=
  ∀ W R : Set Pt, Body W → Body R → R ⊆ W → Body (W \ R) → cog R ≠ cog W →
    Sbtw ℝ (cog R) (cog W) (cog (W \ R)) ∧
      dist (cog (W \ R)) (cog W) / dist (cog W) (cog R) = area R / area (W \ R)

/-- `archimedes-on-the-equilibrium-of-planes-i-9`, the independent statement. -/
def c03 : Prop :=
  ∀ a b c : Pt, Tri a b c →
    cog (convexHull ℝ {a, b, c, a - b + c}) ∈ segment ℝ (midpoint ℝ a b) (midpoint ℝ c (a - b + c))

/-- `archimedes-on-the-equilibrium-of-planes-i-10`, the independent statement. -/
def c04 : Prop :=
  ∀ a b c : Pt, Tri a b c →
    cog (convexHull ℝ {a, b, c, a - b + c}) ∈ segment ℝ a c ∧
      cog (convexHull ℝ {a, b, c, a - b + c}) ∈ segment ℝ b (a - b + c)

/-- `archimedes-on-the-equilibrium-of-planes-i-11`, the independent statement. -/
def c05 : Prop :=
  ∀ a b c p a' b' c' p' : Pt, Tri a b c → Tri a' b' c' → SimTri a b c a' b' c' →
    SimSit a b c p a' b' c' p' → p = cog (convexHull ℝ {a, b, c}) → p' = cog (convexHull ℝ {a', b', c'})

/-- `archimedes-on-the-equilibrium-of-planes-i-12`, the independent statement. -/
def c06 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' → SimTri a b c a' b' c' →
    cog (convexHull ℝ {a, b, c}) ∈ segment ℝ a (midpoint ℝ b c) →
    cog (convexHull ℝ {a', b', c'}) ∈ segment ℝ a' (midpoint ℝ b' c')

/-- `archimedes-on-the-equilibrium-of-planes-i-13`, the independent statement. -/
def c07 : Prop :=
  ∀ a b c : Pt, Tri a b c → cog (convexHull ℝ {a, b, c}) ∈ segment ℝ a (midpoint ℝ b c)

/-- `archimedes-on-the-equilibrium-of-planes-i-14`, the independent statement. -/
def c08 : Prop :=
  ∀ a b c : Pt, Tri a b c →
    cog (convexHull ℝ {a, b, c}) ∈ segment ℝ a (midpoint ℝ b c) ∧
      cog (convexHull ℝ {a, b, c}) ∈ segment ℝ b (midpoint ℝ c a) ∧
      cog (convexHull ℝ {a, b, c}) ∈ segment ℝ c (midpoint ℝ a b)

/-- `archimedes-on-the-equilibrium-of-planes-i-15`, the independent statement. -/
def c09 : Prop :=
  ∀ (a b c : Pt) (k : ℝ), Tri a b c → 0 < k → k < 1 →
    let d := a + k • (c - b)
    let G := cog (convexHull ℝ {a, b, c, d})
    G ∈ segment ℝ (midpoint ℝ a d) (midpoint ℝ b c) ∧
      dist (midpoint ℝ a d) G / dist G (midpoint ℝ b c) =
        (2 * dist b c + dist a d) / (2 * dist a d + dist b c)

/-! ## Plane Equilibria II -/

/-- `archimedes-on-the-equilibrium-of-planes-ii-1`, the independent statement. -/
def c10 : Prop :=
  ∀ (V u w : Pt) (c s₁ s₂ : ℝ) (V' u' w' : Pt) (c' t₁ t₂ : ℝ), PSeg V u w c s₁ s₂ → PSeg V' u' w' c' t₁ t₂ →
    let S := pseg V u w c s₁ s₂
    let T := pseg V' u' w' c' t₁ t₂
    Disjoint S T → cog S ≠ cog T →
      Sbtw ℝ (cog S) (cog (S ∪ T)) (cog T) ∧ dist (cog (S ∪ T)) (cog S) / dist (cog (S ∪ T)) (cog T) = area T / area S

/-- `archimedes-on-the-equilibrium-of-planes-ii-2`, the independent statement. -/
def c11 : Prop :=
  ∀ (V u w : Pt) (c s₁ s₂ : ℝ) (n : ℕ), PSeg V u w c s₁ s₂ → 1 ≤ n →
    let N := 2 ^ (n - 1)
    let X := fpt V u w c s₁ s₂ n
    let Y := fun j : ℕ => midpoint ℝ (X (N - j)) (X (N + j))
    ∀ j : ℕ, 1 ≤ j → j ≤ N →
      (∃ r : ℝ, X (N + j) - X (N - j) = r • (X (2 * N) - X 0)) ∧
      Y j ∈ line[ℝ, pvert V u w c s₁ s₂, pmid V u w c s₁ s₂] ∧
      dist (Y (j - 1)) (Y j) = (2 * j - 1) * dist (Y 0) (Y 1)

/-- `archimedes-on-the-equilibrium-of-planes-ii-3`, the independent statement. -/
def c12 : Prop :=
  ∀ (V u w : Pt) (c s₁ s₂ : ℝ) (V' u' w' : Pt) (c' t₁ t₂ : ℝ) (n : ℕ),
    PSeg V u w c s₁ s₂ → PSeg V' u' w' c' t₁ t₂ → 1 ≤ n →
    Similar (pseg V u w c s₁ s₂) (pseg V' u' w' c' t₁ t₂) →
    let G := cog (pfig V u w c s₁ s₂ n)
    let G' := cog (pfig V' u' w' c' t₁ t₂ n)
    let D := pvert V u w c s₁ s₂
    let M := pmid V u w c s₁ s₂
    let D' := pvert V' u' w' c' t₁ t₂
    let M' := pmid V' u' w' c' t₁ t₂
    G ∈ segment ℝ D M ∧ G' ∈ segment ℝ D' M' ∧ dist D G / dist G M = dist D' G' / dist G' M'

/-- `archimedes-on-the-equilibrium-of-planes-ii-4`, the independent statement. -/
def c13 : Prop :=
  ∀ (V u w : Pt) (c s₁ s₂ : ℝ), PSeg V u w c s₁ s₂ →
    cog (pseg V u w c s₁ s₂) ∈ segment ℝ (pvert V u w c s₁ s₂) (pmid V u w c s₁ s₂)

/-- `archimedes-on-the-equilibrium-of-planes-ii-5`, the independent statement. -/
def c14 : Prop :=
  ∀ (V u w : Pt) (c s₁ s₂ : ℝ) (n : ℕ), PSeg V u w c s₁ s₂ → 1 ≤ n →
    dist (pvert V u w c s₁ s₂) (cog (pseg V u w c s₁ s₂)) <
      dist (pvert V u w c s₁ s₂) (cog (pfig V u w c s₁ s₂ n))

/-- `archimedes-on-the-equilibrium-of-planes-ii-6`, the independent statement. -/
def c15 : Prop :=
  ∀ (V u w : Pt) (c s₁ s₂ : ℝ), PSeg V u w c s₁ s₂ → ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, 1 ≤ n ∧ dist (cog (pseg V u w c s₁ s₂)) (cog (pfig V u w c s₁ s₂ n)) < ε

/-- `archimedes-on-the-equilibrium-of-planes-ii-7`, the independent statement. -/
def c16 : Prop :=
  ∀ (V u w : Pt) (c s₁ s₂ : ℝ) (V' u' w' : Pt) (c' t₁ t₂ : ℝ),
    PSeg V u w c s₁ s₂ → PSeg V' u' w' c' t₁ t₂ →
    Similar (pseg V u w c s₁ s₂) (pseg V' u' w' c' t₁ t₂) →
    let G := cog (pseg V u w c s₁ s₂)
    let G' := cog (pseg V' u' w' c' t₁ t₂)
    let D := pvert V u w c s₁ s₂
    let M := pmid V u w c s₁ s₂
    let D' := pvert V' u' w' c' t₁ t₂
    let M' := pmid V' u' w' c' t₁ t₂
    G ∈ segment ℝ D M ∧ G' ∈ segment ℝ D' M' ∧ dist D G / dist G M = dist D' G' / dist G' M'

/-- `archimedes-on-the-equilibrium-of-planes-ii-8`, the independent statement. -/
def c17 : Prop :=
  ∀ (V u w : Pt) (c s₁ s₂ : ℝ), PSeg V u w c s₁ s₂ →
    let G := cog (pseg V u w c s₁ s₂)
    G ∈ segment ℝ (pvert V u w c s₁ s₂) (pmid V u w c s₁ s₂) ∧
      dist (pvert V u w c s₁ s₂) G = 3 / 2 * dist G (pmid V u w c s₁ s₂)

/-- `archimedes-on-the-equilibrium-of-planes-ii-9`, the independent statement. -/
def c18 : Prop :=
  ∀ a b c d x y : ℝ, 0 < d → 0 < c → 0 < b → b < a → a / b = b / c → b / c = c / d → 0 < x → 0 < y →
    d / (a - d) = x / (3 / 5 * (a - c)) →
    (2 * a + 4 * b + 6 * c + 3 * d) / (5 * a + 10 * b + 10 * c + 5 * d) = y / (a - c) →
    x + y = 2 / 5 * a

/-- `archimedes-on-the-equilibrium-of-planes-ii-10`, the independent statement. -/
def c19 : Prop :=
  ∀ (V u w : Pt) (c s₁ s₂ t₁ t₂ : ℝ), PSeg V u w c s₁ s₂ → s₁ < t₁ → t₁ < t₂ → t₂ < s₂ →
    t₁ + t₂ = s₁ + s₂ →
    let F := pseg V u w c s₁ s₂ \ pseg V u w c t₁ t₂
    let M' := pmid V u w c t₁ t₂
    let M := pmid V u w c s₁ s₂
    let b := dist (pp V u w c t₁) (pp V u w c t₂)
    let B := dist (pp V u w c s₁) (pp V u w c s₂)
    let A₁ := AffineMap.lineMap M' M (2 / 5 : ℝ)
    let A₂ := AffineMap.lineMap M' M (3 / 5 : ℝ)
    cog F ∈ segment ℝ A₁ A₂ ∧
      dist A₁ (cog F) / dist (cog F) A₂ = B ^ 2 * (2 * b + B) / (b ^ 2 * (2 * B + b))

/-! ## Heron, Metrica I.26 -/

/-- Archimedes' bounds as transmitted. -/
def c20 : Prop := (211875 : ℝ) / 67441 < Real.pi ∧ Real.pi < 197888 / 62351

/-! ## Stomachion -/

/-- Lemma: square `Γ E Z B`, `K` midpoint of `EZ`, `H = ΓK ∩ BE`; `ΓB > BH`. -/
def c22 : Prop :=
  ∀ Γ B E Z K H : Pt, Γ ≠ B → dist Γ E = dist Γ B → ∠ E Γ B = π / 2 → Z = E + B - Γ →
    K = midpoint ℝ E Z → H ∈ line[ℝ, Γ, K] → H ∈ line[ℝ, B, E] → dist B H < dist Γ B

/-- Corollary: `X` midpoint of `ΓH`. -/
def c23 : Prop :=
  ∀ Γ B E Z K H X : Pt, Γ ≠ B → dist Γ E = dist Γ B → ∠ E Γ B = π / 2 → Z = E + B - Γ →
    K = midpoint ℝ E Z → H ∈ line[ℝ, Γ, K] → H ∈ line[ℝ, B, E] → X = midpoint ℝ Γ H →
    π / 2 < ∠ Γ X B ∧ ∠ B X H < π / 2 ∧ ∠ Γ B H = π / 4

/-- Construction: rectangle `Γ A Δ B` with `ΓA = 2 ΓB`; `ΓZ`, `ZA` are squares. -/
def c24 : Prop :=
  ∀ Γ A B Δ E Z : Pt, Γ ≠ B → ∠ B Γ A = π / 2 → dist Γ A = 2 * dist Γ B → Δ = A + B - Γ →
    E = midpoint ℝ Γ A → Z ∈ line[ℝ, B, Δ] → AffineSubspace.Parallel line[ℝ, E, Z] line[ℝ, B, Γ] →
    Square Γ E Z B ∧ Square E A Δ Z

/-- Triangle `BΓΘ`, `Θ` midpoint of `ΓH`, `H = ΓΔ ∩ BE`. -/
def c25 : Prop :=
  ∀ Γ A B Δ E H Θ : Pt, Γ ≠ B → ∠ B Γ A = π / 2 → dist Γ A = 2 * dist Γ B → Δ = A + B - Γ →
    E = midpoint ℝ Γ A → H ∈ line[ℝ, Γ, Δ] → H ∈ line[ℝ, B, E] → Θ = midpoint ℝ Γ H →
    π / 2 < ∠ Γ Θ B ∧ ∠ Θ Γ B < π / 2 ∧ ∠ Γ B Θ < π / 2

/-! ## Floating Bodies (mathematical claims only) -/

/-- `archimedes-on-floating-bodies-i-1`, the independent statement. -/
def c26 : Prop :=
  ∀ (S : Set E3) (O : E3),
    (∀ P : AffineSubspace ℝ E3, O ∈ P → Module.finrank ℝ P.direction = 2 →
      ∃ r : ℝ, 0 < r ∧ S ∩ P = {X | X ∈ P ∧ dist X O = r}) →
    ∃ r : ℝ, 0 < r ∧ S = Metric.sphere O r

/-- `archimedes-on-floating-bodies-i-8-lem`, the independent statement. -/
def c34 : Prop :=
  ∀ (O₁ O₂ : E3) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → |r₁ - r₂| < dist O₁ O₂ → dist O₁ O₂ < r₁ + r₂ →
    ∃ (C : E3) (ρ : ℝ), 0 < ρ ∧ C ∈ line[ℝ, O₁, O₂] ∧
      Metric.sphere O₁ r₁ ∩ Metric.sphere O₂ r₂ = {X | inner ℝ (X - C) (O₂ - O₁) = 0 ∧ dist X C = ρ}

/-- `archimedes-on-floating-bodies-ii-2-con`, the independent statement. -/
def c39 : Prop :=
  ∀ (V u w : Pt) (c : ℝ), Frame u w → 0 < c →
    ∀ (I J P v : Pt), I ∈ parabola V u w c → J ∈ parabola V u w c → I ≠ J → P ∈ parabola V u w c →
      v ≠ 0 → (¬ ∃ t : ℝ, v = t • u) →
      (∀ X ∈ parabola V u w c, (∃ t : ℝ, X = P + t • v) → X = P) →
      (∃ t : ℝ, J - I = t • v) →
      ∃ t : ℝ, midpoint ℝ I J = P + t • u

/-- `archimedes-on-floating-bodies-ii-2-cg`, the independent statement. -/
def c40 : Prop :=
  ∀ (V u : E3) (c : ℝ) (n : E3) (d : ℝ) (T B : E3), ‖u‖ = 1 → 0 < c → 0 < inner ℝ n u →
    SegAxis V u c n d T B → cog (conoidSeg V u c n d) = T + (2 / 3 : ℝ) • (B - T)

/-- `archimedes-on-floating-bodies-ii-2-rem`, the independent statement. -/
def c41 : Prop :=
  ∀ W R : Set E3, Body W → Body R → R ⊆ W → Body (W \ R) → cog R ≠ cog W →
    Sbtw ℝ (cog R) (cog W) (cog (W \ R))

/-- `archimedes-on-floating-bodies-ii-4-con`, the independent statement. -/
def c44 : Prop :=
  ∀ (V u : E3) (c : ℝ) (n₁ : E3) (d₁ : ℝ) (T₁ B₁ : E3) (n₂ : E3) (d₂ : ℝ) (T₂ B₂ : E3),
    ‖u‖ = 1 → 0 < c → 0 < inner ℝ n₁ u → 0 < inner ℝ n₂ u →
    SegAxis V u c n₁ d₁ T₁ B₁ → SegAxis V u c n₂ d₂ T₂ B₂ →
    (volume (conoidSeg V u c n₁ d₁)).toReal / (volume (conoidSeg V u c n₂ d₂)).toReal =
      dist T₁ B₁ ^ 2 / dist T₂ B₂ ^ 2

end OldestOpen.Listed.r3u09.Blind
