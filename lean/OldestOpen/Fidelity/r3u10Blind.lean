import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u10, blind statements (Archimedes, Floating Bodies II.10; Sphere and Cylinder I, preface to I.32)

Conventions not fixed by the rules:
- c01-c06 (Floating Bodies II.10) are claims about how a body settles in a fluid: physical, no Lean.
- Plane: `Pt`. `circlePt O r t = O + r (cos t, sin t)`; arc length = variation of this parametrisation.
  `tv O r a b` is the meeting point of the tangents to the circle `(O, r)` at angles `a < b` (`b - a < π`):
  the point at distance `r / cos ((b-a)/2)` on the bisecting ray. A polygon circumscribed about a circle
  ("circumscribed" = its sides touch) is given by its touching angles `φ` in cyclic order, its vertices being
  `tv (φ i) (φ (i+1))`. An inscribed polygon is given by vertex angles in cyclic order.
- Space: `E3`. Surfaces are measured by `μH[2]` (`surf`), solids by Lebesgue measure (`vol`).
  "Equal to a circle of radius ρ" = equal to `circ ρ`, the measure of a flat disc of radius `ρ`;
  "a triangle of base L and height h" = `triStd L h` (a right triangle, all such have one area);
  "a cone of base X and height k" = `coneStd ρ k` for any `ρ` with `circ ρ = X`.
- A right ("isosceles") cone / right cylinder: an orthonormal frame `u, w, n`, base circle centre `O`, radius `r`
  in the plane of `u, w`; apex `O + h n`; cylinder axis `h n`. Side of the cone = distance from apex to the base
  circle; "the perpendicular to a side" = distance to the line of a generator.
- A solid rhombus: two right cones on one base disc with apexes on opposite sides.
- Sphere figures (I.23-32): frame `e, u, w`, centre `c`; the polygon of `4m` sides has vertices at angles
  `kπ/(2m)` from the axis `e` (two vertices on the axis). Inscribed: radius `r`; circumscribed about the great
  circle: radius `r / cos (π/(4m))` (then every side touches the great circle). The figure's surface / solid are the
  sets swept by the half-polygon's sides / the half-polygon region turning about the axis.
- I.2-6 data are magnitudes, not points; for I.3-6 the polygons' vertices are required to be constructible from the
  centre and the points fixing the circle or sector. The polygons are the equal-sided (regular) ones of the proofs.
- c24: the enunciation's written word is "equilateral" cone (side = base diameter); the proof says isosceles.
  Stated as written (R7).
-/

namespace OldestOpen.Listed.r3u10.Blind

open EuclideanGeometry Real MeasureTheory
open OldestOpen.Euclid

/-! ## Plane helpers -/

noncomputable def circlePt (O : Pt) (r t : ℝ) : Pt := O + r • !₂[Real.cos t, Real.sin t]

noncomputable def arcLen (O : Pt) (r a b : ℝ) : ℝ :=
  (eVariationOn (fun t => circlePt O r t) (Set.Icc a b)).toReal

noncomputable def circumference (O : Pt) (r : ℝ) : ℝ := arcLen O r 0 (2 * π)

/-- Meeting point of the tangents at angles `a`, `b`. -/
noncomputable def tv (O : Pt) (r a b : ℝ) : Pt := circlePt O (r / Real.cos ((b - a) / 2)) ((a + b) / 2)

/-- The next angle in cyclic order (the first one plus a turn after the last). -/
noncomputable def nextA {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) : ℝ :=
  φ (finRotate n i) + if (i : ℕ) + 1 = n then 2 * π else 0

def CycIns {n : ℕ} (θ : Fin n → ℝ) : Prop := StrictMono θ ∧ ∀ i j, θ j - θ i < 2 * π

def CycTan {n : ℕ} (φ : Fin n → ℝ) : Prop := CycIns φ ∧ ∀ i, nextA φ i - φ i < π

noncomputable def polyI (O : Pt) (r : ℝ) (n : ℕ) : Set Pt :=
  convexHull ℝ (Set.range fun k : Fin n => circlePt O r (2 * π * (k : ℕ) / n))

noncomputable def polyC (O : Pt) (r : ℝ) (n : ℕ) : Set Pt :=
  convexHull ℝ (Set.range fun k : Fin n => tv O r (2 * π * (k : ℕ) / n) (2 * π * ((k : ℕ) + 1) / n))

noncomputable def sectorReg (O : Pt) (r α : ℝ) : Set Pt :=
  ⋃ t ∈ Set.Icc 0 α, segment ℝ O (circlePt O r t)

/-- Polygon of `n` triangles at `O` with vertices `V 0, …, V n`. -/
noncomputable def fan (O : Pt) (V : ℕ → Pt) (n : ℕ) : Set Pt :=
  ⋃ k ∈ Finset.range n, convexHull ℝ {O, V k, V (k + 1)}

/-- Vertex `k` of the polygon circumscribed about the sector of angle `α` in `n` parts. -/
noncomputable def secW (O : Pt) (r α : ℝ) (n k : ℕ) : Pt :=
  tv O r ((2 * k - 1) * α / (2 * n)) ((2 * k + 1) * α / (2 * n))

/-! ## Space helpers -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def vol (s : Set E3) : ℝ := (volume s).toReal
noncomputable def surf (s : Set E3) : ℝ := (μH[2] s).toReal
noncomputable def ex (i : Fin 3) : E3 := EuclideanSpace.single i 1

def diskStd (ρ : ℝ) : Set E3 := {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2}
noncomputable def circ (ρ : ℝ) : ℝ := surf (diskStd ρ)
noncomputable def triStd (L h : ℝ) : Set E3 := convexHull ℝ {0, L • ex 0, h • ex 1}
noncomputable def coneStd (ρ k : ℝ) : Set E3 := convexHull ℝ (insert (k • ex 2) (diskStd ρ))

noncomputable def bp (O u w : E3) (ρ t : ℝ) : E3 := O + ρ • (Real.cos t • u + Real.sin t • w)
def diskAt (O u w : E3) (ρ : ℝ) : Set E3 := {x | ∃ a b : ℝ, a ^ 2 + b ^ 2 ≤ ρ ^ 2 ∧ x = O + a • u + b • w}
noncomputable def coneLat (V O u w : E3) (ρ : ℝ) : Set E3 := ⋃ t : ℝ, segment ℝ V (bp O u w ρ t)
noncomputable def coneSol (V O u w : E3) (ρ : ℝ) : Set E3 := convexHull ℝ (insert V (diskAt O u w ρ))
noncomputable def cylLat (O u w : E3) (ρ : ℝ) (v : E3) : Set E3 := ⋃ t : ℝ, segment ℝ (bp O u w ρ t) (bp O u w ρ t + v)
noncomputable def tv3 (O u w : E3) (r a b : ℝ) : E3 := bp O u w (r / Real.cos ((b - a) / 2)) ((a + b) / 2)
/-- Distance from `X` to the line `AB`. -/
noncomputable def dLine (X A B : E3) : ℝ := Metric.infDist X (line[ℝ, A, B] : Set E3)
/-- Part of a cone surface below the plane at height `k` along `n` from `O`. -/
noncomputable def frustLat (V O u w n : E3) (ρ k : ℝ) : Set E3 :=
  coneLat V O u w ρ ∩ {x | inner ℝ (x - O) n ≤ k}

/-- Body swept by a profile set (axial, radial coordinates) turning about the axis `c + ℝ e`. -/
def rev (c e u w : E3) (S : Set (ℝ × ℝ)) : Set E3 :=
  {x | ∃ p ∈ S, ∃ s : ℝ, x = c + p.1 • e + p.2 • (Real.cos s • u + Real.sin s • w)}

noncomputable def prof (ρ : ℝ) (m k : ℕ) : ℝ × ℝ :=
  (ρ * Real.cos (k * π / (2 * m)), ρ * Real.sin (k * π / (2 * m)))

noncomputable def figSurf (c e u w : E3) (ρ : ℝ) (m : ℕ) : Set E3 :=
  rev c e u w (⋃ k ∈ Finset.range (2 * m), segment ℝ (prof ρ m k) (prof ρ m (k + 1)))

noncomputable def figSol (c e u w : E3) (ρ : ℝ) (m : ℕ) : Set E3 :=
  rev c e u w (convexHull ℝ (Set.range fun k : Fin (2 * m + 1) => prof ρ m k))

/-- Vertex `k` of the `4m`-gon in the plane of `e, u`. -/
noncomputable def vtx (c e u : E3) (ρ : ℝ) (m : ℕ) (k : ℤ) : E3 :=
  c + (ρ * Real.cos (k * π / (2 * m))) • e + (ρ * Real.sin (k * π / (2 * m))) • u

/-- Sum of the joins of vertices parallel to the chord under two sides (perpendicular to the axis). -/
noncomputable def joinSum (c e u : E3) (ρ : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 (2 * m), dist (vtx c e u ρ m k) (vtx c e u ρ m (-(k : ℤ)))

noncomputable def Rc (r : ℝ) (m : ℕ) : ℝ := r / Real.cos (π / (4 * m))

/-! ## Statements -/

/-- `archimedes-on-the-sphere-and-cylinder-pref-1`, the independent statement. -/
def c07 : Prop :=
  ∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (a x₁ x₂ : ℝ), 0 < a → x₁ < x₂ →
    let A := f !₂[x₁, a * x₁ ^ 2]
    let B := f !₂[x₂, a * x₂ ^ 2]
    let seg := f '' {p : Pt | a * p 0 ^ 2 ≤ p 1 ∧ p 1 ≤ a * (x₁ + x₂) * p 0 - a * x₁ * x₂}
    let ht := sSup ((fun p => Metric.infDist p (line[ℝ, A, B] : Set Pt)) '' seg)
    ∀ C : Pt, Metric.infDist C (line[ℝ, A, B] : Set Pt) = ht →
      area seg = 4 / 3 * area (convexHull ℝ {A, B, C})

/-- `archimedes-on-the-sphere-and-cylinder-pref-2`, the independent statement. -/
def c08 : Prop :=
  (∀ (P : AffineSubspace ℝ E3) (k : ℕ) (T : Fin k → Fin 3 → E3) (V w : E3),
    Module.finrank ℝ P.direction = 2 → (∀ i, AffineIndependent ℝ (T i)) → (∀ i j, T i j ∈ P) →
    V ∉ P → w ∉ P.direction → (∀ p ∈ (P : Set E3), Metric.infDist (p + w) P = Metric.infDist V P) →
    let B := ⋃ i, convexHull ℝ (Set.range (T i))
    3 * vol (⋃ b ∈ B, segment ℝ V b) = vol {x | ∃ b ∈ B, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = b + t • w}) ∧
  (∀ (O u w n : E3) (r h : ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h →
    3 * vol (coneSol (O + h • n) O u w r) =
      vol {x | ∃ b ∈ diskAt O u w r, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = b + t • (h • n)})

/-- `archimedes-on-the-sphere-and-cylinder-post-1`, the independent statement. -/
def c09 : Prop :=
  ∀ (A B : E3) (γ : ℝ → E3), ContinuousOn γ (Set.Icc 0 1) → γ 0 = A → γ 1 = B →
    ENNReal.ofReal (dist A B) ≤ eVariationOn γ (Set.Icc 0 1)

/-- `archimedes-on-the-sphere-and-cylinder-post-2`, the independent statement. -/
def c10 : Prop :=
  ∀ (A B : Pt) (C₁ C₂ : Set Pt), A ≠ B → Convex ℝ C₁ → Convex ℝ C₂ → IsCompact C₁ → IsCompact C₂ →
    (interior C₁).Nonempty → C₁ ⊆ C₂ → C₁ ≠ C₂ →
    C₁ ∩ (line[ℝ, A, B] : Set Pt) = segment ℝ A B → C₂ ∩ (line[ℝ, A, B] : Set Pt) = segment ℝ A B →
    (∀ p ∈ C₂, ∀ q ∈ C₂, ¬ (line[ℝ, A, B]).SOppSide p q) →
    μH[1] (frontier C₁ \ openSegment ℝ A B) < μH[1] (frontier C₂ \ openSegment ℝ A B)

/-- `archimedes-on-the-sphere-and-cylinder-post-3`, the independent statement. -/
def c11 : Prop :=
  ∀ (P : AffineSubspace ℝ E3) (f g : Pt → E3), Module.finrank ℝ P.direction = 2 →
    ContinuousOn f (Metric.closedBall 0 1) → ContinuousOn g (Metric.closedBall 0 1) →
    Set.InjOn g (Metric.closedBall 0 1) → g '' Metric.closedBall 0 1 ⊆ P →
    (∀ x ∈ Metric.sphere (0 : Pt) 1, f x = g x) →
    μH[2] (g '' Metric.closedBall 0 1) ≤ μH[2] (f '' Metric.closedBall 0 1)

/-- `archimedes-on-the-sphere-and-cylinder-post-4`, the independent statement. -/
def c12 : Prop :=
  ∀ (P : AffineSubspace ℝ E3) (C₁ C₂ : Set E3), Module.finrank ℝ P.direction = 2 →
    Convex ℝ C₁ → Convex ℝ C₂ → IsCompact C₁ → IsCompact C₂ → (interior C₁).Nonempty →
    C₁ ⊆ C₂ → C₁ ≠ C₂ → C₁ ∩ (P : Set E3) = C₂ ∩ P → μH[2] (C₁ ∩ (P : Set E3)) ≠ 0 →
    (∀ p ∈ C₂, ∀ q ∈ C₂, ¬ P.SOppSide p q) →
    μH[2] (frontier C₁ \ P) < μH[2] (frontier C₂ \ P)

/-- `archimedes-on-the-sphere-and-cylinder-post-5`, the independent statement. -/
def c13 : Prop := ∀ a b c : ℝ, 0 < b → b < a → 0 < c → ∃ k : ℕ, c < k * (a - b)

/-- `archimedes-on-the-sphere-and-cylinder-post-cor`, the independent statement. -/
def c14 : Prop :=
  ∀ (O : Pt) (r : ℝ) (n : ℕ) (θ : Fin n → ℝ), 0 < r → 3 ≤ n → CycIns θ →
    (∀ i, dist (circlePt O r (θ i)) (circlePt O r (θ (finRotate n i))) < arcLen O r (θ i) (nextA θ i)) ∧
    ∑ i, dist (circlePt O r (θ i)) (circlePt O r (θ (finRotate n i))) < circumference O r

/-- `archimedes-on-the-sphere-and-cylinder-i-1`, the independent statement. -/
def c15 : Prop :=
  ∀ (O : Pt) (r : ℝ) (n : ℕ) (φ : Fin n → ℝ), 0 < r → 3 ≤ n → CycTan φ →
    circumference O r <
      ∑ i, dist (tv O r (φ i) (nextA φ i)) (tv O r (φ (finRotate n i)) (nextA φ (finRotate n i)))

/-- `archimedes-on-the-sphere-and-cylinder-i-2`, the independent statement. -/
def c16 : Prop := ∀ a b : ℝ, 0 < b → b < a → ∃ x y : ℝ, 0 < y ∧ y < x ∧ x / y < a / b

/-- `archimedes-on-the-sphere-and-cylinder-i-3`, the independent statement. -/
def c17 : Prop :=
  ∀ (O : Pt) (r a b : ℝ), 0 < r → 0 < b → b < a →
    ∃ n : ℕ, 3 ≤ n ∧
      (∀ k : ℕ, Constructible {O, circlePt O r 0} (circlePt O r (2 * π * k / n)) ∧
        Constructible {O, circlePt O r 0} (tv O r (2 * π * k / n) (2 * π * (k + 1) / n))) ∧
      dist (tv O r 0 (2 * π / n)) (tv O r (2 * π / n) (2 * π * 2 / n)) /
        dist (circlePt O r 0) (circlePt O r (2 * π / n)) < a / b

/-- `archimedes-on-the-sphere-and-cylinder-i-4`, the independent statement. -/
def c18 : Prop :=
  ∀ (O : Pt) (r α a b : ℝ), 0 < r → 0 < α → α < 2 * π → 0 < b → b < a →
    ∃ n : ℕ, 2 ≤ n ∧ α / n < π ∧
      (∀ k : ℕ, Constructible {O, circlePt O r 0, circlePt O r α} (circlePt O r (k * α / n)) ∧
        Constructible {O, circlePt O r 0, circlePt O r α} (secW O r α n k)) ∧
      dist (secW O r α n 1) (secW O r α n 2) / dist (circlePt O r 0) (circlePt O r (α / n)) < a / b

/-- `archimedes-on-the-sphere-and-cylinder-i-5`, the independent statement. -/
def c19 : Prop :=
  ∀ (O : Pt) (r a b : ℝ), 0 < r → 0 < b → b < a →
    ∃ n : ℕ, 3 ≤ n ∧
      (∀ k : ℕ, Constructible {O, circlePt O r 0} (circlePt O r (2 * π * k / n)) ∧
        Constructible {O, circlePt O r 0} (tv O r (2 * π * k / n) (2 * π * (k + 1) / n))) ∧
      area (polyC O r n) / area (polyI O r n) < a / b

/-- `archimedes-on-the-sphere-and-cylinder-i-6`, the independent statement. -/
def c20 : Prop :=
  ∀ (O : Pt) (r α a b : ℝ), 0 < r → 0 < α → α < 2 * π → 0 < b → b < a →
    ∃ n : ℕ, 1 ≤ n ∧ α / n < π ∧
      (∀ k : ℕ, Constructible {O, circlePt O r 0, circlePt O r α} (circlePt O r (k * α / n)) ∧
        Constructible {O, circlePt O r 0, circlePt O r α} (secW O r α n k)) ∧
      area (fan O (secW O r α n) n) / area (fan O (fun k => circlePt O r (k * α / n)) n) < a / b

/-- `archimedes-on-the-sphere-and-cylinder-i-6-b`, the independent statement. -/
def c21 : Prop :=
  ∀ (O : Pt) (r ε : ℝ), 0 < r → 0 < ε →
    (∀ n₀ : ℕ, 3 ≤ n₀ → ∃ k : ℕ, area (Metric.closedBall O r \ polyI O r (n₀ * 2 ^ k)) < ε) ∧
    (∀ α : ℝ, 0 < α → α < 2 * π → ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ k : ℕ,
      area (sectorReg O r α \ fan O (fun j => circlePt O r (j * α / (n₀ * 2 ^ k))) (n₀ * 2 ^ k)) < ε)

/-- `archimedes-on-the-sphere-and-cylinder-i-7`, the independent statement. -/
def c22 : Prop :=
  ∀ (O u w n : E3) (r h θ₀ : ℝ) (N : ℕ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h → 3 ≤ N →
    let V := O + h • n
    let B := fun k : ℕ => bp O u w r (θ₀ + 2 * π * k / N)
    surf (⋃ k ∈ Finset.range N, convexHull ℝ {V, B k, B (k + 1)}) =
      surf (triStd (N * dist (B 0) (B 1)) (dLine V (B 0) (B 1)))

/-- `archimedes-on-the-sphere-and-cylinder-i-8`, the independent statement. -/
def c23 : Prop :=
  ∀ (O u w n : E3) (r h : ℝ) (N : ℕ) (φ : Fin N → ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h → 3 ≤ N →
    CycTan φ →
    let V := O + h • n
    let Q := fun i : Fin N => tv3 O u w r (φ i) (nextA φ i)
    surf (⋃ i, convexHull ℝ {V, Q i, Q (finRotate N i)}) =
      surf (triStd (∑ i, dist (Q i) (Q (finRotate N i))) (dist V (bp O u w r 0)))

/-- `archimedes-on-the-sphere-and-cylinder-i-9`, the independent statement. -/
def c24 : Prop :=
  ∀ (O u w n : E3) (r h a b : ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h →
    dist (O + h • n) (bp O u w r 0) = 2 * r → a < b → b < a + 2 * π →
    surf (convexHull ℝ {O + h • n, bp O u w r a, bp O u w r b}) <
      surf (⋃ t ∈ Set.Icc a b, segment ℝ (O + h • n) (bp O u w r t))

/-- `archimedes-on-the-sphere-and-cylinder-i-10`, the independent statement. -/
def c25 : Prop :=
  ∀ (O u w n : E3) (r h a b : ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h → a < b → b < a + π →
    let V := O + h • n
    let M := tv3 O u w r a b
    surf (⋃ t ∈ Set.Icc a b, segment ℝ V (bp O u w r t)) <
      surf (convexHull ℝ {V, bp O u w r a, M}) + surf (convexHull ℝ {V, M, bp O u w r b})

/-- `archimedes-on-the-sphere-and-cylinder-i-11`, the independent statement. -/
def c26 : Prop :=
  ∀ (O u w n : E3) (r h a b : ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h → a < b → b < a + 2 * π →
    surf (convexHull ℝ {bp O u w r a, bp O u w r b, bp O u w r b + h • n, bp O u w r a + h • n}) <
      surf (⋃ t ∈ Set.Icc a b, segment ℝ (bp O u w r t) (bp O u w r t + h • n))

/-- `archimedes-on-the-sphere-and-cylinder-i-12`, the independent statement. -/
def c27 : Prop :=
  ∀ (O u w n : E3) (r h a b : ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h → a < b → b < a + π →
    let M := tv3 O u w r a b
    let A := bp O u w r a
    let B := bp O u w r b
    surf (⋃ t ∈ Set.Icc a b, segment ℝ (bp O u w r t) (bp O u w r t + h • n)) <
      surf (convexHull ℝ {A, M, M + h • n, A + h • n}) + surf (convexHull ℝ {M, B, B + h • n, M + h • n})

/-- `archimedes-on-the-sphere-and-cylinder-i-12-cor1`, the independent statement. -/
def c28 : Prop :=
  ∀ (O u w n : E3) (r h : ℝ) (N : ℕ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h → 3 ≤ N →
    let V := O + h • n
    (∀ θ : Fin N → ℝ, CycIns θ →
      surf (⋃ i, convexHull ℝ {V, bp O u w r (θ i), bp O u w r (θ (finRotate N i))}) <
        surf (coneLat V O u w r)) ∧
    (∀ φ : Fin N → ℝ, CycTan φ →
      surf (coneLat V O u w r) <
        surf (⋃ i, convexHull ℝ {V, tv3 O u w r (φ i) (nextA φ i),
          tv3 O u w r (φ (finRotate N i)) (nextA φ (finRotate N i))}))

/-- `archimedes-on-the-sphere-and-cylinder-i-12-cor2`, the independent statement. -/
def c29 : Prop :=
  ∀ (O u w n : E3) (r h : ℝ) (N : ℕ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h → 3 ≤ N →
    let pr := fun (X Y : E3) => convexHull ℝ {X, Y, Y + h • n, X + h • n}
    (∀ θ : Fin N → ℝ, CycIns θ →
      surf (⋃ i, pr (bp O u w r (θ i)) (bp O u w r (θ (finRotate N i)))) < surf (cylLat O u w r (h • n))) ∧
    (∀ φ : Fin N → ℝ, CycTan φ →
      surf (cylLat O u w r (h • n)) <
        surf (⋃ i, pr (tv3 O u w r (φ i) (nextA φ i))
          (tv3 O u w r (φ (finRotate N i)) (nextA φ (finRotate N i)))))

/-- `archimedes-on-the-sphere-and-cylinder-i-13`, the independent statement. -/
def c30 : Prop :=
  ∀ (O u w n : E3) (r h ρ : ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h → 0 < ρ → ρ ^ 2 = h * (2 * r) →
    surf (cylLat O u w r (h • n)) = circ ρ

/-- `archimedes-on-the-sphere-and-cylinder-i-14`, the independent statement. -/
def c31 : Prop :=
  ∀ (O u w n : E3) (r h ρ : ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h → 0 < ρ →
    ρ ^ 2 = dist (O + h • n) (bp O u w r 0) * r → surf (coneLat (O + h • n) O u w r) = circ ρ

/-- `archimedes-on-the-sphere-and-cylinder-i-15`, the independent statement. -/
def c32 : Prop :=
  ∀ (O u w n : E3) (r h : ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h →
    surf (coneLat (O + h • n) O u w r) / surf (diskAt O u w r) = dist (O + h • n) (bp O u w r 0) / r

/-- `archimedes-on-the-sphere-and-cylinder-i-16`, the independent statement. -/
def c33 : Prop :=
  ∀ (O u w n : E3) (r h k ρ : ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < k → k < h → 0 < ρ →
    let r' := r * (h - k) / h
    ρ ^ 2 = dist (bp O u w r 0) (bp (O + k • n) u w r' 0) * (r + r') →
    surf (frustLat (O + h • n) O u w n r k) = circ ρ

/-- `archimedes-on-the-sphere-and-cylinder-i-17`, the independent statement. -/
def c34 : Prop :=
  ∀ (O₁ u₁ w₁ n₁ O₂ u₂ w₂ n₂ : E3) (r₁ h₁ r₂ h₂ : ℝ), Orthonormal ℝ ![u₁, w₁, n₁] →
    Orthonormal ℝ ![u₂, w₂, n₂] → 0 < r₁ → 0 < h₁ → 0 < r₂ → 0 < h₂ →
    surf (coneLat (O₁ + h₁ • n₁) O₁ u₁ w₁ r₁) = surf (diskAt O₂ u₂ w₂ r₂) →
    dLine O₁ (O₁ + h₁ • n₁) (bp O₁ u₁ w₁ r₁ 0) = h₂ →
    vol (coneSol (O₁ + h₁ • n₁) O₁ u₁ w₁ r₁) = vol (coneSol (O₂ + h₂ • n₂) O₂ u₂ w₂ r₂)

/-- `archimedes-on-the-sphere-and-cylinder-i-18`, the independent statement. -/
def c35 : Prop :=
  ∀ (O u w n : E3) (r h₁ h₂ ρ : ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h₁ → 0 < h₂ → 0 < ρ →
    let V₁ := O + h₁ • n
    let V₂ := O - h₂ • n
    circ ρ = surf (coneLat V₁ O u w r) →
    vol (coneSol V₁ O u w r ∪ coneSol V₂ O u w r) = vol (coneStd ρ (dLine V₂ V₁ (bp O u w r 0)))

/-- `archimedes-on-the-sphere-and-cylinder-i-19`, the independent statement. -/
def c36 : Prop :=
  ∀ (O u w n : E3) (r h k ρ : ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < k → k < h → 0 < ρ →
    let V := O + h • n
    let r' := r * (h - k) / h
    circ ρ = surf (frustLat V O u w n r k) →
    vol (coneSol V O u w r \ (coneSol V (O + k • n) u w r' ∪ coneSol O (O + k • n) u w r')) =
      vol (coneStd ρ (dLine O V (bp O u w r 0)))

/-- `archimedes-on-the-sphere-and-cylinder-i-20`, the independent statement. -/
def c37 : Prop :=
  ∀ (O u w n : E3) (r h₁ h₂ k ρ : ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h₂ → 0 < k → k < h₁ → 0 < ρ →
    let V₁ := O + h₁ • n
    let V₂ := O - h₂ • n
    let r' := r * (h₁ - k) / h₁
    circ ρ = surf (frustLat V₁ O u w n r k) →
    vol ((coneSol V₁ O u w r ∪ coneSol V₂ O u w r) \
        (coneSol V₁ (O + k • n) u w r' ∪ coneSol V₂ (O + k • n) u w r')) =
      vol (coneStd ρ (dLine V₂ V₁ (bp O u w r 0)))

/-- `archimedes-on-the-sphere-and-cylinder-i-21`, the independent statement. -/
def c38 : Prop :=
  ∀ (O : Pt) (r θ₀ : ℝ) (m : ℕ), 0 < r → 2 ≤ m →
    let P := fun k : ℕ => circlePt O r (θ₀ + k * π / m)
    (∑ j ∈ Finset.Icc 2 m, dist (P j) (P (2 * m + 2 - j))) / (2 * r) = dist (P 0) (P (m - 1)) / dist (P 0) (P 1)

/-- `archimedes-on-the-sphere-and-cylinder-i-22`, the independent statement. -/
def c39 : Prop :=
  ∀ (O : Pt) (r θ₀ φ : ℝ) (m : ℕ), 0 < r → 0 < φ → φ < π → 1 ≤ m →
    let P := fun k : ℕ => circlePt O r (θ₀ - φ + k * φ / m)
    let D := circlePt O r (θ₀ + π)
    ((∑ k ∈ Finset.Ico 1 m, dist (P k) (P (2 * m - k))) + dist (P 0) (P (2 * m)) / 2) /
        Metric.infDist (P m) (line[ℝ, P 0, P (2 * m)] : Set Pt) = dist D (P (m - 1)) / dist (P 0) (P 1)

/-- `archimedes-on-the-sphere-and-cylinder-i-23`, the independent statement. -/
def c40 : Prop :=
  ∀ (c e u w : E3) (r : ℝ) (m : ℕ), Orthonormal ℝ ![e, u, w] → 0 < r → 1 ≤ m →
    surf (figSurf c e u w r m) < surf (Metric.sphere c r)

/-- `archimedes-on-the-sphere-and-cylinder-i-24`, the independent statement. -/
def c41 : Prop :=
  ∀ (c e u w : E3) (r ρ : ℝ) (m : ℕ), Orthonormal ℝ ![e, u, w] → 0 < r → 1 ≤ m → 0 < ρ →
    ρ ^ 2 = dist (vtx c e u r m 0) (vtx c e u r m 1) * joinSum c e u r m → surf (figSurf c e u w r m) = circ ρ

/-- `archimedes-on-the-sphere-and-cylinder-i-25`, the independent statement. -/
def c42 : Prop :=
  ∀ (c e u w : E3) (r : ℝ) (m : ℕ), Orthonormal ℝ ![e, u, w] → 0 < r → 1 ≤ m →
    surf (figSurf c e u w r m) < 4 * circ r

/-- `archimedes-on-the-sphere-and-cylinder-i-26`, the independent statement. -/
def c43 : Prop :=
  ∀ (c e u w : E3) (r ρ : ℝ) (m : ℕ), Orthonormal ℝ ![e, u, w] → 0 < r → 1 ≤ m → 0 < ρ →
    circ ρ = surf (figSurf c e u w r m) →
    vol (figSol c e u w r m) = vol (coneStd ρ (dLine c (vtx c e u r m 0) (vtx c e u r m 1)))

/-- `archimedes-on-the-sphere-and-cylinder-i-27`, the independent statement. -/
def c44 : Prop :=
  ∀ (c e u w : E3) (r : ℝ) (m : ℕ), Orthonormal ℝ ![e, u, w] → 0 < r → 1 ≤ m →
    vol (figSol c e u w r m) < 4 * vol (coneStd r r)

/-- `archimedes-on-the-sphere-and-cylinder-i-28`, the independent statement. -/
def c45 : Prop :=
  ∀ (c e u w : E3) (r : ℝ) (m : ℕ), Orthonormal ℝ ![e, u, w] → 0 < r → 1 ≤ m →
    surf (Metric.sphere c r) < surf (figSurf c e u w (Rc r m) m)

/-- `archimedes-on-the-sphere-and-cylinder-i-29`, the independent statement. -/
def c46 : Prop :=
  ∀ (c e u w : E3) (r ρ : ℝ) (m : ℕ), Orthonormal ℝ ![e, u, w] → 0 < r → 1 ≤ m → 0 < ρ →
    ρ ^ 2 = dist (vtx c e u (Rc r m) m 0) (vtx c e u (Rc r m) m 1) * joinSum c e u (Rc r m) m →
    surf (figSurf c e u w (Rc r m) m) = circ ρ

/-- `archimedes-on-the-sphere-and-cylinder-i-30`, the independent statement. -/
def c47 : Prop :=
  ∀ (c e u w : E3) (r : ℝ) (m : ℕ), Orthonormal ℝ ![e, u, w] → 0 < r → 1 ≤ m →
    4 * circ r < surf (figSurf c e u w (Rc r m) m)

/-- `archimedes-on-the-sphere-and-cylinder-i-31`, the independent statement. -/
def c48 : Prop :=
  ∀ (c e u w : E3) (r ρ : ℝ) (m : ℕ), Orthonormal ℝ ![e, u, w] → 0 < r → 1 ≤ m → 0 < ρ →
    circ ρ = surf (figSurf c e u w (Rc r m) m) →
    vol (figSol c e u w (Rc r m) m) = vol (coneStd ρ r)

/-- `archimedes-on-the-sphere-and-cylinder-i-31-cor`, the independent statement. -/
def c49 : Prop :=
  ∀ (c e u w : E3) (r : ℝ) (m : ℕ), Orthonormal ℝ ![e, u, w] → 0 < r → 1 ≤ m →
    4 * vol (coneStd r r) < vol (figSol c e u w (Rc r m) m)

/-- `archimedes-on-the-sphere-and-cylinder-i-32`, the independent statement. -/
def c50 : Prop :=
  ∀ (c e u w : E3) (r : ℝ) (m : ℕ), Orthonormal ℝ ![e, u, w] → 0 < r → 1 ≤ m →
    let q := dist (vtx c e u (Rc r m) m 0) (vtx c e u (Rc r m) m 1) / dist (vtx c e u r m 0) (vtx c e u r m 1)
    surf (figSurf c e u w (Rc r m) m) / surf (figSurf c e u w r m) = q ^ 2 ∧
      vol (figSol c e u w (Rc r m) m) / vol (figSol c e u w r m) = q ^ 3

end OldestOpen.Listed.r3u10.Blind
