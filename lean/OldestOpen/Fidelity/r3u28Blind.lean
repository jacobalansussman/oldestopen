import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Theodosius, *Spherics* (unit r3u28): independent statements

Conventions (beyond rules R1–R18):
- Space is `E3 := EuclideanSpace ℝ (Fin 3)`; a sphere is a centre `O` and radius `R > 0`, its surface `OnS O R`.
- A circle on the sphere (`IsCirc`) is the section of the surface by a plane that meets it in more than one point
  (I.1). Its plane is `affineSpan ℝ C`; its centre and radius (`IsCentre`, `Rad`) are those of the section in that
  plane.  A "greatest" circle (`IsGreat`) is one whose radius is not less than that of any circle on the sphere.
- Def. 5: a pole of a circle is a point of the surface from which all lines to the circumference are equal (`Pole`).
- Def. 6 / inclination: the (acute) angle between the lines perpendicular to the common section in each plane, which
  equals the acute angle between the normals (`InclAngle`); "more inclined" = smaller angle, "most upright" = largest.
- Circles "cut" when they are distinct and share two points; "touch" when they share exactly one point; "cut at right
  angles" when, besides, their planes are perpendicular; "parallel" circles are distinct with parallel planes;
  "oblique" (λοξός) great circle: its plane neither parallel to the circle's nor through its poles.
- One circle "bisects" another when their common points are the ends of a diameter of the latter.
- Arcs: `ArcOf C A x y θ` says `A` is an arc of the circle `C` from `x` to `y` with central angle `θ ∈ (0, 2π)`.
  Arcs at most a semicircle of one circle, or of equal circles, are compared by their chords; arcs on the same
  great circle between two parallels likewise.  Similar arcs of parallels in corresponding position are expressed
  by one rotation about the axis carrying the ends of the one to the ends of the other (`IsRot`).
- Spatial constructions (I.20, I.21, II.14, II.15) are stated as existence; the plane constructions I.18, I.19 use
  `Constructible` from a copy in the plane of the distances the proof transfers (R6).
- II.? (c38/c39) the "visible pole" is the pole of the parallels lying in the chosen hemisphere.
- c42: the two contacts are taken in the same segment of the larger parallel (the reading under which the arcs from the
  junctions determine symmetric contacts).  c47–c50: the successive points are taken in one quarter of the oblique
  circle between a node and its contact (R8), as in the figure.
-/

namespace OldestOpen.Listed.r3u28.Blind

open EuclideanGeometry RealInnerProductSpace
open OldestOpen.Euclid (Pt Constructible)

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Inner product. -/
noncomputable def ip (x y : E3) : ℝ := @inner ℝ E3 _ x y

/-- Point of the surface of the sphere. -/
def OnS (O : E3) (R : ℝ) (x : E3) : Prop := dist x O = R

/-- A circle on the sphere: a plane section of the surface with more than one point. -/
def IsCirc (O : E3) (R : ℝ) (C : Set E3) : Prop :=
  ∃ p n : E3, n ≠ 0 ∧ C = {x | OnS O R x ∧ ip (x - p) (n) = 0} ∧ C.Nontrivial

/-- `c` is the centre of the circle `C` (in its plane). -/
def IsCentre (C : Set E3) (c : E3) : Prop := c ∈ affineSpan ℝ C ∧ ∃ r, ∀ x ∈ C, dist x c = r

/-- `r` is the radius of `C`. -/
def Rad (C : Set E3) (r : ℝ) : Prop := ∃ c ∈ affineSpan ℝ C, ∀ x ∈ C, dist x c = r

/-- A greatest circle. -/
def IsGreat (O : E3) (R : ℝ) (C : Set E3) : Prop :=
  IsCirc O R C ∧ ∀ D r s, IsCirc O R D → Rad C r → Rad D s → s ≤ r

/-- Def. 5: pole of a circle on the sphere. -/
def Pole (O : E3) (R : ℝ) (C : Set E3) (P : E3) : Prop := OnS O R P ∧ ∃ d, ∀ x ∈ C, dist P x = d

/-- Direction of the plane of `C`. -/
noncomputable abbrev dir (C : Set E3) : Submodule ℝ E3 := (affineSpan ℝ C).direction

/-- Distance of the plane of `C` from `X`. -/
noncomputable def dPl (X : E3) (C : Set E3) : ℝ :=
  Metric.infDist X ((affineSpan ℝ C : AffineSubspace ℝ E3) : Set E3)

def Normal (C : Set E3) (n : E3) : Prop := n ≠ 0 ∧ ∀ v ∈ dir C, ip (n) (v) = 0

/-- The line `AB` is perpendicular to the plane of `C`. -/
def PerpLine (C : Set E3) (A B : E3) : Prop := A ≠ B ∧ ∀ v ∈ dir C, ip (B - A) (v) = 0

def PlanesPerp (C D : Set E3) : Prop := ∃ n m, Normal C n ∧ Normal D m ∧ ip (n) (m) = 0

def Cuts (C D : Set E3) : Prop := C ≠ D ∧ (C ∩ D).Nontrivial

def CutsPerp (C D : Set E3) : Prop := Cuts C D ∧ PlanesPerp C D

/-- `C` bisects `D`. -/
def Bisects (C D : Set E3) : Prop :=
  ∃ x y, x ≠ y ∧ C ∩ D = {x, y} ∧ ∀ c, IsCentre D c → c = midpoint ℝ x y

/-- `G` passes through the poles of `C`. -/
def ThroughPoles (O : E3) (R : ℝ) (G C : Set E3) : Prop := ∀ P, Pole O R C P → P ∈ G

def Par (C D : Set E3) : Prop := C ≠ D ∧ dir C = dir D

def Touch (C D : Set E3) : Prop := ∃! x, x ∈ C ∩ D

def TouchAt (C D : Set E3) (x : E3) : Prop := x ∈ C ∩ D ∧ ∀ y ∈ C ∩ D, y = x

def Oblique (O : E3) (R : ℝ) (G C : Set E3) : Prop := dir G ≠ dir C ∧ ¬ ThroughPoles O R G C

/-- Acute angle between the planes of `G` and `F`. -/
def InclAngle (G F : Set E3) (a : ℝ) : Prop :=
  ∃ n m, Normal G n ∧ Normal F m ∧ a = Real.arccos (|ip (n) (m)| / (‖n‖ * ‖m‖))

/-- Rotation about the axis with direction `u`. -/
def IsRot (u : E3) (ρ : E3 ≃ₗᵢ[ℝ] E3) : Prop :=
  ρ u = u ∧ LinearMap.det (ρ.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1

/-- Image of a set under the rotation `ρ` about `O`. -/
def RotImg (O : E3) (ρ : E3 ≃ₗᵢ[ℝ] E3) (S : Set E3) : Set E3 := (fun x => O + ρ (x - O)) '' S

/-- Component of `x - O` perpendicular to the axis `OP`. -/
noncomputable def prj (O P x : E3) : E3 := (x - O) - (ip (x - O) (P - O) / ip (P - O) (P - O)) • (P - O)

/-- `x`, `y` lie in the same half-plane bounded by the axis `OP`. -/
def SameHalf (O P x y : E3) : Prop := ∃ t : ℝ, 0 < t ∧ prj O P x = t • prj O P y

/-- Height above the plane through `O` perpendicular to `OP` (scaled). -/
noncomputable def ht (O P x : E3) : ℝ := ip (x - O) (P - O)

noncomputable def circPt (c u v : E3) (r t : ℝ) : E3 := c + (r * Real.cos t) • u + (r * Real.sin t) • v

/-- `A` is an arc of the circle `C` from `x` to `y`, of central angle `θ`. -/
def ArcOf (C A : Set E3) (x y : E3) (θ : ℝ) : Prop :=
  ∃ (c u v : E3) (r a : ℝ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ip (u) (v) = 0 ∧ 0 < r ∧
    C = Set.range (circPt c u v r) ∧ 0 < θ ∧ θ < 2 * Real.pi ∧
    A = circPt c u v r '' Set.Icc a (a + θ) ∧ x = circPt c u v r a ∧ y = circPt c u v r (a + θ)

/-- A circle in space with centre `c`, radius `r`. -/
def Circ3 (C : Set E3) (c : E3) (r : ℝ) : Prop :=
  0 < r ∧ ∃ n : E3, n ≠ 0 ∧ C = {x | dist x c = r ∧ ip (x - c) (n) = 0}

/-- Semicircle `H` of the great circle `G` from `t` to its opposite point. -/
def Semi (O : E3) (G : Set E3) (t : E3) (H : Set E3) : Prop :=
  ∃ w : E3, w ≠ 0 ∧ w ∈ dir G ∧ ip (w) (t - O) = 0 ∧ H = {x | x ∈ G ∧ 0 ≤ ip (x - O) (w)}

/-- Quarter of the great circle `L` from `T` toward a node. -/
def Quarter (O : E3) (L : Set E3) (T w : E3) : Set E3 :=
  {x | x ∈ L ∧ 0 ≤ ip (x - O) (T - O) ∧ 0 ≤ ip (x - O) (w)}

def QOK (O : E3) (L : Set E3) (T w : E3) : Prop := w ≠ 0 ∧ w ∈ dir L ∧ ip (w) (T - O) = 0

/-- A great circle `H` touching `D` at `t`. -/
def TanAt (O : E3) (R : ℝ) (D : Set E3) (t : E3) (H : Set E3) : Prop := IsGreat O R H ∧ TouchAt H D t

/-- Upright segment `S` (arc of the circle `K`, central angle `θ`, radius `s`) on the diameter `dd'` of the circle
`C` (centre `c`, radius `r`), and a point `p` of it nearer the end `d`. -/
def Upright (C K S : Set E3) (c d d' p : E3) (r s θ : ℝ) : Prop :=
  Circ3 C c r ∧ d ∈ C ∧ d' ∈ C ∧ midpoint ℝ d d' = c ∧ (∃ k, Circ3 K k s) ∧ d ∈ K ∧ d' ∈ K ∧
    PlanesPerp C K ∧ ArcOf K S d d' θ ∧ p ∈ S ∧ p ≠ d ∧ dist d p < dist d' p

/-- Segment `S` (at most a semicircle) standing upright on the chord `AB` of the circle `K`, divided at `p`,
the arc toward `B` being the smaller. -/
def Stand (K L S : Set E3) (k A B p : E3) (r θ : ℝ) : Prop :=
  Circ3 K k r ∧ A ∈ K ∧ B ∈ K ∧ A ≠ B ∧ PlanesPerp K L ∧ ArcOf L S A B θ ∧ θ ≤ Real.pi ∧
    p ∈ S ∧ p ≠ A ∧ p ≠ B ∧ dist p B < dist p A

/-! ## Statements -/

/-- I.6 (converse): greatest circles pass through the centre; equal ones equally distant, smaller farther. -/
def c01 : Prop := ∀ (O : E3) (R : ℝ), 0 < R →
  (∀ C, IsGreat O R C → O ∈ affineSpan ℝ C) ∧
  (∀ C D r s, IsCirc O R C → IsCirc O R D → ¬ IsGreat O R C → ¬ IsGreat O R D → Rad C r → Rad D s →
    (r = s → dPl O C = dPl O D) ∧ (r < s → dPl O D < dPl O C))

/-- I.7. -/
def c02 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C c, IsCirc O R C → IsCentre C c → c ≠ O → PerpLine C O c

/-- I.8: the normal through the centre meets the surface at poles. -/
def c03 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C n, IsCirc O R C → Normal C n →
  ∀ t : ℝ, OnS O R (O + t • n) → Pole O R C (O + t • n)

/-- I.9. -/
def c04 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C P F, IsCirc O R C → Pole O R C P →
  F ∈ affineSpan ℝ C → PerpLine C P F →
  IsCentre C F ∧ ∃ Q, Q ≠ P ∧ Pole O R C Q ∧ Q ∈ line[ℝ, P, F]

/-- I.10. -/
def c05 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C P Q, IsCirc O R C → Pole O R C P → Pole O R C Q → P ≠ Q →
  PerpLine C P Q ∧ (∀ c, IsCentre C c → c ∈ line[ℝ, P, Q]) ∧ O ∈ line[ℝ, P, Q]

/-- I.11. -/
def c06 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C D, IsGreat O R C → IsGreat O R D → C ≠ D →
  Bisects C D ∧ Bisects D C

/-- I.12. -/
def c07 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C D, IsCirc O R C → IsCirc O R D →
  Bisects C D → Bisects D C → IsGreat O R C ∧ IsGreat O R D

/-- I.13. -/
def c08 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C, IsGreat O R G → IsCirc O R C → CutsPerp G C →
  Bisects G C ∧ ThroughPoles O R G C

/-- I.14. -/
def c09 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C, IsGreat O R G → IsCirc O R C → ¬ IsGreat O R C →
  Bisects G C → CutsPerp G C ∧ ThroughPoles O R G C

/-- I.15. -/
def c10 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C, IsGreat O R G → IsCirc O R C → Cuts G C →
  ThroughPoles O R G C → Bisects G C ∧ CutsPerp G C

/-- I.16: the line from the pole of a great circle equals the side of the inscribed square. -/
def c11 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G P r, IsGreat O R G → Pole O R G P → Rad G r →
  ∀ x ∈ G, dist P x = Real.sqrt 2 * r

/-- I.17. -/
def c12 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C P G r, IsCirc O R C → Pole O R C P → IsGreat O R G →
  Rad G r → (∀ x ∈ C, dist P x = Real.sqrt 2 * r) → IsGreat O R C

/-- I.18: set out a line equal to the diameter of a given circle (from three of its points, transferred). -/
def c13 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C r (A B Γ : E3), IsCirc O R C → Rad C r →
  A ∈ C → B ∈ C → Γ ∈ C → A ≠ B → B ≠ Γ → A ≠ Γ →
  ∀ a b g : Pt, dist a b = dist A B → dist b g = dist B Γ → dist a g = dist A Γ →
  ∃ x y, Constructible {a, b, g} x ∧ Constructible {a, b, g} y ∧ dist x y = 2 * r

/-- I.19: set out a line equal to the diameter of the sphere. -/
def c14 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ A B : E3, OnS O R A → OnS O R B → A ≠ B →
  B ≠ (2 : ℝ) • O - A → ∀ r, Rad {x | OnS O R x ∧ dist A x = dist A B} r →
  ∀ e f g : Pt, dist e f = dist A B → dist e g = dist A B → dist f g = 2 * r →
  ∃ x y, Constructible {e, f, g} x ∧ Constructible {e, f, g} y ∧ dist x y = 2 * R

/-- I.20: a great circle through two given points of the surface. -/
def c15 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ A B, OnS O R A → OnS O R B → A ≠ B →
  ∃ G, IsGreat O R G ∧ A ∈ G ∧ B ∈ G

/-- I.20 (case): through diametrically opposite points, infinitely many great circles. -/
def c16 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ A, OnS O R A →
  {G | IsGreat O R G ∧ A ∈ G ∧ (2 : ℝ) • O - A ∈ G}.Infinite

/-- I.21: find the pole of a given circle. -/
def c17 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C, IsCirc O R C → ∃ P, Pole O R C P

/-- Lemma: a line through the centre bisecting a chord not through the centre is perpendicular to it, and
conversely. -/
def c18 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ A B D Δ : E3, OnS O R A → OnS O R B → A ≠ B →
  O ∉ line[ℝ, A, B] → D ≠ Δ → O ∈ line[ℝ, D, Δ] →
  (midpoint ℝ A B ∈ line[ℝ, D, Δ] → ip (Δ - D) (B - A) = 0) ∧
  (∀ X, X ∈ line[ℝ, D, Δ] → X ∈ segment ℝ A B → ip (Δ - D) (B - A) = 0 → X = midpoint ℝ A B)

/-- I.7 (second version, line 338). -/
def c19 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C c, IsCirc O R C → IsCentre C c → c ≠ O → PerpLine C O c

/-- II.1. -/
def c20 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C D, IsCirc O R C → IsCirc O R D → Par C D →
  ∀ P, Pole O R C P ↔ Pole O R D P

/-- II.2. -/
def c21 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C D, IsCirc O R C → IsCirc O R D → C ≠ D →
  (∀ P, Pole O R C P ↔ Pole O R D P) → Par C D

/-- II.3. -/
def c22 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C D x, IsGreat O R G → IsCirc O R C → IsCirc O R D →
  C ≠ D → x ∈ G → x ∈ C → x ∈ D → ThroughPoles O R G C → ThroughPoles O R G D → Touch C D

/-- II.4. -/
def c23 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C D x, IsCirc O R C → IsCirc O R D → TouchAt C D x →
  IsGreat O R G → ThroughPoles O R G C → ThroughPoles O R G D → x ∈ G

/-- II.5. -/
def c24 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C D x, IsCirc O R C → IsCirc O R D → TouchAt C D x →
  IsGreat O R G → ThroughPoles O R G C → x ∈ G → ThroughPoles O R G D

/-- II.6. -/
def c25 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C, IsGreat O R G → IsCirc O R C → Touch G C →
  ∃ D, IsCirc O R D ∧ Par C D ∧ (∃ r, Rad C r ∧ Rad D r) ∧ Touch G D

/-- II.7. -/
def c26 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C D r, IsCirc O R C → IsCirc O R D → Par C D →
  Rad C r → Rad D r → IsGreat O R G → Touch G C → Touch G D

/-- II.8. -/
def c27 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C, IsGreat O R G → IsCirc O R C → Oblique O R G C →
  ∃ D₁ D₂, D₁ ≠ D₂ ∧ IsCirc O R D₁ ∧ IsCirc O R D₂ ∧ dir D₁ = dir C ∧ dir D₂ = dir C ∧
    (∃ r, Rad D₁ r ∧ Rad D₂ r) ∧ Touch G D₁ ∧ Touch G D₂

/-- II.9: the great circle through the poles of two cutting circles bisects their segments. -/
def c28 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C D x y, IsCirc O R C → IsCirc O R D → Cuts C D →
  IsGreat O R G → ThroughPoles O R G C → ThroughPoles O R G D → x ≠ y → C ∩ D = {x, y} →
  (∀ m ∈ C, dist m x = dist m y → m ∈ G) ∧ (∀ m ∈ D, dist m x = dist m y → m ∈ G)

/-- II.10. -/
def c29 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C₁ C₂ G₁ G₂ P a₁ a₂ b₁ b₂,
  IsCirc O R C₁ → IsCirc O R C₂ → Par C₁ C₂ → Pole O R C₁ P → IsGreat O R G₁ → IsGreat O R G₂ →
  G₁ ≠ G₂ → ThroughPoles O R G₁ C₁ → ThroughPoles O R G₂ C₁ →
  a₁ ∈ C₁ ∩ G₁ → a₂ ∈ C₂ ∩ G₁ → b₁ ∈ C₁ ∩ G₂ → b₂ ∈ C₂ ∩ G₂ → SameHalf O P a₁ a₂ → SameHalf O P b₁ b₂ →
  (∃ ρ, IsRot (P - O) ρ ∧ ρ (a₁ - O) = b₁ - O ∧ ρ (a₂ - O) = b₂ - O) ∧ dist a₁ a₂ = dist b₁ b₂

/-- II.11. -/
def c30 : Prop := ∀ (C₁ C₂ K₁ K₂ S₁ S₂ : Set E3) (c₁ c₂ d₁ d₁' d₂ d₂' p₁ p₂ q₁ q₂ : E3) (r s θ : ℝ),
  Upright C₁ K₁ S₁ c₁ d₁ d₁' p₁ r s θ → Upright C₂ K₂ S₂ c₂ d₂ d₂' p₂ r s θ → dist d₁ p₁ = dist d₂ p₂ →
  q₁ ∈ C₁ → q₂ ∈ C₂ → dist p₁ q₁ = dist p₂ q₂ → ∠ d₁ c₁ q₁ = ∠ d₂ c₂ q₂

/-- II.12. -/
def c31 : Prop := ∀ (C₁ C₂ K₁ K₂ S₁ S₂ : Set E3) (c₁ c₂ d₁ d₁' d₂ d₂' p₁ p₂ q₁ q₂ : E3) (r s θ : ℝ),
  Upright C₁ K₁ S₁ c₁ d₁ d₁' p₁ r s θ → Upright C₂ K₂ S₂ c₂ d₂ d₂' p₂ r s θ → dist d₁ p₁ = dist d₂ p₂ →
  q₁ ∈ C₁ → q₂ ∈ C₂ → ∠ d₁ c₁ q₁ = ∠ d₂ c₂ q₂ → dist p₁ q₁ = dist p₂ q₂

/-- II.13: arcs between the non-meeting semicircles from the contacts. -/
def c32 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C₀ G₁ G₂ H₁ H₂ (t₁ t₂ P : E3),
  IsCirc O R C₀ → Pole O R C₀ P → IsGreat O R G₁ → IsGreat O R G₂ → G₁ ≠ G₂ →
  TouchAt G₁ C₀ t₁ → TouchAt G₂ C₀ t₂ → Semi O G₁ t₁ H₁ → Semi O G₂ t₂ H₂ → Disjoint H₁ H₂ →
  (∃ ρ, IsRot (P - O) ρ ∧ ∀ C, IsCirc O R C → dir C = dir C₀ →
      ∀ a b, a ∈ C ∩ H₁ → b ∈ C ∩ H₂ → ρ (a - O) = b - O) ∧
  (∀ C C' a a' b b', IsCirc O R C → IsCirc O R C' → dir C = dir C₀ → dir C' = dir C₀ →
      a ∈ C ∩ H₁ → a' ∈ C' ∩ H₁ → b ∈ C ∩ H₂ → b' ∈ C' ∩ H₂ → dist a a' = dist b b')

/-- II.14. -/
def c33 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C x, IsCirc O R C → ¬ IsGreat O R C → x ∈ C →
  ∃ G, IsGreat O R G ∧ x ∈ G ∧ Touch G C

/-- II.15. -/
def c34 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C c x, IsCirc O R C → ¬ IsGreat O R C → IsCentre C c →
  OnS O R x → |ip (x - O) (c - O)| < ‖c - O‖ ^ 2 → ∃ G, IsGreat O R G ∧ x ∈ G ∧ Touch G C

/-- II.16: great circles cutting off similar arcs of parallels pass through the poles or touch one parallel. -/
def c35 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ C₁ C₂ G₁ G₂ P a₁ a₂ b₁ b₂ (ρ : E3 ≃ₗᵢ[ℝ] E3),
  IsCirc O R C₁ → IsCirc O R C₂ → Par C₁ C₂ → Pole O R C₁ P → IsGreat O R G₁ → IsGreat O R G₂ → G₁ ≠ G₂ →
  a₁ ∈ C₁ ∩ G₁ → a₂ ∈ C₂ ∩ G₁ → b₁ ∈ C₁ ∩ G₂ → b₂ ∈ C₂ ∩ G₂ → a₂ ≠ (2 : ℝ) • O - a₁ →
  IsRot (P - O) ρ → ρ (a₁ - O) = b₁ - O → ρ (a₂ - O) = b₂ - O →
  (P ∈ G₁ ∧ P ∈ G₂) ∨ (∃ D, IsCirc O R D ∧ dir D = dir C₁ ∧ Touch G₁ D ∧ Touch G₂ D)

/-- `n` is the point of `G ∩ Ε` nearest `g`. -/
def NearNode (G Ε : Set E3) (g n : E3) : Prop := n ∈ G ∩ Ε ∧ ∀ n' ∈ G ∩ Ε, dist g n ≤ dist g n'

/-- II.17. -/
def c36 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G Ε C₁ C₂ r₁ r₂ g₁ g₂ n₁ n₂,
  IsGreat O R G → IsGreat O R Ε → G ≠ Ε → IsCirc O R C₁ → IsCirc O R C₂ → dir C₁ = dir Ε → dir C₂ = dir Ε →
  Rad C₁ r₁ → Rad C₂ r₂ → g₁ ∈ G ∩ C₁ → g₂ ∈ G ∩ C₂ → NearNode G Ε g₁ n₁ → NearNode G Ε g₂ n₂ →
  (dist g₁ n₁ = dist g₂ n₂ → r₁ = r₂) ∧ (dist g₂ n₂ < dist g₁ n₁ → r₁ < r₂)

/-- II.18. -/
def c37 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G Ε C₁ C₂ r₁ r₂ g₁ g₂ n₁ n₂,
  IsGreat O R G → IsGreat O R Ε → G ≠ Ε → IsCirc O R C₁ → IsCirc O R C₂ → dir C₁ = dir Ε → dir C₂ = dir Ε →
  Rad C₁ r₁ → Rad C₂ r₂ → g₁ ∈ G ∩ C₁ → g₂ ∈ G ∩ C₂ → NearNode G Ε g₁ n₁ → NearNode G Ε g₂ n₂ →
  (r₁ = r₂ → dist g₁ n₁ = dist g₂ n₂) ∧ (r₂ < r₁ → dist g₁ n₁ < dist g₂ n₂)

/-- The arc `A` of `C`, with ends `x y` on `G`, lies (inside) in the hemisphere `0 < ⟪z - O, m⟫`. -/
def ArcIn (O : E3) (G C A : Set E3) (x y m : E3) (θ : ℝ) (sgn : ℝ) : Prop :=
  x ∈ G ∧ y ∈ G ∧ ArcOf C A x y θ ∧ ∀ z ∈ A, z ≠ x → z ≠ y → 0 < sgn * ip (z - O) (m)

/-- II.19. -/
def c38 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G Ε (P m : E3),
  IsGreat O R G → IsGreat O R Ε → Pole O R Ε P → P ∉ G → G ≠ Ε → Normal G m → 0 < ip (P - O) (m) →
  (∀ C c A x y θ, IsCirc O R C → dir C = dir Ε → ¬ IsGreat O R C → IsCentre C c → Cuts G C →
      ArcIn O G C A x y m θ 1 →
      θ ≠ Real.pi ∧ (0 < ht O P c → Real.pi < θ) ∧ (ht O P c < 0 → θ < Real.pi)) ∧
  (∀ C C' r A A' x y x' y' θ θ', IsCirc O R C → IsCirc O R C' → C ≠ C' → dir C = dir Ε → dir C' = dir Ε →
      Rad C r → Rad C' r → Cuts G C → Cuts G C' →
      ArcIn O G C A x y m θ 1 → ArcIn O G C' A' x' y' m θ' (-1) → θ = θ')

/-- II.20. -/
def c39 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G Ε (P m : E3) C₁ C₂ c₁ c₂ A₁ A₂ x₁ y₁ x₂ y₂ θ₁ θ₂,
  IsGreat O R G → IsGreat O R Ε → Pole O R Ε P → P ∉ G → G ≠ Ε → Normal G m → 0 < ip (P - O) (m) →
  IsCirc O R C₁ → IsCirc O R C₂ → dir C₁ = dir Ε → dir C₂ = dir Ε → IsCentre C₁ c₁ → IsCentre C₂ c₂ →
  Cuts G C₁ → Cuts G C₂ → ArcIn O G C₁ A₁ x₁ y₁ m θ₁ 1 → ArcIn O G C₂ A₂ x₂ y₂ m θ₂ 1 →
  ht O P c₂ < ht O P c₁ → θ₂ < θ₁

/-- II.21. -/
def c40 : Prop := ∀ (O₁ O₂ : E3) (R : ℝ), 0 < R → ∀ G₁ F₁ G₂ F₂ Q₁ Q₂ a₁ a₂,
  IsGreat O₁ R G₁ → IsGreat O₁ R F₁ → G₁ ≠ F₁ → IsGreat O₂ R G₂ → IsGreat O₂ R F₂ → G₂ ≠ F₂ →
  Pole O₁ R G₁ Q₁ → Pole O₂ R G₂ Q₂ → InclAngle G₁ F₁ a₁ → InclAngle G₂ F₂ a₂ →
  (dPl Q₂ F₂ < dPl Q₁ F₁ → a₁ < a₂) ∧ (dPl Q₁ F₁ = dPl Q₂ F₂ → a₁ = a₂)

/-- Hypotheses of II.22–23: `G` touches `C`, cuts the parallel `D` between the centre and `C`, the pole `Q` of
`G` lies between the parallels; `x y` are the junctions, `m₁ m₂` the midpoints of the greater and lesser segments of
`D`. -/
def Setup22 (O : E3) (R : ℝ) (G C D : Set E3) (P Q d c x y m₁ m₂ g : E3) : Prop :=
  IsGreat O R G ∧ IsCirc O R C ∧ IsCirc O R D ∧ Touch G C ∧ Par C D ∧ IsCentre C c ∧ IsCentre D d ∧
  Sbtw ℝ O d c ∧ Cuts G D ∧ Pole O R C P ∧ 0 < ht O P c ∧ Pole O R G Q ∧ ht O P d < ht O P Q ∧
  ht O P Q < ht O P c ∧ x ≠ y ∧ D ∩ G = {x, y} ∧ Normal G g ∧ m₁ ∈ D ∧ m₂ ∈ D ∧
  dist m₁ x = dist m₁ y ∧ dist m₂ x = dist m₂ y ∧ 0 < ip (m₁ - O) (g) * ip (d - O) (g) ∧
  ip (m₂ - O) (g) * ip (d - O) (g) < 0

/-- II.22. -/
def c41 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C D (P Q d c x y m₁ m₂ g : E3),
  Setup22 O R G C D P Q d c x y m₁ m₂ g →
  (∀ t H a, TanAt O R D t H → InclAngle H G a → 0 < a ∧ a < Real.pi / 2) ∧
  (∀ t H a H₁ a₁, TanAt O R D t H → InclAngle H G a → TanAt O R D m₁ H₁ → InclAngle H₁ G a₁ → a ≤ a₁) ∧
  (∀ t H a H₂ a₂, TanAt O R D t H → InclAngle H G a → TanAt O R D m₂ H₂ → InclAngle H₂ G a₂ → a₂ ≤ a) ∧
  (∀ t t' H H' a a', TanAt O R D t H → TanAt O R D t' H' → InclAngle H G a → InclAngle H' G a' →
      (dist t m₁ = dist t' m₁ ∨ dist t m₂ = dist t' m₂) → a = a') ∧
  (∀ t t' H H' a a', TanAt O R D t H → TanAt O R D t' H' → InclAngle H G a → InclAngle H' G a' →
      dist t' m₁ < dist t m₁ → a < a') ∧
  (∃ K r rc, IsCirc O R K ∧ dir K = dir C ∧ Rad K r ∧ Rad C rc ∧ r < rc ∧
      ∀ t H, TanAt O R D t H → ∃ Q', Pole O R H Q' ∧ Q' ∈ K)

/-- II.23. -/
def c42 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C D (P Q d c x y m₁ m₂ g : E3),
  Setup22 O R G C D P Q d c x y m₁ m₂ g →
  ∀ t t' H H' a a' u u', TanAt O R D t H → TanAt O R D t' H' → InclAngle H G a → InclAngle H' G a' →
    u ∈ ({x, y} : Set E3) → u' ∈ ({x, y} : Set E3) → dist u t = dist u' t' →
    0 < ip (t - O) (g) * ip (t' - O) (g) → a = a'

/-- III.1. -/
def c43 : Prop := ∀ (K L S : Set E3) (k A B p f Ε Ε' : E3) (r θ : ℝ),
  Stand K L S k A B p r θ → f ∈ affineSpan ℝ K → (∀ v ∈ dir K, ip (p - f) (v) = 0) →
  ((k ∉ line[ℝ, A, B] → Ε ∈ K → Ε' ∈ K → midpoint ℝ Ε Ε' = k → f ∈ line[ℝ, Ε, Ε'] →
      (line[ℝ, A, B]).SSameSide Ε k →
      (∀ z ∈ K, (line[ℝ, A, B]).WSameSide z k → z ≠ B → dist p B < dist p z) ∧
      (∀ z z', z ∈ K → z' ∈ K → (line[ℝ, A, B]).WSameSide z k → (line[ℝ, A, B]).WSameSide z' k →
          (line[ℝ, Ε, Ε']).WSameSide z B → (line[ℝ, Ε, Ε']).WSameSide z' B → dist B z < dist B z' →
          dist p z < dist p z') ∧
      (∀ z ∈ K, dist p z ≤ dist p Ε) ∧
      (∀ z ∈ K, (line[ℝ, A, B]).WSameSide z k → (line[ℝ, Ε, Ε']).WSameSide z A → z ≠ A →
          dist p A < dist p z) ∧
      (∀ z z', z ∈ K → z' ∈ K → (line[ℝ, A, B]).WSameSide z k → (line[ℝ, A, B]).WSameSide z' k →
          (line[ℝ, Ε, Ε']).WSameSide z A → (line[ℝ, Ε, Ε']).WSameSide z' A → dist A z < dist A z' →
          dist p z < dist p z')) ∧
   (k ∈ line[ℝ, A, B] →
      (∀ z ∈ K, z ≠ B → dist p B < dist p z) ∧ (∀ z ∈ K, dist p z ≤ dist p A)))

/-- III.2. -/
def c44 : Prop := ∀ (K L S : Set E3) (k A B p q : E3) (r θ : ℝ),
  Stand K L S k A B p r θ → q ∈ affineSpan ℝ K → q ∉ line[ℝ, A, B] → (line[ℝ, A, B]).WSameSide k q →
  ∀ z ∈ K, (line[ℝ, A, B]).WSameSide z q → z ≠ B → dist p B < dist p z

/-- III.3. -/
def c45 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G₁ G₂ (X a a' b b' : E3),
  IsGreat O R G₁ → IsGreat O R G₂ → G₁ ≠ G₂ → X ∈ G₁ ∩ G₂ → a ∈ G₁ → a' ∈ G₁ → b ∈ G₂ → b' ∈ G₂ →
  a ≠ a' → b ≠ b' → a ≠ X → dist X a = dist X a' → dist X b = dist X b' → dist X a = dist X b →
  dist a b = dist a' b'

/-- III.4. -/
def c46 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G₁ G₂ (X a a' n c c' : E3) (s : ℝ),
  IsGreat O R G₁ → IsGreat O R G₂ → G₁ ≠ G₂ → X ∈ G₁ ∩ G₂ → a ∈ G₁ → a' ∈ G₁ → a ≠ a' → a ≠ X →
  dist X a = dist X a' → n ≠ 0 → ip (a' - a) (n) ≠ 0 →
  1 < s → ip ((O + s • (X - O)) - a) (n) = 0 → (∀ s' : ℝ, 1 < s' → ip ((O + s' • (X - O)) - a') (n) ≠ 0) →
  c ∈ G₂ → ip (c - a) (n) = 0 → (∀ z ∈ G₂, ip (z - a) (n) = 0 → dist X c ≤ dist X z) →
  c' ∈ G₂ → ip (c' - a') (n) = 0 → (∀ z ∈ G₂, ip (z - a') (n) = 0 → dist X c' ≤ dist X z) →
  dist X c < dist X a → dist X c' < dist X a → dist X c < dist X c'

/-- Hypotheses of III.5–6: `P` the pole of the parallels on the great circle `F`; `Ε` the greatest parallel and
the oblique `L` cut `F` at right angles; `T` the contact (highest point) of `L`; `z₁ z₂ z₃` equal successive arcs
of a quarter of `L`, `z₁` nearest `Ε`. -/
def Setup5 (O : E3) (R : ℝ) (F Ε L : Set E3) (P T w z₁ z₂ z₃ : E3) : Prop :=
  IsGreat O R F ∧ IsGreat O R Ε ∧ IsGreat O R L ∧ Pole O R Ε P ∧ P ∈ F ∧ CutsPerp F Ε ∧ CutsPerp F L ∧
  L ≠ Ε ∧ P ∉ L ∧ T ∈ L ∩ F ∧ 0 < ht O P T ∧ QOK O L T w ∧
  z₁ ∈ Quarter O L T w ∧ z₂ ∈ Quarter O L T w ∧ z₃ ∈ Quarter O L T w ∧
  dist z₁ z₂ = dist z₂ z₃ ∧ z₁ ≠ z₂ ∧ z₂ ≠ z₃ ∧ z₁ ≠ z₃ ∧ ht O P z₁ < ht O P z₃

/-- III.5. -/
def c47 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ F Ε L (P T w z₁ z₂ z₃ wF f₁ f₂ f₃ : E3),
  Setup5 O R F Ε L P T w z₁ z₂ z₃ → QOK O F P wF →
  f₁ ∈ Quarter O F P wF → f₂ ∈ Quarter O F P wF → f₃ ∈ Quarter O F P wF →
  ht O P f₁ = ht O P z₁ → ht O P f₂ = ht O P z₂ → ht O P f₃ = ht O P z₃ →
  dist f₂ f₃ < dist f₁ f₂

/-- III.6. -/
def c48 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ F Ε L (P T w z₁ z₂ z₃ m₁ m₂ m₃ : E3),
  Setup5 O R F Ε L P T w z₁ z₂ z₃ →
  m₁ ∈ Ε → m₂ ∈ Ε → m₃ ∈ Ε → (∃ t : ℝ, 0 < t ∧ m₁ - O = t • prj O P z₁) →
  (∃ t : ℝ, 0 < t ∧ m₂ - O = t • prj O P z₂) → (∃ t : ℝ, 0 < t ∧ m₃ - O = t • prj O P z₃) →
  dist m₁ m₂ < dist m₂ m₃

/-- Hypotheses of III.7–8: `G` touches `C` at `A`; the oblique `L` touches the larger parallel `D` at `T` on `G`;
`z₁ z₂ z₃` equal successive arcs of a quarter of `L`, `z₁` nearest the greatest parallel `Ε`. -/
def Setup7 (O : E3) (R : ℝ) (G C L D Ε : Set E3) (P A T w z₁ z₂ z₃ : E3) : Prop :=
  IsGreat O R G ∧ IsCirc O R C ∧ TouchAt G C A ∧ IsGreat O R Ε ∧ Pole O R Ε P ∧ Pole O R C P ∧
  0 < ht O P A ∧ IsGreat O R L ∧ P ∉ L ∧ L ≠ Ε ∧ IsCirc O R D ∧ dir D = dir Ε ∧
  (∃ rC rD, Rad C rC ∧ Rad D rD ∧ rC < rD) ∧ TouchAt L D T ∧ T ∈ G ∧ 0 < ht O P T ∧ QOK O L T w ∧
  z₁ ∈ Quarter O L T w ∧ z₂ ∈ Quarter O L T w ∧ z₃ ∈ Quarter O L T w ∧
  dist z₁ z₂ = dist z₂ z₃ ∧ z₁ ≠ z₂ ∧ z₂ ≠ z₃ ∧ z₁ ≠ z₃ ∧ ht O P z₁ < ht O P z₃

/-- III.7. -/
def c49 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C L D Ε (P A T w z₁ z₂ z₃ wG f₁ f₂ f₃ : E3),
  Setup7 O R G C L D Ε P A T w z₁ z₂ z₃ → QOK O G A wG →
  f₁ ∈ Quarter O G A wG → f₂ ∈ Quarter O G A wG → f₃ ∈ Quarter O G A wG →
  ht O P f₁ = ht O P z₁ → ht O P f₂ = ht O P z₂ → ht O P f₃ = ht O P z₃ →
  dist f₂ f₃ < dist f₁ f₂

/-- III.8: the great circles through `zᵢ` touching `C` are the rotations `ρᵢ` of `G` about the axis carrying the
semicircle `HG` of `G` from `A` on which `T` lies through `zᵢ`; their arcs on `Ε` are compared via a point `Q`
of `Ε`. -/
def c50 : Prop := ∀ (O : E3) (R : ℝ), 0 < R → ∀ G C L D Ε HG (P A T w z₁ z₂ z₃ Q : E3)
  (ρ₁ ρ₂ ρ₃ : E3 ≃ₗᵢ[ℝ] E3),
  Setup7 O R G C L D Ε P A T w z₁ z₂ z₃ → Semi O G A HG → T ∈ HG → Q ∈ Ε →
  IsRot (P - O) ρ₁ → IsRot (P - O) ρ₂ → IsRot (P - O) ρ₃ →
  z₁ ∈ RotImg O ρ₁ HG → z₂ ∈ RotImg O ρ₂ HG → z₃ ∈ RotImg O ρ₃ HG →
  dist (ρ₁ (Q - O)) (ρ₂ (Q - O)) < dist (ρ₂ (Q - O)) (ρ₃ (Q - O))

end OldestOpen.Listed.r3u28.Blind
