import Mathlib

/-!
# Shared definitions for Euclid, *Elements* Book I

Every Book I entry is stated in the Euclidean plane `Pt := EuclideanSpace ℝ (Fin 2)`, with Mathlib's notions:

- distance `dist p q`; unoriented angle `∠ a b c` (`EuclideanGeometry.angle`, in radians, between 0 and π), so a
  right angle is `π / 2` and "two right angles" is `π`;
- the line through `p ≠ q` is `line[ℝ, p, q]` (an `AffineSubspace`); parallel lines `l₁ ∥ l₂`;
- betweenness `Sbtw ℝ a b c` (b strictly between a and c), `Wbtw` (weak);
- sides of a line `l.SSameSide a b`, `l.SOppSide a b`;
- a triangle is three affinely independent points `AffineIndependent ℝ ![a, b, c]`;
- area is Lebesgue measure: `area s := (MeasureTheory.volume s).toReal`, e.g. `area (convexHull ℝ {a, b, c})`.

Straightedge and compass (Postulates 1–3): `Constructible S p` says that the point `p` can be obtained from the
given points `S` by intersecting lines through two obtained points and circles centred at an obtained point and
passing through an obtained point. Each step adds only finitely many points (two distinct lines, a line and a
circle, or two circles with distinct centres), so this is the usual notion of constructibility.
-/

namespace OldestOpen.Euclid

open EuclideanGeometry

/-- The Euclidean plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- Area of a plane figure (Lebesgue measure, as a real number). -/
noncomputable def area (s : Set Pt) : ℝ := (MeasureTheory.volume s).toReal

/-- Points obtainable from the points in `S` with straightedge and compass. -/
inductive Constructible (S : Set Pt) : Pt → Prop
  | base {p : Pt} : p ∈ S → Constructible S p
  /-- Intersection of two distinct lines, each through two obtained points. -/
  | lineLine {a b c d p : Pt} :
      Constructible S a → Constructible S b → Constructible S c → Constructible S d →
      a ≠ b → c ≠ d → line[ℝ, a, b] ≠ line[ℝ, c, d] →
      p ∈ line[ℝ, a, b] → p ∈ line[ℝ, c, d] → Constructible S p
  /-- Intersection of a line through two obtained points with a circle centred at an obtained point `c` through an
  obtained point `r`. -/
  | lineCircle {a b c r p : Pt} :
      Constructible S a → Constructible S b → Constructible S c → Constructible S r →
      a ≠ b → p ∈ line[ℝ, a, b] → dist p c = dist r c → Constructible S p
  /-- Intersection of two circles with distinct obtained centres, each through an obtained point. -/
  | circleCircle {c₁ r₁ c₂ r₂ p : Pt} :
      Constructible S c₁ → Constructible S r₁ → Constructible S c₂ → Constructible S r₂ →
      c₁ ≠ c₂ → dist p c₁ = dist r₁ c₁ → dist p c₂ = dist r₂ c₂ → Constructible S p

/-- Every given point is constructible. -/
theorem Constructible.of_mem {S : Set Pt} {p : Pt} (h : p ∈ S) : Constructible S p := .base h

/-- More given points allow more constructions. -/
theorem Constructible.mono {S T : Set Pt} (hST : S ⊆ T) {p : Pt} (h : Constructible S p) :
    Constructible T p := by
  induction h with
  | base hp => exact .base (hST hp)
  | lineLine _ _ _ _ hab hcd hne hp1 hp2 iha ihb ihc ihd => exact .lineLine iha ihb ihc ihd hab hcd hne hp1 hp2
  | lineCircle _ _ _ _ hab hp hpc iha ihb ihc ihr => exact .lineCircle iha ihb ihc ihr hab hp hpc
  | circleCircle _ _ _ _ hc hp1 hp2 ih1 ih2 ih3 ih4 => exact .circleCircle ih1 ih2 ih3 ih4 hc hp1 hp2

end OldestOpen.Euclid
