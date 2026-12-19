import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u32, independent (blind) statements

Conventions not fixed by the rules:
* Space is `E3 := EuclideanSpace ℝ (Fin 3)`; the plane is `Pt` from `OldestOpen.Euclid.Basic`.
  A plane in space is a 2-dimensional affine subspace, a straight line a 1-dimensional one.
* "Homoeomeric" (all parts fit on all parts alike): every point of the line can be carried to every
  other by a motion of space that maps the whole line onto itself.
* Helices (Geminus/Proclus): the cylindrical helix is traced by a point moving uniformly along a line
  that turns uniformly about the cylinder's axis; the plane spiral (Archimedes), the conical helix
  (point moving uniformly from the vertex along a turning generator) and the spherical helix (point
  moving uniformly along a turning meridian, from pole to pole) likewise. The plane and conical ones
  are taken without their starting point (t > 0), so no claim turns on an end point.
* A "line" (γραμμή) for the classification c04: a continuous injective image of an interval with
  nonempty interior, or a simple closed curve.
* Conic sections are given by focus and directrix in their plane (eccentricity 0 < e < 1 ellipse,
  e = 1 parabola, e > 1 hyperbola). The ancients' right cone (c08) is one nappe, extended
  indefinitely, so its obtuse section is one branch; Apollonius's cone (c10) is the double cone of
  Conics I def. 1, so its hyperbola is both opposite sections.
* Lengths of curves are 1-dimensional Hausdorff measure; areas Lebesgue measure (`area`).
* Philo (c11, c15): "begets" is multiplication by a number at least 2 (as in Opif. 99: four begets
  eight by doubling); the unit is not a number (Euclid VII def. 2), so "numbers within the decad"
  are 2..9 and the decad is 10.
* Columella (c16): plants stand at the points of the grid with the given spacing, the spacing
  measuring the sides.
* Pliny (c28): the scribe's words "tertiam partem ambitus et tertiae paulo minus septimam" read
  literally: diameter = a third of the circumference plus a little less than a seventh of that third.
* Polygons (c33, c37, c39): convex polygons, vertices listed counterclockwise; a field's boundary is
  taken as such a polygon.
-/

namespace OldestOpen.Listed.r3u32.Blind

open EuclideanGeometry Real MeasureTheory
open scoped RealInnerProductSpace
open OldestOpen.Euclid (Pt area)

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## Definitions -/

def IsPlane (P : AffineSubspace ℝ E3) : Prop := Module.finrank ℝ P.direction = 2
def IsLine3 (L : AffineSubspace ℝ E3) : Prop := Module.finrank ℝ L.direction = 1

/-- All parts fit on all parts alike. -/
def Homoeomeric (C : Set E3) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ∃ f : E3 ≃ᵢ E3, f '' C = C ∧ f p = q

/-- Cylindrical helix of radius `a` and pitch parameter `c`. -/
noncomputable def helix (a c : ℝ) : Set E3 :=
  Set.range fun t : ℝ => !₂[a * cos t, a * sin t, c * t]

/-- The axis of the standard helix. -/
noncomputable def axisZ : Set E3 := Set.range fun t : ℝ => !₂[0, 0, t]

noncomputable def planeSpiral (v ω : ℝ) : Set E3 :=
  (fun t : ℝ => !₂[v * t * cos (ω * t), v * t * sin (ω * t), 0]) '' Set.Ioi 0

noncomputable def conicalHelix (v ω α : ℝ) : Set E3 :=
  (fun t : ℝ => !₂[v * t * sin α * cos (ω * t), v * t * sin α * sin (ω * t), v * t * cos α]) ''
    Set.Ioi 0

noncomputable def sphericalHelix (R u ω : ℝ) : Set E3 :=
  (fun t : ℝ => !₂[R * sin (u * t) * cos (ω * t), R * sin (u * t) * sin (ω * t), R * cos (u * t)]) ''
    Set.Ioo 0 (π / u)

/-- A circle in space: centre `o`, radius `r`, in the plane `P`. -/
def circle3 (o : E3) (r : ℝ) (P : AffineSubspace ℝ E3) : Set E3 := {x | x ∈ P ∧ dist x o = r}

def IsCurve (C : Set E3) : Prop :=
  (∃ I : Set ℝ, I.OrdConnected ∧ (interior I).Nonempty ∧
      ∃ γ : ℝ → E3, ContinuousOn γ I ∧ Set.InjOn γ I ∧ γ '' I = C) ∨
  (∃ γ : ℝ → E3, Continuous γ ∧ Function.Periodic γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
      Set.range γ = C)

/-- Solid cone: vertex `V`, base the disc of centre `O`, radius `r` in plane `B`. -/
def solidCone (V O : E3) (r : ℝ) (B : AffineSubspace ℝ E3) : Set E3 :=
  convexHull ℝ (insert V {x | x ∈ B ∧ dist x O ≤ r})

/-- Focus–directrix locus in the plane `S`. -/
def focDir (S : AffineSubspace ℝ E3) (e : ℝ) (F : E3) (D : AffineSubspace ℝ E3) : Set E3 :=
  {x | x ∈ S ∧ dist x F = e * Metric.infDist x (D : Set E3)}

def ConicData (S : AffineSubspace ℝ E3) (F : E3) (D : AffineSubspace ℝ E3) : Prop :=
  F ∈ S ∧ D ≤ S ∧ IsLine3 D ∧ F ∉ D

def IsEllipseIn (S : AffineSubspace ℝ E3) (C : Set E3) : Prop :=
  ∃ e F D, 0 < e ∧ e < 1 ∧ ConicData S F D ∧ C = focDir S e F D
def IsParabolaIn (S : AffineSubspace ℝ E3) (C : Set E3) : Prop :=
  ∃ F D, ConicData S F D ∧ C = focDir S 1 F D
/-- Both opposite branches. -/
def IsHyperbolaIn (S : AffineSubspace ℝ E3) (C : Set E3) : Prop :=
  ∃ e F D, 1 < e ∧ ConicData S F D ∧ C = focDir S e F D
/-- One branch (the one on the focus's side of the directrix). -/
def IsHyperbolaBranchIn (S : AffineSubspace ℝ E3) (C : Set E3) : Prop :=
  ∃ e F D, 1 < e ∧ ConicData S F D ∧
    C = focDir S e F D ∩ {x | Disjoint (segment ℝ x F) (D : Set E3)}

/-- One nappe of the right cone: vertex `V`, unit axis `u`, half vertex angle `α`. -/
def rightCone (V u : E3) (α : ℝ) : Set E3 := {x | x ≠ V ∧ ⟪x - V, u⟫ = ‖x - V‖ * cos α}

/-- Apollonius's (double, possibly scalene) conical surface. -/
def apolloniusCone (V O : E3) (r : ℝ) (B : AffineSubspace ℝ E3) : Set E3 :=
  {x | ∃ P, P ∈ B ∧ dist P O = r ∧ ∃ t : ℝ, x = V + t • (P - V)}

/-- Philo's begetting: `a` begets `b` when `b` is `a` taken some number (≥ 2) of times. -/
def Begets (a b : ℕ) : Prop := 2 ≤ a ∧ ∃ k, 2 ≤ k ∧ a * k = b

/-- Umbra: points outside the body every ray from the light to which crosses the body. -/
def umbra (L : E3) (R : ℝ) (c : E3) (r : ℝ) : Set E3 :=
  {p | p ∉ Metric.closedBall c r ∧
    ∀ q ∈ Metric.closedBall L R, (segment ℝ q p ∩ Metric.closedBall c r).Nonempty}

/-- Length of the circle of centre `c`, radius `r`. -/
noncomputable def circumference (c : Pt) (r : ℝ) : ℝ :=
  (Measure.hausdorffMeasure 1 (Metric.sphere c r)).toReal

def cross (u v : Pt) : ℝ := u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0

/-- Strictly convex polygon, vertices counterclockwise. -/
def ConvexPolygon {n : ℕ} (P : Fin n → Pt) : Prop :=
  3 ≤ n ∧ ∀ i j, j ≠ i → j ≠ finRotate n i → 0 < cross (P (finRotate n i) - P i) (P j - P i)

noncomputable def perimeter {n : ℕ} (P : Fin n → Pt) : ℝ :=
  ∑ i, dist (P i) (P (finRotate n i))

def region {n : ℕ} (P : Fin n → Pt) : Set Pt := convexHull ℝ (Set.range P)

def squareRegion (A v w : Pt) : Set Pt := convexHull ℝ {A, A + v, A + v + w, A + w}

/-! ## Claims -/

/-- Proclus 105: the cylindrical helix is homoeomeric (as are the straight line and the circle);
the plane, conical and spherical helices are not. -/
def c01 : Prop :=
  (∀ a c : ℝ, 0 < a → c ≠ 0 → ∀ e : E3 ≃ᵢ E3, Homoeomeric (e '' helix a c)) ∧
  (∀ v ω : ℝ, 0 < v → ω ≠ 0 → ∀ e : E3 ≃ᵢ E3, ¬ Homoeomeric (e '' planeSpiral v ω)) ∧
  (∀ v ω α : ℝ, 0 < v → ω ≠ 0 → 0 < α → α < π / 2 → ∀ e : E3 ≃ᵢ E3,
      ¬ Homoeomeric (e '' conicalHelix v ω α)) ∧
  (∀ R u ω : ℝ, 0 < R → 0 < u → ω ≠ 0 → ∀ e : E3 ≃ᵢ E3,
      ¬ Homoeomeric (e '' sphericalHelix R u ω)) ∧
  (∀ L : AffineSubspace ℝ E3, IsLine3 L → Homoeomeric (L : Set E3)) ∧
  (∀ (o : E3) (r : ℝ) (P : AffineSubspace ℝ E3), IsPlane P → o ∈ P → 0 < r →
      Homoeomeric (circle3 o r P))

/-- Two equal-speed motions along the length and breadth of a square trace the diagonal. -/
def c02 : Prop :=
  ∀ A B D : Pt, A ≠ B → dist A B = dist A D → ∠ B A D = π / 2 →
    (fun t : ℝ => t • (B - A) + t • (D - A) + A) '' Set.Icc 0 1 = segment ℝ A (B + D - A)

/-- A segment of length `L` sliding with its ends on the arms of a right angle: the ends trace
straight lines, the midpoint a circle, every other point an ellipse. -/
def c03 : Prop :=
  ∀ (O u w : Pt) (L : ℝ), ‖u‖ = 1 → ‖w‖ = 1 → ⟪u, w⟫ = 0 → 0 < L →
    let locus : ℝ → Set Pt := fun l =>
      {p | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 = L ^ 2 ∧ p = O + ((1 - l) * a) • u + (l * b) • w}
    locus 0 = {p | ∃ a, 0 ≤ a ∧ a ≤ L ∧ p = O + a • u} ∧
    locus 1 = {p | ∃ b, 0 ≤ b ∧ b ≤ L ∧ p = O + b • w} ∧
    locus (1 / 2) = {p | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x ^ 2 + y ^ 2 = (L / 2) ^ 2 ∧ p = O + x • u + y • w} ∧
    ∀ l, 0 < l → l < 1 → l ≠ 1 / 2 →
      locus l = {p | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
        x ^ 2 / ((1 - l) * L) ^ 2 + y ^ 2 / (l * L) ^ 2 = 1 ∧ p = O + x • u + y • w}

/-- Only three lines are homoeomeric: the straight line, the circle, the cylindrical helix. -/
def c04 : Prop :=
  (∀ L : AffineSubspace ℝ E3, IsLine3 L → Homoeomeric (L : Set E3)) ∧
  (∀ (o : E3) (r : ℝ) (P : AffineSubspace ℝ E3), IsPlane P → o ∈ P → 0 < r →
      Homoeomeric (circle3 o r P)) ∧
  (∀ a c : ℝ, 0 < a → c ≠ 0 → ∀ e : E3 ≃ᵢ E3, Homoeomeric (e '' helix a c)) ∧
  ∀ C : Set E3, IsCurve C → Homoeomeric C →
    (∃ L : AffineSubspace ℝ E3, IsLine3 L ∧ C = L) ∨
    (∃ (o : E3) (r : ℝ) (P : AffineSubspace ℝ E3), IsPlane P ∧ o ∈ P ∧ 0 < r ∧ C = circle3 o r P) ∨
    (∃ (a c : ℝ) (e : E3 ≃ᵢ E3), 0 < a ∧ c ≠ 0 ∧ C = e '' helix a c)

/-- A cone cut through the vertex gives a triangle, cut parallel to the base a circle. -/
def c05 : Prop :=
  ∀ (V O : E3) (r : ℝ) (B : AffineSubspace ℝ E3), IsPlane B → O ∈ B → V ∉ B → 0 < r →
    (∀ S : AffineSubspace ℝ E3, IsPlane S → V ∈ S → (∃ x ∈ S, x ∈ B ∧ dist x O < r) →
      ∃ P Q, P ∈ B ∧ Q ∈ B ∧ dist P O = r ∧ dist Q O = r ∧ P ≠ Q ∧
        (S : Set E3) ∩ solidCone V O r B = convexHull ℝ {V, P, Q}) ∧
    (∀ S : AffineSubspace ℝ E3, IsPlane S → S.direction = B.direction → V ∉ S →
      ((S : Set E3) ∩ solidCone V O r B).Nonempty →
      ∃ c ρ, c ∈ S ∧ 0 < ρ ∧ (S : Set E3) ∩ solidCone V O r B = {x | x ∈ S ∧ dist x c ≤ ρ})

/-- Concentric circles do not meet; a helix about a straight line never meets it. -/
def c06 : Prop :=
  (∀ (c : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → r₁ ≠ r₂ →
      Disjoint (Metric.sphere c r₁) (Metric.sphere c r₂)) ∧
  (∀ a c : ℝ, 0 < a → c ≠ 0 → ∀ e : E3 ≃ᵢ E3, Disjoint (e '' helix a c) (e '' axisZ))

/-- Hyperbola and conchoid approach their lines, always lessening the distance, never meeting;
straight lines in one plane always equally distant are parallel. -/
def c07 : Prop :=
  (∀ a b : ℝ, 0 < a → 0 < b → ∀ e : Pt ≃ᵢ Pt,
    let As : Set Pt := {p | a * p.ofLp 1 = b * p.ofLp 0}
    let Hyp : Set Pt := {p | p.ofLp 0 ^ 2 / a ^ 2 - p.ofLp 1 ^ 2 / b ^ 2 = 1}
    let f : ℝ → ℝ := fun x => Metric.infDist (e !₂[x, b / a * √(x ^ 2 - a ^ 2)]) (e '' As)
    StrictAntiOn f (Set.Ici a) ∧ Disjoint (e '' Hyp) (e '' As)) ∧
  (∀ d k : ℝ, 0 < d → 0 < k → ∀ e : Pt ≃ᵢ Pt,
    let ℓ : Set Pt := {p | p.ofLp 1 = 0}
    let f : ℝ → ℝ := fun s =>
      Metric.infDist (e !₂[s + k * s / √(s ^ 2 + d ^ 2), k * d / √(s ^ 2 + d ^ 2)]) (e '' ℓ)
    StrictAntiOn f (Set.Ici 0) ∧ ∀ s, 0 < f s) ∧
  (∀ l₁ l₂ : AffineSubspace ℝ Pt, Module.finrank ℝ l₁.direction = 1 →
    Module.finrank ℝ l₂.direction = 1 → Disjoint (l₁ : Set Pt) (l₂ : Set Pt) →
    (∃ δ, ∀ p ∈ l₁, Metric.infDist p (l₂ : Set Pt) = δ) → l₁.Parallel l₂)

/-- Right cones cut by a plane perpendicular to a side: parabola in the right-angled cone,
hyperbola in the obtuse-angled, ellipse in the acute-angled. -/
def c08 : Prop :=
  ∀ (V u g : E3) (α s : ℝ), ‖u‖ = 1 → 0 < α → α < π / 2 → ‖g‖ = 1 → ⟪g, u⟫ = cos α → 0 < s →
    let S := AffineSubspace.mk' (V + s • g) (Submodule.span ℝ {g})ᗮ
    let C := (S : Set E3) ∩ rightCone V u α
    (α = π / 4 → IsParabolaIn S C) ∧ (π / 4 < α → IsHyperbolaBranchIn S C) ∧
      (α < π / 4 → IsEllipseIn S C)

/-- In every triangle the three angles equal two right angles. -/
def c09 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A B C + ∠ B C A + ∠ C A B = π

/-- In every cone, right or scalene, all three sections arise by inclining the cutting plane. -/
def c10 : Prop :=
  ∀ (V O : E3) (r : ℝ) (B : AffineSubspace ℝ E3), IsPlane B → O ∈ B → V ∉ B → 0 < r →
    (∃ S, IsPlane S ∧ IsEllipseIn S ((S : Set E3) ∩ apolloniusCone V O r B)) ∧
    (∃ S, IsPlane S ∧ IsParabolaIn S ((S : Set E3) ∩ apolloniusCone V O r B)) ∧
    (∃ S, IsPlane S ∧ IsHyperbolaIn S ((S : Set E3) ∩ apolloniusCone V O r B))

/-- Seven comes first after the perfect six; the numbers within the decad beget or are begotten
within it, seven neither. -/
def c11 : Prop :=
  Nat.Perfect 6 ∧ 7 = 6 + 1 ∧
  (∀ n, 2 ≤ n → n ≤ 9 → n ≠ 7 →
    (∃ m, 2 ≤ m ∧ m ≤ 10 ∧ Begets n m) ∨ (∃ m, 2 ≤ m ∧ m ≤ 9 ∧ Begets m n)) ∧
  ∀ m, 1 ≤ m → m ≤ 10 → ¬ Begets 7 m ∧ ¬ Begets m 7

/-- The consonances 4:3, 3:2, 2:1, 4:1 are ratios of numbers of the tetrad. -/
def c12 : Prop :=
  ∀ q ∈ ({4 / 3, 3 / 2, 2, 4} : Set ℚ), ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 4 ∧ 1 ≤ b ∧ b ≤ 4 ∧ q = a / b

/-- The seventh term from the unit in any multiple ratio is both a cube and a square. -/
def c13 : Prop :=
  ∀ a : ℕ, 2 ≤ a → (∃ m : ℕ, a ^ 6 = m ^ 3) ∧ (∃ n : ℕ, a ^ 6 = n ^ 2)

/-- The triangle of 3, 4, 5: the sides 3 and 4 (making seven) contain a right angle. -/
def c14 : Prop :=
  3 + 4 = 7 ∧ ∀ (A B C : Pt) (k : ℝ), 0 < k → dist C A = 3 * k → dist C B = 4 * k →
    dist A B = 5 * k → ∠ A C B = π / 2

/-- Seven alone within the decad neither begets nor is begotten. -/
def c15 : Prop :=
  (∀ m, 1 ≤ m → m ≤ 10 → ¬ Begets 7 m ∧ ¬ Begets m 7) ∧
  ∀ n, 2 ≤ n → n ≤ 10 → n ≠ 7 → ∃ m, 1 ≤ m ∧ m ≤ 10 ∧ (Begets n m ∨ Begets m n)

/-- Columella: plants = (length/spacing + 1)(breadth/spacing + 1); the iugerum example. -/
def c16 : Prop :=
  (∀ L B s : ℕ, 0 < L → 0 < B → 0 < s → s ∣ L → s ∣ B →
    ((Finset.range (L + 1) ×ˢ Finset.range (B + 1)).filter (fun p => s ∣ p.1 ∧ s ∣ p.2)).card =
      (L / s + 1) * (B / s + 1)) ∧
  240 / 3 + 1 = 81 ∧ 120 / 5 + 1 = 25 ∧
  ((Finset.range 241 ×ˢ Finset.range 121).filter (fun p => 3 ∣ p.1 ∧ 5 ∣ p.2)).card = 2025

/-- Shadow of a ball lit by a ball: a column without end if equal, an ever-widening endless one if
the body is larger, a cone ending in a point if smaller. -/
def c18 : Prop :=
  ∀ (L c : E3) (R r : ℝ), 0 < R → 0 < r → R + r < dist L c →
    let U := umbra L R c r
    let axis : Set E3 := (line[ℝ, L, c] : Set E3)
    (r = R → ¬ Bornology.IsBounded U ∧ ∀ p ∈ U, Metric.infDist p axis ≤ r) ∧
    (R < r → ¬ Bornology.IsBounded U ∧ ∀ M : ℝ, ∃ p ∈ U, M < Metric.infDist p axis) ∧
    (r < R → Bornology.IsBounded U)

/-- Pliny II.86, literally: the diameter is a third of the circumference and a little less than a
seventh of that third. -/
def c28 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r → ∃ x : ℝ, 0 < x ∧ x < 1 / 7 ∧
    2 * r = circumference c r / 3 + x * (circumference c r / 3)

/-- Pliny II.87: the circumference has as many twenty-seconds as the diameter has sevenths. -/
def c30 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r → circumference c r / 22 = 2 * r / 7

/-- Frontinus: a boundary of many angles keeps its side lengths yet encloses a different area. -/
def c33 : Prop :=
  ∀ (n : ℕ) (P : Fin n → Pt), 4 ≤ n → ConvexPolygon P →
    ∃ Q : Fin n → Pt, ConvexPolygon Q ∧
      (∀ i, dist (Q i) (Q (finRotate n i)) = dist (P i) (P (finRotate n i))) ∧
      area (region Q) ≠ area (region P)

/-- Quintilian I.10.39-40: "equal boundaries enclose equal areas" is false. -/
def c37 : Prop :=
  ¬ ∀ (n m : ℕ) (P : Fin n → Pt) (Q : Fin m → Pt), ConvexPolygon P → ConvexPolygon Q →
      perimeter P = perimeter Q → area (region P) = area (region Q)

/-- Quintilian I.10.41: with the same perimeter the circle holds more than the square, the square
more than triangles, the equilateral triangle more than unequal-sided ones. -/
def c38 : Prop :=
  (∀ (c A v w : Pt) (r : ℝ), 0 < r → v ≠ 0 → ‖w‖ = ‖v‖ → ⟪v, w⟫ = 0 →
    circumference c r = 4 * ‖v‖ → area (squareRegion A v w) < area (Metric.closedBall c r)) ∧
  (∀ (A v w X Y Z : Pt), v ≠ 0 → ‖w‖ = ‖v‖ → ⟪v, w⟫ = 0 → AffineIndependent ℝ ![X, Y, Z] →
    dist X Y + dist Y Z + dist Z X = 4 * ‖v‖ →
    area (convexHull ℝ {X, Y, Z}) < area (squareRegion A v w)) ∧
  (∀ (X Y Z X' Y' Z' : Pt), X ≠ Y → dist X Y = dist Y Z → dist Y Z = dist Z X →
    AffineIndependent ℝ ![X', Y', Z'] → ¬ (dist X' Y' = dist Y' Z' ∧ dist Y' Z' = dist Z' X') →
    dist X' Y' + dist Y' Z' + dist Z' X' = dist X Y + dist Y Z + dist Z X →
    area (convexHull ℝ {X', Y', Z'}) < area (convexHull ℝ {X, Y, Z}))

/-- Quintilian I.10.45: a larger perimeter can enclose a smaller area; on hills and valleys there
is more ground than sky above it. -/
def c39 : Prop :=
  (∃ (n m : ℕ) (P : Fin n → Pt) (Q : Fin m → Pt), ConvexPolygon P ∧ ConvexPolygon Q ∧
    perimeter Q < perimeter P ∧ area (region P) < area (region Q)) ∧
  ∀ (R : Set Pt) (f : Pt → ℝ), IsOpen R → IsConnected R → Bornology.IsBounded R →
    ContDiff ℝ 1 f → (∃ x ∈ R, ∃ y ∈ R, f x ≠ f y) →
    volume R < Measure.hausdorffMeasure 2 ((fun x : Pt => (!₂[x.ofLp 0, x.ofLp 1, f x] : E3)) '' R)

/-- 271 rods make a hexagon: 271 is a centred hexagonal number (nine rings about one rod). -/
def c34 : Prop := ∃ n : ℕ, 271 = 3 * n * (n + 1) + 1

/-- The three pipes 9, 6, 8 cun are whole cun; the reckonings of their "substance". -/
def c35 : Prop :=
  (25 : ℚ) * (3 + 6 / 25) = 81 ∧ (81 : ℕ) * 10 = 810 ∧ (30 : ℕ) * 2 = 60 ∧ (60 : ℕ) * 6 = 360 ∧
  (8 : ℕ) * 8 = 64 ∧ (64 : ℕ) * 10 = 640 ∧
  (9 : ℚ).den = 1 ∧ (6 : ℚ).den = 1 ∧ (8 : ℚ).den = 1

/-- Wang Chong: a pole leaned aslant cannot reach the ridge it reaches upright, the slant distance
exceeding the height. -/
def c47 : Prop :=
  ∀ (ℓ : AffineSubspace ℝ Pt) (F G R : Pt), Module.finrank ℝ ℓ.direction = 1 → F ∈ ℓ → G ∈ ℓ →
    R ∉ ℓ → (∀ X ∈ ℓ, ⟪R - F, X - F⟫ = 0) → G ≠ F → dist F R < dist G R

end OldestOpen.Listed.r3u32.Blind
