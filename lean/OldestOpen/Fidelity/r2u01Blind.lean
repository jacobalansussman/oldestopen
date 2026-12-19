import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Blind statements for unit r2u01 (Autolycus, Eudemus, Theophrastus, ps.-Aristotle *On indivisible lines*)

Conventions not fixed by the rules:

* Sphere (Autolycus): space is `V3 := Fin 3 → ℝ` with the dot product `⬝ᵥ`; the sphere is the unit sphere about
  the origin (all claims are invariant under similarities). The axis is a unit vector `u` (poles `±u`). Uniform
  rotation with angular speed `ω ≠ 0`: the point starting at `p` is at `rot u (ω * t) p` at time `t`
  (Rodrigues' formula). A circle on the sphere is `circ m d = {x | x ⬝ᵥ x = 1 ∧ m ⬝ᵥ x = d}` (`m` unit, `|d| < 1`);
  it is great iff `d = 0`; its poles are `±m`; "perpendicular to the axis" means `m = ±u`. The horizon is the fixed
  great circle `circ n 0`, the visible side `0 < n ⬝ᵥ x`. A point rises (sets) at `t` when its altitude `n ⬝ᵥ x(t)`
  is `0` and passes from negative to positive (positive to negative) there. Two circles touch when they meet in
  exactly one point. Arcs on parallels are similar when they are swept by the same rotation angle.
* Plane (Eudemus, ps.-Aristotle): `Pt`, `area`, `Constructible` of `OldestOpen.Euclid`. The segment of the circle
  `(O, r)` cut off by the chord `AB` on the side of `P` is the disc intersected with the closed half-plane of `AB`
  containing `P` (`capToward`), the one on the side away from `Q` is `capAway`. Similar segments are "the same part
  of the circle" (Simplicius's own definition at 61.9), i.e. the same ratio of area to the whole disc.
-/

namespace OldestOpen.Listed.r2u01.Blind

open OldestOpen.Euclid EuclideanGeometry Matrix Real

/-! ## Autolycus, *On the moving sphere* -/

/-- `c01` (Def. 2): a point moving uniformly (equal distances in equal times) along a line traverses two stretches
in times proportional to the stretches. The motion is a strictly increasing position `s` along the line. -/
def c01 : Prop :=
  ∀ s : ℝ → ℝ, StrictMono s → (∀ a b c d : ℝ, b - a = d - c → s b - s a = s d - s c) →
    ∀ a b c d : ℝ, a < b → c < d → (b - a) / (d - c) = (s b - s a) / (s d - s c)

abbrev V3 := Fin 3 → ℝ

/-- Rotation by angle `θ` about the unit axis `u` (Rodrigues). -/
noncomputable def rot (u : V3) (θ : ℝ) (p : V3) : V3 :=
  Real.cos θ • p + Real.sin θ • crossProduct u p + ((1 - Real.cos θ) * (u ⬝ᵥ p)) • u

/-- The circle cut from the unit sphere by the plane `m ⬝ᵥ x = d`. -/
def circ (m : V3) (d : ℝ) : Set V3 := {x | x ⬝ᵥ x = 1 ∧ m ⬝ᵥ x = d}

/-- Altitude above the horizon `circ n 0` at time `t` of the point starting at `p`. -/
noncomputable def alt (u n : V3) (ω : ℝ) (p : V3) (t : ℝ) : ℝ := n ⬝ᵥ rot u (ω * t) p

def RisesAt (u n : V3) (ω : ℝ) (p : V3) (t : ℝ) : Prop :=
  alt u n ω p t = 0 ∧ ∃ ε > 0, (∀ s ∈ Set.Ioo (t - ε) t, alt u n ω p s < 0) ∧
    ∀ s ∈ Set.Ioo t (t + ε), 0 < alt u n ω p s

def SetsAt (u n : V3) (ω : ℝ) (p : V3) (t : ℝ) : Prop :=
  alt u n ω p t = 0 ∧ ∃ ε > 0, (∀ s ∈ Set.Ioo (t - ε) t, 0 < alt u n ω p s) ∧
    ∀ s ∈ Set.Ioo t (t + ε), alt u n ω p s < 0

/-- The arc traversed between times `t₁` and `t₂`. -/
noncomputable def arcT (u : V3) (ω : ℝ) (p : V3) (t₁ t₂ : ℝ) : Set V3 :=
  (fun t => rot u (ω * t) p) '' Set.Icc t₁ t₂

/-- Arcs of parallels (about the axis `u`) swept by one and the same rotation angle. -/
def SimArc (u : V3) (A B : Set V3) : Prop :=
  ∃ x y : V3, ∃ β : ℝ, A = (fun φ => rot u φ x) '' Set.uIcc 0 β ∧ B = (fun φ => rot u φ y) '' Set.uIcc 0 β

/-- `c02` (Prop. 1): every point of the surface off the axis describes the parallel circle perpendicular to the
axis with the sphere's poles. -/
def c02 : Prop :=
  ∀ u : V3, u ⬝ᵥ u = 1 → ∀ ω : ℝ, ω ≠ 0 → ∀ p : V3, p ⬝ᵥ p = 1 → p ≠ u → p ≠ -u →
    Set.range (fun t => rot u (ω * t) p) = circ u (u ⬝ᵥ p)

/-- `c03` (Prop. 2): in the same time all points traverse similar arcs of their parallels. -/
def c03 : Prop :=
  ∀ u : V3, u ⬝ᵥ u = 1 → ∀ ω : ℝ, ω ≠ 0 → ∀ p q : V3, p ⬝ᵥ p = 1 → q ⬝ᵥ q = 1 → p ≠ u → p ≠ -u →
    q ≠ u → q ≠ -u → ∀ t₁ t₂ : ℝ, t₁ < t₂ → SimArc u (arcT u ω p t₁ t₂) (arcT u ω q t₁ t₂)

/-- `c04` (Prop. 3): arcs that points traverse in equal times (not necessarily the same times) are similar. -/
def c04 : Prop :=
  ∀ u : V3, u ⬝ᵥ u = 1 → ∀ ω : ℝ, ω ≠ 0 → ∀ p q : V3, p ⬝ᵥ p = 1 → q ⬝ᵥ q = 1 → p ≠ u → p ≠ -u →
    q ≠ u → q ≠ -u → ∀ t₁ t₂ t₃ t₄ : ℝ, t₁ < t₂ → t₂ - t₁ = t₄ - t₃ →
      SimArc u (arcT u ω p t₁ t₂) (arcT u ω q t₃ t₄)

/-- `c05` (Prop. 4): horizon a great circle perpendicular to the axis: no point rises or sets; visible points are
always visible, invisible always invisible. -/
def c05 : Prop :=
  ∀ u : V3, u ⬝ᵥ u = 1 → ∀ ω : ℝ, ω ≠ 0 → ∀ n : V3, (n = u ∨ n = -u) → ∀ p : V3, p ⬝ᵥ p = 1 →
    (∀ t, ¬ RisesAt u n ω p t ∧ ¬ SetsAt u n ω p t) ∧
    (0 < n ⬝ᵥ p → ∀ t, 0 < alt u n ω p t) ∧ (n ⬝ᵥ p < 0 → ∀ t, alt u n ω p t < 0)

/-- `c06` (Prop. 5): horizon through the poles: every point (off the axis; the poles lie on the horizon and do not
move) rises and sets and is as long above as below the horizon in each revolution. -/
def c06 : Prop :=
  ∀ u : V3, u ⬝ᵥ u = 1 → ∀ ω : ℝ, ω ≠ 0 → ∀ n : V3, n ⬝ᵥ n = 1 → n ⬝ᵥ u = 0 →
    ∀ p : V3, p ⬝ᵥ p = 1 → p ≠ u → p ≠ -u →
      (∃ t, RisesAt u n ω p t) ∧ (∃ t, SetsAt u n ω p t) ∧
      ∀ t₀ : ℝ, MeasureTheory.volume {t ∈ Set.Icc t₀ (t₀ + 2 * π / |ω|) | 0 < alt u n ω p t} =
        MeasureTheory.volume {t ∈ Set.Icc t₀ (t₀ + 2 * π / |ω|) | alt u n ω p t < 0}

/-- The pole of the sphere on the visible side of the horizon `circ n 0`. -/
noncomputable def visPole (u n : V3) : V3 := if 0 < n ⬝ᵥ u then u else -u

/-- Oblique horizon: a great circle neither perpendicular to the axis nor through the poles. -/
def Oblique (u n : V3) : Prop := n ⬝ᵥ n = 1 ∧ n ⬝ᵥ u ≠ 0 ∧ n ≠ u ∧ n ≠ -u

def Touch (A B : Set V3) : Prop := ∃! x, x ∈ A ∧ x ∈ B

/-- `c07` (Prop. 6): an oblique horizon touches two equal parallel circles; the one by the visible pole is always
visible, the one by the invisible pole always invisible (the point of contact lies on the horizon). -/
def c07 : Prop :=
  ∀ u : V3, u ⬝ᵥ u = 1 → ∀ ω : ℝ, ω ≠ 0 → ∀ n : V3, Oblique u n →
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ Touch (circ n 0) (circ (visPole u n) c) ∧
      Touch (circ n 0) (circ (visPole u n) (-c)) ∧
      (∀ x ∈ circ (visPole u n) c, ∀ t, 0 ≤ alt u n ω x t) ∧
      (∀ x ∈ circ (visPole u n) (-c), ∀ t, alt u n ω x t ≤ 0)

/-- `c08` (Prop. 7): oblique horizon; a parallel cutting it makes all its risings at one and the same point of the
horizon and all its settings at one and the same point, and keeps the same inclination to the horizon (it is carried
onto itself). -/
def c08 : Prop :=
  ∀ u : V3, u ⬝ᵥ u = 1 → ∀ ω : ℝ, ω ≠ 0 → ∀ n : V3, Oblique u n → ∀ c : ℝ,
    (∃ x y, x ≠ y ∧ x ∈ circ u c ∩ circ n 0 ∧ y ∈ circ u c ∩ circ n 0) →
    ∃ a b : V3, (∀ p ∈ circ u c, ∀ t, RisesAt u n ω p t → rot u (ω * t) p = a) ∧
      (∀ p ∈ circ u c, ∀ t, SetsAt u n ω p t → rot u (ω * t) p = b) ∧
      ∀ t, rot u (ω * t) '' circ u c = circ u c

/-- `c09` (Prop. 8): great circles touching the same parallels as the horizon come onto the horizon as the sphere
turns. -/
def c09 : Prop :=
  ∀ u : V3, u ⬝ᵥ u = 1 → ∀ ω : ℝ, ω ≠ 0 → ∀ n : V3, Oblique u n → ∀ c : ℝ, 0 < c → c < 1 →
    Touch (circ n 0) (circ u c) → Touch (circ n 0) (circ u (-c)) →
    ∀ m : V3, m ⬝ᵥ m = 1 → Touch (circ m 0) (circ u c) → Touch (circ m 0) (circ u (-c)) →
      ∃ t, rot u (ω * t) '' circ m 0 = circ n 0

/-- `c10` (Prop. 9): oblique horizon; of points rising together, the one nearer the visible pole sets later; of
points setting together, the one nearer the visible pole rose earlier (next setting after, last rising before). -/
def c10 : Prop :=
  ∀ u : V3, u ⬝ᵥ u = 1 → ∀ ω : ℝ, ω ≠ 0 → ∀ n : V3, Oblique u n → ∀ p q : V3, p ⬝ᵥ p = 1 → q ⬝ᵥ q = 1 →
    visPole u n ⬝ᵥ q < visPole u n ⬝ᵥ p → ∀ t₀ : ℝ,
      (RisesAt u n ω p t₀ → RisesAt u n ω q t₀ → ∀ tp tq, t₀ < tp → SetsAt u n ω p tp →
        (∀ s ∈ Set.Ioo t₀ tp, ¬ SetsAt u n ω p s) → t₀ < tq → SetsAt u n ω q tq →
        (∀ s ∈ Set.Ioo t₀ tq, ¬ SetsAt u n ω q s) → tq < tp) ∧
      (SetsAt u n ω p t₀ → SetsAt u n ω q t₀ → ∀ tp tq, tp < t₀ → RisesAt u n ω p tp →
        (∀ s ∈ Set.Ioo tp t₀, ¬ RisesAt u n ω p s) → tq < t₀ → RisesAt u n ω q tq →
        (∀ s ∈ Set.Ioo tq t₀, ¬ RisesAt u n ω q s) → tp < tq)

/-- `c11` (Prop. 10): oblique horizon; a (moving) circle through the poles is perpendicular to the horizon exactly
twice in one revolution. -/
def c11 : Prop :=
  ∀ u : V3, u ⬝ᵥ u = 1 → ∀ ω : ℝ, ω ≠ 0 → ∀ n : V3, Oblique u n → ∀ m : V3, m ⬝ᵥ m = 1 → m ⬝ᵥ u = 0 →
    ∀ t₀ : ℝ, {t ∈ Set.Ico t₀ (t₀ + 2 * π / |ω|) | n ⬝ᵥ rot u (ω * t) m = 0}.ncard = 2

/-- `c12` (Prop. 11): oblique horizon touching the parallels at height `±c`; another oblique great circle touching
larger parallels (height `±c'`, `c' < c`) rises and sets along the whole arc of the horizon between them. -/
def c12 : Prop :=
  ∀ u : V3, u ⬝ᵥ u = 1 → ∀ ω : ℝ, ω ≠ 0 → ∀ n : V3, Oblique u n → ∀ c c' : ℝ, 0 < c' → c' < c → c < 1 →
    Touch (circ n 0) (circ u c) → Touch (circ n 0) (circ u (-c)) →
    ∀ m : V3, Oblique u m → Touch (circ m 0) (circ u c') → Touch (circ m 0) (circ u (-c')) →
      (⋃ t : ℝ, rot u (ω * t) '' circ m 0 ∩ circ n 0) = {x ∈ circ n 0 | |u ⬝ᵥ x| ≤ c'}

/-- `c13` (Prop. 12): a fixed circle always bisecting a moving circle, neither perpendicular to the axis nor through
the poles: both are great circles. -/
def c13 : Prop :=
  ∀ u : V3, u ⬝ᵥ u = 1 → ∀ ω : ℝ, ω ≠ 0 → ∀ (a b : V3) (d e : ℝ), a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 →
    |d| < 1 → |e| < 1 → a ≠ u → a ≠ -u → b ≠ u → b ≠ -u →
    ¬ (u ∈ circ a d ∧ -u ∈ circ a d) → ¬ (u ∈ circ b e ∧ -u ∈ circ b e) →
    (∀ t, ∃ x y : V3, x ≠ y ∧ circ a d ∩ rot u (ω * t) '' circ b e = {x, y} ∧
      x + y = (2 * e) • rot u (ω * t) b) →
    d = 0 ∧ e = 0

/-! ## Eudemus -/

/-- `c14`: the ratios of the three consonances (fourth 4:3, fifth 3:2, octave 2:1) have their terms within the
first nine numbers, and 2, 3, 4 make nine. -/
def c14 : Prop :=
  (∀ r ∈ [((4 : ℕ), (3 : ℕ)), (3, 2), (2, 1)], 1 ≤ r.2 ∧ r.2 < r.1 ∧ r.1 ≤ 9) ∧ 2 + 3 + 4 = 9

/-- `c19`: when two straight lines cut one another, the vertical angles are equal (Elements I.15). -/
def c19 : Prop :=
  ∀ A B C D O : Pt, Sbtw ℝ A O B → Sbtw ℝ C O D → C ∉ line[ℝ, A, B] → ∠ A O C = ∠ B O D

/-- `c20`: on a given straight line at a given point to construct a rectilinear angle equal to a given one
(Elements I.23). -/
def c20 : Prop :=
  ∀ A B C D E : Pt, A ≠ B → 0 < ∠ D C E → ∠ D C E < π → D ≠ C → E ≠ C →
    ∃ F : Pt, Constructible {A, B, C, D, E} F ∧ F ≠ A ∧ ∠ F A B = ∠ D C E

/-- `c21`: the theorem Eudemus refers to Thales (Elements I.26): triangles with two angles equal and one side equal
(the side between them, or one opposite an equal angle) are equal in all respects. -/
def c21 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    ∠ A B C = ∠ D E F → ∠ B C A = ∠ E F D → (dist B C = dist E F ∨ dist A B = dist D E) →
      dist A B = dist D E ∧ dist B C = dist E F ∧ dist C A = dist F D ∧ ∠ B A C = ∠ E D F

/-- `c22`: every triangle has its interior angles equal to two right angles (Elements I.32). -/
def c22 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C + ∠ A B C + ∠ B C A = π

/-- `c23`: to apply to a given straight line, in a given rectilinear angle, a parallelogram equal to a given
triangle (Elements I.44). -/
def c23 : Prop :=
  ∀ A B C D E F G H : Pt, A ≠ B → AffineIndependent ℝ ![C, D, E] → F ≠ G → H ≠ G → 0 < ∠ F G H → ∠ F G H < π →
    ∃ P Q : Pt, Constructible {A, B, C, D, E, F, G, H} P ∧ Constructible {A, B, C, D, E, F, G, H} Q ∧
      P ≠ A ∧ Q - B = P - A ∧ ∠ P A B = ∠ F G H ∧
      area (convexHull ℝ {A, B, Q, P}) = area (convexHull ℝ {C, D, E})

/-- Data of a circular segment: circle `(O, r)`, chord `AB`, `P` a point of the arc. -/
def IsSeg (O : Pt) (r : ℝ) (A B P : Pt) : Prop :=
  0 < r ∧ dist A O = r ∧ dist B O = r ∧ dist P O = r ∧ A ≠ B ∧ P ∉ line[ℝ, A, B]

/-- The segment of the disc `(O, r)` cut off by the chord `AB` on the side of `P`. -/
noncomputable def capToward (O : Pt) (r : ℝ) (A B P : Pt) : Set Pt :=
  Metric.closedBall O r ∩ {x | ¬ (line[ℝ, A, B]).SOppSide x P}

/-- The segment of the disc `(O, r)` cut off by the chord `AB` on the side away from `Q`. -/
noncomputable def capAway (O : Pt) (r : ℝ) (A B Q : Pt) : Set Pt :=
  Metric.closedBall O r ∩ {x | ¬ (line[ℝ, A, B]).SSameSide x Q}

/-- Similar segments: the same part of their circles. -/
def SimSeg (s : Set Pt) (O : Pt) (r : ℝ) (s' : Set Pt) (O' : Pt) (r' : ℝ) : Prop :=
  area s / area (Metric.closedBall O r) = area s' / area (Metric.closedBall O' r')

/-- `c24`: similar segments are to one another as the squares on their bases; shown from circles being as the
squares on their diameters (Elements XII.2). -/
def c24 : Prop :=
  (∀ (O O' : Pt) (r r' : ℝ) (A B P A' B' P' : Pt), IsSeg O r A B P → IsSeg O' r' A' B' P' →
    SimSeg (capToward O r A B P) O r (capToward O' r' A' B' P') O' r' →
    area (capToward O r A B P) / area (capToward O' r' A' B' P') = dist A B ^ 2 / dist A' B' ^ 2) ∧
  ∀ (O O' : Pt) (r r' : ℝ), 0 < r → 0 < r' →
    area (Metric.closedBall O r) / area (Metric.closedBall O' r') = (2 * r) ^ 2 / (2 * r') ^ 2

open scoped Classical in
/-- Angular measure of the arc of the segment `capToward O r A B P`. -/
noncomputable def arcAngle (O : Pt) (A B P : Pt) : ℝ :=
  if (line[ℝ, A, B]).SSameSide O P then 2 * π - ∠ A O B
  else if (line[ℝ, A, B]).SOppSide O P then ∠ A O B else π

/-- `c25`: similar segments admit equal angles; the angles in semicircles are right, in greater segments less than
right, in lesser greater than right, and by as much (proportionally) as the segment's arc exceeds or falls short
of the semicircle's. -/
def c25 : Prop :=
  (∀ (O O' : Pt) (r r' : ℝ) (A B P A' B' P' : Pt), IsSeg O r A B P → IsSeg O' r' A' B' P' →
    SimSeg (capToward O r A B P) O r (capToward O' r' A' B' P') O' r' → ∠ A P B = ∠ A' P' B') ∧
  (∀ (O : Pt) (r : ℝ) (A B P : Pt), IsSeg O r A B P →
    (O ∈ line[ℝ, A, B] → ∠ A P B = π / 2) ∧
    ((line[ℝ, A, B]).SSameSide O P → ∠ A P B < π / 2) ∧
    ((line[ℝ, A, B]).SOppSide O P → π / 2 < ∠ A P B)) ∧
  ∃ k : ℝ, 0 < k ∧ ∀ (O : Pt) (r : ℝ) (A B P : Pt), IsSeg O r A B P →
    π / 2 - ∠ A P B = k * (arcAngle O A B P - π)

/-- `c26`: the lune on an isosceles right triangle `ABC` (right angle at `C`): the semicircle on `AB` through `C`,
less the segment on `AB` toward `C` similar to the segment cut off by `AC`, equals the triangle. -/
def c26 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist C A = dist C B → ∠ A C B = π / 2 →
    ∀ (O' : Pt) (r' : ℝ), 0 < r' → dist A O' = r' → dist B O' = r' →
      SimSeg (capToward O' r' A B C) O' r' (capAway (midpoint ℝ A B) (dist A B / 2) A C B) (midpoint ℝ A B)
        (dist A B / 2) →
      area (capToward (midpoint ℝ A B) (dist A B / 2) A B C \ capToward O' r' A B C) =
        area (convexHull ℝ {A, B, C})

/-- `c27`: the trapezium `BACD` with `AC ∥ BD`, `BA = AC = CD`, `BD² = 3·BA²` lies in a circle; the angle standing
on `BD` is acute, so the outer arc of the lune (the circle's segment on `BD` toward `A`) is greater than a
semicircle; the lune cut off by the segment on `BD` similar to those on the equal sides equals the trapezium. -/
def c27 : Prop :=
  ∀ B A C D : Pt, A ≠ B → (line[ℝ, B, D]).SSameSide A C → (line[ℝ, A, C]).Parallel (line[ℝ, B, D]) →
    dist B A = dist A C → dist A C = dist C D → dist B D ^ 2 = 3 * dist B A ^ 2 →
    (∃ (O : Pt) (r : ℝ), dist B O = r ∧ dist A O = r ∧ dist C O = r ∧ dist D O = r) ∧
    ∠ B C D < π / 2 ∧
    ∀ (O : Pt) (r : ℝ), dist B O = r → dist A O = r → dist C O = r → dist D O = r →
      (line[ℝ, B, D]).SSameSide O A ∧
      ∀ (O' : Pt) (r' : ℝ), 0 < r' → dist B O' = r' → dist D O' = r' →
        SimSeg (capToward O' r' B D A) O' r' (capAway O r B A C) O r →
        area (capToward O r B D A \ capToward O' r' B D A) = area (convexHull ℝ {B, A, C, D})

/-- Hippocrates' configuration for the lune with outer arc less than a semicircle: circle centre `K`, diameter `AB`;
`Z` on the perpendicular bisector of `KB`; `E` on the circle with `Z` strictly between `E` and `B` (verging to `B`),
`EZ² = (3/2)·KB²`; `H` on line `KZ` with `EH ∥ AB`. -/
def Hippo (A B K E Z H : Pt) : Prop :=
  A ≠ B ∧ K = midpoint ℝ A B ∧ dist Z K = dist Z B ∧ dist E K = dist B K ∧ Sbtw ℝ E Z B ∧
    dist E Z ^ 2 = 3 / 2 * dist B K ^ 2 ∧ H ∈ line[ℝ, K, Z] ∧ H - E ∈ (line[ℝ, A, B]).direction

/-- `c28`: in that configuration `BH = EK`, the trapezium `EKBH` lies in a circle, the segment of the circle about
`EZH` on `EZ` is similar to that on `EK`, and the lune (outer arc `EKBH`, inner arc `EZH`) equals the figure of the
three triangles `BZH`, `BZK`, `EKZ`. -/
def c28 : Prop :=
  ∀ A B K E Z H : Pt, Hippo A B K E Z H →
    dist B H = dist E K ∧
    (∃ (L : Pt) (ρ : ℝ), dist E L = ρ ∧ dist K L = ρ ∧ dist B L = ρ ∧ dist H L = ρ) ∧
    ∀ (L : Pt) (ρ : ℝ), dist E L = ρ → dist K L = ρ → dist B L = ρ → dist H L = ρ →
    ∀ (O' : Pt) (r' : ℝ), dist E O' = r' → dist Z O' = r' → dist H O' = r' →
      SimSeg (capAway O' r' E Z H) O' r' (capAway L ρ E K B) L ρ ∧
      area (capToward L ρ E H K \ capToward O' r' E H Z) =
        area (convexHull ℝ {B, Z, H} ∪ convexHull ℝ {B, Z, K} ∪ convexHull ℝ {E, K, Z})

/-- `c29`: the outer arc of this lune is less than a semicircle because the angle `EKH` is obtuse: the angle at `Z`
of `BKZ` exceeds that at `K` so `KB > BZ`; `EB : BK = EK : KZ`; `EK² > 2·KZ²`; `EZ² > EK² + KZ²`. -/
def c29 : Prop :=
  ∀ A B K E Z H : Pt, Hippo A B K E Z H →
    ∠ K Z B > ∠ Z K B ∧ dist K B > dist B Z ∧ dist E B / dist B K = dist E K / dist K Z ∧
    dist E K ^ 2 > 2 * dist K Z ^ 2 ∧ dist E Z ^ 2 > dist E K ^ 2 + dist K Z ^ 2 ∧ ∠ E K H > π / 2 ∧
    ∀ (L : Pt) (ρ : ℝ), dist E L = ρ → dist K L = ρ → dist B L = ρ → dist H L = ρ →
      (line[ℝ, E, H]).SOppSide L K

/-- `c30`: every lune can be squared: for any lune (a disc segment on chord `AB` less a smaller segment on the same
chord and side), a square equal to it can be constructed from the given points. -/
def c30 : Prop :=
  ∀ A B O O' Q : Pt, A ≠ B → O ≠ O' → dist B O = dist A O → dist B O' = dist A O' → Q ∉ line[ℝ, A, B] →
    capToward O' (dist A O') A B Q ⊆ capToward O (dist A O) A B Q →
    ∃ P₁ P₂ : Pt, Constructible {A, B, O, O', Q} P₁ ∧ Constructible {A, B, O, O', Q} P₂ ∧
      dist P₁ P₂ ^ 2 = area (capToward O (dist A O) A B Q \ capToward O' (dist A O') A B Q)

/-- `c31`: two circles about `K`, outer diameter six times the inner in square; hexagon `ABCDEF` (consecutive
`A, B, C`) in the inner; `KA, KB, KC` produced to `H, Θ, I` on the outer. Then `HI² = 3·HΘ²`; the segment on `HI`
similar to that on `HΘ` equals the segments on `HΘ, ΘI` and the six inner segments; the lune `HΘI` together with
the six inner segments equals the triangle `HΘI`; triangle and hexagon equal the lune and the inner circle. -/
def c31 : Prop :=
  ∀ (K A B C : Pt) (ρ R : ℝ), 0 < ρ → (2 * R) ^ 2 = 6 * (2 * ρ) ^ 2 → 0 < R →
    dist A K = ρ → dist B K = ρ → dist C K = ρ → dist A B = ρ → dist B C = ρ → A ≠ C →
    let H := K + (R / ρ) • (A - K)
    let Θ := K + (R / ρ) • (B - K)
    let I := K + (R / ρ) • (C - K)
    let hex := convexHull ℝ {A, B, C, K + (K - A), K + (K - B), K + (K - C)}
    dist H I ^ 2 = 3 * dist H Θ ^ 2 ∧
    ∀ (O' : Pt) (r' : ℝ), 0 < r' → dist H O' = r' → dist I O' = r' →
      SimSeg (capToward O' r' H I Θ) O' r' (capAway K R H Θ K) K R →
      area (capToward O' r' H I Θ) = 2 * area (capAway K R H Θ K) + 6 * area (capAway K ρ A B K) ∧
      area (capToward K R H I Θ \ capToward O' r' H I Θ) + 6 * area (capAway K ρ A B K) =
        area (convexHull ℝ {H, Θ, I}) ∧
      area (convexHull ℝ {H, Θ, I}) + area hex =
        area (capToward K R H I Θ \ capToward O' r' H I Θ) + area (Metric.closedBall K ρ)

/-! ## ps.-Aristotle, *On indivisible lines* -/

/-- `c37`: (mathematical part) all lines commensurable (with a given line `a`) are measured by one length. -/
def c37 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ m : ℝ, 0 < m ∧ ∀ x : ℝ, 0 < x → (∃ q : ℚ, x / a = q) → ∃ k : ℕ, x = k * m

/-- `c38`: all squares on rational lines (commensurable in square with the assigned line `ρ`) are commensurable
with one another. -/
def c38 : Prop :=
  ∀ ρ x y : ℝ, 0 < ρ → 0 < x → 0 < y → (∃ q : ℚ, x ^ 2 / ρ ^ 2 = q) → (∃ q : ℚ, y ^ 2 / ρ ^ 2 = q) →
    ∃ q : ℚ, x ^ 2 / y ^ 2 = q

/-- `c41`: every (non-indivisible) line has infinitely many points of division, and can be cut in any prescribed
ratio. -/
def c41 : Prop :=
  ∀ A B : Pt, A ≠ B → {P | Sbtw ℝ A P B}.Infinite ∧
    ∀ m n : ℝ, 0 < m → 0 < n → ∃ P, Sbtw ℝ A P B ∧ dist A P / dist P B = m / n

/-- `c44`: not all lines commensurable (with a given line) have one common measure, and it is contradictory that
all lines have one common measure. -/
def c44 : Prop :=
  (∀ a : ℝ, 0 < a → ¬ ∃ m : ℝ, 0 < m ∧ ∀ x : ℝ, 0 < x → (∃ q : ℚ, x / a = q) → ∃ k : ℕ, x = k * m) ∧
  ¬ ∃ m : ℝ, 0 < m ∧ ∀ x : ℝ, 0 < x → ∃ k : ℕ, x = k * m

/-- `c46`: if there are indivisible lines (a length measuring every line), all lines are commensurable in length
and in square. -/
def c46 : Prop :=
  ∀ a : ℝ, 0 < a → (∀ x : ℝ, 0 < x → ∃ k : ℕ, x = k * a) →
    ∀ x y : ℝ, 0 < x → 0 < y → (∃ q : ℚ, x / y = q) ∧ ∃ q : ℚ, x ^ 2 / y ^ 2 = q

/-- `c47`: the area applied to a greater line gives a smaller breadth; the area equal to the squares on the
indivisible line `a` and the one-foot line, applied to the two-foot line, gives a breadth less than `a`
(as written; units of feet, `0 < a < 1`). -/
def c47 : Prop :=
  (∀ S l₁ l₂ : ℝ, 0 < S → 0 < l₁ → l₁ < l₂ → S / l₂ < S / l₁) ∧
  ∀ a : ℝ, 0 < a → a < 1 → (a ^ 2 + 1 ^ 2) / 2 < a

/-- `c48`: a triangle (equilateral) can be constructed from three equal given lines; in every equilateral triangle
the perpendicular falls on the middle of the base. -/
def c48 : Prop :=
  (∀ s : ℝ, 0 < s → ∃ A B C : Pt, dist A B = s ∧ dist B C = s ∧ dist C A = s) ∧
  ∀ A B C F : Pt, A ≠ B → dist A B = dist B C → dist B C = dist C A → F ∈ line[ℝ, B, C] →
    inner ℝ (A - F) (C - B) = 0 → F = midpoint ℝ B C

/-- Square `ABCD`. -/
def IsSquare (A B C D : Pt) : Prop := A ≠ B ∧ D - A = C - B ∧ dist A B = dist B C ∧ ∠ A B C = π / 2

/-- `c49`: in a square with a diagonal and the perpendicular on it drawn, the side is equal in square to the
perpendicular and half the diagonal. -/
def c49 : Prop :=
  ∀ A B C D F : Pt, IsSquare A B C D → F ∈ line[ℝ, A, C] → inner ℝ (B - F) (C - A) = 0 →
    dist A B ^ 2 = dist B F ^ 2 + (dist A C / 2) ^ 2

/-- `c50`: if the diagonal were a multiple of the (indivisible) side, its square would not be double the side's;
the diagonal less the side is less than the side; were the remainder equal to the side, the diagonal's square would
be fourfold. -/
def c50 : Prop :=
  ∀ A B C D : Pt, IsSquare A B C D →
    (∀ k : ℕ, dist A C = k * dist A B → dist A C ^ 2 ≠ 2 * dist A B ^ 2) ∧
    dist A C - dist A B < dist A B ∧
    (dist A C - dist A B = dist A B → dist A C ^ 2 = 4 * dist A B ^ 2)

end OldestOpen.Listed.r2u01.Blind
