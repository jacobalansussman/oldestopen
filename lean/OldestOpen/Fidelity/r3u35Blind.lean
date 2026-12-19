import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u35, blind statements (Hero, *Mechanica* II and *Metrica* I–III)

Conventions not fixed by the rules:
* *Mechanica*: claims about forces, levers, pulleys, screws, friction, speed and falling bodies are physics and
  get no Lean (c01–c15). Centres of gravity (II.35–41) are stated as mathematics: the centre of gravity of a
  uniform plane figure is the centroid of the region (`centroid`); the centre of weights `wᵢ` hung at points `pᵢ`
  is the weighted mean `(∑ wᵢ • pᵢ) / ∑ wᵢ`; the loads `wᵢ ≥ 0` borne by supports at the vertices of a triangle
  are any loads with the right total and the right centre (balance of forces and moments). In II.40 the triangle
  is treated as weightless (the text balances only the hung weights).
* `Pt` is the plane of `OldestOpen.Euclid.Basic`; `E3` is Euclidean space with Lebesgue volume `vol`.
  A plane in space is the image of `Pt` under `emb O u w` with `u, w` orthonormal.
* A quadrilateral `ABCD` (Metrica I.16, III.11–12) is convex: each diagonal separates the other two vertices;
  its region is the convex hull. In I.14 a rhombus / rhomboid is a parallelogram (`C - D = B - A`).
* A segment of a circle on the chord `AC` is the part of the disc on the closed side of `AC` containing the arc
  point `B` on the perpendicular from the midpoint of `AC`; its "height" triangle is `ABC`.
* A parabola is `y = k x²` (`k > 0`) in an arbitrary orthonormal frame of `Pt`; the triangle with the same base
  and height has its apex at an arc point farthest from the chord.
* Surface area of a sphere (Metrica I pr.) is the outer Minkowski content: the limit of
  `(vol (ball (r+ε)) - vol (ball r)) / ε`; the "greatest circle" is a disc of the same radius in `Pt`.
* Cones and cylinders are right circular (Euclid XI defs. 18, 21). A cube is the image of `[0,s]³` under an
  affine isometry; the two cylinders of Metrica II.15 have their axes through the centre parallel to two
  different edges and radius `s/2`.
* Metrica I.26: the numbers are those of the edition (211875 : 67441 and 197888 : 62351; the transcription has
  lost the myriad counts written over `μ`); "perimeter to diameter" of every circle is `π`.
* A "given ratio" in a construction is the ratio `dist K L / dist M N` of two segments among the data.
* Metrica III.10: the closing remark that D may lie anywhere is too vague and is not stated; D is on the line
  `BC` outside the segment. III.12: `E` is any point of the side `AD` ("the same being supposed"), and the part
  on `A`'s side of `EZ` is to the other part in the given ratio (as in III.11).
* Metrica I.27: "A, B, C, D or more" is read as four or more magnitudes.
-/

namespace OldestOpen.Listed.r3u35.Blind

open EuclideanGeometry OldestOpen.Euclid Real MeasureTheory RealInnerProductSpace Filter Topology

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume of a solid. -/
noncomputable def vol (s : Set E3) : ℝ := (volume s).toReal

/-- Centroid (centre of gravity of a uniform lamina) of a plane region. -/
noncomputable def centroid (s : Set Pt) : Pt := (area s)⁻¹ • ∫ x in s, x

/-- Three points not on a line. -/
def Triangle (a b c : Pt) : Prop := AffineIndependent ℝ ![a, b, c]

/-- The closed triangular region. -/
def tri (a b c : Pt) : Set Pt := convexHull ℝ {a, b, c}

/-- Rectilineal figure: a finite union of triangles with disjoint interiors. -/
def Rectilineal (s : Set Pt) : Prop :=
  ∃ (n : ℕ) (a b c : Fin n → Pt), 0 < n ∧ (∀ i, Triangle (a i) (b i) (c i)) ∧
    (∀ i j, i ≠ j → interior (tri (a i) (b i) (c i)) ∩ interior (tri (a j) (b j) (c j)) = ∅) ∧
    s = ⋃ i, tri (a i) (b i) (c i)

/-- Convex quadrilateral `ABCD` (vertices in order). -/
def Quad (a b c d : Pt) : Prop :=
  (line[ℝ, b, d]).SOppSide a c ∧ (line[ℝ, a, c]).SOppSide b d

/-- A plane in space through `O` spanned by the orthonormal `u, w`. -/
def emb (O u w : E3) (p : Pt) : E3 := O + (p 0) • u + (p 1) • w

def Ortho (u w : E3) : Prop := ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪u, w⟫ = 0

/-- Right circular cylinder: base centre `c`, unit axis `u`, radius `r`, height `h`. -/
def cyl (c u : E3) (r h : ℝ) : Set E3 :=
  {x | 0 ≤ ⟪x - c, u⟫ ∧ ⟪x - c, u⟫ ≤ h ∧ ‖(x - c) - ⟪x - c, u⟫ • u‖ ≤ r}

/-- Right circular cone with the same base and height (apex `c + h • u`). -/
def cone (c u : E3) (r h : ℝ) : Set E3 :=
  {x | 0 ≤ ⟪x - c, u⟫ ∧ ⟪x - c, u⟫ ≤ h ∧ ‖(x - c) - ⟪x - c, u⟫ • u‖ ≤ r * (1 - ⟪x - c, u⟫ / h)}

/-- Disc of centre `P`, radius `ρ`, in the plane through `P` normal to `n`. -/
def disc (P n : E3) (ρ : ℝ) : Set E3 := {x | ⟪x - P, n⟫ = 0 ∧ dist x P ≤ ρ}

/-- Pyramid (cone) on the base `S` with apex `H`. -/
def pyr (S : Set E3) (H : E3) : Set E3 :=
  {y | ∃ x ∈ S, ∃ t ∈ Set.Icc (0 : ℝ) 1, y = AffineMap.lineMap H x t}

/-- The frustum of `pyr S H` cut off by the plane at ratio `k` from the apex. -/
def frustum (S : Set E3) (H : E3) (k : ℝ) : Set E3 :=
  {y | ∃ x ∈ S, ∃ t ∈ Set.Icc k 1, y = AffineMap.lineMap H x t}

/-! ## Mechanica, centres of gravity -/

/-- II.35: the centroid of a triangle is the meeting point of two medians and divides each 2 : 1 (the median
splits the triangle into equal halves). -/
def c16 : Prop :=
  ∀ a b c : Pt, Triangle a b c →
    area (tri a b (midpoint ℝ b c)) = area (tri a (midpoint ℝ b c) c) ∧
    ∃ ξ : Pt, ξ ∈ line[ℝ, a, midpoint ℝ b c] ∧ ξ ∈ line[ℝ, b, midpoint ℝ a c] ∧
      centroid (tri a b c) = ξ ∧ dist a ξ = 2 * dist ξ (midpoint ℝ b c) ∧
      dist b ξ = 2 * dist ξ (midpoint ℝ a c)

/-- II.36: centroid of a quadrilateral from the centroids of the two triangles cut off by a diagonal. -/
def c17 : Prop :=
  ∀ a b c d : Pt, Triangle a b d → Triangle b c d → (line[ℝ, b, d]).SOppSide a c →
    ∀ ξ η θ : Pt, Sbtw ℝ a ξ (midpoint ℝ b d) → dist a ξ = 2 * dist ξ (midpoint ℝ b d) →
      Sbtw ℝ c η (midpoint ℝ b d) → dist c η = 2 * dist η (midpoint ℝ b d) →
      Wbtw ℝ ξ θ η → dist η θ * area (tri b c d) = dist θ ξ * area (tri a b d) →
      centroid (tri a b d) = ξ ∧ centroid (tri b c d) = η ∧ centroid (tri a b d ∪ tri b c d) = θ

/-- II.37: likewise for a pentagon and every polygon: the centroid of two rectilineal figures with disjoint
interiors divides the line joining their centroids inversely as their areas. -/
def c18 : Prop :=
  ∀ P Q : Set Pt, Rectilineal P → Rectilineal Q → interior P ∩ interior Q = ∅ →
    ∀ θ : Pt, Wbtw ℝ (centroid P) θ (centroid Q) →
      dist (centroid Q) θ * area Q = dist θ (centroid P) * area P → centroid (P ∪ Q) = θ

/-- II.38: a uniform triangle on supports at its vertices loads them equally. -/
def c19 : Prop :=
  ∀ a b c : Pt, Triangle a b c →
    (Wbtw ℝ a (centroid (tri a b c)) (midpoint ℝ b c) ∧
      dist a (centroid (tri a b c)) = 2 * dist (centroid (tri a b c)) (midpoint ℝ b c)) ∧
    ∀ wa wb wc : ℝ, 0 ≤ wa → 0 ≤ wb → 0 ≤ wc → wa + wb + wc = area (tri a b c) →
      wa • a + wb • b + wc • c = area (tri a b c) • centroid (tri a b c) → wa = wb ∧ wb = wc

/-- II.39: a weight `W` at any point `ε` of a triangle on vertex supports is shared as Hero says: with `δ` where
`αε` meets `βγ`, load at `δ` : load at `α` = `αε : εδ` and load at `γ` : load at `β` = `βδ : γδ`. -/
def c20 : Prop :=
  ∀ a b c ε δ : Pt, Triangle a b c → ε ∈ interior (tri a b c) → δ ∈ line[ℝ, a, ε] → Sbtw ℝ b δ c →
    ∀ W wa wb wc : ℝ, 0 < W → 0 ≤ wa → 0 ≤ wb → 0 ≤ wc → wa + wb + wc = W →
      wa • a + wb • b + wc • c = W • ε →
      (wb + wc) * dist ε δ = wa * dist a ε ∧ wc * dist c δ = wb * dist b δ

/-- II.40: the suspension point for known weights at the vertices of a triangle. -/
def c21 : Prop :=
  ∀ a b c δ ε : Pt, Triangle a b c → ∀ wa wb wc : ℝ, 0 < wa → 0 < wb → 0 < wc →
    Wbtw ℝ a δ b → dist b δ * wb = dist a δ * wa →
    Wbtw ℝ δ ε c → dist c ε * wc = dist ε δ * (wa + wb) →
      (wa + wb) • δ = wa • a + wb • b ∧ (wa + wb + wc) • ε = wa • a + wb • b + wc • c ∧
      ε ∈ interior (tri a b c)

/-- II.41: the same for a polygon (Hero's pentagon `αβγδε`) with known weights at its vertices. -/
def c22 : Prop :=
  ∀ a b c d e ξ η θ κ : Pt, ∀ wa wb wc wd we : ℝ,
    0 < wa → 0 < wb → 0 < wc → 0 < wd → 0 < we →
    Wbtw ℝ a ξ b → dist b ξ * wb = dist ξ a * wa →
    Wbtw ℝ d η e → dist d η * wd = dist η e * we →
    Wbtw ℝ ξ θ η → dist η θ * (wd + we) = dist θ ξ * (wa + wb) →
    Wbtw ℝ c κ θ → dist c κ * wc = dist κ θ * (wa + wb + wd + we) →
      (wa + wb) • ξ = wa • a + wb • b ∧ (wd + we) • η = wd • d + we • e ∧
      (wa + wb + wd + we) • θ = wa • a + wb • b + wd • d + we • e ∧
      (wa + wb + wc + wd + we) • κ = wa • a + wb • b + wc • c + wd • d + we • e

/-! ## Metrica I -/

/-- I pr.: a cylinder is three times the cone on the same base and height; circles are as the squares on
their diameters. -/
def c23 : Prop :=
  (∀ (c u : E3) (r h : ℝ), ‖u‖ = 1 → 0 < r → 0 < h → vol (cyl c u r h) = 3 * vol (cone c u r h)) ∧
  (∀ (p q : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    area (Metric.closedBall p r₁) / area (Metric.closedBall q r₂) = (2 * r₁) ^ 2 / (2 * r₂) ^ 2)

/-- I pr.: the surface of a sphere is four times its greatest circle; the sphere is two thirds of the
circumscribed cylinder. -/
def c24 : Prop :=
  (∀ (c : E3) (r : ℝ), 0 < r →
    Tendsto (fun ε => (vol (Metric.closedBall c (r + ε)) - vol (Metric.closedBall c r)) / ε) (𝓝[>] 0)
      (𝓝 (4 * area (Metric.closedBall (0 : Pt) r)))) ∧
  (∀ (c u : E3) (r : ℝ), ‖u‖ = 1 → 0 < r →
    vol (Metric.closedBall c r) = 2 / 3 * vol (cyl (c - r • u) u r (2 * r)))

/-- I.4: the angle at `A` is right, acute or obtuse as `BC²` equals, is less than, or exceeds `BA² + AC²`. -/
def c25 : Prop :=
  ∀ A B C : Pt, Triangle A B C →
    (dist B C ^ 2 = dist B A ^ 2 + dist A C ^ 2 → ∠ B A C = π / 2) ∧
    (dist B C ^ 2 < dist B A ^ 2 + dist A C ^ 2 → ∠ B A C < π / 2) ∧
    (dist B C ^ 2 > dist B A ^ 2 + dist A C ^ 2 → ∠ B A C > π / 2)

/-- I.7: for numbers `AB, BC`, `AB·BC` is the side of `AB²·BC²` (with the proportions used). -/
def c26 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    m * (m * n) = n * m ^ 2 ∧ m * n ^ 2 = n * (m * n) ∧ m ^ 2 * n ^ 2 = (m * n) * (m * n) ∧
    Nat.sqrt (m ^ 2 * n ^ 2) = m * n

/-- I.8: the square root of 720. -/
def c27 : Prop :=
  (¬ ∃ q : ℚ, q ^ 2 = 720) ∧ (729 : ℕ) = 27 ^ 2 ∧
  (∀ n : ℕ, |(729 : ℤ) - 720| ≤ |(n : ℤ) ^ 2 - 720|) ∧
  (720 : ℚ) / 27 = 26 + 2 / 3 ∧
  ((720 : ℚ) / 27 + 27) / 2 = 26 + 1 / 2 + 1 / 3 ∧
  (((720 : ℚ) / 27 + 27) / 2) ^ 2 = 720 + 1 / 36 ∧
  (let x₁ : ℚ := ((720 : ℚ) / 27 + 27) / 2
   |((720 / x₁ + x₁) / 2) ^ 2 - 720| < 1 / 36)

/-- I.8: Heron's formula. -/
def c28 : Prop :=
  ∀ a b c : Pt, Triangle a b c →
    area (tri a b c) ^ 2 =
      (dist a b + dist b c + dist c a) / 2 * ((dist a b + dist b c + dist c a) / 2 - dist a b) *
        ((dist a b + dist b c + dist c a) / 2 - dist b c) * ((dist a b + dist b c + dist c a) / 2 - dist c a)

/-- I.14: a rhombus or rhomboid is measured from its sides and one diagonal, as two triangles. -/
def c29 : Prop :=
  ∀ a b c d : Pt, Triangle a b d → c - d = b - a →
    area (convexHull ℝ {a, b, c, d}) = area (tri a b d) + area (tri c b d) ∧
    (dist a b = dist a d → dist a b = dist a d ∧ dist c b = dist c d) ∧
    (dist a b ≠ dist a d → ∠ b a d ≠ π / 2 → ∠ b a d ≠ π / 2 ∧ ∠ b c d ≠ π / 2) ∧
    ∀ a' b' c' d' : Pt, Triangle a' b' d' → c' - d' = b' - a' →
      dist a' b' = dist a b → dist a' d' = dist a d → dist b' d' = dist b d →
      area (convexHull ℝ {a', b', c', d'}) = area (convexHull ℝ {a, b, c, d})

/-- I.16: the sides alone do not determine a quadrilateral's area; with one diagonal they do. -/
def c30 : Prop :=
  (∀ a b c d : Pt, Quad a b c d → ∃ a' b' c' d' : Pt, Quad a' b' c' d' ∧
    dist a' b' = dist a b ∧ dist b' c' = dist b c ∧ dist c' d' = dist c d ∧ dist d' a' = dist d a ∧
    area (convexHull ℝ {a', b', c', d'}) ≠ area (convexHull ℝ {a, b, c, d})) ∧
  (∀ a b c d a' b' c' d' : Pt, Quad a b c d → Quad a' b' c' d' →
    dist a' b' = dist a b → dist b' c' = dist b c → dist c' d' = dist c d → dist d' a' = dist d a →
    dist a' c' = dist a c → area (convexHull ℝ {a', b', c', d'}) = area (convexHull ℝ {a, b, c, d}))

/-- I.17 lemma: right angle at `C`, angle at `A` two fifths of a right angle ⇒ `(BA + AC)² = 5·AC²`. -/
def c31 : Prop :=
  ∀ A B C : Pt, Triangle A B C → ∠ A C B = π / 2 → ∠ B A C = 2 / 5 * (π / 2) →
    (dist B A + dist A C) ^ 2 = 5 * dist A C ^ 2

/-- I.18: no square number is five times a square number. -/
def c32 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → m ^ 2 ≠ 5 * n ^ 2

/-- I.26: perimeter : diameter lies between 211875 : 67441 and 197888 : 62351. -/
def c34 : Prop := (211875 : ℝ) / 67441 < π ∧ π < (197888 : ℝ) / 62351

/-- I.27: magnitudes each four times the next: a third of the first equals the rest plus a third of the last. -/
def c35 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℝ), 3 ≤ n → (∀ i, 0 < a i) → (∀ i < n, a i = 4 * a (i + 1)) →
    a 0 / 3 = (∑ i ∈ Finset.Icc 1 n, a i) + a n / 3

/-- Circle-segment set-up: centre `O`, `A ≠ C` on the circle, `B` the arc point over the midpoint `Δ`. -/
def SegData (O A B C : Pt) : Prop :=
  A ≠ C ∧ dist A O = dist C O ∧ dist B O = dist A O ∧ ⟪B - midpoint ℝ A C, C - A⟫ = 0

/-- The segment on the chord `AC` on the side of `B`. -/
def segment (O A B C : Pt) : Set Pt :=
  {X | dist X O ≤ dist A O ∧ (X ∈ line[ℝ, A, C] ∨ (line[ℝ, A, C]).SSameSide X B)}

/-- I.28: `BΔ < 4/3 · EZ`. -/
def c36 : Prop :=
  ∀ O A B C Z : Pt, SegData O A B C →
    dist Z O = dist A O → ⟪Z - midpoint ℝ A (midpoint ℝ A C), C - A⟫ = 0 →
    (line[ℝ, A, C]).SSameSide Z B →
      dist B (midpoint ℝ A C) < 4 / 3 * dist (midpoint ℝ A (midpoint ℝ A C)) Z

/-- I.29: triangle `ABC` is less than four times the triangles `AEB, BZC` on the halved arcs. -/
def c37 : Prop :=
  ∀ O A B C E Z : Pt, SegData O A B C →
    dist E O = dist A O → dist A E = dist E B → (line[ℝ, A, B]).SOppSide E C →
    dist Z O = dist A O → dist B Z = dist Z C → (line[ℝ, B, C]).SOppSide Z A →
      area (tri A B C) < 4 * (area (tri A E B) + area (tri B Z C))

/-- I.32: every segment of a circle exceeds 4/3 of the triangle with the same base and height. -/
def c38 : Prop :=
  ∀ O A B C : Pt, SegData O A B C → area (segment O A B C) > 4 / 3 * area (tri A B C)

/-- I.32 (Archimedes, *Method*): a parabolic segment is 4/3 of the triangle with the same base and height. -/
def c39 : Prop :=
  ∀ (O u v : Pt) (k a c : ℝ), ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 → 0 < k → a < c →
    let P : ℝ → ℝ → Pt := fun x y => O + x • u + y • v
    let arc : Set Pt := {X | ∃ x ∈ Set.Icc a c, X = P x (k * x ^ 2)}
    let seg : Set Pt := {X | ∃ x y, a ≤ x ∧ x ≤ c ∧ k * x ^ 2 ≤ y ∧ y ≤ k * ((a + c) * x - a * c) ∧ X = P x y}
    ∀ B ∈ arc, (∀ X ∈ arc, Metric.infDist X (line[ℝ, P a (k * a ^ 2), P c (k * c ^ 2)] : Set Pt) ≤
        Metric.infDist B (line[ℝ, P a (k * a ^ 2), P c (k * c ^ 2)] : Set Pt)) →
      area seg = 4 / 3 * area (tri (P a (k * a ^ 2)) B (P c (k * c ^ 2)))

/-- I.32 lemma: `AB < 3·BC` ⇒ `AC = AB + BC > 4/3 · AB`. -/
def c40 : Prop := ∀ ab bc : ℝ, 0 < ab → 0 < bc → ab < 3 * bc → ab + bc > 4 / 3 * ab

/-! ## Metrica II -/

/-- II.3: an oblique prism ("parallelepiped") on any base is base times perpendicular height. -/
def c41 : Prop :=
  ∀ (O u w v : E3) (R : Set Pt), Ortho u w → Rectilineal R →
    0 < Metric.infDist (O + v) (Set.range (emb O u w)) → (⟪v, u⟫ ≠ 0 ∨ ⟪v, w⟫ ≠ 0) →
      vol {y | ∃ p ∈ R, ∃ t ∈ Set.Icc (0 : ℝ) 1, y = emb O u w p + t • v} =
        area R * Metric.infDist (O + v) (Set.range (emb O u w))

/-- II.6: frustum of a pyramid on similar triangles: (triangle on the half-sums + 1/12 of the triangle on the
differences) × height. -/
def c42 : Prop :=
  ∀ (A B C G : E3) (k : ℝ), AffineIndependent ℝ ![A, B, C, G] → 0 < k → k < 1 →
    let D := AffineMap.lineMap G A k
    let E := AffineMap.lineMap G B k
    let F := AffineMap.lineMap G C k
    ∀ X Y Z U V W : Pt,
      dist X Y = (dist A B + dist D E) / 2 → dist Y Z = (dist B C + dist E F) / 2 →
      dist Z X = (dist C A + dist F D) / 2 →
      dist U V = dist A B - dist D E → dist V W = dist B C - dist E F → dist W U = dist C A - dist F D →
      vol (convexHull ℝ {A, B, C, D, E, F}) =
        (area (tri X Y Z) + area (tri U V W) / 12) * Metric.infDist D (affineSpan ℝ {A, B, C} : Set E3)

/-- II.7: a solid between parallel triangles is the difference of two pyramids with a common apex; and every
frustum of a pyramid, whatever its base, is the whole pyramid less the one cut off. -/
def c43 : Prop :=
  (∀ A B C D E F : E3, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    D ∉ affineSpan ℝ {A, B, C} →
    (affineSpan ℝ {D, E, F}).direction = (affineSpan ℝ {A, B, C}).direction →
    Coplanar ℝ {A, B, E, D} → Coplanar ℝ {B, C, F, E} → Coplanar ℝ {A, C, F, D} →
    dist E F < dist B C →
    ∃ H : E3, H ∈ line[ℝ, A, D] ∧ H ∈ line[ℝ, B, E] ∧ H ∈ line[ℝ, C, F] ∧
      Metric.infDist H (affineSpan ℝ {A, B, C} : Set E3) / Metric.infDist H (affineSpan ℝ {D, E, F} : Set E3)
        = dist B C / dist E F ∧
      vol (convexHull ℝ {A, B, C, D, E, F}) =
        vol (convexHull ℝ {A, B, C, H}) - vol (convexHull ℝ {D, E, F, H})) ∧
  (∀ (O u w H : E3) (R : Set Pt) (k : ℝ), Ortho u w → Rectilineal R →
    0 < Metric.infDist H (Set.range (emb O u w)) → 0 < k → k < 1 →
    vol (frustum (emb O u w '' R) H k) =
      vol (pyr (emb O u w '' R) H) - vol (pyr ((fun x => AffineMap.lineMap H x k) '' (emb O u w '' R)) H))

/-- II.8: solid on a rectangle with a parallel rectangular top: (rectangle of half-sums + 1/3 of rectangle of
half-differences) × height. -/
def c44 : Prop :=
  ∀ (A B D E : E3) (s t : ℝ), A ≠ B → A ≠ D → ⟪B - A, D - A⟫ = 0 → 0 < s → s < 1 → 0 < t → t < 1 →
    E ∉ affineSpan ℝ {A, B, D} →
    let C := B + (D - A)
    let F := E + s • (B - A)
    let H := E + t • (D - A)
    let G := F + (H - E)
    vol (convexHull ℝ {A, B, C, D, E, F, G, H}) =
      ((dist A B + dist E F) / 2 * ((dist B C + dist F G) / 2) +
        1 / 3 * ((dist A B - dist E F) / 2 * ((dist B C - dist F G) / 2))) *
      Metric.infDist E (affineSpan ℝ {A, B, D} : Set E3)

/-- II.10: a frustum of a cone is the whole cone less the cone cut off, the apex `Γ` being on the axis with
`BΓ : ΓA` as the diameters. -/
def c45 : Prop :=
  ∀ (B u : E3) (h R r : ℝ), ‖u‖ = 1 → 0 < h → 0 < r → r < R →
    let A := B + h • u
    ∀ Γ : E3, Γ ∈ line[ℝ, B, A] → Sbtw ℝ B A Γ → dist B Γ / dist Γ A = (2 * R) / (2 * r) →
      vol (convexHull ℝ (disc B u R ∪ disc A u r)) =
        vol (convexHull ℝ (insert Γ (disc B u R))) - vol (convexHull ℝ (insert Γ (disc A u r)))

/-- II.15: the common part of two cylinders inscribed in a cube is 2/3 of the cube; the cube is the cube of its
side. -/
def c46 : Prop :=
  ∀ (f : E3 ≃ᵃⁱ[ℝ] E3) (s : ℝ), 0 < s →
    let Q : Set E3 := {x | ∀ i, 0 ≤ x i ∧ x i ≤ s}
    let C₁ : Set E3 := {x | x ∈ Q ∧ (x 1 - s / 2) ^ 2 + (x 2 - s / 2) ^ 2 ≤ (s / 2) ^ 2}
    let C₂ : Set E3 := {x | x ∈ Q ∧ (x 0 - s / 2) ^ 2 + (x 2 - s / 2) ^ 2 ≤ (s / 2) ^ 2}
    vol (f '' (C₁ ∩ C₂)) = 2 / 3 * vol (f '' Q) ∧ vol (f '' Q) = s ^ 3

/-! ## Metrica III -/

/-- III.4: sides cut in the same ratio give three equal corner triangles. -/
def c47 : Prop :=
  ∀ A B C D Z E : Pt, Triangle A B C → Sbtw ℝ A D B → Sbtw ℝ B Z C → Sbtw ℝ C E A →
    dist A D / dist D B = dist B Z / dist Z C → dist B Z / dist Z C = dist C E / dist E A →
    area (tri A D E) = area (tri B D Z) ∧ area (tri B D Z) = area (tri Z C E)

/-- III.10: from a given point `Δ` on `BC` produced, draw a line dividing the triangle in a given ratio
(triangle `AEZ` : quadrilateral `ZEBΓ`). -/
def c48 : Prop :=
  ∀ A B C D K L M N : Pt, Triangle A B C → D ∈ line[ℝ, B, C] → ¬ Wbtw ℝ B D C → K ≠ L → M ≠ N →
    ∃ E Z : Pt, Constructible {A, B, C, D, K, L, M, N} E ∧ Constructible {A, B, C, D, K, L, M, N} Z ∧
      Sbtw ℝ A E B ∧ Sbtw ℝ A Z C ∧ Collinear ℝ {D, E, Z} ∧
      area (tri A E Z) / area (convexHull ℝ {Z, E, B, C}) = dist K L / dist M N

/-- III.11: given `E` on `AD`, draw `EZ` dividing the quadrilateral in the ratio `AE : ED`. -/
def c49 : Prop :=
  ∀ A B C D E : Pt, Quad A B C D → Sbtw ℝ A E D →
    ∃ Z : Pt, Constructible {A, B, C, D, E} Z ∧ Wbtw ℝ B Z C ∧
      area (convexHull ℝ {A, B, Z, E}) / area (convexHull ℝ {E, Z, C, D}) = dist A E / dist E D

/-- III.12: from any point `E` of `AD`, draw `EZ` dividing the quadrilateral in a given ratio. -/
def c50 : Prop :=
  ∀ A B C D E K L M N : Pt, Quad A B C D → Sbtw ℝ A E D → K ≠ L → M ≠ N →
    ∃ Z : Pt, Constructible {A, B, C, D, E, K, L, M, N} Z ∧
      (Wbtw ℝ A Z B ∨ Wbtw ℝ B Z C ∨ Wbtw ℝ C Z D) ∧ Z ∉ line[ℝ, A, D] ∧
      area (convexHull ℝ {A, B, C, D} ∩ {X | X ∈ line[ℝ, E, Z] ∨ (line[ℝ, E, Z]).SSameSide X A}) /
        area (convexHull ℝ {A, B, C, D} ∩ {X | X ∈ line[ℝ, E, Z] ∨ (line[ℝ, E, Z]).SOppSide X A}) =
        dist K L / dist M N

end OldestOpen.Listed.r3u35.Blind
