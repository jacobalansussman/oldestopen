import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u19, independent statements (Apollonius, *Conics* I.50 – II.36)

Definitions used (R15), from the text's own definitions:
* Cone (I def. 1): a vertex `V` and a base circle (centre `O`, radius `r > 0`, orthonormal `e₁ e₂`) not in one
  plane with `V`; the conic surface is the union of the whole lines through `V` and the points of the circle (both
  nappes). The plane of the figures is `z = 0` in space (`emb`), not through `V`. `ConeSection K`: `K` is the
  section of some such cone by this plane.
* The three sections are named in I.11–13 by their symptoma with respect to a diameter and its ordinates (ordinate
  direction `w` at any angle to the diameter direction `u`; `Ob u w`: unit vectors, not parallel). Parabola:
  `y² = p x`. Hyperbola (one section, one nappe): centre `C`, `x²/a² − y²/b² = 1`, `x > 0` (transverse diameter
  `2a`, latus rectum `2b²/a`, quarter of the figure `b²`); its opposite section is the branch `x < 0`, i.e.
  `hyp C (-u) w a b`, and the two together must be a cone section. Ellipse (circle included):
  `x²/a² + y²/b² = 1`. `…Rep` records such a representation; every statement about "a hyperbola" etc. quantifies
  over all representations, so "the figure on the diameter through P" is the `b'²` of any representation with
  vertex `P`, and the asymptotes are the lines through `C` in directions `a u ± b w` (II.1).
* Conjugate opposite sections (I.60): `A = hyp C u w a b`, `B = hyp C w u b a`, `Γ = hyp C (-u) w a b`,
  `Δ = hyp C (-w) u b a`; cyclic order A, B, Γ, Δ, so the sections adjacent to A are B and Δ.
* Touching (I def.): the line through `P ∈ K` in direction `t ≠ 0` leaves all of `K` on one (closed) side.
* Diameter of a curve (I def. 4): a line meeting the curve and bisecting all chords parallel to some direction
  (at least two such chords with distinct midpoints exist). Transverse diameter of opposite sections: a line
  cutting both and bisecting all chords of either parallel to some direction (chords exist in each).
* Lines are given by a point and a direction (`OnL P d X`); parallel directions `Par`.

Conventions not fixed by the rules:
* Constructions I.52–60 and II.4 produce a curve, not points: they are stated as existence (the prescribed curve
  is a cone section), without `Constructible`.
* I.52/54/56: the enunciation's "given angle" is right (the proof's first case); I.53/55/58 the angle not right;
  I.56 has AB > AΓ (as its proof), I.57 AB < AΓ.
* I.51 (c02): for points of the other section the abscissa is measured from the point where the diameter through
  the contact meets that section (R8; measured from the contact itself the claim is false).
* I.51 coroll. (c03): "every line through the centre" in hyperbola and opposites is read as every such line that
  meets the section (R8); the closing "all properties hold for any diameter" is too vague and is not stated.
* II.8/II.16 "the segments cut off are equal" is stated as: the chord and the segment between the asymptotes have
  the same midpoint.
* II.11/II.16: the line cuts the rays `C + s(a u + b w)` and `C − s(a u − b w)` (`s > 0`) bounding an adjacent
  angle (the other adjacent angle is covered by the representation with `-w`).
* II.14: the distance of the section's points to an asymptote decreases strictly along the section and becomes
  less than any given distance; points are parametrised `C + α e₁ + (4α)⁻¹ e₂`.
* II.18/II.33 "meets and, produced both ways, falls outside": the line meets the section and its far ends in both
  directions lie outside the closed region of the section (`Out`).
* II.24/25: the order of points along the section is by the parameter (`pp` / `hp`); neither pair contained by
  the other means the two parameter intervals are disjoint. "Outside the section": outside its closed region.
* II.27 "on the same side of the centre": the meeting point lies on the same side as the points of contact of
  the line through the centre parallel to the chord of contact. II.31: on the same side of the chord of contact
  as the centre.
* II.14 coroll. (c27) not stated: "nearer than any other lines" has no definite meaning.
-/

namespace OldestOpen.Listed.r3u19.Blind

open EuclideanGeometry OldestOpen.Euclid

/-! ## Space and the cone -/

def emb (X : Pt) : Fin 3 → ℝ := ![X 0, X 1, 0]

def dot3 (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def det3 (a b c : Fin 3 → ℝ) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The (double) conic surface with vertex `V` over the circle centre `O`, radius `r`, in the plane of `e₁, e₂`. -/
def coneSurf (V O e₁ e₂ : Fin 3 → ℝ) (r : ℝ) : Set (Fin 3 → ℝ) :=
  {Y | ∃ θ s : ℝ, Y = V + s • (O + (r * Real.cos θ) • e₁ + (r * Real.sin θ) • e₂ - V)}

/-- `K` is the section of a cone by the plane of the figure (not through the vertex). -/
def ConeSection (K : Set Pt) : Prop :=
  ∃ (V O e₁ e₂ : Fin 3 → ℝ) (r : ℝ), dot3 e₁ e₁ = 1 ∧ dot3 e₂ e₂ = 1 ∧ dot3 e₁ e₂ = 0 ∧ 0 < r ∧
    det3 (V - O) e₁ e₂ ≠ 0 ∧ V 2 ≠ 0 ∧ K = {X | emb X ∈ coneSurf V O e₁ e₂ r}

/-! ## Plane notions -/

def wedge (a b : Pt) : ℝ := a 0 * b 1 - a 1 * b 0

/-- `X` lies on the line through `P` with direction `d`. -/
def OnL (P d X : Pt) : Prop := wedge (X - P) d = 0

def Par (v d : Pt) : Prop := wedge v d = 0

def LineSet (P d : Pt) : Set Pt := {X | OnL P d X}

/-- Diameter direction and ordinate direction: unit, not parallel. -/
def Ob (u w : Pt) : Prop := ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ wedge u w ≠ 0

def par (V u w : Pt) (p : ℝ) : Set Pt := {X | ∃ x y : ℝ, X = V + x • u + y • w ∧ y ^ 2 = p * x}

noncomputable def hyp (C u w : Pt) (a b : ℝ) : Set Pt :=
  {X | ∃ x y : ℝ, X = C + x • u + y • w ∧ x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 = 1 ∧ 0 < x}

/-- Closed region of the hyperbola (the section and its inside). -/
noncomputable def hypReg (C u w : Pt) (a b : ℝ) : Set Pt :=
  {X | ∃ x y : ℝ, X = C + x • u + y • w ∧ 1 ≤ x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 ∧ 0 < x}

noncomputable def ell (C u w : Pt) (a b : ℝ) : Set Pt :=
  {X | ∃ x y : ℝ, X = C + x • u + y • w ∧ x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = 1}

/-- Hyperbola by vertex `A`, transverse side `d`, latus rectum `p` (I.12 symptoma). -/
noncomputable def hypV (A u w : Pt) (d p : ℝ) : Set Pt :=
  {X | ∃ x y : ℝ, X = A + x • u + y • w ∧ 0 ≤ x ∧ y ^ 2 = p * x + p / d * x ^ 2}

/-- Ellipse by vertex `A`, diameter `d`, latus rectum `p` (I.13 symptoma). -/
noncomputable def ellV (A u w : Pt) (d p : ℝ) : Set Pt :=
  {X | ∃ x y : ℝ, X = A + x • u + y • w ∧ y ^ 2 = p * x - p / d * x ^ 2}

def ParRep (K : Set Pt) (V u w : Pt) (p : ℝ) : Prop :=
  Ob u w ∧ 0 < p ∧ K = par V u w p ∧ ConeSection K

def HypRep (K : Set Pt) (C u w : Pt) (a b : ℝ) : Prop :=
  Ob u w ∧ 0 < a ∧ 0 < b ∧ K = hyp C u w a b ∧ ConeSection (K ∪ hyp C (-u) w a b)

def EllRep (K : Set Pt) (C u w : Pt) (a b : ℝ) : Prop :=
  Ob u w ∧ 0 < a ∧ 0 < b ∧ K = ell C u w a b ∧ ConeSection K

def OppRep (K₁ K₂ : Set Pt) (C u w : Pt) (a b : ℝ) : Prop :=
  HypRep K₁ C u w a b ∧ K₂ = hyp C (-u) w a b

def ConjRep (A B G D : Set Pt) (C u w : Pt) (a b : ℝ) : Prop :=
  OppRep A G C u w a b ∧ OppRep B D C w u b a

def Parabola (K : Set Pt) : Prop := ∃ V u w p, ParRep K V u w p
def Hyperbola (K : Set Pt) : Prop := ∃ C u w a b, HypRep K C u w a b
def Ellipse (K : Set Pt) : Prop := ∃ C u w a b, EllRep K C u w a b
def Opposite (K₁ K₂ : Set Pt) : Prop := ∃ C u w a b, OppRep K₁ K₂ C u w a b
/-- A section of a cone or a circle (parabola, hyperbola, ellipse or circle). -/
def Conic (K : Set Pt) : Prop := Parabola K ∨ Hyperbola K ∨ Ellipse K

/-- Asymptote directions (II.1). -/
def e₁ (u w : Pt) (a b : ℝ) : Pt := a • u + b • w
def e₂ (u w : Pt) (a b : ℝ) : Pt := a • u - b • w

/-- The line through `P` with direction `t` touches `K` at `P`. -/
def Touches (K : Set Pt) (P t : Pt) : Prop :=
  P ∈ K ∧ t ≠ 0 ∧ ∀ X ∈ K, ∀ Y ∈ K, 0 ≤ wedge t (X - P) * wedge t (Y - P)

def Chord (K : Set Pt) (v X Y : Pt) : Prop := X ∈ K ∧ Y ∈ K ∧ X ≠ Y ∧ Par (Y - X) v

/-- The line through `P` with direction `d` is a diameter of `K`. -/
def DiamLine (K : Set Pt) (P d : Pt) : Prop :=
  d ≠ 0 ∧ (∃ X ∈ K, OnL P d X) ∧ ∃ v : Pt, v ≠ 0 ∧
    (∃ X Y X' Y', Chord K v X Y ∧ Chord K v X' Y' ∧ midpoint ℝ X Y ≠ midpoint ℝ X' Y') ∧
    ∀ X Y, Chord K v X Y → OnL P d (midpoint ℝ X Y)

/-- The line through `P` with direction `d` is a (transverse) diameter of the opposite sections. -/
def OppDiam (K₁ K₂ : Set Pt) (P d : Pt) : Prop :=
  d ≠ 0 ∧ (∃ X ∈ K₁, OnL P d X) ∧ (∃ X ∈ K₂, OnL P d X) ∧ ∃ v : Pt, v ≠ 0 ∧
    (∃ X Y, Chord K₁ v X Y) ∧ (∃ X Y, Chord K₂ v X Y) ∧
    (∀ X Y, Chord K₁ v X Y → OnL P d (midpoint ℝ X Y)) ∧ ∀ X Y, Chord K₂ v X Y → OnL P d (midpoint ℝ X Y)

def SameAsym (C f₁ f₂ C' g₁ g₂ : Pt) : Prop :=
  (LineSet C f₁ = LineSet C' g₁ ∧ LineSet C f₂ = LineSet C' g₂) ∨
    (LineSet C f₁ = LineSet C' g₂ ∧ LineSet C f₂ = LineSet C' g₁)

/-- The line through `P` in direction `t` lies outside the closed hyperbola region far out both ways. -/
def Out (C u w : Pt) (a b : ℝ) (P t : Pt) : Prop :=
  t ≠ 0 ∧ ∃ M : ℝ, ∀ s : ℝ, M ≤ |s| → P + s • t ∉ hypReg C u w a b

noncomputable def unit (v : Pt) : Pt := ‖v‖⁻¹ • v

noncomputable def pp (V u w : Pt) (p y : ℝ) : Pt := V + (y ^ 2 / p) • u + y • w

noncomputable def hp (C u w : Pt) (a b α : ℝ) : Pt := C + α • e₁ u w a b + (4 * α)⁻¹ • e₂ u w a b

/-! ## Statements -/

/-- I.50. -/
def c01 : Prop :=
  (∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), HypRep K C u w a b →
    ∀ P t D Z H : Pt, Touches K P t → OnL P t D → OnL C u D → OnL P t Z → OnL (C + a • u) w Z →
      OnL C (P - C) H → OnL (C + a • u) w H → H ≠ P → ∀ q : ℝ, 0 < q →
      dist Z P / dist P H = q / (2 * dist P D) →
      ∀ L M : Pt, L ∈ K → OnL C (P - C) M → Par (L - M) t →
        dist L M ^ 2 = q * dist M P + q / (2 * dist C P) * dist M P ^ 2) ∧
  (∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), EllRep K C u w a b →
    ∀ P t D Z H : Pt, Touches K P t → OnL P t D → OnL C u D → OnL P t Z → OnL (C + a • u) w Z →
      OnL C (P - C) H → OnL (C + a • u) w H → H ≠ P → ∀ q : ℝ, 0 < q →
      dist Z P / dist P H = q / (2 * dist P D) →
      ∀ L M : Pt, L ∈ K → OnL C (P - C) M → Par (L - M) t →
        dist L M ^ 2 = q * dist M P - q / (2 * dist C P) * dist M P ^ 2)

/-- I.51. -/
def c02 : Prop :=
  ∀ (K₁ K₂ : Set Pt) (C u w : Pt) (a b : ℝ), OppRep K₁ K₂ C u w a b →
    ∀ P t D Z H : Pt, Touches K₁ P t → OnL P t D → OnL C u D → OnL P t Z → OnL (C + a • u) w Z →
      OnL C (P - C) H → OnL (C + a • u) w H → H ≠ P → ∀ q : ℝ, 0 < q →
      dist Z P / dist P H = q / (2 * dist P D) →
      (∀ L M : Pt, L ∈ K₁ → OnL C (P - C) M → Par (L - M) t →
        dist L M ^ 2 = q * dist M P + q / (2 * dist C P) * dist M P ^ 2) ∧
      (∀ L M : Pt, L ∈ K₂ → OnL C (P - C) M → Par (L - M) t →
        dist L M ^ 2 = q * dist M (C + (C - P)) + q / (2 * dist C P) * dist M (C + (C - P)) ^ 2)

/-- I.51, corollary. -/
def c03 : Prop :=
  (∀ (K : Set Pt) (V u w : Pt) (p : ℝ), ParRep K V u w p →
    (∀ P ∈ K, ∀ d : Pt, d ≠ 0 → Par d u → DiamLine K P d) ∧
    ∀ P ∈ K, ∃ (w' : Pt) (p' : ℝ), ParRep K P u w' p' ∧ Touches K P w') ∧
  (∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), HypRep K C u w a b →
    (∀ d : Pt, d ≠ 0 → (∃ X ∈ K, OnL C d X) → DiamLine K C d) ∧
    ∀ P ∈ K, ∃ (u' w' : Pt) (a' b' : ℝ), HypRep K C u' w' a' b' ∧ P = C + a' • u' ∧ Touches K P w') ∧
  (∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), EllRep K C u w a b →
    (∀ d : Pt, d ≠ 0 → DiamLine K C d) ∧
    ∀ P ∈ K, ∃ (u' w' : Pt) (a' b' : ℝ), EllRep K C u' w' a' b' ∧ P = C + a' • u' ∧ Touches K P w') ∧
  (∀ (K₁ K₂ : Set Pt) (C u w : Pt) (a b : ℝ), OppRep K₁ K₂ C u w a b →
    (∀ d : Pt, d ≠ 0 → (∃ X ∈ K₁, OnL C d X) → OppDiam K₁ K₂ C d) ∧
    ∀ P ∈ K₁, ∃ (u' w' : Pt) (a' b' : ℝ), OppRep K₁ K₂ C u' w' a' b' ∧ P = C + a' • u' ∧ Touches K₁ P w')

/-- I.52 (right angle). -/
def c04 : Prop :=
  ∀ (A B w : Pt) (p : ℝ), A ≠ B → 0 < p → ‖w‖ = 1 → inner ℝ w (B - A) = 0 →
    Parabola (par A (unit (B - A)) w p)

/-- I.53 (angle not right). -/
def c05 : Prop :=
  ∀ (A B w : Pt) (p : ℝ), A ≠ B → 0 < p → ‖w‖ = 1 → inner ℝ w (B - A) ≠ 0 → wedge w (B - A) ≠ 0 →
    Parabola (par A (unit (B - A)) w p)

/-- I.54 (right angle). -/
def c06 : Prop :=
  ∀ A B G w : Pt, A ≠ B → A ≠ G → inner ℝ (B - A) (G - A) = 0 → ‖w‖ = 1 → inner ℝ w (B - A) = 0 →
    Hyperbola (hypV A (unit (A - B)) w (dist A B) (dist A G))

/-- I.55 (angle not right). -/
def c07 : Prop :=
  ∀ A B G w : Pt, A ≠ B → A ≠ G → inner ℝ (B - A) (G - A) = 0 → ‖w‖ = 1 → inner ℝ w (B - A) ≠ 0 →
    wedge w (B - A) ≠ 0 → Hyperbola (hypV A (unit (A - B)) w (dist A B) (dist A G))

/-- I.56 (right angle, AB > AΓ). -/
def c08 : Prop :=
  ∀ A B G w : Pt, A ≠ B → A ≠ G → inner ℝ (B - A) (G - A) = 0 → dist A G < dist A B → ‖w‖ = 1 →
    inner ℝ w (B - A) = 0 → Ellipse (ellV A (unit (B - A)) w (dist A B) (dist A G))

/-- I.57 (right angle, AB < AΓ). -/
def c09 : Prop :=
  ∀ A B G w : Pt, A ≠ B → A ≠ G → inner ℝ (B - A) (G - A) = 0 → dist A B < dist A G → ‖w‖ = 1 →
    inner ℝ w (B - A) = 0 → Ellipse (ellV A (unit (B - A)) w (dist A B) (dist A G))

/-- I.58 (angle not right). -/
def c10 : Prop :=
  ∀ A B G w : Pt, A ≠ B → A ≠ G → inner ℝ (B - A) (G - A) = 0 → ‖w‖ = 1 → inner ℝ w (B - A) ≠ 0 →
    wedge w (B - A) ≠ 0 → Ellipse (ellV A (unit (B - A)) w (dist A B) (dist A G))

/-- I.59. -/
def c11 : Prop :=
  ∀ B E Θ w : Pt, B ≠ E → B ≠ Θ → inner ℝ (E - B) (Θ - B) = 0 → ‖w‖ = 1 → wedge w (E - B) ≠ 0 →
    Opposite (hypV B (unit (B - E)) w (dist B E) (dist B Θ)) (hypV E (unit (E - B)) w (dist B E) (dist B Θ))

/-- I.60. -/
def c12 : Prop :=
  ∀ A B G D E : Pt, A ≠ B → G ≠ D → wedge (B - A) (D - G) ≠ 0 → midpoint ℝ A B = E → midpoint ℝ G D = E →
    Opposite (hyp E (unit (B - E)) (unit (D - E)) (dist E B) (dist E D))
        (hyp E (-unit (B - E)) (unit (D - E)) (dist E B) (dist E D)) ∧
      Opposite (hyp E (unit (D - E)) (unit (B - E)) (dist E D) (dist E B))
        (hyp E (-unit (D - E)) (unit (B - E)) (dist E D) (dist E B))

/-- II.1. -/
def c13 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), HypRep K C u w a b →
    ∀ s : ℝ, C + s • e₁ u w a b ∉ K ∧ C + s • e₂ u w a b ∉ K

/-- II.2. -/
def c14 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), HypRep K C u w a b →
    ∀ α β : ℝ, 0 < α → 0 < β → ∃ s : ℝ, C + s • (α • e₁ u w a b + β • e₂ u w a b) ∈ K

/-- II.3. -/
def c15 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), HypRep K C u w a b → ∀ P t : Pt, Touches K P t →
    ∃ T₁ T₂ : Pt, OnL P t T₁ ∧ OnL P t T₂ ∧ OnL C (e₁ u w a b) T₁ ∧ OnL C (e₂ u w a b) T₂ ∧
      midpoint ℝ T₁ T₂ = P ∧
      ∀ (u' w' : Pt) (a' b' : ℝ), HypRep K C u' w' a' b' → C + a' • u' = P →
        dist P T₁ ^ 2 = b' ^ 2 ∧ dist P T₂ ^ 2 = b' ^ 2

/-- II.4. -/
def c16 : Prop :=
  ∀ A B G D : Pt, wedge (B - A) (G - A) ≠ 0 → ∀ α β : ℝ, 0 < α → 0 < β →
    D = A + α • (B - A) + β • (G - A) →
    ∃ (K : Set Pt) (u w : Pt) (a b : ℝ), HypRep K A u w a b ∧ D ∈ K ∧
      ((Par (e₁ u w a b) (B - A) ∧ Par (e₂ u w a b) (G - A)) ∨
        (Par (e₁ u w a b) (G - A) ∧ Par (e₂ u w a b) (B - A)))

/-- II.5. -/
def c17 : Prop :=
  ∀ K : Set Pt, (Parabola K ∨ Hyperbola K) → ∀ P d : Pt, DiamLine K P d →
    ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → OnL P d (midpoint ℝ X Y) →
      ∀ E ∈ K, OnL P d E → ∀ t : Pt, Touches K E t → Par t (Y - X)

/-- II.6. -/
def c18 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), EllRep K C u w a b → ∀ P d : Pt, DiamLine K P d →
    ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → OnL P d (midpoint ℝ X Y) → ¬ OnL X (Y - X) C →
      ∀ E ∈ K, OnL P d E → ∀ t : Pt, Touches K E t → Par t (Y - X)

/-- II.7. -/
def c19 : Prop :=
  ∀ K : Set Pt, Conic K → ∀ P t : Pt, Touches K P t →
    ∀ X Y : Pt, Chord K t X Y → DiamLine K P (midpoint ℝ X Y - P)

/-- II.8. -/
def c20 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), HypRep K C u w a b → ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y →
    ∃ T₁ T₂ : Pt, OnL X (Y - X) T₁ ∧ OnL X (Y - X) T₂ ∧ OnL C (e₁ u w a b) T₁ ∧ OnL C (e₂ u w a b) T₂ ∧
      midpoint ℝ T₁ T₂ = midpoint ℝ X Y

/-- II.9. -/
def c21 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), HypRep K C u w a b → ∀ T₁ T₂ : Pt,
    OnL C (e₁ u w a b) T₁ → OnL C (e₂ u w a b) T₂ → T₁ ≠ T₂ → midpoint ℝ T₁ T₂ ∈ K →
      Touches K (midpoint ℝ T₁ T₂) (T₂ - T₁) ∧ ∀ X ∈ K, OnL T₁ (T₂ - T₁) X → X = midpoint ℝ T₁ T₂

/-- II.10. -/
def c22 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), HypRep K C u w a b → ∀ X ∈ K, ∀ t T₁ T₂ : Pt, t ≠ 0 →
    OnL X t T₁ → OnL X t T₂ → OnL C (e₁ u w a b) T₁ → OnL C (e₂ u w a b) T₂ →
      ∀ (u' w' : Pt) (a' b' : ℝ), HypRep K C u' w' a' b' → Par w' t → dist T₁ X * dist X T₂ = b' ^ 2

/-- II.11. -/
def c23 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), HypRep K C u w a b → ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ →
    (∃! X, X ∈ K ∧ OnL (C + s₁ • e₁ u w a b) (C - s₂ • e₂ u w a b - (C + s₁ • e₁ u w a b)) X) ∧
    ∀ X ∈ K, OnL (C + s₁ • e₁ u w a b) (C - s₂ • e₂ u w a b - (C + s₁ • e₁ u w a b)) X →
      ∀ (u' w' : Pt) (a' b' : ℝ), HypRep K C u' w' a' b' →
        Par u' (C - s₂ • e₂ u w a b - (C + s₁ • e₁ u w a b)) →
        dist (C + s₁ • e₁ u w a b) X * dist X (C - s₂ • e₂ u w a b) = a' ^ 2

/-- II.12. -/
def c24 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), HypRep K C u w a b → ∀ P ∈ K, ∀ P' ∈ K, ∀ Q₁ Q₂ Q₁' Q₂' : Pt,
    OnL C (e₁ u w a b) Q₁ → OnL C (e₂ u w a b) Q₂ → OnL C (e₁ u w a b) Q₁' → OnL C (e₂ u w a b) Q₂' →
    Par (Q₁' - P') (Q₁ - P) → Par (Q₂' - P') (Q₂ - P) →
      dist P Q₁ * dist P Q₂ = dist P' Q₁' * dist P' Q₂'

/-- II.13. -/
def c25 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), HypRep K C u w a b → ∀ α β : ℝ, 0 < α → 0 < β → 4 * α * β < 1 →
    ∃! X, X ∈ K ∧ OnL (C + α • e₁ u w a b + β • e₂ u w a b) (e₂ u w a b) X

/-- II.14. -/
def c26 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), HypRep K C u w a b →
    (∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ < α₂ →
      Metric.infDist (hp C u w a b α₂) (LineSet C (e₁ u w a b)) <
        Metric.infDist (hp C u w a b α₁) (LineSet C (e₁ u w a b))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ X ∈ K, Metric.infDist X (LineSet C (e₁ u w a b)) < ε

/-- II.15. -/
def c28 : Prop :=
  ∀ K₁ K₂ : Set Pt, Opposite K₁ K₂ → ∀ (C u w C' u' w' : Pt) (a b a' b' : ℝ),
    HypRep K₁ C u w a b → HypRep K₂ C' u' w' a' b' →
      SameAsym C (e₁ u w a b) (e₂ u w a b) C' (e₁ u' w' a' b') (e₂ u' w' a' b')

/-- II.16. -/
def c29 : Prop :=
  ∀ (K₁ K₂ : Set Pt) (C u w : Pt) (a b : ℝ), OppRep K₁ K₂ C u w a b → ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ →
    (∃! X, X ∈ K₁ ∧ OnL (C + s₁ • e₁ u w a b) (C - s₂ • e₂ u w a b - (C + s₁ • e₁ u w a b)) X) ∧
    (∃! Y, Y ∈ K₂ ∧ OnL (C + s₁ • e₁ u w a b) (C - s₂ • e₂ u w a b - (C + s₁ • e₁ u w a b)) Y) ∧
    ∀ X ∈ K₁, ∀ Y ∈ K₂, OnL (C + s₁ • e₁ u w a b) (C - s₂ • e₂ u w a b - (C + s₁ • e₁ u w a b)) X →
      OnL (C + s₁ • e₁ u w a b) (C - s₂ • e₂ u w a b - (C + s₁ • e₁ u w a b)) Y →
      midpoint ℝ X Y = midpoint ℝ (C + s₁ • e₁ u w a b) (C - s₂ • e₂ u w a b)

/-- II.17. -/
def c30 : Prop :=
  ∀ (A B G D : Set Pt) (C u w : Pt) (a b : ℝ), ConjRep A B G D C u w a b →
    ∀ (C₁ u₁ w₁ C₂ u₂ w₂ : Pt) (a₁ b₁ a₂ b₂ : ℝ), HypRep A C₁ u₁ w₁ a₁ b₁ → HypRep B C₂ u₂ w₂ a₂ b₂ →
      SameAsym C₁ (e₁ u₁ w₁ a₁ b₁) (e₂ u₁ w₁ a₁ b₁) C₂ (e₁ u₂ w₂ a₂ b₂) (e₂ u₂ w₂ a₂ b₂)

/-- II.18. -/
def c31 : Prop :=
  ∀ (A B G D : Set Pt) (C u w : Pt) (a b : ℝ), ConjRep A B G D C u w a b → ∀ P t : Pt, P ∈ A →
    Out C u w a b P t → (∃! X, X ∈ B ∧ OnL P t X) ∧ (∃! X, X ∈ D ∧ OnL P t X)

/-- II.19. -/
def c32 : Prop :=
  ∀ (A B G D : Set Pt) (C u w : Pt) (a b : ℝ), ConjRep A B G D C u w a b → ∀ P t : Pt, Touches A P t →
    ∃ X ∈ B, ∃ Y ∈ D, OnL P t X ∧ OnL P t Y ∧ midpoint ℝ X Y = P

/-- II.20. -/
def c33 : Prop :=
  ∀ (A B G D : Set Pt) (C u w : Pt) (a b : ℝ), ConjRep A B G D C u w a b → ∀ P t : Pt, Touches A P t →
    ∀ Q ∈ B, OnL C t Q →
      Touches B Q (P - C) ∧ ConjRep A B G D C (unit (P - C)) (unit (Q - C)) (dist C P) (dist C Q)

/-- II.21. -/
def c34 : Prop :=
  ∀ (A B G D : Set Pt) (C u w : Pt) (a b : ℝ), ConjRep A B G D C u w a b → ∀ P t : Pt, Touches A P t →
    ∀ Q ∈ B, OnL C t Q →
      ∃ R : Pt, OnL P t R ∧ OnL Q (P - C) R ∧ (OnL C (e₁ u w a b) R ∨ OnL C (e₂ u w a b) R)

/-- II.22. -/
def c35 : Prop :=
  ∀ (A B G D : Set Pt) (C u w : Pt) (a b : ℝ), ConjRep A B G D C u w a b → ∀ P ∈ A, ∀ X ∈ B,
    ∀ T₁ T₂ : Pt, OnL X (P - C) T₁ → OnL X (P - C) T₂ → OnL C (e₁ u w a b) T₁ → OnL C (e₂ u w a b) T₂ →
      dist T₁ X * dist X T₂ = dist C P ^ 2

/-- II.23. -/
def c36 : Prop :=
  ∀ (A B G D : Set Pt) (C u w : Pt) (a b : ℝ), ConjRep A B G D C u w a b → ∀ P ∈ A, ∀ X ∈ B,
    ∀ Y ∈ A, ∀ Z ∈ G, OnL X (P - C) Y → OnL X (P - C) Z → dist X Y * dist X Z = 2 * dist C P ^ 2

/-- II.24. -/
def c37 : Prop :=
  ∀ (K : Set Pt) (V u w : Pt) (p : ℝ), ParRep K V u w p → ∀ y₁ y₁' y₂ y₂' : ℝ,
    y₁ < y₁' → y₁' < y₂ → y₂ < y₂' →
    ∃ R : Pt, OnL (pp V u w p y₁) (pp V u w p y₁' - pp V u w p y₁) R ∧
      OnL (pp V u w p y₂) (pp V u w p y₂' - pp V u w p y₂) R ∧
      ∃ x y : ℝ, R = V + x • u + y • w ∧ p * x < y ^ 2

/-- II.25. -/
def c38 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), HypRep K C u w a b → ∀ α₁ α₁' α₂ α₂' : ℝ,
    0 < α₁ → α₁ < α₁' → α₁' < α₂ → α₂ < α₂' →
    ∃ R : Pt, OnL (hp C u w a b α₁) (hp C u w a b α₁' - hp C u w a b α₁) R ∧
      OnL (hp C u w a b α₂) (hp C u w a b α₂' - hp C u w a b α₂) R ∧
      ∃ α β : ℝ, R = C + α • e₁ u w a b + β • e₂ u w a b ∧ 0 < α ∧ 0 < β ∧ 4 * α * β < 1

/-- II.26. -/
def c39 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), EllRep K C u w a b →
    ∀ X ∈ K, ∀ Y ∈ K, ∀ X' ∈ K, ∀ Y' ∈ K, ∀ M : Pt, Sbtw ℝ X M Y → Sbtw ℝ X' M Y' →
      ¬ Par (Y - X) (Y' - X') → ¬ OnL X (Y - X) C → ¬ OnL X' (Y' - X') C →
      ¬ (midpoint ℝ X Y = M ∧ midpoint ℝ X' Y' = M)

/-- II.27. -/
def c40 : Prop :=
  ∀ (K : Set Pt) (C u w : Pt) (a b : ℝ), EllRep K C u w a b → ∀ P Q t s : Pt, P ≠ Q →
    Touches K P t → Touches K Q s →
      (OnL P (Q - P) C → Par t s) ∧
      (¬ OnL P (Q - P) C → ∃ R : Pt, OnL P t R ∧ OnL Q s R ∧
        0 < wedge (R - C) (Q - P) * wedge (P - C) (Q - P))

/-- II.28. -/
def c41 : Prop :=
  ∀ K : Set Pt, Conic K → ∀ X Y X' Y' : Pt, X ∈ K → Y ∈ K → X' ∈ K → Y' ∈ K → X ≠ Y → X' ≠ Y' →
    Par (Y - X) (Y' - X') → ¬ OnL X (Y - X) X' →
      DiamLine K (midpoint ℝ X Y) (midpoint ℝ X' Y' - midpoint ℝ X Y)

/-- II.29. -/
def c42 : Prop :=
  ∀ K : Set Pt, Conic K → ∀ P Q t s R : Pt, P ≠ Q → Touches K P t → Touches K Q s →
    OnL P t R → OnL Q s R → DiamLine K R (midpoint ℝ P Q - R)

/-- II.30. -/
def c43 : Prop :=
  ∀ K : Set Pt, Conic K → ∀ P Q t s R : Pt, P ≠ Q → Touches K P t → Touches K Q s →
    OnL P t R → OnL Q s R → ∀ d : Pt, DiamLine K R d → OnL R d (midpoint ℝ P Q)

/-- II.31. -/
def c44 : Prop :=
  ∀ (K₁ K₂ : Set Pt) (C u w : Pt) (a b : ℝ), OppRep K₁ K₂ C u w a b → ∀ P Q t s : Pt,
    Touches K₁ P t → Touches K₂ Q s →
      (OnL P (Q - P) C → Par t s) ∧
      (¬ OnL P (Q - P) C → ∃ R : Pt, OnL P t R ∧ OnL Q s R ∧
        0 < wedge (R - P) (Q - P) * wedge (C - P) (Q - P))

/-- II.32. -/
def c45 : Prop :=
  ∀ (K₁ K₂ : Set Pt) (C u w : Pt) (a b : ℝ), OppRep K₁ K₂ C u w a b → ∀ P t Q s R : Pt, t ≠ 0 → s ≠ 0 →
    (Touches K₁ P t ∨ ∃ X ∈ K₁, ∃ Y ∈ K₁, X ≠ Y ∧ OnL P t X ∧ OnL P t Y) →
    (Touches K₂ Q s ∨ ∃ X ∈ K₂, ∃ Y ∈ K₂, X ≠ Y ∧ OnL Q s X ∧ OnL Q s Y) →
    OnL P t R → OnL Q s R →
      ∃ α β : ℝ, R = C + α • e₁ u w a b + β • e₂ u w a b ∧ α * β < 0

/-- II.33. -/
def c46 : Prop :=
  ∀ (K₁ K₂ : Set Pt) (C u w : Pt) (a b : ℝ), OppRep K₁ K₂ C u w a b → ∀ P t : Pt, P ∈ K₁ →
    Out C u w a b P t →
      (∀ s : ℝ, P + s • t ∉ K₂) ∧
      (∃ s α β : ℝ, P + s • t = C + α • e₁ u w a b + β • e₂ u w a b ∧ 0 < α ∧ 0 < β) ∧
      (∃ s α β : ℝ, P + s • t = C + α • e₁ u w a b + β • e₂ u w a b ∧ 0 < α ∧ β < 0) ∧
      (∃ s α β : ℝ, P + s • t = C + α • e₁ u w a b + β • e₂ u w a b ∧ α < 0 ∧ 0 < β)

/-- II.33, closing remark. -/
def c47 : Prop :=
  ∀ (K₁ K₂ : Set Pt) (C u w : Pt) (a b : ℝ), OppRep K₁ K₂ C u w a b → ∀ P t : Pt, t ≠ 0 →
    (∃ X ∈ K₁, OnL P t X) → (∃ X ∈ K₂, OnL P t X) →
      (¬ ∃ X ∈ K₁, ∃ Y ∈ K₁, X ≠ Y ∧ OnL P t X ∧ OnL P t Y) ∧
      (¬ ∃ X ∈ K₂, ∃ Y ∈ K₂, X ≠ Y ∧ OnL P t X ∧ OnL P t Y)

/-- II.34. -/
def c48 : Prop :=
  ∀ K₁ K₂ : Set Pt, Opposite K₁ K₂ → ∀ P t : Pt, Touches K₁ P t →
    ∀ X Y : Pt, Chord K₂ t X Y → OppDiam K₁ K₂ P (midpoint ℝ X Y - P)

/-- II.35. -/
def c49 : Prop :=
  ∀ K₁ K₂ : Set Pt, Opposite K₁ K₂ → ∀ P d : Pt, OppDiam K₁ K₂ P d →
    ∀ X ∈ K₁, ∀ Y ∈ K₁, X ≠ Y → OnL P d (midpoint ℝ X Y) →
      ∀ E ∈ K₂, OnL P d E → ∀ t : Pt, Touches K₂ E t → Par t (Y - X)

/-- II.36. -/
def c50 : Prop :=
  ∀ K₁ K₂ : Set Pt, Opposite K₁ K₂ → ∀ X Y X' Y' : Pt, X ∈ K₁ → Y ∈ K₁ → X' ∈ K₂ → Y' ∈ K₂ →
    X ≠ Y → X' ≠ Y' → Par (Y - X) (Y' - X') →
      OppDiam K₁ K₂ (midpoint ℝ X Y) (midpoint ℝ X' Y' - midpoint ℝ X Y)

end OldestOpen.Listed.r3u19.Blind
