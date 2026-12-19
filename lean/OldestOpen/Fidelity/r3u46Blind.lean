import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Euclid, *Sectio canonis* 15–20, and Hero, *Definitiones* (unit r3u46), blind statements

Conventions (beyond the shared rules):
* Sectio canonis: a note is a positive rational "pitch number"; raising by a fourth multiplies by `4/3`,
  by a fifth by `3/2`, a tone is `9/8`, the octave `2`. A half-tone is half a tone in the sense of
  composition of ratios, so "less than two tones and a half" is compared after squaring.
  "Dividing an interval into equal parts" means inserting rational mean proportionals.
* Chapters 19–20 (the canon) are stated as the ratio claims of the lengths measured from `B`, string `AB = L`.
  The transcription's "ΗΜ" (ch. 19; `M` is not yet defined there), "∠Κ" and "ΚΕ" (ch. 20) are read as
  `ΗΒ`, `ΛΚ`, `ΕΒ`: the letters of the transcription cannot be meant literally, and only these readings
  give the ratios the text itself draws ("so that MB is the epogdoos of EB").
* Hero: a triangle is three affinely independent points; "isosceles" means exactly two equal sides,
  "scalene" no two equal (the three kinds by sides); right / acute / obtuse by the largest angle.
* Lengths of curves are `eVariationOn` (plane or space) or 1-dim Hausdorff measure; surface areas are
  `μH[2]`; areas are `area`/Lebesgue measure. "Figures" in the isoperimetric claims are compact sets equal
  to the closure of their interior; the perimeter (surface) is the Hausdorff measure of the frontier.
* A "surface with the same boundary" as a plane region `K` (c10) is a continuous image of `K` agreeing with
  the plane on the frontier of `K`.
* c09: the helix traced uniformly during one revolution, placed in coordinates (congruence is invariant);
  "parts" are arcs of equal parameter length; "curved to the same side" = an orientation-preserving motion.
* c17: the plane is filled around a vertex by `k` regular `n`-gons when `k` interior angles
  `(n-2)π/n` make four right angles (as the scholium explains).
* c20: "can contain all others as smaller" is read as greater capacity (volume); literal containment is not
  meant.
* c22: Hero's cone (def. 83) is a solid with a circular base converging to a point (possibly oblique).
* c24 (R8): the sections are of the solid right cylinder by planes through its interior; a section "of the
  acute-angled cone" is a (filled) ellipse, including the circle; the ellipse case is that of a plane
  meeting neither base.
* c27: "solids enclosed by equal and similar figures" are the regular solids of type `{p,q}` (regular
  `p`-gon faces, `q` at each solid angle); a solid angle needs its plane angles to total less than four
  right angles (Elements XI.21, the argument of XIII.18).
* c32: the horn angle is smaller than every rectilinear angle: every straight line from the end of the
  diameter on the side of the circle enters the circle. The clause "so it cannot measure the right angle"
  needs horn angles as magnitudes, which the text does not define; it is not stated.
* c33: two lines are commensurable when one measure measures both (text's definition).
-/

namespace OldestOpen.Listed.r3u46.Blind

open OldestOpen.Euclid EuclideanGeometry MeasureTheory Real

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## Shared definitions -/

def Tri (a b c : Pt) : Prop := AffineIndependent ℝ ![a, b, c]
def Equilateral (a b c : Pt) : Prop := dist a b = dist b c ∧ dist b c = dist c a
def Isosceles (a b c : Pt) : Prop :=
  (dist a b = dist b c ∨ dist b c = dist c a ∨ dist c a = dist a b) ∧ ¬ Equilateral a b c
def Scalene (a b c : Pt) : Prop := dist a b ≠ dist b c ∧ dist b c ≠ dist c a ∧ dist c a ≠ dist a b
def RightT (a b c : Pt) : Prop := ∠ b a c = π / 2 ∨ ∠ a b c = π / 2 ∨ ∠ a c b = π / 2
def AcuteT (a b c : Pt) : Prop := ∠ b a c < π / 2 ∧ ∠ a b c < π / 2 ∧ ∠ a c b < π / 2
def ObtuseT (a b c : Pt) : Prop := π / 2 < ∠ b a c ∨ π / 2 < ∠ a b c ∨ π / 2 < ∠ a c b

/-- A finite set of (straight) segments `L` encloses a figure: a bounded nonempty open region whose
boundary lies on them. -/
def Encloses (L : Set Pt) : Prop :=
  ∃ U : Set Pt, IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧ frontier U ⊆ L

/-- Rotation by a right angle. -/
noncomputable def J (v : Pt) : Pt := !₂[-(v 1), v 0]
/-- The square described on the segment `pq`. -/
noncomputable def sqOn (p q : Pt) : Set Pt := convexHull ℝ {p, q, q + J (q - p), p + J (q - p)}

/-- A similarity of the plane (or space). -/
def IsSimilarity {E : Type*} [MetricSpace E] (f : E → E) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ x y, dist (f x) (f y) = k * dist x y

/-- Rectilineal figure as a finite set of triangles with disjoint interiors (R18). -/
def triReg (t : Pt × Pt × Pt) : Set Pt := convexHull ℝ {t.1, t.2.1, t.2.2}
def region (T : Finset (Pt × Pt × Pt)) : Set Pt := ⋃ t ∈ T, triReg t
def verts (T : Finset (Pt × Pt × Pt)) : Set Pt := ⋃ t ∈ T, ({t.1, t.2.1, t.2.2} : Set Pt)
def IsRectFig (T : Finset (Pt × Pt × Pt)) : Prop :=
  T.Nonempty ∧ (∀ t ∈ T, Tri t.1 t.2.1 t.2.2) ∧
    ∀ t ∈ T, ∀ s ∈ T, t ≠ s → Disjoint (interior (triReg t)) (interior (triReg s))

/-- Commensurable lines (text's definition): one measure measures both. -/
def Commens (a b : ℝ) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ a = k * m ∧ b = l * m

/-- Hero's cone (def. 83): apex `a`, base the disc of centre `o`, radius `ρ`, in the plane through `o`
normal to `n`. -/
def coneSolid (a o n : E3) (ρ : ℝ) : Set E3 :=
  {x | ∃ y, dist y o ≤ ρ ∧ inner ℝ (y - o) n = 0 ∧ x ∈ segment ℝ a y}

/-- Right solid cylinder with axis `o₁o₂` and radius `ρ`. -/
noncomputable def axialCoord (o₁ o₂ x : E3) : ℝ := inner ℝ (x - o₁) (o₂ - o₁) / ‖o₂ - o₁‖ ^ 2
noncomputable def axisDist (o₁ o₂ x : E3) : ℝ := ‖(x - o₁) - axialCoord o₁ o₂ x • (o₂ - o₁)‖
def cylSolid (o₁ o₂ : E3) (ρ : ℝ) : Set E3 :=
  {x | 0 ≤ axialCoord o₁ o₂ x ∧ axialCoord o₁ o₂ x ≤ 1 ∧ axisDist o₁ o₂ x ≤ ρ}
def cylBases (o₁ o₂ : E3) (ρ : ℝ) : Set E3 :=
  {x | (axialCoord o₁ o₂ x = 0 ∨ axialCoord o₁ o₂ x = 1) ∧ axisDist o₁ o₂ x ≤ ρ}

/-- Vertices of a regular pentagon. -/
noncomputable def pent (o : Pt) (r θ : ℝ) (k : ℕ) : Pt :=
  o + !₂[r * cos (θ + 2 * π * k / 5), r * sin (θ + 2 * π * k / 5)]

/-! ## Sectio canonis -/

/-- c01 (prop. 15): the fourth is less than two tones and a half, the fifth less than three and a half. -/
def c01 : Prop := (4 / 3 : ℚ) ^ 2 < (9 / 8) ^ 5 ∧ (3 / 2 : ℚ) ^ 2 < (9 / 8) ^ 7

/-- c02 (prop. 16): the tone cannot be divided into two or more equal parts. -/
def c02 : Prop := ∀ n : ℕ, 2 ≤ n → ¬ ∃ q : ℚ, 0 < q ∧ q ^ n = 9 / 8

/-- c03 (prop. 17): up a fourth, down a fifth, up a fourth, down a fifth: tone, tone, ditone. -/
def c03 : Prop :=
  ∀ b : ℚ, 0 < b →
    let c := b * (4 / 3); let d := c / (3 / 2); let e := d * (4 / 3); let f := e / (3 / 2)
    b / d = 9 / 8 ∧ d / f = 9 / 8 ∧ b / f = (9 / 8) ^ 2

/-- c04 (prop. 18): the pyknon from hypate (a fourth below mese) to lichanos (a ditone below mese)
has no mean proportional, so the parhypate (and the trite) does not divide it equally. -/
def c04 : Prop :=
  ∀ h l m : ℚ, 0 < h → 0 < l → m = h * (4 / 3) → m = l * (9 / 8) ^ 2 → ¬ ∃ p : ℚ, 0 < p ∧ l / p = p / h

/-- c05 (prop. 19): the fixed notes on the canon (lengths from `B`). -/
def c05 : Prop :=
  ∀ L : ℝ, 0 < L →
    let AB := L; let CB := 3 * L / 4; let DB := L / 2; let EB := L / 4
    let ZB := CB / 2; let HB := DB - DB / 3; let ΘB := HB + HB
    let KB := ΘB - ΘB / 3
    AB / CB = 4 / 3 ∧ AB / DB = 2 ∧ AB / EB = 4 ∧ CB / ZB = 2 ∧ DB / HB = 3 / 2 ∧ ΘB / HB = 2 ∧
      ΘB / KB = 3 / 2

/-- c06 (prop. 20): the movable notes: tones above nete hyperbolaion, then a fourth and a fifth. -/
def c06 : Prop :=
  ∀ L : ℝ, 0 < L →
    let EB := L / 4; let MB := EB + EB / 8; let NB := MB + MB / 8
    let ΞB := NB + NB / 3; let OB := ΞB + ΞB / 2
    MB / EB = 9 / 8 ∧ NB / MB = 9 / 8 ∧ ΞB / NB = 4 / 3 ∧ OB / ΞB = 3 / 2

/-! ## Hero, Definitiones -/

/-- c07 (def. 4): the straight line is the least of the lines with the same ends. -/
def c07 : Prop :=
  ∀ (n : ℕ) (p q : EuclideanSpace ℝ (Fin n)) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
    ContinuousOn γ (Set.Icc 0 1) → γ 0 = p → γ 1 = q →
      eVariationOn (fun t : ℝ => AffineMap.lineMap p q t) (Set.Icc 0 1) ≤ eVariationOn γ (Set.Icc 0 1)

/-- c08 (def. 4): neither one nor two straight lines make a figure. -/
def c08 : Prop :=
  (∀ a b : Pt, a ≠ b → ¬ Encloses (segment ℝ a b)) ∧
    ∀ a b c d : Pt, a ≠ b → c ≠ d → ¬ Encloses (segment ℝ a b ∪ segment ℝ c d)

/-- c09 (def. 7): every part of the cylindrical helix is congruent with every (equal) part. -/
def c09 : Prop :=
  ∀ ρ c : ℝ, 0 < ρ → c ≠ 0 →
    let h : ℝ → E3 := fun t => !₂[ρ * cos t, ρ * sin t, c * t]
    ∀ a b l : ℝ, 0 ≤ l → 0 ≤ a → a + l ≤ 2 * π → 0 ≤ b → b + l ≤ 2 * π →
      ∃ e : E3 ≃ᵃⁱ[ℝ] E3, 0 < LinearMap.det e.linearIsometryEquiv.toLinearEquiv.toLinearMap ∧
        ∀ t ∈ Set.Icc 0 l, e (h (a + t)) = h (b + t)

/-- c10 (def. 9): a plane region is the least surface with its boundary, and all its parts coincide. -/
def c10 : Prop :=
  ∀ φ : Pt →ᵃⁱ[ℝ] E3,
    (∀ (K : Set Pt) (F : Pt → E3), IsCompact K → ContinuousOn F K → (∀ x ∈ frontier K, F x = φ x) →
      volume K ≤ μH[2] (F '' K)) ∧
    ∀ p q : Pt, ∃ e : E3 ≃ᵃⁱ[ℝ] E3, e (φ p) = φ q ∧ e '' Set.range φ = Set.range φ

/-- c11 (def. 20): every right angle equals every right angle; not every acute (obtuse) angle equals every
acute (obtuse) one. -/
def c11 : Prop :=
  (∀ a b c d e f : Pt, ∠ a b c = π / 2 → ∠ d e f = π / 2 → ∠ a b c = ∠ d e f) ∧
    (∃ a b c d e f : Pt, 0 < ∠ a b c ∧ ∠ a b c < π / 2 ∧ 0 < ∠ d e f ∧ ∠ d e f < π / 2 ∧
      ∠ a b c ≠ ∠ d e f) ∧
    ∃ a b c d e f : Pt, π / 2 < ∠ a b c ∧ ∠ a b c < π ∧ π / 2 < ∠ d e f ∧ ∠ d e f < π ∧
      ∠ a b c ≠ ∠ d e f

/-- c12 (def. 28): a diameter cuts the circle into two equal parts. -/
def c12 : Prop :=
  ∀ (o : Pt) (r : ℝ) (n : Pt), 0 < r → n ≠ 0 →
    area {x | x ∈ Metric.closedBall o r ∧ 0 < inner ℝ (x - o) n} =
      area {x | x ∈ Metric.closedBall o r ∧ inner ℝ (x - o) n < 0}

/-- c13 (def. 41): right triangles are only isosceles or scalene; no equilateral right triangle. -/
def c13 : Prop :=
  (∃ a b c : Pt, Tri a b c ∧ RightT a b c ∧ Isosceles a b c) ∧
    (∃ a b c : Pt, Tri a b c ∧ RightT a b c ∧ Scalene a b c) ∧
    ∀ a b c : Pt, Tri a b c → RightT a b c → ¬ Equilateral a b c

/-- c14 (def. 48): all equilateral triangles are acute; of the isosceles and the scalene, some are right,
some acute, some obtuse. -/
def c14 : Prop :=
  (∀ a b c : Pt, Tri a b c → Equilateral a b c → AcuteT a b c) ∧
    (∃ a b c : Pt, Tri a b c ∧ Isosceles a b c ∧ RightT a b c) ∧
    (∃ a b c : Pt, Tri a b c ∧ Isosceles a b c ∧ AcuteT a b c) ∧
    (∃ a b c : Pt, Tri a b c ∧ Isosceles a b c ∧ ObtuseT a b c) ∧
    (∃ a b c : Pt, Tri a b c ∧ Scalene a b c ∧ RightT a b c) ∧
    (∃ a b c : Pt, Tri a b c ∧ Scalene a b c ∧ AcuteT a b c) ∧
    (∃ a b c : Pt, Tri a b c ∧ Scalene a b c ∧ ObtuseT a b c)

/-- c15 (def. 56): of parallelograms with the same sides the right-angled one is the greatest. -/
def c15 : Prop :=
  ∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' → dist a b = dist a' b' → dist b c = dist b' c' →
    ∠ a b c = π / 2 → ∠ a' b' c' ≠ π / 2 →
      area (convexHull ℝ {a', b', c', a' + (c' - b')}) < area (convexHull ℝ {a, b, c, a + (c - b)})

/-- c16 (def. 70): parallel lines in a plane have all perpendiculars from one to the other equal. -/
def c16 : Prop :=
  ∀ l₁ l₂ : AffineSubspace ℝ Pt, Module.finrank ℝ l₁.direction = 1 →
    Module.finrank ℝ l₂.direction = 1 → (l₁ : Set Pt) ∩ l₂ = ∅ →
      ∀ p ∈ l₁, ∀ q ∈ l₁, Metric.infDist p (l₂ : Set Pt) = Metric.infDist q (l₂ : Set Pt)

/-- c17 (def. 73): only triangle (six at a point), square (four), hexagon (three) fill the plane. -/
def c17 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 1 ≤ k →
    ((k : ℝ) * (((n : ℝ) - 2) * π / n) = 2 * π ↔
      (n = 3 ∧ k = 6) ∨ (n = 4 ∧ k = 4) ∨ (n = 6 ∧ k = 3))

/-- c18 (def. 80): a plane section of a sphere is a circle. -/
def c18 : Prop :=
  ∀ (o : E3) (r : ℝ) (P : AffineSubspace ℝ E3), 0 < r → Module.finrank ℝ P.direction = 2 →
    (∃ x ∈ P, dist x o < r) →
      ∃ c ∈ P, ∃ ρ : ℝ, 0 < ρ ∧ Metric.sphere o r ∩ P = {x | x ∈ P ∧ dist x c = ρ}

/-- c19 (def. 82): the circle is greater than every other plane figure of the same perimeter. -/
def c19 : Prop :=
  ∀ (K : Set Pt) (r : ℝ), 0 < r → IsCompact K → closure (interior K) = K →
    μH[1] (frontier K) = ENNReal.ofReal (2 * π * r) → (∀ c, K ≠ Metric.closedBall c r) →
      area K < area (Metric.closedBall (0 : Pt) r)

/-- c20 (def. 82): the sphere is the greatest of solids of the same surface. -/
def c20 : Prop :=
  ∀ (K : Set E3) (r : ℝ), 0 < r → IsCompact K → closure (interior K) = K →
    μH[2] (frontier K) = ENNReal.ofReal (4 * π * r ^ 2) → (∀ c, K ≠ Metric.closedBall c r) →
      (volume K).toReal < (volume (Metric.closedBall (0 : E3) r)).toReal

/-- c21 (defs. 89–91): the cone is right/acute/obtuse as the axis equals/exceeds/falls short of the base
radius, equivalently as its axial triangle is right/acute/obtuse. -/
def c21 : Prop :=
  ∀ (A O B C : Pt) (h ρ : ℝ), 0 < h → 0 < ρ → dist A O = h → O = midpoint ℝ B C → dist O B = ρ →
    ∠ A O B = π / 2 →
      (h = ρ ↔ RightT B A C) ∧ (ρ < h ↔ AcuteT B A C) ∧ (h < ρ ↔ ObtuseT B A C)

/-- c22 (def. 94): a cone cut through the apex gives a triangle, cut parallel to the base a circle. -/
def c22 : Prop :=
  ∀ (a o n : E3) (ρ : ℝ), 0 < ρ → n ≠ 0 → inner ℝ (a - o) n ≠ 0 →
    (∀ P : AffineSubspace ℝ E3, Module.finrank ℝ P.direction = 2 → a ∈ P →
      (∃ y ∈ P, dist y o < ρ ∧ inner ℝ (y - o) n = 0) →
        ∃ b c : E3, AffineIndependent ℝ ![a, b, c] ∧
          coneSolid a o n ρ ∩ P = convexHull ℝ {a, b, c}) ∧
    ∀ P : AffineSubspace ℝ E3, P.direction = (Submodule.span ℝ {n})ᗮ →
      (∃ x ∈ P, x ∈ openSegment ℝ o a) →
        ∃ c ∈ P, ∃ ρ' : ℝ, 0 < ρ' ∧ coneSolid a o n ρ ∩ P = {x | x ∈ P ∧ dist x c ≤ ρ'}

/-- c24 (def. 95): sections of the cylinder are parallelograms or ellipses. -/
def c24 : Prop :=
  ∀ (o₁ o₂ : E3) (ρ : ℝ), o₁ ≠ o₂ → 0 < ρ →
    ∀ P : AffineSubspace ℝ E3, Module.finrank ℝ P.direction = 2 →
      (∃ x ∈ P, x ∈ interior (cylSolid o₁ o₂ ρ)) →
        (o₂ - o₁ ∈ P.direction →
          ∃ p q r : E3, AffineIndependent ℝ ![p, q, r] ∧
            cylSolid o₁ o₂ ρ ∩ P = convexHull ℝ {p, q, r, p + (r - q)}) ∧
        (o₂ - o₁ ∉ P.direction → (P : Set E3) ∩ cylBases o₁ o₂ ρ = ∅ →
          ∃ f₁ ∈ P, ∃ f₂ ∈ P, ∃ s : ℝ, dist f₁ f₂ < s ∧
            cylSolid o₁ o₂ ρ ∩ P = {x | x ∈ P ∧ dist x f₁ + dist x f₂ ≤ s})

/-- c26 (def. 102): the pentagon equals three triangles made by two lines from one vertex. -/
def c26 : Prop :=
  ∀ (o : Pt) (r θ : ℝ), 0 < r →
    let v := pent o r θ
    area (convexHull ℝ {v 0, v 1, v 2, v 3, v 4}) =
      area (convexHull ℝ {v 0, v 1, v 2}) + area (convexHull ℝ {v 0, v 2, v 3}) +
        area (convexHull ℝ {v 0, v 3, v 4})

/-- c27 (def. 103): there are only five solids enclosed by equal and similar figures. -/
def c27 : Prop :=
  {pq : ℕ × ℕ | 3 ≤ pq.1 ∧ 3 ≤ pq.2 ∧ (pq.2 : ℝ) * (((pq.1 : ℝ) - 2) * π / pq.1) < 2 * π} =
    {(3, 3), (3, 4), (3, 5), (4, 3), (5, 3)}

/-- c30 (def. 116): to construct a figure similar to one given rectilineal figure and equal to another;
for solids likewise (by two mean proportionals: existence only). -/
def c30 : Prop :=
  (∀ A B : Finset (Pt × Pt × Pt), IsRectFig A → IsRectFig B →
    ∃ f : Pt → Pt, IsSimilarity f ∧ (∀ p ∈ verts A, Constructible (verts A ∪ verts B) (f p)) ∧
      area (f '' region A) = area (region B)) ∧
  ∀ A B : Set E3, MeasurableSet A → MeasurableSet B → 0 < volume A → volume A < ⊤ →
    0 < volume B → volume B < ⊤ → ∃ f : E3 → E3, IsSimilarity f ∧ volume (f '' A) = volume B

/-- c31 (def. 118): every circle is similar to every circle. -/
def c31 : Prop :=
  ∀ (o₁ o₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    ∃ f : Pt → Pt, IsSimilarity f ∧ f '' Metric.closedBall o₁ r₁ = Metric.closedBall o₂ r₂

/-- c32 (def. 120): the horn angle at the end of a diameter is less than every rectilinear angle. -/
def c32 : Prop :=
  ∀ (o a d : Pt) (r : ℝ), 0 < r → dist o a = r → 0 < inner ℝ d (o - a) →
    ∃ t : ℝ, 0 < t ∧ a + t • d ∈ Metric.ball o r

/-- c33 (def. 129): there are infinitely many lines commensurable with a given line. -/
def c33 : Prop := ∀ a : ℝ, 0 < a → {b : ℝ | 0 < b ∧ Commens a b}.Infinite

/-- c34: in every triangle any two sides are greater than the third. -/
def c34 : Prop :=
  ∀ a b c : Pt, Tri a b c →
    dist a c < dist a b + dist b c ∧ dist b c < dist b a + dist a c ∧ dist a b < dist a c + dist c b

/-- c35: in a right triangle the squares on the legs equal the square on the hypotenuse. -/
def c35 : Prop :=
  ∀ a b c : Pt, Tri a b c → ∠ a b c = π / 2 → area (sqOn a b) + area (sqOn b c) = area (sqOn a c)

/-- c36: the circumference is 3 1/7 times the diameter. -/
def c36 : Prop :=
  ∀ (o : Pt) (r : ℝ), 0 < r → μH[1] (Metric.sphere o r) = ENNReal.ofReal (22 / 7 * (2 * r))

/-- c37: diameter times circumference equals four circles. -/
def c37 : Prop :=
  ∀ (o : Pt) (r : ℝ), 0 < r →
    2 * r * (μH[1] (Metric.sphere o r)).toReal = 4 * area (Metric.closedBall o r)

/-- c38: all right angles are equal. -/
def c38 : Prop := ∀ a b c d e f : Pt, ∠ a b c = π / 2 → ∠ d e f = π / 2 → ∠ a b c = ∠ d e f

/-- c39: two straight lines cannot enclose a space. -/
def c39 : Prop := ∀ a b c d : Pt, a ≠ b → c ≠ d → ¬ Encloses (segment ℝ a b ∪ segment ℝ c d)

/-- c40: things equal to the same thing are equal. -/
def c40 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a = c → b = c → a = b
/-- c41: equals added to equals give equals. -/
def c41 : Prop := ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a = b → c = d → a + c = b + d
/-- c42: equals subtracted from equals leave equals. -/
def c42 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → c < a → d < b → a = b → c = d → a - c = b - d
/-- c43: equals added to unequals give unequals. -/
def c43 : Prop := ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a ≠ b → c = d → a + c ≠ b + d
/-- c44: equals subtracted from unequals leave unequals. -/
def c44 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → c < a → d < b → a ≠ b → c = d → a - c ≠ b - d
/-- c45: doubles of the same thing are equal. -/
def c45 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a = 2 * c → b = 2 * c → a = b
/-- c46: halves of the same thing are equal. -/
def c46 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a = c / 2 → b = c / 2 → a = b
/-- c47: the whole is greater than the part. -/
def c47 : Prop := ∀ b c : ℝ, 0 < b → 0 < c → b < b + c

/-- c48: two straight lines cannot enclose a space (repeated). -/
def c48 : Prop := ∀ a b c d : Pt, a ≠ b → c ≠ d → ¬ Encloses (segment ℝ a b ∪ segment ℝ c d)

/-- c49 (Elements I.6): sides opposite equal angles are equal. -/
def c49 : Prop := ∀ a b c : Pt, Tri a b c → ∠ a b c = ∠ a c b → dist a b = dist a c

/-- c50: seven kinds of triangles: equilateral (always acute), isosceles and scalene each right,
obtuse or acute. -/
def c50 : Prop := c14

end OldestOpen.Listed.r3u46.Blind
