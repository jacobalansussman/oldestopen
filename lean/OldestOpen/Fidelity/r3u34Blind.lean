import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u34, blind statements (Hero, *Dioptra* and *Mechanica*)

Conventions not fixed by the rules:
- Plane figures live in `Pt` (`OldestOpen.Euclid.Basic`), area is `area` (Lebesgue measure); space is
  `E3 := EuclideanSpace ℝ (Fin 3)` with coordinate `2` vertical, volume is Lebesgue measure.
- "Similar figure in ratio `k` of lines" (Hero, *Mechanica* I 13): the image under a map that multiplies every
  distance by `k` (`IsSim k f`).
- A "field" / "figure" is a bounded measurable set of positive area.
- "Given parts" of a division: positive weights `w`, part `i` has area `w i / Σ w` of the whole.
- Vertical planes (c14): the vertical plane through two points whose horizontal projections differ has horizontal
  normal obtained by turning that projection a right angle; two such planes are perpendicular iff the horizontal
  projections of their directions are orthogonal (`vertPerp`).
- c28: the scan's naming of the order of the four proportionals is garbled; the order stated is the one the
  figure determines (αβ, γε, αξ, βγ).
-/

namespace OldestOpen.Listed.r3u34.Blind

open OldestOpen.Euclid EuclideanGeometry MeasureTheory

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map multiplying all distances by `k` (a similarity of ratio `k`). -/
def IsSim {X : Type*} [MetricSpace X] (k : ℝ) (f : X → X) : Prop :=
  ∀ p q, dist (f p) (f q) = k * dist p q

/-- A plane figure: bounded, measurable, positive area. -/
def Fig (F : Set Pt) : Prop := MeasurableSet F ∧ Bornology.IsBounded F ∧ 0 < area F

/-- A solid figure: bounded, measurable, positive volume. -/
def Solid (F : Set E3) : Prop :=
  MeasurableSet F ∧ Bornology.IsBounded F ∧ 0 < (volume F).toReal

/-- The vertical planes through `A, L` and through `D, K` are perpendicular. -/
def vertPerp (A L D K : E3) : Prop :=
  (L 0 - A 0) * (K 0 - D 0) + (L 1 - A 1) * (K 1 - D 1) = 0

/-- Dioptra 23: right triangle = half the product of the sides about the right angle. -/
def c04 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ≠ B → ∠ A B C = Real.pi / 2 →
    area (convexHull ℝ {A, B, C}) = dist A B * dist B C / 2

/-- Dioptra 23: right trapezium = half the sum of the parallels times the perpendicular between them. -/
def c05 : Prop :=
  ∀ A B C D : Pt, A ≠ B → D ≠ C → A ≠ D → ∠ D A B = Real.pi / 2 → ∠ A D C = Real.pi / 2 →
    (line[ℝ, A, D]).SSameSide B C →
    area (convexHull ℝ {A, B, C, D}) = (dist A B + dist D C) / 2 * dist A D

/-- Dioptra 24: division of a field into given parts by parallel lines (here seven equal parts). -/
def c07 : Prop :=
  ∀ (F : Set Pt), Fig F → ∀ (v : Pt), v ≠ 0 → ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 < w i) →
    ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧
      F ⊆ {x | t 0 ≤ inner ℝ x v ∧ inner ℝ x v < t (Fin.last n)} ∧
      ∀ i : Fin n, area {x ∈ F | t i.castSucc ≤ inner ℝ x v ∧ inner ℝ x v < t i.succ}
        = w i / (∑ j, w j) * area F

/-- Direction angle of `x` seen from `M`. -/
noncomputable def dirAngle (M x : Pt) : ℝ := Complex.arg ⟨(x - M) 0, (x - M) 1⟩

/-- Dioptra 25: divide a given field into given parts by lines from a given point (here seven equal parts). -/
def c09 : Prop :=
  ∀ (F : Set Pt), Fig F → ∀ (M : Pt) (n : ℕ) (w : Fin n → ℝ), 0 < n → (∀ i, 0 < w i) →
    ∃ α : Fin (n + 1) → ℝ, StrictMono α ∧ α (Fin.last n) = α 0 + 2 * Real.pi ∧
      ∀ i : Fin n,
        area {x ∈ F | x ≠ M ∧ ∃ k : ℤ, α i.castSucc ≤ dirAngle M x + 2 * Real.pi * k ∧
            dirAngle M x + 2 * Real.pi * k < α i.succ} = w i / (∑ j, w j) * area F

/-- Dioptra 25: the rectangle under the base `AB` and the perpendicular `MN` is double the triangle `ABM`. -/
def c10 : Prop :=
  ∀ A B M N : Pt, AffineIndependent ℝ ![A, B, M] → N ∈ line[ℝ, A, B] → inner ℝ (M - N) (B - A) = 0 →
    dist A B * dist M N = 2 * area (convexHull ℝ {A, B, M})

/-- Dioptra 26: `HK`, `HL` the same part of `ZH`, `ΘH` produced beyond `H`; then `KL` is the same part of
`ΘZ` (and parallel to it), the triangles are as the squares on `ZH`, `HK`; e.g. five times gives twenty-five
times. `T` stands for Θ. -/
def c12 : Prop :=
  ∀ (Z H T : Pt) (n : ℕ), AffineIndependent ℝ ![Z, H, T] → 2 ≤ n →
    let K : Pt := H + (1 / (n : ℝ)) • (H - Z)
    let L : Pt := H + (1 / (n : ℝ)) • (H - T)
    dist K L = dist T Z / n ∧ (line[ℝ, K, L]).Parallel (line[ℝ, T, Z]) ∧
    area (convexHull ℝ {Z, H, T}) / area (convexHull ℝ {H, K, L}) = dist Z H ^ 2 / dist H K ^ 2 ∧
    (n = 5 → area (convexHull ℝ {Z, H, T}) = 25 * area (convexHull ℝ {H, K, L}))

/-- Dioptra 30: Heron's formula. -/
def c13 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    let a := dist B C; let b := dist C A; let c := dist A B; let s := (a + b + c) / 2
    area (convexHull ℝ {A, B, C}) = Real.sqrt (s * (s - a) * (s - b) * (s - c))

/-- Dioptra 32: vertical planes through two lines of the horizontal plane that do not cross at right angles
are not at right angles; with `EA = ED` (angle `AED` obtuse), `EH ⊥ AD`: `AH = HD`, each greater than `HE`;
`HZ = AH` can be fitted to the vertical at `E`; with `ZL = ZK = AZ` on `AZ`, `DZ` produced, `AL ⊥ DK`, yet the
vertical planes through `AL` and `DK` are not at right angles. -/
def c14 : Prop :=
  (∀ E P Q : E3, E 2 = 0 → P 2 = 0 → Q 2 = 0 → P ≠ E → Q ≠ E →
      inner ℝ (P - E) (Q - E) ≠ 0 → ¬ vertPerp E P E Q) ∧
  (∀ A D E H : E3, A 2 = 0 → D 2 = 0 → E 2 = 0 → AffineIndependent ℝ ![A, E, D] →
      dist E A = dist E D → Real.pi / 2 < ∠ A E D → H ∈ line[ℝ, A, D] → inner ℝ (E - H) (D - A) = 0 →
      dist A H = dist H D ∧ dist H E < dist A H ∧
      (∃ Z : E3, Z 0 = E 0 ∧ Z 1 = E 1 ∧ dist H Z = dist A H) ∧
      ∀ Z : E3, Z 0 = E 0 → Z 1 = E 1 → dist H Z = dist A H →
        let L : E3 := Z + (Z - A)
        let K : E3 := Z + (Z - D)
        inner ℝ (L - A) (K - D) = 0 ∧ ¬ vertPerp A L D K)

/-- Mechanica I 8: a point moving uniformly along the side `αβ` of a rectangle while `αβ` moves uniformly
parallel to itself along `αγ`, `βδ` (same total time), stays on the diagonal `αδ`, which is unequal to `αβ`. -/
def c25 : Prop :=
  ∀ a b c : Pt, a ≠ b → a ≠ c → ∠ b a c = Real.pi / 2 →
    let d : Pt := b + (c - a)
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → a + t • (b - a) + t • (c - a) ∈ segment ℝ a d) ∧ dist a d ≠ dist a b

/-- Mechanica I 10: similar plane figures on a line and on the mean proportional between it and another
line are as the first line to the other. -/
def c26 : Prop :=
  ∀ a b x : ℝ, 0 < a → 0 < b → 0 < x → a / x = x / b →
    ∀ (F : Set Pt) (f : Pt → Pt), Fig F → IsSim (x / a) f → area F / area (f '' F) = a / b

/-- Mechanica I 10: similar solids on a line and on the first of two mean proportionals between it and
another line are as the first line to the fourth. -/
def c27 : Prop :=
  ∀ a b x y : ℝ, 0 < a → 0 < b → 0 < x → 0 < y → a / x = x / y → x / y = y / b →
    ∀ (F : Set E3) (f : E3 → E3), Solid F → IsSim (x / a) f →
      (volume F).toReal / (volume (f '' F)).toReal = a / b

/-- Mechanica I 11 (mechanical): two mean proportionals to `αβ`, `βγ` at right angles; rectangle `αβγδ`,
centre `η`; a ruler through `δ` meeting `βα`, `βγ` produced at `ξ`, `ε` with `ηξ = ηε` exists, and then
`αβ : γε = γε : αξ = αξ : βγ`. -/
def c28 : Prop :=
  ∀ α β γ : Pt, α ≠ β → γ ≠ β → ∠ α β γ = Real.pi / 2 →
    let δ : Pt := α + (γ - β)
    let η : Pt := midpoint ℝ β δ
    (∃ ξ ε : Pt, Sbtw ℝ β α ξ ∧ Sbtw ℝ β γ ε ∧ Sbtw ℝ ξ δ ε ∧ dist η ξ = dist η ε) ∧
    ∀ ξ ε : Pt, Sbtw ℝ β α ξ → Sbtw ℝ β γ ε → Sbtw ℝ ξ δ ε → dist η ξ = dist η ε →
      dist α β / dist γ ε = dist γ ε / dist α ξ ∧ dist γ ε / dist α ξ = dist α ξ / dist β γ

/-- Mechanica I 13: a line turning about a fixed point `o`, two points on it dividing it from `o` in a given
ratio: the figures they describe are similar (plane and solid). -/
def c29 : Prop :=
  (∀ (o : Pt) (k : ℝ), 0 < k → ∀ F : Set Pt,
      ∃ f : Pt → Pt, IsSim k f ∧ f '' F = (fun p => o + k • (p - o)) '' F) ∧
  (∀ (o : E3) (k : ℝ), 0 < k → ∀ F : Set E3,
      ∃ f : E3 → E3, IsSim k f ∧ f '' F = (fun p => o + k • (p - o)) '' F)

/-- Mechanica I 14: to any given plane figure a similar one in any given ratio can be found. -/
def c30 : Prop :=
  ∀ (F : Set Pt), Fig F → ∀ r : ℝ, 0 < r → ∃ (k : ℝ) (f : Pt → Pt), 0 < k ∧ IsSim k f ∧
    area (f '' F) = r * area F

/-- Mechanica II 31: a line through the point of contact perpendicular to a tangent passes through the
centre. -/
def c37 : Prop :=
  ∀ (O P Q : Pt) (r : ℝ), 0 < r → dist O P = r → P ≠ Q →
    (∀ X ∈ line[ℝ, P, Q], X ≠ P → r < dist O X) → inner ℝ (O - P) (Q - P) = 0

/-- The helix on a cylinder of radius `R`, side `h`: a point running uniformly along a side while the side
turns once uniformly about the axis. -/
noncomputable def helix (R h t : ℝ) : E3 :=
  !₂[R * Real.cos (2 * Real.pi * t), R * Real.sin (2 * Real.pi * t), h * t]

/-- Wrapping the plane strip onto the cylinder of radius `R` (first coordinate along the base circle). -/
noncomputable def wrap (R u z : ℝ) : E3 := !₂[R * Real.cos (u / R), R * Real.sin (u / R), z]

/-- Mechanica II 5: wrapping the hypotenuse of the right triangle with legs the side `h` and the base
circumference `2πR` round the cylinder draws the helix. -/
def c48 : Prop :=
  ∀ R h : ℝ, 0 < R → 0 < h → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    wrap R (2 * Real.pi * R * t) (h * t) = helix R h t

end OldestOpen.Listed.r3u34.Blind
