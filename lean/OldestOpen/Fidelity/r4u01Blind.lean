import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Blind statements for unit r4u01

Conventions (beyond rules R1–R18):
- Plane geometry in `Pt`; a circle is a centre and a positive radius; "circle A : circle B" is the ratio of the
  areas (Lebesgue measure) of the open discs, `disk`.
- A line `line[ℝ, P, Q]` (with `P ≠ Q`) touches the circle `(c, r)` at `X` (`TouchAt`): `X` is on the line, on the
  circle, and the line is perpendicular to the radius `cX`. A tangent drawn from a point `P` to the circle touches at
  `X ≠ P` (`TangFrom`).
- Ibn Qurra's Arabic of *On touching circles* is used as printed (OCR). Where the enunciation and the proof's
  conclusion disagree (c15, c25) the proof's conclusion is followed (R17) and noted. "Consecutive" circles are
  indexed `0, …, n` with centres in order on one line (`Sbtw`).
- Apollonius, *Cutting off of a ratio* (Halley's Latin). Parallel loci: line AB is `E + s • (B - E)`; line ΓΔ is
  `Z + t • (B - E)`, so that B and Δ lie on the same side of EZ (as in the figure). Ray EB / EA is `σ = 1 / -1`,
  ray ZΔ / ZΓ is `τ = 1 / -1`; the cut ratio is `EK : ZΛ`. "A line nearer Z" is one whose point Λ on ΓΔ is nearer
  Z. Locus 3: the lines meet at E, AB is `E + s • (B - E)`, ΓΔ is `E + t • (Δ - E)`; the point Z lies in angle
  BEΔ (the text's "angle AEB" cannot be meant literally, A, E, B being on one line; the cases fix BEΔ); the cut
  ratio is (segment on ΓΔ) : (segment on AB), as in all three cases; "nearer E" is measured on ΓΔ.
- The given ratio of a construction is the ratio of two lengths between constructible points (`GivenRatio`).
-/

namespace OldestOpen.Listed.r4u01.Blind

open EuclideanGeometry OldestOpen.Euclid Real RealInnerProductSpace Affine

/-- Area of the disc of a circle. -/
noncomputable def disk (c : Pt) (r : ℝ) : ℝ := area (Metric.ball c r)

/-- The line through `P, Q` touches the circle `(c, r)` at `X`. -/
def TouchAt (P Q c X : Pt) (r : ℝ) : Prop :=
  X ∈ line[ℝ, P, Q] ∧ dist X c = r ∧ ⟪Q - P, c - X⟫ = 0

/-- The line through `P, Q` touches the circle `(c, r)`. -/
def Touches (P Q c : Pt) (r : ℝ) : Prop := ∃ X, TouchAt P Q c X r

/-- A tangent drawn from `P` touches the circle `(c, r)` at `X`. -/
def TangFrom (P c : Pt) (r : ℝ) (X : Pt) : Prop :=
  dist X c = r ∧ P ≠ X ∧ ⟪P - X, c - X⟫ = 0

/-- Circles `0..n`, consecutive ones touching externally, centres in order on one line. -/
def Chain (n : ℕ) (c : ℕ → Pt) (r : ℕ → ℝ) : Prop :=
  (∀ i ≤ n, 0 < r i) ∧ (∀ i < n, dist (c i) (c (i + 1)) = r i + r (i + 1)) ∧
    (∀ i, i + 2 ≤ n → Sbtw ℝ (c i) (c (i + 1)) (c (i + 2)))

/-- The circles are in continued proportion. -/
def ContProp (n : ℕ) (c : ℕ → Pt) (r : ℕ → ℝ) : Prop :=
  ∀ i, i + 2 ≤ n → disk (c i) (r i) / disk (c (i + 1)) (r (i + 1)) =
    disk (c (i + 1)) (r (i + 1)) / disk (c (i + 2)) (r (i + 2))

/-! ## Archimedes, heptagon (Hogendijk) -/

/-- `archimedes-construction-of-the-regular-heptagon-p15-16`, the independent statement. -/
def c01 : Prop :=
  ∀ (O P Q P' Q' : Pt) (R α : ℝ), 0 < R → 0 < α → α < π →
    dist P O = R → dist Q O = R → dist P' O = R → dist Q' O = R →
    ∠ P O Q = π - α → ∠ P' O Q' = α / 2 →
    2 * R ^ 2 = R * dist P Q + dist P' Q' ^ 2

/-- `archimedes-construction-of-the-regular-heptagon-p17`, the independent statement. -/
def c02 : Prop :=
  ∀ A B G D Z T H K : Pt, A ≠ B → dist A B = dist A G → ⟪B - A, G - A⟫ = 0 → D = B + G - A →
    Sbtw ℝ B A Z → T ∈ line[ℝ, B, G] → T ∈ line[ℝ, D, Z] → H ∈ line[ℝ, A, G] → H ∈ line[ℝ, D, Z] →
    area (convexHull ℝ {Z, A, H}) = area (convexHull ℝ {G, T, D}) →
    K ∈ line[ℝ, A, B] → (∃ c : ℝ, T - K = c • (G - A)) →
    dist A B * dist K B = dist Z A ^ 2 ∧ dist Z K * dist A K = dist K B ^ 2 ∧
      dist A K < dist Z K ∧ dist A K < dist Z A ∧ dist A K < dist K B

/-- `archimedes-construction-of-the-regular-heptagon-p18`, the independent statement. -/
def c03 : Prop :=
  ∀ A B : Pt, A ≠ B → ∃ G D E : Pt,
    Sbtw ℝ A G D ∧ Sbtw ℝ G D B ∧
    dist A D * dist G D = dist D B ^ 2 ∧ dist G B * dist D B = dist A G ^ 2 ∧
    dist G D < dist A G ∧ dist G D < dist D B ∧
    E ∉ line[ℝ, A, B] ∧ dist G E = dist A G ∧ dist D E = dist D B ∧
    ∀ O Z H : Pt, dist E O = dist A O → dist B O = dist A O →
      Z ∈ line[ℝ, E, G] → dist Z O = dist A O → Z ≠ E →
      H ∈ line[ℝ, E, D] → dist H O = dist A O → H ≠ E →
      ∠ A O Z = 2 * π / 7 ∧ ∠ Z O H = 2 * π / 7 ∧ ∠ E O B = 2 * π / 7 ∧
        ∠ A O E = 4 * π / 7 ∧ ∠ H O B = 4 * π / 7

/-! ## Archimedes, On touching circles (Ibn Qurra) -/

/-- `archimedes-on-touching-circles-p01`, the independent statement. -/
def c04 : Prop :=
  ∀ (n : ℕ) (c : ℕ → Pt) (r : ℕ → ℝ) (Z W : Pt), 2 ≤ n → Chain n c r →
    Z ∈ line[ℝ, c 0, c 1] → Z ∉ segment ℝ (c 0) (c n) → Z ≠ W →
    (∀ i ≤ n, Touches Z W (c i) (r i)) → ContProp n c r

/-- `archimedes-on-touching-circles-p01b`, the independent statement. -/
def c05 : Prop :=
  ∀ (n : ℕ) (c : ℕ → Pt) (r : ℕ → ℝ) (Z W : Pt) (i : ℕ), 2 ≤ n → Chain n c r → ContProp n c r →
    Z ∈ line[ℝ, c 0, c 1] → Z ∉ segment ℝ (c 0) (c n) → Z ≠ W → i < n →
    Touches Z W (c i) (r i) → Touches Z W (c (i + 1)) (r (i + 1)) →
    ∀ j ≤ n, Touches Z W (c j) (r j)

/-- `archimedes-on-touching-circles-p02`, the independent statement. -/
def c06 : Prop :=
  ∀ (c : ℕ → Pt) (r : ℕ → ℝ) (Z W : Pt), Chain 2 c r →
    Z ∈ line[ℝ, c 0, c 1] → Z ∉ segment ℝ (c 0) (c 2) → Z ≠ W →
    (∀ i ≤ 2, Touches Z W (c i) (r i)) →
    disk (c 0) (r 0) / disk (c 1) (r 1) = disk (c 1) (r 1) / disk (c 2) (r 2)

/-- `archimedes-on-touching-circles-p03`, the independent statement. -/
def c07 : Prop :=
  ∀ (c : ℕ → Pt) (r : ℕ → ℝ) (Z W : Pt), Chain 2 c r → ContProp 2 c r →
    Z ∈ line[ℝ, c 0, c 1] → Z ∉ segment ℝ (c 0) (c 2) → Z ≠ W →
    Touches Z W (c 2) (r 2) → Touches Z W (c 1) (r 1) → Touches Z W (c 0) (r 0)

/-- `archimedes-on-touching-circles-p03-cor`, the independent statement. -/
def c08 : Prop :=
  ∀ (a b P Q K T : Pt) (ra rb : ℝ), 0 < ra → 0 < rb → dist a b = ra + rb → P ≠ Q →
    TouchAt P Q a K ra → TouchAt P Q b T rb → K ≠ T →
    (2 * ra) / dist K T = dist K T / (2 * rb)

/-- `archimedes-on-touching-circles-p04`, the independent statement. -/
def c09 : Prop :=
  ∀ (a b D W X Y : Pt) (ra rb : ℝ), a ≠ b → 0 < ra → 0 < rb →
    D ∈ line[ℝ, a, b] → D ∉ segment ℝ a b → D ≠ W →
    TouchAt D W a X ra → TouchAt D W b Y rb → D ≠ X → D ≠ Y →
    disk a ra / disk b rb = dist D X ^ 2 / dist D Y ^ 2

/-- `archimedes-on-touching-circles-p05`, the independent statement. -/
def c10 : Prop :=
  ∀ (n : ℕ) (c : ℕ → Pt) (r : ℕ → ℝ) (T : ℕ → Pt), 2 ≤ n → Chain n c r → ContProp n c r →
    (∀ i < n, TangFrom (c (i + 1)) (c i) (r i) (T i)) →
    ∀ i, i + 2 ≤ n → disk (c i) (r i) / disk (c (i + 1)) (r (i + 1)) =
      dist (c (i + 1)) (T i) ^ 2 / dist (c (i + 2)) (T (i + 1)) ^ 2

/-- `archimedes-on-touching-circles-p05-cor`, the independent statement. -/
def c11 : Prop :=
  ∀ (n : ℕ) (c : ℕ → Pt) (r : ℕ → ℝ) (T : ℕ → Pt), 3 ≤ n → Chain n c r → ContProp n c r →
    (∀ i < n, TangFrom (c (i + 1)) (c i) (r i) (T i)) →
    (∀ i < n, (line[ℝ, c 0, c 1]).SSameSide (T i) (T 0)) →
    (∀ i, i + 3 ≤ n → dist (c (i + 1)) (T i) / dist (c (i + 2)) (T (i + 1)) =
      dist (c (i + 2)) (T (i + 1)) / dist (c (i + 3)) (T (i + 2))) ∧
    (∀ i, i + 2 ≤ n → line[ℝ, c (i + 1), T i] ∥ line[ℝ, c (i + 2), T (i + 1)]) ∧
    (∀ i, i + 2 ≤ n → ∠ (c i) (c (i + 1)) (T i) = ∠ (c (i + 1)) (c (i + 2)) (T (i + 1)) ∧
      ∠ (c i) (T i) (c (i + 1)) = π / 2)

/-- Far end `F j` (j ≥ 1) of the diameter of circle `j` on the line of centres. -/
noncomputable def farEnd (c : ℕ → Pt) (r : ℕ → ℝ) (j : ℕ) : Pt :=
  c j + (r j / (r (j - 1) + r j)) • (c j - c (j - 1))

/-- `archimedes-on-touching-circles-p06`, the independent statement. -/
def c12 : Prop :=
  ∀ (n : ℕ) (c : ℕ → Pt) (r : ℕ → ℝ) (T : ℕ → Pt), 2 ≤ n → Chain n c r → ContProp n c r →
    (∀ i < n, TangFrom (farEnd c r (i + 1)) (c i) (r i) (T i)) →
    (∀ i, i + 2 ≤ n → disk (c i) (r i) / disk (c (i + 1)) (r (i + 1)) =
      dist (farEnd c r (i + 1)) (T i) ^ 2 / dist (farEnd c r (i + 2)) (T (i + 1)) ^ 2) ∧
    ((∀ i < n, (line[ℝ, c 0, c 1]).SSameSide (T i) (T 0)) →
      (∀ i, i + 2 ≤ n → line[ℝ, farEnd c r (i + 1), T i] ∥ line[ℝ, farEnd c r (i + 2), T (i + 1)]) ∧
      (∀ i, i + 3 ≤ n → dist (farEnd c r (i + 1)) (T i) / dist (farEnd c r (i + 2)) (T (i + 1)) =
        dist (farEnd c r (i + 2)) (T (i + 1)) / dist (farEnd c r (i + 3)) (T (i + 2))))

/-- `archimedes-on-touching-circles-p07`, the independent statement. -/
def c13 : Prop :=
  ∀ (n : ℕ) (A u : Pt) (r : ℕ → ℝ) (T : ℕ → Pt), 2 ≤ n → ‖u‖ = 1 →
    (∀ i ≤ n, 0 < r i) → (∀ i < n, r i ≠ r (i + 1)) →
    ContProp n (fun i => A + r i • u) r →
    (∀ i < n, TangFrom (A + (2 * r (i + 1)) • u) (A + r i • u) (r i) (T i)) →
    ∀ i, i + 2 ≤ n → disk (A + r i • u) (r i) / disk (A + r (i + 1) • u) (r (i + 1)) =
      dist (A + (2 * r (i + 1)) • u) (T i) ^ 2 / dist (A + (2 * r (i + 2)) • u) (T (i + 1)) ^ 2

/-- `archimedes-on-touching-circles-p08`, the independent statement. -/
def c14 : Prop :=
  ∀ (a b G H D Z : Pt) (ra rb : ℝ), 0 < ra → 0 < rb →
    TangFrom G a ra H → TangFrom D b rb Z → ∠ a G H = ∠ b D Z →
    disk a ra / disk b rb = dist G H ^ 2 / dist D Z ^ 2

/-- `archimedes-on-touching-circles-p09`, the independent statement. -/
def c15 : Prop :=
  ∀ (a b H Z X : Pt) (ra rb : ℝ), 0 < ra → 0 < rb → dist a b = ra + rb →
    let D := a + (ra / (ra + rb)) • (a - b)
    let E := b + (rb / (ra + rb)) • (b - a)
    TangFrom D b rb H → TangFrom E a ra Z → Wbtw ℝ D X H → Wbtw ℝ E X Z →
    disk a ra / disk b rb = (dist D H ^ 2 / dist E Z ^ 2) ^ 2

/-- `archimedes-on-touching-circles-p10`, the independent statement. -/
def c16 : Prop :=
  ∀ (O A B G D : Pt) (r : ℝ), 0 < r → dist A O = r → midpoint ℝ A B = O →
    G ≠ A → ⟪G - A, B - A⟫ = 0 → dist D O = r → D ≠ B → D ∈ line[ℝ, B, G] →
    dist G B * dist B D = dist A B ^ 2

/-- `archimedes-on-touching-circles-p10-cor`, the independent statement. -/
def c17 : Prop :=
  ∀ (O A B G D G' D' : Pt) (r : ℝ), 0 < r → dist A O = r → midpoint ℝ A B = O →
    G ≠ A → ⟪G - A, B - A⟫ = 0 → dist D O = r → D ≠ B → D ∈ line[ℝ, B, G] →
    G' ≠ A → ⟪G' - A, B - A⟫ = 0 → dist D' O = r → D' ≠ B → D' ∈ line[ℝ, B, G'] →
    dist G B * dist B D = dist A B ^ 2 ∧ dist G' B * dist B D' = dist A B ^ 2 ∧
      dist G B * dist B D = dist G' B * dist B D'

/-- `archimedes-on-touching-circles-p11`, the independent statement. -/
def c18 : Prop :=
  ∀ (A B G D E Z : Pt) (r : ℝ), 0 < r → dist B A = r → midpoint ℝ B G = A →
    D ≠ B → ⟪D - B, A - B⟫ = 0 → TangFrom D A r E → E ≠ B →
    Z ∈ line[ℝ, B, G] → Z ∈ line[ℝ, D, E] →
    dist D E * dist E Z = dist Z B * dist B A ∧ dist D Z * dist Z E = dist B Z * dist Z A

/-- `archimedes-on-touching-circles-p12`, the independent statement. -/
def c19 : Prop :=
  ∀ (A B G D E Z : Pt) (r : ℝ), 0 < r → dist B A = r → midpoint ℝ B G = A →
    D ≠ G → ⟪D - G, A - G⟫ = 0 → TangFrom D A r E → E ≠ G →
    Z ∈ line[ℝ, B, G] → Z ∈ line[ℝ, D, E] →
    dist Z E * dist E D = dist A G * dist G Z ∧ dist E Z * dist Z D = dist A Z * dist Z G

/-- `archimedes-on-touching-circles-p13`, the independent statement. -/
def c20 : Prop :=
  ∀ (a b G T L Z H K : Pt) (ra rb : ℝ), 0 < ra → 0 < rb → ra ≠ rb → dist G a = ra →
    b - G = (rb / ra) • (a - G) →
    ⟪T - G, a - G⟫ = 0 → ⟪L - G, a - G⟫ = 0 → Z ∈ line[ℝ, G, a] →
    TangFrom Z a ra H → T ∈ line[ℝ, Z, H] → TangFrom Z b rb K → L ∈ line[ℝ, Z, K] →
    disk a ra / disk b rb = (dist Z H * dist H T / (dist Z K * dist K L)) ^ 2

/-- `archimedes-on-touching-circles-p14`, the independent statement. -/
def c21 : Prop :=
  ∀ (a b G D E : Pt) (ra rb : ℝ), 0 < ra → 0 < rb →
    (∀ P : Pt, ¬ (dist P a = ra ∧ dist P b = rb)) →
    TangFrom a b rb G → TangFrom b a ra D →
    line[ℝ, a, G] ≠ line[ℝ, b, D] → E ∈ line[ℝ, a, G] → E ∈ line[ℝ, b, D] →
    dist a E * dist E G = dist b E * dist E D

/-- `archimedes-on-touching-circles-p15`, the independent statement. -/
def c22 : Prop :=
  ∀ (o B G D Z E H : Pt) (r : ℝ), 0 < r → dist B o = r → dist G o = r → B ≠ G →
    Sbtw ℝ B G D → TangFrom D o r Z →
    E ∈ line[ℝ, D, Z] → ⟪E - G, o - G⟫ = 0 → H ∈ line[ℝ, D, Z] → ⟪H - B, o - B⟫ = 0 →
    dist H D / dist D E = dist H Z / dist Z E

/-- Setting of Prop. 16: diameter GT, D on its extension beyond T, tangent DZ meeting the tangent at G in E, and
GH perpendicular to DZ. -/
def P16 (A G T D Z E H : Pt) (r : ℝ) : Prop :=
  0 < r ∧ dist G A = r ∧ midpoint ℝ G T = A ∧ Sbtw ℝ G T D ∧ TangFrom D A r Z ∧
    E ∈ line[ℝ, D, Z] ∧ ⟪E - G, A - G⟫ = 0 ∧ H ∈ line[ℝ, D, Z] ∧ ⟪G - H, Z - D⟫ = 0

def c23 : Prop :=
  ∀ (A G T D Z E H : Pt) (r : ℝ), P16 A G T D Z E H r →
    dist E D / dist D Z = dist E Z / dist Z H

def c24 : Prop :=
  ∀ (A G T D Z E H : Pt) (r : ℝ), P16 A G T D Z E H r →
    dist E Z / dist Z D = dist E H / dist H Z ∧ dist E Z / dist Z D = dist A T / dist T D

/-- `archimedes-on-touching-circles-p16c`, the independent statement. -/
def c25 : Prop :=
  ∀ (A G T D Z E H K : Pt) (r : ℝ), P16 A G T D Z E H r →
    K ∈ line[ℝ, D, Z] → ⟪K - T, A - T⟫ = 0 →
    dist H Z / dist Z D = dist Z K / dist K D

/-- `archimedes-on-touching-circles-p17`, the independent statement. -/
def c26 : Prop :=
  ∀ (A B G D E Z : Pt) (r : ℝ), 0 < r → dist B A = r → midpoint ℝ B G = A → Sbtw ℝ B G D →
    TangFrom D A r E → Z ∈ line[ℝ, B, G] → ⟪E - Z, G - B⟫ = 0 →
    dist B D / dist D G = dist B Z / dist Z G

/-- `archimedes-on-touching-circles-p18`, the independent statement. -/
def c27 : Prop :=
  ∀ (o A B G D E : Pt) (r : ℝ), 0 < r → dist A o = r → dist B o = r → dist G o = r → dist D o = r →
    A ≠ B → G ≠ A → G ≠ B → dist G B < dist A G →
    dist D A = dist D B → (line[ℝ, A, B]).SSameSide D G →
    E ∈ line[ℝ, A, G] → ⟪D - E, G - A⟫ = 0 →
    dist A E = dist E G + dist G B

/-! ## Stomachion (Suter). Square ABGD (vertices in order); the Arabic speaks of a parallelogram with equal
sides, the construction (perpendicular EZ) and the translation make it a square. -/

/-- The construction's points: square, E, Z, H, T, K, L, M, N, C, O, and the proof's F, Q. -/
def StomSetup (A B G D E Z H T K L M N C O F Q : Pt) : Prop :=
  A ≠ B ∧ dist B A = dist B G ∧ ⟪A - B, G - B⟫ = 0 ∧ D = A + G - B ∧
  E = midpoint ℝ B G ∧ Z = midpoint ℝ A D ∧ H = midpoint ℝ B E ∧
  T ∈ line[ℝ, B, Z] ∧ ⟪T - H, G - B⟫ = 0 ∧
  K ∈ line[ℝ, H, A] ∧ K ∈ line[ℝ, B, Z] ∧ L ∈ line[ℝ, A, G] ∧ L ∈ line[ℝ, B, Z] ∧
  M = midpoint ℝ A L ∧ N = midpoint ℝ G D ∧ C = midpoint ℝ Z G ∧
  O ∈ line[ℝ, B, C] ∧ O ∈ line[ℝ, G, D] ∧ F ∈ line[ℝ, A, G] ∧ F ∈ line[ℝ, Z, E] ∧
  Q ∈ line[ℝ, E, C] ∧ Q ∈ line[ℝ, A, G]

/-- The fourteen pieces. -/
def stomPieces (A B G D E Z H T K L M N C O F Q : Pt) : Fin 14 → Set Pt :=
  ![convexHull ℝ {A, B, M}, convexHull ℝ {B, M, L}, convexHull ℝ {A, L, Z}, convexHull ℝ {Z, L, F},
    convexHull ℝ {B, K, H}, convexHull ℝ {K, H, T}, convexHull ℝ {L, F, E, H, T},
    convexHull ℝ {G, N, C}, convexHull ℝ {N, O, C}, convexHull ℝ {D, O, C, Z},
    convexHull ℝ {E, G, Q}, convexHull ℝ {G, C, Q}, convexHull ℝ {E, F, Q}, convexHull ℝ {F, Q, C, Z}]

/-- The construction divides each half into seven parts, the square into fourteen. -/
def c28 : Prop :=
  ∀ A B G D E Z H T K L M N C O F Q : Pt, StomSetup A B G D E Z H T K L M N C O F Q →
    (∀ X ∈ ({E, Z, H, T, K, L, M, N, C, O} : Set Pt), Constructible {A, B, G, D} X) ∧
    (⋃ i, stomPieces A B G D E Z H T K L M N C O F Q i) = convexHull ℝ {A, B, G, D} ∧
    Pairwise (fun i j => Disjoint (interior (stomPieces A B G D E Z H T K L M N C O F Q i))
      (interior (stomPieces A B G D E Z H T K L M N C O F Q j)))

/-- Each piece is in a rational ratio to the square. -/
def c29 : Prop :=
  ∀ A B G D E Z H T K L M N C O F Q : Pt, StomSetup A B G D E Z H T K L M N C O F Q →
    ∀ i, ∃ q : ℚ, area (stomPieces A B G D E Z H T K L M N C O F Q i) =
      (q : ℝ) * area (convexHull ℝ {A, B, G, D})

/-- EC produced passes through D. -/
def c30 : Prop :=
  ∀ A B G D : Pt, A ≠ B → dist B A = dist B G → ⟪A - B, G - B⟫ = 0 → D = A + G - B →
    D ∈ line[ℝ, midpoint ℝ B G, midpoint ℝ (midpoint ℝ A D) G]

/-! ## Apollonius, Cutting off of a ratio, Book I -/

/-- A ratio given by constructible points. -/
def GivenRatio (S : Set Pt) (ρ : ℝ) : Prop :=
  ∃ P Q P' Q' : Pt, Constructible S P ∧ Constructible S Q ∧ Constructible S P' ∧ Constructible S Q' ∧
    P' ≠ Q' ∧ ρ = dist P Q / dist P' Q'

/-- General enunciation. -/
def c32 : Prop :=
  ∀ (E B Z Δ Θ : Pt) (S : Set Pt) (ρ : ℝ), E ≠ B → Z ≠ Δ → line[ℝ, E, B] ≠ line[ℝ, Z, Δ] →
    Θ ∉ line[ℝ, E, B] → Θ ∉ line[ℝ, Z, Δ] → {E, B, Z, Δ, Θ} ⊆ S → 0 < ρ → GivenRatio S ρ →
    ∃ K Λ : Pt, Constructible S K ∧ Constructible S Λ ∧ K ∈ line[ℝ, E, B] ∧ Λ ∈ line[ℝ, Z, Δ] ∧
      K ≠ Λ ∧ Θ ∈ line[ℝ, K, Λ] ∧ dist E K / dist Z Λ = ρ

/-- Parallel setting. -/
def ParSet (E B Z : Pt) : Prop := E ≠ B ∧ Z ∉ line[ℝ, E, B]

/-- Θ inside angle ΔZH (locus 1). -/
def Loc1 (E B Z Θ : Pt) : Prop := ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Θ = Z + a • (B - E) + b • (Z - E)

/-- Θ inside angles BEZ, EZΔ (locus 2). -/
def Loc2 (E B Z Θ : Pt) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b < 1 ∧ Θ = E + a • (B - E) + b • (Z - E)

/-- A line through Θ cutting EK from ray σ of AB and ZΛ from ray τ of ΓΔ. -/
def cutP (E B Z Θ : Pt) (σ τ : ℝ) (K Λ : Pt) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ K = E + (σ * s) • (B - E) ∧ Λ = Z + (τ * t) • (B - E) ∧ Θ ∈ line[ℝ, K, Λ]

/-- M: where EΘ meets ΓΔ. -/
def IsM (E B Z Θ M : Pt) : Prop := M ∈ line[ℝ, E, Θ] ∧ ∃ c : ℝ, M = Z + c • (B - E)

/-- Composition (with constructible points), uniqueness, and the order of the ratios. `ok` is the diorism,
`nearer` the relation "nearer Z cuts a smaller (`<`) / greater (`>`) ratio". -/
def CaseP (Loc : Pt → Pt → Pt → Pt → Prop) (σ τ : ℝ) (ok : ℝ → ℝ → Prop) (nearer : ℝ → ℝ → Prop) : Prop :=
  ∀ (E B Z Θ : Pt) (S : Set Pt) (ρ : ℝ), ParSet E B Z → Loc E B Z Θ → {E, B, Z, Θ} ⊆ S →
    0 < ρ → GivenRatio S ρ →
    (∀ M, IsM E B Z Θ M → ok ρ (dist E Θ / dist Θ M) →
      ∃ K Λ, cutP E B Z Θ σ τ K Λ ∧ dist E K / dist Z Λ = ρ ∧ Constructible S K ∧ Constructible S Λ) ∧
    (∀ K Λ K' Λ', cutP E B Z Θ σ τ K Λ → dist E K / dist Z Λ = ρ →
      cutP E B Z Θ σ τ K' Λ' → dist E K' / dist Z Λ' = ρ → K = K' ∧ Λ = Λ') ∧
    (∀ K Λ K' Λ', cutP E B Z Θ σ τ K Λ → cutP E B Z Θ σ τ K' Λ' → dist Z Λ < dist Z Λ' →
      nearer (dist E K / dist Z Λ) (dist E K' / dist Z Λ'))

/-- Diorism of a parallel case: every cut ratio stands in `rel` to EΘ : ΘM. -/
def DiorP (Loc : Pt → Pt → Pt → Pt → Prop) (σ τ : ℝ) (rel : ℝ → ℝ → Prop) : Prop :=
  ∀ E B Z Θ M K Λ : Pt, ParSet E B Z → Loc E B Z Θ → IsM E B Z Θ M →
    cutP E B Z Θ σ τ K Λ → rel (dist E K / dist Z Λ) (dist E Θ / dist Θ M)

/-- Solvability of a parallel case for the ratio ρ. -/
def solP (E B Z Θ : Pt) (σ τ ρ : ℝ) : Prop := ∃ K Λ, cutP E B Z Θ σ τ K Λ ∧ dist E K / dist Z Λ = ρ

def c33 : Prop := CaseP Loc1 1 1 (· < ·) (· < ·)
def c34 : Prop := DiorP Loc1 1 1 (· < ·)
def c35 : Prop := CaseP Loc1 (-1) 1 (fun _ _ => True) (· > ·)
def c36 : Prop := CaseP Loc1 (-1) (-1) (· > ·) (· > ·)
def c37 : Prop := DiorP Loc1 (-1) (-1) (· > ·)

def c38 : Prop :=
  ∀ (E B Z Θ M : Pt) (ρ : ℝ), ParSet E B Z → Loc1 E B Z Θ → IsM E B Z Θ M → 0 < ρ →
    let k := dist E Θ / dist Θ M
    (ρ < k → solP E B Z Θ 1 1 ρ ∧ solP E B Z Θ (-1) 1 ρ ∧ ¬ solP E B Z Θ (-1) (-1) ρ) ∧
    (ρ = k → solP E B Z Θ (-1) 1 ρ ∧ ¬ solP E B Z Θ 1 1 ρ ∧ ¬ solP E B Z Θ (-1) (-1) ρ) ∧
    (k < ρ → solP E B Z Θ (-1) 1 ρ ∧ solP E B Z Θ (-1) (-1) ρ ∧ ¬ solP E B Z Θ 1 1 ρ)

def c39 : Prop := CaseP Loc2 1 1 (fun _ _ => True) (· > ·)
/-- The source says lines nearer Z cut greater ratios here too. -/
def c40 : Prop := CaseP Loc2 (-1) 1 (· < ·) (· > ·)
def c41 : Prop := DiorP Loc2 (-1) 1 (· < ·)
def c42 : Prop := CaseP Loc2 1 (-1) (· > ·) (· > ·)
def c43 : Prop := DiorP Loc2 1 (-1) (· > ·)

def c44 : Prop :=
  ∀ (E B Z Θ M : Pt) (ρ : ℝ), ParSet E B Z → Loc2 E B Z Θ → IsM E B Z Θ M → 0 < ρ →
    let k := dist E Θ / dist Θ M
    (ρ = k → solP E B Z Θ 1 1 ρ ∧ ¬ solP E B Z Θ (-1) 1 ρ ∧ ¬ solP E B Z Θ 1 (-1) ρ) ∧
    (ρ < k → solP E B Z Θ 1 1 ρ ∧ solP E B Z Θ (-1) 1 ρ ∧ ¬ solP E B Z Θ 1 (-1) ρ) ∧
    (k < ρ → solP E B Z Θ 1 1 ρ ∧ solP E B Z Θ 1 (-1) ρ ∧ ¬ solP E B Z Θ (-1) 1 ρ)

/-- Locus 3: lines AB, ΓΔ meeting at E, Z inside angle BEΔ. -/
def MeetSet (E B Δ Z : Pt) : Prop :=
  E ≠ B ∧ E ≠ Δ ∧ Δ ∉ line[ℝ, E, B] ∧ ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ Z = E + p • (B - E) + q • (Δ - E)

/-- A line through Z meeting ray σ of AB at P and ray τ of ΓΔ at Q; the ratio is EQ : EP. -/
def cut3 (E B Δ Z : Pt) (σ τ : ℝ) (P Q : Pt) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ P = E + (σ * s) • (B - E) ∧ Q = E + (τ * t) • (Δ - E) ∧ Z ∈ line[ℝ, P, Q]

/-- K: ZK parallel to ΓΔ, K on AB. -/
def IsK (E B Δ Z K : Pt) : Prop := K ∈ line[ℝ, E, B] ∧ ∃ c : ℝ, Z = K + c • (Δ - E)

def Case3 (σ τ : ℝ) (ok : ℝ → ℝ → Prop) (nearer : ℝ → ℝ → Prop) : Prop :=
  ∀ (E B Δ Z : Pt) (S : Set Pt) (ρ : ℝ), MeetSet E B Δ Z → {E, B, Δ, Z} ⊆ S → 0 < ρ → GivenRatio S ρ →
    (∀ K, IsK E B Δ Z K → ok ρ (dist Z K / dist K E) →
      ∃ P Q, cut3 E B Δ Z σ τ P Q ∧ dist E Q / dist E P = ρ ∧ Constructible S P ∧ Constructible S Q) ∧
    (∀ P Q P' Q', cut3 E B Δ Z σ τ P Q → dist E Q / dist E P = ρ →
      cut3 E B Δ Z σ τ P' Q' → dist E Q' / dist E P' = ρ → P = P' ∧ Q = Q') ∧
    (∀ P Q P' Q', cut3 E B Δ Z σ τ P Q → cut3 E B Δ Z σ τ P' Q' → dist E Q < dist E Q' →
      nearer (dist E Q / dist E P) (dist E Q' / dist E P'))

def Dior3 (σ τ : ℝ) (rel : ℝ → ℝ → Prop) : Prop :=
  ∀ E B Δ Z K P Q : Pt, MeetSet E B Δ Z → IsK E B Δ Z K → cut3 E B Δ Z σ τ P Q →
    rel (dist E Q / dist E P) (dist Z K / dist K E)

def sol3 (E B Δ Z : Pt) (σ τ ρ : ℝ) : Prop := ∃ P Q, cut3 E B Δ Z σ τ P Q ∧ dist E Q / dist E P = ρ

def c45 : Prop := Case3 (-1) 1 (· < ·) (· > ·)
def c46 : Prop := Dior3 (-1) 1 (· < ·)
def c47 : Prop := Case3 1 (-1) (· > ·) (· < ·)
def c48 : Prop := Dior3 1 (-1) (· > ·)
def c49 : Prop := Case3 1 1 (fun _ _ => True) (· < ·)

def c50 : Prop :=
  ∀ (E B Δ Z K : Pt) (ρ : ℝ), MeetSet E B Δ Z → IsK E B Δ Z K → 0 < ρ →
    let k := dist Z K / dist K E
    (ρ < k → sol3 E B Δ Z (-1) 1 ρ ∧ sol3 E B Δ Z 1 1 ρ ∧ ¬ sol3 E B Δ Z 1 (-1) ρ) ∧
    (k < ρ → sol3 E B Δ Z 1 (-1) ρ ∧ sol3 E B Δ Z 1 1 ρ ∧ ¬ sol3 E B Δ Z (-1) 1 ρ) ∧
    (ρ = k → sol3 E B Δ Z 1 1 ρ ∧ ¬ sol3 E B Δ Z (-1) 1 ρ ∧ ¬ sol3 E B Δ Z 1 (-1) ρ)

end OldestOpen.Listed.r4u01.Blind
