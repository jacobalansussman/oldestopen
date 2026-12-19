import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u51, blind statements

Conventions (beyond the shared rules):
- Plane geometry in `Pt`; space in `E3`. Perpendicularity is a zero inner product.
- Arcs of a circle are measured by central or inscribed angles where the source compares arcs (c06, c07),
  and by one-dimensional Hausdorff measure where it gives an arc's or circumference's length.
- Surface area in space is `π / 4 · μH[2]` (Mathlib's Hausdorff measure carries no normalising constant;
  with this factor it is the usual area).
- Syllables (Nāṭyaśāstra): `true` heavy (guru), `false` light (laghu); a metre of `n` syllables is a
  `List Bool` of length `n`, first syllable first.
- c20-c25 (Umāsvāti): a circle segment no greater than a semicircle (the fields of the text); the arrow is
  the distance from the chord's midpoint to the arc's midpoint (R8 reading for c23, whose rule gives the
  lesser arrow).
- c26: Heiberg's letters are read as Δ (tangent meets the axis) where the OCR shows `A`; the conclusion is
  `ΔB = BE` (the next section quotes it so).
- c30/c31: the incoming light comes from the concave side (from the centre's side), and "reflected at
  equal angles" is mirror reflection in the normal `HD`.
- c48: only the area clause; the perimeter clause ("three times the diameter of the circle and a
  fourteenth") is too obscure to have one meaning.
- c49: `κατατείνουσα` is read, as in ch. 55 of the same text, as the (equal) side, not the height.
-/

namespace OldestOpen.Listed.r3u51.Blind

open EuclideanGeometry OldestOpen.Euclid Real MeasureTheory
open scoped RealInnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Three points not on a line. -/
def Tri (a b c : Pt) : Prop := AffineIndependent ℝ ![a, b, c]

/-- `archimedes-book-of-lemmas-p05-lem`, the independent statement. -/
def c01 : Prop :=
  ∀ Q R U X I : Pt, Tri Q R U →
    ⟪Q - X, U - R⟫ = 0 → ⟪U - X, R - Q⟫ = 0 → X ≠ R →
    I ∈ line[ℝ, R, X] → ⟪U - I, X - R⟫ = 0 →
    Collinear ℝ {U, I, Q}

/-- A circle (centre `c`, radius `ρ`) touching the semicircle on `RU` from inside and the semicircles on
`RK`, `KU` from outside. -/
def ArbelosCircle (R K U c : Pt) (ρ : ℝ) : Prop :=
  0 < ρ ∧ dist c (midpoint ℝ R U) = dist R U / 2 - ρ ∧
    dist c (midpoint ℝ R K) = dist R K / 2 + ρ ∧ dist c (midpoint ℝ K U) = dist K U / 2 + ρ

/-- `archimedes-book-of-lemmas-p06`, the independent statement. -/
def c02 : Prop :=
  ∀ R K U : Pt, Sbtw ℝ R K U → dist R K = 3 / 2 * dist K U →
    (∃ c ρ, ArbelosCircle R K U c ρ) ∧
      ∀ c ρ, ArbelosCircle R K U c ρ → dist R U / (2 * ρ) = 19 / 6

/-- `archimedes-book-of-lemmas-p06-gen`, the independent statement. -/
def c03 : Prop :=
  ∀ k : ℝ, 0 < k → ∀ R K U : Pt, Sbtw ℝ R K U → dist R K = k * dist K U →
    (∃ c ρ, ArbelosCircle R K U c ρ) ∧
      ∀ c ρ, ArbelosCircle R K U c ρ → dist R U / (2 * ρ) = (k ^ 2 + k + 1) / k

/-- `archimedes-book-of-lemmas-p06-lem`, the independent statement. -/
def c04 : Prop :=
  ∀ R Q K W N : Pt, Tri R Q K → ⟪W - R, K - Q⟫ = 0 → ⟪W - K, Q - R⟫ = 0 → W ≠ Q →
    N ∈ line[ℝ, R, K] → N ∈ line[ℝ, Q, W] → ⟪N - Q, K - R⟫ = 0

/-- A square `ABCD` (vertices in order). -/
def IsSquare (A B C D : Pt) : Prop :=
  A ≠ B ∧ dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A ∧
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

/-- A circle touching the segment `XY`. -/
def TouchesSeg (O : Pt) (r : ℝ) (X Y : Pt) : Prop := ∃ p ∈ segment ℝ X Y, dist p O = r

/-- `archimedes-book-of-lemmas-p07`, the independent statement. -/
def c05 : Prop :=
  ∀ A B C D : Pt, IsSquare A B C D → ∀ (O₁ O₂ : Pt) (r₁ r₂ : ℝ),
    dist A O₁ = r₁ → dist B O₁ = r₁ → dist C O₁ = r₁ → dist D O₁ = r₁ →
    0 < r₂ → Metric.ball O₂ r₂ ⊆ convexHull ℝ {A, B, C, D} →
    TouchesSeg O₂ r₂ A B → TouchesSeg O₂ r₂ B C → TouchesSeg O₂ r₂ C D → TouchesSeg O₂ r₂ D A →
    area (Metric.ball O₁ r₁) = 2 * area (Metric.ball O₂ r₂)

/-- `archimedes-book-of-lemmas-p08`, the independent statement. -/
def c06 : Prop :=
  ∀ (Q R U K A I : Pt) (ρ : ℝ), 0 < ρ → dist R Q = ρ → dist U Q = ρ → R ≠ U → Q ∉ line[ℝ, R, U] →
    Sbtw ℝ R U K → dist U K = ρ → dist A Q = ρ → Sbtw ℝ K Q A → I ∈ segment ℝ K Q → dist I Q = ρ →
    ∠ R Q A = 3 * ∠ I Q U

/-- `archimedes-book-of-lemmas-p09`, the independent statement. -/
def c07 : Prop :=
  ∀ (O R U Q K X : Pt) (r : ℝ), dist R O = r → dist U O = r → dist Q O = r → dist K O = r →
    Sbtw ℝ R X U → Sbtw ℝ Q X K → ∠ R X Q = π / 2 → X ≠ O →
    ∠ R U K + ∠ Q R U = ∠ R U Q + ∠ K R U

/-- `archimedes-book-of-lemmas-p10`, the independent statement. -/
def c08 : Prop :=
  ∀ (O R Q U K V A X H : Pt) (r : ℝ), 0 < r → dist R O = r → dist Q O = r → R ≠ Q →
    U ≠ R → U ≠ Q → ⟪U - R, R - O⟫ = 0 → ⟪U - Q, Q - O⟫ = 0 →
    dist K O = r → dist V O = r → K ≠ V → V ∈ line[ℝ, U, K] →
    dist A O = r → A ≠ Q → A ≠ R → (∃ t : ℝ, A - Q = t • (K - U)) →
    X ∈ line[ℝ, A, R] → X ∈ line[ℝ, U, K] → H ∈ line[ℝ, A, Q] → ⟪X - H, A - Q⟫ = 0 →
    dist A H = dist H Q

/-- `archimedes-book-of-lemmas-p11`, the independent statement. -/
def c09 : Prop :=
  ∀ (O R U K Q X : Pt) (r : ℝ), dist R O = r → dist U O = r → dist K O = r → dist Q O = r →
    Sbtw ℝ R X U → Sbtw ℝ K X Q → ∠ R X K = π / 2 → X ≠ O →
    dist R X ^ 2 + dist X U ^ 2 + dist K X ^ 2 + dist X Q ^ 2 = (2 * r) ^ 2

/-- `archimedes-book-of-lemmas-p12`, the independent statement. -/
def c10 : Prop :=
  ∀ R K Q A U B : Pt, R ≠ K →
    dist Q (midpoint ℝ R K) = dist R K / 2 → dist A (midpoint ℝ R K) = dist R K / 2 → Q ≠ A →
    (line[ℝ, R, K]).SSameSide Q A →
    ⟪U - Q, Q - midpoint ℝ R K⟫ = 0 → ⟪U - A, A - midpoint ℝ R K⟫ = 0 →
    B ∈ line[ℝ, Q, K] → B ∈ line[ℝ, A, R] →
    ⟪U - B, K - R⟫ = 0

/-- `archimedes-book-of-lemmas-p12-lem`, the independent statement. -/
def c11 : Prop :=
  ∀ U Q A B : Pt, Tri U Q A → dist U Q = dist U A →
    (line[ℝ, U, Q]).SSameSide B A → (line[ℝ, U, A]).SSameSide B Q →
    ∠ Q B A = ∠ U Q B + ∠ U A B → dist Q U = dist B U

/-- `archimedes-book-of-lemmas-p13`, the independent statement. -/
def c12 : Prop :=
  ∀ R U K Q A X : Pt, R ≠ U →
    dist K (midpoint ℝ R U) = dist R U / 2 → dist Q (midpoint ℝ R U) = dist R U / 2 → K ≠ Q →
    midpoint ℝ R U ∉ line[ℝ, K, Q] →
    A ∈ line[ℝ, K, Q] → ⟪R - A, Q - K⟫ = 0 → X ∈ line[ℝ, K, Q] → ⟪U - X, Q - K⟫ = 0 →
    dist K A = dist X Q

/-- Closed-radius half disc on diameter `PQ`, on the side of `ℓ` where `Z` is (`same`) or the other side. -/
def halfDisc (ℓ : AffineSubspace ℝ Pt) (Z P Q : Pt) (same : Bool) : Set Pt :=
  {p | dist p (midpoint ℝ P Q) ≤ dist P Q / 2 ∧ (if same then ℓ.SSameSide p Z else ℓ.SOppSide p Z)}

/-- `archimedes-book-of-lemmas-p14`, the independent statement. -/
def c13 : Prop :=
  ∀ R K Q U Z X H : Pt, Sbtw ℝ R K Q → Sbtw ℝ K Q U → dist R K = dist Q U → Z ∉ line[ℝ, R, U] →
    dist X (midpoint ℝ R U) = dist R U / 2 → ⟪X - midpoint ℝ R U, U - R⟫ = 0 →
    (line[ℝ, R, U]).SSameSide X Z →
    dist H (midpoint ℝ R U) = dist K Q / 2 → ⟪H - midpoint ℝ R U, U - R⟫ = 0 →
    (line[ℝ, R, U]).SOppSide H Z →
    area ((halfDisc line[ℝ, R, U] Z R U true \
        (halfDisc line[ℝ, R, U] Z R K true ∪ halfDisc line[ℝ, R, U] Z Q U true)) ∪
        halfDisc line[ℝ, R, U] Z K Q false) =
      area (Metric.ball (midpoint ℝ X H) (dist X H / 2))

/-- `archimedes-book-of-lemmas-p15`, the independent statement. -/
def c14 : Prop :=
  ∀ R U K Q A X H : Pt, R ≠ U →
    dist K (midpoint ℝ R U) = dist R U / 2 → ∠ R (midpoint ℝ R U) K = 2 * π / 5 →
    dist Q (midpoint ℝ R U) = dist R U / 2 → dist Q R = dist Q K → (line[ℝ, R, U]).SSameSide Q K →
    A ∈ line[ℝ, R, U] → A ∈ line[ℝ, K, Q] → X ∈ line[ℝ, Q, U] → X ∈ line[ℝ, K, R] →
    H ∈ line[ℝ, R, U] → ⟪X - H, U - R⟫ = 0 →
    dist A H = dist R U / 2

/-! Nāṭyaśāstra 14 -/

def bha : Fin 3 → Bool := ![true, false, false]
def ma : Fin 3 → Bool := ![true, true, true]
def ja : Fin 3 → Bool := ![false, true, false]
def sa : Fin 3 → Bool := ![false, false, true]
def ra : Fin 3 → Bool := ![true, false, true]
def ta : Fin 3 → Bool := ![true, true, false]
def ya : Fin 3 → Bool := ![false, true, true]
def na : Fin 3 → Bool := ![false, false, false]

/-- `natyasastra-prosody-metre-counts-14-84-88`, the independent statement. -/
def c15 : Prop :=
  [bha, ma, ja, sa, ra, ta, ya, na].Nodup ∧ ∀ w : Fin 3 → Bool, w ∈ [bha, ma, ja, sa, ra, ta, ya, na]

/-- One prastāra step: light under the first heavy, the syllables after it copied, those before it heavy. -/
def step : List Bool → List Bool
  | [] => []
  | true :: w => false :: w
  | false :: w => true :: step w

/-- Row `k` (from 0) of the prastāra of `n`-syllable metres, which starts all heavy. -/
def row (n k : ℕ) : List Bool := step^[k] (List.replicate n true)

/-- `natyasastra-prosody-metre-counts-prastara`, the independent statement. -/
def c16 : Prop :=
  ∀ n : ℕ, ((List.range (2 ^ n)).map (row n)).Nodup ∧
    (∀ w : List Bool, w.length = n → ∃ k < 2 ^ n, row n k = w) ∧
    row n (2 ^ n - 1) = List.replicate n false

/-- `natyasastra-prosody-metre-counts-14-122`, the independent statement. -/
def c17 : Prop :=
  ∀ n : ℕ, row n 0 = List.replicate n true ∧ row n (2 ^ n - 1) = List.replicate n false ∧
    ∀ k, 0 < k → k < 2 ^ n - 1 → true ∈ row n k ∧ false ∈ row n k

/-- `natyasastra-prosody-metre-counts-ardhasama`, the independent statement. -/
def c18 : Prop :=
  ∀ n : ℕ, Fintype.card {p : (Fin n → Bool) × (Fin n → Bool) // p.1 ≠ p.2} =
    Fintype.card (Fin n → Bool) ^ 2 - Fintype.card (Fin n → Bool)

/-- The naṣṭa rule: halve the serial number; even gives light, odd gives heavy after adding one. -/
def nasta : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, k => if k % 2 = 0 then false :: nasta n (k / 2) else true :: nasta n ((k + 1) / 2)

/-- `natyasastra-prosody-metre-counts-nasta`, the independent statement. -/
def c19 : Prop := ∀ n k : ℕ, 1 ≤ k → k ≤ 2 ^ n → nasta n k = row n (k - 1)

/-! Umāsvāti -/

/-- Circumference (length) of the circle of centre `c`, radius `r`. -/
noncomputable def circum (c : Pt) (r : ℝ) : ℝ := (μH[1] (Metric.sphere c r)).toReal

/-- c20: circumference = √(10 d²). -/
def c20 : Prop := ∀ (c : Pt) (r : ℝ), 0 < r → circum c r = √(10 * (2 * r) ^ 2)

/-- c21: circumference × d/4 = area. -/
def c21 : Prop := ∀ (c : Pt) (r : ℝ), 0 < r → area (Metric.ball c r) = circum c r * (2 * r / 4)

/-- Segment of the circle (`O`, `r`) on chord `PQ`, not greater than a semicircle; `T` the midpoint of its
arc, so the arrow is `dist (midpoint P Q) T`. -/
def Seg (O P Q T : Pt) (r : ℝ) : Prop :=
  0 < r ∧ dist P O = r ∧ dist Q O = r ∧ P ≠ Q ∧ dist T O = r ∧
    ⟪T - midpoint ℝ P Q, Q - P⟫ = 0 ∧ dist (midpoint ℝ P Q) T ≤ r

/-- The arc of that segment. -/
def segArc (O P Q T : Pt) (r : ℝ) : Set Pt :=
  {p | dist p O = r ∧ ¬ (line[ℝ, P, Q]).SOppSide p T}

/-- c22: chord = √(4 (d - h) h). -/
def c22 : Prop :=
  ∀ (O P Q T : Pt) (r : ℝ), Seg O P Q T r →
    dist P Q = √(4 * ((2 * r - dist (midpoint ℝ P Q) T) * dist (midpoint ℝ P Q) T))

/-- c23: arrow = (d - √(d² - c²)) / 2. -/
def c23 : Prop :=
  ∀ (O P Q T : Pt) (r : ℝ), Seg O P Q T r →
    dist (midpoint ℝ P Q) T = (2 * r - √((2 * r) ^ 2 - dist P Q ^ 2)) / 2

/-- c24: arc = √(6 h² + c²). -/
def c24 : Prop :=
  ∀ (O P Q T : Pt) (r : ℝ), Seg O P Q T r →
    (μH[1] (segArc O P Q T r)).toReal = √(6 * dist (midpoint ℝ P Q) T ^ 2 + dist P Q ^ 2)

/-- c25: diameter = (h² + c²/4) / h. -/
def c25 : Prop :=
  ∀ (O P Q T : Pt) (r : ℝ), Seg O P Q T r →
    2 * r = (dist (midpoint ℝ P Q) T ^ 2 + dist P Q ^ 2 / 4) / dist (midpoint ℝ P Q) T

/-! Fragmentum Bobiense -/

/-- Apollonius' parabola (section of a right-angled cone, Conics I.11): vertex `A`, axis the ray from `A`
through `B`, parameter `p`: the points whose ordinate `EH` satisfies `EH² = p · AH`. -/
def Parabola (A B : Pt) (p : ℝ) : Set Pt :=
  {E | ∃ t : ℝ, 0 ≤ t ∧ ⟪E - (A + t • (B - A)), B - A⟫ = 0 ∧
    dist E (A + t • (B - A)) ^ 2 = p * dist A (A + t • (B - A))}

/-- The line `ED` touches the parabola at `E`: it meets it only at `E` and is not parallel to the axis. -/
def Touches (A B : Pt) (p : ℝ) (E D : Pt) : Prop :=
  E ∈ Parabola A B p ∧ D ≠ E ∧ (∀ X ∈ line[ℝ, E, D], X ∈ Parabola A B p → X = E) ∧
    ¬ ∃ s : ℝ, D - E = s • (B - A)

/-- c26: `AB` a quarter of the parameter; the tangent at `E` meets the axis at `Δ` and the vertex tangent at
`Z`; `H` the foot of `E`: `4·BA·AΔ = HE²`, the angle at `Z` is right, `ΔZ = ZE`, and `ΔB = BE`. -/
def c26 : Prop :=
  ∀ (A B : Pt) (p : ℝ), A ≠ B → 0 < p → dist A B = p / 4 →
    ∀ E H Δ Z : Pt, E ∈ Parabola A B p → E ≠ A →
      H ∈ line[ℝ, A, B] → ⟪E - H, B - A⟫ = 0 →
      Δ ∈ line[ℝ, A, B] → Touches A B p E Δ →
      Z ∈ line[ℝ, E, Δ] → ⟪Z - A, B - A⟫ = 0 →
      4 * dist B A * dist A Δ = dist H E ^ 2 ∧ ∠ B Z E = π / 2 ∧ dist Δ Z = dist Z E ∧
        dist Δ B = dist B E

/-- c27: a line `ZE` parallel to the axis is reflected at the parabola at equal angles to `B`. -/
def c27 : Prop :=
  ∀ (A B : Pt) (p : ℝ), A ≠ B → 0 < p → dist A B = p / 4 →
    ∀ E Δ Z G : Pt, E ∈ Parabola A B p → E ≠ A → Δ ∈ line[ℝ, A, B] → Touches A B p E Δ →
      (∃ t : ℝ, 0 < t ∧ Z = E + t • (B - A)) → Sbtw ℝ Δ E G →
      ∠ B E Δ = ∠ Z E G

/-- Mirror reflection at `H` of the ray coming from `Z`, in the normal through `D`. -/
noncomputable def reflDir {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Z H D : V) : V :=
  (2 * ⟪Z - H, D - H⟫ / ⟪D - H, D - H⟫) • (D - H) - (Z - H)

/-- c30: arc `ABΓ` with chord `AΓ` the side of the inscribed square, centre `D`, `E` the midpoint of `AΓ`,
`Θ` the midpoint of `BD`: a line `ZH` parallel to `BD` is reflected to a point strictly between `E`, `Θ`. -/
def c30 : Prop :=
  ∀ (D A Γ B H Z : Pt) (r : ℝ), 0 < r → dist A D = r → dist Γ D = r → ∠ A D Γ = π / 2 →
    dist B D = r → dist B A = dist B Γ → (line[ℝ, A, Γ]).SOppSide B D →
    dist H D = r → (line[ℝ, A, Γ]).SSameSide H B → H ≠ B →
    (∃ t : ℝ, 0 < t ∧ Z = H + t • (D - B)) →
    ∃ K : Pt, Sbtw ℝ (midpoint ℝ A Γ) K (midpoint ℝ B D) ∧
      ∃ s : ℝ, 0 < s ∧ K - H = s • reflDir Z H D

/-- c31: likewise over the whole arc (c30), and the spherical mirror got by revolving the segment about
`BD` sends every ray parallel to `BD` to a point of `BD` strictly between `E` and `Θ`. -/
def c31 : Prop :=
  c30 ∧
    ∀ (D B H Z : E3) (r : ℝ), 0 < r → dist B D = r → dist H D = r → H ≠ B → ∠ B D H < π / 4 →
      (∃ t : ℝ, 0 < t ∧ Z = H + t • (D - B)) →
      ∃ K : E3, Sbtw ℝ (D + (√2 / 2) • (B - D)) K (midpoint ℝ B D) ∧
        ∃ s : ℝ, 0 < s ∧ K - H = s • reflDir Z H D

/-! Problemata -/

/-- c33: equal arcs `AB = BC` of a circle about `D` give equal angles at `D`; the rays produced through
`D` cut a line in `P₁, P₂, P₃` going away from the foot `F` of `D`: the farther segment is greater. -/
def c33 : Prop :=
  ∀ (D A B C L₁ L₂ F P₁ P₂ P₃ : Pt) (r : ℝ), 0 < r → dist A D = r → dist B D = r → dist C D = r →
    dist A B = dist B C → L₁ ≠ L₂ → D ∉ line[ℝ, L₁, L₂] →
    F ∈ line[ℝ, L₁, L₂] → ⟪D - F, L₂ - L₁⟫ = 0 →
    P₁ ∈ line[ℝ, L₁, L₂] → P₂ ∈ line[ℝ, L₁, L₂] → P₃ ∈ line[ℝ, L₁, L₂] →
    Sbtw ℝ A D P₁ → Sbtw ℝ B D P₂ → Sbtw ℝ C D P₃ → Wbtw ℝ F P₁ P₂ → Sbtw ℝ P₁ P₂ P₃ →
    ∠ A D B = ∠ B D C ∧ dist P₁ P₂ < dist P₂ P₃

/-- c35: infinitely many great circles (planes through the centre) pass through the same points. -/
def c35 : Prop :=
  ∀ O P : E3, O ≠ P →
    {S : AffineSubspace ℝ E3 | O ∈ S ∧ P ∈ S ∧ Module.finrank ℝ S.direction = 2}.Infinite

/-- c36: gnomon `AB` on the ground (the line through `B` perpendicular to `AB`): the ray from a higher
sun falls inside (shorter shadow); a ray from `A` parallel to the ground never meets it. -/
def c36 : Prop :=
  ∀ A B : Pt, A ≠ B →
    (∀ E F : Pt, ⟪E - B, A - B⟫ = 0 → ⟪F - B, A - B⟫ = 0 → ∠ B A E < ∠ B A F →
      dist B E < dist B F) ∧
    (∀ v : Pt, v ≠ 0 → ⟪v, A - B⟫ = 0 → ∀ t : ℝ, 0 < t → ⟪(A + t • v) - B, A - B⟫ ≠ 0)

/-- c39: the roll `x² + y² = r²` cut by the plane `αx + βy + γz = k` (meeting each generator once) unrolls
(`(θ, z) ↦ (rθ, z)`) to a straight line iff the cut is parallel to the base. -/
def c39 : Prop :=
  ∀ r α β γ k : ℝ, 0 < r → γ ≠ 0 →
    (Collinear ℝ ((fun θ : ℝ => ((r * θ, (k - α * r * cos θ - β * r * sin θ) / γ) : ℝ × ℝ)) ''
        Set.Icc 0 (2 * π)) ↔ (α = 0 ∧ β = 0))

/-- c42: seven terms have a middle one, eight have none. -/
def c42 : Prop := (∃ i : Fin 7, (i : ℕ) = 6 - i) ∧ ¬ ∃ i : Fin 8, (i : ℕ) = 7 - i

/-- `c` is a multiple of `a`. -/
def Multiple (a c : ℕ) : Prop := ∃ m, 2 ≤ m ∧ c = m * a

/-- `c : a` is superparticular, `(n + 1) : n`. -/
def Superparticular (a c : ℕ) : Prop := ∃ n, 1 ≤ n ∧ n * c = (n + 1) * a

/-- c43: two successive 3:2 or two 4:3 give extremes neither multiple nor superparticular; two 2:1 give 4:1. -/
def c43 : Prop :=
  (∀ a b c : ℕ, 0 < a → 2 * b = 3 * a → 2 * c = 3 * b → ¬ Multiple a c ∧ ¬ Superparticular a c) ∧
    (∀ a b c : ℕ, 0 < a → 3 * b = 4 * a → 3 * c = 4 * b → ¬ Multiple a c ∧ ¬ Superparticular a c) ∧
    (∀ a b c : ℕ, 0 < a → b = 2 * a → c = 2 * b → c = 4 * a)

/-- c44: as c42. -/
def c44 : Prop := (∃ i : Fin 7, (i : ℕ) = 6 - i) ∧ ¬ ∃ i : Fin 8, (i : ℕ) = 7 - i

/-! Hero, De mensuris -/

/-- Surface area in space (normalised two-dimensional Hausdorff measure). -/
noncomputable def surfaceArea (s : Set E3) : ℝ := π / 4 * (μH[2] s).toReal

/-- c45: the surface of a sphere is four great circles. -/
def c45 : Prop :=
  ∀ (c : E3) (c' : Pt) (r : ℝ), 0 < r → surfaceArea (Metric.sphere c r) = 4 * area (Metric.ball c' r)

/-- c46: diameter × circumference = surface of the sphere. -/
def c46 : Prop :=
  ∀ (c : E3) (c' : Pt) (r : ℝ), 0 < r → surfaceArea (Metric.sphere c r) = 2 * r * circum c' r

/-- Regular octagon with side `a`, vertices in order. -/
def IsRegOctagon (V : Fin 8 → Pt) (a : ℝ) : Prop :=
  ∀ i : Fin 8, dist (V i) (V (i + 1)) = a ∧ ∠ (V (i - 1)) (V i) (V (i + 1)) = 3 * π / 4

/-- c47: half the diagonal laid off from each corner along the sides gives the regular octagon. -/
def c47 : Prop :=
  ∀ A B C D : Pt, IsSquare A B C D →
    let P : Pt → Pt → Pt := fun X Y => X + (dist A C / 2 / dist A B) • (Y - X)
    let V : Fin 8 → Pt := ![P B A, P A B, P C B, P B C, P D C, P C D, P A D, P D A]
    (∀ i, Constructible {A, B, C, D} (V i)) ∧ IsRegOctagon V (dist (V 0) (V 1))

/-- c48: the regular octagon of side 24 has area 24² · 29 / 6. -/
def c48 : Prop :=
  ∀ V : Fin 8 → Pt, IsRegOctagon V 24 → area (convexHull ℝ (Set.range V)) = 24 ^ 2 * 29 / 6

/-- c49: isosceles triangle: half the base times the side is the area. -/
def c49 : Prop :=
  ∀ A B C : Pt, Tri A B C → dist A B = dist A C →
    area (convexHull ℝ {A, B, C}) = dist B C / 2 * dist A B

/-- c50: sides 365, 310, base 200: half the sum of the sides times half the base is the area. -/
def c50 : Prop :=
  ∀ A B C : Pt, dist A B = 365 → dist A C = 310 → dist B C = 200 →
    area (convexHull ℝ {A, B, C}) = (365 + 310) / 2 * (200 / 2)

end OldestOpen.Listed.r3u51.Blind
