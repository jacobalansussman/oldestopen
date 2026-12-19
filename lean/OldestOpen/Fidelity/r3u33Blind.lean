import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u33, blind statements

Conventions not fixed by the rules:
* `Pt` is the plane of `OldestOpen.Euclid.Basic`; `E3` is Euclidean space, with coordinate `2` vertical
  (`up` is the upward unit vector) for the surveying chapters of Hero's *Dioptra*.
* Where a *Dioptra* problem takes place in one vertical plane (ch. 12, 14), that plane is `Pt` with
  coordinate `0` horizontal (increasing away from the observer) and coordinate `1` the height.
* Reflection "at equal angles" on a mirror line `ℓ` at `A` (`EqAngles ℓ G A D`): the ray to `G` makes with
  one side of `ℓ` the angle the ray to `D` makes with the other side. A curved mirror reflects as its tangent
  (`tangentAt O A`, the line through `A` perpendicular to the radius `OA`).
* A cylinder (Euclid XI def. 21) is a right circular cylinder; similar cylinders (XI def. 24) have axes
  proportional to the diameters of their bases.
* A "line" with given ends (Catoptrica 3.6, Dioptra ch. 6) is a continuous curve; its length is its variation.
-/

namespace OldestOpen.Listed.r3u33.Blind

open EuclideanGeometry OldestOpen.Euclid Real MeasureTheory RealInnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The upward unit vector. -/
noncomputable def up : E3 := EuclideanSpace.single 2 1

/-- The point vertically below/above `X` at height `h`. -/
noncomputable def foot (X : E3) (h : ℝ) : E3 := X + (h - X 2) • up

/-- Right circular cylinder: base centre `c`, unit axis `u`, radius `r`, height `h`. -/
def cylinder (c u : E3) (r h : ℝ) : Set E3 :=
  {x | 0 ≤ ⟪x - c, u⟫ ∧ ⟪x - c, u⟫ ≤ h ∧ ‖(x - c) - ⟪x - c, u⟫ • u‖ ≤ r}

/-- Reflection at equal angles at `A` on the mirror line `ℓ`. -/
def EqAngles (ℓ : Set Pt) (G A D : Pt) : Prop :=
  ∃ X Y : Pt, X ∈ ℓ ∧ Y ∈ ℓ ∧ Sbtw ℝ X A Y ∧ ∠ G A X = ∠ D A Y

/-- The tangent at `A` to a circle of centre `O` (also: the line through `A` perpendicular to `OA`). -/
def tangentAt (O A : Pt) : Set Pt := {X | ⟪X - A, A - O⟫ = 0}

/-- Reflection of a direction `v` in the plane with normal `n`. -/
noncomputable def reflectDir (n v : E3) : E3 := v - (2 * ⟪v, n⟫ / ⟪n, n⟫) • n

/-- Orientation of three points of a horizontal plane (by their horizontal coordinates). -/
def orient (P Q R : E3) : ℝ := (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)

/-- `hero-belopoeica-cylinders`, the independent statement. -/
def c12 : Prop :=
  ∀ (c₁ u₁ c₂ u₂ : E3) (r₁ h₁ r₂ h₂ : ℝ), ‖u₁‖ = 1 → ‖u₂‖ = 1 → 0 < r₁ → 0 < h₁ → 0 < r₂ → 0 < h₂ →
    h₁ / (2 * r₁) = h₂ / (2 * r₂) →
    (volume (cylinder c₁ u₁ r₁ h₁)).toReal / (volume (cylinder c₂ u₂ r₂ h₂)).toReal = ((2 * r₁) / (2 * r₂)) ^ 3

/-- `hero-belopoeica-scaling`, the independent statement. -/
def c13 : Prop :=
  ∀ (c₁ u₁ c₂ u₂ : E3) (a d e h₁ h₂ : ℝ), ‖u₁‖ = 1 → ‖u₂‖ = 1 → 0 < a → 0 < d → 0 < e → 0 < h₁ → 0 < h₂ →
    a / d = d / e → d / e = e / (3 * a) → h₁ / a = h₂ / d →
    a / (3 * a) = (a / d) ^ 3 ∧
    (volume (cylinder c₂ u₂ (d / 2) h₂)).toReal = 3 * (volume (cylinder c₁ u₁ (a / 2) h₁)).toReal

/-- `hero-belopoeica-two-means`, the independent statement. -/
def c14 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ≠ B → ∠ A B C = π / 2 →
    ∃ Z H : Pt, (∃ t : ℝ, 1 < t ∧ Z = (A + C - B) + t • (A - (A + C - B))) ∧
      (∃ s : ℝ, 1 < s ∧ H = (A + C - B) + s • (C - (A + C - B))) ∧
      Collinear ℝ {Z, B, H} ∧ dist (midpoint ℝ A C) Z = dist (midpoint ℝ A C) H ∧
      dist A B / dist A Z = dist A Z / dist C H ∧ dist A Z / dist C H = dist C H / dist C B

/-- Hero via Olympiodorus: on a plane mirror AB, the broken line ΓZ, ZΔ at unequal angles is longer than ΓE, EΔ at
equal angles; and for Z between A and E, angle ΓZA is greater than ΔZE. -/
def c15 : Prop :=
  ∀ A B E Z Γ Δ : Pt, A ≠ B → Sbtw ℝ A E B → Z ∈ line[ℝ, A, B] → Z ≠ E →
    (line[ℝ, A, B]).SSameSide Γ Δ → ∠ A E Γ = ∠ Δ E B →
    ¬ EqAngles (line[ℝ, A, B] : Set Pt) Γ Z Δ →
    dist Γ E + dist E Δ < dist Γ Z + dist Z Δ ∧ (Sbtw ℝ A Z E → ∠ Δ Z E < ∠ Γ Z A)

/-- `hero-catoptrica-3-6`, the independent statement. -/
def c16 : Prop :=
  ∀ (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
    ContinuousOn γ (Set.Icc 0 1) → γ 0 = x → γ 1 = y →
    ENNReal.ofReal (dist x y) ≤ eVariationOn γ (Set.Icc 0 1)

/-- `hero-catoptrica-7`, the independent statement. -/
def c17 : Prop :=
  ∀ A B G D : Pt, A ≠ B → (line[ℝ, A, B]).SSameSide G D →
    EqAngles (line[ℝ, A, B] : Set Pt) G A D → dist G A + dist A D < dist G B + dist B D

/-- `hero-catoptrica-7-8`, the independent statement. -/
def c18 : Prop :=
  ∀ E A B H G D : Pt, Sbtw ℝ E A B → Sbtw ℝ A B H → (line[ℝ, A, B]).SSameSide G D →
    ∠ E A G = ∠ B A D → ∠ E B G < ∠ H B D ∧ ∠ E B G ≠ ∠ H B D

/-- `hero-catoptrica-8`, the independent statement. -/
def c19 : Prop :=
  ∀ (O A B G D : Pt) (r : ℝ), 0 < r → dist A O = r → dist B O = r → B ≠ A →
    0 < ⟪G - A, A - O⟫ → 0 < ⟪D - A, A - O⟫ →
    EqAngles (tangentAt O A) G A D → ¬ EqAngles (tangentAt O B) G B D →
    dist G A + dist A D < dist G B + dist B D

/-- `hero-catoptrica-10`, the independent statement. -/
def c21 : Prop :=
  ∀ A G B D H : Pt, A ≠ G → (line[ℝ, A, G]).SSameSide B D →
    ⟪D - A, G - A⟫ = 0 → ⟪B - G, G - A⟫ = 0 → Sbtw ℝ A H G →
    dist A D / dist B G = dist A H / dist H G →
    ∠ D H A = ∠ B H G ∧
      ∀ P ∈ line[ℝ, A, G], EqAngles (line[ℝ, A, G] : Set Pt) B P D → P = H

/-- `hero-catoptrica-11`, the independent statement. -/
def c22 : Prop :=
  ∀ A G B D E : Pt, A ≠ G → (line[ℝ, A, G]).SSameSide B D → (line[ℝ, A, G]).SSameSide B E →
    EqAngles (line[ℝ, A, G] : Set Pt) B G D → EqAngles (line[ℝ, A, G] : Set Pt) B A E →
    ¬ (line[ℝ, G, D]).Parallel (line[ℝ, A, E]) ∧
      ∀ s t : ℝ, 0 < s → 0 < t → G + s • (D - G) ≠ A + t • (E - A)

/-- `hero-catoptrica-12`, the independent statement. -/
def c23 : Prop :=
  ∀ (O E G B Z H : Pt) (r : ℝ), 0 < r → dist G O = r → dist B O = r → G ≠ B →
    0 < ⟪E - G, G - O⟫ → 0 < ⟪E - B, B - O⟫ → 0 < ⟪Z - G, G - O⟫ → 0 < ⟪H - B, B - O⟫ →
    EqAngles (tangentAt O G) E G Z → EqAngles (tangentAt O B) E B H →
    ¬ (line[ℝ, G, Z]).Parallel (line[ℝ, B, H]) ∧
      ∀ s t : ℝ, 0 < s → 0 < t → G + s • (Z - G) ≠ B + t • (H - B)

/-- `hero-catoptrica-15`, the independent statement. -/
def c24 : Prop :=
  (∀ (O A : Pt) (r : ℝ), 0 < r → dist A O = r →
    ∀ Z, Z ≠ A → EqAngles (tangentAt O A) O A Z → O ∈ line[ℝ, A, Z]) ∧
  (∀ (O A : E3) (r : ℝ), 0 < r → dist A O = r →
    ∃ t : ℝ, 0 ≤ t ∧ A + t • reflectDir (A - O) (A - O) = O)

/-- `hero-catoptrica-16`, the independent statement. -/
def c25 : Prop :=
  ∀ (O B G A X N : Pt) (r : ℝ), 0 < r → dist B O = r → dist G O = r → dist A O = r →
    B ≠ G → B ≠ A → G ≠ A →
    ⟪X - G, G - O⟫ < 0 → ⟪N - A, A - O⟫ < 0 →
    EqAngles (tangentAt O G) B G X → EqAngles (tangentAt O A) B A N →
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ G + s • (X - G) = A + t • (N - A)

/-- `hero-catoptrica-22`, the independent statement. -/
def c26 : Prop :=
  ∀ A B G D : Pt, Sbtw ℝ B G D → ¬ Collinear ℝ {A, B, D} →
    ∃ E Z H : Pt, Constructible {A, B, G, D} E ∧ Constructible {A, B, G, D} Z ∧
      Constructible {A, B, G, D} H ∧ E ≠ D ∧ ∠ A D E = ∠ E D B ∧
      Sbtw ℝ Z D H ∧ dist D Z = dist D H ∧ ⟪H - Z, E - D⟫ = 0 ∧ ∠ Z D A = ∠ H D B

/-- `hero-catoptrica-22-21`, the independent statement. -/
def c27 : Prop :=
  ∀ A D G E : Pt, ¬ Collinear ℝ {A, D, G} → Sbtw ℝ A E G →
    dist A E / dist E G = dist A D / dist D G →
    ∠ A D E = ∠ E D G ∧
      ∀ S : Set Pt, Constructible S A → Constructible S D → Constructible S G →
        ∃ P Q R T : Pt, Constructible S P ∧ Constructible S Q ∧ Constructible S R ∧ Constructible S T ∧
          P ≠ Q ∧ R ≠ T ∧ dist A E / dist E G = dist P Q / dist R T

/-- `hero-catoptrica-23`, the independent statement. -/
def c28 : Prop :=
  ∀ (n : ℕ) (A : Pt) (V : Fin n → Pt) (r : ℝ), 3 ≤ n → 0 < r → Function.Injective V →
    (∀ i, dist A (V i) = r) →
    (∀ i j, dist (V i) (V (finRotate n i)) = dist (V j) (V (finRotate n j))) →
    ∀ i Z, Z ≠ V i → EqAngles (tangentAt A (V i)) A (V i) Z → A ∈ line[ℝ, V i, Z]

/-- Proclus 323 (Hero, Porphyry): in any triangle AB, AC together exceed BC. -/
def c29 : Prop :=
  ∀ A B C : Pt, ¬ Collinear ℝ {A, B, C} → dist B C < dist A B + dist A C

/-- Proclus 346 (Hero's direct proof of I.25). -/
def c30 : Prop :=
  ∀ A B C D E F : Pt, ¬ Collinear ℝ {A, B, C} → ¬ Collinear ℝ {D, E, F} →
    dist A B = dist D E → dist A C = dist D F → dist E F < dist B C → ∠ E D F < ∠ B A C

/-- Dioptra ch. 6: the straight line is least of all lines with the same ends. -/
def c32 : Prop := c16

/-- Dioptra ch. 8: AD ∥ CE in triangle BCE (both ⊥ BC) gives CE : AD = CB : BA; if CE = 5 AD then CA = 4 AB. -/
def c33 : Prop :=
  ∀ A B C D E : Pt, Sbtw ℝ B A C → ¬ Collinear ℝ {B, C, E} → Sbtw ℝ B D E →
    ⟪E - C, B - C⟫ = 0 → ⟪D - A, B - C⟫ = 0 →
    (line[ℝ, A, D]).Parallel (line[ℝ, C, E]) ∧
      dist C E / dist A D = dist C B / dist B A ∧
      (dist C E = 5 * dist A D → dist C A = 4 * dist A B)

/-- Dioptra ch. 9: between parallel banks, the perpendicular EZ is perpendicular to both and is the least breadth. -/
def c34 : Prop :=
  ∀ A B C D E Z : Pt, A ≠ B → C ≠ D → (line[ℝ, A, B]).Parallel (line[ℝ, C, D]) →
    line[ℝ, A, B] ≠ line[ℝ, C, D] → E ∈ line[ℝ, C, D] → Z ∈ line[ℝ, A, B] →
    ⟪Z - E, D - C⟫ = 0 →
    ⟪Z - E, B - A⟫ = 0 ∧ ∀ P ∈ line[ℝ, A, B], ∀ Q ∈ line[ℝ, C, D], dist E Z ≤ dist P Q

/-- Dioptra ch. 10, first method. -/
def c35 : Prop :=
  ∀ A B C E : Pt, C ≠ E → (line[ℝ, C, E]).SSameSide A B →
    ⟪A - C, E - C⟫ = 0 → ⟪B - E, E - C⟫ = 0 →
    (line[ℝ, A, C]).Parallel (line[ℝ, B, E]) ∧
    (dist C A = dist E B → dist C E = dist A B ∧ (line[ℝ, A, B]).Parallel (line[ℝ, C, E])) ∧
    (dist E B < dist C A → ∀ Z, Sbtw ℝ B E Z → dist E Z = dist C A - dist E B →
      dist B Z = dist A C ∧ dist A B = dist C Z ∧ (line[ℝ, A, B]).Parallel (line[ℝ, C, Z]))

/-- Dioptra ch. 10, second method: the same part of CA and CB from C. -/
def c36 : Prop :=
  ∀ A B C : Pt, ¬ Collinear ℝ {A, B, C} → ∀ n : ℕ, 2 ≤ n → ∀ D E : Pt,
    Wbtw ℝ C D A → dist C D = dist C A / n → Wbtw ℝ C E B → dist C E = dist C B / n →
    dist D E = dist A B / n ∧ (line[ℝ, D, E]).Parallel (line[ℝ, A, B])

/-- Dioptra ch. 10, third method: the same part of AC and BC produced beyond C. -/
def c37 : Prop :=
  ∀ A B C : Pt, ¬ Collinear ℝ {A, B, C} → ∀ n : ℕ, 2 ≤ n → ∀ D E : Pt,
    Sbtw ℝ A C D → dist C D = dist C A / n → Sbtw ℝ B C E → dist C E = dist C B / n →
    dist E D = dist A B / n ∧ (line[ℝ, E, D]).Parallel (line[ℝ, A, B])

/-- Dioptra ch. 11: on a line CD parallel to AB, the point E with AE ⊥ CD gives AE ⊥ AB at A. -/
def c38 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ D → (line[ℝ, A, B]).Parallel (line[ℝ, C, D]) →
    line[ℝ, A, B] ≠ line[ℝ, C, D] →
    ∃ E : Pt, Constructible {A, B, C, D} E ∧ E ∈ line[ℝ, C, D] ∧ E ≠ A ∧
      ⟪A - E, D - C⟫ = 0 ∧ ⟪E - A, B - A⟫ = 0

/-- Dioptra ch. 12 (vertical plane): staff tops H, K sighted in line with A; HX : XK = KO : OA
(5 : 1 example), and the height of A above the plane through B is AO + KN. -/
def c39 : Prop :=
  ∀ B H K A : Pt, H 0 < K 0 → K 0 < A 0 → H 1 < K 1 → K 1 < A 1 → Collinear ℝ {H, K, A} →
    (A 0 - K 0) / (A 1 - K 1) = (K 0 - H 0) / (K 1 - H 1) ∧
    (K 0 - H 0 = 5 * (K 1 - H 1) → A 0 - K 0 = 5 * (A 1 - K 1)) ∧
    A 1 - B 1 = (A 0 - K 0) * (K 1 - H 1) / (K 0 - H 0) + (K 1 - B 1)

/-- Dioptra ch. 13: with C, D the feet of A, B on our horizontal plane, AE ∥ CD meeting BD at E, BE is the
perpendicular from B to the horizontal plane through A. -/
def c40 : Prop :=
  ∀ (A B E : E3) (h₀ : ℝ), foot A h₀ ≠ foot B h₀ → E ∈ line[ℝ, B, foot B h₀] →
    (∃ t : ℝ, E - A = t • (foot B h₀ - foot A h₀)) →
    E 2 = A 2 ∧ E = foot B (A 2) ∧ dist B E = |B 2 - A 2|

/-- Dioptra ch. 13: AB is the hypotenuse of the right triangle with legs the height difference and CD. -/
def c41 : Prop :=
  ∀ (A B : E3) (h₀ : ℝ), dist A B = √((B 2 - A 2) ^ 2 + dist (foot A h₀) (foot B h₀) ^ 2)

/-- Dioptra ch. 13: HZ parallel to AE, ZΘ vertical, HZ : ZΘ = AE : EB; then HΘ ∥ AB. -/
def c42 : Prop :=
  ∀ A B H Z Θ : E3, A 2 < B 2 → foot B (A 2) ≠ A →
    (∃ l : ℝ, 0 < l ∧ Z - H = l • (foot B (A 2) - A)) → (∃ m : ℝ, 0 < m ∧ Θ = Z + m • up) →
    dist H Z / dist Z Θ = dist A (foot B (A 2)) / dist (foot B (A 2)) B →
    (line[ℝ, H, Θ]).Parallel (line[ℝ, A, B])

/-- Dioptra ch. 14 (vertical plane): staff tops N, Ξ in line with B below; NR : RΞ = BΠ : ΠΞ (4 : 1 example),
and the depth of B below the plane through D is ΞΠ − ΞO. -/
def c44 : Prop :=
  ∀ D N Ξ B : Pt, N 0 < Ξ 0 → Ξ 0 < B 0 → B 1 < Ξ 1 → Ξ 1 < N 1 → Collinear ℝ {N, Ξ, B} →
    (B 0 - Ξ 0) / (Ξ 1 - B 1) = (Ξ 0 - N 0) / (N 1 - Ξ 1) ∧
    (Ξ 0 - N 0 = 4 * (N 1 - Ξ 1) → B 0 - Ξ 0 = 4 * (Ξ 1 - B 1)) ∧
    D 1 - B 1 = (B 0 - Ξ 0) * (N 1 - Ξ 1) / (Ξ 0 - N 0) - (Ξ 1 - D 1)

/-- Dioptra ch. 15 (horizontal plane): N the foot of D on BE; setting off OΞ ⊥ BE with OΞ : BO = DN : BN from B,
and likewise PΠ : DP from D, gives points on the line BD. -/
def c45 : Prop :=
  ∀ B E D N : Pt, B ≠ E → N ∈ line[ℝ, B, E] → ⟪D - N, E - B⟫ = 0 → N ≠ B → D ≠ N →
    (∀ (O Ξ : Pt) (t s : ℝ), 0 < t → 0 < s → O = B + t • (N - B) → Ξ = O + s • (D - N) →
      dist O Ξ / dist B O = dist D N / dist B N → Ξ ∈ line[ℝ, B, D]) ∧
    (∀ (P Q₁ : Pt) (t s : ℝ), 0 < t → 0 < s → P = D + t • (B - N) → Q₁ = P + s • (N - D) →
      dist P Q₁ / dist D P = dist D N / dist B N → Q₁ ∈ line[ℝ, B, D])

/-- Dioptra ch. 16: a point whose vertical staff is seen in line with the staffs at C and A (C on the conduit
line AB) lies vertically above the conduit line. -/
def c46 : Prop :=
  ∀ A B C M : E3, A ≠ B → C ∈ line[ℝ, A, B] → (A 0 ≠ C 0 ∨ A 1 ≠ C 1) →
    (M 0 - A 0) * (C 1 - A 1) = (M 1 - A 1) * (C 0 - A 0) →
    ∃ X ∈ line[ℝ, A, B], X 0 = M 0 ∧ X 1 = M 1

/-- Dioptra ch. 17 (mechanical): on given ends A, B a circular segment similar to a given one CDE can be traced. -/
def c47 : Prop :=
  ∀ A B C D E : Pt, A ≠ B → ¬ Collinear ℝ {C, D, E} →
    ∃ O T : Pt, dist A O = dist B O ∧ dist T O = dist A O ∧ T ≠ A ∧ T ≠ B ∧ ∠ A T B = ∠ C D E

/-- Dioptra ch. 17: a cone with base circle CDE and vertex Z, cut by a plane parallel to the base, has as section a
circle, and the section over any arc is the image of that arc under the homothety from Z (a similar arc). -/
def c48 : Prop :=
  ∀ (Q n Z : E3) (r d : ℝ), n ≠ 0 → 0 < r → d ≠ 0 → ⟪Z - Q, n⟫ ≠ 0 → ⟪Z - Q, n⟫ ≠ d →
    ∀ arc ⊆ {X : E3 | ⟪X - Q, n⟫ = 0 ∧ dist X Q = r},
      {P : E3 | ⟪P - Q, n⟫ = d ∧ ∃ X ∈ arc, ∃ t : ℝ, P = Z + t • (X - Z)} =
        (fun X => Z + ((⟪Z - Q, n⟫ - d) / ⟪Z - Q, n⟫) • (X - Z)) '' arc ∧
      (fun X => Z + ((⟪Z - Q, n⟫ - d) / ⟪Z - Q, n⟫) • (X - Z)) ''
          {X : E3 | ⟪X - Q, n⟫ = 0 ∧ dist X Q = r} =
        {P : E3 | ⟪P - (Z + ((⟪Z - Q, n⟫ - d) / ⟪Z - Q, n⟫) • (Q - Z)), n⟫ = 0 ∧
          dist P (Z + ((⟪Z - Q, n⟫ - d) / ⟪Z - Q, n⟫) • (Q - Z)) =
            |(⟪Z - Q, n⟫ - d) / ⟪Z - Q, n⟫| * r}

/-- Dioptra ch. 19: rhombus ABCD, verticals AΘ = AC·tan α, BK = DΛ = CM·tan α (M the foot of B on AC);
the plane ΘKCΛ is inclined at α, sloping towards C. -/
def c49 : Prop :=
  ∀ (A B C D M : E3) (α : ℝ), A 2 = 0 → B 2 = 0 → C 2 = 0 → D 2 = 0 → A + C = B + D →
    dist A B = dist B C → ¬ Collinear ℝ {A, B, C} → 0 < α → α < π / 2 →
    M ∈ line[ℝ, A, C] → ⟪B - M, C - A⟫ = 0 →
    ∠ (A + (dist A C * tan α) • up) C A = α ∧
    ∃ a b c : ℝ,
      (∀ X ∈ ({A + (dist A C * tan α) • up, B + (dist C M * tan α) • up, C,
          D + (dist C M * tan α) • up} : Set E3), X 2 = a * X 0 + b * X 1 + c) ∧
      √(a ^ 2 + b ^ 2) = tan α ∧ ∃ μ : ℝ, 0 < μ ∧ a = μ * (A 0 - C 0) ∧ b = μ * (A 1 - C 1)

/-- Dioptra ch. 20: copying from the tunnel to the surface (levels differing by `c`) lengths laid along lines
through plumbed points, and triangles equal and similarly placed, yields points vertically above. -/
def c50 : Prop :=
  (∀ (Q₁ Ξ S₁ O N R : E3) (c t t' : ℝ), Q₁ ≠ Ξ → O = Q₁ + c • up → N = Ξ + c • up → 0 ≤ t → 0 ≤ t' →
    S₁ = Q₁ + t • (Ξ - Q₁) → R = O + t' • (N - O) → dist O R = dist Q₁ S₁ → R = S₁ + c • up) ∧
  (∀ (X Y Z X' Y' Z' : E3) (c : ℝ), X 2 = Y 2 → Z 2 = X 2 → X ≠ Y → X' = X + c • up → Y' = Y + c • up →
    Z' 2 = X' 2 → dist Z' X' = dist Z X → dist Z' Y' = dist Z Y →
    (0 < orient X Y Z ↔ 0 < orient X' Y' Z') → (orient X Y Z < 0 ↔ orient X' Y' Z' < 0) →
    Z' = Z + c • up)

end OldestOpen.Listed.r3u33.Blind
