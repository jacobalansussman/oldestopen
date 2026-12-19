import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u23, independent (blind) statements

Conventions not fixed by the rules:
* "Given" (R14): data are a set `S` of points; constructible points, lines through two constructible points,
  circles with constructible centre and given radius. A given area is a product of two given lengths; a given ratio
  is a ratio of two positive given lengths; a figure "given in form" on a line has area `c * side ^ 2` with `c` a
  given ratio.
* Locus theorems ("the point touches a line / circumference given in position"): there is a given line (circle)
  containing every point satisfying the condition. Where the unsigned reading gives two lines or two arcs (c19, c20,
  c21, c26, c29), the natural reading (R8) is taken: the point (or the cut-off) is on a given side / given sense.
  c22, c23 use signed distances (positive on the side of a given point) and exclude the degenerate case where every
  point satisfies the condition.
* Plane problems the source says were solved (neuseis, tangencies): whenever a solution exists, a constructible one
  exists (the diorism is left as the solvability hypothesis).
* Planetary models (c36-c44): observer at the origin; epicycle centre at angle `ω₁ t`, star at anomaly `ω₂ t` from
  the apogee in the same sense; eccentre centre at angle `ωs t`, star moving backward on it with anomaly speed `ωa`.
  "Stationary" = apparent angular velocity zero; "direct/retrograde over an arc" = signed apparent displacement
  (integral of the angular velocity) positive / negative.
* The parabola (c07, c48) is given by its symptom (ordinate squared = parameter times abscissa).
* Definitions used: rational line (Elements X def. 3: commensurable in square with the line set out `ρ`),
  commensurable in square / in length, homoeomeric curve (any point can be carried to any other by an isometry
  taking a piece of the curve round the first point into the curve), right circular cone.
-/

namespace OldestOpen.Listed.r3u23.Blind

open EuclideanGeometry OldestOpen.Euclid Real
open Classical

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## "Given" (R14) -/

def GLen (S : Set Pt) (d : ℝ) : Prop := ∃ p q, Constructible S p ∧ Constructible S q ∧ dist p q = d
def GRatio (S : Set Pt) (k : ℝ) : Prop := ∃ a b, GLen S a ∧ GLen S b ∧ 0 < a ∧ 0 < b ∧ k = a / b
def GArea (S : Set Pt) (K : ℝ) : Prop := ∃ a b, GLen S a ∧ GLen S b ∧ K = a * b
def GAngle (S : Set Pt) (θ : ℝ) : Prop :=
  ∃ a b c, Constructible S a ∧ Constructible S b ∧ Constructible S c ∧ a ≠ b ∧ c ≠ b ∧ θ = ∠ a b c
def GLine (S : Set Pt) (L : Set Pt) : Prop :=
  ∃ p q, Constructible S p ∧ Constructible S q ∧ p ≠ q ∧ L = (line[ℝ, p, q] : Set Pt)
/-- The locus lies on a straight line given in position. -/
def OnGivenLine (S : Set Pt) (P : Pt → Prop) : Prop := ∃ L, GLine S L ∧ ∀ X, P X → X ∈ L
/-- The locus lies on a circumference given in position. -/
def OnGivenCircle (S : Set Pt) (P : Pt → Prop) : Prop :=
  ∃ c r, Constructible S c ∧ GLen S r ∧ ∀ X, P X → dist X c = r

/-- Signed distance from `X` to the line `PQ`, positive on the side of `C`. -/
noncomputable def sdist (P Q C X : Pt) : ℝ :=
  if (line[ℝ, P, Q]).SOppSide X C then -Metric.infDist X (line[ℝ, P, Q] : Set Pt)
  else Metric.infDist X (line[ℝ, P, Q] : Set Pt)

/-- Signed length of the line drawn from `X` to the line `PQ` at the angle `θ`. -/
noncomputable def obl (P Q C : Pt) (θ : ℝ) (X : Pt) : ℝ := sdist P Q C X / Real.sin θ

/-! ## Neuseis (c02-c05) -/

def semicirc (A B C₀ : Pt) : Set Pt :=
  {X | dist X (midpoint ℝ A B) = dist A B / 2 ∧ (line[ℝ, A, B]).SSameSide X C₀}

/-- Semicircle and a line at right angles to its base; a line of given length between them verging to an end of
the base. -/
def c02 : Prop :=
  ∀ A B C₀ F G P₀ Q₀ : Pt, A ≠ B → C₀ ∉ line[ℝ, A, B] → F ∈ line[ℝ, A, B] → G ≠ F →
    inner ℝ (G - F) (B - A) = 0 → P₀ ≠ Q₀ →
    let S : Set Pt := {A, B, C₀, F, G, P₀, Q₀}
    let sol := fun X Y : Pt => X ∈ semicirc A B C₀ ∧ Y ∈ line[ℝ, F, G] ∧ X ≠ Y ∧
      dist X Y = dist P₀ Q₀ ∧ A ∈ line[ℝ, X, Y]
    (∃ X Y, sol X Y) → ∃ X Y, Constructible S X ∧ Constructible S Y ∧ sol X Y

/-- Two semicircles with bases on one line; a line of given length between them verging to an angle of a
semicircle. -/
def c03 : Prop :=
  ∀ A₁ B₁ C₁ A₂ B₂ C₂ V P₀ Q₀ : Pt, A₁ ≠ B₁ → A₂ ≠ B₂ → A₂ ∈ line[ℝ, A₁, B₁] → B₂ ∈ line[ℝ, A₁, B₁] →
    C₁ ∉ line[ℝ, A₁, B₁] → C₂ ∉ line[ℝ, A₁, B₁] → V ∈ ({A₁, B₁, A₂, B₂} : Set Pt) → P₀ ≠ Q₀ →
    let S : Set Pt := {A₁, B₁, C₁, A₂, B₂, C₂, P₀, Q₀}
    let sol := fun X Y : Pt => X ∈ semicirc A₁ B₁ C₁ ∧ Y ∈ semicirc A₂ B₂ C₂ ∧ X ≠ Y ∧
      dist X Y = dist P₀ Q₀ ∧ V ∈ line[ℝ, X, Y]
    (∃ X Y, sol X Y) → ∃ X Y, Constructible S X ∧ Constructible S Y ∧ sol X Y

/-- Rhombus `ABCD` (`D = A + C - B`) with `AB` produced beyond `B`: a line of given length fitted under the exterior
angle `CBY`, verging to the opposite angle `D`. -/
def c04 : Prop :=
  ∀ A B C P₀ Q₀ : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist B C → P₀ ≠ Q₀ →
    let D : Pt := A + C - B
    let S : Set Pt := {A, B, C, P₀, Q₀}
    let sol := fun X Y : Pt => (∃ t : ℝ, 0 < t ∧ X = B + t • (C - B)) ∧ Sbtw ℝ A B Y ∧
      dist X Y = dist P₀ Q₀ ∧ D ∈ line[ℝ, X, Y]
    (∃ X Y, sol X Y) → ∃ X Y, Constructible S X ∧ Constructible S Y ∧ sol X Y

/-- Circle given in position: a chord of given length verging to a given point. -/
def c05 : Prop :=
  ∀ O R₀ P P₀ Q₀ : Pt, O ≠ R₀ → P₀ ≠ Q₀ →
    let S : Set Pt := {O, R₀, P, P₀, Q₀}
    let sol := fun X Y : Pt => dist X O = dist R₀ O ∧ dist Y O = dist R₀ O ∧ X ≠ Y ∧
      dist X Y = dist P₀ Q₀ ∧ P ∈ line[ℝ, X, Y]
    (∃ X Y, sol X Y) → ∃ X Y, Constructible S X ∧ Constructible S Y ∧ sol X Y

/-! ## Burning mirrors (c06, c07) -/

/-- Mathematical content: rays parallel to a diameter, reflected by a circular mirror (off that diameter), do not
pass through the centre. -/
def c06 : Prop :=
  ∀ (O X v : Pt) (r : ℝ), 0 < r → v ≠ 0 → dist X O = r → (∀ s : ℝ, X - O ≠ s • v) →
    let n := X - O
    let w := v - (2 * inner ℝ v n / inner ℝ n n) • n
    ∀ t : ℝ, X + t • w ≠ O

/-- Parabola (vertex `V`, axis direction `w`, parameter `p`): all rays parallel to the axis are reflected through
one point. -/
def c07 : Prop :=
  ∀ (V u w : Pt) (p : ℝ), 0 < p → ‖u‖ = 1 → ‖w‖ = 1 → inner ℝ u w = 0 →
    ∃ F : Pt, ∀ a : ℝ,
      let X := V + a • u + (a ^ 2 / p) • w
      let T := u + (2 * a / p) • w
      let refl := (2 * inner ℝ w T / inner ℝ T T) • T - w
      ∃ t : ℝ, F = X + t • refl

/-! ## Helices (c09, c10) -/

def Homoeomeric (C : Set E3) : Prop :=
  ∀ P ∈ C, ∀ Q ∈ C, ∃ ε > 0, ∃ φ : E3 ≃ᵢ E3, φ P = Q ∧ φ '' (C ∩ Metric.ball P ε) ⊆ C

/-- Cylindrical helix: generator turning uniformly round the cylinder, point moving uniformly along it. -/
noncomputable def helix (r c t : ℝ) : E3 := !₂[r * Real.cos t, r * Real.sin t, c * t]
noncomputable def planeSpiral (a t : ℝ) : E3 := !₂[a * t * Real.cos t, a * t * Real.sin t, 0]
noncomputable def conicalHelix (a α t : ℝ) : E3 :=
  (a * t) • !₂[Real.sin α * Real.cos t, Real.sin α * Real.sin t, Real.cos α]
noncomputable def sphericalHelix (R k t : ℝ) : E3 :=
  R • !₂[Real.sin (k * t) * Real.cos t, Real.sin (k * t) * Real.sin t, Real.cos (k * t)]

def c09 : Prop :=
  ∀ (e : E3 ≃ᵢ E3) (r c : ℝ), 0 < r → c ≠ 0 → Homoeomeric (e '' Set.range (helix r c))

def c10 : Prop :=
  (∀ (e : E3 ≃ᵢ E3) (r c : ℝ), 0 < r → c ≠ 0 → Homoeomeric (e '' Set.range (helix r c))) ∧
  (∀ (e : E3 ≃ᵢ E3) (a : ℝ), 0 < a → ¬ Homoeomeric (e '' (planeSpiral a '' Set.Ici 0))) ∧
  (∀ (e : E3 ≃ᵢ E3) (a α : ℝ), 0 < a → 0 < α → α < π / 2 →
    ¬ Homoeomeric (e '' (conicalHelix a α '' Set.Ici 0))) ∧
  (∀ (e : E3 ≃ᵢ E3) (R k : ℝ), 0 < R → 0 < k → ¬ Homoeomeric (e '' (sphericalHelix R k '' Set.Ici 0)))

/-! ## Irrational lines (c12-c14) -/

def CommSq (x y : ℝ) : Prop := ∃ q : ℚ, x ^ 2 = q * y ^ 2
def CommLen (x y : ℝ) : Prop := ∃ q : ℚ, x = q * y
/-- Rational line relative to the line `ρ` set out (Elements X def. 3). -/
def RatLine (ρ x : ℝ) : Prop := CommSq x ρ

def c12 : Prop :=
  ∀ (ρ : ℝ), 0 < ρ → ∀ (n : ℕ), 2 ≤ n → ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → (∀ i, RatLine ρ (x i)) →
    (∀ i j, i ≠ j → CommSq (x i) (x j) ∧ ¬ CommLen (x i) (x j)) → ¬ RatLine ρ (∑ i, x i)

def c13 : Prop :=
  (∀ x y : ℝ, 0 < x → 0 < y → CommSq x y → ∀ n : ℕ, 1 ≤ n →
    ∃ z : Fin (n + 2) → ℝ, (∀ i, 0 < z i) ∧ z 0 = x ∧ z (Fin.last (n + 1)) = y ∧
      ∀ i : Fin (n + 1), z i.succ / z i.castSucc = z 1 / z 0) ∧
  (∀ x y : ℝ, 0 < x → 0 < y → ∀ n : ℕ, 1 ≤ n →
    ∃ z : Fin (n + 2) → ℝ, (∀ i, 0 < z i) ∧ z 0 = x ∧ z (Fin.last (n + 1)) = y ∧
      ∀ i : Fin (n + 1), z i.succ / z i.castSucc = z 1 / z 0)

/-- Repeated subtraction: each remainder (an apotome) is irrational. -/
def c14 : Prop :=
  ∀ (ρ : ℝ), 0 < ρ → ∀ (n : ℕ) (x : Fin (n + 1) → ℝ), (∀ i, 0 < x i) → (∀ i, RatLine ρ (x i)) →
    (∀ i : Fin n, x i.succ < x i.castSucc ∧ CommSq (x i.succ) (x i.castSucc) ∧
      ¬ CommLen (x i.succ) (x i.castSucc)) →
    ∀ i : Fin n, ¬ RatLine ρ (x i.castSucc - x i.succ)

/-! ## Plane loci (c18-c31) -/

def c18 : Prop :=
  ∀ (S : Set Pt) (A : Pt) (d : ℝ), Constructible S A → GLen S d → 0 < d →
    OnGivenCircle S (fun X => dist A X = d)

/-- Vertex taken on a given side of the base. -/
def c19 : Prop :=
  ∀ (S : Set Pt) (A B C₀ : Pt) (θ : ℝ), Constructible S A → Constructible S B → Constructible S C₀ → A ≠ B →
    C₀ ∉ line[ℝ, A, B] → GAngle S θ → 0 < θ → θ < π →
    OnGivenCircle S (fun X => (line[ℝ, A, B]).SSameSide X C₀ ∧ ∠ A X B = θ)

def c20 : Prop :=
  ∀ (S : Set Pt) (B₁ B₂ C₀ : Pt) (K : ℝ), Constructible S B₁ → Constructible S B₂ → Constructible S C₀ →
    B₁ ≠ B₂ → C₀ ∉ line[ℝ, B₁, B₂] → GArea S K → 0 < K →
    OnGivenLine S (fun V => (line[ℝ, B₁, B₂]).SSameSide V C₀ ∧ area (convexHull ℝ {B₁, B₂, V}) = K)

/-- The line is drawn in the sense `P₂ → Q₂` of the given line. -/
def c21 : Prop :=
  ∀ (S : Set Pt) (P₁ Q₁ P₂ Q₂ : Pt) (d : ℝ), Constructible S P₁ → Constructible S Q₁ → Constructible S P₂ →
    Constructible S Q₂ → P₁ ≠ Q₁ → P₂ ≠ Q₂ → GLen S d → 0 < d →
    OnGivenLine S (fun Y => ∃ X ∈ line[ℝ, P₁, Q₁], ∃ t : ℝ, 0 < t ∧ Y - X = t • (Q₂ - P₂) ∧ dist X Y = d)

def c22 : Prop :=
  ∀ (S : Set Pt) (P₁ Q₁ C₁ P₂ Q₂ C₂ : Pt) (θ₁ θ₂ : ℝ),
    Constructible S P₁ → Constructible S Q₁ → Constructible S C₁ →
    Constructible S P₂ → Constructible S Q₂ → Constructible S C₂ → P₁ ≠ Q₁ → P₂ ≠ Q₂ →
    line[ℝ, P₁, Q₁] ≠ line[ℝ, P₂, Q₂] → C₁ ∉ line[ℝ, P₁, Q₁] → C₂ ∉ line[ℝ, P₂, Q₂] →
    GAngle S θ₁ → GAngle S θ₂ → 0 < θ₁ → θ₁ < π → 0 < θ₂ → θ₂ < π →
    (∀ k : ℝ, GRatio S k →
      let cond := fun X => obl P₁ Q₁ C₁ θ₁ X = k * obl P₂ Q₂ C₂ θ₂ X
      (∃ Y, ¬ cond Y) → OnGivenLine S cond) ∧
    (∀ k d : ℝ, GRatio S k → GLen S d →
      let cond := fun X => obl P₁ Q₁ C₁ θ₁ X + obl P₂ Q₂ C₂ θ₂ X / k = d
      (∃ Y, ¬ cond Y) → OnGivenLine S cond)

def c23 : Prop :=
  ∀ (S : Set Pt) (n : ℕ) (P Q C : Fin n → Pt) (θ g : Fin n → ℝ) (I : Finset (Fin n)),
    (∀ i, Constructible S (P i) ∧ Constructible S (Q i) ∧ Constructible S (C i)) →
    (∀ i, P i ≠ Q i ∧ C i ∉ line[ℝ, P i, Q i]) →
    (∀ i, GAngle S (θ i) ∧ 0 < θ i ∧ θ i < π) → (∀ i, GLen S (g i) ∧ 0 < g i) →
    let cond := fun X => ∑ i ∈ I, g i * obl (P i) (Q i) (C i) (θ i) X =
      ∑ i ∈ Iᶜ, g i * obl (P i) (Q i) (C i) (θ i) X
    (∃ Y, ¬ cond Y) → OnGivenLine S cond

def c24 : Prop :=
  ∀ (S : Set Pt) (A B : Pt) (K : ℝ), Constructible S A → Constructible S B → A ≠ B → GArea S K → 0 < K →
    OnGivenLine S (fun X => dist X A ^ 2 - dist X B ^ 2 = K)

def c25 : Prop :=
  ∀ (S : Set Pt) (A B : Pt) (k : ℝ), Constructible S A → Constructible S B → A ≠ B → GRatio S k →
    OnGivenLine S (fun X => dist X A = k * dist X B) ∨ OnGivenCircle S (fun X => dist X A = k * dist X B)

/-- Given line `AD` with given point `A`; the cut-off is measured from the given point `B` on it (possibly `A`)
in the sense of the given point `E`. -/
def c26 : Prop :=
  ∀ (S : Set Pt) (A D B E : Pt) (g : ℝ), Constructible S A → Constructible S D → Constructible S B →
    Constructible S E → A ≠ D → B ∈ line[ℝ, A, D] → E ∈ line[ℝ, A, D] → B ≠ E → GLen S g → 0 < g →
    OnGivenCircle S (fun X => ∃ F ∈ line[ℝ, A, D], inner ℝ (X - F) (D - A) = 0 ∧
      (∃ t : ℝ, 0 ≤ t ∧ F = B + t • (E - B)) ∧ dist A X ^ 2 = g * dist B F)

def c27 : Prop :=
  ∀ (S : Set Pt) (A B : Pt) (k K : ℝ), Constructible S A → Constructible S B → A ≠ B → GRatio S k → k ≠ 1 →
    GArea S K → 0 < K → OnGivenCircle S (fun X => dist X A ^ 2 = k * dist X B ^ 2 + K)

def c28 : Prop :=
  ∀ (S : Set Pt) (n : ℕ) (A : Fin n → Pt) (c : Fin n → ℝ) (K : ℝ), 1 ≤ n →
    (∀ i, Constructible S (A i)) → (∀ i, GRatio S (c i)) → GArea S K → 0 < K →
    OnGivenCircle S (fun X => ∑ i, c i * dist X (A i) ^ 2 = K)

/-- Line from the point parallel to the given line `P₁Q₁`, meeting the given line `P₂Q₂` at `F`; cut-off `DF` from
the given point `D` in the sense of `E`. -/
def c29 : Prop :=
  ∀ (S : Set Pt) (A B P₁ Q₁ P₂ Q₂ D E : Pt) (c₁ c₂ g : ℝ),
    Constructible S A → Constructible S B → Constructible S P₁ → Constructible S Q₁ → Constructible S P₂ →
    Constructible S Q₂ → Constructible S D → Constructible S E → A ≠ B → P₁ ≠ Q₁ → P₂ ≠ Q₂ →
    (line[ℝ, P₁, Q₁]).direction ≠ (line[ℝ, P₂, Q₂]).direction → D ∈ line[ℝ, P₂, Q₂] → E ∈ line[ℝ, P₂, Q₂] →
    D ≠ E → GRatio S c₁ → GRatio S c₂ → GLen S g → 0 < g →
    OnGivenCircle S (fun X => ∃ F ∈ line[ℝ, P₂, Q₂], (∃ s : ℝ, F = X + s • (Q₁ - P₁)) ∧
      (∃ t : ℝ, 0 ≤ t ∧ F = D + t • (E - D)) ∧ c₁ * dist X A ^ 2 + c₂ * dist X B ^ 2 = g * dist D F)

def c30 : Prop :=
  ∀ (S : Set Pt) (A B : Pt) (γ δ : ℝ), Constructible S A → Constructible S B → A ≠ B → GLen S γ → GLen S δ →
    0 < γ → 0 < δ → γ ≠ δ →
    ∃ O r, Constructible S O ∧ GLen S r ∧ 0 < r ∧ ∀ X, dist X O = r → dist X A * δ = dist X B * γ

def c31 : Prop :=
  ∀ (A B : Pt) (γ δ : ℝ), A ≠ B → 0 < γ → 0 < δ → γ ≠ δ → ∀ (O : Pt) (r : ℝ), 0 < r →
    (∀ X, dist X O = r → dist X A * δ = dist X B * γ) →
    ∀ X, dist X A * δ = dist X B * γ → dist X O = r

/-! ## Tangencies (c32-c35) -/

inductive Datum
  | point (p : Pt)
  | line (p q : Pt)
  | circle (c q : Pt)

def Datum.ok : Datum → Prop
  | .point _ => True
  | .line p q => p ≠ q
  | .circle c q => c ≠ q

def Datum.pts : Datum → Set Pt
  | .point p => {p}
  | .line p q => {p, q}
  | .circle c q => {c, q}

/-- The circle with centre `O` and radius `r` passes through the point / touches the line / touches the circle. -/
def Datum.fits (O : Pt) (r : ℝ) : Datum → Prop
  | .point p => dist p O = r
  | .line p q => Metric.infDist O (line[ℝ, p, q] : Set Pt) = r
  | .circle c q => dist O c = r + dist q c ∨ (dist O c = |r - dist q c| ∧ 0 < dist O c)

def c32 : Prop :=
  ∀ d : Fin 3 → Datum, (∀ i, (d i).ok) →
    let S := ⋃ i, (d i).pts
    (∃ O r, 0 < r ∧ ∀ i, (d i).fits O r) →
    ∃ O r, 0 < r ∧ Constructible S O ∧ GLen S r ∧ ∀ i, (d i).fits O r

def c33 : Prop := Fintype.card (Sym (Fin 3) 3) = 10

def c34 : Prop :=
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∃ O, Constructible {A, B, C} O ∧ dist A O = dist B O ∧ dist C O = dist B O) ∧
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∃ O, Constructible {A, B, C} O ∧ O ∈ interior (convexHull ℝ {A, B, C}) ∧
      GLen {A, B, C} (Metric.infDist O (line[ℝ, A, B] : Set Pt)) ∧
      Metric.infDist O (line[ℝ, A, B] : Set Pt) = Metric.infDist O (line[ℝ, B, C] : Set Pt) ∧
      Metric.infDist O (line[ℝ, C, A] : Set Pt) = Metric.infDist O (line[ℝ, B, C] : Set Pt))

def c35 : Prop :=
  Fintype.card (Sym (Fin 3) 2) = 6 ∧
  ∀ (d : Fin 2 → Datum) (P₀ Q₀ : Pt), (∀ i, (d i).ok) → P₀ ≠ Q₀ →
    let S := (⋃ i, (d i).pts) ∪ {P₀, Q₀}
    (∃ O, ∀ i, (d i).fits O (dist P₀ Q₀)) → ∃ O, Constructible S O ∧ ∀ i, (d i).fits O (dist P₀ Q₀)

/-! ## Planetary stations (c36-c44) -/

/-- Apparent angular velocity of the point `(x t, y t)` seen from the origin. -/
noncomputable def appRate (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (x t * deriv y t - y t * deriv x t) / (x t ^ 2 + y t ^ 2)

noncomputable def appDisp (x y : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ := ∫ s in t₁..t₂, appRate x y s

noncomputable def epiX (R r ω₁ ω₂ t : ℝ) : ℝ := R * Real.cos (ω₁ * t) + r * Real.cos ((ω₁ + ω₂) * t)
noncomputable def epiY (R r ω₁ ω₂ t : ℝ) : ℝ := R * Real.sin (ω₁ * t) + r * Real.sin ((ω₁ + ω₂) * t)
noncomputable def epiP (R r ω₁ ω₂ t : ℝ) : Pt := !₂[epiX R r ω₁ ω₂ t, epiY R r ω₁ ω₂ t]
noncomputable def epiC (R ω₁ t : ℝ) : Pt := !₂[R * Real.cos (ω₁ * t), R * Real.sin (ω₁ * t)]

/-- At time `t` the star is at the near end of a line from the eye whose half-chord in the epicycle is to the
near segment as epicycle speed to star speed. -/
def epiChord (R r ω₁ ω₂ t : ℝ) : Prop :=
  ∃ B : Pt, dist B (epiC R ω₁ t) = r ∧ Sbtw ℝ (0 : Pt) (epiP R r ω₁ ω₂ t) B ∧
    dist (epiP R r ω₁ ω₂ t) B / 2 / dist (0 : Pt) (epiP R r ω₁ ω₂ t) = ω₁ / ω₂

noncomputable def eccX (e ρ ωs ωa t : ℝ) : ℝ := e * Real.cos (ωs * t) + ρ * Real.cos ((ωs - ωa) * t)
noncomputable def eccY (e ρ ωs ωa t : ℝ) : ℝ := e * Real.sin (ωs * t) + ρ * Real.sin ((ωs - ωa) * t)
noncomputable def eccP (e ρ ωs ωa t : ℝ) : Pt := !₂[eccX e ρ ωs ωa t, eccY e ρ ωs ωa t]
noncomputable def eccD (e ωs t : ℝ) : Pt := !₂[e * Real.cos (ωs * t), e * Real.sin (ωs * t)]

/-- At time `t` the star is at the end of the smaller segment of a chord of the eccentre through the eye, half of
the whole chord being to the smaller segment as eccentre speed to star speed. -/
def eccChord (e ρ ωs ωa t : ℝ) : Prop :=
  ∃ Q : Pt, dist Q (eccD e ωs t) = ρ ∧ Sbtw ℝ (eccP e ρ ωs ωa t) (0 : Pt) Q ∧
    dist (0 : Pt) (eccP e ρ ωs ωa t) < dist (0 : Pt) Q ∧
    dist (eccP e ρ ωs ωa t) Q / 2 / dist (0 : Pt) (eccP e ρ ωs ωa t) = ωs / ωa

def c36 : Prop :=
  ∀ R r ω₁ ω₂ : ℝ, 0 < r → r < R → 0 < ω₁ → 0 < ω₂ → ∀ t, epiChord R r ω₁ ω₂ t →
    let f := appRate (epiX R r ω₁ ω₂) (epiY R r ω₁ ω₂)
    f t = 0 ∧ ∃ ε > 0,
      ((∀ s ∈ Set.Ioo (t - ε) t, 0 < f s) ∧ (∀ s ∈ Set.Ioo t (t + ε), f s < 0)) ∨
      ((∀ s ∈ Set.Ioo (t - ε) t, f s < 0) ∧ (∀ s ∈ Set.Ioo t (t + ε), 0 < f s))

def c37 : Prop :=
  ∀ e ρ ωs ωa : ℝ, 0 < e → e < ρ → 0 < ωs → 0 < ωa → ∀ t, eccChord e ρ ωs ωa t →
    appRate (eccX e ρ ωs ωa) (eccY e ρ ωs ωa) t = 0

/-- Epicycle `ABΓΔ` about `E`, diameter `AEΓ` produced to the eye `Z`; equal arcs `ΓH`, `ΓΘ`; lines `ZHB`, `ZΘΔ`;
`ΔH`, `BΘ` meet at `K`. -/
def c38 : Prop :=
  ∀ (E Z A Γ H Θ B Δ K : Pt) (r : ℝ), 0 < r → dist A E = r → dist Γ E = r → Sbtw ℝ A E Γ → Sbtw ℝ E Γ Z →
    dist H E = r → dist Θ E = r → dist B E = r → dist Δ E = r → dist Γ H = dist Γ Θ → H ≠ Θ →
    Sbtw ℝ Z H B → Sbtw ℝ Z Θ Δ → K ∈ line[ℝ, Δ, H] → K ∈ line[ℝ, B, Θ] →
    K ∈ line[ℝ, A, Γ] ∧ dist A Z / dist Z Γ = dist A K / dist K Γ

/-- Same figure; `O`, `Pi₀` the feet of the perpendiculars from `E` on `ZΔ`, `BΘ`. -/
def c39 : Prop :=
  ∀ (E Z A Γ H Θ B Δ K O Pi₀ : Pt) (r : ℝ), 0 < r → dist A E = r → dist Γ E = r → Sbtw ℝ A E Γ →
    Sbtw ℝ E Γ Z → dist H E = r → dist Θ E = r → dist B E = r → dist Δ E = r → dist Γ H = dist Γ Θ →
    H ≠ Θ → Sbtw ℝ Z H B → Sbtw ℝ Z Θ Δ → K ∈ line[ℝ, Δ, H] → K ∈ line[ℝ, B, Θ] →
    O ∈ line[ℝ, Z, Δ] → inner ℝ (E - O) (Δ - Z) = 0 → Pi₀ ∈ line[ℝ, B, Θ] → inner ℝ (E - Pi₀) (Θ - B) = 0 →
    dist Δ Z / dist Z Θ = dist B K / dist K Θ ∧
    (dist Δ Z + dist Z Θ) / dist Z Θ = dist B Θ / dist Θ K ∧
    dist O Z / dist Z Θ = dist Pi₀ Θ / dist K Θ ∧
    dist O Θ / dist Z Θ = dist Pi₀ K / dist K Θ

def c40 : Prop :=
  ∀ A B Γ Δ : Pt, AffineIndependent ℝ ![A, B, Γ] → dist A Γ < dist B Γ → Sbtw ℝ B Δ Γ →
    dist A Γ ≤ dist Γ Δ → ∠ A B Γ / ∠ B Γ A < dist Γ Δ / dist B Δ

/-- A line from the eye `Z` cutting the circle about `E` of radius `r` at `H` (near) and `B`, half of `BH` being to
`HZ` as `k`. -/
def chordLine (Z E : Pt) (r k : ℝ) : Prop :=
  ∃ H B : Pt, dist H E = r ∧ dist B E = r ∧ Sbtw ℝ Z H B ∧ dist H B / 2 / dist Z H = k

/-- Epicycle: anomaly `0` (time `0`) is the apogee, anomaly `π` (time `π / ω₂`) the perigee. Stationary at `H`
under both hypotheses (the equivalent eccentre has `e = r`, `ρ = R`, `ωs = ω₁ + ω₂`, `ωa = ω₂`). -/
def c41 : Prop :=
  ∀ R r ω₁ ω₂ : ℝ, 0 < r → r < R → 0 < ω₁ → 0 < ω₂ → ω₁ / ω₂ < r / (R - r) →
    (∀ Z E : Pt, dist Z E = R → chordLine Z E r (ω₁ / ω₂)) ∧
    ∀ tH ∈ Set.Ioo 0 (π / ω₂), epiChord R r ω₁ ω₂ tH →
      appRate (epiX R r ω₁ ω₂) (epiY R r ω₁ ω₂) tH = 0 ∧
      (∀ tK ∈ Set.Ico 0 tH, 0 < appDisp (epiX R r ω₁ ω₂) (epiY R r ω₁ ω₂) tK tH) ∧
      (∀ tK ∈ Set.Ioc tH (π / ω₂), appDisp (epiX R r ω₁ ω₂) (epiY R r ω₁ ω₂) tH tK < 0) ∧
      (∀ t, eccChord r R (ω₁ + ω₂) ω₂ t → appRate (eccX r R (ω₁ + ω₂) ω₂) (eccY r R (ω₁ + ω₂) ω₂) t = 0)

/-- Eccentre: arcs from the station toward the apogee are direct. -/
def c42 : Prop :=
  ∀ e ρ ωs ωa : ℝ, 0 < e → e < ρ → 0 < ωs → 0 < ωa → ∀ tH ∈ Set.Ioo 0 (π / ωa), eccChord e ρ ωs ωa tH →
    ∀ tK ∈ Set.Ico 0 tH, 0 < appDisp (eccX e ρ ωs ωa) (eccY e ρ ωs ωa) tK tH

/-- Arcs from the station toward the perigee are retrograde, under both hypotheses. -/
def c43 : Prop :=
  (∀ R r ω₁ ω₂ : ℝ, 0 < r → r < R → 0 < ω₁ → 0 < ω₂ → ∀ tH ∈ Set.Ioo 0 (π / ω₂), epiChord R r ω₁ ω₂ tH →
    ∀ tK ∈ Set.Ioc tH (π / ω₂), appDisp (epiX R r ω₁ ω₂) (epiY R r ω₁ ω₂) tH tK < 0) ∧
  (∀ e ρ ωs ωa : ℝ, 0 < e → e < ρ → 0 < ωs → 0 < ωa → ∀ tH ∈ Set.Ioo 0 (π / ωa), eccChord e ρ ωs ωa tH →
    ∀ tK ∈ Set.Ioc tH (π / ωa), appDisp (eccX e ρ ωs ωa) (eccY e ρ ωs ωa) tH tK < 0)

/-- If `EΓ : ΓZ` is not greater than the speed ratio: no line other than the diameter divides in that ratio, and
the star is never stationary or retrograde (as written; at equality the star is stationary at the perigee). -/
def c44 : Prop :=
  ∀ R r ω₁ ω₂ : ℝ, 0 < r → r < R → 0 < ω₁ → 0 < ω₂ → r / (R - r) ≤ ω₁ / ω₂ →
    (∀ Z E : Pt, dist Z E = R → ¬ ∃ H B : Pt, dist H E = r ∧ dist B E = r ∧ Sbtw ℝ Z H B ∧
      E ∉ line[ℝ, Z, H] ∧ dist H B / 2 / dist Z H = ω₁ / ω₂) ∧
    ∀ t, 0 < appRate (epiX R r ω₁ ω₂) (epiY R r ω₁ ω₂) t

/-! ## Two mean proportionals, Diocles (c45, c46, c50) -/

/-- `BA`, `AΓ` at right angles; `Θ` from the circles (centre `B`, radius `AΓ`; centre `Γ`, radius `AB`) on the far
side of `BΓ` completes the parallelogram; the circle about the midpoint of `ΘA` cuts `AB`, `AΓ` produced at `Δ`, `E`
collinear with `Θ` (mechanical: existence only). -/
def c45 : Prop :=
  ∀ A B Γ Θ : Pt, A ≠ B → A ≠ Γ → ∠ B A Γ = π / 2 → dist Θ B = dist A Γ → dist Θ Γ = dist A B →
    (line[ℝ, B, Γ]).SOppSide A Θ →
    Θ - B = Γ - A ∧ ∃ Δ E : Pt, Sbtw ℝ A B Δ ∧ Sbtw ℝ A Γ E ∧ Collinear ℝ {Δ, Θ, E} ∧
      dist (midpoint ℝ Θ A) Δ = dist (midpoint ℝ Θ A) E

def c46 : Prop :=
  ∀ A B Γ Θ Δ E : Pt, A ≠ B → A ≠ Γ → ∠ B A Γ = π / 2 → Θ - B = Γ - A → Sbtw ℝ A B Δ → Sbtw ℝ A Γ E →
    Collinear ℝ {Δ, Θ, E} → dist (midpoint ℝ Θ A) Δ = dist (midpoint ℝ Θ A) E →
    dist B A / dist Γ E = dist Γ E / dist B Δ ∧ dist Γ E / dist B Δ = dist B Δ / dist A Γ

/-- `diocles-on-burning-mirrors-cissoid-lemma`, the independent statement. -/
def c50 : Prop :=
  ∀ (O A B Γ Δ E Z H Θ : Pt) (r : ℝ), 0 < r → dist A O = r → dist B O = r → dist Γ O = r → dist Δ O = r →
    O = midpoint ℝ A B → O = midpoint ℝ Γ Δ → inner ℝ (B - A) (Δ - Γ) = 0 → dist E O = r → dist Z O = r →
    dist E B = dist B Z → E ≠ Z → Z ∉ line[ℝ, Γ, Δ] → H ∈ line[ℝ, Γ, Δ] → (∃ s : ℝ, Z - H = s • (B - A)) →
    Θ ∈ line[ℝ, Δ, E] → Θ ∈ line[ℝ, Z, H] →
    dist Γ H / dist H Z = dist Z H / dist H Δ ∧ dist Z H / dist H Δ = dist Δ H / dist H Θ

/-! ## Dionysodorus (c48, c49) -/

/-- `dionysodorus-solution-of-sphere-section-problem-c38`, the independent statement. -/
def c48 : Prop :=
  ∀ (A B : E3) (g h : ℝ), A ≠ B → 0 < g → 0 < h →
    let d := dist A B
    let p := d / 2 * h / (g + h)
    (∃ x y : ℝ, 0 < x ∧ x < d ∧ 0 < y ∧ y ^ 2 = p * (x + d / 2) ∧ (d - x) * y = d * p) ∧
    ∀ x y : ℝ, 0 < x → x < d → 0 < y → y ^ 2 = p * (x + d / 2) → (d - x) * y = d * p →
      (MeasureTheory.volume {X ∈ Metric.closedBall (midpoint ℝ A B) (d / 2) |
          inner ℝ (X - A) (B - A) ≤ x * d}).toReal /
        (MeasureTheory.volume {X ∈ Metric.closedBall (midpoint ℝ A B) (d / 2) |
          x * d ≤ inner ℝ (X - A) (B - A)}).toReal = g / h

/-- Right circular cone with apex `V`, base centre `O`, base radius `ρ`. -/
def cone (V O : E3) (ρ : ℝ) : Set E3 :=
  {X | ∃ Y : E3, inner ℝ (Y - O) (O - V) = 0 ∧ dist Y O ≤ ρ ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, X = V + s • (Y - V)}

def c49 : Prop :=
  ∀ A B M Z V O : E3, A ≠ B → Sbtw ℝ A M B → Sbtw ℝ Z A B → dist Z A = dist A B / 2 → V ≠ O →
    dist V O = dist Z M →
    MeasureTheory.volume (cone V O (dist B M)) =
      MeasureTheory.volume {X ∈ Metric.closedBall (midpoint ℝ A B) (dist A B / 2) |
        0 ≤ inner ℝ (X - M) (B - A)}

end OldestOpen.Listed.r3u23.Blind
