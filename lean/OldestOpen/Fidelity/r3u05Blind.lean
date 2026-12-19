import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u05 (blind): Euclid, *Optics* 33-58 and *Phaenomena* (preface, 1-8)

Statements only.

Conventions (not fixed by the rules):
* Optics, def. 4: what is seen under a greater angle appears greater, under equal
  angles equal.  So the apparent size of a segment `AB` seen from the eye `E` is the
  visual angle `∠ A E B` (`visAngle`); "appears equal / greater" is equality / order
  of visual angles.
* Plane figures use `Pt` from `OldestOpen.Euclid.Basic`; solid figures use
  `E3 = EuclideanSpace ℝ (Fin 3)`.  A plane in space is a point and a nonzero normal.
  A circle in space is centre `C`, normal `n`, radius `r`.  A diameter is `P`, `2C - P`.
* An eye "raised" over a circle (Optics 34-35, 58) is off the circle's plane.
* Optics 35 lemma: the "least" line is the ray from the centre through the foot `F`
  of the perpendicular from the eye; a diameter's distance from it is the acute angle
  `min (∠ P C F) (π - ∠ P C F)`.
* Optics 42: the eye moves on the ray from the meeting point `Γ` (as drawn).
* Optics 48: halving and quartering are constructions (Constructible); the general
  ratio is existence only (angle division is not a ruler-and-compass construction).
* Phaenomena: the cosmos is a sphere (centre `O`, radius `ρ`) turning uniformly about
  an axis through `O` with unit direction `u` (the visible pole is `O + ρ u`);
  the rotation by angle `θ` is `rot` built from an orthonormal frame `e1 e2 u`.
  The horizon is the fixed plane through `O` with unit upward normal `h`,
  `0 < ⟪u,h⟫ < 1`.  A point of the moving sphere at time `θ` is `rot θ P`; it is
  above the earth when its height `⟪rot θ P - O, h⟫` is positive.  It rises at `θ`
  when its height is `0` there, negative just before and positive just after; sets
  the other way round.  The greatest always-visible (arctic) circle is the parallel
  touching the horizon: `⟪X - O, u⟫ = ρ √(1 - ⟪u,h⟫²)`, radius `ρ ⟪u,h⟫`.
  The ecliptic (zodiac) is the great circle of the moving sphere with unit normal
  `e0`, `⟪e0,u⟫ = cos ε`, `0 < ε < π/2`; the tropics are the parallels it touches,
  `⟪X - O, u⟫ = ± ρ sin ε` (summer `+`).  The equator is `⟪X - O, u⟫ = 0`.
  Ecliptic longitude `λ` from an equinox `q0`: `O + ρ (cos λ q0 + sin λ s0)` with
  `s0 = (u - cos ε e0) / sin ε` (summer solstice direction).
* Phaenomena 4-5, "rises first / sets first": compared for two stars whose times
  above (resp. below) the earth overlap, the rising and the setting being the ones
  bounding those times.
* Phaenomena (pref.) on cone sections: right circular cone (one nappe, Elements XI
  def. 18, unbounded), right circular cylinder; "section of an acute-angled cone" is
  an ellipse (sum of focal distances constant).
-/

namespace OldestOpen.Listed.r3u05.Blind

open EuclideanGeometry OldestOpen.Euclid

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Optics def. 4: apparent size = visual angle at the eye. -/
noncomputable def visAngle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (E A B : V) : ℝ := ∠ A E B

/-- the plane through `C` with normal `n` -/
def InPlane (C n X : E3) : Prop := inner ℝ (X - C) n = 0

/-- circle in space: centre `C`, plane normal `n`, radius `r` -/
def OnCirc (C n : E3) (r : ℝ) (X : E3) : Prop := InPlane C n X ∧ dist X C = r

/-- the other end of the diameter through `P` -/
def anti (C P : E3) : E3 := (2 : ℝ) • C - P

/-- foot of the perpendicular from `X` on the plane `(C, n)` -/
noncomputable def foot (C n X : E3) : E3 := X - (inner ℝ (X - C) n / inner ℝ n n) • n

/-- `X - C` is not along the normal (the line `CX` is not perpendicular to the plane) -/
def NotPerp (C n X : E3) : Prop := ∀ t : ℝ, X - C ≠ t • n

/-- distance of the diameter through `P` from the least line `CF` -/
noncomputable def offLeast (C F P : E3) : ℝ := min (∠ P C F) (Real.pi - ∠ P C F)

/-! ## Optics -/

-- c01 (Prop. 33): not stated (the "amount of the cone seen" and its apparent size are undefined).

/-- c02 Prop. 34: eye on the perpendicular at the centre: all diameters appear equal. -/
def c02 : Prop :=
  ∀ (C n : E3) (r t : ℝ), n ≠ 0 → 0 < r → t ≠ 0 →
    ∀ P Q : E3, OnCirc C n r P → OnCirc C n r Q →
      visAngle (C + t • n) P (anti C P) = visAngle (C + t • n) Q (anti C Q)

/-- c03 Prop. 34, second case: line from centre to eye equal to the radius. -/
def c03 : Prop :=
  ∀ (C n Z : E3) (r : ℝ), n ≠ 0 → 0 < r → ¬ InPlane C n Z → dist Z C = r →
    ∀ P Q : E3, OnCirc C n r P → OnCirc C n r Q →
      visAngle Z P (anti C P) = visAngle Z Q (anti C Q)

/-- c04 Prop. 34, third case: diameters `ΔB`, `EΓ` with `∠ΔAZ = ∠ZAΓ`, `∠EAZ = ∠ZAB`. -/
def c04 : Prop :=
  ∀ (A n Z D E : E3) (r : ℝ), n ≠ 0 → 0 < r → ¬ InPlane A n Z → NotPerp A n Z →
    dist Z A ≠ r → OnCirc A n r D → OnCirc A n r E →
    ∠ D A Z = ∠ Z A (anti A E) → ∠ E A Z = ∠ Z A (anti A D) →
      visAngle Z D (anti A D) = visAngle Z E (anti A E)

/-- c05 Prop. 35: otherwise diameters to which the line makes unequal angles appear unequal. -/
def c05 : Prop :=
  ∀ (C n Z P Q : E3) (r : ℝ), n ≠ 0 → 0 < r → ¬ InPlane C n Z → NotPerp C n Z →
    dist Z C ≠ r → OnCirc C n r P → OnCirc C n r Q →
    ∠ P C Z ≠ ∠ Q C Z → ∠ P C Z ≠ ∠ (anti C Q) C Z →
      visAngle Z P (anti C P) ≠ visAngle Z Q (anti C Q)

/-- c06 Prop. 35 lemma: the line towards the foot makes the least angle with the line
to the eye. -/
def c06 : Prop :=
  ∀ (A n B : E3), n ≠ 0 → ¬ InPlane A n B → foot A n B ≠ A →
    ∀ X : E3, InPlane A n X → X ≠ A → ∠ (foot A n B) A X ≠ 0 →
      ∠ (foot A n B) A B < ∠ X A B

/-- c07 Prop. 35 lemma, corollary: farther gives greater; greatest is the continuation;
equally distant on either side give equal angles. -/
def c07 : Prop :=
  ∀ (A n B : E3), n ≠ 0 → ¬ InPlane A n B → foot A n B ≠ A →
    (∀ X Y : E3, InPlane A n X → InPlane A n Y → X ≠ A → Y ≠ A →
      ∠ (foot A n B) A X < ∠ (foot A n B) A Y → ∠ X A B < ∠ Y A B) ∧
    (∀ X : E3, InPlane A n X → X ≠ A → ∠ (anti A (foot A n B)) A X ≠ 0 →
      ∠ X A B < ∠ (anti A (foot A n B)) A B) ∧
    (∀ X Y : E3, InPlane A n X → InPlane A n Y → X ≠ A → Y ≠ A →
      ∠ (foot A n B) A X = ∠ (foot A n B) A Y → ∠ X A B = ∠ Y A B)

/-- c08 Prop. 35, eye-to-centre greater than the radius. `Γ` is an end of the diameter
perpendicular to `EZ`; `A₀` the end of the diameter along the least line. -/
def c08 : Prop :=
  ∀ (Z n E : E3) (r : ℝ), n ≠ 0 → 0 < r → ¬ InPlane Z n E → NotPerp Z n E → r < dist E Z →
    let F := foot Z n E
    (∀ G P : E3, OnCirc Z n r G → inner ℝ (G - Z) (E - Z) = 0 → OnCirc Z n r P →
        P ≠ G → P ≠ anti Z G → visAngle E P (anti Z P) < visAngle E G (anti Z G)) ∧
    (∀ A₀ P : E3, OnCirc Z n r A₀ → ∠ A₀ Z F = 0 → OnCirc Z n r P →
        P ≠ A₀ → P ≠ anti Z A₀ → visAngle E A₀ (anti Z A₀) < visAngle E P (anti Z P)) ∧
    (∀ P Q : E3, OnCirc Z n r P → OnCirc Z n r Q →
        offLeast Z F P < offLeast Z F Q → visAngle E P (anti Z P) < visAngle E Q (anti Z Q)) ∧
    (∀ P Q : E3, OnCirc Z n r P → OnCirc Z n r Q →
        (visAngle E P (anti Z P) = visAngle E Q (anti Z Q) ↔ offLeast Z F P = offLeast Z F Q))

/-- c09 Prop. 35, eye-to-centre less than the radius: everything reversed. -/
def c09 : Prop :=
  ∀ (Z n E : E3) (r : ℝ), n ≠ 0 → 0 < r → ¬ InPlane Z n E → NotPerp Z n E → dist E Z < r →
    let F := foot Z n E
    (∀ G P : E3, OnCirc Z n r G → inner ℝ (G - Z) (E - Z) = 0 → OnCirc Z n r P →
        P ≠ G → P ≠ anti Z G → visAngle E G (anti Z G) < visAngle E P (anti Z P)) ∧
    (∀ A₀ P : E3, OnCirc Z n r A₀ → ∠ A₀ Z F = 0 → OnCirc Z n r P →
        P ≠ A₀ → P ≠ anti Z A₀ → visAngle E P (anti Z P) < visAngle E A₀ (anti Z A₀)) ∧
    (∀ P Q : E3, OnCirc Z n r P → OnCirc Z n r Q →
        offLeast Z F P < offLeast Z F Q → visAngle E Q (anti Z Q) < visAngle E P (anti Z P))

/-- c10 Prop. 36: a wheel (circle) appears sometimes circular (all diameters equal),
sometimes distorted (some diameters unequal). -/
def c10 : Prop :=
  ∀ (C n : E3) (r : ℝ), n ≠ 0 → 0 < r →
    (∃ E : E3, ¬ InPlane C n E ∧ ∀ P Q, OnCirc C n r P → OnCirc C n r Q →
        visAngle E P (anti C P) = visAngle E Q (anti C Q)) ∧
    (∃ E P Q : E3, ¬ InPlane C n E ∧ OnCirc C n r P ∧ OnCirc C n r Q ∧
        visAngle E P (anti C P) ≠ visAngle E Q (anti C Q))

/-- c11 Prop. 37: eye `A` fixed on the circle through `A, B, Γ`; the object moved as an
equal chord of that circle (eye on the corresponding arc) appears equal; likewise with
the eye at the centre. -/
def c11 : Prop :=
  ∀ (A B Γ O : Pt), ¬ Collinear ℝ {A, B, Γ} → dist A O = dist B O → dist Γ O = dist B O →
    (∀ D E : Pt, dist D O = dist B O → dist E O = dist B O → dist D E = dist B Γ →
      A ≠ D → A ≠ E →
      ((line[ℝ, B, Γ]).SSameSide A O ↔ (line[ℝ, D, E]).SSameSide A O) →
        visAngle A D E = visAngle A B Γ) ∧
    (∀ D E : Pt, dist D O = dist B O → dist E O = dist B O → dist D E = dist B Γ →
        visAngle O D E = visAngle O B Γ)

/-- c12 Prop. 38: object fixed, eye moved on the arc of the segment through it. -/
def c12 : Prop :=
  ∀ (B Γ Z O : Pt), ¬ Collinear ℝ {B, Γ, Z} → dist B O = dist Z O → dist Γ O = dist Z O →
    ∀ D : Pt, dist D O = dist Z O → (line[ℝ, B, Γ]).SSameSide D Z →
      visAngle D B Γ = visAngle Z B Γ

/-- c13 Prop. 39: magnitude perpendicular to the plane, eye in the plane, moved round a
circle centred at the eye parallel to itself; and eye on the perpendicular at the centre,
magnitude parallel to it. -/
def c13 : Prop :=
  ∀ (Γ n B : E3) (s : ℝ), n ≠ 0 → s ≠ 0 → InPlane Γ n B → B ≠ Γ →
    (∀ B' : E3, InPlane Γ n B' → dist B' Γ = dist B Γ →
        visAngle Γ (B' + s • n) B' = visAngle Γ (B + s • n) B) ∧
    (∀ t : ℝ, t ≠ 0 → ∀ B' : E3, InPlane Γ n B' → dist B' Γ = dist B Γ →
        visAngle (Γ + t • n) (B' + s • n) B' = visAngle (Γ + t • n) (B + s • n) B)

/-- the object `D, D + v` of Optics 40 seen from the centre `E` -/
noncomputable def f40 (E v D : E3) : ℝ := visAngle E D (D + v)

/-- c14 Prop. 40: not perpendicular, equal to the radius, moved round the circle parallel
to itself, eye at the centre: sometimes equal to itself, sometimes unequal. -/
def c14 : Prop :=
  ∀ (E n v : E3) (r : ℝ), n ≠ 0 → 0 < r → ‖v‖ = r → inner ℝ v n ≠ 0 → (∀ t : ℝ, v ≠ t • n) →
    (∃ D₁ D₂ : E3, OnCirc E n r D₁ ∧ OnCirc E n r D₂ ∧ D₁ ≠ D₂ ∧ f40 E v D₁ = f40 E v D₂) ∧
    (∃ D₁ D₂ : E3, OnCirc E n r D₁ ∧ OnCirc E n r D₂ ∧ f40 E v D₁ ≠ f40 E v D₂)

/-- c15 Prop. 40 corollary: least at `A` (where `EH` meets the circle, `H` the foot from
`Γ = E + v`), greatest at the opposite point, equal at points equally distant from `A`. -/
def c15 : Prop :=
  ∀ (E n v : E3) (r : ℝ), n ≠ 0 → 0 < r → ‖v‖ = r → inner ℝ v n ≠ 0 → (∀ t : ℝ, v ≠ t • n) →
    ∀ A : E3, OnCirc E n r A → ∠ A E (foot E n (E + v)) = 0 →
      (∀ D : E3, OnCirc E n r D → D ≠ A → f40 E v A < f40 E v D) ∧
      (∀ D : E3, OnCirc E n r D → D ≠ anti E A → f40 E v D < f40 E v (anti E A)) ∧
      (∀ D D' : E3, OnCirc E n r D → OnCirc E n r D' → dist D A = dist D' A →
        f40 E v D = f40 E v D')

/-- c16 Prop. 41: magnitude perpendicular to the plane, eye on a circle about its foot. -/
def c16 : Prop :=
  ∀ (B n : E3) (s ρ : ℝ), n ≠ 0 → s ≠ 0 → 0 < ρ →
    ∀ E E' : E3, OnCirc B n ρ E → OnCirc B n ρ E' →
      visAngle E (B + s • n) B = visAngle E' (B + s • n) B

/-- the ray from `Γ` through `Δ`, without `Γ` -/
def OnRay (Γ Δ P : Pt) : Prop := ∃ t : ℝ, 0 < t ∧ P = Γ + t • (Δ - Γ)

/-- c17 Prop. 42: eye moved on an oblique line meeting `BA` produced at `Γ`: the object
appears sometimes equal, sometimes unequal. -/
def c17 : Prop :=
  ∀ (A B Γ Δ : Pt), Sbtw ℝ B A Γ → Δ ∉ line[ℝ, A, B] → ∠ A Γ Δ ≠ Real.pi / 2 →
    (∃ P Q : Pt, OnRay Γ Δ P ∧ OnRay Γ Δ Q ∧ P ≠ Q ∧ visAngle P A B = visAngle Q A B) ∧
    (∃ P Q : Pt, OnRay Γ Δ P ∧ OnRay Γ Δ Q ∧ visAngle P A B ≠ visAngle Q A B)

/-- c18 Prop. 42: greatest at `E` with `ΓE` the mean proportional of `ΓB, ΓA`; greater
the nearer to `E`; equal at points on one circle through `A, B`. -/
def c18 : Prop :=
  ∀ (A B Γ Δ E : Pt), Sbtw ℝ B A Γ → Δ ∉ line[ℝ, A, B] → ∠ A Γ Δ ≠ Real.pi / 2 →
    OnRay Γ Δ E → dist Γ E ^ 2 = dist Γ B * dist Γ A →
    (∀ P : Pt, OnRay Γ Δ P → P ≠ E → visAngle P A B < visAngle E A B) ∧
    (∀ P Q : Pt, OnRay Γ Δ P → OnRay Γ Δ Q → Wbtw ℝ E P Q → P ≠ Q →
        visAngle Q A B < visAngle P A B) ∧
    (∀ P Q c : Pt, OnRay Γ Δ P → OnRay Γ Δ Q → P ≠ Q →
        dist A c = dist B c → dist P c = dist B c → dist Q c = dist B c →
        visAngle P A B = visAngle Q A B)

/-- c19 Prop. 43: line parallel to the magnitude through `Z` on the perpendicular from
its midpoint: greatest at `Z`, equal from points equally distant from `Z`; hence
sometimes equal, sometimes unequal. -/
def c19 : Prop :=
  ∀ (A B Z : Pt), A ≠ B → Z ≠ midpoint ℝ A B → inner ℝ (Z - midpoint ℝ A B) (B - A) = 0 →
    (∀ t : ℝ, t ≠ 0 → visAngle (Z + t • (B - A)) A B < visAngle Z A B) ∧
    (∀ s t : ℝ, |s| = |t| → visAngle (Z + s • (B - A)) A B = visAngle (Z + t • (B - A)) A B) ∧
    (∃ s t : ℝ, s ≠ t ∧ visAngle (Z + s • (B - A)) A B = visAngle (Z + t • (B - A)) A B) ∧
    (∃ s t : ℝ, visAngle (Z + s • (B - A)) A B ≠ visAngle (Z + t • (B - A)) A B)

/-- c20 Prop. 44: equal adjacent `AB, BΓ`: equal from the perpendicular at `B`, unequal
from elsewhere (off the line). -/
def c20 : Prop :=
  ∀ (A B Γ : Pt), A ≠ Γ → B = midpoint ℝ A Γ →
    (∀ E : Pt, E ≠ B → inner ℝ (E - B) (Γ - A) = 0 → visAngle E A B = visAngle E B Γ) ∧
    (∀ E : Pt, E ∉ line[ℝ, A, Γ] → inner ℝ (E - B) (Γ - A) ≠ 0 →
        visAngle E A B ≠ visAngle E B Γ)

/-- c21 Prop. 44 alt.: on `ΓΔ = BΓ` a segment greater than a semicircle (holding an acute
angle) can be drawn and it cuts the semicircle on `BΓ`; from the common point `BΓ`
appears greater than `ΓΔ`. -/
def c21 : Prop :=
  ∀ (B Γ Δ : Pt), B ≠ Δ → Γ = midpoint ℝ B Δ → ∀ α : ℝ, 0 < α → α < Real.pi / 2 →
    (∃ Z : Pt, Z ∉ line[ℝ, B, Δ] ∧ ∠ B Z Γ = Real.pi / 2 ∧ ∠ Γ Z Δ = α) ∧
    (∀ Z : Pt, Z ∉ line[ℝ, B, Δ] → ∠ B Z Γ = Real.pi / 2 → ∠ Γ Z Δ = α →
        visAngle Z Γ Δ < visAngle Z B Γ)

/-- c22 Prop. 45: unequal adjacent magnitudes appear equal from the meeting point of
similar segments (greater than semicircles) on them. -/
def c22 : Prop :=
  ∀ (B Γ Δ : Pt), Sbtw ℝ B Γ Δ → dist Γ Δ < dist B Γ → ∀ α : ℝ, 0 < α → α < Real.pi / 2 →
    ∃ Z : Pt, Z ∉ line[ℝ, B, Δ] ∧ ∠ B Z Γ = α ∧ ∠ Γ Z Δ = α

/-- c23 Prop. 46: equal magnitudes perpendicular to the plane appear equal from points of
the plane equidistant from their feet, and the nearer appears greater otherwise. -/
def c23 : Prop :=
  ∀ (O n B Δ : E3) (s t : ℝ), n ≠ 0 → InPlane O n B → InPlane O n Δ → B ≠ Δ →
    s ≠ 0 → |s| = |t| →
    (∀ Z : E3, InPlane O n Z → Z ≠ B → Z ≠ Δ → dist Z B = dist Z Δ →
        visAngle Z (B + s • n) B = visAngle Z (Δ + t • n) Δ) ∧
    (∀ Z : E3, InPlane O n Z → Z ≠ B → Z ≠ Δ → dist Z Δ < dist Z B →
        visAngle Z (B + s • n) B < visAngle Z (Δ + t • n) Δ)

/-- c24 Prop. 47: unequal adjacent `BΓ > ΓΔ`: from points of the semicircles on `BΔ`,
`BΓ`, `ΓΔ` the whole appears equal to each part. -/
def c24 : Prop :=
  ∀ (B Γ Δ : Pt), Sbtw ℝ B Γ Δ → dist Γ Δ < dist B Γ →
    (∃ X Y W : Pt, X ∉ line[ℝ, B, Δ] ∧ Y ∉ line[ℝ, B, Δ] ∧ W ∉ line[ℝ, B, Δ] ∧
      visAngle X B Δ = visAngle Y B Γ ∧ visAngle X B Δ = visAngle W Γ Δ) ∧
    (∀ X Y W : Pt, X ∉ line[ℝ, B, Δ] → Y ∉ line[ℝ, B, Δ] → W ∉ line[ℝ, B, Δ] →
      dist X (midpoint ℝ B Δ) = dist B Δ / 2 → dist Y (midpoint ℝ B Γ) = dist B Γ / 2 →
      dist W (midpoint ℝ Γ Δ) = dist Γ Δ / 2 →
        visAngle X B Δ = visAngle Y B Γ ∧ visAngle X B Δ = visAngle W Γ Δ)

/-- c25 Prop. 48: places from which an equal magnitude appears half, a quarter, or in the
ratio in which the angle is divided. -/
def c25 : Prop :=
  ∀ (A Z B Γ : Pt), A ≠ Z → dist A Z = dist B Γ →
    (∃ K D : Pt, Constructible {A, Z, B, Γ} K ∧ Constructible {A, Z, B, Γ} D ∧
      K ∉ line[ℝ, A, Z] ∧ D ∉ line[ℝ, B, Γ] ∧ visAngle D B Γ = visAngle K A Z / 2) ∧
    (∃ K D : Pt, Constructible {A, Z, B, Γ} K ∧ Constructible {A, Z, B, Γ} D ∧
      K ∉ line[ℝ, A, Z] ∧ D ∉ line[ℝ, B, Γ] ∧ visAngle D B Γ = visAngle K A Z / 4) ∧
    (∀ q : ℝ, 0 < q → q < 1 → ∃ K D : Pt, K ∉ line[ℝ, A, Z] ∧ D ∉ line[ℝ, B, Γ] ∧
      visAngle D B Γ = q * visAngle K A Z)

/-- c26 Prop. 49: from the centre of a circle through `AB` (not a diameter) `AB` appears
double what it appears from the circumference; and generally in any given ratio. -/
def c26 : Prop :=
  ∀ (A B : Pt), A ≠ B →
    (∀ C E : Pt, dist C A = dist C B → C ∉ line[ℝ, A, B] → dist E C = dist A C →
      (line[ℝ, A, B]).SSameSide E C → visAngle C A B = 2 * visAngle E A B) ∧
    (∀ q : ℝ, 0 < q → ∃ P Q : Pt, P ∉ line[ℝ, A, B] ∧ Q ∉ line[ℝ, A, B] ∧
      visAngle P A B = q * visAngle Q A B)

/-- c27 Prop. 53: the eye moved nearer (inside the triangle of rays) sees the object larger. -/
def c27 : Prop :=
  ∀ (Z B Γ : Pt), ¬ Collinear ℝ {Z, B, Γ} → ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    a + b + c = 1 → visAngle Z B Γ < visAngle (a • Z + b • B + c • Γ) B Γ

-- c28 (Prop. 54): not stated (apparent speed and the motions compared are not fixed).

/-- c29 Prop. 58: eye on the perpendicular at the meeting of a square's diagonals. -/
def c29 : Prop :=
  ∀ (E a b n : E3) (t : ℝ), a ≠ 0 → ‖a‖ = ‖b‖ → inner ℝ a b = 0 → n ≠ 0 →
    inner ℝ a n = 0 → inner ℝ b n = 0 → t ≠ 0 →
    let Z := E + t • n
    (visAngle Z (E + a) (E + b) = visAngle Z (E + b) (E - a) ∧
      visAngle Z (E + b) (E - a) = visAngle Z (E - a) (E - b) ∧
      visAngle Z (E - a) (E - b) = visAngle Z (E - b) (E + a)) ∧
    visAngle Z (E + a) (E - a) = visAngle Z (E + b) (E - b)

/-- c30 Prop. 58 addendum: otherwise the diagonals appear unequal. -/
def c30 : Prop :=
  ∀ (E a b n Z : E3), a ≠ 0 → ‖a‖ = ‖b‖ → inner ℝ a b = 0 → n ≠ 0 →
    inner ℝ a n = 0 → inner ℝ b n = 0 → ¬ InPlane E n Z → NotPerp E n Z → dist Z E ≠ ‖a‖ →
    ∠ (E + a) E Z ≠ ∠ (E + b) E Z → ∠ (E + a) E Z ≠ ∠ (E - b) E Z →
      visAngle Z (E + a) (E - a) ≠ visAngle Z (E + b) (E - b)

/-! ## Phaenomena -/

/-- orthonormal frame -/
def Frame (e1 e2 u : E3) : Prop :=
  inner ℝ e1 e1 = (1 : ℝ) ∧ inner ℝ e2 e2 = (1 : ℝ) ∧ inner ℝ u u = (1 : ℝ) ∧
    inner ℝ e1 e2 = (0 : ℝ) ∧ inner ℝ e1 u = (0 : ℝ) ∧ inner ℝ e2 u = (0 : ℝ)

/-- rotation of vectors by `θ` about `u` -/
noncomputable def rotV (e1 e2 u : E3) (θ : ℝ) (v : E3) : E3 :=
  (Real.cos θ * inner ℝ v e1 - Real.sin θ * inner ℝ v e2) • e1 +
    (Real.sin θ * inner ℝ v e1 + Real.cos θ * inner ℝ v e2) • e2 + (inner ℝ v u) • u

/-- the celestial sphere with its axis and horizon -/
structure Sky where
  O : E3
  ρ : ℝ
  e1 : E3
  e2 : E3
  u : E3
  h : E3
  hρ : 0 < ρ
  frame : Frame e1 e2 u
  hh : inner ℝ h h = (1 : ℝ)
  oblique : 0 < (inner ℝ u h : ℝ) ∧ (inner ℝ u h : ℝ) < 1

namespace Sky
variable (S : Sky)

noncomputable def rot (θ : ℝ) (X : E3) : E3 := S.O + rotV S.e1 S.e2 S.u θ (X - S.O)
def OnSphere (X : E3) : Prop := dist X S.O = S.ρ
noncomputable def height (P : E3) (θ : ℝ) : ℝ := inner ℝ (S.rot θ P - S.O) S.h
def RisesAt (P : E3) (θ : ℝ) : Prop :=
  S.height P θ = 0 ∧ ∃ δ > 0, (∀ s ∈ Set.Ioo (θ - δ) θ, S.height P s < 0) ∧
    (∀ s ∈ Set.Ioo θ (θ + δ), 0 < S.height P s)
def SetsAt (P : E3) (θ : ℝ) : Prop :=
  S.height P θ = 0 ∧ ∃ δ > 0, (∀ s ∈ Set.Ioo (θ - δ) θ, 0 < S.height P s) ∧
    (∀ s ∈ Set.Ioo θ (θ + δ), S.height P s < 0)
def UpOn (P : E3) (I : Set ℝ) : Prop := ∀ s ∈ I, 0 < S.height P s
def DownOn (P : E3) (I : Set ℝ) : Prop := ∀ s ∈ I, S.height P s < 0
/-- the greatest always-visible circle -/
def Arctic (X : E3) : Prop :=
  S.OnSphere X ∧ inner ℝ (X - S.O) S.u = S.ρ * Real.sqrt (1 - (inner ℝ S.u S.h) ^ 2)
/-- great circle of the moving sphere with normal `g` (position at time 0) -/
def OnGreat (g X : E3) : Prop := S.OnSphere X ∧ inner ℝ (X - S.O) g = (0 : ℝ)
def RisePlace (X Y : E3) : Prop := ∃ a, S.RisesAt X a ∧ Y = S.rot a X
def SetPlace (X Y : E3) : Prop := ∃ a, S.SetsAt X a ∧ Y = S.rot a X
/-- ecliptic point of longitude `l` (equinox `q0`, obliquity `ε`, normal `e0`) -/
noncomputable def ecl (e0 q0 : E3) (ε l : ℝ) : E3 :=
  S.O + S.ρ • (Real.cos l • q0 + Real.sin l • ((Real.sin ε)⁻¹ • (S.u - Real.cos ε • e0)))
end Sky

/-- ecliptic data: unit normal `e0` at angle `ε` from the axis, equinox `q0` -/
def EclData (S : Sky) (e0 q0 : E3) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < Real.pi / 2 ∧ inner ℝ e0 e0 = (1 : ℝ) ∧ inner ℝ e0 S.u = Real.cos ε ∧
    inner ℝ q0 q0 = (1 : ℝ) ∧ inner ℝ q0 e0 = (0 : ℝ) ∧ inner ℝ q0 S.u = (0 : ℝ)

-- c31-c34 (pref.): not stated (observations of the sky).

/-- c35 pref.: a cone or a cylinder cut by a plane not parallel to the base gives a
section of an acute-angled cone (an ellipse). -/
def c35 : Prop :=
  (∀ (V a P₀ m : E3) (β : ℝ), ‖a‖ = 1 → 0 < β → β < Real.pi / 2 → m ≠ 0 →
    (∀ t : ℝ, m ≠ t • a) → ¬ InPlane P₀ m V →
    let sec := {X : E3 | InPlane P₀ m X ∧ inner ℝ (X - V) a = ‖X - V‖ * Real.cos β}
    sec.Nontrivial →
      ∃ F₁ F₂ : E3, ∃ L : ℝ, dist F₁ F₂ < L ∧
        sec = {X : E3 | InPlane P₀ m X ∧ dist X F₁ + dist X F₂ = L}) ∧
  (∀ (Q a P₀ m : E3) (R : ℝ), ‖a‖ = 1 → 0 < R → m ≠ 0 → (∀ t : ℝ, m ≠ t • a) →
    let sec := {X : E3 | InPlane P₀ m X ∧ ‖(X - Q) - (inner ℝ (X - Q) a) • a‖ = R}
    sec.Nontrivial →
      ∃ F₁ F₂ : E3, ∃ L : ℝ, dist F₁ F₂ < L ∧
        sec = {X : E3 | InPlane P₀ m X ∧ dist X F₁ + dist X F₂ = L})

/-- c36 pref.: a sphere cut by a plane gives a circle. -/
def c36 : Prop :=
  ∀ (O P₀ m : E3) (ρ : ℝ), 0 < ρ → m ≠ 0 →
    {X : E3 | dist X O = ρ ∧ InPlane P₀ m X}.Nontrivial →
      ∃ C : E3, ∃ r : ℝ, 0 < r ∧ InPlane P₀ m C ∧
        {X : E3 | dist X O = ρ ∧ InPlane P₀ m X} = {X : E3 | OnCirc C m r X}

-- c37 (pref.): not stated (physical; its mathematics is c39).

/-- c38 pref.: a sphere turning uniformly about its axis: all points describe similar
arcs of their parallels in equal times (equal chord-to-radius ratios). -/
def c38 : Prop :=
  ∀ (O e1 e2 u : E3) (ρ θ : ℝ), Frame e1 e2 u → 0 < ρ →
    ∀ P Q : E3, dist P O = ρ → dist Q O = ρ →
      let d := fun X : E3 => ‖(X - O) - (inner ℝ (X - O) u) • u‖
      d P ≠ 0 → d Q ≠ 0 →
        dist P (O + rotV e1 e2 u θ (P - O)) / d P = dist Q (O + rotV e1 e2 u θ (Q - O)) / d Q

/-- a circle lying on the sphere `(O, ρ)` -/
def CircOnSphere (O : E3) (ρ : ℝ) (C m : E3) (r : ℝ) : Prop :=
  m ≠ 0 ∧ 0 < r ∧ ∀ X, OnCirc C m r X → dist X O = ρ

/-- c39 pref.: two circles on a sphere which bisect each other are great circles. -/
def c39 : Prop :=
  ∀ (O C₁ m₁ C₂ m₂ X : E3) (ρ r₁ r₂ : ℝ), 0 < ρ →
    CircOnSphere O ρ C₁ m₁ r₁ → CircOnSphere O ρ C₂ m₂ r₂ →
    OnCirc C₁ m₁ r₁ X → OnCirc C₂ m₂ r₂ X → anti C₁ X = anti C₂ X →
    OnCirc C₂ m₂ r₂ (anti C₁ X) →
      C₁ = O ∧ C₂ = O

-- c40 (pref.): not stated (physical; its mathematics is c41).

/-- c41 pref.: a fixed circle always bisecting a great circle carried round is great. -/
def c41 : Prop :=
  ∀ (S : Sky) (C m g : E3) (r : ℝ), CircOnSphere S.O S.ρ C m r → g ≠ 0 →
    (∀ θ : ℝ, ∃ X : E3, S.OnGreat g X ∧ OnCirc C m r (S.rot θ X) ∧
        OnCirc C m r (S.rot θ (anti S.O X))) →
      C = S.O

-- c42 (Prop. 1): not stated (physical).

/-- c43 Prop. 2: in one revolution a circle through the poles is twice perpendicular to
the horizon; the ecliptic twice perpendicular to the meridian, and to the horizon never,
once or twice according as the zenith is between the summer tropic and the visible pole,
on a tropic, or between the tropics. -/
def c43 : Prop :=
  ∀ (S : Sky) (p₀ e0 q0 mN : E3) (ε : ℝ), EclData S e0 q0 ε →
    let N := fun (x : E3) => {θ : ℝ | θ ∈ Set.Ico 0 (2 * Real.pi) ∧
      inner ℝ (rotV S.e1 S.e2 S.u θ x) S.h = (0 : ℝ)}
    (p₀ ≠ 0 → inner ℝ p₀ S.u = (0 : ℝ) → (N p₀).ncard = 2) ∧
    (mN ≠ 0 → inner ℝ mN S.u = (0 : ℝ) → inner ℝ mN S.h = (0 : ℝ) →
      {θ : ℝ | θ ∈ Set.Ico 0 (2 * Real.pi) ∧
        inner ℝ (rotV S.e1 S.e2 S.u θ e0) mN = (0 : ℝ)}.ncard = 2) ∧
    (Real.sin ε < inner ℝ S.u S.h → (N e0).ncard = 0) ∧
    ((inner ℝ S.u S.h = Real.sin ε ∨ inner ℝ S.u S.h = -Real.sin ε) → (N e0).ncard = 1) ∧
    (-Real.sin ε < inner ℝ S.u S.h → inner ℝ S.u S.h < Real.sin ε → (N e0).ncard = 2)

/-- c44 Prop. 3: a star that rises and sets always rises (sets) at the same point. -/
def c44 : Prop :=
  ∀ (S : Sky) (P : E3), S.OnSphere P →
    (∀ a b, S.RisesAt P a → S.RisesAt P b → S.rot a P = S.rot b P) ∧
    (∀ a b, S.SetsAt P a → S.SetsAt P b → S.rot a P = S.rot b P)

/-- c45 Prop. 4: on a great circle neither cutting nor touching the greatest always-visible
circle, the star rising first sets first, the star setting first rises first. -/
def c45 : Prop :=
  ∀ (S : Sky) (g : E3), g ≠ 0 → (∀ X, S.OnGreat g X → ¬ S.Arctic X) →
    ∀ P Q : E3, S.OnGreat g P → S.OnGreat g Q →
      (∀ a b c d : ℝ, S.RisesAt P a → S.RisesAt Q b → S.SetsAt P c → S.SetsAt Q d →
        S.UpOn P (Set.Ioo a c) → S.UpOn Q (Set.Ioo b d) → a < b → b < c → c < d) ∧
      (∀ a b c d : ℝ, S.SetsAt P a → S.SetsAt Q b → S.RisesAt P c → S.RisesAt Q d →
        S.DownOn P (Set.Ioo a c) → S.DownOn Q (Set.Ioo b d) → a < b → b < c → c < d)

/-- c46 Prop. 5: on a great circle cutting the greatest always-visible circle, the more
northern star rises earlier and sets later. -/
def c46 : Prop :=
  ∀ (S : Sky) (g : E3), g ≠ 0 →
    (∃ X Y, X ≠ Y ∧ S.OnGreat g X ∧ S.Arctic X ∧ S.OnGreat g Y ∧ S.Arctic Y) →
    ∀ P Q : E3, S.OnGreat g P → S.OnGreat g Q →
      inner ℝ (Q - S.O) S.u < (inner ℝ (P - S.O) S.u : ℝ) →
      ∀ a b c d : ℝ, S.RisesAt P a → S.RisesAt Q b → S.SetsAt P c → S.SetsAt Q d →
        S.UpOn P (Set.Ioo a c) → S.UpOn Q (Set.Ioo b d) → max a b < min c d →
          a < b ∧ d < c

/-- c47 Prop. 6: diametrically opposite points of the zodiac (and of the equator) rise and
set in conjunction. -/
def c47 : Prop :=
  ∀ (S : Sky) (e0 q0 P : E3) (ε : ℝ), EclData S e0 q0 ε →
    (S.OnGreat e0 P ∨ S.OnGreat S.u P) →
      ∀ θ : ℝ, (S.RisesAt P θ ↔ S.SetsAt (anti S.O P) θ) ∧
        (S.SetsAt P θ ↔ S.RisesAt (anti S.O P) θ)

/-- c48 Prop. 7: if the greatest always-visible circle is not greater than the tropic, the
zodiac rises (sets) over the whole stretch of the horizon between the tropics; when its
rising point moves south its setting point moves north, and conversely. -/
def c48 : Prop :=
  ∀ (S : Sky) (e0 q0 : E3) (ε : ℝ), EclData S e0 q0 ε → inner ℝ S.u S.h ≤ Real.cos ε →
    {Y | ∃ X, S.OnGreat e0 X ∧ S.RisePlace X Y} =
      {Y | (∃ X, S.RisePlace X Y) ∧ |inner ℝ (Y - S.O) S.u| ≤ S.ρ * Real.sin ε} ∧
    {Y | ∃ X, S.OnGreat e0 X ∧ S.SetPlace X Y} =
      {Y | (∃ X, S.SetPlace X Y) ∧ |inner ℝ (Y - S.O) S.u| ≤ S.ρ * Real.sin ε} ∧
    ∀ (t₁ t₂ : ℝ) (X₁ X₂ W₁ W₂ : E3), S.OnGreat e0 X₁ → S.OnGreat e0 X₂ →
      S.OnGreat e0 W₁ → S.OnGreat e0 W₂ → S.RisesAt X₁ t₁ → S.RisesAt X₂ t₂ →
      S.SetsAt W₁ t₁ → S.SetsAt W₂ t₂ →
      (inner ℝ (S.rot t₂ X₂ - S.O) S.u < (inner ℝ (S.rot t₁ X₁ - S.O) S.u : ℝ) ↔
        inner ℝ (S.rot t₁ W₁ - S.O) S.u < (inner ℝ (S.rot t₂ W₂ - S.O) S.u : ℝ))

/-- c49 Prop. 7: the zodiac is most upright when the summer solstice is at the midpoint of
the tropic's arc above the earth, lowest at the midpoint below, more inclined the farther
from the upper midpoint, equally inclined when equidistant. -/
def c49 : Prop :=
  ∀ (S : Sky) (e0 q0 : E3) (ε : ℝ), EclData S e0 q0 ε →
    let upr := fun θ : ℝ => Real.arccos |inner ℝ (rotV S.e1 S.e2 S.u θ e0) S.h|
    let sol := fun θ : ℝ => S.rot θ (S.ecl e0 q0 ε (Real.pi / 2))
    let Trop := fun X : E3 => S.OnSphere X ∧ inner ℝ (X - S.O) S.u = S.ρ * Real.sin ε
    ∀ Mt Mb : E3, Trop Mt → (∀ Y, Trop Y → S.height Y 0 ≤ S.height Mt 0) →
      Trop Mb → (∀ Y, Trop Y → S.height Mb 0 ≤ S.height Y 0) →
      (∀ θ θ' : ℝ, sol θ = Mt → upr θ' ≤ upr θ) ∧
      (∀ θ θ' : ℝ, sol θ = Mb → upr θ ≤ upr θ') ∧
      (∀ θ θ' : ℝ, dist (sol θ) Mt < dist (sol θ') Mt → upr θ' < upr θ) ∧
      (∀ θ θ' : ℝ, dist (sol θ) Mt = dist (sol θ') Mt → upr θ = upr θ')

/-- class of sign `k` (30° from longitude `30k`): 0 next to the equator, 1 next, 2 at the
tropics -/
def signClass (k : ℕ) : ℕ :=
  if k = 0 ∨ k = 5 ∨ k = 6 ∨ k = 11 then 0 else if k = 1 ∨ k = 4 ∨ k = 7 ∨ k = 10 then 1 else 2

/-- c50 Prop. 8: the signs rise and set in unequal arcs of the horizon: greatest next to
the equator, smaller the next, least at the tropics; equal when equidistant from the
equator. -/
def c50 : Prop :=
  ∀ (S : Sky) (e0 q0 : E3) (ε : ℝ), EclData S e0 q0 ε → inner ℝ S.u S.h < Real.cos ε →
    let L := fun k : ℕ => S.ecl e0 q0 ε (k * (Real.pi / 6))
    let RA := fun (k : ℕ) (w : ℝ) => ∃ Y₁ Y₂, S.RisePlace (L k) Y₁ ∧
      S.RisePlace (L (k + 1)) Y₂ ∧ w = ∠ Y₁ S.O Y₂
    let SA := fun (k : ℕ) (w : ℝ) => ∃ Y₁ Y₂, S.SetPlace (L k) Y₁ ∧
      S.SetPlace (L (k + 1)) Y₂ ∧ w = ∠ Y₁ S.O Y₂
    (∀ k < 12, (∃ w, RA k w) ∧ ∃ w, SA k w) ∧
    ∀ i < 12, ∀ j < 12, ∀ wi wj : ℝ,
      ((RA i wi ∧ RA j wj) ∨ (SA i wi ∧ SA j wj)) →
        (signClass i = signClass j → wi = wj) ∧ (signClass i < signClass j → wj < wi)

end OldestOpen.Listed.r3u05.Blind
