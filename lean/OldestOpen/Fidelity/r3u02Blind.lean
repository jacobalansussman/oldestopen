import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Euclid, *Elements* XI.20 – XIII.3 (unit r3u02), independent statements

Conventions (not fixed by the rules):
* Space is `E3 := EuclideanSpace ℝ (Fin 3)`; volume is Lebesgue measure `vol`, the area of a figure lying in a
  plane of space is 2-dimensional Hausdorff measure `ar2`. Plane figures (c03, c05, c24, c25, c43) use the
  plane `Pt`, `area` and `Constructible` of `OldestOpen.Euclid.Basic`.
* Constructions in space (c04, c08, c09, c44) assert only that the points exist (there is no spatial
  `Constructible`).
* Solid angle (XI def. 11): a vertex `V` and points `P i` on its edges, taken in order around it; a solid angle
  of three plane angles is four affinely independent points. A many-faced solid angle is convex: each face plane
  has all other edges strictly on one side (Euclid's proof of XI.21 assumes this).
* Parallelepiped (XI def. / XI.24): `par O u v w` with linearly independent edges `u v w`; its base is the face
  spanned by `u, v`, its height the distance of `w` from the span of `u, v`. Similar parallelepipeds (XI def. 9):
  corresponding edges in one ratio and corresponding angles between edges equal; the first named edge
  corresponds to the first.
* Prism (XI def. 13): a base figure swept along a vector `w` not parallel to its plane. Pyramid (XI def. 12):
  union of the segments from the apex to the points of the base. A tetrahedron is the convex hull of four
  affinely independent points; its base is the face of the first three, its apex the fourth.
* Cone and cylinder (XI defs. 18, 21): right circular, base disk of centre `c`, radius `r`, in the plane through
  `c` normal to the unit vector `n`, height `h` along `n`. Similar cones/cylinders (XI def. 24): axes and base
  diameters proportional.
* Similar solids in general: a similarity of space with ratio `k` maps one onto the other.
* A polygon inscribed in a circle is given by its vertices in cyclic order (`ConvPoly`); its region is the
  convex hull of its vertices. "Not touching the lesser circle/sphere" (XII.16, 17): the closed lesser disk/ball
  lies in the interior of the inscribed figure.
* Extreme and mean ratio (VI def. 3): greater segment `a`, lesser `b`, `(a + b) : a = a : b`.
-/

namespace OldestOpen.Listed.r3u02.Blind

open EuclideanGeometry MeasureTheory
open OldestOpen.Euclid (Pt area Constructible)

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def vol (s : Set E3) : ℝ := (volume s).toReal

noncomputable def ar2 (s : Set E3) : ℝ := (Measure.hausdorffMeasure 2 s).toReal

/-- Convex solid angle at `V` with edges through `P 0, …, P (n+2)` in order. -/
def ConvexSolidAngle {n : ℕ} (V : E3) (P : Fin (n + 3) → E3) : Prop :=
  ∀ i, AffineIndependent ℝ ![V, P i, P (i + 1)] ∧
    ∀ j, j ≠ i → j ≠ i + 1 → (affineSpan ℝ {V, P i, P (i + 1)}).SSameSide (P j) (P (i + 2))

/-- Plane polygon with vertices `P 0, …, P (n+2)` in cyclic order (convex). -/
def ConvPoly {n : ℕ} (P : Fin (n + 3) → Pt) : Prop :=
  ∀ i, P i ≠ P (i + 1) ∧
    ∀ j, j ≠ i → j ≠ i + 1 → (line[ℝ, P i, P (i + 1)]).SSameSide (P j) (P (i + 2))

/-- Parallelepiped with corner `O` and edges `u v w`. -/
def par (O u v w : E3) : Set E3 :=
  {p | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, ∃ c ∈ Set.Icc (0 : ℝ) 1,
    p = O + a • u + b • v + c • w}

/-- Parallelogram with corner `O` and sides `u v`. -/
def face (O u v : E3) : Set E3 :=
  {p | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, p = O + a • u + b • v}

/-- Height of `par O u v w` over the base `face O u v`. -/
noncomputable def height (u v w : E3) : ℝ := Metric.infDist w (Submodule.span ℝ {u, v} : Set E3)

def Indep3 (u v w : E3) : Prop := LinearIndependent ℝ ![u, v, w]

/-- Parallelepipeds with edges `u v w` and `u' v' w'` are similar, `u ↔ u'`, `v ↔ v'`, `w ↔ w'`. -/
def SimilarPar (u v w u' v' w' : E3) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ‖u'‖ = k * ‖u‖ ∧ ‖v'‖ = k * ‖v‖ ∧ ‖w'‖ = k * ‖w‖ ∧
    InnerProductGeometry.angle u' v' = InnerProductGeometry.angle u v ∧
    InnerProductGeometry.angle v' w' = InnerProductGeometry.angle v w ∧
    InnerProductGeometry.angle u' w' = InnerProductGeometry.angle u w

/-- `f` is a similarity of space with ratio `k` carrying `X` onto `Y`. -/
def SimBy (k : ℝ) (f : E3 → E3) (X Y : Set E3) : Prop :=
  0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧ f '' X = Y

def Similar (X Y : Set E3) : Prop := ∃ k f, SimBy k f X Y

/-- Prism: base `B` swept along `w`. -/
def prism (B : Set E3) (w : E3) : Set E3 :=
  {y | ∃ x ∈ B, ∃ t ∈ Set.Icc (0 : ℝ) 1, y = x + t • w}

/-- Pyramid with base `B` and apex `V`. -/
def pyramid (B : Set E3) (V : E3) : Set E3 := ⋃ x ∈ B, segment ℝ V x

/-- Tetrahedron (pyramid on a triangular base). -/
def tetra (T : Fin 4 → E3) : Set E3 := convexHull ℝ (Set.range T)

def tri (A B C : E3) : Set E3 := convexHull ℝ {A, B, C}

/-- Base triangle and height of a tetrahedron. -/
def tbase (T : Fin 4 → E3) : Set E3 := tri (T 0) (T 1) (T 2)
noncomputable def theight (T : Fin 4 → E3) : ℝ :=
  Metric.infDist (T 3) (affineSpan ℝ {T 0, T 1, T 2} : Set E3)

/-- Rectilineal figure (R18: finite union of triangles with disjoint interiors) in the plane `Pl`. -/
def RectIn (Pl : AffineSubspace ℝ E3) (B : Set E3) : Prop :=
  Module.finrank ℝ Pl.direction = 2 ∧
  ∃ (n : ℕ) (T : Fin (n + 1) → Fin 3 → E3),
    (∀ i, AffineIndependent ℝ (T i) ∧ ∀ k, T i k ∈ Pl) ∧
    (∀ i j, i ≠ j →
      Measure.hausdorffMeasure 2 (convexHull ℝ (Set.range (T i)) ∩ convexHull ℝ (Set.range (T j))) = 0) ∧
    B = ⋃ i, convexHull ℝ (Set.range (T i))

/-- Base disk, right cone and right cylinder. -/
def disk (c n : E3) (r : ℝ) : Set E3 := {x | inner ℝ (x - c) n = 0 ∧ dist x c ≤ r}
def cone (c n : E3) (r h : ℝ) : Set E3 := pyramid (disk c n r) (c + h • n)
def cyl (c n : E3) (r h : ℝ) : Set E3 :=
  {y | ∃ x ∈ disk c n r, ∃ t ∈ Set.Icc (0 : ℝ) h, y = x + t • n}

def CC (c n : E3) (r h : ℝ) : Prop := ‖n‖ = 1 ∧ 0 < r ∧ 0 < h

/-- Extreme and mean ratio: greater segment `a`, lesser `b`. -/
def EMR (a b : ℝ) : Prop := 0 < b ∧ b < a ∧ (a + b) / a = a / b

/-! ### The XII.3 division of a pyramid `T` (base `T 0 T 1 T 2`, apex `T 3`) -/

section division
variable (T : Fin 4 → E3)
noncomputable def mE := midpoint ℝ (T 0) (T 1)
noncomputable def mF := midpoint ℝ (T 1) (T 2)
noncomputable def mG := midpoint ℝ (T 2) (T 0)
noncomputable def mH := midpoint ℝ (T 0) (T 3)
noncomputable def mK := midpoint ℝ (T 1) (T 3)
noncomputable def mL := midpoint ℝ (T 2) (T 3)
/-- The two small pyramids. -/
noncomputable def pyr1 : Fin 4 → E3 := ![T 0, mE T, mG T, mH T]
noncomputable def pyr2 : Fin 4 → E3 := ![mH T, mK T, mL T, T 3]
/-- The two prisms (triangle `BKF` opposite `EHG`; triangle `GFC` opposite `HKL`). -/
noncomputable def prs1 : Set E3 := convexHull ℝ {T 1, mK T, mF T, mE T, mH T, mG T}
noncomputable def prs2 : Set E3 := convexHull ℝ {mG T, mF T, T 2, mH T, mK T, mL T}
end division

/-- Total volume of all prisms after `n + 1` successive divisions. -/
noncomputable def prismVol : ℕ → (Fin 4 → E3) → ℝ
  | 0, T => vol (prs1 T) + vol (prs2 T)
  | n + 1, T => vol (prs1 T) + vol (prs2 T) + prismVol n (pyr1 T) + prismVol n (pyr2 T)

/-! ### Statements -/

/-- XI.20. -/
def c01 : Prop := ∀ V A B C : E3, AffineIndependent ℝ ![V, A, B, C] →
  ∠ A V B + ∠ B V C > ∠ A V C ∧ ∠ B V C + ∠ C V A > ∠ B V A ∧ ∠ C V A + ∠ A V B > ∠ C V B

/-- XI.21. -/
def c02 : Prop := ∀ (n : ℕ) (V : E3) (P : Fin (n + 3) → E3), ConvexSolidAngle V P →
  ∑ i, ∠ (P i) V (P (i + 1)) < 2 * Real.pi

/-- XI.22. -/
def c03 : Prop := ∀ (O₁ A₁ B₁ O₂ A₂ B₂ O₃ A₃ B₃ : Pt) (r : ℝ), 0 < r →
  dist O₁ A₁ = r → dist O₁ B₁ = r → dist O₂ A₂ = r → dist O₂ B₂ = r → dist O₃ A₃ = r → dist O₃ B₃ = r →
  0 < ∠ A₁ O₁ B₁ → ∠ A₁ O₁ B₁ < Real.pi → 0 < ∠ A₂ O₂ B₂ → ∠ A₂ O₂ B₂ < Real.pi →
  0 < ∠ A₃ O₃ B₃ → ∠ A₃ O₃ B₃ < Real.pi →
  ∠ A₁ O₁ B₁ + ∠ A₂ O₂ B₂ > ∠ A₃ O₃ B₃ → ∠ A₂ O₂ B₂ + ∠ A₃ O₃ B₃ > ∠ A₁ O₁ B₁ →
  ∠ A₃ O₃ B₃ + ∠ A₁ O₁ B₁ > ∠ A₂ O₂ B₂ →
  ∃ X Y Z : Pt,
    (∀ p ∈ ({X, Y, Z} : Set Pt), Constructible {O₁, A₁, B₁, O₂, A₂, B₂, O₃, A₃, B₃} p) ∧
    AffineIndependent ℝ ![X, Y, Z] ∧
    dist X Y = dist A₁ B₁ ∧ dist Y Z = dist A₂ B₂ ∧ dist Z X = dist A₃ B₃

/-- XI.23 (the condition "less than four right angles" is the διορισμός, a hypothesis). -/
def c04 : Prop := ∀ α β γ : ℝ, 0 < α → α < Real.pi → 0 < β → β < Real.pi → 0 < γ → γ < Real.pi →
  α + β > γ → β + γ > α → γ + α > β → α + β + γ < 2 * Real.pi →
  ∃ V A B C : E3, AffineIndependent ℝ ![V, A, B, C] ∧ ∠ A V B = α ∧ ∠ B V C = β ∧ ∠ C V A = γ

/-- XI.23 lemma: given `AB > LX`, find `XR` with `XR² = AB² − LX²`. -/
def c05 : Prop := ∀ A B L X : Pt, L ≠ X → dist L X < dist A B →
  ∃ R : Pt, Constructible {A, B, L, X} R ∧ dist X R ^ 2 = dist A B ^ 2 - dist L X ^ 2

/-- XI.24: bottom `ABCD`, top `EFGH`, lateral edges `AE, BF, CG, DH`. -/
def c06 : Prop := ∀ A B C D E F G H : E3,
  AffineIndependent ℝ ![A, B, D, E] →
  Coplanar ℝ ({A, B, C, D} : Set E3) → Coplanar ℝ ({E, F, G, H} : Set E3) →
  Coplanar ℝ ({A, B, F, E} : Set E3) → Coplanar ℝ ({D, C, G, H} : Set E3) →
  Coplanar ℝ ({A, D, H, E} : Set E3) → Coplanar ℝ ({B, C, G, F} : Set E3) →
  (affineSpan ℝ {A, B, C, D}).Parallel (affineSpan ℝ {E, F, G, H}) →
  affineSpan ℝ {A, B, C, D} ≠ affineSpan ℝ {E, F, G, H} →
  (affineSpan ℝ {A, B, F, E}).Parallel (affineSpan ℝ {D, C, G, H}) →
  affineSpan ℝ {A, B, F, E} ≠ affineSpan ℝ {D, C, G, H} →
  (affineSpan ℝ {A, D, H, E}).Parallel (affineSpan ℝ {B, C, G, F}) →
  affineSpan ℝ {A, D, H, E} ≠ affineSpan ℝ {B, C, G, F} →
  (B - A = C - D ∧ F - E = G - H ∧ B - A = F - E ∧ C - D = G - H ∧ D - A = H - E ∧ C - B = G - F) ∧
  ar2 (convexHull ℝ {A, B, C, D}) = ar2 (convexHull ℝ {E, F, G, H}) ∧
  ar2 (convexHull ℝ {A, B, F, E}) = ar2 (convexHull ℝ {D, C, G, H}) ∧
  ar2 (convexHull ℝ {A, D, H, E}) = ar2 (convexHull ℝ {B, C, G, F})

/-- XI.25: the cutting plane is parallel to the faces spanned by `v, w`, at fraction `t` along `u`. -/
def c07 : Prop := ∀ (O u v w : E3) (t : ℝ), Indep3 u v w → 0 < t → t < 1 →
  ar2 (face O (t • u) v) / ar2 (face (O + t • u) ((1 - t) • u) v) =
    vol (par O (t • u) v w) / vol (par (O + t • u) ((1 - t) • u) v w)

/-- XI.26 (trihedral solid angle, as in the proof): at `A` on the line `AB`. -/
def c08 : Prop := ∀ A B V P Q R : E3, A ≠ B → AffineIndependent ℝ ![V, P, Q, R] →
  ∃ X Y : E3, AffineIndependent ℝ ![A, B, X, Y] ∧
    ∠ B A X = ∠ P V Q ∧ ∠ X A Y = ∠ Q V R ∧ ∠ Y A B = ∠ R V P

/-- XI.27: on `AB`, with `AB` corresponding to the edge `u`. -/
def c09 : Prop := ∀ A B O u v w : E3, A ≠ B → Indep3 u v w →
  ∃ v' w' : E3, Indep3 (B - A) v' w' ∧ SimilarPar u v w (B - A) v' w'

/-- XI.28: the plane through the diagonals `O, O+u+v` and `O+w, O+u+v+w` of the opposite faces. -/
def c10 : Prop := ∀ O u v w : E3, Indep3 u v w →
  vol {p | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, ∃ c ∈ Set.Icc (0 : ℝ) 1,
      a ≤ b ∧ p = O + a • u + b • v + c • w} =
    vol {p | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, ∃ c ∈ Set.Icc (0 : ℝ) 1,
      b ≤ a ∧ p = O + a • u + b • v + c • w}

/-- XI.29: same base, same height, ends of standing edges on the same straight lines. -/
def c11 : Prop := ∀ O u v w w' : E3, Indep3 u v w → Indep3 u v w' → height u v w = height u v w' →
  (∃ t : ℝ, w' = w + t • u ∨ w' = w + t • v) → vol (par O u v w) = vol (par O u v w')

/-- XI.30: same base, same height, ends not on the same straight lines. -/
def c12 : Prop := ∀ O u v w w' : E3, Indep3 u v w → Indep3 u v w' → height u v w = height u v w' →
  (∀ t : ℝ, w' ≠ w + t • u ∧ w' ≠ w + t • v) → vol (par O u v w) = vol (par O u v w')

/-- XI.31. -/
def c13 : Prop := ∀ O u v w O' u' v' w' : E3, Indep3 u v w → Indep3 u' v' w' →
  ar2 (face O u v) = ar2 (face O' u' v') → height u v w = height u' v' w' →
  vol (par O u v w) = vol (par O' u' v' w')

/-- XI.32. -/
def c14 : Prop := ∀ O u v w O' u' v' w' : E3, Indep3 u v w → Indep3 u' v' w' →
  height u v w = height u' v' w' →
  vol (par O u v w) / vol (par O' u' v' w') = ar2 (face O u v) / ar2 (face O' u' v')

/-- XI.33. -/
def c15 : Prop := ∀ O u v w O' u' v' w' : E3, Indep3 u v w → Indep3 u' v' w' →
  SimilarPar u v w u' v' w' →
  vol (par O u v w) / vol (par O' u' v' w') = (‖u‖ / ‖u'‖) ^ 3

/-- XI.33 porism (four lines in continued proportion). -/
def c16 : Prop := ∀ (a b c d : ℝ) (O u v w O' u' v' w' : E3), 0 < a → 0 < b → 0 < c → 0 < d →
  a / b = b / c → b / c = c / d → Indep3 u v w → Indep3 u' v' w' → ‖u‖ = a → ‖u'‖ = b →
  SimilarPar u v w u' v' w' → a / d = vol (par O u v w) / vol (par O' u' v' w')

/-- XI.34. -/
def c17 : Prop := ∀ O u v w O' u' v' w' : E3, Indep3 u v w → Indep3 u' v' w' →
  (vol (par O u v w) = vol (par O' u' v' w') →
    ar2 (face O u v) / ar2 (face O' u' v') = height u' v' w' / height u v w) ∧
  (ar2 (face O u v) / ar2 (face O' u' v') = height u' v' w' / height u v w →
    vol (par O u v w) = vol (par O' u' v' w'))

/-- XI.35. `G, M` are the points taken on the raised lines; `N, X` the feet of the perpendiculars. -/
def c18 : Prop := ∀ A B C D E F G M N X : E3,
  AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] → ∠ B A C = ∠ E D F →
  G ∉ affineSpan ℝ {A, B, C} → M ∉ affineSpan ℝ {D, E, F} →
  ∠ G A B = ∠ M D E → ∠ G A C = ∠ M D F →
  N ∈ affineSpan ℝ {A, B, C} → inner ℝ (G - N) (B - A) = 0 → inner ℝ (G - N) (C - A) = 0 →
  X ∈ affineSpan ℝ {D, E, F} → inner ℝ (M - X) (E - D) = 0 → inner ℝ (M - X) (F - D) = 0 →
  ∠ G A N = ∠ M D X

/-- XI.35 porism. -/
def c19 : Prop := ∀ A B C D E F G M N X : E3,
  AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] → ∠ B A C = ∠ E D F →
  G ∉ affineSpan ℝ {A, B, C} → M ∉ affineSpan ℝ {D, E, F} → dist A G = dist D M →
  ∠ G A B = ∠ M D E → ∠ G A C = ∠ M D F →
  N ∈ affineSpan ℝ {A, B, C} → inner ℝ (G - N) (B - A) = 0 → inner ℝ (G - N) (C - A) = 0 →
  X ∈ affineSpan ℝ {D, E, F} → inner ℝ (M - X) (E - D) = 0 → inner ℝ (M - X) (F - D) = 0 →
  dist G N = dist M X

/-- XI.36. -/
def c20 : Prop := ∀ O u v w O' u' v' w' : E3, Indep3 u v w → Indep3 u' v' w' →
  ‖u‖ / ‖v‖ = ‖v‖ / ‖w‖ → ‖u'‖ = ‖v‖ → ‖v'‖ = ‖v‖ → ‖w'‖ = ‖v‖ →
  InnerProductGeometry.angle u' v' = InnerProductGeometry.angle u v →
  InnerProductGeometry.angle v' w' = InnerProductGeometry.angle v w →
  InnerProductGeometry.angle u' w' = InnerProductGeometry.angle u w →
  vol (par O u v w) = vol (par O' u' v' w')

/-- XI.37 (both directions). -/
def c21 : Prop := ∀ (O₁ u₁ v₁ w₁ O₂ u₂ v₂ w₂ O₃ u₃ v₃ w₃ O₄ u₄ v₄ w₄ : E3),
  Indep3 u₁ v₁ w₁ → Indep3 u₂ v₂ w₂ → Indep3 u₃ v₃ w₃ → Indep3 u₄ v₄ w₄ →
  SimilarPar u₁ v₁ w₁ u₂ v₂ w₂ → SimilarPar u₃ v₃ w₃ u₄ v₄ w₄ →
  (‖u₁‖ / ‖u₂‖ = ‖u₃‖ / ‖u₄‖ ↔
    vol (par O₁ u₁ v₁ w₁) / vol (par O₂ u₂ v₂ w₂) = vol (par O₃ u₃ v₃ w₃) / vol (par O₄ u₄ v₄ w₄))

/-- XI.38: cube `par O u v w`; the sides of the opposite faces `c = 0`, `c = 1` are bisected. -/
def c22 : Prop := ∀ O u v w : E3, 0 < ‖u‖ → ‖v‖ = ‖u‖ → ‖w‖ = ‖u‖ →
  inner ℝ u v = 0 → inner ℝ v w = 0 → inner ℝ u w = 0 →
  let π₁ : Set E3 := affineSpan ℝ {O + (1 / 2 : ℝ) • u, O + (1 / 2 : ℝ) • u + v,
    O + (1 / 2 : ℝ) • u + w, O + (1 / 2 : ℝ) • u + v + w}
  let π₂ : Set E3 := affineSpan ℝ {O + (1 / 2 : ℝ) • v, O + u + (1 / 2 : ℝ) • v,
    O + (1 / 2 : ℝ) • v + w, O + u + (1 / 2 : ℝ) • v + w}
  ∃ X Y : E3, par O u v w ∩ π₁ ∩ π₂ = segment ℝ X Y ∧
    ∀ ε ∈ ({0, 1} : Set ℝ), ∀ δ ∈ ({0, 1} : Set ℝ), ∀ γ ∈ ({0, 1} : Set ℝ),
      segment ℝ X Y ∩ segment ℝ (O + ε • u + δ • v + γ • w)
          (O + (1 - ε) • u + (1 - δ) • v + (1 - γ) • w) = {midpoint ℝ X Y} ∧
      midpoint ℝ X Y = midpoint ℝ (O + ε • u + δ • v + γ • w) (O + (1 - ε) • u + (1 - δ) • v + (1 - γ) • w)

/-- XI.39: triangular prisms; the first stands on its parallelogram face `A B (B+w) (A+w)`. -/
def c23 : Prop := ∀ A B C w G H K w' : E3,
  AffineIndependent ℝ ![A, B, C] → w ∉ vectorSpan ℝ {A, B, C} →
  AffineIndependent ℝ ![G, H, K] → w' ∉ vectorSpan ℝ {G, H, K} →
  Metric.infDist C (affineSpan ℝ {A, B, A + w} : Set E3) =
    Metric.infDist (G + w') (affineSpan ℝ {G, H, K} : Set E3) →
  ar2 (convexHull ℝ {A, B, B + w, A + w}) = 2 * ar2 (tri G H K) →
  vol (prism (tri A B C) w) = vol (prism (tri G H K) w')

/-- XII.1. -/
def c24 : Prop := ∀ (n : ℕ) (P Q : Fin (n + 3) → Pt) (c c' : Pt) (r r' : ℝ),
  ConvPoly P → ConvPoly Q → (∀ i, dist (P i) c = r) → (∀ i, dist (Q i) c' = r') →
  (∃ k : ℝ, 0 < k ∧ ∀ i j, dist (Q i) (Q j) = k * dist (P i) (P j)) →
  area (convexHull ℝ (Set.range P)) / area (convexHull ℝ (Set.range Q)) = (2 * r) ^ 2 / (2 * r') ^ 2

/-- XII.2. -/
def c25 : Prop := ∀ (c c' : Pt) (r r' : ℝ), 0 < r → 0 < r' →
  area (Metric.closedBall c r) / area (Metric.closedBall c' r') = (2 * r) ^ 2 / (2 * r') ^ 2

/-- XII.2 lemma. -/
def c26 : Prop := ∀ (c c' : Pt) (r r' S : ℝ), 0 < r → 0 < r' →
  S > area (Metric.closedBall c' r') →
  ∃ T : ℝ, 0 < T ∧ T < area (Metric.closedBall c r) ∧
    S / area (Metric.closedBall c r) = area (Metric.closedBall c' r') / T

/-- XII.3. -/
def c27 : Prop := ∀ T : Fin 4 → E3, AffineIndependent ℝ T →
  tetra T = tetra (pyr1 T) ∪ tetra (pyr2 T) ∪ prs1 T ∪ prs2 T ∧
  Disjoint (interior (tetra (pyr1 T))) (interior (tetra (pyr2 T))) ∧
  Disjoint (interior (tetra (pyr1 T))) (interior (prs1 T)) ∧
  Disjoint (interior (tetra (pyr1 T))) (interior (prs2 T)) ∧
  Disjoint (interior (tetra (pyr2 T))) (interior (prs1 T)) ∧
  Disjoint (interior (tetra (pyr2 T))) (interior (prs2 T)) ∧
  Disjoint (interior (prs1 T)) (interior (prs2 T)) ∧
  vol (tetra (pyr1 T)) = vol (tetra (pyr2 T)) ∧
  Similar (tetra (pyr1 T)) (tetra (pyr2 T)) ∧
  Similar (tetra (pyr1 T)) (tetra T) ∧ Similar (tetra (pyr2 T)) (tetra T) ∧
  vol (prs1 T) = vol (prs2 T) ∧
  vol (prs1 T) + vol (prs2 T) > vol (tetra T) / 2

/-- XII.4 (after any number of successive divisions, as in the proof). -/
def c28 : Prop := ∀ T T' : Fin 4 → E3, AffineIndependent ℝ T → AffineIndependent ℝ T' →
  theight T = theight T' → ∀ n : ℕ, ar2 (tbase T) / ar2 (tbase T') = prismVol n T / prismVol n T'

/-- XII.4 lemma: triangular prisms of equal height are as their bases. -/
def c29 : Prop := ∀ A B C w A' B' C' w' : E3,
  AffineIndependent ℝ ![A, B, C] → w ∉ vectorSpan ℝ {A, B, C} →
  AffineIndependent ℝ ![A', B', C'] → w' ∉ vectorSpan ℝ {A', B', C'} →
  Metric.infDist w (vectorSpan ℝ {A, B, C} : Set E3) = Metric.infDist w' (vectorSpan ℝ {A', B', C'} : Set E3) →
  ar2 (tri A B C) / ar2 (tri A' B' C') = vol (prism (tri A B C) w) / vol (prism (tri A' B' C') w')

/-- XII.5. -/
def c30 : Prop := ∀ T T' : Fin 4 → E3, AffineIndependent ℝ T → AffineIndependent ℝ T' →
  theight T = theight T' → vol (tetra T) / vol (tetra T') = ar2 (tbase T) / ar2 (tbase T')

/-- XII.6. -/
def c31 : Prop := ∀ (Pl Pl' : AffineSubspace ℝ E3) (B B' : Set E3) (V V' : E3),
  RectIn Pl B → RectIn Pl' B' → V ∉ Pl → V' ∉ Pl' →
  Metric.infDist V (Pl : Set E3) = Metric.infDist V' (Pl' : Set E3) →
  vol (pyramid B V) / vol (pyramid B' V') = ar2 B / ar2 B'

/-- XII.7: prism `ABC–DEF`, `D = A + w` etc., divided into `ABCD`, `BCDE`, `CDEF`. -/
def c32 : Prop := ∀ A B C w : E3, AffineIndependent ℝ ![A, B, C] → w ∉ vectorSpan ℝ {A, B, C} →
  let T₁ : Fin 4 → E3 := ![A, B, C, A + w]
  let T₂ : Fin 4 → E3 := ![B, C, A + w, B + w]
  let T₃ : Fin 4 → E3 := ![C, A + w, B + w, C + w]
  prism (tri A B C) w = tetra T₁ ∪ tetra T₂ ∪ tetra T₃ ∧
  Disjoint (interior (tetra T₁)) (interior (tetra T₂)) ∧
  Disjoint (interior (tetra T₁)) (interior (tetra T₃)) ∧
  Disjoint (interior (tetra T₂)) (interior (tetra T₃)) ∧
  vol (tetra T₁) = vol (tetra T₂) ∧ vol (tetra T₂) = vol (tetra T₃)

/-- XII.7 porism (any rectilineal base). -/
def c33 : Prop := ∀ (Pl : AffineSubspace ℝ E3) (B : Set E3) (V w : E3),
  RectIn Pl B → V ∉ Pl → w ∉ Pl.direction →
  Metric.infDist V (Pl : Set E3) = Metric.infDist w (Pl.direction : Set E3) →
  vol (pyramid B V) = vol (prism B w) / 3

/-- XII.8. -/
def c34 : Prop := ∀ T T' : Fin 4 → E3, AffineIndependent ℝ T → AffineIndependent ℝ T' →
  (∃ k : ℝ, 0 < k ∧ ∀ i j, dist (T' i) (T' j) = k * dist (T i) (T j)) →
  vol (tetra T) / vol (tetra T') = (dist (T 0) (T 1) / dist (T' 0) (T' 1)) ^ 3

/-- XII.8 porism (polygonal bases). -/
def c35 : Prop := ∀ (Pl : AffineSubspace ℝ E3) (B : Set E3) (V : E3) (k : ℝ) (f : E3 → E3) (Y : Set E3),
  RectIn Pl B → V ∉ Pl → SimBy k f (pyramid B V) Y →
  ∀ p ∈ insert V B, ∀ q ∈ insert V B, p ≠ q →
    vol (pyramid B V) / vol Y = (dist p q / dist (f p) (f q)) ^ 3

/-- XII.9 (both directions). -/
def c36 : Prop := ∀ T T' : Fin 4 → E3, AffineIndependent ℝ T → AffineIndependent ℝ T' →
  (vol (tetra T) = vol (tetra T') ↔ ar2 (tbase T) / ar2 (tbase T') = theight T' / theight T)

/-- XII.10. -/
def c37 : Prop := ∀ (c n : E3) (r h : ℝ), CC c n r h → vol (cone c n r h) = vol (cyl c n r h) / 3

/-- XII.11. -/
def c38 : Prop := ∀ (c n c' n' : E3) (r h r' h' : ℝ), CC c n r h → CC c' n' r' h' → h = h' →
  vol (cone c n r h) / vol (cone c' n' r' h') = ar2 (disk c n r) / ar2 (disk c' n' r') ∧
  vol (cyl c n r h) / vol (cyl c' n' r' h') = ar2 (disk c n r) / ar2 (disk c' n' r')

/-- XII.12. -/
def c39 : Prop := ∀ (c n c' n' : E3) (r h r' h' : ℝ), CC c n r h → CC c' n' r' h' →
  h / h' = (2 * r) / (2 * r') →
  vol (cone c n r h) / vol (cone c' n' r' h') = ((2 * r) / (2 * r')) ^ 3 ∧
  vol (cyl c n r h) / vol (cyl c' n' r' h') = ((2 * r) / (2 * r')) ^ 3

/-- XII.13: the cut at distance `t` along the axis. -/
def c40 : Prop := ∀ (c n : E3) (r h t : ℝ), CC c n r h → 0 < t → t < h →
  vol (cyl c n r t) / vol (cyl (c + t • n) n r (h - t)) = t / (h - t)

/-- XII.14. -/
def c41 : Prop := ∀ (c n c' n' : E3) (r h r' h' : ℝ), CC c n r h → CC c' n' r' h' →
  ar2 (disk c n r) = ar2 (disk c' n' r') →
  vol (cone c n r h) / vol (cone c' n' r' h') = h / h' ∧
  vol (cyl c n r h) / vol (cyl c' n' r' h') = h / h'

/-- XII.15 (both directions). -/
def c42 : Prop := ∀ (c n c' n' : E3) (r h r' h' : ℝ), CC c n r h → CC c' n' r' h' →
  (vol (cone c n r h) = vol (cone c' n' r' h') ↔ ar2 (disk c n r) / ar2 (disk c' n' r') = h' / h) ∧
  (vol (cyl c n r h) = vol (cyl c' n' r' h') ↔ ar2 (disk c n r) / ar2 (disk c' n' r') = h' / h)

/-- XII.16: greater circle through `A`, lesser through `B`, common centre `c`. -/
def c43 : Prop := ∀ c A B : Pt, 0 < dist B c → dist B c < dist A c →
  ∃ (n : ℕ) (P : Fin (n + 3) → Pt), Even (n + 3) ∧ ConvPoly P ∧
    (∀ i, Constructible {c, A, B} (P i)) ∧ (∀ i, dist (P i) c = dist A c) ∧
    (∀ i, dist (P i) (P (i + 1)) = dist (P 0) (P 1)) ∧
    Metric.closedBall c (dist B c) ⊆ interior (convexHull ℝ (Set.range P))

/-- XII.17. -/
def c44 : Prop := ∀ (c : E3) (r R : ℝ), 0 < r → r < R →
  ∃ V : Finset E3, (∀ v ∈ V, dist v c = R) ∧
    Metric.closedBall c r ⊆ interior (convexHull ℝ (V : Set E3))

/-- XII.17 porism. -/
def c45 : Prop := ∀ (V V' : Finset E3) (c c' : E3) (R R' : ℝ), 0 < R → 0 < R' →
  (∀ v ∈ V, dist v c = R) → (∀ v ∈ V', dist v c' = R') →
  (interior (convexHull ℝ (V : Set E3))).Nonempty →
  Similar (convexHull ℝ (V : Set E3)) (convexHull ℝ (V' : Set E3)) →
  vol (convexHull ℝ (V : Set E3)) / vol (convexHull ℝ (V' : Set E3)) = ((2 * R) / (2 * R')) ^ 3

/-- XII.18. -/
def c46 : Prop := ∀ (c c' : E3) (R R' : ℝ), 0 < R → 0 < R' →
  vol (Metric.closedBall c R) / vol (Metric.closedBall c' R') = ((2 * R) / (2 * R')) ^ 3

/-- XIII.1. -/
def c47 : Prop := ∀ a b : ℝ, EMR a b → (a + (a + b) / 2) ^ 2 = 5 * ((a + b) / 2) ^ 2

/-- XIII.2: `AB = L`, `AC = s`, the double `2s` cut in extreme and mean ratio with greater part `g`. -/
def c48 : Prop := ∀ L s g : ℝ, 0 < s → s < L → L ^ 2 = 5 * s ^ 2 → EMR g (2 * s - g) → g = L - s

/-- XIII.2 lemma. -/
def c49 : Prop := ∀ L s : ℝ, 0 < s → s < L → L ^ 2 = 5 * s ^ 2 → 2 * s > L - s

/-- XIII.3. -/
def c50 : Prop := ∀ a b : ℝ, EMR a b → (b + a / 2) ^ 2 = 5 * (a / 2) ^ 2

end OldestOpen.Listed.r3u02.Blind
