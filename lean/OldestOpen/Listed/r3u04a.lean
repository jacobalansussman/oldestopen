import Mathlib
import OldestOpen.Euclid.Basic

/-!
Unit r3u04, half a: Euclid, *On Divisions of Figures* (Arabic Text A props. 18-35, Text B props. 5-6, ed.
Hogendijk 1993) and Euclid, *Optics* props. 4-7.

Conventions (beyond rules R1-R18):
* Plane figures live in `OldestOpen.Euclid.Pt`; areas are `OldestOpen.Euclid.area` (Lebesgue measure);
  straightedge-and-compass points are `OldestOpen.Euclid.Constructible` from the given points.
* "A straight line divides figure `F` into two parts in the ratio `l0 : l1`" (`Ha.Cuts2 F P Q l0 l1`): the line
  `PQ` (P ≠ Q) splits `F` into `F ∩ Ha.left P Q` (open left half-plane of the directed line) and the rest,
  with areas in that ratio. The line may be directed either way, so either part may be the first term.
  Division into `k` parts by `k - 1` lines (`Ha.CutsInRatio`): the left half-planes of lines `1, ..., k-1`
  cut nested pieces of `F`; the successive differences are the parts, with areas in the ratios `l 0 : ... : l (k-1)`.
* A "known ratio" is the ratio of two given segments; the end points of these segments are among the given points.
  An "assumed part" is a part in Euclid's sense (Elements V def. 1), `1 / n` with `n ≥ 2`.
* A "trapezium" with base `BC` is `ABCD` with `AD` parallel to `BC` in the same direction (`D - A = c • (C - B)`,
  `c > 0`); a "quadrilateral" is a convex one (its diagonals cut one another), as in the figures.
* A line "through a known point" or "from a known angle" is a line through that point or vertex.
* The figure of Text A prop. 27 is the triangle `ABG` together with the part of the disc of the arc `BG` beyond the
  chord `BG` (the arc lies on the far side of `BG` from `A`, as in the figure); the arc's circle is given by its
  centre `O`.
* Figures between two parallel chords of a circle: the closed disc between the two (distinct, parallel) lines.
* *Optics* (R15): visual rays are straight lines from the eye (def. 1), and what is seen under a greater angle
  appears greater (def. 4). So "`PQ` appears greater than `P'Q'` from the eye `E`" is `∠ P' E Q' < ∠ P E Q`.
  "Distance" of a magnitude from the eye is the perpendicular distance used in Euclid's proofs.
-/

open Real EuclideanGeometry OldestOpen.Euclid

namespace OldestOpen.Listed.r3u04

namespace Ha

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma norm_add_smul (r n : V) (hrn : inner ℝ r n = 0) (hn : ‖n‖ = 1) (a : ℝ) :
    ‖r + a • n‖ = √(‖r‖ ^ 2 + a ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (r + a • n))]
  congr 1
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm r n, hrn, hn]
  ring

/-- The angle subtended at the origin by the points `r + a n`, `r + b n` of a line at distance `‖r‖`. -/
lemma angle_formula (r n : V) (hrn : inner ℝ r n = 0) (hn : ‖n‖ = 1) (hr : 0 < ‖r‖) {a b : ℝ}
    (hab : a < b) :
    InnerProductGeometry.angle (r + a • n) (r + b • n) =
      π / 2 - Real.arctan ((‖r‖ ^ 2 + a * b) / ((b - a) * ‖r‖)) := by
  set ρ := ‖r‖ with hρ
  have hin : inner ℝ (r + a • n) (r + b • n) = ρ ^ 2 + a * b := by
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm r n, hrn, hn]
    ring
  unfold InnerProductGeometry.angle
  rw [hin, norm_add_smul r n hrn hn, norm_add_smul r n hrn hn, ← hρ]
  set t := (ρ ^ 2 + a * b) / ((b - a) * ρ) with ht
  have hL : 0 < (b - a) * ρ := mul_pos (by linarith) hr
  have hX : 0 < (ρ ^ 2 + a ^ 2) * (ρ ^ 2 + b ^ 2) := by positivity
  have key : 1 + t ^ 2 = ((ρ ^ 2 + a ^ 2) * (ρ ^ 2 + b ^ 2)) / ((b - a) * ρ) ^ 2 := by
    rw [ht]; field_simp; ring
  have hs : √(1 + t ^ 2) = √((ρ ^ 2 + a ^ 2) * (ρ ^ 2 + b ^ 2)) / ((b - a) * ρ) := by
    rw [key, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hL.le]
  have harc : π / 2 - Real.arctan t = Real.arccos (t / √(1 + t ^ 2)) := by
    rw [← Real.sin_arctan, Real.arccos_eq_pi_div_two_sub_arcsin,
      Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan t).le (Real.arctan_lt_pi_div_two t).le]
  rw [harc]
  congr 1
  rw [hs, ← Real.sqrt_mul (by positivity), ht]
  have : 0 < √((ρ ^ 2 + a ^ 2) * (ρ ^ 2 + b ^ 2)) := Real.sqrt_pos.mpr hX
  field_simp

/-- The cross product (signed area form) of two plane vectors. -/
def cross (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The open half-plane to the left of the directed line `PQ`. -/
def left (P Q : Pt) : Set Pt := {X | 0 < cross (Q - P) (X - P)}

/-- The line `PQ` divides `F` into two parts whose areas are as `l₀ : l₁`. -/
def Cuts2 (F : Set Pt) (P Q : Pt) (l₀ l₁ : ℝ) : Prop :=
  P ≠ Q ∧ area (F ∩ left P Q) * (l₀ + l₁) = l₀ * area F ∧ area (F \ left P Q) * (l₀ + l₁) = l₁ * area F

/-- The `i`-th cumulative piece cut from `F` by the lines `P i Q i` (`1 ≤ i < k`). -/
def cut (F : Set Pt) (k : ℕ) (P Q : ℕ → Pt) (i : ℕ) : Set Pt :=
  if i = 0 then ∅ else if i < k then F ∩ left (P i) (Q i) else F

/-- The lines `P i Q i`, `1 ≤ i < k`, divide `F` into `k` successive parts whose areas are as
`l 0 : l 1 : ... : l (k-1)`. -/
def CutsInRatio (F : Set Pt) (k : ℕ) (P Q : ℕ → Pt) (l : ℕ → ℝ) : Prop :=
  (∀ i, 1 ≤ i → i < k → P i ≠ Q i) ∧ (∀ i < k, cut F k P Q i ⊆ cut F k P Q (i + 1)) ∧
    ∀ i < k, area (cut F k P Q (i + 1) \ cut F k P Q i) * (∑ j ∈ Finset.range k, l j) = l i * area F

/-- The given points: the listed points and the ends of the `k` given ratio segments. -/
def given (base : Set Pt) (k : ℕ) (U W : ℕ → Pt) : Set Pt :=
  base ∪ {X | ∃ i < k, X = U i ∨ X = W i}

/-- A convex quadrilateral `ABCD` (three vertices not on a line, the diagonals cutting one another). -/
def ConvexQuad (A B C D : Pt) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ ∃ X : Pt, Sbtw ℝ A X C ∧ Sbtw ℝ B X D

/-- A trapezium `ABCD` with base `BC` and `AD` parallel to it. -/
def Trapezium (A B C D : Pt) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ ∃ c : ℝ, 0 < c ∧ D - A = c • (C - B)

/-- `P₁Q₁`, `P₂Q₂` are chords of the circle with centre `O` and radius `r` on two distinct parallel lines. -/
def ParChords (O : Pt) (r : ℝ) (P₁ Q₁ P₂ Q₂ : Pt) : Prop :=
  P₁ ≠ Q₁ ∧ P₂ ≠ Q₂ ∧ dist P₁ O = r ∧ dist Q₁ O = r ∧ dist P₂ O = r ∧ dist Q₂ O = r ∧
    (∃ c : ℝ, c ≠ 0 ∧ Q₂ - P₂ = c • (Q₁ - P₁)) ∧ cross (Q₁ - P₁) (P₂ - P₁) ≠ 0

/-- The part of the closed disc between the parallel lines through `P₁` and `P₂` with direction `Q₁ - P₁`. -/
noncomputable def between (O : Pt) (r : ℝ) (P₁ Q₁ P₂ : Pt) : Set Pt :=
  Metric.closedBall O r ∩ {X | cross (Q₁ - P₁) (X - P₁) * cross (Q₁ - P₁) (X - P₂) ≤ 0}

/-- The figure of Text A prop. 27: triangle `ABG` with the part of the disc (centre `O`, through `B`) beyond `BG`. -/
def arcFigure (A B G O : Pt) : Set Pt :=
  convexHull ℝ {A, B, G} ∪ {X | dist X O ≤ dist B O ∧ cross (G - B) (X - B) * cross (G - B) (A - B) ≤ 0}

/-- The sector of the circle with centre `B` and radius `BA` within the angle `ABG`. -/
noncomputable def sector (A B G : Pt) : Set Pt :=
  Metric.closedBall B (dist A B) ∩ {X | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ X = B + s • (A - B) + t • (G - B)}

end Ha

open Ha

/-- `euclid-on-divisions-of-figures-p18`: For every triangle and interior point D there is a constructible Q such that line DQ halves the triangle's area. -/
def c01 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → D ∈ interior (convexHull ℝ {A, B, C}) →
    ∃ Q : Pt, Constructible {A, B, C, D} Q ∧ Cuts2 (convexHull ℝ {A, B, C}) D Q 1 1

/-- `euclid-on-divisions-of-figures-p19`: For every n ≥ 2, triangle and interior point D there is a constructible Q such that line DQ cuts off 1/n of the triangle's area. -/
def c02 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] →
    D ∈ interior (convexHull ℝ {A, B, C}) →
    ∃ Q : Pt, Constructible {A, B, C, D} Q ∧ Cuts2 (convexHull ℝ {A, B, C}) D Q 1 ((n : ℝ) - 1)

/-- `euclid-on-divisions-of-figures-p20`: For positive reals a, b, g, d with b*g < a*d, g/d < a/b. -/
def c03 : Prop :=
  ∀ a b g d : ℝ, 0 < a → 0 < b → 0 < g → 0 < d → b * g < a * d → g / d < a / b

theorem c03_true : c03 := by
  intro a b g d ha hb hg hd h
  rw [div_lt_div_iff₀ hd hb]; linarith

/-- `euclid-on-divisions-of-figures-p21`: For positive reals a, b, g, d with a*d < b*g, a/b < g/d. -/
def c04 : Prop :=
  ∀ a b g d : ℝ, 0 < a → 0 < b → 0 < g → 0 < d → a * d < b * g → a / b < g / d

theorem c04_true : c04 := by
  intro a b g d ha hb hg hd h
  rw [div_lt_div_iff₀ hb hd]; linarith

/-- `euclid-on-divisions-of-figures-p22`: For positive x = AG, y = GB, u = DZ, v = ZE: if (u+v)/v < (x+y)/y then u/v < x/y. -/
def c05 : Prop :=
  ∀ x y u v : ℝ, 0 < x → 0 < y → 0 < u → 0 < v → (u + v) / v < (x + y) / y → u / v < x / y

theorem c05_true : c05 := by
  intro x y u v hx hy hu hv h
  rw [div_lt_div_iff₀ hv hy] at h ⊢; nlinarith

/-- `euclid-on-divisions-of-figures-p23`: For positive x = AG, y = GB, u = DZ, v = ZE: if u/v < x/y then (u+v)/v < (x+y)/y. -/
def c06 : Prop :=
  ∀ x y u v : ℝ, 0 < x → 0 < y → 0 < u → 0 < v → u / v < x / y → (u + v) / v < (x + y) / y

theorem c06_true : c06 := by
  intro x y u v hx hy hu hv h
  rw [div_lt_div_iff₀ hv hy] at h ⊢; nlinarith

/-- `euclid-on-divisions-of-figures-p24`: For positive x = AG, y = GB, u = DZ, v = ZE: if (x+y)/y < (u+v)/v then x/y < u/v. -/
def c07 : Prop :=
  ∀ x y u v : ℝ, 0 < x → 0 < y → 0 < u → 0 < v → (x + y) / y < (u + v) / v → x / y < u / v

theorem c07_true : c07 := by
  intro x y u v hx hy hu hv h
  rw [div_lt_div_iff₀ hy hv] at h ⊢; nlinarith

/-- `euclid-on-divisions-of-figures-p25`: For every triangle and point D outside it there is a constructible Q such that line DQ halves the triangle's area. -/
def c08 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → D ∉ convexHull ℝ {A, B, C} →
    ∃ Q : Pt, Constructible {A, B, C, D} Q ∧ Cuts2 (convexHull ℝ {A, B, C}) D Q 1 1

/-- `euclid-on-divisions-of-figures-p26`: For every n ≥ 2, triangle and point D outside it there is a constructible Q such that line DQ cuts off 1/n of the triangle's area. -/
def c09 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → D ∉ convexHull ℝ {A, B, C} →
    ∃ Q : Pt, Constructible {A, B, C, D} Q ∧ Cuts2 (convexHull ℝ {A, B, C}) D Q 1 ((n : ℝ) - 1)

/-- `euclid-on-divisions-of-figures-p27`: For every triangle ABG and circle through B, G (centre O ≠ B) whose arc lies beyond BG from A, there are points T, Z constructible from A, B, G, O, T ≠ Z, Z on the arc and T on side AB or AG, such that the part of the figure (triangle plus circular segment) on the closed left of TZ has half the figure's area. -/
def c10 : Prop :=
  ∀ A B G O : Pt, AffineIndependent ℝ ![A, B, G] → B ≠ O → dist G O = dist B O →
    ∃ T Z, Constructible {A, B, G, O} T ∧ Constructible {A, B, G, O} Z ∧ T ≠ Z ∧
      dist Z O = dist B O ∧ cross (G - B) (Z - B) * cross (G - B) (A - B) ≤ 0 ∧
      (T ∈ segment ℝ A B ∨ T ∈ segment ℝ A G) ∧
      area {X | X ∈ arcFigure A B G O ∧ 0 ≤ cross (Z - T) (X - T)} = area (arcFigure A B G O) / 2

/-- `euclid-on-divisions-of-figures-p28`: For every circle (centre O through R) there are two distinct parallel chords with end points constructible from O, R such that the part of the disc between them has one third of the disc's area. -/
def c11 : Prop :=
  ∀ O R : Pt, O ≠ R →
    ∃ P₁ Q₁ P₂ Q₂ : Pt, Constructible {O, R} P₁ ∧ Constructible {O, R} Q₁ ∧ Constructible {O, R} P₂ ∧
      Constructible {O, R} Q₂ ∧ ParChords O (dist R O) P₁ Q₁ P₂ Q₂ ∧
      3 * area (between O (dist R O) P₁ Q₁ P₂) = area (Metric.closedBall O (dist R O))

/-- `euclid-on-divisions-of-figures-p28c`: For every n ≥ 2 and circle (centre O through R) there are four constructible points on it forming two chords on distinct parallel lines that cut off between them 1/n of the disc's area. -/
def c12 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ O R : Pt, O ≠ R →
    ∃ P₁ Q₁ P₂ Q₂ : Pt, Constructible {O, R} P₁ ∧ Constructible {O, R} Q₁ ∧ Constructible {O, R} P₂ ∧
      Constructible {O, R} Q₂ ∧ ParChords O (dist R O) P₁ Q₁ P₂ Q₂ ∧
      (n : ℝ) * area (between O (dist R O) P₁ Q₁ P₂) = area (Metric.closedBall O (dist R O))

/-- `euclid-on-divisions-of-figures-p29`: For every triangle ABC and two given segments there is a constructible line parallel to BC dividing the triangle into two parts whose areas are in the ratio of the segments, in one order or the other. -/
def c13 : Prop :=
  ∀ (A B C : Pt) (U W : ℕ → Pt), AffineIndependent ℝ ![A, B, C] → (∀ i < 2, U i ≠ W i) →
    ∃ P Q : Pt, Constructible (given {A, B, C} 2 U W) P ∧ Constructible (given {A, B, C} 2 U W) Q ∧
      (∃ c : ℝ, c ≠ 0 ∧ Q - P = c • (C - B)) ∧
      Cuts2 (convexHull ℝ {A, B, C}) P Q (dist (U 0) (W 0)) (dist (U 1) (W 1))

/-- `euclid-on-divisions-of-figures-p30`: For every triangle ABC and k ≥ 2 given segments there are k-1 constructible lines parallel to BC cutting nested pieces whose successive differences have areas in the ratios of the segments (counted from either end). -/
def c14 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (A B C : Pt) (U W : ℕ → Pt), AffineIndependent ℝ ![A, B, C] → (∀ i < k, U i ≠ W i) →
    ∃ P Q : ℕ → Pt, (∀ i, 1 ≤ i → i < k → Constructible (given {A, B, C} k U W) (P i) ∧
        Constructible (given {A, B, C} k U W) (Q i) ∧ ∃ c : ℝ, c ≠ 0 ∧ Q i - P i = c • (C - B)) ∧
      CutsInRatio (convexHull ℝ {A, B, C}) k P Q (fun i => dist (U i) (W i))

/-- `euclid-on-divisions-of-figures-p31`: For every trapezium ABCD (AD ∥ BC) and two given segments there is a constructible line parallel to BC dividing it into two parts whose areas are in the ratio of the segments, in one order or the other. -/
def c15 : Prop :=
  ∀ (A B C D : Pt) (U W : ℕ → Pt), Trapezium A B C D → (∀ i < 2, U i ≠ W i) →
    ∃ P Q : Pt, Constructible (given {A, B, C, D} 2 U W) P ∧ Constructible (given {A, B, C, D} 2 U W) Q ∧
      (∃ c : ℝ, c ≠ 0 ∧ Q - P = c • (C - B)) ∧
      Cuts2 (convexHull ℝ {A, B, C, D}) P Q (dist (U 0) (W 0)) (dist (U 1) (W 1))

/-- `euclid-on-divisions-of-figures-p32`: For every trapezium ABCD and k ≥ 2 given segments there are k-1 constructible lines parallel to BC dividing it into parts with areas in the ratios of the segments, counted from either end. -/
def c16 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (A B C D : Pt) (U W : ℕ → Pt), Trapezium A B C D → (∀ i < k, U i ≠ W i) →
    ∃ P Q : ℕ → Pt, (∀ i, 1 ≤ i → i < k → Constructible (given {A, B, C, D} k U W) (P i) ∧
        Constructible (given {A, B, C, D} k U W) (Q i) ∧ ∃ c : ℝ, c ≠ 0 ∧ Q i - P i = c • (C - B)) ∧
      CutsInRatio (convexHull ℝ {A, B, C, D}) k P Q (fun i => dist (U i) (W i))

/-- `euclid-on-divisions-of-figures-p33`: For every convex quadrilateral ABCD and two given segments there is a constructible point Q such that line AQ divides it into two parts whose areas are in the ratio of the segments, in one order or the other. -/
def c17 : Prop :=
  ∀ (A B C D : Pt) (U W : ℕ → Pt), ConvexQuad A B C D → (∀ i < 2, U i ≠ W i) →
    ∃ Q : Pt, Constructible (given {A, B, C, D} 2 U W) Q ∧
      Cuts2 (convexHull ℝ {A, B, C, D}) A Q (dist (U 0) (W 0)) (dist (U 1) (W 1))

/-- `euclid-on-divisions-of-figures-p34`: For every convex quadrilateral ABCD and k ≥ 2 given segments there are constructible points Q_i such that lines A Q_i divide it into parts with areas in the ratios of the segments, counted from either side. -/
def c18 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (A B C D : Pt) (U W : ℕ → Pt), ConvexQuad A B C D → (∀ i < k, U i ≠ W i) →
    ∃ Q : ℕ → Pt, (∀ i, 1 ≤ i → i < k → Constructible (given {A, B, C, D} k U W) (Q i)) ∧
      CutsInRatio (convexHull ℝ {A, B, C, D}) k (fun _ => A) Q (fun i => dist (U i) (W i))

/-- `euclid-on-divisions-of-figures-p35`: For every convex quadrilateral ABCD, point V strictly inside side AB, and k ≥ 2 given segments there are constructible points Q_i such that lines V Q_i divide it into parts with areas in the ratios of the segments, counted from either side. -/
def c19 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (A B C D V : Pt) (U W : ℕ → Pt), ConvexQuad A B C D → Sbtw ℝ A V B →
    (∀ i < k, U i ≠ W i) →
    ∃ Q : ℕ → Pt, (∀ i, 1 ≤ i → i < k → Constructible (given {A, B, C, D, V} k U W) (Q i)) ∧
      CutsInRatio (convexHull ℝ {A, B, C, D}) k (fun _ => V) Q (fun i => dist (U i) (W i))

/-- `euclid-on-divisions-of-figures-b5`: For every sector ABG of a circle with centre B (angle ABG neither zero nor straight) there are two distinct parallel chords with end points constructible from A, B, G such that the part of the disc between them has the area of the sector. -/
def c20 : Prop :=
  ∀ A B G : Pt, AffineIndependent ℝ ![A, B, G] → dist G B = dist A B →
    ∃ P₁ Q₁ P₂ Q₂ : Pt, Constructible {A, B, G} P₁ ∧ Constructible {A, B, G} Q₁ ∧
      Constructible {A, B, G} P₂ ∧ Constructible {A, B, G} Q₂ ∧ ParChords B (dist A B) P₁ Q₁ P₂ Q₂ ∧
      area (between B (dist A B) P₁ Q₁ P₂) = area (sector A B G)

/-- `euclid-on-divisions-of-figures-b6`: For every acute angle ABG there are points A' on ray BA with BA' = BG, Z on GB extended beyond B, and E with BE = EZ = BG lying strictly between A' and Z, such that 3 * angle BZE = angle ABG. -/
def c21 : Prop :=
  ∀ A B G : Pt, A ≠ B → G ≠ B → 0 < ∠ A B G → ∠ A B G < π / 2 →
    ∃ A' E Z : Pt, (∃ c : ℝ, 0 < c ∧ A' = B + c • (A - B)) ∧ dist A' B = dist G B ∧
      Sbtw ℝ G B Z ∧ dist E B = dist G B ∧ dist E Z = dist G B ∧ Sbtw ℝ A' E Z ∧
      3 * ∠ B Z E = ∠ A B G

/-- **euclid-optics-4** (Prop. 4). "Of equal intervals lying on the same straight line, those seen from a greater
distance appear smaller. Let AB, BG, GD be equal intervals on one straight line, and let AE be drawn at right
angles, on which let the eye E lie. I say that AB will appear greater than BG, and BG than GD." The general enunciation (R3): equal intervals laid
off one after another from the foot `A` of the perpendicular `AE` (step `v`); each appears smaller than the one
before it. -/
def c22 : Prop :=
  ∀ (A E v : Pt), v ≠ 0 → E ≠ A → inner ℝ (E - A) v = 0 → ∀ i : ℕ,
    ∠ (A + ((i : ℝ) + 1) • v) E (A + ((i : ℝ) + 2) • v) < ∠ (A + (i : ℝ) • v) E (A + ((i : ℝ) + 1) • v)

/-- **euclid-optics-5** (Prop. 5). "Equal magnitudes standing at unequal distances appear unequal, and the one
lying nearer the eye always appears greater." (As in the figure: each magnitude is upright at its foot on the
line of sight, the distance being from the eye to the foot.) -/
def c23 : Prop :=
  ∀ A B C D E : Pt, A ≠ B → dist A B = dist C D → E ≠ B → E ≠ D → ∠ A B E = π / 2 → ∠ C D E = π / 2 →
    dist E B < dist E D → ∠ C E D < ∠ A E B

/-- **euclid-optics-6** (Prop. 6). "Parallel intervals seen from a distance appear unequal in width ... and the
nearer interval always greater than the farther ... Also for intervals lying below an elevated eye (with the
perpendicular from the eye to the underlying plane) ... so also the magnitudes will appear unequal in width."
Two parallel lines `P₁P₂`, `Q₁Q₂` with the widths `P₁Q₁`, `P₂Q₂` across them; the eye `E` anywhere in space
whose foot on each width (`R₁`, `R₂`) falls strictly between the lines (an eye between the lines in their plane,
or above the strip between them); the nearer width appears greater. -/
def c24 : Prop :=
  ∀ P₁ Q₁ P₂ Q₂ R₁ R₂ E : EuclideanSpace ℝ (Fin 3), P₁ ≠ Q₁ → P₁ ≠ P₂ → Q₂ - P₂ = Q₁ - P₁ →
    inner ℝ (P₂ - P₁) (Q₁ - P₁) = 0 → Sbtw ℝ P₁ R₁ Q₁ → Sbtw ℝ P₂ R₂ Q₂ →
    inner ℝ (E - R₁) (Q₁ - P₁) = 0 → inner ℝ (E - R₂) (Q₂ - P₂) = 0 → dist E R₁ < dist E R₂ →
    ∠ P₂ E Q₂ < ∠ P₁ E Q₁

/-- **euclid-optics-7** (Prop. 7). "Equal magnitudes lying on the same straight line, not placed next to one
another and standing at unequal distances from the eye, appear unequal. Let AB, GD be two equal magnitudes on the
same straight line AD, not next to one another, at unequal distances from the eye E, and let EA be greater than
ED. I say that GD will appear greater than AB." -/
def c25 : Prop :=
  ∀ A B C D E : Pt, A ≠ B → Sbtw ℝ A B C → D -ᵥ C = B -ᵥ A → E ∉ line[ℝ, A, B] → dist E D < dist E A →
    ∠ A E B < ∠ C E D


theorem c22_true : c22 := by
  intro A E v hv hEA h0 i
  have hl : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set l := ‖v‖ with hl_def
  set n : Pt := l⁻¹ • v with hn_def
  have hn : ‖n‖ = 1 := by
    rw [hn_def, norm_smul, norm_inv, norm_norm, ← hl_def]; field_simp
  have hvn : v = l • n := by rw [hn_def, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  set r : Pt := A - E with hr_def
  have hr : 0 < ‖r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEA.symm)
  have hrn : inner ℝ r n = 0 := by
    rw [hr_def, show A - E = -(E - A) by abel, inner_neg_left, hn_def, real_inner_smul_right, h0]; simp
  have e : ∀ t : ℝ, A + t • v - E = r + (t * l) • n := by
    intro t; rw [hvn, smul_smul, hr_def]; abel
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
  simp only [EuclideanGeometry.angle, vsub_eq_sub, e]
  rw [Ha.angle_formula r n hrn hn hr (by nlinarith : ((i:ℝ) + 1) * l < ((i:ℝ) + 2) * l),
    Ha.angle_formula r n hrn hn hr (by nlinarith : (i:ℝ) * l < ((i:ℝ) + 1) * l),
    show ((i:ℝ) + 2) * l - ((i:ℝ) + 1) * l = l by ring, show ((i:ℝ) + 1) * l - (i:ℝ) * l = l by ring]
  apply sub_lt_sub_left
  apply Real.arctan_strictMono
  apply div_lt_div_of_pos_right _ (mul_pos hl hr)
  nlinarith [mul_pos hl hl]

theorem c23_true : c23 := by
  intro A B C D E hAB hAC hEB hED h1 h2 hlt
  rw [EuclideanGeometry.angle_comm C E D, EuclideanGeometry.angle_comm A E B,
    EuclideanGeometry.angle_eq_arctan_of_angle_eq_pi_div_two h1 hEB,
    EuclideanGeometry.angle_eq_arctan_of_angle_eq_pi_div_two h2 hED]
  apply Real.arctan_strictMono
  rw [← hAC, dist_comm E B, dist_comm E D] at *
  exact div_lt_div_of_pos_left (dist_pos.mpr hAB) (dist_pos.mpr hEB.symm) hlt

theorem c24_true : c24 := by
  intro P₁ Q₁ P₂ Q₂ R₁ R₂ E hPQ hPP hw hperp hS1 hS2 hE1 hE2 hlt
  set w := Q₁ - P₁ with hw_def
  have hL : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPQ.symm)
  set L := ‖w‖ with hL_def
  set n := L⁻¹ • w with hn_def
  have hn : ‖n‖ = 1 := by
    rw [hn_def, norm_smul, norm_inv, norm_norm, ← hL_def]; field_simp
  have hwn : w = L • n := by rw [hn_def, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  obtain ⟨σ₁, -, hσ₁⟩ := hS1.wbtw
  obtain ⟨σ₂, -, hσ₂⟩ := hS2.wbtw
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hσ₁ hσ₂
  rw [hw] at hσ₂
  have hR1 : R₁ = P₁ + σ₁ • w := by rw [← hσ₁]; abel
  have hR2 : R₂ = P₂ + σ₂ • w := by rw [← hσ₂]; abel
  have hσ0 : σ₁ ≠ 0 := by
    rintro rfl; exact hS1.ne_left (by rw [hR1]; simp)
  have hσ1 : σ₁ ≠ 1 := by
    rintro rfl; exact hS1.ne_right (by rw [hR1, hw_def]; simp)
  have hww : inner ℝ w w = L ^ 2 := real_inner_self_eq_norm_sq w
  have k1 : inner ℝ (E - P₁) w = σ₁ * L ^ 2 := by
    have := hE1
    rw [hR1, show E - (P₁ + σ₁ • w) = (E - P₁) - σ₁ • w by abel, inner_sub_left, real_inner_smul_left,
      hww] at this
    linarith
  have k2 : inner ℝ (E - P₁) w = σ₂ * L ^ 2 := by
    have := hE2
    rw [hw, hR2, show E - (P₂ + σ₂ • w) = (E - P₁) - (P₂ - P₁) - σ₂ • w by abel, inner_sub_left,
      inner_sub_left, real_inner_smul_left, hww, hperp] at this
    linarith
  have hσ : σ₂ = σ₁ := mul_right_cancel₀ (pow_ne_zero 2 hL.ne') (k2.symm.trans k1)
  subst hσ
  -- the two widths seen from `E`
  have key : ∀ (P Q R : EuclideanSpace ℝ (Fin 3)), R = P + σ₂ • w → Q - P = w →
      inner ℝ (E - R) w = 0 → 0 < ‖R - E‖ →
      ∠ P E Q = π / 2 - Real.arctan ((‖R - E‖ ^ 2 + (-(σ₂ * L)) * ((1 - σ₂) * L)) / (L * ‖R - E‖)) := by
    intro P Q R hR hQ hER hpos
    have hrn : inner ℝ (R - E) n = 0 := by
      rw [hn_def, real_inner_smul_right, show R - E = -(E - R) by abel, inner_neg_left, hER]; simp
    have eP : P - E = (R - E) + (-(σ₂ * L)) • n := by
      rw [neg_smul, ← smul_smul, ← hwn, hR]; abel
    have eQ : Q - E = (R - E) + ((1 - σ₂) * L) • n := by
      rw [← smul_smul, ← hwn, sub_smul, one_smul, hR, ← hQ]; abel
    simp only [EuclideanGeometry.angle, vsub_eq_sub]
    rw [eP, eQ, Ha.angle_formula _ n hrn hn hpos (by nlinarith [hL] : -(σ₂ * L) < (1 - σ₂) * L),
      show (1 - σ₂) * L - -(σ₂ * L) = L by ring]
  have hσpos : 0 < σ₂ * (1 - σ₂) := by
    obtain ⟨σ', ⟨h0', h1'⟩, hσ'⟩ := hS1.wbtw
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hσ'
    have : σ' = σ₂ := by
      have h := hσ'.trans hσ₁.symm
      have : (σ' - σ₂) • w = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr (add_right_cancel h)
      rcases smul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h (sub_ne_zero.mpr hPQ.symm)
    subst this
    have : 0 < σ' := lt_of_le_of_ne h0' (Ne.symm hσ0)
    have : σ' < 1 := lt_of_le_of_ne h1' hσ1
    nlinarith
  rw [dist_comm E R₁, dist_comm E R₂, dist_eq_norm, dist_eq_norm] at hlt
  have hρ2 : 0 < ‖R₂ - E‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  rw [key P₂ Q₂ R₂ hR2 (hw.trans rfl) (by rw [← hw]; exact hE2) hρ2]
  rcases (norm_nonneg (R₁ - E)).eq_or_lt with h | h
  · have hER : E = R₁ := (sub_eq_zero.mp (norm_eq_zero.mp h.symm)).symm
    have hpi : ∠ P₁ E Q₁ = π := by rw [hER]; exact hS1.angle₁₂₃_eq_pi
    rw [hpi]
    have := Real.neg_pi_div_two_lt_arctan
      ((‖R₂ - E‖ ^ 2 + -(σ₂ * L) * ((1 - σ₂) * L)) / (L * ‖R₂ - E‖))
    linarith
  · rw [key P₁ Q₁ R₁ hR1 rfl hE1 h]
    apply sub_lt_sub_left
    apply Real.arctan_strictMono
    rw [div_lt_div_iff₀ (mul_pos hL h) (mul_pos hL hρ2)]
    have hK : 0 < σ₂ * (1 - σ₂) * L ^ 2 := by positivity
    nlinarith [mul_pos (mul_pos hL (sub_pos.mpr hlt)) (add_pos (mul_pos h hρ2) hK)]

theorem c25_true : c25 := by
  intro A B C D E hAB hABC hD hE hlt
  simp only [vsub_eq_sub] at hD
  have hl : 0 < ‖B - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm)
  set l := ‖B - A‖ with hl_def
  set n : Pt := l⁻¹ • (B - A) with hn_def
  have hn : ‖n‖ = 1 := by
    rw [hn_def, norm_smul, norm_inv, norm_norm, ← hl_def]; field_simp
  have hB : B - A = l • n := by rw [hn_def, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  set τ := inner ℝ (E - A) n with hτ
  set r : Pt := (A - E) + τ • n with hr_def
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hrn : inner ℝ r n = 0 := by
    rw [hr_def, inner_add_left, show A - E = -(E - A) by abel, inner_neg_left, real_inner_smul_left,
      hnn, ← hτ]; ring
  have hr : 0 < ‖r‖ := by
    rcases (norm_nonneg r).eq_or_lt with h | h
    · exfalso; apply hE
      have hr0 : r = 0 := norm_eq_zero.mp h.symm
      have : E = AffineMap.lineMap A B (τ / l) := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          show (τ / l) • (B - A) = τ • n by rw [hn_def, smul_smul, div_eq_mul_inv]]
        rw [hr_def] at hr0
        rw [← sub_eq_zero, show E - (τ • n + A) = -(A - E + τ • n) by abel, hr0, neg_zero]
      rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    · exact h
  obtain ⟨θ, ⟨hθ0, -⟩, hθ⟩ := hABC.wbtw
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hθ
  have hθpos : 0 < θ := by
    rcases hθ0.eq_or_lt with h | h
    · exfalso; apply hABC.ne_left; rw [← hθ, ← h]; simp
    · exact h
  set c := l / θ with hc_def
  have hc : 0 < c := div_pos hl hθpos
  have hCA : C - A = c • n := by
    have : B - A = θ • (C - A) := by rw [← hθ]; abel
    rw [hc_def, div_eq_mul_inv, mul_comm, ← smul_smul, ← hB, this, smul_smul,
      inv_mul_cancel₀ hθpos.ne', one_smul]
  have eA : A - E = r + (-τ) • n := by rw [hr_def, neg_smul]; abel
  have eB : B - E = r + (l - τ) • n := by rw [sub_smul, ← hB, hr_def]; abel
  have eC : C - E = r + (c - τ) • n := by rw [sub_smul, ← hCA, hr_def]; abel
  have eD : D - E = r + (c + l - τ) • n := by
    rw [sub_smul, add_smul, ← hCA, ← hB, ← hD, hr_def]; abel
  rw [dist_comm E D, dist_comm E A, dist_eq_norm, dist_eq_norm, eD, eA, Ha.norm_add_smul r n hrn hn,
    Ha.norm_add_smul r n hrn hn, Real.sqrt_lt_sqrt_iff (by positivity)] at hlt
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  rw [eA, eB, eC, eD, Ha.angle_formula r n hrn hn hr (by linarith : -τ < l - τ),
    Ha.angle_formula r n hrn hn hr (by linarith : c - τ < c + l - τ),
    show l - τ - -τ = l by ring, show c + l - τ - (c - τ) = l by ring]
  apply sub_lt_sub_left
  apply Real.arctan_strictMono
  apply div_lt_div_of_pos_right _ (mul_pos hl hr)
  have h3 : c + l - 2 * τ < 0 := by nlinarith
  nlinarith [mul_neg_of_pos_of_neg hc h3]

theorem c21_true : c21 := by
  intro A B G hAB hGB hθ0 hθ1
  obtain ⟨p, hp_def⟩ : ∃ p : Pt, p = A - B := ⟨_, rfl⟩
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = ∠ A B G := ⟨_, rfl⟩
  rw [← hθdef] at hθ0 hθ1 ⊢
  have hθp : θ = InnerProductGeometry.angle p (G - B) := by rw [hθdef, hp_def]; rfl
  have ha : 0 < ‖p‖ := by rw [hp_def]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hAB)
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = ‖p‖ := ⟨_, rfl⟩
  rw [← ha_def] at ha
  have hr : 0 < ‖G - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hGB)
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = ‖G - B‖ := ⟨_, rfl⟩
  rw [← hr_def] at hr
  obtain ⟨u, hu_def⟩ : ∃ u : Pt, u = r⁻¹ • (G - B) := ⟨_, rfl⟩
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, ← hr_def]; field_simp
  have hGu : G - B = r • u := by rw [hu_def, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hcos : Real.cos θ = inner ℝ p (G - B) / (a * r) := by
    rw [hθp, InnerProductGeometry.cos_angle, ← ha_def, ← hr_def]
  have hpu : inner ℝ p u = a * Real.cos θ := by
    rw [hu_def, real_inner_smul_right, hcos]; field_simp
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  obtain ⟨v', hv'_def⟩ : ∃ v' : Pt, v' = p - (inner ℝ p u) • u := ⟨_, rfl⟩
  have hv'u : inner ℝ v' u = 0 := by
    rw [hv'_def, inner_sub_left, real_inner_smul_left, huu]; ring
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hv'n : ‖v'‖ = a * Real.sin θ := by
    have h2 : ‖v'‖ ^ 2 = (a * Real.sin θ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hv'_def, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, huu,
        real_inner_comm p u, hpu, real_inner_self_eq_norm_sq, ← ha_def]
      linear_combination (-a ^ 2) * Real.sin_sq_add_cos_sq θ
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  have has : 0 < a * Real.sin θ := mul_pos ha hsin
  obtain ⟨v, hv_def⟩ : ∃ v : Pt, v = (a * Real.sin θ)⁻¹ • v' := ⟨_, rfl⟩
  have hv : ‖v‖ = 1 := by rw [hv_def, norm_smul, norm_inv, hv'n, Real.norm_eq_abs, abs_of_pos has]; field_simp
  have huv : inner ℝ u v = 0 := by rw [hv_def, real_inner_smul_right, real_inner_comm, hv'u]; ring
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hp : p = (a * Real.cos θ) • u + (a * Real.sin θ) • v := by
    rw [hv_def, smul_smul, mul_inv_cancel₀ has.ne', one_smul, hv'_def, hpu]; abel
  have hnorm : ∀ x y : ℝ, ‖x • u + y • v‖ = √(x ^ 2 + y ^ 2) := by
    intro x y
    rw [← Real.sqrt_sq (norm_nonneg (x • u + y • v)), ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, huu, hvv, huv, real_inner_comm u v, huv]
    ring_nf
  set φ := θ / 3 with hφ
  have hθ3 : θ = 3 * φ := by rw [hφ]; ring
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hc2 : 0 < Real.cos (2 * φ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hSs : Real.sin θ - Real.sin φ = 2 * Real.sin φ * Real.cos (2 * φ) := by
    rw [hθ3, Real.sin_three_mul, Real.cos_two_mul]
    linear_combination (-4 * Real.sin φ) * Real.sin_sq_add_cos_sq φ
  have hid : Real.sin φ * (2 * Real.cos φ + Real.cos θ) = Real.cos φ * Real.sin θ := by
    rw [hθ3, Real.sin_three_mul, Real.cos_three_mul]
    linear_combination (4 * Real.cos φ * Real.sin φ) * Real.sin_sq_add_cos_sq φ
  have hlt : Real.sin φ < Real.sin θ := by nlinarith [mul_pos hs hc2]
  set q := Real.sin φ / Real.sin θ with hq_def
  have hq0 : 0 < q := div_pos hs hsin
  have hq1 : q < 1 := (div_lt_one hsin).mpr hlt
  have hq : q * (2 * Real.cos φ + Real.cos θ) = Real.cos φ := by
    rw [hq_def, div_mul_eq_mul_div, hid]; field_simp
  have hA' : B + (r / a) • p - B = (r * Real.cos θ) • u + (r * Real.sin θ) • v := by
    rw [hp, smul_add, smul_smul, smul_smul, show r / a * (a * Real.cos θ) = r * Real.cos θ by field_simp,
      show r / a * (a * Real.sin θ) = r * Real.sin θ by field_simp]; abel
  set Z : Pt := B + (-(2 * r * Real.cos φ)) • u with hZ
  set E : Pt := B + (-(r * Real.cos φ)) • u + (r * Real.sin φ) • v with hE
  refine ⟨B + (r / a) • p, E, Z, ⟨r / a, div_pos hr ha, by rw [hp_def]⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, hA', hnorm, ← hr_def,
      show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq hr.le]
  · rw [sbtw_iff_mem_image_Ioo_and_ne]
    have hk : 0 < 1 + 2 * Real.cos φ := by linarith
    refine ⟨⟨(1 / (1 + 2 * Real.cos φ)), ⟨by positivity, by rw [div_lt_one hk]; linarith⟩, ?_⟩, ?_⟩
    · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hZ,
        show G = B + r • u by rw [← hGu]; abel]
      have : 1 / (1 + 2 * Real.cos φ) * (-(2 * r * Real.cos φ) - r) + r = 0 := by
        field_simp [hk.ne']; ring
      calc (1 / (1 + 2 * Real.cos φ)) • (B + -(2 * r * Real.cos φ) • u - (B + r • u)) + (B + r • u)
          = B + ((1 / (1 + 2 * Real.cos φ)) * (-(2 * r * Real.cos φ) - r) + r) • u := by module
        _ = B := by rw [this, zero_smul, add_zero]
    · intro h
      have h1 : inner ℝ (G - B) u = inner ℝ (Z - B) u := by rw [h]
      rw [hGu, hZ, add_sub_cancel_left, real_inner_smul_left, real_inner_smul_left, huu] at h1
      nlinarith
  · rw [dist_eq_norm, dist_eq_norm G B, hE, show B + -(r * Real.cos φ) • u + (r * Real.sin φ) • v - B
        = (-(r * Real.cos φ)) • u + (r * Real.sin φ) • v by abel, hnorm, ← hr_def,
      show (-(r * Real.cos φ)) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 by
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ, Real.sqrt_sq hr.le]
  · rw [dist_eq_norm, dist_eq_norm G B, hE, hZ, show B + -(r * Real.cos φ) • u + (r * Real.sin φ) • v
        - (B + -(2 * r * Real.cos φ) • u) = (r * Real.cos φ) • u + (r * Real.sin φ) • v by module,
      hnorm, ← hr_def, show (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 by
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ, Real.sqrt_sq hr.le]
  · rw [sbtw_iff_mem_image_Ioo_and_ne]
    have hA'' : B + (r / a) • p = B + (r * Real.cos θ) • u + (r * Real.sin θ) • v := by
      rw [sub_eq_iff_eq_add'.mp hA']; abel
    refine ⟨⟨1 - q, ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hA'', hZ, hE]
      have e1 : r * Real.cos θ + (1 - q) * (-(2 * r * Real.cos φ) - r * Real.cos θ)
          = -(r * Real.cos φ) := by linear_combination r * hq
      have e2 : r * Real.sin θ + (1 - q) * (-(r * Real.sin θ)) = r * Real.sin φ := by
        rw [hq_def]; field_simp; ring
      calc (1 - q) • (B + -(2 * r * Real.cos φ) • u - (B + (r * Real.cos θ) • u + (r * Real.sin θ) • v))
            + (B + (r * Real.cos θ) • u + (r * Real.sin θ) • v)
          = B + (r * Real.cos θ + (1 - q) * (-(2 * r * Real.cos φ) - r * Real.cos θ)) • u
            + (r * Real.sin θ + (1 - q) * (-(r * Real.sin θ))) • v := by module
        _ = _ := by rw [e1, e2]
    · intro h
      have h1 : inner ℝ (B + (r / a) • p - B) v = inner ℝ (Z - B) v := by rw [h]
      rw [hA', hZ, add_sub_cancel_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, huv, hvv] at h1
      nlinarith [mul_pos hr hsin]
  · have eBZ : B - Z = (2 * r * Real.cos φ) • u := by rw [hZ]; module
    have eEZ : E - Z = r • (Real.cos φ • u + Real.sin φ • v) := by rw [hE, hZ]; module
    simp only [EuclideanGeometry.angle, vsub_eq_sub]
    rw [eBZ, eEZ, InnerProductGeometry.angle_smul_left_of_pos _ _ (by positivity),
      InnerProductGeometry.angle_smul_right_of_pos _ _ hr]
    have hn1 : ‖Real.cos φ • u + Real.sin φ • v‖ = 1 := by
      rw [hnorm, show Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 by
        linear_combination Real.sin_sq_add_cos_sq φ, Real.sqrt_one]
    have hin : inner ℝ u (Real.cos φ • u + Real.sin φ • v) = Real.cos φ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, huu, huv]; ring
    unfold InnerProductGeometry.angle
    rw [hin, hu, hn1, mul_one, div_one, Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
    linarith

end OldestOpen.Listed.r3u04
