import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Euclid, *Elements* XIII.4 – XIII.18 (unit r3u03, half a)

Conventions.
* Plane geometry is in `OldestOpen.Euclid.Pt`; space is `E3 = EuclideanSpace ℝ (Fin 3)`.
* Lines and magnitudes are positive reals. A line `a` cut in extreme and mean ratio (Def. VI.3) with greater segment
  `g` and lesser `l`: `EMR a g l`, i.e. `a = g + l` and `a : g = g : l` (all positive).
* Book X notions, relative to the rational line `ρ` set out (Defs. X.1 – X.4): `IsQ r` (r is a rational number),
  rational line `RatLine ρ x` (commensurable with `ρ` in length or in square only), rational area, commensurable
  in length (`CommL`) and in square (`CommSq`), medial area (X.21: rectangle contained by rational lines
  commensurable in square only), apotome (X.73: `a - b`, `a`, `b` rational and commensurable in square only),
  minor (X.76: `a - b`, `a`, `b` incommensurable in square, the sum of their squares rational, the rectangle
  contained by them medial).
* The side of the equilateral `n`-gon inscribed in a circle of radius `r` (IV.11, IV.15, IV.16) is the chord cutting
  off the `n`-th part of the circumference, of central angle `2π/n`: `side n r = 2 r sin (π/n)`. The equilateral
  pentagon inscribed in a circle is the one of IV.11 (not the star).
* A pentagon is five points `P 0, …, P 4` in convex position in this cyclic order (each side line leaves the other
  three vertices strictly on one side, the same side for all sides); its angle at `P i` is `∠ P(i-1) P(i) P(i+1)`.
* Solids (rule R15, Defs. XI.25 – 29, and XIII.13's pyramid of four equilateral triangles): a solid is the convex
  hull of finitely many points with nonempty interior; its faces are its sections by supporting planes that span a
  plane. A solid is "contained by `m` equal regular `k`-gons" when it has exactly `m` faces and each is the image
  under an isometry of space of the standard convex regular `k`-gon of side `s`. Pyramid (regular tetrahedron):
  4 triangles; octahedron 8 triangles; cube 6 squares; icosahedron 20 triangles; dodecahedron 12 pentagons.
  "Comprehended in a sphere" (centre `c`, radius `R`): every vertex (extreme point) lies on the sphere.
* Constructions in space (XIII.13 – 17): the library's `Constructible` is planar, so these assert that the solid
  exists inscribed in any given sphere, with the stated property. In XIII.16, 17 (and XIII.18) the sphere's diameter
  is rational (relative to the rational line set out), as in Euclid's proofs.
* XIII.16 porism: "the circle from which the icosahedron is described" is the circle whose inscribed pentagon has
  the icosahedron's side (Euclid's construction).
* XIII.17 (in proof), VI.32: as in Euclid's figure, the corresponding sides point the same way (rule R8).
* XIII.17 (in proof), the doubled lines: `NO = OX` as in Euclid's figure (halves of the cube's side), and the greater
  segments `OR`, `OS` lie next to `O`, so `RS = OR + OS` and the rest of `NX` is `NR + SX`.
* XIII.18 "in rational ratios" (ἐν λόγοις ῥητοῖς): the squares are commensurable (the ratios found are 4 : 3, 2 : 1,
  3 : 2 in square). The icosahedron's side is minor and the dodecahedron's apotome relative to the sphere's diameter
  taken as the rational line.
* XIII.18 "no other figure": rules R8, R17, the reading Euclid's proof uses. The figure is contained by equal
  equilateral and equiangular faces and every vertex lies in the same number of faces (each solid angle is made of
  the same number of plane angles, which is all Euclid's count of solid angles uses); the conclusion is that it is
  one of the five (faces 4, 8, 20 triangles, 6 squares, 12 pentagons). Without this the words fail (the double
  pyramid of six equilateral triangles).
* XIII.18 "to set out the sides of the five figures and compare them" is a programme whose content is the separate
  claims that follow; it is not stated by itself.
-/

open Real EuclideanGeometry OldestOpen.Euclid

/-- Closes an identity between rational multiples (used for the `IsQ` side conditions). -/
macro "qeq3a" : tactic => `(tactic| (push_cast; (try simp only [div_pow, mul_pow,
  Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]); first | ring1 | (field_simp; done) | (field_simp; ring1) |
  (field_simp; simp only [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]; ring1)))

namespace OldestOpen.Listed.r3u03

namespace Ha

/-- `r` is a rational number. -/
def IsQ (r : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = r

/-- Def. X.3: `x` is rational relative to `ρ` (commensurable with it in length or in square only). -/
def RatLine (ρ x : ℝ) : Prop := IsQ ((x / ρ) ^ 2)

/-- Def. X.4: a rational area. -/
def RatArea (ρ A : ℝ) : Prop := IsQ (A / ρ ^ 2)

/-- Def. X.1: commensurable in length. -/
def CommL (x y : ℝ) : Prop := IsQ (x / y)

/-- Def. X.2: commensurable in square. -/
def CommSq (x y : ℝ) : Prop := IsQ (x ^ 2 / y ^ 2)

/-- X.21: a medial area. -/
def MedArea (ρ A : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ RatLine ρ a ∧ RatLine ρ b ∧ CommSq a b ∧ ¬ CommL a b ∧ A = a * b

/-- X.73: the apotome. -/
def Apotome (ρ x : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < b ∧ b < a ∧ RatLine ρ a ∧ RatLine ρ b ∧ CommSq a b ∧ ¬ CommL a b ∧ x = a - b

/-- X.76: the minor. -/
def Minor (ρ x : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < b ∧ b < a ∧ ¬ CommSq a b ∧ RatArea ρ (a ^ 2 + b ^ 2) ∧ MedArea ρ (a * b) ∧ x = a - b

/-- Def. VI.3: `a` cut in extreme and mean ratio, greater segment `g`, lesser `l`. -/
def EMR (a g l : ℝ) : Prop := 0 < g ∧ 0 < l ∧ a = g + l ∧ a / g = g / l

/-- The side of the equilateral `n`-gon inscribed in a circle of radius `r`. -/
noncomputable def side (n : ℕ) (r : ℝ) : ℝ := 2 * r * Real.sin (π / n)

/-- Planar cross product. -/
def cr (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

/-- A pentagon `P 0 … P 4` in convex position. -/
def ConvexPent (P : Fin 5 → Pt) : Prop :=
  (∀ i j : Fin 5, j ≠ i → j ≠ i + 1 → 0 < cr (P (i + 1) - P i) (P j - P i)) ∨
    (∀ i j : Fin 5, j ≠ i → j ≠ i + 1 → cr (P (i + 1) - P i) (P j - P i) < 0)

/-- Equilateral pentagon. -/
def Equilat (P : Fin 5 → Pt) : Prop := ∀ i : Fin 5, dist (P i) (P (i + 1)) = dist (P 0) (P 1)

/-- The angle of the pentagon at `P i`. -/
noncomputable def ang (P : Fin 5 → Pt) (i : Fin 5) : ℝ := ∠ (P (i - 1)) (P i) (P (i + 1))

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A face of the convex solid `K`: its section by a supporting plane, spanning a plane. -/
def IsFace (K F : Set E3) : Prop :=
  ∃ (u : E3) (b : ℝ), u ≠ 0 ∧ (∀ x ∈ K, inner ℝ u x ≤ b) ∧ F = {x ∈ K | inner ℝ u x = b} ∧
    Module.finrank ℝ (vectorSpan ℝ F) = 2

/-- The standard convex regular `k`-gon of side `s` in the plane `z = 0`. -/
noncomputable def stdPoly (k : ℕ) (s : ℝ) : Set E3 :=
  convexHull ℝ (Set.range fun j : Fin k =>
    !₂[s / (2 * Real.sin (π / k)) * Real.cos (2 * π * j / k),
      s / (2 * Real.sin (π / k)) * Real.sin (2 * π * j / k), 0])

/-- `F` is an equilateral and equiangular `k`-gon of side `s`. -/
def IsRegPoly (k : ℕ) (s : ℝ) (F : Set E3) : Prop := ∃ e : E3 ≃ᵢ E3, F = e '' stdPoly k s

/-- `K` is a solid contained by `m` equal regular `k`-gons of side `s`. -/
def Contained (K : Set E3) (m k : ℕ) (s : ℝ) : Prop :=
  0 < s ∧ (∃ V : Finset E3, K = convexHull ℝ (V : Set E3)) ∧ (interior K).Nonempty ∧
    ∃ Fs : Finset (Set E3), Fs.card = m ∧ (∀ F, F ∈ Fs ↔ IsFace K F) ∧ ∀ F ∈ Fs, IsRegPoly k s F

/-- XIII.13: the pyramid of four equilateral triangles. -/
def Pyramid (K : Set E3) (s : ℝ) : Prop := Contained K 4 3 s
/-- Def. XI.26: octahedron. -/
def Octa (K : Set E3) (s : ℝ) : Prop := Contained K 8 3 s
/-- Def. XI.25: cube. -/
def Cube (K : Set E3) (s : ℝ) : Prop := Contained K 6 4 s
/-- Def. XI.27: icosahedron. -/
def Icosa (K : Set E3) (s : ℝ) : Prop := Contained K 20 3 s
/-- Def. XI.28: dodecahedron. -/
def Dodeca (K : Set E3) (s : ℝ) : Prop := Contained K 12 5 s

/-- `K` is comprehended in the sphere of centre `c`, radius `R`. -/
def InSphere (K : Set E3) (c : E3) (R : ℝ) : Prop :=
  0 < R ∧ ∀ x ∈ Set.extremePoints ℝ K, dist x c = R

/-! ### Helper lemmas -/

lemma s5sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma s5gt1 : 1 < √5 := by
  rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
lemma s5lt3 : √5 < 3 := by
  rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
lemma s5lt : √5 < 5 / 2 := by nlinarith [s5sq, Real.sqrt_nonneg 5]

lemma notQ5 : ¬ IsQ √5 := by
  rintro ⟨q, hq⟩
  have h := Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
  push_cast at h
  exact h ⟨q, hq⟩

lemma isQ_mul {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, by push_cast; ring⟩
lemma isQ_div {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x / y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a / b, by push_cast; ring⟩
lemma isQ_sub {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x - y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a - b, by push_cast; ring⟩
lemma isQ_num (n : ℕ) : IsQ n := ⟨n, by push_cast; ring⟩
lemma isQ_of_eq {x y : ℝ} (h : IsQ x) (e : x = y) : IsQ y := e ▸ h

lemma eq_of_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ^ 2 = y ^ 2) : x = y := by
  have h' : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h'' | h'' <;> linarith

lemma eq_of_sq0 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (h : x ^ 2 = y ^ 2) : x = y := by
  have h' : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h'' | h'' <;> linarith

lemma emr_of {a : ℝ} (ha : 0 < a) : EMR a (a * (√5 - 1) / 2) (a * (3 - √5) / 2) := by
  have h1 := s5gt1; have h3 := s5lt3
  have p1 : 0 < a * (√5 - 1) / 2 := by have := mul_pos ha (sub_pos.2 h1); linarith
  have p2 : 0 < a * (3 - √5) / 2 := by have := mul_pos ha (sub_pos.2 h3); linarith
  refine ⟨p1, p2, by ring, ?_⟩
  rw [div_eq_div_iff p1.ne' p2.ne']
  linear_combination (-a ^ 2 / 4) * s5sq

lemma emr_eq {a g l : ℝ} (h : EMR a g l) : g = a * (√5 - 1) / 2 ∧ l = a * (3 - √5) / 2 := by
  obtain ⟨hg, hl, hs, hr⟩ := h
  rw [div_eq_div_iff hg.ne' hl.ne'] at hr
  have h1 := s5gt1
  have e : (g - a * (√5 - 1) / 2) * (g + a * (√5 + 1) / 2) = 0 := by
    subst hs; linear_combination (-1 : ℝ) * hr - ((g + l) ^ 2 / 4) * s5sq
  have ha : 0 < a := by linarith
  rcases mul_eq_zero.1 e with e | e
  · constructor <;> linarith
  · nlinarith [mul_pos ha (show (0 : ℝ) < √5 by linarith)]

lemma sin_pi_div_five_sq : Real.sin (π / 5) ^ 2 = (5 - √5) / 8 := by
  rw [Real.sin_sq, Real.cos_pi_div_five]; linear_combination (-1 / 16 : ℝ) * s5sq

lemma side6 (r : ℝ) : side 6 r = r := by
  simp only [side]; push_cast; rw [Real.sin_pi_div_six]; ring

lemma side10 (r : ℝ) : side 10 r = r * (√5 - 1) / 2 := by
  simp only [side]; push_cast
  have : Real.sin (π / 10) = Real.cos (2 * (π / 5)) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; ring
  rw [this, Real.cos_two_mul, Real.cos_pi_div_five]
  linear_combination (r / 4) * s5sq

lemma side5_sq (r : ℝ) : side 5 r ^ 2 = r ^ 2 * (5 - √5) / 2 := by
  simp only [side]; push_cast
  rw [mul_pow, sin_pi_div_five_sq]; ring

lemma side5_pos {r : ℝ} (hr : 0 < r) : 0 < side 5 r := by
  simp only [side]; push_cast
  have : 0 < Real.sin (π / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  exact mul_pos (mul_pos two_pos hr) this

lemma dsq (X Y : Pt) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma inner_coord (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  ring

/-- Three points on a circle of `R = r^2` with equal mutual distances. -/
lemma eqtri_key (a0 a1 b0 b1 c0 c1 R : ℝ) (hR : 0 < R) (ha : a0 ^ 2 + a1 ^ 2 = R)
    (hb : b0 ^ 2 + b1 ^ 2 = R) (hc : c0 ^ 2 + c1 ^ 2 = R)
    (h1 : (a0 - b0) ^ 2 + (a1 - b1) ^ 2 = (b0 - c0) ^ 2 + (b1 - c1) ^ 2)
    (h2 : (b0 - c0) ^ 2 + (b1 - c1) ^ 2 = (c0 - a0) ^ 2 + (c1 - a1) ^ 2)
    (hne : (a0 - b0) ^ 2 + (a1 - b1) ^ 2 ≠ 0) :
    (a0 - b0) ^ 2 + (a1 - b1) ^ 2 = 3 * R := by
  have e1 : a0 * b0 + a1 * b1 = b0 * c0 + b1 * c1 := by linear_combination (ha - hc - h1) / 2
  have e2 : b0 * c0 + b1 * c1 = c0 * a0 + c1 * a1 := by linear_combination (hb - ha - h2) / 2
  have Ea : (a0 * b1 - a1 * b0) * (a0 * b0 + a1 * b1) + (b0 * c1 - b1 * c0) * R +
      (c0 * a1 - c1 * a0) * (a0 * b0 + a1 * b1) = 0 := by
    linear_combination (a0 * b1 - a1 * b0) * e1 + (a0 * b1 - a1 * b0) * e2 - (b0 * c1 - b1 * c0) * ha
  have Eb : (a0 * b1 - a1 * b0) * (a0 * b0 + a1 * b1) + (b0 * c1 - b1 * c0) * (a0 * b0 + a1 * b1) +
      (c0 * a1 - c1 * a0) * R = 0 := by
    linear_combination (a0 * b1 - a1 * b0) * e1 - (c0 * a1 - c1 * a0) * hb
  have Ec : (a0 * b1 - a1 * b0) * R + (b0 * c1 - b1 * c0) * (a0 * b0 + a1 * b1) +
      (c0 * a1 - c1 * a0) * (a0 * b0 + a1 * b1) = 0 := by
    linear_combination -(a0 * b1 - a1 * b0) * hc + (b0 * c1 - b1 * c0) * (e1 + e2) + (c0 * a1 - c1 * a0) * e1
  have hRp : R - (a0 * b0 + a1 * b1) ≠ 0 := by
    intro h; apply hne; linear_combination ha + hb + 2 * h
  have hYZ : b0 * c1 - b1 * c0 = c0 * a1 - c1 * a0 := by
    have : (R - (a0 * b0 + a1 * b1)) * ((b0 * c1 - b1 * c0) - (c0 * a1 - c1 * a0)) = 0 := by
      linear_combination Ea - Eb
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hRp
    · linarith
  have hZX : c0 * a1 - c1 * a0 = a0 * b1 - a1 * b0 := by
    have : (R - (a0 * b0 + a1 * b1)) * ((c0 * a1 - c1 * a0) - (a0 * b1 - a1 * b0)) = 0 := by
      linear_combination Eb - Ec
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hRp
    · linarith
  have hsum : 0 ≤ 3 * R + 6 * (a0 * b0 + a1 * b1) := by
    nlinarith [sq_nonneg (a0 + b0 + c0), sq_nonneg (a1 + b1 + c1)]
  by_cases hX : a0 * b1 - a1 * b0 = 0
  · have lag : (a0 * b1 - a1 * b0) ^ 2 = R * R - (a0 * b0 + a1 * b1) ^ 2 := by
      linear_combination (b0 ^ 2 + b1 ^ 2) * ha + R * hb
    rw [hX] at lag
    have : (R - (a0 * b0 + a1 * b1)) * (R + (a0 * b0 + a1 * b1)) = 0 := by linear_combination -lag
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hRp
    · nlinarith
  · have : (a0 * b1 - a1 * b0) * (R + 2 * (a0 * b0 + a1 * b1)) = 0 := by
      rw [hYZ, hZX] at Ec; linear_combination Ec
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hX
    · linear_combination ha + hb - h

end Ha

open Ha

/-- `euclid-elements-xiii-4` (Elements XIII.4). "If a straight line be cut in extreme and mean ratio, the square on
the whole and that on the lesser segment together are triple of the square on the greater segment." -/
def c01 : Prop := ∀ a g l : ℝ, EMR a g l → a ^ 2 + l ^ 2 = 3 * g ^ 2

/-- `euclid-elements-xiii-5` (Elements XIII.5). "If a straight line be cut in extreme and mean ratio, and there be
added to it a straight line equal to the greater segment, the whole straight line has been cut in extreme and mean
ratio, and the original straight line is the greater segment." -/
def c02 : Prop := ∀ a g l : ℝ, EMR a g l → EMR (a + g) a g

/-- `euclid-elements-xiii-6` (Elements XIII.6). "If a rational straight line be cut in extreme and mean ratio, each
of the segments is the irrational straight line called apotome." -/
def c03 : Prop :=
  ∀ ρ a g l : ℝ, 0 < ρ → 0 < a → RatLine ρ a → EMR a g l → Apotome ρ g ∧ Apotome ρ l

/-- `euclid-elements-xiii-7` (Elements XIII.7). "If three angles of an equilateral pentagon, taken either in order
or not in order, be equal, the pentagon will be equiangular." -/
def c04 : Prop :=
  ∀ P : Fin 5 → Pt, ConvexPent P → Equilat P → ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
    ang P i = ang P j → ang P j = ang P k → ∀ m : Fin 5, ang P m = ang P 0

/-- `euclid-elements-xiii-8` (Elements XIII.8). "If in an equilateral and equiangular pentagon straight lines subtend
two angles taken in order, they cut one another in extreme and mean ratio, and their greater segments are equal to
the side of the pentagon." Pentagon `ABCDE` (`A = P i`); `BE` subtends the angle at `A`, `AC` that at `B`. -/
def c05 : Prop :=
  ∀ P : Fin 5 → Pt, ConvexPent P → Equilat P → (∀ i, ang P i = ang P 0) → ∀ i : Fin 5,
    let A := P i; let B := P (i + 1); let C := P (i + 2); let E := P (i - 1)
    ∃ H : Pt, Sbtw ℝ A H C ∧ Sbtw ℝ B H E ∧
      EMR (dist B E) (dist E H) (dist H B) ∧ EMR (dist A C) (dist C H) (dist H A) ∧
      dist E H = dist A B ∧ dist C H = dist A B

/-- `euclid-elements-xiii-9` (Elements XIII.9). "If the side of the hexagon and that of the decagon inscribed in the
same circle be added together, the whole straight line has been cut in extreme and mean ratio, and its greater
segment is the side of the hexagon." -/
def c06 : Prop := ∀ r : ℝ, 0 < r → EMR (side 6 r + side 10 r) (side 6 r) (side 10 r)

/-- `euclid-elements-xiii-10` (Elements XIII.10). "If an equilateral pentagon be inscribed in a circle, the square on
the side of the pentagon is equal to the squares on the side of the hexagon and on that of the decagon inscribed in
the same circle." -/
def c07 : Prop := ∀ r : ℝ, 0 < r → side 5 r ^ 2 = side 6 r ^ 2 + side 10 r ^ 2

/-- `euclid-elements-xiii-11` (Elements XIII.11). "If in a circle which has its diameter rational an equilateral
pentagon be inscribed, the side of the pentagon is the irrational straight line called minor." -/
def c08 : Prop := ∀ ρ d : ℝ, 0 < ρ → 0 < d → RatLine ρ d → Minor ρ (side 5 (d / 2))

/-- `euclid-elements-xiii-11-c1` (Elements XIII.11, in the proof). "And since the square on BK is five times the
square on KM, the square on BK has to the square on KM the ratio which 5 has to 1; therefore, convertendo, the square
on BK has to the square on N the ratio which 5 has to 4, not that which a square number has to a square number;
therefore BK is incommensurable with N." (`N^2 = BK^2 - KM^2`.) -/
def c09 : Prop :=
  ∀ BK KM N : ℝ, 0 < BK → 0 < KM → 0 < N → BK ^ 2 = 5 * KM ^ 2 → N ^ 2 = BK ^ 2 - KM ^ 2 →
    BK ^ 2 / KM ^ 2 = 5 ∧ BK ^ 2 / N ^ 2 = 5 / 4 ∧
    ¬ (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (5 : ℝ) / 4 = (m : ℝ) ^ 2 / (n : ℝ) ^ 2) ∧ ¬ CommL BK N

/-- `euclid-elements-xiii-12` (Elements XIII.12). "If an equilateral triangle be inscribed in a circle, the square on
the side of the triangle is triple of the square on the radius of the circle." -/
def c10 : Prop :=
  ∀ (O A B C : Pt) (r : ℝ), 0 < r → AffineIndependent ℝ ![A, B, C] →
    dist A O = r → dist B O = r → dist C O = r → dist A B = dist B C → dist B C = dist C A →
    dist A B ^ 2 = 3 * r ^ 2

/-- `euclid-elements-xiii-13` (Elements XIII.13). "To construct a pyramid, to comprehend it in a given sphere, and to
prove that the square on the diameter of the sphere is one and a half times the square on the side of the
pyramid." -/
def c11 : Prop :=
  ∀ (c : E3) (R : ℝ), 0 < R → ∃ (K : Set E3) (s : ℝ), Pyramid K s ∧ InSphere K c R ∧
    (2 * R) ^ 2 = 3 / 2 * s ^ 2

/-- `euclid-elements-xiii-13-lemma` (Elements XIII.13, lemma). "It is to be proved that, as AB is to BC, so is the
square on AD to the square on DC." (`D` on the semicircle on `AB`, `DC` perpendicular to `AB`.) -/
def c12 : Prop :=
  ∀ A B C D : Pt, A ≠ B → dist D (midpoint ℝ A B) = dist A B / 2 → D ≠ A → D ≠ B →
    C ∈ line[ℝ, A, B] → inner ℝ (D - C) (B - A) = 0 →
    dist A B / dist B C = dist A D ^ 2 / dist D C ^ 2

/-- `euclid-elements-xiii-14` (Elements XIII.14). "To construct an octahedron and comprehend it in a sphere, as in
the preceding case; and to prove that the square on the diameter of the sphere is double of the square on the side
of the octahedron." -/
def c13 : Prop :=
  ∀ (c : E3) (R : ℝ), 0 < R → ∃ (K : Set E3) (s : ℝ), Octa K s ∧ InSphere K c R ∧ (2 * R) ^ 2 = 2 * s ^ 2

/-- `euclid-elements-xiii-15` (Elements XIII.15). "To construct a cube and comprehend it in a sphere, like the
pyramid; and to prove that the square on the diameter of the sphere is triple of the square on the side of the
cube." -/
def c14 : Prop :=
  ∀ (c : E3) (R : ℝ), 0 < R → ∃ (K : Set E3) (s : ℝ), Cube K s ∧ InSphere K c R ∧ (2 * R) ^ 2 = 3 * s ^ 2

/-- `euclid-elements-xiii-16` (Elements XIII.16). "To construct an icosahedron and comprehend it in a sphere, like the
aforesaid figures; and to prove that the side of the icosahedron is the irrational straight line called minor."
(The sphere's diameter rational.) -/
def c15 : Prop :=
  ∀ (ρ : ℝ) (c : E3) (R : ℝ), 0 < ρ → 0 < R → RatLine ρ (2 * R) →
    ∃ (K : Set E3) (s : ℝ), Icosa K s ∧ InSphere K c R ∧ Minor ρ s

/-- `euclid-elements-xiii-16-por` (Elements XIII.16, porism). "From this it is manifest that the square on the
diameter of the sphere is five times the square on the radius of the circle from which the icosahedron has been
described, and that the diameter of the sphere is compounded of the side of the hexagon and two of the sides of the
decagon inscribed in the same circle." -/
def c16 : Prop :=
  ∀ (c : E3) (R : ℝ) (K : Set E3) (s r : ℝ), Icosa K s → InSphere K c R → 0 < r → side 5 r = s →
    (2 * R) ^ 2 = 5 * r ^ 2 ∧ 2 * R = side 6 r + 2 * side 10 r

/-- `euclid-elements-xiii-17` (Elements XIII.17). "To construct a dodecahedron and comprehend it in a sphere, like the
aforesaid figures, and to prove that the side of the dodecahedron is the irrational straight line called apotome."
(The sphere's diameter rational.) -/
def c17 : Prop :=
  ∀ (ρ : ℝ) (c : E3) (R : ℝ), 0 < ρ → 0 < R → RatLine ρ (2 * R) →
    ∃ (K : Set E3) (s : ℝ), Dodeca K s ∧ InSphere K c R ∧ Apotome ρ s

/-- `euclid-elements-xiii-17-c1` (Elements XIII.17, in the proof). "If two triangles having two sides proportional to
two sides, as ΨΟΘ, ΘΤΧ, be placed together at one angle so that their corresponding sides are also parallel, the
remaining straight lines will be in a straight line." Triangles `ΨΟΘ`, `ΘΤΧ`, `ΘΟ : ΟΨ = ΧΤ : ΤΘ`, `ΘΟ ∥ ΤΧ`,
`ΤΘ ∥ ΟΨ` (same sense); then `ΨΘ`, `ΘΧ` are in a straight line. -/
def c18 : Prop :=
  ∀ Ψ Ο Θ Τ Χ : Pt, AffineIndependent ℝ ![Ο, Ψ, Θ] → AffineIndependent ℝ ![Τ, Θ, Χ] →
    dist Θ Ο / dist Ο Ψ = dist Χ Τ / dist Τ Θ →
    (∃ r : ℝ, 0 < r ∧ Θ - Τ = r • (Ψ - Ο)) → (∃ r : ℝ, 0 < r ∧ Χ - Τ = r • (Θ - Ο)) → Sbtw ℝ Ψ Θ Χ

/-- `euclid-elements-xiii-17-c2` (Elements XIII.17, in the proof). "For since, when NO is cut in extreme and mean
ratio, RO is the greater segment, and, when OX is cut in extreme and mean ratio, OS is the greater segment,
therefore, when the whole NX is cut in extreme and mean ratio, RS is the greater segment. (For since, as NO is to
OR, so is OR to RN, the same is true of the doubles.)" `NO = OX`; `RS = RO + OS`. -/
def c19 : Prop :=
  ∀ NO OX RO OS RN SX : ℝ, NO = OX → EMR NO RO RN → EMR OX OS SX → EMR (NO + OX) (RO + OS) (RN + SX)

/-- `euclid-elements-xiii-17-por` (Elements XIII.17, porism). "From this it is manifest that, when the side of the cube
is cut in extreme and mean ratio, the greater segment is the side of the dodecahedron." (Cube and dodecahedron
comprehended in the same sphere.) -/
def c20 : Prop :=
  ∀ (c : E3) (R : ℝ) (K L : Set E3) (s e : ℝ), Cube K s → InSphere K c R → Dodeca L e → InSphere L c R →
    EMR s e (s - e)

/-- `euclid-elements-xiii-18-c1` (Elements XIII.18). "And since the diameter of the sphere was proved to be in square
one and a half times the side AF of the pyramid, double of the side BE of the octahedron, and triple of the side FB
of the cube, therefore, of parts of which the square on the diameter is six, the square on the side of the pyramid
is four, that of the octahedron three, and that of the cube two. Therefore the square on the side of the pyramid is
four-thirds of the square on the side of the octahedron, and double of the square on the side of the cube; and the
square on the side of the octahedron is one and a half times the square on the side of the cube." -/
def c22 : Prop :=
  ∀ (c : E3) (R : ℝ) (K1 K2 K3 : Set E3) (t o q : ℝ), Pyramid K1 t → InSphere K1 c R → Octa K2 o →
    InSphere K2 c R → Cube K3 q → InSphere K3 c R →
    (2 * R) ^ 2 = 3 / 2 * t ^ 2 ∧ (2 * R) ^ 2 = 2 * o ^ 2 ∧ (2 * R) ^ 2 = 3 * q ^ 2 ∧
    (t ^ 2 / (2 * R) ^ 2 = 4 / 6 ∧ o ^ 2 / (2 * R) ^ 2 = 3 / 6 ∧ q ^ 2 / (2 * R) ^ 2 = 2 / 6) ∧
    t ^ 2 / o ^ 2 = 4 / 3 ∧ t ^ 2 / q ^ 2 = 2 ∧ o ^ 2 / q ^ 2 = 3 / 2

/-- `euclid-elements-xiii-18-c2` (Elements XIII.18). "The aforesaid sides of the three figures, I mean of the pyramid,
the octahedron and the cube, are to one another in rational ratios. But the remaining two, I mean the side of the
icosahedron and the side of the dodecahedron, are neither in rational ratios to one another nor to the aforesaid
sides; for they are irrational, the one being minor and the other an apotome." -/
def c23 : Prop :=
  ∀ (c : E3) (R : ℝ) (K1 K2 K3 K4 K5 : Set E3) (t o q i e : ℝ),
    Pyramid K1 t → InSphere K1 c R → Octa K2 o → InSphere K2 c R → Cube K3 q → InSphere K3 c R →
    Icosa K4 i → InSphere K4 c R → Dodeca K5 e → InSphere K5 c R →
    (CommSq t o ∧ CommSq t q ∧ CommSq o q) ∧ ¬ CommSq i e ∧
    (¬ CommSq i t ∧ ¬ CommSq i o ∧ ¬ CommSq i q) ∧ (¬ CommSq e t ∧ ¬ CommSq e o ∧ ¬ CommSq e q) ∧
    Minor (2 * R) i ∧ Apotome (2 * R) e

/-- `euclid-elements-xiii-18-c3` (Elements XIII.18). "That the side MB of the icosahedron is greater than the side NB
of the dodecahedron we shall prove thus." -/
def c24 : Prop :=
  ∀ (c : E3) (R : ℝ) (K L : Set E3) (i e : ℝ), Icosa K i → InSphere K c R → Dodeca L e → InSphere L c R →
    e < i

/-- `euclid-elements-xiii-18-c4` (Elements XIII.18). "I say next that no other figure, besides the said five figures,
can be constructed which is contained by equilateral and equiangular figures equal to one another." (Rules R8,
R17: every solid angle is contained by the same number of faces, as Euclid's count of solid angles assumes.) -/
def c25 : Prop :=
  ∀ (K : Set E3) (m k : ℕ) (s : ℝ), Contained K m k s →
    (∃ j : ℕ, ∀ v ∈ Set.extremePoints ℝ K, {F : Set E3 | IsFace K F ∧ v ∈ F}.ncard = j) →
    (m = 4 ∧ k = 3) ∨ (m = 8 ∧ k = 3) ∨ (m = 20 ∧ k = 3) ∨ (m = 6 ∧ k = 4) ∨ (m = 12 ∧ k = 5)

/-! ### Proofs -/

theorem c01_true : c01 := by
  intro a g l ⟨hg, hl, hs, hr⟩
  rw [div_eq_div_iff hg.ne' hl.ne'] at hr
  subst hs; linear_combination (2 : ℝ) * hr

theorem c02_true : c02 := by
  intro a g l ⟨hg, hl, hs, hr⟩
  rw [div_eq_div_iff hg.ne' hl.ne'] at hr
  have ha : 0 < a := by linarith
  refine ⟨ha, hg, rfl, ?_⟩
  rw [div_eq_div_iff ha.ne' hg.ne']
  subst hs; linear_combination (-1 : ℝ) * hr

theorem c03_true : c03 := by
  intro ρ a g l hρ ha hra h
  obtain ⟨hg, hl⟩ := emr_eq h
  have h1 := s5gt1; have h3 := s5lt3
  have s5p : 0 < √5 := by linarith
  have s5ne := s5p.ne'
  have ha' := ha.ne'
  have hρ' := hρ.ne'
  have rat5 : RatLine ρ (√5 * a / 2) :=
    isQ_of_eq (isQ_mul (isQ_div (isQ_num 5) (isQ_num 4)) hra) (by qeq3a)
  constructor
  · refine ⟨√5 * a / 2, a / 2, by positivity, by nlinarith, rat5, ?_, ?_, ?_, by rw [hg]; ring⟩
    · exact isQ_of_eq (isQ_mul (isQ_div (isQ_num 1) (isQ_num 4)) hra) (by qeq3a)
    · exact isQ_of_eq (isQ_num 5) (by qeq3a)
    · intro hc
      exact notQ5 (isQ_of_eq hc (by qeq3a))
  · refine ⟨3 * a / 2, √5 * a / 2, by positivity, by nlinarith, ?_, rat5, ?_, ?_, by rw [hl]; ring⟩
    · exact isQ_of_eq (isQ_mul (isQ_div (isQ_num 9) (isQ_num 4)) hra) (by qeq3a)
    · exact isQ_of_eq (isQ_div (isQ_num 9) (isQ_num 5)) (by qeq3a)
    · intro hc
      exact notQ5 (isQ_of_eq (isQ_div (isQ_num 3) hc) (by qeq3a))

theorem c06_true : c06 := by
  intro r hr
  rw [side6, side10]
  have h := emr_of (a := r * (√5 + 1) / 2) (by nlinarith [s5gt1])
  convert h using 1 <;>
    first | ring1 | linear_combination (r / 4) * s5sq | linear_combination (-r / 4) * s5sq

theorem c07_true : c07 := by
  intro r _
  rw [side5_sq, side6, side10]
  linear_combination (-r ^ 2 / 4) * s5sq

theorem c08_true : c08 := by
  intro ρ d hρ hd hrd
  set r := d / 2 with hr
  have hr0 : 0 < r := by positivity
  have h1 := s5gt1; have h3 := s5lt
  have hp : 0 < 5 - 2 * √5 := by linarith
  have hp' : 0 < 5 + 2 * √5 := by linarith
  set a := r * √(5 + 2 * √5) / 2 with ha
  set b := r * √(5 - 2 * √5) / 2 with hb
  have sa : √(5 + 2 * √5) ^ 2 = 5 + 2 * √5 := Real.sq_sqrt hp'.le
  have sb : √(5 - 2 * √5) ^ 2 = 5 - 2 * √5 := Real.sq_sqrt hp.le
  have sab : √(5 + 2 * √5) * √(5 - 2 * √5) = √5 := by
    rw [← Real.sqrt_mul hp'.le]; congr 1; linear_combination (-4 : ℝ) * s5sq
  have pa : 0 < √(5 + 2 * √5) := Real.sqrt_pos.2 hp'
  have pb : 0 < √(5 - 2 * √5) := Real.sqrt_pos.2 hp
  have a2 : a ^ 2 = r ^ 2 * (5 + 2 * √5) / 4 := by rw [ha, div_pow, mul_pow, sa]; ring
  have b2 : b ^ 2 = r ^ 2 * (5 - 2 * √5) / 4 := by rw [hb, div_pow, mul_pow, sb]; ring
  have ab : a * b = r ^ 2 * √5 / 4 := by
    rw [ha, hb]; linear_combination (r ^ 2 / 4) * sab
  have a0 : 0 < a := by positivity
  have b0 : 0 < b := by positivity
  have hba : b < a := by nlinarith
  have hr' := hr0.ne'
  have hρ' := hρ.ne'
  have s5ne : √5 ≠ 0 := by positivity
  have hrq : RatLine ρ r := isQ_of_eq (isQ_mul (isQ_div (isQ_num 1) (isQ_num 4)) hrd)
    (by rw [hr]; qeq3a)
  refine ⟨a, b, b0, hba, ?_, ?_, ?_, ?_⟩
  · intro hc
    have e : a ^ 2 / b ^ 2 = 9 + 4 * √5 := by
      rw [a2, b2, div_eq_iff (by positivity)]; linear_combination 2 * r ^ 2 * s5sq
    refine notQ5 (isQ_of_eq (isQ_div (isQ_sub hc (isQ_num 9)) (isQ_num 4)) ?_)
    rw [e]; push_cast; ring
  · exact isQ_of_eq (isQ_mul (isQ_div (isQ_num 5) (isQ_num 2)) hrq)
      (by rw [a2, b2]; qeq3a)
  · refine ⟨r / 2, r * √5 / 2, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · exact isQ_of_eq (isQ_mul (isQ_div (isQ_num 1) (isQ_num 4)) hrq) (by qeq3a)
    · exact isQ_of_eq (isQ_mul (isQ_div (isQ_num 5) (isQ_num 4)) hrq) (by qeq3a)
    · exact isQ_of_eq (isQ_div (isQ_num 1) (isQ_num 5)) (by qeq3a)
    · intro hc
      exact notQ5 (isQ_of_eq (isQ_div (isQ_num 1) hc) (by qeq3a))
    · rw [ab]; ring
  · apply eq_of_sq (side5_pos hr0) (by linarith)
    rw [side5_sq]
    linear_combination -a2 - b2 + 2 * ab

theorem c09_true : c09 := by
  intro BK KM N hB hK hN h5 hN2
  have hN4 : N ^ 2 = 4 * KM ^ 2 := by rw [hN2, h5]; ring
  have hq : BK / N = √5 / 2 := by
    apply eq_of_sq (by positivity) (by positivity)
    have := hK.ne'
    rw [div_pow, div_pow, s5sq, h5, hN4]; qeq3a
  have := hK.ne'
  refine ⟨by rw [h5]; qeq3a, by rw [h5, hN4]; qeq3a, ?_, ?_⟩
  · rintro ⟨m, n, hm, hn, e⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : √5 = 2 * m / n := by
      apply eq_of_sq (by linarith [s5gt1]) (by positivity)
      rw [s5sq, div_pow, mul_pow, eq_div_iff (by positivity)]
      rw [div_eq_div_iff (by norm_num) (by positivity)] at e
      linear_combination e
    exact notQ5 ⟨2 * m / n, by rw [this]; push_cast; ring⟩
  · intro hc
    exact notQ5 (isQ_of_eq (isQ_mul hc (isQ_num 2)) (by rw [hq]; push_cast; ring))

theorem c10_true : c10 := by
  intro O A B C r hr hind hA hB hC h1 h2
  have hAB : A ≠ B := fun h => by
    have := hind.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    simp [h] at this
  have e := eqtri_key (A 0 - O 0) (A 1 - O 1) (B 0 - O 0) (B 1 - O 1) (C 0 - O 0) (C 1 - O 1) (r ^ 2)
    (by positivity) (by rw [← hA, dsq]) (by rw [← hB, dsq]) (by rw [← hC, dsq])
    (by have e1 := dsq A B; have e2 := dsq B C
        linear_combination e2 - e1 + (dist A B + dist B C) * h1)
    (by have e1 := dsq B C; have e2 := dsq C A
        linear_combination e2 - e1 + (dist B C + dist C A) * h2)
    (by have e1 := dsq A B
        have : 0 < dist A B := dist_pos.2 hAB
        intro h0; nlinarith)
  rw [dsq]; linear_combination e

theorem c12_true : c12 := by
  intro A B C D hAB hD hDA hDB hC hperp
  obtain ⟨t, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hC
  have cC : ∀ i, (AffineMap.lineMap A B t : Pt) i = A i + t * (B i - A i) := by
    intro i; simp [AffineMap.lineMap_apply_module] <;> ring
  have cM : ∀ i, (midpoint ℝ A B : Pt) i = (A i + B i) / 2 := by
    intro i; simp [midpoint_eq_smul_add, invOf_eq_inv] <;> ring
  have hAB2 : dist A B ^ 2 = (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by rw [dsq]; ring
  have hUp : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
    rw [← hAB2]; exact pow_pos (dist_pos.2 hAB) 2
  have hp : (D 0 - (A 0 + t * (B 0 - A 0))) * (B 0 - A 0) +
      (D 1 - (A 1 + t * (B 1 - A 1))) * (B 1 - A 1) = 0 := by
    rw [inner_coord] at hperp; simpa only [PiLp.sub_apply, cC] using hperp
  have hc : (D 0 - (A 0 + B 0) / 2) ^ 2 + (D 1 - (A 1 + B 1) / 2) ^ 2 =
      ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) / 4 := by
    have h2 : dist D (midpoint ℝ A B) ^ 2 = (dist A B / 2) ^ 2 := by rw [hD]
    rw [dsq, cM, cM, div_pow, hAB2] at h2; linear_combination h2
  have hAD : dist A D ^ 2 = t * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) := by
    rw [dsq]; linear_combination hc + hp
  have hDC : dist D (AffineMap.lineMap A B t) ^ 2 =
      t * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) - t ^ 2 * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) := by
    rw [dsq, cC, cC]; linear_combination hc + (1 - 2 * t) * hp
  have hDB2 : dist D B ^ 2 = (1 - t) * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) := by
    rw [dsq]; linear_combination hc - hp
  have ht0 : 0 < t := by
    have := pow_pos (dist_pos.2 hDA.symm) 2
    rw [hAD] at this; nlinarith
  have ht1 : 0 < 1 - t := by
    have := pow_pos (dist_pos.2 hDB) 2
    rw [hDB2] at this; nlinarith
  have hpos : 0 < (1 - t) * dist A B := mul_pos ht1 (dist_pos.2 hAB)
  have hBC : dist B (AffineMap.lineMap A B t) = (1 - t) * dist A B := by
    apply eq_of_sq0 dist_nonneg hpos
    rw [dsq, cC, cC, mul_pow, hAB2]; ring
  have hDCne : dist D (AffineMap.lineMap A B t) ^ 2 ≠ 0 := by
    rw [hDC]; have := mul_pos (mul_pos ht0 ht1) hUp; intro h0; nlinarith
  rw [hBC, div_eq_div_iff hpos.ne' hDCne]
  linear_combination dist A B * (hDC - (1 - t) * hAD)

theorem c18_true : c18 := by
  intro B A C D E h1 _ hr0 ⟨r, hr, hDC⟩ ⟨m, hm0, hDE⟩
  have hrr : dist B A / dist A C = dist C D / dist D E := by
    have := congrArg Inv.inv hr0
    rw [inv_div, inv_div] at this
    rw [dist_comm B A, dist_comm A C, dist_comm C D, dist_comm D E]; exact this
  have hAB : A ≠ B := fun h => by
    have := h1.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    simp [h] at this
  have hAC : A ≠ C := fun h => by
    have := h1.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
    simp [h] at this
  have hBC : B ≠ C := fun h => by
    have := h1.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
    simp [h] at this
  have nBA : 0 < ‖B - A‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB.symm)
  have nCA : 0 < ‖C - A‖ := norm_pos_iff.2 (sub_ne_zero.2 hAC.symm)
  have e1 : dist B A = ‖B - A‖ := dist_eq_norm _ _
  have e2 : dist A C = ‖C - A‖ := by rw [dist_comm, dist_eq_norm]
  have e3 : dist C D = r * ‖B - A‖ := by
    rw [dist_eq_norm, hDC, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have e4 : dist D E = m * ‖C - A‖ := by
    rw [dist_comm, dist_eq_norm, hDE, norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
  rw [e1, e2, e3, e4, div_eq_div_iff nCA.ne' (by positivity)] at hrr
  have hrm : r = m := by
    have e : (m - r) * (‖B - A‖ * ‖C - A‖) = 0 := by linear_combination hrr
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · exact absurd h (by positivity)
  subst hrm
  have hE : E = C + r • (C - B) := by
    have e5 : E = D + r • (C - A) := by rw [← hDE]; abel
    have e6 : D = C - r • (B - A) := by rw [← hDC]; abel
    rw [e5, e6]; module
  have hpos : 0 < 1 + r := by linarith
  refine ⟨⟨(1 + r)⁻¹, ⟨by positivity, ?_⟩, ?_⟩, hBC.symm, ?_⟩
  · rw [show (1 + r)⁻¹ = 1 / (1 + r) by ring]
    exact (div_le_one hpos).2 (by linarith)
  · rw [AffineMap.lineMap_apply, hE, vsub_eq_sub, vadd_eq_add,
      show C + r • (C - B) - B = (1 + r) • (C - B) by module, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    abel
  · intro h
    rw [← h] at hE
    have h' : r • (C - B) = 0 := by
      calc r • (C - B) = (C + r • (C - B)) - C := by abel
        _ = 0 := by rw [← hE, sub_self]
    rcases smul_eq_zero.1 h' with h0 | h0
    · linarith
    · exact hBC (sub_eq_zero.1 h0).symm

theorem c19_true : c19 := by
  intro NO OX RO OS RN SX _ h1 h2
  obtain ⟨g1, l1⟩ := emr_eq h1
  obtain ⟨g2, l2⟩ := emr_eq h2
  have hNO : 0 < NO := by linarith [h1.1, h1.2.1, h1.2.2.1]
  have hOX : 0 < OX := by linarith [h2.1, h2.2.1, h2.2.2.1]
  have h := emr_of (a := NO + OX) (by linarith)
  rw [g1, g2, l1, l2]
  convert h using 1 <;> ring

end OldestOpen.Listed.r3u03
