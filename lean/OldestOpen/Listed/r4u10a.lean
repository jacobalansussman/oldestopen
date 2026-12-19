import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Unit r4u10, half a: Diophantus, On Polygonal Numbers; Epaphroditus and Vitruvius Rufus, Geometry

Conventions (beyond the rules):
* Polygonal numbers follow Hypsicles' definition quoted by Diophantus: the polygonal number with `a` angles and
  side `n` is the sum of the first `n` terms of the arithmetic progression starting from the unit with common
  difference `a - 2` (`a ≥ 3`, `n ≥ 1`).
* A triangle `ABC` "right-angled" with cathetus `AB`, base `BC`, hypotenuse `AC` has the right angle at `B`.
* A regular `n`-gon is given by its centre `c`, circumradius `r > 0` and phase `θ`; its vertices are
  `c + r (cos(θ + 2πk/n), sin(θ + 2πk/n))`, its region the convex hull of the vertices, its side the distance
  between two consecutive vertices. The agrimensor's "pentagon (hexagon, heptagon) with equal sides" whose area is
  a function of its side alone is read as the regular one.
* Plane regions are convex hulls of their vertices; area is Lebesgue measure (`OldestOpen.Euclid.area`).
-/

namespace OldestOpen.Listed.r4u10

open OldestOpen.Euclid OldestOpen.Euclid.BookI EuclideanGeometry Real Pointwise

namespace Ha

/-- Hypsicles' definition: the polygonal number with `a` angles and side `n` is
`1 + (1 + (a-2)) + (1 + 2(a-2)) + ...` (`n` terms). -/
def poly (a n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (1 + i * (a - 2))

lemma poly_two (a n : ℕ) (ha : 2 ≤ a) :
    2 * (poly a n : ℤ) = 2 * n + ((a : ℤ) - 2) * n * (n - 1) := by
  induction n with
  | zero => simp [poly]
  | succ k ih =>
    simp only [poly, Finset.sum_range_succ] at ih ⊢
    push_cast [Nat.cast_sub ha] at ih ⊢
    linear_combination ih

/-- The `k`-th vertex of the regular `n`-gon with centre `c`, circumradius `r`, phase `θ`. -/
noncomputable def vtx (n : ℕ) (c : Pt) (r θ : ℝ) (k : ℕ) : Pt :=
  c + r • !₂[Real.cos (θ + 2 * π * k / n), Real.sin (θ + 2 * π * k / n)]

/-- The region of that regular `n`-gon. -/
noncomputable def region (n : ℕ) (c : Pt) (r θ : ℝ) : Set Pt :=
  convexHull ℝ (Set.range fun k : Fin n => vtx n c r θ k)

/-- Its side. -/
noncomputable def side (n : ℕ) (c : Pt) (r θ : ℝ) : ℝ := dist (vtx n c r θ 0) (vtx n c r θ 1)

lemma area_two_smul (X : Set Pt) : area ((2 : ℝ) • X) = 4 * area X := by
  unfold area
  rw [MeasureTheory.Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num

lemma ngon_scale (n : ℕ) (hn : 3 ≤ n) :
    area (region n 0 2 0) = 4 * area (region n 0 1 0) ∧ side n 0 2 0 = 2 * side n 0 1 0 ∧
      side n 0 1 0 ≠ 0 := by
  have hv : ∀ k, vtx n 0 2 0 k = (2 : ℝ) • vtx n 0 1 0 k := by
    intro k; simp [vtx]
  refine ⟨?_, ?_, ?_⟩
  · rw [region, region]
    have : (Set.range fun k : Fin n => vtx n 0 2 0 k) = (2 : ℝ) • Set.range fun k : Fin n => vtx n 0 1 0 k := by
      rw [Set.smul_set_range]; simp only [hv]
    rw [this, convexHull_smul, area_two_smul]
  · rw [side, side, hv, hv, dist_smul₀]; norm_num
  · rw [side]
    intro h0
    rw [dist_eq_zero] at h0
    have := congrArg (fun p : Pt => p 1) h0
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : 0 < Real.sin (2 * π / n) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · rw [div_lt_iff₀ hnpos]
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
    simp [vtx] at this
    linarith

end Ha

/-- **diophantus-on-polygonal-numbers-def.** "Every polygonal number multiplied by eight times the number less by
two than the number of its angles, with the square of the number less by four than the number of its angles added,
makes a square." -/
def c01 : Prop :=
  ∀ a n : ℕ, 3 ≤ a → 1 ≤ n → IsSquare (8 * ((a : ℤ) - 2) * Ha.poly a n + ((a : ℤ) - 4) ^ 2)

theorem c01_true : c01 := by
  intro a n ha _
  have h := Ha.poly_two a n (by omega)
  exact ⟨((a : ℤ) - 2) * (2 * n - 1) + 2, by linear_combination 4 * ((a : ℤ) - 2) * h⟩

/-- **diophantus-on-polygonal-numbers-rule-p.** "Taking the side of the polygon, we always double it, subtract a
unit; multiplying the remainder by the number less by two than the number of angles, we always add 2 to the
product. Taking the square of the sum, we subtract from it the square of the number less by four than the number of
angles, and dividing the remainder by 8 times the number less by two than the number of angles we shall find the
polygonal number sought." -/
def c02 : Prop :=
  ∀ a n : ℕ, 3 ≤ a → 1 ≤ n →
    (Ha.poly a n : ℚ) =
      (((2 * (n : ℚ) - 1) * ((a : ℚ) - 2) + 2) ^ 2 - ((a : ℚ) - 4) ^ 2) / (8 * ((a : ℚ) - 2))

theorem c02_true : c02 := by
  intro a n ha _
  have h := congrArg (Int.cast : ℤ → ℚ) (Ha.poly_two a n (by omega))
  push_cast at h
  have hne : (8 * ((a : ℚ) - 2)) ≠ 0 := by
    have : (3 : ℚ) ≤ a := by exact_mod_cast ha
    intro h0; linarith
  rw [eq_div_iff hne]
  linear_combination 4 * ((a : ℚ) - 2) * h

/-- **diophantus-on-polygonal-numbers-rule-n.** "Again, the polygonal number itself being given, we shall find the
side thus: multiplying it by 8 times the number less by two than the number of angles, and adding to the product
the square of the number less by four than the number of angles, we shall find a square, if indeed the proposed
number is polygonal. From the root of this square always subtracting 2, we divide the remainder by the number less
by two than the number of angles, and adding a unit to the quotient and taking half the sum, we shall have the side
of the polygonal number sought." -/
def c03 : Prop :=
  ∀ a n : ℕ, 3 ≤ a → 1 ≤ n →
    ∃ r : ℕ, (r : ℤ) ^ 2 = 8 * ((a : ℤ) - 2) * Ha.poly a n + ((a : ℤ) - 4) ^ 2 ∧
      (n : ℚ) = (((r : ℚ) - 2) / ((a : ℚ) - 2) + 1) / 2

theorem c03_true : c03 := by
  intro a n ha hn
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Ha.poly_two (b + 3) (m + 1) (by omega)
  refine ⟨(b + 1) * (2 * m + 1) + 2, ?_, ?_⟩
  · push_cast at h ⊢
    linear_combination (-4 * ((b : ℤ) + 1)) * h
  · push_cast
    have hb : ((b : ℚ) + 3 - 2) = b + 1 := by ring
    rw [hb]
    field_simp
    ring

/-- **diophantus-on-polygonal-numbers-ways-c.** "But if the sum of two numbers is equal to the sum of two numbers,
their differences also are equal alternately." -/
def c04 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → a + b = c + d → (a : ℤ) - c = (d : ℤ) - b

theorem c04_true : c04 := by
  intro a b c d _ _ _ _ h
  omega

/-- **epaphroditus-and-vitruvius-rufus-geometry-1-rule.** "Likewise, to find the base for the cathetus: I multiply
it by itself, it makes 25; from this I take away 1, there remain 24; I take half, it makes 12: it will be the base.
To the base I add one, it makes 13: it will be the hypotenuse." Stated for every whole cathetus `n ≥ 2`. -/
def c05 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A B C : Pt, A ≠ B → C ≠ B → ∠ A B C = π / 2 →
    dist A B = n → dist B C = ((n : ℝ) ^ 2 - 1) / 2 → dist A C = ((n : ℝ) ^ 2 - 1) / 2 + 1

theorem c05_true : c05 := by
  intro n hn A B C _ _ h hAB hBC
  have hp := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [dist_comm C B, hAB, hBC] at hp
  have : dist A C ^ 2 = (((n : ℝ) ^ 2 - 1) / 2 + 1) ^ 2 := by rw [sq, hp]; ring
  exact (pow_left_inj₀ dist_nonneg (by nlinarith) two_ne_zero).1 this

/-- **epaphroditus-and-vitruvius-rufus-geometry-2b.** "Likewise to find the hypotenuse [slanting side of the
right trapezoid with base 40, cathetus 30, top 25 feet]: base by itself and top by itself together make 2225; from
this I take away the cathetus by itself, that is 900; there remain 1325, by 36 1/2: it will be the hypotenuse."
The trapezoid `ABCD`: base `AB = 40`, cathetus `AD = 30` at right angles to `AB`, top `DC` parallel to `AB`, in the
same direction, of length 25; the slanting side is `BC`. -/
def c06 : Prop :=
  ∀ A B C D : Pt, dist A B = 40 → dist A D = 30 → ∠ D A B = π / 2 →
    C - D = (25 / 40 : ℝ) • (B - A) → dist B C ^ 2 = 1325

theorem c06_false : ¬ c06 := by
  intro h
  have hd : ∀ x y : Pt, ∀ t : ℝ, 0 ≤ t → dist x y ^ 2 = t ^ 2 → dist x y = t := fun x y t ht e =>
    (pow_left_inj₀ dist_nonneg ht two_ne_zero).1 e
  have := h !₂[0, 0] !₂[40, 0] !₂[25, 30] !₂[0, 30]
    (hd _ _ _ (by norm_num) (by rw [Prop47to48Aux.dist_sq_coord]; simp <;> norm_num))
    (hd _ _ _ (by norm_num) (by rw [Prop47to48Aux.dist_sq_coord]; simp <;> norm_num))
    (by rw [Prop47to48Aux.angle_eq_pi_div_two_iff_coord]; simp)
    (by ext i; fin_cases i <;> simp <;> norm_num)
  rw [Prop47to48Aux.dist_sq_coord] at this
  simp at this
  norm_num at this

/-- **epaphroditus-and-vitruvius-rufus-geometry-4-rule.** "It happens in every right-angled triangle that the
cathetus by itself and the base by itself joined make the hypotenuse [by itself]." -/
def c07 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ≠ B → ∠ A B C = π / 2 → dist A B ^ 2 + dist B C ^ 2 = dist A C ^ 2

theorem c07_true : c07 := by
  intro A B C _ _ h
  have hp := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
  rw [dist_comm C B] at hp
  rw [sq, sq, sq, hp]

/-- **epaphroditus-and-vitruvius-rufus-geometry-5-rule.** "Every figure enclosed by four lines at right angles:
length by breadth, ... makes its square feet." -/
def c08 : Prop :=
  ∀ P Q R S : Pt, P ≠ Q → Q ≠ R → R ≠ S → S ≠ P →
    ∠ S P Q = π / 2 → ∠ P Q R = π / 2 → ∠ Q R S = π / 2 → ∠ R S P = π / 2 →
    area (convexHull ℝ {P, Q, R, S}) = dist P Q * dist P S

theorem c08_true : c08 := by
  intro P Q R S hPQ _ _ hSP aP aQ _ aS
  have EP := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord _ _ _).1 aP
  have EQ := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord _ _ _).1 aQ
  have ES := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord _ _ _).1 aS
  have hdet : (( Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0)) ^ 2 = dist Q P ^ 2 * dist S P ^ 2 := by
    rw [Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord]
    linear_combination (-((S 0 - P 0) * (Q 0 - P 0) + (S 1 - P 1) * (Q 1 - P 1))) * EP
  have hpos : 0 < dist Q P ^ 2 * dist S P ^ 2 := by
    have := dist_pos.2 (Ne.symm hPQ); have := dist_pos.2 hSP; positivity
  have hne : ((Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0)) ≠ 0 := by
    intro h0; rw [h0] at hdet; linarith
  have k0 : (R 0 - Q 0 - S 0 + P 0) * ((Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0)) = 0 := by
    linear_combination (-(S 1 - P 1)) * (EQ + EP) + (Q 1 - P 1) * (ES + EP)
  have k1 : (R 1 - Q 1 - S 1 + P 1) * ((Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0)) = 0 := by
    linear_combination (-(Q 0 - P 0)) * (ES + EP) + (S 0 - P 0) * (EQ + EP)
  have x0 := (mul_eq_zero.1 k0).resolve_right hne
  have x1 := (mul_eq_zero.1 k1).resolve_right hne
  have h1 : dist P Q = dist R S := by
    have : dist P Q ^ 2 = dist R S ^ 2 := by
      rw [Prop47to48Aux.dist_sq_coord, Prop47to48Aux.dist_sq_coord]
      have e0 : R 0 - S 0 = Q 0 - P 0 := by linarith
      have e1 : R 1 - S 1 = Q 1 - P 1 := by linarith
      rw [e0, e1]; ring
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
  exact Prop47to48Aux.area_rectangle h1 aP aQ

/-- **epaphroditus-and-vitruvius-rufus-geometry-6-rule.** "Of a right-angled triangle, the cathetus by the base,
that is 5 by 12, makes 60; I take half, it makes 30: they will be the square feet. Or half the cathetus by the
base, that is 2 1/2 by 12, makes 30." -/
def c09 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ≠ B → ∠ A B C = π / 2 →
    area (convexHull ℝ {A, B, C}) = dist A B * dist B C / 2 ∧
      area (convexHull ℝ {A, B, C}) = (dist A B / 2) * dist B C

theorem c09_true : c09 := by
  intro A B C hAB hCB h
  have hcol : ¬ Collinear ℝ ({B, A, C} : Set Pt) := by
    rw [Set.insert_comm]
    intro hc
    rcases collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.1 hc with h1 | h1 | h1 | h1
    · exact hAB h1
    · exact hCB h1
    · rw [h1] at h; linarith [Real.pi_pos]
    · rw [h1] at h; linarith [Real.pi_pos]
  have hind : AffineIndependent ℝ ![B, A, C] := affineIndependent_iff_not_collinear_set.2 hcol
  have hset : ({A, B, C} : Set Pt) = {B, A, C} := Set.insert_comm _ _ _
  rw [hset, Prop43to46Aux.area_tri hind, ← Prop43to46Aux.norm_mul_sin]
  have hang : InnerProductGeometry.angle (A - B) (C - B) = π / 2 := h
  rw [hang, Real.sin_pi_div_two, dist_eq_norm, dist_comm B C, dist_eq_norm]
  constructor <;> ring

/-- **epaphroditus-and-vitruvius-rufus-geometry-14-rule.** "If there is a right-angled triangle whose cathetus is
an even number, that is 8 feet, I seek its sides. We shall always take half, it makes 4; this I multiply [by
itself], it makes 16; from this I always take away 1, there remain 15: so many feet the base of the triangle. To it
I always add 2, it makes 17: they will be the feet of the hypotenuse." -/
def c10 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → ∀ A B C : Pt, A ≠ B → C ≠ B → ∠ A B C = π / 2 →
    dist A B = n → dist B C = ((n : ℝ) / 2) ^ 2 - 1 → dist A C = ((n : ℝ) / 2) ^ 2 - 1 + 2

theorem c10_true : c10 := by
  intro n _ hn A B C _ _ h hAB hBC
  have hp := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  rw [dist_comm C B, hAB, hBC] at hp
  have : dist A C ^ 2 = (((n : ℝ) / 2) ^ 2 - 1 + 2) ^ 2 := by rw [sq, hp]; ring
  exact (pow_left_inj₀ dist_nonneg (by nlinarith) two_ne_zero).1 this

/-- **epaphroditus-and-vitruvius-rufus-geometry-15-rule.** "If there is an equilateral triangle ... and the sides
are each 28 feet, I seek how many feet its area holds. I multiply one side [by itself], it makes 784; to this I add
the side itself, it makes 812; taking half, it makes 406: so many feet is the area of this equilateral triangle." -/
def c11 : Prop :=
  ∀ (A B C : Pt) (s : ℝ), 0 < s → dist A B = s → dist B C = s → dist C A = s →
    area (convexHull ℝ {A, B, C}) = (s ^ 2 + s) / 2

theorem c11_false : ¬ c11 := by
  intro h
  have hd : ∀ x y : Pt, ∀ t : ℝ, 0 ≤ t → dist x y ^ 2 = t ^ 2 → dist x y = t := fun x y t ht e =>
    (pow_left_inj₀ dist_nonneg ht two_ne_zero).1 e
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 := h !₂[0, 0] !₂[2, 0] !₂[1, Real.sqrt 3] 2 (by norm_num)
    (hd _ _ _ (by norm_num) (by rw [Prop47to48Aux.dist_sq_coord]; simp <;> norm_num))
    (hd _ _ _ (by norm_num) (by rw [Prop47to48Aux.dist_sq_coord]; simp [mul_pow, h3] <;> norm_num))
    (hd _ _ _ (by norm_num) (by rw [Prop47to48Aux.dist_sq_coord]; simp [mul_pow, h3] <;> norm_num))
  have h2 := h !₂[0, 0] !₂[4, 0] !₂[2, 2 * Real.sqrt 3] 4 (by norm_num)
    (hd _ _ _ (by norm_num) (by rw [Prop47to48Aux.dist_sq_coord]; simp <;> norm_num))
    (hd _ _ _ (by norm_num) (by rw [Prop47to48Aux.dist_sq_coord]; simp [mul_pow, h3] <;> norm_num))
    (hd _ _ _ (by norm_num) (by rw [Prop47to48Aux.dist_sq_coord]; simp [mul_pow, h3] <;> norm_num))
  rw [Prop39to42Aux.area_tri] at h1 h2
  have hc : Prop39to42Aux.cross ((!₂[0, 0] : Pt) - !₂[4, 0]) (!₂[2, 2 * Real.sqrt 3] - !₂[4, 0]) =
      4 * Prop39to42Aux.cross ((!₂[0, 0] : Pt) - !₂[2, 0]) (!₂[1, Real.sqrt 3] - !₂[2, 0]) := by
    simp [Prop39to42Aux.cross] <;> ring
  rw [hc, abs_mul] at h2
  norm_num at h1 h2
  linarith

/-- **epaphroditus-and-vitruvius-rufus-geometry-17-rule.** "Every pentagon is held with equal sides; one side of
it I multiply [by itself], and again multiply by three; [I add] the side itself; I take half: I call it the
pentagon [its area]." -/
def c12 : Prop :=
  ∀ (c : Pt) (r θ : ℝ), 0 < r →
    area (Ha.region 5 c r θ) = (3 * Ha.side 5 c r θ ^ 2 + Ha.side 5 c r θ) / 2

theorem c12_false : ¬ c12 := by
  intro h
  obtain ⟨ha, hs, hne⟩ := Ha.ngon_scale 5 (by norm_num)
  have h1 := h 0 1 0 one_pos
  have h2 := h 0 2 0 two_pos
  rw [ha, hs] at h2
  exact hne (by linear_combination h2 - 4 * h1)

/-- **epaphroditus-and-vitruvius-rufus-geometry-18-rule.** "Every hexagon is held with equal sides; one side of it
I multiply by itself and again by four; I always add the side itself twice; I take half: I call it the hexagon
[its area]." -/
def c13 : Prop :=
  ∀ (c : Pt) (r θ : ℝ), 0 < r →
    area (Ha.region 6 c r θ) = (4 * Ha.side 6 c r θ ^ 2 + 2 * Ha.side 6 c r θ) / 2

theorem c13_false : ¬ c13 := by
  intro h
  obtain ⟨ha, hs, hne⟩ := Ha.ngon_scale 6 (by norm_num)
  have h1 := h 0 1 0 one_pos
  have h2 := h 0 2 0 two_pos
  rw [ha, hs] at h2
  exact hne (by linear_combination (h2 - 4 * h1) / 2)

/-- **epaphroditus-and-vitruvius-rufus-geometry-19-rule.** "Every heptagon is held with equal sides; one side of it
I multiply by itself and afterwards by five; I take away the side itself three times; I take half: I call it the
heptagon [its area]." -/
def c14 : Prop :=
  ∀ (c : Pt) (r θ : ℝ), 0 < r →
    area (Ha.region 7 c r θ) = (5 * Ha.side 7 c r θ ^ 2 - 3 * Ha.side 7 c r θ) / 2

theorem c14_false : ¬ c14 := by
  intro h
  obtain ⟨ha, hs, hne⟩ := Ha.ngon_scale 7 (by norm_num)
  have h1 := h 0 1 0 one_pos
  have h2 := h 0 2 0 two_pos
  rw [ha, hs] at h2
  exact hne (by linear_combination (4 * h1 - h2) / 3)

end OldestOpen.Listed.r4u10
