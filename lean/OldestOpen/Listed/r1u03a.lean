import Mathlib
import OldestOpen.Euclid.BookI

/-!
Unit r1u03, half a.

Conventions.
* BM 80209 (c01-c04): Old Babylonian circle conventions, as the tablet uses them: a circle is named by its
  circumference `c`, its area is `c²/12` and its "dividing line" (diameter) is `c/3`. Sexagesimal numbers are
  given the place values under which the tablet's own answer line (r 14: 3,06,40; 15,33,20; 40) fits:
  8,28;20 = 508 1/3, 1,00 = 60, 1,55 = 115, 3,06;40 = 186 2/3. The tablet poses problems; each is stated as
  "there is a positive rational circumference with this property".
* Molten sea (c18-c21): the vessel is taken as an exact circle whose diameter is the first measure and whose
  circumference is the second, so the claim is `π · diameter = circumference`.
* Plane geometry uses `OldestOpen.Euclid.Pt`.
-/

namespace OldestOpen.Listed.r1u03

open EuclideanGeometry Real
open OldestOpen.Euclid

/-- `bm-80209-r9`. "The areas of 2 circles summed: 8,28;20; circle exceeds circle by 10." -/
def c01 : Prop :=
  ∃ c₁ c₂ : ℚ, 0 < c₂ ∧ c₁ = c₂ + 10 ∧ c₁ ^ 2 / 12 + c₂ ^ 2 / 12 = 508 + 1 / 3

theorem c01_true : c01 := ⟨60, 50, by norm_num, by norm_num, by norm_num⟩

/-- `bm-80209-r11`. "The area of the circle, the dividing line of the circle and the circumference of the circle
summed: 1." -/
def c02 : Prop := ∃ c : ℚ, 0 < c ∧ c ^ 2 / 12 + c / 3 + c = 60

theorem c02_true : c02 := ⟨20, by norm_num, by norm_num⟩

/-- `bm-80209-r12`. "The area of the circle, the dividing line of the circle and the circumference of the circle
summed: 1,55." -/
def c03 : Prop := ∃ c : ℚ, 0 < c ∧ c ^ 2 / 12 + c / 3 + c = 115

theorem c03_true : c03 := ⟨30, by norm_num, by norm_num⟩

/-- `bm-80209-r13`. "The area of the circle, the dividing line of the circle and the circumference of the circle
summed: 3,06;40." -/
def c04 : Prop := ∃ c : ℚ, 0 < c ∧ c ^ 2 / 12 + c / 3 + c = 186 + 2 / 3

theorem c04_true : c04 := ⟨40, by norm_num, by norm_num⟩

/-- `thales-geometrical-testimonia-diameter` (Proclus). "Thales is said to have been the first to demonstrate that
the circle is bisected by the diameter." The two halves of a disc cut off by a diameter have equal area. -/
def c10 : Prop :=
  ∀ (c p q : Pt) (r : ℝ), 0 < r → dist p c = r → dist q c = r → Sbtw ℝ p c q →
    ∀ a : Pt, a ∉ line[ℝ, p, q] →
      area {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SSameSide x a} =
      area {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SOppSide x a}

theorem c10_true : c10 := OldestOpen.Euclid.BookI.Def17_true

/-- `thales-geometrical-testimonia-isosceles` (Proclus). "Thales is said to have been the first to notice and state
that the angles at the base of every isosceles triangle are equal." -/
def c11 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] → dist a b = dist a c → ∠ a b c = ∠ a c b

theorem c11_true : c11 := fun a b c hi hab => (OldestOpen.Euclid.BookI.Prop05_true a b c hi hab).1

/-- `thales-geometrical-testimonia-vertical` (Proclus). "If two straight lines cut one another, the vertical angles
are equal ... discovered first by Thales, as Eudemus says." -/
def c12 : Prop :=
  ∀ a b c d e : Pt, Sbtw ℝ a e b → Sbtw ℝ c e d → line[ℝ, a, b] ≠ line[ℝ, c, d] →
    ∠ a e c = ∠ d e b ∧ ∠ c e b = ∠ a e d

theorem c12_true : c12 := OldestOpen.Euclid.BookI.Prop15_true

/-- `thales-geometrical-testimonia-asa` (Proclus). "Eudemus refers to Thales this theorem (triangles having two
angles and one side equal are equal), for he says the method by which he showed the distance of ships at sea
needs it." Stated as *Elements* I.26. -/
def c13 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    ∠ A B C = ∠ D E F → ∠ B C A = ∠ E F D →
    (dist B C = dist E F ∨ dist A B = dist D E ∨ dist A C = dist D F) →
    dist A B = dist D E ∧ dist A C = dist D F ∧ dist B C = dist E F ∧ ∠ B A C = ∠ E D F

theorem c13_true : c13 := OldestOpen.Euclid.BookI.Prop26_true

/-- The angle in a semicircle is right: if `O` is the midpoint of `B C` and `A` is as far from `O` as `B` is, then
`∠ B A C = π / 2`. -/
private lemma angle_in_semicircle (A B C O : Pt) (hO : O = midpoint ℝ B C) (hd : dist A O = dist B O) :
    ∠ B A C = π / 2 := by
  have hCO : C - O = -(B - O) := by
    rw [hO, midpoint_eq_smul_add]
    simp only [invOf_eq_inv]
    module
  have hn : ‖A - O‖ = ‖B - O‖ := by simpa [dist_eq_norm] using hd
  have key : inner ℝ (B - A) (C - A) = 0 := by
    have e1 : B - A = (B - O) - (A - O) := by abel
    have e2 : C - A = -(B - O) - (A - O) := by rw [← hCO]; abel
    rw [e1, e2]
    generalize A - O = u at hn ⊢
    generalize B - O = v at hn ⊢
    simp only [inner_sub_left, inner_sub_right, inner_neg_right,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm u v, hn]
    ring
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simpa [vsub_eq_sub] using key

/-- The quarter turn of the plane. -/
private noncomputable def quarterTurnA (u : Pt) : Pt := !₂[-(u 1), u 0]

private lemma dist_sq_two (X Y : Pt) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

private lemma dist_eq_of_sq {X Y Z W : Pt}
    (h : (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 = (Z 0 - W 0) ^ 2 + (Z 1 - W 1) ^ 2) : dist X Y = dist Z W := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq_two, dist_sq_two]
  exact h

/-- `thales-geometrical-testimonia-semicircle` (Diogenes Laertius, after Pamphile). "Having learned geometry from
the Egyptians, he was the first to inscribe in a circle a right-angled triangle." Read as the construction it names:
in a given circle (centre `o`, through `p`) to inscribe, with straightedge and compass, a right-angled triangle. -/
def c14 : Prop :=
  ∀ o p : Pt, o ≠ p → ∃ a b c : Pt,
    Constructible {o, p} a ∧ Constructible {o, p} b ∧ Constructible {o, p} c ∧
    dist a o = dist p o ∧ dist b o = dist p o ∧ dist c o = dist p o ∧
    AffineIndependent ℝ ![a, b, c] ∧ ∠ b a c = π / 2

theorem c14_true : c14 := by
  intro o p hop
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let a : Pt := o + (1 / 2 : ℝ) • (p - o) + (Real.sqrt 3 / 2) • quarterTurnA (p - o)
  let c : Pt := o - (p - o)
  have hao : dist a o = dist p o := by
    apply dist_eq_of_sq
    simp [a, quarterTurnA]
    linear_combination (((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) / 4) * s3
  have hap : dist a p = dist o p := by
    apply dist_eq_of_sq
    simp [a, quarterTurnA]
    linear_combination (((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) / 4) * s3
  have hco : dist c o = dist p o := by
    apply dist_eq_of_sq
    simp [c]
    try ring
  have hcp : dist c p ^ 2 = 4 * dist o p ^ 2 := by
    rw [dist_sq_two, dist_sq_two]
    simp [c]
    ring
  have hop' : 0 < dist o p := dist_pos.2 hop
  have hmid : o = midpoint ℝ p c := by
    rw [midpoint_eq_smul_add]
    simp only [c, invOf_eq_inv]
    module
  have hright : ∠ p a c = π / 2 := angle_in_semicircle a p c o hmid hao
  have hcl : c ∈ line[ℝ, o, p] := by
    rw [show c = (-(1 : ℝ)) • (p -ᵥ o) +ᵥ o by simp only [c, vsub_eq_sub, vadd_eq_add, neg_smul, one_smul]; abel,
      vadd_left_mem_affineSpan_pair]
    exact ⟨-1, rfl⟩
  refine ⟨a, p, c, ?_, .base (by simp), ?_, hao, rfl, hco, ?_, hright⟩
  · exact .circleCircle (c₁ := o) (r₁ := p) (c₂ := p) (r₂ := o) (.base (by simp)) (.base (by simp))
      (.base (by simp)) (.base (by simp)) hop hao hap
  · exact .lineCircle (a := o) (b := p) (c := o) (r := p) (.base (by simp)) (.base (by simp))
      (.base (by simp)) (.base (by simp)) hop hcl hco
  · rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    rw [Set.insert_comm a p, collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi] at hcol
    rcases hcol with h | h | h | h
    · rw [← h, dist_self] at hap
      linarith
    · rw [h] at hcp
      rw [hap] at hcp
      nlinarith
    · rw [hright] at h; linarith [Real.pi_pos]
    · rw [hright] at h; linarith [Real.pi_pos]

/-- `thales-geometrical-testimonia-pyramid-dl` (Diogenes Laertius I.27, after Hieronymus). "Hieronymus says he
measured the pyramids from their shadow, observing the time when our shadow is equal to our height." Read with
the conventions of c17 (objects at right angles to the ground, the sun's rays making the same angle at both
shadow ends): when a man's (`t f`) shadow `f s` equals his height, the pyramid's (`T F`) shadow `F S` equals its
height. -/
def c15 : Prop :=
  ∀ T F S t f s : Pt, T ≠ F → F ≠ S → t ≠ f → f ≠ s →
    ∠ T F S = π / 2 → ∠ t f s = π / 2 → ∠ T S F = ∠ t s f →
    dist t f = dist f s → dist T F = dist F S

theorem c15_true : c15 := by
  intro T F S t f s _ hFS _ hfs h1 h2 h3 h4
  have e1 := tan_angle_mul_dist_of_angle_eq_pi_div_two h1 (Or.inr (Ne.symm hFS))
  have e2 := tan_angle_mul_dist_of_angle_eq_pi_div_two h2 (Or.inr (Ne.symm hfs))
  rw [angle_comm T S F, angle_comm t s f] at h3
  rw [h3] at e1
  have hd : dist s f ≠ 0 := dist_ne_zero.2 (Ne.symm hfs)
  rw [h4, dist_comm f s] at e2
  have ht : Real.tan (∠ f s t) = 1 := mul_right_cancel₀ hd (e2.trans (one_mul _).symm)
  rw [ht, one_mul] at e1
  rw [← e1, dist_comm]

/-- `thales-geometrical-testimonia-pyramid-pliny` (Pliny, NH XXXVI.82). "Thales of Miletus found how to take the
height of the pyramids and all such objects by measuring the shadow at the hour when it is usually equal to the
body." Same reading as c15. -/
def c16 : Prop :=
  ∀ T F S t f s : Pt, T ≠ F → F ≠ S → t ≠ f → f ≠ s →
    ∠ T F S = π / 2 → ∠ t f s = π / 2 → ∠ T S F = ∠ t s f →
    dist t f = dist f s → dist T F = dist F S

theorem c16_true : c16 := c15_true

/-- `thales-geometrical-testimonia-pyramid-plut` (Plutarch). "Setting his staff at the end of the shadow cast by the
pyramid, the sun's ray made two triangles, and you showed that the pyramid has to the staff the ratio that shadow
has to shadow." Heights `T B` stand at right angles to the ground, `S` is the end of each shadow, and the sun's
ray makes the same angle at both shadow ends. -/
def c17 : Prop :=
  ∀ B₁ T₁ S₁ B₂ T₂ S₂ : Pt, ∠ T₁ B₁ S₁ = π / 2 → ∠ T₂ B₂ S₂ = π / 2 →
    ∠ B₁ S₁ T₁ = ∠ B₂ S₂ T₂ → B₁ ≠ S₁ → B₂ ≠ S₂ → T₂ ≠ B₂ →
      dist T₁ B₁ / dist T₂ B₂ = dist B₁ S₁ / dist B₂ S₂

theorem c17_true : c17 := by
  intro B₁ T₁ S₁ B₂ T₂ S₂ h1 h2 hs hS₁ hS₂ hT
  have e1 := tan_angle_mul_dist_of_angle_eq_pi_div_two h1 (Or.inr (Ne.symm hS₁))
  have e2 := tan_angle_mul_dist_of_angle_eq_pi_div_two h2 (Or.inr (Ne.symm hS₂))
  rw [hs] at e1
  have ht : Real.tan (∠ B₂ S₂ T₂) ≠ 0 := by
    intro h
    rw [h, zero_mul] at e2
    exact hT (dist_eq_zero.1 e2.symm)
  rw [← e1, ← e2, dist_comm S₁ B₁, dist_comm S₂ B₂, mul_div_mul_left _ _ ht]

/-- `molten-sea-1-kings-7-23-and-2-chronicles-4-2-1kgs7-23` (1 Kings 7:23). "He made the sea, cast, ten cubits from
its brim to its brim, round all about, five cubits its height, and a line of thirty cubits went round it." -/
def c18 : Prop := π * 10 = 30

theorem c18_false : ¬ c18 := by
  unfold c18; have := Real.pi_gt_three; intro h; linarith

/-- `molten-sea-1-kings-7-23-and-2-chronicles-4-2-2chr4-2` (2 Chronicles 4:2). "He made the sea, cast, ten cubits
from its brim to its brim, round all about, five cubits its height, and a line of thirty cubits went round it." -/
def c19 : Prop := π * 10 = 30

theorem c19_false : ¬ c19 := by
  unfold c19; have := Real.pi_gt_three; intro h; linarith

/-- `molten-sea-1-kings-7-23-and-2-chronicles-4-2-3kgdms7-10` (3 Kingdoms 7:10, LXX). "He made the sea, ten cubits
from its wall to its lip, round all about; five cubits its height, and the measure round it thirty-three
cubits." -/
def c20 : Prop := π * 10 = 33

theorem c20_false : ¬ c20 := by
  unfold c20; have := Real.pi_lt_d2; intro h; linarith

/-- `molten-sea-1-kings-7-23-and-2-chronicles-4-2-2par4-2` (2 Paralipomenon 4:2, LXX). "He made the cast sea, ten
cubits its diameter, round all about, five cubits its height, and its circuit thirty cubits." -/
def c21 : Prop := π * 10 = 30

theorem c21_false : ¬ c21 := by
  unfold c21; have := Real.pi_gt_three; intro h; linarith

/-- `satapatha-brahmana-mathematical-passages-10-4-2-nondiv` (Satapatha Brahmana 10.4.2.8-16). Prajapati, the year
of 720 bricks, "did not divide himself sevenfold ... elevenfold ... thirteenfold, nor fourteenfold ...
seventeenfold ... nineteenfold ... twenty-onefold, nor twenty-twofold, nor twenty-threefold": 720 is not
divisible by these numbers. -/
def c22 : Prop := ∀ n ∈ ({7, 11, 13, 14, 17, 19, 21, 22, 23} : Finset ℕ), ¬ n ∣ 720

theorem c22_true : c22 := by unfold c22; decide

/-- `pythagoras-testimonia-proclus-426` (Proclus). "In right-angled triangles the square on the side subtending the
right angle is equal to the squares on the sides containing the right angle"; ascribed to Pythagoras. -/
def c24 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2

theorem c24_true : c24 := by
  intro A B C h
  have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
  rw [dist_comm C B] at this
  nlinarith [this]

/-- `pythagoras-testimonia-dl-8-12` (Diogenes Laertius 8.12). "Apollodorus the calculator says he sacrificed a
hecatomb on finding that the hypotenuse of the right-angled triangle is equal in square to the sides containing
it." -/
def c25 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2

theorem c25_true : c25 := c24_true

end OldestOpen.Listed.r1u03
