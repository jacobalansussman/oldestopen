import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI
import OldestOpen.Euclid.BookII

/-!
# r4u05, half b: Hypsicles' definition of polygonal numbers, a scholion on Hipparchus, Hero's commentary on
# Euclid (an-Nairizi, ed. Curtze)

Not stated (R9, claims about the physical world): the four *Ars Eudoxi* papyrus records on eclipses and the sizes
of sun, moon and earth (`c26`–`c29`), and Hipparchus on the Bears and the parallel of Meroe (`c32`).

Conventions (not fixed by the rules):
* Plane geometry is in `OldestOpen.Euclid` (`Pt`, `area`, `Constructible`); a triangle is three affinely
  independent points; "a point cut on a line" is `Sbtw`; a parallelogram `XYZW` (vertices in order) is
  `Z - Y = W - X`; a square is equilateral and right-angled (Def. I.22), as in `BookI.Prop47`.
* Book II (`c48`–`c50`): "rectangle contained by `XY`, `ZW`" and "square on `XY`" are taken by their size
  `dist X Y * dist Z W`, `dist X Y ^ 2`, as `BookII` does (its fidelity note: the area of any such rectangle and
  square is this, `BookI.Prop47to48Aux.area_rectangle`, `area_square_on`).
* `c30`: Hypsicles' own definition is the claim; the polygonal number with `a` angles and side `n` is taken by its
  closed form `n ((a - 2)(n - 1) + 2) / 2` (triangular `n(n+1)/2`, square `n²`, pentagonal `n(3n-1)/2`), the form
  Diophantus derives from it in the same text.
* `c31`: the arc of a circle about `O` from `X` to `Y` is measured by radius times the central angle
  (`Hb.arc`); its ratio to the whole circle is the arc over `2π r`.
-/

namespace OldestOpen.Listed.r4u05

open EuclideanGeometry Real Affine OldestOpen.Euclid
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2 ext2 inner2 dist_sq2 dist_eq_of_sq affInd_iff mem_line_iff
  mem_line_det par_det C_reflect C_mid C_apex apex sqrt3_sq nsq_pos area_tri area_pgram norm_mul_sin)

namespace Hb

/-- The polygonal number with `a` angles and side `n` is `P`: `2 P = n ((a - 2)(n - 1) + 2)`. -/
def Polygonal (a n P : ℕ) : Prop := 2 * P = n * ((a - 2) * (n - 1) + 2)

/-- Length of the arc `XY` of the circle about `O` through `X`: radius times central angle. -/
noncomputable def arc (O X Y : Pt) : ℝ := dist X O * ∠ X O Y

/-- The point `a + x (b - a) + y J(b - a)`, `J` the quarter turn. -/
noncomputable def pt (a b : Pt) (x y : ℝ) : Pt :=
  !₂[a 0 + x * (b 0 - a 0) - y * (b 1 - a 1), a 1 + x * (b 1 - a 1) + y * (b 0 - a 0)]

lemma dpt (a b : Pt) (x y x' y' : ℝ) : dist (pt a b x y) (pt a b x' y') ^ 2 =
    ((x - x') ^ 2 + (y - y') ^ 2) * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
  rw [dist_sq2]; simp [pt]; ring

lemma dpa (a b : Pt) (x y : ℝ) : dist (pt a b x y) a ^ 2 =
    (x ^ 2 + y ^ 2) * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
  rw [dist_sq2]; simp [pt]; ring

lemma dpb (a b : Pt) (x y : ℝ) : dist (pt a b x y) b ^ 2 =
    ((x - 1) ^ 2 + y ^ 2) * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
  rw [dist_sq2]; simp [pt]; ring

lemma dab (a b : Pt) : dist a b ^ 2 = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
  rw [dist_sq2]; ring

lemma det_pt (a b : Pt) (x y : ℝ) :
    det2 (b - a) (pt a b x y - a) = y * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
  simp [det2, pt]; ring

lemma lt_of_sq {x y : ℝ} (h : x ^ 2 < y ^ 2) (hy : 0 ≤ y) : x < y :=
  lt_of_abs_lt (abs_lt_of_sq_lt_sq h hy)

lemma sbtw_param {x y z : Pt} (h : Sbtw ℝ x y z) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ y 0 = x 0 + s * (z 0 - x 0) ∧ y 1 = x 1 + s * (z 1 - x 1) := by
  obtain ⟨⟨s, ⟨hs0, hs1⟩, rfl⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.1 h
  exact ⟨s, hs0, hs1, by simp [AffineMap.lineMap_apply]; ring, by simp [AffineMap.lineMap_apply]; ring⟩

lemma inner_of_right {a b c : Pt} (h : ∠ a b c = π / 2) :
    (a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1) = 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner2] at h
  simpa using h

lemma dsq_eq {p q r s : Pt} (h : dist p q = dist r s) :
    (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = (r 0 - s 0) ^ 2 + (r 1 - s 1) ^ 2 := by
  rw [← dist_sq2, ← dist_sq2, h]

lemma ne01 {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : a ≠ b := by
  intro hab; rw [affInd_iff, hab] at h; simp [det2] at h

lemma ne02 {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : a ≠ c := by
  intro hab; rw [affInd_iff, hab] at h; simp [det2] at h

lemma ne12 {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : b ≠ c := by
  intro hbc; rw [affInd_iff, hbc] at h; apply h; simp [det2]; ring

lemma area_sin {a b g : Pt} (h : AffineIndependent ℝ ![a, b, g]) :
    area (convexHull ℝ {a, b, g}) = dist a b * dist a g * Real.sin (∠ b a g) / 2 := by
  rw [area_tri h, ← norm_mul_sin, EuclideanGeometry.angle, dist_comm a b, dist_comm a g, dist_eq_norm,
    dist_eq_norm]
  rfl

lemma sin_lt_of_sum_lt {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y < x) (hsum : x + y < π) :
    Real.sin y < Real.sin x := by
  by_cases hx : x ≤ π / 2
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hx hyx
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

lemma sin_lt_of_sum_gt {x y : ℝ} (hx : x ≤ π) (hyx : y < x) (hsum : π < x + y) :
    Real.sin x < Real.sin y := by
  rw [← Real.sin_pi_sub x]
  by_cases hy : y ≤ π / 2
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hy (by linarith)
  · rw [← Real.sin_pi_sub y]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

end Hb

/-! ### Hypsicles -/

/-- **hypsicles-polygonal-numbers-definition-def** (Hypsicles' definition, quoted by Diophantus, *On Polygonal
Numbers*, Tannery I pp. 470–472).

"If there are numbers from the unit in equal difference, as many as you like, and the difference is 1, the sum of
all is triangular; if 2, square; if 3, pentagonal; the number of angles is called by the number greater by 2 than
the difference, and the side is the number of the terms set out, with the unit."

For every difference `d ≥ 1` and number of terms `n ≥ 1`, the sum `1 + (1 + d) + … + (1 + (n-1)d)` is the polygonal
number with `d + 2` angles and side `n`. -/
def c30 : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → Hb.Polygonal (d + 2) n (∑ i ∈ Finset.range n, (1 + i * d))

theorem c30_true : c30 := by
  intro d n _ hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  unfold Hb.Polygonal
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-! ### Scholion on Ptolemy, *Geography* 1.3.3 (Hipparchus) -/

/-- **hipparchus-against-eratosthenes-geography-g-zenith-method** (Scholion on Ptolemy, *Geography* 1.3.3;
Berger III.6).

"Taking the stars at the zenith, as was attested for Hipparchus and Ptolemy himself, and the distances between
them, how many degrees they are, we shall find what ratio it has to the greatest circle, and likewise on the earth;
for the heavenly circle and the one drawn on the earth contain similar arcs."

The mathematics: two concentric circles about `O`, radii `OP = OQ` and `OP' = OQ' = k·OP`, with `P'`, `Q'` on the
rays `OP`, `OQ`. The arcs `PQ` and `P'Q'` cut off by the same two radii have the same ratio to their whole
circles. -/
def c31 : Prop :=
  ∀ (O P Q P' Q' : Pt) (k : ℝ), 0 < k → P ≠ O → dist Q O = dist P O →
    P' -ᵥ O = k • (P -ᵥ O) → Q' -ᵥ O = k • (Q -ᵥ O) →
    Hb.arc O P Q / (2 * π * dist P O) = Hb.arc O P' Q' / (2 * π * dist P' O)

theorem c31_true : c31 := by
  intro O P Q P' Q' k hk hP _ hP' hQ'
  have hang : ∠ P' O Q' = ∠ P O Q := by
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, hP', hQ',
      InnerProductGeometry.angle_smul_smul hk.ne']
  have hd : dist P' O = k * dist P O := by
    rw [dist_eq_norm_vsub Pt, dist_eq_norm_vsub Pt, hP', norm_smul, Real.norm_eq_abs, abs_of_pos hk]
  have hPO : dist P O ≠ 0 := dist_ne_zero.2 hP
  unfold Hb.arc
  rw [hang, hd]
  field_simp

/-! ### Hero, in an-Nairizi's commentary on Euclid (Curtze) -/

/-- **hero-commentary-on-euclid-n-i-1-isos** (Curtze p. 42.24–44.8).

"It is possible that a triangle of two equal sides be always constructed on a given straight line in this way. Let
the given line be `ab` … produce `ab` both ways to the two arcs `bg`, `ad` … about `a` with radius `ad` the circle
`dze`, about `b` with radius `bg` the circle `gzt` … the line `az` is equal to the line `bz`."

Hero's construction and its result (R10, R17): on every segment `ab` there are points `g`, `d`, `z`, constructible
from `a`, `b`, with `ab` produced to `g` beyond `a` and to `d` beyond `b` (`ga = ab = bd`), `z` on the circle about
`a` of radius `ad` and on the circle about `b` of radius `bg`; and `abz` is a triangle with `za = zb`, `za ≠ ab`
(two sides alone equal). -/
def c33 : Prop :=
  ∀ a b : Pt, a ≠ b → ∃ g d z : Pt,
    Constructible {a, b} g ∧ Constructible {a, b} d ∧ Constructible {a, b} z ∧
    Sbtw ℝ g a b ∧ Sbtw ℝ a b d ∧ dist g a = dist a b ∧ dist b d = dist a b ∧
    dist z a = dist a d ∧ dist z b = dist b g ∧
    AffineIndependent ℝ ![a, b, z] ∧ dist z a = dist z b ∧ dist z a ≠ dist a b

theorem c33_true : c33 := by
  intro a b hab
  have ha : Constructible {a, b} a := .base (by simp)
  have hb : Constructible {a, b} b := .base (by simp)
  have hN : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := nsq_pos hab
  have hd : Constructible {a, b} (Hb.pt a b 2 0) := by
    convert C_reflect ha hb using 1; apply ext2 <;> simp [Hb.pt] <;> ring
  have hg : Constructible {a, b} (Hb.pt a b (-1) 0) := by
    convert C_reflect hb ha using 1; apply ext2 <;> simp [Hb.pt] <;> ring
  have hs : (Real.sqrt 15 / 2) ^ 2 = 15 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt 15 / 2 := by positivity
  have hgb : Hb.pt a b (-1) 0 ≠ b := by
    intro h; have := Hb.dpb a b (-1) 0; rw [h, dist_self] at this; nlinarith
  have had : a ≠ Hb.pt a b 2 0 := by
    intro h; have := Hb.dpa a b 2 0; rw [← h, dist_self] at this; nlinarith
  have hza : dist (Hb.pt a b (1 / 2) (Real.sqrt 15 / 2)) a = dist a (Hb.pt a b 2 0) := by
    apply dist_eq_of_sq; rw [Hb.dpa, dist_comm, Hb.dpa, hs]; ring
  have hzb : dist (Hb.pt a b (1 / 2) (Real.sqrt 15 / 2)) b = dist b (Hb.pt a b (-1) 0) := by
    apply dist_eq_of_sq; rw [Hb.dpb, dist_comm, Hb.dpb, hs]; ring
  refine ⟨Hb.pt a b (-1) 0, Hb.pt a b 2 0, Hb.pt a b (1 / 2) (Real.sqrt 15 / 2), hg, hd, ?_, ?_, ?_, ?_, ?_,
    hza, hzb, ?_, ?_, ?_⟩
  · refine Constructible.circleCircle ha hd hb hg hab (by rw [hza, dist_comm]) (by rw [hzb, dist_comm])
  · refine sbtw_iff_mem_image_Ioo_and_ne.2 ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, hgb⟩
    apply ext2 <;> simp [Hb.pt, AffineMap.lineMap_apply] <;> ring
  · refine sbtw_iff_mem_image_Ioo_and_ne.2 ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, had⟩
    apply ext2 <;> simp [Hb.pt, AffineMap.lineMap_apply] <;> ring
  · apply dist_eq_of_sq; rw [Hb.dpa, dist_sq2]; ring
  · apply dist_eq_of_sq; rw [dist_comm, Hb.dpb, dist_sq2]; ring
  · rw [affInd_iff, Hb.det_pt]; positivity
  · apply dist_eq_of_sq; rw [Hb.dpa, Hb.dpb]; ring
  · intro h
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg] at h
    have h2 := h
    rw [Hb.dpa, Hb.dab, hs] at h2
    nlinarith

/-- **hero-commentary-on-euclid-n-i-1-sc1** (Curtze p. 44.17–45.10).

"The first way, by which it is shown that the given line is shorter than one of the remaining two and longer than
the other" (of the three ways of constructing on a straight line a triangle having all sides different).

On every segment `ab` there is a scalene triangle `abh`, `h` constructible from `a`, `b`, with `bh < ab < ah`
(Hero's order: `ah` longer than `ab`, `ab` longer than `bh`). -/
def c34 : Prop :=
  ∀ a b : Pt, a ≠ b → ∃ h : Pt, Constructible {a, b} h ∧ AffineIndependent ℝ ![a, b, h] ∧
    dist b h < dist a b ∧ dist a b < dist a h

theorem c34_true : c34 := by
  intro a b hab
  have ha : Constructible {a, b} a := .base (by simp)
  have hb : Constructible {a, b} b := .base (by simp)
  have hN : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := nsq_pos hab
  have hs : (Real.sqrt 3 / 4) ^ 2 = 3 / 16 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨Hb.pt a b (5 / 4) (Real.sqrt 3 / 4), ?_, ?_, ?_, ?_⟩
  · convert C_mid (C_apex ha hb hab sqrt3_sq) (C_reflect ha hb) using 1
    apply ext2 <;> simp [Hb.pt, apex] <;> ring
  · rw [affInd_iff, Hb.det_pt]; positivity
  · apply Hb.lt_of_sq _ dist_nonneg
    rw [dist_comm, Hb.dpb, Hb.dab, hs]; nlinarith
  · apply Hb.lt_of_sq _ dist_nonneg
    rw [dist_comm a (Hb.pt _ _ _ _), Hb.dpa, Hb.dab, hs]; nlinarith

/-- **hero-commentary-on-euclid-n-i-1-sc2** (Curtze p. 45.11–46.15).

"The second way, by which it is shown that the given line is shorter than each of the two lines."

On every segment `ab` there is a scalene triangle `abt`, `t` constructible from `a`, `b`, with `ab < bt < at`
(Hero's order: `at` longer than `bt`, `bt` longer than `ba`). -/
def c35 : Prop :=
  ∀ a b : Pt, a ≠ b → ∃ t : Pt, Constructible {a, b} t ∧ AffineIndependent ℝ ![a, b, t] ∧
    dist a b < dist b t ∧ dist b t < dist a t

theorem c35_true : c35 := by
  intro a b hab
  have ha : Constructible {a, b} a := .base (by simp)
  have hb : Constructible {a, b} b := .base (by simp)
  have hN : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := nsq_pos hab
  have hd : Constructible {a, b} (Hb.pt a b 2 0) := by
    convert C_reflect ha hb using 1; apply ext2 <;> simp [Hb.pt] <;> ring
  have hg : Constructible {a, b} (Hb.pt a b (-1) 0) := by
    convert C_reflect hb ha using 1; apply ext2 <;> simp [Hb.pt] <;> ring
  have hs : (Real.sqrt 15 / 2) ^ 2 = 15 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hbd : b ≠ Hb.pt a b 2 0 := by
    intro h
    have := Hb.dpb a b 2 0
    rw [← h, dist_self] at this
    nlinarith
  refine ⟨Hb.pt a b (3 / 2) (Real.sqrt 15 / 2), ?_, ?_, ?_, ?_⟩
  · refine Constructible.circleCircle hb hg hd ha hbd ?_ ?_
    · apply dist_eq_of_sq; rw [Hb.dpb, Hb.dpb, hs]; ring
    · apply dist_eq_of_sq; rw [Hb.dpt, dist_comm, Hb.dpa, sub_zero, hs]; ring
  · rw [affInd_iff, Hb.det_pt]; positivity
  · apply Hb.lt_of_sq _ dist_nonneg
    rw [dist_comm b, Hb.dpb, Hb.dab, hs]; nlinarith
  · apply Hb.lt_of_sq _ dist_nonneg
    rw [dist_comm b, dist_comm a, Hb.dpb, Hb.dpa, hs]; nlinarith

/-- **hero-commentary-on-euclid-n-i-1-sc3** (Curtze p. 46.16–33).

"The third way, by which it is shown that the given line is longer than each of the two remaining lines" (still a
triangle having all sides different).

On every segment `ab` there is a scalene triangle `abz`, `z` constructible from `a`, `b`, with `az < ab`,
`bz < ab` and `az ≠ bz`. -/
def c36 : Prop :=
  ∀ a b : Pt, a ≠ b → ∃ z : Pt, Constructible {a, b} z ∧ AffineIndependent ℝ ![a, b, z] ∧
    dist a z < dist a b ∧ dist b z < dist a b ∧ dist a z ≠ dist b z

theorem c36_true : c36 := by
  intro a b hab
  have ha : Constructible {a, b} a := .base (by simp)
  have hb : Constructible {a, b} b := .base (by simp)
  have hN : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := nsq_pos hab
  have hs : (Real.sqrt 3 / 4) ^ 2 = 3 / 16 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨Hb.pt a b (3 / 4) (Real.sqrt 3 / 4), ?_, ?_, ?_, ?_, ?_⟩
  · convert C_mid (C_apex ha hb hab sqrt3_sq) hb using 1
    apply ext2 <;> simp [Hb.pt, apex] <;> ring
  · rw [affInd_iff, Hb.det_pt]; positivity
  · apply Hb.lt_of_sq _ dist_nonneg
    rw [dist_comm a, Hb.dpa, Hb.dab, hs]; nlinarith
  · apply Hb.lt_of_sq _ dist_nonneg
    rw [dist_comm b, Hb.dpb, Hb.dab, hs]; nlinarith
  · intro h
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg] at h
    have h2 := h
    rw [dist_comm a, dist_comm b, Hb.dpa, Hb.dpb, hs] at h2
    nlinarith

/-- **hero-commentary-on-euclid-n-i-11** (Curtze p. 54.27–55.26).

"If someone says: I want a straight line drawn from the point `a`, which is the extremity of the line, perpendicular
to the line `ab`. I mark on the line `ab` a point `g`, at which I raise the perpendicular `gd` … cut off from `gd`
what is equal to the line `ag` … raise the perpendicular `de` … divide the angle `agd` in two halves … meeting `de`
at the point `e`. Then I join `ae`: I say that the line `ae` is perpendicular to `ab` at the point `a`."

Hero's construction and its result (R10, R17): for every segment `ab` there are points `g`, `d`, `e`,
constructible from `a`, `b`, with `g` on `ab`, `gd ⊥ ab` and `gd = ag`, `de ⊥ gd`, `ge` bisecting the angle `agd`;
and `ae ⊥ ab`. -/
def c37 : Prop :=
  ∀ a b : Pt, a ≠ b → ∃ g d e : Pt,
    Constructible {a, b} g ∧ Constructible {a, b} d ∧ Constructible {a, b} e ∧
    Sbtw ℝ a g b ∧ ∠ a g d = π / 2 ∧ dist g d = dist a g ∧ ∠ g d e = π / 2 ∧ ∠ a g e = ∠ e g d ∧
    ∠ e a b = π / 2

theorem c37_true : c37 := by
  intro a b hab
  have ha : Constructible {a, b} a := .base (by simp)
  have hb : Constructible {a, b} b := .base (by simp)
  have hN : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := nsq_pos hab
  have hs : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := sqrt3_sq
  set g := Hb.pt a b (1 / 2) 0 with hgdef
  set P := Hb.pt a b (1 / 2) (Real.sqrt 3 / 2) with hPdef
  set d := Hb.pt a b (1 / 2) (1 / 2) with hddef
  set e := Hb.pt a b 0 (1 / 2) with hedef
  have hg : Constructible {a, b} g := by
    convert C_mid ha hb using 1; apply ext2 <;> simp [g, Hb.pt] <;> ring
  have hP : Constructible {a, b} P := by
    convert C_apex ha hb hab sqrt3_sq using 1; apply ext2 <;> simp [P, Hb.pt, apex] <;> ring
  have hgP : g ≠ P := by
    intro h; have := Hb.dpt a b (1 / 2) 0 (1 / 2) (Real.sqrt 3 / 2)
    rw [← hgdef, ← hPdef, h, dist_self] at this
    have h3 : ((1 : ℝ) / 2 - 1 / 2) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [zero_sub, neg_sq, hs]; ring
    rw [h3] at this; nlinarith
  have hdg : dist d g = dist a g := by
    apply dist_eq_of_sq; rw [Hb.dpt, dist_comm, Hb.dpa]; ring
  have hd : Constructible {a, b} d := by
    refine Constructible.lineCircle hg hP hg ha hgP ?_ hdg
    rw [mem_line_det hgP]; simp [d, g, P, det2, Hb.pt]; ring
  have he : Constructible {a, b} e := by
    convert OldestOpen.Euclid.BookI.Prop43to46Aux.C_trans hg ha hd using 1
    apply ext2 <;> simp [d, g, e, Hb.pt] <;> ring
  refine ⟨g, d, e, hg, hd, he, ?_, ?_, by rw [dist_comm, hdg], ?_, ?_, ?_⟩
  · have hgb : a ≠ b := hab
    refine sbtw_iff_mem_image_Ioo_and_ne.2 ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, hgb⟩
    apply ext2 <;> simp [g, Hb.pt, AffineMap.lineMap_apply] <;> ring
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner2]
    simp [d, g, Hb.pt]; ring
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner2]
    simp [d, g, e, Hb.pt]; ring
  · have h1 : inner ℝ (a -ᵥ g) (e -ᵥ g) = inner ℝ (e -ᵥ g) (d -ᵥ g) := by
      rw [inner2, inner2]; simp [d, g, e, Hb.pt]; ring
    have h2 : ‖a -ᵥ g‖ = ‖d -ᵥ g‖ := by
      rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, hdg]
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, InnerProductGeometry.angle,
      InnerProductGeometry.angle, h1, h2, mul_comm]
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner2]
    simp [e, Hb.pt]; ring

/-- **hero-commentary-on-euclid-n-i-19-lem** (Curtze p. 56.22–57.29).

"When the angle `bag` of the triangle `abg` is divided in two halves by the line `ad`, and `gd` is longer than
`db`, I say that the line `ga` is longer than the line `ab`."

Triangle `abg`, `d` on the base `bg` with `∠bad = ∠dag`, `db < gd`: then `ab < ag`. -/
def c38 : Prop :=
  ∀ a b g d : Pt, AffineIndependent ℝ ![a, b, g] → Sbtw ℝ b d g → ∠ b a d = ∠ d a g →
    dist d b < dist g d → dist a b < dist a g

theorem c38_true : c38 := by
  intro a b g d hT hS hbis hlt
  obtain ⟨⟨s, ⟨hs0, hs1⟩, rfl⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.1 hS
  have hD := affInd_iff.1 hT
  have e1 : det2 (b - a) (AffineMap.lineMap b g s - a) = s * det2 (b - a) (g - a) := by
    simp [det2, AffineMap.lineMap_apply]; ring
  have e2 : det2 (g - a) (AffineMap.lineMap b g s - a) = -((1 - s) * det2 (b - a) (g - a)) := by
    simp [det2, AffineMap.lineMap_apply]; ring
  have n1 := norm_mul_sin (b - a) (AffineMap.lineMap b g s - a)
  have n2 := norm_mul_sin (g - a) (AffineMap.lineMap b g s - a)
  have hang : InnerProductGeometry.angle (b - a) (AffineMap.lineMap b g s - a) =
      InnerProductGeometry.angle (g - a) (AffineMap.lineMap b g s - a) := by
    have h := hbis
    simp only [EuclideanGeometry.angle, vsub_eq_sub] at h
    rw [h, InnerProductGeometry.angle_comm]
  rw [hang, e1] at n1
  rw [e2, abs_neg] at n2
  rw [abs_mul, abs_of_pos hs0] at n1
  rw [abs_mul, abs_of_pos (sub_pos.2 hs1)] at n2
  have hdb : dist (AffineMap.lineMap b g s) b = s * dist b g := by
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos hs0]
  have hgd : dist g (AffineMap.lineMap b g s) = (1 - s) * dist b g := by
    rw [dist_comm, dist_lineMap_right, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hs1)]
  rw [hdb, hgd] at hlt
  have hbg : 0 < dist b g := dist_pos.2 (Hb.ne12 hT)
  have hs : s < 1 - s := lt_of_mul_lt_mul_right hlt hbg.le
  have hDp : 0 < |det2 (b - a) (g - a)| := abs_pos.2 hD
  rw [dist_comm a b, dist_comm a g, dist_eq_norm, dist_eq_norm]
  have hK : 0 ≤ ‖AffineMap.lineMap b g s - a‖ *
      Real.sin (InnerProductGeometry.angle (g - a) (AffineMap.lineMap b g s - a)) :=
    mul_nonneg (norm_nonneg _) (InnerProductGeometry.sin_angle_nonneg _ _)
  by_contra hcon
  rw [not_lt] at hcon
  have := mul_le_mul_of_nonneg_right hcon hK
  nlinarith

/-- **hero-commentary-on-euclid-n-i-19** (Curtze p. 57.29–58.19).

"I say that, if the angle `abg` of the triangle `abg` is greater than the angle `agd` [`= agb`, `d` on `bg`], the
side `ag` will be greater than the side `ab`."

Triangle `abg` with `∠agb < ∠abg`: then `ab < ag`. -/
def c39 : Prop :=
  ∀ a b g : Pt, AffineIndependent ℝ ![a, b, g] → ∠ a g b < ∠ a b g → dist a b < dist a g

theorem c39_true : c39 := by
  intro a b g hT h
  exact BookI.Prop19_true a b g hT (by rw [EuclideanGeometry.angle_comm]; exact h)

/-- **hero-commentary-on-euclid-n-i-37a** (Curtze p. 75.27–77.9).

"Any two triangles, two sides of one equal to two sides of the other, each to its correspondent, but the angle of
one contained by the equal sides greater than that of the other, and [the two angles] joined are equal to two
right angles, the triangles will be equal."

Triangles `abg`, `dez` with `ab = de`, `ag = dz`, `∠edz < ∠bag` and `∠bag + ∠edz = π`: equal areas. -/
def c40 : Prop :=
  ∀ a b g d e z : Pt, AffineIndependent ℝ ![a, b, g] → AffineIndependent ℝ ![d, e, z] →
    dist a b = dist d e → dist a g = dist d z → ∠ e d z < ∠ b a g → ∠ b a g + ∠ e d z = π →
    area (convexHull ℝ {a, b, g}) = area (convexHull ℝ {d, e, z})

theorem c40_true : c40 := by
  intro a b g d e z h1 h2 hab hag _ hsum
  rw [Hb.area_sin h1, Hb.area_sin h2, ← hab, ← hag]
  have : ∠ e d z = π - ∠ b a g := by linarith
  rw [this, Real.sin_pi_sub]

/-- **hero-commentary-on-euclid-n-i-37b** (Curtze p. 77.10–78.3).

"And if they are less than two right angles, the triangle whose angle is greater will be greater than the other
triangle."

Triangles `abg`, `dez` with `ab = de`, `ag = dz`, `∠edz < ∠bag` and `∠bag + ∠edz < π`: `abg` has the greater
area. -/
def c41 : Prop :=
  ∀ a b g d e z : Pt, AffineIndependent ℝ ![a, b, g] → AffineIndependent ℝ ![d, e, z] →
    dist a b = dist d e → dist a g = dist d z → ∠ e d z < ∠ b a g → ∠ b a g + ∠ e d z < π →
    area (convexHull ℝ {d, e, z}) < area (convexHull ℝ {a, b, g})

theorem c41_true : c41 := by
  intro a b g d e z h1 h2 hab hag hlt hsum
  rw [Hb.area_sin h1, Hb.area_sin h2, ← hab, ← hag]
  have hs := Hb.sin_lt_of_sum_lt (EuclideanGeometry.angle_nonneg e d z) hlt hsum
  have hp : 0 < dist a b * dist a g :=
    mul_pos (dist_pos.2 (Hb.ne01 h1)) (dist_pos.2 (Hb.ne02 h1))
  nlinarith

/-- **hero-commentary-on-euclid-n-i-37c** (Curtze p. 78.4–16).

"And if they are greater than two right angles, the triangle whose angle is less will be greater than the other
triangle."

Triangles `abg`, `dez` with `ab = de`, `ag = dz`, `∠edz < ∠bag` and `∠bag + ∠edz > π`: `dez` has the greater
area. -/
def c42 : Prop :=
  ∀ a b g d e z : Pt, AffineIndependent ℝ ![a, b, g] → AffineIndependent ℝ ![d, e, z] →
    dist a b = dist d e → dist a g = dist d z → ∠ e d z < ∠ b a g → π < ∠ b a g + ∠ e d z →
    area (convexHull ℝ {a, b, g}) < area (convexHull ℝ {d, e, z})

theorem c42_true : c42 := by
  intro a b g d e z h1 h2 hab hag hlt hsum
  rw [Hb.area_sin h1, Hb.area_sin h2, ← hab, ← hag]
  have hs := Hb.sin_lt_of_sum_gt (EuclideanGeometry.angle_le_pi b a g) hlt hsum
  have hp : 0 < dist a b * dist a g :=
    mul_pos (dist_pos.2 (Hb.ne01 h1)) (dist_pos.2 (Hb.ne02 h1))
  nlinarith

/-- **hero-commentary-on-euclid-n-i-47-lem1** (Curtze p. 79.1–35).

"When I draw in the triangle `abg` the line `de` parallel to the base `bg`, and `bg` is divided in two halves by
the line `ahz`, then the line `dh` is also equal to the line `he`."

Triangle `abg`, `d` on `ab`, `e` on `ag` (strictly inside), `de ∥ bg`, `z` the midpoint of `bg`, `h` on `az` and on
`de`: then `dh = he`. -/
def c43 : Prop :=
  ∀ a b g d e z h : Pt, AffineIndependent ℝ ![a, b, g] → Sbtw ℝ a d b → Sbtw ℝ a e g →
    line[ℝ, d, e] ∥ line[ℝ, b, g] → z = midpoint ℝ b g → h ∈ line[ℝ, a, z] → h ∈ line[ℝ, d, e] →
    dist d h = dist h e

theorem c43_true : c43 := by
  intro a b g d e z h hT hd he hpar hz hh1 hh2
  obtain ⟨s, hs0, _, hd0, hd1⟩ := Hb.sbtw_param hd
  obtain ⟨t, _, _, he0, he1⟩ := Hb.sbtw_param he
  have hP := par_det hpar
  have hD := affInd_iff.1 hT
  obtain ⟨k, rfl⟩ := mem_line_iff.1 hh2
  obtain ⟨r, hr⟩ := mem_line_iff.1 hh1
  subst hz
  have r0 := congrArg (· 0) hr
  have r1 := congrArg (· 1) hr
  simp only [det2, PiLp.sub_apply] at hP hD
  simp [midpoint_eq_smul_add] at r0 r1
  simp only [hd0, he0, hd1, he1] at hP r0 r1
  have hts : (t - s) * ((b 0 - a 0) * (g 1 - a 1) - (b 1 - a 1) * (g 0 - a 0)) = 0 := by
    linear_combination hP
  have hts' : t = s := by
    rcases mul_eq_zero.1 hts with h | h
    · linarith
    · exact absurd h hD
  subst hts'
  have x0 : (r / 2 - t + k * t) * (b 0 - a 0) + (r / 2 - k * t) * (g 0 - a 0) = 0 := by
    linear_combination -r0
  have x1 : (r / 2 - t + k * t) * (b 1 - a 1) + (r / 2 - k * t) * (g 1 - a 1) = 0 := by
    linear_combination -r1
  have hα : (r / 2 - t + k * t) * ((b 0 - a 0) * (g 1 - a 1) - (b 1 - a 1) * (g 0 - a 0)) = 0 := by
    linear_combination (g 1 - a 1) * x0 - (g 0 - a 0) * x1
  have hβ : (r / 2 - k * t) * ((b 0 - a 0) * (g 1 - a 1) - (b 1 - a 1) * (g 0 - a 0)) = 0 := by
    linear_combination (b 0 - a 0) * x1 - (b 1 - a 1) * x0
  have hα' := (mul_eq_zero.1 hα).resolve_right hD
  have hβ' := (mul_eq_zero.1 hβ).resolve_right hD
  have hk : t * (2 * k - 1) = 0 := by linear_combination hα' - hβ'
  have hk' : k = 1 / 2 := by
    rcases mul_eq_zero.1 hk with h | h
    · linarith
    · linarith
  subst hk'
  apply dist_eq_of_sq
  rw [dist_sq2, dist_sq2]
  simp
  ring

/-- **hero-commentary-on-euclid-n-i-47-lem2** (Curtze p. 80.1–81.24).

"If three lines pass between two lines `ab` and `gd` which are parallel, cutting one another at one point, as the
lines `ad`, `bg`, `ez` cut at the point `h`, then if the line `gz` is equal to the line `zd`, the line `ae` will be
equal to the line `eb`; … when the line `ah` is greater than the line `hd`, then the line `bh` will be greater than
the line `hg`; and if it is equal to it, it will be equal; and if less, less."

Distinct parallel lines `ab`, `gd`; `ad`, `bg` cross at `h` between them, and a third line through `h` meets `ab`
at `e` and `gd` at `z` (`h` between `e` and `z`). Then `hd < ah → hg < bh`, `ah = hd → bh = hg`,
`ah < hd → bh < hg`, and `gz = zd → ae = eb`. (The manuscript's "I say that `bh` is less than `hg`" inside the
proof contradicts its own enunciation and conclusion; the enunciation is stated.) -/
def c44 : Prop :=
  ∀ a b g d h e z : Pt, a ≠ b → g ≠ d → line[ℝ, a, b] ∥ line[ℝ, g, d] → g ∉ line[ℝ, a, b] →
    Sbtw ℝ a h d → Sbtw ℝ b h g → e ∈ line[ℝ, a, b] → z ∈ line[ℝ, g, d] → Sbtw ℝ e h z →
    (dist h d < dist a h → dist h g < dist b h) ∧ (dist a h = dist h d → dist b h = dist h g) ∧
    (dist a h < dist h d → dist b h < dist h g) ∧ (dist g z = dist z d → dist a e = dist e b)

theorem c44_true : c44 := by
  intro a b g d h e z hab hgd hpar hg h1 h2 he hz h3
  obtain ⟨s, hs0, hs1, Hs0, Hs1⟩ := Hb.sbtw_param h1
  obtain ⟨t, ht0, ht1, Ht0, Ht1⟩ := Hb.sbtw_param h2
  obtain ⟨q, hq0, hq1, Hq0, Hq1⟩ := Hb.sbtw_param h3
  obtain ⟨p, rfl⟩ := mem_line_iff.1 he
  obtain ⟨w, rfl⟩ := mem_line_iff.1 hz
  have hP := par_det hpar
  have hG : det2 (b - a) (g - a) ≠ 0 := fun h0 => hg ((mem_line_det hab).2 h0)
  simp only [det2, PiLp.sub_apply] at hP hG
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at Hq0 Hq1
  have h5 : s * ((b 0 - a 0) * (d 1 - a 1) - (b 1 - a 1) * (d 0 - a 0)) =
      t * ((b 0 - a 0) * (g 1 - a 1) - (b 1 - a 1) * (g 0 - a 0)) := by
    linear_combination (b 0 - a 0) * (Ht1 - Hs1) - (b 1 - a 1) * (Ht0 - Hs0)
  have hDd : (b 0 - a 0) * (d 1 - a 1) - (b 1 - a 1) * (d 0 - a 0) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h5
    exact hG ((mul_eq_zero.1 h5.symm).resolve_left ht0.ne')
  have hst : (t - s) * ((b 0 - a 0) * (d 1 - a 1) - (b 1 - a 1) * (d 0 - a 0)) = 0 := by
    linear_combination t * hP - (b 0 - a 0) * (Ht1 - Hs1) + (b 1 - a 1) * (Ht0 - Hs0)
  have hts : t = s := by linarith [(mul_eq_zero.1 hst).resolve_right hDd]
  subst hts
  -- distances along the two crossing lines
  have dah : dist a h ^ 2 = t ^ 2 * ((d 0 - a 0) ^ 2 + (d 1 - a 1) ^ 2) := by
    rw [dist_sq2, Hs0, Hs1]; ring
  have dhd : dist h d ^ 2 = (1 - t) ^ 2 * ((d 0 - a 0) ^ 2 + (d 1 - a 1) ^ 2) := by
    rw [dist_sq2, Hs0, Hs1]; ring
  have dbh : dist b h ^ 2 = t ^ 2 * ((g 0 - b 0) ^ 2 + (g 1 - b 1) ^ 2) := by
    rw [dist_sq2, Ht0, Ht1]; ring
  have dhg : dist h g ^ 2 = (1 - t) ^ 2 * ((g 0 - b 0) ^ 2 + (g 1 - b 1) ^ 2) := by
    rw [dist_sq2, Ht0, Ht1]; ring
  have had : a ≠ d := Sbtw.left_ne_right h1
  have hbg : b ≠ g := Sbtw.left_ne_right h2
  have hX : 0 < (d 0 - a 0) ^ 2 + (d 1 - a 1) ^ 2 := nsq_pos had
  have hY : 0 < (g 0 - b 0) ^ 2 + (g 1 - b 1) ^ 2 := nsq_pos hbg
  have sq_lt : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → (x < y ↔ x ^ 2 < y ^ 2) := fun hx hy =>
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
  · rw [sq_lt dist_nonneg dist_nonneg, dhd, dah] at hh
    rw [sq_lt dist_nonneg dist_nonneg, dhg, dbh]
    have : (1 - t) ^ 2 < t ^ 2 := lt_of_mul_lt_mul_right hh hX.le
    exact mul_lt_mul_of_pos_right this hY
  · have h' := congrArg (· ^ 2) hh
    simp only [dah, dhd] at h'
    have : t ^ 2 = (1 - t) ^ 2 := mul_right_cancel₀ hX.ne' h'
    apply dist_eq_of_sq; rw [dbh, dhg, this]
  · rw [sq_lt dist_nonneg dist_nonneg, dhd, dah] at hh
    rw [sq_lt dist_nonneg dist_nonneg, dhg, dbh]
    have : t ^ 2 < (1 - t) ^ 2 := lt_of_mul_lt_mul_right hh hX.le
    exact mul_lt_mul_of_pos_right this hY
  · -- the third line: `w = 1 - p`
    have x0 : (t * (1 - q) * (1 - p) - q * (1 - t) * w) * (a 0 - h 0) +
        (t * (1 - q) * p - q * (1 - t) * (1 - w)) * (b 0 - h 0) = 0 := by
      linear_combination (-t) * Hq0 + q * (1 - w) * Ht0 + q * w * Hs0
    have x1 : (t * (1 - q) * (1 - p) - q * (1 - t) * w) * (a 1 - h 1) +
        (t * (1 - q) * p - q * (1 - t) * (1 - w)) * (b 1 - h 1) = 0 := by
      linear_combination (-t) * Hq1 + q * (1 - w) * Ht1 + q * w * Hs1
    have hAB : (a 0 - h 0) * (b 1 - h 1) - (a 1 - h 1) * (b 0 - h 0) =
        t * ((b 0 - a 0) * (d 1 - a 1) - (b 1 - a 1) * (d 0 - a 0)) := by
      rw [Hs0, Hs1]; ring
    have hABne : (a 0 - h 0) * (b 1 - h 1) - (a 1 - h 1) * (b 0 - h 0) ≠ 0 := by
      rw [hAB]; exact mul_ne_zero ht0.ne' hDd
    have hα := (mul_eq_zero.1 (show (t * (1 - q) * (1 - p) - q * (1 - t) * w) *
        ((a 0 - h 0) * (b 1 - h 1) - (a 1 - h 1) * (b 0 - h 0)) = 0 by
      linear_combination (b 1 - h 1) * x0 - (b 0 - h 0) * x1)).resolve_right hABne
    have hβ := (mul_eq_zero.1 (show (t * (1 - q) * p - q * (1 - t) * (1 - w)) *
        ((a 0 - h 0) * (b 1 - h 1) - (a 1 - h 1) * (b 0 - h 0)) = 0 by
      linear_combination (a 0 - h 0) * x1 - (a 1 - h 1) * x0)).resolve_right hABne
    have hw : q * (1 - t) * (1 - p - w) = 0 := by linear_combination p * hα - (1 - p) * hβ
    have hw' : w = 1 - p := by
      have hq : q * (1 - t) ≠ 0 := mul_ne_zero hq0.ne' (by linarith)
      linarith [(mul_eq_zero.1 hw).resolve_left hq]
    subst hw'
    have hZ : 0 < (d 0 - g 0) ^ 2 + (d 1 - g 1) ^ 2 := nsq_pos hgd
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg] at hh
    have h' := hh
    rw [dist_sq2, dist_sq2] at h'
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h'
    have hp : p = 1 / 2 := by
      have : (1 - 2 * p) * ((d 0 - g 0) ^ 2 + (d 1 - g 1) ^ 2) = 0 := by linear_combination h'
      linarith [(mul_eq_zero.1 this).resolve_right hZ.ne']
    subst hp
    apply dist_eq_of_sq
    rw [dist_sq2, dist_sq2]
    simp
    ring

/-- **hero-commentary-on-euclid-n-i-47-lem3** (Curtze p. 81.25–83.5).

"If in the parallelogram `ab` there are two parallelograms `aehd`, `bzhg`, and the area `dz` is equal to the area
`eg`, and I produce the line `ah` … I say that `ahtb` is a straight line."

Parallelogram `aPbQ` (`a`, `b` opposite), `e` on `aP`, `d` on `aQ`, `aehd` a parallelogram; `z` on `Qb`, `g` on
`Pb`, `bzhg` a parallelogram; the complements `dhzQ` and `ePgh` of equal area. Then `b` lies on the line `ah`. -/
def c45 : Prop :=
  ∀ a P b Q e d h z g : Pt, AffineIndependent ℝ ![a, P, Q] → b = P + (Q - a) →
    Sbtw ℝ a e P → Sbtw ℝ a d Q → h - e = d - a → Sbtw ℝ Q z b → Sbtw ℝ P g b → h - z = g - b →
    area (convexHull ℝ {d, h, z, Q}) = area (convexHull ℝ {e, P, g, h}) → b ∈ line[ℝ, a, h]

theorem c45_true : c45 := by
  intro a P b Q e d h z g hT hb he hd hh hz hg hzh harea
  have hD := affInd_iff.1 hT
  simp only [det2, PiLp.sub_apply] at hD
  subst hb
  have hh' : h = e + (d - a) := by rw [← hh]; abel
  subst hh'
  obtain ⟨x, hx0, hx1, e0, e1⟩ := Hb.sbtw_param he
  obtain ⟨y, hy0, hy1, d0, d1⟩ := Hb.sbtw_param hd
  obtain ⟨μ, -, -, z0, z1⟩ := Hb.sbtw_param hz
  obtain ⟨l, -, -, g0, g1⟩ := Hb.sbtw_param hg
  have k0 := congrArg (· 0) hzh
  have k1 := congrArg (· 1) hzh
  simp only [PiLp.add_apply, PiLp.sub_apply] at k0 k1 z0 z1 g0 g1
  rw [e0, d0, z0, g0] at k0
  rw [e1, d1, z1, g1] at k1
  have hμ := (mul_eq_zero.1 (show (x - μ) * ((P 0 - a 0) * (Q 1 - a 1) - (P 1 - a 1) * (Q 0 - a 0)) = 0 by
    linear_combination (Q 1 - a 1) * k0 - (Q 0 - a 0) * k1)).resolve_right hD
  have hl := (mul_eq_zero.1 (show (y - l) * ((P 0 - a 0) * (Q 1 - a 1) - (P 1 - a 1) * (Q 0 - a 0)) = 0 by
    linear_combination (P 0 - a 0) * k1 - (P 1 - a 1) * k0)).resolve_right hD
  have hzc : z = e + (d - a) + (Q - d) := by
    apply ext2 <;> simp only [PiLp.add_apply, PiLp.sub_apply]
    · rw [z0, e0]; linear_combination -(P 0 - a 0) * hμ
    · rw [z1, e1]; linear_combination -(P 1 - a 1) * hμ
  have hgc : g = P + (e + (d - a) - e) := by
    apply ext2 <;> simp only [PiLp.add_apply, PiLp.sub_apply]
    · rw [g0, d0]; linear_combination -(Q 0 - a 0) * hl
    · rw [g1, d1]; linear_combination -(Q 1 - a 1) * hl
  have hA1 : det2 (e + (d - a) - d) (Q - d) =
      x * (1 - y) * ((P 0 - a 0) * (Q 1 - a 1) - (P 1 - a 1) * (Q 0 - a 0)) := by
    simp only [det2, PiLp.add_apply, PiLp.sub_apply]; rw [e0, e1, d0, d1]; ring
  have hA2 : det2 (P - e) (e + (d - a) - e) =
      (1 - x) * y * ((P 0 - a 0) * (Q 1 - a 1) - (P 1 - a 1) * (Q 0 - a 0)) := by
    simp only [det2, PiLp.add_apply, PiLp.sub_apply]; rw [e0, e1, d0, d1]; ring
  rw [area_pgram hzc, area_pgram hgc, hA1, hA2, abs_mul (x * (1 - y)), abs_mul ((1 - x) * y),
    abs_of_pos (mul_pos hx0 (by linarith : (0:ℝ) < 1 - y)),
    abs_of_pos (mul_pos (by linarith : (0:ℝ) < 1 - x) hy0)] at harea
  have hxy : x = y := by
    have := mul_right_cancel₀ (abs_pos.2 hD).ne' harea
    linarith
  subst hxy
  refine mem_line_iff.2 ⟨1 / x, ?_⟩
  apply ext2 <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  · rw [e0, d0]; field_simp; ring
  · rw [e1, d1]; field_simp; ring

/-- **hero-commentary-on-euclid-n-i-47-conc** (Curtze p. 78.19–84.27).

"I want to show that three lines, namely the two which are drawn from two angles of the two squares to the two
angles of the right-angled triangle, and the one which is drawn from the right angle parallel to the two sides of
the square, cut one another at one point."

Right triangle `abg` (right angle at `a`); square `abez` on `ab` and square `aght` on `ag`, drawn outward (`a` lies
between `z` and `g` and between `t` and `b`, as in Hero's figure and Euclid I.47). The line `eg`, the line `hb` and
the line through `a` parallel to the sides of the square on `bg` (that is, perpendicular to `bg`) meet in one
point `m`. -/
def c46 : Prop :=
  ∀ a b g e z h t : Pt, AffineIndependent ℝ ![a, b, g] → ∠ b a g = π / 2 →
    (dist a b = dist b e ∧ dist b e = dist e z ∧ dist e z = dist z a ∧
      ∠ z a b = π / 2 ∧ ∠ a b e = π / 2 ∧ ∠ b e z = π / 2 ∧ ∠ e z a = π / 2) →
    (dist a g = dist g h ∧ dist g h = dist h t ∧ dist h t = dist t a ∧
      ∠ t a g = π / 2 ∧ ∠ a g h = π / 2 ∧ ∠ g h t = π / 2 ∧ ∠ h t a = π / 2) →
    Sbtw ℝ z a g → Sbtw ℝ t a b →
    ∃ m : Pt, m ∈ line[ℝ, e, g] ∧ m ∈ line[ℝ, h, b] ∧ inner ℝ (m -ᵥ a) (g -ᵥ b) = 0

theorem c46_true : c46 := by
  intro a b g e z h t hT hA hsq1 hsq2 hz ht
  obtain ⟨h1, h2, h3, -, habe, -, -⟩ := hsq1
  obtain ⟨k1, k2, k3, -, hagh, -, -⟩ := hsq2
  have hA' := Hb.inner_of_right hA
  have hB' := Hb.inner_of_right habe
  have hG' := Hb.inner_of_right hagh
  have hU : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := nsq_pos (Hb.ne01 hT)
  have hGp : 0 < (g 0 - a 0) ^ 2 + (g 1 - a 1) ^ 2 := nsq_pos (Hb.ne02 hT)
  obtain ⟨l, hl0, hl1, hz0, hz1⟩ := Hb.sbtw_param hz
  obtain ⟨l', hl0', hl1', ht0, ht1⟩ := Hb.sbtw_param ht
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = l / (1 - l) := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = l' / (1 - l') := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; exact div_pos hl0 (by linarith)
  have hcpos' : 0 < c' := by rw [hc']; exact div_pos hl0' (by linarith)
  have hl : 1 - l ≠ 0 := by linarith
  have hl' : 1 - l' ≠ 0 := by linarith
  have zc0 : z 0 = a 0 - c * (g 0 - a 0) := by rw [hc]; field_simp; linear_combination -hz0
  have zc1 : z 1 = a 1 - c * (g 1 - a 1) := by rw [hc]; field_simp; linear_combination -hz1
  have tc0 : t 0 = a 0 - c' * (b 0 - a 0) := by rw [hc']; field_simp; linear_combination -ht0
  have tc1 : t 1 = a 1 - c' * (b 1 - a 1) := by rw [hc']; field_simp; linear_combination -ht1
  -- the sides of the squares at `a`
  have hza := Hb.dsq_eq (show dist z a = dist a b from (h1.trans (h2.trans h3)).symm)
  have hta := Hb.dsq_eq (show dist t a = dist a g from (k1.trans (k2.trans k3)).symm)
  rw [zc0, zc1] at hza
  rw [tc0, tc1] at hta
  have hc1 : c ^ 2 * ((g 0 - a 0) ^ 2 + (g 1 - a 1) ^ 2) = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    linear_combination hza
  have hc2 : c' ^ 2 * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) = (g 0 - a 0) ^ 2 + (g 1 - a 1) ^ 2 := by
    linear_combination hta
  have hcc : c * c' = 1 := by
    have h0 : ((c * c') ^ 2 - 1) * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) = 0 := by
      linear_combination c ^ 2 * hc2 + hc1
    have h0' := (mul_eq_zero.1 h0).resolve_right hU.ne'
    have hp : 0 < c * c' + 1 := by positivity
    have h2 : (c * c' - 1) * (c * c' + 1) = 0 := by linear_combination h0'
    linarith [(mul_eq_zero.1 h2).resolve_right hp.ne']
  -- the far corners `e` and `h`
  have hez := Hb.dsq_eq (show dist e z = dist a b from (h1.trans h2).symm)
  have hht := Hb.dsq_eq (show dist h t = dist a g from (k1.trans k2).symm)
  rw [zc0, zc1] at hez
  rw [tc0, tc1] at hht
  have hE : (e 0 - b 0 + c * (g 0 - a 0)) ^ 2 + (e 1 - b 1 + c * (g 1 - a 1)) ^ 2 = 0 := by
    linear_combination hez + 2 * hB' - 2 * c * hA'
  have hF : (h 0 - g 0 + c' * (b 0 - a 0)) ^ 2 + (h 1 - g 1 + c' * (b 1 - a 1)) ^ 2 = 0 := by
    linear_combination hht + 2 * hG' - 2 * c' * hA'
  have e0 : e 0 = b 0 - c * (g 0 - a 0) := by
    have := sq_nonneg (e 0 - b 0 + c * (g 0 - a 0)); have := sq_nonneg (e 1 - b 1 + c * (g 1 - a 1))
    have h0 : (e 0 - b 0 + c * (g 0 - a 0)) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0]
  have e1 : e 1 = b 1 - c * (g 1 - a 1) := by
    have := sq_nonneg (e 0 - b 0 + c * (g 0 - a 0)); have := sq_nonneg (e 1 - b 1 + c * (g 1 - a 1))
    have h0 : (e 1 - b 1 + c * (g 1 - a 1)) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0]
  have f0 : h 0 = g 0 - c' * (b 0 - a 0) := by
    have := sq_nonneg (h 0 - g 0 + c' * (b 0 - a 0)); have := sq_nonneg (h 1 - g 1 + c' * (b 1 - a 1))
    have h0 : (h 0 - g 0 + c' * (b 0 - a 0)) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0]
  have f1 : h 1 = g 1 - c' * (b 1 - a 1) := by
    have := sq_nonneg (h 0 - g 0 + c' * (b 0 - a 0)); have := sq_nonneg (h 1 - g 1 + c' * (b 1 - a 1))
    have h0 : (h 1 - g 1 + c' * (b 1 - a 1)) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0]
  have hc'c : c' = c⁻¹ := by field_simp; linear_combination hcc
  subst hc'c
  have hS : c + 1 + c⁻¹ ≠ 0 := by positivity
  have key : c⁻¹ * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) = c * ((g 0 - a 0) ^ 2 + (g 1 - a 1) ^ 2) := by
    rw [← hc1]; field_simp
  refine ⟨a + (1 / (c + 1 + c⁻¹)) • (c⁻¹ • (b - a) + c • (g - a)), ?_, ?_, ?_⟩
  · refine mem_line_iff.2 ⟨(c + 1) / (c + 1 + c⁻¹), ?_⟩
    apply ext2 <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    · rw [e0]; field_simp; ring
    · rw [e1]; field_simp; ring
  · refine mem_line_iff.2 ⟨(1 + c⁻¹) / (c + 1 + c⁻¹), ?_⟩
    apply ext2 <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    · rw [f0]; field_simp; ring
    · rw [f1]; field_simp; ring
  · rw [vsub_eq_sub, vsub_eq_sub, inner2]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (1 / (c + 1 + c⁻¹)) * ((c⁻¹ - c) * hA' - key)

/-- **hero-commentary-on-euclid-n-i-48** (Curtze p. 86.21–87.25).

"I shall show that in every triangle in which the two squares made on two sides joined together are equal to the
square on the third side, the angle subtended by that side is right." (Hero: the line drawn from `b` at right angles
to `bg` whose square with the square on `bg` equals the square on `ag` is no other than `ab`.)

Triangle `abg`; squares `aDEg` on `ag`, `aFGb` on `ab`, `bHKg` on `bg` (each equilateral and right-angled); if the
area of the square on `ag` equals the sum of the areas of the squares on `ab` and `bg`, the angle `abg` is right. -/
def c47 : Prop :=
  ∀ a b g D E F G H K : Pt, AffineIndependent ℝ ![a, b, g] →
    (dist a D = dist D E ∧ dist D E = dist E g ∧ dist E g = dist g a ∧
      ∠ g a D = π / 2 ∧ ∠ a D E = π / 2 ∧ ∠ D E g = π / 2 ∧ ∠ E g a = π / 2) →
    (dist a F = dist F G ∧ dist F G = dist G b ∧ dist G b = dist b a ∧
      ∠ b a F = π / 2 ∧ ∠ a F G = π / 2 ∧ ∠ F G b = π / 2 ∧ ∠ G b a = π / 2) →
    (dist b H = dist H K ∧ dist H K = dist K g ∧ dist K g = dist g b ∧
      ∠ g b H = π / 2 ∧ ∠ b H K = π / 2 ∧ ∠ H K g = π / 2 ∧ ∠ K g b = π / 2) →
    area (convexHull ℝ {a, D, E, g}) =
      area (convexHull ℝ {a, F, G, b}) + area (convexHull ℝ {b, H, K, g}) →
    ∠ a b g = π / 2

theorem c47_true : c47 := by
  intro a b g D E F G H K hT h1 h2 h3 harea
  have hT' : AffineIndependent ℝ ![b, a, g] := by
    rw [affInd_iff] at hT ⊢; intro h0; apply hT; simp only [det2, PiLp.sub_apply] at h0 ⊢
    linear_combination -h0
  exact BookI.Prop48_true b a g D E F G H K hT' h1 h2 h3 harea

/-- **hero-commentary-on-euclid-n-ii-2** (Curtze p. 90.13–91.6).

"I shall show that the square of `ab` is equal to the area contained by the two lines `ab`, `bg` with the area
contained by the two lines `ab`, `ag`" (`ab` divided at `g` in any way).

`ab` cut at `g`: `ab² = ab·bg + ab·ag`. -/
def c48 : Prop :=
  ∀ a b g : Pt, Sbtw ℝ a g b → dist a b ^ 2 = dist a b * dist b g + dist a b * dist a g

theorem c48_true : c48 := by
  intro a b g h
  have := BookII.Prop02_true a b g h
  rw [dist_comm b g]; linarith

/-- **hero-commentary-on-euclid-n-ii-3** (Curtze p. 91.19–92.7).

"The area contained by the undivided line and the line `ab` is equal to the areas contained by the undivided line
and the segments `ag`, `gb` of the divided line; but the undivided line is equal to the line `bg`" (Elements II.3:
the rectangle contained by the whole and one segment equals the rectangle contained by the segments with the
square on that segment).

`ab` cut at `g`: `ab·gb = ag·gb + gb²`. -/
def c49 : Prop :=
  ∀ a b g : Pt, Sbtw ℝ a g b → dist a b * dist g b = dist a g * dist g b + dist g b ^ 2

theorem c49_true : c49 := fun a b g h => BookII.Prop03_true a b g h

/-- **hero-commentary-on-euclid-n-ii-4** (Curtze p. 92.21–94.11).

"It is asked whether the square made from the line `ab` is resolved into the two squares made from `ag` and `gb`
together with twice the area contained by the two lines `ag`, `gb`" (Elements II.4, `ab` cut at `g`).

`ab` cut at `g`: `ab² = ag² + gb² + 2·ag·gb`. -/
def c50 : Prop :=
  ∀ a b g : Pt, Sbtw ℝ a g b → dist a b ^ 2 = dist a g ^ 2 + dist g b ^ 2 + 2 * (dist a g * dist g b)

theorem c50_true : c50 := fun a b g h => BookII.Prop04_true a b g h

end OldestOpen.Listed.r4u05
