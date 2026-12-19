import Mathlib
import OldestOpen.Euclid.BookI

/-!
Unit r3u29, half a.

Conventions.
* Sphere (Theodosius, Spherics III). Every ratio and arc in III.9-13 is unchanged by moving, turning or
  scaling the sphere, so a point of the sphere is represented by its unit direction from the centre
  (a unit vector of `ℝ³`); the diameter of the sphere is then `2`.
* A great circle is the set of unit vectors orthogonal to a unit normal `n`. The parallels are the circles
  `{x | ‖x‖ = 1, ⟪x, u⟫ = h}` for the axis `u` through the pole; the greatest parallel is `h = 0`. Such a
  parallel has centre `h • u` and radius `√(1 - h²)`, so its diameter is `2 √(1 - h²)`.
* A great circle "touches" a parallel when they meet in exactly one point (`Ha.touches`).
* An arc of a great circle is measured by its central angle `InnerProductGeometry.angle x y` (all arcs used are
  at most a semicircle). The arc of the greatest parallel between the great circles through the pole and
  `x`, `y` is the angle between the projections of `x` and `y` on the equatorial plane (`Ha.eqArc`).
* `Ha.pt u w v φ μ` is the point of latitude `φ` and longitude `μ` in an orthonormal frame `(u, w, v)` with
  pole `u`; the frame is arbitrary, so nothing is placed on fixed axes. `Ha.tcirc u w v κ μ ψ` runs (in `ψ`)
  over the great circle that crosses the greatest parallel ascending at longitude `μ` and touches the parallel
  of latitude `κ` at longitude `μ + π/2`; for `0 < ψ < π/2` it lies on the quarter between the greatest
  parallel and the touching point. Great circles touching the same parallel are turned into each other by
  turning about the axis, which carries a point at parameter `ψ` of one to the point at parameter `ψ` of the
  other; that is how "similar arcs between them" is read.
* Plane figures: `Pt`, `area`, `∠` from `OldestOpen.Euclid`. A square `PQRS` (vertices in order) has four
  equal sides and four right angles (`Ha.IsSq`).
-/

namespace OldestOpen.Listed.r3u29

open EuclideanGeometry OldestOpen.Euclid

namespace Ha

/-- Three-dimensional space for the sphere. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Arc of the greatest parallel (axis `u`) cut off between the great circles through the pole and `x`, `y`. -/
noncomputable def eqArc (u x y : E3) : ℝ :=
  InnerProductGeometry.angle (x - inner ℝ x u • u) (y - inner ℝ y u • u)

/-- The great circle with unit normal `l` touches the parallel at height `h` (axis `u`). -/
def touches (l u : E3) (h : ℝ) : Prop :=
  ∃! x : E3, ‖x‖ = 1 ∧ inner ℝ x l = 0 ∧ inner ℝ x u = h

/-- Point of the great circle spanned by the orthonormal pair `g`, `s` at angle `θ` from `g`. -/
noncomputable def P (g s : E3) (θ : ℝ) : E3 := Real.cos θ • g + Real.sin θ • s

/-- `(u, w, v)` is an orthonormal frame. -/
def Frame (u w v : E3) : Prop :=
  ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u w = 0 ∧ inner ℝ u v = 0 ∧ inner ℝ w v = 0

/-- Point of latitude `φ`, longitude `μ` in the frame `(u, w, v)` with pole `u`. -/
noncomputable def pt (u w v : E3) (φ μ : ℝ) : E3 :=
  (Real.cos φ * Real.cos μ) • w + (Real.cos φ * Real.sin μ) • v + Real.sin φ • u

/-- Point at parameter `ψ` of the great circle ascending through longitude `μ` on the greatest parallel and
touching the parallel of latitude `κ`. -/
noncomputable def tcirc (u w v : E3) (κ μ ψ : ℝ) : E3 :=
  Real.cos ψ • pt u w v 0 μ + Real.sin ψ • pt u w v κ (μ + Real.pi / 2)

/-- `PQRS` is a square (vertices in order). -/
def IsSq (P Q R S : Pt) : Prop :=
  dist P Q = dist Q R ∧ dist Q R = dist R S ∧ dist R S = dist S P ∧
    ∠ S P Q = Real.pi / 2 ∧ ∠ P Q R = Real.pi / 2 ∧ ∠ Q R S = Real.pi / 2 ∧ ∠ R S P = Real.pi / 2

lemma sq_area {P Q R S : Pt} (h : IsSq P Q R S) :
    area (convexHull ℝ {P, Q, R, S}) = dist P Q ^ 2 := by
  have := BookI.Prop47to48Aux.area_square_on (X := P) (X' := Q) (Y' := R) (Y := S) h
  rw [this]
  obtain ⟨h1, h2, h3, -⟩ := h
  rw [dist_comm P S, ← h3, ← h2, ← h1]

lemma rt_area {a b c : Pt} {s : ℝ} (hs : 0 < s) (hab : dist a b = s) (hbc : dist b c = s)
    (hr : ∠ a b c = Real.pi / 2) : area (convexHull ℝ {a, b, c}) = s ^ 2 / 2 := by
  have h1 := BookI.Prop43to46Aux.dist_sq2 a b
  have h2 := BookI.Prop43to46Aux.dist_sq2 b c
  rw [hab] at h1
  rw [hbc] at h2
  have h3 := (BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord a b c).1 hr
  have hd : (BookI.Prop43to46Aux.det2 (b - a) (c - a)) ^ 2 = (s ^ 2) ^ 2 := by
    simp only [BookI.Prop43to46Aux.det2, PiLp.sub_apply]
    linear_combination (-((b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2)) * h1 + (-s ^ 2) * h2 +
      (-((a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1))) * h3
  have habs : |BookI.Prop43to46Aux.det2 (b - a) (c - a)| = s ^ 2 := by
    have := (sq_eq_sq_iff_abs_eq_abs _ _).1 hd
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2)] at this
  have hind : AffineIndependent ℝ ![a, b, c] := by
    rw [BookI.Prop43to46Aux.affInd_iff]
    intro h0
    rw [h0, abs_zero] at habs
    have : (0 : ℝ) < s ^ 2 := by positivity
    linarith
  rw [BookI.Prop43to46Aux.area_tri hind, habs]

end Ha

open Ha

/-- theodosius-spherics-iii-9 (Sphaerica III.9). "If the pole of the parallels is on the circumference of a
great circle, and two great circles cut it at right angles, one of them one of the parallels, the other oblique
to the parallels, and equal arcs, not successive, are cut off from the oblique circle on the same side of the
greatest of the parallels, and great circles are drawn through the points so made and the pole, they will cut
off unequal arcs of the greatest of the parallels between them, the one nearer the original great circle always
greater than the one farther."
Here `g` is the pole of the original great circle `G`, `u` the pole of the parallels (on `G`), `l` the pole of
the oblique circle `L`, and `s` the point where `L` meets `G` on the side of the arcs; `P g s θ` runs over the
quarter of `L` from the greatest parallel (`θ = 0`) to `G` (`θ = π/2`). -/
def c01 : Prop :=
  ∀ u g l s : E3, ‖u‖ = 1 → ‖g‖ = 1 → ‖l‖ = 1 → ‖s‖ = 1 →
    inner ℝ u g = 0 → inner ℝ l g = 0 → inner ℝ s g = 0 → inner ℝ s l = 0 → 0 < inner ℝ s u →
    inner ℝ l u ≠ 0 → |inner ℝ l u| < 1 →
    ∀ θ₁ θ₂ δ : ℝ, 0 < δ → 0 ≤ θ₁ → θ₁ + δ < θ₂ → θ₂ + δ ≤ Real.pi / 2 →
      eqArc u (P g s θ₁) (P g s (θ₁ + δ)) < eqArc u (P g s θ₂) (P g s (θ₂ + δ))

/-- theodosius-spherics-iii-10 (Sphaerica III.10). Same set-up; "two arbitrary points are taken on the oblique
circle on the same side of the greatest of the parallels, and great circles are drawn through the points and
the pole of the parallels: then as the arc of the greatest of the parallels between the original great circle
and the next circle through the poles is to the arc of the oblique circle between the same circles, so is the
next arc of the greatest parallel, between the great circles through the pole and the points taken, to some arc
less than the arc of the oblique circle between the two points taken."
The point nearer the original great circle is `P g s θb`, the other `P g s θc`. -/
def c02 : Prop :=
  ∀ u g l s : E3, ‖u‖ = 1 → ‖g‖ = 1 → ‖l‖ = 1 → ‖s‖ = 1 →
    inner ℝ u g = 0 → inner ℝ l g = 0 → inner ℝ s g = 0 → inner ℝ s l = 0 → 0 < inner ℝ s u →
    inner ℝ l u ≠ 0 → |inner ℝ l u| < 1 →
    ∀ θb θc : ℝ, 0 < θc → θc < θb → θb < Real.pi / 2 →
      ∃ X : ℝ, 0 < X ∧ X < InnerProductGeometry.angle (P g s θb) (P g s θc) ∧
        eqArc u s (P g s θb) / InnerProductGeometry.angle s (P g s θb) =
          eqArc u (P g s θb) (P g s θc) / X

/-- theodosius-spherics-iii-11 (Sphaerica III.11). Same set-up; "and another great circle through the poles of
the parallels cuts the oblique circle between the greatest of the parallels and the circle which the oblique
circle touches: the diameter of the sphere has to the diameter of the circle which the oblique circle touches a
greater ratio than the arc of the greatest of the parallels between the original great circle and the next
circle through the poles has to the arc of the oblique circle between the same circles."
The touched parallel is at height `h > 0` (on the side of the points); the meridian meets `L` at `P g s θ`. -/
def c03 : Prop :=
  ∀ u g l s : E3, ‖u‖ = 1 → ‖g‖ = 1 → ‖l‖ = 1 → ‖s‖ = 1 →
    inner ℝ u g = 0 → inner ℝ l g = 0 → inner ℝ s g = 0 → inner ℝ s l = 0 → 0 < inner ℝ s u →
    inner ℝ l u ≠ 0 → |inner ℝ l u| < 1 →
    ∀ h : ℝ, 0 < h → touches l u h →
    ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
      eqArc u s (P g s θ) / InnerProductGeometry.angle s (P g s θ) < 2 / (2 * Real.sqrt (1 - h ^ 2))

/-- theodosius-spherics-iii-12 (Sphaerica III.12). "If in a sphere great circles touch the same one of the
parallels, cutting off similar arcs of the parallel circles between them, and another great circle, oblique to
the parallels, touches greater circles than those the first touched, and cuts the circles touching the same
circle between the greatest of the parallels and the circle the first ones touched: double the diameter of the
sphere has to the diameter of the circle which the oblique circle touches a greater ratio than the arc of the
greatest of the parallel circles between the circles touching the same circle has to the arc of the oblique
circle between the same circles."
The two touching circles are `tcirc u w v κ μ₁ ·`, `tcirc u w v κ μ₂ ·` (touching the parallel of latitude `κ`,
diameter `2 cos κ`); the oblique circle has pole `l`, touches the parallel at height `h`, and meets them at the
parameters `ψ₁`, `ψ₂` on their quarters between the greatest parallel and the touching points. -/
def c04 : Prop :=
  ∀ u w v : E3, Frame u w v → ∀ κ μ₁ μ₂ : ℝ, 0 < κ → κ < Real.pi / 2 → μ₁ < μ₂ → μ₂ - μ₁ < Real.pi →
    ∀ l : E3, ‖l‖ = 1 → inner ℝ l u ≠ 0 → |inner ℝ l u| < 1 →
    ∀ h : ℝ, 0 < h → touches l u h → Real.cos κ < Real.sqrt (1 - h ^ 2) →
    ∀ ψ₁ ψ₂ : ℝ, 0 < ψ₁ → ψ₁ < Real.pi / 2 → 0 < ψ₂ → ψ₂ < Real.pi / 2 →
      inner ℝ (tcirc u w v κ μ₁ ψ₁) l = 0 → inner ℝ (tcirc u w v κ μ₂ ψ₂) l = 0 →
      InnerProductGeometry.angle (pt u w v 0 μ₁) (pt u w v 0 μ₂) /
          InnerProductGeometry.angle (tcirc u w v κ μ₁ ψ₁) (tcirc u w v κ μ₂ ψ₂) <
        2 * 2 / (2 * Real.sqrt (1 - h ^ 2))

/-- theodosius-spherics-iii-13 (Sphaerica III.13). "If in a sphere parallel circles cut off equal arcs of some
great circle toward the greatest of the parallels, and through the points so made great circles are drawn,
either through the poles of the parallels or touching the same one of the parallels, they will cut off equal
arcs of the greatest of the parallels between them."
The great circle crosses the greatest parallel at `e = pt 0 lamE`; the parallels cut it at `A` and `D` with
`AE = ED`. Tangent case (following the proof): the circles through `E`, `A`, `D` touch the parallel of latitude
`κ`; `Z`, `H` are the points of the greatest parallel corresponding to `E` under the turnings that carry the
circle through `E` to those through `A` and `D`, and the points of the circle through `E` on the parallels of
`A` and `D` (the proof's Θ, K) are those within a quadrant of `E`. -/
def c05 : Prop :=
  ∀ u w v : E3, Frame u w v → ∀ lamE α : ℝ, 0 < α → α < Real.pi / 2 →
    ∀ c : E3, ‖c‖ = 1 → inner ℝ c (pt u w v 0 lamE) = 0 → 0 < inner ℝ c u →
    let e := pt u w v 0 lamE
    let A := Real.cos α • e + Real.sin α • c
    let D := Real.cos α • e - Real.sin α • c
    eqArc u A e = eqArc u e D ∧
    ∀ κ : ℝ, 0 < κ → κ < Real.pi / 2 → ∀ μE μA μD ψE ψA ψD : ℝ,
      tcirc u w v κ μE ψE = e → tcirc u w v κ μA ψA = A → tcirc u w v κ μD ψD = D →
      |ψA - ψE| ≤ Real.pi / 2 → |ψD - ψE| ≤ Real.pi / 2 →
      InnerProductGeometry.angle (pt u w v 0 (lamE + μA - μE)) e =
        InnerProductGeometry.angle e (pt u w v 0 (lamE + μD - μE))

/-- vitruvius I.6.7. "Then take a sixteenth part of the whole circumference ... and mark it right and left of
the south and the north point ... so the eighth part for Auster and for Septentrio is obtained. The remaining
parts, three and three on right and left, are to be divided equal to these, so that equal divisions of the eight
winds are marked on the whole circumference." (Fractions of the circumference.) -/
def c09 : Prop :=
  (1 : ℚ) / 16 + 1 / 16 = 1 / 8 ∧ (1 - 2 * (1 / 8 : ℚ)) / 2 = 3 * (1 / 8) ∧
    2 * (1 / 8 : ℚ) + 2 * (3 * (1 / 8)) = 8 * (1 / 8) ∧ 8 * (1 / 8 : ℚ) = 1

theorem c09_true : c09 := by unfold c09; norm_num

/-- vitruvius IX.pr.4. "A square of ten feet each way makes 100 feet of area; if it must be doubled, i.e. 200
feet ... how great the side must be ... no one can find this by number: for if 14 is taken, multiplied it makes
196 feet, if 15, 225 feet." The same paragraph: what "is not found by multiplications is found by drawing lines";
section 5 shows the line: the diagonal of the ten-foot square, whose square is 200. -/
def c12 : Prop :=
  (¬ ∃ n : ℕ, 0 < n ∧ n * n = 2 * (10 * 10)) ∧ 14 * 14 = 196 ∧ 15 * 15 = 225 ∧
    ∀ A B C D : Pt, IsSq A B C D → dist A B = 10 → dist A C ^ 2 = 200

theorem c12_true : c12 := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · rintro ⟨n, -, hn⟩
    have : n ≤ 15 := by nlinarith
    interval_cases n <;> omega
  · intro A B C D h hAB
    obtain ⟨h1, -, -, -, hB, -, -⟩ := h
    have hBC : dist B C = 10 := h1 ▸ hAB
    have e1 := BookI.Prop43to46Aux.dist_sq2 A B
    have e2 := BookI.Prop43to46Aux.dist_sq2 B C
    have e3 := BookI.Prop43to46Aux.dist_sq2 A C
    rw [hAB] at e1
    rw [hBC] at e2
    have hI := (BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord A B C).1 hB
    rw [e3]
    linear_combination (-1) * e1 + (-1) * e2 + (-2) * hI

/-- vitruvius IX.pr.5. "In the square ten feet each way let a diagonal be drawn from angle to angle, so that two
triangles of equal size are divided off, each of 50 feet area; on the length of the diagonal let a square be
described. So as large as the two triangles of 50 feet marked by the diagonal in the smaller square, so large and
of the same number of feet will four be produced in the greater": the square on the diagonal is 4 × 50 feet,
double the first. -/
def c13 : Prop :=
  ∀ A B C D : Pt, IsSq A B C D → dist A B = 10 →
    area (convexHull ℝ {A, B, C}) = 50 ∧ area (convexHull ℝ {C, D, A}) = 50 ∧
    ∀ X Y : Pt, IsSq A C X Y →
      area (convexHull ℝ {A, C, X, Y}) = 4 * 50 ∧
      area (convexHull ℝ {A, C, X, Y}) = 2 * area (convexHull ℝ {A, B, C, D})

theorem c13_true : c13 := by
  intro A B C D h hAB
  have hsq := sq_area h
  obtain ⟨h1, h2, h3, -, hB, -, hD⟩ := h
  have hBC : dist B C = 10 := h1 ▸ hAB
  have hCD : dist C D = 10 := h2 ▸ hBC
  have hDA : dist D A = 10 := h3 ▸ hCD
  refine ⟨?_, ?_, ?_⟩
  · rw [rt_area (by norm_num) hAB hBC hB]; norm_num
  · rw [rt_area (by norm_num) hCD hDA hD]; norm_num
  · intro X Y hXY
    rw [sq_area hXY, hsq, hAB]
    have e1 := BookI.Prop43to46Aux.dist_sq2 A B
    have e2 := BookI.Prop43to46Aux.dist_sq2 B C
    have e3 := BookI.Prop43to46Aux.dist_sq2 A C
    rw [hAB] at e1
    rw [hBC] at e2
    have hI := (BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord A B C).1 hB
    have : dist A C ^ 2 = 200 := by
      rw [e3]
      linear_combination (-1) * e1 + (-1) * e2 + (-2) * hI
    rw [this]; norm_num

/-- vitruvius IX.pr.6. "If three rules are taken, one of 3 feet, another of 4, the third of 5, and these rules,
put together, touch one another at their tips in the shape of a triangle, they will form an exact set-square
(right angle). And if on the lengths of the rules single squares with equal sides are described, that of side
3 will have 9 feet of area, that of 4, 16, that of 5, 25." -/
def c14 : Prop :=
  ∀ A B C : Pt, dist A B = 3 → dist B C = 4 → dist C A = 5 →
    ∠ A B C = Real.pi / 2 ∧
    (∀ X Y : Pt, IsSq A B X Y → area (convexHull ℝ {A, B, X, Y}) = 9) ∧
    (∀ X Y : Pt, IsSq B C X Y → area (convexHull ℝ {B, C, X, Y}) = 16) ∧
    (∀ X Y : Pt, IsSq C A X Y → area (convexHull ℝ {C, A, X, Y}) = 25)

theorem c14_true : c14 := by
  intro A B C h3 h4 h5
  refine ⟨?_, fun X Y h => ?_, fun X Y h => ?_, fun X Y h => ?_⟩
  · rw [BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord]
    have e1 := BookI.Prop43to46Aux.dist_sq2 A B
    have e2 := BookI.Prop43to46Aux.dist_sq2 B C
    have e3 := BookI.Prop43to46Aux.dist_sq2 C A
    rw [h3] at e1
    rw [h4] at e2
    rw [h5] at e3
    linear_combination (-1 / 2 : ℝ) * e1 + (-1 / 2 : ℝ) * e2 + (1 / 2 : ℝ) * e3
  · rw [sq_area h, h3]; norm_num
  · rw [sq_area h, h4]; norm_num
  · rw [sq_area h, h5]; norm_num

/-- `vedanga-jyotisa-rk-recension-v24`: For positive rationals p,q,r,x with x/q = r/p, x = r·q/p. -/
def c23 : Prop :=
  ∀ p q r x : ℚ, 0 < p → 0 < q → 0 < r → 0 < x → x / q = r / p → x = r * q / p

theorem c23_true : c23 := by
  intro p q r x hp hq _ _ h
  rw [div_eq_div_iff hq.ne' hp.ne'] at h
  rw [eq_div_iff hp.ne']
  linarith

/-- vitruvius III.1.6. "The mathematicians ... said that the number called six is perfect, because it has
divisions agreeing with their reckonings by six: the sextans one, the triens two, the semis three, the bes four,
the quintarius five, the perfect six. As it grows to the double, with an as added above six, ἔφεκτον; when eight
are made, a third being added, ἐπίτριτος; a half added, nine, ἡμιόλιος; two parts added and ten made, ἐπιδίμοιρον;
in eleven, five being added, ἐπίπεμπτον; twelve, made of two simple sixes, διπλάσιον." (The arithmetic of
the parts of six.) -/
def c10 : Prop :=
  (6 : ℚ) / 6 = 1 ∧ (6 : ℚ) / 3 = 2 ∧ (6 : ℚ) / 2 = 3 ∧ (6 : ℚ) * (2 / 3) = 4 ∧ (6 : ℚ) * (5 / 6) = 5 ∧
  (6 : ℚ) + 6 / 6 = 7 ∧ (6 : ℚ) + 6 / 3 = 8 ∧ (6 : ℚ) + 6 / 2 = 9 ∧ (6 : ℚ) + 6 * (2 / 3) = 10 ∧
  (6 : ℚ) + 6 * (5 / 6) = 11 ∧ (2 : ℚ) * 6 = 12

theorem c10_true : c10 := by unfold c10; norm_num

section Twelve

open BookI.Prop43to46Aux

/-- The point of the circle about `c` through `c + (v0, v1)` turned by `θ`. -/
private noncomputable def rotP (c : Pt) (v0 v1 θ : ℝ) : Pt :=
  !₂[c 0 + (Real.cos θ * v0 - Real.sin θ * v1), c 1 + (Real.cos θ * v1 + Real.sin θ * v0)]

private lemma rotP_dist (c : Pt) (v0 v1 θ : ℝ) : dist (rotP c v0 v1 θ) c ^ 2 = v0 ^ 2 + v1 ^ 2 := by
  rw [dist_sq2]; simp [rotP]
  linear_combination (v0 ^ 2 + v1 ^ 2) * Real.sin_sq_add_cos_sq θ

private lemma rotP_dist2 (c : Pt) (v0 v1 a b : ℝ) :
    dist (rotP c v0 v1 a) (rotP c v0 v1 b) ^ 2 = 2 * (v0 ^ 2 + v1 ^ 2) * (1 - Real.cos (a - b)) := by
  rw [dist_sq2, Real.cos_sub]; simp [rotP]
  linear_combination (v0 ^ 2 + v1 ^ 2) * (Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b)

private lemma rotP_inner (c : Pt) (v0 v1 a b : ℝ) :
    inner ℝ (rotP c v0 v1 a -ᵥ c) (rotP c v0 v1 b -ᵥ c) = (v0 ^ 2 + v1 ^ 2) * Real.cos (a - b) := by
  rw [vsub_eq_sub, vsub_eq_sub, inner2, Real.cos_sub]; simp [rotP]; ring

private lemma rotP_zero (c A : Pt) : rotP c (A 0 - c 0) (A 1 - c 1) 0 = A := by
  apply ext2 <;> simp [rotP]

private lemma rotP_apex (c : Pt) (v0 v1 θ : ℝ) :
    apex c (rotP c v0 v1 θ) (Real.sqrt 3 / 2) = rotP c v0 v1 (θ + Real.pi / 3) := by
  apply ext2 <;>
    simp [apex, rotP, Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three] <;> ring

private lemma rotP_ne {c : Pt} {v0 v1 : ℝ} (hv : 0 < v0 ^ 2 + v1 ^ 2) (θ : ℝ) : c ≠ rotP c v0 v1 θ := by
  intro h
  have := rotP_dist c v0 v1 θ
  rw [← h, dist_self] at this
  linarith [this]

private lemma rotP_one {S : Set Pt} {c : Pt} {v0 v1 : ℝ} (hv : 0 < v0 ^ 2 + v1 ^ 2)
    (hc : Constructible S c) (h0 : Constructible S (rotP c v0 v1 0)) :
    Constructible S (rotP c v0 v1 (Real.pi / 6)) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 := C_apex hc h0 (rotP_ne hv 0) sqrt3_sq
  rw [rotP_apex] at h2
  have hM := C_mid h0 h2
  set M : Pt := (1 / 2 : ℝ) • (rotP c v0 v1 0 + rotP c v0 v1 (0 + Real.pi / 3)) with hMdef
  have hcM : c ≠ M := by
    intro h
    have key : (M 0 - c 0) ^ 2 + (M 1 - c 1) ^ 2 = 3 / 4 * (v0 ^ 2 + v1 ^ 2) := by
      simp [M, rotP, Real.cos_pi_div_three, Real.sin_pi_div_three]
      linear_combination (v0 ^ 2 + v1 ^ 2) / 16 * hs
    rw [← h] at key
    simp at key
    linarith
  refine Constructible.lineCircle hc hM hc h0 hcM ((mem_line_det hcM).2 ?_) ?_
  · simp [det2, M, rotP, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_six,
      Real.sin_pi_div_six]
    linear_combination (-(v0 ^ 2 + v1 ^ 2) / 8) * hs
  · apply dist_eq_of_sq; rw [rotP_dist, rotP_dist]

private lemma rotP_constr {S : Set Pt} {c : Pt} {v0 v1 : ℝ} (hv : 0 < v0 ^ 2 + v1 ^ 2)
    (hc : Constructible S c) (h0 : Constructible S (rotP c v0 v1 0)) :
    ∀ k : ℕ, Constructible S (rotP c v0 v1 (k * Real.pi / 6)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simpa using h0
    | 1 => simpa using rotP_one hv hc h0
    | k + 2 =>
      have h := C_apex hc (ih k (by omega)) (rotP_ne hv _) sqrt3_sq
      rw [rotP_apex] at h
      convert h using 2
      push_cast; ring

/-- vitruvius V.6.1. "The shape of the theatre itself is to be made thus: with the centre placed in the middle,
let the line of the circumference be drawn round, as great as the perimeter of the bottom is to be, and in it let
four triangles with equal sides be inscribed, touching the extreme line of the circle at equal intervals, by which
the astrologers also reckon, in the twelve celestial signs, the harmony of the stars." Stated as a construction:
for any circle (centre `c`, through `A`) there are twelve points of it, constructible from `c` and `A`, at
twelve equal intervals, making four equilateral triangles inscribed in it. -/
def c11 : Prop :=
  ∀ c A : Pt, c ≠ A → ∃ Q : Fin 12 → Pt, Q 0 = A ∧ (∀ i, Constructible {c, A} (Q i)) ∧
    (∀ i, dist (Q i) c = dist A c) ∧ Function.Injective Q ∧
    (∀ i : Fin 12, ∠ (Q i) c (Q (i + 1)) = Real.pi / 6) ∧
    (∀ j : Fin 12, j.val < 4 →
      dist (Q j) (Q (j + 4)) = dist (Q (j + 4)) (Q (j + 8)) ∧
      dist (Q (j + 4)) (Q (j + 8)) = dist (Q (j + 8)) (Q j))

theorem c11_true : c11 := by
  intro c A hcA
  have hr : dist A c ^ 2 = (A 0 - c 0) ^ 2 + (A 1 - c 1) ^ 2 := dist_sq2 A c
  have hdpos : 0 < dist A c := dist_pos.2 (Ne.symm hcA)
  have hv : 0 < (A 0 - c 0) ^ 2 + (A 1 - c 1) ^ 2 := by rw [← hr]; positivity
  have hd : ∀ θ, dist (rotP c (A 0 - c 0) (A 1 - c 1) θ) c = dist A c := by
    intro θ; apply dist_eq_of_sq; rw [rotP_dist, hr]
  refine ⟨fun i => rotP c (A 0 - c 0) (A 1 - c 1) ((i.val : ℝ) * Real.pi / 6), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rotP_zero]
  · intro i
    have h0 : Constructible ({c, A} : Set Pt) (rotP c (A 0 - c 0) (A 1 - c 1) 0) := by
      rw [rotP_zero]; exact .base (by simp)
    exact rotP_constr hv (.base (by simp)) h0 i.val
  · intro i; exact hd _
  · intro i j h
    have e := rotP_dist2 c (A 0 - c 0) (A 1 - c 1) ((i.val : ℝ) * Real.pi / 6) ((j.val : ℝ) * Real.pi / 6)
    simp only at h
    rw [h, dist_self] at e
    have hcos : Real.cos ((i.val : ℝ) * Real.pi / 6 - (j.val : ℝ) * Real.pi / 6) = 1 := by
      nlinarith
    obtain ⟨n, hn⟩ := Real.cos_eq_one_iff _ |>.1 hcos
    have h2 : ((12 * n : ℤ) : ℝ) = (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) := by
      push_cast
      apply mul_right_cancel₀ Real.pi_ne_zero
      linear_combination 6 * hn
    have h3 : 12 * n = (i.val : ℤ) - (j.val : ℤ) := by exact_mod_cast h2
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (by omega)
  · intro i
    have key : Real.cos ((i.val : ℝ) * Real.pi / 6 - (((i + 1 : Fin 12)).val : ℝ) * Real.pi / 6) =
        Real.cos (Real.pi / 6) := by
      have hval : ((i + 1 : Fin 12) : ℕ) = (i.val + 1) % 12 := by rw [Fin.val_add]; rfl
      rcases (show i.val + 1 < 12 ∨ i.val = 11 by omega) with h | h
      · rw [hval, Nat.mod_eq_of_lt h]; push_cast
        rw [show (i.val : ℝ) * Real.pi / 6 - ((i.val : ℝ) + 1) * Real.pi / 6 = -(Real.pi / 6) by ring,
          Real.cos_neg]
      · have h11 : ((11 + 1) % 12 : ℕ) = 0 := rfl
        rw [hval, h, h11]; push_cast
        rw [show (11 : ℝ) * Real.pi / 6 - 0 * Real.pi / 6 = -(Real.pi / 6) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_neg]
    show InnerProductGeometry.angle _ _ = _
    rw [InnerProductGeometry.angle, rotP_inner, ← dist_eq_norm_vsub Pt, ← dist_eq_norm_vsub Pt, hd, hd, ← hr,
      key]
    have hne : dist A c ≠ 0 := hdpos.ne'
    rw [show dist A c ^ 2 * Real.cos (Real.pi / 6) / (dist A c * dist A c) = Real.cos (Real.pi / 6) by
      field_simp]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  · intro j hj
    have h4 : ((j + 4 : Fin 12) : ℕ) = j.val + 4 := by
      rw [Fin.val_add]; exact Nat.mod_eq_of_lt (by show j.val + 4 < 12; omega)
    have h8 : ((j + 8 : Fin 12) : ℕ) = j.val + 8 := by
      rw [Fin.val_add]; exact Nat.mod_eq_of_lt (by show j.val + 8 < 12; omega)
    simp only [h4, h8]
    push_cast
    constructor
    · apply dist_eq_of_sq
      rw [rotP_dist2, rotP_dist2,
        show (j.val : ℝ) * Real.pi / 6 - ((j.val : ℝ) + 4) * Real.pi / 6 =
          ((j.val : ℝ) + 4) * Real.pi / 6 - ((j.val : ℝ) + 8) * Real.pi / 6 by ring]
    · apply dist_eq_of_sq
      rw [rotP_dist2, rotP_dist2,
        show ((j.val : ℝ) + 8) * Real.pi / 6 - (j.val : ℝ) * Real.pi / 6 =
          ((j.val : ℝ) + 4) * Real.pi / 6 - ((j.val : ℝ) + 8) * Real.pi / 6 + 2 * Real.pi by ring,
        Real.cos_add_two_pi]

end Twelve

/-- vitruvius IX.7.4-5. "Then a fifteenth part of the whole circumference is to be taken, and the centre of the
compasses placed on the circumference where the equinoctial ray cuts it, at F, and marked right and left at G, H
... opposite G will be I and M, opposite H, K and L ... Then diameters are to be drawn from G to L and from H to M
... and they are to be bisected, at O and P, and through these marks and the centre A lines are to be drawn to the
circumference, at Q and R. This will be the line at right angles to the equinoctial ray; it is called the axis."
Stated: with `G`, `H` a fifteenth of the circle on either side of `F`, `M`, `L` opposite `G`, `H` through `A`,
the midpoints `O`, `P` of `GL`, `HM` lie on one line through `A`, at right angles to `AF`. -/
def c17 : Prop :=
  ∀ A F G H : Pt, A ≠ F → dist G A = dist F A → dist H A = dist F A → G ≠ H →
    ∠ G A F = 2 * Real.pi / 15 → ∠ H A F = 2 * Real.pi / 15 →
    let M : Pt := A + (A - G)
    let L : Pt := A + (A - H)
    let O : Pt := midpoint ℝ G L
    let P : Pt := midpoint ℝ H M
    O ≠ A ∧ P ∈ line[ℝ, A, O] ∧ inner ℝ (O - A) (F - A) = 0

theorem c17_true : c17 := by
  intro A F G H hAF hG hH hGH aG aH
  dsimp only
  have key : inner ℝ (G - A) (F - A) = inner ℝ (H - A) (F - A) := by
    have e1 := InnerProductGeometry.cos_angle (G - A) (F - A)
    have e2 := InnerProductGeometry.cos_angle (H - A) (F - A)
    have nG : ‖G - A‖ = ‖F - A‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hG]
    have nH : ‖H - A‖ = ‖F - A‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hH]
    have hF : ‖F - A‖ ≠ 0 := by rw [← dist_eq_norm]; exact dist_ne_zero.2 hAF.symm
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at aG aH
    rw [aG, nG] at e1
    rw [aH, nH] at e2
    have := e1.symm.trans e2
    rwa [div_left_inj' (mul_ne_zero hF hF)] at this
  have hO : midpoint ℝ G (A + (A - H)) - A = (1 / 2 : ℝ) • ((G - A) - (H - A)) := by
    rw [midpoint_eq_smul_add]; ext i; simp; ring
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [h, sub_self] at hO
    rcases smul_eq_zero.1 hO.symm with h1 | h1
    · norm_num at h1
    · exact hGH (sub_left_injective (sub_eq_zero.1 h1))
  · have : midpoint ℝ H (A + (A - G)) = AffineMap.lineMap A (midpoint ℝ G (A + (A - H))) (-1 : ℝ) := by
      rw [AffineMap.lineMap_apply, midpoint_eq_smul_add, midpoint_eq_smul_add]
      ext i; simp; ring
    rw [this]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [hO, real_inner_smul_left, inner_sub_left, key, sub_self, mul_zero]

/-- `vedanga-jyotisa-rk-recension-v4`: For year y (1..5) and p<24 parvas gone, (y-1)·12·2+p plus 2 per 60 equals the parva count of the yuga model with an intercalary month after the 30th ordinary month. -/
def c19 : Prop :=
  ∀ y p : ℕ, 1 ≤ y → y ≤ 5 → p < 24 →
    (let m := (y - 1) * 12 * 2 + p; m + 2 * (m / 60)) =
      2 * (((y - 1) * 24 + p) / 2 + if 30 ≤ ((y - 1) * 24 + p) / 2 then 1 else 0) + ((y - 1) * 24 + p) % 2

theorem c19_true : c19 := by
  intro y p h1 h2 h3
  dsimp only
  split_ifs <;> omega

/-- `vedanga-jyotisa-rk-recension-v10`: Mod 124: 8 per 12 parvas plus 11 per remaining parva is the Sun's naksatra-parts 135n, and adding 62 at a full moon (n odd) gives the Moon's 1809n. -/
def c20 : Prop :=
  ∀ n : ℕ, (8 * (n / 12) + 11 * (n % 12)) ≡ 135 * n [MOD 124] ∧
    (8 * (n / 12) + 11 * (n % 12) + (if n % 2 = 1 then 62 else 0)) ≡ 1809 * n [MOD 124]

theorem c20_true : c20 := by
  intro n
  unfold Nat.ModEq
  constructor
  · omega
  · split_ifs <;> omega

/-- `vedanga-jyotisa-rk-recension-v11`: Mod 603: 19·(p/8) - 73·(p mod 8) ≡ 610·N kalas, where at parva n the Moon has done N=1809n/124 naksatras and p=1809n mod 124 parts: the time of day the current naksatra began. -/
def c21 : Prop :=
  ∀ n : ℕ, (19 * (((1809 * n) % 124) / 8 : ℕ) - 73 * (((1809 * n) % 124) % 8 : ℕ) : ℤ)
    ≡ 610 * ((1809 * n / 124 : ℕ) : ℤ) [ZMOD 603]

theorem c21_true : c21 := by
  intro n
  unfold Int.ModEq
  omega

/-- `vedanga-jyotisa-rk-recension-v20`: Mod 124: the parva's diurnal parts (1830n mod 124) less 2t equal the time of day 1830n+122t at the end of the t-th tithi. -/
def c22 : Prop :=
  ∀ n t : ℕ, (((1830 * n) % 124 : ℕ) : ℤ) - 2 * t ≡ 1830 * n + 122 * t [ZMOD 124]

theorem c22_true : c22 := by
  intro n t
  unfold Int.ModEq
  omega

/-- `vedanga-jyotisa-rk-recension-v31`: For k≥1, the k-th equinox (2k-1)·1860/20 tithis is 15·6(2k-1) plus 6(2k-1)/2 tithis: 6(2k-1) parvas and half that in tithis. -/
def c24 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (2 * k - 1) * 1860 / 20 = 15 * (6 * (2 * k - 1)) + 6 * (2 * k - 1) / 2

theorem c24_true : c24 := by
  intro k hk
  omega

end OldestOpen.Listed.r3u29
