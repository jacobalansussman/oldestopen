import OldestOpen.Euclid.BookI

/-!
# Euclid, *Elements* Book I: second formalizations and equivalence proofs

docs/RULES.md §6, check 1. Every entry statement `OldestOpen.Euclid.BookI.<Name>` of `OldestOpen.Euclid.BookI` has an
independent second formalization `OldestOpen.Euclid.BookI.Alt.<Name>` here, written from Heiberg's Greek (with
Heath's English as a translation aid) without the first. Each pair is proved equivalent,

  `OldestOpen.Euclid.BookI.<Name>_equiv : OldestOpen.Euclid.BookI.<Name> ↔ OldestOpen.Euclid.BookI.Alt.<Name>`,

by transforming one statement into the other, or by showing that their parts agree for every input. No proof uses
the truth of either statement. (`OldestOpen.Euclid.BookI.Prop05_def20`, the second reading of the contested I.5, and
the magnitude definitions `SumOfLines`, `sumLength`, `SumOfAngles`, `sumAngle`, `RectilinealFigure` are not entry
statements, so they have no second formalization.)
-/

namespace OldestOpen.Euclid.BookI.Alt

/-!
## Definition 17

Written from Heiberg's Greek (with Heath's English as a translation aid) only.
-/

section

open EuclideanGeometry

/-- I, Definition 17. "διάμετρος δὲ τοῦ κύκλου ἐστὶν εὐθεῖά τις διὰ τοῦ κέντρου ἠγμένη καὶ περατουμένη ἐφʼ ἑκάτερα
τὰ μέρη ὑπὸ τῆς τοῦ κύκλου περιφερείας, ἥτις καὶ δίχα τέμνει τὸν κύκλον." (A diameter of the circle is any straight
line drawn through the centre and terminated in both directions by the circumference of the circle, and such a
straight line also bisects the circle.)

The definition itself asserts nothing; the claim is the relative clause "ἥτις καὶ δίχα τέμνει τὸν κύκλον": every
diameter cuts the circle in two equal parts.

- The circle (κύκλος, Def. 15) is the plane figure, the closed disc with centre `c` and radius `r > 0`; its
  circumference (περιφέρεια) is the set of points at distance `r` from `c`.
- The diameter is the straight line (segment) `pq` with both ends `p`, `q` on the circumference, drawn through the
  centre: `c` lies strictly between `p` and `q`.
- "Bisects the circle": the two parts of the disc on either side of the line `pq` have equal area. A side of the
  line is named by any point `x` off it; the parts are the points of the disc on the same side as `x` and those on
  the opposite side.
-/
def Def17 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r →
    ∀ p q : Pt, dist p c = r → dist q c = r → Sbtw ℝ p c q →
      ∀ x : Pt, x ∉ line[ℝ, p, q] →
        area {y | y ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SSameSide y x} =
          area {y | y ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SOppSide y x}

end

/-!
## Postulates 1–5

Written from Heiberg's Greek (Heath's English as a translation aid), following the shared conventions:
the plane `Pt`, straightedge-and-compass `Constructible`, angles `∠` in radians.

* Postulates 1–3 are constructions: from the given points, the drawn line (segment, circle) is fixed by
  points that are constructible from the given ones.
* Postulate 4 uses the meaning of "right angle" that the same text gives in Definition I.10 (a straight line
  standing on a straight line makes the adjacent angles equal), so the postulate says that any two such angles
  have the same measure. With "right angle := π / 2" it would be literally `x = π/2 → y = π/2 → x = y`.
* Postulate 5 is the parallel postulate, with the transversal `bc`, the two lines `ba` and `cd`, and `a`, `d`
  on the same side of `bc`.
-/

section

open EuclideanGeometry Real

/-- Postulate 1: "Let it be postulated to draw a straight line from any point to any point."
For any two distinct points `a`, `b` there is a straight line, given by two distinct constructible points `p`, `q`,
that passes through `a` and `b` (so it contains the segment from `a` to `b`). -/
def Post1 : Prop :=
  ∀ a b : Pt, a ≠ b →
    ∃ p q : Pt, Constructible {a, b} p ∧ Constructible {a, b} q ∧ p ≠ q ∧
      a ∈ line[ℝ, p, q] ∧ b ∈ line[ℝ, p, q]

/-- Postulate 2: "And to produce a finite straight line continuously in a straight line."
A finite straight line `ab` (`a ≠ b`) can be extended beyond its end `b` along the same straight line: there is a
constructible point `c` with `b` strictly between `a` and `c`. (Swapping `a` and `b` gives the other end.) -/
def Post2 : Prop :=
  ∀ a b : Pt, a ≠ b →
    ∃ c : Pt, Constructible {a, b} c ∧ Sbtw ℝ a b c

/-- Postulate 3: "And to describe a circle with any centre and distance."
For any centre `o` and any distance, given (as in Euclid's use, e.g. I.1 "with centre A and distance AB") by a
point `a ≠ o`, the circle can be drawn: it is given by a constructible centre `c` and a constructible point `p` on
it, and it is the circle with centre `o` and radius `oa`. -/
def Post3 : Prop :=
  ∀ o a : Pt, o ≠ a →
    ∃ c p : Pt, Constructible {o, a} c ∧ Constructible {o, a} p ∧
      c = o ∧ dist p c = dist a o

/-- Postulate 4: "And that all right angles are equal to one another."
A right angle is as in Definition I.10: the straight line `bc` set up on the straight line `ad` (`b` strictly
between `a` and `d`, `c ≠ b`) making the adjacent angles `∠ a b c` and `∠ c b d` equal. Any two right angles are
equal. -/
def Post4 : Prop :=
  ∀ a b c d a' b' c' d' : Pt,
    Sbtw ℝ a b d → c ≠ b → ∠ a b c = ∠ c b d →
    Sbtw ℝ a' b' d' → c' ≠ b' → ∠ a' b' c' = ∠ c' b' d' →
    ∠ a b c = ∠ a' b' c'

/-- Postulate 5 (the parallel postulate): "And that, if a straight line falling on two straight lines makes the
interior angles on the same side less than two right angles, the two straight lines, produced indefinitely, meet
on that side on which are the angles less than the two right angles."
The straight line `bc` (`b ≠ c`) falls on the straight lines `ba` and `cd`, with `a` and `d` strictly on the same
side of `bc`; the interior angles on that side are `∠ a b c` and `∠ b c d`. If their sum is less than `π`, the lines
`ba` and `cd` meet at a point `e` on the same side of `bc` as `a` (and `d`). -/
def Post5 : Prop :=
  ∀ a b c d : Pt, b ≠ c → (line[ℝ, b, c]).SSameSide a d →
    ∠ a b c + ∠ b c d < π →
    ∃ e : Pt, e ∈ line[ℝ, b, a] ∧ e ∈ line[ℝ, c, d] ∧ (line[ℝ, b, c]).SSameSide e a

end

/-!
## Common Notions 1–9

The common notions speak of magnitudes in general. Book I compares these kinds of magnitude, and each statement
below is the conjunction of one clause per kind, always comparing magnitudes of the same kind:

* **length**: a straight line (segment) `ab` with `a ≠ b`; its magnitude is `dist a b`;
* **lengths together**: several straight lines taken together (I.20, "two sides taken together in any manner"),
  a nonempty multiset `X` of straight lines (`LinesTogether X`); its magnitude is `lengthTogether X`, the sum of
  the lengths;
* **angle**: a rectilinear angle `abc` whose sides do not lie in a straight line (Def. 8),
  `AffineIndependent ℝ ![a, b, c]`; its magnitude is `∠ a b c`;
* **angles together**: several angles taken together (I.13, I.14, "two right angles"), a nonempty multiset `X` of
  rectilinear angles (`AnglesTogether X`); its magnitude is `angleTogether X`, the sum of the measures;
* **area**: a rectilinear figure `X` (`CommonNotionFigure X`: a nonempty finite union of nondegenerate closed
  triangles); its magnitude is `area X`.

"Equal" means equal magnitude (for figures, equal area). A whole made of two parts (C.N. 2, 3, 4):

* lengths: `ac` is made of `ab` and `bc` when `Sbtw ℝ a b c`;
* lengths or angles together: `X + Y` (multiset sum) is made of `X` and `Y`;
* angles: the angle `abd` is made of the angles `abc` and `cbd` when `c` lies strictly between `a` and `d`. Every
  straight line drawn from `b` inside the angle meets the segment `ad`, and an angle depends only on its sides, so
  this covers every division of an angle into two;
* figures: `A ∪ B` is made of `A` and `B` when they do not overlap (`Disjoint (interior A) (interior B)`).

A part (C.N. 8) is a proper sub-segment, `X` within `X + Y` (`Y` nonempty), a proper sub-angle (sides through two
points of the segment `ad`, as above), or a proper sub-figure. Coinciding (C.N. 7) is coincidence after
superposition: an isometry of the plane carries the one exactly onto the other (for angles: vertex onto vertex, each
side along a side). "Double" and "half" (C.N. 5, 6) compare magnitudes: `m X = 2 * m Z`, `m X = m Z / 2`. A space
(C.N. 9) is a nonempty bounded open region of the plane; it is enclosed by two straight lines when its boundary lies
on them (lines taken in full, which covers finite straight lines too).

The clauses for lengths together and angles together, and their definitions, were added at the fix step after the
adversarial review (they were missing from both formalizations); the rest is the blind second formalization.
-/

section

open EuclideanGeometry

/-- A rectilinear figure: a nonempty finite union of nondegenerate closed triangles. -/
def CommonNotionFigure (X : Set Pt) : Prop :=
  ∃ T : Finset (Fin 3 → Pt), T.Nonempty ∧ (∀ t ∈ T, AffineIndependent ℝ t) ∧
    X = ⋃ t ∈ T, convexHull ℝ (Set.range t)

/-- Several straight lines taken together: a nonempty multiset of straight lines `s` (from `s.1` to `s.2 ≠ s.1`). -/
def LinesTogether (X : Multiset (Pt × Pt)) : Prop := X ≠ 0 ∧ ∀ s ∈ X, s.1 ≠ s.2

/-- The magnitude of straight lines taken together: the sum of the lengths. -/
noncomputable def lengthTogether (X : Multiset (Pt × Pt)) : ℝ := (X.map fun s => dist s.1 s.2).sum

/-- Several angles taken together: a nonempty multiset of rectilinear angles `t` (vertex `t.2.1`, sides through
`t.1` and `t.2.2`, not in a straight line). -/
def AnglesTogether (X : Multiset (Pt × Pt × Pt)) : Prop :=
  X ≠ 0 ∧ ∀ t ∈ X, AffineIndependent ℝ ![t.1, t.2.1, t.2.2]

/-- The magnitude of angles taken together: the sum of the measures. -/
noncomputable def angleTogether (X : Multiset (Pt × Pt × Pt)) : ℝ := (X.map fun t => ∠ t.1 t.2.1 t.2.2).sum

/-- C.N. 1. τὰ τῷ αὐτῷ ἴσα καὶ ἀλλήλοις ἐστὶν ἴσα. Things which are equal to the same thing are also equal to one
another. -/
def CommonNotion1 : Prop :=
  (∀ a b c d e f : Pt, a ≠ b → c ≠ d → e ≠ f →
      dist a b = dist e f → dist c d = dist e f → dist a b = dist c d) ∧
  (∀ X Y Z : Multiset (Pt × Pt), LinesTogether X → LinesTogether Y → LinesTogether Z →
      lengthTogether X = lengthTogether Z → lengthTogether Y = lengthTogether Z →
      lengthTogether X = lengthTogether Y) ∧
  (∀ a b c d e f g h i : Pt, AffineIndependent ℝ ![a, b, c] → AffineIndependent ℝ ![d, e, f] →
      AffineIndependent ℝ ![g, h, i] →
      ∠ a b c = ∠ g h i → ∠ d e f = ∠ g h i → ∠ a b c = ∠ d e f) ∧
  (∀ X Y Z : Multiset (Pt × Pt × Pt), AnglesTogether X → AnglesTogether Y → AnglesTogether Z →
      angleTogether X = angleTogether Z → angleTogether Y = angleTogether Z →
      angleTogether X = angleTogether Y) ∧
  (∀ X Y Z : Set Pt, CommonNotionFigure X → CommonNotionFigure Y → CommonNotionFigure Z →
      area X = area Z → area Y = area Z → area X = area Y)

/-- C.N. 2. καὶ ἐὰν ἴσοις ἴσα προστεθῇ, τὰ ὅλα ἐστὶν ἴσα. If equals be added to equals, the wholes are equal. -/
def CommonNotion2 : Prop :=
  (∀ a b c a' b' c' : Pt, Sbtw ℝ a b c → Sbtw ℝ a' b' c' →
      dist a b = dist a' b' → dist b c = dist b' c' → dist a c = dist a' c') ∧
  (∀ X Y X' Y' : Multiset (Pt × Pt), LinesTogether X → LinesTogether Y → LinesTogether X' → LinesTogether Y' →
      lengthTogether X = lengthTogether X' → lengthTogether Y = lengthTogether Y' →
      lengthTogether (X + Y) = lengthTogether (X' + Y')) ∧
  (∀ a b c d a' b' c' d' : Pt, AffineIndependent ℝ ![a, b, d] → Sbtw ℝ a c d →
      AffineIndependent ℝ ![a', b', d'] → Sbtw ℝ a' c' d' →
      ∠ a b c = ∠ a' b' c' → ∠ c b d = ∠ c' b' d' → ∠ a b d = ∠ a' b' d') ∧
  (∀ X Y X' Y' : Multiset (Pt × Pt × Pt), AnglesTogether X → AnglesTogether Y → AnglesTogether X' →
      AnglesTogether Y' → angleTogether X = angleTogether X' → angleTogether Y = angleTogether Y' →
      angleTogether (X + Y) = angleTogether (X' + Y')) ∧
  (∀ A B A' B' : Set Pt, CommonNotionFigure A → CommonNotionFigure B →
      CommonNotionFigure A' → CommonNotionFigure B' →
      Disjoint (interior A) (interior B) → Disjoint (interior A') (interior B') →
      area A = area A' → area B = area B' → area (A ∪ B) = area (A' ∪ B'))

/-- C.N. 3. καὶ ἐὰν ἀπὸ ἴσων ἴσα ἀφαιρεθῇ, τὰ καταλειπόμενά ἐστιν ἴσα. If equals be subtracted from equals, the
remainders are equal. The whole is `ac` (`X + Y`, angle `abd`, figure `A ∪ B`), the part taken away `ab` (`X`, angle
`abc`, figure `A`), the remainder `bc` (`Y`, angle `cbd`, figure `B`). -/
def CommonNotion3 : Prop :=
  (∀ a b c a' b' c' : Pt, Sbtw ℝ a b c → Sbtw ℝ a' b' c' →
      dist a c = dist a' c' → dist a b = dist a' b' → dist b c = dist b' c') ∧
  (∀ X Y X' Y' : Multiset (Pt × Pt), LinesTogether X → LinesTogether Y → LinesTogether X' → LinesTogether Y' →
      lengthTogether (X + Y) = lengthTogether (X' + Y') → lengthTogether X = lengthTogether X' →
      lengthTogether Y = lengthTogether Y') ∧
  (∀ a b c d a' b' c' d' : Pt, AffineIndependent ℝ ![a, b, d] → Sbtw ℝ a c d →
      AffineIndependent ℝ ![a', b', d'] → Sbtw ℝ a' c' d' →
      ∠ a b d = ∠ a' b' d' → ∠ a b c = ∠ a' b' c' → ∠ c b d = ∠ c' b' d') ∧
  (∀ X Y X' Y' : Multiset (Pt × Pt × Pt), AnglesTogether X → AnglesTogether Y → AnglesTogether X' →
      AnglesTogether Y' → angleTogether (X + Y) = angleTogether (X' + Y') →
      angleTogether X = angleTogether X' → angleTogether Y = angleTogether Y') ∧
  (∀ A B A' B' : Set Pt, CommonNotionFigure A → CommonNotionFigure B →
      CommonNotionFigure A' → CommonNotionFigure B' →
      Disjoint (interior A) (interior B) → Disjoint (interior A') (interior B') →
      area (A ∪ B) = area (A' ∪ B') → area A = area A' → area B = area B')

/-- C.N. 4 (bracketed by Heiberg). καὶ ἐὰν ἀνίσοις ἴσα προστεθῇ, τὰ ὅλα ἐστὶν ἄνισα. If equals be added to
unequals, the wholes are unequal. -/
def CommonNotion4 : Prop :=
  (∀ a b c a' b' c' : Pt, Sbtw ℝ a b c → Sbtw ℝ a' b' c' →
      dist a b ≠ dist a' b' → dist b c = dist b' c' → dist a c ≠ dist a' c') ∧
  (∀ X Y X' Y' : Multiset (Pt × Pt), LinesTogether X → LinesTogether Y → LinesTogether X' → LinesTogether Y' →
      lengthTogether X ≠ lengthTogether X' → lengthTogether Y = lengthTogether Y' →
      lengthTogether (X + Y) ≠ lengthTogether (X' + Y')) ∧
  (∀ a b c d a' b' c' d' : Pt, AffineIndependent ℝ ![a, b, d] → Sbtw ℝ a c d →
      AffineIndependent ℝ ![a', b', d'] → Sbtw ℝ a' c' d' →
      ∠ a b c ≠ ∠ a' b' c' → ∠ c b d = ∠ c' b' d' → ∠ a b d ≠ ∠ a' b' d') ∧
  (∀ X Y X' Y' : Multiset (Pt × Pt × Pt), AnglesTogether X → AnglesTogether Y → AnglesTogether X' →
      AnglesTogether Y' → angleTogether X ≠ angleTogether X' → angleTogether Y = angleTogether Y' →
      angleTogether (X + Y) ≠ angleTogether (X' + Y')) ∧
  (∀ A B A' B' : Set Pt, CommonNotionFigure A → CommonNotionFigure B →
      CommonNotionFigure A' → CommonNotionFigure B' →
      Disjoint (interior A) (interior B) → Disjoint (interior A') (interior B') →
      area A ≠ area A' → area B = area B' → area (A ∪ B) ≠ area (A' ∪ B'))

/-- C.N. 5 (bracketed by Heiberg). καὶ τὰ τοῦ αὐτοῦ διπλάσια ἴσα ἀλλήλοις ἐστίν. Things which are double of the same
thing are equal to one another. -/
def CommonNotion5 : Prop :=
  (∀ a b c d e f : Pt, a ≠ b → c ≠ d → e ≠ f →
      dist a b = 2 * dist e f → dist c d = 2 * dist e f → dist a b = dist c d) ∧
  (∀ X Y Z : Multiset (Pt × Pt), LinesTogether X → LinesTogether Y → LinesTogether Z →
      lengthTogether X = 2 * lengthTogether Z → lengthTogether Y = 2 * lengthTogether Z →
      lengthTogether X = lengthTogether Y) ∧
  (∀ a b c d e f g h i : Pt, AffineIndependent ℝ ![a, b, c] → AffineIndependent ℝ ![d, e, f] →
      AffineIndependent ℝ ![g, h, i] →
      ∠ a b c = 2 * ∠ g h i → ∠ d e f = 2 * ∠ g h i → ∠ a b c = ∠ d e f) ∧
  (∀ X Y Z : Multiset (Pt × Pt × Pt), AnglesTogether X → AnglesTogether Y → AnglesTogether Z →
      angleTogether X = 2 * angleTogether Z → angleTogether Y = 2 * angleTogether Z →
      angleTogether X = angleTogether Y) ∧
  (∀ X Y Z : Set Pt, CommonNotionFigure X → CommonNotionFigure Y → CommonNotionFigure Z →
      area X = 2 * area Z → area Y = 2 * area Z → area X = area Y)

/-- C.N. 6 (bracketed by Heiberg). καὶ τὰ τοῦ αὐτοῦ ἡμίση ἴσα ἀλλήλοις ἐστίν. Things which are halves of the same
thing are equal to one another. -/
def CommonNotion6 : Prop :=
  (∀ a b c d e f : Pt, a ≠ b → c ≠ d → e ≠ f →
      dist a b = dist e f / 2 → dist c d = dist e f / 2 → dist a b = dist c d) ∧
  (∀ X Y Z : Multiset (Pt × Pt), LinesTogether X → LinesTogether Y → LinesTogether Z →
      lengthTogether X = lengthTogether Z / 2 → lengthTogether Y = lengthTogether Z / 2 →
      lengthTogether X = lengthTogether Y) ∧
  (∀ a b c d e f g h i : Pt, AffineIndependent ℝ ![a, b, c] → AffineIndependent ℝ ![d, e, f] →
      AffineIndependent ℝ ![g, h, i] →
      ∠ a b c = ∠ g h i / 2 → ∠ d e f = ∠ g h i / 2 → ∠ a b c = ∠ d e f) ∧
  (∀ X Y Z : Multiset (Pt × Pt × Pt), AnglesTogether X → AnglesTogether Y → AnglesTogether Z →
      angleTogether X = angleTogether Z / 2 → angleTogether Y = angleTogether Z / 2 →
      angleTogether X = angleTogether Y) ∧
  (∀ X Y Z : Set Pt, CommonNotionFigure X → CommonNotionFigure Y → CommonNotionFigure Z →
      area X = area Z / 2 → area Y = area Z / 2 → area X = area Y)

/-- C.N. 7 (Heath's 4). καὶ τὰ ἐφαρμόζοντα ἐπʼ ἄλληλα ἴσα ἀλλήλοις ἐστίν. Things which coincide with one another
are equal to one another. Coinciding = an isometry of the plane (a superposition) carries the one exactly onto the
other: a segment onto the segment; an angle's vertex onto the vertex and each side along the corresponding side;
a figure onto the figure. -/
def CommonNotion7 : Prop :=
  (∀ a b a' b' : Pt, a ≠ b → a' ≠ b' →
      (∃ f : Pt ≃ᵢ Pt, f '' affineSegment ℝ a b = affineSegment ℝ a' b') → dist a b = dist a' b') ∧
  (∀ a b c a' b' c' : Pt, AffineIndependent ℝ ![a, b, c] → AffineIndependent ℝ ![a', b', c'] →
      (∃ f : Pt ≃ᵢ Pt, f b = b' ∧ SameRay ℝ (f a -ᵥ b') (a' -ᵥ b') ∧ SameRay ℝ (f c -ᵥ b') (c' -ᵥ b')) →
      ∠ a b c = ∠ a' b' c') ∧
  (∀ X X' : Set Pt, CommonNotionFigure X → CommonNotionFigure X' →
      (∃ f : Pt ≃ᵢ Pt, f '' X = X') → area X = area X')

/-- C.N. 8 (Heath's 5). καὶ τὸ ὅλον τοῦ μέρους μεῖζον [ἐστιν]. The whole is greater than the part. A part is a
proper sub-segment `pq` of the segment `ac`; the lines `X` within the lines `X + Y`; a proper sub-angle `pbq` of the
angle `abd` (its sides through points `p`, `q` of the segment `ad`); the angles `X` within the angles `X + Y`; a
proper sub-figure `Y` of the figure `X`. -/
def CommonNotion8 : Prop :=
  (∀ a c p q : Pt, a ≠ c → p ≠ q →
      affineSegment ℝ p q ⊆ affineSegment ℝ a c → affineSegment ℝ p q ≠ affineSegment ℝ a c →
      dist p q < dist a c) ∧
  (∀ X Y : Multiset (Pt × Pt), LinesTogether X → LinesTogether Y → lengthTogether X < lengthTogether (X + Y)) ∧
  (∀ a b d p q : Pt, AffineIndependent ℝ ![a, b, d] → p ≠ q →
      affineSegment ℝ p q ⊆ affineSegment ℝ a d → affineSegment ℝ p q ≠ affineSegment ℝ a d →
      ∠ p b q < ∠ a b d) ∧
  (∀ X Y : Multiset (Pt × Pt × Pt), AnglesTogether X → AnglesTogether Y →
      angleTogether X < angleTogether (X + Y)) ∧
  (∀ X Y : Set Pt, CommonNotionFigure X → CommonNotionFigure Y → Y ⊆ X → Y ≠ X → area Y < area X)

/-- C.N. 9 (bracketed by Heiberg). καὶ δύο εὐθεῖαι χωρίον οὐ περιέχουσιν. Two straight lines do not enclose a space:
no nonempty bounded open region of the plane has its boundary on two straight lines. -/
def CommonNotion9 : Prop :=
  ∀ a b c d : Pt, a ≠ b → c ≠ d →
    ¬ ∃ U : Set Pt, IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧
      frontier U ⊆ (line[ℝ, a, b] : Set Pt) ∪ (line[ℝ, c, d] : Set Pt)

end

/-!
## Propositions 1–4

Stated in the plane `Pt` of `OldestOpen.Euclid.Basic`, with its `Constructible` and `area`.
Constructions: for all given points (with Euclid's conditions) there exist the constructed points, each
constructible with straightedge and compass from the given points, with the required property.
-/

section

open EuclideanGeometry

/-- I.1. On a given finite straight line `ab` (so `a ≠ b`) to construct an equilateral triangle: a point `c`,
constructible from `a` and `b`, with `ca = ab = cb`, and `a, b, c` a genuine triangle. -/
def Prop01 : Prop :=
  ∀ a b : Pt, a ≠ b →
    ∃ c : Pt, Constructible {a, b} c ∧
      AffineIndependent ℝ ![a, b, c] ∧ dist c a = dist a b ∧ dist c b = dist a b

/-- I.2. To place at a given point `a` (as an extremity) a straight line equal to a given straight line `bc`
(so `b ≠ c`): a point `l`, constructible from `a, b, c`, with `al = bc`. -/
def Prop02 : Prop :=
  ∀ a b c : Pt, b ≠ c →
    ∃ l : Pt, Constructible {a, b, c} l ∧ dist a l = dist b c

/-- I.3. Given two unequal straight lines, the greater `ab` and the less `cd` (`c ≠ d`, `cd < ab`), to cut off
from the greater a straight line equal to the less: a point `e`, constructible from `a, b, c, d`, strictly
between `a` and `b`, with `ae = cd`. -/
def Prop03 : Prop :=
  ∀ a b c d : Pt, a ≠ b → c ≠ d → dist c d < dist a b →
    ∃ e : Pt, Constructible {a, b, c, d} e ∧ Sbtw ℝ a e b ∧ dist a e = dist c d

/-- I.4 (side-angle-side). Triangles `abc` and `def` with `ab = de`, `ac = df` and the angles contained by these
sides equal (`∠bac = ∠edf`) also have the base equal to the base (`bc = ef`), the triangle equal to the triangle
(equal area), and the remaining angles equal, those subtended by the equal sides: `∠abc = ∠def` (opposite
`ac = df`) and `∠acb = ∠dfe` (opposite `ab = de`). -/
def Prop04 : Prop :=
  ∀ a b c d e f : Pt,
    AffineIndependent ℝ ![a, b, c] → AffineIndependent ℝ ![d, e, f] →
    dist a b = dist d e → dist a c = dist d f → ∠ b a c = ∠ e d f →
      dist b c = dist e f ∧
      area (convexHull ℝ {a, b, c}) = area (convexHull ℝ {d, e, f}) ∧
      ∠ a b c = ∠ d e f ∧ ∠ a c b = ∠ d f e

end

/-!
## Propositions 5–8

Independent formalization of the enunciations of Book I, Propositions 5–8 (Heiberg's Greek, with Heath's English as
a translation aid), for the faithfulness check of docs/RULES.md §6 (check 1).
-/

section

open EuclideanGeometry Real

/-- I.5: in an isosceles triangle `ABC` with `AB = AC`, the angles at the base are equal, `∠ABC = ∠ACB`; and if the
equal sides are produced beyond `B` to `D` and beyond `C` to `E`, the angles under the base are equal,
`∠CBD = ∠BCE`. -/
def Prop05 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] → dist a b = dist a c →
    ∠ a b c = ∠ a c b ∧
      ∀ d e : Pt, Sbtw ℝ a b d → Sbtw ℝ a c e → ∠ c b d = ∠ b c e

/-- I.6: if in a triangle `ABC` the angles at `B` and `C` are equal, the sides subtending them (`AC` opposite `B`,
`AB` opposite `C`) are equal. -/
def Prop06 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] → ∠ a b c = ∠ a c b →
    dist a c = dist a b

/-- I.7: given two straight lines `AC`, `CB` drawn from the ends of the straight line `AB` and meeting at `C`, there
is no other point `D`, on the same side of `AB` as `C`, with `AD = AC` and `BD = BC` (each line equal to the one
with the same extremity). -/
def Prop07 : Prop :=
  ∀ a b c : Pt, a ≠ b → c ∉ line[ℝ, a, b] →
    ¬ ∃ d : Pt, d ≠ c ∧ (line[ℝ, a, b]).SSameSide c d ∧ dist a d = dist a c ∧ dist b d = dist b c

/-- I.8: if triangles `ABC`, `DEF` have `AB = DE`, `AC = DF` and the base `BC` equal to the base `EF`, then the
angles contained by the equal sides are equal, `∠BAC = ∠EDF`. -/
def Prop08 : Prop :=
  ∀ a b c d e f : Pt, AffineIndependent ℝ ![a, b, c] → AffineIndependent ℝ ![d, e, f] →
    dist a b = dist d e → dist a c = dist d f → dist b c = dist e f →
    ∠ b a c = ∠ e d f

end

/-!
## Propositions 9–12

Constructions: for all given points (with Euclid's conditions) there exist points, each `Constructible` from the
given points, with the required property. A constructed straight line is named by two points on it: a given point
and a constructed one.

Angles are Mathlib's unoriented `∠` in radians (`EuclideanGeometry.angle`); a right angle is `π / 2`.
-/

section

open EuclideanGeometry Real

/-- I.9. *To bisect a given rectilineal angle.*

The given rectilineal angle is `∠ B A C`, with vertex `A`. Euclid's angle (Def. 8) is made by two lines that meet and
do not lie in a straight line, so `B`, `A`, `C` are not collinear. The bisecting straight line is `AF`, with `F`
constructible from `A`, `B`, `C`: `F ≠ A`, the two angles `B A F` and `F A C` are equal, and together they make up
the whole angle `B A C` (so `AF` runs inside the angle, not along its continuation). -/
def Prop09 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![B, A, C] →
    ∃ F : Pt, Constructible {A, B, C} F ∧ F ≠ A ∧
      ∠ B A F = ∠ F A C ∧ ∠ B A F + ∠ F A C = ∠ B A C

/-- I.10. *To bisect a given finite straight line.*

The given finite straight line is the segment `AB`, `A ≠ B`. It is cut in two at a constructible point `D` lying
between `A` and `B` with `AD = DB`. -/
def Prop10 : Prop :=
  ∀ A B : Pt, A ≠ B →
    ∃ D : Pt, Constructible {A, B} D ∧ Sbtw ℝ A D B ∧ dist A D = dist D B

/-- I.11. *To draw a straight line at right angles to a given straight line from a given point on it.*

The given straight line is through `A ≠ B`; the given point `C` lies on it (Euclid's straight lines may be produced,
Post. 2, so `C` is taken anywhere on the line `AB`). The drawn straight line is `CF`, with `F ≠ C` constructible from
`A`, `B`, `C`, and it makes right angles with the given line at `C`: every point `X ≠ C` of the line gives
`∠ X C F = π / 2` (both adjacent angles are right, Def. 10). -/
def Prop11 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ∈ line[ℝ, A, B] →
    ∃ F : Pt, Constructible {A, B, C} F ∧ F ≠ C ∧
      ∀ X ∈ line[ℝ, A, B], X ≠ C → ∠ X C F = π / 2

/-- I.12. *To a given infinite straight line, from a given point which is not on it, to draw a perpendicular
straight line.*

The given infinite straight line is the line through `A ≠ B`; the given point `C` is not on it. The perpendicular is
`CH`, with its foot `H` on the given line and constructible from `A`, `B`, `C`; it stands at right angles to the
line: every point `X ≠ H` of the line gives `∠ X H C = π / 2` (Def. 10). -/
def Prop12 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ∉ line[ℝ, A, B] →
    ∃ H : Pt, Constructible {A, B, C} H ∧ H ∈ line[ℝ, A, B] ∧
      ∀ X ∈ line[ℝ, A, B], X ≠ H → ∠ X H C = π / 2

end

/-!
## Propositions 13–15 and the porism to I.15

Statements only; nothing is proved here. Angles are Mathlib's unoriented `∠` in radians, a right angle is `π / 2`
and "two right angles" is `π`.
-/

section

open EuclideanGeometry Real

/-- I.13. If a straight line `AB` set up on a straight line `CD` (the foot `B` lies strictly between `C` and `D`,
and `A` is off the line `CD`, so that two angles are made) makes the angles `CBA`, `ABD`, then they are either two
right angles or together equal to two right angles. The disjunction is kept as Euclid states it. -/
def Prop13 : Prop :=
  ∀ A B C D : Pt, Sbtw ℝ C B D → A ∉ line[ℝ, C, D] →
    (∠ C B A = π / 2 ∧ ∠ A B D = π / 2) ∨ ∠ C B A + ∠ A B D = π

/-- I.14. If with a straight line `AB`, at the point `B` on it, two straight lines `BC`, `BD` not lying on the same
side (`C` and `D` strictly on opposite sides of the line `AB`) make the adjacent angles `ABC`, `ABD` together equal
to two right angles, then `CB` and `BD` are in one straight line (`B` lies strictly between `C` and `D`). -/
def Prop14 : Prop :=
  ∀ A B C D : Pt, A ≠ B → (line[ℝ, A, B]).SOppSide C D → ∠ A B C + ∠ A B D = π →
    Sbtw ℝ C B D

/-- I.15. If two straight lines `AB`, `CD` cut one another at `E` (`E` strictly inside both, the two lines
distinct), the vertical angles are equal: `AEC = DEB` and `CEB = AED`. -/
def Prop15 : Prop :=
  ∀ A B C D E : Pt, Sbtw ℝ A E B → Sbtw ℝ C E D → line[ℝ, A, B] ≠ line[ℝ, C, D] →
    ∠ A E C = ∠ D E B ∧ ∠ C E B = ∠ A E D

/-- Porism to I.15 (bracketed by Heiberg). If two straight lines `AB`, `CD` cut one another at `E`, the four angles
at the point of section, `AEC`, `CEB`, `BED`, `DEA`, together equal four right angles. -/
def Prop15Porism : Prop :=
  ∀ A B C D E : Pt, Sbtw ℝ A E B → Sbtw ℝ C E D → line[ℝ, A, B] ≠ line[ℝ, C, D] →
    ∠ A E C + ∠ C E B + ∠ B E D + ∠ D E A = 4 * (π / 2)

end

/-!
## Propositions 16–19

Written from Heiberg's Greek (Heath's English as a translation aid), following the shared conventions: the plane is
`Pt`, angles are unoriented `∠` in radians (two right angles = `π`), a triangle is three affinely independent points.
Each statement quantifies over all triangles `a b c`, so the one labelled case Euclid draws covers every choice of
side (or pair of sides / angles) by relabelling.
-/

section

open EuclideanGeometry Real

/-- I.16. παντὸς τριγώνου μιᾶς τῶν πλευρῶν προσεκβληθείσης ἡ ἐκτὸς γωνία ἑκατέρας τῶν ἐντὸς καὶ ἀπεναντίον
γωνιῶν μείζων ἐστίν. In a triangle `abc`, produce the side `bc` beyond `c` to `d`; the exterior angle `acd` is
greater than each of the interior and opposite angles `cba` and `bac`. -/
def Prop16 : Prop :=
  ∀ a b c d : Pt, AffineIndependent ℝ ![a, b, c] → Sbtw ℝ b c d →
    ∠ c b a < ∠ a c d ∧ ∠ b a c < ∠ a c d

/-- I.17. παντὸς τριγώνου αἱ δύο γωνίαι δύο ὀρθῶν ἐλάσσονές εἰσι πάντῃ μεταλαμβανόμεναι. In a triangle `abc`,
any two angles taken together (each of the three pairs) are less than two right angles (`π`). -/
def Prop17 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] →
    ∠ a b c + ∠ b c a < π ∧ ∠ b a c + ∠ a c b < π ∧ ∠ c a b + ∠ a b c < π

/-- I.18. παντὸς τριγώνου ἡ μείζων πλευρὰ τὴν μείζονα γωνίαν ὑποτείνει. In a triangle `abc`, if the side `ac` is
greater than the side `ab`, then the angle at `b` (subtended by `ac`) is greater than the angle at `c` (subtended
by `ab`). -/
def Prop18 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] → dist a b < dist a c →
    ∠ b c a < ∠ a b c

/-- I.19. παντὸς τριγώνου ὑπὸ τὴν μείζονα γωνίαν ἡ μείζων πλευρὰ ὑποτείνει. In a triangle `abc`, if the angle at
`b` is greater than the angle at `c`, then the side `ac` (subtending the angle at `b`) is greater than the side `ab`
(subtending the angle at `c`). -/
def Prop19 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] → ∠ b c a < ∠ a b c →
    dist a b < dist a c

end

/-!
## Propositions 20–23

Statements only; nothing is proved here. `Prop22` is the blind formalization described in its
docstring.
-/

section

open EuclideanGeometry

/-- I.20: in any triangle `ABC`, two sides taken together in any manner are greater than the remaining one:
`BA + AC > BC`, `AB + BC > AC`, `BC + CA > AB`. -/
def Prop20 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] →
    dist b c < dist b a + dist a c ∧
    dist a c < dist a b + dist b c ∧
    dist a b < dist b c + dist c a

/-- I.21: if on the side `BC` of triangle `ABC`, from its ends `B`, `C`, two straight lines `BD`, `DC` are
constructed within the triangle (so they meet at a point `D` strictly inside it), then `BD + DC < BA + AC`, but
the angle `BDC` is greater than the angle `BAC`. -/
def Prop21 : Prop :=
  ∀ a b c d : Pt, AffineIndependent ℝ ![a, b, c] →
    d ∈ interior (convexHull ℝ ({a, b, c} : Set Pt)) →
    dist b d + dist d c < dist b a + dist a c ∧ ∠ b a c < ∠ b d c

/-- I.22, written blind. Heiberg's enunciation:

> ἐκ τριῶν εὐθειῶν, αἵ εἰσιν ἴσαι τρισὶ ταῖς δοθείσαις εὐθείαις, τρίγωνον συστήσασθαι· δεῖ δὲ τὰς δύο τῆς λοιπῆς
> μείζονας εἶναι πάντῃ μεταλαμβανομένας [διὰ τὸ καὶ παντὸς τριγώνου τὰς δύο πλευρὰς τῆς λοιπῆς μείζονας εἶναι
> πάντῃ μεταλαμβανομένας].

Heath: "Out of three straight lines, which are equal to three given straight lines, to construct a triangle: thus
it is necessary that two of the straight lines taken together in any manner should be greater than the remaining
one."

The enunciation makes two assertions, and both are formalized:

1. **The construction.** Given three straight lines `A`, `B`, `C` (finite segments, each given by its two end
   points) of which any two taken together are greater than the remaining one, a triangle can be constructed (with
   straightedge and compass from the given points) whose three sides are equal to `A`, `B`, `C`.
2. **The διορισμός.** The condition is necessary: if a triangle has its three sides equal to `A`, `B`, `C`, then any
   two of `A`, `B`, `C` taken together are greater than the remaining one. (The clause "because in any triangle two
   sides taken together in any manner are greater than the remaining one", which Heath regards as a gloss, gives the
   reason, I.20; it adds no further claim about the given lines.)

"Greater" is strict, and "in any manner" means all three pairs. The lengths of the given lines need no separate
positivity hypothesis: the three strict inequalities already force each length to be positive.

So, for any three given straight lines `a₁a₂`, `b₁b₂`, `c₁c₂`:
(1) if any two of them taken together are greater than the remaining one, there are points `k`, `f`, `g`, each
constructible from the six given end points, forming a triangle with `kf = a₁a₂`, `fg = b₁b₂`, `gk = c₁c₂`; and
(2) whenever any triangle `kfg` has `kf = a₁a₂`, `fg = b₁b₂`, `gk = c₁c₂`, any two of the given lines taken together
are greater than the remaining one.

Its author read only `OldestOpen.Euclid.Basic`, the passage and docs/RULES.md before writing it, and no other
formalization of I.22. It replaces an earlier second formalization whose second half was added after review,
with the first formalization in view. -/
def Prop22 : Prop :=
  ∀ a₁ a₂ b₁ b₂ c₁ c₂ : Pt,
    ((dist c₁ c₂ < dist a₁ a₂ + dist b₁ b₂ ∧
        dist b₁ b₂ < dist a₁ a₂ + dist c₁ c₂ ∧
        dist a₁ a₂ < dist b₁ b₂ + dist c₁ c₂) →
      ∃ k f g : Pt,
        Constructible {a₁, a₂, b₁, b₂, c₁, c₂} k ∧
        Constructible {a₁, a₂, b₁, b₂, c₁, c₂} f ∧
        Constructible {a₁, a₂, b₁, b₂, c₁, c₂} g ∧
        AffineIndependent ℝ ![k, f, g] ∧
        dist k f = dist a₁ a₂ ∧ dist f g = dist b₁ b₂ ∧ dist g k = dist c₁ c₂) ∧
    (∀ k f g : Pt, AffineIndependent ℝ ![k, f, g] →
        dist k f = dist a₁ a₂ → dist f g = dist b₁ b₂ → dist g k = dist c₁ c₂ →
        dist c₁ c₂ < dist a₁ a₂ + dist b₁ b₂ ∧
        dist b₁ b₂ < dist a₁ a₂ + dist c₁ c₂ ∧
        dist a₁ a₂ < dist b₁ b₂ + dist c₁ c₂)

/-- I.23: on a given straight line `AB` and at the point `A` on it, construct a rectilineal angle equal to a given
rectilineal angle `DCE` (a rectilineal angle: its two arms do not lie in one straight line). The constructed angle
is `BAG`, with one arm along `AB`, vertex `A` and a constructed point `G ≠ A` on the other arm. -/
def Prop23 : Prop :=
  ∀ a b c d e : Pt, a ≠ b → AffineIndependent ℝ ![d, c, e] →
    ∃ g : Pt, Constructible {a, b, c, d, e} g ∧ g ≠ a ∧ ∠ b a g = ∠ d c e

end

/-!
## Propositions 24–26

Written from Heiberg's Greek (Heath's English as a translation aid) only. Triangles are `ABC` and `DEF`, with the
correspondence of the enunciations: `A ↔ D`, `B ↔ E`, `C ↔ F`. Each triangle is non-degenerate (its three vertices
are affinely independent), as Euclid's figure takes for granted. Angles are Mathlib's unoriented `∠` (radians).
-/

section

open EuclideanGeometry

/-- I.24. If two triangles have two sides equal to two sides respectively (`AB = DE`, `AC = DF`), but the angle
contained by the equal straight lines in the first is greater than that in the second (`∠BAC > ∠EDF`), then the
base of the first is greater than the base of the second (`BC > EF`). -/
def Prop24 : Prop :=
  ∀ A B C D E F : Pt,
    AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    dist A B = dist D E → dist A C = dist D F →
    ∠ E D F < ∠ B A C →
    dist E F < dist B C

/-- I.25. If two triangles have two sides equal to two sides respectively (`AB = DE`, `AC = DF`), but the base of
the first is greater than the base of the second (`BC > EF`), then the angle contained by the equal straight lines
in the first is greater than that in the second (`∠BAC > ∠EDF`). -/
def Prop25 : Prop :=
  ∀ A B C D E F : Pt,
    AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    dist A B = dist D E → dist A C = dist D F →
    dist E F < dist B C →
    ∠ E D F < ∠ B A C

/-- I.26. If two triangles have two angles equal to two angles respectively (`∠ABC = ∠DEF`, `∠BCA = ∠EFD`) and one
side equal to one side, either the side adjoining the equal angles (`BC = EF`) or the side subtending one of the
equal angles (`AB = DE`, subtending the angle at `C`, or `AC = DF`, subtending the angle at `B`), then the remaining
sides are equal to the remaining sides respectively and the remaining angle to the remaining angle
(`∠BAC = ∠EDF`). The conclusion lists all three pairs of sides; the one given in the hypothesis is among them, so
this says exactly that the remaining two are equal. -/
def Prop26 : Prop :=
  ∀ A B C D E F : Pt,
    AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    ∠ A B C = ∠ D E F → ∠ B C A = ∠ E F D →
    (dist B C = dist E F ∨ dist A B = dist D E ∨ dist A C = dist D F) →
    dist A B = dist D E ∧ dist A C = dist D F ∧ dist B C = dist E F ∧ ∠ B A C = ∠ E D F

end

/-!
## Propositions 27–30

Statements only, no proofs. Each `def` formalizes the enunciation as it reads in Heiberg's text, on Euclid's own
figure (point names as in the proof).

Conventions used throughout:
- "parallel" (Def. 23: straight lines in the same plane which, produced indefinitely, do not meet) is Mathlib's
  `l ∥ m` together with `l ≠ m`. In the plane, two distinct lines with `∥` are exactly two lines that never meet;
  Mathlib's `∥` alone would also count a line as parallel to itself, which Euclid's definition does not.
- "a straight line falling on two straight lines" is a transversal meeting the first line at one point and the second
  at a different point; the figure's points on the lines are fixed by strict betweenness as in Euclid's figure
  (`Sbtw ℝ A G B`: G lies on AB, strictly between A and B).
- "alternate" angles lie on opposite sides of the transversal (`SOppSide`); "on the same side" is `SSameSide` of the
  transversal; the "exterior" angle at G has its other arm GE on the transversal beyond G (`Sbtw ℝ E G H`).
- Angles are unoriented, in radians; "two right angles" is `π`.
-/

section

open EuclideanGeometry
open scoped Affine Real

/-- I.27. If a straight line falling on two straight lines make the alternate angles equal to one another, the
straight lines will be parallel to one another.

Figure: the straight line EF falls on AB at E and on CD at F (E ≠ F); the alternate angles AEF, EFD (A and D on
opposite sides of EF) are equal. Conclusion: AB is parallel to CD. -/
def Prop27 : Prop :=
  ∀ A B C D E F : Pt,
    Sbtw ℝ A E B → Sbtw ℝ C F D → E ≠ F →
    (line[ℝ, E, F]).SOppSide A D →
    ∠ A E F = ∠ E F D →
    line[ℝ, A, B] ∥ line[ℝ, C, D] ∧ line[ℝ, A, B] ≠ line[ℝ, C, D]

/-- I.28. If a straight line falling on two straight lines make the exterior angle equal to the interior and opposite
angle on the same side, or the interior angles on the same side equal to two right angles, the straight lines will be
parallel to one another.

Figure: the straight line EF falls on AB at G and on CD at H, with G between E and H (so EGB is exterior); B and D
lie on the same side of EF. Hypothesis: angle EGB equals angle GHD, or angles BGH, GHD together make two right
angles. Conclusion: AB is parallel to CD. -/
def Prop28 : Prop :=
  ∀ A B C D E G H : Pt,
    Sbtw ℝ A G B → Sbtw ℝ C H D → Sbtw ℝ E G H →
    (line[ℝ, G, H]).SSameSide B D →
    (∠ E G B = ∠ G H D ∨ ∠ B G H + ∠ G H D = π) →
    line[ℝ, A, B] ∥ line[ℝ, C, D] ∧ line[ℝ, A, B] ≠ line[ℝ, C, D]

/-- I.29. A straight line falling on parallel straight lines makes the alternate angles equal to one another, the
exterior angle equal to the interior and opposite angle, and the interior angles on the same side equal to two right
angles.

Figure: AB, CD parallel; the straight line EF falls on AB at G and on CD at H, with G between E and H; B and D on the
same side of EF. Conclusion: AGH = GHD (alternate), EGB = GHD (exterior and interior opposite), and
BGH + GHD = two right angles (interior on the same side). -/
def Prop29 : Prop :=
  ∀ A B C D E G H : Pt,
    Sbtw ℝ A G B → Sbtw ℝ C H D → Sbtw ℝ E G H →
    (line[ℝ, G, H]).SSameSide B D →
    line[ℝ, A, B] ∥ line[ℝ, C, D] → line[ℝ, A, B] ≠ line[ℝ, C, D] →
    ∠ A G H = ∠ G H D ∧ ∠ E G B = ∠ G H D ∧ ∠ B G H + ∠ G H D = π

/-- I.30. Straight lines parallel to the same straight line are also parallel to one another.

Figure: AB and CD (two different straight lines) are each parallel to EF. Conclusion: AB is parallel to CD. -/
def Prop30 : Prop :=
  ∀ A B C D E F : Pt,
    A ≠ B → C ≠ D → E ≠ F →
    line[ℝ, A, B] ∥ line[ℝ, E, F] → line[ℝ, A, B] ≠ line[ℝ, E, F] →
    line[ℝ, C, D] ∥ line[ℝ, E, F] → line[ℝ, C, D] ≠ line[ℝ, E, F] →
    line[ℝ, A, B] ≠ line[ℝ, C, D] →
    line[ℝ, A, B] ∥ line[ℝ, C, D] ∧ line[ℝ, A, B] ≠ line[ℝ, C, D]

end

/-!
## Propositions 31–34

Written from the Greek (Heiberg) and Heath's English only. Statements, no proofs.
-/

section

open EuclideanGeometry Affine Real

/-- I.31. Through a given point to draw a straight line parallel to a given straight line.

Given the point `a` and the straight line `bc` (`b ≠ c`), with `a` off that line (as in Euclid's figure; a line
through a point of `bc` cannot be parallel to it in Euclid's sense, Def. 23), there is a point `e`, constructible
from `a, b, c`, such that the line `ae` is parallel to `bc`. Since `a ∉ bc`, Mathlib's `∥` here gives two distinct
lines that never meet, which is Euclid's sense. -/
def Prop31 : Prop :=
  ∀ a b c : Pt, b ≠ c → a ∉ line[ℝ, b, c] →
    ∃ e : Pt, Constructible {a, b, c} e ∧ e ≠ a ∧ line[ℝ, a, e] ∥ line[ℝ, b, c]

/-- I.32. In any triangle `abc`, if the side `bc` is produced beyond `c` to `d`, the exterior angle `acd` equals
the two interior and opposite angles `cab` and `abc`, and the three interior angles together equal two right angles
(`π`). Any side produced either way is this case after relabelling the triangle. -/
def Prop32 : Prop :=
  ∀ a b c d : Pt, AffineIndependent ℝ ![a, b, c] → Sbtw ℝ b c d →
    ∠ a c d = ∠ c a b + ∠ a b c ∧ ∠ a b c + ∠ b c a + ∠ c a b = π

/-- I.33. The straight lines joining equal and parallel straight lines at their ends on the same side are
themselves equal and parallel.

`ab` and `cd` are equal (`dist a b = dist c d`) and parallel in Euclid's sense: parallel and distinct lines.
They are joined by `ac` and `bd` "on the same parts" (ἐπὶ τὰ αὐτὰ μέρη): `b` and `d` lie strictly on the same side
of the line `ac`, so the joining segments do not cross. Conclusion: `ac` and `bd` are equal and parallel. -/
def Prop33 : Prop :=
  ∀ a b c d : Pt, a ≠ b → dist a b = dist c d →
    line[ℝ, a, b] ∥ line[ℝ, c, d] → line[ℝ, a, b] ≠ line[ℝ, c, d] →
    (line[ℝ, a, c]).SSameSide b d →
    dist a c = dist b d ∧ line[ℝ, a, c] ∥ line[ℝ, b, d]

/-- I.34. In a parallelogram the opposite sides and angles are equal, and the diameter bisects the area.

The parallelogram is `abcd` taken in order around the figure: `a, b, c` form a triangle, `ab ∥ cd` and
`bc ∥ da` (these force `d = a + c - b`). Conclusions: both pairs of opposite sides are equal, both pairs of
opposite angles are equal, and each diameter (`ac` and `bd`) cuts the figure into two triangles of equal area. -/
def Prop34 : Prop :=
  ∀ a b c d : Pt, AffineIndependent ℝ ![a, b, c] →
    line[ℝ, a, b] ∥ line[ℝ, c, d] → line[ℝ, b, c] ∥ line[ℝ, d, a] →
    (dist a b = dist c d ∧ dist b c = dist d a) ∧
    (∠ d a b = ∠ b c d ∧ ∠ a b c = ∠ c d a) ∧
    (area (convexHull ℝ {a, b, c}) = area (convexHull ℝ {c, d, a}) ∧
      area (convexHull ℝ {b, c, d}) = area (convexHull ℝ {d, a, b}))

end

/-!
## Propositions 35–38: parallelograms and triangles in the same parallels

Heiberg's text, formalized in the plane `Pt` of `OldestOpen.Euclid.Basic`.

Conventions used here:
- A parallelogram `ABCD` (vertices in order, sides `AB, BC, CD, DA`) is Euclid's "parallelogrammic area": a
  four-sided figure whose opposite sides lie on parallel lines, `line[ℝ, A, B] ∥ line[ℝ, D, C]` and
  `line[ℝ, A, D] ∥ line[ℝ, B, C]`, with the non-degeneracy his figure assumes, `AffineIndependent ℝ ![A, B, C]`.
  (These force `D = A + C - B`, so the figure is a genuine, uncrossed parallelogram.)
- A triangle `ABC` is three affinely independent points.
- "On the base `BC`": `BC` is a side of the figure. "On equal bases `BC`, `FG`": `dist B C = dist F G`, with both
  bases on the one line `line[ℝ, B, C]`, as in Euclid's figure.
- "In the same parallels": the bases lie on `line[ℝ, B, C]` and the opposite sides (for parallelograms) or the
  apexes (for triangles) of both figures lie on one line `m` parallel to it.
- "Equal" figures: equal area, `area (convexHull ℝ {…})`.
-/

section

open EuclideanGeometry Affine

/-- I.35. Parallelograms which are on the same base and in the same parallels are equal to one another.
Euclid's figure: parallelograms `ABCD`, `EBCF` on the same base `BC`, in the same parallels `AF`, `BC`. -/
def Prop35 : Prop :=
  ∀ A B C D E F : Pt,
    -- `ABCD` is a parallelogram
    AffineIndependent ℝ ![A, B, C] →
    line[ℝ, A, B] ∥ line[ℝ, D, C] → line[ℝ, A, D] ∥ line[ℝ, B, C] →
    -- `EBCF` is a parallelogram on the same base `BC`
    AffineIndependent ℝ ![E, B, C] →
    line[ℝ, E, B] ∥ line[ℝ, F, C] → line[ℝ, E, F] ∥ line[ℝ, B, C] →
    -- in the same parallels: `AD` and `EF` lie on one line parallel to the base line `BC`
    (∃ m : AffineSubspace ℝ Pt, m ∥ line[ℝ, B, C] ∧ A ∈ m ∧ D ∈ m ∧ E ∈ m ∧ F ∈ m) →
    area (convexHull ℝ {A, B, C, D}) = area (convexHull ℝ {E, B, C, F})

/-- I.36. Parallelograms which are on equal bases and in the same parallels are equal to one another.
Euclid's figure: parallelograms `ABCD`, `EFGH` on equal bases `BC`, `FG`, in the same parallels `AH`, `BG`. -/
def Prop36 : Prop :=
  ∀ A B C D E F G H : Pt,
    -- `ABCD` is a parallelogram
    AffineIndependent ℝ ![A, B, C] →
    line[ℝ, A, B] ∥ line[ℝ, D, C] → line[ℝ, A, D] ∥ line[ℝ, B, C] →
    -- `EFGH` is a parallelogram
    AffineIndependent ℝ ![E, F, G] →
    line[ℝ, E, F] ∥ line[ℝ, H, G] → line[ℝ, E, H] ∥ line[ℝ, F, G] →
    -- on equal bases `BC`, `FG`
    dist B C = dist F G →
    -- in the same parallels: both bases on the line `BC`, both opposite sides `AD`, `EH` on one line parallel to it
    F ∈ line[ℝ, B, C] → G ∈ line[ℝ, B, C] →
    (∃ m : AffineSubspace ℝ Pt, m ∥ line[ℝ, B, C] ∧ A ∈ m ∧ D ∈ m ∧ E ∈ m ∧ H ∈ m) →
    area (convexHull ℝ {A, B, C, D}) = area (convexHull ℝ {E, F, G, H})

/-- I.37. Triangles which are on the same base and in the same parallels are equal to one another.
Euclid's figure: triangles `ABC`, `DBC` on the same base `BC`, in the same parallels `AD`, `BC`. -/
def Prop37 : Prop :=
  ∀ A B C D : Pt,
    AffineIndependent ℝ ![A, B, C] →
    AffineIndependent ℝ ![D, B, C] →
    -- in the same parallels: the apexes `A`, `D` lie on one line parallel to the base line `BC`
    (∃ m : AffineSubspace ℝ Pt, m ∥ line[ℝ, B, C] ∧ A ∈ m ∧ D ∈ m) →
    area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {D, B, C})

/-- I.38. Triangles which are on equal bases and in the same parallels are equal to one another.
Euclid's figure: triangles `ABC`, `DEF` on equal bases `BC`, `EF`, in the same parallels `BF`, `AD`. -/
def Prop38 : Prop :=
  ∀ A B C D E F : Pt,
    AffineIndependent ℝ ![A, B, C] →
    AffineIndependent ℝ ![D, E, F] →
    -- on equal bases `BC`, `EF`
    dist B C = dist E F →
    -- in the same parallels: both bases on the line `BC`, both apexes on one line parallel to it
    E ∈ line[ℝ, B, C] → F ∈ line[ℝ, B, C] →
    (∃ m : AffineSubspace ℝ Pt, m ∥ line[ℝ, B, C] ∧ A ∈ m ∧ D ∈ m) →
    area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {D, E, F})

end

/-!
## Propositions 39–42

Written from the enunciations alone (Heiberg's Greek, Heath's English), for the equivalence check of
docs/RULES.md §6, check 1.

Choices shared by the entries below:

- A triangle `ABC` is three affinely independent points; "equal" figures have equal area,
  `area (convexHull ℝ {...})`.
- A parallelogram `ABCD` (vertices in order) is a quadrilateral whose opposite sides lie on parallel lines,
  `line[ℝ, A, B] ∥ line[ℝ, D, C]` and `line[ℝ, A, D] ∥ line[ℝ, B, C]`, with `A, B, C` affinely independent.
  (A degenerate side would give a point, whose direction is `⊥`, so it cannot be parallel to a line; the two
  conditions then force `D = A + (C - B)`.) Its area is that of the convex hull of its four vertices.
- "In the same parallels" for figures on a base `BC`: the base lies on the line `BC`, and the remaining vertices lie
  on one line `l` parallel to it. As a conclusion this is `∃ l, l ∥ line[ℝ, B, C] ∧ A ∈ l ∧ D ∈ l`, which also
  covers the case where the two apexes coincide.
-/

section

open EuclideanGeometry Affine

/-- **I.39.** Equal triangles which are on the same base and on the same side (of it) are also in the same
parallels: if triangles `ABC`, `DBC` on the common base `BC`, with `A`, `D` on the same side of the line `BC`, have
equal areas, then `A` and `D` lie on one line parallel to `BC`. -/
def Prop39 : Prop :=
  ∀ A B C D : Pt,
    AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, B, C] →
    (line[ℝ, B, C]).SSameSide A D →
    area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {D, B, C}) →
    ∃ l : AffineSubspace ℝ Pt, l ∥ line[ℝ, B, C] ∧ A ∈ l ∧ D ∈ l

/-- **I.40.** Equal triangles which are on equal bases and on the same side are also in the same parallels: if
triangles `ABC`, `DEF` have equal bases `BC`, `EF` lying on one straight line, with the apexes `A`, `D` on the same
side of that line, and have equal areas, then `A` and `D` lie on one line parallel to it.
(The enunciation does not name the line, but "on the same side" refers to the one straight line carrying both
bases, as in Euclid's figure, where the bases are `BC`, `CE`.) -/
def Prop40 : Prop :=
  ∀ A B C D E F : Pt,
    AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    E ∈ line[ℝ, B, C] → F ∈ line[ℝ, B, C] →
    dist B C = dist E F →
    (line[ℝ, B, C]).SSameSide A D →
    area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {D, E, F}) →
    ∃ l : AffineSubspace ℝ Pt, l ∥ line[ℝ, B, C] ∧ A ∈ l ∧ D ∈ l

/-- **I.41.** If a parallelogram has the same base with a triangle and is in the same parallels, the parallelogram
is double of the triangle: for a parallelogram `ABCD` and a triangle `EBC` on the same base `BC`, with the apex `E`
on the parallel `AD` to the base, the area of `ABCD` is twice the area of `EBC`. -/
def Prop41 : Prop :=
  ∀ A B C D E : Pt,
    AffineIndependent ℝ ![A, B, C] →
    line[ℝ, A, B] ∥ line[ℝ, D, C] → line[ℝ, A, D] ∥ line[ℝ, B, C] →
    AffineIndependent ℝ ![E, B, C] →
    E ∈ line[ℝ, A, D] →
    area (convexHull ℝ {A, B, C, D}) = 2 * area (convexHull ℝ {E, B, C})

/-- **I.42.** To construct, in a given rectilineal angle, a parallelogram equal to a given triangle: given a
triangle `ABC` and a rectilineal angle `PDQ` (vertex `D`, its arms not in one straight line, Def. 8), there are
points `F, E, K, G`, constructible with straightedge and compass from the given points, forming a parallelogram
`FEKG` whose area equals that of `ABC` and whose angle `KEF` equals the given angle `PDQ`. -/
def Prop42 : Prop :=
  ∀ A B C P D Q : Pt,
    AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![P, D, Q] →
    ∃ F E K G : Pt,
      Constructible {A, B, C, P, D, Q} F ∧ Constructible {A, B, C, P, D, Q} E ∧
      Constructible {A, B, C, P, D, Q} K ∧ Constructible {A, B, C, P, D, Q} G ∧
      AffineIndependent ℝ ![F, E, K] ∧
      line[ℝ, F, E] ∥ line[ℝ, G, K] ∧ line[ℝ, F, G] ∥ line[ℝ, E, K] ∧
      area (convexHull ℝ {F, E, K, G}) = area (convexHull ℝ {A, B, C}) ∧
      ∠ K E F = ∠ P D Q

end

/-!
## Propositions 43–46

Written from Heiberg's Greek (with Heath's English as an aid) for the faithfulness check of docs/RULES.md §6.

Conventions used throughout:
- A parallelogram `PQRS` (vertices in order, sides `PQ, QR, RS, SP`) is a quadrilateral whose opposite sides lie on
  parallel lines, `line[ℝ, P, Q] ∥ line[ℝ, S, R]` and `line[ℝ, Q, R] ∥ line[ℝ, P, S]`, and which is not flat:
  three consecutive vertices are affinely independent. (These conditions force `S = P + (R - Q)`.)
- "Equal" figures are figures of equal area, `area (convexHull ℝ {...})`.
- A given rectilineal angle is given by three points `X, Y, Z` (vertex `Y`) that are affinely independent, so that
  `0 < ∠ X Y Z < π`, as Euclid's definition of an angle requires (Def. 8: the lines meet and do not lie in a
  straight line).
- In a construction, the constructed points are `Constructible` from the set of all given points.
-/

section

open EuclideanGeometry Affine Real

/-- I.43. In any parallelogram the complements of the parallelograms about the diameter are equal to one another.

Euclid's figure: `ABCD` a parallelogram with diameter `AC`; `K` a point of the diameter; about `AC` the
parallelograms `AEKH` (with `E` on `AB`, `H` on `AD`) and `KFCG` (with `F` on `BC`, `G` on `CD`); the complements are
`EBFK` and `HKGD`, and they have equal area. -/
def Prop43 : Prop :=
  ∀ A B C D E F G H K : Pt,
    -- `ABCD` is a parallelogram
    AffineIndependent ℝ ![A, B, C] →
    line[ℝ, A, B] ∥ line[ℝ, D, C] → line[ℝ, B, C] ∥ line[ℝ, A, D] →
    -- `K` lies on the diameter `AC`
    Sbtw ℝ A K C →
    -- `AEKH` is a parallelogram about the diameter, with `E` on side `AB` and `H` on side `AD`
    Sbtw ℝ A E B → Sbtw ℝ A H D →
    line[ℝ, A, E] ∥ line[ℝ, H, K] → line[ℝ, E, K] ∥ line[ℝ, A, H] →
    -- `KFCG` is a parallelogram about the diameter, with `F` on side `BC` and `G` on side `CD`
    Sbtw ℝ B F C → Sbtw ℝ D G C →
    line[ℝ, K, F] ∥ line[ℝ, G, C] → line[ℝ, F, C] ∥ line[ℝ, K, G] →
    -- the complements `EBFK` and `HKGD` are equal
    area (convexHull ℝ {E, B, F, K}) = area (convexHull ℝ {H, K, G, D})

/-- I.44. To a given straight line to apply, in a given rectilineal angle, a parallelogram equal to a given triangle.

Given: the straight line `AB`, the triangle `PQR`, the rectilineal angle `XYZ`. Constructed: points `M, L` such that
`ABML` is a parallelogram on the side `AB`, its angle `ABM` equals the given angle, and its area equals the
triangle's. -/
def Prop44 : Prop :=
  ∀ A B P Q R X Y Z : Pt,
    A ≠ B →
    AffineIndependent ℝ ![P, Q, R] →
    AffineIndependent ℝ ![X, Y, Z] →
    ∃ M L : Pt,
      Constructible {A, B, P, Q, R, X, Y, Z} M ∧ Constructible {A, B, P, Q, R, X, Y, Z} L ∧
      -- `ABML` is a parallelogram with side `AB`
      AffineIndependent ℝ ![A, B, M] ∧
      line[ℝ, A, B] ∥ line[ℝ, L, M] ∧ line[ℝ, B, M] ∥ line[ℝ, A, L] ∧
      -- in the given angle
      ∠ A B M = ∠ X Y Z ∧
      -- equal to the given triangle
      area (convexHull ℝ {A, B, M, L}) = area (convexHull ℝ {P, Q, R})

/-- I.45. To construct, in a given rectilineal angle, a parallelogram equal to a given rectilineal figure.

A rectilineal figure is given cut into triangles, as Euclid cuts `ΑΒΓΔ` by the diagonal `ΔΒ` into `ΑΒΔ` and `ΔΒΓ`:
a finite, nonempty family of triangles `T 0, …, T n` (each three affinely independent points) that do not overlap
(their interiors are pairwise disjoint), the figure's region being the union of their convex hulls. Every polygon is
such a union of triangles on its own vertices, and then the given points include every corner of the figure.
Overlapping triangles are not allowed: their union has corners (crossings of edges) that are not among the given
points, so the figure would not be given by its corners, and Euclid's last step adds the areas of the pieces, which
is right only when they do not overlap. Constructed: a parallelogram `KFLM` whose angle `FKM` equals the given angle
`XYZ` and whose area equals the figure's. -/
def Prop45 : Prop :=
  ∀ (n : ℕ) (T : Fin (n + 1) → Fin 3 → Pt) (X Y Z : Pt),
    (∀ i, AffineIndependent ℝ (T i)) →
    -- the triangles do not overlap
    (∀ i j, i ≠ j →
      Disjoint (interior (convexHull ℝ (Set.range (T i)))) (interior (convexHull ℝ (Set.range (T j))))) →
    AffineIndependent ℝ ![X, Y, Z] →
    ∃ K F L M : Pt,
      Constructible ((⋃ i, Set.range (T i)) ∪ {X, Y, Z}) K ∧
      Constructible ((⋃ i, Set.range (T i)) ∪ {X, Y, Z}) F ∧
      Constructible ((⋃ i, Set.range (T i)) ∪ {X, Y, Z}) L ∧
      Constructible ((⋃ i, Set.range (T i)) ∪ {X, Y, Z}) M ∧
      -- `KFLM` is a parallelogram
      AffineIndependent ℝ ![F, K, M] ∧
      line[ℝ, K, F] ∥ line[ℝ, M, L] ∧ line[ℝ, F, L] ∥ line[ℝ, K, M] ∧
      -- in the given angle
      ∠ F K M = ∠ X Y Z ∧
      -- equal to the given rectilineal figure
      area (convexHull ℝ {K, F, L, M}) = area (⋃ i, convexHull ℝ (Set.range (T i)))

/-- I.46. On a given straight line to describe a square.

Given: the straight line `AB`. Constructed: points `D, E` such that `ADEB` is a square (Def. 22: a quadrilateral that
is equilateral and right-angled) with `AB` as one of its sides. -/
def Prop46 : Prop :=
  ∀ A B : Pt,
    A ≠ B →
    ∃ D E : Pt,
      Constructible {A, B} D ∧ Constructible {A, B} E ∧
      -- equilateral
      dist A D = dist A B ∧ dist D E = dist A B ∧ dist E B = dist A B ∧
      -- right-angled
      ∠ B A D = π / 2 ∧ ∠ A D E = π / 2 ∧ ∠ D E B = π / 2 ∧ ∠ E B A = π / 2

end

/-!
## Propositions 47–48

"The square on a side" is read as a figure (Def. I.22: a quadrilateral that is equilateral and right-angled), and
"equal" as equal area, `area (convexHull ℝ {...})` (the convention for figures from I.35 on). The squares are
quantified over: any square drawn on the segment will do, since all of them have the same area. A square on the
segment `p q` is written with its vertices in order `p q r s`: the sides `q r`, `r s`, `s p` equal `p q`, and the
four angles `∠ s p q`, `∠ p q r`, `∠ q r s`, `∠ r s p` are right. With `p ≠ q` (here guaranteed by the triangle's
affine independence) these conditions single out exactly the two squares on `p q`, one on each side of the line.

The triangle is `a b c` with the right angle (I.47), resp. the angle concluded to be right (I.48), at `a`; the side
subtending it is `b c`.
-/

section

open EuclideanGeometry Real

/-- I.47: In right-angled triangles the square on the side subtending the right angle is equal (in area) to the
squares on the sides containing the right angle. `b c d e` is a square on `b c`, `a b f g` one on `a b`, and
`a c h k` one on `a c`. -/
def Prop47 : Prop :=
  ∀ a b c d e f g h k : Pt,
    AffineIndependent ℝ ![a, b, c] →
    ∠ b a c = π / 2 →
    (dist c d = dist b c ∧ dist d e = dist b c ∧ dist e b = dist b c ∧
      ∠ e b c = π / 2 ∧ ∠ b c d = π / 2 ∧ ∠ c d e = π / 2 ∧ ∠ d e b = π / 2) →
    (dist b f = dist a b ∧ dist f g = dist a b ∧ dist g a = dist a b ∧
      ∠ g a b = π / 2 ∧ ∠ a b f = π / 2 ∧ ∠ b f g = π / 2 ∧ ∠ f g a = π / 2) →
    (dist c h = dist a c ∧ dist h k = dist a c ∧ dist k a = dist a c ∧
      ∠ k a c = π / 2 ∧ ∠ a c h = π / 2 ∧ ∠ c h k = π / 2 ∧ ∠ h k a = π / 2) →
    area (convexHull ℝ {b, c, d, e}) =
      area (convexHull ℝ {a, b, f, g}) + area (convexHull ℝ {a, c, h, k})

/-- I.48: If in a triangle the square on one of the sides (`b c`) is equal (in area) to the squares on the remaining
two sides (`a b`, `a c`), the angle contained by those two sides (at `a`) is right. The squares are as in `Prop47`. -/
def Prop48 : Prop :=
  ∀ a b c d e f g h k : Pt,
    AffineIndependent ℝ ![a, b, c] →
    (dist c d = dist b c ∧ dist d e = dist b c ∧ dist e b = dist b c ∧
      ∠ e b c = π / 2 ∧ ∠ b c d = π / 2 ∧ ∠ c d e = π / 2 ∧ ∠ d e b = π / 2) →
    (dist b f = dist a b ∧ dist f g = dist a b ∧ dist g a = dist a b ∧
      ∠ g a b = π / 2 ∧ ∠ a b f = π / 2 ∧ ∠ b f g = π / 2 ∧ ∠ f g a = π / 2) →
    (dist c h = dist a c ∧ dist h k = dist a c ∧ dist k a = dist a c ∧
      ∠ k a c = π / 2 ∧ ∠ a c h = π / 2 ∧ ∠ c h k = π / 2 ∧ ∠ h k a = π / 2) →
    area (convexHull ℝ {b, c, d, e}) =
      area (convexHull ℝ {a, b, f, g}) + area (convexHull ℝ {a, c, h, k}) →
    ∠ b a c = π / 2

end

end OldestOpen.Euclid.BookI.Alt

/-!
# The equivalence proofs

Each section proves `<Name>_equiv` for the statements of the corresponding section above. Helper lemmas
are private or live in a namespace `OldestOpen.Euclid.BookI.Fidelity.<propositions>` (`Fidelity.Prop01to04`, …).
-/

/-!
## Definition 17
-/

section

namespace OldestOpen.Euclid.BookI.Fidelity.Def17

open EuclideanGeometry

/-! #### Definition 17

Both statements quantify over the same objects (centre `c`, radius `r`, diameter ends `p`, `q`, and a point naming a
side of the line), with the same hypotheses (`0 < r`, `dist p c = r`, `dist q c = r`, `Sbtw ℝ p c q`, the side point
off the line `pq`) and the same conclusion (equal areas of the same-side and opposite-side parts of the closed disc).
They differ only in the order of the quantifiers (`∀ c p q r, 0 < r → …` versus `∀ c r, 0 < r → ∀ p q, …`) and in
the names of bound variables (`a`, `x` versus `x`, `y`). We first show that the body (hypotheses and conclusion) is
literally the same proposition for every input, then permute the quantifiers. -/

/-- The common body of Def. 17: for a given centre, radius, diameter ends and side point, the hypotheses and the
conclusion. -/
def def17Body (c p q : Pt) (r : ℝ) (a : Pt) : Prop :=
  dist p c = r → dist q c = r → Sbtw ℝ p c q → a ∉ line[ℝ, p, q] →
    area {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SSameSide x a} =
      area {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SOppSide x a}

/-- For every input, the main statement's body (after `0 < r`) is `def17Body`. -/
theorem def17_main_body (c p q : Pt) (r : ℝ) :
    (dist p c = r → dist q c = r → Sbtw ℝ p c q →
      ∀ a : Pt, a ∉ line[ℝ, p, q] →
        area {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SSameSide x a} =
        area {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SOppSide x a}) ↔
      ∀ a : Pt, def17Body c p q r a :=
  ⟨fun h a h1 h2 h3 h4 => h h1 h2 h3 a h4, fun h h1 h2 h3 a h4 => h a h1 h2 h3 h4⟩

/-- For every input, the second statement's body (after `0 < r` and `p q`) is `def17Body`; the bound names `x`, `y`
are the main statement's `a`, `x`, so the conclusions agree syntactically (`Iff.rfl` on each instance). -/
theorem def17_alt_body (c p q : Pt) (r : ℝ) :
    (dist p c = r → dist q c = r → Sbtw ℝ p c q →
      ∀ x : Pt, x ∉ line[ℝ, p, q] →
        area {y | y ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SSameSide y x} =
          area {y | y ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SOppSide y x}) ↔
      ∀ a : Pt, def17Body c p q r a :=
  ⟨fun h a h1 h2 h3 h4 => h h1 h2 h3 a h4, fun h h1 h2 h3 a h4 => h a h1 h2 h3 h4⟩

end OldestOpen.Euclid.BookI.Fidelity.Def17

namespace OldestOpen.Euclid.BookI

open Fidelity.Def17 in
/-- Def. 17: the two formalizations say the same thing. Both reduce, for every centre `c`, radius `r > 0` and
diameter ends `p`, `q`, to the same body `def17Body`; the only remaining difference is the order of `∀ p q` and
`∀ r, 0 < r`, which is swapped. -/
theorem Def17_equiv : OldestOpen.Euclid.BookI.Def17 ↔ OldestOpen.Euclid.BookI.Alt.Def17 := by
  unfold OldestOpen.Euclid.BookI.Def17 OldestOpen.Euclid.BookI.Alt.Def17
  constructor
  · intro h c r hr p q
    exact (def17_alt_body c p q r).2 ((def17_main_body c p q r).1 (h c p q r hr))
  · intro h c p q r hr
    exact (def17_main_body c p q r).2 ((def17_alt_body c p q r).1 (h c r hr p q))

end OldestOpen.Euclid.BookI

end

/-!
## Postulates 1–5

Each `_equiv` theorem transforms one statement into the other, never proving either side true.
-/

section

namespace OldestOpen.Euclid.BookI

open EuclideanGeometry Real

/-- `euclid-i-post-1`: the two definitions are identical up to the names of bound variables. -/
theorem Post1_equiv : OldestOpen.Euclid.BookI.Post1 ↔ OldestOpen.Euclid.BookI.Alt.Post1 := Iff.rfl

/-- `euclid-i-post-2`: the two definitions are identical up to the names of bound variables. -/
theorem Post2_equiv : OldestOpen.Euclid.BookI.Post2 ↔ OldestOpen.Euclid.BookI.Alt.Post2 := Iff.rfl

/-- A circle of positive radius in the plane determines its centre and its radius. -/
private lemma sphere_eq_sphere_iff {c O P : Pt} {s : ℝ} (hOP : O ≠ P) :
    Metric.sphere c s = Metric.sphere O (dist P O) ↔ c = O ∧ s = dist P O := by
  constructor
  · intro h
    have hmem : ∀ Z : Pt, dist Z O = dist P O → dist Z c = s := by
      intro Z hZ
      have hZ' : Z ∈ Metric.sphere O (dist P O) := hZ
      rw [← h] at hZ'
      exact hZ'
    have ht : 0 < dist P O := dist_pos.2 hOP.symm
    have hcO : c = O := by
      by_contra hne
      have hd : 0 < dist O c := dist_pos.2 (Ne.symm hne)
      obtain ⟨k, hk_def⟩ : ∃ k : ℝ, k = dist P O / dist O c := ⟨_, rfl⟩
      have hk : 0 < k := hk_def ▸ div_pos ht hd
      have e1 : O + k • (O - c) - c = (1 + k) • (O - c) := by module
      have e2 : O - k • (O - c) - c = (1 - k) • (O - c) := by module
      have h1 := hmem (O + k • (O - c)) (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk,
          ← dist_eq_norm, hk_def, div_mul_cancel₀ _ hd.ne'])
      have h2 := hmem (O - k • (O - c)) (by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hk,
          ← dist_eq_norm, hk_def, div_mul_cancel₀ _ hd.ne'])
      rw [dist_eq_norm, e1, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← dist_eq_norm] at h1
      rw [dist_eq_norm, e2, norm_smul, Real.norm_eq_abs, ← dist_eq_norm] at h2
      have hlt : |1 - k| < 1 + k := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
      have := mul_lt_mul_of_pos_right hlt hd
      linarith
    subst hcO
    exact ⟨rfl, (hmem P rfl).symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `euclid-i-post-3`: for each `O ≠ P` and the same witnesses `c`, `r` (the alternative's `c`, `p`), the main
statement's equality of circles `sphere c (rc) = sphere O (PO)` is rewritten by `sphere_eq_sphere_iff` into the
alternative's `c = O ∧ rc = PO`; the constructibility conditions are the same. -/
theorem Post3_equiv : OldestOpen.Euclid.BookI.Post3 ↔ OldestOpen.Euclid.BookI.Alt.Post3 := by
  unfold Post3 Alt.Post3
  refine forall₂_congr fun O P => imp_congr_right fun hOP => exists₂_congr fun c r => ?_
  rw [sphere_eq_sphere_iff hOP]

/-- The two set-ups of a right angle (Def. 10) agree: if `B` is strictly between `X` and `Y` and the adjacent angles
`XBA`, `ABY` are equal, then "`A` is off the line `XY`" (main) and "`A ≠ B`" (alternative) say the same. If `A`
were on the line and not `B`, the angle `XBA` would be `0` or `π`, and the two adjacent angles, which add up to `π`,
could not be equal. -/
private lemma right_angle_setup_iff {X B Y A : Pt} (hXBY : Sbtw ℝ X B Y) (hang : ∠ X B A = ∠ A B Y) :
    A ∉ line[ℝ, X, Y] ↔ A ≠ B := by
  have hB : B ∈ line[ℝ, X, Y] := hXBY.wbtw.mem_affineSpan
  constructor
  · rintro hA rfl
    exact hA hB
  · intro hAB hA
    have hX : X ∈ line[ℝ, X, Y] := left_mem_affineSpan_pair ℝ X Y
    have hcol : Collinear ℝ ({X, B, A} : Set Pt) := collinear_triple_of_mem_affineSpan_pair hX hB hA
    have hsum := angle_add_angle_eq_pi_of_angle_eq_pi A hXBY.angle₁₂₃_eq_pi
    rw [angle_comm A B X, ← hang] at hsum
    rcases collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.1 hcol with h | h | h | h
    · exact hXBY.left_ne h
    · exact hAB h
    · rw [h] at hsum; linarith [pi_pos]
    · rw [h] at hsum; linarith [pi_pos]

/-- `euclid-i-post-4`: same eight points (main `X B Y A` is the alternative's `a b d c`), same betweenness and
equal-adjacent-angles hypotheses, same conclusion; the remaining hypotheses agree pointwise by
`right_angle_setup_iff`. -/
theorem Post4_equiv : OldestOpen.Euclid.BookI.Post4 ↔ OldestOpen.Euclid.BookI.Alt.Post4 := by
  unfold Post4 Alt.Post4
  constructor
  · intro h a b c d a' b' c' d' h1 h2 h3 h1' h2' h3'
    exact h a b d c a' b' d' c' h1 ((right_angle_setup_iff h1 h3).2 h2) h3
      h1' ((right_angle_setup_iff h1' h3').2 h2') h3'
  · intro h X B Y A X' B' Y' A' h1 h2 h3 h1' h2' h3'
    exact h X B A Y X' B' A' Y' h1 ((right_angle_setup_iff h1 h3).1 h2) h3
      h1' ((right_angle_setup_iff h1' h3').1 h2') h3'

/-- `euclid-i-post-5`: the same statement with the points renamed (main `P Q A B` is the alternative's `b c a d`);
only the order of the universal quantifiers differs. -/
theorem Post5_equiv : OldestOpen.Euclid.BookI.Post5 ↔ OldestOpen.Euclid.BookI.Alt.Post5 := by
  unfold Post5 Alt.Post5
  exact ⟨fun h a b c d => h b c a d, fun h P Q A B => h A P Q B⟩

end OldestOpen.Euclid.BookI

end

/-!
## Common Notions 1–9

Each pair is proved equivalent, `CommonNotionN_equiv : CommonNotionN ↔ Alt.CommonNotionN`, for N = 1, …, 9. Every
proof transforms one statement into the other; none proves either statement. The two formalizations quantify over
the same magnitudes (straight lines with distinct ends, straight lines taken together, rectilineal angles, angles
taken together, rectilineal figures) but encode them differently, and the proofs translate between the encodings:

- rectilineal figures: a nonempty list of triangles `(a, b, c)` (main) against a nonempty finite set of
  triangles `Fin 3 → Pt` (alternative) give the same sets (`fig_iff`);
- figures that do not overlap: `area (S ∩ T) = 0` (main) against `Disjoint (interior S) (interior T)`
  (alternative); for rectilineal figures these agree (`fig_overlap_iff`): the part of a figure off its interior has
  zero area, and a nonempty open set has positive area;
- lines or angles taken together: lists joined by `++` (main) against multisets added by `+` (alternative);
  every multiset is a list up to order, and the sums agree (`together3_iff`, `together4_iff`, `together2_iff`);
- angles: the same clause with the bound points renamed and reordered (C.N. 2, 3, 4);
- "half": `2 * x = y` (main) against `x = y / 2` (alternative) (C.N. 6);
- coinciding (C.N. 7): `∀ f, … →` against `(∃ f, …) →`; `segment` against `affineSegment`; `f A` a positive
  multiple along the arm (main) against `SameRay` (alternative), which agree for nonzero vectors;
- parts (C.N. 8): `segment` against `affineSegment`;
- a space (C.N. 9): `∀ U, … → ¬ frontier U ⊆ …` against `¬ ∃ U, … ∧ frontier U ⊆ …`.
-/

section

/-! ### The equivalences -/

namespace OldestOpen.Euclid.BookI

open EuclideanGeometry MeasureTheory

/-! #### Rectilineal figures -/

private lemma range_three (a b c : Pt) : Set.range ![a, b, c] = {a, b, c} := by
  rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]

private lemma vec_three (u : Fin 3 → Pt) : ![u 0, u 1, u 2] = u := by
  ext1 i
  fin_cases i <;> rfl

private lemma range_fin3 (u : Fin 3 → Pt) : Set.range u = {u 0, u 1, u 2} :=
  calc Set.range u = Set.range ![u 0, u 1, u 2] := by rw [vec_three]
    _ = {u 0, u 1, u 2} := range_three _ _ _

/-- The main statement's rectilineal figures (a nonempty list of triangles) are the alternative's (a nonempty finite
set of triangles). -/
private lemma fig_iff (X : Set Pt) : RectilinealFigure X ↔ Alt.CommonNotionFigure X := by
  classical
  constructor
  · rintro ⟨L, hL, hai, rfl⟩
    refine ⟨(L.map fun t => ![t.1, t.2.1, t.2.2]).toFinset, ?_, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil L hL
      exact ⟨_, List.mem_toFinset.mpr (List.mem_map_of_mem ht)⟩
    · intro u hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      exact hai t ht
    · ext x
      simp only [Set.mem_iUnion₂]
      constructor
      · rintro ⟨t, ht, hx⟩
        refine ⟨_, List.mem_toFinset.mpr (List.mem_map_of_mem ht), ?_⟩
        rwa [range_three]
      · rintro ⟨u, hu, hx⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
        refine ⟨t, ht, ?_⟩
        rwa [range_three] at hx
  · rintro ⟨T, ⟨u₀, hu₀⟩, hai, rfl⟩
    refine ⟨T.toList.map fun u => (u 0, u 1, u 2), ?_, ?_, ?_⟩
    · exact List.ne_nil_of_mem (List.mem_map_of_mem (Finset.mem_toList.mpr hu₀))
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      change AffineIndependent ℝ ![u 0, u 1, u 2]
      rw [vec_three]
      exact hai u (Finset.mem_toList.mp hu)
    · ext x
      simp only [Set.mem_iUnion₂]
      constructor
      · rintro ⟨u, hu, hx⟩
        refine ⟨(u 0, u 1, u 2), List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩, ?_⟩
        rw [range_fin3] at hx
        exact hx
      · rintro ⟨t, ht, hx⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        refine ⟨u, Finset.mem_toList.mp hu, ?_⟩
        rw [range_fin3]
        exact hx

/-- A rectilinear figure is compact. -/
private lemma fig_isCompact {X : Set Pt} (h : Alt.CommonNotionFigure X) : IsCompact X := by
  obtain ⟨T, _, _, rfl⟩ := h
  exact T.isCompact_biUnion fun t _ => (Set.finite_range t).isCompact_convexHull (𝕜 := ℝ)

/-- A rectilinear figure is bounded. -/
private lemma fig_bounded {X : Set Pt} (h : Alt.CommonNotionFigure X) : Bornology.IsBounded X :=
  (fig_isCompact h).isBounded

/-- The points of a rectilinear figure not in its interior have zero area: each lies on the boundary of one of
its triangles, and the boundary of a convex set has measure zero. -/
private lemma fig_rim_null {X : Set Pt} (h : Alt.CommonNotionFigure X) : volume (X \ interior X) = 0 := by
  obtain ⟨T, _, _, rfl⟩ := h
  refine measure_mono_null (t := ⋃ t ∈ T, frontier (convexHull ℝ (Set.range t))) ?_
    ((measure_biUnion_null_iff T.countable_toSet).2 fun t _ =>
      (convex_convexHull ℝ (Set.range t)).addHaar_frontier volume)
  rintro x ⟨hx, hxi⟩
  simp only [Set.mem_iUnion] at hx ⊢
  obtain ⟨t, ht, hxt⟩ := hx
  refine ⟨t, ht, subset_closure hxt, fun hint => hxi ?_⟩
  exact interior_mono (Set.subset_iUnion₂ (s := fun t (_ : t ∈ T) => convexHull ℝ (Set.range t)) t ht) hint

/-- Two rectilinear figures with disjoint interiors overlap in a set of zero area. -/
private lemma fig_inter_null {A B : Set Pt} (hA : Alt.CommonNotionFigure A) (hB : Alt.CommonNotionFigure B)
    (h : Disjoint (interior A) (interior B)) : volume (A ∩ B) = 0 := by
  refine measure_mono_null ?_ (measure_union_null (fig_rim_null hA) (fig_rim_null hB))
  rintro x ⟨hxA, hxB⟩
  by_cases hA' : x ∈ interior A
  · exact Or.inr ⟨hxB, fun hB' => Set.disjoint_left.mp h hA' hB'⟩
  · exact Or.inl ⟨hxA, hA'⟩

/-- For rectilinear figures, overlapping in zero area is having disjoint interiors. -/
private lemma fig_overlap_iff {A B : Set Pt} (hA : Alt.CommonNotionFigure A) (hB : Alt.CommonNotionFigure B) :
    area (A ∩ B) = 0 ↔ Disjoint (interior A) (interior B) := by
  refine ⟨fun h0 => ?_, fun h => by simp [area, fig_inter_null hA hB h]⟩
  have hfin : volume (A ∩ B) ≠ ⊤ := ((fig_bounded hA).subset Set.inter_subset_left).measure_lt_top.ne
  have hvol : volume (A ∩ B) = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with h | h
    · exact h
    · exact absurd h hfin
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hpos :=
    (isOpen_interior.inter isOpen_interior).measure_pos volume (Set.ne_empty_iff_nonempty.mp hne)
  exact hpos.ne' (measure_mono_null (Set.inter_subset_inter interior_subset interior_subset) hvol)

/-- The figure clauses of C.N. 2, 3, 4: "not overlapping" read either way. -/
private lemma overlap4_iff (Q : Set Pt → Set Pt → Set Pt → Set Pt → Prop) :
    (∀ S₁ T₁ S₂ T₂ : Set Pt, Alt.CommonNotionFigure S₁ → Alt.CommonNotionFigure T₁ →
      Alt.CommonNotionFigure S₂ → Alt.CommonNotionFigure T₂ →
      area (S₁ ∩ T₁) = 0 → area (S₂ ∩ T₂) = 0 → Q S₁ T₁ S₂ T₂) ↔
    (∀ A B A' B' : Set Pt, Alt.CommonNotionFigure A → Alt.CommonNotionFigure B →
      Alt.CommonNotionFigure A' → Alt.CommonNotionFigure B' →
      Disjoint (interior A) (interior B) → Disjoint (interior A') (interior B') → Q A B A' B') :=
  forall₄_congr fun _ _ _ _ => imp_congr_right fun h1 => imp_congr_right fun h2 => imp_congr_right fun h3 =>
    imp_congr_right fun h4 => imp_congr (fig_overlap_iff h1 h2) (imp_congr (fig_overlap_iff h3 h4) Iff.rfl)

/-! #### Lines and angles taken together: lists against multisets -/

section Together

variable {α : Type*} (P : α → Prop) (g : α → ℝ)

private lemma good_coe (L : List α) :
    ((L : Multiset α) ≠ 0 ∧ ∀ t ∈ (L : Multiset α), P t) ↔ (L ≠ [] ∧ ∀ t ∈ L, P t) := by
  simp only [ne_eq, Multiset.coe_eq_zero, Multiset.mem_coe]

private lemma sum_coe' (L : List α) : ((L : Multiset α).map g).sum = (L.map g).sum := by
  rw [Multiset.map_coe, Multiset.sum_coe]

private lemma exists_list (X : Multiset α) : ∃ L : List α, (L : Multiset α) = X :=
  ⟨X.toList, Multiset.coe_toList X⟩

/-- Three magnitudes taken together (C.N. 1, 5, 6). -/
private lemma together3_iff (R : ℝ → ℝ → ℝ → Prop) :
    (∀ L M N : List α, (L ≠ [] ∧ ∀ t ∈ L, P t) → (M ≠ [] ∧ ∀ t ∈ M, P t) → (N ≠ [] ∧ ∀ t ∈ N, P t) →
      R (L.map g).sum (M.map g).sum (N.map g).sum) ↔
    (∀ X Y Z : Multiset α, (X ≠ 0 ∧ ∀ t ∈ X, P t) → (Y ≠ 0 ∧ ∀ t ∈ Y, P t) → (Z ≠ 0 ∧ ∀ t ∈ Z, P t) →
      R (X.map g).sum (Y.map g).sum (Z.map g).sum) := by
  constructor
  · intro h X Y Z hX hY hZ
    obtain ⟨L, rfl⟩ := exists_list X
    obtain ⟨M, rfl⟩ := exists_list Y
    obtain ⟨N, rfl⟩ := exists_list Z
    rw [good_coe] at hX hY hZ
    rw [sum_coe', sum_coe', sum_coe']
    exact h L M N hX hY hZ
  · intro h L M N hL hM hN
    have k := h L M N ((good_coe P L).2 hL) ((good_coe P M).2 hM) ((good_coe P N).2 hN)
    rwa [sum_coe', sum_coe', sum_coe'] at k

/-- Two pairs of magnitudes taken together and the wholes they make (C.N. 2, 3, 4). -/
private lemma together4_iff (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) :
    (∀ L₁ L₂ M₁ M₂ : List α, (L₁ ≠ [] ∧ ∀ t ∈ L₁, P t) → (L₂ ≠ [] ∧ ∀ t ∈ L₂, P t) →
      (M₁ ≠ [] ∧ ∀ t ∈ M₁, P t) → (M₂ ≠ [] ∧ ∀ t ∈ M₂, P t) →
      R (L₁.map g).sum (L₂.map g).sum (M₁.map g).sum (M₂.map g).sum ((L₁ ++ L₂).map g).sum
        ((M₁ ++ M₂).map g).sum) ↔
    (∀ X Y X' Y' : Multiset α, (X ≠ 0 ∧ ∀ t ∈ X, P t) → (Y ≠ 0 ∧ ∀ t ∈ Y, P t) →
      (X' ≠ 0 ∧ ∀ t ∈ X', P t) → (Y' ≠ 0 ∧ ∀ t ∈ Y', P t) →
      R (X.map g).sum (Y.map g).sum (X'.map g).sum (Y'.map g).sum ((X + Y).map g).sum
        ((X' + Y').map g).sum) := by
  constructor
  · intro h X Y X' Y' hX hY hX' hY'
    obtain ⟨L₁, rfl⟩ := exists_list X
    obtain ⟨L₂, rfl⟩ := exists_list Y
    obtain ⟨M₁, rfl⟩ := exists_list X'
    obtain ⟨M₂, rfl⟩ := exists_list Y'
    rw [good_coe] at hX hY hX' hY'
    rw [Multiset.coe_add, Multiset.coe_add, sum_coe', sum_coe', sum_coe', sum_coe', sum_coe', sum_coe']
    exact h L₁ L₂ M₁ M₂ hX hY hX' hY'
  · intro h L₁ L₂ M₁ M₂ h₁ h₂ h₃ h₄
    have k := h L₁ L₂ M₁ M₂ ((good_coe P L₁).2 h₁) ((good_coe P L₂).2 h₂) ((good_coe P M₁).2 h₃)
      ((good_coe P M₂).2 h₄)
    rwa [Multiset.coe_add, Multiset.coe_add, sum_coe', sum_coe', sum_coe', sum_coe', sum_coe', sum_coe'] at k

/-- A magnitude taken together and a whole containing it (C.N. 8). -/
private lemma together2_iff (R : ℝ → ℝ → Prop) :
    (∀ L L' : List α, (L ≠ [] ∧ ∀ t ∈ L, P t) → (L' ≠ [] ∧ ∀ t ∈ L', P t) →
      R (L.map g).sum ((L ++ L').map g).sum) ↔
    (∀ X Y : Multiset α, (X ≠ 0 ∧ ∀ t ∈ X, P t) → (Y ≠ 0 ∧ ∀ t ∈ Y, P t) →
      R (X.map g).sum ((X + Y).map g).sum) := by
  constructor
  · intro h X Y hX hY
    obtain ⟨L, rfl⟩ := exists_list X
    obtain ⟨L', rfl⟩ := exists_list Y
    rw [good_coe] at hX hY
    rw [Multiset.coe_add, sum_coe', sum_coe']
    exact h L L' hX hY
  · intro h L L' hL hL'
    have k := h L L' ((good_coe P L).2 hL) ((good_coe P L').2 hL')
    rwa [Multiset.coe_add, sum_coe', sum_coe'] at k

end Together

/-- A straight line's ends are distinct; its length. -/
private abbrev lineOk : Pt × Pt → Prop := fun s => s.1 ≠ s.2
private noncomputable abbrev lineLen : Pt × Pt → ℝ := fun s => dist s.1 s.2
/-- An angle's points are affinely independent; its measure. -/
private abbrev angleOk : Pt × Pt × Pt → Prop := fun t => AffineIndependent ℝ ![t.1, t.2.1, t.2.2]
private noncomputable abbrev angleMeas : Pt × Pt × Pt → ℝ := fun t => ∠ t.1 t.2.1 t.2.2

/-- The first two points of an affinely independent triple are distinct. -/
private lemma ai_ne01 {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : a ≠ b := by
  simpa using h.injective.ne (show (0 : Fin 3) ≠ 1 by decide)

/-- The last two points of an affinely independent triple are distinct. -/
private lemma ai_ne21 {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : c ≠ b := by
  simpa using h.injective.ne (show (2 : Fin 3) ≠ 1 by decide)

/-! #### The nine equivalences -/

/-- C.N. 1. Single lines and angles: the same clauses. Lines and angles taken together: lists against multisets.
Figures: lists against finite sets of triangles. -/
theorem CommonNotion1_equiv :
    OldestOpen.Euclid.BookI.CommonNotion1 ↔ OldestOpen.Euclid.BookI.Alt.CommonNotion1 := by
  unfold OldestOpen.Euclid.BookI.CommonNotion1 OldestOpen.Euclid.BookI.Alt.CommonNotion1
  simp only [fig_iff]
  exact and_congr Iff.rfl <| and_congr (together3_iff lineOk lineLen fun x y z => x = z → y = z → x = y) <|
    and_congr Iff.rfl <| and_congr (together3_iff angleOk angleMeas fun x y z => x = z → y = z → x = y) Iff.rfl

/-- C.N. 2. Lengths: the same clause. Angles: the same clause, bound points renamed and reordered. Lines and angles
taken together: lists against multisets. Figures: "not overlapping" as zero-area overlap against disjoint
interiors. -/
theorem CommonNotion2_equiv :
    OldestOpen.Euclid.BookI.CommonNotion2 ↔ OldestOpen.Euclid.BookI.Alt.CommonNotion2 := by
  unfold OldestOpen.Euclid.BookI.CommonNotion2 OldestOpen.Euclid.BookI.Alt.CommonNotion2
  simp only [fig_iff]
  refine and_congr Iff.rfl <|
    and_congr (together4_iff lineOk lineLen fun a b c d e f => a = c → b = d → e = f) <|
    and_congr ⟨fun h a b c d a' b' c' d' => h a b d c a' b' d' c',
      fun h A B C X D E F Y => h A B X C D E Y F⟩ <|
    and_congr (together4_iff angleOk angleMeas fun a b c d e f => a = c → b = d → e = f) ?_
  exact overlap4_iff fun A B A' B' => area A = area A' → area B = area B' → area (A ∪ B) = area (A' ∪ B')

/-- C.N. 3. As C.N. 2; the whole is made of the part taken away and the remainder. -/
theorem CommonNotion3_equiv :
    OldestOpen.Euclid.BookI.CommonNotion3 ↔ OldestOpen.Euclid.BookI.Alt.CommonNotion3 := by
  unfold OldestOpen.Euclid.BookI.CommonNotion3 OldestOpen.Euclid.BookI.Alt.CommonNotion3
  simp only [fig_iff]
  refine and_congr Iff.rfl <|
    and_congr (together4_iff lineOk lineLen fun a b c d e f => e = f → a = c → b = d) <|
    and_congr ⟨fun h a b c d a' b' c' d' => h a b d c a' b' d' c',
      fun h A B C X D E F Y => h A B X C D E Y F⟩ <|
    and_congr (together4_iff angleOk angleMeas fun a b c d e f => e = f → a = c → b = d) ?_
  exact overlap4_iff fun A B A' B' => area (A ∪ B) = area (A' ∪ B') → area A = area A' → area B = area B'

/-- C.N. 4. As C.N. 2, with the first parts and the wholes unequal. -/
theorem CommonNotion4_equiv :
    OldestOpen.Euclid.BookI.CommonNotion4 ↔ OldestOpen.Euclid.BookI.Alt.CommonNotion4 := by
  unfold OldestOpen.Euclid.BookI.CommonNotion4 OldestOpen.Euclid.BookI.Alt.CommonNotion4
  simp only [fig_iff]
  refine and_congr Iff.rfl <|
    and_congr (together4_iff lineOk lineLen fun a b c d e f => a ≠ c → b = d → e ≠ f) <|
    and_congr ⟨fun h a b c d a' b' c' d' => h a b d c a' b' d' c',
      fun h A B C X D E F Y => h A B X C D E Y F⟩ <|
    and_congr (together4_iff angleOk angleMeas fun a b c d e f => a ≠ c → b = d → e ≠ f) ?_
  exact overlap4_iff fun A B A' B' => area A ≠ area A' → area B = area B' → area (A ∪ B) ≠ area (A' ∪ B')

/-- C.N. 5. As C.N. 1. -/
theorem CommonNotion5_equiv :
    OldestOpen.Euclid.BookI.CommonNotion5 ↔ OldestOpen.Euclid.BookI.Alt.CommonNotion5 := by
  unfold OldestOpen.Euclid.BookI.CommonNotion5 OldestOpen.Euclid.BookI.Alt.CommonNotion5
  simp only [fig_iff]
  exact and_congr Iff.rfl <|
    and_congr (together3_iff lineOk lineLen fun x y z => x = 2 * z → y = 2 * z → x = y) <|
    and_congr Iff.rfl <|
    and_congr (together3_iff angleOk angleMeas fun x y z => x = 2 * z → y = 2 * z → x = y) Iff.rfl

private lemma half_iff (x y : ℝ) : 2 * x = y ↔ x = y / 2 := by
  constructor <;> intro h <;> linarith

/-- C.N. 6. As C.N. 1; "half" is `2 * x = y` in the main statement and `x = y / 2` in the alternative. -/
theorem CommonNotion6_equiv :
    OldestOpen.Euclid.BookI.CommonNotion6 ↔ OldestOpen.Euclid.BookI.Alt.CommonNotion6 := by
  unfold OldestOpen.Euclid.BookI.CommonNotion6 OldestOpen.Euclid.BookI.Alt.CommonNotion6
  simp only [fig_iff, half_iff]
  exact and_congr Iff.rfl <|
    and_congr (together3_iff lineOk lineLen fun x y z => x = z / 2 → y = z / 2 → x = y) <|
    and_congr Iff.rfl <|
    and_congr (together3_iff angleOk angleMeas fun x y z => x = z / 2 → y = z / 2 → x = y) Iff.rfl

/-- C.N. 7. The same superpositions: `∀ f` against `∃ f`, `segment` against `affineSegment`, and for the arms of
an angle a positive multiple against `SameRay` (the same for nonzero vectors; the arms are nonzero because the
angle's points are affinely independent). -/
theorem CommonNotion7_equiv :
    OldestOpen.Euclid.BookI.CommonNotion7 ↔ OldestOpen.Euclid.BookI.Alt.CommonNotion7 := by
  unfold OldestOpen.Euclid.BookI.CommonNotion7 OldestOpen.Euclid.BookI.Alt.CommonNotion7
  simp only [fig_iff]
  refine and_congr ⟨?_, ?_⟩ (and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
  · rintro hL a b a' b' h h' ⟨f, hf⟩
    rw [affineSegment_eq_segment, affineSegment_eq_segment] at hf
    exact hL f a b a' b' h h' hf
  · intro hL f A B C D h h' hf
    exact hL A B C D h h' ⟨f, by rwa [affineSegment_eq_segment, affineSegment_eq_segment]⟩
  · rintro hA a b c a' b' c' h h' ⟨f, hb, ha, hc⟩
    have hfa : f a -ᵥ b' ≠ 0 := by
      rw [vsub_ne_zero, ← hb]
      exact f.injective.ne (ai_ne01 h)
    have hfc : f c -ᵥ b' ≠ 0 := by
      rw [vsub_ne_zero, ← hb]
      exact f.injective.ne (ai_ne21 h)
    exact hA f a b c a' b' c' h h' hb (ha.exists_pos_right hfa (vsub_ne_zero.mpr (ai_ne01 h')))
      (hc.exists_pos_right hfc (vsub_ne_zero.mpr (ai_ne21 h')))
  · rintro hA f A B C D E F h h' hB ⟨t, ht, hfA⟩ ⟨s, hs, hfC⟩
    refine hA A B C D E F h h' ⟨f, hB, ?_, ?_⟩
    · rw [hfA]
      exact SameRay.sameRay_pos_smul_left _ ht
    · rw [hfC]
      exact SameRay.sameRay_pos_smul_left _ hs
  · rintro hF X X' hX hX' ⟨f, hf⟩
    exact hF f X X' hX hX' hf
  · intro hF f S T hS hT hf
    exact hF S T hS hT ⟨f, hf⟩

/-- C.N. 8. Lengths and angles: the same clauses (`segment` against `affineSegment`). Lines and angles taken
together: lists against multisets. Figures: lists against finite sets of triangles. -/
theorem CommonNotion8_equiv :
    OldestOpen.Euclid.BookI.CommonNotion8 ↔ OldestOpen.Euclid.BookI.Alt.CommonNotion8 := by
  unfold OldestOpen.Euclid.BookI.CommonNotion8 OldestOpen.Euclid.BookI.Alt.CommonNotion8
  simp only [fig_iff, affineSegment_eq_segment]
  exact and_congr Iff.rfl <| and_congr (together2_iff lineOk lineLen fun x y => x < y) <|
    and_congr Iff.rfl <| and_congr (together2_iff angleOk angleMeas fun x y => x < y) Iff.rfl

/-- C.N. 9. `∀ U, … → ¬ frontier U ⊆ …` against `¬ ∃ U, … ∧ frontier U ⊆ …`. -/
theorem CommonNotion9_equiv :
    OldestOpen.Euclid.BookI.CommonNotion9 ↔ OldestOpen.Euclid.BookI.Alt.CommonNotion9 := by
  unfold OldestOpen.Euclid.BookI.CommonNotion9 OldestOpen.Euclid.BookI.Alt.CommonNotion9
  refine forall₄_congr fun a b c d => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  constructor
  · rintro h ⟨U, hU, hne, hb, hf⟩
    exact h U hU hne hb hf
  · intro h U hU hne hb hf
    exact h ⟨U, hU, hne, hb, hf⟩

end OldestOpen.Euclid.BookI

end

/-!
## Propositions 1–4

Each pair is proved equivalent by transforming one statement into the other. No proof uses the
truth of either statement.
-/

section

namespace OldestOpen.Euclid.BookI.Fidelity.Prop01to04

open EuclideanGeometry

/-- I.1: the main file's "equilateral" (`AB = BC = CA`) and Alt's (`CA = AB`, `CB = AB`) agree for all points. -/
theorem equilateral_iff (A B C : Pt) :
    (dist A B = dist B C ∧ dist B C = dist C A) ↔ (dist C A = dist A B ∧ dist C B = dist A B) := by
  rw [dist_comm C B]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2.symm.trans h1.symm, h1.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2.symm, h2.trans h1.symm⟩

/-- I.3: given the shared hypotheses and the shared conclusion `AE = C₁C₂`, "`E` on the segment `AB`" (main) and
"`E` strictly between `A` and `B`" (Alt) agree for every `E`. -/
theorem wbtw_iff_sbtw {A B C₁ C₂ E : Pt} (hC : C₁ ≠ C₂) (hlt : dist C₁ C₂ < dist A B)
    (hAE : dist A E = dist C₁ C₂) : Wbtw ℝ A E B ↔ Sbtw ℝ A E B := by
  have hEA : E ≠ A := by
    rintro rfl
    rw [dist_self] at hAE
    exact hC (dist_eq_zero.1 hAE.symm)
  have hEB : E ≠ B := by
    rintro rfl
    rw [hAE] at hlt
    exact lt_irrefl _ hlt
  exact ⟨fun h => ⟨h, hEA, hEB⟩, fun h => h.wbtw⟩

end OldestOpen.Euclid.BookI.Fidelity.Prop01to04

namespace OldestOpen.Euclid.BookI

open EuclideanGeometry Fidelity.Prop01to04

/-- I.1: the same statement, with "equilateral" written two ways (`equilateral_iff`). -/
theorem Prop01_equiv : OldestOpen.Euclid.BookI.Prop01 ↔ OldestOpen.Euclid.BookI.Alt.Prop01 := by
  unfold Prop01 Alt.Prop01
  refine forall_congr' fun A => forall_congr' fun B => imp_congr_right fun _ => exists_congr fun C => ?_
  rw [equilateral_iff]

/-- I.2: the same definition up to the names of the bound variables. -/
theorem Prop02_equiv : OldestOpen.Euclid.BookI.Prop02 ↔ OldestOpen.Euclid.BookI.Alt.Prop02 := Iff.rfl

/-- I.3: the same statement; under its hypotheses, `Wbtw` and `Sbtw` agree at every candidate point
(`wbtw_iff_sbtw`). -/
theorem Prop03_equiv : OldestOpen.Euclid.BookI.Prop03 ↔ OldestOpen.Euclid.BookI.Alt.Prop03 := by
  unfold Prop03 Alt.Prop03
  refine forall_congr' fun A => forall_congr' fun B => forall_congr' fun C₁ => forall_congr' fun C₂ =>
    imp_congr_right fun _ => imp_congr_right fun hC => imp_congr_right fun hlt => exists_congr fun E => ?_
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hw, hd⟩
    exact ⟨(wbtw_iff_sbtw hC hlt hd).1 hw, hd⟩
  · rintro ⟨hs, hd⟩
    exact ⟨(wbtw_iff_sbtw hC hlt hd).2 hs, hd⟩

/-- I.4: the same definition up to the names of the bound variables. -/
theorem Prop04_equiv : OldestOpen.Euclid.BookI.Prop04 ↔ OldestOpen.Euclid.BookI.Alt.Prop04 := Iff.rfl

end OldestOpen.Euclid.BookI

end

/-!
## Propositions 5–8

Each `_equiv` theorem transforms one statement into the other, never proving either side true.
(`Prop05_def20`, the second reading of the contested I.5, is not an entry statement.)
-/

section

namespace OldestOpen.Euclid.BookI

open EuclideanGeometry AffineSubspace

/-- I.5: the two definitions are identical (same triangle, same hypothesis `ab = ac`, same two conclusions). -/
theorem Prop05_equiv : OldestOpen.Euclid.BookI.Prop05 ↔ OldestOpen.Euclid.BookI.Alt.Prop05 := Iff.rfl

/-- I.6: same triangle, same hypotheses; the conclusions are the same equation written in the two orders. -/
theorem Prop06_equiv : OldestOpen.Euclid.BookI.Prop06 ↔ OldestOpen.Euclid.BookI.Alt.Prop06 := by
  unfold OldestOpen.Euclid.BookI.Prop06 OldestOpen.Euclid.BookI.Alt.Prop06
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact eq_comm

/-- I.7: the main form says any `d` meeting the conditions equals `c`; the alternative says no `d ≠ c` meets them.
The alternative's extra hypothesis `c ∉ line[ℝ, a, b]` is part of `SSameSide c d`, and the distance equations differ
only in argument order. -/
theorem Prop07_equiv : OldestOpen.Euclid.BookI.Prop07 ↔ OldestOpen.Euclid.BookI.Alt.Prop07 := by
  unfold OldestOpen.Euclid.BookI.Prop07 OldestOpen.Euclid.BookI.Alt.Prop07
  constructor
  · rintro h a b c hab _ ⟨d, hdc, hside, hda, hdb⟩
    refine hdc (h a b c d hab hside ?_ ?_).symm
    · rw [dist_comm c a, dist_comm d a]; exact hda.symm
    · rw [dist_comm c b, dist_comm d b]; exact hdb.symm
  · intro h a b c d hab hside hca hcb
    by_contra hcd
    refine h a b c hab hside.2.1 ⟨d, Ne.symm hcd, hside, ?_, ?_⟩
    · rw [dist_comm a d, dist_comm a c]; exact hca.symm
    · rw [dist_comm b d, dist_comm b c]; exact hcb.symm

/-- I.8: the two definitions are identical. -/
theorem Prop08_equiv : OldestOpen.Euclid.BookI.Prop08 ↔ OldestOpen.Euclid.BookI.Alt.Prop08 := Iff.rfl

end OldestOpen.Euclid.BookI

end

/-!
## Propositions 9–12

Each `_equiv` theorem transforms one statement into the other, never proving either side true: the
quantified points and the constructed point are the same, and the conditions that differ are first
shown to agree for every input (`Fidelity.Prop09to12.affineIndependent_swap`,
`Fidelity.Prop09to12.bisect_iff`, `Fidelity.Prop09to12.perp_iff`).
-/

section

namespace OldestOpen.Euclid.BookI

open EuclideanGeometry Real

/-! #### The differing conditions agree for every input -/

namespace Fidelity.Prop09to12

/-- I.9: the two triangle hypotheses agree. Listing the points as `![A, B, C]` or as `![B, A, C]`, both say that the
set `{A, B, C}` is not collinear. -/
theorem affineIndependent_swap (A B C : Pt) :
    AffineIndependent ℝ ![A, B, C] ↔ AffineIndependent ℝ ![B, A, C] := by
  rw [affineIndependent_iff_not_collinear_set, affineIndependent_iff_not_collinear_set, Set.insert_comm]

/-- I.10: for `A ≠ B` the two conditions on the point `D` agree. `D = A` or `D = B` together with `AD = DB` would force
`AB = 0`, so `D` on the closed segment (`Wbtw`) is the same as `D` strictly inside it (`Sbtw`). -/
theorem bisect_iff {A B D : Pt} (hAB : A ≠ B) :
    (Wbtw ℝ A D B ∧ dist A D = dist D B) ↔ (Sbtw ℝ A D B ∧ dist A D = dist D B) := by
  constructor
  · rintro ⟨hw, hd⟩
    refine ⟨⟨hw, ?_, ?_⟩, hd⟩
    · rintro rfl
      rw [dist_self, eq_comm, dist_eq_zero] at hd
      exact hAB hd
    · rintro rfl
      rw [dist_self, dist_eq_zero] at hd
      exact hAB hd
  · rintro ⟨hs, hd⟩
    exact ⟨hs.wbtw, hd⟩

/-- I.11, I.12: for a point `P` of the line through `A ≠ B` and any point `Q`, the two forms of "`PQ` is at right
angles to the line" agree: `Q - P` is orthogonal to the direction `B - A` exactly when `∠ X P Q = π / 2` for every
point `X ≠ P` of the line. -/
theorem perp_iff {A B P Q : Pt} (hAB : A ≠ B) (hP : P ∈ line[ℝ, A, B]) :
    inner ℝ (Q -ᵥ P) (B -ᵥ A) = 0 ↔ ∀ X ∈ line[ℝ, A, B], X ≠ P → ∠ X P Q = π / 2 := by
  constructor
  · intro h X hX _
    have hXP := AffineSubspace.vsub_mem_direction hX hP
    rw [direction_affineSpan, mem_vectorSpan_pair_rev] at hXP
    obtain ⟨r, hr⟩ := hXP
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, ← hr,
      real_inner_smul_left, real_inner_comm, h, mul_zero]
  · intro h
    have hv : B -ᵥ A ≠ 0 := vsub_ne_zero.mpr hAB.symm
    have hdir : B -ᵥ A ∈ (line[ℝ, A, B]).direction :=
      AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ A B) (left_mem_affineSpan_pair ℝ A B)
    have hX : (B -ᵥ A) +ᵥ P ∈ line[ℝ, A, B] := AffineSubspace.vadd_mem_of_mem_direction hdir hP
    have hXP : (B -ᵥ A) +ᵥ P ≠ P := by
      intro he
      have e := vadd_vsub (B -ᵥ A) P
      rw [he, vsub_self] at e
      exact hv e.symm
    have h' := h _ hX hXP
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, vadd_vsub]
      at h'
    rw [real_inner_comm]
    exact h'

end Fidelity.Prop09to12

open Fidelity.Prop09to12

/-! #### The two formalizations say the same thing -/

theorem Prop09_equiv : OldestOpen.Euclid.BookI.Prop09 ↔ OldestOpen.Euclid.BookI.Alt.Prop09 :=
  forall_congr' fun A => forall_congr' fun B => forall_congr' fun C =>
    imp_congr_left (affineIndependent_swap A B C)

theorem Prop10_equiv : OldestOpen.Euclid.BookI.Prop10 ↔ OldestOpen.Euclid.BookI.Alt.Prop10 :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hAB =>
    exists_congr fun _ => and_congr_right fun _ => bisect_iff hAB

theorem Prop11_equiv : OldestOpen.Euclid.BookI.Prop11 ↔ OldestOpen.Euclid.BookI.Alt.Prop11 :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hAB => forall_congr' fun hC =>
      exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => perp_iff hAB hC

theorem Prop12_equiv : OldestOpen.Euclid.BookI.Prop12 ↔ OldestOpen.Euclid.BookI.Alt.Prop12 :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hAB => forall_congr' fun _ =>
      exists_congr fun _ => and_congr_right fun _ => and_congr_right fun hH => perp_iff hAB hH

end OldestOpen.Euclid.BookI

end

/-!
## Propositions 13–15 and the porism to I.15

Each pair is proved equivalent by matching their parts, never by proving either side true.
-/

section

namespace OldestOpen.Euclid.BookI.Fidelity.Prop13to15

open EuclideanGeometry
open scoped Real

/-- The two conclusions of I.13 agree for any two real numbers `x`, `y` (the two angles): Euclid's disjunction
"either two right angles, or equal to two right angles" says the same as "together equal to two right angles",
because two right angles add up to `π`. -/
theorem prop13_conclusion_iff (x y : ℝ) :
    ((x = π / 2 ∧ y = π / 2) ∨ x + y = π) ↔ x + y = π := by
  constructor
  · rintro (⟨rfl, rfl⟩ | h)
    · ring
    · exact h
  · exact Or.inr

/-- The two conclusions of the porism to I.15 agree for any real `s` (the sum of the four angles): four right
angles `4 * (π / 2)` is the same number as `2 * π`. -/
theorem prop15Porism_conclusion_iff (s : ℝ) : s = 2 * π ↔ s = 4 * (π / 2) := by
  rw [show (4 : ℝ) * (π / 2) = 2 * π by ring]

end OldestOpen.Euclid.BookI.Fidelity.Prop13to15

namespace OldestOpen.Euclid.BookI

open EuclideanGeometry
open scoped Real

/-- I.13: same quantified points and hypotheses; the main conclusion (the sum is `π`) and the alternative's
disjunction (both right, or the sum is `π`) agree for every pair of angles
(`Fidelity.Prop13to15.prop13_conclusion_iff`). -/
theorem Prop13_equiv : OldestOpen.Euclid.BookI.Prop13 ↔ OldestOpen.Euclid.BookI.Alt.Prop13 := by
  unfold OldestOpen.Euclid.BookI.Prop13 OldestOpen.Euclid.BookI.Alt.Prop13
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => forall_congr' fun d => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact (Fidelity.Prop13to15.prop13_conclusion_iff _ _).symm

/-- I.14: the two definitions are the same term up to the names of the bound points. -/
theorem Prop14_equiv : OldestOpen.Euclid.BookI.Prop14 ↔ OldestOpen.Euclid.BookI.Alt.Prop14 := Iff.rfl

/-- I.15: the two definitions are the same term up to the names of the bound points. -/
theorem Prop15_equiv : OldestOpen.Euclid.BookI.Prop15 ↔ OldestOpen.Euclid.BookI.Alt.Prop15 := Iff.rfl

/-- Porism to I.15: same quantified points, hypotheses and angle sum; the right-hand sides `2 * π` and
`4 * (π / 2)` are the same number (`Fidelity.Prop13to15.prop15Porism_conclusion_iff`). -/
theorem Prop15Porism_equiv :
    OldestOpen.Euclid.BookI.Prop15Porism ↔ OldestOpen.Euclid.BookI.Alt.Prop15Porism := by
  unfold OldestOpen.Euclid.BookI.Prop15Porism OldestOpen.Euclid.BookI.Alt.Prop15Porism
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => forall_congr' fun d =>
    forall_congr' fun e => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact Fidelity.Prop13to15.prop15Porism_conclusion_iff _

end OldestOpen.Euclid.BookI

end

/-!
## Propositions 16–19

Each pair is the same proposition up to the names of the bound points (`A B C D` against `a b c d`):
the same quantified points, the same hypotheses (affine independence, `Sbtw`, the same distance or
angle inequality) and the same conclusions, term for term. So each `↔` is `Iff.rfl`: Lean checks
that the two unfolded definitions are the same term up to renaming bound variables.
-/

section

namespace OldestOpen.Euclid.BookI

/-! Each `Iff.rfl` succeeds only because the two definitions unfold to the same term (bound-variable names do not
matter to Lean): same points quantified in the same order, same hypotheses, same conclusions. -/

theorem Prop16_equiv : OldestOpen.Euclid.BookI.Prop16 ↔ OldestOpen.Euclid.BookI.Alt.Prop16 := Iff.rfl

theorem Prop17_equiv : OldestOpen.Euclid.BookI.Prop17 ↔ OldestOpen.Euclid.BookI.Alt.Prop17 := Iff.rfl

theorem Prop18_equiv : OldestOpen.Euclid.BookI.Prop18 ↔ OldestOpen.Euclid.BookI.Alt.Prop18 := Iff.rfl

theorem Prop19_equiv : OldestOpen.Euclid.BookI.Prop19 ↔ OldestOpen.Euclid.BookI.Alt.Prop19 := Iff.rfl


end OldestOpen.Euclid.BookI

end

/-!
## Propositions 20–23

Each `_equiv` theorem transforms one statement into the other, never proving either side true.
-/

section

namespace OldestOpen.Euclid.BookI

open EuclideanGeometry

/-- I.20: the two definitions are the same term up to the names of the bound points (`A B C` / `a b c`): the same
triangle hypothesis and the same three strict inequalities, in the same order and with the same argument order. -/
theorem Prop20_equiv : OldestOpen.Euclid.BookI.Prop20 ↔ OldestOpen.Euclid.BookI.Alt.Prop20 := Iff.rfl

/-- I.21: the two definitions are the same term up to the names of the bound points (`A B C D` / `a b c d`); the
type ascription `({a, b, c} : Set Pt)` in the alternative is the type Lean infers for `{A, B, C}` in the main one. -/
theorem Prop21_equiv : OldestOpen.Euclid.BookI.Prop21 ↔ OldestOpen.Euclid.BookI.Alt.Prop21 := Iff.rfl

/-- I.22: the main statement says that a constructible triangle with the three given sides exists exactly when
the three strict inequalities hold; the blind second statement says (1) the inequalities give such a constructible
triangle, and (2) any triangle at all with those sides forces the inequalities. Both quantify over the same six given
points, the same constructible triangle `KFG` / `kfg` with the sides in the same order, and the same three
inequalities in the same order.

From the main statement to the second: (1) is the `←` half at the same given points. For (2), take any triangle
`kfg` with the given sides and apply the `→` half of the main statement to the triangle's own vertices as the given
points (`k f`, `f g`, `g k`): `k`, `f`, `g` are then given points, so constructible, and the three inequalities for
`kf`, `fg`, `gk` become those for the given lines by the three side equalities.

From the second statement to the main one: `←` is (1); for `→`, a constructible triangle with the given sides is in
particular a triangle with those sides, so (2) applies.

No geometry is used: only the two statements, `Constructible.base`, and rewriting by the side equalities. -/
theorem Prop22_equiv : OldestOpen.Euclid.BookI.Prop22 ↔ OldestOpen.Euclid.BookI.Alt.Prop22 := by
  unfold OldestOpen.Euclid.BookI.Prop22 OldestOpen.Euclid.BookI.Alt.Prop22
  constructor
  · intro h a₁ a₂ b₁ b₂ c₁ c₂
    refine ⟨(h a₁ a₂ b₁ b₂ c₁ c₂).2, ?_⟩
    intro k f g hT hkf hfg hgk
    have hk : Constructible {k, f, f, g, g, k} k := .base (by simp)
    have hf : Constructible {k, f, f, g, g, k} f := .base (by simp)
    have hg : Constructible {k, f, f, g, g, k} g := .base (by simp)
    have hlt := (h k f f g g k).1 ⟨k, f, g, hk, hf, hg, hT, rfl, rfl, rfl⟩
    rw [hkf, hfg, hgk] at hlt
    exact hlt
  · intro h A₁ A₂ B₁ B₂ C₁ C₂
    constructor
    · rintro ⟨K, F, G, -, -, -, hT, hKF, hFG, hGK⟩
      exact (h A₁ A₂ B₁ B₂ C₁ C₂).2 K F G hT hKF hFG hGK
    · exact (h A₁ A₂ B₁ B₂ C₁ C₂).1

/-- I.23: the two definitions are the same term up to the names of the bound points (`A B C D E F` /
`a b c d e g`): the same given line `A ≠ B`, the same rectilineal angle `DCE`, the same set of given points, and the
same three conditions on the constructed point. -/
theorem Prop23_equiv : OldestOpen.Euclid.BookI.Prop23 ↔ OldestOpen.Euclid.BookI.Alt.Prop23 := Iff.rfl

end OldestOpen.Euclid.BookI

end

/-!
## Propositions 24–26

Each pair is the same proposition: the same six points `A B C D E F` quantified in the same order,
the same hypotheses (both triangles affinely independent, the same distance and angle equalities
and inequalities, in the same order) and the same conclusions, term for term. The main statements
are elaborated with `Real` open, the second ones without; neither definition uses a name from
`Real` (`∠` is `EuclideanGeometry.angle` in both). So each `↔` is `Iff.rfl`: Lean checks that
the two unfolded definitions are the same term.
-/

section

namespace OldestOpen.Euclid.BookI

/-! Each `Iff.rfl` succeeds only because the two definitions unfold to the same term: same points quantified in the
same order, same hypotheses, same conclusions. No geometry is used and neither side is proved true. -/

theorem Prop24_equiv : OldestOpen.Euclid.BookI.Prop24 ↔ OldestOpen.Euclid.BookI.Alt.Prop24 := Iff.rfl

theorem Prop25_equiv : OldestOpen.Euclid.BookI.Prop25 ↔ OldestOpen.Euclid.BookI.Alt.Prop25 := Iff.rfl

theorem Prop26_equiv : OldestOpen.Euclid.BookI.Prop26 ↔ OldestOpen.Euclid.BookI.Alt.Prop26 := Iff.rfl

end OldestOpen.Euclid.BookI

end

/-!
## Propositions 27–30

Each pair is proved equivalent by transforming one statement into the other. No proof uses the
truth of either statement.

The two files differ in presentation in three ways, and the helper lemmas show that each difference is immaterial
for every choice of points:

* **Parallel.** The main file writes Euclid's Def. 23 as "the lines have no common point"; the second file writes
  Mathlib's `l ∥ m` together with `l ≠ m`. For two lines `line[ℝ, A, B]`, `line[ℝ, C, D]` of the plane
  (`A ≠ B`, `C ≠ D`) these say the same thing (`disjoint_iff_parallel_ne`).
* **The transversal.** The main file names it `line[ℝ, E, F]` with `G`, `H` on it; the second file writes
  `line[ℝ, G, H]`. Two distinct points of a line determine it (`line_eq_of_mem`).
* **Where the transversal meets the lines.** The main file only asks that the meeting point lie on the line
  (`G ∈ line[ℝ, A, B]`, `A ≠ B`); the second file places it strictly between Euclid's two named points
  (`Sbtw ℝ A G B`).
  - In I.29 both points `A` and `B` occur in the statement, and given the side conditions the two hypotheses
    coincide: a point of `AB` on the transversal, with `A` and `B` on opposite sides of it, is strictly between them
    (`sbtw_of_sOppSide`); conversely, `Sbtw` and `B` off the transversal put `A`, `B` on opposite sides.
  - In I.27 and I.28 one of the two named points only names the line (in I.27, `B` and `C`; in I.28, `A` and `C`),
    so the main file's figure is the more general one. The statements still agree: given the main file's figure,
    replacing that point by the reflection of the other named point in the meeting point gives the second file's
    figure on the same line, and both statements depend on that point only through the line.
-/

section

namespace OldestOpen.Euclid.BookI.Fidelity.Prop27to30

open EuclideanGeometry
open scoped Affine Real

/-- Two distinct points of a line determine it. -/
lemma line_eq_of_mem {X Y G H : Pt} (hG : G ∈ line[ℝ, X, Y]) (hH : H ∈ line[ℝ, X, Y]) (hGH : G ≠ H) :
    line[ℝ, X, Y] = line[ℝ, G, H] := by
  refine le_antisymm ?_ (affineSpan_pair_le_of_mem_of_mem hG hH)
  have hX : X ∈ line[ℝ, G, H] :=
    (collinear_triple_of_mem_affineSpan_pair hG hH (left_mem_affineSpan_pair ℝ X Y)).mem_affineSpan_of_mem_of_ne
      (by simp) (by simp) (by simp) hGH
  have hY : Y ∈ line[ℝ, G, H] :=
    (collinear_triple_of_mem_affineSpan_pair hG hH (right_mem_affineSpan_pair ℝ X Y)).mem_affineSpan_of_mem_of_ne
      (by simp) (by simp) (by simp) hGH
  exact affineSpan_pair_le_of_mem_of_mem hX hY

/-- Two lines of the plane that never meet have the same direction. -/
lemma direction_eq_of_disjoint {A B C D : Pt} (hAB : A ≠ B) (hCD : C ≠ D)
    (h : ¬ ∃ P : Pt, P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D]) :
    (line[ℝ, A, B]).direction = (line[ℝ, C, D]).direction := by
  have hsup : (line[ℝ, A, B]).direction ⊔ (line[ℝ, C, D]).direction ≠ ⊤ := by
    intro htop
    obtain ⟨P, hP1, hP2⟩ := AffineSubspace.inter_nonempty_of_nonempty_of_sup_direction_eq_top
      ⟨A, left_mem_affineSpan_pair ℝ A B⟩ ⟨C, left_mem_affineSpan_pair ℝ C D⟩ htop
    exact h ⟨P, hP1, hP2⟩
  have h1 : Module.finrank ℝ (line[ℝ, A, B]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (vsub_ne_zero.2 hAB)
  have h2 : Module.finrank ℝ (line[ℝ, C, D]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (vsub_ne_zero.2 hCD)
  have hdim : Module.finrank ℝ Pt = 2 := finrank_euclideanSpace_fin
  have hlt := Submodule.finrank_lt hsup
  rw [hdim] at hlt
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (line[ℝ, A, B]).direction
    (line[ℝ, C, D]).direction
  have e1 := Submodule.eq_of_le_of_finrank_le
    (inf_le_left : (line[ℝ, A, B]).direction ⊓ (line[ℝ, C, D]).direction ≤ _) (by omega)
  have e2 := Submodule.eq_of_le_of_finrank_le
    (inf_le_right : (line[ℝ, A, B]).direction ⊓ (line[ℝ, C, D]).direction ≤ _) (by omega)
  exact e1.symm.trans e2

/-- The two readings of Def. 23 agree: two lines of the plane have no common point exactly when they are parallel
(Mathlib's `∥`) and distinct. -/
lemma disjoint_iff_parallel_ne {A B C D : Pt} (hAB : A ≠ B) (hCD : C ≠ D) :
    (¬ ∃ P : Pt, P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D]) ↔
      (line[ℝ, A, B] ∥ line[ℝ, C, D] ∧ line[ℝ, A, B] ≠ line[ℝ, C, D]) := by
  constructor
  · intro h
    have hb1 : line[ℝ, A, B] ≠ ⊥ :=
      (AffineSubspace.nonempty_iff_ne_bot _).1 ⟨A, left_mem_affineSpan_pair ℝ A B⟩
    have hb2 : line[ℝ, C, D] ≠ ⊥ :=
      (AffineSubspace.nonempty_iff_ne_bot _).1 ⟨C, left_mem_affineSpan_pair ℝ C D⟩
    refine ⟨AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.2
      ⟨direction_eq_of_disjoint hAB hCD h, iff_of_false hb1 hb2⟩, ?_⟩
    intro heq
    exact h ⟨A, left_mem_affineSpan_pair ℝ A B, heq ▸ left_mem_affineSpan_pair ℝ A B⟩
  · rintro ⟨hpar, hne⟩ ⟨P, h1, h2⟩
    exact hne (AffineSubspace.ext_of_direction_eq hpar.direction_eq ⟨P, h1, h2⟩)

/-- A point `G` of the line `AB` lying on a line `s` that separates `A` from `B` is strictly between `A` and `B`. -/
lemma sbtw_of_sOppSide {s : AffineSubspace ℝ Pt} {A B G : Pt} (hG : G ∈ line[ℝ, A, B]) (hGs : G ∈ s)
    (h : s.SOppSide A B) : Sbtw ℝ A G B := by
  obtain ⟨p, hps, hp⟩ := h.exists_sbtw
  by_cases hpG : p = G
  · exact hpG ▸ hp
  · exfalso
    apply h.left_notMem
    have hl := line_eq_of_mem hp.wbtw.mem_affineSpan hG hpG
    have hA : A ∈ line[ℝ, p, G] := hl ▸ left_mem_affineSpan_pair ℝ A B
    exact affineSpan_pair_le_of_mem_of_mem hps hGs hA

end OldestOpen.Euclid.BookI.Fidelity.Prop27to30

namespace OldestOpen.Euclid.BookI

open EuclideanGeometry Fidelity.Prop27to30
open scoped Affine Real

/-- I.27: the two statements agree. The second file's figure (`E` strictly between `A` and `B`, `F` strictly between
`C` and `D`) is a case of the main file's (`E`, `F` anywhere on the lines). Conversely, the main file's statement
depends on `B` and `C` only through the lines `AB`, `CD`, so `B` can be replaced by the reflection of `A` in `E` and
`C` by the reflection of `D` in `F`, which gives the second file's figure on the same lines. -/
theorem Prop27_equiv : OldestOpen.Euclid.BookI.Prop27 ↔ OldestOpen.Euclid.BookI.Alt.Prop27 := by
  constructor
  · intro h A B C D E F hAEB hCFD hEF hside hang
    have hAB : A ≠ B := hAEB.left_ne_right
    have hCD : C ≠ D := hCFD.left_ne_right
    exact (disjoint_iff_parallel_ne hAB hCD).1
      (h A B C D E F hAB hCD hAEB.wbtw.mem_affineSpan hCFD.wbtw.mem_affineSpan hEF hside hang)
  · intro h A B C D E F hAB hCD hE hF hEF hside hang
    have hEs : E ∈ line[ℝ, E, F] := left_mem_affineSpan_pair ℝ E F
    have hFs : F ∈ line[ℝ, E, F] := right_mem_affineSpan_pair ℝ E F
    have hEA : E ≠ A := fun e => hside.left_notMem (e ▸ hEs)
    have hFD : F ≠ D := fun e => hside.right_notMem (e ▸ hFs)
    obtain ⟨B', hAEB'⟩ : ∃ B' : Pt, Sbtw ℝ A E B' := ⟨_, sbtw_pointReflection_of_ne ℝ hEA⟩
    obtain ⟨C', hC'FD⟩ : ∃ C' : Pt, Sbtw ℝ C' F D := ⟨_, (sbtw_pointReflection_of_ne ℝ hFD).symm⟩
    have hl1 : line[ℝ, A, B'] = line[ℝ, A, B] := by
      rw [line_eq_of_mem (left_mem_affineSpan_pair ℝ A B') hAEB'.wbtw.mem_affineSpan hEA.symm,
        line_eq_of_mem (left_mem_affineSpan_pair ℝ A B) hE hEA.symm]
    have hl2 : line[ℝ, C', D] = line[ℝ, C, D] := by
      rw [line_eq_of_mem hC'FD.wbtw.mem_affineSpan (right_mem_affineSpan_pair ℝ C' D) hFD,
        line_eq_of_mem hF (right_mem_affineSpan_pair ℝ C D) hFD]
    have h' := h A B' C' D E F hAEB' hC'FD hEF hside hang
    rw [hl1, hl2] at h'
    exact (disjoint_iff_parallel_ne hAB hCD).2 h'

/-- I.28: the two statements agree. The transversal `line[ℝ, E, F]` of the main file is `line[ℝ, G, H]`. The second
file's figure (`G` strictly between `A` and `B`, `H` strictly between `C` and `D`) is a case of the main file's.
Conversely, the main file's statement depends on `A` and `C` only through the lines `AB`, `CD`, so `A` can be
replaced by the reflection of `B` in `G` and `C` by the reflection of `D` in `H`. -/
theorem Prop28_equiv : OldestOpen.Euclid.BookI.Prop28 ↔ OldestOpen.Euclid.BookI.Alt.Prop28 := by
  constructor
  · intro h A B C D E G H hAGB hCHD hEGH hside hcond
    have hAB : A ≠ B := hAGB.left_ne_right
    have hCD : C ≠ D := hCHD.left_ne_right
    have hl : line[ℝ, E, H] = line[ℝ, G, H] :=
      line_eq_of_mem hEGH.wbtw.mem_affineSpan (right_mem_affineSpan_pair ℝ E H) hEGH.ne_right
    exact (disjoint_iff_parallel_ne hAB hCD).1
      (h A B C D E H G H hAB hCD hAGB.wbtw.mem_affineSpan hCHD.wbtw.mem_affineSpan
        hEGH.wbtw.mem_affineSpan (right_mem_affineSpan_pair ℝ E H) hEGH (by rw [hl]; exact hside) hcond)
  · intro h A B C D E F G H hAB hCD hG hH hGs hHs hEGH hside hcond
    have hl : line[ℝ, E, F] = line[ℝ, G, H] := line_eq_of_mem hGs hHs hEGH.ne_right
    rw [hl] at hside
    have hGB : G ≠ B := fun e => hside.left_notMem (e ▸ left_mem_affineSpan_pair ℝ G H)
    have hHD : H ≠ D := fun e => hside.right_notMem (e ▸ right_mem_affineSpan_pair ℝ G H)
    obtain ⟨A', hA'GB⟩ : ∃ A' : Pt, Sbtw ℝ A' G B := ⟨_, (sbtw_pointReflection_of_ne ℝ hGB).symm⟩
    obtain ⟨C', hC'HD⟩ : ∃ C' : Pt, Sbtw ℝ C' H D := ⟨_, (sbtw_pointReflection_of_ne ℝ hHD).symm⟩
    have hl1 : line[ℝ, A', B] = line[ℝ, A, B] := by
      rw [line_eq_of_mem hA'GB.wbtw.mem_affineSpan (right_mem_affineSpan_pair ℝ A' B) hGB,
        line_eq_of_mem hG (right_mem_affineSpan_pair ℝ A B) hGB]
    have hl2 : line[ℝ, C', D] = line[ℝ, C, D] := by
      rw [line_eq_of_mem hC'HD.wbtw.mem_affineSpan (right_mem_affineSpan_pair ℝ C' D) hHD,
        line_eq_of_mem hH (right_mem_affineSpan_pair ℝ C D) hHD]
    have h' := h A' B C' D E G H hA'GB hC'HD hEGH hside hcond
    rw [hl1, hl2] at h'
    exact (disjoint_iff_parallel_ne hAB hCD).2 h'

/-- I.29: the two statements agree for every choice of `A, B, C, D, E, G, H` (the main file's `F` only names the
transversal, which is `line[ℝ, G, H]`). Given the other hypotheses, `G ∈ AB` with `A`, `B` on opposite sides of the
transversal is `Sbtw ℝ A G B`; `H ∈ CD` with `A`, `C` on the same side is `Sbtw ℝ C H D`; and "never meet" is
"`∥` and distinct". -/
theorem Prop29_equiv : OldestOpen.Euclid.BookI.Prop29 ↔ OldestOpen.Euclid.BookI.Alt.Prop29 := by
  constructor
  · intro h A B C D E G H hAGB hCHD hEGH hBD hpar hne
    have hAB : A ≠ B := hAGB.left_ne_right
    have hCD : C ≠ D := hCHD.left_ne_right
    have hl : line[ℝ, E, H] = line[ℝ, G, H] :=
      line_eq_of_mem hEGH.wbtw.mem_affineSpan (right_mem_affineSpan_pair ℝ E H) hEGH.ne_right
    have hGs : G ∈ line[ℝ, G, H] := left_mem_affineSpan_pair ℝ G H
    have hHs : H ∈ line[ℝ, G, H] := right_mem_affineSpan_pair ℝ G H
    have hABs : (line[ℝ, G, H]).SOppSide A B :=
      (hAGB.symm.sOppSide_of_notMem_of_mem hBD.left_notMem hGs).symm
    have hDC : (line[ℝ, G, H]).SOppSide D C :=
      hCHD.symm.sOppSide_of_notMem_of_mem hBD.right_notMem hHs
    have hAC : (line[ℝ, G, H]).SSameSide A C := hABs.trans (hBD.trans_sOppSide hDC)
    exact h A B C D E H G H hAB hCD ((disjoint_iff_parallel_ne hAB hCD).2 ⟨hpar, hne⟩)
      hAGB.wbtw.mem_affineSpan hCHD.wbtw.mem_affineSpan hEGH.wbtw.mem_affineSpan
      (right_mem_affineSpan_pair ℝ E H) hEGH (by rw [hl]; exact hAC) (by rw [hl]; exact hBD)
      (by rw [hl]; exact hABs)
  · intro h A B C D E F G H hAB hCD hdisj hG hH hGs hHs hEGH hAC hBD hABs
    have hl : line[ℝ, E, F] = line[ℝ, G, H] := line_eq_of_mem hGs hHs hEGH.ne_right
    rw [hl] at hAC hBD hABs
    have hAGB : Sbtw ℝ A G B := sbtw_of_sOppSide hG (left_mem_affineSpan_pair ℝ G H) hABs
    have hCDs : (line[ℝ, G, H]).SOppSide C D := hAC.symm.trans_sOppSide (hABs.trans_sSameSide hBD)
    have hCHD : Sbtw ℝ C H D := sbtw_of_sOppSide hH (right_mem_affineSpan_pair ℝ G H) hCDs
    have hpn := (disjoint_iff_parallel_ne hAB hCD).1 hdisj
    exact h A B C D E G H hAGB hCHD hEGH hBD hpn.1 hpn.2

/-- I.30: the two statements agree for every choice of `A, …, F`; each "never meet" of the main file is "`∥` and
distinct" in the second. -/
theorem Prop30_equiv : OldestOpen.Euclid.BookI.Prop30 ↔ OldestOpen.Euclid.BookI.Alt.Prop30 := by
  constructor
  · intro h A B C D E F hAB hCD hEF p1 n1 p2 n2 hne
    exact (disjoint_iff_parallel_ne hAB hCD).1
      (h A B C D E F hAB hCD hEF ((disjoint_iff_parallel_ne hAB hEF).2 ⟨p1, n1⟩)
        ((disjoint_iff_parallel_ne hCD hEF).2 ⟨p2, n2⟩) hne)
  · intro h A B C D E F hAB hCD hEF d1 d2 hne
    have e1 := (disjoint_iff_parallel_ne hAB hEF).1 d1
    have e2 := (disjoint_iff_parallel_ne hCD hEF).1 d2
    exact (disjoint_iff_parallel_ne hAB hCD).2 (h A B C D E F hAB hCD hEF e1.1 e1.2 e2.1 e2.2 hne)

end OldestOpen.Euclid.BookI

end

/-!
## Propositions 31–34

Each pair is proved equivalent by transforming one statement into the other. No proof uses the
truth of either statement.

* **I.31.** The main file adds the conclusion `line AE ≠ line BC`; it follows from the shared hypothesis `A ∉ BC`,
  since `A` lies on `AE`.
* **I.32.** The two definitions are the same up to the names of the bound variables (`Iff.rfl`).
* **I.33.** The main file adds the hypothesis `C ≠ D` and the conclusion `line AC ≠ line BD`. The first follows
  from `A ≠ B` and `AB = CD` in length; the second from `B` lying strictly on one side of `AC` (so off `AC`), since
  `B` lies on `BD`.
* **I.34.** The files letter the parallelogram differently (main: `ACDB` with diameter `BC`; Alt: `abcd` in order),
  and they phrase "the diameter bisects the area" differently. The main file says, for the one diameter `BC`, that
  each of the two triangles has half the area of the parallelogram (the convex hull of the four vertices); Alt says,
  for both diameters, that the two triangles have equal areas. Three lemmas bridge this, none of which uses either
  statement:
  - `fourth_vertex`: in both files the hypotheses force the fourth vertex (main `D = B + C - A`);
  - `indep_fourth`: so any three of the four vertices form a triangle, and Alt's other diameter is the main
    file's diameter for a relabelled figure;
  - `decomp`: the diameter cuts the parallelogram into the two triangles: the parallelogram's area is the sum of
    their areas (they fill it and overlap only along the diameter). With it, "each triangle is half the
    parallelogram" and "the two triangles are equal" say the same thing.
  The opposite sides and angles are matched by relabelling, `dist_comm` and `angle_comm`.
-/

section

namespace OldestOpen.Euclid.BookI.Fidelity.Prop31to34

open EuclideanGeometry
open scoped Affine Real

/-- Three points form a triangle in any order: rotating them. -/
lemma indep_rot {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : AffineIndependent ℝ ![b, c, a] := by
  rw [affineIndependent_iff_not_collinear_set] at h ⊢
  have e : ({b, c, a} : Set Pt) = {a, b, c} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rwa [e]

/-- If `a, b, c` form a triangle, so do `a, b` and `d = c + a - b` (the fourth vertex of the parallelogram
`abcd`): were `a, b, d` on one line, `c = d - a + b` would be on it too. -/
lemma indep_fourth {a b c d : Pt} (h : AffineIndependent ℝ ![a, b, c]) (hd : d = c + a - b) :
    AffineIndependent ℝ ![a, b, d] := by
  rw [affineIndependent_iff_not_collinear_set] at h ⊢
  intro hcol
  apply h
  rw [collinear_iff_of_mem (s := ({a, b, d} : Set Pt)) (p₀ := a) (by simp)] at hcol
  rw [collinear_iff_of_mem (s := ({a, b, c} : Set Pt)) (p₀ := a) (by simp)]
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨rb, hb⟩ := hv b (by simp)
  obtain ⟨rd, hd'⟩ := hv d (by simp)
  refine ⟨v, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp <;> subst hp
  · exact ⟨0, by simp⟩
  · exact ⟨rb, hb⟩
  · refine ⟨rb + rd, ?_⟩
    rw [hd] at hd'
    simp only [vadd_eq_add] at hb hd' ⊢
    linear_combination (norm := module) hd' + hb

/-- Barycentric coordinates with respect to a triangle `ABC` in the plane. -/
lemma bary (A B C : Pt) (hT : AffineIndependent ℝ ![A, B, C]) :
    ∃ α β γ : Pt →ᵃ[ℝ] ℝ, (α A = 1 ∧ α B = 0 ∧ α C = 0) ∧ (β A = 0 ∧ β B = 1 ∧ β C = 0) ∧
      (γ A = 0 ∧ γ B = 0 ∧ γ C = 1) ∧ (∀ x, α x + β x + γ x = 1) ∧
      convexHull ℝ {A, B, C} = {x | 0 ≤ α x ∧ 0 ≤ β x ∧ 0 ≤ γ x} := by
  let b : AffineBasis (Fin 3) ℝ Pt := ⟨![A, B, C], hT, by
    rw [hT.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp⟩
  have h0 : b 0 = A := rfl
  have h1 : b 1 = B := rfl
  have h2 : b 2 = C := rfl
  refine ⟨b.coord 0, b.coord 1, b.coord 2, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← h0]; exact b.coord_apply_eq _
  · rw [← h1]; exact b.coord_apply_ne (by decide)
  · rw [← h2]; exact b.coord_apply_ne (by decide)
  · rw [← h0]; exact b.coord_apply_ne (by decide)
  · rw [← h1]; exact b.coord_apply_eq _
  · rw [← h2]; exact b.coord_apply_ne (by decide)
  · rw [← h0]; exact b.coord_apply_ne (by decide)
  · rw [← h1]; exact b.coord_apply_ne (by decide)
  · rw [← h2]; exact b.coord_apply_eq _
  · intro x
    have := b.sum_coord_apply_eq_one x
    rwa [Fin.sum_univ_three] at this
  · have hr : ({A, B, C} : Set Pt) = Set.range b := by
      show _ = Set.range ![A, B, C]
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union, Set.singleton_union]
    rw [hr, b.convexHull_eq_nonneg_coord]
    ext x
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => ?_⟩
    fin_cases i <;> assumption

/-- An affine function equal to `1` somewhere vanishes only on a null set. -/
lemma null_zero_set (α : Pt →ᵃ[ℝ] ℝ) (A : Pt) (hA : α A = 1) :
    MeasureTheory.volume {x : Pt | α x = 0} = 0 := by
  let s : AffineSubspace ℝ Pt := (AffineSubspace.mk' (0:ℝ) ⊥).comap α
  have hs : (s : Set Pt) = {x | α x = 0} := by
    ext x; simp [s, AffineSubspace.mem_mk']
  have hne : s ≠ ⊤ := by
    intro h
    have h1 : A ∈ (s : Set Pt) := by rw [h]; exact AffineSubspace.mem_top ℝ _ A
    rw [hs] at h1
    simp [hA] at h1
  rw [← hs]; exact MeasureTheory.Measure.addHaar_affineSubspace _ s hne

/-- An affine function applied to `B + C - x`. -/
lemma affine_reflect (f : Pt →ᵃ[ℝ] ℝ) (B C x : Pt) : f (B + C - x) = f B + f C - f x := by
  have : B + C - x = (C -ᵥ x) +ᵥ B := by simp [vsub_eq_sub, vadd_eq_add]; abel
  rw [this, AffineMap.map_vadd, AffineMap.linear_apply_vsub]
  simp; ring

/-- Apply an affine function to a vector relation `r • (p - q) = u - v`. -/
lemma affine_rel (f : Pt →ᵃ[ℝ] ℝ) (r : ℝ) (p q u v : Pt) (h : r • (p -ᵥ q) = u -ᵥ v) :
    r * (f p - f q) = f u - f v := by
  have := congrArg f.linear h
  rw [map_smul, AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub] at this
  simpa using this

/-- The hypotheses of I.34 (main lettering `ACDB`) force the fourth vertex: `D = B + C - A`. -/
lemma fourth_vertex {A B C D : Pt} (hT : AffineIndependent ℝ ![A, B, C])
    (hp1 : line[ℝ, A, B] ∥ line[ℝ, C, D]) (hp2 : line[ℝ, A, C] ∥ line[ℝ, B, D]) : D = B + C - A := by
  obtain ⟨α, β, γ, -, ⟨hβA, hβB, hβC⟩, -, -, -⟩ := bary A B C hT
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair] at hp1 hp2
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hp1 ▸ Submodule.mem_span_singleton_self (C -ᵥ D))
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hp2 ▸ Submodule.mem_span_singleton_self (B -ᵥ D))
  have e1 := affine_rel β s _ _ _ _ hs
  have e2 := affine_rel β t _ _ _ _ ht
  rw [hβA, hβB, hβC] at e1 e2
  have hs1 : s = 1 := by linarith
  subst hs1
  simp only [vsub_eq_sub, one_smul] at hs
  linear_combination (norm := module) hs

/-- The diameter `BC` cuts the parallelogram `A C (B + C - A) B` into the triangles `ABC` and `(B + C - A) C B`:
its area is the sum of theirs (they fill it and meet only along `BC`, a null set). This uses neither statement:
it does not say the two triangles are equal. -/
lemma decomp (A B C : Pt) (hT : AffineIndependent ℝ ![A, B, C]) :
    area (convexHull ℝ {A, C, B + C - A, B}) =
      area (convexHull ℝ {A, B, C}) + area (convexHull ℝ {B + C - A, C, B}) := by
  obtain ⟨α, β, γ, ⟨hαA, hαB, hαC⟩, ⟨hβA, hβB, hβC⟩, ⟨hγA, hγB, hγC⟩, hsum, hT1⟩ := bary A B C hT
  obtain ⟨T1, hT1def⟩ : ∃ T : Set Pt, T = convexHull ℝ {A, B, C} := ⟨_, rfl⟩
  obtain ⟨T2, hT2def⟩ : ∃ T : Set Pt, T = convexHull ℝ {B + C - A, C, B} := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ T : Set Pt, T = convexHull ℝ {A, C, B + C - A, B} := ⟨_, rfl⟩
  rw [← hT1def, ← hT2def, ← hPdef]
  rw [← hT1def] at hT1
  -- the point reflection in the midpoint of the diameter `BC` (used only to describe `T2`)
  let h : Pt →ᵃ[ℝ] Pt := AffineMap.homothety (midpoint ℝ B C) (-1:ℝ)
  have hh : ∀ x, h x = B + C - x := by
    intro x
    show AffineMap.homothety (midpoint ℝ B C) (-1:ℝ) x = _
    rw [AffineMap.homothety_apply, midpoint_eq_smul_add, invOf_eq_inv]
    simp only [vsub_eq_sub, vadd_eq_add]
    module
  have hT2 : T2 = h '' T1 := by
    rw [hT1def, hT2def, AffineMap.image_convexHull]
    congr 1
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hh, hh, hh]
    have e1 : B + C - B = C := by abel
    have e2 : B + C - C = B := by abel
    rw [e1, e2]
  have hαh : ∀ x, α (h x) = - α x := by intro x; rw [hh, affine_reflect, hαB, hαC]; ring
  have hβh : ∀ x, β (h x) = 1 - β x := by intro x; rw [hh, affine_reflect, hβB, hβC]; ring
  have hγh : ∀ x, γ (h x) = 1 - γ x := by intro x; rw [hh, affine_reflect, hγB, hγC]; ring
  have hhh : ∀ x, h (h x) = x := by intro x; rw [hh, hh]; abel
  -- the parallelogram is the union of the two triangles
  have hP : P = T1 ∪ T2 := by
    apply Set.Subset.antisymm
    · let Q : Set Pt := β ⁻¹' Set.Icc 0 1 ∩ γ ⁻¹' Set.Icc 0 1
      have hQ : Convex ℝ Q :=
        ((convex_Icc 0 1).affine_preimage β).inter ((convex_Icc 0 1).affine_preimage γ)
      have hPQ : P ⊆ Q := by
        rw [hPdef]
        apply convexHull_min _ hQ
        have hβD : β (B + C - A) = 1 := by rw [affine_reflect, hβA, hβB, hβC]; ring
        have hγD : γ (B + C - A) = 1 := by rw [affine_reflect, hγA, hγB, hγC]; ring
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        simp only [Q, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
        rcases hx with rfl | rfl | rfl | rfl
        · rw [hβA, hγA]; norm_num
        · rw [hβC, hγC]; norm_num
        · rw [hβD, hγD]; norm_num
        · rw [hβB, hγB]; norm_num
      intro x hx
      have hxQ := hPQ hx
      simp only [Q, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc] at hxQ
      obtain ⟨⟨hb0, hb1⟩, ⟨hc0, hc1⟩⟩ := hxQ
      have hsx := hsum x
      by_cases hle : β x + γ x ≤ 1
      · left
        rw [hT1]
        exact ⟨by linarith, hb0, hc0⟩
      · right
        rw [hT2]
        refine ⟨h x, ?_, hhh x⟩
        rw [hT1]
        refine ⟨?_, ?_, ?_⟩
        · rw [hαh]; linarith
        · rw [hβh]; linarith
        · rw [hγh]; linarith
    · rw [hPdef, hT1def, hT2def]
      apply Set.union_subset
      · apply convexHull_mono
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        tauto
      · apply convexHull_mono
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        tauto
  -- they overlap in a null set (part of the diameter `BC`)
  have hinter : MeasureTheory.volume (T1 ∩ T2) = 0 := by
    apply MeasureTheory.measure_mono_null _ (null_zero_set α A hαA)
    intro x ⟨hx1, hx2⟩
    rw [hT2] at hx2
    obtain ⟨y, hy, rfl⟩ := hx2
    rw [hT1] at hx1 hy
    have := hαh y
    simp only [Set.mem_ofPred_eq] at hx1 hy ⊢
    linarith [hx1.1, hy.1]
  have hT2meas : MeasurableSet T2 := by
    rw [hT2def]; exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet
  have hT1fin : MeasureTheory.volume T1 ≠ ⊤ := by
    rw [hT1def]; exact ((Set.toFinite _).isCompact_convexHull ℝ).measure_lt_top.ne
  have hT2fin : MeasureTheory.volume T2 ≠ ⊤ := by
    rw [hT2def]; exact ((Set.toFinite _).isCompact_convexHull ℝ).measure_lt_top.ne
  have hU := MeasureTheory.measure_union_add_inter T1 hT2meas (μ := MeasureTheory.volume)
  rw [hinter, add_zero, ← hP] at hU
  unfold area
  rw [hU, ENNReal.toReal_add hT1fin hT2fin]

end OldestOpen.Euclid.BookI.Fidelity.Prop31to34

namespace OldestOpen.Euclid.BookI

open EuclideanGeometry Fidelity.Prop31to34
open scoped Affine Real

/-- I.31: the main file's extra conclusion `line AE ≠ line BC` follows from the shared hypothesis `A ∉ BC`. -/
theorem Prop31_equiv : OldestOpen.Euclid.BookI.Prop31 ↔ OldestOpen.Euclid.BookI.Alt.Prop31 := by
  constructor
  · intro h a b c hbc ha
    obtain ⟨e, he, hea, hpar, -⟩ := h a b c hbc ha
    exact ⟨e, he, hea, hpar⟩
  · intro h A B C hBC hA
    obtain ⟨E, hE, hEA, hpar⟩ := h A B C hBC hA
    refine ⟨E, hE, hEA, hpar, ?_⟩
    intro heq
    apply hA
    rw [← heq]
    exact left_mem_affineSpan_pair ℝ A E

/-- I.32: the two definitions differ only in the names of the bound variables. -/
theorem Prop32_equiv : OldestOpen.Euclid.BookI.Prop32 ↔ OldestOpen.Euclid.BookI.Alt.Prop32 := Iff.rfl

/-- I.33: the main file's extra hypothesis `C ≠ D` follows from `A ≠ B` and `AB = CD`, and its extra conclusion
`line AC ≠ line BD` from `B` lying strictly on one side of `AC`. -/
theorem Prop33_equiv : OldestOpen.Euclid.BookI.Prop33 ↔ OldestOpen.Euclid.BookI.Alt.Prop33 := by
  constructor
  · intro h a b c d hab hdist hpar hne hside
    have hcd : c ≠ d := by
      rintro rfl
      rw [dist_self, dist_eq_zero] at hdist
      exact hab hdist
    obtain ⟨h1, h2, -⟩ := h a b c d hab hcd hpar hne hdist hside
    exact ⟨h1, h2⟩
  · intro h A B C D hAB _hCD hpar hne hdist hside
    obtain ⟨h1, h2⟩ := h A B C D hAB hdist hpar hne hside
    refine ⟨h1, h2, ?_⟩
    intro heq
    apply hside.left_notMem
    rw [heq]
    exact left_mem_affineSpan_pair ℝ B D

/-- I.34. Alt's parallelogram `abcd` is the main file's `ACDB` with `(A, B, C, D) = (b, c, a, d)` (diameter `ca`)
and also with `(A, B, C, D) = (a, b, d, c)` (diameter `bd`); conversely the main file's `ACDB` is Alt's `abcd` with
`(a, b, c, d) = (C, A, B, D)`, whose first diameter is `BC`. Sides and angles match by `dist_comm` and
`angle_comm`. For the area, `decomp` (the parallelogram is made of the two triangles on either side of the
diameter) turns "each triangle is half the parallelogram" into "the two triangles are equal" and back. -/
theorem Prop34_equiv : OldestOpen.Euclid.BookI.Prop34 ↔ OldestOpen.Euclid.BookI.Alt.Prop34 := by
  constructor
  · intro hM a b c d habc hp1 hp2
    have hbca : AffineIndependent ℝ ![b, c, a] := indep_rot habc
    have q1 : line[ℝ, b, c] ∥ line[ℝ, a, d] := by rw [Set.pair_comm a d]; exact hp2
    have q2 : line[ℝ, b, a] ∥ line[ℝ, c, d] := by rw [Set.pair_comm b a]; exact hp1
    have hd : d = c + a - b := fourth_vertex hbca q1 q2
    have habd : AffineIndependent ℝ ![a, b, d] := indep_fourth habc hd
    have q3 : line[ℝ, a, b] ∥ line[ℝ, d, c] := by rw [Set.pair_comm d c]; exact hp1
    have q4 : line[ℝ, a, d] ∥ line[ℝ, b, c] := by rw [Set.pair_comm a d]; exact hp2.symm
    obtain ⟨s1, s2, g1, g2, ar1, ar2⟩ := hM b c a d hbca q1 q2
    obtain ⟨-, -, -, -, ar3, ar4⟩ := hM a b d c habd q3 q4
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [dist_comm a b]; exact s2
    · rw [dist_comm d a]; exact s1
    · rw [angle_comm d a b]; exact g2.symm
    · rw [angle_comm a b c, angle_comm c d a]; exact g1
    · have e1 : ({a, b, c} : Set Pt) = {b, c, a} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have e2 : ({c, d, a} : Set Pt) = {d, a, c} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [e1, e2, ar1, ar2]
    · have e1 : ({b, c, d} : Set Pt) = {c, d, b} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have e2 : ({d, a, b} : Set Pt) = {a, b, d} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [e1, e2, ar3, ar4]
  · intro hA A B C D hT hp1 hp2
    have hCAB : AffineIndependent ℝ ![C, A, B] := indep_rot (indep_rot hT)
    have q1 : line[ℝ, C, A] ∥ line[ℝ, B, D] := by rw [Set.pair_comm C A]; exact hp2
    have q2 : line[ℝ, A, B] ∥ line[ℝ, D, C] := by rw [Set.pair_comm D C]; exact hp1
    obtain ⟨⟨s1, s2⟩, ⟨g1, g2⟩, ⟨ar1, -⟩⟩ := hA C A B D hCAB q1 q2
    have hD : D = B + C - A := fourth_vertex hT hp1 hp2
    have hdec := decomp A B C hT
    rw [← hD] at hdec
    have e1 : ({C, A, B} : Set Pt) = {A, B, C} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have e2 : ({B, D, C} : Set Pt) = {D, C, B} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [e1, e2] at ar1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dist_comm C D]; exact s2
    · rw [dist_comm A C]; exact s1
    · rw [angle_comm B A C, angle_comm C D B]; exact g2
    · rw [angle_comm A C D]; exact g1.symm
    · rw [hdec, ar1]; ring
    · rw [hdec, ar1]; ring

end OldestOpen.Euclid.BookI

end

/-!
## Propositions 35–38: parallelograms and triangles in the same parallels

Each pair is proved equivalent by transforming one statement into the other. No proof uses the
truth of either statement.

The two files quantify over the same points, with the same parallelogram / triangle hypotheses, the same equal-base
and collinear-base hypotheses, and the same conclusion, written identically. They differ in one place only, "in the
same parallels":

* the main file quantifies over the parallel line `ℓ` and assumes `ℓ ∥ line[ℝ, B, C]`, `ℓ ≠ line[ℝ, B, C]` and that
  the opposite vertices lie on `ℓ`;
* the second file assumes that some line `m` with `m ∥ line[ℝ, B, C]` contains the opposite vertices, and does not
  say `m ≠ line[ℝ, B, C]`.

A universally quantified `ℓ` in hypothesis position is the same as an existential hypothesis (currying). The extra
`ℓ ≠ line[ℝ, B, C]` is implied by the other hypotheses in all four statements: `A` lies on `ℓ`, and `A`, `B`, `C`
are affinely independent, so `A ∉ line[ℝ, B, C]` and hence `ℓ ≠ line[ℝ, B, C]` (`ne_baseLine`).
-/

section

namespace OldestOpen.Euclid.BookI.Fidelity.Prop35to38

open EuclideanGeometry Affine

/-- A vertex of a genuine triangle `ABC` is not on the line through the other two. -/
lemma not_mem_baseLine {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : A ∉ line[ℝ, B, C] := by
  intro hA
  rw [affineIndependent_iff_not_collinear_set] at h
  exact h (collinear_insert_of_mem_affineSpan_pair hA)

/-- A line through the vertex `A` of a genuine triangle `ABC` is not the base line `BC`; so the main file's
hypothesis `ℓ ≠ line[ℝ, B, C]` follows from `A ∈ ℓ` and the triangle hypothesis. -/
lemma ne_baseLine {ℓ : AffineSubspace ℝ Pt} {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) (hA : A ∈ ℓ) :
    ℓ ≠ line[ℝ, B, C] := by
  intro e
  rw [e] at hA
  exact not_mem_baseLine h hA

end OldestOpen.Euclid.BookI.Fidelity.Prop35to38

namespace OldestOpen.Euclid.BookI

open EuclideanGeometry Affine Fidelity.Prop35to38

/-- I.35: the two statements agree. All hypotheses and the conclusion are the same, except that the main file's
`∀ ℓ, ℓ ∥ BC → ℓ ≠ BC → A ∈ ℓ → D ∈ ℓ → E ∈ ℓ → F ∈ ℓ → …` is the second file's
`(∃ m, m ∥ BC ∧ A ∈ m ∧ D ∈ m ∧ E ∈ m ∧ F ∈ m) → …` with the extra `ℓ ≠ BC`, which follows from `ABC` being a
triangle and `A ∈ ℓ`. -/
theorem Prop35_equiv : OldestOpen.Euclid.BookI.Prop35 ↔ OldestOpen.Euclid.BookI.Alt.Prop35 := by
  constructor
  · intro h A B C D E F hABC h1 h2 hEBC h3 h4 hm
    obtain ⟨m, hm, hA, hD, hE, hF⟩ := hm
    exact h A B C D E F m hABC h1 h2 hEBC h3 h4 hm (ne_baseLine hABC hA) hA hD hE hF
  · intro h A B C D E F ℓ hABC h1 h2 hEBC h3 h4 hℓ _ hA hD hE hF
    exact h A B C D E F hABC h1 h2 hEBC h3 h4 ⟨ℓ, hℓ, hA, hD, hE, hF⟩

/-- I.36: the two statements agree, in the same way as I.35 (the parallelograms `ABCD`, `EFGH`, the equal bases
and the bases on line `BC` are hypothesised identically). -/
theorem Prop36_equiv : OldestOpen.Euclid.BookI.Prop36 ↔ OldestOpen.Euclid.BookI.Alt.Prop36 := by
  constructor
  · intro h A B C D E F G H hABC h1 h2 hEFG h3 h4 hd hF hG hm
    obtain ⟨m, hm, hA, hD, hE, hH⟩ := hm
    exact h A B C D E F G H m hABC h1 h2 hEFG h3 h4 hd hF hG hm (ne_baseLine hABC hA) hA hD hE hH
  · intro h A B C D E F G H ℓ hABC h1 h2 hEFG h3 h4 hd hF hG hℓ _ hA hD hE hH
    exact h A B C D E F G H hABC h1 h2 hEFG h3 h4 hd hF hG ⟨ℓ, hℓ, hA, hD, hE, hH⟩

/-- I.37: the two statements agree, in the same way as I.35 (the apexes `A`, `D` on the parallel line). -/
theorem Prop37_equiv : OldestOpen.Euclid.BookI.Prop37 ↔ OldestOpen.Euclid.BookI.Alt.Prop37 := by
  constructor
  · intro h A B C D hABC hDBC hm
    obtain ⟨m, hm, hA, hD⟩ := hm
    exact h A B C D m hABC hDBC hm (ne_baseLine hABC hA) hA hD
  · intro h A B C D ℓ hABC hDBC hℓ _ hA hD
    exact h A B C D hABC hDBC ⟨ℓ, hℓ, hA, hD⟩

/-- I.38: the two statements agree, in the same way as I.35 (the triangles `ABC`, `DEF`, the equal bases and the
bases on line `BC` are hypothesised identically). -/
theorem Prop38_equiv : OldestOpen.Euclid.BookI.Prop38 ↔ OldestOpen.Euclid.BookI.Alt.Prop38 := by
  constructor
  · intro h A B C D E F hABC hDEF hd hE hF hm
    obtain ⟨m, hm, hA, hD⟩ := hm
    exact h A B C D E F m hABC hDEF hd hE hF hm (ne_baseLine hABC hA) hA hD
  · intro h A B C D E F ℓ hABC hDEF hd hE hF hℓ _ hA hD
    exact h A B C D E F hABC hDEF hd hE hF ⟨ℓ, hℓ, hA, hD⟩

end OldestOpen.Euclid.BookI

end

/-!
## Propositions 39–42

Each pair is proved equivalent by transforming one statement into the other, for every input. No
proof uses the truth of either statement.

The differences, and why each is harmless:

* I.39, I.40: same points, same hypotheses (in the same order). In the conclusion the main file asks for a line `l`
  through `A` and `D` with `l ∥ BC` **and `l ≠ BC`** (Euclid's Def. 23); the second file omits `l ≠ BC`. Under the
  hypotheses, `A` is off line `BC` (`ABC` is a triangle), so any `l` through `A` differs from `BC`
  (`ne_baseLine`).
* I.41: same points and conclusion; the second file has one extra hypothesis, that `E, B, C` is a triangle. It
  follows from the others: `E` lies on line `AD`, which is parallel to `BC` and passes through `A ∉ BC`, so `E ∉ BC`
  (`ai_of_mem_parallel`).
* I.42: same given points and hypotheses. The main file names the parallelogram `KLMN` with the given angle at its
  first vertex `K` (`∠ L K N`) and asks that `K, L, M` be non-collinear; the second file names it `FEKG` with the
  angle at its second vertex `E` (`∠ K E F`) and asks that `F, E, K` be non-collinear. The relabelling
  `(K, L, M, N) = (E, F, G, K)` (and back, `(F, E, K, G) = (L, K, N, M)`) matches the vertices, the two pairs of
  parallel sides (up to the order of the two points naming a line and the order of the two lines), the area (same
  vertex set), and the angle (`angle_comm`). The non-collinear triples then differ, but in a parallelogram any three
  vertices are non-collinear (`ai_swap_of_parallel`).
-/

section

open EuclideanGeometry MeasureTheory Affine

/-! ### Lemmas about the shared hypotheses (no use of either statement's truth) -/

namespace OldestOpen.Euclid.BookI.Fidelity.Prop39to42

/-- A vertex of a genuine triangle `ABC` is not on the line through the other two. -/
lemma not_mem_baseLine {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : A ∉ line[ℝ, B, C] := by
  intro hA
  rw [affineIndependent_iff_not_collinear_set] at h
  exact h (collinear_insert_of_mem_affineSpan_pair hA)

/-- A line through the vertex `A` of a genuine triangle `ABC` is not the base line `BC`; so the main file's extra
conclusion `l ≠ line[ℝ, B, C]` (I.39, I.40) follows from `A ∈ l` and the triangle hypothesis. -/
lemma ne_baseLine {l : AffineSubspace ℝ Pt} {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) (hA : A ∈ l) :
    l ≠ line[ℝ, B, C] := by
  intro e
  rw [e] at hA
  exact not_mem_baseLine h hA

/-- The second and third points of a genuine triangle are distinct. -/
lemma ne12 {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : B ≠ C := by
  intro e
  have := h.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  simp [e] at this

/-- The first and second points of a genuine triangle are distinct. -/
lemma ne01 {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : A ≠ B := by
  intro e
  have := h.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  simp [e] at this

/-- I.41: if `ABC` is a triangle and `AD ∥ BC`, every point `E` of line `AD` makes a triangle `EBC`. So the second
file's extra hypothesis `AffineIndependent ℝ ![E, B, C]` follows from the shared ones. -/
lemma ai_of_mem_parallel {A B C D E : Pt} (h : AffineIndependent ℝ ![A, B, C])
    (hAD : line[ℝ, A, D] ∥ line[ℝ, B, C]) (hE : E ∈ line[ℝ, A, D]) : AffineIndependent ℝ ![E, B, C] := by
  have hBC := ne12 h
  have hA := not_mem_baseLine h
  rw [affineIndependent_iff_not_collinear_set]
  intro hc
  have hE' : E ∈ line[ℝ, B, C] :=
    hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hBC
  have hv : A -ᵥ E ∈ (line[ℝ, B, C]).direction := by
    rw [← hAD.direction_eq]
    exact AffineSubspace.vsub_mem_direction (left_mem_affineSpan_pair ℝ A D) hE
  apply hA
  simpa using AffineSubspace.vadd_mem_of_mem_direction hv hE'

/-- In a parallelogram `ABCD` (here only `AD ∥ BC` is needed), if `A, B, C` are non-collinear then so are
`B, A, D`. This matches the non-collinear triples of the two I.42 statements after relabelling. -/
lemma ai_swap_of_parallel {A B C D : Pt} (h : AffineIndependent ℝ ![A, B, C])
    (hAD : line[ℝ, A, D] ∥ line[ℝ, B, C]) : AffineIndependent ℝ ![B, A, D] := by
  have hAB := ne01 h
  have hC : C ∉ line[ℝ, A, B] := by
    intro hC
    rw [affineIndependent_iff_not_collinear_set] at h
    apply h
    have h' := collinear_insert_of_mem_affineSpan_pair hC
    convert h' using 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [affineIndependent_iff_not_collinear_set]
  intro hc
  have hD : D ∈ line[ℝ, A, B] :=
    hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAB
  have hle : line[ℝ, A, D] ≤ line[ℝ, A, B] := by
    apply affineSpan_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact hD
  have hv : C -ᵥ B ∈ (line[ℝ, A, B]).direction := by
    apply AffineSubspace.direction_le hle
    rw [hAD.direction_eq]
    exact AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ B C) (left_mem_affineSpan_pair ℝ B C)
  apply hC
  simpa using AffineSubspace.vadd_mem_of_mem_direction hv (right_mem_affineSpan_pair ℝ A B)

end OldestOpen.Euclid.BookI.Fidelity.Prop39to42

namespace OldestOpen.Euclid.BookI

open Fidelity.Prop39to42

/-- I.39: same points and hypotheses; the main conclusion has the extra `l ≠ BC`, which follows from `A ∈ l` and
`ABC` being a triangle. -/
theorem Prop39_equiv : OldestOpen.Euclid.BookI.Prop39 ↔ OldestOpen.Euclid.BookI.Alt.Prop39 := by
  constructor
  · intro h A B C D hABC hDBC hside harea
    obtain ⟨l, hA, hD, hpar, _⟩ := h A B C D hABC hDBC hside harea
    exact ⟨l, hpar, hA, hD⟩
  · intro h A B C D hABC hDBC hside harea
    obtain ⟨l, hpar, hA, hD⟩ := h A B C D hABC hDBC hside harea
    exact ⟨l, hA, hD, hpar, ne_baseLine hABC hA⟩

/-- I.40: same points and hypotheses (in the same order); the main conclusion has the extra `l ≠ BC`, which follows
from `A ∈ l` and `ABC` being a triangle. -/
theorem Prop40_equiv : OldestOpen.Euclid.BookI.Prop40 ↔ OldestOpen.Euclid.BookI.Alt.Prop40 := by
  constructor
  · intro h A B C D E F hABC hDEF hE hF hbase hside harea
    obtain ⟨l, hA, hD, hpar, _⟩ := h A B C D E F hABC hDEF hE hF hbase hside harea
    exact ⟨l, hpar, hA, hD⟩
  · intro h A B C D E F hABC hDEF hE hF hbase hside harea
    obtain ⟨l, hpar, hA, hD⟩ := h A B C D E F hABC hDEF hE hF hbase hside harea
    exact ⟨l, hA, hD, hpar, ne_baseLine hABC hA⟩

/-- I.41: same points and conclusion; the second file's extra hypothesis that `EBC` is a triangle follows from the
shared ones (`ai_of_mem_parallel`). -/
theorem Prop41_equiv : OldestOpen.Euclid.BookI.Prop41 ↔ OldestOpen.Euclid.BookI.Alt.Prop41 := by
  constructor
  · intro h A B C D E hABC h1 h2 _ hE
    exact h A B C D E hABC h1 h2 hE
  · intro h A B C D E hABC h1 h2 hE
    exact h A B C D E hABC h1 h2 (ai_of_mem_parallel hABC h2 hE) hE

/-- I.42: same given points and hypotheses. The parallelogram `KLMN` of the main file (angle at `K`) is the
parallelogram `FEKG` of the second file (angle at `E`) relabelled: `(K, L, M, N) = (E, F, G, K)`, and back
`(F, E, K, G) = (L, K, N, M)`. Lines are unordered pairs (`Set.pair_comm`), parallelism is symmetric, the vertex
sets agree, `∠` is symmetric in its outer points (`angle_comm`), and the two non-collinear triples imply each
other in a parallelogram (`ai_swap_of_parallel`). -/
theorem Prop42_equiv : OldestOpen.Euclid.BookI.Prop42 ↔ OldestOpen.Euclid.BookI.Alt.Prop42 := by
  constructor
  · intro h A B C P D Q hABC hPDQ
    obtain ⟨K, L, M, N, hK, hL, hM, hN, hKLM, h1, h2, hang, harea⟩ := h A B C P D Q hABC hPDQ
    refine ⟨L, K, N, M, hL, hK, hN, hM, ai_swap_of_parallel hKLM h2, ?_, h2.symm, ?_, ?_⟩
    · rwa [Set.pair_comm L K, Set.pair_comm M N]
    · convert harea using 3
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · rw [angle_comm]
      exact hang
  · intro h A B C P D Q hABC hPDQ
    obtain ⟨F, E, K, G, hF, hE, hK, hG, hFEK, h1, h2, harea, hang⟩ := h A B C P D Q hABC hPDQ
    refine ⟨E, F, G, K, hE, hF, hG, hK, ai_swap_of_parallel hFEK h2, ?_, h2.symm, ?_, ?_⟩
    · rwa [Set.pair_comm E F, Set.pair_comm K G]
    · rw [angle_comm]
      exact hang
    · convert harea using 3
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

end OldestOpen.Euclid.BookI

end

/-!
## Propositions 43–46

Each `_equiv` theorem turns one statement into the other; no proof shows either side true.

* **I.43.** The two files letter the figure differently: the main file's `F` (on `DC`) and `G` (on `BC`) are the
  second file's `G` (on `CD`) and `F` (on `BC`). The main file places `E, F, H, G` on the (extended) sides and asks
  `EKF ∥ BC`, `HKG ∥ AB`; the second file places them strictly inside the sides and asks `AEKH`, `KFCG` to be
  parallelograms. `config43` proves, for all points, that under the shared hypotheses (`ABCD` a parallelogram, `K`
  strictly between `A` and `C`) the two sets of conditions are equivalent (both force `E = A + t(B - A)`,
  `H = A + t(D - A)`, and the points on `BC`, `DC` to be `B + t(C - B)`, `D + t(C - D)`, where `K = A + t(C - A)`).
  The conclusions are then the same equation.
* **I.44.** The same statement, except that one parallelism is written in the other order (`Parallel.symm`).
* **I.45.** Both files give the figure as a nonempty finite family of non-overlapping triangles (pairwise disjoint
  interiors). They differ only in how they write it: `Fin n` with `0 < n` and three maps `P, Q, R` (main) versus
  `Fin (n + 1)` and one map `T i : Fin 3 → Pt` (second), `Pairwise` versus `∀ i j, i ≠ j → …`, and "`K, F, L` not
  collinear" versus "`F, K, M` not collinear", which agree once `KF ∥ ML` (`pgram_iff`). `concl45_iff` translates
  the conclusions; `Prop45_equiv` reindexes and translates the hypotheses.
* **I.46.** Literally the same statement (`Iff.rfl`).
-/

section

namespace OldestOpen.Euclid.BookI

open EuclideanGeometry Affine

namespace Fidelity.Prop43to46

/-- The 2×2 determinant (cross product) of two vectors of the plane. -/
noncomputable def det2 (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

lemma ext2 {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

lemma ne_iff2 {p q : Pt} : p ≠ q ↔ p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
  constructor
  · intro h; by_contra h'; rw [not_or, not_not, not_not] at h'; exact h (ext2 h'.1 h'.2)
  · rintro (h | h) rfl <;> exact h rfl

lemma mem_line_iff {a b p : Pt} : p ∈ line[ℝ, a, b] ↔ ∃ r : ℝ, p = a + r • (b - a) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, by abel⟩
  · rintro ⟨r, rfl⟩; exact ⟨r, by abel⟩

lemma mem_line_det {a b p : Pt} (hab : a ≠ b) : p ∈ line[ℝ, a, b] ↔ det2 (b - a) (p - a) = 0 := by
  rw [mem_line_iff]
  constructor
  · rintro ⟨r, rfl⟩; simp [det2]; ring
  · intro h
    simp only [det2, PiLp.sub_apply] at h
    rcases ne_iff2.1 hab with h0 | h0
    · have h0' : b 0 - a 0 ≠ 0 := sub_ne_zero.2 (Ne.symm h0)
      refine ⟨(p 0 - a 0) / (b 0 - a 0), ext2 ?_ ?_⟩
      · simp; field_simp; ring
      · simp; field_simp; linear_combination h
    · have h0' : b 1 - a 1 ≠ 0 := sub_ne_zero.2 (Ne.symm h0)
      refine ⟨(p 1 - a 1) / (b 1 - a 1), ext2 ?_ ?_⟩
      · simp; field_simp; linear_combination -h
      · simp; field_simp; ring

/-- Parallel lines have proportional direction vectors. -/
lemma par_det {a b c d : Pt} (h : line[ℝ, a, b] ∥ line[ℝ, c, d]) : det2 (b - a) (d - c) = 0 := by
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair,
    Submodule.span_singleton_eq_span_singleton] at h
  obtain ⟨z, hz⟩ := h
  have h0 := congrArg (fun v : Pt => v 0) hz
  have h1 := congrArg (fun v : Pt => v 1) hz
  simp only [Units.smul_def, PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply, smul_eq_mul] at h0 h1
  simp only [det2, PiLp.sub_apply]
  linear_combination (b 0 - a 0) * h1 - (b 1 - a 1) * h0

/-- Lines through pairs of points with equal difference vectors are parallel. -/
lemma par_of_eq {a b c d : Pt} (h : a - b = c - d) : line[ℝ, a, b] ∥ line[ℝ, c, d] := by
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair]
  simp only [vsub_eq_sub, h]

lemma affInd_iff {a b c : Pt} : AffineIndependent ℝ ![a, b, c] ↔ det2 (b - a) (c - a) ≠ 0 := by
  rw [affineIndependent_iff_not_collinear_set, not_iff_not,
    collinear_iff_of_mem (p₀ := a) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r1, hr1⟩ := hv b (by simp)
    obtain ⟨r2, hr2⟩ := hv c (by simp)
    rw [hr1, hr2]; simp [det2]; ring
  · intro h
    by_cases hab : a = b
    · subst hab
      refine ⟨c - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · obtain ⟨r, hr⟩ := (mem_line_iff).1 ((mem_line_det hab).2 h)
      refine ⟨b - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨r, by rw [hr]; simp [add_comm]⟩

/-- A point strictly inside the segment `ab`. -/
lemma sbtw_of {a b : Pt} {r : ℝ} (hab : a ≠ b) (h0 : 0 < r) (h1 : r < 1) :
    Sbtw ℝ a (a + r • (b - a)) b := by
  have : a + r • (b - a) = AffineMap.lineMap a b r := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  rw [this, sbtw_lineMap_iff]
  exact ⟨hab, h0, h1⟩

/-- **I.43, the hypotheses agree.** Given the shared hypotheses (`ABCD` a parallelogram, `K` strictly between `A`
and `C`), the main file's conditions on `E, F, G, H` (main letters: `F` on `DC`, `G` on `BC`) hold exactly when the
second file's conditions hold for `E, G, F, H` (its `F` on `BC` is the main `G`, its `G` on `CD` is the main `F`). -/
lemma config43 {A B C D E F G H K : Pt}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hABDC : line[ℝ, A, B] ∥ line[ℝ, D, C])
    (hADBC : line[ℝ, A, D] ∥ line[ℝ, B, C]) (hK : Sbtw ℝ A K C) :
    (E ∈ line[ℝ, A, B] ∧ F ∈ line[ℝ, D, C] ∧ K ∈ line[ℝ, E, F] ∧ line[ℝ, E, F] ∥ line[ℝ, B, C] ∧
      H ∈ line[ℝ, A, D] ∧ G ∈ line[ℝ, B, C] ∧ K ∈ line[ℝ, H, G] ∧ line[ℝ, H, G] ∥ line[ℝ, A, B]) ↔
    (Sbtw ℝ A E B ∧ Sbtw ℝ A H D ∧ line[ℝ, A, E] ∥ line[ℝ, H, K] ∧ line[ℝ, E, K] ∥ line[ℝ, A, H] ∧
      Sbtw ℝ B G C ∧ Sbtw ℝ D F C ∧ line[ℝ, K, G] ∥ line[ℝ, F, C] ∧ line[ℝ, G, C] ∥ line[ℝ, K, F]) := by
  have hΔ := affInd_iff.1 hABC
  have p1 := par_det hABDC
  have p2 := par_det hADBC
  simp only [det2, PiLp.sub_apply] at hΔ p1 p2
  -- the parallelogram: `D = A + (C - B)`
  have hD : D = A + (C - B) := by
    apply ext2
    · have e0 : ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) *
          (D 0 - (A 0 + (C 0 - B 0))) = 0 := by
        linear_combination (B 0 - A 0) * p2 - (C 0 - B 0) * p1
      have := (mul_eq_zero.1 e0).resolve_left hΔ
      simp; linarith
    · have e1 : ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) *
          (D 1 - (A 1 + (C 1 - B 1))) = 0 := by
        linear_combination (B 1 - A 1) * p2 - (C 1 - B 1) * p1
      have := (mul_eq_zero.1 e1).resolve_left hΔ
      simp; linarith
  subst hD
  have hAB : A ≠ B := by rintro rfl; apply hΔ; ring
  have hBC : B ≠ C := by rintro rfl; apply hΔ; ring
  have hAD : A ≠ A + (C - B) := by
    intro h; apply hBC
    have h0 := congrArg (fun p : Pt => p 0) h
    have h1 := congrArg (fun p : Pt => p 1) h
    simp only [PiLp.add_apply, PiLp.sub_apply] at h0 h1
    exact ext2 (by linarith) (by linarith)
  have hDC : A + (C - B) ≠ C := by
    intro h; apply hAB
    have h0 := congrArg (fun p : Pt => p 0) h
    have h1 := congrArg (fun p : Pt => p 1) h
    simp only [PiLp.add_apply, PiLp.sub_apply] at h0 h1
    exact ext2 (by linarith) (by linarith)
  -- `K = A + t (C - A)` with `0 < t < 1`
  obtain ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hKA, hKC⟩ := hK
  have ht0' : t ≠ 0 := by rintro rfl; simp at hKA
  have ht1' : t ≠ 1 := by rintro rfl; simp at hKC
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
  have htlt : t < 1 := lt_of_le_of_ne ht1 ht1'
  set Δ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) with hΔdef
  constructor
  · -- main conditions → second file's conditions
    rintro ⟨hE, hF, hKEF, hEFBC, hH, hG, hKHG, hHGAB⟩
    obtain ⟨e, rfl⟩ := mem_line_iff.1 hE
    obtain ⟨f, rfl⟩ := mem_line_iff.1 hF
    obtain ⟨h, rfl⟩ := mem_line_iff.1 hH
    obtain ⟨g, rfl⟩ := mem_line_iff.1 hG
    obtain ⟨k, hk⟩ := mem_line_iff.1 hKEF
    obtain ⟨k', hk'⟩ := mem_line_iff.1 hKHG
    have q1 := par_det hEFBC
    have q2 := par_det hHGAB
    have hk0 := congrArg (fun p : Pt => p 0) hk
    have hk1 := congrArg (fun p : Pt => p 1) hk
    have hk'0 := congrArg (fun p : Pt => p 0) hk'
    have hk'1 := congrArg (fun p : Pt => p 1) hk'
    simp only [det2, AffineMap.lineMap_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      vsub_eq_sub, vadd_eq_add, smul_eq_mul] at q1 q2 hk0 hk1 hk'0 hk'1
    have hfe : f = e := by
      have : Δ * (f - e) = 0 := by rw [hΔdef]; linear_combination q1
      have := (mul_eq_zero.1 this).resolve_left hΔ
      linarith
    subst hfe
    have hte : t = f := by
      have : Δ * (t - f) = 0 := by
        rw [hΔdef]; linear_combination (C 1 - B 1) * hk0 - (C 0 - B 0) * hk1
      have := (mul_eq_zero.1 this).resolve_left hΔ
      linarith
    subst hte
    have hgh : g = h := by
      have : Δ * (g - h) = 0 := by rw [hΔdef]; linear_combination -q2
      have := (mul_eq_zero.1 this).resolve_left hΔ
      linarith
    subst hgh
    have hth : t = g := by
      have : Δ * (t - g) = 0 := by
        rw [hΔdef]; linear_combination (B 0 - A 0) * hk'1 - (B 1 - A 1) * hk'0
      have := (mul_eq_zero.1 this).resolve_left hΔ
      linarith
    subst hth
    refine ⟨sbtw_of hAB htpos htlt, sbtw_of hAD htpos htlt, par_of_eq ?_, par_of_eq ?_,
      sbtw_of hBC htpos htlt, sbtw_of hDC htpos htlt, par_of_eq ?_, par_of_eq ?_⟩ <;>
    apply ext2 <;>
    simp only [AffineMap.lineMap_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      vsub_eq_sub, vadd_eq_add, smul_eq_mul] <;> ring
  · -- second file's conditions → main conditions
    rintro ⟨hE, hH, q1, q2, hG, hF, q3, q4⟩
    obtain ⟨⟨e, -, rfl⟩, hEA, -⟩ := hE
    obtain ⟨⟨h, -, rfl⟩, hHA, -⟩ := hH
    obtain ⟨⟨g, -, rfl⟩, -, hGC⟩ := hG
    obtain ⟨⟨f, -, rfl⟩, -, hFC⟩ := hF
    have he : e ≠ 0 := by rintro rfl; simp at hEA
    have hh : h ≠ 0 := by rintro rfl; simp at hHA
    have hg : g ≠ 1 := by rintro rfl; simp at hGC
    have hf : f ≠ 1 := by rintro rfl; simp at hFC
    have r1 := par_det q1
    have r2 := par_det q2
    have r3 := par_det q3
    have r4 := par_det q4
    simp only [det2, AffineMap.lineMap_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      vsub_eq_sub, vadd_eq_add, smul_eq_mul] at r1 r2 r3 r4
    have hth : t = h := by
      have : e * Δ * (t - h) = 0 := by rw [hΔdef]; linear_combination r1
      have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero he hΔ)
      linarith
    have hte : t = e := by
      have : h * Δ * (t - e) = 0 := by rw [hΔdef]; linear_combination r2
      have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero hh hΔ)
      linarith
    have htg : t = g := by
      have : (1 - f) * Δ * (g - t) = 0 := by rw [hΔdef]; linear_combination -r3
      have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero (sub_ne_zero.2 (Ne.symm hf)) hΔ)
      linarith
    have htf : t = f := by
      have : (1 - g) * Δ * (f - t) = 0 := by rw [hΔdef]; linear_combination -r4
      have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero (sub_ne_zero.2 (Ne.symm hg)) hΔ)
      linarith
    subst hth
    subst hte
    subst htg
    subst htf
    refine ⟨mem_line_iff.2 ⟨t, ?_⟩, mem_line_iff.2 ⟨t, ?_⟩, mem_line_iff.2 ⟨t, ?_⟩, par_of_eq ?_,
      mem_line_iff.2 ⟨t, ?_⟩, mem_line_iff.2 ⟨t, ?_⟩, mem_line_iff.2 ⟨t, ?_⟩, par_of_eq ?_⟩ <;>
    apply ext2 <;>
    simp only [AffineMap.lineMap_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      vsub_eq_sub, vadd_eq_add, smul_eq_mul] <;> ring

/-- `Set.range ![a, b, c] = {a, b, c}`. -/
lemma range3 (a b c : Pt) : Set.range ![a, b, c] = {a, b, c} := by
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]

lemma iUnion_range3 {ι : Type*} (P Q R : ι → Pt) :
    (⋃ i, Set.range ![P i, Q i, R i]) = Set.range P ∪ Set.range Q ∪ Set.range R := by
  ext x
  simp only [range3, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
    Set.mem_range]
  constructor
  · rintro ⟨i, rfl | rfl | rfl⟩
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩
  · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr (Or.inl rfl)⟩
    · exact ⟨i, Or.inr (Or.inr rfl)⟩

/-- For a quadrilateral `KFLM` with `KF ∥ ML`, "`K, F, L` not collinear" (main file) and "`F, K, M` not
collinear" (second file) are the same condition. -/
lemma pgram_iff {K F L M : Pt} (h : line[ℝ, K, F] ∥ line[ℝ, M, L]) :
    AffineIndependent ℝ ![K, F, L] ↔ AffineIndependent ℝ ![F, K, M] := by
  have q := par_det h
  rw [affInd_iff, affInd_iff]
  simp only [det2, PiLp.sub_apply] at q ⊢
  constructor
  · intro h1 h2; apply h1; linear_combination q - h2
  · intro h1 h2; apply h1; linear_combination q - h2

/-- **I.45, the conclusions agree.** For a figure given as the triangles `P i Q i R i`, the second file's conclusion
(with `T i = ![P i, Q i, R i]`) and the main file's conclusion say the same thing. -/
lemma concl45_iff {ι : Type*} (P Q R : ι → Pt) (X Y Z : Pt) :
    (∃ K F L M : Pt,
      Constructible ((⋃ i, Set.range ![P i, Q i, R i]) ∪ {X, Y, Z}) K ∧
      Constructible ((⋃ i, Set.range ![P i, Q i, R i]) ∪ {X, Y, Z}) F ∧
      Constructible ((⋃ i, Set.range ![P i, Q i, R i]) ∪ {X, Y, Z}) L ∧
      Constructible ((⋃ i, Set.range ![P i, Q i, R i]) ∪ {X, Y, Z}) M ∧
      AffineIndependent ℝ ![F, K, M] ∧
      line[ℝ, K, F] ∥ line[ℝ, M, L] ∧ line[ℝ, F, L] ∥ line[ℝ, K, M] ∧
      ∠ F K M = ∠ X Y Z ∧
      area (convexHull ℝ {K, F, L, M}) = area (⋃ i, convexHull ℝ (Set.range ![P i, Q i, R i]))) ↔
    (∃ K F L M : Pt,
      Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) K ∧
      Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) F ∧
      Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) L ∧
      Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) M ∧
      AffineIndependent ℝ ![K, F, L] ∧
      line[ℝ, K, F] ∥ line[ℝ, M, L] ∧ line[ℝ, K, M] ∥ line[ℝ, F, L] ∧
      ∠ F K M = ∠ X Y Z ∧
      area (convexHull ℝ {K, F, L, M}) = area (⋃ i, convexHull ℝ {P i, Q i, R i})) := by
  rw [iUnion_range3]
  simp only [range3]
  refine exists_congr fun K => exists_congr fun F => exists_congr fun L => exists_congr fun M => ?_
  constructor
  · rintro ⟨hK, hF, hL, hM, hi, p1, p2, ha, har⟩
    exact ⟨hK, hF, hL, hM, (pgram_iff p1).2 hi, p1, p2.symm, ha, har⟩
  · rintro ⟨hK, hF, hL, hM, hi, p1, p2, ha, har⟩
    exact ⟨hK, hF, hL, hM, (pgram_iff p1).1 hi, p1, p2.symm, ha, har⟩

end Fidelity.Prop43to46

open Fidelity.Prop43to46

/-- **euclid-i-prop-43.** The two formalizations of I.43 are equivalent: instantiate each with the other's points
(the main `F`, `G` are the second file's `G`, `F`) and translate the hypotheses with `config43`; the conclusions are
then literally the same equation. -/
theorem Prop43_equiv : OldestOpen.Euclid.BookI.Prop43 ↔ OldestOpen.Euclid.BookI.Alt.Prop43 := by
  constructor
  · intro h A B C D E F G H K hABC hABDC hBCAD hK hE hH q1 q2 hF hG q3 q4
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ :=
      (config43 (E := E) (F := G) (G := F) (H := H) hABC hABDC hBCAD.symm hK).2
        ⟨hE, hH, q1, q2, hF, hG, q3, q4⟩
    exact h A B C D E G F H K hABC hABDC hBCAD.symm hK m1 m2 m3 m4 m5 m6 m7 m8
  · intro h A B C D E F G H K hABC hABDC hADBC hK hE hF hKEF hEFBC hH hG hKHG hHGAB
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
      (config43 hABC hABDC hADBC hK).1 ⟨hE, hF, hKEF, hEFBC, hH, hG, hKHG, hHGAB⟩
    exact h A B C D E G F H K hABC hABDC hADBC.symm hK a1 a2 a3 a4 a5 a6 a7 a8

/-- **euclid-i-prop-44.** The two formalizations of I.44 are equivalent: the same quantifiers, hypotheses and
conjuncts, except that one parallelism (`AL ∥ BM` / `BM ∥ AL`) is written in the other order. -/
theorem Prop44_equiv : OldestOpen.Euclid.BookI.Prop44 ↔ OldestOpen.Euclid.BookI.Alt.Prop44 := by
  constructor
  · intro h A B P Q R X Y Z hAB hPQR hXYZ
    obtain ⟨M, L, h1, h2, h3, h4, h5, h6, h7⟩ := h A B P Q R X Y Z hAB hPQR hXYZ
    exact ⟨M, L, h1, h2, h3, h4, h5.symm, h6, h7⟩
  · intro h A B P Q R X Y Z hAB hPQR hXYZ
    obtain ⟨M, L, h1, h2, h3, h4, h5, h6, h7⟩ := h A B P Q R X Y Z hAB hPQR hXYZ
    exact ⟨M, L, h1, h2, h3, h4, h5.symm, h6, h7⟩

/-- **euclid-i-prop-45.** The two formalizations of I.45 are equivalent. From the main statement to the second: a
family `T : Fin (n + 1) → Fin 3 → Pt` is `T i = ![P i, Q i, R i]` with `P i = T i 0` etc., and `n + 1 > 0`. From the
second to the main: `n > 0` is `m + 1`, and `T i := ![P i, Q i, R i]`. In both directions `Set.range ![a, b, c]` is
`{a, b, c}` (`range3`), which turns the non-overlap hypothesis of one into that of the other (`Pairwise r` unfolds to
`∀ i j, i ≠ j → r i j`), and `concl45_iff` translates the conclusions. -/
theorem Prop45_equiv : OldestOpen.Euclid.BookI.Prop45 ↔ OldestOpen.Euclid.BookI.Alt.Prop45 := by
  constructor
  · intro h n T X Y Z hind hdisj hXYZ
    obtain ⟨P, Q, R, rfl⟩ : ∃ P Q R : Fin (n + 1) → Pt, T = fun i => ![P i, Q i, R i] :=
      ⟨fun i => T i 0, fun i => T i 1, fun i => T i 2, by funext i j; fin_cases j <;> rfl⟩
    have hdisj' : Pairwise (fun i j => Disjoint (interior (convexHull ℝ {P i, Q i, R i}))
        (interior (convexHull ℝ {P j, Q j, R j}))) := by
      intro i j hij
      simpa only [range3] using hdisj i j hij
    exact (concl45_iff P Q R X Y Z).2 (h (n + 1) P Q R X Y Z n.succ_pos hind hdisj' hXYZ)
  · intro h n P Q R X Y Z hn hind hdisj hXYZ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
    have hdisj' : ∀ i j : Fin (m + 1), i ≠ j →
        Disjoint (interior (convexHull ℝ (Set.range ![P i, Q i, R i])))
          (interior (convexHull ℝ (Set.range ![P j, Q j, R j]))) := by
      intro i j hij
      simpa only [range3] using hdisj hij
    exact (concl45_iff P Q R X Y Z).1 (h m (fun i => ![P i, Q i, R i]) X Y Z hind hdisj' hXYZ)

/-- **euclid-i-prop-46.** The two formalizations of I.46 are literally the same statement. -/
theorem Prop46_equiv : OldestOpen.Euclid.BookI.Prop46 ↔ OldestOpen.Euclid.BookI.Alt.Prop46 := Iff.rfl

end OldestOpen.Euclid.BookI

end

/-!
## Propositions 47–48

Each pair is proved equivalent by transforming one statement into the other. No proof uses the
truth of either statement (in particular, neither the Pythagorean theorem nor the area of a
square is used).

Both files quantify over a triangle `ABC` with the (hypothesised or concluded) right angle at `A`, and over any three
squares (Def. 22: equilateral and right-angled quadrilaterals) on `BC`, `BA`, `AC`; "equal" is equal area of the
convex hulls. They differ only in how the free vertices of the squares are named and how the square conditions are
written:

* **Vertex names.** On `BC` the main file's square is `B D E C` (`D` next to `B`), the second file's is `b c d e`
  (`d` next to `c`), so the main file's `D`, `E` are the second file's `e`, `d`. On `AC` the main file's square is
  `A H K C` (`H` next to `A`), the second file's is `a c h k` (`h` next to `c`), so `H`, `K` are `k`, `h`. On `BA` the
  names agree (`B F G A` and `a b f g`). The proofs instantiate each statement with this relabelling.
* **The square conditions.** The main file writes a square `X X' Y' Y` on `XY` as a chain of equal sides ending in
  `XY` plus four right angles; the second file writes each of the three other sides equal to the side `p q` plus
  four right angles, in another order and with angles written from the other end. `square_iff_left` and
  `square_iff_right` prove the two forms equivalent for all points (`dist_comm`, `angle_comm`, transitivity).
* **The vertex sets.** The convex hulls are of the same four points listed in another order
  (`quad_swap`, `quad_rot`).
-/

section

open EuclideanGeometry Real

namespace OldestOpen.Euclid.BookI

open EuclideanGeometry Real

namespace Fidelity.Prop47to48

/-- The main file's square `X X' Y' Y` on `XY` is the second file's square `p q r s` on `pq` with `p = X`, `q = Y`,
`r = Y'`, `s = X'` (used for the squares on `BC` and on `AC`). -/
theorem square_iff_left (X X' Y' Y : Pt) :
    (dist X X' = dist X' Y' ∧ dist X' Y' = dist Y' Y ∧ dist Y' Y = dist Y X ∧
      ∠ Y X X' = π / 2 ∧ ∠ X X' Y' = π / 2 ∧ ∠ X' Y' Y = π / 2 ∧ ∠ Y' Y X = π / 2) ↔
    (dist Y Y' = dist X Y ∧ dist Y' X' = dist X Y ∧ dist X' X = dist X Y ∧
      ∠ X' X Y = π / 2 ∧ ∠ X Y Y' = π / 2 ∧ ∠ Y Y' X' = π / 2 ∧ ∠ Y' X' X = π / 2) := by
  rw [angle_comm Y X X', angle_comm X X' Y', angle_comm X' Y' Y, angle_comm Y' Y X,
    dist_comm Y Y', dist_comm Y' X', dist_comm X' X, dist_comm X Y]
  constructor
  · rintro ⟨h1, h2, h3, a1, a2, a3, a4⟩
    exact ⟨h3, h2.trans h3, h1.trans (h2.trans h3), a1, a4, a3, a2⟩
  · rintro ⟨r1, r2, r3, b1, b2, b3, b4⟩
    exact ⟨r3.trans r2.symm, r2.trans r1.symm, r1, b1, b4, b3, b2⟩

/-- The main file's square `X X' Y' Y` on `XY` is the second file's square `p q r s` on `pq` with `p = Y`, `q = X`,
`r = X'`, `s = Y'` (used for the square on `BA`). -/
theorem square_iff_right (X X' Y' Y : Pt) :
    (dist X X' = dist X' Y' ∧ dist X' Y' = dist Y' Y ∧ dist Y' Y = dist Y X ∧
      ∠ Y X X' = π / 2 ∧ ∠ X X' Y' = π / 2 ∧ ∠ X' Y' Y = π / 2 ∧ ∠ Y' Y X = π / 2) ↔
    (dist X X' = dist Y X ∧ dist X' Y' = dist Y X ∧ dist Y' Y = dist Y X ∧
      ∠ Y' Y X = π / 2 ∧ ∠ Y X X' = π / 2 ∧ ∠ X X' Y' = π / 2 ∧ ∠ X' Y' Y = π / 2) := by
  constructor
  · rintro ⟨h1, h2, h3, a1, a2, a3, a4⟩
    exact ⟨h1.trans (h2.trans h3), h2.trans h3, h3, a4, a1, a2, a3⟩
  · rintro ⟨r1, r2, r3, b1, b2, b3, b4⟩
    exact ⟨r1.trans r2.symm, r2.trans r3.symm, r3, b2, b3, b4, b1⟩

/-- The same four vertices, listed in another order. -/
theorem quad_swap (P Q R S : Pt) : ({P, Q, R, S} : Set Pt) = {P, S, R, Q} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The same four vertices, listed in another order. -/
theorem quad_rot (P Q R S : Pt) : ({P, Q, R, S} : Set Pt) = {S, P, Q, R} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end Fidelity.Prop47to48

open Fidelity.Prop47to48

/-- I.47: the two statements agree for every triangle and every choice of squares. The main file's `D, E` (square on
`BC`) and `H, K` (square on `AC`) are the second file's `e, d` and `k, h`; the square conditions agree by
`square_iff_left` / `square_iff_right`, and the convex hulls are of the same vertex sets. -/
theorem Prop47_equiv : OldestOpen.Euclid.BookI.Prop47 ↔ OldestOpen.Euclid.BookI.Alt.Prop47 := by
  constructor
  · intro hm a b c d e f g h k hT hA hbc hab hac
    have hx := hm a b c e d f g k h hT hA ((square_iff_left b e d c).2 hbc)
      ((square_iff_right b f g a).2 hab) ((square_iff_left a k h c).2 hac)
    rwa [quad_swap b e d c, quad_rot b f g a, quad_swap a k h c] at hx
  · intro ha A B C D E F G H K hT hA hBC hBA hAC
    have hx := ha A B C E D F G K H hT hA ((square_iff_left B D E C).1 hBC)
      ((square_iff_right B F G A).1 hBA) ((square_iff_left A H K C).1 hAC)
    rw [quad_swap B D E C, quad_rot B F G A, quad_swap A H K C]
    exact hx

/-- I.48: the two statements agree for every triangle and every choice of squares, under the same relabelling as
I.47 (`D, E ↦ e, d`, `H, K ↦ k, h`); the hypotheses agree part by part and the conclusion is the same. -/
theorem Prop48_equiv : OldestOpen.Euclid.BookI.Prop48 ↔ OldestOpen.Euclid.BookI.Alt.Prop48 := by
  constructor
  · intro hm a b c d e f g h k hT hbc hab hac harea
    refine hm a b c e d f g k h hT ((square_iff_left b e d c).2 hbc)
      ((square_iff_right b f g a).2 hab) ((square_iff_left a k h c).2 hac) ?_
    rw [quad_swap b e d c, quad_rot b f g a, quad_swap a k h c]
    exact harea
  · intro ha A B C D E F G H K hT hBC hBA hAC harea
    refine ha A B C E D F G K H hT ((square_iff_left B D E C).1 hBC)
      ((square_iff_right B F G A).1 hBA) ((square_iff_left A H K C).1 hAC) ?_
    rw [quad_swap B D E C, quad_rot B F G A, quad_swap A H K C] at harea
    exact harea

end OldestOpen.Euclid.BookI

end
