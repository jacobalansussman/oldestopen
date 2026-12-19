import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Euclid, *Elements* Book II

The Book II entries of Oldest Open: Propositions 1–14 and the porism to II.4. Each entry's statement is a `Prop`
named after it (`Prop01`, …, `Prop04Cor`, …, `Prop14`) and is proved true by `<Name>_true`.

Text: Heiberg's critical edition (*Euclidis Elementa* I, Teubner, 1883), with Heath's English (1908) as a
translation aid.

FIDELITY CHOICE (II.1–II.13): "the rectangle contained by `XY` and `ZW`" (τὸ ὑπὸ τῶν … περιεχόμενον ὀρθογώνιον)
is taken by its size, `dist X Y * dist Z W`, and "the square on `XY`" (τὸ ἀπὸ τῆς … τετράγωνον) by its size,
`dist X Y ^ 2`; "equal" is equality of these sizes (Euclid's equality of figures is equality of area). That the area
(Lebesgue measure) of any rectangle with sides `a`, `b` is `a * b`, and of any square on `XY` is `XY²`, is proved in
Book I (`BookI.Prop47to48Aux.area_rectangle`, `area_square_on`). II.14 is stated with real figures and areas, as I.45
is. "A straight line cut at `C`" is `Sbtw ℝ A C B`; "added in a straight line" (προστεθῇ … ἐπʼ εὐθείας) to `AB` is a
point `D` with `Sbtw ℝ A B D`.

The shared notions are in `OldestOpen.Euclid.Basic`; the Book I constructions and area lemmas reused here are in
`OldestOpen.Euclid.BookI`.
-/

namespace OldestOpen.Euclid.BookII

set_option linter.unusedSimpArgs false

open EuclideanGeometry Real Affine
open OldestOpen.Euclid.BookI OldestOpen.Euclid.BookI.Prop43to46Aux OldestOpen.Euclid.BookI.Prop47to48Aux

/-! ## Statements -/

/-- **euclid-elements-ii-1** (Elements II.1).

Heiberg: ἐὰν ὦσι δύο εὐθεῖαι, τμηθῇ δὲ ἡ ἑτέρα αὐτῶν εἰς ὁσαδηποτοῦν τμήματα, τὸ περιεχόμενον ὀρθογώνιον ὑπὸ τῶν
δύο εὐθειῶν ἴσον ἐστὶ τοῖς ὑπό τε τῆς ἀτμήτου καὶ ἑκάστου τῶν τμημάτων περιεχομένοις ὀρθογωνίοις.
"If there be two straight lines, and one of them be cut into any number of segments whatever, the rectangle
contained by the two straight lines is equal to the rectangles contained by the uncut straight line and each of the
segments."

The uncut line is `XY`; the cut line runs from `P 0` to `P n` (`0 < n`), cut at `P 1, …, P (n-1)`: each point
`P (i+1)` lies on the line between the previous cut `P i` and the end `P n`, and no segment is empty. -/
def Prop01 : Prop :=
  ∀ (X Y : Pt) (n : ℕ) (P : ℕ → Pt), 0 < n →
    (∀ i < n, P i ≠ P (i + 1) ∧ Wbtw ℝ (P i) (P (i + 1)) (P n)) →
    dist X Y * dist (P 0) (P n) = ∑ i ∈ Finset.range n, dist X Y * dist (P i) (P (i + 1))

/-- **euclid-elements-ii-2** (Elements II.2).

Heiberg: ἐὰν εὐθεῖα γραμμὴ τμηθῇ, ὡς ἔτυχεν, τὸ ὑπὸ τῆς ὅλης καὶ ἑκατέρου τῶν τμημάτων περιεχόμενον ὀρθογώνιον
ἴσον ἐστὶ τῷ ἀπὸ τῆς ὅλης τετραγώνῳ.
"If a straight line be cut at random, the rectangle contained by the whole and both of the segments is equal to the
square on the whole."

`AB` cut at `C`: `AB·AC + AB·CB = AB²`. -/
def Prop02 : Prop :=
  ∀ A B C : Pt, Sbtw ℝ A C B → dist A B * dist A C + dist A B * dist C B = dist A B ^ 2

/-- **euclid-elements-ii-3** (Elements II.3).

Heiberg: ἐὰν εὐθεῖα γραμμὴ τμηθῇ, ὡς ἔτυχεν, τὸ ὑπὸ τῆς ὅλης καὶ ἑνὸς τῶν τμημάτων περιεχόμενον ὀρθογώνιον ἴσον
ἐστὶ τῷ τε ὑπὸ τῶν τμημάτων περιεχομένῳ ὀρθογωνίῳ καὶ τῷ ἀπὸ τοῦ προειρημένου τμήματος τετραγώνῳ.
"If a straight line be cut at random, the rectangle contained by the whole and one of the segments is equal to the
rectangle contained by the segments and the square on the aforesaid segment."

`AB` cut at `C`, the chosen segment `CB` (either segment, by relabelling): `AB·CB = AC·CB + CB²`. -/
def Prop03 : Prop :=
  ∀ A B C : Pt, Sbtw ℝ A C B → dist A B * dist C B = dist A C * dist C B + dist C B ^ 2

/-- **euclid-elements-ii-4** (Elements II.4).

Heiberg: ἐὰν εὐθεῖα γραμμὴ τμηθῇ, ὡς ἔτυχεν, τὸ ἀπὸ τῆς ὅλης τετράγωνον ἴσον ἐστὶ τοῖς τε ἀπὸ τῶν τμημάτων
τετραγώνοις καὶ τῷ δὶς ὑπὸ τῶν τμημάτων περιεχομένῳ ὀρθογωνίῳ.
"If a straight line be cut at random, the square on the whole is equal to the squares on the segments and twice the
rectangle contained by the segments."

`AB` cut at `C`: `AB² = AC² + CB² + 2·AC·CB`. -/
def Prop04 : Prop :=
  ∀ A B C : Pt, Sbtw ℝ A C B → dist A B ^ 2 = dist A C ^ 2 + dist C B ^ 2 + 2 * (dist A C * dist C B)

/-- **euclid-elements-ii-4c** (Elements II.4, porism).

Heiberg: ἐκ δὴ τούτου φανερόν, ὅτι ἐν τοῖς τετραγώνοις χωρίοις τὰ περὶ τὴν διάμετρον παραλληλόγραμμα τετράγωνά
ἐστιν.
"From this it is manifest that in square areas the parallelograms about the diameter are squares."

A square `ABCD` (Def. 22: equilateral and right-angled, vertices in order) with diameter `AC`; `K` on the diameter
strictly between `A` and `C`; the parallelogram about the diameter at `A` is `AEKH`, with `E` on `AB`, `H` on `AD`,
`EK ∥ AD` and `HK ∥ AB`. Conclusion: `AEKH` is equilateral and right-angled. (The one at `C` is the same
statement with the square relabelled.) -/
def Prop04Cor : Prop :=
  ∀ A B C D E H K : Pt,
    (dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A ∧
      ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2) →
    Sbtw ℝ A K C → E ∈ line[ℝ, A, B] → H ∈ line[ℝ, A, D] →
    line[ℝ, E, K] ∥ line[ℝ, A, D] → line[ℝ, H, K] ∥ line[ℝ, A, B] →
    dist A E = dist E K ∧ dist E K = dist K H ∧ dist K H = dist H A ∧
      ∠ H A E = π / 2 ∧ ∠ A E K = π / 2 ∧ ∠ E K H = π / 2 ∧ ∠ K H A = π / 2

/-- **euclid-elements-ii-5** (Elements II.5).

Heiberg: ἐὰν εὐθεῖα γραμμὴ τμηθῇ εἰς ἴσα καὶ ἄνισα, τὸ ὑπὸ τῶν ἀνίσων τῆς ὅλης τμημάτων περιεχόμενον ὀρθογώνιον
μετὰ τοῦ ἀπὸ τῆς μεταξὺ τῶν τομῶν τετραγώνου ἴσον ἐστὶ τῷ ἀπὸ τῆς ἡμισείας τετραγώνῳ.
"If a straight line be cut into equal and unequal segments, the rectangle contained by the unequal segments of the
whole together with the square on the straight line between the points of section is equal to the square on the
half."

`AB` cut equally at `C` and unequally at `D ≠ C`: `AD·DB + CD² = CB²`. -/
def Prop05 : Prop :=
  ∀ A B C D : Pt, Sbtw ℝ A C B → dist A C = dist C B → Sbtw ℝ A D B → D ≠ C →
    dist A D * dist D B + dist C D ^ 2 = dist C B ^ 2

/-- **euclid-elements-ii-6** (Elements II.6).

Heiberg: ἐὰν εὐθεῖα γραμμὴ τμηθῇ δίχα, προστεθῇ δέ τις αὐτῇ εὐθεῖα ἐπʼ εὐθείας, τὸ ὑπὸ τῆς ὅλης σὺν τῇ προσκειμένῃ
καὶ τῆς προσκειμένης περιεχόμενον ὀρθογώνιον μετὰ τοῦ ἀπὸ τῆς ἡμισείας τετραγώνου ἴσον ἐστὶ τῷ ἀπὸ τῆς
συγκειμένης ἔκ τε τῆς ἡμισείας καὶ τῆς προσκειμένης τετραγώνῳ.
"If a straight line be bisected and a straight line be added to it in a straight line, the rectangle contained by
the whole with the added straight line and the added straight line together with the square on the half is equal to
the square on the straight line made up of the half and the added straight line."

`AB` bisected at `C`, `BD` added: `AD·BD + CB² = CD²`. -/
def Prop06 : Prop :=
  ∀ A B C D : Pt, Sbtw ℝ A C B → dist A C = dist C B → Sbtw ℝ A B D →
    dist A D * dist B D + dist C B ^ 2 = dist C D ^ 2

/-- **euclid-elements-ii-7** (Elements II.7).

Heiberg: ἐὰν εὐθεῖα γραμμὴ τμηθῇ, ὡς ἔτυχεν, τὸ ἀπὸ τῆς ὅλης καὶ τὸ ἀφʼ ἑνὸς τῶν τμημάτων τὰ συναμφότερα τετράγωνα
ἴσα ἐστὶ τῷ τε δὶς ὑπὸ τῆς ὅλης καὶ τοῦ εἰρημένου τμήματος περιεχομένῳ ὀρθογωνίῳ καὶ τῷ ἀπὸ τοῦ λοιποῦ τμήματος
τετραγώνῳ.
"If a straight line be cut at random, the square on the whole and that on one of the segments both together are
equal to twice the rectangle contained by the whole and the said segment and the square on the remaining segment."

`AB` cut at `C`, the said segment `CB`: `AB² + CB² = 2·AB·CB + AC²`. -/
def Prop07 : Prop :=
  ∀ A B C : Pt, Sbtw ℝ A C B → dist A B ^ 2 + dist C B ^ 2 = 2 * (dist A B * dist C B) + dist A C ^ 2

/-- **euclid-elements-ii-8** (Elements II.8).

Heiberg: ἐὰν εὐθεῖα γραμμὴ τμηθῇ, ὡς ἔτυχεν, τὸ τετράκις ὑπὸ τῆς ὅλης καὶ ἑνὸς τῶν τμημάτων περιεχόμενον
ὀρθογώνιον μετὰ τοῦ ἀπὸ τοῦ λοιποῦ τμήματος τετραγώνου ἴσον ἐστὶ τῷ ἀπό τε τῆς ὅλης καὶ τοῦ εἰρημένου τμήματος ὡς
ἀπὸ μιᾶς ἀναγραφέντι τετραγώνῳ.
"If a straight line be cut at random, four times the rectangle contained by the whole and one of the segments
together with the square on the remaining segment is equal to the square described on the whole and the aforesaid
segment as on one straight line."

`AB` cut at `C`, the said segment `CB`: `4·AB·CB + AC² = (AB + CB)²`. -/
def Prop08 : Prop :=
  ∀ A B C : Pt, Sbtw ℝ A C B → 4 * (dist A B * dist C B) + dist A C ^ 2 = (dist A B + dist C B) ^ 2

/-- **euclid-elements-ii-9** (Elements II.9).

Heiberg: ἐὰν εὐθεῖα γραμμὴ τμηθῇ εἰς ἴσα καὶ ἄνισα, τὰ ἀπὸ τῶν ἀνίσων τῆς ὅλης τμημάτων τετράγωνα διπλάσιά ἐστι
τοῦ τε ἀπὸ τῆς ἡμισείας καὶ τοῦ ἀπὸ τῆς μεταξὺ τῶν τομῶν τετραγώνου.
"If a straight line be cut into equal and unequal segments, the squares on the unequal segments of the whole are
double of the square on the half and of the square on the straight line between the points of section."

`AB` cut equally at `C` and unequally at `D ≠ C`: `AD² + DB² = 2·(AC² + CD²)`. -/
def Prop09 : Prop :=
  ∀ A B C D : Pt, Sbtw ℝ A C B → dist A C = dist C B → Sbtw ℝ A D B → D ≠ C →
    dist A D ^ 2 + dist D B ^ 2 = 2 * (dist A C ^ 2 + dist C D ^ 2)

/-- **euclid-elements-ii-10** (Elements II.10).

Heiberg: ἐὰν εὐθεῖα γραμμὴ τμηθῇ δίχα, προστεθῇ δέ τις αὐτῇ εὐθεῖα ἐπʼ εὐθείας, τὸ ἀπὸ τῆς ὅλης σὺν τῇ προσκειμένῃ
καὶ τὸ ἀπὸ τῆς προσκειμένης τὰ συναμφότερα τετράγωνα διπλάσιά ἐστι τοῦ τε ἀπὸ τῆς ἡμισείας καὶ τοῦ ἀπὸ τῆς
συγκειμένης ἔκ τε τῆς ἡμισείας καὶ τῆς προσκειμένης ὡς ἀπὸ μιᾶς ἀναγραφέντος τετραγώνου.
"If a straight line be bisected, and a straight line be added to it in a straight line, the square on the whole
with the added straight line and the square on the added straight line both together are double of the square on
the half and of the square described on the straight line made up of the half and the added straight line as on one
straight line."

`AB` bisected at `C`, `BD` added: `AD² + BD² = 2·(AC² + CD²)`. -/
def Prop10 : Prop :=
  ∀ A B C D : Pt, Sbtw ℝ A C B → dist A C = dist C B → Sbtw ℝ A B D →
    dist A D ^ 2 + dist B D ^ 2 = 2 * (dist A C ^ 2 + dist C D ^ 2)

/-- **euclid-elements-ii-11** (Elements II.11). Construction.

Heiberg: τὴν δοθεῖσαν εὐθεῖαν τεμεῖν ὥστε τὸ ὑπὸ τῆς ὅλης καὶ τοῦ ἑτέρου τῶν τμημάτων περιεχόμενον ὀρθογώνιον
ἴσον εἶναι τῷ ἀπὸ τοῦ λοιποῦ τμήματος τετραγώνῳ.
"To cut a given straight line so that the rectangle contained by the whole and one of the segments is equal to the
square on the remaining segment."

Given `AB` (`A ≠ B`), there is a point `H`, constructible with straightedge and compass from `A` and `B`, strictly
between `A` and `B`, with `AB·HB = AH²`. -/
def Prop11 : Prop :=
  ∀ A B : Pt, A ≠ B →
    ∃ H : Pt, Constructible {A, B} H ∧ Sbtw ℝ A H B ∧ dist A B * dist H B = dist A H ^ 2

/-- **euclid-elements-ii-12** (Elements II.12).

Heiberg: ἐν τοῖς ἀμβλυγωνίοις τριγώνοις τὸ ἀπὸ τῆς τὴν ἀμβλεῖαν γωνίαν ὑποτεινούσης πλευρᾶς τετράγωνον μεῖζόν ἐστι
τῶν ἀπὸ τῶν τὴν ἀμβλεῖαν γωνίαν περιεχουσῶν πλευρῶν τετραγώνων τῷ περιεχομένῳ δὶς ὑπό τε μιᾶς τῶν περὶ τὴν
ἀμβλεῖαν γωνίαν, ἐφʼ ἣν ἡ κάθετος πίπτει, καὶ τῆς ἀπολαμβανομένης ἐκτὸς ὑπὸ τῆς καθέτου πρὸς τῇ ἀμβλείᾳ γωνίᾳ.
"In obtuse-angled triangles the square on the side subtending the obtuse angle is greater than the squares on the
sides containing the obtuse angle by twice the rectangle contained by one of the sides about the obtuse angle, namely
that on which the perpendicular falls, and the straight line cut off outside by the perpendicular towards the obtuse
angle."

Triangle `ABC` with the angle at `A` obtuse; the perpendicular from `B` meets the line `CA` at `D` (`BD ⊥ CA`). Then
`BC² = BA² + AC² + 2·CA·AD`. ("Greater by" is stated as the equality giving the excess; that `D` falls outside,
beyond `A`, is not assumed: it follows.) -/
def Prop12 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → π / 2 < ∠ B A C →
    D ∈ line[ℝ, C, A] → inner ℝ (B - D) (C - A) = 0 →
    dist B C ^ 2 = dist B A ^ 2 + dist A C ^ 2 + 2 * (dist C A * dist A D)

/-- **euclid-elements-ii-13** (Elements II.13).

Heiberg: ἐν τοῖς ὀξυγωνίοις τριγώνοις τὸ ἀπὸ τῆς τὴν ὀξεῖαν γωνίαν ὑποτεινούσης πλευρᾶς τετράγωνον ἔλαττόν ἐστι
τῶν ἀπὸ τῶν τὴν ὀξεῖαν γωνίαν περιεχουσῶν πλευρῶν τετραγώνων τῷ περιεχομένῳ δὶς ὑπό τε μιᾶς τῶν περὶ τὴν ὀξεῖαν
γωνίαν, ἐφʼ ἣν ἡ κάθετος πίπτει, καὶ τῆς ἀπολαμβανομένης ἐντὸς ὑπὸ τῆς καθέτου πρὸς τῇ ὀξείᾳ γωνίᾳ.
"In acute-angled triangles the square on the side subtending the acute angle is less than the squares on the sides
containing the acute angle by twice the rectangle contained by one of the sides about the acute angle, namely that on
which the perpendicular falls, and the straight line cut off within by the perpendicular towards the acute angle."

An acute-angled triangle `ABC` (all three angles acute, as the enunciation says); the acute angle considered is at
`B`; the perpendicular from `A` meets the line `BC` at `D` (`AD ⊥ BC`). Then `AC² + 2·CB·BD = AB² + BC²`. -/
def Prop13 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] →
    ∠ B A C < π / 2 → ∠ A B C < π / 2 → ∠ A C B < π / 2 →
    D ∈ line[ℝ, B, C] → inner ℝ (A - D) (C - B) = 0 →
    dist A C ^ 2 + 2 * (dist C B * dist B D) = dist A B ^ 2 + dist B C ^ 2

/-- **euclid-elements-ii-14** (Elements II.14). Construction.

Heiberg: τῷ δοθέντι εὐθυγράμμῳ ἴσον τετράγωνον συστήσασθαι.
"To construct a square equal to a given rectilineal figure."

As in I.45, a rectilineal figure is given as a nonempty finite union of non-degenerate triangles `P i Q i R i` with
pairwise disjoint interiors. Required: four points `W, X, Y, Z`, each constructible from the triangles' vertices,
forming a square (Def. 22: equilateral and right-angled, vertices in order) whose area equals the figure's. -/
def Prop14 : Prop :=
  ∀ (n : ℕ) (P Q R : Fin n → Pt),
    0 < n →
    (∀ i, AffineIndependent ℝ ![P i, Q i, R i]) →
    Pairwise (fun i j => Disjoint (interior (convexHull ℝ {P i, Q i, R i}))
      (interior (convexHull ℝ {P j, Q j, R j}))) →
    ∃ W X Y Z : Pt,
      Constructible (Set.range P ∪ Set.range Q ∪ Set.range R) W ∧
      Constructible (Set.range P ∪ Set.range Q ∪ Set.range R) X ∧
      Constructible (Set.range P ∪ Set.range Q ∪ Set.range R) Y ∧
      Constructible (Set.range P ∪ Set.range Q ∪ Set.range R) Z ∧
      dist W X = dist X Y ∧ dist X Y = dist Y Z ∧ dist Y Z = dist Z W ∧
      ∠ Z W X = π / 2 ∧ ∠ W X Y = π / 2 ∧ ∠ X Y Z = π / 2 ∧ ∠ Y Z W = π / 2 ∧
      area (convexHull ℝ {W, X, Y, Z}) = area (⋃ i, convexHull ℝ {P i, Q i, R i})

/-! ## Proofs -/

/-- Points obtained from points that are themselves obtainable from `S` are obtainable from `S`. -/
theorem constr_trans {S T : Set Pt} (hT : ∀ t ∈ T, Constructible S t) {p : Pt} (h : Constructible T p) :
    Constructible S p := by
  induction h with
  | base hp => exact hT _ hp
  | lineLine _ _ _ _ hab hcd hne hp1 hp2 iha ihb ihc ihd => exact .lineLine iha ihb ihc ihd hab hcd hne hp1 hp2
  | lineCircle _ _ _ _ hab hp hpc iha ihb ihc ihr => exact .lineCircle iha ihb ihc ihr hab hp hpc
  | circleCircle _ _ _ _ hc hp1 hp2 ih1 ih2 ih3 ih4 => exact .circleCircle ih1 ih2 ih3 ih4 hc hp1 hp2

theorem Prop01_true : Prop01 := by
  intro X Y n P _ h
  rw [← Finset.mul_sum]
  congr 1
  have key : ∀ m ≤ n, dist (P 0) (P n) =
      ∑ i ∈ Finset.range m, dist (P i) (P (i + 1)) + dist (P m) (P n) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [ih (by omega), Finset.sum_range_succ, ← ((h m (by omega)).2.dist_add_dist)]
      ring
  rw [key n le_rfl, dist_self, add_zero]

theorem Prop02_true : Prop02 := by
  intro A B C h
  rw [← h.wbtw.dist_add_dist]; ring

theorem Prop03_true : Prop03 := by
  intro A B C h
  rw [← h.wbtw.dist_add_dist]; ring

theorem Prop04_true : Prop04 := by
  intro A B C h
  rw [← h.wbtw.dist_add_dist]; ring

theorem Prop07_true : Prop07 := by
  intro A B C h
  rw [← h.wbtw.dist_add_dist]; ring

theorem Prop08_true : Prop08 := by
  intro A B C h
  rw [← h.wbtw.dist_add_dist]; ring

theorem Prop05_true : Prop05 := by
  intro A B C D hC hCeq hD _
  have hd : 0 < dist A B := dist_pos.2 hC.left_ne_right
  obtain ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, -, -⟩ := hC
  obtain ⟨⟨s, ⟨hs0, hs1⟩, rfl⟩, -, -⟩ := hD
  simp only [dist_lineMap_left, dist_left_lineMap, dist_lineMap_right, dist_right_lineMap,
    dist_lineMap_lineMap, Real.norm_eq_abs, Real.dist_eq] at hCeq ⊢
  rw [abs_of_nonneg ht0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)] at hCeq
  have ht : t = 1 / 2 := by have := mul_right_cancel₀ hd.ne' hCeq; linarith
  subst ht
  rw [abs_of_nonneg hs0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), mul_pow, mul_pow, sq_abs, sq_abs]
  ring

theorem Prop09_true : Prop09 := by
  intro A B C D hC hCeq hD _
  have hd : 0 < dist A B := dist_pos.2 hC.left_ne_right
  obtain ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, -, -⟩ := hC
  obtain ⟨⟨s, ⟨hs0, hs1⟩, rfl⟩, -, -⟩ := hD
  simp only [dist_lineMap_left, dist_left_lineMap, dist_lineMap_right, dist_right_lineMap,
    dist_lineMap_lineMap, Real.norm_eq_abs, Real.dist_eq] at hCeq ⊢
  rw [abs_of_nonneg ht0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)] at hCeq
  have ht : t = 1 / 2 := by have := mul_right_cancel₀ hd.ne' hCeq; linarith
  subst ht
  simp only [mul_pow, sq_abs]
  ring

/-- Common set-up of II.6 and II.10: `AB` bisected at `C`, `BD` added; all in terms of positions on `AD`. -/
private lemma setup610 {A B C D : Pt} (hC : Sbtw ℝ A C B) (hCeq : dist A C = dist C B) (hB : Sbtw ℝ A B D) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ B = AffineMap.lineMap A D t ∧ C = AffineMap.lineMap A D (t / 2) := by
  have hCD : Wbtw ℝ A C D := hB.wbtw.trans_left hC.wbtw
  have hd : 0 < dist A D := dist_pos.2 hB.left_ne_right
  have hAB := hC.left_ne_right
  obtain ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, -, -⟩ := hB
  obtain ⟨u, ⟨-, -⟩, rfl⟩ := hCD
  refine ⟨t, ht0, ht1, rfl, ?_⟩
  have ht : t ≠ 0 := by rintro rfl; simp at hAB
  simp only [dist_left_lineMap, dist_lineMap_lineMap, Real.norm_eq_abs, Real.dist_eq] at hCeq
  have h1 := mul_right_cancel₀ hd.ne' hCeq
  have h2 : u ^ 2 = (u - t) ^ 2 := by rw [← sq_abs u, ← sq_abs (u - t), h1]
  have h3 : t * (t - 2 * u) = 0 := by linear_combination -h2
  have h4 := (mul_eq_zero.1 h3).resolve_left ht
  congr 1; linarith

theorem Prop06_true : Prop06 := by
  intro A B C D hC hCeq hB
  obtain ⟨t, ht0, ht1, rfl, rfl⟩ := setup610 hC hCeq hB
  simp only [dist_lineMap_left, dist_left_lineMap, dist_lineMap_right, dist_right_lineMap,
    dist_lineMap_lineMap, Real.norm_eq_abs, Real.dist_eq]
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
  simp only [mul_pow, sq_abs]
  ring

theorem Prop10_true : Prop10 := by
  intro A B C D hC hCeq hB
  obtain ⟨t, ht0, ht1, rfl, rfl⟩ := setup610 hC hCeq hB
  simp only [dist_lineMap_left, dist_left_lineMap, dist_lineMap_right, dist_right_lineMap,
    dist_lineMap_lineMap, Real.norm_eq_abs, Real.dist_eq]
  simp only [mul_pow, sq_abs]
  ring

theorem Prop12_true : Prop12 := by
  intro A B C D hABC hobt hD hperp
  have hAC : A ≠ C := by
    intro h; subst h; exact (affInd_iff.1 hABC) (by simp [det2])
  obtain ⟨r, rfl⟩ := mem_line_iff.1 hD
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle] at hobt
  simp only [vsub_eq_sub] at hobt
  rw [inner2] at hobt hperp
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hobt hperp
  have hE := nsq_pos hAC
  have hr : 1 < r := by
    by_contra hr
    push Not at hr
    nlinarith
  have hAD : dist A (C + r • (A - C)) = (r - 1) * dist A C := by
    rw [dist_eq_norm, show A - (C + r • (A - C)) = (1 - r) • (A - C) by module, norm_smul,
      Real.norm_eq_abs, abs_of_neg (by linarith), ← dist_eq_norm]
    ring
  rw [hAD, dist_comm C A, show dist A C * ((r - 1) * dist A C) = (r - 1) * dist A C ^ 2 by ring,
    dist_sq2, dist_sq2, dist_sq2]
  linear_combination (-2) * hperp

theorem Prop13_true : Prop13 := by
  intro A B C D hABC _ hB _ hD hperp
  have hBC : B ≠ C := by
    intro h; subst h; exact (affInd_iff.1 hABC) (by simp [det2]; ring)
  obtain ⟨r, rfl⟩ := mem_line_iff.1 hD
  have hac : 0 < inner ℝ (A -ᵥ B) (C -ᵥ B) := by
    by_contra h
    push Not at h
    exact absurd (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.1 h) (not_le.2 hB)
  simp only [vsub_eq_sub] at hac
  rw [inner2] at hac hperp
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hac hperp
  have hE := nsq_pos hBC
  have hr : 0 < r := by
    by_contra hr
    push Not at hr
    nlinarith
  have hBD : dist B (B + r • (C - B)) = r * dist C B := by
    rw [dist_eq_norm, show B - (B + r • (C - B)) = (-r) • (C - B) by module, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos hr, ← dist_eq_norm]
  rw [hBD, show dist C B * (r * dist C B) = r * dist C B ^ 2 by ring, dist_sq2, dist_sq2, dist_sq2, dist_sq2]
  linear_combination (-2) * hperp

theorem Prop04Cor_true : Prop04Cor := by
  intro A B C D E H K hsq hK hE hH hEK hHK
  obtain ⟨h1, h2, h3, hP, hQ, -, -⟩ := hsq
  have hAC : A ≠ C := hK.left_ne_right
  have hP' := (angle_eq_pi_div_two_iff_coord _ _ _).1 hP
  have hQ' := (angle_eq_pi_div_two_iff_coord _ _ _).1 hQ
  have h1' : dist A B ^ 2 = dist C D ^ 2 := by rw [h1.trans h2]
  have hEq : dist A B ^ 2 = dist D A ^ 2 := by rw [h1.trans (h2.trans h3)]
  rw [dist_sq_coord, dist_sq_coord] at h1' hEq
  have key : (C 0 - B 0 - D 0 + A 0) ^ 2 + (C 1 - B 1 - D 1 + A 1) ^ 2 = 0 := by
    linear_combination (-1 : ℝ) * h1' + 2 * hQ' + 2 * hP'
  have k0 : C 0 - B 0 - D 0 + A 0 = 0 := by
    nlinarith [sq_nonneg (C 0 - B 0 - D 0 + A 0), sq_nonneg (C 1 - B 1 - D 1 + A 1)]
  have k1 : C 1 - B 1 - D 1 + A 1 = 0 := by
    nlinarith [sq_nonneg (C 0 - B 0 - D 0 + A 0), sq_nonneg (C 1 - B 1 - D 1 + A 1)]
  have hC : C = B + (D - A) := ext2 (by simp; linarith) (by simp; linarith)
  subst hC
  have hN := nsq_pos hAC
  simp only [PiLp.add_apply, PiLp.sub_apply] at hN
  have hN' : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by nlinarith
  obtain ⟨⟨t, -, rfl⟩, -, -⟩ := hK
  obtain ⟨e, rfl⟩ := mem_line_iff.1 hE
  obtain ⟨h, rfl⟩ := mem_line_iff.1 hH
  have q1 := par_det hEK
  have q2 := par_det hHK
  simp only [det2, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul] at q1 q2
  set Δ := (B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0) with hΔ
  have hΔsq : Δ ^ 2 = ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) ^ 2 := by
    rw [hΔ]; linear_combination (-(((D 0 - A 0) * (B 0 - A 0) + (D 1 - A 1) * (B 1 - A 1)))) * hP' +
      (-((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2)) * hEq
  have hΔ0 : Δ ≠ 0 := by
    intro h0; rw [h0] at hΔsq; nlinarith
  have he : e = t := by
    have : (t - e) * Δ = 0 := by rw [hΔ]; linear_combination q1
    have := (mul_eq_zero.1 this).resolve_right hΔ0; linarith
  have hh : h = t := by
    have : (t - h) * Δ = 0 := by rw [hΔ]; linear_combination -q2
    have := (mul_eq_zero.1 this).resolve_right hΔ0; linarith
  rw [he, hh]
  refine ⟨dist_eq_of_sq ?_, dist_eq_of_sq ?_, dist_eq_of_sq ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | rw [dist_sq2, dist_sq2]
    | rw [angle_eq_pi_div_two_iff_coord]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
  · linear_combination (t ^ 2) * hEq
  · linear_combination (-t ^ 2) * hEq
  · linear_combination (t ^ 2) * hEq
  · linear_combination (t ^ 2) * hP'
  · linear_combination (-t ^ 2) * hP'
  · linear_combination (t ^ 2) * hP'
  · linear_combination (-t ^ 2) * hP'

theorem Prop11_true : Prop11 := by
  intro A B hAB
  have hA : Constructible {A, B} A := .base (by simp)
  have hB : Constructible {A, B} B := .base (by simp)
  obtain ⟨D, -, hD, -, hDd, -, -, hDa, -, -, -⟩ := Prop46_true A B hAB
  have hperp := (angle_eq_pi_div_two_iff_coord _ _ _).1 hDa
  have hJ : dist A D ^ 2 = dist A B ^ 2 := by rw [hDd]
  rw [dist_sq2, dist_sq2] at hJ
  have hDA : D ≠ A := by
    intro h; subst h; rw [dist_self] at hDd; exact hAB (dist_eq_zero.1 hDd.symm)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (Real.sqrt 5 - 1) / 2 := ⟨_, rfl⟩
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc : c ^ 2 = 1 - c := by rw [hcdef]; linear_combination h5 / 4
  have hc0 : 0 < c := by rw [hcdef]; nlinarith [Real.sqrt_nonneg 5]
  have hc1 : c < 1 := by rw [hcdef]; nlinarith [Real.sqrt_nonneg 5]
  have hE := C_mid hA hD
  have hF : Constructible {A, B} (A + (-c) • (D - A)) := by
    refine Constructible.lineCircle hD hA hE hB hDA (mem_line_iff.2 ⟨1 + c, by module⟩) ?_
    apply dist_eq_of_sq
    rw [dist_sq2, dist_sq2]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2) * hc + hJ + hperp
  refine ⟨AffineMap.lineMap A B c, ?_, ?_, ?_⟩
  · refine Constructible.lineCircle hA hB hA hF hAB
      (mem_line_iff.2 ⟨c, by simp [AffineMap.lineMap_apply]; abel⟩) ?_
    apply dist_eq_of_sq
    rw [dist_sq2, dist_sq2]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(c ^ 2)) * hJ
  · exact sbtw_lineMap_iff.2 ⟨hAB, hc0, hc1⟩
  · simp only [dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs]
    rw [abs_of_pos hc0, abs_of_pos (by linarith : (0 : ℝ) < 1 - c)]
    linear_combination (-(dist A B ^ 2)) * hc

theorem Prop14_true : Prop14 := by
  intro n P Q R hn hind hdisj
  set S0 : Set Pt := Set.range P ∪ Set.range Q ∪ Set.range R with hS0
  set i0 : Fin n := ⟨0, hn⟩
  have hP0 : Constructible S0 (P i0) := .base (by simp [S0])
  have hQ0 : Constructible S0 (Q i0) := .base (by simp [S0])
  have hPQ : P i0 ≠ Q i0 := by
    intro h; have h' := affInd_iff.1 (hind i0); rw [h] at h'; exact h' (by simp [det2])
  -- a right angle at `P i0` (I.46), to give I.45 its angle
  obtain ⟨D0, -, hD0c, -, hD0d, -, -, hD0a, -, -, -⟩ := Prop46_true (P i0) (Q i0) hPQ
  have hD0 : Constructible S0 D0 := hD0c.mono (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [S0])
  have hXYZ : AffineIndependent ℝ ![Q i0, P i0, D0] := by
    rw [affInd_iff]
    have ha := (angle_eq_pi_div_two_iff_coord _ _ _).1 hD0a
    have hd2 : dist (P i0) D0 ^ 2 = dist (P i0) (Q i0) ^ 2 := by rw [hD0d]
    rw [dist_sq2, dist_sq2] at hd2
    have hpos := nsq_pos hPQ
    simp only [det2, PiLp.sub_apply]
    intro h0
    have h4 : ((Q i0 0 - P i0 0) ^ 2 + (Q i0 1 - P i0 1) ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((P i0 0 - Q i0 0) * (D0 1 - Q i0 1) - (P i0 1 - Q i0 1) * (D0 0 - Q i0 0))]
    exact hpos.ne' (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h4)
  -- I.45: a parallelogram (here a rectangle) `KFLM` equal to the figure
  obtain ⟨K, F, L, M, hK, hF, hL, hM, hKFL, hp1, hp2, hang, harea⟩ :=
    Prop45_true n P Q R (Q i0) (P i0) D0 hn hind hdisj hXYZ
  have hT : ∀ x ∈ S0 ∪ {Q i0, P i0, D0}, Constructible S0 x := by
    intro x hx
    rcases hx with hx | hx
    · exact .base hx
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hQ0, hP0, hD0]
  replace hK := constr_trans hT hK
  replace hF := constr_trans hT hF
  replace hL := constr_trans hT hL
  replace hM := constr_trans hT hM
  have hdet0 := affInd_iff.1 hKFL
  have hΔ := hdet0
  have p1 := par_det hp1
  have p2 := par_det hp2
  simp only [det2, PiLp.sub_apply] at hΔ p1 p2
  have hMeq : M = K + (L - F) := by
    apply ext2
    · have e0 : ((F 0 - K 0) * (L 1 - K 1) - (F 1 - K 1) * (L 0 - K 0)) *
          (M 0 - (K 0 + (L 0 - F 0))) = 0 := by
        linear_combination (F 0 - K 0) * p2 - (L 0 - F 0) * p1
      have := (mul_eq_zero.1 e0).resolve_left hΔ
      simp; linarith
    · have e1 : ((F 0 - K 0) * (L 1 - K 1) - (F 1 - K 1) * (L 0 - K 0)) *
          (M 1 - (K 1 + (L 1 - F 1))) = 0 := by
        linear_combination (F 1 - K 1) * p2 - (L 1 - F 1) * p1
      have := (mul_eq_zero.1 e1).resolve_left hΔ
      simp; linarith
  obtain ⟨u, rfl⟩ : ∃ u, F = K + u := ⟨F - K, by abel⟩
  obtain ⟨w, rfl⟩ : ∃ w, L = K + u + w := ⟨L - K - u, by abel⟩
  have hMw : M = K + w := by rw [hMeq]; abel
  subst hMw
  have hdet : det2 u w ≠ 0 := by
    have e : det2 (K + u - K) (K + u + w - K) = det2 u w := by
      simp only [det2, PiLp.add_apply, PiLp.sub_apply]; ring
    rwa [e] at hdet0
  have hu : u ≠ 0 := by rintro rfl; simp [det2] at hdet
  have hw : w ≠ 0 := by rintro rfl; simp [det2] at hdet
  have hua : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hwb : 0 < ‖w‖ := norm_pos_iff.2 hw
  have horth : inner ℝ u w = 0 := by
    have h := hang.trans hD0a
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h
    simpa using h
  -- the rectangle's area is `‖u‖ * ‖w‖`
  have hrect : area (convexHull ℝ {K, K + u, K + u + w, K + w}) = ‖u‖ * ‖w‖ := by
    rw [area_pgram (by abel : K + u + w = (K + u) + ((K + w) - K)), add_sub_cancel_left, add_sub_cancel_left]
    apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).1
    have hi := horth
    rw [inner2] at hi
    rw [sq_abs, mul_pow, norm_sq2, norm_sq2]
    simp only [det2]
    linear_combination (-(u 0 * w 0 + u 1 * w 1)) * hi
  -- II.14's own construction: the mean proportional `r` between `‖u‖` and `‖w‖`
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = Real.sqrt (‖u‖ * ‖w‖) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = ‖u‖ * ‖w‖ := by rw [hrdef]; exact Real.sq_sqrt (by positivity)
  have hG : Constructible S0 (K + u + (‖w‖ / ‖u‖) • u) := by
    refine Constructible.lineCircle hK hF hF hL (by simpa using hu)
      (mem_line_iff.2 ⟨1 + ‖w‖ / ‖u‖, by module⟩) ?_
    rw [dist_eq_norm, dist_eq_norm, show K + u + (‖w‖ / ‖u‖) • u - (K + u) = (‖w‖ / ‖u‖) • u by abel,
      show K + u + w - (K + u) = w by abel, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hO := C_mid hK hG
  have hH : Constructible S0 (K + u + (r / ‖w‖) • w) := by
    refine Constructible.lineCircle hF hL hO hK (by simpa using hw)
      (mem_line_iff.2 ⟨r / ‖w‖, by module⟩) ?_
    have e1 : K + u + (r / ‖w‖) • w - (1 / 2 : ℝ) • (K + (K + u + (‖w‖ / ‖u‖) • u)) =
        (1 / 2 - (‖w‖ / ‖u‖) / 2) • u + (r / ‖w‖) • w := by module
    have e2 : K - (1 / 2 : ℝ) • (K + (K + u + (‖w‖ / ‖u‖) • u)) = (-(1 / 2) - (‖w‖ / ‖u‖) / 2) • u := by
      module
    apply dist_eq_of_sq
    rw [dist_eq_norm, dist_eq_norm, e1, e2, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      horth, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hx : (‖w‖ / ‖u‖) * ‖u‖ ^ 2 = ‖u‖ * ‖w‖ := by field_simp
    have hy : (r / ‖w‖) ^ 2 * ‖w‖ ^ 2 = r ^ 2 := by field_simp
    simp only [mul_pow, sq_abs]
    linear_combination (-1 : ℝ) * hx + hy + hr2
  have hFH2 : dist (K + u) (K + u + (r / ‖w‖) • w) ^ 2 = ‖u‖ * ‖w‖ := by
    rw [dist_comm, dist_eq_norm, show K + u + (r / ‖w‖) • w - (K + u) = (r / ‖w‖) • w by abel, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, div_pow, div_mul_cancel₀ _ (by positivity)]
    exact hr2
  have hFH : K + u ≠ K + u + (r / ‖w‖) • w := by
    intro h; rw [← h, dist_self] at hFH2; nlinarith [mul_pos hua hwb]
  -- I.46: the square on `FH`
  obtain ⟨D, E, hDc, hEc, h1, h2, h3, a1, a2, a3, a4⟩ := Prop46_true _ _ hFH
  have hT2 : ∀ x ∈ ({K + u, K + u + (r / ‖w‖) • w} : Set Pt), Constructible S0 x := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    exacts [hF, hH]
  have hsq : dist (K + u) D = dist D E ∧ dist D E = dist E (K + u + (r / ‖w‖) • w) ∧
      dist E (K + u + (r / ‖w‖) • w) = dist (K + u + (r / ‖w‖) • w) (K + u) ∧
      ∠ (K + u + (r / ‖w‖) • w) (K + u) D = π / 2 ∧ ∠ (K + u) D E = π / 2 ∧
      ∠ D E (K + u + (r / ‖w‖) • w) = π / 2 ∧ ∠ E (K + u + (r / ‖w‖) • w) (K + u) = π / 2 :=
    ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans (dist_comm _ _), a1, a2, a3, a4⟩
  refine ⟨K + u, D, E, K + u + (r / ‖w‖) • w, hF, constr_trans hT2 hDc, constr_trans hT2 hEc, hH,
    hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hsq.2.2.2.2.1, hsq.2.2.2.2.2.1, hsq.2.2.2.2.2.2, ?_⟩
  rw [area_square_on hsq, hFH2, ← hrect, harea]

end OldestOpen.Euclid.BookII
