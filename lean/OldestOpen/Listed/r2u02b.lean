import Mathlib
import OldestOpen.Euclid.BookI

/-!
Unit r2u02, half b: Euclid's *Data* props. 7–31.

Conventions.
* "Given" is read by the *Data*'s own definitions, as in half a of this unit (`r2u02a`, `c20`–`c25`): def. 1,
  "given in magnitude are said of figures, lines and angles to which we can provide equals"; def. 2, "a ratio is
  said to be given to which we can provide the same"; "provide" means construct with straightedge and compass from
  a fixed set `S` of given points (`Constructible` of `OldestOpen.Euclid.Basic`).
  - `GivenLen S x`: the distance between two points constructible from `S` (the same notion as `r2u02a`'s
    `GivenMag`); magnitudes in props. 7–24 are taken to be straight lines, as in half a.
  - `GivenRat S r`: the ratio of two positive given lengths (as `r2u02a`'s `GivenRatio`).
  - Def. 9, "a magnitude is greater than a magnitude by a given when, the given being taken away, the remainder is
    equal to the same": `ExceedsBy S a b`.
  - Def. 11, "a magnitude is greater than a magnitude by a given more than in ratio when, the given being taken
    away, the remainder has a given ratio to the same": `ExceedsInRatio S a b` (the given is a positive given
    length less than `a`). A ratio of equality is a ratio, so def. 9 is the case of def. 11 with ratio one.
  - Def. 4 (position): a point is given in position when it is constructible from `S`; a straight line when it
    passes through two distinct constructible points (`GivenLine`); a circle is given in position and magnitude
    (def. 6) when its centre is constructible and its radius a given length. An angle is given in magnitude when
    it equals an angle `∠ P Q R` of constructible points (`GivenAngle`). A straight line "given in position and
    magnitude" is a segment whose line is given in position and whose length is given.
* Prop. 25 speaks of "lines" (γραμμαί): we take the lines the *Data* uses, straight lines and circles given in
  position (`GivenCurve`).
-/

namespace OldestOpen.Listed.r2u02

open EuclideanGeometry
open OldestOpen.Euclid (Pt Constructible)

/-! ### Data definitions -/

/-- A straight line given in magnitude (Data def. 1): the distance between two points constructible from `S`. -/
def GivenLen (S : Set Pt) (x : ℝ) : Prop :=
  ∃ A B : Pt, Constructible S A ∧ Constructible S B ∧ dist A B = x

/-- A given ratio (Data def. 2): the ratio of two positive given straight lines. -/
def GivenRat (S : Set Pt) (r : ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ GivenLen S x ∧ GivenLen S y ∧ r = x / y

/-- Data def. 9: `a` is greater than `b` by a given: taking away a given `d`, the remainder equals `b`. -/
def ExceedsBy (S : Set Pt) (a b : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ GivenLen S d ∧ a - d = b

/-- Data def. 11: `a` is greater than `b` by a given more than in ratio: taking away a given `d` (less than `a`),
the remainder has a given ratio to `b`. -/
def ExceedsInRatio (S : Set Pt) (a b : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ d < a ∧ GivenLen S d ∧ GivenRat S ((a - d) / b)

/-- A straight line given in position (Data def. 4): through two distinct constructible points. -/
def GivenLine (S : Set Pt) (l : AffineSubspace ℝ Pt) : Prop :=
  ∃ A B : Pt, Constructible S A ∧ Constructible S B ∧ A ≠ B ∧ l = line[ℝ, A, B]

/-- An angle given in magnitude (Data def. 1): equal to an angle of constructible points. -/
def GivenAngle (S : Set Pt) (θ : ℝ) : Prop :=
  ∃ P Q R : Pt, Constructible S P ∧ Constructible S Q ∧ Constructible S R ∧ P ≠ Q ∧ R ≠ Q ∧ ∠ P Q R = θ

/-- A line given in position: a straight line given in position, or a circle given in position and magnitude
(Data def. 6: centre given in position, radius given in magnitude). -/
def GivenCurve (S : Set Pt) (X : Set Pt) : Prop :=
  (∃ l : AffineSubspace ℝ Pt, GivenLine S l ∧ X = (l : Set Pt)) ∨
    (∃ (c : Pt) (r : ℝ), Constructible S c ∧ 0 < r ∧ GivenLen S r ∧ X = Metric.sphere c r)

/-! ### Statements -/

/-- euclid-data-prop07: "If a given magnitude is divided in a given ratio, each of the segments is given." -/
def c26 : Prop :=
  ∀ (S : Set Pt) (a b : ℝ), 0 < a → 0 < b → GivenLen S (a + b) → GivenRat S (a / b) →
    GivenLen S a ∧ GivenLen S b

/-- euclid-data-prop08: "Magnitudes having a given ratio to the same will also have a given ratio to one
another." -/
def c27 : Prop :=
  ∀ (S : Set Pt) (a b c : ℝ), 0 < a → 0 < b → 0 < c → GivenRat S (a / b) → GivenRat S (c / b) →
    GivenRat S (a / c)

/-- euclid-data-prop09: "If two or more magnitudes have a given ratio to one another, and the same magnitudes have
given ratios to some other magnitudes, even if not the same ratios, those magnitudes too will have given ratios to
one another." -/
def c28 : Prop :=
  ∀ (S : Set Pt) (n : ℕ), 2 ≤ n → ∀ a b : Fin n → ℝ, (∀ j, 0 < a j) → (∀ j, 0 < b j) →
    (∀ j l, GivenRat S (a j / a l)) → (∀ j, GivenRat S (a j / b j)) → ∀ j l, GivenRat S (b j / b l)

/-- euclid-data-prop10: "If a magnitude is greater than a magnitude by a given more than in ratio, the two together
will also be greater than the same by a given more than in ratio; and if the two together are greater than the same
by a given more than in ratio, the remainder is either greater than the same by a given more than in ratio, or the
remainder together with the (magnitude) to which the other has a given ratio is given." -/
def c29 : Prop :=
  ∀ (S : Set Pt) (a b : ℝ), 0 < a → 0 < b →
    (ExceedsInRatio S a b → ExceedsInRatio S (a + b) b) ∧
    (ExceedsInRatio S (a + b) b →
      ExceedsInRatio S a b ∨ ∃ x : ℝ, 0 < x ∧ GivenRat S (b / x) ∧ GivenLen S (a + x))

/-- euclid-data-prop11: "If a magnitude is greater than a magnitude by a given more than in ratio, the same will
also be greater than both together by a given more than in ratio; and if the same is greater than both together by
a given more than in ratio, it will also be greater than the remainder by a given more than in ratio." -/
def c30 : Prop :=
  ∀ (S : Set Pt) (a b : ℝ), 0 < a → 0 < b →
    (ExceedsInRatio S a b → ExceedsInRatio S a (a + b)) ∧ (ExceedsInRatio S a (a + b) → ExceedsInRatio S a b)

/-- euclid-data-prop12: "If there are three magnitudes, and the first with the second is given, and the second with
the third is given, the first is either equal to the third, or one is greater than the other by a given." -/
def c31 : Prop :=
  ∀ (S : Set Pt) (a b c : ℝ), 0 < a → 0 < b → 0 < c → GivenLen S (a + b) → GivenLen S (b + c) →
    a = c ∨ ExceedsBy S a c ∨ ExceedsBy S c a

/-- euclid-data-prop13: "If there are three magnitudes, and the first has a given ratio to the second, and the
second is greater than the third by a given more than in ratio, the first too will be greater than the third by a
given more than in ratio." -/
def c32 : Prop :=
  ∀ (S : Set Pt) (a b c : ℝ), 0 < a → 0 < b → 0 < c → GivenRat S (a / b) → ExceedsInRatio S b c →
    ExceedsInRatio S a c

/-- euclid-data-prop14: "If two magnitudes have a given ratio to one another, and a given magnitude is added to
each of them, the wholes will either have a given ratio to one another, or one is greater than the other by a given
more than in ratio." (Euclid adds two given magnitudes, AE and ΓZ.) -/
def c33 : Prop :=
  ∀ (S : Set Pt) (a b c₁ c₂ : ℝ), 0 < a → 0 < b → 0 < c₁ → 0 < c₂ → GivenRat S (a / b) → GivenLen S c₁ →
    GivenLen S c₂ →
    GivenRat S ((a + c₁) / (b + c₂)) ∨ ExceedsInRatio S (a + c₁) (b + c₂) ∨ ExceedsInRatio S (b + c₂) (a + c₁)

/-- euclid-data-prop15: "If two magnitudes have a given ratio to one another, and a given magnitude is taken away
from each of them, the remainders will either have a given ratio to one another, or one is greater than the other
by a given more than in ratio." -/
def c34 : Prop :=
  ∀ (S : Set Pt) (a b c₁ c₂ : ℝ), 0 < a → 0 < b → 0 < c₁ → 0 < c₂ → c₁ < a → c₂ < b → GivenRat S (a / b) →
    GivenLen S c₁ → GivenLen S c₂ →
    GivenRat S ((a - c₁) / (b - c₂)) ∨ ExceedsInRatio S (a - c₁) (b - c₂) ∨ ExceedsInRatio S (b - c₂) (a - c₁)

/-- euclid-data-prop16: "If two magnitudes have a given ratio to one another, and a given magnitude is taken away
from one of them and a given magnitude added to the other, the whole will be greater than the remainder by a given
more than in ratio." -/
def c35 : Prop :=
  ∀ (S : Set Pt) (a b c₁ c₂ : ℝ), 0 < a → 0 < b → 0 < c₁ → 0 < c₂ → c₁ < a → GivenRat S (a / b) →
    GivenLen S c₁ → GivenLen S c₂ → ExceedsInRatio S (b + c₂) (a - c₁)

/-- euclid-data-prop17: "If there are three magnitudes, and the first is greater than the second by a given more
than in ratio, and the third is also greater than the same by a given more than in ratio, the first will either
have a given ratio to the third, or one will be greater than the other by a given more than in ratio." -/
def c36 : Prop :=
  ∀ (S : Set Pt) (a b c : ℝ), 0 < a → 0 < b → 0 < c → ExceedsInRatio S a b → ExceedsInRatio S c b →
    GivenRat S (a / c) ∨ ExceedsInRatio S a c ∨ ExceedsInRatio S c a

/-- euclid-data-prop18: "If there are three magnitudes, and one of them is greater than each of the remaining ones
by a given more than in ratio, the remaining two will either have a given ratio to one another, or one is greater
than the other by a given more than in ratio." -/
def c37 : Prop :=
  ∀ (S : Set Pt) (a b c : ℝ), 0 < a → 0 < b → 0 < c → ExceedsInRatio S a b → ExceedsInRatio S a c →
    GivenRat S (b / c) ∨ ExceedsInRatio S b c ∨ ExceedsInRatio S c b

/-- euclid-data-prop19: "If there are three magnitudes, and the first is greater than the second by a given more
than in ratio, and the second is greater than the third by a given more than in ratio, the first too will be
greater than the third by a given more than in ratio." -/
def c38 : Prop :=
  ∀ (S : Set Pt) (a b c : ℝ), 0 < a → 0 < b → 0 < c → ExceedsInRatio S a b → ExceedsInRatio S b c →
    ExceedsInRatio S a c

/-- euclid-data-prop20: "If there are two given magnitudes, and magnitudes having a given ratio to one another are
taken away from them, the remainders will either have a given ratio to one another, or one is greater than the
other by a given more than in ratio." -/
def c39 : Prop :=
  ∀ (S : Set Pt) (a b x y : ℝ), 0 < x → 0 < y → x < a → y < b → GivenLen S a → GivenLen S b →
    GivenRat S (x / y) →
    GivenRat S ((a - x) / (b - y)) ∨ ExceedsInRatio S (a - x) (b - y) ∨ ExceedsInRatio S (b - y) (a - x)

/-- euclid-data-prop21: "If there are two given magnitudes, and magnitudes having a given ratio to one another are
added to them, the wholes will either have a given ratio to one another, or one is greater than the other by a
given more than in ratio." -/
def c40 : Prop :=
  ∀ (S : Set Pt) (a b x y : ℝ), 0 < a → 0 < b → 0 < x → 0 < y → GivenLen S a → GivenLen S b →
    GivenRat S (x / y) →
    GivenRat S ((a + x) / (b + y)) ∨ ExceedsInRatio S (a + x) (b + y) ∨ ExceedsInRatio S (b + y) (a + x)

/-- euclid-data-prop22: "If two magnitudes have a given ratio to some magnitude, both together will also have a
given ratio to the same." -/
def c41 : Prop :=
  ∀ (S : Set Pt) (a b d : ℝ), 0 < a → 0 < b → 0 < d → GivenRat S (a / d) → GivenRat S (b / d) →
    GivenRat S ((a + b) / d)

/-- euclid-data-prop23: "If a whole has a given ratio to a whole, and the parts have given ratios to the parts, but
not the same, all will have given ratios to all." Wholes `AB = AE + EB`, `ΓΔ = ΓZ + ZΔ`; the part-ratios are
`AE : ΓZ` and `EB : ZΔ`. -/
def c42 : Prop :=
  ∀ (S : Set Pt) (ae eb cz zd : ℝ), 0 < ae → 0 < eb → 0 < cz → 0 < zd →
    GivenRat S ((ae + eb) / (cz + zd)) → GivenRat S (ae / cz) → GivenRat S (eb / zd) → ae / cz ≠ eb / zd →
    ∀ x ∈ [ae + eb, ae, eb, cz + zd, cz, zd], ∀ y ∈ [ae + eb, ae, eb, cz + zd, cz, zd], GivenRat S (x / y)

/-- euclid-data-prop24: "If three straight lines are proportional, and the first has a given ratio to the third,
it will also have a given ratio to the second." -/
def c43 : Prop :=
  ∀ (S : Set Pt) (a b c : ℝ), 0 < a → 0 < b → 0 < c → a / b = b / c → GivenRat S (a / c) → GivenRat S (a / b)

/-- euclid-data-prop25: "If two lines given in position cut one another, the point at which they cut one another is
given in position." -/
def c44 : Prop :=
  ∀ (S X Y : Set Pt) (p : Pt), GivenCurve S X → GivenCurve S Y → X ≠ Y → p ∈ X → p ∈ Y → Constructible S p

/-- euclid-data-prop26: "If the ends of a straight line are given in position, the straight line is given in
position and in magnitude." -/
def c45 : Prop :=
  ∀ (S : Set Pt) (A B : Pt), Constructible S A → Constructible S B → A ≠ B →
    GivenLine S line[ℝ, A, B] ∧ GivenLen S (dist A B)

/-- euclid-data-prop27: "If one end of a straight line given in position and in magnitude is given, the other will
also be given." -/
def c46 : Prop :=
  ∀ (S : Set Pt) (A B : Pt), A ≠ B → GivenLine S line[ℝ, A, B] → GivenLen S (dist A B) → Constructible S A →
    Constructible S B

/-- euclid-data-prop28: "If through a given point a straight line is drawn parallel to a straight line given in
position, the line drawn is given in position." -/
def c47 : Prop :=
  ∀ (S : Set Pt) (A E : Pt) (m : AffineSubspace ℝ Pt), GivenLine S m → Constructible S A → A ≠ E →
    (line[ℝ, A, E]).Parallel m → line[ℝ, A, E] ≠ m → GivenLine S line[ℝ, A, E]

/-- euclid-data-prop29: "If to a straight line given in position, and at a given point on it, a straight line is
drawn making a given angle, the line drawn is given in position." The line drawn is `ΓΔ`, the angle `ΒΓΔ` with `B`
on the given line. -/
def c48 : Prop :=
  ∀ (S : Set Pt) (m : AffineSubspace ℝ Pt) (C B D : Pt), GivenLine S m → Constructible S C → C ∈ m → B ∈ m →
    B ≠ C → D ≠ C → 0 < ∠ B C D → ∠ B C D < Real.pi → GivenAngle S (∠ B C D) → GivenLine S line[ℝ, C, D]

/-- euclid-data-prop30: "If from a given point to a straight line given in position a straight line is drawn
making a given angle, the line drawn is given in position." The line drawn is `AΔ`, the angle `AΔΓ` with `Γ` on
the given line. -/
def c49 : Prop :=
  ∀ (S : Set Pt) (m : AffineSubspace ℝ Pt) (A D C : Pt), GivenLine S m → Constructible S A → D ∈ m → C ∈ m →
    C ≠ D → A ≠ D → 0 < ∠ A D C → ∠ A D C < Real.pi → GivenAngle S (∠ A D C) → GivenLine S line[ℝ, A, D]

/-- euclid-data-prop31: "If from a given point to a straight line given in position a straight line given in
magnitude is drawn, it is also given in position." -/
def c50 : Prop :=
  ∀ (S : Set Pt) (m : AffineSubspace ℝ Pt) (A D : Pt), GivenLine S m → Constructible S A → D ∈ m → A ≠ D →
    GivenLen S (dist A D) → GivenLine S line[ℝ, A, D]

/-! ### Lemmas on given lengths and ratios -/

private lemma transfer {S : Set Pt} {A B C : Pt} (hA : Constructible S A) (hB : Constructible S B)
    (hC : Constructible S C) : ∃ L : Pt, Constructible S L ∧ dist A L = dist B C :=
  OldestOpen.Euclid.BookI.Prop20to23Aux.constructible_transfer hA hB hC

private lemma constr_trans {S T : Set Pt} (hT : ∀ q ∈ T, Constructible S q) {p : Pt}
    (h : Constructible T p) : Constructible S p := by
  induction h with
  | base hp => exact hT _ hp
  | lineLine _ _ _ _ hab hcd hne hp1 hp2 iha ihb ihc ihd => exact .lineLine iha ihb ihc ihd hab hcd hne hp1 hp2
  | lineCircle _ _ _ _ hab hp hpc iha ihb ihc ihr => exact .lineCircle iha ihb ihc ihr hab hp hpc
  | circleCircle _ _ _ _ hc hp1 hp2 ih1 ih2 ih3 ih4 => exact .circleCircle ih1 ih2 ih3 ih4 hc hp1 hp2

private lemma constr_three {S : Set Pt} {A B C : Pt} (hA : Constructible S A) (hB : Constructible S B)
    (hC : Constructible S C) : ∀ q ∈ ({A, B, C} : Set Pt), Constructible S q := by
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl <;> assumption

private lemma len_eq {S : Set Pt} {x y : ℝ} (h : GivenLen S x) (e : x = y) : GivenLen S y := e ▸ h

private lemma rat_eq {S : Set Pt} {r s : ℝ} (h : GivenRat S r) (e : r = s) : GivenRat S s := e ▸ h

private lemma len_add {S : Set Pt} {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hA : GivenLen S a)
    (hC : GivenLen S c) : GivenLen S (a + c) := by
  obtain ⟨A, B, hA', hB', rfl⟩ := hA
  obtain ⟨C, D, hC', hD', rfl⟩ := hC
  have hAB : A ≠ B := dist_pos.1 ha
  obtain ⟨R, hR, hBR⟩ := transfer hB' hC' hD'
  refine ⟨A, AffineMap.lineMap A B (1 + dist C D / dist A B), hA', ?_, ?_⟩
  · refine Constructible.lineCircle (a := A) (b := B) (c := B) (r := R) hA' hB' hB' hR hAB
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [dist_lineMap_right, dist_comm R B, hBR,
      show (1 : ℝ) - (1 + dist C D / dist A B) = -(dist C D / dist A B) by ring, norm_neg, Real.norm_eq_abs,
      abs_of_pos (div_pos hc ha), div_mul_cancel₀ _ ha.ne']
  · rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_pos (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ ha.ne']

private lemma len_sub {S : Set Pt} {a c : ℝ} (hc : 0 < c) (hlt : c < a) (hA : GivenLen S a)
    (hC : GivenLen S c) : GivenLen S (a - c) := by
  obtain ⟨A, B, hA', hB', rfl⟩ := hA
  obtain ⟨C, D, hC', hD', rfl⟩ := hC
  have ha : 0 < dist A B := hc.trans hlt
  have hAB : A ≠ B := dist_pos.1 ha
  obtain ⟨R, hR, hAR⟩ := transfer hA' hC' hD'
  refine ⟨AffineMap.lineMap A B (dist C D / dist A B), B, ?_, hB', ?_⟩
  · refine Constructible.lineCircle (a := A) (b := B) (c := A) (r := R) hA' hB' hA' hR hAB
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [dist_lineMap_left, dist_comm R A, hAR, Real.norm_eq_abs, abs_of_pos (div_pos hc ha),
      div_mul_cancel₀ _ ha.ne']
  · rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_pos (sub_pos.2 ((div_lt_one ha).2 hlt)), sub_mul, one_mul,
      div_mul_cancel₀ _ ha.ne']

/-- The fourth proportional (Elements VI.12) of given straight lines is given. -/
private lemma len_fourth {S : Set Pt} {a c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hA : GivenLen S a) (hC : GivenLen S c) (hD : GivenLen S d) : GivenLen S (a / c * d) := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hAa⟩ := hA
  obtain ⟨O, P, hO, hP, hOP⟩ := hC
  obtain ⟨D₁, D₂, hD₁, hD₂, hDd⟩ := hD
  have hOPne : O ≠ P := by rintro rfl; rw [dist_self] at hOP; linarith
  obtain ⟨Ra, hRa, hORa⟩ := transfer hO hA₁ hA₂
  obtain ⟨Rd, hRd, hORd⟩ := transfer hO hD₁ hD₂
  rw [hAa] at hORa
  rw [hDd] at hORd
  obtain ⟨w, hw, hwn⟩ := OldestOpen.Euclid.BookI.Prop09to12Aux.exists_apex_vector O P
  have hE := OldestOpen.Euclid.BookI.Prop09to12Aux.constructible_apex hO hP hOPne hw hwn
  set E := midpoint ℝ O P + w with hEdef
  have hun : ‖P - O‖ = c := by rw [← dist_eq_norm, dist_comm, hOP]
  have hw0 : inner ℝ (P - O) w = 0 := by rw [real_inner_comm]; exact hw
  have hwn' : ‖w‖ ^ 2 = 3 / 4 * c ^ 2 := by rw [hwn, hun]
  have hEO : E - O = (1 / 2 : ℝ) • (P - O) + w := by
    rw [hEdef, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hEn : ‖(1 / 2 : ℝ) • (P - O) + w‖ = c := by
    have h2 : ‖(1 / 2 : ℝ) • (P - O) + w‖ ^ 2 = c ^ 2 := by
      rw [norm_add_sq_real, norm_smul, real_inner_smul_left, hw0, hwn', hun, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hc.le).1 h2
  have hOEd : dist O E = c := by rw [dist_comm, dist_eq_norm, hEO, hEn]
  have hOE : O ≠ E := by intro h; rw [h, dist_self] at hOEd; linarith
  set Q := AffineMap.lineMap O P (a / c) with hQdef
  have hQc : Constructible S Q := by
    refine Constructible.lineCircle (a := O) (b := P) (c := O) (r := Ra) hO hP hO hRa hOPne
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [hQdef, dist_lineMap_left, hOP, dist_comm Ra O, hORa, Real.norm_eq_abs, abs_of_pos (div_pos ha hc),
      div_mul_cancel₀ _ hc.ne']
  have hQO : dist Q O = a := by
    rw [hQdef, dist_lineMap_left, hOP, Real.norm_eq_abs, abs_of_pos (div_pos ha hc), div_mul_cancel₀ _ hc.ne']
  set D' := AffineMap.lineMap O E (d / c) with hD'def
  have hD'c : Constructible S D' := by
    refine Constructible.lineCircle (a := O) (b := E) (c := O) (r := Rd) hO hE hO hRd hOE
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [hD'def, dist_lineMap_left, hOEd, dist_comm Rd O, hORd, Real.norm_eq_abs, abs_of_pos (div_pos hd hc),
      div_mul_cancel₀ _ hc.ne']
  have hOD' : dist O D' = d := by
    rw [hD'def, dist_left_lineMap, hOEd, Real.norm_eq_abs, abs_of_pos (div_pos hd hc), div_mul_cancel₀ _ hc.ne']
  have hQv : Q - O = (a / c) • (P - O) := by
    rw [hQdef, AffineMap.lineMap_apply_module', add_sub_cancel_right]
  have hDv : D' - O = (d / c) • ((1 / 2 : ℝ) • (P - O) + w) := by
    rw [hD'def, AffineMap.lineMap_apply_module', add_sub_cancel_right, hEO]
  have hQw : inner ℝ (Q - O) w = 0 := by rw [hQv, real_inner_smul_left, hw0, mul_zero]
  have hDw : inner ℝ (D' - O) w = d / c * (3 / 4 * c ^ 2) := by
    rw [hDv, real_inner_smul_left, inner_add_left, real_inner_smul_left, hw0, real_inner_self_eq_norm_sq, hwn']
    ring
  have hpos : 0 < d / c * (3 / 4 * c ^ 2) := by positivity
  have hQD : Q ≠ D' := by intro h; rw [← h, hQw] at hDw; linarith
  have hD'P : D' ≠ P := by intro h; rw [h, hw0] at hDw; linarith
  have hOD'ne : O ≠ D' := by intro h; rw [← h, dist_self] at hOD'; linarith
  obtain ⟨L₁, hL₁, hQL₁⟩ := transfer hQc hP hD'c
  obtain ⟨L₂, hL₂, hDL₂⟩ := transfer hD'c hP hQc
  have hY : Constructible S (Q + (D' - P)) := by
    refine Constructible.circleCircle hQc hL₁ hD'c hL₂ hQD ?_ ?_
    · rw [dist_comm L₁ Q, hQL₁, dist_eq_norm, dist_eq_norm, show Q + (D' - P) - Q = D' - P by abel,
        norm_sub_rev]
    · rw [dist_comm L₂ D', hDL₂, dist_eq_norm, dist_eq_norm, show Q + (D' - P) - D' = Q - P by abel,
        norm_sub_rev]
  have hQY : Q ≠ Q + (D' - P) := by
    intro h; exact hD'P (by simpa [sub_eq_zero] using h.symm)
  have hne : line[ℝ, O, D'] ≠ line[ℝ, Q, Q + (D' - P)] := by
    intro h
    have hQm : Q ∈ line[ℝ, O, D'] := by rw [h]; exact left_mem_affineSpan_pair ℝ Q _
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hQm
    have h1 : inner ℝ (Q - O) w = t * (d / c * (3 / 4 * c ^ 2)) := by
      rw [← ht, AffineMap.lineMap_apply_module', add_sub_cancel_right, real_inner_smul_left, hDw]
    rw [hQw] at h1
    have ht0 : t = 0 := by
      rcases mul_eq_zero.1 h1.symm with h' | h'
      · exact h'
      · linarith
    rw [ht0, AffineMap.lineMap_apply_zero] at ht
    rw [← ht, dist_self] at hQO
    linarith
  have hX : AffineMap.lineMap O D' (a / c) = AffineMap.lineMap Q (Q + (D' - P)) (a / c) := by
    have hQ' : Q = (a / c) • (P - O) + O := by rw [← hQv]; abel
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', hQ']
    module
  have hXc : Constructible S (AffineMap.lineMap O D' (a / c)) :=
    Constructible.lineLine hO hD'c hQc hY hOD'ne hQY hne (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      (by rw [hX]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _)
  refine ⟨O, _, hO, hXc, ?_⟩
  rw [dist_left_lineMap, hOD', Real.norm_eq_abs, abs_of_pos (div_pos ha hc)]

/-- The mean proportional (Elements VI.13) of given straight lines is given. -/
private lemma len_mean {S : Set Pt} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hX : GivenLen S x)
    (hY : GivenLen S y) : GivenLen S (Real.sqrt (x * y)) := by
  obtain ⟨A, M, hA, hM, hAM⟩ := hX
  obtain ⟨Y₁, Y₂, hY₁, hY₂, hYy⟩ := hY
  have hAMne : A ≠ M := by rintro rfl; rw [dist_self] at hAM; linarith
  obtain ⟨R, hR, hMR⟩ := transfer hM hY₁ hY₂
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (x + y) / x := ⟨_, rfl⟩
  have hc1 : 1 < c := by rw [hc, lt_div_iff₀ hx]; linarith
  have hc0 : c ≠ 0 := by linarith
  obtain ⟨B, hBdef⟩ : ∃ B : Pt, B = AffineMap.lineMap A M c := ⟨_, rfl⟩
  have hB : Constructible S B := by
    refine .lineCircle hA hM hM hR hAMne (hBdef ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [hBdef, dist_lineMap_right, dist_comm R M, hMR, hYy, Real.norm_eq_abs,
      abs_of_neg (by linarith : 1 - c < 0), hAM, hc]
    field_simp <;> ring
  have hABd : dist A B = c * x := by
    rw [hBdef, dist_left_lineMap, Real.norm_eq_abs, abs_of_pos (by linarith), hAM]
  have hAB : A ≠ B := by
    intro h; rw [h, dist_self] at hABd; nlinarith
  have hBv : B - A = c • (M - A) := by rw [hBdef, AffineMap.lineMap_apply_module', add_sub_cancel_right]
  obtain ⟨O, hOdef⟩ : ∃ O : Pt, O = midpoint ℝ A B := ⟨_, rfl⟩
  have hO : Constructible S O := hOdef ▸ OldestOpen.Euclid.BookI.Prop09to12Aux.constructible_midpoint hA hB hAB
  have hO' : O = (c / 2) • (M - A) + A := by
    rw [hOdef, midpoint_eq_smul_add, invOf_eq_inv, hBdef, AffineMap.lineMap_apply_module']; module
  have hMl : M ∈ line[ℝ, A, B] := by
    have e : AffineMap.lineMap A B (1 / c) = M := by
      rw [AffineMap.lineMap_apply_module', hBv, smul_smul, one_div, inv_mul_cancel₀ hc0, one_smul,
        sub_add_cancel]
    exact e ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _
  obtain ⟨F, hF, hFne, hFi⟩ := OldestOpen.Euclid.BookI.Prop11_true A B M hAB hMl
  have hF' : Constructible S F := constr_trans (constr_three hA hB hM) hF
  have hperp : inner ℝ (F - M) (M - A) = 0 := by
    have h0 : inner ℝ (F - M) (B - A) = 0 := hFi
    rw [hBv, real_inner_smul_right] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hc0
    · exact h
  have hFM : 0 < dist F M := dist_pos.mpr hFne
  have hsq : 0 < Real.sqrt (x * y) := Real.sqrt_pos.mpr (mul_pos hx hy)
  obtain ⟨H, hHdef⟩ : ∃ H : Pt, H = AffineMap.lineMap M F (Real.sqrt (x * y) / dist F M) := ⟨_, rfl⟩
  have hHO : dist H O = dist A O := by
    have e1 : H - O = (Real.sqrt (x * y) / dist F M) • (F - M) + (1 - c / 2) • (M - A) := by
      rw [hHdef, AffineMap.lineMap_apply_module', hO']; module
    have e2 : A - O = (-(c / 2)) • (M - A) := by rw [hO']; module
    have hMA : ‖M - A‖ = x := by rw [← dist_eq_norm, dist_comm, hAM]
    have hFMn : ‖F - M‖ = dist F M := (dist_eq_norm F M).symm
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_eq_norm, dist_eq_norm, e1, e2, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      hperp]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hMA, hFMn, div_pow]
    rw [Real.sq_sqrt (mul_pos hx hy).le, hc]
    field_simp <;> ring
  have hH : Constructible S H :=
    .lineCircle hM hF' hO hA hFne.symm (hHdef ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _) hHO
  refine ⟨M, H, hM, hH, ?_⟩
  rw [hHdef, dist_left_lineMap, Real.norm_eq_abs, abs_of_pos (div_pos hsq hFM), dist_comm M F,
    div_mul_cancel₀ _ hFM.ne']

private lemma rat_pos {S : Set Pt} {r : ℝ} (h : GivenRat S r) : 0 < r := by
  obtain ⟨x, y, hx, hy, -, -, rfl⟩ := h
  exact div_pos hx hy

private lemma rat_of {S : Set Pt} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : GivenLen S a)
    (hB : GivenLen S b) : GivenRat S (a / b) := ⟨a, b, ha, hb, hA, hB, rfl⟩

private lemma rat_one {S : Set Pt} {r : ℝ} (h : GivenRat S r) : GivenRat S 1 := by
  obtain ⟨x, y, hx, hy, hX, -, -⟩ := h
  exact ⟨x, x, hx, hx, hX, hX, (div_self hx.ne').symm⟩

private lemma len_mul {S : Set Pt} {r a : ℝ} (hr : GivenRat S r) (ha : 0 < a) (hA : GivenLen S a) :
    GivenLen S (r * a) := by
  obtain ⟨x, y, hx, hy, hX, hY, rfl⟩ := hr
  exact len_fourth hx hy ha hX hY hA

private lemma rat_inv {S : Set Pt} {r : ℝ} (h : GivenRat S r) : GivenRat S r⁻¹ := by
  obtain ⟨x, y, hx, hy, hX, hY, rfl⟩ := h
  exact ⟨y, x, hy, hx, hY, hX, inv_div x y⟩

private lemma rat_mul {S : Set Pt} {r s : ℝ} (hr : GivenRat S r) (hs : GivenRat S s) : GivenRat S (r * s) := by
  obtain ⟨u, v, hu, hv, hU, hV, rfl⟩ := hs
  exact ⟨r * u, v, mul_pos (rat_pos hr) hu, hv, len_mul hr hu hU, hV, (mul_div_assoc _ _ _).symm⟩

private lemma rat_div {S : Set Pt} {r s : ℝ} (hr : GivenRat S r) (hs : GivenRat S s) : GivenRat S (r / s) := by
  rw [div_eq_mul_inv]; exact rat_mul hr (rat_inv hs)

private lemma rat_add {S : Set Pt} {r s : ℝ} (hr : GivenRat S r) (hs : GivenRat S s) : GivenRat S (r + s) := by
  obtain ⟨u, v, hu, hv, hU, hV, rfl⟩ := hs
  have h0 := mul_pos (rat_pos hr) hv
  refine ⟨r * v + u, v, add_pos h0 hu, hv, len_add h0 hu (len_mul hr hv hV) hU, hV, ?_⟩
  rw [add_div, mul_div_assoc, div_self hv.ne', mul_one]

private lemma rat_sub {S : Set Pt} {r s : ℝ} (hr : GivenRat S r) (hs : GivenRat S s) (hlt : s < r) :
    GivenRat S (r - s) := by
  obtain ⟨u, v, hu, hv, hU, hV, rfl⟩ := hs
  have hlt' : u < r * v := by rwa [div_lt_iff₀ hv] at hlt
  refine ⟨r * v - u, v, sub_pos.mpr hlt', hv, len_sub hu hlt' (len_mul hr hv hV) hU, hV, ?_⟩
  rw [sub_div, mul_div_assoc, div_self hv.ne', mul_one]

private lemma rat_sqrt {S : Set Pt} {r : ℝ} (h : GivenRat S r) : GivenRat S (Real.sqrt r) := by
  obtain ⟨x, y, hx, hy, hX, hY, rfl⟩ := h
  have hs : Real.sqrt (x * y) * Real.sqrt (x * y) = x * y := Real.mul_self_sqrt (mul_pos hx hy).le
  refine rat_eq (rat_of (Real.sqrt_pos.mpr (mul_pos hx hy)) hy (len_mean hx hy hX hY) hY) ?_
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos (Real.sqrt_pos.mpr (mul_pos hx hy)) hy), div_mul_div_comm, hs]
  field_simp <;> ring

private lemma eir_mk {S : Set Pt} {a b d k : ℝ} (hd : 0 < d) (hD : GivenLen S d) (hk : GivenRat S k)
    (hb : 0 < b) (e : a = d + k * b) : ExceedsInRatio S a b := by
  have hkb := mul_pos (rat_pos hk) hb
  refine ⟨d, hd, by rw [e]; linarith, hD, rat_eq hk ?_⟩
  rw [e, add_sub_cancel_left, mul_div_assoc, div_self hb.ne', mul_one]

private lemma eir_dest {S : Set Pt} {a b : ℝ} (hb : 0 < b) (h : ExceedsInRatio S a b) :
    ∃ d k : ℝ, 0 < d ∧ GivenLen S d ∧ GivenRat S k ∧ a = d + k * b := by
  obtain ⟨d, hd, -, hD, hk⟩ := h
  exact ⟨d, _, hd, hD, hk, by rw [div_mul_cancel₀ _ hb.ne']; ring⟩

/-- The ratio `u : v` determined by `(k₁ - K) u = (K - k₂) v` with `k₁ ≠ k₂` given. -/
private lemma ratio_aux {S : Set Pt} {k₁ k₂ K u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h1 : GivenRat S k₁)
    (h2 : GivenRat S k₂) (hK : GivenRat S K) (hne : k₁ ≠ k₂) (E : (k₁ - K) * u = (K - k₂) * v) :
    GivenRat S (u / v) := by
  rcases lt_trichotomy k₁ K with h | h | h
  · have h' : K < k₂ := by nlinarith
    exact rat_eq (rat_div (rat_sub h2 hK h') (rat_sub hK h1 h))
      (by rw [div_eq_div_iff (sub_pos.mpr h).ne' hv.ne']; linear_combination E)
  · exfalso
    rw [h] at E
    have h0 : (K - k₂) * v = 0 := by linear_combination -E
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact hne (by linarith)
    · linarith
  · have h' : k₂ < K := by nlinarith
    exact rat_eq (rat_div (rat_sub hK h2 h') (rat_sub h1 hK h))
      (by rw [div_eq_div_iff (sub_pos.mpr h).ne' hv.ne']; linear_combination -E)

/-! ### Lemmas for position -/

private lemma vsub_smul_of_mem {a b B C B' C' : Pt} (hB : B ∈ line[ℝ, a, b]) (hC : C ∈ line[ℝ, a, b])
    (hB' : B' ∈ line[ℝ, a, b]) (hC' : C' ∈ line[ℝ, a, b]) (hBC : B ≠ C) :
    ∃ σ : ℝ, B' -ᵥ C' = σ • (B -ᵥ C) := by
  have h1 := AffineSubspace.vsub_mem_direction hB hC
  have h2 := AffineSubspace.vsub_mem_direction hB' hC'
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at h1 h2
  obtain ⟨β, hβ⟩ := h1
  obtain ⟨β', hβ'⟩ := h2
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_smul, eq_comm, vsub_eq_zero_iff_eq] at hβ
    exact hBC hβ
  exact ⟨β' / β, by rw [← hβ', ← hβ, smul_smul, div_mul_cancel₀ _ hβ0]⟩

private lemma line_eq_of_span {A B C D : Pt} (hA : A ∈ line[ℝ, C, D])
    (h : (ℝ ∙ (A -ᵥ B)) = ℝ ∙ (C -ᵥ D)) : line[ℝ, A, B] = line[ℝ, C, D] :=
  AffineSubspace.ext_of_direction_eq
    (by rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair, h])
    ⟨A, left_mem_affineSpan_pair _ _ _, hA⟩

private lemma ray_pt {S : Set Pt} {Q P B E : Pt} (hQ : Constructible S Q) (hP : Constructible S P) (hPQ : P ≠ Q)
    (hB : Constructible S B) (hE : Constructible S E) (t : ℝ) (ht : |t| * dist Q P = dist B E) :
    Constructible S (AffineMap.lineMap Q P t) := by
  obtain ⟨L, hL, hQL⟩ := transfer hQ hB hE
  refine .lineCircle hQ hP hQ hL hPQ.symm (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
  rw [dist_lineMap_left, Real.norm_eq_abs, ht, dist_comm L Q, hQL]

private lemma core_aux {S : Set Pt} {E B P₁ R₁ Q X : Pt} (hE : Constructible S E) (hB : Constructible S B)
    (hP₁ : Constructible S P₁) (hR₁ : Constructible S R₁) (hBE : B ≠ E) (hXE : dist X E = dist B E)
    (hP₁Q : dist P₁ Q = dist B E) (hR₁Q : dist R₁ Q = dist B E)
    (hc : Real.cos (∠ X E B) = Real.cos (∠ P₁ Q R₁)) : Constructible S X := by
  have hd : dist X B = dist P₁ R₁ := by
    apply (mul_self_inj dist_nonneg dist_nonneg).mp
    rw [EuclideanGeometry.law_cos X E B, EuclideanGeometry.law_cos P₁ Q R₁, hXE, hP₁Q, hR₁Q, hc]
  obtain ⟨T, hT, hBT⟩ := transfer hB hP₁ hR₁
  exact .circleCircle hE hB hB hT hBE.symm hXE (by rw [hd, dist_comm T B, hBT])

/-- A point at the distance `EB` from a given point `E`, making with the given point `B` an angle at `E` equal to
a given angle or its supplement, is given. -/
private lemma core {S : Set Pt} {E B P Q R X : Pt} (hE : Constructible S E) (hB : Constructible S B)
    (hP : Constructible S P) (hQ : Constructible S Q) (hR : Constructible S R)
    (hBE : B ≠ E) (hPQ : P ≠ Q) (hRQ : R ≠ Q) (hXE : dist X E = dist B E)
    (hcos : Real.cos (∠ X E B) = Real.cos (∠ P Q R) ∨ Real.cos (∠ X E B) = -Real.cos (∠ P Q R)) :
    Constructible S X := by
  have hQP : 0 < dist Q P := dist_pos.mpr hPQ.symm
  have hQR : 0 < dist Q R := dist_pos.mpr hRQ.symm
  have hs : 0 < dist B E / dist Q R := div_pos (dist_pos.mpr hBE) hQR
  have ht : 0 < dist B E / dist Q P := div_pos (dist_pos.mpr hBE) hQP
  have hR₁ := ray_pt hQ hR hRQ hB hE (dist B E / dist Q R)
    (by rw [abs_of_pos hs, div_mul_cancel₀ _ hQR.ne'])
  have hR₁Q : dist (AffineMap.lineMap Q R (dist B E / dist Q R)) Q = dist B E := by
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos hs, div_mul_cancel₀ _ hQR.ne']
  rcases hcos with h | h
  · have hP₁ := ray_pt hQ hP hPQ hB hE (dist B E / dist Q P)
      (by rw [abs_of_pos ht, div_mul_cancel₀ _ hQP.ne'])
    refine core_aux hE hB hP₁ hR₁ hBE hXE ?_ hR₁Q ?_
    · rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht, div_mul_cancel₀ _ hQP.ne']
    · rw [h]
      simp only [EuclideanGeometry.angle, AffineMap.lineMap_vsub_left]
      rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ht, InnerProductGeometry.angle_smul_right_of_pos _ _ hs]
  · have ht' : -(dist B E / dist Q P) < 0 := neg_lt_zero.mpr ht
    have hP₁ := ray_pt hQ hP hPQ hB hE (-(dist B E / dist Q P))
      (by rw [abs_neg, abs_of_pos ht, div_mul_cancel₀ _ hQP.ne'])
    refine core_aux hE hB hP₁ hR₁ hBE hXE ?_ hR₁Q ?_
    · rw [dist_lineMap_left, Real.norm_eq_abs, abs_neg, abs_of_pos ht, div_mul_cancel₀ _ hQP.ne']
    · rw [h]
      simp only [EuclideanGeometry.angle, AffineMap.lineMap_vsub_left]
      rw [InnerProductGeometry.angle_smul_left_of_neg _ _ ht', InnerProductGeometry.angle_smul_right_of_pos _ _ hs,
        InnerProductGeometry.angle_neg_left, Real.cos_pi_sub]

/-! ### Constructible points from countably many given points are countable -/

private lemma finite_of_three {s : Set Pt}
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → False) : s.Finite := by
  by_contra hs
  obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hs 3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp htc
  exact h x (hts (by simp)) y (hts (by simp)) z (hts (by simp)) hxy hxz hyz

private lemma line_eq_of_two {a b p q : Pt} (hab : a ≠ b) (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b])
    (hpq : p ≠ q) : line[ℝ, p, q] = line[ℝ, a, b] := by
  obtain ⟨σ, hσ⟩ := vsub_smul_of_mem (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b) hp hq hab
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [zero_smul, vsub_eq_zero_iff_eq] at hσ
    exact hpq hσ
  exact line_eq_of_span hp (by rw [hσ, Submodule.span_singleton_smul_eq (Ne.isUnit hσ0)])

private lemma finite_LL (a b c d : Pt) :
    {p : Pt | a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]}.Finite := by
  apply finite_of_three
  rintro x ⟨hab, hcd, hne, hx1, hx2⟩ y ⟨-, -, -, hy1, hy2⟩ z - hxy - -
  exact hne ((line_eq_of_two hab hx1 hy1 hxy).symm.trans (line_eq_of_two hcd hx2 hy2 hxy))

private lemma finite_LC (a b c r : Pt) :
    {p : Pt | a ≠ b ∧ p ∈ line[ℝ, a, b] ∧ dist p c = dist r c}.Finite := by
  apply finite_of_three
  rintro x ⟨-, hx1, hx2⟩ y ⟨-, hy1, hy2⟩ z ⟨-, hz1, hz2⟩ hxy hxz hyz
  have hcos : Cospherical ({x, y, z} : Set Pt) := by
    refine ⟨c, dist r c, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro p (rfl | rfl | rfl) <;> assumption
  have hind := hcos.affineIndependent_of_ne hxy hxz hyz
  rw [affineIndependent_iff_not_collinear_set] at hind
  exact hind (collinear_triple_of_mem_affineSpan_pair hx1 hy1 hz1)

private lemma finite_CC (c₁ r₁ c₂ r₂ : Pt) :
    {p : Pt | c₁ ≠ c₂ ∧ dist p c₁ = dist r₁ c₁ ∧ dist p c₂ = dist r₂ c₂}.Finite := by
  apply finite_of_three
  rintro x ⟨hc, hx1, hx2⟩ y ⟨-, hy1, hy2⟩ z ⟨-, hz1, hz2⟩ hxy hxz hyz
  have hs : (⟨c₁, dist r₁ c₁⟩ : EuclideanGeometry.Sphere Pt) ≠ ⟨c₂, dist r₂ c₂⟩ :=
    fun h => hc (congrArg EuclideanGeometry.Sphere.center h)
  rcases EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two finrank_euclideanSpace_fin hs hxy
    (EuclideanGeometry.mem_sphere.mpr hx1) (EuclideanGeometry.mem_sphere.mpr hy1)
    (EuclideanGeometry.mem_sphere.mpr hz1) (EuclideanGeometry.mem_sphere.mpr hx2)
    (EuclideanGeometry.mem_sphere.mpr hy2) (EuclideanGeometry.mem_sphere.mpr hz2) with h | h
  · exact hxz h.symm
  · exact hyz h.symm

/-- One round of construction. -/
private def step (T : Set Pt) : Set Pt :=
  T ∪ {p | ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ d ∈ T,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]}
    ∪ {p | ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ r ∈ T, a ≠ b ∧ p ∈ line[ℝ, a, b] ∧ dist p c = dist r c}
    ∪ {p | ∃ c₁ ∈ T, ∃ r₁ ∈ T, ∃ c₂ ∈ T, ∃ r₂ ∈ T,
      c₁ ≠ c₂ ∧ dist p c₁ = dist r₁ c₁ ∧ dist p c₂ = dist r₂ c₂}

private lemma step_countable {T : Set Pt} (hT : T.Countable) : (step T).Countable := by
  have h4 := hT.prod (hT.prod (hT.prod hT))
  refine ((hT.union ?_).union ?_).union ?_
  · refine (h4.biUnion (fun q _ => (finite_LL q.1 q.2.1 q.2.2.1 q.2.2.2).countable)).mono ?_
    rintro p ⟨a, ha, b, hb, c, hc, d, hd, h⟩
    exact Set.mem_biUnion (x := (a, b, c, d))
      (Set.mk_mem_prod ha (Set.mk_mem_prod hb (Set.mk_mem_prod hc hd))) h
  · refine (h4.biUnion (fun q _ => (finite_LC q.1 q.2.1 q.2.2.1 q.2.2.2).countable)).mono ?_
    rintro p ⟨a, ha, b, hb, c, hc, d, hd, h⟩
    exact Set.mem_biUnion (x := (a, b, c, d))
      (Set.mk_mem_prod ha (Set.mk_mem_prod hb (Set.mk_mem_prod hc hd))) h
  · refine (h4.biUnion (fun q _ => (finite_CC q.1 q.2.1 q.2.2.1 q.2.2.2).countable)).mono ?_
    rintro p ⟨a, ha, b, hb, c, hc, d, hd, h⟩
    exact Set.mem_biUnion (x := (a, b, c, d))
      (Set.mk_mem_prod ha (Set.mk_mem_prod hb (Set.mk_mem_prod hc hd))) h

private def stage (S : Set Pt) : ℕ → Set Pt
  | 0 => S
  | n + 1 => step (stage S n)

private lemma stage_mono (S : Set Pt) : Monotone (stage S) :=
  monotone_nat_of_le_succ (fun n p hp => by
    show p ∈ step (stage S n)
    exact Or.inl (Or.inl (Or.inl hp)))

private lemma mem_stage {S : Set Pt} {p : Pt} (h : Constructible S p) : ∃ n, p ∈ stage S n := by
  induction h with
  | base hp => exact ⟨0, hp⟩
  | @lineLine a b c d p _ _ _ _ hab hcd hne hp1 hp2 iha ihb ihc ihd =>
    obtain ⟨n1, h1⟩ := iha
    obtain ⟨n2, h2⟩ := ihb
    obtain ⟨n3, h3⟩ := ihc
    obtain ⟨n4, h4⟩ := ihd
    refine ⟨n1 + n2 + n3 + n4 + 1, ?_⟩
    show p ∈ step (stage S (n1 + n2 + n3 + n4))
    have m := stage_mono S
    exact Or.inl (Or.inl (Or.inr ⟨a, m (by omega) h1, b, m (by omega) h2, c, m (by omega) h3, d,
      m (by omega) h4, hab, hcd, hne, hp1, hp2⟩))
  | @lineCircle a b c r p _ _ _ _ hab hp hpc iha ihb ihc ihr =>
    obtain ⟨n1, h1⟩ := iha
    obtain ⟨n2, h2⟩ := ihb
    obtain ⟨n3, h3⟩ := ihc
    obtain ⟨n4, h4⟩ := ihr
    refine ⟨n1 + n2 + n3 + n4 + 1, ?_⟩
    show p ∈ step (stage S (n1 + n2 + n3 + n4))
    have m := stage_mono S
    exact Or.inl (Or.inr ⟨a, m (by omega) h1, b, m (by omega) h2, c, m (by omega) h3, r,
      m (by omega) h4, hab, hp, hpc⟩)
  | @circleCircle c₁ r₁ c₂ r₂ p _ _ _ _ hc hp1 hp2 ih1 ih2 ih3 ih4 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    obtain ⟨n3, h3⟩ := ih3
    obtain ⟨n4, h4⟩ := ih4
    refine ⟨n1 + n2 + n3 + n4 + 1, ?_⟩
    show p ∈ step (stage S (n1 + n2 + n3 + n4))
    have m := stage_mono S
    exact Or.inr ⟨c₁, m (by omega) h1, r₁, m (by omega) h2, c₂, m (by omega) h3, r₂,
      m (by omega) h4, hc, hp1, hp2⟩

private lemma stage_countable {S : Set Pt} (hS : S.Countable) : ∀ n, (stage S n).Countable
  | 0 => hS
  | n + 1 => step_countable (stage_countable hS n)

/-- From countably many given points, some positive length is not given. -/
private lemma exists_not_len {S : Set Pt} (hS : S.Countable) : ∃ y : ℝ, 0 < y ∧ ¬ GivenLen S y := by
  have hC : {p | Constructible S p}.Countable :=
    (Set.countable_iUnion (stage_countable hS)).mono (fun p hp => Set.mem_iUnion.mpr (mem_stage hp))
  have hD : {x | GivenLen S x}.Countable := by
    refine ((hC.prod hC).image (fun q : Pt × Pt => dist q.1 q.2)).mono ?_
    rintro x ⟨A, B, hA, hB, rfl⟩
    exact ⟨(A, B), Set.mk_mem_prod hA hB, rfl⟩
  by_contra hcon
  push Not at hcon
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {x | GivenLen S x} := fun y hy => hcon y hy.1
  have h0 := MeasureTheory.measure_mono_null hsub (hD.measure_zero MeasureTheory.volume)
  rw [Real.volume_Ioo] at h0
  norm_num at h0

/-! ### Proofs -/

theorem c26_true : c26 := by
  intro S a b ha hb hs hr
  have hab : 0 < a + b := add_pos ha hb
  have hbne := hb.ne'
  have habne := hab.ne'
  have h1 : GivenRat S (a / b / (a / b + 1)) := rat_div hr (rat_add hr (rat_one hr))
  have hA : GivenLen S a := len_eq (len_mul h1 hab hs) (by field_simp <;> ring)
  exact ⟨hA, len_eq (len_sub ha (by linarith) hs hA) (by ring)⟩

theorem c27_true : c27 := by
  intro S a b c ha hb hc h1 h2
  have := hb.ne'
  have := hc.ne'
  exact rat_eq (rat_div h1 h2) (by field_simp)

theorem c28_true : c28 := by
  intro S n _ a b ha hb h1 h2 j l
  have := (ha j).ne'
  have := (ha l).ne'
  have := (hb j).ne'
  have := (hb l).ne'
  exact rat_eq (rat_mul (rat_mul (rat_inv (h2 j)) (h1 j l)) (h2 l)) (by field_simp)

theorem c29_false : ¬ c29 := by
  intro h
  obtain ⟨Q, hQ⟩ := exists_ne (0 : Pt)
  have hS : ({0, Q} : Set Pt).Countable := ((Set.finite_singleton Q).insert 0).countable
  have h0 : Constructible ({0, Q} : Set Pt) 0 := .base (Set.mem_insert _ _)
  have hQc : Constructible ({0, Q} : Set Pt) Q := .base (Set.mem_insert_of_mem _ rfl)
  obtain ⟨a, ha, hA⟩ : ∃ a : ℝ, 0 < a ∧ GivenLen ({0, Q} : Set Pt) a :=
    ⟨dist (0 : Pt) Q, dist_pos.mpr hQ.symm, 0, Q, h0, hQc, rfl⟩
  obtain ⟨y, hy, hny⟩ := exists_not_len hS
  have hane := ha.ne'
  have hyne := hy.ne'
  have hyp : ExceedsInRatio ({0, Q} : Set Pt) (a + y) y :=
    ⟨a, ha, by linarith, hA, rat_eq (rat_of ha ha hA hA) (by field_simp; ring)⟩
  rcases (h _ a y ha hy).2 hyp with ⟨d, hd, hda, hD, hr⟩ | ⟨x, hx, hr, hX⟩
  · apply hny
    have hsub := len_sub hd hda hA hD
    have := (sub_pos.mpr hda).ne'
    exact len_eq (len_mul (rat_inv hr) (sub_pos.mpr hda) hsub) (by field_simp)
  · apply hny
    have hx' := len_eq (len_sub ha (by linarith) hX hA) (by ring : a + x - a = x)
    have := hx.ne'
    exact len_eq (len_mul hr hx hx') (by field_simp)

theorem c30_true : c30 := by
  intro S a b ha hb
  constructor
  · intro h
    obtain ⟨d, k, hd, hD, hk, e⟩ := eir_dest hb h
    have hk0 := rat_pos hk
    have hk1 : (k + 1) ≠ 0 := (by linarith : (0 : ℝ) < k + 1).ne'
    have hi := rat_inv (rat_add hk (rat_one hk))
    refine eir_mk (mul_pos (rat_pos hi) hd) (len_mul hi hd hD) (rat_mul hk hi) (add_pos ha hb) ?_
    subst e
    field_simp <;> ring
  · intro h
    obtain ⟨d, k, hd, hD, hk, e⟩ := eir_dest (add_pos ha hb) h
    have hk0 := rat_pos hk
    have hk1 : k < 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    have hi := rat_inv (rat_sub (rat_one hk) hk hk1)
    refine eir_mk (mul_pos (rat_pos hi) hd) (len_mul hi hd hD) (rat_mul hk hi) hb ?_
    rw [show (1 - k)⁻¹ * d + k * (1 - k)⁻¹ * b = (d + k * b) / (1 - k) by ring,
      eq_div_iff (sub_pos.mpr hk1).ne']
    linear_combination e

theorem c31_true : c31 := by
  intro S a b c ha hb hc h1 h2
  rcases lt_trichotomy c a with h | h | h
  · right; left
    exact ⟨a - c, sub_pos.mpr h, len_eq (len_sub (add_pos hb hc) (by linarith) h1 h2) (by ring), by ring⟩
  · left; exact h.symm
  · right; right
    exact ⟨c - a, sub_pos.mpr h, len_eq (len_sub (add_pos ha hb) (by linarith) h2 h1) (by ring), by ring⟩

theorem c32_true : c32 := by
  intro S a b c ha hb hc hr h
  obtain ⟨d, m, hd, hD, hm, e⟩ := eir_dest hc h
  refine eir_mk (mul_pos (rat_pos hr) hd) (len_mul hr hd hD) (rat_mul hr hm) hc ?_
  subst e
  have := hb.ne'
  field_simp <;> ring

theorem c33_true : c33 := by
  intro S a b c₁ c₂ ha hb h1 h2 hr hC1 hC2
  have hk := rat_pos hr
  have hbne := hb.ne'
  have hane := ha.ne'
  have hbc := (add_pos hb h2).ne'
  rcases lt_trichotomy c₁ (a / b * c₂) with h | h | h
  · right; right
    have hlt : (a / b)⁻¹ * c₁ < c₂ :=
      lt_of_lt_of_eq (mul_lt_mul_of_pos_left h (inv_pos.mpr hk)) (by field_simp)
    refine eir_mk (sub_pos.mpr hlt) (len_sub (mul_pos (inv_pos.mpr hk) h1) hlt hC2 (len_mul (rat_inv hr) h1 hC1))
      (rat_inv hr) (by linarith) ?_
    field_simp <;> ring
  · left
    subst h
    exact rat_eq hr (by field_simp <;> ring)
  · right; left
    refine eir_mk (sub_pos.mpr h) (len_sub (mul_pos hk h2) h hC1 (len_mul hr h2 hC2)) hr (by linarith) ?_
    field_simp <;> ring

theorem c34_true : c34 := by
  intro S a b c₁ c₂ ha hb h1 h2 hl1 hl2 hr hC1 hC2
  have hk := rat_pos hr
  have hbne := hb.ne'
  have hane := ha.ne'
  have hbc := (sub_pos.mpr hl2).ne'
  rcases lt_trichotomy c₁ (a / b * c₂) with h | h | h
  · right; left
    refine eir_mk (sub_pos.mpr h) (len_sub h1 h (len_mul hr h2 hC2) hC1) hr (by linarith) ?_
    field_simp <;> ring
  · left
    subst h
    exact rat_eq hr (by field_simp <;> ring)
  · right; right
    have hlt : c₂ < (a / b)⁻¹ * c₁ :=
      lt_of_eq_of_lt (by field_simp) (mul_lt_mul_of_pos_left h (inv_pos.mpr hk))
    refine eir_mk (sub_pos.mpr hlt) (len_sub h2 hlt (len_mul (rat_inv hr) h1 hC1) hC2) (rat_inv hr)
      (by linarith) ?_
    field_simp <;> ring

theorem c35_true : c35 := by
  intro S a b c₁ c₂ ha hb h1 h2 hl hr hC1 hC2
  have hk := rat_pos hr
  have hbne := hb.ne'
  have hane := ha.ne'
  have hp := mul_pos (inv_pos.mpr hk) h1
  refine eir_mk (add_pos hp h2) (len_add hp h2 (len_mul (rat_inv hr) h1 hC1) hC2) (rat_inv hr) (by linarith) ?_
  field_simp <;> ring

theorem c36_true : c36 := by
  intro S a b c ha hb hc h1 h2
  obtain ⟨d₁, k₁, hd₁, hD₁, hk₁, e₁⟩ := eir_dest hb h1
  obtain ⟨d₂, k₂, hd₂, hD₂, hk₂, e₂⟩ := eir_dest hb h2
  have p1 := rat_pos hk₁
  have p2 := rat_pos hk₂
  have n1 := p1.ne'
  have n2 := p2.ne'
  subst e₁ e₂
  rcases lt_trichotomy d₁ (k₁ / k₂ * d₂) with h | h | h
  · right; right
    have hlt : k₂ / k₁ * d₁ < d₂ :=
      lt_of_lt_of_eq (mul_lt_mul_of_pos_left h (div_pos p2 p1)) (by field_simp)
    refine eir_mk (sub_pos.mpr hlt) (len_sub (mul_pos (div_pos p2 p1) hd₁) hlt hD₂
      (len_mul (rat_div hk₂ hk₁) hd₁ hD₁)) (rat_div hk₂ hk₁) ha ?_
    field_simp <;> ring
  · left
    have := hc.ne'
    subst h
    exact rat_eq (rat_div hk₁ hk₂) (by field_simp <;> ring)
  · right; left
    refine eir_mk (sub_pos.mpr h) (len_sub (mul_pos (div_pos p1 p2) hd₂) h hD₁
      (len_mul (rat_div hk₁ hk₂) hd₂ hD₂)) (rat_div hk₁ hk₂) hc ?_
    field_simp <;> ring

theorem c37_true : c37 := by
  intro S a b c ha hb hc h1 h2
  obtain ⟨d₁, k₁, hd₁, hD₁, hk₁, e₁⟩ := eir_dest hb h1
  obtain ⟨d₂, k₂, hd₂, hD₂, hk₂, e₂⟩ := eir_dest hc h2
  have p1 := rat_pos hk₁
  have p2 := rat_pos hk₂
  rcases lt_trichotomy d₁ d₂ with h | h | h
  · right; left
    refine eir_mk (mul_pos (inv_pos.mpr p1) (sub_pos.mpr h))
      (len_mul (rat_inv hk₁) (sub_pos.mpr h) (len_sub hd₁ h hD₂ hD₁)) (rat_div hk₂ hk₁) hc ?_
    rw [show k₁⁻¹ * (d₂ - d₁) + k₂ / k₁ * c = (d₂ - d₁ + k₂ * c) / k₁ by ring, eq_div_iff p1.ne']
    linear_combination e₂ - e₁
  · left
    refine rat_eq (rat_div hk₂ hk₁) ?_
    rw [div_eq_div_iff p1.ne' hc.ne']
    linear_combination e₁ - e₂ + h
  · right; right
    refine eir_mk (mul_pos (inv_pos.mpr p2) (sub_pos.mpr h))
      (len_mul (rat_inv hk₂) (sub_pos.mpr h) (len_sub hd₂ h hD₁ hD₂)) (rat_div hk₁ hk₂) hb ?_
    rw [show k₂⁻¹ * (d₁ - d₂) + k₁ / k₂ * b = (d₁ - d₂ + k₁ * b) / k₂ by ring, eq_div_iff p2.ne']
    linear_combination e₁ - e₂

theorem c38_true : c38 := by
  intro S a b c ha hb hc h1 h2
  obtain ⟨d₁, k₁, hd₁, hD₁, hk₁, e₁⟩ := eir_dest hb h1
  obtain ⟨d₂, k₂, hd₂, hD₂, hk₂, e₂⟩ := eir_dest hc h2
  have p1 := rat_pos hk₁
  refine eir_mk (add_pos hd₁ (mul_pos p1 hd₂)) (len_add hd₁ (mul_pos p1 hd₂) hD₁ (len_mul hk₁ hd₂ hD₂))
    (rat_mul hk₁ hk₂) hc ?_
  rw [e₁, e₂]
  ring

theorem c39_true : c39 := by
  intro S a b x y hx hy hxa hyb hA hB hr
  have hk := rat_pos hr
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hxne := hx.ne'
  have hyne := hy.ne'
  have hby := (sub_pos.mpr hyb).ne'
  rcases lt_trichotomy a (x / y * b) with h | h | h
  · right; right
    have hlt : (x / y)⁻¹ * a < b :=
      lt_of_lt_of_eq (mul_lt_mul_of_pos_left h (inv_pos.mpr hk)) (by field_simp)
    refine eir_mk (sub_pos.mpr hlt) (len_sub (mul_pos (inv_pos.mpr hk) ha) hlt hB (len_mul (rat_inv hr) ha hA))
      (rat_inv hr) (by linarith) ?_
    field_simp <;> ring
  · left
    subst h
    exact rat_eq hr (by field_simp <;> ring)
  · right; left
    refine eir_mk (sub_pos.mpr h) (len_sub (mul_pos hk hb) h hA (len_mul hr hb hB)) hr (by linarith) ?_
    field_simp <;> ring

theorem c40_true : c40 := by
  intro S a b x y ha hb hx hy hA hB hr
  have hk := rat_pos hr
  have hxne := hx.ne'
  have hyne := hy.ne'
  have hby := (add_pos hb hy).ne'
  rcases lt_trichotomy a (x / y * b) with h | h | h
  · right; right
    have hlt : (x / y)⁻¹ * a < b :=
      lt_of_lt_of_eq (mul_lt_mul_of_pos_left h (inv_pos.mpr hk)) (by field_simp)
    refine eir_mk (sub_pos.mpr hlt) (len_sub (mul_pos (inv_pos.mpr hk) ha) hlt hB (len_mul (rat_inv hr) ha hA))
      (rat_inv hr) (by linarith) ?_
    field_simp <;> ring
  · left
    subst h
    exact rat_eq hr (by field_simp <;> ring)
  · right; left
    refine eir_mk (sub_pos.mpr h) (len_sub (mul_pos hk hb) h hA (len_mul hr hb hB)) hr (by linarith) ?_
    field_simp <;> ring

theorem c41_true : c41 := fun _ a b d _ _ _ h1 h2 => rat_eq (rat_add h1 h2) (add_div a b d).symm

theorem c42_true : c42 := by
  intro S ae eb cz zd h1 h2 h3 h4 hK hk₁ hk₂ hne
  have n3 := h3.ne'
  have n4 := h4.ne'
  have n34 := (add_pos h3 h4).ne'
  have E : (ae / cz - (ae + eb) / (cz + zd)) * cz = ((ae + eb) / (cz + zd) - eb / zd) * zd := by
    field_simp <;> ring
  have hr : GivenRat S (cz / zd) := ratio_aux h3 h4 hk₁ hk₂ hK hne E
  have hall : ∀ x ∈ [ae + eb, ae, eb, cz + zd, cz, zd], 0 < x ∧ GivenRat S (x / zd) := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨add_pos h1 h2, rat_eq (rat_mul hK (rat_add hr (rat_one hr))) (by field_simp)⟩
    · exact ⟨h1, rat_eq (rat_mul hk₁ hr) (by field_simp)⟩
    · exact ⟨h2, hk₂⟩
    · exact ⟨add_pos h3 h4, rat_eq (rat_add hr (rat_one hr)) (by field_simp)⟩
    · exact ⟨h3, hr⟩
    · exact ⟨h4, rat_eq (rat_one hr) (div_self n4).symm⟩
  intro x hx y hy
  obtain ⟨px, hX⟩ := hall x hx
  obtain ⟨py, hY⟩ := hall y hy
  have := py.ne'
  exact rat_eq (rat_div hX hY) (by field_simp)

theorem c43_true : c43 := by
  intro S a b c ha hb hc hp h
  have := hb.ne'
  have := hc.ne'
  have e : a / c = a / b * (b / c) := by field_simp
  rw [← hp] at e
  exact rat_eq (rat_sqrt h) (by rw [e, Real.sqrt_mul_self (div_pos ha hb).le])

theorem c44_true : c44 := by
  rintro S X Y p (⟨l, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩ | ⟨c, r, hc, -, ⟨u, v, hu, hv, rfl⟩, rfl⟩)
    (⟨l', ⟨a', b', ha', hb', hab', rfl⟩, rfl⟩ | ⟨c', r', hc', -, ⟨u', v', hu', hv', rfl⟩, rfl⟩) hXY hpX hpY
  · exact .lineLine ha hb ha' hb' hab hab' (fun h => hXY (by rw [h])) hpX hpY
  · obtain ⟨L, hL, hcL⟩ := transfer hc' hu' hv'
    exact .lineCircle ha hb hc' hL hab hpX (by rw [Metric.mem_sphere.mp hpY, dist_comm L c', hcL])
  · obtain ⟨L, hL, hcL⟩ := transfer hc hu hv
    exact .lineCircle ha' hb' hc hL hab' hpY (by rw [Metric.mem_sphere.mp hpX, dist_comm L c, hcL])
  · have h1 := Metric.mem_sphere.mp hpX
    have h2 := Metric.mem_sphere.mp hpY
    have hcc : c ≠ c' := by
      rintro rfl
      exact hXY (by rw [← h1, ← h2])
    obtain ⟨L, hL, hcL⟩ := transfer hc hu hv
    obtain ⟨L', hL', hcL'⟩ := transfer hc' hu' hv'
    exact .circleCircle hc hL hc' hL' hcc (by rw [h1, dist_comm L c, hcL]) (by rw [h2, dist_comm L' c', hcL'])

theorem c45_true : c45 := fun _ A B hA hB hAB => ⟨⟨A, B, hA, hB, hAB, rfl⟩, ⟨A, B, hA, hB, rfl⟩⟩

theorem c46_true : c46 := by
  intro S A B _ ⟨a, b, ha, hb, hab, hl⟩ ⟨u, v, hu, hv, huv⟩ hA
  obtain ⟨L, hL, hAL⟩ := transfer hA hu hv
  have hBm : B ∈ line[ℝ, a, b] := hl ▸ right_mem_affineSpan_pair _ _ _
  exact .lineCircle ha hb hA hL hab hBm (by rw [dist_comm B A, ← huv, ← hAL, dist_comm])

theorem c47_true : c47 := by
  intro S A E m ⟨a, b, ha, hb, hab, hm⟩ hA _ hpar hne
  subst hm
  have hAm : A ∉ line[ℝ, a, b] := fun h =>
    hne (AffineSubspace.ext_of_direction_eq hpar.direction_eq ⟨A, left_mem_affineSpan_pair _ _ _, h⟩)
  obtain ⟨E', hE', hE'A, hpar', -⟩ := OldestOpen.Euclid.BookI.Prop31_true A a b hab hAm
  refine ⟨A, E', hA, constr_trans (constr_three hA ha hb) hE', hE'A.symm, ?_⟩
  exact AffineSubspace.ext_of_direction_eq (hpar.trans hpar'.symm).direction_eq
    ⟨A, left_mem_affineSpan_pair _ _ _, left_mem_affineSpan_pair _ _ _⟩

theorem c48_true : c48 := by
  intro S m C B D ⟨a, b, ha, hb, hab, hm⟩ hC hCm hBm hBC hDC _ _ ⟨P, Q, R, hP, hQ, hR, hPQ, hRQ, hθ⟩
  subst hm
  obtain ⟨B', hB', hB'm, hB'C⟩ : ∃ B', Constructible S B' ∧ B' ∈ line[ℝ, a, b] ∧ B' ≠ C := by
    by_cases h : a = C
    · exact ⟨b, hb, right_mem_affineSpan_pair _ _ _, fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a, ha, left_mem_affineSpan_pair _ _ _, h⟩
  obtain ⟨σ, hσ⟩ := vsub_smul_of_mem hBm hCm hB'm hCm hBC
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [zero_smul, vsub_eq_zero_iff_eq] at hσ
    exact hB'C hσ
  have hCD : 0 < dist C D := dist_pos.mpr hDC.symm
  have ht : 0 < dist B' C / dist C D := div_pos (dist_pos.mpr hB'C) hCD
  obtain ⟨X, hXdef⟩ : ∃ X : Pt, X = AffineMap.lineMap C D (dist B' C / dist C D) := ⟨_, rfl⟩
  have hXC : dist X C = dist B' C := by
    rw [hXdef, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht, div_mul_cancel₀ _ hCD.ne']
  have hX : Constructible S X := by
    refine core hC hB' hP hQ hR hB'C hPQ hRQ hXC ?_
    rw [hθ]
    simp only [EuclideanGeometry.angle, hXdef, AffineMap.lineMap_vsub_left, hσ]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ht]
    rcases lt_or_gt_of_ne hσ0 with h | h
    · right
      rw [InnerProductGeometry.angle_smul_right_of_neg _ _ h, InnerProductGeometry.angle_neg_right,
        Real.cos_pi_sub, InnerProductGeometry.angle_comm]
    · left
      rw [InnerProductGeometry.angle_smul_right_of_pos _ _ h, InnerProductGeometry.angle_comm]
  have hXne : X ≠ C := by
    intro h
    rw [h, dist_self] at hXC
    exact hB'C (dist_eq_zero.mp hXC.symm)
  refine ⟨C, X, hC, hX, hXne.symm, (line_eq_of_span (left_mem_affineSpan_pair _ _ _) ?_).symm⟩
  rw [hXdef, AffineMap.left_vsub_lineMap, Submodule.span_singleton_smul_eq (Ne.isUnit ht.ne')]

theorem c49_true : c49 := by
  intro S m A D C ⟨a, b, ha, hb, hab, hm⟩ hA hDm hCm hCD hAD _ _ ⟨P, Q, R, hP, hQ, hR, hPQ, hRQ, hθ⟩
  subst hm
  obtain ⟨σ, hσ⟩ := vsub_smul_of_mem hCm hDm (right_mem_affineSpan_pair _ _ _)
    (left_mem_affineSpan_pair _ _ _) hCD
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [zero_smul, vsub_eq_zero_iff_eq] at hσ
    exact hab hσ.symm
  have hADd : 0 < dist A D := dist_pos.mpr hAD
  have ht : 0 < dist b a / dist A D := div_pos (dist_pos.mpr hab.symm) hADd
  obtain ⟨X, hXdef⟩ : ∃ X : Pt, X = (dist b a / dist A D) • (A -ᵥ D) +ᵥ a := ⟨_, rfl⟩
  have hXa : dist X a = dist b a := by
    rw [hXdef, dist_vadd_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← dist_eq_norm_vsub Pt,
      div_mul_cancel₀ _ hADd.ne']
  have hX : Constructible S X := by
    refine core ha hb hP hQ hR hab.symm hPQ hRQ hXa ?_
    rw [hθ]
    simp only [EuclideanGeometry.angle, hXdef, vadd_vsub, hσ]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ht]
    rcases lt_or_gt_of_ne hσ0 with h | h
    · right
      rw [InnerProductGeometry.angle_smul_right_of_neg _ _ h, InnerProductGeometry.angle_neg_right,
        Real.cos_pi_sub]
    · left
      rw [InnerProductGeometry.angle_smul_right_of_pos _ _ h]
  have hXne : X ≠ a := by
    intro h
    rw [h, dist_self] at hXa
    exact hab (dist_eq_zero.mp hXa.symm).symm
  have hspan : (ℝ ∙ (A -ᵥ D)) = ℝ ∙ (X -ᵥ a) := by
    rw [hXdef, vadd_vsub, Submodule.span_singleton_smul_eq (Ne.isUnit ht.ne')]
  by_cases hAl : A ∈ line[ℝ, X, a]
  · exact ⟨X, a, hX, ha, hXne, line_eq_of_span hAl hspan⟩
  · obtain ⟨E, hE, hEA, hpar, -⟩ := OldestOpen.Euclid.BookI.Prop31_true A X a hXne hAl
    have hE' : Constructible S E := constr_trans (constr_three hA hX ha) hE
    refine ⟨A, E, hA, hE', hEA.symm, line_eq_of_span (left_mem_affineSpan_pair _ _ _) ?_⟩
    have hv := AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq.mp hpar
    rw [vectorSpan_pair, vectorSpan_pair] at hv
    rw [hspan, hv]

theorem c50_true : c50 := by
  intro S m A D ⟨a, b, ha, hb, hab, hm⟩ hA hD hAD ⟨u, v, hu, hv, huv⟩
  subst hm
  obtain ⟨L, hL, hAL⟩ := transfer hA hu hv
  have hDc : Constructible S D :=
    .lineCircle ha hb hA hL hab hD (by rw [dist_comm D A, ← huv, ← hAL, dist_comm])
  exact ⟨A, D, hA, hDc, hAD, rfl⟩

end OldestOpen.Listed.r2u02
