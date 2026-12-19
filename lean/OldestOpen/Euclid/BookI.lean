import OldestOpen.Euclid.Basic

/-!
# Euclid, *Elements* Book I

The Book I entries of Oldest Open (`problems/euclid-i-*.yaml`): Definition 17, the five postulates, the nine common
notions, and Propositions 1–48 with the porism to I.15. Each entry's statement is a `Prop` named after it (`Def17`,
`Post1`, `CommonNotion1`, `Prop01`, …, `Prop15Porism`, …, `Prop48`) and is proved true by `<Name>_true`.

Text: Heiberg's critical edition (*Euclidis Elementa* I, Teubner, 1883), with Heath's English (1908) as a
translation aid. The shared notions (the plane `Pt`, `area`, straightedge-and-compass `Constructible`) are in
`OldestOpen.Euclid.Basic`; the conventions specific to a group of propositions are given at the head of its section.

Helper lemmas are private, or live in a namespace named after the propositions they serve (`Prop09to12Aux`, …).
The independent second formalizations and the proofs that each agrees with the statement here
(docs/RULES.md §6, check 1) are in `OldestOpen.Fidelity.EuclidBookI`.
-/

namespace OldestOpen.Euclid.BookI

/-!
## Definition 17

Text: Heiberg (ed.), *Euclidis Elementa* I (Teubner, 1883); translation aid Heath (1908).
-/

section

open EuclideanGeometry

/-- **euclid-i-def-17** (Euclid, *Elements* I, Definition 17): every diameter bisects the circle.

Heiberg: διάμετρος δὲ τοῦ κύκλου ἐστὶν εὐθεῖά τις διὰ τοῦ κέντρου ἠγμένη καὶ περατουμένη ἐφʼ ἑκάτερα τὰ μέρη ὑπὸ
τῆς τοῦ κύκλου περιφερείας, ἥτις καὶ δίχα τέμνει τὸν κύκλον. ("A diameter of the circle is any straight line drawn
through the centre and terminated in both directions by the circumference of the circle, and such a straight line
also bisects the circle.")

Only the closing clause (ἥτις καὶ δίχα τέμνει τὸν κύκλον) is a claim; the rest defines "diameter". The text is
undamaged and Heiberg prints the clause without brackets; nothing is restored or emended.

Formalization:
- the circle (Def. 15, a plane figure) with centre `c` and radius `r > 0` is the closed disc `Metric.closedBall c r`;
- a diameter is a segment `p q` through the centre (`Sbtw ℝ p c q`) whose ends lie on the circumference
  (`dist p c = r`, `dist q c = r`);
- "bisects the circle": the two parts of the disc on either side of the line `line[ℝ, p, q]` have equal area
  (Lebesgue measure). A side of the line is named by any point `a` off it: the parts are the points of the disc
  strictly on `a`'s side and strictly on the other side. Points on the diameter itself form a null set, so open or
  closed halves give the same areas. The stronger form (the two halves are congruent) is `Def17_congruent` below. -/
def Def17 : Prop :=
  ∀ (c p q : Pt) (r : ℝ), 0 < r → dist p c = r → dist q c = r → Sbtw ℝ p c q →
    ∀ a : Pt, a ∉ line[ℝ, p, q] →
      area {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SSameSide x a} =
      area {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SOppSide x a}

/-- The point reflection through `c` preserves Lebesgue measure (it is `x ↦ (c + c) + (-x)`). -/
private lemma def17_volume_preimage (c : Pt) (A : Set Pt) :
    MeasureTheory.volume ((AffineEquiv.pointReflection ℝ c) ⁻¹' A) = MeasureTheory.volume A := by
  have h : ((AffineEquiv.pointReflection ℝ c) ⁻¹' A) = Neg.neg ⁻¹' ((fun h => (c + c) + h) ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage, AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
    rw [show c - x + c = c + c + -x by abel]
  rw [h, MeasureTheory.Measure.measure_preimage_neg, MeasureTheory.measure_preimage_add]

/-- The point reflection through a point `c` of a line swaps the two sides of the line. -/
private lemma def17_side {l : AffineSubspace ℝ Pt} {c a x : Pt} (hc : c ∈ l) :
    l.SOppSide (AffineEquiv.pointReflection ℝ c x) a ↔ l.SSameSide x a := by
  constructor
  · intro h
    have hx : x ∉ l := by
      intro hx
      apply h.left_notMem
      rw [AffineEquiv.pointReflection_apply]
      exact AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction hc hx) hc
    exact (AffineSubspace.sOppSide_pointReflection hc hx).trans h
  · intro h
    exact (AffineSubspace.sOppSide_pointReflection hc h.left_notMem).symm.trans_sSameSide h

/-- The point reflection through the centre carries one half of the disc onto the other. -/
private lemma def17_halves {l : AffineSubspace ℝ Pt} {c a : Pt} (r : ℝ) (hc : c ∈ l) :
    (AffineEquiv.pointReflection ℝ c) ⁻¹' {x | x ∈ Metric.closedBall c r ∧ l.SOppSide x a} =
      {x | x ∈ Metric.closedBall c r ∧ l.SSameSide x a} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall, def17_side hc]
  rw [AffineEquiv.coe_pointReflection, dist_pointReflection_left, dist_comm]

/-- Euclid I, Def. 17 is true: a diameter bisects the circle (equal areas). Proof: the point reflection through
the centre is measure preserving, maps the disc onto itself and swaps the two sides of every line through the
centre. -/
theorem Def17_true : Def17 := by
  intro c p q r _ _ _ hpcq a _
  have hc : c ∈ line[ℝ, p, q] := hpcq.wbtw.mem_affineSpan
  unfold area
  rw [← def17_halves r hc, def17_volume_preimage]

/-- The stronger form of Def. 17: the two halves of the disc cut off by a diameter are congruent (an isometry of the
plane, the point reflection through the centre, carries one onto the other). -/
theorem Def17_congruent (c p q : Pt) (r : ℝ) (hpcq : Sbtw ℝ p c q) (a : Pt) :
    ∃ f : Pt ≃ᵢ Pt,
      f '' {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SSameSide x a} =
        {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SOppSide x a} := by
  have hc : c ∈ line[ℝ, p, q] := hpcq.wbtw.mem_affineSpan
  refine ⟨(AffineIsometryEquiv.pointReflection ℝ c).toIsometryEquiv, ?_⟩
  rw [← def17_halves r hc]
  exact Set.image_preimage_eq _ (AffineIsometryEquiv.pointReflection ℝ c).toIsometryEquiv.surjective

end

/-!
## Postulates 1–5

Text: Heiberg (ed.), *Euclidis Elementa* I (Teubner, 1883), Book I, Postulates 1–5; none of the five is damaged
and no editor's restoration or emendation is involved. Heath's English (1908) was used only as a translation aid.
Euclid's single opening verb Ἠιτήσθω ("let it be postulated") governs all five.

The postulates are claims stated without proof. Each is formalized as a claim about the Euclidean plane `Pt`
and proved there; that they hold in the Euclidean plane is a different question from whether Postulate 5
follows from Postulates 1–4 (it does not: Beltrami 1868), which Euclid does not ask and which is not an entry
here.
-/

section

open EuclideanGeometry Real

/-! ### Statements -/

/-- **euclid-i-post-1** (Elements I, Postulate 1). Heiberg: Ἠιτήσθω ἀπὸ παντὸς σημείου ἐπὶ πᾶν σημεῖον εὐθεῖαν
γραμμὴν ἀγαγεῖν, "let it be postulated to draw a straight line from any point to any point".

From any point `A` to any other point `B` a straight line can be drawn: there is a line of the construction
(given by two points `P ≠ Q` obtainable from `A` and `B`) on which both `A` and `B` lie, so the straight line
`AB` lies on it. Uniqueness of that line is not claimed (Euclid does not say it here). The points are taken
distinct, as the postulate's "to any (other) point" intends. Text undamaged; no restoration. -/
def Post1 : Prop :=
  ∀ A B : Pt, A ≠ B →
    ∃ P Q : Pt, Constructible {A, B} P ∧ Constructible {A, B} Q ∧ P ≠ Q ∧
      A ∈ line[ℝ, P, Q] ∧ B ∈ line[ℝ, P, Q]

/-- **euclid-i-post-2** (Elements I, Postulate 2). Heiberg: καὶ πεπερασμένην εὐθεῖαν κατὰ τὸ συνεχὲς ἐπʼ εὐθείας
ἐκβαλεῖν, "and to produce a finite straight line continuously in a straight line".

A finite straight line `AB` (`A ≠ B`) can be produced beyond its end `B` in the same straight line: there is a
point `C`, obtainable from `A` and `B`, with `B` strictly between `A` and `C` (so `C` lies on the straight line `AB`
produced beyond `B`). The other end is the case with `A` and `B` swapped. The postulate names no length, and neither
does this statement: where Euclid needs the produced part to have a given length he gets it in a separate step
(I.5 ἀφῃρήσθω, citing I.3; I.16 κείσθω τῇ ΒΕ ἴση ἡ ΕΖ; I.20 κείσθω τῇ ΓΑ ἴση ἡ ΑΔ). Producing "as far as is
needed" follows by producing again from the new end. Text undamaged; no restoration. -/
def Post2 : Prop :=
  ∀ A B : Pt, A ≠ B →
    ∃ C : Pt, Constructible {A, B} C ∧ Sbtw ℝ A B C

/-- **euclid-i-post-3** (Elements I, Postulate 3). Heiberg: καὶ παντὶ κέντρῳ καὶ διαστήματι κύκλον γράφεσθαι, "and
to describe a circle with any centre and distance".

For any centre `O` and any distance `OP` (`O ≠ P`, so the circle is proper), the circle with centre `O` and
distance `OP`, the set of points at distance `OP` from `O` (Def. 15), is a circle of the construction: it has an
obtainable centre `c` and passes through an obtainable point `r`. The distance is set off from the centre, as
Euclid's compass is (I.1 κέντρῳ μὲν τῷ Α διαστήματι δὲ τῷ ΑΒ; carrying a distance elsewhere is the work of I.2);
since `P` ranges over all points, every distance is covered. Nothing more is claimed: that a straight line from the
centre meets the circle is not in the postulate (Euclid uses such meetings tacitly, e.g. in I.2). Text undamaged;
no restoration. -/
def Post3 : Prop :=
  ∀ O P : Pt, O ≠ P →
    ∃ c r : Pt, Constructible {O, P} c ∧ Constructible {O, P} r ∧
      Metric.sphere c (dist r c) = Metric.sphere O (dist P O)

/-- **euclid-i-post-4** (Elements I, Postulate 4). Heiberg: καὶ πάσας τὰς ὀρθὰς γωνίας ἴσας ἀλλήλαις εἶναι, "and
that all right angles are equal to one another".

A right angle is taken as Euclid defines it (Def. 10), not as an angle of measure `π / 2`: a straight line `BA`
set up on a straight line `XY` (with `B` strictly between `X` and `Y`, and `A` off the line `XY`) making the
adjacent angles `XBA`, `ABY` equal to one another; each of them is right. The claim: any two right angles so
made are equal. Text undamaged; no restoration. -/
def Post4 : Prop :=
  ∀ X B Y A X' B' Y' A' : Pt,
    Sbtw ℝ X B Y → A ∉ line[ℝ, X, Y] → ∠ X B A = ∠ A B Y →
    Sbtw ℝ X' B' Y' → A' ∉ line[ℝ, X', Y'] → ∠ X' B' A' = ∠ A' B' Y' →
    ∠ X B A = ∠ X' B' A'

/-- **euclid-i-post-5** (Elements I, Postulate 5). Heiberg: καὶ ἐὰν εἰς δύο εὐθείας εὐθεῖα ἐμπίπτουσα τὰς ἐντὸς
καὶ ἐπὶ τὰ αὐτὰ μέρη γωνίας δύο ὀρθῶν ἐλάσσονας ποιῇ, ἐκβαλλομένας τὰς δύο εὐθείας ἐπʼ ἄπειρον συμπίπτειν, ἐφʼ ἃ
μέρη εἰσὶν αἱ τῶν δύο ὀρθῶν ἐλάσσονες, "and that, if a straight line falling on two straight lines makes the
interior angles on the same side less than two right angles, the two straight lines, produced indefinitely,
meet on that side on which are the angles less than the two right angles".

The straight line `PQ` (`P ≠ Q`) falls on the straight lines `PA` and `QB`, with `A` and `B` on the same side of
`PQ`; the interior angles on that side are `∠ A P Q` and `∠ P Q B`, and "two right angles" is `π`. If their sum
is less than `π`, the lines `PA` and `QB` (produced indefinitely: the whole lines) meet at a point `M` on the
same side of `PQ` as `A` (and so as `B`). Text undamaged; no restoration. -/
def Post5 : Prop :=
  ∀ P Q A B : Pt, P ≠ Q → (line[ℝ, P, Q]).SSameSide A B → ∠ A P Q + ∠ P Q B < π →
    ∃ M : Pt, M ∈ line[ℝ, P, A] ∧ M ∈ line[ℝ, Q, B] ∧ (line[ℝ, P, Q]).SSameSide M A

/-! ### Helper lemmas -/

private lemma inner_coord (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  ring

private lemma normsq_coord (u : Pt) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]; ring

private lemma dist_coord (x y : Pt) : dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The point `C = B + k (B - A)` lies on the line `AB`. -/
private lemma extend_mem_line (A B : Pt) (k : ℝ) : B + k • (B - A) ∈ line[ℝ, A, B] := by
  have e : B + k • (B - A) = AffineMap.lineMap A B (1 + k) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
  rw [e]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private lemma dist_extend (A B : Pt) {k : ℝ} (hk : 0 ≤ k) :
    dist (B + k • (B - A)) B = k * dist A B := by
  rw [dist_comm, dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, ← dist_eq_norm,
    dist_comm]

private lemma dist_extend_far (A B : Pt) {k : ℝ} (hk : 0 ≤ k) :
    dist (B + k • (B - A)) A = (1 + k) * dist A B := by
  have e : B + k • (B - A) - A = (1 + k) • (B - A) := by module
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), ← dist_eq_norm,
    dist_comm]

/-- `B` lies strictly between `A` and `B + k (B - A)` when `k > 0`. -/
private lemma sbtw_extend {A B : Pt} (h : A ≠ B) {k : ℝ} (hk : 0 < k) :
    Sbtw ℝ A B (B + k • (B - A)) := by
  have h1 : (1 + k) ≠ 0 := by linarith
  refine ⟨⟨(1 + k)⁻¹, ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩, h.symm, ?_⟩
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    have e : B + k • (B - A) - A = (1 + k) • (B - A) := by module
    rw [e, smul_smul, inv_mul_cancel₀ h1, one_smul, sub_add_cancel]
  · intro hc
    have h2 : k • (B - A) = 0 := by
      calc k • (B - A) = (B + k • (B - A)) - B := by abel
        _ = 0 := by rw [← hc, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hk.ne'
    · exact h (sub_eq_zero.1 h3).symm

/-- The apex of an equilateral triangle on `BD`. -/
private lemma exists_apex_post (B D : Pt) : ∃ F : Pt, dist F B = dist D B ∧ dist F D = dist B D := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set F : Pt := !₂[B 0 + (D 0 - B 0) / 2 - √3 / 2 * (D 1 - B 1),
    B 1 + (D 1 - B 1) / 2 + √3 / 2 * (D 0 - B 0)] with hF
  have hF0 : F 0 = B 0 + (D 0 - B 0) / 2 - √3 / 2 * (D 1 - B 1) := by simp [hF]
  have hF1 : F 1 = B 1 + (D 1 - B 1) / 2 + √3 / 2 * (D 0 - B 0) := by simp [hF]
  refine ⟨F, ?_, ?_⟩
  · rw [dist_coord, dist_coord, hF0, hF1]
    congr 1
    linear_combination (1 / 4) * ((D 0 - B 0) ^ 2 + (D 1 - B 1) ^ 2) * h3
  · rw [dist_coord, dist_coord, hF0, hF1]
    congr 1
    linear_combination (1 / 4) * ((D 0 - B 0) ^ 2 + (D 1 - B 1) ^ 2) * h3

/-- Euclid I.2 with straightedge and collapsing compass: a point `R` at distance `DE` from `B`. -/
private lemma transfer {S : Set Pt} {B D E : Pt} (hB : Constructible S B) (hD : Constructible S D)
    (hE : Constructible S E) : ∃ R : Pt, Constructible S R ∧ dist R B = dist D E := by
  by_cases hBD : B = D
  · subst hBD; exact ⟨E, hE, dist_comm E B⟩
  obtain ⟨F, hFB, hFD⟩ := exists_apex_post B D
  have hF : Constructible S F := .circleCircle hB hD hD hB hBD hFB hFD
  have hs : 0 < dist B D := dist_pos.2 hBD
  have hFD' : F ≠ D := by
    intro h; rw [h, dist_self] at hFD; linarith
  have hFB' : F ≠ B := by
    intro h; rw [h, dist_self] at hFB; rw [dist_comm] at hs; linarith
  have ht0 : 0 ≤ dist D E / dist B D := div_nonneg dist_nonneg hs.le
  have hFB2 : dist F B = dist B D := by rw [hFB, dist_comm]
  -- `G`: `FD` produced beyond `D` by `DE`.
  have hG : Constructible S (D + (dist D E / dist B D) • (D - F)) :=
    .lineCircle hF hD hD hE hFD' (extend_mem_line F D _)
      (by rw [dist_extend F D ht0, hFD, div_mul_cancel₀ _ hs.ne', dist_comm])
  -- `H`: `FB` produced beyond `B` so that `FH = FG`; then `BH = DG = DE`.
  have hH : Constructible S (B + (dist D E / dist B D) • (B - F)) :=
    .lineCircle hF hB hF hG hFB' (extend_mem_line F B _)
      (by rw [dist_extend_far F B ht0, dist_extend_far F D ht0, hFB2, hFD])
  exact ⟨_, hH, by rw [dist_extend F B ht0, hFB2, div_mul_cancel₀ _ hs.ne']⟩

/-- If `PQ` does not contain `A`, the cross product of `Q - P` and `A - P` is not zero. -/
private lemma cross_ne_zero {P Q A : Pt} (hPQ : P ≠ Q) (hA : A ∉ line[ℝ, P, Q]) :
    (Q 0 - P 0) * (A 1 - P 1) - (Q 1 - P 1) * (A 0 - P 0) ≠ 0 := by
  intro hc
  apply hA
  have hW : (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 ≠ 0 := by
    intro h0
    apply hPQ
    have h1 : Q 0 - P 0 = 0 := by nlinarith [sq_nonneg (Q 0 - P 0), sq_nonneg (Q 1 - P 1)]
    have h2 : Q 1 - P 1 = 0 := by nlinarith [sq_nonneg (Q 0 - P 0), sq_nonneg (Q 1 - P 1)]
    ext i; fin_cases i <;> simp <;> linarith
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨((A 0 - P 0) * (Q 0 - P 0) + (A 1 - P 1) * (Q 1 - P 1)) /
    ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2), ?_⟩
  ext i; fin_cases i
  · simp [AffineMap.lineMap_apply]
    field_simp
    linear_combination (Q 1 - P 1) * hc
  · simp [AffineMap.lineMap_apply]
    field_simp
    linear_combination -(Q 0 - P 0) * hc

/-- Two directions `u`, `v` strictly on the same side of a line (components `Pu, Pv` along it, `Qu, Qv > 0`
across it, lengths `a, b`): if `u` makes the smaller angle with the line, turning from `u` to `v` is positive. -/
private lemma key_sign {Pu Qu Pv Qv a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hQu : 0 < Qu) (hQv : 0 < Qv)
    (hu : Pu ^ 2 + Qu ^ 2 = a ^ 2) (hv : Pv ^ 2 + Qv ^ 2 = b ^ 2) (h : Pv * a < Pu * b) :
    Qu * Pv < Pu * Qv := by
  have hsq : (Qv * a) ^ 2 - (Qu * b) ^ 2 = (Pu * b) ^ 2 - (Pv * a) ^ 2 := by
    linear_combination a ^ 2 * hv - b ^ 2 * hu
  rcases le_or_gt 0 Pv with hPv | hPv
  · have h1 : 0 ≤ Pv * a := mul_nonneg hPv ha.le
    have h2 : (Pv * a) ^ 2 < (Pu * b) ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 h) (show 0 < Pu * b + Pv * a by linarith)]
    have h3 : Qu * b < Qv * a := by nlinarith [mul_pos hQu hb, mul_pos hQv ha]
    nlinarith [mul_pos ha hb, mul_pos (sub_pos.2 h) (mul_pos hQv ha),
      mul_nonneg h1 (sub_nonneg.2 h3.le)]
  · rcases le_or_gt Pu 0 with hPu | hPu
    · have h1 : 0 ≤ -(Pu * b) := by nlinarith
      have h2 : (Pu * b) ^ 2 < (Pv * a) ^ 2 := by
        nlinarith [mul_pos (sub_pos.2 h) (show 0 < -(Pu * b) - Pv * a by linarith)]
      have h3 : Qv * a < Qu * b := by nlinarith [mul_pos hQu hb, mul_pos hQv ha]
      nlinarith [mul_pos ha hb, mul_pos (sub_pos.2 h) (mul_pos hQu hb),
        mul_nonneg h1 (sub_nonneg.2 h3.le)]
    · nlinarith [mul_pos hPu hQv, mul_pos hQu (neg_pos.2 hPv)]

/-- The algebra of Postulate 5: with `u = A - P`, `v = B - Q`, `w = Q - P`, the cross product of `w` and `v`
has the same sign as the cross product of `u` and `v`. -/
private lemma post5_alg {u0 u1 v0 v1 w0 w1 a b W : ℝ} (ha : 0 < a) (hb : 0 < b) (hW : 0 < W)
    (ha2 : a ^ 2 = u0 ^ 2 + u1 ^ 2) (hb2 : b ^ 2 = v0 ^ 2 + v1 ^ 2) (hW2 : W ^ 2 = w0 ^ 2 + w1 ^ 2)
    (hside : 0 < (w0 * u1 - w1 * u0) * (w0 * v1 - w1 * v0))
    (hang : (w0 * v0 + w1 * v1) * a < (w0 * u0 + w1 * u1) * b) :
    0 < (w0 * v1 - w1 * v0) * (u0 * v1 - u1 * v0) := by
  have hu : (w0 * u0 + w1 * u1) ^ 2 + (w0 * u1 - w1 * u0) ^ 2 = (W * a) ^ 2 := by
    rw [mul_pow, ha2, hW2]; ring
  have hv : (w0 * v0 + w1 * v1) ^ 2 + (w0 * v1 - w1 * v0) ^ 2 = (W * b) ^ 2 := by
    rw [mul_pow, hb2, hW2]; ring
  have hang' : (w0 * v0 + w1 * v1) * (W * a) < (w0 * u0 + w1 * u1) * (W * b) := by
    nlinarith [mul_lt_mul_of_pos_left hang hW]
  have hD : (w0 * u0 + w1 * u1) * (w0 * v1 - w1 * v0) - (w0 * u1 - w1 * u0) * (w0 * v0 + w1 * v1)
      = W ^ 2 * (u0 * v1 - u1 * v0) := by rw [hW2]; ring
  have hW2pos : 0 < W ^ 2 := by positivity
  have hQu0 : w0 * u1 - w1 * u0 ≠ 0 := by
    rintro h; rw [h, zero_mul] at hside; exact lt_irrefl _ hside
  rcases lt_or_gt_of_ne hQu0 with hQu | hQu
  · have hQv : w0 * v1 - w1 * v0 < 0 := by nlinarith
    have hk := key_sign (mul_pos hW ha) (mul_pos hW hb) (neg_pos.2 hQu) (neg_pos.2 hQv)
      (by rw [neg_sq]; exact hu) (by rw [neg_sq]; exact hv) hang'
    have hc : u0 * v1 - u1 * v0 < 0 := by
      by_contra hcn
      nlinarith [mul_nonneg hW2pos.le (not_lt.1 hcn)]
    exact mul_pos_of_neg_of_neg hQv hc
  · have hQv : 0 < w0 * v1 - w1 * v0 := by nlinarith
    have hk := key_sign (mul_pos hW ha) (mul_pos hW hb) hQu hQv hu hv hang'
    have hc : 0 < u0 * v1 - u1 * v0 := by
      by_contra hcn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hW2pos.le (not_lt.1 hcn)]
    exact mul_pos hQv hc

private lemma cos_step {I1 I2 a b W : ℝ} (ha : 0 < a) (hb : 0 < b) (hW : 0 < W)
    (h : -(I1 / (a * W)) < I2 / (W * b)) : 0 < I1 * b + I2 * a := by
  have e : 0 < (I1 / (a * W) + I2 / (W * b)) * (a * W * b) :=
    mul_pos (by linarith) (mul_pos (mul_pos ha hW) hb)
  have e2 : (I1 / (a * W) + I2 / (W * b)) * (a * W * b) = I1 * b + I2 * a := by
    field_simp
  linarith

/-! ### Resolutions -/

/-- Postulate 1 holds in the Euclidean plane: the line through `A` and `B` itself. -/
theorem Post1_true : Post1 := fun A B hAB =>
  ⟨A, B, .base (by simp), .base (by simp), hAB, left_mem_affineSpan_pair ℝ A B,
    right_mem_affineSpan_pair ℝ A B⟩

/-- Postulate 2 holds in the Euclidean plane: `C = 2B − A`, where the line `AB` meets the circle with centre `B`
through `A`. -/
theorem Post2_true : Post2 := fun A B hAB =>
  ⟨B + (1 : ℝ) • (B - A),
    .lineCircle (a := A) (b := B) (c := B) (r := A) (.base (by simp)) (.base (by simp))
      (.base (by simp)) (.base (by simp)) hAB (extend_mem_line A B 1) (by rw [dist_extend A B zero_le_one, one_mul]),
    sbtw_extend hAB one_pos⟩

/-- Not Postulate 2, but what Euclid gets from it with I.2–I.3: a finite straight line `AB` can be produced beyond
`B` by any given length `DE`. Transfer `DE` to `B` (I.2, the private `transfer` above), then cut the line `AB`
produced with the circle of centre `B` and that radius (I.3). Kept for the propositions that need it. -/
theorem produce_by_length (A B D E : Pt) (hAB : A ≠ B) (hDE : D ≠ E) :
    ∃ C : Pt, Constructible {A, B, D, E} C ∧ Sbtw ℝ A B C ∧ dist B C = dist D E := by
  have hA : Constructible {A, B, D, E} A := .base (by simp)
  have hB : Constructible {A, B, D, E} B := .base (by simp)
  have hD : Constructible {A, B, D, E} D := .base (by simp)
  have hE : Constructible {A, B, D, E} E := .base (by simp)
  obtain ⟨R, hR, hRB⟩ := transfer hB hD hE
  have hAB' : 0 < dist A B := dist_pos.2 hAB
  have hk : 0 < dist D E / dist A B := div_pos (dist_pos.2 hDE) hAB'
  refine ⟨B + (dist D E / dist A B) • (B - A),
    .lineCircle hA hB hB hR hAB (extend_mem_line A B _) ?_, sbtw_extend hAB hk, ?_⟩
  · rw [dist_extend A B hk.le, hRB, div_mul_cancel₀ _ hAB'.ne']
  · rw [dist_comm, dist_extend A B hk.le, div_mul_cancel₀ _ hAB'.ne']

/-- Postulate 3 holds in the Euclidean plane: the circle with the given centre `O` through the given point `P` is
itself the circle with centre `O` and distance `OP`. -/
theorem Post3_true : Post3 := fun O P _ => ⟨O, P, .base (by simp), .base (by simp), rfl⟩

/-- Not Postulate 3, but a fact Euclid uses tacitly (I.2): the circle with centre `O` through `P` meets every ray
from `O`, at a point obtainable from `O`, `P` and a point `Q` of the ray (one line–circle step). -/
theorem circle_meets_ray (O P Q : Pt) (hQ : Q ≠ O) :
    ∃ X : Pt, Constructible {O, P, Q} X ∧ X ∈ Metric.sphere O (dist P O) ∧
      SameRay ℝ (Q -ᵥ O) (X -ᵥ O) := by
  have hQO : 0 < dist Q O := dist_pos.2 hQ
  have hk : 0 ≤ dist P O / dist Q O := div_nonneg dist_nonneg hQO.le
  have hX : dist (AffineMap.lineMap O Q (dist P O / dist Q O)) O = dist P O := by
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hk, dist_comm O Q,
      div_mul_cancel₀ _ hQO.ne']
  refine ⟨AffineMap.lineMap O Q (dist P O / dist Q O),
    .lineCircle (a := O) (b := Q) (c := O) (r := P) (.base (by simp)) (.base (by simp))
      (.base (by simp)) (.base (by simp)) hQ.symm (AffineMap.lineMap_mem_affineSpan_pair _ _ _) hX,
    hX, ?_⟩
  rw [AffineMap.lineMap_vsub_left]
  exact SameRay.sameRay_nonneg_smul_right _ hk

/-- Postulate 4 holds in the Euclidean plane: each right angle in the sense of Def. 10 measures `π / 2`. -/
theorem Post4_true : Post4 := by
  intro X B Y A X' B' Y' A' h1 _ h2 h1' _ h2'
  have e1 := angle_add_angle_eq_pi_of_angle_eq_pi A h1.angle₁₂₃_eq_pi
  have e1' := angle_add_angle_eq_pi_of_angle_eq_pi A' h1'.angle₁₂₃_eq_pi
  rw [angle_comm A B X] at e1
  rw [angle_comm A' B' X'] at e1'
  linarith

/-- Postulate 5 holds in the Euclidean plane. -/
theorem Post5_true : Post5 := by
  intro P Q A B hPQ hside hang
  have hP : P ∈ line[ℝ, P, Q] := left_mem_affineSpan_pair ℝ P Q
  have hQ : Q ∈ line[ℝ, P, Q] := right_mem_affineSpan_pair ℝ P Q
  obtain ⟨hA, hB, p₂, hp₂, hray⟩ := (AffineSubspace.sSameSide_iff_exists_left hP).1 hside
  have hAP : A ≠ P := fun h => hA (h ▸ hP)
  have hBQ : B ≠ Q := fun h => hB (h ▸ hQ)
  -- `A` and `B` on the same side of `PQ`: the two cross products with `Q - P` have the same sign.
  have hsame : 0 < ((Q 0 - P 0) * (A 1 - P 1) - (Q 1 - P 1) * (A 0 - P 0)) *
      ((Q 0 - P 0) * (B 1 - Q 1) - (Q 1 - P 1) * (B 0 - Q 0)) := by
    have hCB := cross_ne_zero hPQ hB
    have hCB' : (Q 0 - P 0) * (B 1 - Q 1) - (Q 1 - P 1) * (B 0 - Q 0) ≠ 0 := by
      intro h; apply hCB; linear_combination h
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hp₂
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := hray.exists_pos (vsub_ne_zero.2 hAP)
      (vsub_ne_zero.2 (fun h => hB (h ▸ hp₂)))
    have e0 := congrArg (· 0) hr
    have e1 := congrArg (· 1) hr
    simp [AffineMap.lineMap_apply] at e0 e1
    have key : r₁ * ((Q 0 - P 0) * (A 1 - P 1) - (Q 1 - P 1) * (A 0 - P 0)) =
        r₂ * ((Q 0 - P 0) * (B 1 - Q 1) - (Q 1 - P 1) * (B 0 - Q 0)) := by
      linear_combination (Q 0 - P 0) * e1 - (Q 1 - P 1) * e0
    have hsq : 0 < ((Q 0 - P 0) * (B 1 - Q 1) - (Q 1 - P 1) * (B 0 - Q 0)) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hCB'))
    have h3 : r₁ * (((Q 0 - P 0) * (A 1 - P 1) - (Q 1 - P 1) * (A 0 - P 0)) *
        ((Q 0 - P 0) * (B 1 - Q 1) - (Q 1 - P 1) * (B 0 - Q 0))) =
        r₂ * ((Q 0 - P 0) * (B 1 - Q 1) - (Q 1 - P 1) * (B 0 - Q 0)) ^ 2 := by
      linear_combination ((Q 0 - P 0) * (B 1 - Q 1) - (Q 1 - P 1) * (B 0 - Q 0)) * key
    have h4 := mul_pos hr₂ hsq
    rw [← h3] at h4
    exact pos_of_mul_pos_right h4 hr₁.le
  -- The angle condition, in coordinates.
  have hα := EuclideanGeometry.angle_nonneg A P Q
  have hβ := EuclideanGeometry.angle_nonneg P Q B
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hβ (by linarith)
    (show ∠ P Q B < π - ∠ A P Q by linarith)
  rw [Real.cos_pi_sub] at hcos
  simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub] at hcos
  rw [norm_sub_rev P Q] at hcos
  have ha : 0 < ‖A - P‖ := norm_pos_iff.2 (sub_ne_zero.2 hAP)
  have hb : 0 < ‖B - Q‖ := norm_pos_iff.2 (sub_ne_zero.2 hBQ)
  have hW : 0 < ‖Q - P‖ := norm_pos_iff.2 (sub_ne_zero.2 hPQ.symm)
  have hI1 : inner ℝ (A - P) (Q - P) = (Q 0 - P 0) * (A 0 - P 0) + (Q 1 - P 1) * (A 1 - P 1) := by
    rw [inner_coord]; simp; ring
  have hI2 : inner ℝ (P - Q) (B - Q) = -((Q 0 - P 0) * (B 0 - Q 0) + (Q 1 - P 1) * (B 1 - Q 1)) := by
    rw [inner_coord]; simp; ring
  have hang2 := cos_step ha hb hW hcos
  rw [hI1, hI2] at hang2
  have hang' : ((Q 0 - P 0) * (B 0 - Q 0) + (Q 1 - P 1) * (B 1 - Q 1)) * ‖A - P‖ <
      ((Q 0 - P 0) * (A 0 - P 0) + (Q 1 - P 1) * (A 1 - P 1)) * ‖B - Q‖ := by
    linarith
  have ha2 : ‖A - P‖ ^ 2 = (A 0 - P 0) ^ 2 + (A 1 - P 1) ^ 2 := by rw [normsq_coord]; simp
  have hb2 : ‖B - Q‖ ^ 2 = (B 0 - Q 0) ^ 2 + (B 1 - Q 1) ^ 2 := by rw [normsq_coord]; simp
  have hW2 : ‖Q - P‖ ^ 2 = (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 := by rw [normsq_coord]; simp
  have halg := post5_alg ha hb hW ha2 hb2 hW2 hsame hang'
  -- The meeting point `M = P + s (A - P)`, `s = Qv / c > 0`.
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = (A 0 - P 0) * (B 1 - Q 1) - (A 1 - P 1) * (B 0 - Q 0) := ⟨_, rfl⟩
  obtain ⟨Qv, hQv_def⟩ : ∃ x : ℝ, x = (Q 0 - P 0) * (B 1 - Q 1) - (Q 1 - P 1) * (B 0 - Q 0) :=
    ⟨_, rfl⟩
  obtain ⟨Qu, hQu_def⟩ : ∃ x : ℝ, x = (Q 0 - P 0) * (A 1 - P 1) - (Q 1 - P 1) * (A 0 - P 0) :=
    ⟨_, rfl⟩
  rw [← hc_def, ← hQv_def] at halg
  have hc0 : c ≠ 0 := by rintro rfl; simp at halg
  have hs : 0 < Qv / c := by
    rcases lt_or_gt_of_ne hc0 with h | h
    · exact div_pos_of_neg_of_neg (by nlinarith) h
    · exact div_pos (by nlinarith) h
  refine ⟨AffineMap.lineMap P A (Qv / c), AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_, ?_⟩
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨Qu / c, ?_⟩
    ext i; fin_cases i
    · simp [AffineMap.lineMap_apply]
      field_simp
      subst hc_def hQv_def hQu_def
      ring
    · simp [AffineMap.lineMap_apply]
      field_simp
      subst hc_def hQv_def hQu_def
      ring
  · rw [AffineMap.lineMap_apply]
    exact AffineSubspace.sSameSide_smul_vsub_vadd_left hA hP hP hs

end

/-!
## Common Notions 1–9

Heiberg's text (Teubner 1883) has nine common notions (κοιναὶ ἔννοιαι). Heiberg prints all nine but encloses 4, 5
and 6 in one pair of square brackets and 9 in another, as later additions, and brackets the verb ἐστιν in 8. Heath
(1908) translates only 1, 2, 3, 7, 8 (his 1–5). Each is formalized here as Heiberg prints it; the brackets are noted
in the docstrings. No passage is damaged and no editor restored any letters.

**Magnitudes.** The common notions speak of magnitudes of any one kind ("things", "equals", "wholes", "parts").
Book I uses these, and each common notion has one clause for each:
- a straight line `AB` (`A ≠ B`; Def. 3, its ends are two points), of magnitude `dist A B`;
- several straight lines taken together (I.20: "two sides taken together in any manner"; I.21), a nonempty list
  `L` of straight lines (`SumOfLines L`), of magnitude `sumLength L`, the sum of their lengths;
- a rectilineal angle `ABC` (`A, B, C` affinely independent: Def. 8 excludes lines lying in a straight line), of
  magnitude `∠ A B C`;
- several angles taken together (I.13: "the angles CBE, EBD are equal to the three angles CBA, ABE, EBD"; "two
  right angles"), a nonempty list `L` of rectilineal angles (`SumOfAngles L`), of magnitude `sumAngle L`, the sum
  of their measures; such a sum can reach or exceed two right angles, which no single angle does;
- a rectilineal figure (`RectilinealFigure X`: a nonempty finite union of closed triangles with affinely
  independent vertices; Def. 19), of magnitude `area X`. Book I compares the areas only of rectilineal figures
  (triangles, parallelograms, squares). A circle (Def. 15) is a figure too, but Book I never compares its area,
  so circles are left out. A figure need not be connected: in I.47 the two squares on the sides, taken together,
  are one figure.

Where a notion speaks of adding, subtracting, a whole and its part, the clause uses the operation Euclid performs:
- straight lines: `AC` is `AB` and `BC` put together when `B` lies strictly between `A` and `C` (`Sbtw ℝ A B C`);
  a part of the straight line `AC` is a straight line `PQ` lying on it and other than it;
- angles: the angle `ABC` is made of the angles `ABX` and `XBC` when the straight line `BX` falls inside it, which
  is said by `X` lying strictly between `A` and `C`; a part of the angle `ABD` is an angle `PBQ` whose arms pass
  through two points `P ≠ Q` of the segment `AD` (every straight line from `B` inside the angle meets `AD`), other
  than the angle `ABD` itself;
- several lines or angles taken together: putting together is joining the lists (`L ++ M`); taking away is the
  converse; a part of `L ++ M` is `L` (`M` nonempty);
- figures: two figures `S`, `T` are put together by union when they do not overlap (`area (S ∩ T) = 0`: they meet
  at most along their boundaries); taking away the figure `S` from the whole `S ∪ R` leaves the figure `R`; a part
  of a figure `X` is a figure `Y ⊆ X` other than `X`.

"Double" and "half" (CN 5, 6) are the magnitude relations `x = 2 * y` and `2 * x = y`. "Coincide" (CN 7) is
superposition: a motion of the plane (an isometry `Pt ≃ᵢ Pt`, reflections allowed) carries one onto the other.
-/

section

open EuclideanGeometry MeasureTheory

/-! ### Magnitudes -/

/-- Straight lines taken together: a nonempty list of straight lines, the line `s` joining `s.1` to `s.2 ≠ s.1`.
A single straight line is the list of one. -/
def SumOfLines (L : List (Pt × Pt)) : Prop := L ≠ [] ∧ ∀ s ∈ L, s.1 ≠ s.2

/-- The magnitude of straight lines taken together: the sum of their lengths. -/
noncomputable def sumLength (L : List (Pt × Pt)) : ℝ := (L.map fun s => dist s.1 s.2).sum

/-- Angles taken together: a nonempty list of rectilineal angles, the angle `t` having vertex `t.2.1` and arms
through `t.1` and `t.2.2`, which are affinely independent (Def. 8). A single angle is the list of one. -/
def SumOfAngles (L : List (Pt × Pt × Pt)) : Prop :=
  L ≠ [] ∧ ∀ t ∈ L, AffineIndependent ℝ ![t.1, t.2.1, t.2.2]

/-- The magnitude of angles taken together: the sum of their measures (radians). -/
noncomputable def sumAngle (L : List (Pt × Pt × Pt)) : ℝ := (L.map fun t => ∠ t.1 t.2.1 t.2.2).sum

/-- A rectilineal figure (Defs. 14, 19): a nonempty finite union of closed triangles, each with affinely
independent vertices. -/
def RectilinealFigure (X : Set Pt) : Prop :=
  ∃ L : List (Pt × Pt × Pt), L ≠ [] ∧ (∀ t ∈ L, AffineIndependent ℝ ![t.1, t.2.1, t.2.2]) ∧
    X = ⋃ t ∈ L, convexHull ℝ {t.1, t.2.1, t.2.2}

/-! ### Statements -/

/-- `euclid-i-cn-1`, *Elements* I, Common Notion 1 (unbracketed in Heiberg):
τὰ τῷ αὐτῷ ἴσα καὶ ἀλλήλοις ἐστὶν ἴσα. "Things which are equal to the same thing are also equal to one another."

One clause for each magnitude of Book I: straight lines, straight lines taken together, angles, angles taken
together (as in I.13), rectilineal figures (areas). -/
def CommonNotion1 : Prop :=
  (∀ A B C D E F : Pt, A ≠ B → C ≠ D → E ≠ F →
    dist A B = dist E F → dist C D = dist E F → dist A B = dist C D) ∧
  (∀ L M N : List (Pt × Pt), SumOfLines L → SumOfLines M → SumOfLines N →
    sumLength L = sumLength N → sumLength M = sumLength N → sumLength L = sumLength M) ∧
  (∀ A B C D E F G H K : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    AffineIndependent ℝ ![G, H, K] → ∠ A B C = ∠ G H K → ∠ D E F = ∠ G H K → ∠ A B C = ∠ D E F) ∧
  (∀ L M N : List (Pt × Pt × Pt), SumOfAngles L → SumOfAngles M → SumOfAngles N →
    sumAngle L = sumAngle N → sumAngle M = sumAngle N → sumAngle L = sumAngle M) ∧
  (∀ S T U : Set Pt, RectilinealFigure S → RectilinealFigure T → RectilinealFigure U →
    area S = area U → area T = area U → area S = area T)

/-- `euclid-i-cn-2`, *Elements* I, Common Notion 2 (unbracketed in Heiberg):
καὶ ἐὰν ἴσοις ἴσα προστεθῇ, τὰ ὅλα ἐστὶν ἴσα. "If equals be added to equals, the wholes are equal."

- straight lines: `AB = DE` and `BC = EF` are added to give the wholes `AC`, `DF`;
- straight lines taken together: `L₁ = M₁` and `L₂ = M₂` give the wholes `L₁ ++ L₂`, `M₁ ++ M₂` (as in I.20,
  where `DB`, made of `BA` and `AD = AC`, is equal to `BA, AC` taken together);
- angles: `∠ABX = ∠DEY` and `∠XBC = ∠YEF` are added (the line `BX` inside the angle `ABC`, `EY` inside `DEF`) to
  give the wholes `∠ABC`, `∠DEF`;
- angles taken together: as for straight lines; this covers the additions of I.13 (the angle `EBD` added to `CBE`
  and to `CBA, ABE`), I.29 and I.45 (angles at different vertices), whose wholes are not single angles;
- figures: `S₁, S₂` of equal area and `T₁, T₂` of equal area, each pair not overlapping, give the wholes
  `S₁ ∪ T₁`, `S₂ ∪ T₂`. -/
def CommonNotion2 : Prop :=
  (∀ A B C D E F : Pt, Sbtw ℝ A B C → Sbtw ℝ D E F →
    dist A B = dist D E → dist B C = dist E F → dist A C = dist D F) ∧
  (∀ L₁ L₂ M₁ M₂ : List (Pt × Pt), SumOfLines L₁ → SumOfLines L₂ → SumOfLines M₁ → SumOfLines M₂ →
    sumLength L₁ = sumLength M₁ → sumLength L₂ = sumLength M₂ → sumLength (L₁ ++ L₂) = sumLength (M₁ ++ M₂)) ∧
  (∀ A B C X D E F Y : Pt, AffineIndependent ℝ ![A, B, C] → Sbtw ℝ A X C →
    AffineIndependent ℝ ![D, E, F] → Sbtw ℝ D Y F →
    ∠ A B X = ∠ D E Y → ∠ X B C = ∠ Y E F → ∠ A B C = ∠ D E F) ∧
  (∀ L₁ L₂ M₁ M₂ : List (Pt × Pt × Pt), SumOfAngles L₁ → SumOfAngles L₂ → SumOfAngles M₁ → SumOfAngles M₂ →
    sumAngle L₁ = sumAngle M₁ → sumAngle L₂ = sumAngle M₂ → sumAngle (L₁ ++ L₂) = sumAngle (M₁ ++ M₂)) ∧
  (∀ S₁ T₁ S₂ T₂ : Set Pt, RectilinealFigure S₁ → RectilinealFigure T₁ → RectilinealFigure S₂ →
    RectilinealFigure T₂ → area (S₁ ∩ T₁) = 0 → area (S₂ ∩ T₂) = 0 →
    area S₁ = area S₂ → area T₁ = area T₂ → area (S₁ ∪ T₁) = area (S₂ ∪ T₂))

/-- `euclid-i-cn-3`, *Elements* I, Common Notion 3 (unbracketed in Heiberg):
καὶ ἐὰν ἀπὸ ἴσων ἴσα ἀφαιρεθῇ, τὰ καταλειπόμενά ἐστιν ἴσα.
"If equals be subtracted from equals, the remainders are equal."

- straight lines: from the equal wholes `AC = DF` the equal parts `AB = DE` are taken; the remainders `BC`, `EF`;
- straight lines taken together: from the equal wholes `L₁ ++ L₂`, `M₁ ++ M₂` the equal `L₁ = M₁` are taken; the
  remainders `L₂`, `M₂`;
- angles: from the equal wholes `∠ABC = ∠DEF` the equal parts `∠ABX = ∠DEY` are taken; the remainders `∠XBC`,
  `∠YEF`;
- angles taken together: as for straight lines; this covers I.14 and I.15, where the angle taken away is part of
  two sums each equal to two right angles;
- figures: from the equal wholes `S₁ ∪ R₁`, `S₂ ∪ R₂` (each made of two figures that do not overlap) the equal
  parts `S₁`, `S₂` are taken; the remainders `R₁`, `R₂` (as in I.35, where the triangle `DGE` is taken from the equal
  triangles `EAB`, `FDC`, leaving the equal trapezia `ABGD`, `EGCF`). -/
def CommonNotion3 : Prop :=
  (∀ A B C D E F : Pt, Sbtw ℝ A B C → Sbtw ℝ D E F →
    dist A C = dist D F → dist A B = dist D E → dist B C = dist E F) ∧
  (∀ L₁ L₂ M₁ M₂ : List (Pt × Pt), SumOfLines L₁ → SumOfLines L₂ → SumOfLines M₁ → SumOfLines M₂ →
    sumLength (L₁ ++ L₂) = sumLength (M₁ ++ M₂) → sumLength L₁ = sumLength M₁ → sumLength L₂ = sumLength M₂) ∧
  (∀ A B C X D E F Y : Pt, AffineIndependent ℝ ![A, B, C] → Sbtw ℝ A X C →
    AffineIndependent ℝ ![D, E, F] → Sbtw ℝ D Y F →
    ∠ A B C = ∠ D E F → ∠ A B X = ∠ D E Y → ∠ X B C = ∠ Y E F) ∧
  (∀ L₁ L₂ M₁ M₂ : List (Pt × Pt × Pt), SumOfAngles L₁ → SumOfAngles L₂ → SumOfAngles M₁ → SumOfAngles M₂ →
    sumAngle (L₁ ++ L₂) = sumAngle (M₁ ++ M₂) → sumAngle L₁ = sumAngle M₁ → sumAngle L₂ = sumAngle M₂) ∧
  (∀ S₁ R₁ S₂ R₂ : Set Pt, RectilinealFigure S₁ → RectilinealFigure R₁ → RectilinealFigure S₂ →
    RectilinealFigure R₂ → area (S₁ ∩ R₁) = 0 → area (S₂ ∩ R₂) = 0 →
    area (S₁ ∪ R₁) = area (S₂ ∪ R₂) → area S₁ = area S₂ → area R₁ = area R₂)

/-- `euclid-i-cn-4`, *Elements* I, Common Notion 4. Heiberg prints it inside square brackets (his bracket around
common notions 4–6) as a later addition; Heath does not translate it.
[καὶ ἐὰν ἀνίσοις ἴσα προστεθῇ, τὰ ὅλα ἐστὶν ἄνισα.] "If equals be added to unequals, the wholes are unequal."

The same verb as Common Notion 2 (προστεθῇ), so the same five ways of adding, with the first pair of parts unequal
and the conclusion "the wholes are unequal" (`≠`, as the text says; it does not say which whole is greater). -/
def CommonNotion4 : Prop :=
  (∀ A B C D E F : Pt, Sbtw ℝ A B C → Sbtw ℝ D E F →
    dist A B ≠ dist D E → dist B C = dist E F → dist A C ≠ dist D F) ∧
  (∀ L₁ L₂ M₁ M₂ : List (Pt × Pt), SumOfLines L₁ → SumOfLines L₂ → SumOfLines M₁ → SumOfLines M₂ →
    sumLength L₁ ≠ sumLength M₁ → sumLength L₂ = sumLength M₂ → sumLength (L₁ ++ L₂) ≠ sumLength (M₁ ++ M₂)) ∧
  (∀ A B C X D E F Y : Pt, AffineIndependent ℝ ![A, B, C] → Sbtw ℝ A X C →
    AffineIndependent ℝ ![D, E, F] → Sbtw ℝ D Y F →
    ∠ A B X ≠ ∠ D E Y → ∠ X B C = ∠ Y E F → ∠ A B C ≠ ∠ D E F) ∧
  (∀ L₁ L₂ M₁ M₂ : List (Pt × Pt × Pt), SumOfAngles L₁ → SumOfAngles L₂ → SumOfAngles M₁ → SumOfAngles M₂ →
    sumAngle L₁ ≠ sumAngle M₁ → sumAngle L₂ = sumAngle M₂ → sumAngle (L₁ ++ L₂) ≠ sumAngle (M₁ ++ M₂)) ∧
  (∀ S₁ T₁ S₂ T₂ : Set Pt, RectilinealFigure S₁ → RectilinealFigure T₁ → RectilinealFigure S₂ →
    RectilinealFigure T₂ → area (S₁ ∩ T₁) = 0 → area (S₂ ∩ T₂) = 0 →
    area S₁ ≠ area S₂ → area T₁ = area T₂ → area (S₁ ∪ T₁) ≠ area (S₂ ∪ T₂))

/-- `euclid-i-cn-5`, *Elements* I, Common Notion 5. Bracketed by Heiberg as a later addition (inside his bracket
around common notions 4–6); Heath does not translate it.
[καὶ τὰ τοῦ αὐτοῦ διπλάσια ἴσα ἀλλήλοις ἐστίν.] "Things which are double of the same thing are equal to one another."

"Double" is the magnitude relation `x = 2 * y`, for each magnitude of Book I. -/
def CommonNotion5 : Prop :=
  (∀ A B C D E F : Pt, A ≠ B → C ≠ D → E ≠ F →
    dist A B = 2 * dist E F → dist C D = 2 * dist E F → dist A B = dist C D) ∧
  (∀ L M N : List (Pt × Pt), SumOfLines L → SumOfLines M → SumOfLines N →
    sumLength L = 2 * sumLength N → sumLength M = 2 * sumLength N → sumLength L = sumLength M) ∧
  (∀ A B C D E F G H K : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    AffineIndependent ℝ ![G, H, K] → ∠ A B C = 2 * ∠ G H K → ∠ D E F = 2 * ∠ G H K → ∠ A B C = ∠ D E F) ∧
  (∀ L M N : List (Pt × Pt × Pt), SumOfAngles L → SumOfAngles M → SumOfAngles N →
    sumAngle L = 2 * sumAngle N → sumAngle M = 2 * sumAngle N → sumAngle L = sumAngle M) ∧
  (∀ S T U : Set Pt, RectilinealFigure S → RectilinealFigure T → RectilinealFigure U →
    area S = 2 * area U → area T = 2 * area U → area S = area T)

/-- `euclid-i-cn-6`, *Elements* I, Common Notion 6. Bracketed by Heiberg as a later addition (inside his bracket
around common notions 4–6); Heath does not translate it.
[καὶ τὰ τοῦ αὐτοῦ ἡμίση ἴσα ἀλλήλοις ἐστίν.] "Things which are halves of the same thing are equal to one another."

"Half" is the magnitude relation `2 * x = y`, for each magnitude of Book I. -/
def CommonNotion6 : Prop :=
  (∀ A B C D E F : Pt, A ≠ B → C ≠ D → E ≠ F →
    2 * dist A B = dist E F → 2 * dist C D = dist E F → dist A B = dist C D) ∧
  (∀ L M N : List (Pt × Pt), SumOfLines L → SumOfLines M → SumOfLines N →
    2 * sumLength L = sumLength N → 2 * sumLength M = sumLength N → sumLength L = sumLength M) ∧
  (∀ A B C D E F G H K : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    AffineIndependent ℝ ![G, H, K] → 2 * ∠ A B C = ∠ G H K → 2 * ∠ D E F = ∠ G H K → ∠ A B C = ∠ D E F) ∧
  (∀ L M N : List (Pt × Pt × Pt), SumOfAngles L → SumOfAngles M → SumOfAngles N →
    2 * sumAngle L = sumAngle N → 2 * sumAngle M = sumAngle N → sumAngle L = sumAngle M) ∧
  (∀ S T U : Set Pt, RectilinealFigure S → RectilinealFigure T → RectilinealFigure U →
    2 * area S = area U → 2 * area T = area U → area S = area T)

/-- `euclid-i-cn-7`, *Elements* I, Common Notion 7 (Heath's 4; unbracketed in Heiberg):
καὶ τὰ ἐφαρμόζοντα ἐπʼ ἄλληλα ἴσα ἀλλήλοις ἐστίν. "Things which coincide with one another are equal to one another."

Coinciding (ἐφαρμόζειν, superposition as in I.4 and I.8) is a motion `f` of the plane (an isometry, reflections
allowed) carrying one thing exactly onto the other:
- straight lines: `f` carries the straight line `AB` onto the straight line `CD`; then `AB = CD`;
- angles: `f` carries the vertex `B` onto `E`, the arm `BA` along the arm `ED` and the arm `BC` along the arm `EF`
  (`f A` on the ray from `E` through `D`, `f C` on the ray from `E` through `F`); then `∠ABC = ∠DEF`;
- figures: `f` carries the rectilineal figure `S` onto the rectilineal figure `T`; then they have equal area.
Only this direction is asserted, not the converse. Book I superposes single straight lines, angles and triangles
(I.4, I.8), so sums of lines or angles have no clause here. -/
def CommonNotion7 : Prop :=
  (∀ (f : Pt ≃ᵢ Pt) (A B C D : Pt), A ≠ B → C ≠ D →
    f '' segment ℝ A B = segment ℝ C D → dist A B = dist C D) ∧
  (∀ (f : Pt ≃ᵢ Pt) (A B C D E F : Pt), AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    f B = E → (∃ t : ℝ, 0 < t ∧ f A -ᵥ E = t • (D -ᵥ E)) → (∃ t : ℝ, 0 < t ∧ f C -ᵥ E = t • (F -ᵥ E)) →
    ∠ A B C = ∠ D E F) ∧
  (∀ (f : Pt ≃ᵢ Pt) (S T : Set Pt), RectilinealFigure S → RectilinealFigure T → f '' S = T → area S = area T)

/-- `euclid-i-cn-8`, *Elements* I, Common Notion 8 (Heath's 5). Heiberg brackets only the verb:
καὶ τὸ ὅλον τοῦ μέρους μεῖζον [ἐστιν]. "The whole is greater than the part."

"The part" is any part:
- straight lines: a straight line `PQ` lying on the straight line `AC` and other than it (a piece cut off at one end,
  or a piece from the middle);
- straight lines taken together: `L` is a part of `L ++ L'`;
- angles: an angle `PBQ` inside the angle `ABD` (its arms through two points `P ≠ Q` of the segment `AD`) and other
  than it (sharing an arm, as in I.7, I.16, I.20, or not);
- angles taken together: `L` is a part of `L ++ L'`;
- figures: a rectilineal figure `Y` contained in the rectilineal figure `X` and other than it (as in I.6). -/
def CommonNotion8 : Prop :=
  (∀ A C P Q : Pt, A ≠ C → P ≠ Q → segment ℝ P Q ⊆ segment ℝ A C → segment ℝ P Q ≠ segment ℝ A C →
    dist P Q < dist A C) ∧
  (∀ L L' : List (Pt × Pt), SumOfLines L → SumOfLines L' → sumLength L < sumLength (L ++ L')) ∧
  (∀ A B D P Q : Pt, AffineIndependent ℝ ![A, B, D] → P ≠ Q → segment ℝ P Q ⊆ segment ℝ A D →
    segment ℝ P Q ≠ segment ℝ A D → ∠ P B Q < ∠ A B D) ∧
  (∀ L L' : List (Pt × Pt × Pt), SumOfAngles L → SumOfAngles L' → sumAngle L < sumAngle (L ++ L')) ∧
  (∀ X Y : Set Pt, RectilinealFigure X → RectilinealFigure Y → Y ⊆ X → Y ≠ X → area Y < area X)

/-- `euclid-i-cn-9`, *Elements* I, Common Notion 9. Heiberg prints it in square brackets as a later addition
(`[θ΄. Καὶ δύο εὐθεῖαι χωρίον οὐ περιέχουσιν.]` in the printed edition; the Perseus digital text drops the
brackets); Heath does not translate it, and notes that it came from the interpolated scholium in I.4.
"Two straight lines do not enclose a space."

No space (χωρίον: a region, a nonempty bounded open set of the plane) is enclosed by two straight lines: its whole
boundary never lies on two straight lines. The lines are taken in full, which covers finite straight lines too. The
scholium in I.4 uses the notion to conclude that two straight lines with the same ends coincide; that needs a further
premise (two such lines that did not coincide would enclose a space), and the words do not say it, so it is not part
of this statement. -/
def CommonNotion9 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ D → ∀ U : Set Pt, IsOpen U → U.Nonempty → Bornology.IsBounded U →
    ¬ frontier U ⊆ (line[ℝ, A, B] : Set Pt) ∪ line[ℝ, C, D]

/-! ### Lemmas -/

private lemma sumLength_append (L M : List (Pt × Pt)) : sumLength (L ++ M) = sumLength L + sumLength M := by
  simp [sumLength]

private lemma sumAngle_append (L M : List (Pt × Pt × Pt)) : sumAngle (L ++ M) = sumAngle L + sumAngle M := by
  simp [sumAngle]

/-- Straight lines taken together have positive length. -/
private lemma sumLength_pos {L : List (Pt × Pt)} (h : SumOfLines L) : 0 < sumLength L := by
  refine List.sum_pos _ ?_ (by simpa using h.1)
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  exact dist_pos.mpr (h.2 s hs)

/-- Angles taken together have positive measure. -/
private lemma sumAngle_pos {L : List (Pt × Pt × Pt)} (h : SumOfAngles L) : 0 < sumAngle L := by
  refine List.sum_pos _ ?_ (by simpa using h.1)
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact angle_pos_of_not_collinear (affineIndependent_iff_not_collinear_set.mp (h.2 t ht))

/-- Angle addition: if `X` lies on the segment `AC` and `X ≠ B`, the angle `ABC` is the sum of `ABX` and `XBC`. -/
private lemma cn_angle_add {A B C X : Pt} (hX : Wbtw ℝ A X C) (hXB : X ≠ B) :
    ∠ A B C = ∠ A B X + ∠ X B C := by
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hX
  unfold EuclideanGeometry.angle
  apply InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span
  · exact vsub_ne_zero.mpr hXB
  · rw [Submodule.mem_span_pair]
    refine ⟨(1 - t).toNNReal, t.toNNReal, ?_⟩
    rw [NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ ht0]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module

/-- In a genuine angle `ABC`, a point of the segment `AC` is not the vertex. -/
private lemma cn_ne_vertex {A B C X : Pt} (h : AffineIndependent ℝ ![A, B, C]) (hX : Wbtw ℝ A X C) :
    X ≠ B := by
  rintro rfl
  rw [affineIndependent_iff_not_collinear_set] at h
  exact h hX.collinear

/-- In a genuine angle `ABC`, with `X` strictly between `A` and `C`, the angle `XBC` is positive. -/
private lemma cn_angle_pos {A B C X : Pt} (h : AffineIndependent ℝ ![A, B, C]) (hX : Sbtw ℝ A X C) :
    0 < ∠ X B C := by
  apply angle_pos_of_not_collinear
  intro hcol
  have hXC : X ≠ C := hX.ne_right
  have hB : B ∈ line[ℝ, X, C] := hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hXC
  have hA : A ∈ line[ℝ, X, C] :=
    hX.wbtw.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hXC
  have hC : C ∈ line[ℝ, X, C] := right_mem_affineSpan_pair _ _ _
  rw [affineIndependent_iff_not_collinear_set] at h
  exact h (collinear_triple_of_mem_affineSpan_pair hA hB hC)

/-- A genuine angle read the other way round is genuine. -/
private lemma cn_ai_swap {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : AffineIndependent ℝ ![C, B, A] := by
  rw [affineIndependent_iff_not_collinear_set] at h ⊢
  have e : ({C, B, A} : Set Pt) = {A, B, C} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rwa [e]

/-- In a genuine angle `ABC`, with `X` strictly between `A` and `C`, the angle `ABX` is positive. -/
private lemma cn_angle_pos' {A B C X : Pt} (h : AffineIndependent ℝ ![A, B, C]) (hX : Sbtw ℝ A X C) :
    0 < ∠ A B X := by
  rw [angle_comm]
  exact cn_angle_pos (cn_ai_swap h) hX.symm

/-- A straight line lying on the straight line `AC`, other than `AC`, is shorter than `AC`. -/
private lemma cn_subsegment {A C P Q : Pt} (hAC : A ≠ C) (hsub : segment ℝ P Q ⊆ segment ℝ A C)
    (hne : segment ℝ P Q ≠ segment ℝ A C) : dist P Q < dist A C := by
  have hP := hsub (left_mem_segment ℝ P Q)
  have hQ := hsub (right_mem_segment ℝ P Q)
  rw [segment_eq_image_lineMap] at hP hQ
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hP
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hQ
  rw [dist_lineMap_lineMap, Real.dist_eq]
  have hd : 0 < dist A C := dist_pos.mpr hAC
  have hlt : |s - t| < 1 := by
    rw [abs_lt]
    constructor
    · by_contra hc
      have hs : s = 0 := by linarith [not_lt.mp hc]
      have ht : t = 1 := by linarith [not_lt.mp hc]
      subst hs ht
      exact hne (by rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one])
    · by_contra hc
      have hs : s = 1 := by linarith [not_lt.mp hc]
      have ht : t = 0 := by linarith [not_lt.mp hc]
      subst hs ht
      exact hne (by rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, segment_symm])
  nlinarith

/-- The angles at `B` subtended by the pieces of the segment `AD`: a piece other than the whole of `AD` subtends
a smaller angle than `ABD`. Here the piece runs from parameter `s` to parameter `t > s`. -/
private lemma cn_subangle_aux {A B D : Pt} (h : AffineIndependent ℝ ![A, B, D]) {s t : ℝ} (hs0 : 0 ≤ s)
    (hst : s < t) (ht1 : t ≤ 1) (hne : ¬ (s = 0 ∧ t = 1)) :
    ∠ (AffineMap.lineMap A D s) B (AffineMap.lineMap A D t) < ∠ A B D := by
  have hAD : A ≠ D := by simpa using h.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have ht0 : 0 < t := lt_of_le_of_lt hs0 hst
  have hAQD : Wbtw ℝ A (AffineMap.lineMap A D t) D := ⟨t, ⟨ht0.le, ht1⟩, rfl⟩
  have hAPD : Wbtw ℝ A (AffineMap.lineMap A D s) D := ⟨s, ⟨hs0, by linarith⟩, rfl⟩
  have hAPQ : Wbtw ℝ A (AffineMap.lineMap A D s) (AffineMap.lineMap A D t) := by
    refine ⟨s / t, ⟨div_nonneg hs0 ht0.le, (div_le_one₀ ht0).mpr hst.le⟩, ?_⟩
    rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ s ht0.ne']
  have k1 := cn_angle_add hAQD (cn_ne_vertex h hAQD)
  have k2 := cn_angle_add hAPQ (cn_ne_vertex h hAPD)
  have n1 := angle_nonneg A B (AffineMap.lineMap A D s)
  have n2 := angle_nonneg (AffineMap.lineMap A D t) B D
  by_cases hs : s = 0
  · have ht : t < 1 := lt_of_le_of_ne ht1 fun h' => hne ⟨hs, h'⟩
    have p2 := cn_angle_pos h (sbtw_lineMap_iff.mpr ⟨hAD, ht0, ht⟩)
    linarith
  · have p1 := cn_angle_pos' h (sbtw_lineMap_iff.mpr ⟨hAD, lt_of_le_of_ne hs0 (Ne.symm hs), by linarith⟩)
    linarith

/-- An angle inside the angle `ABD`, with arms through two points of the segment `AD`, other than `ABD`, is
smaller than `ABD`. -/
private lemma cn_subangle {A B D P Q : Pt} (h : AffineIndependent ℝ ![A, B, D]) (hPQ : P ≠ Q)
    (hsub : segment ℝ P Q ⊆ segment ℝ A D) (hne : segment ℝ P Q ≠ segment ℝ A D) : ∠ P B Q < ∠ A B D := by
  have hP := hsub (left_mem_segment ℝ P Q)
  have hQ := hsub (right_mem_segment ℝ P Q)
  rw [segment_eq_image_lineMap] at hP hQ
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hP
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hQ
  rcases lt_trichotomy s t with hlt | rfl | hlt
  · refine cn_subangle_aux h hs0 hlt ht1 ?_
    rintro ⟨rfl, rfl⟩
    exact hne (by rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one])
  · exact absurd rfl hPQ
  · rw [angle_comm]
    refine cn_subangle_aux h ht0 hlt hs1 ?_
    rintro ⟨rfl, rfl⟩
    exact hne (by rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, segment_symm])

private lemma cn_range_three (a b c : Pt) : Set.range ![a, b, c] = {a, b, c} := by
  rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]

/-- A rectilineal figure is compact. -/
private lemma cn_fig_compact {X : Set Pt} (h : RectilinealFigure X) : IsCompact X := by
  obtain ⟨L, -, -, rfl⟩ := h
  exact (List.finite_toSet L).isCompact_biUnion fun t _ =>
    (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

private lemma cn_fig_meas {X : Set Pt} (h : RectilinealFigure X) : MeasurableSet X :=
  (cn_fig_compact h).isClosed.measurableSet

private lemma cn_fig_bdd {X : Set Pt} (h : RectilinealFigure X) : Bornology.IsBounded X :=
  (cn_fig_compact h).isBounded

/-- Areas of two bounded figures overlapping in zero area add. -/
private lemma cn_area_union {S T : Set Pt} (hT : MeasurableSet T) (hSb : Bornology.IsBounded S)
    (hTb : Bornology.IsBounded T) (h0 : area (S ∩ T) = 0) : area (S ∪ T) = area S + area T := by
  have hS : volume S ≠ ⊤ := hSb.measure_lt_top.ne
  have hT' : volume T ≠ ⊤ := hTb.measure_lt_top.ne
  have hI : volume (S ∩ T) = 0 := by
    have hfin : volume (S ∩ T) ≠ ⊤ := (hSb.subset Set.inter_subset_left).measure_lt_top.ne
    rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with h | h
    · exact h
    · exact absurd h hfin
  have hadd := measure_union_add_inter S hT (μ := volume)
  rw [hI, add_zero] at hadd
  unfold area
  rw [hadd, ENNReal.toReal_add hS hT']

/-- Area of the remainder when a measurable part is taken from a bounded figure. -/
private lemma cn_area_diff {S W : Set Pt} (hSW : S ⊆ W) (hS : MeasurableSet S) (hW : Bornology.IsBounded W) :
    area (W \ S) = area W - area S := by
  have hSf : volume S ≠ ⊤ := (hW.subset hSW).measure_lt_top.ne
  unfold area
  rw [measure_sdiff hSW hS.nullMeasurableSet hSf,
    ENNReal.toReal_sub_of_le (measure_mono hSW) hW.measure_lt_top.ne]

/-- A rectilineal figure `Y` inside the rectilineal figure `X`, other than `X`, leaves a remainder of positive area:
a point of `X` off the closed set `Y` lies in a triangle of `X`, whose interior comes arbitrarily close to it. -/
private lemma cn_fig_volume_diff_pos {X Y : Set Pt} (hX : RectilinealFigure X) (hY : RectilinealFigure Y)
    (hYX : Y ⊆ X) (hne : Y ≠ X) : 0 < volume (X \ Y) := by
  obtain ⟨x, hxX, hxY⟩ : ∃ x ∈ X, x ∉ Y := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    exact hne (Set.Subset.antisymm hYX hc)
  have hYc : IsClosed Y := (cn_fig_compact hY).isClosed
  obtain ⟨L, -, hL, rfl⟩ := hX
  simp only [Set.mem_iUnion] at hxX
  obtain ⟨t, ht, hxt⟩ := hxX
  have hint : (interior (convexHull ℝ ({t.1, t.2.1, t.2.2} : Set Pt))).Nonempty := by
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top, ← cn_range_three,
      (hL t ht).affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  have hcl : x ∈ closure (interior (convexHull ℝ ({t.1, t.2.1, t.2.2} : Set Pt))) := by
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure hxt
  have hO : (Yᶜ ∩ interior (convexHull ℝ ({t.1, t.2.1, t.2.2} : Set Pt))).Nonempty :=
    mem_closure_iff.mp hcl Yᶜ hYc.isOpen_compl hxY
  refine lt_of_lt_of_le ((hYc.isOpen_compl.inter isOpen_interior).measure_pos volume hO) (measure_mono ?_)
  rintro y ⟨hyY, hyT⟩
  exact ⟨Set.mem_iUnion₂.mpr ⟨t, ht, interior_subset hyT⟩, hyY⟩

/-- The whole rectilineal figure is greater than a part of it. -/
private lemma cn_fig_area_lt {X Y : Set Pt} (hX : RectilinealFigure X) (hY : RectilinealFigure Y) (hYX : Y ⊆ X)
    (hne : Y ≠ X) : area Y < area X := by
  have hXb := cn_fig_bdd hX
  have k := cn_area_diff hYX (cn_fig_meas hY) hXb
  have hpos : 0 < area (X \ Y) :=
    ENNReal.toReal_pos (cn_fig_volume_diff_pos hX hY hYX hne).ne'
      (hXb.subset Set.sdiff_subset).measure_lt_top.ne
  linarith

/-! ### Proofs -/

theorem CommonNotion1_true : CommonNotion1 :=
  ⟨fun _ _ _ _ _ _ _ _ _ h1 h2 => h1.trans h2.symm, fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 => h1.trans h2.symm, fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm,
    fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm⟩

theorem CommonNotion2_true : CommonNotion2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B C D E F h1 h2 e1 e2
    rw [← h1.wbtw.dist_add_dist, ← h2.wbtw.dist_add_dist, e1, e2]
  · intro L₁ L₂ M₁ M₂ _ _ _ _ e1 e2
    rw [sumLength_append, sumLength_append, e1, e2]
  · intro A B C X D E F Y hABC hX hDEF hY e1 e2
    rw [cn_angle_add hX.wbtw (cn_ne_vertex hABC hX.wbtw), cn_angle_add hY.wbtw (cn_ne_vertex hDEF hY.wbtw),
      e1, e2]
  · intro L₁ L₂ M₁ M₂ _ _ _ _ e1 e2
    rw [sumAngle_append, sumAngle_append, e1, e2]
  · intro S₁ T₁ S₂ T₂ hS₁ hT₁ hS₂ hT₂ h₁ h₂ e1 e2
    rw [cn_area_union (cn_fig_meas hT₁) (cn_fig_bdd hS₁) (cn_fig_bdd hT₁) h₁,
      cn_area_union (cn_fig_meas hT₂) (cn_fig_bdd hS₂) (cn_fig_bdd hT₂) h₂, e1, e2]

theorem CommonNotion3_true : CommonNotion3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B C D E F h1 h2 e1 e2
    have k1 := h1.wbtw.dist_add_dist
    have k2 := h2.wbtw.dist_add_dist
    linarith
  · intro L₁ L₂ M₁ M₂ _ _ _ _ e1 e2
    rw [sumLength_append, sumLength_append] at e1
    linarith
  · intro A B C X D E F Y hABC hX hDEF hY e1 e2
    have k1 := cn_angle_add hX.wbtw (cn_ne_vertex hABC hX.wbtw)
    have k2 := cn_angle_add hY.wbtw (cn_ne_vertex hDEF hY.wbtw)
    linarith
  · intro L₁ L₂ M₁ M₂ _ _ _ _ e1 e2
    rw [sumAngle_append, sumAngle_append] at e1
    linarith
  · intro S₁ R₁ S₂ R₂ hS₁ hR₁ hS₂ hR₂ h₁ h₂ e1 e2
    rw [cn_area_union (cn_fig_meas hR₁) (cn_fig_bdd hS₁) (cn_fig_bdd hR₁) h₁,
      cn_area_union (cn_fig_meas hR₂) (cn_fig_bdd hS₂) (cn_fig_bdd hR₂) h₂] at e1
    linarith

theorem CommonNotion4_true : CommonNotion4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B C D E F h1 h2 hne e2 heq
    have k1 := h1.wbtw.dist_add_dist
    have k2 := h2.wbtw.dist_add_dist
    exact hne (by linarith)
  · intro L₁ L₂ M₁ M₂ _ _ _ _ hne e2 heq
    rw [sumLength_append, sumLength_append] at heq
    exact hne (by linarith)
  · intro A B C X D E F Y hABC hX hDEF hY hne e2 heq
    have k1 := cn_angle_add hX.wbtw (cn_ne_vertex hABC hX.wbtw)
    have k2 := cn_angle_add hY.wbtw (cn_ne_vertex hDEF hY.wbtw)
    exact hne (by linarith)
  · intro L₁ L₂ M₁ M₂ _ _ _ _ hne e2 heq
    rw [sumAngle_append, sumAngle_append] at heq
    exact hne (by linarith)
  · intro S₁ T₁ S₂ T₂ hS₁ hT₁ hS₂ hT₂ h₁ h₂ hne e2 heq
    rw [cn_area_union (cn_fig_meas hT₁) (cn_fig_bdd hS₁) (cn_fig_bdd hT₁) h₁,
      cn_area_union (cn_fig_meas hT₂) (cn_fig_bdd hS₂) (cn_fig_bdd hT₂) h₂, e2] at heq
    exact hne (by linarith)

theorem CommonNotion5_true : CommonNotion5 :=
  ⟨fun _ _ _ _ _ _ _ _ _ h1 h2 => h1.trans h2.symm, fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 => h1.trans h2.symm, fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm,
    fun _ _ _ _ _ _ h1 h2 => h1.trans h2.symm⟩

theorem CommonNotion6_true : CommonNotion6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B C D E F _ _ _ h1 h2; linarith
  · intro L M N _ _ _ h1 h2; linarith
  · intro A B C D E F G H K _ _ _ h1 h2; linarith
  · intro L M N _ _ _ h1 h2; linarith
  · intro S T U _ _ _ h1 h2; linarith

/-- A motion of the plane is an affine isometry (Mazur–Ulam), so it preserves angles. -/
private lemma cn_angle_isometry (f : Pt ≃ᵢ Pt) (A B C : Pt) : ∠ (f A) (f B) (f C) = ∠ A B C := by
  simpa using f.toRealAffineIsometryEquiv.toAffineIsometry.angle_map A B C

/-- A motion of the plane preserves area (of every set, measurable or not). -/
private lemma cn_area_isometry (f : Pt ≃ᵢ Pt) (S : Set Pt) : area (f '' S) = area S := by
  set g := f.toRealAffineIsometryEquiv with hg
  set L := g.linearIsometryEquiv
  have hfx : ∀ x : Pt, f x = L x + g 0 := by
    intro x
    have h := g.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h
    rw [← h, hg, IsometryEquiv.coeFn_toRealAffineIsometryEquiv]
  have himg : f '' S = (fun y => y + g 0) '' (L '' S) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => hfx x
  have hL : volume (L '' S) = volume S := by
    have hpre : L '' S = L.symm ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨L.symm x, hx, by simp⟩
    rw [hpre]
    have hmp : MeasurePreserving L.symm.toHomeomorph.toMeasurableEquiv volume volume :=
      L.symm.measurePreserving
    exact hmp.measure_preimage_equiv S
  unfold area
  rw [himg, Set.image_add_right, measure_preimage_add_right, hL]

theorem CommonNotion7_true : CommonNotion7 := by
  refine ⟨?_, ?_, ?_⟩
  · intro f A B C D _ _ h
    have k := f.diam_image (segment ℝ A B)
    rw [h, ← convexHull_pair, ← convexHull_pair, convexHull_diam, convexHull_diam, Metric.diam_pair,
      Metric.diam_pair] at k
    exact k.symm
  · rintro f A B C D E F - - hB ⟨t, ht, hA⟩ ⟨s, hs, hC⟩
    rw [← cn_angle_isometry f A B C, hB]
    unfold EuclideanGeometry.angle
    rw [hA, hC, InnerProductGeometry.angle_smul_left_of_pos _ _ ht,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hs]
  · intro f S T _ _ h
    rw [← h, cn_area_isometry]

theorem CommonNotion8_true : CommonNotion8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A C P Q hAC _ hsub hne
    exact cn_subsegment hAC hsub hne
  · intro L L' _ h'
    rw [sumLength_append]
    linarith [sumLength_pos h']
  · intro A B D P Q h hPQ hsub hne
    exact cn_subangle h hPQ hsub hne
  · intro L L' _ h'
    rw [sumAngle_append]
    linarith [sumAngle_pos h']
  · intro X Y hX hY hYX hne
    exact cn_fig_area_lt hX hY hYX hne

/-- A straight line is not the whole plane. -/
private lemma cn_line_ne_top {A B : Pt} (hAB : A ≠ B) : line[ℝ, A, B] ≠ ⊤ := by
  intro h
  have h1 := congrArg AffineSubspace.direction h
  rw [AffineSubspace.direction_top, direction_affineSpan, vectorSpan_pair] at h1
  have h2 := finrank_span_singleton (K := ℝ) (vsub_ne_zero.mpr hAB)
  rw [h1, finrank_top, finrank_euclideanSpace_fin] at h2
  norm_num at h2

/-- From a point off two straight lines, some ray avoids both lines (it runs along the first line's direction,
away from the second line). -/
private lemma cn_ray_avoid {P : Pt} {ℓ₁ ℓ₂ : AffineSubspace ℝ Pt} {v : Pt} (hv : v ≠ 0)
    (hv₁ : v ∈ ℓ₁.direction) (hP₁ : P ∉ ℓ₁) (hP₂ : P ∉ ℓ₂) :
    ∃ w : Pt, w ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → t • w +ᵥ P ∉ ℓ₁ ∧ t • w +ᵥ P ∉ ℓ₂ := by
  have h₁ : ∀ t : ℝ, t • v +ᵥ P ∉ ℓ₁ := by
    intro t ht
    exact hP₁ ((AffineSubspace.vadd_mem_iff_mem_of_mem_direction (ℓ₁.direction.smul_mem t hv₁)).mp ht)
  by_cases h : ∀ t : ℝ, 0 ≤ t → t • v +ᵥ P ∉ ℓ₂
  · exact ⟨v, hv, fun t ht => ⟨h₁ t, h t ht⟩⟩
  · push Not at h
    obtain ⟨t₀, ht₀, h₀⟩ := h
    have ht₀' : t₀ ≠ 0 := by
      rintro rfl
      simp only [zero_smul, zero_vadd] at h₀
      exact hP₂ h₀
    refine ⟨-v, neg_ne_zero.mpr hv, fun t ht => ⟨?_, ?_⟩⟩
    · rw [smul_neg, ← neg_smul]
      exact h₁ (-t)
    · intro ht2
      have hd : (t₀ • v +ᵥ P) -ᵥ (t • -v +ᵥ P) ∈ ℓ₂.direction := AffineSubspace.vsub_mem_direction h₀ ht2
      have hpos : 0 < t₀ + t := by
        have : 0 < t₀ := lt_of_le_of_ne ht₀ (Ne.symm ht₀')
        linarith
      have hd' : (t₀ + t) • v ∈ ℓ₂.direction := by
        convert hd using 1
        simp only [vsub_eq_sub, vadd_eq_add]
        module
      have hv2 : v ∈ ℓ₂.direction := (Submodule.smul_mem_iff _ hpos.ne').mp hd'
      apply hP₂
      have h3 := AffineSubspace.vadd_mem_of_mem_direction (ℓ₂.direction.smul_mem (-t₀) hv2) h₀
      convert h3 using 1
      simp only [vadd_eq_add]
      module

theorem CommonNotion9_true : CommonNotion9 := by
  intro A B C D hAB hCD U hU hne hb hfr
  -- a point of the region off both lines (the lines have zero area, the region positive area)
  have hnull : volume ((line[ℝ, A, B] : Set Pt) ∪ line[ℝ, C, D]) = 0 :=
    measure_union_null (Measure.addHaar_affineSubspace volume _ (cn_line_ne_top hAB))
      (Measure.addHaar_affineSubspace volume _ (cn_line_ne_top hCD))
  obtain ⟨P, hPU, hPl⟩ : ∃ P ∈ U, P ∉ (line[ℝ, A, B] : Set Pt) ∪ line[ℝ, C, D] := by
    by_contra hcon
    push Not at hcon
    exact (hU.measure_pos volume hne).ne' (measure_mono_null hcon hnull)
  simp only [Set.mem_union, not_or, SetLike.mem_coe] at hPl
  have hv₁ : B -ᵥ A ∈ (line[ℝ, A, B]).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
  obtain ⟨w, hw, hray⟩ := cn_ray_avoid (vsub_ne_zero.mpr hAB.symm) hv₁ hPl.1 hPl.2
  -- the ray from `P` along `w` is connected, starts in `U` and leaves it (`U` is bounded)
  set g : ℝ → Pt := fun t => t • w +ᵥ P with hg
  have hgc : Continuous g := by simp only [hg, vadd_eq_add]; fun_prop
  have hR : IsPreconnected (g '' Set.Ici 0) := isPreconnected_Ici.image g hgc.continuousOn
  obtain ⟨r, hr⟩ := hb.subset_closedBall P
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set T := (|r| + 1) / ‖w‖ with hT
  have hT0 : 0 ≤ T := by positivity
  have hfar : g T ∉ U := by
    intro h
    have h' := hr h
    rw [Metric.mem_closedBall, dist_eq_norm] at h'
    simp only [hg, vadd_eq_add, add_sub_cancel_right, norm_smul] at h'
    rw [Real.norm_of_nonneg hT0, hT, div_mul_cancel₀ _ hwn.ne'] at h'
    linarith [le_abs_self r]
  -- every point of the ray is in `U` or outside its closure, since the boundary lies on the lines
  have hcover : g '' Set.Ici 0 ⊆ U ∪ (closure U)ᶜ := by
    rintro x ⟨t, ht, rfl⟩
    by_cases hxU : g t ∈ U
    · exact Or.inl hxU
    · right
      intro hcl
      have hfx : g t ∈ frontier U := ⟨hcl, by rwa [hU.interior_eq]⟩
      rcases hfr hfx with h | h
      · exact (hray t ht).1 h
      · exact (hray t ht).2 h
  have hin : (g '' Set.Ici 0 ∩ U).Nonempty :=
    ⟨g 0, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩, by simpa [hg] using hPU⟩
  have hout : (g '' Set.Ici 0 ∩ (closure U)ᶜ).Nonempty := by
    refine ⟨g T, ⟨T, hT0, rfl⟩, ?_⟩
    rcases hcover ⟨T, hT0, rfl⟩ with h | h
    · exact absurd h hfar
    · exact h
  obtain ⟨x, _, hxU, hxc⟩ := hR U (closure U)ᶜ hU isClosed_closure.isOpen_compl hcover hin hout
  exact hxc (subset_closure hxU)

end

/-!
## Propositions 1–4

Formalized from Heiberg's Greek (Teubner 1883), with Heath's English (1908) as a translation aid. The plane is `Pt`,
and straightedge-and-compass constructions use `Constructible` from `OldestOpen.Euclid.Basic`: a constructed point
must be obtainable from the given points, so I.1–I.3 are not bare existence statements. In particular the compass of
`Constructible` only draws a circle centred at an obtained point through an obtained point (Euclid's compass, Post. 3),
so transferring a length (I.2, I.3) has to be done by construction, as Euclid does.

All four propositions are proved here (`Prop0n_true`). I.1 is settled by the explicit intersection point of Euclid's
two circles; I.2 and I.3 follow Euclid's own constructions; I.4 uses Mathlib's side-angle-side congruence (law of
cosines) and the sine formula for the area of a triangle, not superposition.
-/

section

open EuclideanGeometry

/-- **euclid-i-prop-01** (*Elements* I.1). "ἐπὶ τῆς δοθείσης εὐθείας πεπερασμένης τρίγωνον ἰσόπλευρον
συστήσασθαι." (On a given finite straight line to construct an equilateral triangle.)

The given finite straight line is the segment `AB` (`A ≠ B`). The triangle is constructed "on" it: `AB` is one of its
sides, and its third vertex `C` is constructible from `A` and `B`. A triangle is three affinely independent points
(`Basic.lean`); equilateral means `AB = BC = CA`. No damaged text: the enunciation is as Heiberg prints it. -/
def Prop01 : Prop :=
  ∀ A B : Pt, A ≠ B →
    ∃ C : Pt, Constructible {A, B} C ∧ AffineIndependent ℝ ![A, B, C] ∧
      dist A B = dist B C ∧ dist B C = dist C A

/-- **euclid-i-prop-02** (*Elements* I.2). "πρὸς τῷ δοθέντι σημείῳ τῇ δοθείσῃ εὐθείᾳ ἴσην εὐθεῖαν θέσθαι." (To place
at a given point a straight line equal to a given straight line; Heath adds "(as an extremity)", which is not in the
Greek but is what "at the point" means.)

Given a point `A` and a straight line `BC` (`B ≠ C`), there is a point `L`, constructible from `A`, `B`, `C`, such
that the straight line `AL` (with `A` as an end) equals `BC`. The position of `A` is arbitrary, as in Euclid. No
damaged text. -/
def Prop02 : Prop :=
  ∀ A B C : Pt, B ≠ C →
    ∃ L : Pt, Constructible {A, B, C} L ∧ dist A L = dist B C

/-- **euclid-i-prop-03** (*Elements* I.3). "δύο δοθεισῶν εὐθειῶν ἀνίσων ἀπὸ τῆς μείζονος τῇ ἐλάσσονι ἴσην εὐθεῖαν
ἀφελεῖν." (Given two unequal straight lines, to cut off from the greater a straight line equal to the less.)

The two given straight lines are `AB` and `C₁C₂`, with `AB` the greater (`dist C₁ C₂ < dist A B`; the case where the
other is greater is the same statement with the names exchanged). Cutting off means finding a point `E` of the segment
`AB`, constructible from the four given points, with `AE` equal to `C₁C₂`. Euclid cuts the piece off at the end `A`;
the enunciation does not fix the end, and by symmetry of the statement in `A`, `B` either end gives an equivalent
statement. No damaged text. -/
def Prop03 : Prop :=
  ∀ A B C₁ C₂ : Pt, A ≠ B → C₁ ≠ C₂ → dist C₁ C₂ < dist A B →
    ∃ E : Pt, Constructible {A, B, C₁, C₂} E ∧ Wbtw ℝ A E B ∧ dist A E = dist C₁ C₂

/-- **euclid-i-prop-04** (*Elements* I.4). "ἐὰν δύο τρίγωνα τὰς δύο πλευρὰς [ταῖς] δυσὶ πλευραῖς ἴσας ἔχῃ ἑκατέραν
ἑκατέρᾳ καὶ τὴν γωνίαν τῇ γωνίᾳ ἴσην ἔχῃ τὴν ὑπὸ τῶν ἴσων εὐθειῶν περιεχομένην, καὶ τὴν βάσιν τῇ βάσει ἴσην ἕξει,
καὶ τὸ τρίγωνον τῷ τριγώνῳ ἴσον ἔσται, καὶ αἱ λοιπαὶ γωνίαι ταῖς λοιπαῖς γωνίαις ἴσαι ἔσονται ἑκατέρα ἑκατέρᾳ, ὑφʼ ἃς
αἱ ἴσαι πλευραὶ ὑποτείνουσιν." (If two triangles have the two sides equal to two sides respectively, and have the
angles contained by the equal straight lines equal, they will also have the base equal to the base, the triangle will
be equal to the triangle, and the remaining angles will be equal to the remaining angles respectively, namely those
which the equal sides subtend.)

Triangles `ABC`, `DEF` (each three affinely independent points) with `AB = DE`, `AC = DF` and `∠BAC = ∠EDF`. The
conclusion has three parts, kept together as in the one sentence of the text: the bases are equal (`BC = EF`); the
triangles are equal, which for Euclid is equality of the figures in area; and the remaining angles are equal, each to
the one subtended by the corresponding equal side (`∠ABC = ∠DEF`, opposite `AC = DF`; `∠ACB = ∠DFE`, opposite
`AB = DE`). Heiberg brackets the article "ταῖς" before "δυσὶ πλευραῖς"; it is kept in the quotation and does not
change the meaning. No damaged text. -/
def Prop04 : Prop :=
  ∀ A B C D E F : Pt,
    AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    dist A B = dist D E → dist A C = dist D F → ∠ B A C = ∠ E D F →
      dist B C = dist E F ∧
      area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {D, E, F}) ∧
      ∠ A B C = ∠ D E F ∧ ∠ A C B = ∠ D F E

/-! #### Proofs -/

/-- The two circles of I.1 (centre `A` through `B`, centre `B` through `A`) meet: an explicit common point, the apex
of the equilateral triangle on `AB`. -/
private theorem exists_apex_prop01 (A B : Pt) : ∃ C : Pt, dist C A = dist B A ∧ dist C B = dist A B := by
  set s : ℝ := √3 / 2 with hs
  have hs2 : s ^ 2 = 3 / 4 := by
    rw [hs, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨!₂[(A 0 + B 0) / 2 - s * (B 1 - A 1), (A 1 + B 1) / 2 + s * (B 0 - A 0)], ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    simp
    linear_combination ((B 1 - A 1) ^ 2 + (B 0 - A 0) ^ 2) * hs2
  · rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    simp
    linear_combination ((B 1 - A 1) ^ 2 + (B 0 - A 0) ^ 2) * hs2

/-- Three points at equal positive mutual distances form a triangle: were they collinear, one would lie between the
other two, and the side would equal twice itself. -/
private theorem affineIndependent_of_equilateral {A B C : Pt} (h0 : A ≠ B)
    (h1 : dist B C = dist A B) (h2 : dist C A = dist A B) : AffineIndependent ℝ ![A, B, C] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  have hd : 0 < dist A B := dist_pos.2 h0
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · have := h.dist_add_dist
    rw [dist_comm A C, h1, h2] at this
    linarith
  · have := h.dist_add_dist
    rw [dist_comm B A, h1, h2] at this
    linarith
  · have := h.dist_add_dist
    rw [dist_comm C B, h1, h2] at this
    linarith

/-- I.1 holds: Euclid's construction, with `C` a common point of his two circles. -/
theorem Prop01_true : Prop01 := by
  intro A B hAB
  obtain ⟨C, hCA, hCB⟩ := exists_apex_prop01 A B
  have hA : Constructible {A, B} A := .base (by simp)
  have hB : Constructible {A, B} B := .base (by simp)
  refine ⟨C, .circleCircle hA hB hB hA hAB hCA hCB, ?_, ?_, ?_⟩
  · exact affineIndependent_of_equilateral hAB (by rw [dist_comm, hCB]) (by rw [hCA, dist_comm])
  · rw [dist_comm B C, hCB]
  · rw [dist_comm B C, hCB, hCA, dist_comm]

/-- I.2 holds: Euclid's construction. On `AB` the equilateral triangle `DAB` (I.1); the circle about `B` through `C`
meets `DB` produced at `G`; the circle about `D` through `G` meets `DA` produced at `L`; then `AL = DL - DA =
DG - DB = BG = BC`. (When `A = B`, `L = C`.) -/
theorem Prop02_true : Prop02 := by
  intro A B C _
  by_cases hAB : A = B
  · subst hAB
    exact ⟨C, .base (by simp), rfl⟩
  have hA : Constructible {A, B, C} A := .base (by simp)
  have hB : Constructible {A, B, C} B := .base (by simp)
  have hC : Constructible {A, B, C} C := .base (by simp)
  obtain ⟨D, hDA, hDB⟩ := exists_apex_prop01 A B
  have hD : Constructible {A, B, C} D := .circleCircle hA hB hB hA hAB hDA hDB
  set d := dist A B with hd
  set r := dist B C with hr
  have hd0 : 0 < d := dist_pos.2 hAB
  have hr0 : 0 ≤ r := dist_nonneg
  have hDA' : dist D A = d := by rw [hDA, dist_comm]
  have hDneB : D ≠ B := by
    intro h; rw [h, dist_self] at hDB; linarith
  have hDneA : D ≠ A := by
    intro h; rw [h, dist_self] at hDA'; linarith
  set t : ℝ := 1 + r / d with ht
  have ht0 : 0 ≤ t := by positivity
  -- `G` on `DB` produced beyond `B`, with `BG = BC`
  have hG : Constructible {A, B, C} (AffineMap.lineMap D B t) := by
    refine .lineCircle hD hB hB hC hDneB (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [dist_lineMap_right, hDB, ht, dist_comm C B, ← hr]
    rw [show (1 : ℝ) - (1 + r / d) = -(r / d) by ring, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    field_simp
  -- `L` on `DA` produced beyond `A`, with `DL = DG`
  have hL : Constructible {A, B, C} (AffineMap.lineMap D A t) := by
    refine .lineCircle hD hA hD hG hDneA (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [dist_lineMap_left, dist_lineMap_left, hDA', hDB]
  refine ⟨AffineMap.lineMap D A t, hL, ?_⟩
  rw [dist_comm, dist_lineMap_right, hDA', ht]
  rw [show (1 : ℝ) - (1 + r / d) = -(r / d) by ring, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  field_simp

/-- I.3 holds: Euclid's construction. Place `AP` at `A` equal to `C₁C₂` (I.2); the circle about `A` through `P` cuts
`AB` at `E` with `AE = AP = C₁C₂`, and `E` lies on the segment `AB` because `C₁C₂ < AB`. -/
theorem Prop03_true : Prop03 := by
  intro A B C₁ C₂ hAB hC hlt
  obtain ⟨P, hP, hAP⟩ := Prop02_true A C₁ C₂ hC
  set c := dist C₁ C₂ with hc
  set d := dist A B with hd
  have hd0 : 0 < d := dist_pos.2 hAB
  have hc0 : 0 ≤ c := dist_nonneg
  have hP' : Constructible {A, B, C₁, C₂} P :=
    hP.mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
  have hA : Constructible {A, B, C₁, C₂} A := .base (by simp)
  have hB : Constructible {A, B, C₁, C₂} B := .base (by simp)
  have hdist : dist (AffineMap.lineMap A B (c / d)) A = c := by
    rw [dist_lineMap_left, ← hd, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
  refine ⟨AffineMap.lineMap A B (c / d), ?_, ?_, ?_⟩
  · refine .lineCircle hA hB hA hP' hAB (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [hdist, dist_comm, hAP]
  · exact ⟨c / d, ⟨by positivity, (div_le_one hd0).2 hlt.le⟩, rfl⟩
  · rw [dist_comm, hdist]

/-- The area of a triangle is half the product of two sides and the sine of the angle they contain (Mathlib's
`Affine.Triangle.volume_eq_mul_sin`, with the simplex volume identified with Lebesgue measure). -/
private theorem area_triangle (X Y Z : Pt) (h : AffineIndependent ℝ ![X, Y, Z]) :
    area (convexHull ℝ {X, Y, Z}) = 2⁻¹ * dist Y X * dist X Z * Real.sin (∠ Y X Z) := by
  let t : Affine.Triangle ℝ Pt := ⟨![X, Y, Z], h⟩
  have h1 : convexHull ℝ {X, Y, Z} = t.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    congr 1
    ext x
    simp only [t, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  unfold area
  rw [h1, ← MeasureTheory.measureReal_def,
    ← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin t]
  exact t.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)

/-- I.4 holds: side-angle-side congruence (Mathlib's `EuclideanGeometry.side_angle_side`, by the law of cosines)
gives the base and the remaining angles; the two areas are both `½·AB·AC·sin ∠BAC`. -/
theorem Prop04_true : Prop04 := by
  intro A B C D E F h₁ h₂ hAB hAC hA
  have hcong : Congruent ![B, A, C] ![E, D, F] :=
    side_angle_side hA (by rwa [dist_comm, dist_comm E]) hAC
  refine ⟨hcong.dist_eq 0 2, ?_, angle_eq_of_congruent hcong 1 0 2,
    angle_eq_of_congruent hcong 1 2 0⟩
  rw [area_triangle A B C h₁, area_triangle D E F h₂, hA, hAC, dist_comm B A, dist_comm E D, hAB]

end

/-!
## Propositions 5–8

Heiberg's text (Teubner, 1883), stated in the plane `Pt` of `OldestOpen.Euclid.Basic`. A triangle is three
affinely independent points; angles are Mathlib's unoriented `∠` in radians.
-/

section

open EuclideanGeometry AffineSubspace Module

/-- `euclid-i-prop-05`, *Elements* I.5. "In isosceles triangles the angles at the base are equal to one another,
and, if the equal straight lines are produced further, the angles under the base are equal to one another."

A triangle `abc` (three affinely independent points) with the two sides `ab = ac`; the base is `bc` and the base
angles are `∠abc` and `∠acb`. Producing the equal sides `ab`, `ac` beyond `b` and `c` to any points `d`, `e`
(Post. 2), the angles under the base are `∠cbd` and `∠bce`.

"Isosceles" is read as "having two sides equal", the third side free (it may be equal too). This reading is
contested. Def. 20 defines the isosceles triangle as "that which has two of its sides alone equal"
(τὰς δύο μόνας ἴσας), which excludes the equilateral triangle. But Euclid applies this enunciation to an
equilateral triangle himself: in IV.15 he proves the triangle EHD equilateral and concludes that its three angles
are equal "ἐπειδήπερ τῶν ἰσοσκελῶν τριγώνων αἱ πρὸς τῇ βάσει γωνίαι ἴσαι ἀλλήλαις εἰσίν" (Heath: "inasmuch as, in
isosceles triangles, the angles at the base are equal to one another [I. 5]"); and the proof of I.7 applies I.5 to
the triangle ACD with AC = AD without excluding CD = AC. The Def. 20 reading (exactly two sides equal) is
`Prop05_def20` below; this statement implies it (`Prop05_def20_of_Prop05`). No damaged text; no restoration. -/
def Prop05 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] →
    dist a b = dist a c →
      ∠ a b c = ∠ a c b ∧
      ∀ d e : Pt, Sbtw ℝ a b d → Sbtw ℝ a c e → ∠ c b d = ∠ b c e

/-- The other reading of `euclid-i-prop-05` (*Elements* I.5), recorded because the attribution is contested: Def. 20
taken literally, an isosceles triangle "has two of its sides alone equal", so here also the base `bc` is not equal
to the sides `ab = ac`. Not the entry's statement; `Prop05` implies it. -/
def Prop05_def20 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] →
    dist a b = dist a c → dist b c ≠ dist a b →
      ∠ a b c = ∠ a c b ∧
      ∀ d e : Pt, Sbtw ℝ a b d → Sbtw ℝ a c e → ∠ c b d = ∠ b c e

/-- `euclid-i-prop-06`, *Elements* I.6. "If in a triangle two angles are equal to one another, the sides which
subtend the equal angles are also equal to one another": in a triangle `abc` with `∠abc = ∠acb`, the sides
subtending them, `ac` and `ab`, are equal. (Every labelling of the triangle is covered by the `∀`.) The digital
Greek's "γωνίαις" in the enunciation is a slip for Heiberg's printed "γωνίας"; no mathematical effect. No
damaged text; no restoration. -/
def Prop06 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] →
    ∠ a b c = ∠ a c b → dist a b = dist a c

/-- `euclid-i-prop-07`, *Elements* I.7. "Given two straight lines constructed on a straight line (from its
extremities) and meeting in a point, there cannot be constructed on the same straight line (from its extremities),
and on the same side of it, two other straight lines meeting in another point and equal to the former two
respectively, namely each to that which has the same extremity with it." (Heath; his parentheses supply what
the elliptical Greek leaves understood.)

On the straight line `ab` (`a ≠ b`), the lines `ac`, `cb` meet at `c`; the lines `ad`, `db` meet at `d`, on the
same side of the line `ab` (strictly: neither point on it), with `ca = da` (same extremity `a`) and `cb = db`
(same extremity `b`). Then `d` cannot be "another point": `c = d`. No damaged text; no restoration. -/
def Prop07 : Prop :=
  ∀ a b c d : Pt, a ≠ b →
    (line[ℝ, a, b]).SSameSide c d →
    dist c a = dist d a → dist c b = dist d b → c = d

/-- `euclid-i-prop-08`, *Elements* I.8. "If two triangles have the two sides equal to two sides respectively,
and have also the base equal to the base, they will also have the angles equal which are contained by the equal
straight lines": triangles `abc`, `def` with `ab = de`, `ac = df` and base `bc = ef` have `∠bac = ∠edf`.
Heiberg brackets "ταῖς" before "δύο πλευραῖς" as doubtful; the entry's Greek keeps it, with no mathematical
effect. No damaged text. -/
def Prop08 : Prop :=
  ∀ a b c d e f : Pt,
    AffineIndependent ℝ ![a, b, c] → AffineIndependent ℝ ![d, e, f] →
    dist a b = dist d e → dist a c = dist d f → dist b c = dist e f →
      ∠ b a c = ∠ e d f

/-- I.5 for every triangle with `ab = ac` (with or without the third side equal too). -/
theorem Prop05_of_dist_eq (a b c : Pt) (hab : dist a b = dist a c) :
    ∠ a b c = ∠ a c b ∧
      ∀ d e : Pt, Sbtw ℝ a b d → Sbtw ℝ a c e → ∠ c b d = ∠ b c e := by
  have h1 : ∠ a b c = ∠ a c b := angle_eq_angle_of_dist_eq hab
  refine ⟨h1, fun d e hd he => ?_⟩
  have h2 := angle_add_angle_eq_pi_of_angle_eq_pi c hd.angle₁₂₃_eq_pi
  have h3 := angle_add_angle_eq_pi_of_angle_eq_pi b he.angle₁₂₃_eq_pi
  rw [angle_comm c b a] at h2
  rw [angle_comm b c a] at h3
  linarith

theorem Prop05_true : Prop05 := fun a b c _ hab => Prop05_of_dist_eq a b c hab

/-- The entry's reading of I.5 implies the Def. 20 reading, which only adds the hypothesis `bc ≠ ab`. -/
theorem Prop05_def20_of_Prop05 : Prop05 → Prop05_def20 := fun h a b c hi hab _ => h a b c hi hab

theorem Prop05_def20_true : Prop05_def20 := Prop05_def20_of_Prop05 Prop05_true

theorem Prop06_true : Prop06 := by
  intro a b c habc h
  refine dist_eq_of_angle_eq_angle_of_angle_ne_pi h (ne_of_lt (angle_lt_pi_of_not_collinear ?_))
  have hc := affineIndependent_iff_not_collinear_set.mp habc
  rwa [Set.insert_comm] at hc

/-- I.7 in every configuration. Euclid's own proof treats only the figure with `d` outside the triangle `acb` (and
`c` outside `adb`); Proclus's commentary supplies the case with one point inside the other's triangle, using the
second part of I.5. (`d` cannot lie on line `ac` or line `cb`, so these cases are all.) The Lean proof needs no
case split: `a` and `b` would both lie on the perpendicular bisector of `cd`. -/
theorem Prop07_true : Prop07 := by
  intro a b c d hab hside hca hcb
  by_contra hcd
  have : Fact (finrank ℝ Pt = 1 + 1) := ⟨by simp⟩
  have hle : line[ℝ, a, b] ≤ perpBisector c d := by
    apply affineSpan_le.mpr
    intro x hx
    rcases hx with rfl | rfl
    · exact mem_perpBisector_iff_dist_eq'.mpr hca
    · exact mem_perpBisector_iff_dist_eq'.mpr hcb
  have heq : line[ℝ, a, b] = perpBisector c d := by
    refine eq_of_direction_eq_of_nonempty_of_le ?_ ?_ hle
    · refine Submodule.eq_of_le_of_finrank_eq (direction_le hle) ?_
      rw [direction_perpBisector, direction_affineSpan, vectorSpan_pair,
        finrank_span_singleton (vsub_ne_zero.mpr hab),
        Submodule.finrank_orthogonal_span_singleton (n := 1) (vsub_ne_zero.mpr (Ne.symm hcd))]
    · exact ⟨a, left_mem_affineSpan_pair ℝ a b⟩
  have hm : midpoint ℝ c d ∈ line[ℝ, a, b] := heq ▸ midpoint_mem_perpBisector c d
  exact hside.not_sOppSide ((sbtw_midpoint_of_ne ℝ hcd).sOppSide_of_notMem_of_mem hside.2.1 hm)

theorem Prop08_true : Prop08 := by
  intro a b c d e f _ _ hab hac hbc
  have h := angle_eq_of_congruent (side_side_side hab hbc
    (by rw [dist_comm, hac, dist_comm])) 1 0 2
  simpa using h

end

/-!
## Propositions 9–12

Formalized from Heiberg's Greek (Teubner, 1883), with Heath's English (1908) as a translation aid. The text of these
four enunciations is undamaged and Heiberg makes no emendation in them, so each is formalized as the edition reads.

All four are constructions (problems, Q.E.F.). Following the shared conventions, each says: for any given points
satisfying Euclid's conditions, the required point exists and is `Constructible` (straightedge and compass,
`OldestOpen.Euclid.Basic`) from the given points, and has the required property. A constructed straight line is
given by two points on it: a given point and a constructed one. Bare existence in the plane would be trivial.

Each entry is proved true (`Prop09_true` … `Prop12_true`). The proofs follow Euclid's constructions:

* I.9: cut off `AE` on `AC` equal to `AB` (I.3) and complete the rhombus `ABFE` (`F` is where the circles about `B`
  and about `E` through `A` meet again); `AF` bisects the angle. Euclid takes the apex of the equilateral triangle
  on `DE` instead (I.1); both points lie on the bisector.
* I.10: the line through the apexes of the two equilateral triangles on `AB` (I.1) cuts `AB` at its midpoint.
  (Euclid bisects the apex angle with I.9; the line is the same.)
* I.11: lay off `CP' = CP` on the line from a point `P ≠ C` of it (I.3), put the equilateral triangle on `PP'`
  (I.1); its apex `F` gives the perpendicular `CF`.
* I.12: the circle about `C` through `A` cuts the line again at `A'` (Euclid's `E`, `G`, from a circle through a point
  on the far side); the midpoint `H` of `AA'` (I.10) is the foot of the perpendicular. If `A` is already the foot,
  `H = A`.

Mathlib trap for unoriented angles: `∠ x v y = π / 2` whenever `x = v` or `y = v`. The statements below require the
constructed point to differ from the vertex (I.9, I.11) or state perpendicularity by the inner product with the
direction of the given line (I.11, I.12), so no condition can hold vacuously.
-/

section

open EuclideanGeometry Real

/-- `euclid-i-prop-09`, *Elements* I.9: "To bisect a given rectilineal angle"
(τὴν δοθεῖσαν γωνίαν εὐθύγραμμον δίχα τεμεῖν).

The given rectilineal angle is `∠ B A C` with vertex `A`. By Definitions I.8–9 its arms do not lie in a straight
line, so `A`, `B`, `C` are affinely independent. Bisecting it means constructing a straight line `AF` (`F ≠ A`,
`F` constructible from `A`, `B`, `C`) that cuts it into two equal angles: `∠ B A F = ∠ F A C` and the two parts make
up the whole, `∠ B A F + ∠ F A C = ∠ B A C`. (Without the last condition a point on the ray opposite the bisector
would also give equal unoriented angles.) -/
def Prop09 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∃ F : Pt, Constructible {A, B, C} F ∧ F ≠ A ∧
      ∠ B A F = ∠ F A C ∧ ∠ B A F + ∠ F A C = ∠ B A C

/-- `euclid-i-prop-10`, *Elements* I.10: "To bisect a given finite straight line"
(τὴν δοθεῖσαν εὐθεῖαν πεπερασμένην δίχα τεμεῖν).

The given finite straight line is the segment `AB` (`A ≠ B`). Bisecting it means constructing a point `D`
(constructible from `A`, `B`) on it, at which it is cut into two equal parts: `D` lies on the segment and
`AD = DB`. (These conditions say exactly that `D` is the midpoint of `AB`.) -/
def Prop10 : Prop :=
  ∀ A B : Pt, A ≠ B →
    ∃ D : Pt, Constructible {A, B} D ∧ Wbtw ℝ A D B ∧ dist A D = dist D B

/-- `euclid-i-prop-11`, *Elements* I.11: "To draw a straight line at right angles to a given straight line from a
given point on it" (τῇ δοθείσῃ εὐθείᾳ ἀπὸ τοῦ πρὸς αὐτῇ δοθέντος σημείου πρὸς ὀρθὰς γωνίας εὐθεῖαν γραμμὴν
ἀγαγεῖν).

The given straight line is given by two points `A ≠ B`, the given point `C` is on it (on the line through `A` and
`B`; this covers `C` on the segment). The required straight line is `CF`, with `F ≠ C` constructible from `A`, `B`,
`C`, and it is at right angles to `AB`: the inner product of `F - C` with the direction `B - A` vanishes (in the
plane, `∠ P C F = π / 2` for every `P ≠ C` on the line; a right angle in the sense of Definition I.10). -/
def Prop11 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ∈ line[ℝ, A, B] →
    ∃ F : Pt, Constructible {A, B, C} F ∧ F ≠ C ∧ inner ℝ (F -ᵥ C) (B -ᵥ A) = 0

/-- `euclid-i-prop-12`, *Elements* I.12: "To a given infinite straight line, from a given point which is not on it, to
draw a perpendicular straight line" (ἐπὶ τὴν δοθεῖσαν εὐθεῖαν ἄπειρον ἀπὸ τοῦ δοθέντος σημείου, ὃ μή ἐστιν ἐπʼ
αὐτῆς, κάθετον εὐθεῖαν γραμμὴν ἀγαγεῖν).

The given infinite straight line is the whole line through `A ≠ B`, and the given point `C` is not on it. The
required perpendicular is `CH`, with `H` constructible from `A`, `B`, `C` and on the line (so `H ≠ C`), and `CH` at
right angles to the line: the inner product of `C - H` with the direction `B - A` vanishes. (Stated with the
direction, not as `∠ C H A = π / 2`, which would hold vacuously when `H = A`.) -/
def Prop12 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ∉ line[ℝ, A, B] →
    ∃ H : Pt, Constructible {A, B, C} H ∧ H ∈ line[ℝ, A, B] ∧ inner ℝ (C -ᵥ H) (B -ᵥ A) = 0

/-! #### Constructions used in the proofs -/

namespace Prop09to12Aux

/-- In the plane every vector has a nonzero vector perpendicular to it. -/
theorem exists_ne_zero_inner_eq_zero (v : Pt) : ∃ w : Pt, w ≠ 0 ∧ inner ℝ w v = 0 := by
  have h2 : Module.finrank ℝ Pt = 2 := finrank_euclideanSpace_fin
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  have hle : Module.finrank ℝ (ℝ ∙ v) ≤ 1 := by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [Submodule.span_zero_singleton, finrank_bot]; omega
    · rw [finrank_span_singleton hv]
  have hne : (ℝ ∙ v)ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨w, hw0, ?_⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
  rwa [real_inner_comm]

/-- In the plane, for every vector `v` and length `c ≥ 0` there is a vector of length `c` perpendicular to `v`. -/
theorem exists_inner_eq_zero_norm_eq (v : Pt) {c : ℝ} (hc : 0 ≤ c) :
    ∃ w : Pt, inner ℝ w v = 0 ∧ ‖w‖ = c := by
  obtain ⟨w₀, hw₀, hw₀v⟩ := exists_ne_zero_inner_eq_zero v
  have hn : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  refine ⟨(c / ‖w₀‖) • w₀, ?_, ?_⟩
  · rw [real_inner_smul_left, hw₀v, mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hc hn.le), div_mul_cancel₀ _ hn.ne']

/-- The apex of an equilateral triangle on a constructed segment `PQ` (Elements I.1): the point at height
`√3/2 · PQ` over the midpoint of `PQ`, on either side, is constructible (it lies on the circle about `P` through `Q`
and on the circle about `Q` through `P`). -/
theorem constructible_apex {S : Set Pt} {P Q w : Pt} (hP : Constructible S P) (hQ : Constructible S Q)
    (hPQ : P ≠ Q) (hw : inner ℝ w (Q - P) = 0) (hn : ‖w‖ ^ 2 = 3 / 4 * ‖Q - P‖ ^ 2) :
    Constructible S (midpoint ℝ P Q + w) := by
  have e1 : midpoint ℝ P Q + w - P = (1 / 2 : ℝ) • (Q - P) + w := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have e2 : midpoint ℝ P Q + w - Q = (-(1 / 2 : ℝ)) • (Q - P) + w := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  refine Constructible.circleCircle hP hQ hQ hP hPQ ?_ ?_
  · rw [dist_eq_norm, dist_eq_norm, e1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
      norm_smul, real_inner_smul_left, real_inner_comm, hw]
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hn]; ring
  · rw [dist_eq_norm, dist_eq_norm, e2, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
      norm_smul, real_inner_smul_left, real_inner_comm, hw, norm_sub_rev P Q]
    rw [Real.norm_eq_abs, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
    rw [hn]; ring

/-- A height for the equilateral triangle on `PQ`: a vector perpendicular to `Q - P`, of length `√3/2 · PQ`. -/
theorem exists_apex_vector (P Q : Pt) :
    ∃ w : Pt, inner ℝ w (Q - P) = 0 ∧ ‖w‖ ^ 2 = 3 / 4 * ‖Q - P‖ ^ 2 := by
  obtain ⟨w, hw, hn⟩ := exists_inner_eq_zero_norm_eq (Q - P) (Real.sqrt_nonneg (3 / 4 * ‖Q - P‖ ^ 2))
  exact ⟨w, hw, by rw [hn, Real.sq_sqrt (by positivity)]⟩

/-- The midpoint of a constructed segment is constructible (Elements I.10): it is where the segment meets the line
through the apexes of the two equilateral triangles on it. -/
theorem constructible_midpoint {S : Set Pt} {P Q : Pt} (hP : Constructible S P) (hQ : Constructible S Q)
    (hPQ : P ≠ Q) : Constructible S (midpoint ℝ P Q) := by
  obtain ⟨w, hw, hn⟩ := exists_apex_vector P Q
  have hQP : 0 < ‖Q - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPQ.symm)
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    nlinarith
  have hw' : inner ℝ (-w) (Q - P) = 0 := by rw [inner_neg_left, hw, neg_zero]
  have hn' : ‖-w‖ ^ 2 = 3 / 4 * ‖Q - P‖ ^ 2 := by rw [norm_neg, hn]
  have h1 := constructible_apex hP hQ hPQ hw hn
  have h2 := constructible_apex hP hQ hPQ hw' hn'
  refine Constructible.lineLine hP hQ h1 h2 hPQ ?_ ?_ ?_ ?_
  · intro h
    apply hw0
    have : w = -w := add_left_cancel h
    have h2 : w + w = 0 := by nth_rw 1 [this]; exact neg_add_cancel w
    have h3 : (2 : ℝ) • w = 0 := by rw [two_smul]; exact h2
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  · intro h
    have hm : midpoint ℝ P Q + w ∈ line[ℝ, P, Q] := h ▸ left_mem_affineSpan_pair ℝ _ _
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hm
    obtain ⟨r, hr⟩ := hm
    rw [AffineMap.lineMap_apply, midpoint_eq_smul_add] at hr
    simp only [vsub_eq_sub, vadd_eq_add] at hr
    have hwr : w = (r - 1 / 2 : ℝ) • (Q - P) := by
      have : w = r • (Q - P) + P - (⅟2 : ℝ) • (P + Q) := by rw [hr]; abel
      rw [this, invOf_eq_inv]; module
    apply hw0
    have : inner ℝ w w = 0 := by
      calc inner ℝ w w = inner ℝ ((r - 1 / 2 : ℝ) • (Q - P)) w := by rw [← hwr]
        _ = (r - 1 / 2) * inner ℝ (Q - P) w := real_inner_smul_left _ _ _
        _ = 0 := by rw [real_inner_comm, hw, mul_zero]
    exact inner_self_eq_zero.mp this
  · exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨1 / 2, ?_⟩
    rw [AffineMap.lineMap_apply, midpoint_eq_smul_add, invOf_eq_inv]
    simp only [vsub_eq_sub, vadd_eq_add]
    module

end Prop09to12Aux

open Prop09to12Aux

/-! #### The four entries are true -/

/-- *Elements* I.9 is true: the angle bisector is constructible. -/
theorem Prop09_true : Prop09 := by
  intro A B C hind
  have hcol : ¬ Collinear ℝ ({A, B, C} : Set Pt) := affineIndependent_iff_not_collinear_set.mp hind
  have hcol' : ¬ Collinear ℝ ({B, A, C} : Set Pt) := by rwa [Set.insert_comm]
  have hpos : 0 < ∠ B A C := angle_pos_of_not_collinear hcol'
  have hlt : ∠ B A C < π := angle_lt_pi_of_not_collinear hcol'
  have hAB : A ≠ B := ne₁₂_of_not_collinear hcol
  have hAC : A ≠ C := ne₁₃_of_not_collinear hcol
  have hA : Constructible {A, B, C} A := .of_mem (by simp)
  have hB : Constructible {A, B, C} B := .of_mem (by simp)
  have hC : Constructible {A, B, C} C := .of_mem (by simp)
  have hu : 0 < ‖B - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm)
  have hc : 0 < ‖C - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAC.symm)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖B - A‖ / ‖C - A‖ := ⟨_, rfl⟩
  have htpos : 0 < t := ht ▸ div_pos hu hc
  -- `E` on `AC` with `AE = AB` (Euclid: "let AE be cut off from AC equal to AD", I.3)
  obtain ⟨E, hE⟩ : ∃ E : Pt, E = AffineMap.lineMap A C t := ⟨_, rfl⟩
  have hEA : E - A = t • (C - A) := by
    rw [hE, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; abel
  have hnE : ‖E - A‖ = ‖B - A‖ := by
    rw [hEA, norm_smul, Real.norm_eq_abs, abs_of_pos htpos, ht, div_mul_cancel₀ _ hc.ne']
  have hEc : Constructible {A, B, C} E :=
    Constructible.lineCircle hA hC hA hB hAC (hE ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      (by rw [dist_eq_norm, dist_eq_norm, hnE])
  have hw0 : E - A ≠ 0 := by rw [← norm_pos_iff, hnE]; exact hu
  have hBAC : ∠ B A C = InnerProductGeometry.angle (B - A) (E - A) := by
    rw [hEA, InnerProductGeometry.angle_smul_right_of_pos _ _ htpos]; rfl
  have hBE : B ≠ E := by
    intro h
    rw [hBAC, ← h, InnerProductGeometry.angle_self (sub_ne_zero.mpr hAB.symm)] at hpos
    exact lt_irrefl _ hpos
  -- `F`, the far vertex of the rhombus `ABFE`, on the circles about `B` and `E` through `A`
  obtain ⟨F, hF⟩ : ∃ F : Pt, F = B + (E - A) := ⟨_, rfl⟩
  have hFA : F - A = (B - A) + (E - A) := by rw [hF]; abel
  have hFc : Constructible {A, B, C} F := by
    refine Constructible.circleCircle hB hA hEc hA hBE ?_ ?_
    · rw [dist_eq_norm, dist_eq_norm, hF, add_sub_cancel_left, hnE, norm_sub_rev]
    · rw [dist_eq_norm, dist_eq_norm, hF, norm_sub_rev A E, hnE]
      congr 1; abel
  have hiso : InnerProductGeometry.angle (B - A) ((B - A) + (E - A)) =
      InnerProductGeometry.angle (E - A) ((B - A) + (E - A)) := by
    unfold InnerProductGeometry.angle
    rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (B - A) (E - A), hnE, add_comm (‖B - A‖ ^ 2)]
  have hsum := InnerProductGeometry.angle_eq_angle_add_add_angle_add (B - A) hw0
  have h1 : ∠ B A F = InnerProductGeometry.angle (B - A) ((B - A) + (E - A)) := by
    show InnerProductGeometry.angle (B -ᵥ A) (F -ᵥ A) = _
    rw [vsub_eq_sub, vsub_eq_sub, hFA]
  have h2 : ∠ F A C = InnerProductGeometry.angle (E - A) ((B - A) + (E - A)) := by
    show InnerProductGeometry.angle (F -ᵥ A) (C -ᵥ A) = _
    rw [vsub_eq_sub, vsub_eq_sub, hFA,
      ← InnerProductGeometry.angle_smul_right_of_pos ((B - A) + (E - A)) (C - A) htpos, ← hEA,
      InnerProductGeometry.angle_comm]
  refine ⟨F, hFc, ?_, ?_, ?_⟩
  · intro h
    rw [h, sub_self] at hFA
    rw [← hFA, InnerProductGeometry.angle_zero_right, InnerProductGeometry.angle_zero_right, ← hBAC]
      at hsum
    linarith
  · rw [h1, h2, hiso]
  · rw [h1, h2, ← hsum, hBAC]

/-- *Elements* I.10 is true: the midpoint is constructible. -/
theorem Prop10_true : Prop10 := by
  intro A B hAB
  refine ⟨midpoint ℝ A B, constructible_midpoint (.of_mem (by simp)) (.of_mem (by simp)) hAB,
    wbtw_midpoint ℝ A B, ?_⟩
  rw [dist_left_midpoint, dist_midpoint_right]

/-- *Elements* I.11 is true: the perpendicular at a point of a line is constructible. -/
theorem Prop11_true : Prop11 := by
  intro A B C hAB hC
  have hA : Constructible {A, B, C} A := .of_mem (by simp)
  have hB : Constructible {A, B, C} B := .of_mem (by simp)
  have hCc : Constructible {A, B, C} C := .of_mem (by simp)
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hC
  obtain ⟨t, ht⟩ := hC
  -- a given point `P` of the line other than `C` (Euclid's `D`, "taken at random on AC")
  obtain ⟨P, hP, hPC, k, hk⟩ : ∃ P : Pt, Constructible {A, B, C} P ∧ P ≠ C ∧
      ∃ k : ℝ, C - P = k • (B - A) := by
    by_cases hAC : A = C
    · refine ⟨B, hB, fun h => hAB (hAC.trans h.symm), t - 1, ?_⟩
      rw [← ht, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; module
    · refine ⟨A, hA, hAC, t, ?_⟩
      rw [← ht, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; module
  have hCP : C - P ≠ 0 := sub_ne_zero.mpr hPC.symm
  have hk0 : k ≠ 0 := by rintro rfl; rw [zero_smul] at hk; exact hCP hk
  -- `P'` on the line with `CP' = CP` (Euclid's `E`: "let CE be made equal to CD", I.3)
  obtain ⟨P', hP'⟩ : ∃ P' : Pt, P' = AffineMap.lineMap P C (2 : ℝ) := ⟨_, rfl⟩
  have hP'P : P' - P = (2 : ℝ) • (C - P) := by
    rw [hP', AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; abel
  have hP'c : Constructible {A, B, C} P' := by
    refine Constructible.lineCircle hP hCc hCc hP hPC (hP' ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev P C]
    congr 1
    rw [hP', AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; module
  have hPP' : P ≠ P' := by
    intro h
    rw [← h, sub_self] at hP'P
    exact hCP ((smul_eq_zero.mp hP'P.symm).resolve_left two_ne_zero)
  have hmid : midpoint ℝ P P' = C := by
    rw [hP', AffineMap.lineMap_apply, midpoint_eq_smul_add, invOf_eq_inv]
    simp only [vsub_eq_sub, vadd_eq_add]; module
  -- `F`, the apex of the equilateral triangle on `PP'` (I.1)
  obtain ⟨w, hw, hn⟩ := exists_apex_vector P P'
  have hFc := constructible_apex hP hP'c hPP' hw hn
  rw [hmid] at hFc
  refine ⟨C + w, hFc, ?_, ?_⟩
  · intro h
    have hw0 : w = 0 := by simpa using h
    rw [hw0, norm_zero] at hn
    have : 0 < ‖P' - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPP'.symm)
    nlinarith
  · rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left]
    rw [hP'P, hk, smul_smul, real_inner_smul_right] at hw
    exact (mul_eq_zero.mp hw).resolve_left (mul_ne_zero two_ne_zero hk0)

/-- *Elements* I.12 is true: the perpendicular from a point to a line is constructible. (The proof does not
need `C` off the line: then `H = C`.) -/
theorem Prop12_true : Prop12 := by
  intro A B C hAB _hC
  have hA : Constructible {A, B, C} A := .of_mem (by simp)
  have hB : Constructible {A, B, C} B := .of_mem (by simp)
  have hCc : Constructible {A, B, C} C := .of_mem (by simp)
  have hv0 : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hvn : 0 < ‖B - A‖ := norm_pos_iff.mpr hv0
  -- `s`: the foot `H` of the perpendicular is `A + s • (B - A)`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, inner ℝ (C - A) (B - A) = s * ‖B - A‖ ^ 2 :=
    ⟨inner ℝ (C - A) (B - A) / ‖B - A‖ ^ 2, by field_simp⟩
  -- `A'`: the second point where the circle about `C` through `A` cuts the line (Euclid's `E`, `G`)
  obtain ⟨A', hA'⟩ : ∃ A' : Pt, A' = AffineMap.lineMap A B (2 * s) := ⟨_, rfl⟩
  have hA'A : A' - A = (2 * s) • (B - A) := by
    rw [hA', AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; abel
  have hA'c : Constructible {A, B, C} A' := by
    refine Constructible.lineCircle hA hB hCc hA hAB (hA' ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have e : A' - C = (2 * s) • (B - A) - (C - A) := by rw [← hA'A]; abel
    rw [e, norm_sub_sq_real, norm_smul, real_inner_smul_left, real_inner_comm, hs, norm_sub_rev A C,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  refine ⟨AffineMap.lineMap A B s, ?_, AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩
  · rcases eq_or_ne s 0 with h0 | h0
    · rw [h0, AffineMap.lineMap_apply_zero]; exact hA
    · have hAA' : A ≠ A' := by
        intro h
        rw [← h, sub_self] at hA'A
        rcases smul_eq_zero.mp hA'A.symm with h2 | h2
        · exact h0 (by linarith)
        · exact hv0 h2
      have hmid : AffineMap.lineMap A B s = midpoint ℝ A A' := by
        rw [hA', AffineMap.lineMap_apply, AffineMap.lineMap_apply, midpoint_eq_smul_add, invOf_eq_inv]
        simp only [vsub_eq_sub, vadd_eq_add]; module
      rw [hmid]; exact constructible_midpoint hA hA'c hAA'
  · have e : C -ᵥ AffineMap.lineMap A B s = (C - A) - s • (B - A) := by
      rw [AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; abel
    rw [e, vsub_eq_sub, inner_sub_left, real_inner_smul_left, hs, real_inner_self_eq_norm_sq]
    ring

end

/-!
## Propositions 13–15 and the porism to I.15

Heiberg's text (Teubner, 1883), stated in the plane `Pt` of `OldestOpen.Euclid.Basic`. Angles are Mathlib's
unoriented `∠` in radians, so "two right angles" is `π` and "four right angles" is `2 * π`.
-/

section

open EuclideanGeometry AffineSubspace Module
open scoped Real

/-- `euclid-i-prop-13`, *Elements* I.13. "If a straight line set up on a straight line make angles, it will make
either two right angles or angles equal to two right angles."

The straight line `ba` is set up on the straight line `cd` at `b`. It "makes angles" (two of them, `∠cba` and
`∠abd`), so `b` lies strictly between `c` and `d`, and `a` is off the line `cd`. Euclid's two cases are the
angles being equal (then each is right, Def. 10) and unequal (then together they equal two right angles); both
cases give the sum `π`, so the conclusion is the sum. `Prop13_disj` below checks the literal disjunction and
`Prop13_right_of_eq` the first case. Heiberg brackets one word of the proof (εὐθείᾳ), none of the enunciation; no
damaged text; no restoration. -/
def Prop13 : Prop :=
  ∀ a b c d : Pt, Sbtw ℝ c b d → a ∉ line[ℝ, c, d] → ∠ c b a + ∠ a b d = π

/-- `euclid-i-prop-14`, *Elements* I.14. "If with any straight line, and at a point on it, two straight lines not
lying on the same side make the adjacent angles equal to two right angles, the two straight lines will be in a
straight line with one another."

With the straight line `ab` (`a ≠ b`) and at the point `b` on it, the straight lines `bc`, `bd` lie on opposite
sides of the line `ab` (strictly: neither `c` nor `d` on it), and the adjacent angles `∠abc`, `∠abd` together
equal two right angles. Then `cb` and `bd` are in one straight line: `b` lies strictly between `c` and `d`. The
condition "not lying on the same side" is needed: `Prop14_needs_opposite_sides` shows the claim fails without
it. No damaged text; no restoration. -/
def Prop14 : Prop :=
  ∀ a b c d : Pt, a ≠ b → (line[ℝ, a, b]).SOppSide c d →
    ∠ a b c + ∠ a b d = π → Sbtw ℝ c b d

/-- `euclid-i-prop-15`, *Elements* I.15. "If two straight lines cut one another, they make the vertical angles
equal to one another."

The straight lines `ab`, `cd` cut one another at `e`, which lies strictly between `a` and `b` and strictly between
`c` and `d`, and the two lines are distinct. Both pairs of vertical angles are equal, as Euclid's proof states:
`∠aec = ∠deb` and `∠ceb = ∠aed`. The porism is the separate entry `Prop15Porism`. No damaged text; no
restoration. -/
def Prop15 : Prop :=
  ∀ a b c d e : Pt, Sbtw ℝ a e b → Sbtw ℝ c e d → line[ℝ, a, b] ≠ line[ℝ, c, d] →
    ∠ a e c = ∠ d e b ∧ ∠ c e b = ∠ a e d

/-- `euclid-i-prop-15-porism`, *Elements* I.15, porism. "From this it is manifest that, if two straight lines cut
one another, they will make the angles at the point of section equal to four right angles."

Heiberg brackets the whole porism (heading and sentence) as a suspected interpolation; it is formalized as the
edition prints it, inside the brackets. The straight lines `ab`, `cd` cut one another at `e` as in I.15; the four
angles at `e` are `∠aec`, `∠ceb`, `∠bed`, `∠dea`, and together they equal four right angles, `2 * π`. No damaged
text; no restoration. -/
def Prop15Porism : Prop :=
  ∀ a b c d e : Pt, Sbtw ℝ a e b → Sbtw ℝ c e d → line[ℝ, a, b] ≠ line[ℝ, c, d] →
    ∠ a e c + ∠ c e b + ∠ b e d + ∠ d e a = 2 * π

/-! #### I.13 -/

/-- I.13 without the side condition: any point `a` (on the line or not) makes angles at `b` summing to `π`. -/
theorem Prop13_of_sbtw (a b c d : Pt) (h : Sbtw ℝ c b d) : ∠ c b a + ∠ a b d = π := by
  have := angle_add_angle_eq_pi_of_angle_eq_pi a h.angle₁₂₃_eq_pi
  rwa [angle_comm a b c] at this

theorem Prop13_true : Prop13 := fun a b c d h _ => Prop13_of_sbtw a b c d h

/-- I.13 with Euclid's literal disjunction: either both angles are right, or together they equal two right
angles. -/
theorem Prop13_disj (a b c d : Pt) (h : Sbtw ℝ c b d) :
    (∠ c b a = π / 2 ∧ ∠ a b d = π / 2) ∨ ∠ c b a + ∠ a b d = π :=
  Or.inr (Prop13_of_sbtw a b c d h)

/-- Euclid's first case of I.13: if the two angles are equal, each is a right angle. -/
theorem Prop13_right_of_eq (a b c d : Pt) (h : Sbtw ℝ c b d) (heq : ∠ c b a = ∠ a b d) :
    ∠ c b a = π / 2 ∧ ∠ a b d = π / 2 := by
  have := Prop13_of_sbtw a b c d h
  constructor <;> linarith

/-! #### I.14 -/

theorem Prop14_true : Prop14 := by
  intro a b c d hab hopp hsum
  have : Fact (finrank ℝ Pt = 2) := ⟨by simp⟩
  -- any orientation of the plane will do; the statement is about unoriented angles
  have : Module.Oriented ℝ Pt (Fin 2) :=
    ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation⟩
  have ha : a ∈ line[ℝ, a, b] := left_mem_affineSpan_pair ℝ a b
  have hb : b ∈ line[ℝ, a, b] := right_mem_affineSpan_pair ℝ a b
  have hc : c ∉ line[ℝ, a, b] := hopp.left_notMem
  have hd : d ∉ line[ℝ, a, b] := hopp.right_notMem
  have hcb : c ≠ b := fun h => hc (h ▸ hb)
  have hdb : d ≠ b := fun h => hd (h ▸ hb)
  -- the oriented angles at `b` have opposite signs
  have hs := hopp.oangle_sign_eq_neg ha hb
  have hsc : (∡ a c b).sign = -(∡ a b c).sign := by
    rw [oangle_rotate_sign b a c, oangle_rotate_sign c b a, ← oangle_swap₁₃_sign a b c]
  have hsd : (∡ a d b).sign = -(∡ a b d).sign := by
    rw [oangle_rotate_sign b a d, oangle_rotate_sign d b a, ← oangle_swap₁₃_sign a b d]
  have hsign : (∡ a b d).sign = -(∡ a b c).sign := by
    rw [hsc, hsd, neg_inj] at hs
    exact hs
  have hnc : ¬ Collinear ℝ ({a, b, c} : Set Pt) := fun hcol =>
    hc (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)
  have hc0 : (∡ a b c).sign ≠ 0 := by
    rw [Ne, oangle_sign_eq_zero_iff_collinear]; exact hnc
  have hadd : ∡ c b d = -∡ a b c + ∡ a b d := by
    rw [← oangle_rev, oangle_add hcb hab hdb]
  rw [← oangle_eq_pi_iff_sbtw, hadd]
  rcases h : (∡ a b c).sign with _ | _ | _
  · exact absurd h hc0
  · -- sign −1
    rw [h] at hsign
    rw [oangle_eq_neg_angle_of_sign_eq_neg_one h, oangle_eq_angle_of_sign_eq_one (by simpa using hsign),
      neg_neg, ← Real.Angle.coe_add, hsum]
  · -- sign +1
    rw [h] at hsign
    rw [oangle_eq_angle_of_sign_eq_one h, oangle_eq_neg_angle_of_sign_eq_neg_one (by simpa using hsign),
      ← neg_add, ← Real.Angle.coe_add, hsum, Real.Angle.neg_coe_pi]

/-- The condition "not lying on the same side" cannot be dropped from I.14. With `a = (1, 0)`, `b = (0, 0)`,
`c = (1, 1)`, `d = (-1, 1)` (both `c` and `d` above the line `ab`), `∠abc = π / 4` and `∠abd = 3π / 4` sum to `π`,
yet `c`, `b`, `d` are not in one straight line. -/
theorem Prop14_needs_opposite_sides :
    ¬ ∀ a b c d : Pt, a ≠ b → c ∉ line[ℝ, a, b] → d ∉ line[ℝ, a, b] →
      ∠ a b c + ∠ a b d = π → Sbtw ℝ c b d := by
  intro h
  set e0 : Pt := EuclideanSpace.single 0 1 with he0
  set e1 : Pt := EuclideanSpace.single 1 1 with he1
  have h01 : inner ℝ e0 e1 = 0 := by rw [he0, EuclideanSpace.inner_single_left]; simp [he1]
  have nplus : ‖e0 + e1‖ = ‖e0 - e1‖ := by
    have hp := norm_add_sq_real e0 e1
    have hm := norm_sub_sq_real e0 e1
    rw [h01] at hp hm
    have : ‖e0 + e1‖ ^ 2 = ‖e0 - e1‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  have hang : InnerProductGeometry.angle e0 (e0 + e1) = InnerProductGeometry.angle e0 (e0 - e1) := by
    unfold InnerProductGeometry.angle
    rw [nplus, inner_add_right, inner_sub_right, h01, add_zero, sub_zero]
  have hsum : ∠ e0 0 (e0 + e1) + ∠ e0 0 (e1 - e0) = π := by
    unfold EuclideanGeometry.angle
    simp only [vsub_eq_sub, sub_zero]
    have : e1 - e0 = -(e0 - e1) := by abel
    rw [this, InnerProductGeometry.angle_neg_right, hang]
    ring
  have coord1 : ∀ p : Pt, p ∈ line[ℝ, e0, (0 : Pt)] → p 1 = 0 := by
    intro p hp
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
    obtain ⟨r, rfl⟩ := hp
    simp [AffineMap.lineMap_apply, he0]
  have hne : e0 ≠ 0 := by
    intro h; have := congrArg (· 0) h; simp [he0] at this
  have hc : e0 + e1 ∉ line[ℝ, e0, (0 : Pt)] := by
    intro hm; have := coord1 _ hm; simp [he0, he1] at this
  have hd : e1 - e0 ∉ line[ℝ, e0, (0 : Pt)] := by
    intro hm; have := coord1 _ hm; simp [he0, he1] at this
  obtain ⟨t, -, ht⟩ := (h e0 0 (e0 + e1) (e1 - e0) hne hc hd hsum).wbtw
  have := congrArg (· 1) ht
  simp [AffineMap.lineMap_apply, he0, he1] at this

/-! #### I.15 and its porism -/

theorem Prop15_true : Prop15 := by
  intro a b c d e hab hcd _
  have h1 := angle_eq_angle_of_angle_eq_pi_of_angle_eq_pi hab.angle₁₂₃_eq_pi hcd.angle₁₂₃_eq_pi
  have h2 := angle_eq_angle_of_angle_eq_pi_of_angle_eq_pi hcd.angle₁₂₃_eq_pi hab.symm.angle₁₂₃_eq_pi
  exact ⟨by rw [h1, angle_comm], by rw [h2, angle_comm]⟩

theorem Prop15Porism_true : Prop15Porism := by
  intro a b c d e hab _ _
  have h1 := angle_add_angle_eq_pi_of_angle_eq_pi c hab.angle₁₂₃_eq_pi
  have h2 := angle_add_angle_eq_pi_of_angle_eq_pi d hab.angle₁₂₃_eq_pi
  rw [angle_comm c e a] at h1
  rw [angle_comm d e b] at h2
  linarith

end

/-!
## Propositions 16–19

Heiberg's text (Teubner 1883), undamaged and without editorial brackets in these four enunciations. A triangle `ABC`
is three affinely independent points (shared convention, `OldestOpen.Euclid.Basic`); angles are Mathlib's unoriented
`∠` in radians, so "two right angles" is `π`. Each statement follows Euclid's own setting-out (ἔκθεσις), with the
lettering of his proof; since the points are universally quantified, relabelling covers every triangle and every
choice of side or angle.
-/

section

open EuclideanGeometry Real

/-- `euclid-i-prop-16`, *Elements* I.16. "In any triangle, if one of the sides be produced, the exterior angle is
greater than either of the interior and opposite angles."

Euclid's setting-out: triangle `ABC`, the side `BC` produced to `D` (`C` strictly between `B` and `D`); the exterior
angle `ACD` is greater than each of the interior and opposite angles `CBA` and `BAC`. Any other side, produced
beyond either end, is this statement with the vertices relabelled. -/
def Prop16 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → Sbtw ℝ B C D →
    ∠ C B A < ∠ A C D ∧ ∠ B A C < ∠ A C D

/-- `euclid-i-prop-17`, *Elements* I.17. "In any triangle two angles taken together in any manner are less than two
right angles."

"Taken together in any manner" (πάντῃ μεταλαμβανόμεναι) is every pair, and Euclid names all three: `ABC, BCA`;
`BAC, ACB`; `CAB, ABC`. Each pair sums to less than `π`. -/
def Prop17 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∠ A B C + ∠ B C A < π ∧ ∠ B A C + ∠ A C B < π ∧ ∠ C A B + ∠ A B C < π

/-- `euclid-i-prop-18`, *Elements* I.18. "In any triangle the greater side subtends the greater angle."

Euclid's setting-out: triangle `ABC` with side `AC` greater than `AB`; then the angle `ABC` (subtended by `AC`) is
greater than the angle `BCA` (subtended by `AB`). The datum is the greater side. -/
def Prop18 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B < dist A C → ∠ B C A < ∠ A B C

/-- `euclid-i-prop-19`, *Elements* I.19. "In any triangle the greater angle is subtended by the greater side."

The converse of I.18 (the Greek differs from I.18 only in word order, datum first; Heath's note on I.18). Euclid's
setting-out: triangle `ABC` with angle `ABC` greater than angle `BCA`; then the side `AC` is greater than `AB`. -/
def Prop19 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B C A < ∠ A B C → dist A B < dist A C

namespace Prop16to19Aux

/-- The three angles of a non-degenerate triangle are positive. -/
theorem angles_pos {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < ∠ B A C ∧ 0 < ∠ A B C ∧ 0 < ∠ A C B := by
  have h1 : ¬ Collinear ℝ ({A, B, C} : Set Pt) := affineIndependent_iff_not_collinear_set.mp h
  refine ⟨?_, angle_pos_of_not_collinear h1, ?_⟩
  · apply angle_pos_of_not_collinear
    rwa [Set.insert_comm]
  · apply angle_pos_of_not_collinear
    rwa [Set.pair_comm]

end Prop16to19Aux

open Prop16to19Aux

/-- I.16 holds: Mathlib's exterior angle theorem gives `∠ACD = ∠CAB + ∠ABC`, and both summands are positive. -/
theorem Prop16_true : Prop16 := by
  intro A B C D hT hBCD
  have hext := exterior_angle_eq_angle_add_angle (p₃ := A) D hBCD.symm
  obtain ⟨hA, hB, -⟩ := angles_pos hT
  have e1 := angle_comm C A B
  have e2 := angle_comm A B C
  constructor <;> linarith

/-- I.17 holds: the three angles sum to `π` and each is positive. -/
theorem Prop17_true : Prop17 := by
  intro A B C hT
  have hAB : A ≠ B := hT.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hsum := angle_add_angle_add_angle_eq_pi C hAB.symm
  obtain ⟨hA, hB, hC⟩ := angles_pos hT
  have e1 := angle_comm B A C
  have e2 := angle_comm A C B
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- I.18 holds: Mathlib's `angle_lt_iff_dist_lt` (law of sines and the isosceles theorem). -/
theorem Prop18_true : Prop18 := by
  intro A B C hT h
  rw [angle_comm B C A]
  exact (angle_lt_iff_dist_lt (affineIndependent_iff_not_collinear_set.mp hT)).mpr h

/-- I.19 holds: Mathlib's `dist_lt_of_angle_lt`. -/
theorem Prop19_true : Prop19 := by
  intro A B C hT h
  rw [angle_comm B C A] at h
  exact dist_lt_of_angle_lt (affineIndependent_iff_not_collinear_set.mp hT) h

end

/-!
## Propositions 20–23

Formalized from Heiberg's Greek (Teubner 1883), with Heath's English (1908) as a translation aid. The plane is `Pt`; a
triangle is three affinely independent points; angles are Mathlib's unoriented `∠` in radians. The two problems
(I.22, I.23) are stated with `Constructible` from `OldestOpen.Euclid.Basic`: the constructed points must be obtainable
with straightedge and compass from the given points, so neither is a bare existence statement.

All four propositions are proved here (`Prop2n_true`):
- I.20 is the strict triangle inequality (Mathlib's `dist_lt_dist_add_dist_iff`: equality forces collinearity);
- I.21 follows Euclid's proof: `BD` produced meets `AC` at `E`; then I.20 twice for the lengths and the exterior angle
  theorem (I.16, Mathlib's `exterior_angle_eq_angle_add_angle`) twice for the angles;
- I.22 follows Euclid's construction: the given lengths are transferred (I.2) and the two circles are shown to meet
  when each two lengths exceed the third; the necessity of the condition is I.20;
- I.23 follows Euclid's construction: on the ray `AB` the length `CE` is cut off at `G` (I.2, I.3), the triangle `AFG`
  with sides `CD`, `DE`, `CE` is built on `AG` (I.22), and its angle at `A` equals `DCE` by side-side-side (I.8).
-/

section

open EuclideanGeometry Real

/-- **euclid-i-prop-20** (*Elements* I.20). "παντὸς τριγώνου αἱ δύο πλευραὶ τῆς λοιπῆς μείζονές εἰσι πάντῃ
μεταλαμβανόμεναι." (In any triangle two sides taken together in any manner are greater than the remaining one.)

A triangle `ABC` is three affinely independent points (`Basic.lean`). "Taken together in any manner" (πάντῃ
μεταλαμβανόμεναι) is every pair, and Euclid names all three in his proof: `BA, AC` greater than `BC`; `AB, BC` greater
than `AC`; `BC, CA` greater than `AB`. "Greater" is strict; the non-strict version holds for any three points and is
not what Euclid proves. No damaged text, and no editorial brackets in Heiberg's enunciation. -/
def Prop20 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    dist B C < dist B A + dist A C ∧ dist A C < dist A B + dist B C ∧ dist A B < dist B C + dist C A

/-- **euclid-i-prop-21** (*Elements* I.21). "ἐὰν τριγώνου ἐπὶ μιᾶς τῶν πλευρῶν ἀπὸ τῶν περάτων δύο εὐθεῖαι ἐντὸς
συσταθῶσιν, αἱ συσταθεῖσαι τῶν λοιπῶν τοῦ τριγώνου δύο πλευρῶν ἐλάττονες μὲν ἔσονται, μείζονα δὲ γωνίαν
περιέξουσιν." (If on one of the sides of a triangle, from its extremities, there be constructed two straight lines
meeting within the triangle, the straight lines so constructed will be less than the remaining two sides of the
triangle, but will contain a greater angle.)

Euclid's setting-out: triangle `ABC`; on its side `BC`, from the ends `B` and `C`, the straight lines `BD` and `DC`,
put together at a point `D` within the triangle, that is, in the interior of the triangular region
`convexHull ℝ {A, B, C}`. Two conclusions, kept together as in the one sentence of the text (μὲν ... δὲ): `BD, DC`
taken together are less than `BA, AC` taken together (Euclid compares the sums), and the angle `BDC` they contain is
greater than the angle `BAC`. "Meeting" is Heath's addition (his note): the Greek says only ἐντὸς συσταθῶσιν, with
συνίστασθαι the word for constructing two straight lines to a point, as in I.7. No damaged text. -/
def Prop21 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → D ∈ interior (convexHull ℝ {A, B, C}) →
    dist B D + dist D C < dist B A + dist A C ∧ ∠ B A C < ∠ B D C

/-- **euclid-i-prop-22** (*Elements* I.22). "ἐκ τριῶν εὐθειῶν, αἵ εἰσιν ἴσαι τρισὶ ταῖς δοθείσαις [εὐθείαις],
τρίγωνον συστήσασθαι· δεῖ δὲ τὰς δύο τῆς λοιπῆς μείζονας εἶναι πάντῃ μεταλαμβανομένας [διὰ τὸ καὶ παντὸς τριγώνου
τὰς δύο πλευρὰς τῆς λοιπῆς μείζονας εἶναι πάντῃ μεταλαμβανομένας]." (Out of three straight lines, which are equal to
three given [straight lines], to construct a triangle; but it is necessary that two taken together in any manner be
greater than the remaining one [because in any triangle two sides taken together in any manner are greater than the
remaining one].)

The three given straight lines `A`, `B`, `C` are the segments `A₁A₂`, `B₁B₂`, `C₁C₂`. To construct a triangle out of
three straight lines equal to them is to find points `K`, `F`, `G` (Euclid's letters), each constructible from the six
given points, forming a triangle (affinely independent) with `KF = A`, `FG = B`, `GK = C`. The clause after the
semicolon is the διορισμός, the condition for the problem to be possible: each two of the given lines taken together
must be greater than the remaining one (Euclid's proof names `A, B > C`, `A, C > B`, `B, C > A`). "It is necessary"
makes the condition necessary, and the construction makes it sufficient, so the entry says the triangle can be
constructed exactly when the condition holds. (The condition makes each given line of positive length, so no separate
hypothesis says the given lines are genuine.)

Heiberg brackets "εὐθείαις" and the closing explanation "διὰ τὸ καὶ παντὸς τριγώνου ... μεταλαμβανομένας" (because in
any triangle two sides taken together in any manner are greater than the remaining one) as a gloss; Heath agrees
(omitted by Proclus and Campanus) and prints "[I. 20]" in its place. Heiberg prints "δεῖ δὲ" (but it is necessary);
Heath translates as if "δεῖ δή" (thus it is necessary). None of these changes the mathematics. No damaged text. -/
def Prop22 : Prop :=
  ∀ A₁ A₂ B₁ B₂ C₁ C₂ : Pt,
    (∃ K F G : Pt,
        Constructible {A₁, A₂, B₁, B₂, C₁, C₂} K ∧ Constructible {A₁, A₂, B₁, B₂, C₁, C₂} F ∧
        Constructible {A₁, A₂, B₁, B₂, C₁, C₂} G ∧ AffineIndependent ℝ ![K, F, G] ∧
        dist K F = dist A₁ A₂ ∧ dist F G = dist B₁ B₂ ∧ dist G K = dist C₁ C₂) ↔
      (dist C₁ C₂ < dist A₁ A₂ + dist B₁ B₂ ∧ dist B₁ B₂ < dist A₁ A₂ + dist C₁ C₂ ∧
        dist A₁ A₂ < dist B₁ B₂ + dist C₁ C₂)

/-- **euclid-i-prop-23** (*Elements* I.23). "πρὸς τῇ δοθείσῃ εὐθείᾳ καὶ τῷ πρὸς αὐτῇ σημείῳ τῇ δοθείσῃ γωνίᾳ
εὐθυγράμμῳ ἴσην γωνίαν εὐθύγραμμον συστήσασθαι." (On a given straight line and at a point on it to construct a
rectilineal angle equal to a given rectilineal angle.)

Euclid's setting-out: the given straight line `AB` (`A ≠ B`), the point `A` on it, and the given rectilineal angle
`DCE`: the straight lines `CD`, `CE` meeting at `C` and not lying in a straight line (Def. 8, 9), i.e. `D`, `C`, `E`
affinely independent. The constructed angle has its vertex at `A` and one arm along the given straight line, the ray
from `A` through `B`; its other arm is the ray from `A` through a point `F` constructible from the five given points.
`F ≠ A` is required: Mathlib's `∠ B A A` is `π / 2`, so without it a right given angle would be "copied" by `F = A`.
No damaged text. -/
def Prop23 : Prop :=
  ∀ A B C D E : Pt, A ≠ B → AffineIndependent ℝ ![D, C, E] →
    ∃ F : Pt, Constructible {A, B, C, D, E} F ∧ F ≠ A ∧ ∠ B A F = ∠ D C E

/-! #### Lemmas -/

namespace Prop20to23Aux

/-- The strict triangle inequality for three points not on a line. -/
theorem dist_lt_of_not_collinear {x y z : Pt} (h : ¬ Collinear ℝ ({x, y, z} : Set Pt)) :
    dist x z < dist x y + dist y z :=
  dist_lt_dist_add_dist_iff.mpr (fun hw => h hw.collinear)

/-- Non-collinearity of three points does not depend on their order. -/
theorem ncol_perm {x y z : Pt} (h : ¬ Collinear ℝ ({x, y, z} : Set Pt)) :
    ¬ Collinear ℝ ({y, x, z} : Set Pt) ∧ ¬ Collinear ℝ ({x, z, y} : Set Pt) ∧
      ¬ Collinear ℝ ({y, z, x} : Set Pt) ∧ ¬ Collinear ℝ ({z, x, y} : Set Pt) ∧
      ¬ Collinear ℝ ({z, y, x} : Set Pt) := by
  have e : ∀ s : Set Pt, s = {x, y, z} → ¬ Collinear ℝ s := fun s hs => hs ▸ h
  refine ⟨e _ ?_, e _ ?_, e _ ?_, e _ ?_, e _ ?_⟩ <;>
    ext p <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto

/-- If `P`, `Q`, `R` are not on a line, neither are `P`, `X`, `R` for any `X ≠ P` on the line `PQ`. -/
theorem not_collinear_of_mem_line {P Q R X : Pt} (h : ¬ Collinear ℝ ({P, Q, R} : Set Pt))
    (hX : X ∈ line[ℝ, P, Q]) (hXP : X ≠ P) : ¬ Collinear ℝ ({P, X, R} : Set Pt) := by
  intro hc
  have hR : R ∈ line[ℝ, P, X] :=
    hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hXP.symm
  have hle : line[ℝ, P, X] ≤ line[ℝ, P, Q] :=
    affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair _ _ _) hX
  exact h (collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair _ _ _)
    (right_mem_affineSpan_pair _ _ _) (hle hR))

/-- A point inside a triangle has positive barycentric coordinates (the triangle's vertices are an affine basis of
the plane, and Mathlib's `AffineBasis.interior_convexHull`). -/
theorem barycentric_of_mem_interior {A B C D : Pt} (hT : AffineIndependent ℝ ![A, B, C])
    (hD : D ∈ interior (convexHull ℝ {A, B, C})) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ D = α • A + β • B + γ • C := by
  have hspan : affineSpan ℝ (Set.range ![A, B, C]) = ⊤ := by
    rw [hT.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  let b : AffineBasis (Fin 3) ℝ Pt := ⟨![A, B, C], hT, hspan⟩
  have hb : ⇑b = ![A, B, C] := rfl
  have hrange : Set.range b = {A, B, C} := by
    rw [hb]
    ext x
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [← hrange, b.interior_convexHull] at hD
  have hsum := b.sum_coord_apply_eq_one D
  have hcomb := b.linear_combination_coord_eq_self D
  simp only [Fin.sum_univ_three, hb] at hsum hcomb
  refine ⟨b.coord 0 D, b.coord 1 D, b.coord 2 D, hD 0, hD 1, hD 2, hsum, ?_⟩
  simpa using hcomb.symm

/-- Three points whose mutual distances satisfy the strict triangle inequalities form a triangle. -/
theorem affineIndependent_of_dist_lt {K F G : Pt} (h1 : dist G K < dist K F + dist F G)
    (h2 : dist F G < dist K F + dist G K) (h3 : dist K F < dist F G + dist G K) :
    AffineIndependent ℝ ![K, F, G] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · have := h.dist_add_dist
    linarith [dist_comm K G, dist_comm F K, dist_comm G F]
  · have := h.dist_add_dist
    linarith [dist_comm K G, dist_comm F K, dist_comm G F]
  · have := h.dist_add_dist
    linarith [dist_comm K G, dist_comm F K, dist_comm G F]

/-- In the plane every vector has a nonzero vector perpendicular to it. -/
theorem exists_ne_zero_inner_eq_zero (v : Pt) : ∃ w : Pt, w ≠ 0 ∧ inner ℝ w v = 0 := by
  have h2 : Module.finrank ℝ Pt = 2 := finrank_euclideanSpace_fin
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  have hle : Module.finrank ℝ (ℝ ∙ v) ≤ 1 := by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [Submodule.span_zero_singleton, finrank_bot]; omega
    · rw [finrank_span_singleton hv]
  have hne : (ℝ ∙ v)ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨w, hw0, ?_⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
  rwa [real_inner_comm]

/-- In the plane, for every vector `v` and length `c ≥ 0` there is a vector of length `c` perpendicular to `v`. -/
theorem exists_inner_eq_zero_norm_eq (v : Pt) {c : ℝ} (hc : 0 ≤ c) :
    ∃ w : Pt, inner ℝ w v = 0 ∧ ‖w‖ = c := by
  obtain ⟨w₀, hw₀, hw₀v⟩ := exists_ne_zero_inner_eq_zero v
  have hn : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  refine ⟨(c / ‖w₀‖) • w₀, ?_, ?_⟩
  · rw [real_inner_smul_left, hw₀v, mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hc hn.le), div_mul_cancel₀ _ hn.ne']

/-- Two circles meet when the distance of their centres and their two radii satisfy the strict triangle
inequalities: the circle about `P` of radius `a` and the circle about `Q` of radius `c`. -/
theorem exists_dist_eq_dist_eq (P Q : Pt) {a c : ℝ} (h1 : dist P Q < a + c) (h2 : a < dist P Q + c)
    (h3 : c < dist P Q + a) : ∃ K : Pt, dist K P = a ∧ dist K Q = c := by
  have hb0 : 0 < dist P Q := by linarith
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hv : ‖Q - P‖ = dist P Q := by rw [dist_comm, dist_eq_norm]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (a ^ 2 + dist P Q ^ 2 - c ^ 2) / (2 * dist P Q) := ⟨_, rfl⟩
  have hy : 0 ≤ a ^ 2 - x ^ 2 := by
    have key : a ^ 2 - x ^ 2 = (c - a + dist P Q) * (c + a - dist P Q) *
        ((a + dist P Q - c) * (a + dist P Q + c)) / (4 * dist P Q ^ 2) := by
      rw [hx]; field_simp; ring
    rw [key]
    have : 0 < c - a + dist P Q := by linarith
    have : 0 < c + a - dist P Q := by linarith
    have : 0 < a + dist P Q - c := by linarith
    positivity
  obtain ⟨w, hw, hwn⟩ := exists_inner_eq_zero_norm_eq (Q - P) (Real.sqrt_nonneg (a ^ 2 - x ^ 2))
  have hw' : inner ℝ (Q - P) w = 0 := by rw [real_inner_comm, hw]
  refine ⟨P + (x / dist P Q) • (Q - P) + w, ?_, ?_⟩
  · rw [dist_eq_norm, show P + (x / dist P Q) • (Q - P) + w - P = (x / dist P Q) • (Q - P) + w by abel,
      ← sq_eq_sq₀ (norm_nonneg _) ha0.le, norm_add_sq_real, norm_smul, real_inner_smul_left, hw', hwn, hv,
      Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hy]
    field_simp
    ring
  · rw [dist_eq_norm, show P + (x / dist P Q) • (Q - P) + w - Q = (x / dist P Q - 1) • (Q - P) + w by module,
      ← sq_eq_sq₀ (norm_nonneg _) hc0.le, norm_add_sq_real, norm_smul, real_inner_smul_left, hw', hwn, hv,
      Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hy, hx]
    field_simp
    ring

/-- The two circles of I.1 (centre `A` through `B`, centre `B` through `A`) meet: an explicit common point, the apex
of the equilateral triangle on `AB`. -/
theorem exists_apex (A B : Pt) : ∃ C : Pt, dist C A = dist B A ∧ dist C B = dist A B := by
  set s : ℝ := √3 / 2 with hs
  have hs2 : s ^ 2 = 3 / 4 := by
    rw [hs, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨!₂[(A 0 + B 0) / 2 - s * (B 1 - A 1), (A 1 + B 1) / 2 + s * (B 0 - A 0)], ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    simp
    linear_combination ((B 1 - A 1) ^ 2 + (B 0 - A 0) ^ 2) * hs2
  · rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    simp
    linear_combination ((B 1 - A 1) ^ 2 + (B 0 - A 0) ^ 2) * hs2

/-- I.2 for constructed points: at a constructed point `A`, a straight line equal to a constructed straight line `BC`
can be placed (Euclid's construction, with the equilateral triangle of I.1 on `AB`). -/
theorem constructible_transfer {S : Set Pt} {A B C : Pt} (hA : Constructible S A) (hB : Constructible S B)
    (hC : Constructible S C) : ∃ L : Pt, Constructible S L ∧ dist A L = dist B C := by
  by_cases hAB : A = B
  · subst hAB
    exact ⟨C, hC, rfl⟩
  obtain ⟨D, hDA, hDB⟩ := exists_apex A B
  have hD : Constructible S D := .circleCircle hA hB hB hA hAB hDA hDB
  set d := dist A B with hd
  set r := dist B C with hr
  have hd0 : 0 < d := dist_pos.2 hAB
  have hr0 : 0 ≤ r := dist_nonneg
  have hDA' : dist D A = d := by rw [hDA, dist_comm]
  have hDneB : D ≠ B := by
    intro h; rw [h, dist_self] at hDB; linarith
  have hDneA : D ≠ A := by
    intro h; rw [h, dist_self] at hDA'; linarith
  set t : ℝ := 1 + r / d with ht
  -- `G` on `DB` produced beyond `B`, with `BG = BC`
  have hG : Constructible S (AffineMap.lineMap D B t) := by
    refine .lineCircle hD hB hB hC hDneB (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [dist_lineMap_right, hDB, ht, dist_comm C B, ← hr]
    rw [show (1 : ℝ) - (1 + r / d) = -(r / d) by ring, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    field_simp
  -- `L` on `DA` produced beyond `A`, with `DL = DG`
  have hL : Constructible S (AffineMap.lineMap D A t) := by
    refine .lineCircle hD hA hD hG hDneA (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [dist_lineMap_left, dist_lineMap_left, hDA', hDB]
  refine ⟨AffineMap.lineMap D A t, hL, ?_⟩
  rw [dist_comm, dist_lineMap_right, hDA', ht]
  rw [show (1 : ℝ) - (1 + r / d) = -(r / d) by ring, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  field_simp

/-- Euclid's construction in I.22: on a constructed straight line `PQ`, with two more constructed straight lines
`U₁V₁`, `U₃V₃` such that each two of the three lengths exceed the third, the point `K` with `KP = U₁V₁` and
`KQ = U₃V₃` is constructible (the lengths are transferred to `P` and `Q` by I.2, and `K` is where the two circles
meet). -/
theorem constructible_third_vertex {S : Set Pt} {P Q U₁ V₁ U₃ V₃ : Pt} (hP : Constructible S P)
    (hQ : Constructible S Q) (hU₁ : Constructible S U₁) (hV₁ : Constructible S V₁) (hU₃ : Constructible S U₃)
    (hV₃ : Constructible S V₃) (hPQ : P ≠ Q) (h1 : dist P Q < dist U₁ V₁ + dist U₃ V₃)
    (h2 : dist U₁ V₁ < dist P Q + dist U₃ V₃) (h3 : dist U₃ V₃ < dist P Q + dist U₁ V₁) :
    ∃ K : Pt, Constructible S K ∧ dist K P = dist U₁ V₁ ∧ dist K Q = dist U₃ V₃ := by
  obtain ⟨L₁, hL₁, hPL₁⟩ := constructible_transfer hP hU₁ hV₁
  obtain ⟨L₃, hL₃, hQL₃⟩ := constructible_transfer hQ hU₃ hV₃
  obtain ⟨K, hKP, hKQ⟩ := exists_dist_eq_dist_eq P Q h1 h2 h3
  refine ⟨K, .circleCircle hP hL₁ hQ hL₃ hPQ ?_ ?_, hKP, hKQ⟩
  · rw [hKP, dist_comm L₁ P, hPL₁]
  · rw [hKQ, dist_comm L₃ Q, hQL₃]

end Prop20to23Aux

open Prop20to23Aux

/-! #### Proofs -/

/-- I.20 holds: the strict triangle inequality, since equality would put the three points on a line. -/
theorem Prop20_true : Prop20 := by
  intro A B C hT
  have h := affineIndependent_iff_not_collinear_set.mp hT
  obtain ⟨hBAC, -, hBCA, -, -⟩ := ncol_perm h
  refine ⟨dist_lt_of_not_collinear hBAC, dist_lt_of_not_collinear h, ?_⟩
  have := dist_lt_of_not_collinear hBCA
  rwa [dist_comm B A] at this

/-- I.21 holds: Euclid's proof. `BD` produced meets `AC` at `E` (strictly between `A` and `C`, with `D` strictly
between `B` and `E`). Lengths: `BA + AE > BE` and `DE + EC > DC` (I.20), so `BA + AC > BE + EC > BD + DC`.
Angles: `∠BDC > ∠DEC = ∠BEC` and `∠BEC > ∠BAE = ∠BAC` (exterior angle, I.16). -/
theorem Prop21_true : Prop21 := by
  intro A B C D hT hD
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hDeq⟩ := barycentric_of_mem_interior hT hD
  have hABC := affineIndependent_iff_not_collinear_set.mp hT
  obtain ⟨-, hACB, -, hCAB, -⟩ := ncol_perm hABC
  have hAC : A ≠ C := hT.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  -- `E`: where `BD` produced meets `AC`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = γ / (α + γ) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; linarith
  obtain ⟨E, hE⟩ : ∃ E : Pt, E = AffineMap.lineMap A C t := ⟨_, rfl⟩
  have hAEC : Sbtw ℝ A E C := by rw [hE]; exact sbtw_lineMap_iff.mpr ⟨hAC, ht0, ht1⟩
  -- `A`, `E`, `B` are not on a line
  have hAEB : ¬ Collinear ℝ ({A, E, B} : Set Pt) :=
    not_collinear_of_mem_line hACB (by rw [hE]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      hAEC.ne_left
  obtain ⟨-, -, hEBA, hBAE, -⟩ := ncol_perm hAEB
  have hBE : B ≠ E := by
    intro h
    apply hAEB
    rw [← h]
    simp [collinear_pair]
  -- `D` lies on `BE`
  have hDBE : D = AffineMap.lineMap B E (α + γ) := by
    have hst : (α + γ) * t = γ := by rw [ht]; field_simp
    have hβ' : β = 1 - α - γ := by linarith
    rw [hDeq, hE]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    rw [show (α + γ) • (t • (C - A) + A - B) = ((α + γ) * t) • (C - A) + (α + γ) • A - (α + γ) • B by
      module, hst, hβ']
    module
  have hBDE : Sbtw ℝ B D E := by
    rw [hDBE]; exact sbtw_lineMap_iff.mpr ⟨hBE, by positivity, by linarith⟩
  -- `E`, `D`, `C` are not on a line
  have hCEB : ¬ Collinear ℝ ({C, E, B} : Set Pt) :=
    not_collinear_of_mem_line hCAB (by rw [hE]; exact AffineMap.lineMap_rev_mem_affineSpan_pair _ _ _)
      hAEC.ne_right
  obtain ⟨-, -, hEBC, -, -⟩ := ncol_perm hCEB
  have hEDC : ¬ Collinear ℝ ({E, D, C} : Set Pt) :=
    not_collinear_of_mem_line hEBC (by rw [hDBE]; exact AffineMap.lineMap_rev_mem_affineSpan_pair _ _ _)
      hBDE.ne_right
  obtain ⟨hDEC, -, hDCE, -, -⟩ := ncol_perm hEDC
  constructor
  · -- the two straight lines are less than the two sides
    have e1 := hBDE.wbtw.dist_add_dist
    have e2 := hAEC.wbtw.dist_add_dist
    have i1 := dist_lt_of_not_collinear hDEC
    have i2 := dist_lt_of_not_collinear hBAE
    linarith
  · -- but contain a greater angle
    have x1 := exterior_angle_eq_angle_add_angle (p₃ := C) B hBDE
    have x2 := exterior_angle_eq_angle_add_angle (p₃ := B) C hAEC.symm
    have r1 : ∠ C E D = ∠ C E B := by
      refine angle_smul_right_of_pos C (r := 1 - (α + γ)) (by linarith) ?_
      rw [hDBE, AffineMap.lineMap_vsub_right]
    have r2 : ∠ B A E = ∠ B A C := by
      refine angle_smul_right_of_pos B ht0 ?_
      rw [hE, AffineMap.lineMap_vsub_left]
    have p1 := angle_pos_of_not_collinear hDCE
    have p2 := angle_pos_of_not_collinear hEBA
    have c1 := angle_comm B D C
    have c2 := angle_comm C E B
    linarith

/-- I.22 holds. The condition is necessary by I.20. It is sufficient by Euclid's construction: the triangle is built
on the given straight line `B₁B₂` itself, its third vertex `K` being where the circle about `B₁` of radius `A` meets
the circle about `B₂` of radius `C` (both radii transferred by I.2). Euclid does not show that `K` lies off the line
`FG`, i.e. that the triangle is not degenerate; in the plane this follows from the strict inequalities
(`affineIndependent_of_dist_lt`). -/
theorem Prop22_true : Prop22 := by
  intro A₁ A₂ B₁ B₂ C₁ C₂
  constructor
  · rintro ⟨K, F, G, -, -, -, hT, hKF, hFG, hGK⟩
    obtain ⟨h1, h2, h3⟩ := Prop20_true K F G hT
    refine ⟨?_, ?_, ?_⟩ <;> linarith [dist_comm F K, dist_comm K G]
  · rintro ⟨h1, h2, h3⟩
    have hA₁ : Constructible {A₁, A₂, B₁, B₂, C₁, C₂} A₁ := .of_mem (by simp)
    have hA₂ : Constructible {A₁, A₂, B₁, B₂, C₁, C₂} A₂ := .of_mem (by simp)
    have hB₁ : Constructible {A₁, A₂, B₁, B₂, C₁, C₂} B₁ := .of_mem (by simp)
    have hB₂ : Constructible {A₁, A₂, B₁, B₂, C₁, C₂} B₂ := .of_mem (by simp)
    have hC₁ : Constructible {A₁, A₂, B₁, B₂, C₁, C₂} C₁ := .of_mem (by simp)
    have hC₂ : Constructible {A₁, A₂, B₁, B₂, C₁, C₂} C₂ := .of_mem (by simp)
    have hB : B₁ ≠ B₂ := dist_pos.mp (by linarith)
    obtain ⟨K, hK, hKF, hKG⟩ := constructible_third_vertex hB₁ hB₂ hA₁ hA₂ hC₁ hC₂ hB
      (by linarith) (by linarith) (by linarith)
    refine ⟨K, B₁, B₂, hK, hB₁, hB₂, affineIndependent_of_dist_lt ?_ ?_ ?_, hKF, rfl, ?_⟩
    · linarith [dist_comm B₂ K]
    · linarith [dist_comm B₂ K]
    · linarith [dist_comm B₂ K]
    · rw [dist_comm, hKG]

/-- I.23 holds: Euclid's construction. On the ray `AB` cut off `AG = CE` (the circle about `A` with radius `CE`,
transferred by I.2, meets the line `AB`); on `AG` build the triangle `AFG` with `AF = CD`, `GF = DE` (I.22, possible
by I.20 in the triangle `DCE`); then `∠FAG = ∠DCE` by side-side-side (I.8), and `∠BAF = ∠GAF` since `G` is on the
ray from `A` through `B`. -/
theorem Prop23_true : Prop23 := by
  intro A B C D E hAB hT
  have hDCE := affineIndependent_iff_not_collinear_set.mp hT
  obtain ⟨hCDE, -, hCED, -, -⟩ := ncol_perm hDCE
  have hCE : C ≠ E := hT.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hCD : C ≠ D := (hT.injective.ne (by decide : (0 : Fin 3) ≠ 1)).symm
  have hA : Constructible {A, B, C, D, E} A := .of_mem (by simp)
  have hB : Constructible {A, B, C, D, E} B := .of_mem (by simp)
  have hC : Constructible {A, B, C, D, E} C := .of_mem (by simp)
  have hD : Constructible {A, B, C, D, E} D := .of_mem (by simp)
  have hE : Constructible {A, B, C, D, E} E := .of_mem (by simp)
  obtain ⟨L, hL, hAL⟩ := constructible_transfer hA hC hE
  have hd0 : 0 < dist A B := dist_pos.2 hAB
  have he0 : 0 < dist C E := dist_pos.2 hCE
  -- `G` on the ray `AB` with `AG = CE`
  obtain ⟨G, hGdef⟩ : ∃ G : Pt, G = AffineMap.lineMap A B (dist C E / dist A B) := ⟨_, rfl⟩
  have hAG : dist A G = dist C E := by
    rw [hGdef, dist_comm, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hG : Constructible {A, B, C, D, E} G := by
    have hmem : G ∈ line[ℝ, A, B] := by rw [hGdef]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    refine .lineCircle hA hB hA hL hAB hmem ?_
    rw [dist_comm G A, hAG, dist_comm L A, hAL]
  have hAG' : A ≠ G := by
    intro h; rw [← h, dist_self] at hAG; linarith
  -- the triangle `AFG` with sides `CD`, `DE`, `CE`
  have i1 := dist_lt_of_not_collinear hCDE
  have i2 := dist_lt_of_not_collinear hCED
  have i3 := dist_lt_of_not_collinear hDCE
  obtain ⟨F, hF, hFA, hFG⟩ := constructible_third_vertex hA hG hC hD hD hE hAG'
    (by linarith) (by linarith [dist_comm E D]) (by linarith [dist_comm D C])
  refine ⟨F, hF, ?_, ?_⟩
  · intro h
    rw [h, dist_self] at hFA
    exact hCD (dist_eq_zero.mp hFA.symm)
  · have h1 : ∠ G A F = ∠ B A F :=
      angle_smul_left_of_pos F (p₄ := B) (r := dist C E / dist A B) (by positivity)
        (by rw [hGdef, AffineMap.lineMap_vsub_left])
    have hcong := side_side_side (a := A) (b := G) (c := F) (a' := C) (b' := E) (c' := D) hAG
      (by rw [dist_comm G F, hFG, dist_comm]) (by rw [hFA, dist_comm])
    have h2 := angle_eq_of_congruent hcong 1 0 2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h2
    rw [← h1, h2, angle_comm]

end

/-!
## Propositions 24–26

Heiberg's text (Teubner 1883). The enunciations are undamaged, so no restored text is formalized. Heiberg brackets
two sets of words as suspected interpolations (they are in the manuscripts): `ταῖς` before `δύο πλευραῖς` in I.24
and `ἑκατέραν ἑκατέρᾳ` ("respectively") in I.26. Both are kept here. Neither changes the mathematics, since the
setting-out of each proof pairs the sides in the same way. A triangle `ABC` is three affinely
independent points (shared convention, `OldestOpen.Euclid.Basic`); "two triangles" means both are non-degenerate.
Angles are Mathlib's unoriented `∠` in radians. Each statement follows Euclid's own setting-out (ἔκθεσις),
with the lettering of his proof (`Η` = `G`, `Θ` = `H` in Heath); since all points are universally quantified,
relabelling covers every pair of triangles and every choice of corresponding parts.
-/

section

open EuclideanGeometry Real

/-- `euclid-i-prop-24`, *Elements* I.24. "If two triangles have the two sides equal to two sides respectively, but
have the one of the angles contained by the equal straight lines greater than the other, they will also have the
base greater than the base."

Euclid's setting-out: triangles `ABC`, `DEF` with `AB = DE`, `AC = DF`, and the angle at `A` (`BAC`) greater than
the angle at `D` (`EDF`); then the base `BC` is greater than the base `EF`. Heiberg brackets `ταῖς` before
`δύο πλευραῖς` in the enunciation; the word is kept here and does not affect the statement. Euclid's proof treats
one position of the auxiliary point (Simson later added "let `DE` be the side not greater than `DF`"); the
enunciation, formalized here, covers every case. -/
def Prop24 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    dist A B = dist D E → dist A C = dist D F → ∠ E D F < ∠ B A C → dist E F < dist B C

/-- `euclid-i-prop-25`, *Elements* I.25. "If two triangles have the two sides equal to two sides respectively, but
have the base greater than the base, they will also have the one of the angles contained by the equal straight
lines greater than the other."

The converse of I.24. Euclid's setting-out: triangles `ABC`, `DEF` with `AB = DE`, `AC = DF`, and the base `BC`
greater than the base `EF`; then the angle `BAC` is greater than the angle `EDF`. The enunciation has no
bracketed or restored words. -/
def Prop25 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    dist A B = dist D E → dist A C = dist D F → dist E F < dist B C → ∠ E D F < ∠ B A C

/-- `euclid-i-prop-26`, *Elements* I.26. "If two triangles have the two angles equal to two angles respectively,
and one side equal to one side, namely, either the side adjoining the equal angles, or that subtending one of the
equal angles, they will also have the remaining sides equal to the remaining sides and the remaining angle to the
remaining angle."

Euclid's setting-out: triangles `ABC`, `DEF` with `∠ABC = ∠DEF` and `∠BCA = ∠EFD`, and one side equal to one side:
either the side adjoining the equal angles (`BC = EF`, angle-side-angle), or a side subtending one of the equal
angles. "One of the equal angles" may be either, so the subtending side is `AB = DE` (opposite `∠BCA`, Euclid's
second case) or `AC = DF` (opposite `∠ABC`); the three alternatives form one disjunctive hypothesis, as in the one
enunciation. Conclusion: the remaining sides are equal, each to its corresponding side (`AB = DE`, `AC = DF`,
`BC = EF`; the side given equal is listed too, which changes nothing), and the remaining angle `BAC` equals `EDF`.
Heiberg brackets `ἑκατέραν ἑκατέρᾳ` ("respectively") after "the remaining sides"; it is kept here, and the pairing
of corresponding sides is what Euclid's proof establishes in any case. The equality of the triangles (their areas)
is not in the enunciation, only in the proof via I.4, so it is not stated. -/
def Prop26 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    ∠ A B C = ∠ D E F → ∠ B C A = ∠ E F D →
    (dist B C = dist E F ∨ dist A B = dist D E ∨ dist A C = dist D F) →
    dist A B = dist D E ∧ dist A C = dist D F ∧ dist B C = dist E F ∧ ∠ B A C = ∠ E D F

/-- I.24 holds. By the law of cosines (Mathlib's `law_cos`), `BC² = AB² + AC² − 2·AB·AC·cos ∠BAC` and
`EF² = DE² + DF² − 2·DE·DF·cos ∠EDF`; the two sides agree, `AB·AC > 0`, and cosine is strictly decreasing on
`[0, π]`, so `BC² > EF²`. -/
theorem Prop24_true : Prop24 := by
  intro A B C D E F hT _ hAB hAC hang
  have hAB0 : A ≠ B := hT.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hAC0 : A ≠ C := hT.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h1 := law_cos B A C
  have h2 := law_cos E D F
  have hcos : cos (∠ B A C) < cos (∠ E D F) :=
    cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _) hang
  have hpos : 0 < dist A B * dist A C := mul_pos (dist_pos.mpr hAB0) (dist_pos.mpr hAC0)
  rw [dist_comm B A, dist_comm C A] at h1
  rw [dist_comm E D, dist_comm F D, ← hAB, ← hAC] at h2
  have hsq : dist E F * dist E F < dist B C * dist B C := by nlinarith
  exact (mul_self_lt_mul_self_iff dist_nonneg dist_nonneg).mpr hsq

/-- I.25 holds, by Euclid's own argument: if `∠BAC` equalled `∠EDF`, the bases would be equal (I.4, Mathlib's
`side_angle_side`); if it were less, the base `BC` would be less than `EF` (I.24, `Prop24_true`). -/
theorem Prop25_true : Prop25 := by
  intro A B C D E F hT hT' hAB hAC hbase
  rcases lt_trichotomy (∠ E D F) (∠ B A C) with h | h | h
  · exact h
  · exfalso
    have k := side_angle_side (a := B) (b := A) (c := C) (a' := E) (b' := D) (c' := F) h.symm
      (by rw [dist_comm, hAB, dist_comm]) hAC
    have hBC : dist B C = dist E F := by simpa using k.dist_eq 0 2
    linarith
  · exfalso
    have := Prop24_true D E F A B C hT' hT hAB.symm hAC.symm h
    linarith

/-- I.26 holds. Each case gives the three sides equal: angle-side-angle (Mathlib's `angle_side_angle`) when the
equal side is `BC`, angle-angle-side (`angle_angle_side`) when it is `AB` or `AC`. Then side-side-side
(`side_side_side`) gives a congruence, hence `∠BAC = ∠EDF` (`angle_eq_of_congruent`). -/
theorem Prop26_true : Prop26 := by
  intro A B C D E F hT _ hB hC hside
  have hcol : ¬ Collinear ℝ ({A, B, C} : Set Pt) := affineIndependent_iff_not_collinear_set.mp hT
  have hsides : dist A B = dist D E ∧ dist A C = dist D F ∧ dist B C = dist E F := by
    rcases hside with h | h | h
    · have k := angle_side_angle hcol hB h hC
      exact ⟨by simpa using k.dist_eq 0 1, by simpa using k.dist_eq 0 2, h⟩
    · have hcol' : ¬ Collinear ℝ ({A, C, B} : Set Pt) := by rwa [Set.pair_comm]
      have k := angle_angle_side (a' := D) (b' := F) (c' := E) hcol'
        (by rw [angle_comm, hC, angle_comm])
        (by rw [angle_comm, hB, angle_comm]) (by rw [dist_comm, h, dist_comm])
      exact ⟨h, by simpa using k.dist_eq 0 1, by simpa using k.dist_eq 2 1⟩
    · have k := angle_angle_side hcol hB hC (by rw [dist_comm, h, dist_comm])
      exact ⟨by simpa using k.dist_eq 0 1, h, by simpa using k.dist_eq 1 2⟩
  obtain ⟨h1, h2, h3⟩ := hsides
  have k := side_side_side h1 h3 (by rw [dist_comm, h2, dist_comm])
  exact ⟨h1, h2, h3, by simpa using angle_eq_of_congruent k 1 0 2⟩

end

/-!
## Propositions 27–30

Entries `euclid-i-prop-27`, `euclid-i-prop-28`, `euclid-i-prop-29`, `euclid-i-prop-30`, from Heiberg's critical
edition (Teubner 1883); no passage is damaged or restored, and no emendation is involved.

**Parallel.** Euclid's Def. 23: parallel straight lines are straight lines in the same plane which, produced
indefinitely in both directions, meet in neither direction. The straight lines are the full lines
`line[ℝ, A, B]` (with `A ≠ B`), so "produced indefinitely in both directions" is built in, and "meet in neither
direction" is `¬ ∃ P, P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D]`. This is Euclid's notion, not Mathlib's `∥`, which also
counts a line as parallel to itself; disjoint lines are automatically distinct.

**Angles** are Mathlib's unoriented `∠` in radians; "two right angles" is `π`. In every figure below the arms of each
angle are off the transversal, so each angle is a genuine rectilineal angle strictly between `0` and `π`.

The figures follow Euclid's setting-out (ἔκθεσις), whose letters the statements use. The transversal `EF` is
`line[ℝ, E, F]`; sides of it are Mathlib's `SSameSide` / `SOppSide`.
-/

section

open EuclideanGeometry Real

/-- **`euclid-i-prop-27`** (*Elements* I.27). ἐὰν εἰς δύο εὐθείας εὐθεῖα ἐμπίπτουσα τὰς ἐναλλὰξ γωνίας ἴσας
ἀλλήλαις ποιῇ, παράλληλοι ἔσονται ἀλλήλαις αἱ εὐθεῖαι. "If a straight line falling on two straight lines make the
alternate angles equal to one another, the straight lines will be parallel to one another."

Euclid's setting-out: the straight line `EF` falls on the straight lines `AB` (at `E`) and `CD` (at `F`), `E ≠ F`, and
makes the alternate angles `AEF`, `EFD` equal; "alternate" means `A` and `D` lie on opposite sides of `EF` (Proclus
357). Conclusion: `AB` and `CD`, produced indefinitely, never meet (Def. 23). -/
def Prop27 : Prop :=
  ∀ A B C D E F : Pt,
    A ≠ B → C ≠ D →
    E ∈ line[ℝ, A, B] → F ∈ line[ℝ, C, D] → E ≠ F →
    (line[ℝ, E, F]).SOppSide A D →
    ∠ A E F = ∠ E F D →
    ¬ ∃ P : Pt, P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D]

/-- **`euclid-i-prop-28`** (*Elements* I.28). ἐὰν εἰς δύο εὐθείας εὐθεῖα ἐμπίπτουσα τὴν ἐκτὸς γωνίαν τῇ ἐντὸς καὶ
ἀπεναντίον καὶ ἐπὶ τὰ αὐτὰ μέρη ἴσην ποιῇ ἢ τὰς ἐντὸς καὶ ἐπὶ τὰ αὐτὰ μέρη δυσὶν ὀρθαῖς ἴσας, παράλληλοι ἔσονται
ἀλλήλαις αἱ εὐθεῖαι. "If a straight line falling on two straight lines make the exterior angle equal to the interior
and opposite angle on the same side, or the interior angles on the same side equal to two right angles, the straight
lines will be parallel to one another."

Euclid's setting-out: the straight line `EF` falls on `AB` at `G` and on `CD` at `H`, with `G` between `E` and `H`
(so `EGB` is the exterior angle at `G`), and `B`, `D` on the same side of `EF`. The hypothesis is the disjunction
"(a) `∠EGB = ∠GHD` or (b) `∠BGH + ∠GHD` = two right angles". Conclusion: `AB` and `CD` never meet (Def. 23). -/
def Prop28 : Prop :=
  ∀ A B C D E F G H : Pt,
    A ≠ B → C ≠ D →
    G ∈ line[ℝ, A, B] → H ∈ line[ℝ, C, D] →
    G ∈ line[ℝ, E, F] → H ∈ line[ℝ, E, F] →
    Sbtw ℝ E G H →
    (line[ℝ, E, F]).SSameSide B D →
    (∠ E G B = ∠ G H D ∨ ∠ B G H + ∠ G H D = π) →
    ¬ ∃ P : Pt, P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D]

/-- **`euclid-i-prop-29`** (*Elements* I.29). ἡ εἰς τὰς παραλλήλους εὐθείας εὐθεῖα ἐμπίπτουσα τάς τε ἐναλλὰξ γωνίας
ἴσας ἀλλήλαις ποιεῖ καὶ τὴν ἐκτὸς τῇ ἐντὸς καὶ ἀπεναντίον ἴσην καὶ τὰς ἐντὸς καὶ ἐπὶ τὰ αὐτὰ μέρη δυσὶν ὀρθαῖς ἴσας.
"A straight line falling on parallel straight lines makes the alternate angles equal to one another, the exterior
angle equal to the interior and opposite angle, and the interior angles on the same side equal to two right angles."

Euclid's setting-out: `AB`, `CD` are parallel (Def. 23: they never meet), and the straight line `EF` falls on them,
meeting `AB` at `G` and `CD` at `H`, with `G` between `E` and `H`, `A` and `C` on one side of `EF`, `B` and `D` on the
other. Conclusion, as a conjunction: (a) `∠AGH = ∠GHD`; (b) `∠EGB = ∠GHD`; (c) `∠BGH + ∠GHD` = two right angles. -/
def Prop29 : Prop :=
  ∀ A B C D E F G H : Pt,
    A ≠ B → C ≠ D →
    (¬ ∃ P : Pt, P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D]) →
    G ∈ line[ℝ, A, B] → H ∈ line[ℝ, C, D] →
    G ∈ line[ℝ, E, F] → H ∈ line[ℝ, E, F] →
    Sbtw ℝ E G H →
    (line[ℝ, E, F]).SSameSide A C → (line[ℝ, E, F]).SSameSide B D →
    (line[ℝ, E, F]).SOppSide A B →
    ∠ A G H = ∠ G H D ∧ ∠ E G B = ∠ G H D ∧ ∠ B G H + ∠ G H D = π

/-- **`euclid-i-prop-30`** (*Elements* I.30). αἱ τῇ αὐτῇ εὐθείᾳ παράλληλοι καὶ ἀλλήλαις εἰσὶ παράλληλοι.
"Straight lines parallel to the same straight line are also parallel to one another."

Euclid's setting-out: each of `AB`, `CD` is parallel to `EF` (Def. 23: never meets it). The plural "straight lines"
means two distinct lines (`AB ≠ CD`); the conclusion is that `AB` and `CD` never meet (Def. 23). Plane geometry: all
lines lie in the plane `Pt`. -/
def Prop30 : Prop :=
  ∀ A B C D E F : Pt,
    A ≠ B → C ≠ D → E ≠ F →
    (¬ ∃ P : Pt, P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, E, F]) →
    (¬ ∃ P : Pt, P ∈ line[ℝ, C, D] ∧ P ∈ line[ℝ, E, F]) →
    line[ℝ, A, B] ≠ line[ℝ, C, D] →
    ¬ ∃ P : Pt, P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D]

/-! ### Proofs -/

/-- A point `P` of a line through two distinct points `G ≠ X` of that line is `t • (X -ᵥ G) +ᵥ G`. -/
private lemma exists_smul_of_mem_line {A B G X P : Pt} (hG : G ∈ line[ℝ, A, B])
    (hX : X ∈ line[ℝ, A, B]) (hP : P ∈ line[ℝ, A, B]) (hGX : G ≠ X) :
    ∃ t : ℝ, P = t • (X -ᵥ G) +ᵥ G := by
  have hc : Collinear ℝ ({G, X, P} : Set Pt) := collinear_triple_of_mem_affineSpan_pair hG hX hP
  have hP' : P ∈ line[ℝ, G, X] :=
    hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hGX
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hP'
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

/-- If `P = t • (X -ᵥ G) +ᵥ G` lies in `s`, where `G ∈ s` and `X ∉ s`, then `t = 0`. -/
private lemma eq_zero_of_mem {s : AffineSubspace ℝ Pt} {G X P : Pt} {t : ℝ} (hG : G ∈ s) (hX : X ∉ s)
    (hP : P ∈ s) (hPt : P = t • (X -ᵥ G) +ᵥ G) : t = 0 := by
  by_contra ht
  apply hX
  have hX' : X = t⁻¹ • (P -ᵥ G) +ᵥ G := by
    rw [hPt, vadd_vsub, smul_smul, inv_mul_cancel₀ ht, one_smul, vsub_vadd]
  rw [hX']
  exact s.smul_vsub_vadd_mem _ hP hG hG

private lemma angle_left_pos {G X H : Pt} {t : ℝ} (ht : 0 < t) :
    ∠ (t • (X -ᵥ G) +ᵥ G) G H = ∠ X G H := by
  unfold EuclideanGeometry.angle
  rw [vadd_vsub]
  exact InnerProductGeometry.angle_smul_left_of_pos _ _ ht

private lemma angle_left_neg {G X H : Pt} {t : ℝ} (ht : t < 0) :
    ∠ (t • (X -ᵥ G) +ᵥ G) G H = π - ∠ X G H := by
  unfold EuclideanGeometry.angle
  rw [vadd_vsub, InnerProductGeometry.angle_smul_left_of_neg _ _ ht,
    InnerProductGeometry.angle_neg_left]

private lemma angle_right_pos {G H Y : Pt} {u : ℝ} (hu : 0 < u) :
    ∠ G H (u • (Y -ᵥ H) +ᵥ H) = ∠ G H Y := by
  unfold EuclideanGeometry.angle
  rw [vadd_vsub]
  exact InnerProductGeometry.angle_smul_right_of_pos _ _ hu

private lemma angle_right_neg {G H Y : Pt} {u : ℝ} (hu : u < 0) :
    ∠ G H (u • (Y -ᵥ H) +ᵥ H) = π - ∠ G H Y := by
  unfold EuclideanGeometry.angle
  rw [vadd_vsub, InnerProductGeometry.angle_smul_right_of_neg _ _ hu,
    InnerProductGeometry.angle_neg_right]

/-- A triangle `PGH` (with `P` off the line `s ⊇ GH`) cannot have angles at `G` and `H` summing to two right
angles (I.17, via the angle sum I.32). -/
private lemma tri_false {s : AffineSubspace ℝ Pt} {G H P : Pt} (hG : G ∈ s) (hH : H ∈ s) (hGH : G ≠ H)
    (hP : P ∉ s) (h : ∠ P G H + ∠ G H P = π) : False := by
  have hGP : G ≠ P := fun e => hP (e ▸ hG)
  have hsum := angle_add_angle_add_angle_eq_pi H hGP
  have h0 : ∠ H P G = 0 := by linarith
  have hc := collinear_of_angle_eq_zero h0
  have hP' : P ∈ line[ℝ, G, H] := hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hGH
  exact hP (affineSpan_pair_le_of_mem_of_mem hG hH hP')

/-- The core of I.27–28: if `X`, `Y` are on the same side of a line `s` through `G ≠ H` and the interior angles
`XGH`, `GHY` sum to two right angles, then the lines `GX` and `HY` have no common point `P`. -/
private lemma core {s : AffineSubspace ℝ Pt} {G H X Y P : Pt} (hG : G ∈ s) (hH : H ∈ s) (hGH : G ≠ H)
    (hXY : s.SSameSide X Y) (hang : ∠ X G H + ∠ G H Y = π) {t u : ℝ}
    (hP1 : P = t • (X -ᵥ G) +ᵥ G) (hP2 : P = u • (Y -ᵥ H) +ᵥ H) : False := by
  have hX : X ∉ s := hXY.left_notMem
  have hY : Y ∉ s := hXY.right_notMem
  have hPs : P ∉ s := by
    intro hP
    have ht := eq_zero_of_mem hG hX hP hP1
    have hu := eq_zero_of_mem hH hY hP hP2
    rw [ht, zero_smul, zero_vadd] at hP1
    rw [hu, zero_smul, zero_vadd] at hP2
    exact hGH (hP1.symm.trans hP2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_vadd] at hP2
    exact hPs (hP2 ▸ hH)
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hPX : s.SOppSide P X := by
      rw [hP1]; exact AffineSubspace.sOppSide_smul_vsub_vadd_left hX hG hG ht
    rcases lt_or_gt_of_ne hu0 with hu | hu
    · have h1 : ∠ P G H = π - ∠ X G H := by rw [hP1]; exact angle_left_neg ht
      have h2 : ∠ G H P = π - ∠ G H Y := by rw [hP2]; exact angle_right_neg hu
      exact tri_false hG hH hGH hPs (by rw [h1, h2]; linarith)
    · have hPY : s.SSameSide P Y := by
        rw [hP2]; exact AffineSubspace.sSameSide_smul_vsub_vadd_left hY hH hH hu
      exact hPX.not_sSameSide (hPY.trans hXY.symm)
  · rw [ht, zero_smul, zero_vadd] at hP1
    exact hPs (hP1 ▸ hG)
  · have hPX : s.SSameSide P X := by
      rw [hP1]; exact AffineSubspace.sSameSide_smul_vsub_vadd_left hX hG hG ht
    rcases lt_or_gt_of_ne hu0 with hu | hu
    · have hPY : s.SOppSide P Y := by
        rw [hP2]; exact AffineSubspace.sOppSide_smul_vsub_vadd_left hY hH hH hu
      exact (hPX.trans hXY).not_sOppSide hPY
    · have h1 : ∠ P G H = ∠ X G H := by rw [hP1]; exact angle_left_pos ht
      have h2 : ∠ G H P = ∠ G H Y := by rw [hP2]; exact angle_right_pos hu
      exact tri_false hG hH hGH hPs (by rw [h1, h2]; exact hang)

/-- Two lines of the plane that never meet have the same direction. -/
private lemma direction_eq_of_disjoint {A B C D : Pt} (hAB : A ≠ B) (hCD : C ≠ D)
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

/-- I.27 is true (Euclid's proof: I.16). -/
theorem Prop27_true : Prop27 := by
  intro A B C D E F hAB hCD hE hF hEF hside hang ⟨P, hP1, hP2⟩
  have hEs : E ∈ line[ℝ, E, F] := left_mem_affineSpan_pair ℝ E F
  have hFs : F ∈ line[ℝ, E, F] := right_mem_affineSpan_pair ℝ E F
  have hA : A ∉ line[ℝ, E, F] := hside.left_notMem
  have hD : D ∉ line[ℝ, E, F] := hside.right_notMem
  have hEA : E ≠ A := fun h => hA (h ▸ hEs)
  have hFD : F ≠ D := fun h => hD (h ▸ hFs)
  obtain ⟨t, ht⟩ := exists_smul_of_mem_line hE (left_mem_affineSpan_pair ℝ A B) hP1 hEA
  obtain ⟨u, hu⟩ := exists_smul_of_mem_line hF (right_mem_affineSpan_pair ℝ C D) hP2 hFD
  -- `X` is `A` reflected in `E`, so that `XEF` and `EFD` are interior angles on the same side.
  obtain ⟨X, hXdef⟩ : ∃ X : Pt, X = (-1 : ℝ) • (A -ᵥ E) +ᵥ E := ⟨_, rfl⟩
  have hXA : (line[ℝ, E, F]).SOppSide X A := by
    rw [hXdef]; exact AffineSubspace.sOppSide_smul_vsub_vadd_left hA hEs hEs (by norm_num)
  have hXD : (line[ℝ, E, F]).SSameSide X D := hXA.trans hside
  have hXang : ∠ X E F = π - ∠ A E F := by rw [hXdef]; exact angle_left_neg (by norm_num)
  have hP' : P = (-t) • (X -ᵥ E) +ᵥ E := by
    rw [ht, hXdef, vadd_vsub, smul_smul, neg_mul_neg, mul_one]
  exact core hEs hFs hEF hXD (by rw [hXang, hang]; ring) hP' hu

/-- I.28 is true (Euclid's proof: I.15, I.13, I.27). -/
theorem Prop28_true : Prop28 := by
  intro A B C D E F G H hAB hCD hG hH hGs hHs hEGH hside hcond ⟨P, hP1, hP2⟩
  have hGH : G ≠ H := hEGH.ne_right
  have hB : B ∉ line[ℝ, E, F] := hside.left_notMem
  have hD : D ∉ line[ℝ, E, F] := hside.right_notMem
  have hGB : G ≠ B := fun h => hB (h ▸ hGs)
  have hHD : H ≠ D := fun h => hD (h ▸ hHs)
  have hsum : ∠ B G H + ∠ G H D = π := by
    rcases hcond with h | h
    · have h1 := angle_add_angle_eq_pi_of_angle_eq_pi B hEGH.angle₁₂₃_eq_pi
      rw [angle_comm B G E, h] at h1
      linarith
    · exact h
  obtain ⟨t, ht⟩ := exists_smul_of_mem_line hG (right_mem_affineSpan_pair ℝ A B) hP1 hGB
  obtain ⟨u, hu⟩ := exists_smul_of_mem_line hH (right_mem_affineSpan_pair ℝ C D) hP2 hHD
  exact core hGs hHs hGH hside hsum ht hu

/-- I.29 is true (Euclid's proof: Post. 5, I.13, I.15). -/
theorem Prop29_true : Prop29 := by
  intro A B C D E F G H hAB hCD hpar hG hH hGs hHs hEGH _hAC hBD hABs
  have hB : B ∉ line[ℝ, E, F] := hBD.left_notMem
  have hD : D ∉ line[ℝ, E, F] := hBD.right_notMem
  have hA : A ∉ line[ℝ, E, F] := hABs.left_notMem
  have hGB : G ≠ B := fun h => hB (h ▸ hGs)
  -- The parallels have the same direction, so `D -ᵥ H = c • (B -ᵥ G)`, with `c > 0` as `B`, `D` are on one side.
  have hdir := direction_eq_of_disjoint hAB hCD hpar
  have hmem : (D -ᵥ H) +ᵥ G ∈ line[ℝ, A, B] := by
    apply AffineSubspace.vadd_mem_of_mem_direction _ hG
    rw [hdir]; exact AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ C D) hH
  obtain ⟨c, hc⟩ := exists_smul_of_mem_line hG (right_mem_affineSpan_pair ℝ A B) hmem hGB
  have hDH : D -ᵥ H = c • (B -ᵥ G) := by
    have := congrArg (· -ᵥ G) hc
    simpa using this
  have hDeq : D = c • (B -ᵥ G) +ᵥ H := by rw [← hDH, vsub_vadd]
  have hcpos : 0 < c := by
    rcases lt_trichotomy c 0 with h | h | h
    · exfalso
      have hopp : (line[ℝ, E, F]).SOppSide D B := by
        rw [hDeq]; exact AffineSubspace.sOppSide_smul_vsub_vadd_left hB hGs hHs h
      exact hBD.symm.not_sOppSide hopp
    · exfalso
      apply hD
      rw [hDeq, h, zero_smul, zero_vadd]
      exact hHs
    · exact h
  -- (c): the interior angles on the same side make two right angles.
  have hint : ∠ G H D = π - ∠ B G H := by
    unfold EuclideanGeometry.angle
    rw [hDH, InnerProductGeometry.angle_smul_right_of_pos _ _ hcpos, ← neg_vsub_eq_vsub_rev H G,
      InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_comm (H -ᵥ G)]
  -- (b): the exterior angle `EGB` is the supplement of `BGH` (I.13).
  have hext : ∠ E G B = π - ∠ B G H := by
    have h1 := angle_add_angle_eq_pi_of_angle_eq_pi B hEGH.angle₁₂₃_eq_pi
    rw [angle_comm B G E] at h1
    linarith
  -- (a): `A` is on the other side of `G` from `B`, so `AGH` is also the supplement of `BGH`.
  obtain ⟨r, hr⟩ := exists_smul_of_mem_line hG (right_mem_affineSpan_pair ℝ A B)
    (left_mem_affineSpan_pair ℝ A B) hGB
  have hrneg : r < 0 := by
    rcases lt_trichotomy r 0 with h | h | h
    · exact h
    · exfalso
      apply hA
      rw [hr, h, zero_smul, zero_vadd]
      exact hGs
    · exfalso
      have hsame : (line[ℝ, E, F]).SSameSide A B := by
        rw [hr]; exact AffineSubspace.sSameSide_smul_vsub_vadd_left hB hGs hGs h
      exact hABs.not_sSameSide hsame
  have halt : ∠ A G H = π - ∠ B G H := by rw [hr]; exact angle_left_neg hrneg
  refine ⟨?_, ?_, ?_⟩
  · rw [halt, hint]
  · rw [hext, hint]
  · rw [hint]; ring

/-- I.30 is true (Euclid's proof: I.29, I.27; Proclus supplies the case Euclid omits). -/
theorem Prop30_true : Prop30 := by
  intro A B C D E F hAB hCD hEF h1 h2 hne ⟨P, hP1, hP2⟩
  have d1 := direction_eq_of_disjoint hAB hEF h1
  have d2 := direction_eq_of_disjoint hCD hEF h2
  exact hne (AffineSubspace.ext_of_direction_eq (d1.trans d2.symm) ⟨P, hP1, hP2⟩)

end

/-!
## Propositions 31–34

Heiberg's text (Teubner, 1883), with Heath's translation (1908) as an aid.

Conventions: the plane is `Pt`; "parallel" is Euclid's Def. 23 (two straight lines in one plane that do not meet
however far they are produced), so a line is never parallel to itself. Mathlib's `l₁ ∥ l₂` also counts a line as
parallel to itself, so wherever Euclid's distinctness is not already forced by the other hypotheses, it is stated
with `≠` beside `∥`. In the plane, two distinct lines with `∥` are exactly two lines that never meet.
-/

section

open EuclideanGeometry Real Affine

/-- **euclid-i-prop-31** (Elements I.31, construction).
"Through a given point to draw a straight line parallel to a given straight line."
(διὰ τοῦ δοθέντος σημείου τῇ δοθείσῃ εὐθείᾳ παράλληλον εὐθεῖαν γραμμὴν ἀγαγεῖν.)

Given the point `A` and the straight line `BC` (`B ≠ C`), with `A` not on `BC` (Euclid's construction joins `A` to a
point `D` of `BC`; if `A` were on `BC` no line through `A` would be parallel to `BC` in Euclid's sense), there is a
point `E ≠ A`, obtainable with straightedge and compass from `A, B, C`, such that the line `AE` is parallel to `BC`
and distinct from it. Text not damaged. -/
def Prop31 : Prop :=
  ∀ A B C : Pt, B ≠ C → A ∉ line[ℝ, B, C] →
    ∃ E : Pt, Constructible {A, B, C} E ∧ E ≠ A ∧
      line[ℝ, A, E] ∥ line[ℝ, B, C] ∧ line[ℝ, A, E] ≠ line[ℝ, B, C]

/-- **euclid-i-prop-32** (Elements I.32).
"In any triangle, if one of the sides be produced, the exterior angle is equal to the two interior and opposite
angles, and the three interior angles of the triangle are equal to two right angles."

Triangle `ABC` (affinely independent), side `BC` produced beyond `C` to `D` (`Sbtw ℝ B C D`):
(a) `∠ACD = ∠CAB + ∠ABC`; (b) `∠ABC + ∠BCA + ∠CAB = π` (two right angles). Text not damaged. -/
def Prop32 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → Sbtw ℝ B C D →
    ∠ A C D = ∠ C A B + ∠ A B C ∧ ∠ A B C + ∠ B C A + ∠ C A B = π

/-- **euclid-i-prop-33** (Elements I.33).
"The straight lines joining equal and parallel straight lines on the same sides (ἐπὶ τὰ αὐτὰ μέρη) are themselves
also equal and parallel."

`AB` and `CD` are straight lines (`A ≠ B`, `C ≠ D`) that are parallel in Euclid's sense (`∥` and distinct) and equal
(`dist A B = dist C D`); `AC` and `BD` join them on the same sides, read as: `B` and `D` lie strictly on the same side
of the joining line `AC` (equivalently, the joining segments `AC`, `BD` do not cross). Conclusion: `AC = BD` in length,
and `AC`, `BD` are parallel and distinct. Text not damaged; Heath's bracketed words are his own. -/
def Prop33 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ D →
    line[ℝ, A, B] ∥ line[ℝ, C, D] → line[ℝ, A, B] ≠ line[ℝ, C, D] →
    dist A B = dist C D →
    (line[ℝ, A, C]).SSameSide B D →
    dist A C = dist B D ∧ line[ℝ, A, C] ∥ line[ℝ, B, D] ∧ line[ℝ, A, C] ≠ line[ℝ, B, D]

/-- **euclid-i-prop-34** (Elements I.34).
"In parallelogrammic areas the opposite sides and angles are equal to one another, and the diameter bisects the
areas."

Euclid's lettering: parallelogram `ACDB` (vertices in that order), so `AB ∥ CD` and `AC ∥ BD`, with diameter `BC`.
Non-degeneracy: `A, B, C` are affinely independent (this already makes the parallel sides distinct lines, as
Euclid's Def. 23 requires). Conclusions: opposite sides `AB = CD`, `AC = BD`; opposite angles `∠BAC = ∠CDB`,
`∠ABD = ∠ACD`; and the diameter `BC` bisects the area: each of the triangles `ABC`, `DCB` has half the area of the
parallelogram `ACDB` (areas of convex hulls). Text not damaged. -/
def Prop34 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] →
    line[ℝ, A, B] ∥ line[ℝ, C, D] → line[ℝ, A, C] ∥ line[ℝ, B, D] →
    dist A B = dist C D ∧ dist A C = dist B D ∧
    ∠ B A C = ∠ C D B ∧ ∠ A B D = ∠ A C D ∧
    area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {A, C, D, B}) / 2 ∧
    area (convexHull ℝ {D, C, B}) = area (convexHull ℝ {A, C, D, B}) / 2

/-! ### Proofs -/

/-- I.31: reflect `A` in `B` to get `Z`, then reflect `Z` in `C` to get `E = A + 2 (C - B)`. Each reflection is the
second intersection of a line through two obtained points with a circle about an obtained point (Postulates 1–3). -/
theorem Prop31_true : Prop31 := by
  intro A B C hBC hA
  have hAB : A ≠ B := by
    rintro rfl; exact hA (left_mem_affineSpan_pair ℝ A C)
  obtain ⟨Z, hZdef⟩ : ∃ Z : Pt, Z = AffineMap.lineMap A B (2:ℝ) := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : Pt, E = AffineMap.lineMap Z C (2:ℝ) := ⟨_, rfl⟩
  have hZv : Z = (2:ℝ) • B - A := by
    rw [hZdef, AffineMap.lineMap_apply_module]; module
  have hEv : E = (2:ℝ) • C - (2:ℝ) • B + A := by
    rw [hEdef, AffineMap.lineMap_apply_module, hZv]; module
  have hZC : Z ≠ C := by
    intro h
    apply hA
    have hA' : A = AffineMap.lineMap C B (2:ℝ) := by
      rw [AffineMap.lineMap_apply_module]
      rw [hZv] at h
      linear_combination (norm := module) -h
    rw [hA', Set.pair_comm]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hZc : Constructible {A, B, C} Z :=
    Constructible.lineCircle (a := A) (b := B) (c := B) (r := A)
      (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp)) hAB
      (hZdef ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      (by rw [hZdef, dist_lineMap_right]; norm_num)
  have hEc : Constructible {A, B, C} E :=
    Constructible.lineCircle (a := Z) (b := C) (c := C) (r := Z)
      hZc (.base (by simp)) (.base (by simp)) hZc hZC
      (hEdef ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      (by rw [hEdef, dist_lineMap_right]; norm_num)
  have hvec : A -ᵥ E = (2:ℝ) • (B -ᵥ C) := by
    rw [hEv]; simp only [vsub_eq_sub]; module
  have hEA : E ≠ A := by
    intro h
    have h0 : (2:ℝ) • (B -ᵥ C) = 0 := by rw [← hvec, h, vsub_self]
    rw [smul_eq_zero] at h0
    rcases h0 with h2 | h2
    · norm_num at h2
    · exact hBC (vsub_eq_zero_iff_eq.mp h2)
  have hpar : line[ℝ, A, E] ∥ line[ℝ, B, C] := by
    rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair, hvec]
    exact Submodule.span_singleton_smul_eq (two_ne_zero.isUnit) _
  have hne : line[ℝ, A, E] ≠ line[ℝ, B, C] := by
    intro h; apply hA; rw [← h]; exact left_mem_affineSpan_pair ℝ A E
  exact ⟨E, hEc, hEA, hpar, hne⟩

/-- I.32, from Mathlib's angle sum of a triangle and the supplementary angles at `C`. -/
theorem Prop32_true : Prop32 := by
  intro A B C D hT hBCD
  have hBA : B ≠ A := by
    intro h
    have := hT.injective.ne (show (1 : Fin 3) ≠ 0 by decide)
    simp [h] at this
  have hsum := angle_add_angle_add_angle_eq_pi C hBA
  have hext := angle_add_angle_eq_pi_of_angle_eq_pi A hBCD.angle₁₂₃_eq_pi
  have hc : ∠ B C A = ∠ A C B := angle_comm _ _ _
  constructor <;> linarith

/-- I.33. -/
theorem Prop33_true : Prop33 := by
  intro A B C D hAB _hCD hpar _hne hdist hside
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair] at hpar
  have hmem : C -ᵥ D ∈ ℝ ∙ (A -ᵥ B) := hpar ▸ Submodule.mem_span_singleton_self _
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  simp only [vsub_eq_sub] at ht
  rw [dist_eq_norm, dist_eq_norm, ← ht, norm_smul, Real.norm_eq_abs] at hdist
  have hn : ‖A - B‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]; exact hAB
  have ht1 : |t| = 1 := by
    have h1 : (|t| - 1) * ‖A - B‖ = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · exact absurd h hn
  rcases (abs_eq zero_le_one).mp ht1 with rfl | rfl
  · -- `t = 1`: `C - A = D - B`
    have hv : A - C = B - D := by linear_combination (norm := module) ht
    refine ⟨by rw [dist_eq_norm, dist_eq_norm, hv], ?_, ?_⟩
    · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair,
        vsub_eq_sub, vsub_eq_sub, hv]
    · intro h
      apply hside.left_notMem
      rw [h]; exact left_mem_affineSpan_pair ℝ B D
  · -- `t = -1` would put the midpoint of `BD` on `AC`, against "on the same sides"
    exfalso
    have hmid : midpoint ℝ B D = midpoint ℝ A C := by
      rw [midpoint_eq_smul_add, midpoint_eq_smul_add]
      congr 1
      linear_combination (norm := module) ht
    have hm : midpoint ℝ B D ∈ line[ℝ, A, C] := by
      rw [hmid]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    exact hside.not_wOppSide (AffineSubspace.wOppSide_iff_exists_wbtw.mpr ⟨_, hm, wbtw_midpoint ℝ B D⟩)

/-- Barycentric coordinates with respect to a triangle `ABC` in the plane. -/
private theorem bary (A B C : Pt) (hT : AffineIndependent ℝ ![A, B, C]) :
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
private theorem null_zero_set (α : Pt →ᵃ[ℝ] ℝ) (A : Pt) (hA : α A = 1) :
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
private theorem affine_reflect (f : Pt →ᵃ[ℝ] ℝ) (B C x : Pt) : f (B + C - x) = f B + f C - f x := by
  have : B + C - x = (C -ᵥ x) +ᵥ B := by simp [vsub_eq_sub, vadd_eq_add]; abel
  rw [this, AffineMap.map_vadd, AffineMap.linear_apply_vsub]
  simp; ring

/-- Apply an affine function to a vector relation `r • (p - q) = u - v`. -/
private theorem affine_rel (f : Pt →ᵃ[ℝ] ℝ) (r : ℝ) (p q u v : Pt) (h : r • (p -ᵥ q) = u -ᵥ v) :
    r * (f p - f q) = f u - f v := by
  have := congrArg f.linear h
  rw [map_smul, AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub] at this
  simpa using this

/-- I.34. The fourth vertex is forced to be `D = B + C - A`; the point reflection in the midpoint of the diameter
`BC` swaps the two triangles, and the barycentric coordinates of `ABC` show that the two triangles fill the
parallelogram and overlap only along `BC`. -/
theorem Prop34_true : Prop34 := by
  intro A B C D hT hp1 hp2
  obtain ⟨α, β, γ, ⟨hαA, hαB, hαC⟩, ⟨hβA, hβB, hβC⟩, ⟨hγA, hγB, hγC⟩, hsum, hT1⟩ := bary A B C hT
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair] at hp1 hp2
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hp1 ▸ Submodule.mem_span_singleton_self (C -ᵥ D))
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hp2 ▸ Submodule.mem_span_singleton_self (B -ᵥ D))
  -- the coordinates force `s = 1`
  have e1 := affine_rel β s _ _ _ _ hs
  have e2 := affine_rel β t _ _ _ _ ht
  rw [hβA, hβB, hβC] at e1 e2
  have hs1 : s = 1 := by linarith
  subst hs1
  have hD : D = B + C - A := by
    simp only [vsub_eq_sub, one_smul] at hs
    linear_combination (norm := module) hs
  subst hD
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
  · rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
  · unfold EuclideanGeometry.angle
    rw [← InnerProductGeometry.angle_neg_neg]
    congr 1 <;> simp only [vsub_eq_sub] <;> abel
  · unfold EuclideanGeometry.angle
    have h1 : A -ᵥ B = -(B -ᵥ A) := (neg_vsub_eq_vsub_rev B A).symm
    have h2 : B + C - A -ᵥ B = C -ᵥ A := by simp only [vsub_eq_sub]; abel
    have h3 : A -ᵥ C = -(C -ᵥ A) := (neg_vsub_eq_vsub_rev C A).symm
    have h4 : B + C - A -ᵥ C = B -ᵥ A := by simp only [vsub_eq_sub]; abel
    rw [h1, h2, h3, h4, InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_neg_left,
      InnerProductGeometry.angle_comm]
  · -- areas: name the three figures
    obtain ⟨T1, hT1def⟩ : ∃ T : Set Pt, T = convexHull ℝ {A, B, C} := ⟨_, rfl⟩
    obtain ⟨T2, hT2def⟩ : ∃ T : Set Pt, T = convexHull ℝ {B + C - A, C, B} := ⟨_, rfl⟩
    obtain ⟨P, hPdef⟩ : ∃ T : Set Pt, T = convexHull ℝ {A, C, B + C - A, B} := ⟨_, rfl⟩
    rw [← hT1def, ← hT2def, ← hPdef]
    rw [← hT1def] at hT1
    -- the point reflection in the midpoint of the diameter `BC`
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
    have hvol : MeasureTheory.volume T2 = MeasureTheory.volume T1 := by
      rw [hT2, MeasureTheory.Measure.addHaar_image_homothety]
      simp
    -- coordinates of reflected points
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
    have hU := MeasureTheory.measure_union_add_inter T1 hT2meas (μ := MeasureTheory.volume)
    rw [hinter, add_zero, ← hP, hvol] at hU
    unfold area
    rw [hU, hvol, ENNReal.toReal_add hT1fin hT1fin]
    constructor <;> ring

end

/-!
## Propositions 35–38: parallelograms and triangles in the same parallels

Entries `euclid-i-prop-35` … `euclid-i-prop-38`. Text: Heiberg's critical edition (Teubner 1883), so the
reading is `edited`; Heath (1908) is used as a translation aid. None of the four enunciations is damaged or
emended.

Conventions used for all four statements.

* **Equal figures.** From I.35 on Euclid calls figures "equal" (ἴσα) when they have equal content, not when they
  are congruent. The figure is the closed region, `convexHull ℝ {vertices}`, and "equal" is equality of
  `area` (Lebesgue measure) from `OldestOpen.Euclid.Basic`.
* **Parallelogram `ABCD`** (vertices in this order, I.34 "παραλληλόγραμμον χωρίον"): a quadrilateral whose
  opposite sides lie on parallel lines, `line[ℝ, A, B] ∥ line[ℝ, D, C]` and `line[ℝ, A, D] ∥ line[ℝ, B, C]`,
  with the non-degeneracy Euclid's figure takes for granted: `A, B, C` are affinely independent. (These
  hypotheses force `D = A + (C - B)`, so the vertices really are a parallelogram in this order.)
* **"In the same parallels"** (ἐν ταῖς αὐταῖς παραλλήλοις): the bases lie on one line, `line[ℝ, B, C]`, and the
  sides (or vertices) opposite them lie on one line `ℓ` parallel to it. Mathlib's `∥` also counts a line as
  parallel to itself, so `ℓ ≠ line[ℝ, B, C]` is stated as well (Def. 23: parallels never meet). With the
  non-degeneracy hypotheses this inequality already follows, so it does not narrow the statement.
* **All positions.** Euclid's proof of I.35 treats only the case in which the opposite sides `AD`, `EF` have no
  point in common; the statements below cover every position of the second figure along `ℓ`, and in I.36, I.38
  every position (and either direction) of the second base along the line of the bases.

The proofs do not follow Euclid's cut-and-paste argument. Each one exhibits an affine map of the plane with
linear part of determinant `1` (a shear along `BC`, followed by a translation) that carries the first figure's
vertices onto the second's; such a map carries convex hulls to convex hulls and preserves Lebesgue measure
(`MeasureTheory.Measure.addHaar_image_linearMap`).
-/

section

open EuclideanGeometry Affine

/-! #### Auxiliary lemmas (private to I.35–I.38) -/

private lemma b03_indep {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    LinearIndependent ℝ ![C - B, A - B] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [affineIndependent_iff_not_collinear_set] at h
  by_contra hne
  apply h
  rw [collinear_iff_of_mem (p₀ := B) (by simp)]
  by_cases ht : t = 0
  · have hs : s ≠ 0 := by tauto
    subst ht
    simp only [zero_smul, add_zero, smul_eq_zero] at hst
    rcases hst with h1 | h1
    · exact absurd h1 hs
    · refine ⟨A - B, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [sub_eq_zero.mp h1]⟩
  · refine ⟨C - B, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨-s / t, ?_⟩
      have h2 : t • (p - B) = -(s • (C - B)) := eq_neg_of_add_eq_zero_right hst
      have h3 : p - B = (-s / t) • (C - B) := by
        calc p - B = t⁻¹ • (t • (p - B)) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = _ := by rw [h2, smul_neg, smul_smul, ← neg_smul, neg_div, div_eq_inv_mul]
      rw [vadd_eq_add, ← h3]; abel
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private lemma b03_det_basis (b : Module.Basis (Fin 2) ℝ Pt) (t : ℝ) :
    LinearMap.det (b.constr ℝ ![b 0, b 1 + t • b 0]) = 1 := by
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private lemma b03_shear {u v : Pt} (hli : LinearIndependent ℝ ![u, v]) (t : ℝ) :
    ∃ L : Pt →ₗ[ℝ] Pt, LinearMap.det L = 1 ∧ L u = u ∧ L v = v + t • u := by
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ Pt := by simp
  set b := basisOfLinearIndependentOfCardEqFinrank hli hcard with hbdef
  have h0 : b 0 = u := by simp [hbdef]
  have h1 : b 1 = v := by simp [hbdef]
  refine ⟨b.constr ℝ ![b 0, b 1 + t • b 0], b03_det_basis b t, ?_, ?_⟩
  · have := b.constr_basis ℝ ![b 0, b 1 + t • b 0] 0
    rw [h0] at this; simpa [h0] using this
  · have := b.constr_basis ℝ ![b 0, b 1 + t • b 0] 1
    rw [h1] at this; simpa [h0, h1] using this

private def b03_aff (L : Pt →ₗ[ℝ] Pt) (B P : Pt) : Pt →ᵃ[ℝ] Pt where
  toFun x := L (x - B) + P
  linear := L
  map_vadd' p v := by
    simp only [vadd_eq_add]
    rw [add_sub_assoc, map_add]; abel

private lemma b03_aff_apply (L : Pt →ₗ[ℝ] Pt) (B P x : Pt) : b03_aff L B P x = L (x - B) + P := rfl

private lemma b03_area_aff (L : Pt →ₗ[ℝ] Pt) (hL : LinearMap.det L = 1) (B P : Pt) (s : Set Pt) :
    area (b03_aff L B P '' s) = area s := by
  have : ⇑(b03_aff L B P) = (fun y => y + (P - L B)) ∘ L := by
    funext x; simp [b03_aff_apply, map_sub]; abel
  rw [this, Set.image_comp, area, Set.image_add_right, MeasureTheory.measure_preimage_add_right,
    MeasureTheory.Measure.addHaar_image_linearMap, hL]
  simp [area]

private lemma b03_dir {ℓ : AffineSubspace ℝ Pt} {B C P Q : Pt} (hℓ : ℓ ∥ line[ℝ, B, C])
    (hP : P ∈ ℓ) (hQ : Q ∈ ℓ) : ∃ t : ℝ, Q - P = t • (C - B) := by
  have hmem : Q -ᵥ P ∈ ℓ.direction := AffineSubspace.vsub_mem_direction hQ hP
  rw [hℓ.direction_eq, direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  refine ⟨-a, ?_⟩
  rw [← vsub_eq_sub, ← ha, vsub_eq_sub, neg_smul, ← smul_neg, neg_sub]

private lemma b03_para {A B C D : Pt} (h : AffineIndependent ℝ ![A, B, C])
    (h1 : line[ℝ, A, B] ∥ line[ℝ, D, C]) (h2 : line[ℝ, A, D] ∥ line[ℝ, B, C]) : D = A + (C - B) := by
  have e1 := h1.direction_eq
  have e2 := h2.direction_eq
  simp only [direction_affineSpan, vectorSpan_pair, vsub_eq_sub] at e1 e2
  have m1 : D - C ∈ ℝ ∙ (A - B) := by rw [e1]; exact Submodule.mem_span_singleton_self _
  have m2 : A - D ∈ ℝ ∙ (B - C) := by rw [← e2]; exact Submodule.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp m1
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp m2
  have key := (LinearIndependent.pair_iff.mp (b03_indep h)) (s - 1) (1 - r)
    (by linear_combination (norm := module) -hs - hr)
  have hs1 : s = 1 := by linarith [key.1]
  subst hs1
  rw [one_smul] at hs
  linear_combination (norm := module) hs

private lemma b03_combo {L : Pt →ₗ[ℝ] Pt} {u v : Pt} {t : ℝ} (hLu : L u = u) (hLv : L v = v + t • u)
    (B P x : Pt) (a c : ℝ) (hx : x = B + a • u + c • v) :
    b03_aff L B P x = P + (a + c * t) • u + c • v := by
  rw [b03_aff_apply, hx, show B + a • u + c • v - B = a • u + c • v by abel, map_add, map_smul,
    map_smul, hLu, hLv]
  module

private lemma b03_set4 {a b c d a' b' c' d' : Pt} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') : ({a, b, c, d} : Set Pt) = {a', b', c', d'} := by
  subst ha hb hc hd; rfl

private lemma b03_set4_rev {a b c d a' b' c' d' : Pt} (ha : a = d') (hb : b = c') (hc : c = b')
    (hd : d = a') : ({a, b, c, d} : Set Pt) = {a', b', c', d'} := by
  subst ha hb hc hd; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma b03_set3 {a b c a' b' c' : Pt} (ha : a = a') (hb : b = b') (hc : c = c') :
    ({a, b, c} : Set Pt) = {a', b', c'} := by
  subst ha hb hc; rfl

private lemma b03_set3_swap {a b c a' b' c' : Pt} (ha : a = a') (hb : b = c') (hc : c = b') :
    ({a, b, c} : Set Pt) = {a', b', c'} := by
  subst ha hb hc; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- If `G - F = k • (C - B)` and `dist F G = dist B C` with `B ≠ C`, then `k = 1` or `k = -1`. -/
private lemma b03_unit {B C F G : Pt} {k : ℝ} (hCB : C - B ≠ 0) (hk : G - F = k • (C - B))
    (hdist : dist B C = dist F G) : k = 1 ∨ k = -1 := by
  rw [dist_eq_norm, dist_eq_norm, ← norm_neg (F - G), neg_sub, hk, norm_smul, Real.norm_eq_abs,
    ← norm_neg (B - C), neg_sub] at hdist
  have h0 : ‖C - B‖ ≠ 0 := norm_ne_zero_iff.mpr hCB
  have hk1 : |k| = 1 := mul_right_cancel₀ h0 (by rw [one_mul]; exact hdist.symm)
  exact (abs_eq zero_le_one).mp hk1

/-! #### The four enunciations -/

/-- **euclid-i-prop-35** (*Elements* I.35; Heiberg vol. I, Prop. 35, enunciation).

τὰ παραλληλόγραμμα τὰ ἐπὶ τῆς αὐτῆς βάσεως ὄντα καὶ ἐν ταῖς αὐταῖς παραλλήλοις ἴσα ἀλλήλοις ἐστίν.
"Parallelograms which are on the same base and in the same parallels are equal to one another." (Heath)

Euclid's lettering: parallelograms `ABCD` and `EBCF` on the common base `BC`, in the parallels `AF`, `BC`; so
`A, D, E, F` lie on one line `ℓ` parallel to (and distinct from) line `BC`. Conclusion: equal area. Text
undamaged, no emendation. Euclid's proof covers only the case where `AD` and `EF` do not overlap; the statement
here covers every position. -/
def Prop35 : Prop :=
  ∀ (A B C D E F : Pt) (ℓ : AffineSubspace ℝ Pt),
    -- `ABCD` is a parallelogram
    AffineIndependent ℝ ![A, B, C] → line[ℝ, A, B] ∥ line[ℝ, D, C] → line[ℝ, A, D] ∥ line[ℝ, B, C] →
    -- `EBCF` is a parallelogram (on the same base `BC`)
    AffineIndependent ℝ ![E, B, C] → line[ℝ, E, B] ∥ line[ℝ, F, C] → line[ℝ, E, F] ∥ line[ℝ, B, C] →
    -- in the same parallels: `A, D, E, F` on one line `ℓ` parallel to `BC`
    ℓ ∥ line[ℝ, B, C] → ℓ ≠ line[ℝ, B, C] → A ∈ ℓ → D ∈ ℓ → E ∈ ℓ → F ∈ ℓ →
    area (convexHull ℝ {A, B, C, D}) = area (convexHull ℝ {E, B, C, F})

/-- **euclid-i-prop-36** (*Elements* I.36; Heiberg vol. I, Prop. 36, enunciation).

τὰ παραλληλόγραμμα τὰ ἐπὶ ἴσων βάσεων ὄντα καὶ ἐν ταῖς αὐταῖς παραλλήλοις ἴσα ἀλλήλοις ἐστίν.
"Parallelograms which are on equal bases and in the same parallels are equal to one another." (Heath)

Euclid's lettering: parallelograms `ABCD` and `EFGH` on equal bases `BC`, `FG`, in the parallels `AH`, `BG`; so
`B, C, F, G` lie on one line and `A, D, E, H` on one line `ℓ` parallel to (and distinct from) it. Conclusion:
equal area. Text undamaged, no emendation (Heiberg brackets a clause of the proof, not of the enunciation). -/
def Prop36 : Prop :=
  ∀ (A B C D E F G H : Pt) (ℓ : AffineSubspace ℝ Pt),
    -- `ABCD` is a parallelogram
    AffineIndependent ℝ ![A, B, C] → line[ℝ, A, B] ∥ line[ℝ, D, C] → line[ℝ, A, D] ∥ line[ℝ, B, C] →
    -- `EFGH` is a parallelogram
    AffineIndependent ℝ ![E, F, G] → line[ℝ, E, F] ∥ line[ℝ, H, G] → line[ℝ, E, H] ∥ line[ℝ, F, G] →
    -- on equal bases `BC`, `FG`
    dist B C = dist F G →
    -- in the same parallels: the bases on line `BC`, the opposite sides on one line `ℓ` parallel to it
    F ∈ line[ℝ, B, C] → G ∈ line[ℝ, B, C] →
    ℓ ∥ line[ℝ, B, C] → ℓ ≠ line[ℝ, B, C] → A ∈ ℓ → D ∈ ℓ → E ∈ ℓ → H ∈ ℓ →
    area (convexHull ℝ {A, B, C, D}) = area (convexHull ℝ {E, F, G, H})

/-- **euclid-i-prop-37** (*Elements* I.37; Heiberg vol. I, Prop. 37, enunciation).

τὰ τρίγωνα τὰ ἐπὶ τῆς αὐτῆς βάσεως ὄντα καὶ ἐν ταῖς αὐταῖς παραλλήλοις ἴσα ἀλλήλοις ἐστίν.
"Triangles which are on the same base and in the same parallels are equal to one another." (Heath)

Euclid's lettering: triangles `ABC` and `DBC` on the common base `BC`, in the parallels `AD`, `BC`; so `A` and
`D` lie on one line `ℓ` parallel to (and distinct from) line `BC`. Conclusion: equal area. Text undamaged, no
emendation (the words "the halves of equal things are equal", bracketed by Heiberg, belong to the proof). -/
def Prop37 : Prop :=
  ∀ (A B C D : Pt) (ℓ : AffineSubspace ℝ Pt),
    -- two triangles `ABC`, `DBC` on the same base `BC`
    AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, B, C] →
    -- in the same parallels: `A`, `D` on one line `ℓ` parallel to `BC`
    ℓ ∥ line[ℝ, B, C] → ℓ ≠ line[ℝ, B, C] → A ∈ ℓ → D ∈ ℓ →
    area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {D, B, C})

/-- **euclid-i-prop-38** (*Elements* I.38; Heiberg vol. I, Prop. 38, enunciation).

τὰ τρίγωνα τὰ ἐπὶ ἴσων βάσεων ὄντα καὶ ἐν ταῖς αὐταῖς παραλλήλοις ἴσα ἀλλήλοις ἐστίν.
"Triangles which are on equal bases and in the same parallels are equal to one another." (Heath)

Euclid's lettering: triangles `ABC` and `DEF` on equal bases `BC`, `EF`, in the parallels `BF`, `AD`; so
`B, C, E, F` lie on one line and `A`, `D` on one line `ℓ` parallel to (and distinct from) it. Conclusion: equal
area. Text undamaged, no emendation (Heiberg brackets "the halves of equal things are equal" in the proof). -/
def Prop38 : Prop :=
  ∀ (A B C D E F : Pt) (ℓ : AffineSubspace ℝ Pt),
    -- two triangles `ABC`, `DEF`
    AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    -- on equal bases `BC`, `EF`
    dist B C = dist E F →
    -- in the same parallels: the bases on line `BC`, the vertices `A`, `D` on one line `ℓ` parallel to it
    E ∈ line[ℝ, B, C] → F ∈ line[ℝ, B, C] →
    ℓ ∥ line[ℝ, B, C] → ℓ ≠ line[ℝ, B, C] → A ∈ ℓ → D ∈ ℓ →
    area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {D, E, F})

/-! #### Non-triviality check

The conclusions compare genuine positive areas: `area` of a non-degenerate triangle (and so of a parallelogram,
which contains one) is positive and finite. -/

/-- Sanity check: a genuine triangle has positive, finite area. -/
private lemma b03_area_pos {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < area (convexHull ℝ {A, B, C}) := by
  have hfin : ({A, B, C} : Set Pt).Finite := by simp
  have htop : affineSpan ℝ ({A, B, C} : Set Pt) = ⊤ := by
    have := (h.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
    simp_rw [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] at this
    exact this
  have hint : (interior (convexHull ℝ ({A, B, C} : Set Pt))).Nonempty := by
    rw [(convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top, affineSpan_convexHull, htop]
  have hpos := MeasureTheory.Measure.measure_pos_of_nonempty_interior
    (μ := (MeasureTheory.volume : MeasureTheory.Measure Pt)) hint
  have hlt := (hfin.isCompact_convexHull ℝ).measure_lt_top
    (μ := (MeasureTheory.volume : MeasureTheory.Measure Pt))
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

/-! #### Settlement: all four are true -/

theorem Prop35_true : Prop35 := by
  intro A B C D E F ℓ hABC hAB hAD hEBC hEB hEF hℓ _ hA _ hE _
  obtain ⟨t, ht⟩ := b03_dir hℓ hA hE
  have hD' := b03_para hABC hAB hAD
  have hF' := b03_para hEBC hEB hEF
  obtain ⟨L, hdet, hLu, hLv⟩ := b03_shear (b03_indep hABC) t
  rw [← b03_area_aff L hdet B B, AffineMap.image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton]
  refine congrArg (fun s : Set Pt => area (convexHull ℝ s)) ?_
  apply b03_set4
  · rw [b03_combo hLu hLv B B A 0 1 (by module)]; linear_combination (norm := module) -ht
  · rw [b03_combo hLu hLv B B B 0 0 (by module)]; module
  · rw [b03_combo hLu hLv B B C 1 0 (by module)]; module
  · rw [b03_combo hLu hLv B B D 1 1 (by rw [hD']; module), hF']
    linear_combination (norm := module) -ht

theorem Prop36_true : Prop36 := by
  intro A B C D E F G H ℓ hABC hAB hAD hEFG hEF hEH hdist hFl hGl hℓ _ hA _ hE _
  have hli := b03_indep hABC
  have hCB : C - B ≠ 0 := by simpa using hli.ne_zero 0
  have hBl : B ∈ line[ℝ, B, C] := left_mem_affineSpan_pair ℝ B C
  obtain ⟨k, hk⟩ := b03_dir (AffineSubspace.Parallel.refl _) hFl hGl
  obtain ⟨t1, ht1⟩ := b03_dir hℓ hA hE
  obtain ⟨t2, ht2⟩ := b03_dir (AffineSubspace.Parallel.refl _) hBl hFl
  have hD' := b03_para hABC hAB hAD
  have hH' := b03_para hEFG hEF hEH
  obtain ⟨L, hdet, hLu, hLv⟩ := b03_shear hli (t1 - t2)
  rcases b03_unit hCB hk hdist with rfl | rfl
  · -- the two bases point the same way: map B ↦ F, C ↦ G, A ↦ E, D ↦ H
    rw [← b03_area_aff L hdet B F, AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    refine congrArg (fun s : Set Pt => area (convexHull ℝ s)) ?_
    apply b03_set4
    · rw [b03_combo hLu hLv B F A 0 1 (by module)]
      linear_combination (norm := module) ht2 - ht1
    · rw [b03_combo hLu hLv B F B 0 0 (by module)]; module
    · rw [b03_combo hLu hLv B F C 1 0 (by module)]
      linear_combination (norm := module) -hk
    · rw [b03_combo hLu hLv B F D 1 1 (by rw [hD']; module), hH']
      linear_combination (norm := module) ht2 - ht1 - hk
  · -- the bases point opposite ways: map B ↦ G, C ↦ F, A ↦ H, D ↦ E
    rw [← b03_area_aff L hdet B G, AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    refine congrArg (fun s : Set Pt => area (convexHull ℝ s)) ?_
    apply b03_set4_rev
    · rw [b03_combo hLu hLv B G A 0 1 (by module), hH']
      linear_combination (norm := module) ht2 - ht1
    · rw [b03_combo hLu hLv B G B 0 0 (by module)]; module
    · rw [b03_combo hLu hLv B G C 1 0 (by module)]
      linear_combination (norm := module) hk
    · rw [b03_combo hLu hLv B G D 1 1 (by rw [hD']; module)]
      linear_combination (norm := module) ht2 - ht1 + hk

theorem Prop37_true : Prop37 := by
  intro A B C D ℓ hABC _ hℓ _ hA hD
  obtain ⟨t, ht⟩ := b03_dir hℓ hA hD
  obtain ⟨L, hdet, hLu, hLv⟩ := b03_shear (b03_indep hABC) t
  rw [← b03_area_aff L hdet B B, AffineMap.image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton]
  refine congrArg (fun s : Set Pt => area (convexHull ℝ s)) ?_
  apply b03_set3
  · rw [b03_combo hLu hLv B B A 0 1 (by module)]; linear_combination (norm := module) -ht
  · rw [b03_combo hLu hLv B B B 0 0 (by module)]; module
  · rw [b03_combo hLu hLv B B C 1 0 (by module)]; module

theorem Prop38_true : Prop38 := by
  intro A B C D E F ℓ hABC _ hdist hEl hFl hℓ _ hA hD
  have hli := b03_indep hABC
  have hCB : C - B ≠ 0 := by simpa using hli.ne_zero 0
  have hBl : B ∈ line[ℝ, B, C] := left_mem_affineSpan_pair ℝ B C
  obtain ⟨k, hk⟩ := b03_dir (AffineSubspace.Parallel.refl _) hEl hFl
  obtain ⟨t1, ht1⟩ := b03_dir hℓ hA hD
  obtain ⟨t2, ht2⟩ := b03_dir (AffineSubspace.Parallel.refl _) hBl hEl
  rcases b03_unit hCB hk hdist with rfl | rfl
  · -- map B ↦ E, C ↦ F, A ↦ D
    obtain ⟨L, hdet, hLu, hLv⟩ := b03_shear hli (t1 - t2)
    rw [← b03_area_aff L hdet B E, AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    refine congrArg (fun s : Set Pt => area (convexHull ℝ s)) ?_
    apply b03_set3
    · rw [b03_combo hLu hLv B E A 0 1 (by module)]
      linear_combination (norm := module) ht2 - ht1
    · rw [b03_combo hLu hLv B E B 0 0 (by module)]; module
    · rw [b03_combo hLu hLv B E C 1 0 (by module)]
      linear_combination (norm := module) -hk
  · -- map B ↦ F, C ↦ E, A ↦ D
    obtain ⟨L, hdet, hLu, hLv⟩ := b03_shear hli (t1 - t2 + 1)
    rw [← b03_area_aff L hdet B F, AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
    refine congrArg (fun s : Set Pt => area (convexHull ℝ s)) ?_
    apply b03_set3_swap
    · rw [b03_combo hLu hLv B F A 0 1 (by module)]
      linear_combination (norm := module) ht2 - ht1 + hk
    · rw [b03_combo hLu hLv B F B 0 0 (by module)]; module
    · rw [b03_combo hLu hLv B F C 1 0 (by module)]
      linear_combination (norm := module) hk

end

/-!
## Propositions 39–42

Entries `euclid-i-prop-39` … `euclid-i-prop-42`, from Heiberg's critical text (Teubner, 1883), with Heath's English
(1908) as a translation aid. From I.35 on Euclid calls figures "equal" when they are equal in area, so equality of
figures is equality of `area` (Lebesgue measure) of the convex hull of the vertices. A parallelogram `ABCD` (vertices
in order) is three non-collinear points `A, B, C` with `AB ∥ DC` and `AD ∥ BC`; these force `D = A + (C - B)`.
"Parallel" in a conclusion is Euclid's Def. 23 (distinct lines that do not meet): Mathlib's `∥` together with `≠`.

All four entries are proved true (`Prop39_true` … `Prop42_true`).

Proof method. Every triangle `{p, q, r}` is the image of the standard triangle `T0 = conv {e₀, 0, e₁}` under an
affine map with linear part `x ↦ x₀ (p - q) + x₁ (r - q)`, and every parallelogram is the image of the unit square
`Sq` in the same way; Lebesgue measure scales by `|det|`, which is the 2×2 cross product. The square is the union of
`T0` and its point reflection, which meet in a line (measure zero), so `area Sq = 2 · area T0`, and `0 < area T0`.
Hence `area (conv {p, q, r}) = |cross (p - q) (r - q)| · area T0`, and I.39–I.41 reduce to identities between cross
products. For I.42 the parallelogram is built with straightedge and compass from midpoints (two circles and a
line), translations `a + b - c` (a midpoint and a circle through the line), and line–line intersections: the
triangle is sheared twice (each shear slides a vertex parallel to the opposite side, so the area is kept, I.37)
until two of its sides lie along the arms of the given angle; half of it, doubled, is the required parallelogram
(I.41). The Lean proof differs from Euclid's (which copies the angle with I.23), but proves the same statement.
-/

section

open EuclideanGeometry MeasureTheory Affine

/-- **euclid-i-prop-39** (Elements I.39; Heiberg 1883, vol. I, Prop. 39, enunciation ll. 1–2).

τὰ ἴσα τρίγωνα τὰ ἐπὶ τῆς αὐτῆς βάσεως ὄντα καὶ ἐπὶ τὰ αὐτὰ μέρη καὶ ἐν ταῖς αὐταῖς παραλλήλοις ἐστίν.
"Equal triangles which are on the same base and on the same side are also in the same parallels."

Triangles `ABC` and `DBC` on the common base `BC` (each non-degenerate), with `A` and `D` strictly on the same side
of line `BC` and equal in area. Conclusion ("in the same parallels"): some line through both `A` and `D` is parallel
to `BC` and distinct from it (Euclid's Def. 23); when `A ≠ D` it is the line `AD`, and the case `A = D` needs no
extra hypothesis. Text undamaged, no emendation. (Heiberg's bracketed διορισμός in the proof does not touch the
enunciation.) -/
def Prop39 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, B, C] →
    (line[ℝ, B, C]).SSameSide A D →
    area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {D, B, C}) →
    ∃ l : AffineSubspace ℝ Pt, A ∈ l ∧ D ∈ l ∧ l ∥ line[ℝ, B, C] ∧ l ≠ line[ℝ, B, C]

/-- **euclid-i-prop-40** (Elements I.40; Heiberg 1883, vol. I, Prop. 40, enunciation ll. 1–2).

τὰ ἴσα τρίγωνα τὰ ἐπὶ ἴσων βάσεων ὄντα καὶ ἐπὶ τὰ αὐτὰ μέρη καὶ ἐν ταῖς αὐταῖς παραλλήλοις ἐστίν.
"Equal triangles which are on equal bases and on the same side are also in the same parallels."

Triangles `ABC` and `DEF` (each non-degenerate) on equal bases `BC` and `EF` that lie on one straight line (`E` and
`F` on line `BC`), with `A` and `D` strictly on the same side of that line and equal in area. Conclusion: some line
through both `A` and `D` is parallel to `BC` and distinct from it. The enunciation does not say that the bases are
on one line; Euclid's setting-out takes them so (`BC`, `CE` on one line), and "in the same parallels" needs it, so
it is stated as a hypothesis. The two bases may sit anywhere on the line and point either way (this covers
Euclid's adjacent bases `BC`, `CE`). Heiberg's 1883 text prints I.40 unbracketed (no editorial restoration);
Heath (1908) brackets the whole proposition as spurious after Heiberg's 1903 study of P.Fay. 9. -/
def Prop40 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    E ∈ line[ℝ, B, C] → F ∈ line[ℝ, B, C] → dist B C = dist E F →
    (line[ℝ, B, C]).SSameSide A D →
    area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {D, E, F}) →
    ∃ l : AffineSubspace ℝ Pt, A ∈ l ∧ D ∈ l ∧ l ∥ line[ℝ, B, C] ∧ l ≠ line[ℝ, B, C]

/-- **euclid-i-prop-41** (Elements I.41; Heiberg 1883, vol. I, Prop. 41, enunciation ll. 1–3).

ἐὰν παραλληλόγραμμον τριγώνῳ βάσιν τε ἔχῃ τὴν αὐτὴν καὶ ἐν ταῖς αὐταῖς παραλλήλοις ᾖ, διπλάσιόν ἐστι τὸ
παραλληλόγραμμον τοῦ τριγώνου.
"If a parallelogram have the same base with a triangle and be in the same parallels, the parallelogram is double
of the triangle."

Parallelogram `ABCD` (vertices in order: `A, B, C` non-collinear, `AB ∥ DC`, `AD ∥ BC`) and triangle `EBC` on the
same base `BC`, in the same parallels `BC` and `AD`: the vertex `E` lies on line `AD`, anywhere along it.
Conclusion: the parallelogram's area is twice the triangle's ("double", διπλάσιον). Text undamaged, no emendation. -/
def Prop41 : Prop :=
  ∀ A B C D E : Pt, AffineIndependent ℝ ![A, B, C] →
    line[ℝ, A, B] ∥ line[ℝ, D, C] → line[ℝ, A, D] ∥ line[ℝ, B, C] →
    E ∈ line[ℝ, A, D] →
    area (convexHull ℝ {A, B, C, D}) = 2 * area (convexHull ℝ {E, B, C})

/-- **euclid-i-prop-42** (Elements I.42; Heiberg 1883, vol. I, Prop. 42, enunciation ll. 1–2). Construction.

τῷ δοθέντι τριγώνῳ ἴσον παραλληλόγραμμον συστήσασθαι ἐν τῇ δοθείσῃ γωνίᾳ εὐθυγράμμῳ.
"To construct, in a given rectilineal angle, a parallelogram equal to a given triangle."

Given a triangle `ABC` (non-degenerate) and a rectilineal angle `XYZ` (vertex `Y`; `X, Y, Z` non-collinear, so the
angle is strictly between 0 and two right angles), there are points `K, L, M, N`, each constructible with
straightedge and compass from the six given points, forming a parallelogram `KLMN` (vertices in order: `K, L, M`
non-collinear, `KL ∥ NM`, `KN ∥ LM`) whose angle at `K` equals the given angle and whose area equals the
triangle's. The position of the parallelogram is not prescribed ("in a given angle" = one of its angles equals the
given one). Text undamaged, no emendation. -/
def Prop42 : Prop :=
  ∀ A B C X Y Z : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![X, Y, Z] →
    ∃ K L M N : Pt,
      Constructible {A, B, C, X, Y, Z} K ∧ Constructible {A, B, C, X, Y, Z} L ∧
      Constructible {A, B, C, X, Y, Z} M ∧ Constructible {A, B, C, X, Y, Z} N ∧
      AffineIndependent ℝ ![K, L, M] ∧ line[ℝ, K, L] ∥ line[ℝ, N, M] ∧
      line[ℝ, K, N] ∥ line[ℝ, L, M] ∧ ∠ L K N = ∠ X Y Z ∧
      area (convexHull ℝ {K, L, M, N}) = area (convexHull ℝ {A, B, C})

/-! ### Helpers (namespace `Prop39to42Aux`) -/

namespace Prop39to42Aux

/-- 2D cross product. -/
def cross (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The linear map sending the standard basis to `u`, `v`; its determinant is `cross u v`. -/
noncomputable def lin (u v : Pt) : Pt →ₗ[ℝ] Pt :=
  (EuclideanSpace.proj (0 : Fin 2) : Pt →L[ℝ] ℝ).toLinearMap.smulRight u +
  (EuclideanSpace.proj (1 : Fin 2) : Pt →L[ℝ] ℝ).toLinearMap.smulRight v

lemma lin_apply (u v x : Pt) : lin u v x = x 0 • u + x 1 • v := by
  simp [lin]

lemma det_lin (u v : Pt) : LinearMap.det (lin u v) = cross u v := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, lin_apply, cross]
  ring


/-- The affine map `x ↦ x₀ u + x₁ v + p`. -/
noncomputable def aff (p u v : Pt) : Pt →ᵃ[ℝ] Pt :=
  (lin u v).toAffineMap + AffineMap.const ℝ Pt p

lemma aff_apply (p u v x : Pt) : aff p u v x = x 0 • u + x 1 • v + p := by
  simp [aff, lin_apply]

lemma volume_aff_image (p u v : Pt) (S : Set Pt) :
    volume (aff p u v '' S) = ENNReal.ofReal |cross u v| * volume S := by
  have h1 : (aff p u v : Pt → Pt) = (fun y => y + p) ∘ (lin u v) := by
    funext x; simp [aff]
  rw [h1, Set.image_comp, Set.image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap, det_lin]

lemma dist_eq' (x y : Pt) : dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]


/-- Standard points. -/
noncomputable abbrev e₀ : Pt := !₂[1, 0]
noncomputable abbrev e₁ : Pt := !₂[0, 1]

/-- Standard triangle and square. -/
noncomputable def T0 : Set Pt := convexHull ℝ {e₀, 0, e₁}
noncomputable def Sq : Set Pt := convexHull ℝ {e₀, 0, e₁, e₀ + e₁}

lemma tri_eq (p q r : Pt) : convexHull ℝ {p, q, r} = aff q (p - q) (r - q) '' T0 := by
  rw [T0, AffineMap.image_convexHull]
  congr 1
  simp [Set.image_insert_eq, aff_apply]

lemma para_eq (A B C : Pt) :
    convexHull ℝ {A, B, C, A + C - B} = aff B (A - B) (C - B) '' Sq := by
  rw [Sq, AffineMap.image_convexHull]
  congr 1
  simp [Set.image_insert_eq, aff_apply]
  abel_nf

lemma area_aff_image (p u v : Pt) (S : Set Pt) :
    area (aff p u v '' S) = |cross u v| * area S := by
  rw [area, volume_aff_image, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), area]

lemma T0_expl : {x : Pt | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} ⊆ T0 := by
  rintro x ⟨h0, h1, h2⟩
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ (![x 0, 1 - x 0 - x 1, x 1] : Fin 3 → ℝ) i := by
    intro i _; fin_cases i <;> simp <;> linarith
  have hw1 : ∑ i, (![x 0, 1 - x 0 - x 1, x 1] : Fin 3 → ℝ) i = 1 := by
    simp [Fin.sum_univ_three]; ring
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      (![e₀, 0, e₁] : Fin 3 → Pt) i ∈ convexHull ℝ ({e₀, 0, e₁} : Set Pt) := by
    intro i _; apply subset_convexHull; fin_cases i <;> simp
  have hc := (convex_convexHull ℝ ({e₀, 0, e₁} : Set Pt)).sum_mem hw0 hw1 hz
  rw [T0]
  convert hc using 1
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three]

lemma T0_sub_half : T0 ⊆ {x : Pt | x 0 + x 1 ≤ 1} := by
  apply convexHull_min
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
    nlinarith

lemma volume_T0_lt_top : volume T0 < ⊤ :=
  ((Set.toFinite _).isCompact_convexHull ℝ).measure_lt_top

lemma volume_T0_pos : 0 < volume T0 := by
  have hU : IsOpen {x : Pt | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1} := by
    have c0 : Continuous fun x : Pt => x 0 := by fun_prop
    have c1 : Continuous fun x : Pt => x 1 := by fun_prop
    have k0 : Continuous fun _ : Pt => (0 : ℝ) := continuous_const
    have k1 : Continuous fun _ : Pt => (1 : ℝ) := continuous_const
    exact (isOpen_lt k0 c0).inter ((isOpen_lt k0 c1).inter (isOpen_lt (c0.add c1) k1))
  have hne : ({x : Pt | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}).Nonempty :=
    ⟨!₂[1/4, 1/4], by simp; norm_num⟩
  refine lt_of_lt_of_le (hU.measure_pos volume hne) (measure_mono ?_)
  intro x ⟨h0, h1, h2⟩
  exact T0_expl ⟨h0.le, h1.le, h2.le⟩

lemma area_T0_pos : 0 < area T0 :=
  ENNReal.toReal_pos volume_T0_pos.ne' volume_T0_lt_top.ne


/-- Point reflection of the plane in `(1/2, 1/2)`. -/
noncomputable def refl0 : Pt →ᵃ[ℝ] Pt := aff (e₀ + e₁) (-e₀) (-e₁)

lemma Sq_eq : Sq = T0 ∪ refl0 '' T0 := by
  apply Set.Subset.antisymm
  · have hbox : Sq ⊆ {x : Pt | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
      apply convexHull_min
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
        obtain ⟨h1, h2, h3, h4⟩ := hx
        obtain ⟨h5, h6, h7, h8⟩ := hy
        refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hbox hx
    by_cases h : x 0 + x 1 ≤ 1
    · exact Or.inl (T0_expl ⟨h1, h3, h⟩)
    · right
      refine ⟨refl0 x, T0_expl ?_, ?_⟩
      · simp only [refl0, aff_apply, Set.mem_ofPred_eq]
        simp
        refine ⟨by linarith, by linarith, by linarith⟩
      · ext i; fin_cases i <;> simp [refl0, aff_apply]
  · apply Set.union_subset
    · exact convexHull_mono (by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        tauto)
    · rw [T0, refl0, AffineMap.image_convexHull, Sq]
      apply convexHull_mono
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
      have a1 : aff (e₀ + e₁) (-e₀) (-e₁) e₀ = e₁ := by ext i; fin_cases i <;> simp [aff_apply]
      have a2 : aff (e₀ + e₁) (-e₀) (-e₁) 0 = e₀ + e₁ := by ext i; fin_cases i <;> simp [aff_apply]
      have a3 : aff (e₀ + e₁) (-e₀) (-e₁) e₁ = e₀ := by ext i; fin_cases i <;> simp [aff_apply]
      rw [a1, a2, a3]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto

lemma inter_sub_line : T0 ∩ refl0 '' T0 ⊆ (line[ℝ, e₀, e₁] : Set Pt) := by
  rintro x ⟨hx, y, hy, rfl⟩
  have h1 := T0_sub_half hx
  have h2 := T0_sub_half hy
  simp only [Set.mem_ofPred_eq, refl0, aff_apply] at h1 h2
  simp at h1
  have hx1 : aff (e₀ + e₁) (-e₀) (-e₁) y = AffineMap.lineMap e₀ e₁ (1 - y 1) := by
    ext i; fin_cases i <;> simp [aff_apply, AffineMap.lineMap_apply] <;> linarith
  rw [refl0, hx1]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

lemma volume_line : volume (line[ℝ, e₀, e₁] : Set Pt) = 0 := by
  apply Measure.addHaar_affineSubspace
  intro h
  have h0 : (0 : Pt) ∈ line[ℝ, e₀, e₁] := by rw [h]; exact AffineSubspace.mem_top ℝ Pt 0
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h0
  have := congrArg (fun p : Pt => p 0 + p 1) hr
  simp [AffineMap.lineMap_apply] at this

lemma volume_Sq : volume Sq = 2 * volume T0 := by
  have hmeas : NullMeasurableSet (refl0 '' T0) volume := by
    rw [T0, refl0, AffineMap.image_convexHull]
    exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet
  have h := measure_union_add_inter₀ (μ := volume) T0 hmeas
  have hint : volume (T0 ∩ refl0 '' T0) = 0 := measure_mono_null inter_sub_line volume_line
  have himg : volume (refl0 '' T0) = volume T0 := by
    rw [refl0, volume_aff_image]; simp [cross]
  rw [hint, add_zero, himg, ← Sq_eq] at h
  rw [h, two_mul]

lemma area_Sq : area Sq = 2 * area T0 := by
  rw [area, volume_Sq, ENNReal.toReal_mul, area]; simp

lemma area_tri (p q r : Pt) : area (convexHull ℝ {p, q, r}) = |cross (p - q) (r - q)| * area T0 := by
  rw [tri_eq, area_aff_image]

lemma area_para (A B C : Pt) :
    area (convexHull ℝ {A, B, C, A + C - B}) = 2 * (|cross (A - B) (C - B)| * area T0) := by
  rw [para_eq, area_aff_image, area_Sq]; ring

lemma exists_smul_of_cross {w v : Pt} (hv : v ≠ 0) (h : cross w v = 0) : ∃ t : ℝ, w = t • v := by
  have hn : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro h0
    apply hv
    have a0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have a1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    ext i; fin_cases i <;> simp [a0, a1]
  refine ⟨(w 0 * v 0 + w 1 * v 1) / (v 0 ^ 2 + v 1 ^ 2), ?_⟩
  simp only [cross] at h
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination (v 1) * h
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination (-(v 0)) * h

lemma mem_line_iff {B C X : Pt} (hBC : B ≠ C) : X ∈ line[ℝ, B, C] ↔ cross (X - B) (C - B) = 0 := by
  constructor
  · intro hX
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
    simp [AffineMap.lineMap_apply, cross]; ring
  · intro h
    have hv : C - B ≠ 0 := sub_ne_zero.mpr (Ne.symm hBC)
    obtain ⟨t, ht⟩ := exists_smul_of_cross hv h
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← ht]; abel

lemma cross_ne_zero_of_ai {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    cross (A - B) (C - B) ≠ 0 := by
  intro hc
  rw [affineIndependent_iff_not_collinear_set] at h
  apply h
  by_cases hBC : B = C
  · subst hBC; simp [collinear_pair]
  · exact collinear_insert_of_mem_affineSpan_pair ((mem_line_iff hBC).mpr hc)

lemma ai_of_cross_ne_zero {A B C : Pt} (h : cross (A - B) (C - B) ≠ 0) :
    AffineIndependent ℝ ![A, B, C] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  apply h
  rw [collinear_iff_of_mem (p₀ := B) (by simp)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨a, ha⟩ := hv A (by simp)
  obtain ⟨c, hc⟩ := hv C (by simp)
  rw [ha, hc]
  simp [cross]; ring

lemma sameSide_cross {A D B C : Pt} (hBC : B ≠ C) (h : line[ℝ, B, C].SSameSide A D) :
    0 < cross (A - B) (C - B) * cross (D - B) (C - B) := by
  rw [AffineSubspace.sSameSide_iff_exists_left (left_mem_affineSpan_pair ℝ B C)] at h
  obtain ⟨hA, hD, p₂, hp₂, hray⟩ := h
  have ha : cross (A - B) (C - B) ≠ 0 := fun h => hA ((mem_line_iff hBC).mpr h)
  have hd : cross (D - B) (C - B) ≠ 0 := fun h => hD ((mem_line_iff hBC).mpr h)
  have hp := (mem_line_iff hBC).mp hp₂
  have hA0 : A -ᵥ B ≠ 0 := by
    intro h0; rw [vsub_eq_zero_iff_eq] at h0; subst h0; exact hA (left_mem_affineSpan_pair ℝ _ _)
  have hD0 : D -ᵥ p₂ ≠ 0 := by
    intro h0; rw [vsub_eq_zero_iff_eq] at h0; subst h0; exact hD hp₂
  obtain ⟨r₁, r₂, h1, h2, heq⟩ := hray.exists_pos hA0 hD0
  have e0 := congrArg (fun w : Pt => w 0) heq
  have e1 := congrArg (fun w : Pt => w 1) heq
  simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at e0 e1
  have key : r₁ * cross (A - B) (C - B) = r₂ * cross (D - B) (C - B) := by
    simp only [cross, PiLp.sub_apply] at hp ⊢
    linear_combination (C 1 - B 1) * e0 - (C 0 - B 0) * e1 - r₂ * hp
  have hdd : 0 < cross (D - B) (C - B) * cross (D - B) (C - B) := mul_self_pos.mpr hd
  have h4 : r₁ * (cross (A - B) (C - B) * cross (D - B) (C - B)) =
      r₂ * (cross (D - B) (C - B) * cross (D - B) (C - B)) := by rw [← mul_assoc, key]; ring
  have h5 : 0 < r₁ * (cross (A - B) (C - B) * cross (D - B) (C - B)) := by rw [h4]; exact mul_pos h2 hdd
  exact pos_of_mul_pos_right h5 h1.le


lemma normsq_ne_zero {v : Pt} (hv : v ≠ 0) : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
  intro h0
  apply hv
  have a0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have a1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  ext i; fin_cases i <;> simp [a0, a1]

lemma cross_sub_left (u w v : Pt) : cross (u - w) v = cross u v - cross w v := by
  simp [cross]; ring

lemma cross_add_left (u w v : Pt) : cross (u + w) v = cross u v + cross w v := by simp [cross]; ring
lemma cross_add_right (u w v : Pt) : cross v (u + w) = cross v u + cross v w := by simp [cross]; ring
lemma cross_smul_left (a : ℝ) (u v : Pt) : cross (a • u) v = a * cross u v := by simp [cross]; ring
lemma cross_smul_right (a : ℝ) (u v : Pt) : cross u (a • v) = a * cross u v := by simp [cross]; ring
lemma cross_self (u : Pt) : cross u u = 0 := by simp [cross]; ring
lemma cross_swap (u v : Pt) : cross u v = - cross v u := by simp [cross]; ring

/-- Rotation by a right angle. -/
noncomputable def J (v : Pt) : Pt := !₂[-v 1, v 0]

lemma dist_circ {a b : Pt} {k : ℝ} (hk : k ^ 2 = 3 / 4) :
    dist ((1/2 : ℝ) • (a + b) + k • J (b - a)) a = dist b a ∧
    dist ((1/2 : ℝ) • (a + b) + k • J (b - a)) b = dist a b := by
  constructor
  · rw [dist_eq', dist_eq']; congr 1; simp [J]
    linear_combination ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * hk
  · rw [dist_eq', dist_eq']; congr 1; simp [J]
    linear_combination ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * hk

lemma constructible_midpoint {S : Set Pt} {a b : Pt} (ha : Constructible S a)
    (hb : Constructible S b) : Constructible S ((1/2 : ℝ) • (a + b)) := by
  by_cases hab : a = b
  · subst hab
    convert ha using 1
    ext i; simp; ring
  have hk : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hk' : (-(√3 / 2)) ^ 2 = 3 / 4 := by rw [neg_sq]; exact hk
  have hk0 : √3 / 2 ≠ 0 := by positivity
  have c1 : Constructible S ((1/2 : ℝ) • (a + b) + (√3 / 2) • J (b - a)) :=
    .circleCircle ha hb hb ha hab (dist_circ hk).1 (dist_circ hk).2
  have c2 : Constructible S ((1/2 : ℝ) • (a + b) + (-(√3 / 2)) • J (b - a)) :=
    .circleCircle ha hb hb ha hab (dist_circ hk').1 (dist_circ hk').2
  have hv : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hn := normsq_ne_zero hv
  have e1 : cross ((1/2 : ℝ) • (a + b) + (√3 / 2) • J (b - a) - a) (b - a) =
      -(√3 / 2) * ((b - a) 0 ^ 2 + (b - a) 1 ^ 2) := by
    simp [cross, J]; ring
  have e2 : cross ((1/2 : ℝ) • (a + b) + (-(√3 / 2)) • J (b - a) - a) (b - a) =
      (√3 / 2) * ((b - a) 0 ^ 2 + (b - a) 1 ^ 2) := by
    simp [cross, J]; ring
  have hX : cross ((1/2 : ℝ) • (a + b) + (√3 / 2) • J (b - a) - a) (b - a) ≠ 0 := by
    rw [e1]
    exact mul_ne_zero (neg_ne_zero.mpr hk0) hn
  refine .lineLine ha hb c1 c2 hab ?_ ?_ ?_ ?_
  · intro h
    rw [h] at e1
    have : (√3 / 2) * ((b - a) 0 ^ 2 + (b - a) 1 ^ 2) = 0 := by linarith
    exact mul_ne_zero hk0 hn this
  · intro h
    apply hX
    rw [← mem_line_iff hab, h]
    exact left_mem_affineSpan_pair ℝ _ _
  · rw [mem_line_iff hab]; simp [cross]; ring
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨1/2, ?_⟩
    ext i; fin_cases i <;> simp [AffineMap.lineMap_apply, J] <;> ring

lemma constructible_translate {S : Set Pt} {a b c : Pt} (ha : Constructible S a)
    (hb : Constructible S b) (hc : Constructible S c) : Constructible S (a + b - c) := by
  have hm := constructible_midpoint ha hb
  by_cases hcm : c = (1/2 : ℝ) • (a + b)
  · convert hc using 1
    rw [hcm]; ext i; simp; ring
  · refine .lineCircle hc hm hm hc hcm ?_ ?_
    · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨2, ?_⟩
      ext i; fin_cases i <;> simp [AffineMap.lineMap_apply] <;> ring
    · rw [dist_eq', dist_eq']; congr 1; simp; ring

lemma constructible_inter {S : Set Pt} {a b c d p : Pt} (ha : Constructible S a)
    (hb : Constructible S b) (hc : Constructible S c) (hd : Constructible S d) (hab : a ≠ b)
    (hcd : c ≠ d) (hx : cross (b - a) (d - c) ≠ 0) (hp1 : p ∈ line[ℝ, a, b])
    (hp2 : p ∈ line[ℝ, c, d]) : Constructible S p := by
  refine .lineLine ha hb hc hd hab hcd ?_ hp1 hp2
  intro h
  have hc' : c ∈ line[ℝ, a, b] := by rw [h]; exact left_mem_affineSpan_pair ℝ c d
  have hd' : d ∈ line[ℝ, a, b] := by rw [h]; exact right_mem_affineSpan_pair ℝ c d
  rw [mem_line_iff hab] at hc' hd'
  apply hx
  simp only [cross, PiLp.sub_apply] at hc' hd' ⊢
  linear_combination hc' - hd'

lemma constr_half_abs {S : Set Pt} {A P u : Pt} {s : ℝ} (hA : Constructible S A)
    (hP : Constructible S P) (hPs : P = A + s • u) : Constructible S (A + (|s| / 2) • u) := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    convert constructible_midpoint hA hP using 1
    rw [hPs]; ext i; simp; ring
  · rw [abs_of_neg hs]
    convert constructible_midpoint hA (constructible_translate hA hA hP) using 1
    rw [hPs]; ext i; simp; ring

lemma constr_abs {S : Set Pt} {A P u : Pt} {s : ℝ} (hA : Constructible S A)
    (hP : Constructible S P) (hPs : P = A + s • u) : Constructible S (A + |s| • u) := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs, ← hPs]; exact hP
  · rw [abs_of_neg hs]
    convert constructible_translate hA hA hP using 1
    rw [hPs]; ext i; simp; ring


lemma ne_of_add_sub {B C A : Pt} (h : C ≠ A) : B ≠ B + C - A := by
  intro h'
  apply h
  have h2 : C - A = 0 := by rw [show C - A = (B + C - A) - B by abel, ← h', sub_self]
  exact sub_eq_zero.mp h2

/-- The construction for I.42 when side `AC` is not parallel to the arm `YX`: slide `B` parallel to `AC` onto the
line through `A` along `YX` (point `B1`), slide `C` parallel to `YX` onto the line through `A` along `YZ` (point
`C1`); triangle `A B1 C1` has the area of `ABC` and its sides along the arms. The parallelogram has vertex `A`,
half of `AB1` along `YX` and all of `AC1` along `YZ` (each turned to point along the arm). -/
lemma core42 {S : Set Pt} {A B C X Y Z : Pt} (hA : Constructible S A) (hB : Constructible S B)
    (hC : Constructible S C) (hX : Constructible S X) (hY : Constructible S Y)
    (hZ : Constructible S Z) (hc : cross (B - A) (C - A) ≠ 0) (huw : cross (X - Y) (Z - Y) ≠ 0)
    (hCu : cross (C - A) (X - Y) ≠ 0) :
    ∃ K L M N : Pt, Constructible S K ∧ Constructible S L ∧ Constructible S M ∧
      Constructible S N ∧ AffineIndependent ℝ ![K, L, M] ∧ line[ℝ, K, L].Parallel line[ℝ, N, M] ∧
      line[ℝ, K, N].Parallel line[ℝ, L, M] ∧ ∠ L K N = ∠ X Y Z ∧
      area (convexHull ℝ {K, L, M, N}) = area (convexHull ℝ {A, B, C}) := by
  have hu0 : X - Y ≠ 0 := by intro h; apply huw; rw [h]; simp [cross]
  have hw0 : Z - Y ≠ 0 := by intro h; apply huw; rw [h]; simp [cross]
  have hCA : C ≠ A := by intro h; apply hCu; rw [h, sub_self]; simp [cross]
  have hXY : X ≠ Y := fun h => hu0 (by rw [h, sub_self])
  have hZY : Z ≠ Y := fun h => hw0 (by rw [h, sub_self])
  -- Step 1: slide `B` parallel to `AC` onto the line through `A` in the direction `YX`.
  obtain ⟨B1, hB1⟩ : ∃ B1 : Pt, B1 = B + (-cross (B - A) (X - Y) / cross (C - A) (X - Y)) • (C - A) :=
    ⟨_, rfl⟩
  have hB1A : B1 - A = (B - A) + (-cross (B - A) (X - Y) / cross (C - A) (X - Y)) • (C - A) := by
    rw [hB1]; abel
  have hB1u : cross (B1 - A) (X - Y) = 0 := by
    rw [hB1A, cross_add_left, cross_smul_left, div_mul_cancel₀ _ hCu]; ring
  obtain ⟨s, hs⟩ := exists_smul_of_cross hu0 hB1u
  have hB1c : cross (B1 - A) (C - A) = cross (B - A) (C - A) := by
    rw [hB1A, cross_add_left, cross_smul_left, cross_self]; ring
  -- Step 2: slide `C` parallel to `YX` onto the line through `A` in the direction `YZ`.
  obtain ⟨C1, hC1⟩ : ∃ C1 : Pt, C1 = C + (-cross (C - A) (Z - Y) / cross (X - Y) (Z - Y)) • (X - Y) :=
    ⟨_, rfl⟩
  have hC1A : C1 - A = (C - A) + (-cross (C - A) (Z - Y) / cross (X - Y) (Z - Y)) • (X - Y) := by
    rw [hC1]; abel
  have hC1w : cross (C1 - A) (Z - Y) = 0 := by
    rw [hC1A, cross_add_left, cross_smul_left, div_mul_cancel₀ _ huw]; ring
  obtain ⟨t, ht⟩ := exists_smul_of_cross hw0 hC1w
  have hst : s * t * cross (X - Y) (Z - Y) = cross (B - A) (C - A) := by
    have e1 : cross (B1 - A) (C1 - A) = s * t * cross (X - Y) (Z - Y) := by
      rw [hs, ht, cross_smul_left, cross_smul_right]; ring
    have e2 : cross (B1 - A) (C1 - A) = cross (B - A) (C - A) := by
      rw [hC1A, cross_add_right, cross_smul_right, hB1c, hs, cross_smul_left, cross_self]; ring
    rw [← e1, e2]
  have hs0 : s ≠ 0 := by rintro rfl; apply hc; rw [← hst]; ring
  have ht0 : t ≠ 0 := by rintro rfl; apply hc; rw [← hst]; ring
  -- Constructibility of the points used.
  have cAu : Constructible S (A + X - Y) := constructible_translate hA hX hY
  have cAw : Constructible S (A + Z - Y) := constructible_translate hA hZ hY
  have cBCA : Constructible S (B + C - A) := constructible_translate hB hC hA
  have cCu : Constructible S (C + X - Y) := constructible_translate hC hX hY
  have cB1 : Constructible S B1 := by
    refine constructible_inter hB cBCA hA cAu (ne_of_add_sub hCA) (ne_of_add_sub hXY) ?_ ?_ ?_
    · rw [show B + C - A - B = C - A by abel, show A + X - Y - A = X - Y by abel]; exact hCu
    · rw [mem_line_iff (ne_of_add_sub hCA), show B + C - A - B = C - A by abel, hB1,
        show B + (-cross (B - A) (X - Y) / cross (C - A) (X - Y)) • (C - A) - B =
          (-cross (B - A) (X - Y) / cross (C - A) (X - Y)) • (C - A) by abel,
        cross_smul_left, cross_self, mul_zero]
    · rw [mem_line_iff (ne_of_add_sub hXY), show A + X - Y - A = X - Y by abel]; exact hB1u
  have cC1 : Constructible S C1 := by
    refine constructible_inter hC cCu hA cAw (ne_of_add_sub hXY) (ne_of_add_sub hZY) ?_ ?_ ?_
    · rw [show C + X - Y - C = X - Y by abel, show A + Z - Y - A = Z - Y by abel]; exact huw
    · rw [mem_line_iff (ne_of_add_sub hXY), show C + X - Y - C = X - Y by abel, hC1,
        show C + (-cross (C - A) (Z - Y) / cross (X - Y) (Z - Y)) • (X - Y) - C =
          (-cross (C - A) (Z - Y) / cross (X - Y) (Z - Y)) • (X - Y) by abel,
        cross_smul_left, cross_self, mul_zero]
    · rw [mem_line_iff (ne_of_add_sub hZY), show A + Z - Y - A = Z - Y by abel]; exact hC1w
  have cL : Constructible S (A + (|s| / 2) • (X - Y)) :=
    constr_half_abs hA cB1 (by rw [← hs]; abel)
  have cN : Constructible S (A + |t| • (Z - Y)) :=
    constr_abs hA cC1 (by rw [← ht]; abel)
  have hLA : A + (|s| / 2) • (X - Y) - A = (|s| / 2) • (X - Y) := by abel
  have hNA : A + |t| • (Z - Y) - A = |t| • (Z - Y) := by abel
  have hps : 0 < |s| / 2 := by positivity
  have hpt : 0 < |t| := by positivity
  refine ⟨A, A + (|s| / 2) • (X - Y), A + (|s| / 2) • (X - Y) + (A + |t| • (Z - Y)) - A,
    A + |t| • (Z - Y), hA, cL, constructible_translate cL cN hA, cN, ?_, ?_, ?_, ?_, ?_⟩
  · apply ai_of_cross_ne_zero
    rw [show A - (A + (|s| / 2) • (X - Y)) = (-(|s| / 2)) • (X - Y) by rw [neg_smul]; abel,
      show A + (|s| / 2) • (X - Y) + (A + |t| • (Z - Y)) - A - (A + (|s| / 2) • (X - Y)) =
        |t| • (Z - Y) by abel, cross_smul_left, cross_smul_right]
    have : -(|s| / 2) ≠ 0 := by linarith
    exact mul_ne_zero this (mul_ne_zero hpt.ne' huw)
  · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair]
    congr 2
    simp only [vsub_eq_sub]; abel
  · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair]
    congr 2
    simp only [vsub_eq_sub]; abel
  · rw [EuclideanGeometry.angle, EuclideanGeometry.angle]
    simp only [vsub_eq_sub]
    rw [hLA, hNA, InnerProductGeometry.angle_smul_left_of_pos _ _ hps,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hpt]
  · have hset : ({A, A + (|s| / 2) • (X - Y), A + (|s| / 2) • (X - Y) + (A + |t| • (Z - Y)) - A,
        A + |t| • (Z - Y)} : Set Pt) = {A + (|s| / 2) • (X - Y), A, A + |t| • (Z - Y),
        A + (|s| / 2) • (X - Y) + (A + |t| • (Z - Y)) - A} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hset2 : ({A, B, C} : Set Pt) = {B, A, C} := Set.insert_comm _ _ _
    rw [hset, hset2, area_para, area_tri, hLA, hNA, cross_smul_left, cross_smul_right, ← hst]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_abs, abs_abs, abs_two]
    ring

end Prop39to42Aux

open Prop39to42Aux

/-! ### The four entries -/

/-- I.40 is true: the two areas are `|cross (A - B) (C - B)|` and `|cross (D - B) (C - B)|` times `area T0` (equal
bases on one line give equal factors), same side makes the two cross products equal, so `D - A` is parallel to
`C - B`. -/
theorem Prop40_true : Prop40 := by
  intro A B C D E F hABC hDEF hE hF hdist hside harea
  have hc := cross_ne_zero_of_ai hABC
  have hBC : B ≠ C := by rintro rfl; apply hc; simp [cross]
  have hv : C - B ≠ 0 := sub_ne_zero.mpr (Ne.symm hBC)
  have hn := normsq_ne_zero hv
  obtain ⟨e, he⟩ := exists_smul_of_cross hv ((mem_line_iff hBC).mp hE)
  obtain ⟨f, hf⟩ := exists_smul_of_cross hv ((mem_line_iff hBC).mp hF)
  have hE0 : E 0 = B 0 + e * (C 0 - B 0) := by
    have := congrArg (fun w : Pt => w 0) he; simp at this; linarith
  have hE1 : E 1 = B 1 + e * (C 1 - B 1) := by
    have := congrArg (fun w : Pt => w 1) he; simp at this; linarith
  have hF0 : F 0 = B 0 + f * (C 0 - B 0) := by
    have := congrArg (fun w : Pt => w 0) hf; simp at this; linarith
  have hF1 : F 1 = B 1 + f * (C 1 - B 1) := by
    have := congrArg (fun w : Pt => w 1) hf; simp at this; linarith
  have hsq : (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2 = (E 0 - F 0) ^ 2 + (E 1 - F 1) ^ 2 := by
    rw [dist_eq', dist_eq'] at hdist
    exact (Real.sqrt_inj (by positivity) (by positivity)).mp hdist
  have hfe : (f - e) ^ 2 = 1 := by
    rw [hE0, hE1, hF0, hF1] at hsq
    apply mul_right_cancel₀ hn
    simp only [PiLp.sub_apply] at hn ⊢
    linear_combination (-1 : ℝ) * hsq
  have habs : |f - e| = 1 := by
    have h1 := abs_nonneg (f - e)
    have h2 : |f - e| ^ 2 = 1 := by rw [sq_abs]; exact hfe
    nlinarith
  have harea' : |cross (A - B) (C - B)| = |cross (D - B) (C - B)| := by
    rw [area_tri, area_tri] at harea
    have h1 : cross (D - E) (F - E) = (f - e) * cross (D - B) (C - B) := by
      have hDE : D - E = (D - B) - e • (C - B) := by rw [← he]; abel
      have hFE : F - E = (f - e) • (C - B) := by rw [sub_smul, ← he, ← hf]; abel
      rw [hDE, hFE]; simp [cross]; ring
    rw [h1, abs_mul, habs, one_mul] at harea
    exact mul_right_cancel₀ area_T0_pos.ne' harea
  have hsame := sameSide_cross hBC hside
  have had : cross (A - B) (C - B) = cross (D - B) (C - B) := by
    rcases abs_eq_abs.mp harea' with h | h
    · exact h
    · exfalso; rw [h] at hsame; nlinarith [mul_self_nonneg (cross (D - B) (C - B))]
  have hDA : cross (D - A) (C - B) = 0 := by
    have : D - A = (D - B) - (A - B) := by abel
    rw [this, cross_sub_left, had, sub_self]
  obtain ⟨t, ht⟩ := exists_smul_of_cross hv hDA
  refine ⟨AffineSubspace.mk' A (line[ℝ, B, C]).direction, AffineSubspace.self_mem_mk' _ _, ?_, ?_, ?_⟩
  · rw [AffineSubspace.mem_mk', direction_affineSpan, vectorSpan_pair]
    simp only [vsub_eq_sub]
    rw [ht]
    refine Submodule.mem_span_singleton.mpr ⟨-t, ?_⟩
    rw [neg_smul, ← smul_neg, neg_sub]
  · rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
    refine ⟨AffineSubspace.direction_mk' _ _, iff_of_false ?_ ?_⟩
    · intro h
      have := AffineSubspace.self_mem_mk' A (line[ℝ, B, C]).direction
      rw [h] at this; exact (AffineSubspace.notMem_bot (k := ℝ) (V := Pt) (P := Pt) A) this
    · intro h
      have := left_mem_affineSpan_pair ℝ B C
      rw [h] at this; exact (AffineSubspace.notMem_bot (k := ℝ) (V := Pt) (P := Pt) B) this
  · intro h
    have hAm : A ∈ line[ℝ, B, C] := by rw [← h]; exact AffineSubspace.self_mem_mk' _ _
    exact hc ((mem_line_iff hBC).mp hAm)

/-- I.39 is true: the case `E = B`, `F = C` of I.40. -/
theorem Prop39_true : Prop39 := by
  intro A B C D hABC hDBC hside harea
  exact Prop40_true A B C D B C hABC hDBC (left_mem_affineSpan_pair ℝ B C)
    (right_mem_affineSpan_pair ℝ B C) rfl hside harea

/-- I.41 is true: the parallel sides force `D = A + C - B`; then the parallelogram has area
`2 · |cross (A - B) (C - B)| · area T0` and the triangle `EBC`, with `E - A` parallel to `C - B`, has area
`|cross (A - B) (C - B)| · area T0`. -/
theorem Prop41_true : Prop41 := by
  intro A B C D E hABC hp1 hp2 hE
  have hc := cross_ne_zero_of_ai hABC
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair,
    vectorSpan_pair] at hp1 hp2
  have m1 : D -ᵥ C ∈ ℝ ∙ (A -ᵥ B) := by rw [hp1]; exact Submodule.mem_span_singleton_self _
  have m2 : A -ᵥ D ∈ ℝ ∙ (B -ᵥ C) := by rw [← hp2]; exact Submodule.mem_span_singleton_self _
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp m1
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp m2
  have hα0 := congrArg (fun w : Pt => w 0) hα
  have hα1 := congrArg (fun w : Pt => w 1) hα
  have hβ0 := congrArg (fun w : Pt => w 0) hβ
  have hβ1 := congrArg (fun w : Pt => w 1) hβ
  simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hα0 hα1 hβ0 hβ1
  have hα' : (α - 1) * cross (A - B) (C - B) = 0 := by
    simp only [cross, PiLp.sub_apply]
    linear_combination (C 1 - B 1) * hα0 - (C 0 - B 0) * hα1 + (C 1 - B 1) * hβ0 - (C 0 - B 0) * hβ1
  have hα1' : α = 1 := by have := (mul_eq_zero.mp hα').resolve_right hc; linarith
  subst hα1'
  have hD : D = A + C - B := by
    ext i; fin_cases i <;> simp <;> linarith
  subst hD
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hE
  rw [area_para, area_tri]
  have : cross (AffineMap.lineMap A (A + C - B) t - B) (C - B) = cross (A - B) (C - B) := by
    simp [cross, AffineMap.lineMap_apply]; ring
  rw [this]



/-- I.42 is possible: the construction of `core42`, after exchanging `B` and `C` if side `AC` is parallel to
the arm `YX`. -/
theorem Prop42_true : Prop42 := by
  intro A B C X Y Z hABC hXYZ
  have hA : Constructible {A, B, C, X, Y, Z} A := .base (by simp)
  have hB : Constructible {A, B, C, X, Y, Z} B := .base (by simp)
  have hC : Constructible {A, B, C, X, Y, Z} C := .base (by simp)
  have hX : Constructible {A, B, C, X, Y, Z} X := .base (by simp)
  have hY : Constructible {A, B, C, X, Y, Z} Y := .base (by simp)
  have hZ : Constructible {A, B, C, X, Y, Z} Z := .base (by simp)
  have hc : cross (B - A) (C - A) ≠ 0 := by
    have h := cross_ne_zero_of_ai hABC
    intro h0; apply h
    rw [show cross (A - B) (C - B) = - cross (B - A) (C - A) by simp [cross]; ring, h0, neg_zero]
  have huw := cross_ne_zero_of_ai hXYZ
  have hu0 : X - Y ≠ 0 := by intro h; apply huw; rw [h]; simp [cross]
  by_cases hCu : cross (C - A) (X - Y) = 0
  · have hBu : cross (B - A) (X - Y) ≠ 0 := by
      intro hBu
      apply hc
      obtain ⟨b, hb⟩ := exists_smul_of_cross hu0 hBu
      obtain ⟨c, hc'⟩ := exists_smul_of_cross hu0 hCu
      rw [hb, hc', cross_smul_left, cross_smul_right, cross_self]; ring
    have hc2 : cross (C - A) (B - A) ≠ 0 := by
      intro h; apply hc; rw [cross_swap, h, neg_zero]
    obtain ⟨K, L, M, N, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      core42 hA hC hB hX hY hZ hc2 huw hBu
    refine ⟨K, L, M, N, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
    rw [h9, Set.pair_comm]
  · exact core42 hA hB hC hX hY hZ hc huw hCu

end

/-!
## Propositions 43–46

Heiberg's text (Teubner 1883), formalized in the plane `Pt` of `OldestOpen.Euclid.Basic`. None of these four
enunciations is damaged or emended; each is formalized as Heiberg prints it.

Conventions (shared with the other Book I propositions):
- A parallelogram `ABCD` (vertices in order, sides `AB, BC, CD, DA`) is a four-sided figure whose opposite sides lie
  on parallel lines, `line[ℝ, A, B] ∥ line[ℝ, D, C]` and `line[ℝ, A, D] ∥ line[ℝ, B, C]`, with the non-degeneracy
  Euclid's figure takes for granted, `AffineIndependent ℝ ![A, B, C]`. (These force `D = A + C - B`.)
- A triangle is three affinely independent points; a "given rectilineal angle" is given by three non-collinear
  points `X, Y, Z` (vertex `Y`), so `0 < ∠ X Y Z < π`.
- "Equal" figures (from I.35 on): equal area, `area (convexHull ℝ {…})`.
- Constructions: `∀` given points, `∃` the new points, each `Constructible` (straightedge and compass, Postulates
  1–3) from the given points, with the required property.

All four entries are proved below (`Prop43_true` … `Prop46_true`). The proofs work in Cartesian coordinates: the
helper namespace `Prop43to46Aux` provides the 2×2 determinant `det2`, area formulas (triangle: `|det2| / 2`, from
Mathlib's simplex volume; parallelogram: `|det2|`, from Mathlib's parallelepiped volume), and a small
straightedge-and-compass toolbox (point reflection, midpoint, translation, intersection of two non-parallel lines,
copying an angle).
-/

section

open EuclideanGeometry Affine
open scoped Real Pointwise

/-- **euclid-i-prop-43** (Elements I.43). In any parallelogram the complements of the parallelograms about the
diameter are equal to one another.

Euclid's figure (letters as in Heath): parallelogram `ABCD` with diameter `AC`; `K` on `AC` (strictly between `A`
and `C`, as in the figure); through `K` the straight line `EKF` parallel to `BC` (`E` on `AB`, `F` on `DC`) and the
straight line `HKG` parallel to `AB` (`H` on `AD`, `G` on `BC`). The parallelograms about the diameter are `AEKH` and
`KGCF`; the complements are `EBGK` and `HKFD`, and they are equal in area. -/
def Prop43 : Prop :=
  ∀ A B C D E F G H K : Pt,
    -- `ABCD` is a parallelogram
    AffineIndependent ℝ ![A, B, C] →
    line[ℝ, A, B] ∥ line[ℝ, D, C] → line[ℝ, A, D] ∥ line[ℝ, B, C] →
    -- `K` on the diameter `AC`
    Sbtw ℝ A K C →
    -- `EKF` through `K` parallel to `BC`, cutting `AB` at `E` and `DC` at `F`
    E ∈ line[ℝ, A, B] → F ∈ line[ℝ, D, C] → K ∈ line[ℝ, E, F] → line[ℝ, E, F] ∥ line[ℝ, B, C] →
    -- `HKG` through `K` parallel to `AB`, cutting `AD` at `H` and `BC` at `G`
    H ∈ line[ℝ, A, D] → G ∈ line[ℝ, B, C] → K ∈ line[ℝ, H, G] → line[ℝ, H, G] ∥ line[ℝ, A, B] →
    -- the complements `EBGK` and `HKFD` are equal
    area (convexHull ℝ {E, B, G, K}) = area (convexHull ℝ {H, K, F, D})

/-- **euclid-i-prop-44** (Elements I.44). To a given straight line to apply, in a given rectilineal angle, a
parallelogram equal to a given triangle.

Given: the straight line `AB` (`A ≠ B`), the triangle `PQR` (Euclid's `Γ`), the rectilineal angle `XYZ` (Euclid's
`Δ`, vertex `Y`). "Apply to `AB`" (παραβάλλειν παρά): `AB` is a whole side of the parallelogram. Required:
constructible `M`, `L` such that `ABML` is a parallelogram (Euclid's `ΛΒ`), the angle `ABM` equals the given angle,
and `ABML` is equal in area to the triangle. -/
def Prop44 : Prop :=
  ∀ A B P Q R X Y Z : Pt,
    A ≠ B → AffineIndependent ℝ ![P, Q, R] → AffineIndependent ℝ ![X, Y, Z] →
    ∃ M L : Pt,
      Constructible {A, B, P, Q, R, X, Y, Z} M ∧ Constructible {A, B, P, Q, R, X, Y, Z} L ∧
      -- `ABML` is a parallelogram
      AffineIndependent ℝ ![A, B, M] ∧
      line[ℝ, A, B] ∥ line[ℝ, L, M] ∧ line[ℝ, A, L] ∥ line[ℝ, B, M] ∧
      -- in the given angle
      ∠ A B M = ∠ X Y Z ∧
      -- equal to the given triangle
      area (convexHull ℝ {A, B, M, L}) = area (convexHull ℝ {P, Q, R})

/-- **euclid-i-prop-45** (Elements I.45). To construct, in a given rectilineal angle, a parallelogram equal to a
given rectilineal figure.

FIDELITY CHOICE: a "rectilineal figure" (εὐθύγραμμον, a figure bounded by straight lines, Def. 19) is given as a
nonempty finite union of triangles `P i Q i R i` (`i : Fin n`, `0 < n`) with pairwise disjoint interiors. Every
simple polygon is such a union (triangulation); Euclid's own proof cuts his four-sided `ΑΒΓΔ` by the diagonal `ΔΒ`
into two such triangles. The given points are the triangles' vertices and the angle's three points `X, Y, Z`
(vertex `Y`). Required: a parallelogram `KFLM` (Euclid's letters), all four vertices constructible, with the angle
`FKM` equal to the given angle and the area of the figure. Since no line is given, all four vertices are
constructed. -/
def Prop45 : Prop :=
  ∀ (n : ℕ) (P Q R : Fin n → Pt) (X Y Z : Pt),
    0 < n →
    (∀ i, AffineIndependent ℝ ![P i, Q i, R i]) →
    Pairwise (fun i j => Disjoint (interior (convexHull ℝ {P i, Q i, R i}))
      (interior (convexHull ℝ {P j, Q j, R j}))) →
    AffineIndependent ℝ ![X, Y, Z] →
    ∃ K F L M : Pt,
      Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) K ∧
      Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) F ∧
      Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) L ∧
      Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) M ∧
      -- `KFLM` is a parallelogram
      AffineIndependent ℝ ![K, F, L] ∧
      line[ℝ, K, F] ∥ line[ℝ, M, L] ∧ line[ℝ, K, M] ∥ line[ℝ, F, L] ∧
      -- in the given angle
      ∠ F K M = ∠ X Y Z ∧
      -- equal to the given rectilineal figure
      area (convexHull ℝ {K, F, L, M}) = area (⋃ i, convexHull ℝ {P i, Q i, R i})

/-- **euclid-i-prop-46** (Elements I.46). On a given straight line to describe a square.

"Describe on `AB`" (ἀναγράφειν ἀπό): `AB` is a side of the square. A square (Def. 22) is equilateral and
right-angled. Required: constructible `D`, `E` with `ADEB` a square (Euclid's letters): its four sides `AD, DE, EB, BA`
equal and its four angles right. These conditions force `D` and `E` to lie on one side of `AB` and `ADEB` to be a
genuine square; either side is allowed. -/
def Prop46 : Prop :=
  ∀ A B : Pt, A ≠ B →
    ∃ D E : Pt, Constructible {A, B} D ∧ Constructible {A, B} E ∧
      dist A D = dist A B ∧ dist D E = dist A B ∧ dist E B = dist A B ∧
      ∠ B A D = π / 2 ∧ ∠ A D E = π / 2 ∧ ∠ D E B = π / 2 ∧ ∠ E B A = π / 2

/-! ### Helpers: coordinates, area, straightedge and compass -/

namespace Prop43to46Aux

/-- The 2×2 determinant (cross product) of two vectors of the plane. -/
noncomputable def det2 (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

lemma ext2 {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

lemma inner2 (p q : Pt) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma norm_sq2 (p : Pt) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner2]; ring

lemma dist_sq2 (p q : Pt) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq2]; simp

lemma dist_eq_of_sq {p q r s : Pt} (h : dist p q ^ 2 = dist r s ^ 2) : dist p q = dist r s :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 h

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

lemma par_det {a b c d : Pt} (h : line[ℝ, a, b] ∥ line[ℝ, c, d]) : det2 (b - a) (d - c) = 0 := by
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair,
    Submodule.span_singleton_eq_span_singleton] at h
  obtain ⟨z, hz⟩ := h
  have h0 := congrArg (fun v : Pt => v 0) hz
  have h1 := congrArg (fun v : Pt => v 1) hz
  simp only [Units.smul_def, PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply, smul_eq_mul] at h0 h1
  simp only [det2, PiLp.sub_apply]
  linear_combination (b 0 - a 0) * h1 - (b 1 - a 1) * h0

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

lemma finrank_Pt : Module.finrank ℝ Pt = 2 := finrank_euclideanSpace_fin

lemma norm_mul_sin (u v : Pt) :
    ‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v) = |det2 u v| := by
  rw [mul_comm, InnerProductGeometry.sin_angle_mul_norm_mul_norm, inner2, inner2, inner2]
  have : (u 0 * u 0 + u 1 * u 1) * (v 0 * v 0 + v 1 * v 1) - (u 0 * v 0 + u 1 * v 1) * (u 0 * v 0 + u 1 * v 1)
      = (det2 u v) ^ 2 := by unfold det2; ring
  rw [this, Real.sqrt_sq_eq_abs]

lemma area_tri {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) :
    area (convexHull ℝ {a, b, c}) = |det2 (b - a) (c - a)| / 2 := by
  let t : Affine.Triangle ℝ Pt := ⟨![a, b, c], h⟩
  have h1 : convexHull ℝ {a, b, c} = t.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    congr 1
    simp only [t, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  have h2 := Affine.Simplex.volume_eq_volume_real_closedInterior finrank_Pt t
  have h3 := t.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  unfold area
  rw [h1, ← MeasureTheory.measureReal_def, ← h2, h3]
  have e0 : t.points 0 = a := rfl
  have e1 : t.points 1 = b := rfl
  have e2 : t.points 2 = c := rfl
  rw [e0, e1, e2]
  rw [EuclideanGeometry.angle, dist_eq_norm_vsub Pt a b, dist_comm b c, dist_eq_norm_vsub Pt c b]
  rw [mul_assoc (2⁻¹ : ℝ), mul_assoc (2⁻¹ : ℝ), norm_mul_sin]
  have : det2 (a -ᵥ b) (c -ᵥ b) = - det2 (b - a) (c - a) := by simp [det2]; ring
  rw [this, abs_neg]; ring

lemma area_pgram {a b c d : Pt} (hc : c = b + (d - a)) :
    area (convexHull ℝ {a, b, c, d}) = |det2 (b - a) (d - a)| := by
  have hset : ({a, b, c, d} : Set Pt) = a +ᵥ ∑ i, ({0, ![b - a, d - a] i} : Set Pt) := by
    rw [Fin.sum_univ_two]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_vadd_set, Set.mem_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, vadd_eq_add]
    constructor
    · rintro (h | h | h | h) <;> rw [h]
      · exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by simp⟩, by simp⟩
      · exact ⟨b - a, ⟨b - a, Or.inr rfl, 0, Or.inl rfl, by simp⟩, by abel⟩
      · exact ⟨(b - a) + (d - a), ⟨b - a, Or.inr rfl, d - a, Or.inr rfl, rfl⟩, by rw [hc]; abel⟩
      · exact ⟨d - a, ⟨0, Or.inl rfl, d - a, Or.inr rfl, by simp⟩, by abel⟩
    · rintro ⟨y, ⟨p, hp, q, hq, rfl⟩, rfl⟩
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · left; simp
      · right; right; right; abel
      · right; left; abel
      · right; right; left; rw [hc]; abel
  unfold area
  rw [hset, convexHull_vadd, ← parallelepiped_eq_convexHull, MeasureTheory.measure_vadd,
    ← (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume,
    MeasureTheory.Measure.addHaar_parallelepiped, ENNReal.toReal_ofReal (abs_nonneg _)]
  congr 1
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, det2]
  ring


lemma nsq_pos {b c : Pt} (h : b ≠ c) : 0 < (c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2 := by
  rcases ne_iff2.1 h with h0 | h0
  · have : c 0 - b 0 ≠ 0 := sub_ne_zero.2 (Ne.symm h0)
    positivity
  · have : c 1 - b 1 ≠ 0 := sub_ne_zero.2 (Ne.symm h0)
    positivity

variable {S : Set Pt}

/-- Point reflection of `a` in `m` (I.3 on the line `am`). -/
lemma C_reflect {a m : Pt} (ha : Constructible S a) (hm : Constructible S m) :
    Constructible S (m + (m - a)) := by
  by_cases h : a = m
  · subst h; simpa using hm
  · refine Constructible.lineCircle ha hm hm ha h ?_ ?_
    · rw [mem_line_iff]; exact ⟨2, ext2 (by simp; ring) (by simp; ring)⟩
    · rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_sub_rev]

/-- Intersection of two non-parallel lines through obtained points. -/
lemma C_inter {a b c d p : Pt} (ha : Constructible S a) (hb : Constructible S b)
    (hc : Constructible S c) (hd : Constructible S d) (hnd : det2 (b - a) (d - c) ≠ 0)
    (hp1 : det2 (b - a) (p - a) = 0) (hp2 : det2 (d - c) (p - c) = 0) : Constructible S p := by
  have hab : a ≠ b := by rintro rfl; apply hnd; simp [det2]
  have hcd : c ≠ d := by rintro rfl; apply hnd; simp [det2]
  refine Constructible.lineLine ha hb hc hd hab hcd ?_ ((mem_line_det hab).2 hp1)
    ((mem_line_det hcd).2 hp2)
  intro heq
  have h1 : det2 (b - a) (c - a) = 0 := by
    rw [← mem_line_det hab, heq]; exact left_mem_affineSpan_pair ℝ c d
  have h2 : det2 (b - a) (d - a) = 0 := by
    rw [← mem_line_det hab, heq]; exact right_mem_affineSpan_pair ℝ c d
  apply hnd
  simp only [det2, PiLp.sub_apply] at h1 h2 ⊢
  linear_combination h2 - h1

/-- The apex of an equilateral triangle on `bc` (when `s ^ 2 = 3 / 4`). -/
noncomputable def apex (b c : Pt) (s : ℝ) : Pt :=
  !₂[(b 0 + c 0) / 2 - s * (c 1 - b 1), (b 1 + c 1) / 2 + s * (c 0 - b 0)]

lemma C_apex {b c : Pt} (hb : Constructible S b) (hc : Constructible S c) (hbc : b ≠ c) {s : ℝ}
    (hs : s ^ 2 = 3 / 4) : Constructible S (apex b c s) := by
  refine Constructible.circleCircle hb hc hc hb hbc ?_ ?_
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [apex]
    linear_combination ((c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2) * hs
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [apex]
    linear_combination ((c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2) * hs

lemma sqrt3_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The midpoint (I.10). -/
lemma C_mid {b c : Pt} (hb : Constructible S b) (hc : Constructible S c) :
    Constructible S ((1 / 2 : ℝ) • (b + c)) := by
  by_cases hbc : b = c
  · subst hbc; convert hb using 1; apply ext2 <;> simp <;> ring
  · have hs : 0 < Real.sqrt 3 / 2 := by positivity
    have h3' : (-(Real.sqrt 3 / 2)) ^ 2 = 3 / 4 := by rw [neg_sq, sqrt3_sq]
    have he1 := C_apex hb hc hbc sqrt3_sq
    have he2 := C_apex hb hc hbc h3'
    have hn := nsq_pos hbc
    refine C_inter he1 he2 hb hc ?_ ?_ ?_
    · have : det2 (apex b c (-(Real.sqrt 3 / 2)) - apex b c (Real.sqrt 3 / 2)) (c - b)
          = 2 * (Real.sqrt 3 / 2) * ((c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2) := by
        simp [apex, det2]; ring
      rw [this]; positivity
    · simp [apex, det2]; ring
    · simp [det2]; ring

/-- Translation: `c + (b - a)` (I.31 twice). -/
lemma C_trans {a b c : Pt} (ha : Constructible S a) (hb : Constructible S b)
    (hc : Constructible S c) : Constructible S (c + (b - a)) := by
  have := C_reflect ha (C_mid hb hc)
  convert this using 1
  apply ext2 <;> simp <;> ring


lemma angle_right_of_inner {a b c : Pt} (h : (a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1) = 0) :
    ∠ a b c = π / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner2]
  simpa using h

lemma rank_Pt : 1 < Module.rank ℝ Pt := by
  rw [← Module.finrank_eq_rank, finrank_Pt]; norm_num

/-- Copy the angle `XYZ` to the ray `BA` (I.23). -/
lemma copy_angle {A B X Y Z : Pt} (hA : Constructible S A) (hB : Constructible S B)
    (hX : Constructible S X) (hY : Constructible S Y) (hZ : Constructible S Z)
    (hAB : A ≠ B) (hXY : X ≠ Y) (hZY : Z ≠ Y) :
    ∃ M0, Constructible S M0 ∧ M0 ≠ B ∧ ∠ A B M0 = ∠ X Y Z := by
  have hu : 0 < ‖X - Y‖ := norm_pos_iff.2 (sub_ne_zero.2 hXY)
  have hw : 0 < ‖Z - Y‖ := norm_pos_iff.2 (sub_ne_zero.2 hZY)
  have ha : 0 < ‖A - B‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB)
  obtain ⟨u, hu_def⟩ : ∃ u, u = X - Y := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w, w = Z - Y := ⟨_, rfl⟩
  obtain ⟨e, he_def⟩ : ∃ e : Pt, e = ‖A - B‖⁻¹ • (A - B) := ⟨_, rfl⟩
  rw [← hu_def] at hu
  rw [← hw_def] at hw
  have hne : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
  have hX' : Constructible S (B + u) := by rw [hu_def]; exact C_trans hY hX hB
  have hZ' : Constructible S (B + w) := by rw [hw_def]; exact C_trans hY hZ hB
  have hA2 : Constructible S (B + ‖u‖ • e) := by
    refine Constructible.lineCircle hB hA hB hX' (Ne.symm hAB) ?_ ?_
    · rw [mem_line_iff]; exact ⟨‖u‖ * ‖A - B‖⁻¹, by rw [he_def, smul_smul]⟩
    · rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul, hne,
        Real.norm_eq_abs, abs_of_pos hu, mul_one]
  have hR2 : Constructible S (B + ‖u‖ • e + ((B + w) - (B + u))) := C_trans hX' hZ' hA2
  have hsph : IsConnected (Metric.sphere B ‖w‖) := isConnected_sphere rank_Pt B hw.le
  have hp1 : B + ‖w‖ • e ∈ Metric.sphere B ‖w‖ := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, hne, Real.norm_eq_abs, abs_of_pos hw,
      mul_one]
  have hp2 : B - ‖w‖ • e ∈ Metric.sphere B ‖w‖ := by
    rw [mem_sphere_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul, hne, Real.norm_eq_abs,
      abs_of_pos hw, mul_one]
  have hf1 : dist (B + ‖w‖ • e) (B + ‖u‖ • e) = |‖w‖ - ‖u‖| := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hne, mul_one, Real.norm_eq_abs]
  have hf2 : dist (B - ‖w‖ • e) (B + ‖u‖ • e) = ‖w‖ + ‖u‖ := by
    have : B - ‖w‖ • e - (B + ‖u‖ • e) = (-(‖w‖ + ‖u‖)) • e := by
      apply ext2 <;> simp <;> ring
    rw [dist_eq_norm, this, norm_smul, hne, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
  obtain ⟨M0, hM0s, hM0d⟩ : ∃ M0 ∈ Metric.sphere B ‖w‖, dist M0 (B + ‖u‖ • e) = ‖w - u‖ := by
    have := hsph.isPreconnected.intermediate_value hp1 hp2
      (f := fun p => dist p (B + ‖u‖ • e)) (continuous_id.dist continuous_const).continuousOn
    simp only [hf1, hf2] at this
    exact this ⟨abs_norm_sub_norm_le w u, norm_sub_le w u⟩
  have hM0B : dist M0 B = ‖w‖ := hM0s
  refine ⟨M0, Constructible.circleCircle hB hZ' hA2 hR2 ?_ ?_ ?_, ?_, ?_⟩
  · intro h
    have h' : ‖u‖ • e = 0 := by
      have := congrArg (fun p => p - B) h; simpa using this.symm
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact hu.ne' h''
    · rw [h'', norm_zero] at hne; exact zero_ne_one hne
  · rw [hM0B, dist_eq_norm, add_sub_cancel_left]
  · rw [hM0d, dist_eq_norm, add_sub_cancel_left, add_sub_add_left_eq_sub]
  · intro h; rw [h, dist_self] at hM0B; exact hw.ne hM0B
  · have hang1 : ∠ A B M0 = ∠ (B + ‖u‖ • e) B M0 := by
      simp only [EuclideanGeometry.angle, vsub_eq_sub]
      rw [add_sub_cancel_left, he_def, smul_smul,
        InnerProductGeometry.angle_smul_left_of_pos _ _ (by positivity)]
    have hang2 : ∠ X Y Z = ∠ (B + u) B (B + w) := by
      simp only [EuclideanGeometry.angle, vsub_eq_sub]
      rw [add_sub_cancel_left, add_sub_cancel_left, hu_def, hw_def]
    rw [hang1, hang2]
    have l1 := EuclideanGeometry.law_cos (B + ‖u‖ • e) B M0
    have l2 := EuclideanGeometry.law_cos (B + u) B (B + w)
    have d1 : dist (B + ‖u‖ • e) B = ‖u‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hne, Real.norm_eq_abs, abs_of_pos hu,
        mul_one]
    have d2 : dist (B + u) B = ‖u‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    have d3 : dist (B + w) B = ‖w‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    have d4 : dist (B + ‖u‖ • e) M0 = ‖w - u‖ := by rw [dist_comm, hM0d]
    have d5 : dist (B + u) (B + w) = ‖w - u‖ := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, norm_sub_rev]
    rw [d1, hM0B, d4] at l1
    rw [d2, d3, d5] at l2
    have hcos : Real.cos (∠ (B + ‖u‖ • e) B M0) = Real.cos (∠ (B + u) B (B + w)) := by
      have h0 : 2 * ‖u‖ * ‖w‖ * (Real.cos (∠ (B + ‖u‖ • e) B M0) - Real.cos (∠ (B + u) B (B + w)))
          = 0 := by linarith
      have hpos : 2 * ‖u‖ * ‖w‖ ≠ 0 := by positivity
      have := (mul_eq_zero.1 h0).resolve_left hpos
      linarith
    exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
      ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ hcos

lemma det_ne_of_angle {A B M0 X Y Z : Pt} (hAB : A ≠ B) (hM0 : M0 ≠ B)
    (hXYZ : AffineIndependent ℝ ![X, Y, Z]) (h : ∠ A B M0 = ∠ X Y Z) :
    det2 (A - B) (M0 - B) ≠ 0 := by
  intro hd
  have hcol : Collinear ℝ ({A, B, M0} : Set Pt) := by
    by_contra hc
    have := affInd_iff.1 (affineIndependent_iff_not_collinear_set.2 hc)
    apply this
    simp only [det2, PiLp.sub_apply] at hd ⊢
    linear_combination -hd
  have hnc : ¬ Collinear ℝ ({X, Y, Z} : Set Pt) := affineIndependent_iff_not_collinear_set.1 hXYZ
  have h0 := angle_pos_of_not_collinear hnc
  have hπ := angle_lt_pi_of_not_collinear hnc
  rcases collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.1 hcol with h1 | h1 | h1 | h1
  · exact hAB h1
  · exact hM0 h1
  · rw [h] at h1; linarith
  · rw [h] at h1; linarith

/-- Through the point `N`, a parallel to `AB` cut by the line `BM0` (I.31). -/
lemma finish_pos {A B M0 N : Pt} (hA : Constructible S A) (hB : Constructible S B)
    (hM0 : Constructible S M0) (hN : Constructible S N)
    (hpos : 0 < det2 (A - B) (N - B) * det2 (A - B) (M0 - B)) :
    ∃ M, Constructible S M ∧ ∠ A B M = ∠ A B M0 ∧
      det2 (A - B) (M - B) = det2 (A - B) (N - B) := by
  have hδ : det2 (A - B) (M0 - B) ≠ 0 := by
    intro h; rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨l, hl⟩ : ∃ l, l = det2 (A - B) (N - B) / det2 (A - B) (M0 - B) := ⟨_, rfl⟩
  have hl0 : 0 < l := by
    have := div_pos hpos (mul_self_pos.2 hδ)
    rwa [mul_div_mul_right _ _ hδ, ← hl] at this
  have hlδ : l * det2 (A - B) (M0 - B) = det2 (A - B) (N - B) := by
    rw [hl, div_mul_cancel₀ _ hδ]
  have hW := C_trans hB hA hN
  have hdet : det2 (A - B) (B + l • (M0 - B) - B) = l * det2 (A - B) (M0 - B) := by
    simp [det2]; ring
  refine ⟨B + l • (M0 - B), C_inter hN hW hB hM0 ?_ ?_ ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left]; exact hδ
  · rw [add_sub_cancel_left]
    have : det2 (A - B) (B + l • (M0 - B) - N)
        = l * det2 (A - B) (M0 - B) - det2 (A - B) (N - B) := by simp [det2]; ring
    rw [this, hlδ, sub_self]
  · simp [det2]; ring
  · simp only [EuclideanGeometry.angle, vsub_eq_sub]
    rw [add_sub_cancel_left, InnerProductGeometry.angle_smul_right_of_pos _ _ hl0]
  · rw [hdet, hlδ]

/-- I.44 in coordinates: a parallelogram on `AB` in the angle `XYZ` whose area is
`|det2 (A - B) (N - B)|`. -/
lemma finish {A B X Y Z N : Pt} (hA : Constructible S A) (hB : Constructible S B)
    (hX : Constructible S X) (hY : Constructible S Y) (hZ : Constructible S Z)
    (hN : Constructible S N) (hAB : A ≠ B) (hXYZ : AffineIndependent ℝ ![X, Y, Z])
    (hT : det2 (A - B) (N - B) ≠ 0) :
    ∃ M, Constructible S M ∧ ∠ A B M = ∠ X Y Z ∧
      |det2 (A - B) (M - B)| = |det2 (A - B) (N - B)| := by
  have hXYZ' := affInd_iff.1 hXYZ
  have hXY : X ≠ Y := by rintro rfl; apply hXYZ'; simp [det2]
  have hZY : Z ≠ Y := by rintro rfl; apply hXYZ'; simp [det2]; ring
  obtain ⟨M0, hM0, hM0B, hang⟩ := copy_angle hA hB hX hY hZ hAB hXY hZY
  have hδ := det_ne_of_angle hAB hM0B hXYZ hang
  rcases lt_or_gt_of_ne (mul_ne_zero hT hδ) with hneg | hpos
  · have hN' := C_reflect hN hB
    have e : det2 (A - B) (B + (B - N) - B) = - det2 (A - B) (N - B) := by simp [det2]; ring
    obtain ⟨M, hM, h1, h2⟩ := finish_pos hA hB hM0 hN' (by rw [e, neg_mul]; linarith)
    exact ⟨M, hM, h1.trans hang, by rw [h2, e, abs_neg]⟩
  · obtain ⟨M, hM, h1, h2⟩ := finish_pos hA hB hM0 hN hpos
    exact ⟨M, hM, h1.trans hang, by rw [h2]⟩

/-- A point `N` such that the parallelogram on `BA`, `BN` has the area of the triangle `PQR`
(up to sign of `det2`): move `R` parallel to `PQ` onto the line `AB` (I.37), rescale along `PQ`
(intercept theorem, I.31) and halve (I.10). -/
lemma area_point_aux {A B P Q R : Pt} (hA : Constructible S A) (hB : Constructible S B)
    (hP : Constructible S P) (hQ : Constructible S Q) (hR : Constructible S R)
    (hq : det2 (A - B) (Q - P) ≠ 0) :
    ∃ N, Constructible S N ∧ |det2 (A - B) (N - B)| = |det2 (Q - P) (R - P)| / 2 := by
  have hQ' := C_trans hP hQ hB
  have hR' := C_trans hP hR hB
  have hT' := C_trans hB hQ' hR'
  have hqa : det2 (Q - P) (A - B) ≠ 0 := by
    intro h; apply hq; simp only [det2, PiLp.sub_apply] at h ⊢; linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = det2 (Q - P) (R - P) / det2 (Q - P) (A - B) := ⟨_, rfl⟩
  have hρq : ρ * det2 (Q - P) (A - B) = det2 (Q - P) (R - P) := by rw [hρ, div_mul_cancel₀ _ hqa]
  have hR2 : Constructible S (B + ρ • (A - B)) := by
    refine C_inter hR' hT' hB hA ?_ ?_ ?_
    · have : det2 (B + (R - P) + (B + (Q - P) - B) - (B + (R - P))) (A - B)
          = det2 (Q - P) (A - B) := by simp [det2]
      rw [this]; exact hqa
    · have : det2 (B + (R - P) + (B + (Q - P) - B) - (B + (R - P)))
          (B + ρ • (A - B) - (B + (R - P)))
          = ρ * det2 (Q - P) (A - B) - det2 (Q - P) (R - P) := by simp [det2]; ring
      rw [this, hρq, sub_self]
    · simp [det2]; ring
  have hU := C_trans hA hQ' hR2
  have hN1 : Constructible S (B + ρ • (Q - P)) := by
    refine C_inter hB hQ' hR2 hU ?_ ?_ ?_
    · have : det2 (B + (Q - P) - B) (B + ρ • (A - B) + (B + (Q - P) - A) - (B + ρ • (A - B)))
          = - det2 (Q - P) (A - B) := by simp [det2]; ring
      rw [this]; exact neg_ne_zero.2 hqa
    · simp [det2]; ring
    · simp [det2]; ring
  refine ⟨_, C_mid hB hN1, ?_⟩
  have : det2 (A - B) ((1 / 2 : ℝ) • (B + (B + ρ • (Q - P))) - B)
      = - (ρ * det2 (Q - P) (A - B)) / 2 := by simp [det2]; ring
  rw [this, hρq, abs_div, abs_neg, abs_two]

lemma area_point {A B P Q R : Pt} (hA : Constructible S A) (hB : Constructible S B)
    (hP : Constructible S P) (hQ : Constructible S Q) (hR : Constructible S R) (hAB : A ≠ B)
    (hD : det2 (Q - P) (R - P) ≠ 0) :
    ∃ N, Constructible S N ∧ det2 (A - B) (N - B) = |det2 (Q - P) (R - P)| / 2 := by
  obtain ⟨N, hN, hNv⟩ : ∃ N, Constructible S N ∧
      |det2 (A - B) (N - B)| = |det2 (Q - P) (R - P)| / 2 := by
    by_cases hq : det2 (A - B) (Q - P) = 0
    · have hr : det2 (A - B) (R - P) ≠ 0 := by
        intro hr
        apply hD
        simp only [det2, PiLp.sub_apply] at hq hr ⊢
        rcases ne_iff2.1 hAB with h0 | h0
        · have h0' : A 0 - B 0 ≠ 0 := sub_ne_zero.2 h0
          have : (A 0 - B 0) * ((Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)) = 0 := by
            linear_combination (Q 0 - P 0) * hr - (R 0 - P 0) * hq
          exact (mul_eq_zero.1 this).resolve_left h0'
        · have h0' : A 1 - B 1 ≠ 0 := sub_ne_zero.2 h0
          have : (A 1 - B 1) * ((Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)) = 0 := by
            linear_combination (Q 1 - P 1) * hr - (R 1 - P 1) * hq
          exact (mul_eq_zero.1 this).resolve_left h0'
      obtain ⟨N, hN, hNv⟩ := area_point_aux hA hB hP hR hQ hr
      refine ⟨N, hN, ?_⟩
      rw [hNv]
      have : det2 (R - P) (Q - P) = - det2 (Q - P) (R - P) := by simp [det2]; ring
      rw [this, abs_neg]
    · exact area_point_aux hA hB hP hQ hR hq
  rcases le_or_gt 0 (det2 (A - B) (N - B)) with hpos | hneg
  · exact ⟨N, hN, by rw [← hNv, abs_of_nonneg hpos]⟩
  · refine ⟨B + (B - N), C_reflect hN hB, ?_⟩
    have : det2 (A - B) (B + (B - N) - B) = - det2 (A - B) (N - B) := by simp [det2]; ring
    rw [this, ← hNv, abs_of_neg hneg]

lemma area_union {n : ℕ} (P Q R : Fin n → Pt) (hind : ∀ i, AffineIndependent ℝ ![P i, Q i, R i])
    (hdisj : Pairwise fun i j => Disjoint (interior (convexHull ℝ {P i, Q i, R i}))
      (interior (convexHull ℝ {P j, Q j, R j}))) :
    area (⋃ i, convexHull ℝ {P i, Q i, R i}) = ∑ i, |det2 (Q i - P i) (R i - P i)| / 2 := by
  have hcpt : ∀ i, IsCompact (convexHull ℝ ({P i, Q i, R i} : Set Pt)) := fun i =>
    (Set.toFinite _).isCompact_convexHull ℝ
  unfold area
  rw [MeasureTheory.measure_iUnion₀ ?_ (fun i => (hcpt i).isClosed.measurableSet.nullMeasurableSet),
    tsum_fintype, ENNReal.toReal_sum (fun i _ => (hcpt i).measure_lt_top.ne)]
  · exact Finset.sum_congr rfl (fun i _ => area_tri (hind i))
  · intro i j hij
    change MeasureTheory.volume (_ ∩ _) = 0
    apply MeasureTheory.measure_mono_null (t := frontier (convexHull ℝ {P i, Q i, R i}) ∪
      frontier (convexHull ℝ {P j, Q j, R j}))
    · rintro x ⟨hxi, hxj⟩
      by_cases h : x ∈ interior (convexHull ℝ ({P i, Q i, R i} : Set Pt))
      · right
        show x ∈ closure _ \ interior _
        exact ⟨subset_closure hxj, fun h' => Set.disjoint_left.1 (hdisj hij) h h'⟩
      · left
        show x ∈ closure _ \ interior _
        exact ⟨subset_closure hxi, h⟩
    · exact MeasureTheory.measure_union_null
        (Convex.addHaar_frontier _ (convex_convexHull ℝ _))
        (Convex.addHaar_frontier _ (convex_convexHull ℝ _))

lemma sum_point {A B : Pt} (hA : Constructible S A) (hB : Constructible S B) (hAB : A ≠ B)
    {n : ℕ} (P Q R : Fin n → Pt) (hP : ∀ i, Constructible S (P i))
    (hQ : ∀ i, Constructible S (Q i)) (hR : ∀ i, Constructible S (R i))
    (hD : ∀ i, det2 (Q i - P i) (R i - P i) ≠ 0) (s : Finset (Fin n)) :
    ∃ N, Constructible S N ∧
      det2 (A - B) (N - B) = ∑ i ∈ s, |det2 (Q i - P i) (R i - P i)| / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨B, hB, by simp [det2]⟩
  | insert j s hj ih =>
    obtain ⟨N1, hN1, h1⟩ := ih
    obtain ⟨N2, hN2, h2⟩ := area_point hA hB (hP j) (hQ j) (hR j) hAB (hD j)
    refine ⟨N1 + (N2 - B), C_trans hB hN2 hN1, ?_⟩
    rw [Finset.sum_insert hj, ← h1, ← h2]
    simp [det2]; ring

end Prop43to46Aux

open Prop43to46Aux

/-! ### Proofs -/

/-- Euclid I.43 holds. -/
theorem Prop43_true : Prop43 := by
  intro A B C D E F G H K hABC hABDC hADBC hK hE hF hKEF hEFBC hH hG hKHG hHGAB
  have hΔ := affInd_iff.1 hABC
  have p1 := par_det hABDC
  have p2 := par_det hADBC
  simp only [det2, PiLp.sub_apply] at hΔ p1 p2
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
  obtain ⟨⟨t, -, rfl⟩, -, -⟩ := hK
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
  simp [AffineMap.lineMap_apply, det2] at q1 q2 hk0 hk1 hk'0 hk'1
  set Δ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) with hΔdef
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
  rw [area_pgram (c := B + t • (C - B)) (by apply ext2 <;> simp [AffineMap.lineMap_apply] <;> ring),
    area_pgram (c := A + (C - B) + t • (C - (A + (C - B))))
      (by apply ext2 <;> simp [AffineMap.lineMap_apply] <;> ring)]
  congr 1
  simp [det2, AffineMap.lineMap_apply]
  ring


/-- Euclid I.44: the construction exists. -/
theorem Prop44_true : Prop44 := by
  intro A B P Q R X Y Z hAB hPQR hXYZ
  have hA : Constructible {A, B, P, Q, R, X, Y, Z} A := .base (by simp)
  have hB : Constructible {A, B, P, Q, R, X, Y, Z} B := .base (by simp)
  have hP : Constructible {A, B, P, Q, R, X, Y, Z} P := .base (by simp)
  have hQ : Constructible {A, B, P, Q, R, X, Y, Z} Q := .base (by simp)
  have hR : Constructible {A, B, P, Q, R, X, Y, Z} R := .base (by simp)
  have hX : Constructible {A, B, P, Q, R, X, Y, Z} X := .base (by simp)
  have hY : Constructible {A, B, P, Q, R, X, Y, Z} Y := .base (by simp)
  have hZ : Constructible {A, B, P, Q, R, X, Y, Z} Z := .base (by simp)
  have hD := affInd_iff.1 hPQR
  have hpos : 0 < |det2 (Q - P) (R - P)| / 2 := div_pos (abs_pos.2 hD) two_pos
  obtain ⟨N, hN, hNv⟩ := area_point hA hB hP hQ hR hAB hD
  have hT : det2 (A - B) (N - B) ≠ 0 := by rw [hNv]; exact hpos.ne'
  obtain ⟨M, hM, hang, habs⟩ := finish hA hB hX hY hZ hN hAB hXYZ hT
  have hMB : det2 (A - B) (M - B) ≠ 0 := by
    intro h; rw [h, abs_zero] at habs; exact hT (abs_eq_zero.1 habs.symm)
  refine ⟨M, A + (M - B), hM, C_trans hB hM hA, ?_, ?_, ?_, hang, ?_⟩
  · rw [affInd_iff]; intro h; apply hMB
    simp only [det2, PiLp.sub_apply] at h ⊢; linarith
  · apply par_of_eq; abel
  · apply par_of_eq; abel
  · rw [area_pgram (a := A) (b := B) (c := M) (d := A + (M - B)) (by abel), area_tri hPQR]
    have : det2 (B - A) (A + (M - B) - A) = - det2 (A - B) (M - B) := by simp [det2]; ring
    rw [this, abs_neg, habs, hNv, abs_of_pos hpos]

/-- Euclid I.45: the construction exists. -/
theorem Prop45_true : Prop45 := by
  intro n P Q R X Y Z hn hind hdisj hXYZ
  have hP : ∀ i, Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) (P i) :=
    fun i => .base (by simp)
  have hQ : ∀ i, Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) (Q i) :=
    fun i => .base (by simp)
  have hR : ∀ i, Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) (R i) :=
    fun i => .base (by simp)
  have hX : Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) X := .base (by simp)
  have hY : Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) Y := .base (by simp)
  have hZ : Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ {X, Y, Z}) Z := .base (by simp)
  have hD : ∀ i, det2 (Q i - P i) (R i - P i) ≠ 0 := fun i => affInd_iff.1 (hind i)
  let i0 : Fin n := ⟨0, hn⟩
  have hAB : P i0 ≠ Q i0 := by intro h; apply hD i0; rw [h]; simp [det2]
  obtain ⟨N, hN, hNv⟩ := sum_point (hP i0) (hQ i0) hAB P Q R hP hQ hR hD Finset.univ
  have hsum : 0 < ∑ i, |det2 (Q i - P i) (R i - P i)| / 2 :=
    Finset.sum_pos (fun i _ => div_pos (abs_pos.2 (hD i)) two_pos) ⟨i0, Finset.mem_univ _⟩
  have hT : det2 (P i0 - Q i0) (N - Q i0) ≠ 0 := by rw [hNv]; exact hsum.ne'
  obtain ⟨M, hM, hang, habs⟩ := finish (hP i0) (hQ i0) hX hY hZ hN hAB hXYZ hT
  have hMB : det2 (P i0 - Q i0) (M - Q i0) ≠ 0 := by
    intro h; rw [h, abs_zero] at habs; exact hT (abs_eq_zero.1 habs.symm)
  refine ⟨Q i0, P i0, P i0 + (M - Q i0), M, hQ i0, hP i0, C_trans (hQ i0) hM (hP i0), hM,
    ?_, ?_, ?_, hang, ?_⟩
  · rw [affInd_iff]
    have : det2 (P i0 - Q i0) (P i0 + (M - Q i0) - Q i0) = det2 (P i0 - Q i0) (M - Q i0) := by
      simp [det2]; ring
    rw [this]; exact hMB
  · apply par_of_eq; abel
  · apply par_of_eq; abel
  · rw [area_pgram (a := Q i0) (b := P i0) (c := P i0 + (M - Q i0)) (d := M) rfl,
      area_union P Q R hind hdisj, habs, hNv, abs_of_pos hsum]

/-- Euclid I.46: the construction exists. -/
theorem Prop46_true : Prop46 := by
  intro A B hAB
  have hA : Constructible {A, B} A := .base (by simp)
  have hB : Constructible {A, B} B := .base (by simp)
  have hB' := C_reflect hB hA
  have hne : A + (A - B) ≠ B := by
    intro h; apply hAB; apply ext2
    · have := congrArg (fun p : Pt => p 0) h; simp at this; linarith
    · have := congrArg (fun p : Pt => p 1) h; simp at this; linarith
  have he := C_apex hB' hB hne sqrt3_sq
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn := nsq_pos hAB
  let D : Pt := !₂[A 0 - (B 1 - A 1), A 1 + (B 0 - A 0)]
  have hD : Constructible {A, B} D := by
    have hAe : A ≠ apex (A + (A - B)) B (Real.sqrt 3 / 2) := by
      intro h
      have := congrArg (fun p : Pt => (p 0 - A 0) ^ 2 + (p 1 - A 1) ^ 2) h
      simp [apex] at this
      nlinarith
    refine Constructible.lineCircle hA he hA hB hAe ?_ ?_
    · rw [mem_line_det hAe]; simp [apex, det2, D]; ring
    · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [D]; ring
  refine ⟨D, D + (B - A), hD, C_trans hA hB hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [D]; ring
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [D]
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp [D]; ring
  · apply angle_right_of_inner; simp [D]; ring
  · apply angle_right_of_inner; simp [D]; ring
  · apply angle_right_of_inner; simp [D]; ring
  · apply angle_right_of_inner; simp [D]; ring

end

/-!
## Propositions 47–48

Formalized from the enunciations in Heiberg's Greek (Teubner 1883), with Heath's English (1908) as a translation aid.

Choices shared by the two entries:

- A triangle `ABC` is three affinely independent points.
- "The square on" a side (τὸ ἀπὸ … τετράγωνον, ἀναγραφέν understood) is any square described on that side, in
  the sense of Def. 22: a quadrilateral that is equilateral and right-angled. For a square `X X' Y' Y` described on
  the side `XY` (vertices in order, `X'` next to `X` and `Y'` next to `Y`) this is
  `dist X X' = dist X' Y'`, `dist X' Y' = dist Y' Y`, `dist Y' Y = dist Y X` and right angles
  `∠ Y X X' = ∠ X X' Y' = ∠ X' Y' Y = ∠ Y' Y X = π / 2`. Neither enunciation says on which side of the
  triangle's side the square lies (Euclid's proof of I.47 draws them outward), so no side condition is imposed.
- Squares are "equal" to squares in area (content), as everywhere from I.35 on; "the squares on BA, AC" taken
  together is the sum of their areas. The area of a square is `area (convexHull ℝ {X, X', Y', Y})`.
- Letters follow Euclid's figure in Heath's transliteration: the square on `BC` is `BDEC`, the square on `BA` is
  Euclid's `GB` (vertices `B, F, G, A`), the square on `AC` is Euclid's `HC` (vertices `A, H, K, C`).

The proofs go through the area of a square: `Prop47to48Aux.area_square_on` shows that any such square on `XY` has area
`dist X Y ^ 2` (it is the parallelogram spanned by two orthogonal vectors of length `dist X Y`), after which I.47 and
I.48 are Mathlib's Pythagorean theorem and its converse
(`EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two`).
-/

section

open EuclideanGeometry MeasureTheory MeasureTheory.Measure Pointwise Module Real

/-- **euclid-i-prop-47 (I.47).** In right-angled triangles the square on the side subtending the right angle is
equal to the squares on the sides containing the right angle: for a triangle `ABC` with the angle `BAC` right, and
any squares `BDEC` on `BC`, `BFGA` on `BA` and `AHKC` on `AC` (each equilateral and right-angled, Def. 22), the area
of the square on `BC` equals the sum of the areas of the squares on `BA` and `AC`.
(Heiberg's text of the enunciation is undamaged; his brackets in the proof do not touch it.) -/
def Prop47 : Prop :=
  ∀ A B C D E F G H K : Pt,
    AffineIndependent ℝ ![A, B, C] →
    ∠ B A C = π / 2 →
    (dist B D = dist D E ∧ dist D E = dist E C ∧ dist E C = dist C B ∧
      ∠ C B D = π / 2 ∧ ∠ B D E = π / 2 ∧ ∠ D E C = π / 2 ∧ ∠ E C B = π / 2) →
    (dist B F = dist F G ∧ dist F G = dist G A ∧ dist G A = dist A B ∧
      ∠ A B F = π / 2 ∧ ∠ B F G = π / 2 ∧ ∠ F G A = π / 2 ∧ ∠ G A B = π / 2) →
    (dist A H = dist H K ∧ dist H K = dist K C ∧ dist K C = dist C A ∧
      ∠ C A H = π / 2 ∧ ∠ A H K = π / 2 ∧ ∠ H K C = π / 2 ∧ ∠ K C A = π / 2) →
    area (convexHull ℝ {B, D, E, C}) =
      area (convexHull ℝ {B, F, G, A}) + area (convexHull ℝ {A, H, K, C})

/-- **euclid-i-prop-48 (I.48).** If in a triangle the square on one of the sides is equal to the squares on the
remaining two sides of the triangle, the angle contained by the remaining two sides of the triangle is right: for a
triangle `ABC` and any squares `BDEC` on `BC`, `BFGA` on `BA` and `AHKC` on `AC` (each equilateral and
right-angled, Def. 22), if the area of the square on `BC` equals the sum of the areas of the squares on `BA` and
`AC`, then the angle `BAC` is right. (Naming the chosen side `BC` loses nothing: the statement is for all triangles.)
(Heiberg's text of the enunciation is undamaged.) -/
def Prop48 : Prop :=
  ∀ A B C D E F G H K : Pt,
    AffineIndependent ℝ ![A, B, C] →
    (dist B D = dist D E ∧ dist D E = dist E C ∧ dist E C = dist C B ∧
      ∠ C B D = π / 2 ∧ ∠ B D E = π / 2 ∧ ∠ D E C = π / 2 ∧ ∠ E C B = π / 2) →
    (dist B F = dist F G ∧ dist F G = dist G A ∧ dist G A = dist A B ∧
      ∠ A B F = π / 2 ∧ ∠ B F G = π / 2 ∧ ∠ F G A = π / 2 ∧ ∠ G A B = π / 2) →
    (dist A H = dist H K ∧ dist H K = dist K C ∧ dist K C = dist C A ∧
      ∠ C A H = π / 2 ∧ ∠ A H K = π / 2 ∧ ∠ H K C = π / 2 ∧ ∠ K C A = π / 2) →
    area (convexHull ℝ {B, D, E, C}) =
      area (convexHull ℝ {B, F, G, A}) + area (convexHull ℝ {A, H, K, C}) →
    ∠ B A C = π / 2

namespace Prop47to48Aux

/-- Squared distance in coordinates. -/
theorem dist_sq_coord (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

/-- A right angle in coordinates. -/
theorem angle_eq_pi_div_two_iff_coord (a b c : Pt) :
    ∠ a b c = π / 2 ↔ (a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1) = 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring_nf

/-- The area of the parallelogram spanned by `u` and `v` is `|det (u, v)|`. -/
theorem volume_parallelepiped_two (u v : Pt) :
    volume (parallelepiped ℝ ![u, v]) = ENNReal.ofReal |u 0 * v 1 - u 1 * v 0| := by
  rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume, addHaar_parallelepiped,
    Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, mul_comm]

/-- The four vertices of the parallelogram on `P`, `P + u`, `P + v`. -/
theorem vertices_eq (P u v : Pt) :
    ({P, P + u, P + u + v, P + v} : Set Pt) = P +ᵥ (({0, u} : Set Pt) + {0, v}) := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_vadd_set, Set.mem_add, vadd_eq_add]
  constructor
  · rintro (h | h | h | h) <;> subst h
    · exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by simp⟩, by simp⟩
    · exact ⟨u, ⟨u, Or.inr rfl, 0, Or.inl rfl, by simp⟩, by simp⟩
    · exact ⟨u + v, ⟨u, Or.inr rfl, v, Or.inr rfl, rfl⟩, by simp [add_assoc]⟩
    · exact ⟨v, ⟨0, Or.inl rfl, v, Or.inr rfl, by simp⟩, by simp⟩
  · rintro ⟨y, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst ha <;> subst hb <;> simp [add_assoc]

/-- A quadrilateral `PQRS` with `PQ = RS` and right angles at `P` and `Q` is a rectangle, so its area is
`PQ · PS`. -/
theorem area_rectangle {P Q R S : Pt} (h1 : dist P Q = dist R S) (hP : ∠ S P Q = π / 2)
    (hQ : ∠ P Q R = π / 2) : area (convexHull ℝ {P, Q, R, S}) = dist P Q * dist P S := by
  have hP' := (angle_eq_pi_div_two_iff_coord _ _ _).1 hP
  have hQ' := (angle_eq_pi_div_two_iff_coord _ _ _).1 hQ
  have h1' : dist P Q ^ 2 = dist R S ^ 2 := by rw [h1]
  rw [dist_sq_coord, dist_sq_coord] at h1'
  have key : (R 0 - Q 0 - S 0 + P 0) ^ 2 + (R 1 - Q 1 - S 1 + P 1) ^ 2 = 0 := by
    linear_combination (-1 : ℝ) * h1' + 2 * hQ' + 2 * hP'
  have k0 : R 0 - Q 0 - S 0 + P 0 = 0 := by nlinarith [sq_nonneg (R 0 - Q 0 - S 0 + P 0), sq_nonneg (R 1 - Q 1 - S 1 + P 1)]
  have k1 : R 1 - Q 1 - S 1 + P 1 = 0 := by nlinarith [sq_nonneg (R 0 - Q 0 - S 0 + P 0), sq_nonneg (R 1 - Q 1 - S 1 + P 1)]
  have hR : R = P + (Q - P) + (S - P) := by
    ext i
    fin_cases i
    · simp; linarith
    · simp; linarith
  have hset : ({P, Q, R, S} : Set Pt) = P +ᵥ (({0, Q - P} : Set Pt) + {0, S - P}) := by
    rw [← vertices_eq, hR]
    simp
  have hpar : convexHull ℝ (({0, Q - P} : Set Pt) + {0, S - P}) = parallelepiped ℝ ![Q - P, S - P] := by
    rw [parallelepiped_eq_convexHull, Fin.sum_univ_two]
    simp
  rw [area, hset, convexHull_vadd, measure_vadd, hpar, volume_parallelepiped_two,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (mul_nonneg dist_nonneg dist_nonneg)]
  congr 1
  rw [sq_abs, mul_pow, dist_sq_coord, dist_sq_coord]
  simp only [PiLp.sub_apply]
  linear_combination (-((S 0 - P 0) * (Q 0 - P 0) + (S 1 - P 1) * (Q 1 - P 1))) * hP'

/-- Any square `X X' Y' Y` described on `XY` (equilateral and right-angled, Def. 22) has area `XY²`. -/
theorem area_square_on {X X' Y' Y : Pt}
    (h : dist X X' = dist X' Y' ∧ dist X' Y' = dist Y' Y ∧ dist Y' Y = dist Y X ∧
      ∠ Y X X' = π / 2 ∧ ∠ X X' Y' = π / 2 ∧ ∠ X' Y' Y = π / 2 ∧ ∠ Y' Y X = π / 2) :
    area (convexHull ℝ {X, X', Y', Y}) = dist X Y ^ 2 := by
  obtain ⟨h1, h2, h3, hX, hX', -, -⟩ := h
  rw [area_rectangle (h1.trans h2) hX hX', h1, h2, h3, dist_comm Y X, sq]

/-- The square hypotheses are not vacuous: on every segment `XY` there is a square `X X' Y' Y` in the sense used
above (I.46 constructs one with straightedge and compass; here it is written down in coordinates). -/
theorem exists_square_on (X Y : Pt) : ∃ X' Y' : Pt,
    dist X X' = dist X' Y' ∧ dist X' Y' = dist Y' Y ∧ dist Y' Y = dist Y X ∧
      ∠ Y X X' = π / 2 ∧ ∠ X X' Y' = π / 2 ∧ ∠ X' Y' Y = π / 2 ∧ ∠ Y' Y X = π / 2 := by
  let J : Pt := WithLp.toLp 2 ![-(Y 1 - X 1), Y 0 - X 0]
  have hJ0 : J 0 = -(Y 1 - X 1) := rfl
  have hJ1 : J 1 = Y 0 - X 0 := rfl
  have hd : ∀ a b c d : Pt, dist a b ^ 2 = dist c d ^ 2 → dist a b = dist c d := fun a b c d h =>
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h
  refine ⟨X + J, Y + J, hd _ _ _ _ ?_, hd _ _ _ _ ?_, hd _ _ _ _ ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (rw [dist_sq_coord, dist_sq_coord]; simp only [PiLp.add_apply, hJ0, hJ1]; ring)
    | (rw [angle_eq_pi_div_two_iff_coord]; simp only [PiLp.add_apply, hJ0, hJ1]; ring)

end Prop47to48Aux

theorem Prop47_true : Prop47 := by
  intro A B C D E F G H K _ hA hBC hBA hAC
  rw [Prop47to48Aux.area_square_on hBC, Prop47to48Aux.area_square_on hBA, Prop47to48Aux.area_square_on hAC]
  have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B A C).2 hA
  rw [dist_comm C A] at this
  linear_combination this

theorem Prop48_true : Prop48 := by
  intro A B C D E F G H K _ hBC hBA hAC h
  rw [Prop47to48Aux.area_square_on hBC, Prop47to48Aux.area_square_on hBA, Prop47to48Aux.area_square_on hAC] at h
  refine (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B A C).1 ?_
  rw [dist_comm C A]
  linear_combination h

end

end OldestOpen.Euclid.BookI
