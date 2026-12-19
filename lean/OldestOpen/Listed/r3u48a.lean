import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Unit r3u48, half a

Conventions (beyond the shared rules):
- Cleonides' note system. Pitches are counted in quarter-tones (diesis = 1, semitone = 2, tone = 4,
  trihemitone = 6, ditone = 8, fourth = 10). The tetrachord, from the low, is (sec. 3)
  enharmonic 1, 1, 8; chromatic 2, 2, 6; diatonic 2, 4, 4.
  The Greater Perfect System (`Ha.gp`) has 15 notes, indexed from the low:
  0 proslambanomenos, 1 hypate hypaton, 2 parhypate hypaton, 3 lichanos hypaton, 4 hypate meson, 5 parhypate meson,
  6 lichanos meson, 7 mese, 8 paramese, 9 trite diezeugmenon, 10 paranete diezeugmenon, 11 nete diezeugmenon,
  12 trite hyperbolaion, 13 paranete hyperbolaion, 14 nete hyperbolaion.
  The full list of sec. 4 (`Ha.n18`, 18 notes) adds trite, paranete and nete synemmenon after mese.
- An interval between two notes of the system is incomposite when the notes are successive (adjacent in the
  Greater Perfect System), composite otherwise (sec. 5). "The X is composite (incomposite) in genus g" is read as:
  in genus g an interval of size X occurs between non-successive (successive) notes.
- A species (figure) of a consonance is the sequence of its incomposite steps, read from the low; two species are
  the same when the sequences are equal. Positions of a step are counted from the low (index 0) unless said
  otherwise; "k-th toward the high" is index (length - k).
- A concave spherical mirror is studied in a plane through the centre: a circle with centre `O`. A visual ray from
  the eye `E` falling on the mirror at `P` is reflected at equal angles to the normal `PO`, i.e. it continues in
  the direction of the mirror image of `E - P` in the line spanned by `O - P` (`Ha.Refl`).
- Sulbasutra cords: a cord stretched between points is the segment between them; the area a cord "produces" is
  the area of the square on it (Lebesgue measure, `area_square_on` of Book I).
-/

namespace OldestOpen.Listed.r3u48
open EuclideanGeometry OldestOpen.Euclid

namespace Ha

/-- The three genera. -/
inductive Gen | enh | chrom | diat
  deriving DecidableEq, Fintype

/-- The tetrachord from the low, in quarter-tones. -/
def T : Gen → ℕ × ℕ × ℕ
  | .enh => (1, 1, 8)
  | .chrom => (2, 2, 6)
  | .diat => (2, 4, 4)

/-- The tetrachord as a list of steps. -/
def tl (g : Gen) : List ℕ := [(T g).1, (T g).2.1, (T g).2.2]

/-- Pitches of the 15 notes of the Greater Perfect System. -/
def gp (g : Gen) : List ℕ :=
  let a := (T g).1; let b := (T g).2.1
  [0, 4, 4 + a, 4 + a + b, 14, 14 + a, 14 + a + b, 24, 28, 28 + a, 28 + a + b, 38, 38 + a, 38 + a + b, 48]

/-- Pitches of the 18 notes of sec. 4 (with the synemmenon tetrachord after mese). -/
def n18 (g : Gen) : List ℕ :=
  let a := (T g).1; let b := (T g).2.1
  [0, 4, 4 + a, 4 + a + b, 14, 14 + a, 14 + a + b, 24, 24 + a, 24 + a + b, 34,
    28, 28 + a, 28 + a + b, 38, 38 + a, 38 + a + b, 48]

/-- Pitch of note `i` of the Greater Perfect System. -/
def P (g : Gen) (i : ℕ) : ℕ := (gp g).getD i 0

/-- The incomposite steps from note `i` up to note `j`. -/
def st (g : Gen) (i j : ℕ) : List ℕ := (List.range (j - i)).map fun k => P g (i + k + 1) - P g (i + k)

/-- In genus `g` an interval of size `s` occurs between successive notes. -/
def Inc (g : Gen) (s : ℕ) : Prop := ∃ i < 14, P g (i + 1) - P g i = s

/-- In genus `g` an interval of size `s` occurs between non-successive notes. -/
def Comp (g : Gen) (s : ℕ) : Prop := ∃ i < 15, ∃ j < 15, i + 2 ≤ j ∧ P g j - P g i = s

/-- The species of the named intervals `N` are pairwise distinct, each consists of the incomposites `comp`, and
every interval of the system consisting of the incomposites `comp` has one of these species. -/
def Spc (g : Gen) (comp : List ℕ) (N : List (ℕ × ℕ)) : Prop :=
  (N.map fun p => st g p.1 p.2).Nodup ∧ (∀ p ∈ N, (st g p.1 p.2).Perm comp) ∧
    ∀ i < 15, ∀ j < 15, i < j → (st g i j).Perm comp → ∃ p ∈ N, st g i j = st g p.1 p.2

/-- Mirror image of the vector `v` in the line spanned by `n`. -/
noncomputable def reflN (n v : Pt) : Pt := (2 * (@inner ℝ Pt _ v n / @inner ℝ Pt _ n n)) • n - v

/-- The visual ray from `E` falling on the mirror (circle with centre `O`) at `P` is reflected towards `X`. -/
def Refl (O E P X : Pt) : Prop := ∃ t : ℝ, 0 < t ∧ X - P = t • reflN (O - P) (E - P)

/-- A rectangle `P Q R S`, vertices in order, with positive sides. -/
def IsRect (P Q R S : Pt) : Prop :=
  0 < dist P Q ∧ 0 < dist P S ∧ dist P Q = dist R S ∧ ∠ S P Q = Real.pi / 2 ∧ ∠ P Q R = Real.pi / 2 ∧
    ∠ Q R S = Real.pi / 2 ∧ ∠ R S P = Real.pi / 2

/-- `X X' Y' Y` is a square described on `XY` (vertices in order). -/
def SqOn (X X' Y' Y : Pt) : Prop :=
  dist X X' = dist X' Y' ∧ dist X' Y' = dist Y' Y ∧ dist Y' Y = dist Y X ∧
    ∠ Y X X' = Real.pi / 2 ∧ ∠ X X' Y' = Real.pi / 2 ∧ ∠ X' Y' Y = Real.pi / 2 ∧ ∠ Y' Y X = Real.pi / 2

/-- Barypycni of the Greater Perfect System (sec. 4): hypate hypaton, hypate meson, mese, paramese, nete
diezeugmenon. -/
private def Bary : List ℕ := [1, 4, 7, 8, 11]

/-- Mesopycni of the Greater Perfect System (sec. 4; trite synemmenon is not in it). -/
private def Meso : List ℕ := [2, 5, 9, 12]

/-- Oxypycni of the Greater Perfect System in genus `g` (sec. 4: the lichanoi and paranetai of the enharmonic and
chromatic; "the diatonic has no share in the pycnon"). -/
private def Oxy : Gen → List ℕ
  | .diat => []
  | _ => [3, 6, 10, 13]

/-- A visual ray from `E` to the mirror point `M` is reflected to `X`, the normal at `M` passing through `N`:
equal angles with the normal, and `E`, `X` not strictly on one side of the normal. -/
private def Reflects (E M X N : Pt) : Prop :=
  E ≠ M ∧ X ≠ M ∧ ∠ E M N = ∠ X M N ∧ ¬ (line[ℝ, M, N]).SSameSide E X

/-- Plane mirror on the line `PQ`: `I` is where the eye `E` sees the image of `X` (the visual ray `EM`, reflected
to `X`, meets the perpendicular from `X` to the mirror). -/
private def PlaneImage (P Q E X I : Pt) : Prop :=
  ∃ M N : Pt, M ∈ line[ℝ, P, Q] ∧ N ≠ M ∧ inner ℝ (N - M) (Q - P) = 0 ∧
    (line[ℝ, P, Q]).SSameSide N E ∧ Reflects E M X N ∧ inner ℝ (M - E) (Q - P) ≠ 0 ∧
    I ∈ line[ℝ, E, M] ∧ inner ℝ (I - X) (Q - P) = 0

/-- Convex spherical mirror (centre `O`, radius `r`): `I` is where `E` sees the image of `X` (the visual ray `EM`
meets the line from the centre through `X`). -/
private def ConvexImage (O : Pt) (r : ℝ) (E X I : Pt) : Prop :=
  ∃ M : Pt, dist M O = r ∧ Real.pi / 2 < ∠ E M O ∧ Real.pi / 2 < ∠ X M O ∧ Reflects E M X O ∧
    E ≠ M ∧ X ≠ O ∧ line[ℝ, E, M] ≠ line[ℝ, O, X] ∧ I ∈ line[ℝ, E, M] ∧ I ∈ line[ℝ, O, X]

private def pt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

@[simp] private lemma pt0 (x y : ℝ) : (pt x y) 0 = x := rfl
@[simp] private lemma pt1 (x y : ℝ) : (pt x y) 1 = y := rfl

theorem perm_ne {α : Type*} [DecidableEq α] (l : List α) (h : ∃ x ∈ l, ∃ y ∈ l, x ≠ y) :
    ∃ l', l'.Perm l ∧ l' ≠ l := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have h1 := hc _ (List.perm_cons_erase hx).symm
  have h2 := hc _ (List.perm_cons_erase hy).symm
  have := h1.trans h2.symm
  exact hxy (List.cons.inj this).1

theorem perm_eq {α : Type*} (l : List α) (h : ∀ x ∈ l, ∀ y ∈ l, x = y) (l' : List α) (hp : l'.Perm l) :
    l' = l := by
  cases l with
  | nil => exact List.perm_nil.1 hp
  | cons a t =>
    have hr : a :: t = List.replicate (a :: t).length a :=
      List.eq_replicate_iff.2 ⟨rfl, fun b hb => h b hb a (by simp)⟩
    rw [hr] at hp ⊢
    exact List.perm_replicate.1 hp

end Ha

open Ha

/-- euclid-catoptrica-19 (Prop. 19): "In plane mirrors the right appears left and the left right, the image is equal
to the object seen, and its distance from the mirror is equal." Stated in a plane through the eye perpendicular
to the mirror (the line `PQ`): the image of each object point (eye and object on one side) is its mirror
reflection in `PQ` (right appears left), so the image of a segment equals it, and the image is as far from the
mirror as the object. -/
def c01 : Prop :=
  ∀ P Q E X₁ X₂ I₁ I₂ : Pt, P ≠ Q →
    (line[ℝ, P, Q]).SSameSide E X₁ → (line[ℝ, P, Q]).SSameSide E X₂ →
    Ha.PlaneImage P Q E X₁ I₁ → Ha.PlaneImage P Q E X₂ I₂ →
    (dist I₁ P = dist X₁ P ∧ dist I₁ Q = dist X₁ Q ∧ I₁ ≠ X₁) ∧
    (dist I₂ P = dist X₂ P ∧ dist I₂ Q = dist X₂ Q ∧ I₂ ≠ X₂) ∧
    dist I₁ I₂ = dist X₁ X₂ ∧
    Metric.infDist I₁ (line[ℝ, P, Q] : Set Pt) = Metric.infDist X₁ (line[ℝ, P, Q] : Set Pt)

/-- euclid-catoptrica-20 (Prop. 20): "In convex mirrors the left appears right and the right left, and the image
has a smaller distance from the mirror." Distance clause (the left/right clause has no fixed content for a
curved mirror): for eye and object outside the convex mirror (circle of centre `O`, radius `r`), the image is
nearer the mirror than the object. -/
def c02 : Prop :=
  ∀ (O : Pt) (r : ℝ) (E X I : Pt), 0 < r → r < dist E O → r < dist X O →
    Ha.ConvexImage O r E X I → |dist I O - r| < dist X O - r

/-- euclid-catoptrica-26 (Prop. 26): "In concave mirrors, if, having drawn a diameter of the sphere, you erect
(a line) at right angles from the centre and place the eye on one part, nothing in the same part as the eye will
be seen, neither on the diameter nor beyond the diameter." The mirror is the open semicircle on the side of `C`
of the diameter `AB`, `OC` the perpendicular radius; the eye `E` inside, not beyond the diameter, off `OC`. -/
def c08 : Prop :=
  ∀ (O A B C E X : Pt) (r : ℝ), 0 < r → dist A O = r → O = midpoint ℝ A B → dist C O = r →
    ∠ A O C = Real.pi / 2 → dist E O < r → ¬ (line[ℝ, A, B]).SOppSide E C →
    ¬ E ∈ line[ℝ, O, C] → (line[ℝ, O, C]).SSameSide X E → ¬ (line[ℝ, A, B]).SSameSide X C →
    ¬ ∃ M : Pt, dist M O = r ∧ (line[ℝ, A, B]).SSameSide M C ∧ Ha.Reflects E M X O

open OldestOpen.Euclid.BookI.Prop39to42Aux (cross mem_line_iff sameSide_cross) in
open OldestOpen.Euclid.BookI.Prop43to46Aux (inner2 dist_sq2 ext2) in
/-- Euclid's claim fails: unit circle, `E = (-1/2, 0)` on the diameter, mirror point `M = (4/5, 3/5)`; the visual
ray `EM` is reflected to `X = (-7/50, -12/25)`, beyond the diameter on the eye's side of `OC`. -/
theorem c08_false : ¬ c08 := by
  intro h
  have hOC : pt 0 0 ≠ pt 0 1 := fun e => by simpa using congrArg (fun p : Pt => p 1) e
  have hAB : pt (-1) 0 ≠ pt 1 0 := fun e => by
    have := congrArg (fun p : Pt => p 0) e; norm_num at this
  have hMO : pt (4/5) (3/5) ≠ pt 0 0 := fun e => by
    have := congrArg (fun p : Pt => p 0) e; norm_num at this
  have dd : ∀ (p q : Pt) (s : ℝ), 0 ≤ s → (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = s ^ 2 → dist p q = s :=
    fun p q s hs e => (pow_left_inj₀ dist_nonneg hs two_ne_zero).1 (by rw [dist_sq2, e])
  refine h (pt 0 0) (pt (-1) 0) (pt 1 0) (pt 0 1) (pt (-1/2) 0) (pt (-7/50) (-12/25)) 1 one_pos
    (dd _ _ _ zero_le_one (by norm_num)) ?_ (dd _ _ _ zero_le_one (by simp)) ?_
    (by rw [dd (pt (-1/2) 0) (pt 0 0) (1/2) (by norm_num) (by norm_num)]; norm_num) ?_ ?_ ?_ ?_
    ⟨pt (4/5) (3/5), dd _ _ _ zero_le_one (by norm_num), ?_, ?_⟩
  · apply ext2 <;> norm_num [midpoint_eq_smul_add]
  · rw [OldestOpen.Euclid.BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord]; simp
  · intro hs
    unfold AffineSubspace.SOppSide at hs
    exact hs.2.1 ((mem_line_iff hAB).2 (by norm_num [cross]))
  · intro hm
    have := (mem_line_iff hOC).1 hm
    norm_num [cross] at this
  · rw [AffineSubspace.sSameSide_iff_exists_left (left_mem_affineSpan_pair ℝ _ _)]
    refine ⟨fun hm => ?_, fun hm => ?_, pt 0 (12/7), (mem_line_iff hOC).2 (by norm_num [cross]), ?_⟩
    · have := (mem_line_iff hOC).1 hm; norm_num [cross] at this
    · have := (mem_line_iff hOC).1 hm; norm_num [cross] at this
    · have e : pt (-1/2) 0 -ᵥ pt 0 (12/7) = (25/7 : ℝ) • (pt (-7/50) (-12/25) -ᵥ pt 0 0) := by
        apply ext2 <;> norm_num
      rw [e]; exact SameRay.sameRay_pos_smul_right _ (by norm_num)
  · intro hs
    have := sameSide_cross hAB hs
    norm_num [cross] at this
  · rw [AffineSubspace.sSameSide_iff_exists_left (left_mem_affineSpan_pair ℝ _ _)]
    refine ⟨fun hm => ?_, fun hm => ?_, pt (-3) 0, (mem_line_iff hAB).2 (by norm_num [cross]), ?_⟩
    · have := (mem_line_iff hAB).1 hm; norm_num [cross] at this
    · have := (mem_line_iff hAB).1 hm; norm_num [cross] at this
    · have e : pt 0 1 -ᵥ pt (-3) 0 = (5/3 : ℝ) • (pt (4/5) (3/5) -ᵥ pt (-1) 0) := by
        apply ext2 <;> norm_num
      rw [e]; exact SameRay.sameRay_pos_smul_right _ (by norm_num)
  · unfold Ha.Reflects
    refine ⟨fun e => ?_, fun e => ?_, ?_, fun hs => ?_⟩
    · have := congrArg (fun p : Pt => p 0) e; norm_num at this
    · have := congrArg (fun p : Pt => p 0) e; norm_num at this
    · unfold EuclideanGeometry.angle InnerProductGeometry.angle
      have hi : inner ℝ (pt (-1/2) 0 -ᵥ pt (4/5) (3/5)) (pt 0 0 -ᵥ pt (4/5) (3/5)) =
          inner ℝ (pt (-7/50) (-12/25) -ᵥ pt (4/5) (3/5)) (pt 0 0 -ᵥ pt (4/5) (3/5)) := by
        rw [inner2, inner2]; norm_num
      have hn : ‖pt (-1/2) 0 -ᵥ pt (4/5) (3/5)‖ = ‖pt (-7/50) (-12/25) -ᵥ pt (4/5) (3/5)‖ := by
        rw [vsub_eq_sub, vsub_eq_sub, ← dist_eq_norm, ← dist_eq_norm]
        exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by
          rw [dist_sq2, dist_sq2]; norm_num)
      rw [hi, hn]
    · have := sameSide_cross hMO hs
      norm_num [cross] at this

/-- euclid-catoptrica-24 (Prop. 24): "In concave mirrors, if the eye is placed at the centre, only the eye itself
is seen." (Proof: the visual rays BA, BΓ, BΔ from the centre make equal angles and return to B.) Stated as its
mathematics: every visual ray from the centre is reflected back along the line to the centre. -/
def c06 : Prop :=
  ∀ (O P X : Pt) (r : ℝ), 0 < r → dist P O = r → Refl O O P X → ∃ t : ℝ, 0 < t ∧ X - P = t • (O - P)

theorem c06_true : c06 := by
  intro O P X r hr hd ⟨t, ht, hX⟩
  refine ⟨t, ht, ?_⟩
  have hn : O - P ≠ 0 := by
    intro h0
    have : P = O := (sub_eq_zero.1 h0).symm
    rw [this, dist_self] at hd; linarith
  have hnn : @inner ℝ Pt _ (O - P) (O - P) ≠ 0 := by
    intro h0; exact hn (inner_self_eq_zero.1 h0)
  rw [hX, reflN, div_self hnn]
  congr 1
  rw [mul_one, two_smul]; abel

/-- cleonides-harmonic-introduction-c05 (sec. 4): "Of the notes enumerated some are fixed, some movable. Fixed are
those that do not change in the differences of the genera but stay at one pitch; movable those that change.
The fixed are these eight: proslambanomenos, hypate hypaton, hypate meson, mese, nete synemmenon, paramese,
nete diezeugmenon, nete hyperbolaion; the movable are all those between them." -/
def c14 : Prop :=
  ∀ i < 18, ((∀ g g' : Gen, (n18 g).getD i 0 = (n18 g').getD i 0) ↔ i ∈ [0, 1, 4, 7, 10, 11, 14, 17])

theorem c14_true : c14 := by unfold c14 n18 T; decide

/-- cleonides-harmonic-introduction-c11 (sec. 5): "Some intervals are common to composite and incomposite, those
from the semitone to the ditone: the semitone is composite in the enharmonic, incomposite in chromatic and
diatonic; the tone composite in the chromatic, incomposite in the diatonic; the trihemitone incomposite in the
chromatic, composite in the diatonic; the ditone incomposite in the enharmonic, composite in chromatic and
diatonic. Those smaller than the semitone are all incomposite, those larger than the ditone all composite." -/
def c15 : Prop :=
  (Comp .enh 2 ∧ Inc .chrom 2 ∧ Inc .diat 2) ∧ (Comp .chrom 4 ∧ Inc .diat 4) ∧
    (Inc .chrom 6 ∧ Comp .diat 6) ∧ (Inc .enh 8 ∧ Comp .chrom 8 ∧ Comp .diat 8) ∧
    (∀ g : Gen, ∀ i < 15, ∀ j < 15, i < j → P g j - P g i < 2 → j = i + 1) ∧
    (∀ g : Gen, ∀ i < 15, ∀ j < 15, i < j → 8 < P g j - P g i → i + 2 ≤ j)

theorem c15_true : c15 := by
  unfold c15 Inc Comp
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- cleonides-harmonic-introduction-c20 (sec. 9): "Figures of the same magnitude, composed of the same incomposites
and of the same number, arise if their order is altered, some unlike part being present; for those made of all
equal or like parts produce no alteration." -/
def c16 : Prop :=
  ∀ l : List ℝ, (∀ x ∈ l, 0 < x) →
    ((∃ x ∈ l, ∃ y ∈ l, x ≠ y) → ∃ l', l'.Perm l ∧ l' ≠ l) ∧
      ((∀ x ∈ l, ∀ y ∈ l, x = y) → ∀ l', l'.Perm l → l' = l)

theorem c16_true : c16 := by
  classical
  intro l _
  exact ⟨perm_ne l, perm_eq l⟩

/-- cleonides-harmonic-introduction-c21 (sec. 9): "Of the fourth there are three species: first, the one bounded
by barypycni, from hypate hypaton to hypate meson; second, by mesopycni, from parhypate hypaton to parhypate
meson; third, by oxypycni, from lichanos hypaton to lichanos meson." Stated for the enharmonic and chromatic
(the text: in these the figures are taken by the pycnon), with the bounding notes of each species of the
kind named (barypycni, mesopycni, oxypycni as listed in sec. 4). -/
def c17 : Prop :=
  ∀ g : Gen, g ≠ .diat → Spc g (tl g) [(1, 4), (2, 5), (3, 6)] ∧
    (1 ∈ Ha.Bary ∧ 4 ∈ Ha.Bary) ∧ (2 ∈ Ha.Meso ∧ 5 ∈ Ha.Meso) ∧ (3 ∈ Ha.Oxy g ∧ 6 ∈ Ha.Oxy g)

set_option synthInstance.maxSize 4096 in
theorem c17_true : c17 := by unfold c17 Spc st P gp tl T; decide

/-- cleonides-harmonic-introduction-c23 (sec. 9): "Of the fourth [in the diatonic], the first species is that in
which the semitone lies toward the low of the tones, the second that in which it is first toward the high, the
third that in which it is between the tones. These too run, as in the other genera, from the same notes to the
same notes." (The fourth has one semitone and two tones.) -/
def c18 : Prop :=
  ([(1, 4), (2, 5), (3, 6)].map fun p : ℕ × ℕ => st .diat p.1 p.2).Nodup ∧
    ∀ q ∈ [(1, 4, 0), (2, 5, 2), (3, 6, 1)],
      (st .diat q.1 q.2.1).Perm [2, 4, 4] ∧ (st .diat q.1 q.2.1).getD q.2.2 0 = 2

theorem c18_true : c18 := by unfold c18 st P gp T; decide

/-- cleonides-harmonic-introduction-c24 (sec. 9): "Of the fifth there are four figures: first, bounded by
barypycni, whose tone is first toward the high, from hypate meson to paramese; second, by mesopycni, tone second
toward the high, from parhypate meson to trite diezeugmenon; third, by oxypycni, tone third toward the high, from
lichanos meson to paranete diezeugmenon; fourth, by barypycni, tone fourth [manuscripts; editor: first toward the
low], from mese to nete diezeugmenon or from proslambanomenos to hypate meson." Enharmonic and chromatic; the
named bounding notes are of the kind said (sec. 4 lists). -/
def c19 : Prop :=
  ∀ g : Gen, g ≠ .diat → Spc g (tl g ++ [4]) [(4, 8), (5, 9), (6, 10), (7, 11)] ∧ st g 0 4 = st g 7 11 ∧
    ((4 ∈ Ha.Bary ∧ 8 ∈ Ha.Bary) ∧ (5 ∈ Ha.Meso ∧ 9 ∈ Ha.Meso) ∧ (6 ∈ Ha.Oxy g ∧ 10 ∈ Ha.Oxy g) ∧ (7 ∈ Ha.Bary ∧ 11 ∈ Ha.Bary)) ∧
    ∀ q ∈ [(4, 8, 3), (5, 9, 2), (6, 10, 1), (7, 11, 0)],
      (st g q.1 q.2.1).getD q.2.2 0 = 4 ∧ (st g q.1 q.2.1).count 4 = 1

set_option synthInstance.maxSize 4096 in
theorem c19_true : c19 := by unfold c19 Spc st P gp tl T; decide

/-- cleonides-harmonic-introduction-c25 (sec. 9): "In the diatonic the first figure [of the fifth] is that whose
semitone lies first toward the low, the second that whose semitone is first toward the high, the third second
toward the high, the fourth third toward the low" (manuscripts τρίτον; edition πρῶτον; Meibom ὀξύ). The fifth
has one semitone and three tones; the four figures are distinct. -/
def c20 : Prop :=
  ∃ q : Fin 4 → ℕ × ℕ,
    (∀ k, (q k).1 < (q k).2 ∧ (q k).2 < 15 ∧ (st .diat (q k).1 (q k).2).Perm [2, 4, 4, 4] ∧
      (st .diat (q k).1 (q k).2).getD (![0, 3, 2, 2] k) 0 = 2) ∧
    Function.Injective fun k => st .diat (q k).1 (q k).2

theorem c20_false : ¬ c20 := by
  rintro ⟨q, hq, hinj⟩
  have key : ∀ i < 15, ∀ j < 15, (i < j ∧ (st .diat i j).Perm [2, 4, 4, 4] ∧
      (st .diat i j).getD 2 0 = 2) → st .diat i j = [4, 4, 2, 4] := by
    decide
  obtain ⟨a2, b2, p2, s2⟩ := hq 2
  obtain ⟨a3, b3, p3, s3⟩ := hq 3
  have e2 := key _ (lt_trans a2 b2) _ b2 ⟨a2, p2, s2⟩
  have e3 := key _ (lt_trans a3 b3) _ b3 ⟨a3, p3, s3⟩
  have := hinj (e2.trans e3.symm)
  exact absurd this (by decide)

/-- cleonides-harmonic-introduction-c26 (sec. 9): "Of the octave there are seven species: first, whose tone is
first toward the high, from hypate hypaton to paramese (mixolydian); second, tone second toward the high, from
parhypate hypaton to trite diezeugmenon (lydian); third, tone third, from lichanos hypaton to paranete
diezeugmenon (phrygian); fourth, tone fourth, from hypate meson to nete diezeugmenon (dorian); fifth, tone fifth,
from parhypate meson to trite hyperbolaion (hypolydian); sixth, tone sixth, from lichanos meson to paranete
hyperbolaion (hypophrygian); seventh, tone first toward the low, from mese to nete hyperbolaion or from
proslambanomenos to mese (common, locrian, hypodorian)." Enharmonic and chromatic; the names are not stated.
Each species is bounded by notes of the kind named (sec. 4 lists). False as written: the seventh is said to be
bounded by barypycni, but nete hyperbolaion and proslambanomenos are apycni (sec. 4). -/
def c21 : Prop :=
  ∀ g : Gen, g ≠ .diat →
    Spc g (tl g ++ tl g ++ [4]) [(1, 8), (2, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14)] ∧
    st g 0 7 = st g 7 14 ∧
    ((1 ∈ Ha.Bary ∧ 8 ∈ Ha.Bary) ∧ (2 ∈ Ha.Meso ∧ 9 ∈ Ha.Meso) ∧ (3 ∈ Ha.Oxy g ∧ 10 ∈ Ha.Oxy g) ∧ (4 ∈ Ha.Bary ∧ 11 ∈ Ha.Bary) ∧
      (5 ∈ Ha.Meso ∧ 12 ∈ Ha.Meso) ∧ (6 ∈ Ha.Oxy g ∧ 13 ∈ Ha.Oxy g) ∧ ((7 ∈ Ha.Bary ∧ 14 ∈ Ha.Bary) ∨ (0 ∈ Ha.Bary ∧ 7 ∈ Ha.Bary))) ∧
    ∀ q ∈ [(1, 8, 6), (2, 9, 5), (3, 10, 4), (4, 11, 3), (5, 12, 2), (6, 13, 1), (7, 14, 0)],
      (st g q.1 q.2.1).getD q.2.2 0 = 4 ∧ (st g q.1 q.2.1).count 4 = 1

set_option synthInstance.maxSize 4096 in
theorem c21_false : ¬ c21 := fun h =>
  absurd (h .enh (by decide)).2.2.1 (by decide)

/-- cleonides-harmonic-introduction-c27 (sec. 9): "In the diatonic the first species of the octave is that whose
semitone is first toward the low and fourth toward the high; the second, third toward the low and first toward
the high; the third, second each way; the fourth, first toward the low and third toward the high; the fifth,
fourth toward the low and first toward the high; the sixth, third toward the low and second toward the high;
the seventh, second toward the low and third toward the high. These too run from the same notes to the same
notes as in the enharmonic and chromatic." (The octave has two semitones and five tones.) -/
def c22 : Prop :=
  ([(1, 8), (2, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14)].map
      fun p : ℕ × ℕ => st .diat p.1 p.2).Nodup ∧
    ∀ q ∈ [(1, 8, 1, 4), (2, 9, 3, 1), (3, 10, 2, 2), (4, 11, 1, 3), (5, 12, 4, 1), (6, 13, 3, 2),
        (7, 14, 2, 3)],
      (st .diat q.1 q.2.1).Perm [2, 4, 4, 2, 4, 4, 4] ∧
      ∀ m < 7, ((st .diat q.1 q.2.1).getD m 0 = 2 ↔ (m = q.2.2.1 - 1 ∨ m = 7 - q.2.2.2))

theorem c22_true : c22 := by unfold c22 st P gp T; decide

/-- hiranyakesin-sulbasutra-1-2-9 (SatSS 25.1.2-9): "As much as the length is the measure; add its half; in the
last third, less a sixth, make a mark; fix the ends at the ends of the east-west line; stretch it southward by the
mark and fix a stake; likewise to the north; reversing, at the other end. That is the squaring." The cord of 3/2
of the length, tied at the ends A, B of the length and stretched at the mark C, has pieces AC = 13/12 and
BC = 5/12 of the length; the stake gives a right angle at B. -/
def c23 : Prop :=
  ∀ A B C : Pt, A ≠ B → dist B C = 5 / 12 * dist A B → dist A C = 13 / 12 * dist A B →
    ∠ A B C = Real.pi / 2

theorem c23_true : c23 := by
  intro A B C _ h1 h2
  rw [← dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two, h2, dist_comm C B, h1]
  ring

/-- hiranyakesin-sulbasutra-1-11 (SatSS 25.1.11): "Or, having added [a cord as long as the length] to the length,
and its fourth: the length with the fourth is the diagonal cord, the remainder the transverse side." With the
length AB, the diagonal AC = 5/4 AB and the transverse BC = 3/4 AB make a right angle at B. -/
def c24 : Prop :=
  ∀ A B C : Pt, A ≠ B → dist B C = 3 / 4 * dist A B → dist A C = 5 / 4 * dist A B →
    ∠ A B C = Real.pi / 2

theorem c24_true : c24 := by
  intro A B C _ h1 h2
  rw [← dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two, h2, dist_comm C B, h1]
  ring

/-- hiranyakesin-sulbasutra-1-13 (SatSS 25.1.13): "The diagonal cord of an oblong produces both [areas] that its
long side and its short side produce separately." For an oblong `P Q R S` with long side `PQ` and short side
`QR`, the square on the diagonal `PR` equals the squares on `PQ` and `QR` together. -/
def c25 : Prop :=
  ∀ P Q R S : Pt, IsRect P Q R S → dist Q R < dist P Q →
    ∀ X₁ Y₁ X₂ Y₂ X₃ Y₃ : Pt, SqOn P X₁ Y₁ R → SqOn P X₂ Y₂ Q → SqOn Q X₃ Y₃ R →
      area (convexHull ℝ {P, X₁, Y₁, R}) =
        area (convexHull ℝ {P, X₂, Y₂, Q}) + area (convexHull ℝ {Q, X₃, Y₃, R})

theorem c25_true : c25 := by
  intro P Q R S hR _ X₁ Y₁ X₂ Y₂ X₃ Y₃ h1 h2 h3
  rw [BookI.Prop47to48Aux.area_square_on h1, BookI.Prop47to48Aux.area_square_on h2,
    BookI.Prop47to48Aux.area_square_on h3]
  have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two P Q R).2 hR.2.2.2.2.1
  rw [dist_comm R Q] at this
  nlinarith [this]

end OldestOpen.Listed.r3u48
