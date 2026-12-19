import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Listed claims, unit r2u01, half b (Eudemus on Hippocrates' lunes; Ps.-Aristotle, On Indivisible Lines)

Conventions:
* Plane geometry uses `OldestOpen.Euclid.Pt`; areas are `OldestOpen.Euclid.area` (Lebesgue measure).
* A circular segment on a chord `PQ`, lying on the side of `PQ` where `X` is, is the closed disk cut by the
  closed half-plane `{Y | line[ℝ, P, Q].WSameSide Y X}`. A lune is a closed disk part minus an open disk.
* "Similar segments" (Elements III def. 11: segments admitting equal angles) are read through their central
  angles: two minor segments are similar when their chords subtend equal angles at their centres. A minor
  segment on `PQ` lying on the side of `X` has its centre on the other side of `PQ` from `X`.
* "Lines commensurable with a line `a`" are the lengths `q * a`, `q` a positive rational; a length `u`
  "measures" `b` when `b = n * u` for a natural `n`. A line is "rational" relative to an assigned line `ρ`
  when its square is a rational multiple of `ρ ^ 2` (Elements X def. 3).
* The atomists' "partless" (indivisible) line is a posit with no model among positive reals; claims that
  only follow from it are not stated. Where the source makes an arithmetical claim about the atom (c47), the
  atom is a positive length less than one foot.
-/

namespace OldestOpen.Listed.r2u01

open EuclideanGeometry OldestOpen.Euclid Real

private lemma dsq (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma inn (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  ring

private lemma nsq (u : Pt) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inn]; ring

private lemma lm (P Q : Pt) (s : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q s : Pt) i = P i + s * (Q i - P i) := by
  simp [AffineMap.lineMap_apply] <;> ring

private lemma mid (P Q : Pt) (i : Fin 2) : (midpoint ℝ P Q : Pt) i = (P i + Q i) / 2 := by
  rw [midpoint_eq_smul_add]; simp [invOf_eq_inv] <;> ring

private lemma coord_eq {P Q : Pt} (h : P = Q) (i : Fin 2) : P i = Q i := by rw [h]

private lemma pos_of_ne {A B : Pt} (h : A ≠ B) : 0 < (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
  rw [← dsq]; exact pow_pos (dist_pos.2 h) 2

private lemma obtuse {A B C : Pt} (h : inner ℝ (A - B) (C - B) < 0) : π / 2 < ∠ A B C := by
  have hu : A - B ≠ 0 := by intro h0; rw [h0, inner_zero_left] at h; exact lt_irrefl _ h
  have hv : C - B ≠ 0 := by intro h0; rw [h0, inner_zero_right] at h; exact lt_irrefl _ h
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub, ← not_le,
    Real.arccos_le_pi_div_two, not_le]
  exact div_neg_of_neg_of_pos h (mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hv))

/-- **eudemus-history-of-geometry-s3** (Simplicius, in Phys. 61.18-62.13, quoting Eudemus). "He first
showed how a lune whose outer circumference is a semicircle is squared: about an isosceles right-angled
triangle he described a semicircle, and about the base a segment of a circle similar to those cut off by
the joined lines ... the lune will be equal to the triangle."
The lune lies between the semicircle on `AB` (on the side of `C`) and the segment on `AB` similar to those
on `AC`, `CB` (central angle `∠ A O C`, `O` the midpoint of `AB`). -/
def c26 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 → dist C A = dist C B →
    ∀ D : Pt, dist D A = dist D B → line[ℝ, A, B].SOppSide D C →
      ∠ A D B = ∠ A (midpoint ℝ A B) C →
      area ((Metric.closedBall (midpoint ℝ A B) (dist A B / 2) ∩ {X | line[ℝ, A, B].WSameSide X C}) \
        Metric.ball D (dist D A)) = area (convexHull ℝ {A, B, C})

/-- **eudemus-history-of-geometry-s4** (Simplicius, in Phys. 62.13-64.7, Eudemus). "Next he supposes the
outer circumference greater than a semicircle, constructing a trapezium having three sides equal to one
another, and the one, the greater of the parallels, three times each of those in square; he encloses the
trapezium in a circle and describes about its greatest side a segment similar to those cut off from the
circle by the three equal sides. ... BΓ is more than double in square each of BA, AΓ ... the angle standing
on the greater side of the trapezium is acute; therefore the segment in which it is, is greater than a
semicircle" and (Simplicius' completion) "the lune is equal to the trapezium".
Trapezium `B A G D` (`G` = Γ, `D` = Δ), `AG ∥ BD`. -/
def c27 : Prop :=
  ∀ B A G D : Pt, A ∉ line[ℝ, B, D] → dist B A = dist A G → dist A G = dist G D →
    (∃ k : ℝ, 0 < k ∧ G - A = k • (D - B)) → dist B D ^ 2 = 3 * dist B A ^ 2 →
    (∃ O : Pt, dist O B = dist O A ∧ dist O A = dist O G ∧ dist O G = dist O D) ∧
    dist B G ^ 2 > 2 * dist B A ^ 2 ∧ ∠ B G D < π / 2 ∧
    ∀ O : Pt, dist O B = dist O A → dist O A = dist O G → dist O G = dist O D →
      line[ℝ, B, D].SSameSide O A ∧
      ∀ P : Pt, dist P B = dist P D → line[ℝ, B, D].SOppSide P A → ∠ B P D = ∠ B O A →
        area ((Metric.closedBall O (dist O B) ∩ {X | line[ℝ, B, D].WSameSide X A}) \
          Metric.ball P (dist P B)) = area (convexHull ℝ {B, A, G, D})

/-- **eudemus-history-of-geometry-s5** (Simplicius, in Phys. 64.7-66.14, Eudemus). "Let there be a circle with
diameter AB and centre K; let ΓΔ bisect BK at right angles; let EZ be placed between this and the
circumference, verging to B, being one and a half times the radius in square; let EH be drawn parallel to
AB ... BH will be equal to EK ... the trapezium EKBH will be enclosed by a circle ... let a segment be
described about the triangle EZH similar to each of the segments EK, KB, BH. Then the lune whose outer
circumference is EKBH will be equal to the rectilinear figure made of the three triangles BZH, BZK, EKZ."
`Z` lies on ΓΔ (`dist Z K = dist Z B`), `E` on the circle, `Z` between `B` and `E`. -/
def c28 : Prop :=
  ∀ K B E Z H : Pt, K ≠ B → dist K E = dist K B → dist Z K = dist Z B → Sbtw ℝ B Z E →
    dist E Z ^ 2 = 3 / 2 * dist K B ^ 2 → H ∈ line[ℝ, K, Z] → (∃ μ : ℝ, H - E = μ • (B - K)) →
    dist B H = dist E K ∧
    (∃ O : Pt, dist O E = dist O K ∧ dist O K = dist O B ∧ dist O B = dist O H) ∧
    ∀ O P : Pt, dist O E = dist O K → dist O K = dist O B → dist O B = dist O H →
      dist P E = dist P Z → dist P Z = dist P H →
      ∠ E P Z = ∠ E O K ∧ ∠ Z P H = ∠ E O K ∧
      area ((Metric.closedBall O (dist O E) ∩ {X | line[ℝ, E, H].WSameSide X K}) \
          Metric.ball P (dist P E)) =
        area (convexHull ℝ {B, Z, H}) + area (convexHull ℝ {B, Z, K}) + area (convexHull ℝ {E, K, Z})

/-- **eudemus-history-of-geometry-s6** (Simplicius, in Phys. 66.14-67.2, Eudemus). "That this lune has its
outer circumference less than a semicircle he shows through the angle EKH, lying in the outer segment, being
obtuse ... EZ is one and a half times the radius in square ... EK is more than double KZ in square ... so EZ is
greater in square than EK, KZ [as 6 exceeds 5]; therefore the angle at K is obtuse, therefore the segment in
which it is, is less than a semicircle." With the cited steps: the angle at `Z` of `BKZ` is greater than the angle at
`K`, so `KB > BZ`; `EB : BK = EK : KZ` (similar triangles `BEK`, `BKZ`). Configuration of `c28`; the segment containing `K` on the chord `EH`
is less than a semicircle when `K` and the centre `O` of the circle through `E, K, H` lie on opposite sides of
`EH` (negative inner product along the normal through the midpoint of `EH`). -/
def c29 : Prop :=
  ∀ K B E Z H : Pt, K ≠ B → dist K E = dist K B → dist Z K = dist Z B → Sbtw ℝ B Z E →
    dist E Z ^ 2 = 3 / 2 * dist K B ^ 2 → H ∈ line[ℝ, K, Z] → (∃ μ : ℝ, H - E = μ • (B - K)) →
    ∠ K Z B > ∠ Z K B ∧ dist K B > dist B Z ∧ dist E B / dist B K = dist E K / dist K Z ∧
    dist E K ^ 2 > 2 * dist K Z ^ 2 ∧ dist E Z ^ 2 > dist E K ^ 2 + dist K Z ^ 2 ∧ ∠ E K H > π / 2 ∧
    ∀ O : Pt, dist O E = dist O K → dist O K = dist O H →
      inner ℝ (K - midpoint ℝ E H) (O - midpoint ℝ E H) < 0

private lemma c29_alg (b0 b1 e0 e1 t s μ : ℝ) (hR : 0 < b0 ^ 2 + b1 ^ 2) (ht0 : 0 < t) (ht1 : t < 1)
    (hE : e0 ^ 2 + e1 ^ 2 = b0 ^ 2 + b1 ^ 2)
    (hZ : ((1 - t) * b0 + t * e0) ^ 2 + ((1 - t) * b1 + t * e1) ^ 2 =
      (t * (e0 - b0)) ^ 2 + (t * (e1 - b1)) ^ 2)
    (hEZ : ((1 - t) * (e0 - b0)) ^ 2 + ((1 - t) * (e1 - b1)) ^ 2 = 3 / 2 * (b0 ^ 2 + b1 ^ 2))
    (q0 : s * ((1 - t) * b0 + t * e0) = e0 + μ * b0) (q1 : s * ((1 - t) * b1 + t * e1) = e1 + μ * b1) :
    t < 1 / 3 ∧ ((1 - t) * b0 + t * e0) ^ 2 + ((1 - t) * b1 + t * e1) ^ 2 = t * (b0 ^ 2 + b1 ^ 2) ∧
      e0 * (e0 + μ * b0) + e1 * (e1 + μ * b1) < 0 := by
  have D1 : (1 - 2 * t) * (b0 ^ 2 + b1 ^ 2) + 2 * t * (b0 * e0 + b1 * e1) = 0 := by
    linear_combination hZ
  have D2 : (1 - t) ^ 2 * (2 * (b0 ^ 2 + b1 ^ 2) - 2 * (b0 * e0 + b1 * e1)) = 3 / 2 * (b0 ^ 2 + b1 ^ 2) := by
    linear_combination hEZ - (1 - t) ^ 2 * hE
  have E0 : ((1 - t) ^ 2 - 3 / 2 * t) * (b0 ^ 2 + b1 ^ 2) = 0 := by
    linear_combination t * D2 + (1 - t) ^ 2 * D1
  have E1 : (1 - t) ^ 2 = 3 / 2 * t := by
    rcases mul_eq_zero.1 E0 with h | h
    · linarith
    · linarith
  have ht3 : t < 1 / 3 := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ht1.le)]
  have ht4 : 1 / 4 < t := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg t]
  have KZ : ((1 - t) * b0 + t * e0) ^ 2 + ((1 - t) * b1 + t * e1) ^ 2 = t * (b0 ^ 2 + b1 ^ 2) := by
    linear_combination t ^ 2 * hE + (1 - t) * D1
  have hc : (s * t - 1) * (e0 * b1 - e1 * b0) = 0 := by
    linear_combination b1 * q0 - b0 * q1
  have hc2 : 4 * t ^ 2 * (e0 * b1 - e1 * b0) ^ 2 = (b0 ^ 2 + b1 ^ 2) ^ 2 * (4 * t - 1) := by
    linear_combination (4 * t ^ 2 * (b0 ^ 2 + b1 ^ 2)) * hE -
      ((2 * t - 1) * (b0 ^ 2 + b1 ^ 2) + 2 * t * (b0 * e0 + b1 * e1)) * D1
  have hc0 : e0 * b1 - e1 * b0 ≠ 0 := by
    intro h
    rw [h] at hc2
    nlinarith [mul_pos (pow_pos hR 2) (by linarith : (0 : ℝ) < 4 * t - 1)]
  have hst : s * t - 1 = 0 := by
    rcases mul_eq_zero.1 hc with h | h
    · exact h
    · exact absurd h hc0
  have key : 2 * t ^ 2 * (e0 * (e0 + μ * b0) + e1 * (e1 + μ * b1)) = (b0 ^ 2 + b1 ^ 2) * (3 * t - 1) := by
    linear_combination (-2 * t ^ 2 * e0) * q0 + (-2 * t ^ 2 * e1) * q1 +
      (2 * t * ((1 - t) * (b0 * e0 + b1 * e1) + t * (e0 ^ 2 + e1 ^ 2))) * hst + (1 - t) * D1 + 2 * t ^ 2 * hE
  refine ⟨ht3, KZ, ?_⟩
  by_contra h
  push_neg at h
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * t ^ 2) h, mul_pos hR (by linarith : (0 : ℝ) < 1 - 3 * t)]

theorem c29_true : c29 := by
  intro K B E Z H hKB hE hZ hZbt hEZ hH hμ
  obtain ⟨μ, hμ⟩ := hμ
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hZt⟩, hZB, hZE⟩ := hZbt
  have ht0' : t ≠ 0 := by rintro rfl; apply hZB; rw [← hZt, AffineMap.lineMap_apply_zero]
  have ht1' : t ≠ 1 := by rintro rfl; apply hZE; rw [← hZt, AffineMap.lineMap_apply_one]
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hH
  have z : ∀ i, Z i = B i + t * (E i - B i) := fun i => by rw [← hZt, lm]
  have h : ∀ i, H i = K i + s * (Z i - K i) := fun i => by rw [← hs, lm]
  have m : ∀ i, H i - E i = μ * (B i - K i) := fun i => by
    have := coord_eq hμ i; simpa using this
  have h' : ∀ i, H i = E i + μ * (B i - K i) := fun i => by linarith [m i]
  have hR : 0 < (B 0 - K 0) ^ 2 + (B 1 - K 1) ^ 2 := by have := pos_of_ne hKB; linarith
  have hE' : (E 0 - K 0) ^ 2 + (E 1 - K 1) ^ 2 = (B 0 - K 0) ^ 2 + (B 1 - K 1) ^ 2 := by
    have h2 : dist K E ^ 2 = dist K B ^ 2 := by rw [hE]
    rw [dsq, dsq] at h2; linarith
  have hZ' : ((1 - t) * (B 0 - K 0) + t * (E 0 - K 0)) ^ 2 + ((1 - t) * (B 1 - K 1) + t * (E 1 - K 1)) ^ 2 =
      (t * ((E 0 - K 0) - (B 0 - K 0))) ^ 2 + (t * ((E 1 - K 1) - (B 1 - K 1))) ^ 2 := by
    have h2 : dist Z K ^ 2 = dist Z B ^ 2 := by rw [hZ]
    rw [dsq, dsq, z 0, z 1] at h2; linear_combination h2
  have hEZ' : ((1 - t) * ((E 0 - K 0) - (B 0 - K 0))) ^ 2 + ((1 - t) * ((E 1 - K 1) - (B 1 - K 1))) ^ 2 =
      3 / 2 * ((B 0 - K 0) ^ 2 + (B 1 - K 1) ^ 2) := by
    have h2 := hEZ
    rw [dsq, dsq, z 0, z 1] at h2; linear_combination h2
  have q : ∀ i, s * ((1 - t) * (B i - K i) + t * (E i - K i)) = (E i - K i) + μ * (B i - K i) := by
    intro i
    have := m i
    rw [h i, z i] at this
    linear_combination this
  obtain ⟨ht3, hKZ, hin⟩ := c29_alg (B 0 - K 0) (B 1 - K 1) (E 0 - K 0) (E 1 - K 1) t s μ hR
    (lt_of_le_of_ne ht0 (Ne.symm ht0')) (lt_of_le_of_ne ht1 ht1') hE' hZ' hEZ' (q 0) (q 1)
  have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
  have hb : 0 < dist B K := dist_pos.2 hKB.symm
  have hKZd : dist K Z ^ 2 = t * dist B K ^ 2 := by
    rw [dsq, dsq, z 0, z 1]; linear_combination hKZ
  have ha : 0 < dist K Z := by
    have h2 : 0 < dist K Z ^ 2 := by rw [hKZd]; exact mul_pos htp (pow_pos hb 2)
    exact lt_of_le_of_ne dist_nonneg (fun h0 => by rw [← h0] at h2; simp at h2)
  have hBZ : dist B Z = dist K Z := by rw [dist_comm B Z, ← hZ, dist_comm]
  have hZB' : dist Z B = dist K Z := by rw [← hZ, dist_comm]
  have hEK : dist E K = dist B K := by rw [dist_comm E K, hE, dist_comm]
  have h1 : dist Z B ^ 2 = t ^ 2 * dist E B ^ 2 := by rw [dsq, dsq, z 0, z 1]; ring
  have h2 : dist Z B ^ 2 = t * dist B K ^ 2 := by rw [hZB', hKZd]
  have hEB : t * dist E B ^ 2 = dist B K ^ 2 := by
    have : t * (t * dist E B ^ 2 - dist B K ^ 2) = 0 := by linear_combination h1.symm.trans h2
    have := (mul_eq_zero.1 this).resolve_left htp.ne'
    linarith
  have hEBp : 0 < dist E B := by
    by_contra hc
    have : dist E B = 0 := le_antisymm (not_lt.1 hc) dist_nonneg
    rw [this] at hEB
    have h0 : t * (0 : ℝ) ^ 2 = 0 := by ring
    linarith [pow_pos hb 2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have L1 := EuclideanGeometry.law_cos Z K B
    have L2 := EuclideanGeometry.law_cos K Z B
    rw [hZB', dist_comm Z K] at L1
    rw [dist_comm K B, hBZ] at L2
    by_contra hc
    push_neg at hc
    have hcos : Real.cos (∠ Z K B) ≤ Real.cos (∠ K Z B) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg _ _ _)
        (EuclideanGeometry.angle_le_pi _ _ _) hc
    have e1 : dist B K * (dist B K - 2 * dist K Z * Real.cos (∠ Z K B)) = 0 := by linear_combination -L1
    have e1' := (mul_eq_zero.1 e1).resolve_left hb.ne'
    have e3 : 2 * dist K Z ^ 2 * Real.cos (∠ Z K B) = dist K Z * dist B K := by
      linear_combination (-dist K Z) * e1'
    have e2 : 2 * dist K Z ^ 2 * Real.cos (∠ K Z B) = 2 * dist K Z ^ 2 - dist B K ^ 2 := by
      linear_combination L2
    have e4 := mul_le_mul_of_nonneg_left hcos (by positivity : (0 : ℝ) ≤ 2 * dist K Z ^ 2)
    have e5 : 2 * dist K Z ^ 2 - dist B K ^ 2 < 0 := by
      have e6 := mul_pos (pow_pos hb 2) (show (0 : ℝ) < 1 - 2 * t by linarith)
      have e7 : dist B K ^ 2 * (1 - 2 * t) = dist B K ^ 2 - 2 * (t * dist B K ^ 2) := by ring
      rw [hKZd]; linarith
    rw [e3, e2] at e4
    linarith [mul_pos ha hb]
  · rw [hBZ, dist_comm K B]
    by_contra hc
    push_neg at hc
    have e8 := mul_self_le_mul_self dist_nonneg hc
    have e9 : dist K Z * dist K Z = t * dist B K ^ 2 := by rw [← hKZd]; ring
    have e10 : dist B K * dist B K = dist B K ^ 2 := by ring
    have e6 := mul_pos (pow_pos hb 2) (show (0 : ℝ) < 1 - t by linarith)
    have e7 : dist B K ^ 2 * (1 - t) = dist B K ^ 2 - t * dist B K ^ 2 := by ring
    linarith
  · rw [div_eq_div_iff hb.ne' ha.ne', hEK]
    refine (pow_left_inj₀ (mul_nonneg dist_nonneg dist_nonneg) (mul_nonneg dist_nonneg dist_nonneg)
      two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, hKZd]
    linear_combination dist B K ^ 2 * hEB
  · clear htp hb hKZd ha hBZ hZB' hEK h1 h2 hEB hEBp
    rw [dsq, dsq, z 0, z 1]
    nlinarith [hE', hKZ, mul_pos hR (show (0 : ℝ) < 1 - 2 * t by linarith)]
  · clear htp hb hKZd ha hBZ hZB' hEK h1 h2 hEB hEBp
    rw [hEZ, dsq K B, dsq E K, dsq K Z, z 0, z 1]
    nlinarith [hE', hKZ, mul_pos hR (show (0 : ℝ) < 1 / 2 - t by linarith)]
  · apply obtuse
    rw [inn]
    simp only [PiLp.sub_apply]
    rw [h' 0, h' 1]
    linarith [hin]
  · intro O hOE hOK
    have e1 : dist O E ^ 2 = dist O K ^ 2 := by rw [hOE]
    have e2 : dist O K ^ 2 = dist O H ^ 2 := by rw [hOK]
    rw [dsq, dsq] at e1 e2
    rw [inn]
    simp only [PiLp.sub_apply, mid]
    rw [h' 0, h' 1] at e2 ⊢
    linarith [hin, e1, e2]

/-- **eudemus-history-of-geometry-s7** (Simplicius, in Phys. 67.2-6, Eudemus). "Thus Hippocrates squared every
lune, if indeed both the one with a semicircle, and the one with greater, and the one with less than a semicircle
as outer circumference." The mathematical claim: every lune can be squared. A lune: the segment of the circle
about `O` on the chord `AB` on the side of `Q`, less the (smaller) segment of another circle about `O'` on the same
chord and side; squared: a square equal to it has a side whose ends are constructible from the given points. -/
def c30 : Prop :=
  ∀ A B Q O O' : Pt, A ≠ B → Q ∉ line[ℝ, A, B] → O ≠ O' → dist O A = dist O B → dist O' A = dist O' B →
    Metric.closedBall O' (dist O' A) ∩ {X | line[ℝ, A, B].WSameSide X Q} ⊆
      Metric.closedBall O (dist O A) ∩ {X | line[ℝ, A, B].WSameSide X Q} →
    ∃ P₁ P₂ : Pt, Constructible {A, B, Q, O, O'} P₁ ∧ Constructible {A, B, Q, O, O'} P₂ ∧
      dist P₁ P₂ ^ 2 = area ((Metric.closedBall O (dist O A) ∩ {X | line[ℝ, A, B].WSameSide X Q}) \
        Metric.ball O' (dist O' A))

/-- **eudemus-history-of-geometry-s8** (Simplicius, in Phys. 67.10-68.32, Eudemus). "He squared a lune together
with a circle thus: let there be two circles about centre K, the diameter of the outer six times that of the
inner in square; a hexagon ABΓΔEZ being inscribed in the inner circle, let KA, KB, KΓ be joined from the centre
and produced to the circumference of the outer circle, and let HΘ, ΘI be joined ... and about HI let a segment
be described similar to that cut off by HΘ ... the triangle and the hexagon are equal to the said lune and the
inner circle." Inner radius `r`, outer `R`; hexagon vertices `V i`, `H, Θ, I` = `W 0, W 1, W 2`. With the cited
steps: `HI` is three times `HΘ` in square; the segment on `HI` equals the segments cut off from the outer circle by
`HΘ`, `ΘI` together with those cut off from the inner circle by the six sides of the hexagon; so the lune `HΘI`
together with the six inner segments equals the triangle `HΘI`. A segment cut off by a side is the part of the disc
on the far side of that side from the centre `K`. -/
def c31 : Prop :=
  ∀ (K : Pt) (r R θ : ℝ), 0 < r → 0 < R → (2 * R) ^ 2 = 6 * (2 * r) ^ 2 →
    let V : ℕ → Pt := fun i => K + r • !₂[Real.cos (θ + i * π / 3), Real.sin (θ + i * π / 3)]
    let W : ℕ → Pt := fun i => K + R • !₂[Real.cos (θ + i * π / 3), Real.sin (θ + i * π / 3)]
    let six : ℝ := ∑ i ∈ Finset.range 6,
      area (Metric.closedBall K r ∩ {X | line[ℝ, V i, V (i + 1)].WOppSide X K})
    dist (W 0) (W 2) ^ 2 = 3 * dist (W 0) (W 1) ^ 2 ∧
    ∀ P : Pt, dist P (W 0) = dist P (W 2) → line[ℝ, W 0, W 2].SOppSide P (W 1) →
      ∠ (W 0) P (W 2) = ∠ (W 0) K (W 1) →
      let lune := (Metric.closedBall K R ∩ {X | line[ℝ, W 0, W 2].WSameSide X (W 1)}) \
          Metric.ball P (dist P (W 0))
      area (Metric.closedBall P (dist P (W 0)) ∩ {X | line[ℝ, W 0, W 2].WSameSide X (W 1)}) =
        area (Metric.closedBall K R ∩ {X | line[ℝ, W 0, W 1].WOppSide X K}) +
          area (Metric.closedBall K R ∩ {X | line[ℝ, W 1, W 2].WOppSide X K}) + six ∧
      area lune + six = area (convexHull ℝ {W 0, W 1, W 2}) ∧
      area lune + area (Metric.closedBall K r) =
        area (convexHull ℝ {W 0, W 1, W 2}) + area (convexHull ℝ (V '' Set.Iio 6))

/-- **ps-aristotle-on-indivisible-lines-s6** (On Indivisible Lines 968b). "From what the mathematicians
themselves say there would be an indivisible line, if commensurable lines are those measured by the same
measure; all that are commensurable are measured. For there would be some length by which all will be
measured. This must be indivisible." Stated: for any line `a`, one length measures every line commensurable
with `a` (the inference to indivisibility is not mathematics). -/
def c37 : Prop :=
  ∀ a : ℝ, 0 < a → ∃ u : ℝ, 0 < u ∧ ∀ b : ℝ, 0 < b → (∃ q : ℚ, b = q * a) → ∃ n : ℕ, b = n * u

theorem c37_false : ¬ c37 := by
  intro h
  obtain ⟨u, hu, H⟩ := h 1 one_pos
  obtain ⟨q, hq0, hqu⟩ := exists_rat_btwn hu
  obtain ⟨n, hn⟩ := H q hq0 ⟨q, by ring⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, Nat.cast_zero, zero_mul] at hn; linarith
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
    nlinarith

/-- **ps-aristotle-on-indivisible-lines-s8a** (968b). "The same will happen with plane figures: for all the
squares on rational lines are commensurable with one another, so that their measure will be partless."
Stated: the squares on any two lines rational relative to an assigned line `ρ` are commensurable. -/
def c38 : Prop :=
  ∀ ρ a b : ℝ, 0 < ρ → 0 < a → 0 < b → (∃ q : ℚ, a ^ 2 = q * ρ ^ 2) → (∃ q : ℚ, b ^ 2 = q * ρ ^ 2) →
    ∃ q : ℚ, a ^ 2 = q * b ^ 2

theorem c38_true : c38 := by
  rintro ρ a b _ _ hb ⟨q1, h1⟩ ⟨q2, h2⟩
  have hq2 : (q2 : ℝ) ≠ 0 := by
    intro h; rw [h, zero_mul] at h2; have := pow_pos hb 2; linarith
  refine ⟨q1 / q2, ?_⟩
  push_cast
  rw [h1, h2, div_mul_eq_mul_div, eq_div_iff hq2]
  ring

/-- **ps-aristotle-on-indivisible-lines-s11** (969a). "As a line, the division is at a point, and likewise at any
whatever, every line not indivisible would have infinitely many divisions ... It is possible to cut every line
not indivisible in the prescribed [ratio]." The ratio is given by two given segments `CD`, `EF`; the cut point is
constructible from the given points. -/
def c41 : Prop :=
  ∀ A B : Pt, A ≠ B → {P : Pt | Sbtw ℝ A P B}.Infinite ∧
    ∀ C D E F : Pt, C ≠ D → E ≠ F → ∃ P : Pt, Constructible {A, B, C, D, E, F} P ∧ Sbtw ℝ A P B ∧
      dist A P * dist E F = dist P B * dist C D

theorem c41_true : c41 := by
  intro A B hAB
  refine ⟨?_, ?_⟩
  · haveI : Infinite (Set.Ioo (0 : ℝ) 1) := (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).to_subtype
    refine Set.infinite_of_injective_forall_mem
      (f := fun x : Set.Ioo (0 : ℝ) 1 => AffineMap.lineMap A B (x : ℝ)) ?_ ?_
    · intro x y hxy
      exact Subtype.ext (AffineMap.lineMap_injective ℝ hAB hxy)
    · intro x
      exact sbtw_lineMap_iff.2 ⟨hAB, x.2⟩
  · intro C D E F hCD hEF
    have hA : Constructible {A, B, C, D, E, F} A := .base (by simp)
    have hB : Constructible {A, B, C, D, E, F} B := .base (by simp)
    have hC : Constructible {A, B, C, D, E, F} C := .base (by simp)
    have hD : Constructible {A, B, C, D, E, F} D := .base (by simp)
    have hE : Constructible {A, B, C, D, E, F} E := .base (by simp)
    have hF : Constructible {A, B, C, D, E, F} F := .base (by simp)
    obtain ⟨w, hw, hn⟩ := BookI.Prop09to12Aux.exists_apex_vector A B
    have hX : Constructible {A, B, C, D, E, F} (midpoint ℝ A B + w) :=
      BookI.Prop09to12Aux.constructible_apex hA hB hAB hw hn
    obtain ⟨X, hXe⟩ : ∃ X, X = midpoint ℝ A B + w := ⟨_, rfl⟩
    rw [← hXe] at hX
    have hw' : w 0 * (B 0 - A 0) + w 1 * (B 1 - A 1) = 0 := by rw [inn] at hw; simpa using hw
    have hn' : w 0 ^ 2 + w 1 ^ 2 = 3 / 4 * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) := by
      rw [nsq, nsq] at hn; simpa using hn
    have hv := pos_of_ne hAB
    have xc : ∀ i, X i = (A i + B i) / 2 + w i := fun i => by rw [hXe, PiLp.add_apply, mid]
    have hcr : (B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0) ≠ 0 := by
      rw [xc 0, xc 1]
      intro h0
      have h2 : ((B 0 - A 0) * w 1 - (B 1 - A 1) * w 0) ^ 2 =
          3 / 4 * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) ^ 2 := by
        linear_combination ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * hn' -
          (w 0 * (B 0 - A 0) + w 1 * (B 1 - A 1)) * hw'
      have h1 : (B 0 - A 0) * w 1 - (B 1 - A 1) * w 0 = 0 := by linear_combination h0
      rw [h1] at h2
      nlinarith [pow_pos hv 2]
    have hAX : A ≠ X := by intro h; apply hcr; rw [← h]; ring
    have hn0 : 0 < dist A X := dist_pos.2 hAX
    have hc : 0 < dist C D := dist_pos.2 hCD
    have he : 0 < dist E F := dist_pos.2 hEF
    obtain ⟨L1, hL1, hdL1⟩ := BookI.Prop20to23Aux.constructible_transfer hA hC hD
    obtain ⟨U, hUe⟩ : ∃ U, U = AffineMap.lineMap A X (dist C D / dist A X) := ⟨_, rfl⟩
    have hU : Constructible {A, B, C, D, E, F} U := by
      refine Constructible.lineCircle hA hX hA hL1 hAX ?_ ?_
      · rw [hUe]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
      · rw [hUe, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos (div_pos hc hn0), dist_comm L1 A, hdL1,
          div_mul_cancel₀ _ hn0.ne']
    obtain ⟨L2, hL2, hdL2⟩ := BookI.Prop20to23Aux.constructible_transfer hU hE hF
    obtain ⟨V, hVe⟩ : ∃ V, V = AffineMap.lineMap A X ((dist C D + dist E F) / dist A X) := ⟨_, rfl⟩
    have hV : Constructible {A, B, C, D, E, F} V := by
      refine Constructible.lineCircle hA hX hU hL2 hAX ?_ ?_
      · rw [hVe]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
      · have e1 : (dist C D + dist E F) / dist A X - dist C D / dist A X = dist E F / dist A X := by ring
        rw [hVe, hUe, dist_lineMap_lineMap, Real.dist_eq, e1, abs_of_pos (div_pos he hn0),
          div_mul_cancel₀ _ hn0.ne', dist_comm L2, ← hUe, hdL2]
    have hQ := BookI.Prop39to42Aux.constructible_translate hU hB hV
    have uc : ∀ i, U i = A i + dist C D / dist A X * (X i - A i) := fun i => by rw [hUe, lm]
    have vc : ∀ i, V i = A i + (dist C D + dist E F) / dist A X * (X i - A i) := fun i => by rw [hVe, lm]
    have hx : BookI.Prop39to42Aux.cross (B - A) (U + B - V - U) ≠ 0 := by
      have e2 : BookI.Prop39to42Aux.cross (B - A) (U + B - V - U) =
          -((dist C D + dist E F) / dist A X) *
            ((B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0)) := by
        simp only [BookI.Prop39to42Aux.cross, PiLp.sub_apply, PiLp.add_apply, uc, vc]; ring
      rw [e2]
      exact mul_ne_zero (neg_ne_zero.2 (div_pos (by linarith) hn0).ne') hcr
    have hUQ : U ≠ U + B - V := by
      intro h; apply hx; rw [← h, sub_self]; simp [BookI.Prop39to42Aux.cross]
    have hs0 : 0 < dist C D / (dist C D + dist E F) := div_pos hc (by linarith)
    have hs1 : 0 < 1 - dist C D / (dist C D + dist E F) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hP1 : AffineMap.lineMap A B (dist C D / (dist C D + dist E F)) ∈ line[ℝ, A, B] :=
      AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have hP2 : AffineMap.lineMap A B (dist C D / (dist C D + dist E F)) ∈ line[ℝ, U, U + B - V] := by
      rw [BookI.Prop39to42Aux.mem_line_iff hUQ]
      have key : dist C D / (dist C D + dist E F) * ((dist C D + dist E F) / dist A X) =
          dist C D / dist A X := by
        field_simp
      have e3 : BookI.Prop39to42Aux.cross (AffineMap.lineMap A B (dist C D / (dist C D + dist E F)) - U)
          (U + B - V - U) = (dist C D / dist A X - dist C D / (dist C D + dist E F) *
            ((dist C D + dist E F) / dist A X)) *
            ((B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0)) := by
        simp only [BookI.Prop39to42Aux.cross, PiLp.sub_apply, PiLp.add_apply, uc, vc, lm]; ring
      rw [e3, key, sub_self, zero_mul]
    refine ⟨AffineMap.lineMap A B (dist C D / (dist C D + dist E F)),
      BookI.Prop39to42Aux.constructible_inter hA hB hU hQ hAB hUQ hx hP1 hP2,
      sbtw_lineMap_iff.2 ⟨hAB, hs0, by linarith⟩, ?_⟩
    rw [dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs0,
      abs_of_pos hs1]
    field_simp
    ring

/-- **ps-aristotle-on-indivisible-lines-s13** (969a). "If, because in numbers the few has finitely many divisions,
one should claim the same of the small in lines, that is foolish. For there the generation is from partless
things, and there is something which is the principle of numbers, and every number that is not infinite has
finitely many divisions; with magnitudes it is not alike." Stated: a number `n` has finitely many places of
division (between its units), a magnitude `a` infinitely many. -/
def c42 : Prop :=
  (∀ n : ℕ, {k : ℕ | 0 < k ∧ k < n}.Finite) ∧ ∀ a : ℝ, 0 < a → {x : ℝ | 0 < x ∧ x < a}.Infinite

theorem c42_true : c42 :=
  ⟨fun n => (Set.finite_Iio n).subset (fun _ hk => hk.2), fun _ ha => Set.Ioo_infinite ha⟩

/-- **ps-aristotle-on-indivisible-lines-s19** (969b). "The argument about commensurable lines, that all are
measured by one and the same measure, is altogether sophistical ... it is contradictory to make every line
commensurable and to claim that there is a common measure of all commensurables." Stated: no single length
measures every line commensurable with a given line; and no single length measures every line (so lines cannot
all be commensurable through one common measure). -/
def c44 : Prop :=
  (∀ a : ℝ, 0 < a → ¬ ∃ u : ℝ, 0 < u ∧ ∀ b : ℝ, 0 < b → (∃ q : ℚ, b = q * a) → ∃ n : ℕ, b = n * u) ∧
  ¬ ∃ u : ℝ, 0 < u ∧ ∀ b : ℝ, 0 < b → ∃ n : ℕ, b = n * u

theorem c44_true : c44 := by
  refine ⟨?_, ?_⟩
  swap
  · rintro ⟨u, hu, H⟩
    obtain ⟨n, hn⟩ := H (u / 2) (by linarith)
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hn; linarith
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      nlinarith
  rintro a ha ⟨u, hu, H⟩
  obtain ⟨q, hq0, hqu⟩ := exists_rat_btwn (div_pos hu ha)
  have hb : 0 < (q : ℝ) * a := mul_pos hq0 ha
  have hbu : (q : ℝ) * a < u := (lt_div_iff₀ ha).1 hqu
  obtain ⟨n, hn⟩ := H _ hb ⟨q, rfl⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, Nat.cast_zero, zero_mul] at hn; linarith
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
    nlinarith

/-- **ps-aristotle-on-indivisible-lines-s23b** (970a). "Then all lines will be commensurable: for all will be
measured by the atoms, both those commensurable in length and those in square." The mathematical conditional: if
one length `a` measures every line, any two lines are commensurable in length and in square. -/
def c46 : Prop :=
  ∀ a : ℝ, 0 < a → (∀ b : ℝ, 0 < b → ∃ n : ℕ, b = n * a) →
    ∀ x y : ℝ, 0 < x → 0 < y → (∃ q : ℚ, x = q * y) ∧ ∃ q : ℚ, x ^ 2 = q * y ^ 2

theorem c46_true : c46 := by
  intro a ha H x y hx hy
  obtain ⟨n, hn⟩ := H x hx
  obtain ⟨k, hk⟩ := H y hy
  have hk0 : (k : ℝ) ≠ 0 := by intro h0; rw [h0, zero_mul] at hk; linarith
  refine ⟨⟨n / k, ?_⟩, ⟨n ^ 2 / k ^ 2, ?_⟩⟩ <;> push_cast <;> rw [hn, hk] <;> field_simp

/-- **ps-aristotle-on-indivisible-lines-s24b** (970a). "If the area applied to the greater line makes the
breadth, then the area equal to the squares on the indivisible line and on the one-foot line, applied to the
two-foot line, will make the breadth less than the partless line." As written (squares, `τῶν ἀπό`): the
breadth `(u ^ 2 + 1 ^ 2) / 2` is less than `u`, for the atom `u` (a length under one foot). -/
def c47 : Prop :=
  ∀ u : ℝ, 0 < u → u < 1 → (u ^ 2 + 1 ^ 2) / 2 < u

theorem c47_false : ¬ c47 := by
  intro h
  have := h (1 / 2) (by norm_num) (by norm_num)
  norm_num at this

/-- **ps-aristotle-on-indivisible-lines-s25a** (970a). "In every equilateral triangle the perpendicular falls on
the middle [of the base]." (The preceding "if a triangle is constructed from any three given lines" is a
hypothesis, not asserted.) An equilateral triangle with distinct vertices is non-degenerate. -/
def c48 : Prop :=
  ∀ A B C H : Pt, B ≠ C → dist A B = dist B C → dist B C = dist C A → H ∈ line[ℝ, B, C] →
    inner ℝ (A - H) (C - B) = 0 → H = midpoint ℝ B C

theorem c48_true : c48 := by
  intro A B C H hBC hAB hBC' hH hperp
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hH
  rw [inn] at hperp
  simp only [PiLp.sub_apply, lm] at hperp
  have h1 : dist A B ^ 2 = dist C A ^ 2 := by rw [hAB, hBC']
  rw [dsq, dsq] at h1
  have hV := pos_of_ne hBC
  have ht : (2 * t - 1) * ((B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2) = 0 := by
    linear_combination h1 - 2 * hperp
  have ht' : t = 1 / 2 := by
    rcases mul_eq_zero.1 ht with h | h
    · linarith
    · linarith
  ext i
  rw [lm, mid, ht']
  ring

/-- **ps-aristotle-on-indivisible-lines-s25b** (970a). "If in the square of partless lines a diagonal falls
through the middle and a perpendicular is drawn, the side of the square is equal in square to the
perpendicular and half the diagonal, so that it is not least." Square `ABCD` (`C - B = D - A`), diagonal
`AC`, perpendicular `BM` on it. -/
def c49 : Prop :=
  ∀ A B C D M : Pt, A ≠ B → inner ℝ (B - A) (D - A) = 0 → dist A B = dist A D → C - B = D - A →
    M ∈ line[ℝ, A, C] → inner ℝ (B - M) (C - A) = 0 →
    dist A B ^ 2 = dist B M ^ 2 + (dist A C / 2) ^ 2 ∧ dist B M < dist A B

theorem c49_true : c49 := by
  intro A B C D M hAB hp hd hC hM hperp
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hM
  have c0 : C 0 = B 0 + D 0 - A 0 := by have := coord_eq hC 0; simp at this; linarith
  have c1 : C 1 = B 1 + D 1 - A 1 := by have := coord_eq hC 1; simp at this; linarith
  rw [inn] at hp hperp
  simp only [PiLp.sub_apply, lm, c0, c1] at hp hperp
  have hd2 : dist A B ^ 2 = dist A D ^ 2 := by rw [hd]
  rw [dsq, dsq] at hd2
  have hS := pos_of_ne hAB
  have hs : (1 - 2 * s) * ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) = 0 := by
    linear_combination hperp + (2 * s - 1) * hp - s * hd2
  have hs' : s = 1 / 2 := by
    rcases mul_eq_zero.1 hs with h | h
    · linarith
    · linarith
  have key : dist B (AffineMap.lineMap A C s) ^ 2 < dist A B ^ 2 := by
    rw [dsq, dsq]
    simp only [lm, c0, c1, hs']
    nlinarith [hd2, hp, hS]
  refine ⟨?_, ?_⟩
  · rw [div_pow, dsq, dsq, dsq]
    simp only [lm, c0, c1, hs']
    linear_combination (1 / 2) * hd2
  · nlinarith [key, dist_nonneg (x := B) (y := AffineMap.lineMap A C s), dist_nonneg (x := A) (y := B)]

/-- **ps-aristotle-on-indivisible-lines-s26** (970a-b). "Nor will the square on the diagonal be double that on
the atom. For when the equal is taken away, the remainder will be less than the partless; for if equal, the
diagonal would have described a fourfold square." Square `ABCD` (as in `c49`), diagonal `AC`: if the diagonal were
a whole multiple of the side, its square would not be double the side's; the diagonal less the side is less than
the side; were it equal to the side, the square on the diagonal would be four times that on the side. -/
def c50 : Prop :=
  ∀ A B C D : Pt, A ≠ B → inner ℝ (B - A) (D - A) = 0 → dist A B = dist A D → C - B = D - A →
    (∀ k : ℕ, dist A C = k * dist A B → dist A C ^ 2 ≠ 2 * dist A B ^ 2) ∧
    dist A C - dist A B < dist A B ∧
    (dist A C - dist A B = dist A B → dist A C ^ 2 = 4 * dist A B ^ 2)

theorem c50_true : c50 := by
  intro A B C D hAB hp hd hC
  have c0 : C 0 = B 0 + D 0 - A 0 := by have := coord_eq hC 0; simp at this; linarith
  have c1 : C 1 = B 1 + D 1 - A 1 := by have := coord_eq hC 1; simp at this; linarith
  rw [inn] at hp
  simp only [PiLp.sub_apply] at hp
  have hd2 : dist A B ^ 2 = dist A D ^ 2 := by rw [hd]
  rw [dsq, dsq] at hd2
  have hAC : dist A C ^ 2 = 2 * dist A B ^ 2 := by
    rw [dsq, dsq, c0, c1]; linear_combination 2 * hp - hd2
  have hpos : 0 < dist A B := dist_pos.2 hAB
  refine ⟨fun k hk h2 => ?_, ?_, fun h => ?_⟩
  · rw [hk, mul_pow] at h2
    have h3 : ((k : ℝ) ^ 2 - 2) * dist A B ^ 2 = 0 := by linear_combination h2
    have h4 : (k : ℝ) ^ 2 = 2 := by
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · exact absurd h (pow_pos hpos 2).ne'
    have h5 : k ^ 2 = 2 := by exact_mod_cast h4
    have h6 : k ≤ 1 := by nlinarith
    interval_cases k <;> norm_num at h5
  · nlinarith [dist_nonneg (x := A) (y := C)]
  · have : dist A C = 2 * dist A B := by linarith
    rw [this]; ring

end OldestOpen.Listed.r2u01
