import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u50, half b: *Anuyogadvara-sutra*; Euclid (attr.), *De levi et ponderoso*; Archimedes, *Book of Lemmas* 1-5

Conventions.
* Anupurvi (sequences): an arrangement of `n` items in a row is a permutation `σ` of `Fin n` (item `σ j` in place `j`).
  The forward order (purvanupurvi) is the identity, the reverse order (pascanupurvi) is `Fin.revPerm`; the
  non-sequential arrangements (ananupurvi) are all the others. "The mutual multiplication of the series beginning
  with `a`, increasing by one, with `g` terms, less two" is `(∏ i ∈ range g, (a + i)) - 2`.
* Lengths in the Anuyogadvara: 1 yojana = 4 krosa, 1 krosa = 2000 dhanus, 1 dhanus = 96 angula. The circumference of
  a circle of diameter `d` is `π * d`. "And a little more" is read as "is exceeded by the circumference".
* Plane geometry is in `OldestOpen.Euclid.Pt`. A semicircle on `RU` has centre `midpoint ℝ R U`; a point on it is a
  point of that circle. A circle with centre `C`, radius `s` touches the straight line through `K` at right angles to
  `RU`, on the side of `R`, when the signed distance `⟪C - K, U - R⟫ / |RU|` is `-s` (on the side of `U`: `+s`).
  Circles touch internally when the distance of the centres is the difference of the radii, externally when it is
  the sum. Equal arcs of one circle are taken as arcs on equal chords.
* Areas are Lebesgue measure (`OldestOpen.Euclid.area`).
-/

namespace OldestOpen.Listed.r3u50

open EuclideanGeometry OldestOpen.Euclid Real AffineSubspace

namespace Hb

lemma dsq (X Y : Pt) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma inner_c (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  ring

lemma lm (p q : Pt) (t : ℝ) (i : Fin 2) : (AffineMap.lineMap p q t : Pt) i = (1 - t) * p i + t * q i := by
  rw [AffineMap.lineMap_apply_module]; simp

lemma mid (p q : Pt) (i : Fin 2) : (midpoint ℝ p q : Pt) i = (p i + q i) / 2 := by
  rw [midpoint_eq_smul_add]; simp; ring

lemma ne_coord {X Y : Pt} (h : X ≠ Y) : X 0 ≠ Y 0 ∨ X 1 ≠ Y 1 := by
  by_contra hc
  push Not at hc
  apply h
  ext i
  fin_cases i
  · simpa using hc.1
  · simpa using hc.2

lemma sq0 (a b : ℝ) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

lemma dsq_pos {X Y : Pt} (h : X ≠ Y) : 0 < (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [← dsq]; exact pow_pos (dist_pos.2 h) 2

lemma dist_of_sq {a b c d : Pt} (h : dist a b ^ 2 = dist c d ^ 2) : dist a b = dist c d :=
  (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h

lemma card_nonseq (n : ℕ) (hn : 2 ≤ n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ ≠ 1 ∧ σ ≠ Fin.revPerm)).card = n.factorial - 2 := by
  have hne : (1 : Equiv.Perm (Fin n)) ≠ Fin.revPerm := by
    intro h
    have := congrArg (fun σ : Equiv.Perm (Fin n) => ((σ ⟨0, by omega⟩ : Fin n) : ℕ)) h
    simp [Fin.revPerm_apply, Fin.rev] at this
    omega
  have : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ ≠ 1 ∧ σ ≠ Fin.revPerm) =
      Finset.univ \ {1, Fin.revPerm} := by
    ext σ; simp
  rw [this, Finset.card_univ_sdiff, Fintype.card_perm, Fintype.card_fin, Finset.card_pair hne]

/-- Algebra of Book of Lemmas 2, with the centre at the origin: `e = U - M`, `q = Q - M`, `k = K - M`. -/
lemma key45 (e0 e1 q0 q1 k0 k1 s l m : ℝ) (hE : e0 ^ 2 + e1 ^ 2 ≠ 0) (hqe : ¬ (q0 = e0 ∧ q1 = e1))
    (hqe' : ¬ (q0 = -e0 ∧ q1 = -e1)) (hq : q0 ^ 2 + q1 ^ 2 = e0 ^ 2 + e1 ^ 2)
    (hk1 : (k0 + e0) * e0 + (k1 + e1) * e1 = 0) (hk2 : (k0 - q0) * q0 + (k1 - q1) * q1 = 0)
    (hS : (2 * s - 1) * (e0 ^ 2 + e1 ^ 2) = e0 * q0 + e1 * q1)
    (hX0 : e0 + l * (k0 - e0) = q0 + m * ((2 * s - 1) * e0 - q0))
    (hX1 : e1 + l * (k1 - e1) = q1 + m * ((2 * s - 1) * e1 - q1)) : m = 1 / 2 := by
  have sq0 : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := fun a b h =>
    ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
  have hF : e0 ^ 2 + e1 ^ 2 - (e0 * q0 + e1 * q1) ≠ 0 := by
    intro h
    obtain ⟨h0, h1⟩ := sq0 (q0 - e0) (q1 - e1) (by linear_combination hq + 2 * h)
    exact hqe ⟨by linarith, by linarith⟩
  have hD : e0 * q1 - e1 * q0 ≠ 0 := by
    intro hD
    have h1 : (e0 * q0 + e1 * q1 - (e0 ^ 2 + e1 ^ 2)) * (e0 * q0 + e1 * q1 + (e0 ^ 2 + e1 ^ 2)) = 0 := by
      linear_combination (e0 ^ 2 + e1 ^ 2) * hq - (e0 * q1 - e1 * q0) * hD
    rcases mul_eq_zero.1 h1 with h | h
    · exact hF (by linarith)
    · obtain ⟨h0, h1⟩ := sq0 (q0 + e0) (q1 + e1) (by linear_combination hq + 2 * h)
      exact hqe' ⟨by linarith, by linarith⟩
  have hK0 : (e0 ^ 2 + e1 ^ 2 - (e0 * q0 + e1 * q1)) * k0 = (e0 ^ 2 + e1 ^ 2) * (q0 - e0) := by
    apply mul_left_cancel₀ hD
    linear_combination (e1 * (-e0 ^ 2 - e0 * k0 + e0 * q0 - e1 ^ 2 - e1 * k1 + e1 * q1)) * hq +
      (-e0 ^ 2 * e1 + e0 ^ 2 * q1 - e0 * q0 * q1 - e1 ^ 3 + e1 ^ 2 * q1 + e1 * q0 ^ 2) * hk1 +
      (e1 * (-e0 ^ 2 + e0 * q0 - e1 ^ 2 + e1 * q1)) * hk2
  have hK1 : (e0 ^ 2 + e1 ^ 2 - (e0 * q0 + e1 * q1)) * k1 = (e0 ^ 2 + e1 ^ 2) * (q1 - e1) := by
    apply mul_left_cancel₀ hD
    linear_combination (-e0 * (e0 * q0 + e1 * q1)) * hq +
      (q0 * (-e0 ^ 2 + e0 * q0 - e1 ^ 2 + e1 * q1)) * hk1 +
      (-e0 * (-e0 ^ 2 + e0 * q0 - e1 ^ 2 + e1 * q1)) * hk2
  have hfin : (2 * m - 1) * ((e0 ^ 2 + e1 ^ 2 - (e0 * q0 + e1 * q1)) ^ 2 * (e0 ^ 2 + e1 ^ 2) *
      (e0 * q1 - e1 * q0)) = 0 := by
    linear_combination (e0^2+e1^2)*(q1*(((e0^2+e1^2)-(e0*q0+e1*q1))*(e0^2+e1^2)*hX0 - l*(e0^2+e1^2)*hK0 + m*((e0^2+e1^2)-(e0*q0+e1*q1))*e0*hS) - q0*(((e0^2+e1^2)-(e0*q0+e1*q1))*(e0^2+e1^2)*hX1 - l*(e0^2+e1^2)*hK1 + m*((e0^2+e1^2)-(e0*q0+e1*q1))*e1*hS)) + ((e0^2+e1^2)+((e0^2+e1^2)-(e0*q0+e1*q1)))*(e0*(((e0^2+e1^2)-(e0*q0+e1*q1))*(e0^2+e1^2)*hX1 - l*(e0^2+e1^2)*hK1 + m*((e0^2+e1^2)-(e0*q0+e1*q1))*e1*hS) - e1*(((e0^2+e1^2)-(e0*q0+e1*q1))*(e0^2+e1^2)*hX0 - l*(e0^2+e1^2)*hK0 + m*((e0^2+e1^2)-(e0*q0+e1*q1))*e0*hS))
  have hne : (e0 ^ 2 + e1 ^ 2 - (e0 * q0 + e1 * q1)) ^ 2 * (e0 ^ 2 + e1 ^ 2) * (e0 * q1 - e1 * q0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hF) hE) hD
  have := (mul_eq_zero.1 hfin).resolve_right hne
  linarith

/-- Algebra of Book of Lemmas 3, with the centre at the origin. -/
lemma key47 (r0 r1 u0 u1 k0 k1 x0 x1 q : ℝ) (hK : k0 ^ 2 + k1 ^ 2 ≠ 0)
    (hW : (u0 - r0) ^ 2 + (u1 - r1) ^ 2 ≠ 0)
    (h1 : r0 ^ 2 + r1 ^ 2 = k0 ^ 2 + k1 ^ 2) (h2 : u0 ^ 2 + u1 ^ 2 = k0 ^ 2 + k1 ^ 2)
    (h3 : x0 ^ 2 + x1 ^ 2 = k0 ^ 2 + k1 ^ 2) (h4 : (x0 + u0) * k1 - (x1 + u1) * k0 = 0)
    (h5 : (x0 - u0) * k0 + (x1 - u1) * k1 = 0)
    (h6 : (k0 - r0 - q * (u0 - r0)) * (u0 - r0) + (k1 - r1 - q * (u1 - r1)) * (u1 - r1) = 0) :
    (r0 - x0) ^ 2 + (r1 - x1) ^ 2 = (2 * q - 1) ^ 2 * ((u0 - r0) ^ 2 + (u1 - r1) ^ 2) := by
  have hx0 : (k0 ^ 2 + k1 ^ 2) * x0 = 2 * (u0 * k0 + u1 * k1) * k0 - (k0 ^ 2 + k1 ^ 2) * u0 := by
    linear_combination k0 * h5 + k1 * h4
  have hx1 : (k0 ^ 2 + k1 ^ 2) * x1 = 2 * (u0 * k0 + u1 * k1) * k1 - (k0 ^ 2 + k1 ^ 2) * u1 := by
    linear_combination k1 * h5 - k0 * h4
  have e1 : (k0 ^ 2 + k1 ^ 2) * ((r0 - x0) ^ 2 + (r1 - x1) ^ 2) = 2 * (k0 ^ 2 + k1 ^ 2) ^ 2 -
      4 * (u0 * k0 + u1 * k1) * (r0 * k0 + r1 * k1) + 2 * (k0 ^ 2 + k1 ^ 2) * (r0 * u0 + r1 * u1) := by
    linear_combination (k0 ^ 2 + k1 ^ 2) * h1 + (k0 ^ 2 + k1 ^ 2) * h3 - 2 * r0 * hx0 - 2 * r1 * hx1
  have e2 : ((u0 - r0) ^ 2 + (u1 - r1) ^ 2) * (2 * q - 1) = 2 * ((k0 - r0) * (u0 - r0) + (k1 - r1) * (u1 - r1))
      - ((u0 - r0) ^ 2 + (u1 - r1) ^ 2) := by
    linear_combination -2 * h6
  have e3 : ((u0 - r0) ^ 2 + (u1 - r1) ^ 2) * (2 * (k0 ^ 2 + k1 ^ 2) ^ 2 -
      4 * (u0 * k0 + u1 * k1) * (r0 * k0 + r1 * k1) + 2 * (k0 ^ 2 + k1 ^ 2) * (r0 * u0 + r1 * u1)) =
      (k0 ^ 2 + k1 ^ 2) * (2 * ((k0 - r0) * (u0 - r0) + (k1 - r1) * (u1 - r1)) -
      ((u0 - r0) ^ 2 + (u1 - r1) ^ 2)) ^ 2 := by
    linear_combination (-2*k0^2*r0^2 + 2*k0^2*r1^2 + 2*k0^2*u0^2 - 2*k0^2*u1^2 - 4*k0*k1*r0*u1 - 4*k0*k1*r1*u0 + 8*k0*k1*u0*u1 + 4*k0*r0*u0^2 + 4*k0*r0*u1^2 - 4*k0*u0^3 - 4*k0*u0*u1^2 - 2*k1^2*r0^2 + 4*k1^2*r0*u0 + 2*k1^2*r1^2 - 4*k1^2*r1*u1 - 2*k1^2*u0^2 + 2*k1^2*u1^2 + 4*k1*r1*u0^2 + 4*k1*r1*u1^2 - 4*k1*u0^2*u1 - 4*k1*u1^3 + r0^2*u0^2 + r0^2*u1^2 - 2*r0*u0^3 - 2*r0*u0*u1^2 - 3*r1^2*u0^2 - 3*r1^2*u1^2 + 2*r1*u0^2*u1 + 2*r1*u1^3 + u0^4 + 2*u0^2*u1^2 + u1^4) * h1 + (4*k0^2*r0^2 - 4*k0^2*r0*u0 - 4*k0^2*r1^2 + 4*k0^2*r1*u1 + 8*k0*k1*r0*r1 - 4*k0*k1*r0*u1 - 4*k0*k1*r1*u0 - 4*k0*r0^3 + 4*k0*r0^2*u0 - 4*k0*r0*r1^2 + 4*k0*r1^2*u0 - 4*k1*r0^2*r1 + 4*k1*r0^2*u1 - 4*k1*r1^3 + 4*k1*r1^2*u1 - r0^4 + 2*r0^3*u0 + 2*r0^2*r1^2 - 2*r0^2*r1*u1 - r0^2*u0^2 - r0^2*u1^2 + 2*r0*r1^2*u0 + 3*r1^4 - 2*r1^3*u1 - r1^2*u0^2 - r1^2*u1^2) * h2
  apply mul_left_cancel₀ (mul_ne_zero hK hW)
  linear_combination ((u0 - r0) ^ 2 + (u1 - r1) ^ 2) * e1 + e3 - (k0 ^ 2 + k1 ^ 2) *
    (((u0 - r0) ^ 2 + (u1 - r1) ^ 2) * (2 * q - 1) + 2 * ((k0 - r0) * (u0 - r0) + (k1 - r1) * (u1 - r1))
      - ((u0 - r0) ^ 2 + (u1 - r1) ^ 2)) * e2

end Hb

open Hb

/-! ## Anuyogadvara-sutra -/

/-- `anuyogadvara-sutra-anup-hells` (sutra 103, the lower world): "What is the non-sequential order? The mutual
multiplication of the series beginning with one, increasing by one, reaching seven terms, less two: that is the
non-sequential order" (of the seven hells, Ratnaprabha to Tamastamaprabha). -/
def c26 : Prop :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin 7) => σ ≠ 1 ∧ σ ≠ Fin.revPerm)).card =
    (∏ i ∈ Finset.range 7, (1 + i)) - 2

theorem c26_true : c26 := by
  unfold c26; rw [card_nonseq 7 (by norm_num)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; decide

/-- `anuyogadvara-sutra-anup-urdhva` (sutra 103, the upper world): "What is the non-sequential order? The mutual
multiplication of the series beginning with two (dugaiae), increasing by one, reaching fifteen terms, less two: that
is the non-sequential order" (of the fifteen regions, Saudharma to Isatpragbhara). -/
def c27 : Prop :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin 15) => σ ≠ 1 ∧ σ ≠ Fin.revPerm)).card =
    (∏ i ∈ Finset.range 15, (2 + i)) - 2

theorem c27_false : ¬ c27 := by
  unfold c27; rw [card_nonseq 15 (by norm_num)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; decide

/-- `anuyogadvara-sutra-anup-samsthana` (sutra 117): "What is the non-sequential order? The mutual multiplication of
the series beginning with one, increasing by one, reaching six terms, less two" (of the six body shapes). -/
def c28 : Prop :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) => σ ≠ 1 ∧ σ ≠ Fin.revPerm)).card =
    (∏ i ∈ Finset.range 6, (1 + i)) - 2

theorem c28_true : c28 := by
  unfold c28; rw [card_nonseq 6 (by norm_num)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; decide

/-- `anuyogadvara-sutra-anup-bhava` (sutra 119): "What is the non-sequential order? The mutual multiplication of the
series beginning with one, increasing by one, reaching six terms, less two" (of the six states, audayika to
sannipatika). -/
def c29 : Prop :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) => σ ≠ 1 ∧ σ ≠ Fin.revPerm)).card =
    (∏ i ∈ Finset.range 6, (1 + i)) - 2

theorem c29_true : c29 := by
  unfold c29; rw [card_nonseq 6 (by norm_num)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; decide

/-- `anuyogadvara-sutra-circ-3` (sutra 139): "a pit one yojana in length and breadth, ... thrice that in
circumference, with a little more": the circumference of a circle one yojana across exceeds three yojanas, by
less than one yojana. -/
def c32 : Prop := (3 : ℝ) < π * 1 ∧ π * 1 < 3 + 1

theorem c32_true : c32 := by
  unfold c32; constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_d2]

/-- `anuyogadvara-sutra-vaimanika-suci` (sutra 142): "the breadth-line of those rows is the second square root of the
angula multiplied by its third square root, or rows as many as the cube of the third square root of the angula":
for a positive quantity `a`, `√√a · √√√a = (√√√a)³`. -/
def c33 : Prop := ∀ a : ℝ, 0 < a → √(√a) * √(√(√a)) = (√(√(√a))) ^ 3

theorem c33_true : c33 := by
  intro a _
  set b := √(√(√a)) with hb
  have h : √(√a) = b ^ 2 := by rw [hb, Real.sq_sqrt (Real.sqrt_nonneg _)]
  rw [h]; ring

/-- `anuyogadvara-sutra-jambu-circ` (sutra 146): "a pit one hundred thousand yojanas in length and breadth, three
hundred thousand sixteen thousand two hundred and twenty-seven yojanas, three krosas, one hundred and twenty-eight
dhanus, thirteen and a half angulas and a little more in circumference" ("a little more": by less than half an
angula, the smallest unit named). -/
def c34 : Prop :=
  (316227 + 3 / 4 + 128 / (4 * 2000) + (27 / 2) / (4 * 2000 * 96) : ℝ) < π * 100000 ∧
    π * 100000 < (316227 + 3 / 4 + 128 / (4 * 2000) + (27 / 2) / (4 * 2000 * 96) : ℝ) + 1 / (4 * 2000 * 96) / 2

theorem c34_false : ¬ c34 := by
  unfold c34; rintro ⟨h, -⟩
  linarith [Real.pi_lt_d2]

/-! ## Archimedes, *Book of Lemmas* (Thabit's translation) -/

/-- `archimedes-book-of-lemmas-p01`: Two circles (radii r > r') touching internally at T, with parallel distinct diameters whose corresponding ends B (great) and K (small) point the same way: K lies between B and T on one straight line. -/
def c44 : Prop :=
  ∀ (O O' T K B : Pt) (r r' : ℝ), 0 < r' → r' < r → dist O O' = r - r' → dist T O = r → dist T O' = r' →
    dist K O' = r' → dist B O = r → (∃ c : ℝ, 0 < c ∧ B -ᵥ O = c • (K -ᵥ O')) →
    line[ℝ, O, B] ≠ line[ℝ, O', K] → Wbtw ℝ B K T

theorem c44_true : c44 := by
  intro O O' T K B r r' hr' hrr hOO hTO hTO' hKO' hBO hc _
  obtain ⟨c, hc0, hBc⟩ := hc
  have hW : Wbtw ℝ O O' T := by
    rw [← dist_add_dist_eq_iff, dist_comm O' T, dist_comm O T]; linarith
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hW
  have hBi : ∀ i : Fin 2, B i - O i = c * (K i - ((1 - t) * O i + t * T i)) := by
    intro i; have := congrArg (fun v : Pt => v i) hBc
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, lm] at this; exact this
  have hB0 := hBi 0
  have hB1 := hBi 1
  have hd1 : (r - r') ^ 2 = t ^ 2 * r ^ 2 := by
    rw [← hOO, ← hTO]; simp only [dsq, lm]; ring
  have htr : r - r' = t * r :=
    (pow_left_inj₀ (by linarith) (mul_nonneg ht0 (by linarith)) two_ne_zero).1 (by rw [hd1]; ring)
  have hd2 : r ^ 2 = c ^ 2 * r' ^ 2 := by
    rw [← hBO, ← hKO']; simp only [dsq, lm]
    linear_combination (B 0 - O 0 + c * (K 0 - ((1 - t) * O 0 + t * T 0))) * hB0 +
      (B 1 - O 1 + c * (K 1 - ((1 - t) * O 1 + t * T 1))) * hB1
  have hcr : r = c * r' :=
    (pow_left_inj₀ (by linarith) (mul_nonneg hc0.le hr'.le) two_ne_zero).1 (by rw [hd2]; ring)
  have hct : c * (1 - t) = 1 := by
    have : c * (1 - t) * r = 1 * r := by linear_combination c * htr - hcr
    exact mul_right_cancel₀ (by linarith) this
  have hc1 : 1 < c := by nlinarith
  refine Wbtw.symm ⟨1 / c, ⟨by positivity, by rw [div_le_one hc0]; linarith⟩, ?_⟩
  have hc0' : c ≠ 0 := hc0.ne'
  ext i
  rw [lm]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; field_simp; linear_combination hB0 + (T 0 - O 0) * hct
  · simp only [Fin.mk_one, Fin.isValue]; field_simp; linear_combination hB1 + (T 1 - O 1) * hct

/-- `archimedes-book-of-lemmas-p02`: For R ≠ U, Q on the circle on diameter RU (Q ≠ R, U), K on the tangents at R and at Q, A on line RU with QA ⊥ RU, and X on both line UK and line QA: QX = XA. -/
def c45 : Prop :=
  ∀ (R U Q K A X : Pt), R ≠ U → dist Q (midpoint ℝ R U) = dist R (midpoint ℝ R U) → Q ≠ R → Q ≠ U →
    inner ℝ (K -ᵥ R) (R -ᵥ midpoint ℝ R U) = 0 → inner ℝ (K -ᵥ Q) (Q -ᵥ midpoint ℝ R U) = 0 →
    A ∈ line[ℝ, R, U] → inner ℝ (Q -ᵥ A) (U -ᵥ R) = 0 → X ∈ line[ℝ, U, K] → X ∈ line[ℝ, Q, A] →
    dist Q X = dist X A

theorem c45_true : c45 := by
  intro R U Q K A X hRU hQ hQR hQU hKR hKQ hA hQA hX1 hX2
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hA
  obtain ⟨l, hl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hX1
  obtain ⟨m, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hX2
  have hl0 := congrArg (fun v : Pt => v 0) hl
  have hl1 := congrArg (fun v : Pt => v 1) hl
  simp only [lm] at hl0 hl1
  have hQ' := congrArg (· ^ 2) hQ
  simp only [dsq, mid] at hQ'
  rw [inner_c] at hKR hKQ hQA
  simp only [vsub_eq_sub, PiLp.sub_apply, mid, lm] at hKR hKQ hQA
  have hm : m = 1 / 2 := by
    refine key45 ((U 0 - R 0) / 2) ((U 1 - R 1) / 2) (Q 0 - (R 0 + U 0) / 2) (Q 1 - (R 1 + U 1) / 2)
      (K 0 - (R 0 + U 0) / 2) (K 1 - (R 1 + U 1) / 2) s l m ?_ ?_ ?_ (by linear_combination hQ')
      (by linear_combination -hKR) (by linear_combination hKQ) (by linear_combination -hQA / 2)
      (by linear_combination hl0) (by linear_combination hl1)
    · have := dsq_pos hRU; intro h; apply this.ne'; linear_combination 4 * h
    · rintro ⟨h0, h1⟩
      rcases ne_coord hQU with h | h <;> apply h <;> linarith
    · rintro ⟨h0, h1⟩
      rcases ne_coord hQR with h | h <;> apply h <;> linarith
  subst hm
  apply dist_of_sq
  simp only [dsq, lm]
  ring

/-- `archimedes-book-of-lemmas-p02-lem`: For a triangle RQH with right angle at Q and K on segment RH with QK ⊥ RH and QK = KR: KR = KH. -/
def c46 : Prop :=
  ∀ (R Q H K : Pt), R ≠ Q → H ≠ Q → ∠ R Q H = π / 2 → Wbtw ℝ R K H → inner ℝ (Q -ᵥ K) (H -ᵥ R) = 0 →
    dist Q K = dist K R → dist K R = dist K H

theorem c46_true : c46 := by
  intro R Q H K hRQ _ hang hK _ hQK
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner_c] at hang
  simp only [vsub_eq_sub, PiLp.sub_apply] at hang
  obtain ⟨t, -, rfl⟩ := hK
  have hQK' := congrArg (· ^ 2) hQK
  simp only [dsq, lm] at hQK'
  have h1 : (1 - 2 * t) * ((R 0 - Q 0) ^ 2 + (R 1 - Q 1) ^ 2) = 0 := by
    linear_combination -2 * t * hang + hQK'
  have ht := (mul_eq_zero.1 h1).resolve_right (dsq_pos hRQ).ne'
  apply dist_of_sq
  simp only [dsq, lm]
  linear_combination (-((H 0 - R 0) ^ 2 + (H 1 - R 1) ^ 2)) * ht

/-- `archimedes-book-of-lemmas-p03`: R, U, K, X on one circle with R != U, K distinct from R and U, Q the foot of the perpendicular from K on line RU, A on RU with QA = UQ and A != U, KX = KU with X != U: then RX = RA. -/
def c47 : Prop :=
  ∀ (O R U K X Q A : Pt), R ≠ U → dist R O = dist U O → dist K O = dist U O → dist X O = dist U O →
    dist K X = dist K U → X ≠ U → Q ∈ line[ℝ, R, U] → inner ℝ (K -ᵥ Q) (U -ᵥ R) = 0 →
    A ∈ line[ℝ, R, U] → dist Q A = dist U Q → A ≠ U → K ≠ R → K ≠ U → dist R X = dist R A

theorem c47_true : c47 := by
  intro O R U K X Q A hRU hR hK hX hKX hXU hQ hKQ hA hQA hAU _ _
  obtain ⟨q, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hQ
  obtain ⟨a, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hA
  have hR' := congrArg (· ^ 2) hR
  have hK' := congrArg (· ^ 2) hK
  have hX' := congrArg (· ^ 2) hX
  have hKX' := congrArg (· ^ 2) hKX
  have hQA' := congrArg (· ^ 2) hQA
  simp only [dsq, lm] at hR' hK' hX' hKX' hQA'
  rw [inner_c] at hKQ
  simp only [vsub_eq_sub, PiLp.sub_apply, lm] at hKQ
  have hW := dsq_pos hRU
  have ha : a = 2 * q - 1 := by
    have h : (a - 1) * (a - (2 * q - 1)) * ((R 0 - U 0) ^ 2 + (R 1 - U 1) ^ 2) = 0 := by
      linear_combination hQA'
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (by rw [show a = 1 by linarith]; simp : AffineMap.lineMap R U a = U) hAU
      · linarith
    · exact absurd h hW.ne'
  subst ha
  have h5 : (X 0 - O 0 - (U 0 - O 0)) * (K 0 - O 0) + (X 1 - O 1 - (U 1 - O 1)) * (K 1 - O 1) = 0 := by
    linear_combination (hX' - hKX') / 2
  have hP : (X 0 - U 0) * (X 0 - O 0 + (U 0 - O 0)) + (X 1 - U 1) * (X 1 - O 1 + (U 1 - O 1)) = 0 := by
    linear_combination hX'
  have h4 : (X 0 - O 0 + (U 0 - O 0)) * (K 1 - O 1) - (X 1 - O 1 + (U 1 - O 1)) * (K 0 - O 0) = 0 := by
    rcases ne_coord hXU with h | h
    · apply mul_left_cancel₀ (sub_ne_zero.2 h)
      linear_combination (K 1 - O 1) * hP - (X 1 - O 1 + (U 1 - O 1)) * h5
    · apply mul_left_cancel₀ (sub_ne_zero.2 h)
      linear_combination -(K 0 - O 0) * hP + (X 0 - O 0 + (U 0 - O 0)) * h5
  have hK0 : (K 0 - O 0) ^ 2 + (K 1 - O 1) ^ 2 ≠ 0 := by
    intro h0
    have a1 : (R 0 - O 0) ^ 2 + (R 1 - O 1) ^ 2 = 0 := by linear_combination hR' - hK' + h0
    have a2 : (U 0 - O 0) ^ 2 + (U 1 - O 1) ^ 2 = 0 := by linear_combination -hK' + h0
    obtain ⟨b0, b1⟩ := sq0 _ _ a1
    obtain ⟨b2, b3⟩ := sq0 _ _ a2
    apply hW.ne'
    rw [show R 0 - U 0 = 0 by linarith, show R 1 - U 1 = 0 by linarith]; ring
  have key := key47 (R 0 - O 0) (R 1 - O 1) (U 0 - O 0) (U 1 - O 1) (K 0 - O 0) (K 1 - O 1) (X 0 - O 0)
    (X 1 - O 1) q hK0 (by intro h; apply hW.ne'; linear_combination h) (by linear_combination hR' - hK')
    (by linear_combination -hK') (by linear_combination hX' - hK') h4 h5 (by linear_combination hKQ)
  apply dist_of_sq
  simp only [dsq, lm]
  linear_combination key

/-- `archimedes-book-of-lemmas-p04`: For K strictly between R and U, Q on the circle on diameter RU with KQ ⊥ RU: the area of the region inside the semicircle on RU (on Q's side) and outside the semicircles on RK and KU equals the area of the disc on diameter KQ. -/
def c48 : Prop :=
  ∀ (R U K Q : Pt), Sbtw ℝ R K U → inner ℝ (Q -ᵥ K) (U -ᵥ R) = 0 →
    dist Q (midpoint ℝ R U) = dist R (midpoint ℝ R U) →
    area {P : Pt | dist P (midpoint ℝ R U) ≤ dist R U / 2 ∧ (line[ℝ, R, U]).WSameSide P Q ∧
        dist R K / 2 ≤ dist P (midpoint ℝ R K) ∧ dist K U / 2 ≤ dist P (midpoint ℝ K U)} =
      area (Metric.closedBall (midpoint ℝ K Q) (dist K Q / 2))

/-- `archimedes-book-of-lemmas-p04-mean`: For K strictly between R and U, Q on the circle on diameter RU with KQ ⊥ RU: RK/KQ = KQ/KU and RK·KU = KQ². -/
def c49 : Prop :=
  ∀ (R U Q K : Pt), dist Q (midpoint ℝ R U) = dist R (midpoint ℝ R U) → Sbtw ℝ R K U →
    inner ℝ (Q -ᵥ K) (U -ᵥ R) = 0 →
    dist R K / dist K Q = dist K Q / dist K U ∧ dist R K * dist K U = dist K Q ^ 2

theorem c49_true : c49 := by
  intro R U Q K hQ hK hp
  obtain ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hKR, hKU⟩ := hK
  have t0 : t ≠ 0 := by rintro rfl; simp at hKR
  have t1 : t ≠ 1 := by rintro rfl; simp at hKU
  have hRU : R ≠ U := by rintro rfl; simp at hKR
  have hW := dsq_pos hRU
  have hQ' := congrArg (· ^ 2) hQ
  simp only [dsq, mid] at hQ'
  rw [inner_c] at hp
  simp only [vsub_eq_sub, PiLp.sub_apply, lm] at hp
  have hKQ : dist (AffineMap.lineMap R U t) Q ^ 2 = t * (1 - t) * ((R 0 - U 0) ^ 2 + (R 1 - U 1) ^ 2) := by
    simp only [dsq, lm]; linear_combination hQ' + (1 - 2 * t) * hp
  have hRK : dist R (AffineMap.lineMap R U t) ^ 2 = t ^ 2 * ((R 0 - U 0) ^ 2 + (R 1 - U 1) ^ 2) := by
    simp only [dsq, lm]; ring
  have hKU' : dist (AffineMap.lineMap R U t) U ^ 2 = (1 - t) ^ 2 * ((R 0 - U 0) ^ 2 + (R 1 - U 1) ^ 2) := by
    simp only [dsq, lm]; ring
  have tp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm t0)
  have tq : 0 < 1 - t := by have := lt_of_le_of_ne ht1 t1; linarith
  have hprod : dist R (AffineMap.lineMap R U t) * dist (AffineMap.lineMap R U t) U =
      dist (AffineMap.lineMap R U t) Q ^ 2 := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, hRK, hKU', hKQ]; ring
  have hQne : dist (AffineMap.lineMap R U t) Q ≠ 0 := by
    intro h; have := hKQ; rw [h] at this; nlinarith [mul_pos (mul_pos tp tq) hW]
  have hUne : dist (AffineMap.lineMap R U t) U ≠ 0 := dist_ne_zero.2 hKU
  refine ⟨?_, hprod⟩
  rw [div_eq_div_iff hQne hUne, hprod]; ring

/-- `archimedes-book-of-lemmas-p05`: In an arbelos on R, K, U with KQ perpendicular, the two circles each touching KQ (on either side), the great semicircle within, and the small semicircle on its side, on the side of Q, have equal radii. -/
def c50 : Prop :=
  ∀ (R U K Q C₁ C₂ : Pt) (s₁ s₂ : ℝ), Sbtw ℝ R K U → inner ℝ (Q -ᵥ K) (U -ᵥ R) = 0 → Q ≠ K →
    dist Q (midpoint ℝ R U) = dist R (midpoint ℝ R U) → 0 < s₁ → 0 < s₂ →
    inner ℝ (C₁ -ᵥ K) (U -ᵥ R) = -(s₁ * dist R U) → inner ℝ (C₂ -ᵥ K) (U -ᵥ R) = s₂ * dist R U →
    0 < inner ℝ (C₁ -ᵥ K) (Q -ᵥ K) → 0 < inner ℝ (C₂ -ᵥ K) (Q -ᵥ K) →
    dist C₁ (midpoint ℝ R U) = dist R U / 2 - s₁ → dist C₂ (midpoint ℝ R U) = dist R U / 2 - s₂ →
    dist C₁ (midpoint ℝ R K) = dist R K / 2 + s₁ → dist C₂ (midpoint ℝ K U) = dist K U / 2 + s₂ → s₁ = s₂

theorem c50_true : c50 := by
  intro R U K Q C₁ C₂ s₁ s₂ hK _ _ _ _ _ hl1 hl2 _ _ hO1 hO2 hP1 hP2
  obtain ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hKR, -⟩ := hK
  have hRU : R ≠ U := by rintro rfl; simp at hKR
  have hdpos : 0 < dist R U := dist_pos.2 hRU
  have hd : dist R U ^ 2 = (U 0 - R 0) ^ 2 + (U 1 - R 1) ^ 2 := by rw [dsq]; ring
  have hRK : dist R (AffineMap.lineMap R U t) = t * dist R U := by
    refine (pow_left_inj₀ dist_nonneg (mul_nonneg ht0 dist_nonneg) two_ne_zero).1 ?_
    rw [mul_pow, hd]; simp only [dsq, lm]; ring
  have hKU : dist (AffineMap.lineMap R U t) U = (1 - t) * dist R U := by
    refine (pow_left_inj₀ dist_nonneg (mul_nonneg (by linarith) dist_nonneg) two_ne_zero).1 ?_
    rw [mul_pow, hd]; simp only [dsq, lm]; ring
  rw [hRK] at hP1
  rw [hKU] at hP2
  have hO1' := congrArg (· ^ 2) hO1
  have hO2' := congrArg (· ^ 2) hO2
  have hP1' := congrArg (· ^ 2) hP1
  have hP2' := congrArg (· ^ 2) hP2
  simp only [dsq, mid, lm] at hO1' hO2' hP1' hP2'
  rw [inner_c] at hl1 hl2
  simp only [vsub_eq_sub, PiLp.sub_apply, lm] at hl1 hl2
  set d := dist R U with hd'
  have e1 : d * (s₁ - t * (1 - t) * d / 2) = 0 := by
    linear_combination ((t - 1) * (3 * t - 1) / 8) * hd - ((t - 1) / 2) * hl1 + hO1' / 2 - hP1' / 2
  have e2 : d * (s₂ - t * (1 - t) * d / 2) = 0 := by
    linear_combination (t * (3 * t - 2) / 8) * hd - (t / 2) * hl2 + hO2' / 2 - hP2' / 2
  have a1 := (mul_eq_zero.1 e1).resolve_left hdpos.ne'
  have a2 := (mul_eq_zero.1 e2).resolve_left hdpos.ne'
  linarith

end OldestOpen.Listed.r3u50
