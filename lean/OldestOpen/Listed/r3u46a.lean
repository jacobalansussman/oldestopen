import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Listed claims, unit r3u46, half a (Euclid, *Sectio canonis* 15–20; Hero, *Definitiones*)

Conventions (definitions relied on, stated once here):
* Music (c01–c06). A musical interval is the ratio of two pitches (frequencies, or string lengths), a positive
  real `> 1`; adding intervals multiplies ratios. The fourth is `4/3`, the fifth `3/2`, the octave `2`, the tone
  `9/8` (Sectio canonis props. 12–13). A "half-tone" is the interval whose double is the tone (ratio `h` with
  `h ^ 2 = 9/8`), as in Euclid's proof of prop. 15 (five tones halved). "Dividing an interval into equal parts"
  (props. 16, 18) is in Euclid's sense, by numbers: mean proportionals between whole numbers, i.e. a rational ratio
  `r` with `r ^ n` equal to the interval (props. 3, 16, 18 work with numbers). In c03/c04 notes are frequencies
  (higher note = larger number); in c05/c06 notes are string lengths measured from the bridge `B` (the canon's
  length `AB = L`), so a lower note is a longer length.
* The plane is `OldestOpen.Euclid.Pt`, plane area is `OldestOpen.Euclid.area` (Lebesgue measure); space is
  `Ha.E3 := EuclideanSpace ℝ (Fin 3)`, surface measure is the Hausdorff measure `μH[2]`, volume is Lebesgue measure.
* Triangles (c13, c14, c21): three affinely independent points. Following Euclid I def. 20, "isosceles" means
  exactly two equal sides (`Ha.isoT`), "scalene" three unequal sides (`Ha.scalT`); right-, acute-, obtuse-angled
  (`Ha.rightT`, `Ha.acuteT`, `Ha.obtuseT`) refer to the triangle's three angles.
* A parallelogram (c15) `abcd`: `a, b, d` affinely independent and `c = b + (d - a)`; its region is the convex hull.
* The length of a curve `γ : [0,1] → Pt` is its variation `eVariationOn γ (Icc 0 1)`.
* Cones (c21–c24), after Hero defs. 85–94: the right cone made by revolving a right triangle about a leg (the
  "fixed side", the axis, of length `h`), the other leg (the "revolved side", the base radius `r`). It is
  right-, acute-, obtuse-angled as `h = r`, `h > r`, `h < r`. The solid cone with apex `V`, base centre `O`, base
  radius `r` is `Ha.solidCone V O r`; the (one-nappe, unbounded) conical surface with apex `V`, unit axis `a`,
  height-to-radius ratio `h : r` is `Ha.coneSurf V a h r`. A "section of an acute-angled cone" (c23, c24) is taken
  in the pre-Apollonian sense the names come from (Menaechmus): the section by a plane at right angles to a
  generator, not through the apex.
* Cylinders (c24): axis through `O` with unit direction `a`, radius `r`, height `H` (`Ha.solidCyl`, lateral
  surface `Ha.latCyl`).
-/

namespace OldestOpen.Listed.r3u46

open OldestOpen.Euclid EuclideanGeometry Real

namespace Ha

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Exactly two equal sides. -/
def isoT (A B C : Pt) : Prop :=
  (dist A B = dist B C ∧ dist B C ≠ dist C A) ∨ (dist B C = dist C A ∧ dist C A ≠ dist A B) ∨
    (dist C A = dist A B ∧ dist A B ≠ dist B C)

/-- Three unequal sides. -/
def scalT (A B C : Pt) : Prop := dist A B ≠ dist B C ∧ dist B C ≠ dist C A ∧ dist C A ≠ dist A B

/-- A right angle at some vertex. -/
def rightT (A B C : Pt) : Prop := ∠ B A C = π / 2 ∨ ∠ A B C = π / 2 ∨ ∠ A C B = π / 2

/-- All three angles acute. -/
def acuteT (A B C : Pt) : Prop := ∠ B A C < π / 2 ∧ ∠ A B C < π / 2 ∧ ∠ A C B < π / 2

/-- An obtuse angle at some vertex. -/
def obtuseT (A B C : Pt) : Prop := π / 2 < ∠ B A C ∨ π / 2 < ∠ A B C ∨ π / 2 < ∠ A C B

/-- The helix: a point moving uniformly along a side of a rectangle that revolves uniformly about another side. -/
noncomputable def helix (O u v w : E3) (r c t : ℝ) : E3 :=
  O + (r * Real.cos t) • u + (r * Real.sin t) • v + (c * t) • w

/-- The solid right cone with apex `V`, base centre `O` and base radius `r`. -/
def solidCone (V O : E3) (r : ℝ) : Set E3 :=
  {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y : E3, inner ℝ (y - O) (V - O) = 0 ∧ dist y O ≤ r ∧ x = V + t • (y - V)}

/-- The conical surface (one nappe, unbounded) with apex `V`, unit axis `a`, height : radius = `h : r`. -/
def coneSurf (V a : E3) (h r : ℝ) : Set E3 :=
  {x | 0 ≤ inner ℝ (x - V) a ∧ r * inner ℝ (x - V) a = h * ‖(x - V) - (inner ℝ (x - V) a) • a‖}

/-- The solid right cylinder with axis through `O` in the unit direction `a`, radius `r`, height `H`. -/
def solidCyl (O a : E3) (r H : ℝ) : Set E3 :=
  {x | 0 ≤ inner ℝ (x - O) a ∧ inner ℝ (x - O) a ≤ H ∧ ‖(x - O) - (inner ℝ (x - O) a) • a‖ ≤ r}

/-- The lateral surface of that cylinder. -/
def latCyl (O a : E3) (r H : ℝ) : Set E3 :=
  {x | 0 ≤ inner ℝ (x - O) a ∧ inner ℝ (x - O) a ≤ H ∧ ‖(x - O) - (inner ℝ (x - O) a) • a‖ = r}

lemma num_den_pow {r : ℚ} {n : ℕ} {a b : ℤ} (hb : 0 < b) (hab : Nat.Coprime a.natAbs b.natAbs)
    (h : r ^ n = (a : ℚ) / b) : r.num ^ n = a ∧ ((r.den : ℤ)) ^ n = b := by
  constructor
  · have := Rat.num_div_eq_of_coprime hb hab
    rw [← h] at this
    rw [← this, Rat.num_pow]
  · have := Rat.den_div_eq_of_coprime hb hab
    rw [← h] at this
    rw [← this, Rat.den_pow]; push_cast; rfl

lemma pow_gap (b : ℤ) (hb : 1 ≤ b) (n : ℕ) (hn : 2 ≤ n) : b ^ n + 1 < (b + 1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => nlinarith
  | succ n hn ih =>
    have h0 : 0 ≤ b ^ n := by positivity
    rw [pow_succ, pow_succ]
    nlinarith

lemma inner2 (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma norm2 (u : Pt) : ‖u‖ = √(u 0 ^ 2 + u 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, sq_abs]

lemma normsq2 (u : Pt) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [norm2, Real.sq_sqrt (by positivity)]

lemma distsq (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, normsq2]; simp

lemma dist_iff (x y z w : Pt) :
    dist x y = dist z w ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 := by
  rw [← distsq, ← distsq, pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero]

lemma ang_lt {x y : Pt} : InnerProductGeometry.angle x y < π / 2 ↔ 0 < inner ℝ x y := by
  rw [InnerProductGeometry.angle, Real.arccos_lt_pi_div_two]
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  have hd : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy)
  rw [lt_div_iff₀ hd, zero_mul]

lemma ang_gt {x y : Pt} : π / 2 < InnerProductGeometry.angle x y ↔ inner ℝ x y < 0 := by
  rw [InnerProductGeometry.angle]
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  have hd : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy)
  set z := inner ℝ x y / (‖x‖ * ‖y‖)
  rw [show z = -(-z) by ring, Real.arccos_neg]
  have := @Real.arccos_lt_pi_div_two (-z)
  constructor
  · intro h
    have h2 : 0 < -z := this.1 (by linarith)
    have : z < 0 := by linarith
    rwa [div_lt_iff₀ hd, zero_mul] at this
  · intro h
    have h2 : z < 0 := by rw [div_lt_iff₀ hd, zero_mul]; exact h
    have := this.2 (by linarith)
    linarith

lemma pang_lt (A B C : Pt) :
    ∠ A B C < π / 2 ↔ 0 < (A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1) := by
  rw [EuclideanGeometry.angle, ang_lt, vsub_eq_sub, vsub_eq_sub, inner2]; simp

lemma pang_gt (A B C : Pt) :
    π / 2 < ∠ A B C ↔ (A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1) < 0 := by
  rw [EuclideanGeometry.angle, ang_gt, vsub_eq_sub, vsub_eq_sub, inner2]; simp

lemma pang_eq (A B C : Pt) : ∠ A B C = π / 2 ↔ inner ℝ (A - B) (C - B) = 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]; rfl

lemma pang_eq' (A B C : Pt) :
    ∠ A B C = π / 2 ↔ (A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1) = 0 := by
  rw [pang_eq, inner2]; simp

lemma acute_of_equi (p1 p2 p3 : Pt) (s : ℝ) (hs : 0 < s) (h12 : dist p1 p2 = s) (h32 : dist p3 p2 = s)
    (h13 : dist p1 p3 = s) : ∠ p1 p2 p3 < π / 2 := by
  have h := EuclideanGeometry.law_cos p1 p2 p3
  rw [h12, h32, h13] at h
  have hc : Real.cos (∠ p1 p2 p3) = 1 / 2 := by
    have : s * s * (2 * Real.cos (∠ p1 p2 p3) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · nlinarith
    · linarith
  by_contra hge
  push_neg at hge
  have := Real.cos_nonpos_of_pi_div_two_le_of_le hge
    (by linarith [EuclideanGeometry.angle_le_pi p1 p2 p3, Real.pi_pos])
  linarith

lemma normsq3 {α β γ : ℝ} {u v w : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : inner ℝ u v = 0) (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0) :
    ‖α • u + β • v + γ • w‖ ^ 2 = α ^ 2 + β ^ 2 + γ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hu' : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hv' : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hw' : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hvw
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hu', hv', hw',
    huv, huw, hvw, hvu, hwu, hwv]
  ring

end Ha

open Ha

/-! ### Euclid, *Sectio canonis* -/

/-- euclid-sectio-canonis-15. "The fourth is less than two tones and a half-tone, and the fifth less than three
tones and a half-tone. For let B be nete diezeugmenon, Γ paramese, Δ mese, Z hypate meson. Then the interval ΓΔ is
a tone, and BZ, being an octave, is less than six tones; so the remaining ones, BΓ and ΔZ, being equal, are less
than five tones; so BΓ is less than two tones and a half-tone, which is the fourth, and BΔ less than three tones and
a half-tone, which is the fifth." The clauses given as premises (the fifth exceeds the fourth by a tone; the octave
is less than six tones) are stated too. -/
def c01 : Prop :=
  ((3 : ℝ) / 2) / (4 / 3) = 9 / 8 ∧ (2 : ℝ) < (9 / 8) ^ 6 ∧
    ∀ h : ℝ, 0 < h → h ^ 2 = 9 / 8 → (4 : ℝ) / 3 < (9 / 8) ^ 2 * h ∧ (3 : ℝ) / 2 < (9 / 8) ^ 3 * h

theorem c01_true : c01 := by
  refine ⟨by norm_num, by norm_num, fun h hp hh => ⟨?_, ?_⟩⟩ <;> nlinarith [hh, hp]

/-- euclid-sectio-canonis-16. "The tone will not be divided into two equal parts, nor into more. For it was shown
to be superparticular; and between a superparticular interval no mean proportional falls, neither several nor one.
Therefore the tone will not be divided into equal parts." -/
def c02 : Prop :=
  (∃ m : ℕ, 0 < m ∧ (9 : ℚ) / 8 = ((m : ℚ) + 1) / m) ∧
    (∀ m : ℕ, 0 < m → ∀ n : ℕ, 2 ≤ n → ¬ ∃ r : ℚ, 0 < r ∧ r ^ n = ((m : ℚ) + 1) / m) ∧
    ∀ n : ℕ, 2 ≤ n → ¬ ∃ r : ℚ, 0 < r ∧ r ^ n = 9 / 8

private lemma c02_gen (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∃ r : ℚ, 0 < r ∧ r ^ n = ((m : ℚ) + 1) / m := by
  rintro ⟨r, hr, h⟩
  have hcop : Nat.Coprime ((m : ℤ) + 1).natAbs (m : ℤ).natAbs := by
    have : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [this, Int.natAbs_natCast, add_comm]
    exact Nat.coprime_add_self_left.2 (Nat.coprime_one_left m)
  have h' : r ^ n = (((m : ℤ) + 1 : ℤ) : ℚ) / ((m : ℤ) : ℚ) := by rw [h]; push_cast; rfl
  obtain ⟨h1, h2⟩ := Ha.num_den_pow (by exact_mod_cast hm) hcop h'
  have ha : 0 < r.num := Rat.num_pos.2 hr
  have hb : (1 : ℤ) ≤ r.den := by exact_mod_cast r.den_pos
  have heq : r.num ^ n = (r.den : ℤ) ^ n + 1 := by rw [h1, h2]
  have hlt : (r.den : ℤ) < r.num := by
    by_contra hle
    push_neg at hle
    have := pow_le_pow_left₀ ha.le hle n
    linarith
  have h3 := pow_le_pow_left₀ (by linarith) (show (r.den : ℤ) + 1 ≤ r.num by linarith) n
  have h4 := Ha.pow_gap (r.den : ℤ) hb n hn
  linarith

theorem c02_true : c02 :=
  ⟨⟨8, by norm_num, by norm_num⟩, c02_gen, fun n hn h => c02_gen 8 (by norm_num) n hn (by
    obtain ⟨r, hr, e⟩ := h; exact ⟨r, hr, by rw [e]; norm_num⟩)⟩

/-- euclid-sectio-canonis-17. "The paranetai and the lichanoi will be taken by consonance thus. Let B be mese.
Let it be raised a fourth to Γ, and from Γ let it be lowered a fifth to Δ; so BΔ is a tone. Again from Δ let it be
raised a fourth to E, and from E lowered a fifth to Z; so ZΔ is a tone. So ZB is a ditone; so Z is lichanos.
Similarly the paranetai will be taken." Notes as frequencies. (That the note a ditone below mese is named lichanos
is music nomenclature, not stated.) -/
def c03 : Prop :=
  ∀ B Γ Δ E Z : ℝ, 0 < B → Γ = B * (4 / 3) → Δ = Γ / (3 / 2) → E = Δ * (4 / 3) → Z = E / (3 / 2) →
    B / Δ = 9 / 8 ∧ Δ / Z = 9 / 8 ∧ B / Z = (9 / 8) ^ 2

theorem c03_true : c03 := by
  intro B Γ Δ E Z hB h1 h2 h3 h4
  subst h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- euclid-sectio-canonis-18. "The parhypatai and the tritai do not divide the pyknon into equal parts. Let B be
mese, Γ lichanos, Δ hypate. ... ZE is a fourth, so no mean proportional falls in ZE, for the interval is
superparticular; and ΔB is equal to ZE; so no mean will fall in ΔΓ, which is from hypate to lichanos. So the
parhypate will not divide the pyknon into equal parts; similarly neither the trite." Notes as frequencies: hypate
is a fourth below mese, lichanos a ditone below mese (prop. 17); "dividing equally" in numbers (a rational mean
proportional). The asserted clause "no mean falls in the fourth" is stated too. -/
def c04 : Prop :=
  (¬ ∃ r : ℚ, 0 < r ∧ r ^ 2 = 4 / 3) ∧
    ∀ mese : ℚ, 0 < mese → ¬ ∃ p : ℚ, 0 < p ∧ p / (mese * (3 / 4)) = (mese * (64 / 81)) / p

theorem c04_true : c04 := by
  constructor
  · rintro ⟨r, _, h⟩
    have h' : r ^ 2 = ((4 : ℤ) : ℚ) / ((3 : ℤ) : ℚ) := by rw [h]; norm_num
    obtain ⟨_, h2⟩ := Ha.num_den_pow (by norm_num) (by norm_num) h'
    have h3 : r.den ^ 2 = 3 := by exact_mod_cast h2
    have : r.den ≤ 2 := by nlinarith
    interval_cases r.den <;> omega
  · rintro mese hm ⟨p, hp, h⟩
    have hq : (p / mese) ^ 2 = ((16 : ℤ) : ℚ) / ((27 : ℤ) : ℚ) := by
      field_simp at h ⊢
      push_cast
      nlinarith [h]
    obtain ⟨_, h2⟩ := Ha.num_den_pow (by norm_num) (by norm_num) hq
    have h3 : (p / mese).den ^ 2 = 27 := by exact_mod_cast h2
    have : (p / mese).den ≤ 6 := by nlinarith
    interval_cases (p / mese).den <;> omega

/-- euclid-sectio-canonis-19. "To mark out the canon according to the so-called immutable system. Let AB be the
length of the canon, which is also that of the string, and let it be divided into four equal parts at Γ, Δ, E. Then
BA, being the lowest note, will be the bombyx. And AB is epitritic (4 : 3) to ΓB, so ΓB will sound a fourth with AB
towards the high ... Again, since AB is double of BΔ, it will sound an octave, and BΔ will be mese. Again since AB is
four times EB, EB will be nete hyperbolaion. I cut ΓB in two at Z; and ΓB will be double of ZB ... I took from ΔB
its third part ΔH; and ΔB will be hemiolic (3 : 2) to HB ... I set HΘ equal to H[B], so that ΘB sounds an octave
with HB ... I took from ΘB its third part ΘK, and ΘB will be hemiolic to KB ..." String lengths from B. The scribe
writes "HM" for the point that HΘ is laid off equal to (M is not yet defined; Jan reads HB), and "ΔK"/"ΛB" in the
last step (not stated). -/
def c05 : Prop :=
  ∀ L Γ Δ E Z H Θ K : ℝ, 0 < L → Γ = L - L / 4 → Δ = L - 2 * (L / 4) → E = L - 3 * (L / 4) → Z = Γ / 2 →
    H = Δ - Δ / 3 → Θ = 2 * H → K = Θ - Θ / 3 →
    L / Γ = 4 / 3 ∧ L = 2 * Δ ∧ L = 4 * E ∧ Γ = 2 * Z ∧ Δ / H = 3 / 2 ∧ Θ / H = 2 ∧ Θ / K = 3 / 2

theorem c05_true : c05 := by
  intro L Γ Δ E Z H Θ K hL h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- euclid-sectio-canonis-20. "It remains to take the movable notes. I cut KE into eight, and set EM equal to one
of them, so that MB becomes epogdoic (9 : 8) to EB. And again dividing MB into eight I set NM equal to one of them;
so NB will be a tone lower than BM, and MB than BE ... I took a third part of NB and set NΞ, so that ΞB is
epitritic to NB ... Again taking the half part of ΞB I set ΞO, so that OB sounds a fifth with ΞB ..." String
lengths from B; E and K as in prop. 19 (EB = AB/4, KB = 4AB/9). The scribe's text divides KE, not EB. -/
def c06 : Prop :=
  ∀ L E K M N Ξ O : ℝ, 0 < L → E = L / 4 → K = 4 * L / 9 → M = E + (K - E) / 8 → N = M + M / 8 →
    Ξ = N + N / 3 → O = Ξ + Ξ / 2 →
    M / E = 9 / 8 ∧ N / M = 9 / 8 ∧ Ξ / N = 4 / 3 ∧ O / Ξ = 3 / 2

theorem c06_false : ¬ c06 := by
  intro h
  have := (h 1 (1 / 4) (4 / 9) _ _ _ _ one_pos rfl (by norm_num) rfl rfl rfl rfl).1
  norm_num at this

/-! ### Hero, *Definitiones* -/

/-- hero-definitions-4a. "[The straight line] is, between two given points, the least of the lines that have the
same endpoints." The straight line's length is the distance; any curve with the same ends is at least as long.
Hero's lines include space curves (the helix, def. 7), so the claim is stated in every dimension. -/
def c07 : Prop :=
  ∀ (n : ℕ) (P Q : EuclideanSpace ℝ (Fin n)) (γ : ℝ → EuclideanSpace ℝ (Fin n)), P ≠ Q →
    ContinuousOn γ (Set.Icc 0 1) → γ 0 = P → γ 1 = Q → edist P Q ≤ eVariationOn γ (Set.Icc 0 1)

theorem c07_true : c07 := by
  intro n P Q γ _ _ hP hQ
  rw [← hP, ← hQ]
  exact eVariationOn.edist_le γ (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)

/-- hero-definitions-4b. "Neither one nor two straight lines make a figure." No bounded nonempty open region has
its boundary inside one line or the union of two lines (one line: take `C, D = A, B`). -/
def c08 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ D → ∀ U : Set Pt, IsOpen U → U.Nonempty → Bornology.IsBounded U →
    ¬ frontier U ⊆ (line[ℝ, A, B] : Set Pt) ∪ line[ℝ, C, D]

theorem c08_true : c08 := OldestOpen.Euclid.BookI.CommonNotion9_true

/-- hero-definitions-7. "... the line described by the moving point is a helix (cochlias), of which every part
coincides (is congruent) with every other, when they curve to the same side." The helix is the one traced while
the rectangle makes its one revolution (parameter in `[0, 2π]`). Every arc of it is congruent to every other arc of
the same parameter length: the correspondence `helix (a + x) ↦ helix (b + x)` preserves all distances. ("When they
curve to the same side" is a condition, met by any two arcs of one helix, not a further claim.) -/
def c09 : Prop :=
  ∀ (O u v w : Ha.E3) (r c : ℝ), ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 → inner ℝ u v = 0 → inner ℝ u w = 0 →
    inner ℝ v w = 0 → 0 < r → c ≠ 0 → ∀ a b l : ℝ, 0 ≤ l → 0 ≤ a → a + l ≤ 2 * π → 0 ≤ b → b + l ≤ 2 * π →
      ∀ x ∈ Set.Icc 0 l, ∀ y ∈ Set.Icc 0 l,
        dist (helix O u v w r c (a + x)) (helix O u v w r c (a + y)) =
          dist (helix O u v w r c (b + x)) (helix O u v w r c (b + y))

private lemma c09_dist (O u v w : Ha.E3) (r c s t : ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : inner ℝ u v = 0) (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0) :
    dist (helix O u v w r c s) (helix O u v w r c t) ^ 2 =
      r ^ 2 * (2 - 2 * Real.cos (s - t)) + c ^ 2 * (s - t) ^ 2 := by
  have e : helix O u v w r c s - helix O u v w r c t =
      (r * (Real.cos s - Real.cos t)) • u + (r * (Real.sin s - Real.sin t)) • v + (c * (s - t)) • w := by
    simp only [helix]; module
  rw [dist_eq_norm, e, Ha.normsq3 hu hv hw huv huw hvw, Real.cos_sub]
  linear_combination r ^ 2 * (Real.sin_sq_add_cos_sq s) + r ^ 2 * (Real.sin_sq_add_cos_sq t)

theorem c09_true : c09 := by
  intro O u v w r c hu hv hw huv huw hvw _ _ a b l _ _ _ _ _ x _ y _
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, c09_dist O u v w r c _ _ hu hv hw huv huw hvw,
    c09_dist O u v w r c _ _ hu hv hw huv huw hvw]
  ring_nf

/-- hero-definitions-9. "[The plane surface is] ... the least of all surfaces that have the same boundaries, and
one all of whose parts have the property of coinciding with one another." A plane is an affine isometric copy
`e` of `Pt` in space. (1) A compact region `D` of the plane has surface measure at most that of any surface
spanning the same boundary (a continuous image of `D` fixing its frontier). (2) Any point of the plane can be
carried to any other by a motion of space taking the plane onto itself. -/
def c10 : Prop :=
  (∀ (e : Pt →ᵃⁱ[ℝ] Ha.E3) (D : Set Pt) (f : Pt → Ha.E3), IsCompact D → ContinuousOn f D →
      (∀ x ∈ frontier D, f x = e x) →
      MeasureTheory.Measure.hausdorffMeasure 2 (e '' D) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (f '' D)) ∧
    ∀ (e : Pt →ᵃⁱ[ℝ] Ha.E3) (p q : Pt), ∃ g : Ha.E3 ≃ᵢ Ha.E3, g '' Set.range e = Set.range e ∧ g (e p) = e q

/-- hero-definitions-20. "Every right angle is equal to every right angle, but not every acute angle is equal to
every acute angle, nor every obtuse to every obtuse." -/
def c11 : Prop :=
  (∀ A B C D E F : Pt, ∠ A B C = π / 2 → ∠ D E F = π / 2 → ∠ A B C = ∠ D E F) ∧
    (∃ A B C D E F : Pt, 0 < ∠ A B C ∧ ∠ A B C < π / 2 ∧ 0 < ∠ D E F ∧ ∠ D E F < π / 2 ∧ ∠ A B C ≠ ∠ D E F) ∧
    (∃ A B C D E F : Pt, π / 2 < ∠ A B C ∧ ∠ A B C < π ∧ π / 2 < ∠ D E F ∧ ∠ D E F < π ∧ ∠ A B C ≠ ∠ D E F)

private lemma c11_ang (a b : ℝ) (h : a ^ 2 + b ^ 2 = 25) :
    ∠ (!₂[1, 0] : Pt) 0 (!₂[a, b]) = Real.arccos (a / 5) := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero,
    Ha.inner2, Ha.norm2, Ha.norm2]
  have h1 : √((1 : ℝ) ^ 2 + 0 ^ 2) = 1 := by norm_num
  have h2 : √(a ^ 2 + b ^ 2) = 5 := by rw [h, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h2 ⊢
  rw [h2]; norm_num

theorem c11_true : c11 := by
  have p35 : 0 < Real.arccos (3 / 5) := Real.arccos_pos.2 (by norm_num)
  have p45 : 0 < Real.arccos (4 / 5) := Real.arccos_pos.2 (by norm_num)
  have l35 : Real.arccos (3 / 5) < π / 2 := Real.arccos_lt_pi_div_two.2 (by norm_num)
  have l45 : Real.arccos (4 / 5) < π / 2 := Real.arccos_lt_pi_div_two.2 (by norm_num)
  have ne : Real.arccos (3 / 5) ≠ Real.arccos (4 / 5) := by
    intro h
    have := (Real.arccos_inj (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h
    norm_num at this
  refine ⟨fun A B C D E F h1 h2 => h1.trans h2.symm, ?_, ?_⟩
  · refine ⟨!₂[1, 0], 0, !₂[3, 4], !₂[1, 0], 0, !₂[4, 3], ?_⟩
    rw [c11_ang 3 4 (by norm_num), c11_ang 4 3 (by norm_num)]
    exact ⟨p35, l35, p45, l45, ne⟩
  · refine ⟨!₂[1, 0], 0, !₂[-3, 4], !₂[1, 0], 0, !₂[-4, 3], ?_⟩
    rw [c11_ang (-3) 4 (by norm_num), c11_ang (-4) 3 (by norm_num), show (-3 : ℝ) / 5 = -(3 / 5) by ring,
      show (-4 : ℝ) / 5 = -(4 / 5) by ring, Real.arccos_neg, Real.arccos_neg]
    refine ⟨by linarith, by linarith, by linarith, by linarith, fun h => ne (by linarith)⟩

/-- hero-definitions-28. "[A diameter of a circle is a straight line through the centre, bounded on both sides by
the circumference,] which also cuts the circle into two equal parts." The disc halves on the two sides of a
diameter have equal area. -/
def c12 : Prop :=
  ∀ (c p q : Pt) (r : ℝ), 0 < r → dist p c = r → dist q c = r → Sbtw ℝ p c q →
    ∀ a : Pt, a ∉ line[ℝ, p, q] →
      area {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SSameSide x a} =
      area {x | x ∈ Metric.closedBall c r ∧ line[ℝ, p, q].SOppSide x a}

theorem c12_true : c12 := OldestOpen.Euclid.BookI.Def17_true

/-- hero-definitions-41. "Of the right-angled [triangles] there are only two kinds, isosceles and the scalene,
which go on without limit; for an equilateral right-angled one does not exist." Both kinds exist (an isosceles
and a scalene right-angled triangle), and a right-angled triangle is isosceles or scalene and not equilateral.
(The "without limit" of the scalene is not stated.) -/
def c13 : Prop :=
  (∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ Ha.rightT A B C ∧ Ha.isoT A B C) ∧
  (∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ Ha.rightT A B C ∧ Ha.scalT A B C) ∧
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → Ha.rightT A B C →
    (Ha.isoT A B C ∨ Ha.scalT A B C) ∧ ¬ (dist A B = dist B C ∧ dist B C = dist C A)

private lemma c13_all : ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → Ha.rightT A B C →
    (Ha.isoT A B C ∨ Ha.scalT A B C) ∧ ¬ (dist A B = dist B C ∧ dist B C = dist C A) := by
  intro A B C hT hR
  have hAB : A ≠ B := fun h => by
    have := hT.injective.ne (show (0 : Fin 3) ≠ 1 by decide); simp [h] at this
  have hpos := dist_pos.2 hAB
  have hne : ¬ (dist A B = dist B C ∧ dist B C = dist C A) := by
    rintro ⟨h1, h2⟩
    have e1 := dist_comm A B; have e2 := dist_comm B C; have e3 := dist_comm C A
    rcases hR with h | h | h
    · have := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B A C).2 h
      nlinarith
    · have := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
      nlinarith
    · have := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C B).2 h
      nlinarith
  refine ⟨?_, hne⟩
  unfold Ha.isoT Ha.scalT
  by_cases h1 : dist A B = dist B C
  · by_cases h2 : dist B C = dist C A
    · exact absurd ⟨h1, h2⟩ hne
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
  · by_cases h2 : dist B C = dist C A
    · exact Or.inl (Or.inr (Or.inl ⟨h2, fun h => h1 (h2.trans h).symm⟩))
    · by_cases h3 : dist C A = dist A B
      · exact Or.inl (Or.inr (Or.inr ⟨h3, h1⟩))
      · exact Or.inr ⟨h1, h2, h3⟩

/-- hero-definitions-48. "The equilateral [triangles] are all acute-angled; of the isosceles and scalene, some are
right-angled, some acute-angled, some obtuse-angled." -/
def c14 : Prop :=
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist B C → dist B C = dist C A →
      Ha.acuteT A B C) ∧
    (∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ Ha.isoT A B C ∧ Ha.rightT A B C) ∧
    (∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ Ha.isoT A B C ∧ Ha.acuteT A B C) ∧
    (∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ Ha.isoT A B C ∧ Ha.obtuseT A B C) ∧
    (∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ Ha.scalT A B C ∧ Ha.rightT A B C) ∧
    (∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ Ha.scalT A B C ∧ Ha.acuteT A B C) ∧
    (∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ Ha.scalT A B C ∧ Ha.obtuseT A B C)

theorem c14_true : c14 := by
  open OldestOpen.Euclid.BookI.Prop43to46Aux in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B C hT h1 h2
    have hAB : A ≠ B := fun h => by
      have := hT.injective.ne (show (0 : Fin 3) ≠ 1 by decide); simp [h] at this
    have hs := dist_pos.2 hAB
    have e1 := dist_comm A B; have e2 := dist_comm B C; have e3 := dist_comm C A
    refine ⟨Ha.acute_of_equi B A C (dist A B) hs (by linarith) (by linarith) (by linarith),
      Ha.acute_of_equi A B C (dist A B) hs (by linarith) (by linarith) (by linarith),
      Ha.acute_of_equi A C B (dist A B) hs (by linarith) (by linarith) (by linarith)⟩
  · refine ⟨!₂[0, 0], !₂[1, 0], !₂[0, 1], ?_, ?_, ?_⟩
    · rw [affInd_iff]; norm_num [det2]
    · norm_num [Ha.isoT, Ha.dist_iff]
    · norm_num [Ha.rightT, Ha.pang_eq']
  · refine ⟨!₂[0, 0], !₂[2, 0], !₂[1, 3], ?_, ?_, ?_⟩
    · rw [affInd_iff]; norm_num [det2]
    · norm_num [Ha.isoT, Ha.dist_iff]
    · norm_num [Ha.acuteT, Ha.pang_lt]
  · refine ⟨!₂[0, 0], !₂[4, 0], !₂[2, 1], ?_, ?_, ?_⟩
    · rw [affInd_iff]; norm_num [det2]
    · norm_num [Ha.isoT, Ha.dist_iff]
    · norm_num [Ha.obtuseT, Ha.pang_gt]
  · refine ⟨!₂[0, 0], !₂[3, 0], !₂[0, 4], ?_, ?_, ?_⟩
    · rw [affInd_iff]; norm_num [det2]
    · norm_num [Ha.scalT, Ha.dist_iff]
    · norm_num [Ha.rightT, Ha.pang_eq']
  · refine ⟨!₂[0, 0], !₂[4, 0], !₂[1, 3], ?_, ?_, ?_⟩
    · rw [affInd_iff]; norm_num [det2]
    · norm_num [Ha.scalT, Ha.dist_iff]
    · norm_num [Ha.acuteT, Ha.pang_lt]
  · refine ⟨!₂[0, 0], !₂[4, 0], !₂[1, 1], ?_, ?_, ?_⟩
    · rw [affInd_iff]; norm_num [det2]
    · norm_num [Ha.scalT, Ha.dist_iff]
    · norm_num [Ha.obtuseT, Ha.pang_gt]

theorem c13_true : c13 := by
  obtain ⟨-, h2, -, -, h5, -, -⟩ := c14_true
  obtain ⟨A, B, C, hT, hI, hR⟩ := h2
  obtain ⟨A', B', C', hT', hS, hR'⟩ := h5
  exact ⟨⟨A, B, C, hT, hR, hI⟩, ⟨A', B', C', hT', hR', hS⟩, c13_all⟩

/-- hero-definitions-56. "... among parallelograms contained by equal sides, the one with the right angle is the
greatest. For one may conceive without limit parallelograms contained by equal sides that differ in area, and of
these those having acute angles are smaller, the one having the right angle the greatest." -/
def c15 : Prop :=
  ∀ a b c d a' b' c' d' : Pt, AffineIndependent ℝ ![a, b, d] → c = b + (d - a) →
    AffineIndependent ℝ ![a', b', d'] → c' = b' + (d' - a') → dist a b = dist a' b' → dist a d = dist a' d' →
    ∠ b' a' d' = π / 2 →
    area (convexHull ℝ {a, b, c, d}) ≤ area (convexHull ℝ {a', b', c', d'}) ∧
      (∠ b a d ≠ π / 2 → area (convexHull ℝ {a, b, c, d}) < area (convexHull ℝ {a', b', c', d'}))

private lemma c15_id (u v : Pt) :
    OldestOpen.Euclid.BookI.Prop43to46Aux.det2 u v ^ 2 + inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [Ha.inner2, Ha.normsq2, Ha.normsq2, OldestOpen.Euclid.BookI.Prop43to46Aux.det2]; ring

theorem c15_true : c15 := by
  intro a b c d a' b' c' d' _ hc _ hc' hab had hR
  rw [OldestOpen.Euclid.BookI.Prop43to46Aux.area_pgram hc, OldestOpen.Euclid.BookI.Prop43to46Aux.area_pgram hc']
  have i' : inner ℝ (b' - a') (d' - a') = 0 := (Ha.pang_eq b' a' d').1 hR
  have k := c15_id (b - a) (d - a)
  have k' := c15_id (b' - a') (d' - a')
  rw [dist_comm, dist_eq_norm, dist_comm a' b', dist_eq_norm] at hab
  rw [dist_comm, dist_eq_norm, dist_comm a' d', dist_eq_norm] at had
  rw [i', ← hab, ← had] at k'
  constructor
  · rw [← sq_le_sq]; nlinarith [sq_nonneg (inner ℝ (b - a) (d - a))]
  · intro hne
    have : inner ℝ (b - a) (d - a) ≠ 0 := fun h => hne ((Ha.pang_eq b a d).2 h)
    rw [← sq_lt_sq]; nlinarith [pow_pos (abs_pos.2 this) 2, sq_abs (inner ℝ (b - a) (d - a))]

/-- hero-definitions-70. "Parallel lines are those which, being in the same plane and produced on both sides, do
not meet on either side; they neither incline toward nor away from each other in the plane, but have all the
perpendiculars equal that are drawn from points on the one to the other." -/
def c16 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ D → Disjoint (line[ℝ, A, B] : Set Pt) (line[ℝ, C, D] : Set Pt) →
    ∀ P Q P' Q' : Pt, P ∈ line[ℝ, A, B] → Q ∈ line[ℝ, A, B] → P' ∈ line[ℝ, C, D] → Q' ∈ line[ℝ, C, D] →
      inner ℝ (P - P') (D - C) = 0 → inner ℝ (Q - Q') (D - C) = 0 → dist P P' = dist Q Q'

private lemma c16_line {A B P : Pt} (h : P ∈ line[ℝ, A, B]) : ∃ s : ℝ, P = A + s • (B - A) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h
  obtain ⟨s, hs⟩ := h
  exact ⟨s, by rw [← hs, AffineMap.lineMap_apply]; simp [vsub_eq_sub, vadd_eq_add]; abel⟩

set_option maxRecDepth 8000 in
theorem c16_true : c16 := by
  intro A B C D hAB hCD hdisj P Q P' Q' hP hQ hP' hQ' hp hq
  set u := B - A
  set v := D - C
  have hv : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro h0
    have h0' : v 0 = 0 ∧ v 1 = 0 := ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
      by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩
    apply hCD
    have : v = 0 := by ext i; fin_cases i <;> simp [h0'.1, h0'.2]
    exact (sub_eq_zero.1 this).symm
  have hκ : u 0 * v 1 - u 1 * v 0 = 0 := by
    by_contra hκ
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (u 0 * v 1 - u 1 * v 0) = (C 0 - A 0) * v 1 - v 0 * (C 1 - A 1) :=
      ⟨_, div_mul_cancel₀ _ hκ⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (u 0 * v 1 - u 1 * v 0) = u 1 * (C 0 - A 0) - u 0 * (C 1 - A 1) :=
      ⟨_, div_mul_cancel₀ _ hκ⟩
    have e0 : A 0 + s * u 0 = C 0 + t * v 0 := by
      apply mul_right_cancel₀ hκ; linear_combination u 0 * hs - v 0 * ht
    have e1 : A 1 + s * u 1 = C 1 + t * v 1 := by
      apply mul_right_cancel₀ hκ; linear_combination u 1 * hs - v 1 * ht
    have e : A + s • u = C + t • v := by
      ext i; fin_cases i
      · simpa using e0
      · simpa using e1
    have m1 : A + s • u ∈ line[ℝ, A, B] := by
      rw [show A + s • u = AffineMap.lineMap A B s by rw [AffineMap.lineMap_apply]; simp [u, vadd_eq_add]; abel]
      exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have m2 : C + t • v ∈ line[ℝ, C, D] := by
      rw [show C + t • v = AffineMap.lineMap C D t by rw [AffineMap.lineMap_apply]; simp [v, vadd_eq_add]; abel]
      exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    exact Set.disjoint_left.1 hdisj m1 (e ▸ m2)
  obtain ⟨s, rfl⟩ := c16_line hP
  obtain ⟨s', rfl⟩ := c16_line hQ
  obtain ⟨t, rfl⟩ := c16_line hP'
  obtain ⟨t', rfl⟩ := c16_line hQ'
  rw [Ha.inner2] at hp hq
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, Ha.distsq, Ha.distsq]
  simp only [u, v] at hp hq hκ hv ⊢
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] at hp hq hκ hv ⊢
  apply mul_right_cancel₀ hv
  linear_combination
    ((A 0 + s * (B 0 - A 0) - (C 0 + t * (D 0 - C 0))) * (D 0 - C 0) +
      (A 1 + s * (B 1 - A 1) - (C 1 + t * (D 1 - C 1))) * (D 1 - C 1)) * hp -
    ((A 0 + s' * (B 0 - A 0) - (C 0 + t' * (D 0 - C 0))) * (D 0 - C 0) +
      (A 1 + s' * (B 1 - A 1) - (C 1 + t' * (D 1 - C 1))) * (D 1 - C 1)) * hq +
    (s - s') * (2 * ((A 0 - C 0) * (D 1 - C 1) - (A 1 - C 1) * (D 0 - C 0)) +
      (s + s') * ((B 0 - A 0) * (D 1 - C 1) - (B 1 - A 1) * (D 0 - C 0))) * hκ

/-- hero-definitions-73. "Of the plane equiangular and equilateral figures only these fill the space of the plane:
the triangle, the square and the hexagon. The triangle, taking from its vertex five others, fills the space of the
plane leaving no gap, likewise the square taking three, and the hexagon taking two." Stated as the angles at a
point: `k` regular `n`-gons (angle `(n - 2)π / n`) fill the four right angles about a point exactly for
`(n, k) = (3, 6), (4, 4), (6, 3)`. -/
def c17 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 1 ≤ k →
    ((k : ℝ) * (((n : ℝ) - 2) * π / n) = 2 * π ↔ (n = 3 ∧ k = 6) ∨ (n = 4 ∧ k = 4) ∨ (n = 6 ∧ k = 3))

theorem c17_true : c17 := by
  intro n k hn hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have key : (k : ℝ) * (((n : ℝ) - 2) * π / n) = 2 * π ↔ k * (n - 2) = 2 * n := by
    rw [show (k : ℝ) * (((n : ℝ) - 2) * π / n) = ((k : ℝ) * ((n : ℝ) - 2)) * π / n by ring,
      div_eq_iff hnR.ne', show 2 * π * (n : ℝ) = (2 * n) * π by ring, mul_left_inj' Real.pi_pos.ne']
    have : ((n : ℝ) - 2) = ((n - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [this]; norm_cast
  rw [key]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · intro h
    have hk6 : k ≤ 6 := by nlinarith
    interval_cases k <;> omega
  · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩) <;> omega

/-- hero-definitions-80. "When a sphere is cut, the section is a circle." A plane passing within the sphere meets
its surface in a circle of that plane. -/
def c18 : Prop :=
  ∀ (c : Ha.E3) (r : ℝ), 0 < r → ∀ S : AffineSubspace ℝ Ha.E3, Module.finrank ℝ S.direction = 2 →
    (∃ p ∈ S, dist p c < r) → ∃ o ∈ S, ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ S, (dist x c = r ↔ dist x o = ρ)

theorem c18_true : c18 := by
  intro c r hr S _ ⟨p, hp, hpc⟩
  haveI : Nonempty S := ⟨⟨p, hp⟩⟩
  set o : Ha.E3 := (EuclideanGeometry.orthogonalProjection S c : Ha.E3)
  have ho : o ∈ S := (EuclideanGeometry.orthogonalProjection S c).2
  have key : ∀ x ∈ S, dist x c * dist x c = dist x o * dist x o + dist c o * dist c o := fun x hx =>
    EuclideanGeometry.dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq c hx
  set d := dist c o
  have hd0 : 0 ≤ d := dist_nonneg
  have hd : d < r := by
    have := key p hp
    nlinarith [dist_nonneg (x := p) (y := c), mul_self_nonneg (dist p o)]
  refine ⟨o, ho, √(r ^ 2 - d ^ 2), Real.sqrt_pos.2 (by nlinarith), fun x hx => ?_⟩
  have k := key x hx
  have hsq := Real.sq_sqrt (show 0 ≤ r ^ 2 - d ^ 2 by nlinarith)
  constructor
  · intro h
    rw [← pow_left_inj₀ dist_nonneg (Real.sqrt_nonneg _) two_ne_zero, hsq]
    rw [h] at k; nlinarith
  · intro h
    rw [← pow_left_inj₀ dist_nonneg hr.le two_ne_zero]
    rw [h] at k; nlinarith

/-- hero-definitions-82a. "The circle is greater than the plane figures of equal perimeter." A plane figure `K`
(compact, the closure of its interior; Hero's figures may have several boundaries) whose boundary has length
(1-dimensional Hausdorff measure) `2πr`, if it is not a disc of radius `r`, has less area than that disc. -/
def c19 : Prop :=
  ∀ (K : Set Pt) (r : ℝ), 0 < r → IsCompact K → closure (interior K) = K →
    MeasureTheory.Measure.hausdorffMeasure 1 (frontier K) = ENNReal.ofReal (2 * π * r) →
    (∀ c, K ≠ Metric.closedBall c r) → area K < area (Metric.closedBall (0 : Pt) r)

/-- hero-definitions-82b. "As the circle is greater than the plane figures of equal perimeter, so the figure of the
sphere is the greatest of all solid figures that have equal perimeter with it, that is, the same surface; hence it
is able to contain all the others as the smaller." A solid (compact, the closure of its interior) with the same
surface measure as a sphere, if it is not a ball, has less volume than that ball. -/
def c20 : Prop :=
  ∀ (K : Set Ha.E3), IsCompact K → K = closure (interior K) →
    ∀ (c : Ha.E3) (ρ : ℝ), 0 < ρ →
      MeasureTheory.Measure.hausdorffMeasure 2 (frontier K) =
        MeasureTheory.Measure.hausdorffMeasure 2 (Metric.sphere c ρ) →
      (¬ ∃ (c' : Ha.E3) (ρ' : ℝ), K = Metric.closedBall c' ρ') →
      MeasureTheory.volume K < MeasureTheory.volume (Metric.closedBall c ρ)

/-- hero-definitions-89-91. "A cone is right-angled when the fixed side is equal to the revolved one, or when, cut
through the axis, the figure produced in the surface is a right-angled triangle. Acute-angled is a cone in which
the fixed side is greater than the revolved, or in which the section produced is an acute-angled triangle.
Obtuse-angled is a cone in which the fixed side is less than the revolved, or in which the triangle produced is
obtuse-angled." The two definitions agree: in the axial triangle `PQR` (apex `P`, base diameter `QR` with centre
`M`, axis `PM ⊥ QR`), `PM = MQ`, `PM > MQ`, `PM < MQ` exactly when the triangle is right-, acute-, obtuse-angled. -/
def c21 : Prop :=
  ∀ P Q R M : Pt, Q ≠ R → M = midpoint ℝ Q R → P ≠ M → ∠ P M Q = π / 2 →
    (dist P M = dist M Q ↔ Ha.rightT P Q R) ∧ (dist M Q < dist P M ↔ Ha.acuteT P Q R) ∧
      (dist P M < dist M Q ↔ Ha.obtuseT P Q R)

theorem c21_true : c21 := by
  intro P Q R M hQR hM _ hPMQ
  have hR : R = M + M - Q := by
    rw [hM, midpoint_eq_smul_add]; simp only [invOf_eq_inv]; module
  have hab : inner ℝ (P - M) (Q - M) = 0 := (Ha.pang_eq P M Q).1 hPMQ
  have hQM : Q ≠ M := by
    intro h; apply hQR; rw [hR, h]; abel
  have hb : 0 < ‖Q - M‖ := norm_pos_iff.2 (sub_ne_zero.2 hQM)
  have hab' : inner ℝ (Q - M) (P - M) = 0 := by rw [real_inner_comm]; exact hab
  have iP : inner ℝ (Q - P) (R - P) = ‖P - M‖ ^ 2 - ‖Q - M‖ ^ 2 := by
    rw [hR, show Q - P = (Q - M) - (P - M) by abel, show M + M - Q - P = -(Q - M) - (P - M) by abel]
    generalize P - M = x at hab hab' ⊢
    generalize Q - M = y at hab hab' ⊢
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq,
      hab, hab']
    ring
  have iQ : inner ℝ (P - Q) (R - Q) = 2 * ‖Q - M‖ ^ 2 := by
    rw [hR, show P - Q = (P - M) - (Q - M) by abel, show M + M - Q - Q = -(2 : ℝ) • (Q - M) by module]
    generalize P - M = x at hab hab' ⊢
    generalize Q - M = y at hab hab' ⊢
    simp only [inner_sub_left, inner_smul_right, real_inner_self_eq_norm_sq, hab, hab']
    ring
  have iR : inner ℝ (P - R) (Q - R) = 2 * ‖Q - M‖ ^ 2 := by
    rw [hR, show P - (M + M - Q) = (P - M) + (Q - M) by abel, show Q - (M + M - Q) = (2 : ℝ) • (Q - M) by module]
    generalize P - M = x at hab hab' ⊢
    generalize Q - M = y at hab hab' ⊢
    simp only [inner_add_left, inner_smul_right, real_inner_self_eq_norm_sq, hab, hab']
    ring
  have aP_lt : ∠ Q P R < π / 2 ↔ 0 < inner ℝ (Q - P) (R - P) := Ha.ang_lt
  have aP_gt : π / 2 < ∠ Q P R ↔ inner ℝ (Q - P) (R - P) < 0 := Ha.ang_gt
  have aP_eq : ∠ Q P R = π / 2 ↔ inner ℝ (Q - P) (R - P) = 0 := Ha.pang_eq Q P R
  have aQ_lt : ∠ P Q R < π / 2 := Ha.ang_lt.2 (by
    show 0 < inner ℝ (P - Q) (R - Q); rw [iQ]; positivity)
  have aR_lt : ∠ P R Q < π / 2 := Ha.ang_lt.2 (by
    show 0 < inner ℝ (P - R) (Q - R); rw [iR]; positivity)
  have dPM : dist P M = ‖P - M‖ := dist_eq_norm P M
  have dMQ : dist M Q = ‖Q - M‖ := by rw [dist_comm]; exact dist_eq_norm Q M
  rw [iP] at aP_lt aP_gt aP_eq
  rw [dPM, dMQ]
  have hPn := norm_nonneg (P - M)
  unfold Ha.rightT Ha.acuteT Ha.obtuseT
  refine ⟨⟨fun h => Or.inl (aP_eq.2 (by rw [h]; ring)), fun h => ?_⟩, ⟨fun h => ⟨aP_lt.2 (by nlinarith),
    aQ_lt, aR_lt⟩, fun h => ?_⟩, ⟨fun h => Or.inl (aP_gt.2 (by nlinarith)), fun h => ?_⟩⟩
  · rcases h with h | h | h
    · have := aP_eq.1 h
      nlinarith [sq_nonneg (‖P - M‖ - ‖Q - M‖), sq_nonneg (‖P - M‖ + ‖Q - M‖)]
    · exact absurd h aQ_lt.ne
    · exact absurd h aR_lt.ne
  · have := aP_lt.1 h.1
    nlinarith
  · rcases h with h | h | h
    · have := aP_gt.1 h; nlinarith
    · exact absurd h (not_lt.2 aQ_lt.le)
    · exact absurd h (not_lt.2 aR_lt.le)

/-- hero-definitions-94a. "A cone cut through the vertex produces as section a triangle, cut parallel to the base
a circle, and cut not parallel some other group of lines, which are called conic sections." Solid right cone: a
plane through the apex and through an interior point of the base cuts it in a triangle; a plane parallel to the
base, between apex and base, cuts it in a disc. (The naming of the other sections is not a claim.) Hero's cone (def. 83: a solid with a circular
base converging to a point; def. 88, the scalene cone) may be oblique: apex `a`, base the disc of centre `o` and
radius `ρ` in the plane through `o` normal to `n`, apex off that plane. -/
def c22 : Prop :=
  ∀ (a o n : Ha.E3) (ρ : ℝ), 0 < ρ → n ≠ 0 → inner ℝ (a - o) n ≠ 0 →
    (∀ P : AffineSubspace ℝ Ha.E3, Module.finrank ℝ P.direction = 2 → a ∈ P →
      (∃ y ∈ P, dist y o < ρ ∧ inner ℝ (y - o) n = 0) →
        ∃ b c : Ha.E3, AffineIndependent ℝ ![a, b, c] ∧
          {x | ∃ y, dist y o ≤ ρ ∧ inner ℝ (y - o) n = 0 ∧ x ∈ segment ℝ a y} ∩ P = convexHull ℝ {a, b, c}) ∧
    ∀ P : AffineSubspace ℝ Ha.E3, P.direction = (Submodule.span ℝ {n})ᗮ →
      (∃ x ∈ P, x ∈ openSegment ℝ o a) →
        ∃ c ∈ P, ∃ ρ' : ℝ, 0 < ρ' ∧
          {x | ∃ y, dist y o ≤ ρ ∧ inner ℝ (y - o) n = 0 ∧ x ∈ segment ℝ a y} ∩ P = {x | x ∈ P ∧ dist x c ≤ ρ'}

/-- hero-definitions-94b. "Of the conic sections one is called right-angled, one obtuse-angled, one acute-angled.
The acute-angled is the one returning into itself, which forms a shield-shaped figure; some also call it ellipse.
The section of the right-angled cone is called parabola, that of the obtuse-angled hyperbola." The claim is that
the section of an acute-angled cone (`h > r`) by a plane at right angles to a generator (through the point
`V + s₀ g` of the generator `g`) is a bounded, nonempty curve. (The names are not claims.) -/
def c23 : Prop :=
  ∀ (V a w : Ha.E3) (h r s₀ : ℝ), ‖a‖ = 1 → ‖w‖ = 1 → inner ℝ a w = 0 → 0 < r → r < h → 0 < s₀ →
    (Ha.coneSurf V a h r ∩ {x | inner ℝ (x - (V + s₀ • (h • a + r • w))) (h • a + r • w) = 0}).Nonempty ∧
    Bornology.IsBounded
      (Ha.coneSurf V a h r ∩ {x | inner ℝ (x - (V + s₀ • (h • a + r • w))) (h • a + r • w) = 0})

theorem c23_true : c23 := by
  intro V a w h r s₀ ha hw haw hr hrh hs
  have hh : 0 < h := by linarith
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hwa : inner ℝ w a = 0 := by rw [real_inner_comm]; exact haw
  set g := h • a + r • w with hg
  have hga : inner ℝ g a = h := by
    simp only [g, inner_add_left, real_inner_smul_left, haa, hwa]; ring
  have hgw : inner ℝ g w = r := by
    simp only [g, inner_add_left, real_inner_smul_left, haw, hww]; ring
  have hgg : inner ℝ g g = h ^ 2 + r ^ 2 := by
    simp only [g, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, haa, hwa, haw,
      hww]; ring
  constructor
  · refine ⟨V + s₀ • g, ⟨?_, ?_⟩, ?_⟩
    · simp only [add_sub_cancel_left, real_inner_smul_left, hga]; positivity
    · simp only [add_sub_cancel_left, real_inner_smul_left, hga]
      have : s₀ • g - (s₀ * h) • a = (s₀ * r) • w := by simp only [g]; module
      rw [this, norm_smul, hw, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
    · simp
  · rw [Metric.isBounded_iff_subset_closedBall V]
    refine ⟨2 * (h * s₀ * (h ^ 2 + r ^ 2) / (h ^ 2 - r ^ 2)), fun x ⟨⟨ht, hcone⟩, hpl⟩ => ?_⟩
    simp only [Set.mem_setOf_eq] at hpl
    rw [Metric.mem_closedBall, dist_eq_norm]
    set y := x - V
    set t := inner ℝ y a
    set z := y - t • a
    have hpl' : inner ℝ y g = s₀ * (h ^ 2 + r ^ 2) := by
      have : x - (V + s₀ • g) = y - s₀ • g := by simp only [y]; abel
      rw [this, inner_sub_left, real_inner_smul_left, hgg] at hpl
      linarith
    have hyg : inner ℝ y g = h * t + r * inner ℝ z w := by
      have : inner ℝ z w = inner ℝ y w := by
        simp only [z, inner_sub_left, real_inner_smul_left, haw]; ring
      rw [this]
      simp only [g, inner_add_right, real_inner_smul_right]
      rfl
    have hI : -‖z‖ ≤ inner ℝ z w := by
      have := abs_real_inner_le_norm z w
      rw [hw, mul_one] at this
      linarith [neg_abs_le (inner ℝ z w)]
    have hzt : r * t = h * ‖z‖ := hcone
    have htb : t * (h ^ 2 - r ^ 2) ≤ h * s₀ * (h ^ 2 + r ^ 2) := by
      have e : h * t + r * inner ℝ z w = s₀ * (h ^ 2 + r ^ 2) := by rw [← hyg, hpl']
      have e2 : h * (h * t + r * inner ℝ z w) = h * (s₀ * (h ^ 2 + r ^ 2)) := by rw [e]
      have e3 : r * (r * t) = r * (h * ‖z‖) := by rw [hzt]
      have i1 : h * (r * (-‖z‖)) ≤ h * (r * inner ℝ z w) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI hr.le) hh.le
      nlinarith [e2, e3, i1]
    have hz : ‖z‖ ≤ t := by nlinarith [norm_nonneg z]
    have hy : ‖y‖ ≤ 2 * t := by
      have : y = t • a + z := by simp only [z]; abel
      rw [this]
      calc ‖t • a + z‖ ≤ ‖t • a‖ + ‖z‖ := norm_add_le _ _
        _ = t + ‖z‖ := by rw [norm_smul, ha, Real.norm_eq_abs, abs_of_nonneg ht, mul_one]
        _ ≤ 2 * t := by linarith
    have hd : 0 < h ^ 2 - r ^ 2 := by nlinarith
    have : t ≤ h * s₀ * (h ^ 2 + r ^ 2) / (h ^ 2 - r ^ 2) := by rw [le_div_iff₀ hd]; exact htb
    linarith

/-- hero-definitions-95. "... the sections of the cylinder are partly parallelograms, partly sections of
acute-angled cones." A plane parallel to the axis that passes within the solid cylinder cuts it in a
parallelogram; a plane neither parallel nor at right angles to the axis that cuts every side of the cylinder
between the bases cuts its surface in a curve congruent to a section of an acute-angled cone (by a plane at right
angles to a generator). -/
def c24 : Prop :=
  ∀ (O a : Ha.E3) (r H : ℝ), ‖a‖ = 1 → 0 < r → 0 < H →
    (∀ S : AffineSubspace ℝ Ha.E3, Module.finrank ℝ S.direction = 2 → a ∈ S.direction →
        (∃ x ∈ S, ‖(x - O) - (inner ℝ (x - O) a) • a‖ < r) →
        ∃ A B D : Ha.E3, AffineIndependent ℝ ![A, B, D] ∧
          Ha.solidCyl O a r H ∩ S = convexHull ℝ {A, B, B + (D - A), D}) ∧
    (∀ S : AffineSubspace ℝ Ha.E3, Module.finrank ℝ S.direction = 2 → a ∉ S.direction →
        (∃ y ∈ S.direction, inner ℝ y a ≠ 0) →
        (∀ x ∈ S, ‖(x - O) - (inner ℝ (x - O) a) • a‖ = r → 0 < inner ℝ (x - O) a ∧ inner ℝ (x - O) a < H) →
        ∃ (V a' w : Ha.E3) (h r' s₀ : ℝ), ‖a'‖ = 1 ∧ ‖w‖ = 1 ∧ inner ℝ a' w = 0 ∧ 0 < r' ∧ r' < h ∧ 0 < s₀ ∧
          ∃ φ : Ha.E3 ≃ᵢ Ha.E3, φ '' (Ha.latCyl O a r H ∩ S) =
            Ha.coneSurf V a' h r' ∩ {x | inner ℝ (x - (V + s₀ • (h • a' + r' • w))) (h • a' + r' • w) = 0})

end OldestOpen.Listed.r3u46
