import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u19, half b: Apollonius, *Conics* II.14–36

Definitions and conventions (R15; the rules do not fix these).
* The plane is `Pt` (`OldestOpen.Euclid.Basic`). `u`, `v` are linearly independent vectors, so every point is
  `O + x u + y v` for unique `x`, `y`; conics are affine images of the standard curves, and every hyperbola, ellipse
  (circle included) and parabola of the plane is of the stated form.
* A hyperbola (one "section") with centre `O` and asymptotes along `u`, `v`: `hyp O u v = {O + t u + t⁻¹ v | t > 0}`;
  the region within it `hypIn O u v`; its asymptotes are the lines `Ln O u`, `Ln O v`, and "the angle containing the
  section" is the open angle `sector O u v`. The opposite section is `hyp O (-u) (-v)`; the conjugate opposite
  sections (I def. "conjugate") are `hyp O u (-v)` and `hyp O (-u) v`, the sections "adjacent" (deinceps positae) to
  `hyp O u v`. In II.15 and II.17 the sections are given by a diameter as in II.1: `sec O a b` has centre `O`, end of
  the diameter `O + a`, conjugate semi-diameter `b` (whose square is a quarter of the figure); its asymptotes, as
  constructed in II.1, are the lines from `O` through `O + a ± b` (`asymp`). The opposite section is `sec O (-a) (-b)`
  and the conjugate ones are `sec O b a`, `sec O (-b) (-a)`. (`sec O a b = hyp O ((a+b)/2) ((a-b)/2)`.)
* Ellipse `ell O u v = {O + cos θ u + sin θ v}` with region `ellIn`; parabola `parab O u v = {O + t u + t² v}` with
  region `parabIn`; a "section of a cone" (`ConicSection`) is any of the three (one hyperbola).
* Touching (I def.): a line through `B` along `τ ≠ 0` touches the section at `B` when `B` is on it and the line, produced
  either way, never falls within (`Touches`). "Meeting and produced both ways falls outside" (II.18, II.33) covers
  tangents and chords alike: the line meets the section and, far enough out both ways, is neither on it nor within
  it (`FarOut`; II.33's proof applies it to a line cutting the section).
* Diameter (I def. 4): a line bisecting all the chords parallel to some line, chords in that direction existing
  (`IsDiam`); where a proposition concludes that a line is a diameter, it is also drawn from the curve, i.e. meets
  it (`CurveDiam`), and a diameter of the opposites (II.34, II.36) is a transverse diameter (I def. 10, `TransDiam`):
  it cuts both sections and bisects the chords of either parallel to some line, such chords existing in each.
* II.15, II.17: "common asymptotes" holds whatever diameter each section is given by (`sec_rigid'`: a hyperbola
  determines its asymptote lines). Conjugate diameters
  (II.20): each bisects the chords parallel to the other, of their own pair of sections.
* Distance of a point from a line: the infimum of its distances to the points of the line (`lineDist`).
* "Same side" (II.27, II.31): the segment joining the points does not meet the line (`SameSide`). II.27: the meeting
  point lies on the same side as the chord of contact of the line through the centre parallel to it; II.31: on the
  same side of the chord of contact as the centre.
* Points of a section are ordered along it by their parameter (II.24, II.25: "contained by" = strictly between).
* II.14 corollary (`c27`): "lines not meeting the section" in the angle clause are read as lines through the centre
  `A` (R8: through any point, the parallels to the asymptotes would contain an equal angle).
-/

namespace OldestOpen.Listed.r3u19

open OldestOpen.Euclid (Pt)

namespace Hb

lemma coords_eq {u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b c d : ℝ}
    (e : a • u + b • v = c • u + d • v) : a = c ∧ b = d := by
  rw [LinearIndependent.pair_iff] at h
  have := h (a - c) (b - d) (by rw [sub_smul, sub_smul]; rw [← sub_eq_zero] at e; rw [← e]; abel)
  constructor <;> linarith [this.1, this.2]

lemma exists_coords {u v : Pt} (h : LinearIndependent ℝ ![u, v]) (O X : Pt) :
    ∃ x y : ℝ, X = O + x • u + y • v := by
  have hs : Submodule.span ℝ (Set.range ![u, v]) = ⊤ :=
    h.span_eq_top_of_card_eq_finrank (by simp)
  have hm : X - O ∈ Submodule.span ℝ (Set.range ![u, v]) := by rw [hs]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c 0, c 1, ?_⟩
  simp [Fin.sum_univ_two] at hc
  rw [add_assoc, hc]; abel

/-- The straight line through `P` with direction `d`. -/
def Ln (P d : Pt) : Set Pt := {X | ∃ s : ℝ, X = P + s • d}

/-- The distance of `X` from the line through `P` with direction `d` (the least distance to its points). -/
noncomputable def lineDist (X P d : Pt) : ℝ := ⨅ s : ℝ, dist X (P + s • d)

/-- One hyperbola (a single section) with centre `O` and asymptotes along `u`, `v`. -/
def hyp (O u v : Pt) : Set Pt := {X | ∃ t : ℝ, 0 < t ∧ X = O + t • u + t⁻¹ • v}

/-- The region within that hyperbola. -/
def hypIn (O u v : Pt) : Set Pt := {X | ∃ x y : ℝ, X = O + x • u + y • v ∧ 0 < x ∧ 1 < x * y}

/-- The open angle at `O` between the rays along `u` and `v`. -/
def sector (O u v : Pt) : Set Pt := {X | ∃ x y : ℝ, X = O + x • u + y • v ∧ 0 < x ∧ 0 < y}

/-- Hyperbola with centre `O`, end of a diameter `O + a`, conjugate semi-diameter `b` (Apollonius' setting of II.1). -/
def sec (O a b : Pt) : Set Pt := {X | ∃ t : ℝ, X = O + Real.cosh t • a + Real.sinh t • b}

/-- The asymptotes of `sec O a b` as constructed in II.1: the lines from the centre through `O + a ± b`. -/
def asymp (O a b : Pt) : Set (Set Pt) := {Ln O (a + b), Ln O (a - b)}

/-- The ellipse (circle included) `{O + cos θ u + sin θ v}` and the region within it. -/
def ell (O u v : Pt) : Set Pt := {X | ∃ θ : ℝ, X = O + Real.cos θ • u + Real.sin θ • v}
def ellIn (O u v : Pt) : Set Pt := {X | ∃ x y : ℝ, X = O + x • u + y • v ∧ x ^ 2 + y ^ 2 < 1}

/-- The parabola `{O + t u + t² v}` and the region within it. -/
def parab (O u v : Pt) : Set Pt := {X | ∃ t : ℝ, X = O + t • u + t ^ 2 • v}
def parabIn (O u v : Pt) : Set Pt := {X | ∃ t s : ℝ, X = O + t • u + s • v ∧ t ^ 2 < s}

/-- `K` is a section of a cone (ellipse or circle, parabola, one hyperbola) and `I` the region within it. -/
def ConicSection (K I : Set Pt) : Prop :=
  ∃ O u v : Pt, LinearIndependent ℝ ![u, v] ∧
    ((K = ell O u v ∧ I = ellIn O u v) ∨ (K = parab O u v ∧ I = parabIn O u v) ∨
      (K = hyp O u v ∧ I = hypIn O u v))

/-- The line through `B` with direction `τ` touches `K` at `B`: it meets it there and, produced either way,
does not fall within. -/
def Touches (K I : Set Pt) (B τ : Pt) : Prop := B ∈ K ∧ τ ≠ 0 ∧ ∀ s : ℝ, B + s • τ ∉ I

/-- The line `L` bisects every chord of `S` parallel to `w`. -/
def Bisects (S L : Set Pt) (w : Pt) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → (∃ k : ℝ, Y - X = k • w) → midpoint ℝ X Y ∈ L

/-- Diameter (I def. 4): a straight line bisecting all the chords of `S` parallel to some line (along which
chords exist). -/
def IsDiam (S L : Set Pt) : Prop :=
  ∃ P d w : Pt, d ≠ 0 ∧ L = Ln P d ∧ w ≠ 0 ∧
    (∃ X ∈ S, ∃ Y ∈ S, X ≠ Y ∧ ∃ k : ℝ, Y - X = k • w) ∧ Bisects S L w

/-- `P`, `Q` lie on the same side of the line `L`: neither on it and the segment between them misses it. -/
def SameSide (L : Set Pt) (P Q : Pt) : Prop :=
  P ∉ L ∧ Q ∉ L ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → P + s • (Q - P) ∉ L

/-- `x` lies strictly between `a` and `b`. -/
def btw (x a b : ℝ) : Prop := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

/-- The line meets `K` either touching it or cutting it in two points. -/
def MeetsTC (K I : Set Pt) (P d : Pt) : Prop :=
  d ≠ 0 ∧ ((∃ X, X ∈ Ln P d ∧ Touches K I X d) ∨
    ∃ X Y, X ≠ Y ∧ X ∈ K ∧ Y ∈ K ∧ X ∈ Ln P d ∧ Y ∈ Ln P d)

lemma coords_eq' {O u v : Pt} (h : LinearIndependent ℝ ![u, v]) {a b c d : ℝ}
    (e : O + a • u + b • v = O + c • u + d • v) : a = c ∧ b = d := by
  rw [add_assoc, add_assoc] at e
  exact coords_eq h (add_left_cancel e)

lemma Ln_neg (P d : Pt) : Ln P (-d) = Ln P d := by
  ext X; constructor <;> rintro ⟨s, rfl⟩ <;> exact ⟨-s, by simp [neg_smul, smul_neg]⟩

lemma mem_Ln {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y p₁ p₂ d₁ d₂ : ℝ} :
    O + x • u + y • v ∈ Ln (O + p₁ • u + p₂ • v) (d₁ • u + d₂ • v) ↔
      ∃ s : ℝ, x = p₁ + s * d₁ ∧ y = p₂ + s * d₂ := by
  constructor
  · rintro ⟨s, h⟩
    exact ⟨s, coords_eq' hLI (h.trans (show O + p₁ • u + p₂ • v + s • (d₁ • u + d₂ • v) =
      O + (p₁ + s * d₁) • u + (p₂ + s * d₂) • v by module))⟩
  · rintro ⟨s, rfl, rfl⟩; exact ⟨s, by module⟩

lemma mem_hyp_pp {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    O + x • u + y • v ∈ hyp O u v ↔ 0 < x ∧ x * y = 1 := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨rfl, rfl⟩ := coords_eq' hLI h
    exact ⟨ht, mul_inv_cancel₀ ht.ne'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x, h1, by rw [inv_eq_of_mul_eq_one_right h2]⟩

lemma mem_hyp_pn {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    O + x • u + y • v ∈ hyp O u (-v) ↔ 0 < x ∧ x * y = -1 := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨rfl, rfl⟩ := coords_eq' hLI (h.trans (show O + t • u + t⁻¹ • -v = O + t • u + (-t⁻¹) • v by module))
    exact ⟨ht, by rw [mul_neg, mul_inv_cancel₀ ht.ne']⟩
  · rintro ⟨h1, h2⟩
    have : x⁻¹ = -y := inv_eq_of_mul_eq_one_right (by linear_combination -h2)
    exact ⟨x, h1, by rw [this]; module⟩

lemma mem_hyp_np {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    O + x • u + y • v ∈ hyp O (-u) v ↔ x < 0 ∧ x * y = -1 := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨rfl, rfl⟩ := coords_eq' hLI (h.trans (show O + t • -u + t⁻¹ • v = O + (-t) • u + t⁻¹ • v by module))
    exact ⟨by linarith, by rw [neg_mul, mul_inv_cancel₀ ht.ne']⟩
  · rintro ⟨h1, h2⟩
    have : (-x)⁻¹ = y := inv_eq_of_mul_eq_one_right (by linear_combination -h2)
    exact ⟨-x, by linarith, by rw [this]; module⟩

lemma mem_hyp_nn {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    O + x • u + y • v ∈ hyp O (-u) (-v) ↔ x < 0 ∧ x * y = 1 := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨rfl, rfl⟩ := coords_eq' hLI
      (h.trans (show O + t • -u + t⁻¹ • -v = O + (-t) • u + (-t⁻¹) • v by module))
    exact ⟨by linarith, by rw [neg_mul_neg, mul_inv_cancel₀ ht.ne']⟩
  · rintro ⟨h1, h2⟩
    have : (-x)⁻¹ = -y := inv_eq_of_mul_eq_one_right (by linear_combination h2)
    exact ⟨-x, by linarith, by rw [this]; module⟩

lemma mem_hypIn {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    O + x • u + y • v ∈ hypIn O u v ↔ 0 < x ∧ 1 < x * y := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    obtain ⟨rfl, rfl⟩ := coords_eq' hLI h
    exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨x, y, rfl, h1, h2⟩

lemma mem_sector_pp {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    O + x • u + y • v ∈ sector O u v ↔ 0 < x ∧ 0 < y := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    obtain ⟨rfl, rfl⟩ := coords_eq' hLI h
    exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨x, y, rfl, h1, h2⟩

lemma mem_sector_pn {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    O + x • u + y • v ∈ sector O u (-v) ↔ 0 < x ∧ y < 0 := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    obtain ⟨rfl, rfl⟩ := coords_eq' hLI (h.trans (show O + a • u + b • -v = O + a • u + (-b) • v by module))
    exact ⟨ha, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨x, -y, by module, h1, by linarith⟩

lemma mem_sector_np {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    O + x • u + y • v ∈ sector O (-u) v ↔ x < 0 ∧ 0 < y := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    obtain ⟨rfl, rfl⟩ := coords_eq' hLI (h.trans (show O + a • -u + b • v = O + (-a) • u + b • v by module))
    exact ⟨by linarith, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨-x, y, by module, by linarith, h2⟩

lemma mem_sector_nn {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    O + x • u + y • v ∈ sector O (-u) (-v) ↔ x < 0 ∧ y < 0 := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    obtain ⟨rfl, rfl⟩ := coords_eq' hLI
      (h.trans (show O + a • -u + b • -v = O + (-a) • u + (-b) • v by module))
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨-x, -y, by module, by linarith, by linarith⟩

/-- A tangent to `hyp O u v` touches at `O + t u + t⁻¹ v` along `t u - t⁻¹ v`. -/
lemma touch_hyp {O u v B τ : Pt} (hLI : LinearIndependent ℝ ![u, v])
    (h : Touches (hyp O u v) (hypIn O u v) B τ) :
    ∃ t c : ℝ, 0 < t ∧ c ≠ 0 ∧ B = O + t • u + t⁻¹ • v ∧ τ = (c * t) • u + (-(c * t⁻¹)) • v := by
  obtain ⟨⟨t, ht, rfl⟩, hτ, hs⟩ := h
  obtain ⟨p, q, hpq⟩ := exists_coords hLI 0 τ
  rw [zero_add] at hpq
  subst hpq
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have key : t * q + p * t⁻¹ = 0 := by
    by_contra hα
    set α := t * q + p * t⁻¹ with hαdef
    have hD : 0 < 2 * (t + t * |p * q| + |α * p| + 1) := by positivity
    set k := t / (2 * (t + t * |p * q| + |α * p| + 1)) with hkdef
    have hk : 0 < k := by positivity
    have hk2 : 2 * k * t + 2 * k * (t * |p * q|) + 2 * k * |α * p| + 2 * k = t := by
      rw [hkdef]; field_simp
    have e1 := mul_nonneg hk.le (mul_nonneg ht.le (abs_nonneg (p * q)))
    have e2 := mul_pos hk ht
    have e3 : k * |α * p| < t / 2 := by nlinarith
    have e4 : k * |p * q| < 1 / 2 := by
      have h7 : 2 * k * (t * |p * q|) < t := by nlinarith [abs_nonneg (α * p)]
      by_contra hc; push Not at hc; nlinarith [mul_le_mul_of_nonneg_left hc ht.le]
    have e5 : -(k * |α * p|) ≤ k * (α * p) := by nlinarith [neg_abs_le (α * p)]
    have e6 : -(k * |p * q|) ≤ k * (p * q) := by nlinarith [neg_abs_le (p * q)]
    have hα2 : 0 < α ^ 2 := by positivity
    apply hs (α * k)
    refine (mem_hypIn hLI).2 ⟨?_, ?_⟩ |> fun h => by
      have : O + t • u + t⁻¹ • v + (α * k) • (p • u + q • v) =
          O + (t + α * k * p) • u + (t⁻¹ + α * k * q) • v := by module
      rw [this]; exact h
    · nlinarith
    · have : (t + α * k * p) * (t⁻¹ + α * k * q) = 1 + k * α ^ 2 * (1 + k * (p * q)) := by
        rw [hαdef]; field_simp; ring
      rw [this]; nlinarith [mul_pos hk hα2]
  have hq : q = -(p * t⁻¹ * t⁻¹) := by
    have : t * q = -(p * t⁻¹) := by linarith
    field_simp at this ⊢; linarith
  refine ⟨t, p * t⁻¹, ht, ?_, rfl, ?_⟩
  · intro h0
    apply hτ
    have hp : p = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h (inv_ne_zero ht.ne')
    rw [hq, hp]; simp
  · rw [hq, show p * t⁻¹ * t = p by field_simp]

/-- A quadratic with three distinct roots vanishes identically. -/
lemma three_roots {a b c s₁ s₂ s₃ : ℝ} (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (e₁ : a * s₁ ^ 2 + b * s₁ + c = 0) (e₂ : a * s₂ ^ 2 + b * s₂ + c = 0) (e₃ : a * s₃ ^ 2 + b * s₃ + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have f₁ : a * (s₁ + s₂) + b = 0 := by
    have : (s₁ - s₂) * (a * (s₁ + s₂) + b) = 0 := by linear_combination e₁ - e₂
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h12)
  have f₂ : a * (s₁ + s₃) + b = 0 := by
    have : (s₁ - s₃) * (a * (s₁ + s₃) + b) = 0 := by linear_combination e₁ - e₃
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h13)
  have ha : a = 0 := by
    have : (s₂ - s₃) * a = 0 := by linear_combination f₁ - f₂
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h23)
  subst ha
  have hb : b = 0 := by linarith
  subst hb
  exact ⟨rfl, rfl, by simpa using e₁⟩

lemma on_tan {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {t c x y : ℝ} (hc : c ≠ 0) :
    O + x • u + y • v ∈ Ln (O + t • u + t⁻¹ • v) ((c * t) • u + (-(c * t⁻¹)) • v) ↔
      ∃ r : ℝ, x = t * (1 + r) ∧ y = t⁻¹ * (1 - r) := by
  rw [mem_Ln hLI]; constructor
  · rintro ⟨s, rfl, rfl⟩; exact ⟨s * c, by ring, by ring⟩
  · rintro ⟨r, rfl, rfl⟩; exact ⟨r / c, by field_simp <;> ring, by field_simp <;> ring⟩

/-- A line (direction not zero) meets `x y = 1` in at most two points. -/
lemma two_roots {p₁ p₂ d₁ d₂ s₁ s₂ s₃ : ℝ} (hd : ¬ (d₁ = 0 ∧ d₂ = 0)) (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃)
    (h23 : s₂ ≠ s₃) (e₁ : (p₁ + s₁ * d₁) * (p₂ + s₁ * d₂) = 1) (e₂ : (p₁ + s₂ * d₁) * (p₂ + s₂ * d₂) = 1)
    (e₃ : (p₁ + s₃ * d₁) * (p₂ + s₃ * d₂) = 1) : False := by
  obtain ⟨ha, hb, hc⟩ := three_roots (a := d₁ * d₂) (b := p₁ * d₂ + p₂ * d₁) (c := p₁ * p₂ - 1) h12 h13 h23
    (by linear_combination e₁) (by linear_combination e₂) (by linear_combination e₃)
  apply hd
  rcases mul_eq_zero.1 ha with h | h
  · subst h
    have hp : p₁ ≠ 0 := by rintro rfl; simp at hc
    exact ⟨rfl, (mul_eq_zero.1 (by simpa using hb)).resolve_left hp⟩
  · subst h
    have hp : p₂ ≠ 0 := by rintro rfl; simp at hc
    exact ⟨(mul_eq_zero.1 (by simpa using hb)).resolve_left hp, rfl⟩

lemma LI_pn {u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) : LinearIndependent ℝ ![u, -v] := by
  rw [LinearIndependent.pair_iff] at hLI ⊢
  intro s t h
  have := hLI s (-t) (by rw [show s • u + (-t) • v = s • u + t • -v by module]; exact h)
  exact ⟨this.1, by linarith [this.2]⟩

lemma LI_np {u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) : LinearIndependent ℝ ![-u, v] := by
  rw [LinearIndependent.pair_iff] at hLI ⊢
  intro s t h
  have := hLI (-s) t (by rw [show (-s) • u + t • v = s • -u + t • v by module]; exact h)
  exact ⟨by linarith [this.1], this.2⟩

lemma midpoint_coords (O u v : Pt) (x₁ y₁ x₂ y₂ : ℝ) :
    midpoint ℝ (O + x₁ • u + y₁ • v) (O + x₂ • u + y₂ • v) = O + ((x₁ + x₂) / 2) • u + ((y₁ + y₂) / 2) • v := by
  rw [midpoint_eq_smul_add]; simp only [invOf_eq_inv]; module

lemma diff_coords {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x₁ y₁ x₂ y₂ a b : ℝ}
    (h : (O + x₂ • u + y₂ • v) - (O + x₁ • u + y₁ • v) = a • u + b • v) : x₂ = x₁ + a ∧ y₂ = y₁ + b := by
  apply coords_eq' hLI
  rw [show O + (x₁ + a) • u + (y₁ + b) • v = (O + x₁ • u + y₁ • v) + (a • u + b • v) by module, ← h]
  abel

lemma mem_AA {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    O + x • u + y • v ∈ hyp O u v ∪ hyp O (-u) (-v) ↔ x * y = 1 := by
  constructor
  · rintro (h | h)
    · exact ((mem_hyp_pp hLI).1 h).2
    · exact ((mem_hyp_nn hLI).1 h).2
  · intro h
    rcases lt_trichotomy x 0 with hx | hx | hx
    · exact Or.inr ((mem_hyp_nn hLI).2 ⟨hx, h⟩)
    · subst hx; simp at h
    · exact Or.inl ((mem_hyp_pp hLI).2 ⟨hx, h⟩)

lemma mem_CC {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    O + x • u + y • v ∈ hyp O u (-v) ∪ hyp O (-u) v ↔ x * y = -1 := by
  constructor
  · rintro (h | h)
    · exact ((mem_hyp_pn hLI).1 h).2
    · exact ((mem_hyp_np hLI).1 h).2
  · intro h
    rcases lt_trichotomy x 0 with hx | hx | hx
    · exact Or.inr ((mem_hyp_np hLI).2 ⟨hx, h⟩)
    · subst hx; simp at h
    · exact Or.inl ((mem_hyp_pn hLI).2 ⟨hx, h⟩)

/-- The tangent at the end `D` of the line from the centre parallel to the tangent at `B`. -/
lemma conj_tan {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {t c : ℝ} (ht : 0 < t) {D σ : Pt}
    (hD : Touches (hyp O u (-v)) (hypIn O u (-v)) D σ ∨ Touches (hyp O (-u) v) (hypIn O (-u) v) D σ)
    (hDl : D ∈ Ln O ((c * t) • u + (-(c * t⁻¹)) • v)) :
    ∃ ε c' : ℝ, (ε = 1 ∨ ε = -1) ∧ c' ≠ 0 ∧ D = O + (ε * t) • u + (-(ε * t⁻¹)) • v ∧
      σ = (ε * c' * t) • u + (ε * c' * t⁻¹) • v := by
  obtain ⟨s, hs⟩ := hDl
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hs' : D = O + (s * c * t) • u + (-(s * c * t⁻¹)) • v := hs.trans (by module)
  rcases hD with h | h
  · obtain ⟨t', c', ht', hc', rfl, rfl⟩ := touch_hyp (LI_pn hLI) h
    obtain ⟨e1, e2⟩ := coords_eq' hLI
      ((show O + t' • u + t'⁻¹ • -v = O + t' • u + (-t'⁻¹) • v by module).symm.trans hs')
    have h1 : t' * t'⁻¹ = 1 := mul_inv_cancel₀ ht'.ne'
    have e2' : t'⁻¹ = s * c * t⁻¹ := by linarith
    rw [e2', e1] at h1
    have hr : (s * c) ^ 2 = 1 := by linear_combination h1 - (s * c) ^ 2 * htt
    have hp : 0 < s * c := (pos_iff_pos_of_mul_pos (e1 ▸ ht')).2 ht
    have hsc : s * c = 1 := by
      have : (s * c - 1) * (s * c + 1) = 0 := by linear_combination hr
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have : t' = t := by rw [e1, hsc, one_mul]
    subst this
    exact ⟨1, c', Or.inl rfl, hc', by module, by module⟩
  · obtain ⟨t', c', ht', hc', rfl, rfl⟩ := touch_hyp (LI_np hLI) h
    obtain ⟨e1, e2⟩ := coords_eq' hLI
      ((show O + t' • -u + t'⁻¹ • v = O + (-t') • u + t'⁻¹ • v by module).symm.trans hs')
    have h1 : t' * t'⁻¹ = 1 := mul_inv_cancel₀ ht'.ne'
    have e1' : t' = -(s * c * t) := by linarith
    rw [e2, e1'] at h1
    have hr : (s * c) ^ 2 = 1 := by linear_combination h1 - (s * c) ^ 2 * htt
    have hp : 0 < -(s * c) := by
      have : 0 < -(s * c) * t := by linarith [e1' ▸ ht']
      exact (pos_iff_pos_of_mul_pos this).2 ht
    have hsc : s * c = -1 := by
      have : (s * c - 1) * (s * c + 1) = 0 := by linear_combination hr
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have : t' = t := by rw [e1', hsc]; ring
    subst this
    exact ⟨-1, c', Or.inr rfl, hc', by module, by module⟩

lemma LI_nn {u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) : LinearIndependent ℝ ![-u, -v] := by
  rw [LinearIndependent.pair_iff] at hLI ⊢
  intro s t h
  have := hLI (-s) (-t) (by rw [show (-s) • u + (-t) • v = s • -u + t • -v by module]; exact h)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma btw_comm {x a b : ℝ} : btw x a b ↔ btw x b a := by unfold btw; tauto

lemma noint_core {a b c d x : ℝ} (hab : a < b) (hcd : c < d) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d)
    (h1 : ¬ btw c a b) (h3 : ¬ btw a c d)
    (hf : (x - a) * (x - b) ≤ 0) (hg : (x - c) * (x - d) ≤ 0) : False := by
  have xa : a ≤ x := by by_contra h; push Not at h; nlinarith
  have xb : x ≤ b := by by_contra h; push Not at h; nlinarith
  have xc : c ≤ x := by by_contra h; push Not at h; nlinarith
  have xd : x ≤ d := by by_contra h; push Not at h; nlinarith
  rcases lt_or_gt_of_ne hac with h | h
  · exact h1 (Or.inl ⟨h, lt_of_le_of_ne (by linarith) hbc.symm⟩)
  · exact h3 (Or.inl ⟨h, lt_of_le_of_ne (by linarith) had⟩)

/-- Two closed intervals whose ends are distinct and do not separate one another are disjoint. -/
lemma noint {a b c d x : ℝ} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (h1 : ¬ btw c a b) (h2 : ¬ btw d a b) (h3 : ¬ btw a c d) (h4 : ¬ btw b c d)
    (hf : (x - a) * (x - b) ≤ 0) (hg : (x - c) * (x - d) ≤ 0) : False := by
  have hf' : (x - b) * (x - a) ≤ 0 := by linarith [mul_comm (x - a) (x - b)]
  have hg' : (x - d) * (x - c) ≤ 0 := by linarith [mul_comm (x - c) (x - d)]
  rcases lt_or_gt_of_ne hab with p | p <;> rcases lt_or_gt_of_ne hcd with q | q
  · exact noint_core p q hac hbc had h1 h3 hf hg
  · exact noint_core p q had hbd hac h2 (fun h => h3 (btw_comm.1 h)) hf hg'
  · exact noint_core p q hbc hac hbd (fun h => h1 (btw_comm.1 h)) h4 hf' hg
  · exact noint_core p q hbd had hbc (fun h => h2 (btw_comm.1 h)) (fun h => h4 (btw_comm.1 h)) hf' hg'

lemma mem_parab {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    O + x • u + y • v ∈ parab O u v ↔ y = x ^ 2 := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨rfl, rfl⟩ := coords_eq' hLI h
    rfl
  · intro h; exact ⟨x, by rw [h]⟩

lemma mem_parabIn {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    O + x • u + y • v ∈ parabIn O u v ↔ x ^ 2 < y := by
  constructor
  · rintro ⟨t, s, h, hlt⟩
    obtain ⟨rfl, rfl⟩ := coords_eq' hLI h
    exact hlt
  · intro h; exact ⟨x, y, rfl, h⟩

/-- Abscissa of the meeting point of the chords of `x y = 1` through `a, b` and through `c, d`. -/
noncomputable def x38 (a b c d : ℝ) : ℝ := (c * d * (a + b) - a * b * (c + d)) / (c * d - a * b)

def P38 (a b c d : ℝ) : Prop :=
  0 < x38 a b c d ∧ x38 a b c d < a + b ∧ x38 a b c d < c + d ∧
    0 < (x38 a b c d - a) * (x38 a b c d - b) ∧ 0 < (x38 a b c d - c) * (x38 a b c d - d)

lemma P38_core {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) : P38 a b c d := by
  have hD : 0 < c * d - a * b := by nlinarith
  have e1 : b < x38 a b c d := by
    rw [x38, lt_div_iff₀ hD]
    have : c * d * (a + b) - a * b * (c + d) - b * (c * d - a * b) = a * ((c - b) * (d - b)) := by ring
    nlinarith [mul_pos ha (mul_pos (sub_pos.2 hbc) (sub_pos.2 (hbc.trans hcd)))]
  have e2 : x38 a b c d < c := by
    rw [x38, div_lt_iff₀ hD]
    have : c * (c * d - a * b) - (c * d * (a + b) - a * b * (c + d)) = d * ((c - a) * (c - b)) := by ring
    nlinarith [mul_pos (ha.trans (hab.trans (hbc.trans hcd))) (mul_pos (sub_pos.2 (hab.trans hbc)) (sub_pos.2 hbc))]
  have e3 : x38 a b c d < a + b := by
    rw [x38, div_lt_iff₀ hD]
    have : (a + b) * (c * d - a * b) - (c * d * (a + b) - a * b * (c + d)) = a * b * (c + d - a - b) := by ring
    nlinarith [mul_pos (mul_pos ha (ha.trans hab)) (show 0 < c + d - a - b by linarith)]
  refine ⟨by linarith, e3, by linarith, mul_pos (by linarith) (by linarith),
    mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩

lemma P38_swap1 {a b c d : ℝ} (h : P38 b a c d) : P38 a b c d := by
  have e : x38 b a c d = x38 a b c d := by simp only [x38]; ring_nf
  unfold P38 at *; rw [e] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, by linarith, h3, by linarith [mul_comm (x38 a b c d - a) (x38 a b c d - b)], h5⟩

lemma P38_swap2 {a b c d : ℝ} (h : P38 a b d c) : P38 a b c d := by
  have e : x38 a b d c = x38 a b c d := by simp only [x38]; ring_nf
  unfold P38 at *; rw [e] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, by linarith, h4, by linarith [mul_comm (x38 a b c d - c) (x38 a b c d - d)]⟩

lemma P38_swap3 {a b c d : ℝ} (h : P38 c d a b) : P38 a b c d := by
  have e : x38 c d a b = x38 a b c d := by
    simp only [x38]
    rw [show a * b * (c + d) - c * d * (a + b) = -(c * d * (a + b) - a * b * (c + d)) by ring,
      show a * b - c * d = -(c * d - a * b) by ring, neg_div_neg_eq]
  unfold P38 at *; rw [e] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h3, h2, h5, h4⟩

lemma P38_all {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (h1 : ¬ btw c a b) (h2 : ¬ btw d a b)
    (h3 : ¬ btw a c d) (h4 : ¬ btw b c d) : P38 a b c d := by
  -- reduce to `a < b`, `c < d`, then to the first interval lying before the second
  have key : ∀ a b c d : ℝ, 0 < a → 0 < c → a < b → c < d → a ≠ c → b ≠ c → a ≠ d →
      ¬ btw c a b → ¬ btw a c d → P38 a b c d := by
    intro a b c d ha hc hab hcd hac hbc had h1 h3
    rcases lt_or_gt_of_ne hac with h | h
    · have : b < c := lt_of_le_of_ne (by by_contra hh; push Not at hh; exact h1 (Or.inl ⟨h, hh⟩)) hbc
      exact P38_core ha hab this hcd
    · have : d < a := lt_of_le_of_ne (by by_contra hh; push Not at hh; exact h3 (Or.inl ⟨h, hh⟩)) had.symm
      exact P38_swap3 (P38_core hc hcd this hab)
  rcases lt_or_gt_of_ne hab with p | p <;> rcases lt_or_gt_of_ne hcd with q | q
  · exact key a b c d ha hc p q hac hbc had h1 h3
  · exact P38_swap2 (key a b d c ha hd p q had hbd hac h2 (fun h => h3 (btw_comm.1 h)))
  · exact P38_swap1 (key b a c d hb hc p q hbc hac hbd (fun h => h1 (btw_comm.1 h)) h4)
  · exact P38_swap1 (P38_swap2 (key b a d c hb hd p q hbd had hbc (fun h => h2 (btw_comm.1 h))
      (fun h => h4 (btw_comm.1 h))))

/-- A line touching `hyp O u v` or cutting it twice is `α x + β y = γ` with `α, β, γ > 0`. -/
lemma lineA {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {P d : Pt}
    (h : MeetsTC (hyp O u v) (hypIn O u v) P d) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ ∀ x y : ℝ, O + x • u + y • v ∈ Ln P d → α * x + β * y = γ := by
  obtain ⟨hd, (⟨X, hXl, hT⟩ | ⟨X, Y, hne, hX, hY, hXl, hYl⟩)⟩ := h
  · obtain ⟨t, c, ht, hc, rfl, rfl⟩ := touch_hyp hLI hT
    have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    refine ⟨t⁻¹, t, 2, inv_pos.2 ht, ht, two_pos, ?_⟩
    intro x y hZ
    obtain ⟨s₁, hs₁⟩ := hXl
    obtain ⟨s, hs⟩ := hZ
    have e : O + x • u + y • v = O + (t + (s - s₁) * (c * t)) • u + (t⁻¹ + (s - s₁) * (-(c * t⁻¹))) • v := by
      rw [hs, eq_sub_of_add_eq hs₁.symm]; module
    obtain ⟨rfl, rfl⟩ := coords_eq' hLI e
    linear_combination 2 * htt
  · obtain ⟨p₁, p₂, rfl⟩ := exists_coords hLI O P
    obtain ⟨d₁, d₂, hd'⟩ := exists_coords hLI 0 d
    rw [zero_add] at hd'
    subst hd'
    obtain ⟨a, ha, rfl⟩ := hX
    obtain ⟨b, hb, rfl⟩ := hY
    obtain ⟨s₁, ha1, ha2⟩ := (mem_Ln hLI).1 hXl
    obtain ⟨s₂, hb1, hb2⟩ := (mem_Ln hLI).1 hYl
    have haa : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
    refine ⟨1, a * b, a + b, one_pos, by positivity, by positivity, ?_⟩
    intro x y hZ
    obtain ⟨s, rfl, rfl⟩ := (mem_Ln hLI).1 hZ
    have fa : (p₁ + s₁ * d₁) + a * b * (p₂ + s₁ * d₂) = a + b := by
      linear_combination -ha1 - a * b * ha2 + b * haa
    have fb : (p₁ + s₂ * d₁) + a * b * (p₂ + s₂ * d₂) = a + b := by
      linear_combination -hb1 - a * b * hb2 + a * hbb
    have hs : s₂ - s₁ ≠ 0 := by
      intro h0
      apply hne
      have : s₂ = s₁ := by linarith
      subst this
      have : a = b := by rw [ha1, hb1]
      subst this; rfl
    have hk : d₁ + a * b * d₂ = 0 :=
      (mul_eq_zero.1 (show (s₂ - s₁) * (d₁ + a * b * d₂) = 0 by linear_combination fb - fa)).resolve_left hs
    linear_combination fa + (s - s₁) * hk

/-- Midpoints of chords of `x y = 1` along `(P, -1)` lie on `x = P y`. -/
lemma bisAA {x₁ y₁ x₂ y₂ k w₁ w₂ P : ℝ} (h1 : x₁ * y₁ = 1) (h2 : x₂ * y₂ = 1) (hne : ¬ (x₂ = x₁ ∧ y₂ = y₁))
    (hx : x₂ = x₁ + k * w₁) (hy : y₂ = y₁ + k * w₂) (hw : w₁ + P * w₂ = 0) : x₁ + x₂ = P * (y₁ + y₂) := by
  have hdx : x₂ - x₁ ≠ 0 := by
    intro h0; apply hne
    have hx' : x₂ = x₁ := by linarith
    refine ⟨hx', ?_⟩
    have : x₁ ≠ 0 := by rintro rfl; simp at h1
    rw [hx'] at h2
    exact mul_left_cancel₀ this (h2.trans h1.symm)
  have hq := (mul_eq_zero.1 (show (x₂ - x₁) * (1 - P * y₁ * y₂) = 0 by
    linear_combination hx + P * hy + k * hw - P * y₁ * h2 + P * y₂ * h1)).resolve_left hdx
  linear_combination (x₁ + x₂) * hq + P * y₁ * h2 + P * y₂ * h1

lemma onDiam {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {P x₁ y₁ x₂ y₂ : ℝ} (e1 : x₁ = P * y₁)
    (e2 : x₂ = P * y₂) (hy : y₁ ≠ y₂) (y : ℝ) :
    O + (P * y) • u + y • v ∈ Ln (O + x₁ • u + y₁ • v) ((O + x₂ • u + y₂ • v) - (O + x₁ • u + y₁ • v)) := by
  rw [show (O + x₂ • u + y₂ • v) - (O + x₁ • u + y₁ • v) = (x₂ - x₁) • u + (y₂ - y₁) • v by module, mem_Ln hLI]
  have : y₂ - y₁ ≠ 0 := sub_ne_zero.2 hy.symm
  refine ⟨(y - y₁) / (y₂ - y₁), ?_, by field_simp <;> ring⟩
  rw [e1, e2]; field_simp <;> ring

/-- A line through two distinct points of `x = P y` lies on it. -/
lemma L3 {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {P₀ d : Pt} {P q₁ r₁ q₂ r₂ : ℝ}
    (h1 : O + q₁ • u + r₁ • v ∈ Ln P₀ d) (h2 : O + q₂ • u + r₂ • v ∈ Ln P₀ d) (e1 : q₁ = P * r₁)
    (e2 : q₂ = P * r₂) (hne : ¬ (q₁ = q₂ ∧ r₁ = r₂)) :
    ∀ x y : ℝ, O + x • u + y • v ∈ Ln P₀ d → x = P * y := by
  obtain ⟨p₁, p₂, rfl⟩ := exists_coords hLI O P₀
  obtain ⟨d₁, d₂, hd⟩ := exists_coords hLI 0 d
  rw [zero_add] at hd; subst hd
  obtain ⟨s₁, a1, b1⟩ := (mem_Ln hLI).1 h1
  obtain ⟨s₂, a2, b2⟩ := (mem_Ln hLI).1 h2
  have hs : s₂ - s₁ ≠ 0 := by
    intro h0; apply hne
    have : s₂ = s₁ := by linarith
    subst this; exact ⟨by rw [a1, a2], by rw [b1, b2]⟩
  have hk : d₁ - P * d₂ = 0 := (mul_eq_zero.1 (show (s₂ - s₁) * (d₁ - P * d₂) = 0 by
    linear_combination a1 - a2 + P * (b2 - b1) + e2 - e1)).resolve_left hs
  intro x y h
  obtain ⟨s, rfl, rfl⟩ := (mem_Ln hLI).1 h
  linear_combination -a1 + P * b1 + e1 + (s - s₁) * hk

lemma ell_coords {O u v X : Pt} (h : X ∈ ell O u v) : ∃ x y : ℝ, X = O + x • u + y • v ∧ x ^ 2 + y ^ 2 = 1 := by
  obtain ⟨θ, rfl⟩ := h; exact ⟨_, _, rfl, Real.cos_sq_add_sin_sq θ⟩

/-- A tangent to the ellipse at `(a₁, a₂)` runs along `(-a₂, a₁)`. -/
lemma tan_ell {O u v A τ : Pt} (hLI : LinearIndependent ℝ ![u, v])
    (h : Touches (ell O u v) (ellIn O u v) A τ) :
    ∃ a₁ a₂ l : ℝ, A = O + a₁ • u + a₂ • v ∧ a₁ ^ 2 + a₂ ^ 2 = 1 ∧ l ≠ 0 ∧ τ = (-(l * a₂)) • u + (l * a₁) • v := by
  obtain ⟨hA, hτ, hs⟩ := h
  obtain ⟨a₁, a₂, rfl, ha⟩ := ell_coords hA
  obtain ⟨t₁, t₂, ht⟩ := exists_coords hLI 0 τ
  rw [zero_add] at ht; subst ht
  have hq : 0 < t₁ ^ 2 + t₂ ^ 2 := by
    by_contra hq; push Not at hq; apply hτ
    have h1 : t₁ = 0 := by nlinarith
    have h2 : t₂ = 0 := by nlinarith
    rw [h1, h2]; simp
  have hp : a₁ * t₁ + a₂ * t₂ = 0 := by
    by_contra hp
    obtain ⟨p, hpdef⟩ : ∃ p, p = a₁ * t₁ + a₂ * t₂ := ⟨_, rfl⟩
    obtain ⟨q, hqdef⟩ : ∃ q, q = t₁ ^ 2 + t₂ ^ 2 := ⟨_, rfl⟩
    rw [← hpdef] at hp; rw [← hqdef] at hq
    have hr : p / q * q = p := div_mul_cancel₀ p hq.ne'
    apply hs (-(p / q))
    rw [show O + a₁ • u + a₂ • v + (-(p / q)) • (t₁ • u + t₂ • v) =
      O + (a₁ + -(p / q) * t₁) • u + (a₂ + -(p / q) * t₂) • v by module]
    refine ⟨_, _, rfl, ?_⟩
    have e : (a₁ + -(p / q) * t₁) ^ 2 + (a₂ + -(p / q) * t₂) ^ 2 = 1 - p ^ 2 / q := by
      linear_combination ha + 2 * (p / q) * hpdef - (p / q) ^ 2 * hqdef + (p / q) * hr
    rw [e]
    have : 0 < p ^ 2 / q := div_pos (by positivity) hq
    linarith
  refine ⟨a₁, a₂, t₂ * a₁ - t₁ * a₂, rfl, ha, ?_, ?_⟩
  · intro h0; apply hτ
    have h1 : t₁ = 0 := by linear_combination -a₂ * h0 + a₁ * hp - t₁ * ha
    have h2 : t₂ = 0 := by linear_combination a₁ * h0 + a₂ * hp - t₂ * ha
    rw [h1, h2]; simp
  · have e1 : -((t₂ * a₁ - t₁ * a₂) * a₂) = t₁ := by linear_combination -(a₁ * hp) + t₁ * ha
    have e2 : (t₂ * a₁ - t₁ * a₂) * a₁ = t₂ := by linear_combination -(a₂ * hp) + t₂ * ha
    rw [e1, e2]

lemma mem_ell_imp {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y : ℝ}
    (h : O + x • u + y • v ∈ ell O u v) : x ^ 2 + y ^ 2 = 1 := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨rfl, rfl⟩ := coords_eq' hLI hθ
  exact Real.cos_sq_add_sin_sq θ

lemma loc_ell {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {w₁ w₂ x₁ y₁ x₂ y₂ k : ℝ}
    (h1 : O + x₁ • u + y₁ • v ∈ ell O u v) (h2 : O + x₂ • u + y₂ • v ∈ ell O u v) (hne : ¬ (x₁ = x₂ ∧ y₁ = y₂))
    (hx : x₂ = x₁ + k * w₁) (hy : y₂ = y₁ + k * w₂) : w₁ * (x₁ + x₂) + w₂ * (y₁ + y₂) = 0 := by
  have e1 := mem_ell_imp hLI h1
  have e2 := mem_ell_imp hLI h2
  have hk : k ≠ 0 := by rintro rfl; exact hne ⟨by rw [hx]; ring, by rw [hy]; ring⟩
  exact (mul_eq_zero.1 (show k * (w₁ * (x₁ + x₂) + w₂ * (y₁ + y₂)) = 0 by
    linear_combination e2 - e1 - (x₁ + x₂) * hx - (y₁ + y₂) * hy)).resolve_left hk

lemma loc_parab {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {w₁ w₂ x₁ y₁ x₂ y₂ k : ℝ}
    (h1 : O + x₁ • u + y₁ • v ∈ parab O u v) (h2 : O + x₂ • u + y₂ • v ∈ parab O u v)
    (hne : ¬ (x₁ = x₂ ∧ y₁ = y₂)) (hx : x₂ = x₁ + k * w₁) (hy : y₂ = y₁ + k * w₂) :
    w₁ * (x₁ + x₂) + 0 * (y₁ + y₂) = w₂ ∧ w₁ ≠ 0 := by
  have p1 := (mem_parab hLI).1 h1
  have p2 := (mem_parab hLI).1 h2
  have hk : k ≠ 0 := by rintro rfl; exact hne ⟨by rw [hx]; ring, by rw [hy]; ring⟩
  have e := (mul_eq_zero.1 (show k * (w₁ * (x₁ + x₂) - w₂) = 0 by
    linear_combination hy - p2 + p1 - (x₁ + x₂) * hx)).resolve_left hk
  refine ⟨by linarith, ?_⟩
  rintro rfl
  apply hne
  have : x₂ = x₁ := by rw [hx]; ring
  exact ⟨this.symm, by rw [p1, p2, this]⟩

lemma loc_hyp {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {w₁ w₂ x₁ y₁ x₂ y₂ k : ℝ}
    (h1 : O + x₁ • u + y₁ • v ∈ hyp O u v) (h2 : O + x₂ • u + y₂ • v ∈ hyp O u v) (hne : ¬ (x₁ = x₂ ∧ y₁ = y₂))
    (hx : x₂ = x₁ + k * w₁) (hy : y₂ = y₁ + k * w₂) : w₂ * (x₁ + x₂) + w₁ * (y₁ + y₂) = 0 := by
  have e1 := ((mem_hyp_pp hLI).1 h1).2
  have e2 := ((mem_hyp_pp hLI).1 h2).2
  have hk : k ≠ 0 := by rintro rfl; exact hne ⟨by rw [hx]; ring, by rw [hy]; ring⟩
  exact (mul_eq_zero.1 (show k * (w₂ * (x₁ + x₂) + w₁ * (y₁ + y₂)) = 0 by
    linear_combination 2 * e2 - 2 * e1 - (x₁ + x₂) * hy - (y₁ + y₂) * hx)).resolve_left hk

/-- Through two distinct points of the line `α x + β y = γ`, the straight line contains all its points. -/
lemma lineThru {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {α β γ m₁ m₂ n₁ n₂ z₁ z₂ : ℝ}
    (hab : ¬ (α = 0 ∧ β = 0)) (hm : α * m₁ + β * m₂ = γ) (hn : α * n₁ + β * n₂ = γ) (hz : α * z₁ + β * z₂ = γ)
    (hne : ¬ (m₁ = n₁ ∧ m₂ = n₂)) :
    O + z₁ • u + z₂ • v ∈ Ln (O + m₁ • u + m₂ • v) ((O + n₁ • u + n₂ • v) - (O + m₁ • u + m₂ • v)) := by
  rw [show (O + n₁ • u + n₂ • v) - (O + m₁ • u + m₂ • v) = (n₁ - m₁) • u + (n₂ - m₂) • v by module, mem_Ln hLI]
  have hcr : (n₁ - m₁) * (z₂ - m₂) - (n₂ - m₂) * (z₁ - m₁) = 0 := by
    by_contra hcr; apply hab; constructor
    · exact (mul_eq_zero.1 (show α * ((n₁ - m₁) * (z₂ - m₂) - (n₂ - m₂) * (z₁ - m₁)) = 0 by
        linear_combination (z₂ - m₂) * (hn - hm) - (n₂ - m₂) * (hz - hm))).resolve_right hcr
    · exact (mul_eq_zero.1 (show β * ((n₁ - m₁) * (z₂ - m₂) - (n₂ - m₂) * (z₁ - m₁)) = 0 by
        linear_combination (n₁ - m₁) * (hz - hm) - (z₁ - m₁) * (hn - hm))).resolve_right hcr
  by_cases h1 : n₁ - m₁ = 0
  · have h2 : n₂ - m₂ ≠ 0 := by
      intro h2; exact hne ⟨by linarith, by linarith⟩
    have hz1 : z₁ - m₁ = 0 := by
      rw [h1] at hcr
      exact (mul_eq_zero.1 (show (n₂ - m₂) * (z₁ - m₁) = 0 by linarith)).resolve_left h2
    refine ⟨(z₂ - m₂) / (n₂ - m₂), ?_, ?_⟩
    · rw [h1]; linarith
    · rw [div_mul_cancel₀ _ h2]; ring
  · refine ⟨(z₁ - m₁) / (n₁ - m₁), ?_, ?_⟩
    · rw [div_mul_cancel₀ _ h1]; ring
    · have : z₂ - m₂ = (z₁ - m₁) / (n₁ - m₁) * (n₂ - m₂) := by field_simp; linarith
      linarith

lemma tan_parab {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {x y τ₁ τ₂ : ℝ}
    (h : Touches (parab O u v) (parabIn O u v) (O + x • u + y • v) (τ₁ • u + τ₂ • v)) :
    y = x ^ 2 ∧ τ₂ = 2 * x * τ₁ := by
  obtain ⟨hA, -, hs⟩ := h
  have hy := (mem_parab hLI).1 hA
  refine ⟨hy, ?_⟩
  by_contra hp
  obtain ⟨p, hpdef⟩ : ∃ p, p = 2 * x * τ₁ - τ₂ := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := by rw [hpdef]; intro h; apply hp; linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q * (2 * (τ₁ ^ 2 + 1)) = 1 := ⟨_, inv_mul_cancel₀ (by positivity)⟩
  have hqp : 0 < q := by by_contra h; push Not at h; nlinarith [sq_nonneg τ₁]
  apply hs (-(p * q))
  rw [show O + x • u + y • v + (-(p * q)) • (τ₁ • u + τ₂ • v) =
    O + (x + -(p * q) * τ₁) • u + (y + -(p * q) * τ₂) • v by module, mem_parabIn hLI]
  have e : y + -(p * q) * τ₂ - (x + -(p * q) * τ₁) ^ 2 = p ^ 2 * q * (1 - q * τ₁ ^ 2) := by
    linear_combination hy - p * q * hpdef
  have h1 : q * τ₁ ^ 2 < 1 := by nlinarith
  have h2 : 0 < p ^ 2 * q := mul_pos (by positivity) hqp
  nlinarith

lemma iInf_norm_pos {p q : Pt} (hp : p ≠ 0) (hq : ∀ r : ℝ, r • p + q ≠ 0) : 0 < ⨅ r : ℝ, ‖r • p + q‖ := by
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = -(inner ℝ p q) / ‖p‖ ^ 2 := ⟨_, rfl⟩
  have hp2 : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp; positivity
  have hc : 0 < ‖r₀ • p + q‖ := norm_pos_iff.2 (hq r₀)
  refine lt_of_lt_of_le hc (le_ciInf fun r => ?_)
  have h0 : r₀ * ‖p‖ ^ 2 + inner ℝ p q = 0 := by rw [hr₀, div_mul_cancel₀ _ hp2.ne']; ring
  have e : ‖r • p + q‖ ^ 2 = (r - r₀) ^ 2 * ‖p‖ ^ 2 + ‖r₀ • p + q‖ ^ 2 := by
    rw [show r • p + q = (r - r₀) • p + (r₀ • p + q) by module, norm_add_sq_real, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, real_inner_smul_left, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    linear_combination (2 * (r - r₀)) * h0
  by_contra h; push Not at h
  nlinarith [norm_nonneg (r • p + q), sq_nonneg (r - r₀)]

lemma ld_u {O u v : Pt} {t : ℝ} (ht : 0 < t) :
    lineDist (O + t • u + t⁻¹ • v) O u = t⁻¹ * ⨅ r : ℝ, ‖r • u + v‖ := by
  unfold lineDist
  have h : ∀ s : ℝ, dist (O + t • u + t⁻¹ • v) (O + s • u) = t⁻¹ * ‖(t * (t - s)) • u + v‖ := by
    intro s
    rw [dist_eq_norm, show O + t • u + t⁻¹ • v - (O + s • u) = t⁻¹ • ((t * (t - s)) • u + v) by
      rw [smul_add, smul_smul, show t⁻¹ * (t * (t - s)) = t - s by field_simp]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)]
  simp_rw [h]
  rw [← Real.mul_iInf_of_nonneg (inv_nonneg.2 ht.le)]
  congr 1
  exact Function.Surjective.iInf_comp (f := fun s : ℝ => t * (t - s))
    (fun r => ⟨t - r / t, by field_simp <;> ring⟩) (fun r => ‖r • u + v‖)

lemma ld_v {O u v : Pt} {t : ℝ} (ht : 0 < t) :
    lineDist (O + t • u + t⁻¹ • v) O v = t * ⨅ r : ℝ, ‖r • v + u‖ := by
  unfold lineDist
  have h : ∀ s : ℝ, dist (O + t • u + t⁻¹ • v) (O + s • v) = t * ‖(t⁻¹ * (t⁻¹ - s)) • v + u‖ := by
    intro s
    rw [dist_eq_norm, show O + t • u + t⁻¹ • v - (O + s • v) = t • ((t⁻¹ * (t⁻¹ - s)) • v + u) by
      rw [smul_add, smul_smul, show t * (t⁻¹ * (t⁻¹ - s)) = t⁻¹ - s by field_simp]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  simp_rw [h]
  rw [← Real.mul_iInf_of_nonneg ht.le]
  congr 1
  exact Function.Surjective.iInf_comp (f := fun s : ℝ => t⁻¹ * (t⁻¹ - s))
    (fun r => ⟨t⁻¹ - r * t, by field_simp <;> ring⟩) (fun r => ‖r • v + u‖)

/-- A line through `B` along `τ` meets `K` at `B` and, produced either way, falls outside the section: far enough
out in both directions its points are neither on `K` nor within it (`I`). -/
def FarOut (K I : Set Pt) (B τ : Pt) : Prop :=
  B ∈ K ∧ τ ≠ 0 ∧ ∃ M : ℝ, ∀ s : ℝ, M ≤ |s| → B + s • τ ∉ K ∧ B + s • τ ∉ I

/-- Diameter of a curve (I def. 4): a straight line drawn from the curve (meeting it) and bisecting all the chords
parallel to some line. -/
def CurveDiam (K L : Set Pt) : Prop := IsDiam K L ∧ ∃ X ∈ K, X ∈ L

/-- Transverse diameter of two curves (I def. 10): a straight line cutting both and bisecting all the chords drawn
in either parallel to some line (chords in that direction exist in each). -/
def TransDiam (K₁ K₂ L : Set Pt) : Prop :=
  (∃ X ∈ K₁, X ∈ L) ∧ (∃ Y ∈ K₂, Y ∈ L) ∧ ∃ P d w : Pt, d ≠ 0 ∧ L = Ln P d ∧ w ≠ 0 ∧
    (∃ X ∈ K₁, ∃ Y ∈ K₁, X ≠ Y ∧ ∃ k : ℝ, Y - X = k • w) ∧
    (∃ X ∈ K₂, ∃ Y ∈ K₂, X ≠ Y ∧ ∃ k : ℝ, Y - X = k • w) ∧ Bisects K₁ L w ∧ Bisects K₂ L w

private lemma Ln_smul' (P d : Pt) {c : ℝ} (hc : c ≠ 0) : Ln P (c • d) = Ln P d := by
  ext X; constructor <;> rintro ⟨s, rfl⟩
  · exact ⟨s * c, by rw [smul_smul]⟩
  · exact ⟨s / c, by rw [smul_smul, div_mul_cancel₀ _ hc]⟩

private lemma sec_eq_hyp' (O a b : Pt) :
    sec O a b = hyp O ((1 / 2 : ℝ) • (a + b)) ((1 / 2 : ℝ) • (a - b)) := by
  ext X; constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Real.exp t, Real.exp_pos t, ?_⟩
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    module
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Real.log t, ?_⟩
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_log ht]
    module

private lemma LI_half' {a b : Pt} (h : LinearIndependent ℝ ![a, b]) :
    LinearIndependent ℝ ![(1 / 2 : ℝ) • (a + b), (1 / 2 : ℝ) • (a - b)] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have := h ((s + t) / 2) ((s - t) / 2) (by rw [← hst]; module)
  constructor <;> linarith [this.1, this.2]

private lemma LI_swap' {a b : Pt} (h : LinearIndependent ℝ ![a, b]) : LinearIndependent ℝ ![b, a] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have := h t s (by rw [← hst]; abel)
  exact ⟨this.2, this.1⟩

private lemma asymp_half' (O a b : Pt) :
    asymp O a b = {Ln O ((1 / 2 : ℝ) • (a + b)), Ln O ((1 / 2 : ℝ) • (a - b))} := by
  unfold asymp; rw [Ln_smul' _ _ (by norm_num), Ln_smul' _ _ (by norm_num)]

/-- A hyperbola `hyp O u v` determines its asymptote lines. -/
private lemma hyp_rigid' {O u v O' u' v' : Pt} (hLI : LinearIndependent ℝ ![u, v])
    (hLI' : LinearIndependent ℝ ![u', v']) (h : hyp O' u' v' = hyp O u v) :
    ({Ln O' u', Ln O' v'} : Set (Set Pt)) = {Ln O u, Ln O v} := by
  obtain ⟨p, q, hO⟩ := exists_coords hLI O O'
  obtain ⟨a, b, hu⟩ := exists_coords hLI 0 u'
  obtain ⟨c, d, hv⟩ := exists_coords hLI 0 v'
  rw [zero_add] at hu hv
  have hm : ∀ t : ℝ, 0 < t → (p + a * t + c * t⁻¹) * (q + b * t + d * t⁻¹) = 1 := by
    intro t ht
    have hX : O' + t • u' + t⁻¹ • v' ∈ hyp O u v := h ▸ ⟨t, ht, rfl⟩
    rw [show O' + t • u' + t⁻¹ • v' = O + (p + a * t + c * t⁻¹) • u + (q + b * t + d * t⁻¹) • v by
      rw [hO, hu, hv]; module] at hX
    exact ((mem_hyp_pp hLI).1 hX).2
  have e1 := hm 1 one_pos
  have e2 := hm 2 two_pos
  have e3 := hm 3 (by norm_num)
  have e4 := hm 4 (by norm_num)
  have e5 := hm 5 (by norm_num)
  have c4 : a * b = 0 := by
    linear_combination (1/24 : ℝ) * e1 - (2/3 : ℝ) * e2 + (9/4 : ℝ) * e3 - (8/3 : ℝ) * e4 + (25/24 : ℝ) * e5
  have c3 : a * q + p * b = 0 := by
    linear_combination (-7/12 : ℝ) * e1 + (26/3 : ℝ) * e2 - (27 : ℝ) * e3 + (88/3 : ℝ) * e4 - (125/12 : ℝ) * e5
  have c1 : p * d + c * q = 0 := by
    linear_combination (-77/12 : ℝ) * e1 + (214/3 : ℝ) * e2 - (351/2 : ℝ) * e3 + (488/3 : ℝ) * e4 -
      (625/12 : ℝ) * e5
  have c0 : c * d = 0 := by
    linear_combination (5 : ℝ) * e1 - (40 : ℝ) * e2 + (90 : ℝ) * e3 - (80 : ℝ) * e4 + (25 : ℝ) * e5
  have hdet : a * d - b * c ≠ 0 := by
    intro h0
    rw [LinearIndependent.pair_iff] at hLI hLI'
    have h1 := hLI' d (-b) (by
      rw [hu, hv, show d • (a • u + b • v) + (-b) • (c • u + d • v) = (a * d - b * c) • u by module, h0]; simp)
    have h2 := hLI' c (-a) (by
      rw [hu, hv, show c • (a • u + b • v) + (-a) • (c • u + d • v) = (-(a * d - b * c)) • v by module, h0]; simp)
    have hb : b = 0 := by linarith [h1.2]
    have ha : a = 0 := by linarith [h2.2]
    have := hLI' 1 0 (by rw [hu, ha, hb]; simp)
    exact one_ne_zero this.1
  rcases mul_eq_zero.1 c4 with ha | hb
  · subst ha
    have hb : b ≠ 0 := by rintro rfl; exact hdet (by ring)
    have hc : c ≠ 0 := by rintro rfl; exact hdet (by ring)
    have hd : d = 0 := (mul_eq_zero.1 c0).resolve_left hc
    have hp : p = 0 := (mul_eq_zero.1 (show p * b = 0 by linarith)).resolve_right hb
    have hq : q = 0 := (mul_eq_zero.1 (show c * q = 0 by rw [hd] at c1; linarith)).resolve_left hc
    subst hd hp hq
    rw [hO, hu, hv, show O + (0 : ℝ) • u + (0 : ℝ) • v = O by simp,
      show (0 : ℝ) • u + b • v = b • v by simp, show c • u + (0 : ℝ) • v = c • u by simp,
      Ln_smul' _ _ hb, Ln_smul' _ _ hc, Set.pair_comm]
  · subst hb
    have ha : a ≠ 0 := by rintro rfl; exact hdet (by ring)
    have hd : d ≠ 0 := by rintro rfl; exact hdet (by ring)
    have hc : c = 0 := (mul_eq_zero.1 c0).resolve_right hd
    have hq : q = 0 := (mul_eq_zero.1 (show a * q = 0 by linarith)).resolve_left ha
    have hp : p = 0 := (mul_eq_zero.1 (show p * d = 0 by rw [hq] at c1; linarith)).resolve_right hd
    subst hc hp hq
    rw [hO, hu, hv, show O + (0 : ℝ) • u + (0 : ℝ) • v = O by simp,
      show a • u + (0 : ℝ) • v = a • u by simp, show (0 : ℝ) • u + d • v = d • v by simp,
      Ln_smul' _ _ ha, Ln_smul' _ _ hd]

/-- Any two representations `sec` of the same section have the same asymptotes. -/
private lemma sec_rigid' {O a b O' a' b' : Pt} (hLI : LinearIndependent ℝ ![a, b])
    (hLI' : LinearIndependent ℝ ![a', b']) (h : sec O' a' b' = sec O a b) : asymp O' a' b' = asymp O a b := by
  rw [asymp_half', asymp_half']
  rw [sec_eq_hyp', sec_eq_hyp'] at h
  exact hyp_rigid' (LI_half' hLI) (LI_half' hLI') h

private lemma asymp_nn' (O a b : Pt) : asymp O (-a) (-b) = asymp O a b := by
  unfold asymp
  rw [show -a + -b = -(a + b) by abel, show -a - -b = -(a - b) by abel, Ln_neg, Ln_neg]

private lemma asymp_swap' (O a b : Pt) : asymp O b a = asymp O a b := by
  unfold asymp
  rw [show b + a = a + b by abel, show b - a = -(a - b) by abel, Ln_neg]

/-- A line through a point of `hyp O u v` falling outside both ways has direction `α u + β v` with `α β < 0`. -/
private lemma far_dir' {O u v : Pt} (hLI : LinearIndependent ℝ ![u, v]) {B τ : Pt}
    (h : FarOut (hyp O u v) (hypIn O u v) B τ) :
    ∃ x₀ y₀ α β : ℝ, B = O + x₀ • u + y₀ • v ∧ τ = α • u + β • v ∧ 0 < x₀ ∧ x₀ * y₀ = 1 ∧ α * β < 0 := by
  obtain ⟨hB, hτ, M, hM⟩ := h
  obtain ⟨x₀, y₀, rfl⟩ := exists_coords hLI O B
  obtain ⟨α, β, hd⟩ := exists_coords hLI 0 τ
  rw [zero_add] at hd
  subst hd
  obtain ⟨hx0, hxy⟩ := (mem_hyp_pp hLI).1 hB
  refine ⟨x₀, y₀, α, β, rfl, rfl, hx0, hxy, ?_⟩
  by_contra hab
  push Not at hab
  have hy0 : 0 < y₀ := by nlinarith
  have hne : ¬ (α = 0 ∧ β = 0) := by rintro ⟨rfl, rfl⟩; exact hτ (by simp)
  have key : ∀ s : ℝ, O + x₀ • u + y₀ • v + s • (α • u + β • v) = O + (x₀ + s * α) • u + (y₀ + s * β) • v :=
    fun s => by module
  have hexp : ∀ s : ℝ, (x₀ + s * α) * (y₀ + s * β) = 1 + s * (α * y₀ + β * x₀) + (s * s) * (α * β) :=
    fun s => by linear_combination hxy
  have hsg : (0 ≤ α ∧ 0 ≤ β) ∨ (α ≤ 0 ∧ β ≤ 0) := by
    rcases le_total 0 α with ha | ha <;> rcases le_total 0 β with hb | hb
    · exact Or.inl ⟨ha, hb⟩
    · rcases mul_eq_zero.1 (le_antisymm (by nlinarith) hab) with h0 | h0
      · exact Or.inr ⟨h0.le, hb⟩
      · exact Or.inl ⟨ha, h0.ge⟩
    · rcases mul_eq_zero.1 (le_antisymm (by nlinarith) hab) with h0 | h0
      · exact Or.inl ⟨h0.ge, hb⟩
      · exact Or.inr ⟨ha, h0.le⟩
    · exact Or.inr ⟨ha, hb⟩
  rcases hsg with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hpos : 0 < α * y₀ + β * x₀ := by
      rcases lt_or_eq_of_le ha with ha' | ha'
      · nlinarith [mul_pos ha' hy0, mul_nonneg hb hx0.le]
      · subst ha'
        have : β ≠ 0 := fun h0 => hne ⟨rfl, h0⟩
        have : 0 < β := lt_of_le_of_ne hb (Ne.symm this)
        nlinarith
    have hs : 0 < |M| + 1 := by positivity
    have := (hM (|M| + 1) (by rw [abs_of_pos hs]; linarith [le_abs_self M])).2
    apply this
    rw [key, mem_hypIn hLI]
    refine ⟨by nlinarith, ?_⟩
    rw [hexp]
    nlinarith [mul_pos hs hpos, mul_nonneg (mul_nonneg hs.le hs.le) (mul_nonneg ha hb)]
  · have hpos : 0 < -(α * y₀ + β * x₀) := by
      rcases lt_or_eq_of_le ha with ha' | ha'
      · nlinarith [mul_neg_of_neg_of_pos ha' hy0, mul_nonneg (neg_nonneg.2 hb) hx0.le]
      · subst ha'
        have : β ≠ 0 := fun h0 => hne ⟨rfl, h0⟩
        have : β < 0 := lt_of_le_of_ne hb this
        nlinarith
    have hs : 0 < |M| + 1 := by positivity
    have := (hM (-(|M| + 1)) (by rw [abs_neg, abs_of_pos hs]; linarith [le_abs_self M])).2
    apply this
    rw [key, mem_hypIn hLI]
    refine ⟨by nlinarith, ?_⟩
    rw [hexp]
    nlinarith [mul_pos hs hpos, mul_nonneg (mul_nonneg hs.le hs.le) (mul_nonneg (neg_nonneg.2 ha) (neg_nonneg.2 hb))]

private lemma root_eq' {m b r s : ℝ} (hm : 0 < m) (hr : r ^ 2 = b ^ 2 + 8 * m) (hs : 2 * m * s = b + r) :
    -m * s ^ 2 + b * s + 2 = 0 := by
  have h4 : (4 * m) * (-m * s ^ 2 + b * s + 2) = 0 := by
    linear_combination (b - r - 2 * m * s) * hs - hr
  exact (mul_eq_zero.1 h4).resolve_left (by positivity)

private lemma uniq_root' {m b β s s' : ℝ} (hm : 0 < m) (h1 : -m * s ^ 2 + b * s + 2 = 0)
    (h2 : -m * s' ^ 2 + b * s' + 2 = 0) (hs : s * β < 0) (hs' : s' * β < 0) : s = s' := by
  by_contra hne
  have hsum : m * (s + s') = b := by
    have h0 : (s - s') * (b - m * (s + s')) = 0 := by linear_combination h1 - h2
    have := (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)
    linarith
  have hprod : m * (s * s') = -2 := by linear_combination h1 + s * hsum
  have hss : s * s' < 0 := by nlinarith
  have hpp : 0 < (s * β) * (s' * β) := mul_pos_of_neg_of_neg hs hs'
  nlinarith [mul_nonneg (neg_nonneg.2 hss.le) (sq_nonneg β)]

/-- The two roots of `-m s² + b s + 2 = 0` (`m > 0`): one positive, one negative. -/
private lemma two_roots' {m b : ℝ} (hm : 0 < m) :
    ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ s₂ < 0 ∧ -m * s₁ ^ 2 + b * s₁ + 2 = 0 ∧ -m * s₂ ^ 2 + b * s₂ + 2 = 0 := by
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = b ^ 2 + 8 * m :=
    ⟨√(b ^ 2 + 8 * m), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have hbr : b < r := by nlinarith [sq_nonneg b, abs_nonneg b]
  have hbr' : -r < b := by nlinarith [sq_nonneg b]
  have h2m : (2 * m) ≠ 0 := by positivity
  refine ⟨(b + r) / (2 * m), (b - r) / (2 * m), div_pos (by linarith) (by positivity),
    div_neg_of_neg_of_pos (by linarith) (by positivity), root_eq' hm hr (by field_simp <;> ring),
    root_eq' (r := -r) hm (by rw [neg_sq]; exact hr) (by field_simp; ring)⟩

private lemma ex_angle' {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s, sq_nonneg (c + 1)]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
  have hs : Real.sqrt (1 - c ^ 2) = |s| := by
    rw [show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 s with h0 | h0
  · refine ⟨Real.arccos c, Real.cos_arccos hc1 hc2, ?_⟩
    rw [Real.sin_arccos, hs, abs_of_nonneg h0]
  · refine ⟨-Real.arccos c, by rw [Real.cos_neg, Real.cos_arccos hc1 hc2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, hs, abs_of_neg h0, neg_neg]

private lemma ell_meet' {O u v : Pt} (α β : ℝ) (h : ¬ (α = 0 ∧ β = 0)) :
    ∃ z₁ z₂ : ℝ, O + z₁ • u + z₂ • v ∈ ell O u v ∧ α * z₁ + β * z₂ = 0 := by
  have hr : 0 < α ^ 2 + β ^ 2 := by
    by_contra h'; push Not at h'; apply h
    constructor <;> nlinarith [sq_nonneg α, sq_nonneg β]
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = α ^ 2 + β ^ 2 :=
    ⟨√(α ^ 2 + β ^ 2), Real.sqrt_pos.2 hr, Real.sq_sqrt hr.le⟩
  obtain ⟨θ, hc, hs⟩ := ex_angle' (c := -β / r) (s := α / r) (by
    rw [div_pow, div_pow, neg_sq, ← add_div, hr2, add_comm (β ^ 2)]; exact div_self hr.ne')
  exact ⟨-β / r, α / r, ⟨θ, by rw [hc, hs]⟩, by ring⟩

private lemma inv_sqrt' {P : ℝ} (hP : 0 < P) : ∃ y : ℝ, 0 < y ∧ P * y * y = 1 :=
  ⟨(√P)⁻¹, inv_pos.2 (Real.sqrt_pos.2 hP), by
    rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hP.le, mul_inv_cancel₀ hP.ne']⟩

private lemma vec2' {u v : Pt} {a b c d : ℝ} (h1 : a = c) (h2 : b = d) : a • u + b • v = c • u + d • v := by
  rw [h1, h2]

private lemma key' (O u v : Pt) (x₀ y₀ α β s : ℝ) :
    O + x₀ • u + y₀ • v + s • (α • u + β • v) = O + (x₀ + s * α) • u + (y₀ + s * β) • v := by module

end Hb

open Hb

/-- apollonius-conics-books-i-iv-ii-14 (II.14): "The asymptotes and the section, produced indefinitely, approach
ever nearer to one another and reach a distance less than any given distance." Along the section
`O + t u + t⁻¹ v` the distance to the asymptote along `u` decreases strictly as `t` grows and to the one along `v`
as `t` shrinks, and each falls below any given distance. -/
def c26 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] →
    StrictAntiOn (fun t : ℝ => lineDist (O + t • u + t⁻¹ • v) O u) (Set.Ioi 0) ∧
    (∀ K : ℝ, 0 < K → ∃ t : ℝ, 0 < t ∧ lineDist (O + t • u + t⁻¹ • v) O u < K) ∧
    StrictMonoOn (fun t : ℝ => lineDist (O + t • u + t⁻¹ • v) O v) (Set.Ioi 0) ∧
    (∀ K : ℝ, 0 < K → ∃ t : ℝ, 0 < t ∧ lineDist (O + t • u + t⁻¹ • v) O v < K)

/-- apollonius-conics-books-i-iv-ii-14c (II.14 corollary): "Hence it is clear that the lines AB, AΓ are nearer to
the section than all lines not meeting it, and so the angle BAΓ is less than any angle contained by other lines not
meeting the section." (i) Any other line not meeting the section keeps a positive distance from all its points,
while the section comes within any distance of each asymptote; (ii) two lines through the centre `A` not meeting
the section and containing it in their angle, not both the asymptotes, contain a greater angle. -/
def c27 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] →
    (∀ P d : Pt, d ≠ 0 → (∀ X ∈ hyp O u v, X ∉ Ln P d) → Ln P d ≠ Ln O u → Ln P d ≠ Ln O v →
      ∃ ε : ℝ, 0 < ε ∧ ∀ X ∈ hyp O u v, ε ≤ lineDist X P d) ∧
    (∀ ε : ℝ, 0 < ε → (∃ X ∈ hyp O u v, lineDist X O u < ε) ∧ ∃ X ∈ hyp O u v, lineDist X O v < ε) ∧
    (∀ d₁ d₂ : Pt, LinearIndependent ℝ ![d₁, d₂] → (∀ X ∈ hyp O u v, X ∉ Ln O d₁) →
      (∀ X ∈ hyp O u v, X ∉ Ln O d₂) → hyp O u v ⊆ sector O d₁ d₂ →
      (Ln O d₁ ≠ Ln O u ∨ Ln O d₂ ≠ Ln O v) →
      InnerProductGeometry.angle u v < InnerProductGeometry.angle d₁ d₂)

/-- apollonius-conics-books-i-iv-ii-15 (II.15): "Opposite sections have common asymptotes." The opposite sections
with common diameter `AB` (centre `O`, `A = O + a`, `B = O - a`) are `sec O a b` and `sec O (-a) (-b)`; whatever
diameter either section is given by (any representation `sec O' a' b'` of it), the asymptotes constructed from it by
II.1 are the same two lines. -/
def c28 : Prop :=
  ∀ O a b : Pt, LinearIndependent ℝ ![a, b] → ∀ O' a' b' : Pt, LinearIndependent ℝ ![a', b'] →
    (sec O' a' b' = sec O a b ∨ sec O' a' b' = sec O (-a) (-b)) → asymp O' a' b' = asymp O a b

/-- apollonius-conics-books-i-iv-ii-16 (II.16): "If in opposite sections a straight line is drawn cutting both
lines that contain the angle adjacent to the angles containing the sections, it will meet each of the opposites in
one point only, and the segments of it cut off between the sections and the asymptotes will be equal." Opposites
`hyp O u v`, `hyp O (-u) (-v)`; the line through `P` on the ray along `u` and `Q` on the ray along `-v` meets each
in exactly one point, `X` and `Y`, and `XP = YQ`. -/
def c29 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ a b : ℝ, 0 < a → 0 < b →
    (∃! X, X ∈ hyp O u v ∧ X ∈ Ln (O + a • u) ((O - b • v) - (O + a • u))) ∧
    (∃! Y, Y ∈ hyp O (-u) (-v) ∧ Y ∈ Ln (O + a • u) ((O - b • v) - (O + a • u))) ∧
    ∀ X Y : Pt, X ∈ hyp O u v → X ∈ Ln (O + a • u) ((O - b • v) - (O + a • u)) →
      Y ∈ hyp O (-u) (-v) → Y ∈ Ln (O + a • u) ((O - b • v) - (O + a • u)) →
      dist X (O + a • u) = dist Y (O - b • v)

/-- apollonius-conics-books-i-iv-ii-17 (II.17): "Conjugate opposite sections have common asymptotes." The four
sections `sec O a b`, `sec O (-a) (-b)`, `sec O b a`, `sec O (-b) (-a)` (conjugate diameters `AB`, `ΓΔ`): whatever
diameter any of them is given by (any representation `sec O' a' b'`), its II.1 asymptotes are the same two lines. -/
def c30 : Prop :=
  ∀ O a b : Pt, LinearIndependent ℝ ![a, b] → ∀ O' a' b' : Pt, LinearIndependent ℝ ![a', b'] →
    (sec O' a' b' = sec O a b ∨ sec O' a' b' = sec O (-a) (-b) ∨ sec O' a' b' = sec O b a ∨
      sec O' a' b' = sec O (-b) (-a)) → asymp O' a' b' = asymp O a b

/-- apollonius-conics-books-i-iv-ii-18 (II.18): "If a straight line meeting one of the conjugate opposite sections
and produced both ways falls outside the section, it will meet each of the adjacent sections in one point only."
Section `hyp O u v`, adjacent sections `hyp O u (-v)` and `hyp O (-u) v`; the line meets the section at `B` and far
out both ways is outside it (`FarOut`: tangents and chords alike). -/
def c31 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ B τ : Pt, FarOut (hyp O u v) (hypIn O u v) B τ →
    (∃! X, X ∈ hyp O u (-v) ∧ X ∈ Ln B τ) ∧ (∃! X, X ∈ hyp O (-u) v ∧ X ∈ Ln B τ)

/-- apollonius-conics-books-i-iv-ii-19 (II.19): "If in conjugate opposite sections a straight line is drawn
touching any one of the sections, it will meet the adjacent sections and will be bisected at the point of
contact." -/
def c32 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ B τ : Pt, Touches (hyp O u v) (hypIn O u v) B τ →
    ∃ X Y : Pt, X ∈ hyp O u (-v) ∧ X ∈ Ln B τ ∧ Y ∈ hyp O (-u) v ∧ Y ∈ Ln B τ ∧ B = midpoint ℝ X Y

/-- apollonius-conics-books-i-iv-ii-20 (II.20): "If a straight line touches one of the conjugate opposites, and two
lines are drawn through their centre, one through the point of contact, the other parallel to the tangent, until it
meets one of the adjacent sections, the line touching the section at the meeting point will be parallel to the line
through the point of contact and the centre, and the lines through the points of contact and the centre will be
conjugate diameters of the opposites." Conjugate: `OB` bisects the chords of `hyp O u v ∪ hyp O (-u) (-v)` parallel
to `OD`, and `OD` those of the adjacent pair parallel to `OB`. -/
def c33 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ B τ : Pt, Touches (hyp O u v) (hypIn O u v) B τ →
    ∀ D σ : Pt, (Touches (hyp O u (-v)) (hypIn O u (-v)) D σ ∨ Touches (hyp O (-u) v) (hypIn O (-u) v) D σ) →
      D ∈ Ln O τ →
      (∃ k : ℝ, σ = k • (B - O)) ∧ Bisects (hyp O u v ∪ hyp O (-u) (-v)) (Ln O (B - O)) (D - O) ∧
        Bisects (hyp O u (-v) ∪ hyp O (-u) v) (Ln O (D - O)) (B - O)

/-- apollonius-conics-books-i-iv-ii-21 (II.21): "With the same suppositions, it is to be shown that the meeting
point of the tangents is on one of the asymptotes." -/
def c34 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ B τ : Pt, Touches (hyp O u v) (hypIn O u v) B τ →
    ∀ D σ : Pt, (Touches (hyp O u (-v)) (hypIn O u (-v)) D σ ∨ Touches (hyp O (-u) v) (hypIn O (-u) v) D σ) →
      D ∈ Ln O τ → ∃ E : Pt, E ∈ Ln B τ ∧ E ∈ Ln D σ ∧ (E ∈ Ln O u ∨ E ∈ Ln O v)

/-- apollonius-conics-books-i-iv-ii-22 (II.22): "If in conjugate opposites a straight line is drawn from the centre
to any of the sections, and a parallel to it is drawn meeting one of the adjacent sections and the asymptotes, the
rectangle contained by the segments of the drawn line between the section and the asymptotes is equal to the
square on the radius." -/
def c35 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ B ∈ hyp O u v, ∀ X ∈ hyp O u (-v) ∪ hyp O (-u) v,
    ∀ P Q : Pt, P ∈ Ln O u → Q ∈ Ln O v → P ∈ Ln X (B - O) → Q ∈ Ln X (B - O) →
      dist X P * dist X Q = dist O B ^ 2

/-- apollonius-conics-books-i-iv-ii-23 (II.23): "If in conjugate opposites a straight line is drawn from the centre
to any of the sections, and a parallel to it is drawn meeting the three adjacent sections, the rectangle contained
by the segments of the drawn line between the three sections is double the square on the radius." Radius `OB` to
`hyp O u v`; the parallel meets it at `K`, the opposite at `Λ`, and an adjacent section at `M`: `KM·MΛ = 2 OB²`. -/
def c36 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ B ∈ hyp O u v, ∀ K ∈ hyp O u v, ∀ L ∈ hyp O (-u) (-v),
    ∀ M ∈ hyp O u (-v) ∪ hyp O (-u) v, K ∈ Ln M (B - O) → L ∈ Ln M (B - O) →
      dist K M * dist M L = 2 * dist O B ^ 2

/-- apollonius-conics-books-i-iv-ii-24 (II.24): "If two straight lines meet a parabola each in two points, and the
meeting points of neither are contained by the meeting points of the other, the lines will meet one another
outside the section." Points `O + t u + t² v` at `t = a, b` and `t = c, d` (order along the section by `t`). -/
def c37 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ a b c d : ℝ, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ¬ btw c a b → ¬ btw d a b → ¬ btw a c d → ¬ btw b c d →
    ∃ X : Pt, X ∈ Ln (O + a • u + a ^ 2 • v) ((O + b • u + b ^ 2 • v) - (O + a • u + a ^ 2 • v)) ∧
      X ∈ Ln (O + c • u + c ^ 2 • v) ((O + d • u + d ^ 2 • v) - (O + c • u + c ^ 2 • v)) ∧
      X ∉ parab O u v ∧ X ∉ parabIn O u v

/-- apollonius-conics-books-i-iv-ii-25 (II.25): "If two straight lines meet a hyperbola each in two points, and the
meeting points of neither are contained by the meeting points of the other, the lines will meet one another
outside the section but within the angle containing the section." -/
def c38 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
    a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ¬ btw c a b → ¬ btw d a b → ¬ btw a c d → ¬ btw b c d →
    ∃ X : Pt, X ∈ Ln (O + a • u + a⁻¹ • v) ((O + b • u + b⁻¹ • v) - (O + a • u + a⁻¹ • v)) ∧
      X ∈ Ln (O + c • u + c⁻¹ • v) ((O + d • u + d⁻¹ • v) - (O + c • u + c⁻¹ • v)) ∧
      X ∉ hyp O u v ∧ X ∉ hypIn O u v ∧ X ∈ sector O u v

/-- apollonius-conics-books-i-iv-ii-26 (II.26): "If in an ellipse or circle two straight lines not passing through
the centre cut one another, they do not bisect one another." -/
def c39 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ A B C D X : Pt, A ∈ ell O u v → B ∈ ell O u v →
    C ∈ ell O u v → D ∈ ell O u v → Sbtw ℝ A X B → Sbtw ℝ C X D → (¬ ∃ k : ℝ, D - C = k • (B - A)) →
    O ∉ Ln A (B - A) → O ∉ Ln C (D - C) → ¬ (X = midpoint ℝ A B ∧ X = midpoint ℝ C D)

/-- apollonius-conics-books-i-iv-ii-27 (II.27): "If two straight lines touch an ellipse or circle, then if the line
joining the points of contact passes through the centre the tangents will be parallel; if not, they will meet on
the same side of the centre." The same side (as the chord of contact) of the line through the centre parallel to
the chord. -/
def c40 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ A B τ σ : Pt, A ≠ B →
    Touches (ell O u v) (ellIn O u v) A τ → Touches (ell O u v) (ellIn O u v) B σ →
    (O ∈ Ln A (B - A) → ∃ k : ℝ, σ = k • τ) ∧
    (O ∉ Ln A (B - A) → ∃ T : Pt, T ∈ Ln A τ ∧ T ∈ Ln B σ ∧ SameSide (Ln O (B - A)) T A)

/-- apollonius-conics-books-i-iv-ii-28 (II.28): "If in a section of a cone or a circle some straight line bisects
two parallel straight lines, it will be a diameter of the section." Diameter in the sense of I def. 4 (`CurveDiam`:
drawn from the curve, bisecting all the chords parallel to some line). -/
def c41 : Prop :=
  ∀ K I : Set Pt, ConicSection K I → ∀ A B C D : Pt, A ∈ K → B ∈ K → C ∈ K → D ∈ K → A ≠ B → C ≠ D →
    (∃ k : ℝ, D - C = k • (B - A)) → C ∉ Ln A (B - A) →
    CurveDiam K (Ln (midpoint ℝ A B) (midpoint ℝ C D - midpoint ℝ A B))

/-- apollonius-conics-books-i-iv-ii-29 (II.29): "If in a section of a cone or a circle two tangents meet, the line
drawn from their meeting point to the midpoint of the line joining the points of contact is a diameter of the
section." Diameter in the sense of I def. 4 (`CurveDiam`). -/
def c42 : Prop :=
  ∀ K I : Set Pt, ConicSection K I → ∀ T A B : Pt, A ≠ B → Touches K I A (T - A) → Touches K I B (T - B) →
    CurveDiam K (Ln T (midpoint ℝ A B - T))

/-- apollonius-conics-books-i-iv-ii-30 (II.30): "If two tangents to a section of a cone or a circle meet, the
diameter drawn from the meeting point will bisect the line joining the points of contact." -/
def c43 : Prop :=
  ∀ K I : Set Pt, ConicSection K I → ∀ T A B : Pt, A ≠ B → Touches K I A (T - A) → Touches K I B (T - B) →
    ∀ L : Set Pt, IsDiam K L → T ∈ L → midpoint ℝ A B ∈ L

/-- apollonius-conics-books-i-iv-ii-31 (II.31): "If two straight lines touch each of the opposite sections, then if
the line joining the points of contact passes through the centre the tangents will be parallel; if not, they will
meet on the same side as the centre." The same side of the chord of contact as the centre. -/
def c44 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ A B τ σ : Pt,
    Touches (hyp O u v) (hypIn O u v) A τ → Touches (hyp O (-u) (-v)) (hypIn O (-u) (-v)) B σ →
    (O ∈ Ln A (B - A) → ∃ k : ℝ, σ = k • τ) ∧
    (O ∉ Ln A (B - A) → ∃ T : Pt, T ∈ Ln A τ ∧ T ∈ Ln B σ ∧ SameSide (Ln A (B - A)) T O)

/-- apollonius-conics-books-i-iv-ii-32 (II.32): "If straight lines meet each of the opposite sections, either
touching at one point or cutting at two, and when produced meet one another, their meeting point will lie in the
angle adjacent to the angle containing the section." -/
def c45 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ P d Q e T : Pt,
    MeetsTC (hyp O u v) (hypIn O u v) P d → MeetsTC (hyp O (-u) (-v)) (hypIn O (-u) (-v)) Q e →
    T ∈ Ln P d → T ∈ Ln Q e → T ∈ sector O u (-v) ∪ sector O (-u) v

/-- apollonius-conics-books-i-iv-ii-33 (II.33): "If a straight line meeting one of the opposites, produced both ways,
falls outside the section, it will not meet the other section but will pass through three regions, one the region
under the angle containing the section, two the regions under the angles adjacent to it." The line meets the section
at `B` and far out both ways is outside it (`FarOut`: tangents and chords alike). -/
def c46 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ B τ : Pt, FarOut (hyp O u v) (hypIn O u v) B τ →
    (∀ X ∈ hyp O (-u) (-v), X ∉ Ln B τ) ∧ (∃ X ∈ Ln B τ, X ∈ sector O u v) ∧
    (∃ X ∈ Ln B τ, X ∈ sector O u (-v)) ∧ (∃ X ∈ Ln B τ, X ∈ sector O (-u) v) ∧
    ∀ X ∈ Ln B τ, X ∉ sector O (-u) (-v)

/-- apollonius-conics-books-i-iv-ii-33b (II.33, end): "If a straight line meets both opposites, it will meet
neither of them in two points." -/
def c47 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ P d : Pt, d ≠ 0 →
    (∃ X ∈ hyp O u v, X ∈ Ln P d) → (∃ Y ∈ hyp O (-u) (-v), Y ∈ Ln P d) →
    (∀ X ∈ hyp O u v, ∀ X' ∈ hyp O u v, X ∈ Ln P d → X' ∈ Ln P d → X = X') ∧
    (∀ Y ∈ hyp O (-u) (-v), ∀ Y' ∈ hyp O (-u) (-v), Y ∈ Ln P d → Y' ∈ Ln P d → Y = Y')

/-- apollonius-conics-books-i-iv-ii-34 (II.34): "If a straight line touches one of the opposites, and a parallel
to it is drawn in the other section, the line drawn from the point of contact to the midpoint of the parallel will
be a diameter of the opposites." A transverse diameter (I def. 10, `TransDiam`): it cuts both sections and bisects
the chords of either parallel to the tangent. -/
def c48 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ B τ C D : Pt, Touches (hyp O u v) (hypIn O u v) B τ →
    C ∈ hyp O (-u) (-v) → D ∈ hyp O (-u) (-v) → C ≠ D → (∃ k : ℝ, D - C = k • τ) →
    TransDiam (hyp O u v) (hyp O (-u) (-v)) (Ln B (midpoint ℝ C D - B))

/-- apollonius-conics-books-i-iv-ii-35 (II.35): "If a diameter bisects some straight line in one of the opposites,
the line touching the other section at the end of the diameter will be parallel to the bisected line." -/
def c49 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ L : Set Pt, IsDiam (hyp O u v ∪ hyp O (-u) (-v)) L →
    ∀ A ∈ hyp O u v, A ∈ L → ∀ C D : Pt, C ∈ hyp O (-u) (-v) → D ∈ hyp O (-u) (-v) → C ≠ D →
      midpoint ℝ C D ∈ L → ∀ σ : Pt, Touches (hyp O u v) (hypIn O u v) A σ → ∃ k : ℝ, D - C = k • σ

/-- apollonius-conics-books-i-iv-ii-36 (II.36): "If parallel straight lines are drawn in each of the opposites, the
line joining their midpoints will be a diameter of the opposites." A transverse diameter (I def. 10, `TransDiam`). -/
def c50 : Prop :=
  ∀ O u v : Pt, LinearIndependent ℝ ![u, v] → ∀ A B C D : Pt, A ∈ hyp O u v → B ∈ hyp O u v → A ≠ B →
    C ∈ hyp O (-u) (-v) → D ∈ hyp O (-u) (-v) → C ≠ D → (∃ k : ℝ, D - C = k • (B - A)) →
    TransDiam (hyp O u v) (hyp O (-u) (-v)) (Ln (midpoint ℝ A B) (midpoint ℝ C D - midpoint ℝ A B))

theorem c28_true : c28 := by
  intro O a b hLI O' a' b' hLI' h
  rcases h with h | h
  · exact sec_rigid' hLI hLI' h
  · rw [sec_rigid' (LI_nn hLI) hLI' h, asymp_nn']

theorem c30_true : c30 := by
  intro O a b hLI O' a' b' hLI' h
  rcases h with h | h | h | h
  · exact sec_rigid' hLI hLI' h
  · rw [sec_rigid' (LI_nn hLI) hLI' h, asymp_nn']
  · rw [sec_rigid' (LI_swap' hLI) hLI' h, asymp_swap']
  · rw [sec_rigid' (LI_nn (LI_swap' hLI)) hLI' h, asymp_nn', asymp_swap']

theorem c31_true : c31 := by
  intro O u v hLI B τ h
  obtain ⟨x₀, y₀, α, β, rfl, rfl, hx0, hxy, hab⟩ := far_dir' hLI h
  have hy0 : 0 < y₀ := by nlinarith
  have hm : 0 < -(α * β) := by linarith
  obtain ⟨s₁, s₂, hs₁, hs₂, e₁, e₂⟩ := two_roots' (b := α * y₀ + β * x₀) hm
  have hon : ∀ s : ℝ, -(-(α * β)) * s ^ 2 + (α * y₀ + β * x₀) * s + 2 = 0 →
      (x₀ + s * α) * (y₀ + s * β) = -1 := fun s e => by linear_combination hxy + e
  have hroot : ∀ s : ℝ, (x₀ + s * α) * (y₀ + s * β) = -1 →
      -(-(α * β)) * s ^ 2 + (α * y₀ + β * x₀) * s + 2 = 0 := fun s e => by linear_combination e - hxy
  have hα : α ≠ 0 := by rintro rfl; simp at hab
  have hβ : β ≠ 0 := by rintro rfl; simp at hab
  constructor
  · obtain ⟨s, hsα, es⟩ : ∃ s : ℝ, 0 < s * α ∧ -(-(α * β)) * s ^ 2 + (α * y₀ + β * x₀) * s + 2 = 0 := by
      rcases lt_or_gt_of_ne hα with h0 | h0
      · exact ⟨s₂, mul_pos_of_neg_of_neg hs₂ h0, e₂⟩
      · exact ⟨s₁, mul_pos hs₁ h0, e₁⟩
    have hmem : ∀ s' : ℝ, 0 < x₀ + s' * α → (x₀ + s' * α) * (y₀ + s' * β) = -1 → s' * β < 0 := by
      intro s' h1 h2
      have : y₀ + s' * β < 0 := by nlinarith
      linarith
    refine ⟨O + x₀ • u + y₀ • v + s • (α • u + β • v), ⟨?_, ⟨s, rfl⟩⟩, ?_⟩
    · rw [key', mem_hyp_pn hLI]; exact ⟨by linarith, hon s es⟩
    · rintro X ⟨hX, ⟨s', rfl⟩⟩
      rw [key', mem_hyp_pn hLI] at hX
      have hsx : 0 < x₀ + s * α := by linarith
      rw [uniq_root' hm (hroot s' hX.2) es (hmem s' hX.1 hX.2) (hmem s hsx (hon s es))]
  · obtain ⟨s, hsβ, es⟩ : ∃ s : ℝ, 0 < s * β ∧ -(-(α * β)) * s ^ 2 + (α * y₀ + β * x₀) * s + 2 = 0 := by
      rcases lt_or_gt_of_ne hβ with h0 | h0
      · exact ⟨s₂, mul_pos_of_neg_of_neg hs₂ h0, e₂⟩
      · exact ⟨s₁, mul_pos hs₁ h0, e₁⟩
    have hmem : ∀ s' : ℝ, x₀ + s' * α < 0 → s' * α < 0 := fun s' h1 => by linarith
    have hyp' : ∀ s' : ℝ, 0 < y₀ + s' * β → (x₀ + s' * α) * (y₀ + s' * β) = -1 → x₀ + s' * α < 0 := by
      intro s' h1 h2; nlinarith
    refine ⟨O + x₀ • u + y₀ • v + s • (α • u + β • v), ⟨?_, ⟨s, rfl⟩⟩, ?_⟩
    · rw [key', mem_hyp_np hLI]; exact ⟨hyp' s (by linarith) (hon s es), hon s es⟩
    · rintro X ⟨hX, ⟨s', rfl⟩⟩
      rw [key', mem_hyp_np hLI] at hX
      rw [uniq_root' hm (hroot s' hX.2) es (hmem s' hX.1)
        (hmem s (hyp' s (by linarith) (hon s es)))]

theorem c32_true : c32 := by
  intro O u v hLI B τ hT
  obtain ⟨t, c, ht, hc, rfl, rfl⟩ := touch_hyp hLI hT
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have s2p : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  refine ⟨O + (t * (1 + √2)) • u + (t⁻¹ * (1 - √2)) • v, O + (t * (1 + -√2)) • u + (t⁻¹ * (1 - -√2)) • v,
    (mem_hyp_pn hLI).2 ⟨by positivity, by linear_combination (-(t * t⁻¹)) * s2 - htt⟩,
    (on_tan hLI hc).2 ⟨√2, rfl, rfl⟩,
    (mem_hyp_np hLI).2 ⟨mul_neg_of_pos_of_neg ht (by linarith), by linear_combination (-(t * t⁻¹)) * s2 - htt⟩,
    (on_tan hLI hc).2 ⟨-√2, rfl, rfl⟩, ?_⟩
  rw [midpoint_eq_smul_add]
  simp only [invOf_eq_inv]
  module

theorem c46_true : c46 := by
  intro O u v hLI B τ h
  obtain ⟨x₀, y₀, α, β, rfl, rfl, hx0, hxy, hab⟩ := far_dir' hLI h
  have hy0 : 0 < y₀ := by nlinarith
  have hm : 0 < -(α * β) := by linarith
  have hα : α ≠ 0 := by rintro rfl; simp at hab
  have hβ : β ≠ 0 := by rintro rfl; simp at hab
  have hnn : ∀ s : ℝ, ¬ (x₀ + s * α < 0 ∧ y₀ + s * β < 0) := by
    rintro s ⟨h1, h2⟩
    have h1' : s * α < 0 := by linarith
    have h2' : s * β < 0 := by linarith
    nlinarith [mul_pos_of_neg_of_neg h1' h2', sq_nonneg s]
  refine ⟨?_, ⟨_, ⟨0, rfl⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro X hX ⟨s, rfl⟩
    rw [key', mem_hyp_nn hLI] at hX
    exact hnn s ⟨hX.1, by nlinarith [hX.1, hX.2]⟩
  · rw [zero_smul, add_zero]; exact (mem_sector_pp hLI).2 ⟨hx0, hy0⟩
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (-(α * β)) = α * (y₀ + 1) := ⟨_, div_mul_cancel₀ _ hm.ne'⟩
    have hsb : s * β = -(y₀ + 1) := by
      have : α * (s * β + (y₀ + 1)) = 0 := by linear_combination (-1 : ℝ) * hs
      linarith [(mul_eq_zero.1 this).resolve_left hα]
    have hsa : 0 ≤ s * α := by
      have e : (s * α) * (-(α * β)) = α ^ 2 * (y₀ + 1) := by linear_combination α * hs
      by_contra hn; push Not at hn
      nlinarith [sq_nonneg α]
    exact ⟨_, ⟨s, rfl⟩, by rw [key', mem_sector_pn hLI]; constructor <;> linarith⟩
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (-(α * β)) = β * (x₀ + 1) := ⟨_, div_mul_cancel₀ _ hm.ne'⟩
    have hsa : s * α = -(x₀ + 1) := by
      have : β * (s * α + (x₀ + 1)) = 0 := by linear_combination (-1 : ℝ) * hs
      linarith [(mul_eq_zero.1 this).resolve_left hβ]
    have hsb : 0 ≤ s * β := by
      have e : (s * β) * (-(α * β)) = β ^ 2 * (x₀ + 1) := by linear_combination β * hs
      by_contra hn; push Not at hn
      nlinarith [sq_nonneg β]
    exact ⟨_, ⟨s, rfl⟩, by rw [key', mem_sector_np hLI]; constructor <;> linarith⟩
  · rintro X ⟨s, rfl⟩ hX
    rw [key', mem_sector_nn hLI] at hX
    exact hnn s hX

theorem c47_true : c47 := by
  intro O u v hLI P d hd ⟨X₀, hX₀, hX₀l⟩ ⟨Y₀, hY₀, hY₀l⟩
  obtain ⟨p₁, p₂, rfl⟩ := exists_coords hLI O P
  obtain ⟨d₁, d₂, hd'⟩ := exists_coords hLI 0 d
  rw [zero_add] at hd'
  subst hd'
  have hd2 : ¬ (d₁ = 0 ∧ d₂ = 0) := by rintro ⟨rfl, rfl⟩; simp at hd
  obtain ⟨x, y, rfl⟩ := exists_coords hLI O X₀
  obtain ⟨s₁, rfl, rfl⟩ := (mem_Ln hLI).1 hX₀l
  obtain ⟨y₁, y₂, rfl⟩ := exists_coords hLI O Y₀
  obtain ⟨s₃, rfl, rfl⟩ := (mem_Ln hLI).1 hY₀l
  obtain ⟨a₁, a₂⟩ := (mem_hyp_pp hLI).1 hX₀
  obtain ⟨b₁, b₂⟩ := (mem_hyp_nn hLI).1 hY₀
  constructor
  · intro X hX X' hX' hXl hX'l
    obtain ⟨x, y, rfl⟩ := exists_coords hLI O X
    obtain ⟨s, rfl, rfl⟩ := (mem_Ln hLI).1 hXl
    obtain ⟨x', y', rfl⟩ := exists_coords hLI O X'
    obtain ⟨s', rfl, rfl⟩ := (mem_Ln hLI).1 hX'l
    obtain ⟨c₁, c₂⟩ := (mem_hyp_pp hLI).1 hX
    obtain ⟨e₁, e₂⟩ := (mem_hyp_pp hLI).1 hX'
    by_contra hne
    have h12 : s ≠ s' := by rintro rfl; exact hne rfl
    have h13 : s ≠ s₃ := by rintro rfl; linarith
    have h23 : s' ≠ s₃ := by rintro rfl; linarith
    exact two_roots hd2 h12 h13 h23 c₂ e₂ b₂
  · intro Y hY Y' hY' hYl hY'l
    obtain ⟨x, y, rfl⟩ := exists_coords hLI O Y
    obtain ⟨s, rfl, rfl⟩ := (mem_Ln hLI).1 hYl
    obtain ⟨x', y', rfl⟩ := exists_coords hLI O Y'
    obtain ⟨s', rfl, rfl⟩ := (mem_Ln hLI).1 hY'l
    obtain ⟨c₁, c₂⟩ := (mem_hyp_nn hLI).1 hY
    obtain ⟨e₁, e₂⟩ := (mem_hyp_nn hLI).1 hY'
    by_contra hne
    have h12 : s ≠ s' := by rintro rfl; exact hne rfl
    have h13 : s ≠ s₁ := by rintro rfl; linarith
    have h23 : s' ≠ s₁ := by rintro rfl; linarith
    exact two_roots hd2 h12 h13 h23 c₂ e₂ a₂

theorem c29_true : c29 := by
  intro O u v hLI a b ha hb
  have hl : ∀ x y : ℝ, O + x • u + y • v ∈ Ln (O + a • u) ((O - b • v) - (O + a • u)) ↔
      ∃ s : ℝ, x = a * (1 - s) ∧ y = -(s * b) := by
    intro x y
    rw [show (O - b • v) - (O + a • u) = (-a) • u + (-b) • v by module,
      show O + a • u = O + a • u + (0:ℝ) • v by simp, mem_Ln hLI]
    constructor
    · rintro ⟨s, h1, h2⟩; exact ⟨s, by rw [h1]; ring, by rw [h2]; ring⟩
    · rintro ⟨s, h1, h2⟩; exact ⟨s, by rw [h1]; ring, by rw [h2]; ring⟩
  have hab : a * b * (a * b)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  set D := √(1 + 4 / (a * b)) with hDdef
  have hD : D ^ 2 = 1 + 4 * (a * b)⁻¹ := by
    rw [hDdef, Real.sq_sqrt (by positivity), div_eq_mul_inv]
  have hD1 : 1 < D := by nlinarith [Real.sqrt_nonneg (1 + 4 / (a * b)), inv_pos.2 (mul_pos ha hb)]
  -- a point of the line with parameter `s` lies on `x y = 1` iff `s` is a root of `s² - s - 1/(ab)`
  have hroot : ∀ s : ℝ, a * (1 - s) * -(s * b) = 1 → (s - (1 - D) / 2) * (s - (1 + D) / 2) = 0 := by
    intro s h
    linear_combination (-(1/4 : ℝ)) * hD + (a * b)⁻¹ * h - (s ^ 2 - s) * hab
  have hval : ∀ s : ℝ, (s = (1 - D) / 2 ∨ s = (1 + D) / 2) → a * (1 - s) * -(s * b) = 1 := by
    rintro s (rfl | rfl) <;> linear_combination (a * b / 4) * hD + hab
  refine ⟨⟨O + (a * (1 - (1 - D) / 2)) • u + (-((1 - D) / 2 * b)) • v,
      ⟨(mem_hyp_pp hLI).2 ⟨by nlinarith, hval _ (Or.inl rfl)⟩, (hl _ _).2 ⟨_, rfl, rfl⟩⟩, ?_⟩,
    ⟨O + (a * (1 - (1 + D) / 2)) • u + (-((1 + D) / 2 * b)) • v,
      ⟨(mem_hyp_nn hLI).2 ⟨by nlinarith, hval _ (Or.inr rfl)⟩, (hl _ _).2 ⟨_, rfl, rfl⟩⟩, ?_⟩, ?_⟩
  · rintro X ⟨hX, hXl⟩
    obtain ⟨x, y, rfl⟩ := exists_coords hLI O X
    obtain ⟨s, rfl, rfl⟩ := (hl _ _).1 hXl
    obtain ⟨h1, h2⟩ := (mem_hyp_pp hLI).1 hX
    have : 0 < 1 - s := (pos_iff_pos_of_mul_pos h1).1 ha
    rcases mul_eq_zero.1 (hroot s h2) with h | h
    · rw [show s = (1 - D) / 2 by linarith]
    · exfalso; linarith
  · rintro X ⟨hX, hXl⟩
    obtain ⟨x, y, rfl⟩ := exists_coords hLI O X
    obtain ⟨s, rfl, rfl⟩ := (hl _ _).1 hXl
    obtain ⟨h1, h2⟩ := (mem_hyp_nn hLI).1 hX
    have : 1 - s < 0 := neg_of_mul_neg_right h1 ha.le
    rcases mul_eq_zero.1 (hroot s h2) with h | h
    · exfalso; linarith
    · rw [show s = (1 + D) / 2 by linarith]
  · intro X Y hX hXl hY hYl
    obtain ⟨x, y, rfl⟩ := exists_coords hLI O X
    obtain ⟨s, rfl, rfl⟩ := (hl _ _).1 hXl
    obtain ⟨x', y', rfl⟩ := exists_coords hLI O Y
    obtain ⟨s', rfl, rfl⟩ := (hl _ _).1 hYl
    obtain ⟨h1, h2⟩ := (mem_hyp_pp hLI).1 hX
    obtain ⟨h1', h2'⟩ := (mem_hyp_nn hLI).1 hY
    have hs1 : 0 < 1 - s := (pos_iff_pos_of_mul_pos h1).1 ha
    have hs2 : 1 - s' < 0 := neg_of_mul_neg_right h1' ha.le
    have hsum : s + s' = 1 := by
      have : a * b * ((s - s') * (s + s' - 1)) = 0 := by linear_combination h2 - h2'
      rcases mul_eq_zero.1 this with h | h
      · exfalso; exact (mul_pos ha hb).ne' h
      · rcases mul_eq_zero.1 h with h | h
        · exfalso; linarith
        · linarith
    have w : ∀ r : ℝ, O + (a * (1 - r)) • u + (-(r * b)) • v = O + a • u + r • ((-a) • u + (-b) • v) := by
      intro r; module
    have w' : ∀ r : ℝ, O + (a * (1 - r)) • u + (-(r * b)) • v = (O - b • v) + (r - 1) • ((-a) • u + (-b) • v) := by
      intro r; module
    rw [w s, w' s', dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, show s' - 1 = -s by linarith, abs_neg]

theorem c33_true : c33 := by
  intro O u v hLI B τ hT D σ hD hDl
  obtain ⟨t, c, ht, hc, rfl, rfl⟩ := touch_hyp hLI hT
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  obtain ⟨ε, c', hε, hc', rfl, rfl⟩ := conj_tan hLI ht hD hDl
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨⟨ε * c', by module⟩, ?_, ?_⟩
  · intro X hX Y hY hne ⟨k, hk⟩
    obtain ⟨x₁, y₁, rfl⟩ := exists_coords hLI O X
    obtain ⟨x₂, y₂, rfl⟩ := exists_coords hLI O Y
    have h1 := (mem_AA hLI).1 hX
    have h2 := (mem_AA hLI).1 hY
    rw [show k • (O + (ε * t) • u + (-(ε * t⁻¹)) • v - O) = (k * ε * t) • u + (-(k * ε * t⁻¹)) • v by module]
      at hk
    obtain ⟨hx, hy⟩ := diff_coords hLI hk
    have hk0 : k * ε ≠ 0 := by
      refine mul_ne_zero ?_ hε0
      rintro rfl; apply hne; rw [hx, hy]; simp
    have h3 : k * ε * (x₁ * x₂ * t⁻¹ - t) = 0 := by
      linear_combination x₁ * x₂ * hy - x₁ * h2 + x₂ * h1 + hx
    have hp : x₁ * x₂ = t ^ 2 := by
      have := (mul_eq_zero.1 h3).resolve_left hk0
      have h4 : x₁ * x₂ * (t * t⁻¹) = t * t := by linear_combination t * this
      rw [htt, mul_one] at h4; rw [h4]; ring
    refine ⟨(y₁ + y₂) * t / 2, ?_⟩
    rw [midpoint_coords, show O + ((y₁ + y₂) * t / 2) • (O + t • u + t⁻¹ • v - O) =
      O + ((y₁ + y₂) * t / 2 * t) • u + ((y₁ + y₂) * t / 2 * t⁻¹) • v by module]
    have ea : (x₁ + x₂) / 2 = (y₁ + y₂) * t / 2 * t := by
      linear_combination (-(x₂ * h1 + x₁ * h2)) / 2 + ((y₁ + y₂) / 2) * hp
    have eb : (y₁ + y₂) / 2 = (y₁ + y₂) * t / 2 * t⁻¹ := by
      linear_combination (-(y₁ + y₂) / 2) * htt
    rw [ea, eb]
  · intro X hX Y hY hne ⟨k, hk⟩
    obtain ⟨x₁, y₁, rfl⟩ := exists_coords hLI O X
    obtain ⟨x₂, y₂, rfl⟩ := exists_coords hLI O Y
    have h1 := (mem_CC hLI).1 hX
    have h2 := (mem_CC hLI).1 hY
    rw [show k • (O + t • u + t⁻¹ • v - O) = (k * t) • u + (k * t⁻¹) • v by module] at hk
    obtain ⟨rfl, rfl⟩ := diff_coords hLI hk
    have hk0 : k ≠ 0 := by rintro rfl; apply hne; simp
    have h3 : k * (x₁ * t⁻¹ + t * y₁ + k) = 0 := by linear_combination h2 - h1 - k ^ 2 * htt
    have hk' : k = -(x₁ * t⁻¹ + t * y₁) := by
      have := (mul_eq_zero.1 h3).resolve_left hk0; linarith
    subst hk'
    refine ⟨ε * (x₁ * t⁻¹ - t * y₁) / 2, ?_⟩
    rw [midpoint_coords]
    rcases hε with rfl | rfl
    · rw [show O + ((1 : ℝ) * (x₁ * t⁻¹ - t * y₁) / 2) • (O + (1 * t) • u + (-(1 * t⁻¹)) • v - O) =
        O + ((x₁ * t⁻¹ - t * y₁) / 2 * t) • u + (-((x₁ * t⁻¹ - t * y₁) / 2 * t⁻¹)) • v by module]
      congr 3 <;> field_simp <;> ring
    · rw [show O + ((-1 : ℝ) * (x₁ * t⁻¹ - t * y₁) / 2) • (O + (-1 * t) • u + (-(-1 * t⁻¹)) • v - O) =
        O + ((x₁ * t⁻¹ - t * y₁) / 2 * t) • u + (-((x₁ * t⁻¹ - t * y₁) / 2 * t⁻¹)) • v by module]
      congr 3 <;> field_simp <;> ring

theorem c34_true : c34 := by
  intro O u v hLI B τ hT D σ hD hDl
  obtain ⟨t, c, ht, hc, rfl, rfl⟩ := touch_hyp hLI hT
  obtain ⟨ε, c', hε, hc', rfl, rfl⟩ := conj_tan hLI ht hD hDl
  rcases hε with rfl | rfl
  · refine ⟨O + (2 * t) • u + (0:ℝ) • v, (on_tan hLI hc).2 ⟨1, by ring, by ring⟩,
      (mem_Ln hLI).2 ⟨1 / c', by field_simp <;> ring, by field_simp <;> ring⟩, Or.inl ⟨2 * t, by simp⟩⟩
  · refine ⟨O + (0:ℝ) • u + (2 * t⁻¹) • v, (on_tan hLI hc).2 ⟨-1, by ring, by ring⟩,
      (mem_Ln hLI).2 ⟨-1 / c', by field_simp <;> ring, by field_simp <;> ring⟩, Or.inr ⟨2 * t⁻¹, by simp⟩⟩

theorem c35_true : c35 := by
  intro O u v hLI B hB X hX P Q hP hQ hPl hQl
  obtain ⟨t, ht, rfl⟩ := hB
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  obtain ⟨x, y, rfl⟩ := exists_coords hLI O X
  have hxy := (mem_CC hLI).1 hX
  obtain ⟨p, rfl⟩ := hP
  obtain ⟨q, rfl⟩ := hQ
  obtain ⟨s₁, hs₁⟩ := hPl
  obtain ⟨s₂, hs₂⟩ := hQl
  have hw : O + t • u + t⁻¹ • v - O = t • u + t⁻¹ • v := by abel
  rw [hw] at hs₁ hs₂
  obtain ⟨-, e1⟩ := coords_eq' hLI ((show O + p • u + (0:ℝ) • v = O + p • u by simp).trans
    (hs₁.trans (show O + x • u + y • v + s₁ • (t • u + t⁻¹ • v) =
      O + (x + s₁ * t) • u + (y + s₁ * t⁻¹) • v by module)))
  obtain ⟨e2, -⟩ := coords_eq' hLI ((show O + (0:ℝ) • u + q • v = O + q • v by simp).trans
    (hs₂.trans (show O + x • u + y • v + s₂ • (t • u + t⁻¹ • v) =
      O + (x + s₂ * t) • u + (y + s₂ * t⁻¹) • v by module)))
  have hs1 : s₁ = -(y * t) := by linear_combination -s₁ * htt - t * e1
  have hs2 : s₂ = -(x * t⁻¹) := by linear_combination -s₂ * htt - t⁻¹ * e2
  have hab : |s₁| * |s₂| = 1 := by
    rw [← abs_mul, hs1, hs2, show -(y * t) * -(x * t⁻¹) = -1 by linear_combination t * t⁻¹ * hxy - htt]
    norm_num
  rw [dist_comm, dist_eq_norm, hs₁, add_sub_cancel_left, dist_comm (O + x • u + y • v), dist_eq_norm, hs₂,
    add_sub_cancel_left, dist_comm, dist_eq_norm, hw, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    show |s₁| * ‖t • u + t⁻¹ • v‖ * (|s₂| * ‖t • u + t⁻¹ • v‖) = (|s₁| * |s₂|) * ‖t • u + t⁻¹ • v‖ ^ 2 by ring,
    hab, one_mul]

theorem c36_true : c36 := by
  intro O u v hLI B hB K hK L hL M hM hKl hLl
  obtain ⟨t, ht, rfl⟩ := hB
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  obtain ⟨m₁, m₂, rfl⟩ := exists_coords hLI O M
  have hm := (mem_CC hLI).1 hM
  have hw : O + t • u + t⁻¹ • v - O = t • u + t⁻¹ • v := by abel
  obtain ⟨s₁, rfl⟩ := hKl
  obtain ⟨s₂, rfl⟩ := hLl
  rw [hw] at hK hL ⊢
  rw [show O + m₁ • u + m₂ • v + s₁ • (t • u + t⁻¹ • v) = O + (m₁ + s₁ * t) • u + (m₂ + s₁ * t⁻¹) • v by module]
    at hK
  rw [show O + m₁ • u + m₂ • v + s₂ • (t • u + t⁻¹ • v) = O + (m₁ + s₂ * t) • u + (m₂ + s₂ * t⁻¹) • v by module]
    at hL
  obtain ⟨k1, k2⟩ := (mem_hyp_pp hLI).1 hK
  obtain ⟨l1, l2⟩ := (mem_hyp_nn hLI).1 hL
  have q1 : s₁ ^ 2 + (m₁ * t⁻¹ + t * m₂) * s₁ - 2 = 0 := by linear_combination k2 - hm - s₁ ^ 2 * htt
  have q2 : s₂ ^ 2 + (m₁ * t⁻¹ + t * m₂) * s₂ - 2 = 0 := by linear_combination l2 - hm - s₂ ^ 2 * htt
  have hne : s₁ - s₂ ≠ 0 := by
    intro h; have : s₁ = s₂ := by linarith
    subst this; linarith
  have hsum : s₁ + s₂ + (m₁ * t⁻¹ + t * m₂) = 0 :=
    (mul_eq_zero.1 (show (s₁ - s₂) * (s₁ + s₂ + (m₁ * t⁻¹ + t * m₂)) = 0 by linear_combination q1 - q2)).resolve_left hne
  have hprod : s₁ * s₂ = -2 := by linear_combination s₁ * hsum - q1
  have hab : |s₁| * |s₂| = 2 := by rw [← abs_mul, hprod]; norm_num
  rw [dist_eq_norm, add_sub_cancel_left, dist_comm (O + m₁ • u + m₂ • v), dist_eq_norm, add_sub_cancel_left,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    show |s₁| * ‖t • u + t⁻¹ • v‖ * (|s₂| * ‖t • u + t⁻¹ • v‖) = (|s₁| * |s₂|) * ‖t • u + t⁻¹ • v‖ ^ 2 by ring,
    hab, dist_comm O, dist_eq_norm, hw]

theorem c37_true : c37 := by
  intro O u v hLI a b c d hab hcd hac had hbc hbd h1 h2 h3 h4
  have hS : (a + b) - (c + d) ≠ 0 := by
    intro hS
    apply noint hab hcd hac had hbc hbd h1 h2 h3 h4 (x := (a + b) / 2)
    · nlinarith [sq_nonneg (a - b)]
    · have : c + d = a + b := by linarith
      nlinarith [sq_nonneg (c - d)]
  set x₀ := (a * b - c * d) / ((a + b) - (c + d)) with hx₀
  have hx0 : ((a + b) - (c + d)) * x₀ = a * b - c * d := by rw [hx₀]; field_simp
  have hfg : (x₀ - a) * (x₀ - b) = (x₀ - c) * (x₀ - d) := by linear_combination -hx0
  have hpos : 0 < (x₀ - a) * (x₀ - b) := by
    by_contra hn; push Not at hn
    exact noint hab hcd hac had hbc hbd h1 h2 h3 h4 hn (hfg ▸ hn)
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hdc : d - c ≠ 0 := sub_ne_zero.2 hcd.symm
  refine ⟨O + x₀ • u + ((a + b) * x₀ - a * b) • v, ?_, ?_, ?_, ?_⟩
  · rw [show (O + b • u + b ^ 2 • v) - (O + a • u + a ^ 2 • v) = (b - a) • u + (b ^ 2 - a ^ 2) • v by module,
      mem_Ln hLI]
    refine ⟨(x₀ - a) / (b - a), by field_simp <;> ring, ?_⟩
    rw [show (x₀ - a) / (b - a) * (b ^ 2 - a ^ 2) = (x₀ - a) * (a + b) by field_simp; ring]; ring
  · rw [show (O + d • u + d ^ 2 • v) - (O + c • u + c ^ 2 • v) = (d - c) • u + (d ^ 2 - c ^ 2) • v by module,
      mem_Ln hLI]
    refine ⟨(x₀ - c) / (d - c), by field_simp <;> ring, ?_⟩
    rw [show (x₀ - c) / (d - c) * (d ^ 2 - c ^ 2) = (x₀ - c) * (c + d) by field_simp; ring]
    linear_combination hx0
  · rw [mem_parab hLI]; intro h; nlinarith
  · rw [mem_parabIn hLI]; intro h; nlinarith

theorem c38_true : c38 := by
  intro O u v hLI a b c d ha hb hc hd hab hcd hac had hbc hbd h1 h2 h3 h4
  obtain ⟨p1, p2, p3, p4, p5⟩ := P38_all ha hb hc hd hab hcd hac had hbc hbd h1 h2 h3 h4
  set x₀ := x38 a b c d with hx₀
  have hDn : c * d - a * b ≠ 0 := by
    intro h; rw [hx₀, x38, h, div_zero] at p1; exact lt_irrefl _ p1
  have hx0 : (c * d - a * b) * x₀ = c * d * (a + b) - a * b * (c + d) := by rw [hx₀, x38]; field_simp
  have ha0 := ha.ne'; have hb0 := hb.ne'; have hc0 := hc.ne'; have hd0 := hd.ne'
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hdc : d - c ≠ 0 := sub_ne_zero.2 hcd.symm
  have hy : (a + b - x₀) / (a * b) = (c + d - x₀) / (c * d) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; linear_combination -hx0
  have hlt : x₀ * ((a + b - x₀) / (a * b)) < 1 := by
    rw [show x₀ * ((a + b - x₀) / (a * b)) = 1 - (x₀ - a) * (x₀ - b) / (a * b) by field_simp; ring]
    have := div_pos p4 (mul_pos ha hb); linarith
  refine ⟨O + x₀ • u + ((a + b - x₀) / (a * b)) • v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (O + b • u + b⁻¹ • v) - (O + a • u + a⁻¹ • v) = (b - a) • u + (b⁻¹ - a⁻¹) • v by module,
      mem_Ln hLI]
    exact ⟨(x₀ - a) / (b - a), by field_simp <;> ring, by field_simp <;> ring⟩
  · rw [show (O + d • u + d⁻¹ • v) - (O + c • u + c⁻¹ • v) = (d - c) • u + (d⁻¹ - c⁻¹) • v by module,
      mem_Ln hLI, hy]
    exact ⟨(x₀ - c) / (d - c), by field_simp <;> ring, by field_simp <;> ring⟩
  · rw [mem_hyp_pp hLI]; rintro ⟨-, h⟩; linarith
  · rw [mem_hypIn hLI]; rintro ⟨-, h⟩; linarith
  · rw [mem_sector_pp hLI]
    exact ⟨p1, div_pos (by linarith) (mul_pos ha hb)⟩

theorem c45_true : c45 := by
  intro O u v hLI P d Q e T hP hQ hTP hTQ
  obtain ⟨α₁, β₁, γ₁, a1, b1, g1, h1⟩ := lineA hLI hP
  obtain ⟨α₂, β₂, γ₂, a2, b2, g2, h2⟩ := lineA (LI_nn hLI) hQ
  obtain ⟨x, y, rfl⟩ := exists_coords hLI O T
  have e1 := h1 x y hTP
  have e2 := h2 (-x) (-y) (by rw [show O + (-x) • -u + (-y) • -v = O + x • u + y • v by module]; exact hTQ)
  rcases lt_trichotomy x 0 with hx | hx | hx
  · right; rw [mem_sector_np hLI]
    have : 0 < β₁ * y := by nlinarith [mul_pos a1 (neg_pos.2 hx)]
    exact ⟨hx, (pos_iff_pos_of_mul_pos this).1 b1⟩
  · exfalso; subst hx
    have : 0 < β₁ * y := by linarith
    have : 0 < β₂ * -y := by linarith
    nlinarith
  · left; rw [mem_sector_pn hLI]
    have : 0 < β₂ * -y := by nlinarith [mul_pos a2 hx]
    exact ⟨hx, by linarith [(pos_iff_pos_of_mul_pos this).1 b2]⟩

theorem c44_true : c44 := by
  intro O u v hLI A B τ σ hA hB
  obtain ⟨t, c, ht, hc, rfl, rfl⟩ := touch_hyp hLI hA
  obtain ⟨s, c', hs, hc', rfl, rfl⟩ := touch_hyp (LI_nn hLI) hB
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  rw [show O + s • -u + s⁻¹ • -v = O + (-s) • u + (-s⁻¹) • v by module,
    show (c' * s) • -u + (-(c' * s⁻¹)) • -v = (-(c' * s)) • u + (c' * s⁻¹) • v by module,
    show O + (-s) • u + (-s⁻¹) • v - (O + t • u + t⁻¹ • v) = (-s - t) • u + (-s⁻¹ - t⁻¹) • v by module]
  constructor
  · intro hO
    have hO' : O + (0:ℝ) • u + (0:ℝ) • v ∈ Ln (O + t • u + t⁻¹ • v) ((-s - t) • u + (-s⁻¹ - t⁻¹) • v) := by
      simpa using hO
    obtain ⟨k, e1, e2⟩ := (mem_Ln hLI).1 hO'
    have hst : s = t := by linear_combination e1 - s * t * e2 + (k * s - s) * htt + k * t * hss
    subst hst
    refine ⟨-c' / c, ?_⟩
    rw [smul_add, smul_smul, smul_smul, show -c' / c * (c * s) = -(c' * s) by field_simp,
      show -c' / c * -(c * s⁻¹) = c' * s⁻¹ by field_simp]
  · intro hO
    have hst : s - t ≠ 0 := by
      intro h0
      have e : s = t := by linarith
      rw [e] at hO
      apply hO
      have : O + (0:ℝ) • u + (0:ℝ) • v ∈ Ln (O + t • u + t⁻¹ • v) ((-t - t) • u + (-t⁻¹ - t⁻¹) • v) :=
        (mem_Ln hLI).2 ⟨1 / 2, by ring, by ring⟩
      simpa using this
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, (s - t) * δ = 1 := ⟨_, mul_inv_cancel₀ hst⟩
    have hcc : c' * c'⁻¹ = 1 := mul_inv_cancel₀ hc'
    have notL : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → O + ((1 - r) * (2 * s * t * δ)) • u + ((1 - r) * (-2 * δ)) • v ∉
        Ln (O + t • u + t⁻¹ • v) ((-s - t) • u + (-s⁻¹ - t⁻¹) • v) := by
      intro r h0 h1 hL
      obtain ⟨k, hx, hy⟩ := (mem_Ln hLI).1 hL
      have key : s * t * ((1 - r) * (-2 * δ)) - (1 - r) * (2 * s * t * δ) = s - t := by
        linear_combination s * t * hy - hx + s * htt - k * t * hss - k * s * htt
      have : (1 - r) * (4 * s * t) + (s - t) ^ 2 = 0 := by
        linear_combination -(s - t) * key - (1 - r) * 4 * s * t * hδ
      have h2 : 0 < (s - t) ^ 2 := by positivity
      have h3 : 0 ≤ (1 - r) * (4 * s * t) := mul_nonneg (by linarith) (by positivity)
      linarith
    refine ⟨O + (2 * s * t * δ) • u + (-2 * δ) • v, (on_tan hLI hc).2 ⟨(s + t) * δ, ?_, ?_⟩,
      (mem_Ln hLI).2 ⟨-((s + t) * δ) * c'⁻¹, ?_, ?_⟩, ?_, hO, ?_⟩
    · linear_combination t * hδ
    · linear_combination t⁻¹ * hδ + 2 * δ * htt
    · linear_combination -s * hδ - (s ^ 2 * δ + s * t * δ) * hcc
    · linear_combination (s + t) * δ * s⁻¹ * hcc - s⁻¹ * hδ + 2 * δ * hss
    · have := notL 0 le_rfl zero_le_one
      rwa [sub_zero, one_mul, one_mul] at this
    · intro r h0 h1
      rw [show O + (2 * s * t * δ) • u + (-2 * δ) • v + r • (O - (O + (2 * s * t * δ) • u + (-2 * δ) • v)) =
        O + ((1 - r) * (2 * s * t * δ)) • u + ((1 - r) * (-2 * δ)) • v by module]
      exact notL r h0 h1

theorem c48_true : c48 := by
  intro O u v hLI B τ C D hT hC hD hCD hk
  obtain ⟨t, c, ht, hc, rfl, rfl⟩ := touch_hyp hLI hT
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hPw : c * t + t ^ 2 * (-(c * t⁻¹)) = 0 := by linear_combination (-c * t) * htt
  have hbis : ∀ x₁ y₁ x₂ y₂ k : ℝ, x₁ * y₁ = 1 → x₂ * y₂ = 1 → O + x₁ • u + y₁ • v ≠ O + x₂ • u + y₂ • v →
      (O + x₂ • u + y₂ • v) - (O + x₁ • u + y₁ • v) = k • ((c * t) • u + (-(c * t⁻¹)) • v) →
      x₁ + x₂ = t ^ 2 * (y₁ + y₂) := by
    intro x₁ y₁ x₂ y₂ k h1 h2 hne hk
    rw [show k • ((c * t) • u + (-(c * t⁻¹)) • v) = (k * (c * t)) • u + (k * (-(c * t⁻¹))) • v by module] at hk
    obtain ⟨hx, hy⟩ := diff_coords hLI hk
    exact bisAA h1 h2 (by rintro ⟨rfl, rfl⟩; exact hne rfl) hx hy hPw
  obtain ⟨xc, yc, rfl⟩ := exists_coords hLI O C
  obtain ⟨xd, yd, rfl⟩ := exists_coords hLI O D
  obtain ⟨hc1, hc2⟩ := (mem_hyp_nn hLI).1 hC
  obtain ⟨hd1, hd2⟩ := (mem_hyp_nn hLI).1 hD
  obtain ⟨k, hk⟩ := hk
  have hM := hbis xc yc xd yd k hc2 hd2 hCD hk
  have hyc : yc < 0 := by nlinarith
  have hyd : yd < 0 := by nlinarith
  have e1 : t = t ^ 2 * t⁻¹ := by rw [pow_two, mul_assoc, htt, mul_one]
  have e2 : (xc + xd) / 2 = t ^ 2 * ((yc + yd) / 2) := by linear_combination hM / 2
  have hyne : t⁻¹ ≠ (yc + yd) / 2 := by have := inv_pos.2 ht; intro h; linarith
  have ht0 : t ≠ 0 := ht.ne'
  have hbis2 : ∀ S : Set Pt, S ⊆ hyp O u v ∪ hyp O (-u) (-v) → Bisects S
      (Ln (O + t • u + t⁻¹ • v) (midpoint ℝ (O + xc • u + yc • v) (O + xd • u + yd • v) - (O + t • u + t⁻¹ • v)))
      ((c * t) • u + (-(c * t⁻¹)) • v) := by
    intro S hS X hX Y hY hne ⟨k', hk'⟩
    obtain ⟨x₁, y₁, rfl⟩ := exists_coords hLI O X
    obtain ⟨x₂, y₂, rfl⟩ := exists_coords hLI O Y
    have h := hbis x₁ y₁ x₂ y₂ k' ((mem_AA hLI).1 (hS hX)) ((mem_AA hLI).1 (hS hY)) hne hk'
    rw [midpoint_coords, midpoint_coords, e2, show (x₁ + x₂) / 2 = t ^ 2 * ((y₁ + y₂) / 2) by
      linear_combination h / 2]
    exact onDiam hLI e1 rfl hyne _
  have hx2 : t ^ 2 * -t⁻¹ = -t := by linear_combination (-t) * htt
  refine ⟨⟨_, hT.1, 0, by simp⟩, ⟨O + (t ^ 2 * -t⁻¹) • u + (-t⁻¹) • v,
    (mem_hyp_nn hLI).2 ⟨by rw [hx2]; linarith, by linear_combination (t * t⁻¹ + 1) * htt⟩, ?_⟩,
    O + t • u + t⁻¹ • v, midpoint ℝ (O + xc • u + yc • v) (O + xd • u + yd • v) - (O + t • u + t⁻¹ • v),
    (c * t) • u + (-(c * t⁻¹)) • v, ?_, rfl, hT.2.1,
    ⟨O + (t / 2) • u + (t / 2)⁻¹ • v, ⟨t / 2, by linarith, rfl⟩, O + (2 * t) • u + (2 * t)⁻¹ • v,
      ⟨2 * t, by linarith, rfl⟩, ?_, 3 / (2 * c), ?_⟩, ⟨_, hC, _, hD, hCD, k, hk⟩,
    hbis2 _ Set.subset_union_left, hbis2 _ Set.subset_union_right⟩
  · rw [midpoint_coords, e2]; exact onDiam hLI e1 rfl hyne _
  · rw [midpoint_coords]; intro h0
    exact hyne (coords_eq' hLI (sub_eq_zero.1 h0)).2.symm
  · intro h0
    have := (coords_eq' hLI h0).1
    exact ht0 (by linarith)
  · rw [show O + (2 * t) • u + (2 * t)⁻¹ • v - (O + (t / 2) • u + (t / 2)⁻¹ • v) =
        (2 * t - t / 2) • u + ((2 * t)⁻¹ - (t / 2)⁻¹) • v by module,
      show (3 / (2 * c)) • ((c * t) • u + (-(c * t⁻¹)) • v) =
        (3 / (2 * c) * (c * t)) • u + (3 / (2 * c) * (-(c * t⁻¹))) • v by module]
    exact vec2' (by field_simp; ring) (by field_simp; ring)

theorem c50_true : c50 := by
  intro O u v hLI A B C D hA hB hAB hC hD hCD hk
  obtain ⟨xa, ya, rfl⟩ := exists_coords hLI O A
  obtain ⟨xb, yb, rfl⟩ := exists_coords hLI O B
  obtain ⟨xc, yc, rfl⟩ := exists_coords hLI O C
  obtain ⟨xd, yd, rfl⟩ := exists_coords hLI O D
  obtain ⟨ha1, ha2⟩ := (mem_hyp_pp hLI).1 hA
  obtain ⟨hb1, hb2⟩ := (mem_hyp_pp hLI).1 hB
  obtain ⟨hc1, hc2⟩ := (mem_hyp_nn hLI).1 hC
  obtain ⟨hd1, hd2⟩ := (mem_hyp_nn hLI).1 hD
  have hPw : (xb - xa) + xa * xb * (yb - ya) = 0 := by linear_combination xa * hb2 - xb * ha2
  have hbis : ∀ x₁ y₁ x₂ y₂ k : ℝ, x₁ * y₁ = 1 → x₂ * y₂ = 1 → O + x₁ • u + y₁ • v ≠ O + x₂ • u + y₂ • v →
      (O + x₂ • u + y₂ • v) - (O + x₁ • u + y₁ • v) = k • ((O + xb • u + yb • v) - (O + xa • u + ya • v)) →
      x₁ + x₂ = xa * xb * (y₁ + y₂) := by
    intro x₁ y₁ x₂ y₂ k h1 h2 hne hk
    rw [show k • ((O + xb • u + yb • v) - (O + xa • u + ya • v)) = (k * (xb - xa)) • u + (k * (yb - ya)) • v by
      module] at hk
    obtain ⟨hx, hy⟩ := diff_coords hLI hk
    exact bisAA h1 h2 (by rintro ⟨rfl, rfl⟩; exact hne rfl) hx hy hPw
  obtain ⟨k, hk⟩ := hk
  have hM1 := hbis xa ya xb yb 1 ha2 hb2 hAB (one_smul ℝ _).symm
  have hM2 := hbis xc yc xd yd k hc2 hd2 hCD hk
  have hya : 0 < ya := by nlinarith
  have hyb : 0 < yb := by nlinarith
  have hyc : yc < 0 := by nlinarith
  have hyd : yd < 0 := by nlinarith
  have e1 : (xa + xb) / 2 = xa * xb * ((ya + yb) / 2) := by linear_combination hM1 / 2
  have e2 : (xc + xd) / 2 = xa * xb * ((yc + yd) / 2) := by linear_combination hM2 / 2
  have hyne : (ya + yb) / 2 ≠ (yc + yd) / 2 := by intro h; linarith
  have hbis2 : ∀ S : Set Pt, S ⊆ hyp O u v ∪ hyp O (-u) (-v) → Bisects S
      (Ln (midpoint ℝ (O + xa • u + ya • v) (O + xb • u + yb • v))
        (midpoint ℝ (O + xc • u + yc • v) (O + xd • u + yd • v) -
          midpoint ℝ (O + xa • u + ya • v) (O + xb • u + yb • v)))
      ((O + xb • u + yb • v) - (O + xa • u + ya • v)) := by
    intro S hS X hX Y hY hne ⟨k', hk'⟩
    obtain ⟨x₁, y₁, rfl⟩ := exists_coords hLI O X
    obtain ⟨x₂, y₂, rfl⟩ := exists_coords hLI O Y
    have h := hbis x₁ y₁ x₂ y₂ k' ((mem_AA hLI).1 (hS hX)) ((mem_AA hLI).1 (hS hY)) hne hk'
    rw [midpoint_coords, midpoint_coords, midpoint_coords, e1, e2,
      show (x₁ + x₂) / 2 = xa * xb * ((y₁ + y₂) / 2) by linear_combination h / 2]
    exact onDiam hLI rfl rfl hyne _
  obtain ⟨y, hy, hPy⟩ := inv_sqrt' (mul_pos ha1 hb1)
  refine ⟨⟨O + (xa * xb * y) • u + y • v, (mem_hyp_pp hLI).2 ⟨mul_pos (mul_pos ha1 hb1) hy, hPy⟩, ?_⟩,
    ⟨O + (xa * xb * -y) • u + (-y) • v, (mem_hyp_nn hLI).2 ⟨by nlinarith [mul_pos ha1 hb1],
      by linear_combination hPy⟩, ?_⟩,
    midpoint ℝ (O + xa • u + ya • v) (O + xb • u + yb • v),
    midpoint ℝ (O + xc • u + yc • v) (O + xd • u + yd • v) - midpoint ℝ (O + xa • u + ya • v) (O + xb • u + yb • v),
    (O + xb • u + yb • v) - (O + xa • u + ya • v), ?_, rfl, sub_ne_zero.2 (Ne.symm hAB),
    ⟨_, hA, _, hB, hAB, 1, (one_smul ℝ _).symm⟩, ⟨_, hC, _, hD, hCD, k, hk⟩,
    hbis2 _ Set.subset_union_left, hbis2 _ Set.subset_union_right⟩
  · rw [midpoint_coords, midpoint_coords, e1, e2]; exact onDiam hLI rfl rfl hyne _
  · rw [midpoint_coords, midpoint_coords, e1, e2]; exact onDiam hLI rfl rfl hyne _
  · rw [midpoint_coords, midpoint_coords]; intro h0
    exact hyne (coords_eq' hLI (sub_eq_zero.1 h0)).2.symm

theorem c49_true : c49 := by
  intro O u v hLI L hL A hA hAL C D hC hD hCD hN σ hσ
  obtain ⟨P₀, d, w, hd, rfl, hw, ⟨X₀, hX₀, Y₀, hY₀, hne₀, k₀, hk₀⟩, hbis⟩ := hL
  obtain ⟨t, c', ht, hc', rfl, rfl⟩ := touch_hyp hLI hσ
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  obtain ⟨w₁, w₂, hw'⟩ := exists_coords hLI 0 w
  rw [zero_add] at hw'; subst hw'
  obtain ⟨x₁, y₁, rfl⟩ := exists_coords hLI O X₀
  obtain ⟨x₂, y₂, rfl⟩ := exists_coords hLI O Y₀
  have h1 := (mem_AA hLI).1 hX₀
  have h2 := (mem_AA hLI).1 hY₀
  have hk0c := hk₀
  rw [show k₀ • (w₁ • u + w₂ • v) = (k₀ * w₁) • u + (k₀ * w₂) • v by module] at hk₀
  obtain ⟨ex, ey⟩ := diff_coords hLI hk₀
  have hx1 : x₁ ≠ 0 := by rintro rfl; simp at h1
  have hy1 : y₁ ≠ 0 := by rintro rfl; simp at h1
  have hw2 : w₂ ≠ 0 := by
    intro h0
    apply hne₀
    have hy : y₂ = y₁ := by rw [ey, h0]; ring
    have hx : x₂ = x₁ := by
      have : x₂ * y₁ = x₁ * y₁ := by rw [h1, ← h2, hy]
      exact mul_right_cancel₀ hy1 this
    rw [hx, hy]
  obtain ⟨P, hPw⟩ : ∃ P : ℝ, w₁ + P * w₂ = 0 := ⟨-w₁ * w₂⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hw2]; ring⟩
  have hm1 : x₁ + x₂ = P * (y₁ + y₂) :=
    bisAA h1 h2 (by rintro ⟨hx, hy⟩; apply hne₀; rw [hx, hy]) ex ey hPw
  have M1 : O + ((x₁ + x₂) / 2) • u + ((y₁ + y₂) / 2) • v ∈ Ln P₀ d := by
    rw [← midpoint_coords]; exact hbis _ hX₀ _ hY₀ hne₀ ⟨k₀, hk0c⟩
  have hL3 : ∀ x y : ℝ, O + x • u + y • v ∈ Ln P₀ d → x = P * y := by
    by_cases hz : x₁ + x₂ = 0 ∧ y₁ + y₂ = 0
    · obtain ⟨hz1, hz2⟩ := hz
      have hx2 : x₂ = -x₁ := by linarith
      have hy2 : y₂ = -y₁ := by linarith
      have hP : x₁ = -(P * y₁) := by
        linear_combination (-(1:ℝ) / 2) * (ex - hx2 + P * (ey - hy2) + k₀ * hPw)
      have hX : O + (2 * x₁) • u + (y₁ / 2) • v ∈ hyp O u v ∪ hyp O (-u) (-v) :=
        (mem_AA hLI).2 (by linear_combination h1)
      have hY : O + (-x₁ / 2) • u + (-2 * y₁) • v ∈ hyp O u v ∪ hyp O (-u) (-v) :=
        (mem_AA hLI).2 (by linear_combination h1)
      have hne : O + (2 * x₁) • u + (y₁ / 2) • v ≠ O + (-x₁ / 2) • u + (-2 * y₁) • v := by
        intro h; apply hx1; have := (coords_eq' hLI h).1; linarith
      have hdiff : (O + (-x₁ / 2) • u + (-2 * y₁) • v) - (O + (2 * x₁) • u + (y₁ / 2) • v) =
          (5 / 4 * k₀) • (w₁ • u + w₂ • v) := by
        rw [show (5 / 4 * k₀) • (w₁ • u + w₂ • v) = (5 / 4 * (k₀ * w₁)) • u + (5 / 4 * (k₀ * w₂)) • v by module,
          show k₀ * w₁ = -2 * x₁ by linarith, show k₀ * w₂ = -2 * y₁ by linarith]
        module
      have M2 := hbis _ hX _ hY hne ⟨_, hdiff⟩
      rw [midpoint_coords] at M2
      exact L3 hLI M1 M2 (by linear_combination hm1 / 2) (by linear_combination (3 / 4 : ℝ) * hP)
        (by rintro ⟨h, -⟩; apply hx1; linarith)
    · have hX : O + (-x₁) • u + (-y₁) • v ∈ hyp O u v ∪ hyp O (-u) (-v) :=
        (mem_AA hLI).2 (by linear_combination h1)
      have hY : O + (-x₂) • u + (-y₂) • v ∈ hyp O u v ∪ hyp O (-u) (-v) :=
        (mem_AA hLI).2 (by linear_combination h2)
      have hne : O + (-x₁) • u + (-y₁) • v ≠ O + (-x₂) • u + (-y₂) • v := by
        intro h; apply hne₀
        obtain ⟨a, b⟩ := coords_eq' hLI h
        rw [show x₂ = x₁ by linarith, show y₂ = y₁ by linarith]
      have hdiff : (O + (-x₂) • u + (-y₂) • v) - (O + (-x₁) • u + (-y₁) • v) = (-k₀) • (w₁ • u + w₂ • v) := by
        rw [show (O + (-x₂) • u + (-y₂) • v) - (O + (-x₁) • u + (-y₁) • v) =
          -((O + x₂ • u + y₂ • v) - (O + x₁ • u + y₁ • v)) by module, hk0c]
        module
      have M2 := hbis _ hX _ hY hne ⟨_, hdiff⟩
      rw [midpoint_coords] at M2
      exact L3 hLI M1 M2 (by linear_combination hm1 / 2) (by linear_combination -hm1 / 2)
        (by rintro ⟨a, b⟩; apply hz; constructor <;> linarith)
  have hA' := hL3 t t⁻¹ hAL
  obtain ⟨xc, yc, rfl⟩ := exists_coords hLI O C
  obtain ⟨xd, yd, rfl⟩ := exists_coords hLI O D
  obtain ⟨hc1, hc2⟩ := (mem_hyp_nn hLI).1 hC
  obtain ⟨hd1, hd2⟩ := (mem_hyp_nn hLI).1 hD
  rw [midpoint_coords] at hN
  have hN' := hL3 _ _ hN
  have hP : P = t ^ 2 := by linear_combination -t * hA' - P * htt
  have hxx : xc * xd = t ^ 2 := by
    have h3 : (xc + xd) * (xc * xd - P) = 0 := by
      linear_combination (2 * xc * xd) * hN' + P * xd * hc2 + P * xc * hd2
    have := (mul_eq_zero.1 h3).resolve_left (by linarith : xc + xd < 0).ne
    rw [← hP]; linarith
  have hcc : c' * c'⁻¹ = 1 := mul_inv_cancel₀ hc'
  refine ⟨(xd - xc) * c'⁻¹ * t⁻¹, ?_⟩
  rw [show O + xd • u + yd • v - (O + xc • u + yc • v) = (xd - xc) • u + (yd - yc) • v by module,
    show ((xd - xc) * c'⁻¹ * t⁻¹) • ((c' * t) • u + (-(c' * t⁻¹)) • v) =
      ((xd - xc) * c'⁻¹ * t⁻¹ * (c' * t)) • u + ((xd - xc) * c'⁻¹ * t⁻¹ * (-(c' * t⁻¹))) • v by module]
  have ea : xd - xc = (xd - xc) * c'⁻¹ * t⁻¹ * (c' * t) := by
    linear_combination -(xd - xc) * (t * t⁻¹) * hcc - (xd - xc) * htt
  have eb : yd - yc = (xd - xc) * c'⁻¹ * t⁻¹ * (-(c' * t⁻¹)) := by
    linear_combination -(yd - yc) * (t * t⁻¹ + 1) * htt - t⁻¹ ^ 2 * (yd - yc) * hxx +
      t⁻¹ ^ 2 * (xc * hd2 - xd * hc2) + (xd - xc) * t⁻¹ ^ 2 * hcc
  rw [← ea, ← eb]

theorem c39_true : c39 := by
  intro O u v hLI A B C D X hA hB hC hD hAXB _ hpar hOA _ ⟨hX1, hX2⟩
  obtain ⟨a₁, a₂, rfl, ha⟩ := ell_coords hA
  obtain ⟨b₁, b₂, rfl, hb⟩ := ell_coords hB
  obtain ⟨c₁, c₂, rfl, hc⟩ := ell_coords hC
  obtain ⟨d₁, d₂, rfl, hd⟩ := ell_coords hD
  have hAB := hAXB.left_ne_right
  rw [midpoint_coords] at hX1 hX2
  obtain ⟨m1, m2⟩ := coords_eq' hLI (hX1.symm.trans hX2)
  have hn : ¬ (a₁ + b₁ = 0 ∧ a₂ + b₂ = 0) := by
    rintro ⟨h1, h2⟩; apply hOA
    refine ⟨1 / 2, ?_⟩
    rw [show O + a₁ • u + a₂ • v + (1 / 2 : ℝ) • (O + b₁ • u + b₂ • v - (O + a₁ • u + a₂ • v)) =
      O + ((a₁ + b₁) / 2) • u + ((a₂ + b₂) / 2) • v by module, h1, h2]
    simp
  have e1 : (b₁ - a₁) * (a₁ + b₁) + (b₂ - a₂) * (a₂ + b₂) = 0 := by linear_combination hb - ha
  have e2 : (d₁ - c₁) * (a₁ + b₁) + (d₂ - c₂) * (a₂ + b₂) = 0 := by
    linear_combination hd - hc + 2 * (d₁ - c₁) * m1 + 2 * (d₂ - c₂) * m2
  have hcr : (b₁ - a₁) * (d₂ - c₂) - (b₂ - a₂) * (d₁ - c₁) = 0 := by
    by_contra hcr; apply hn; constructor
    · exact (mul_eq_zero.1 (show (a₁ + b₁) * ((b₁ - a₁) * (d₂ - c₂) - (b₂ - a₂) * (d₁ - c₁)) = 0 by
        linear_combination (d₂ - c₂) * e1 - (b₂ - a₂) * e2)).resolve_right hcr
    · exact (mul_eq_zero.1 (show (a₂ + b₂) * ((b₁ - a₁) * (d₂ - c₂) - (b₂ - a₂) * (d₁ - c₁)) = 0 by
        linear_combination (b₁ - a₁) * e2 - (d₁ - c₁) * e1)).resolve_right hcr
  apply hpar
  rw [show O + d₁ • u + d₂ • v - (O + c₁ • u + c₂ • v) = (d₁ - c₁) • u + (d₂ - c₂) • v by module,
    show O + b₁ • u + b₂ • v - (O + a₁ • u + a₂ • v) = (b₁ - a₁) • u + (b₂ - a₂) • v by module]
  by_cases h1 : b₁ - a₁ = 0
  · have h2 : b₂ - a₂ ≠ 0 := by
      intro h2; apply hAB
      rw [show b₁ = a₁ by linarith, show b₂ = a₂ by linarith]
    have hx : d₁ - c₁ = 0 := by
      have : (b₂ - a₂) * (d₁ - c₁) = 0 := by rw [h1] at hcr; linarith
      exact (mul_eq_zero.1 this).resolve_left h2
    refine ⟨(d₂ - c₂) / (b₂ - a₂), ?_⟩
    rw [hx, h1, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ h2]; simp
  · refine ⟨(d₁ - c₁) / (b₁ - a₁), ?_⟩
    have hy : d₂ - c₂ = (d₁ - c₁) / (b₁ - a₁) * (b₂ - a₂) := by
      field_simp; linarith
    rw [hy, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ h1]

theorem c40_true : c40 := by
  intro O u v hLI A B τ σ hAB hA hB
  obtain ⟨a₁, a₂, l, rfl, ha, hl, rfl⟩ := tan_ell hLI hA
  obtain ⟨b₁, b₂, m, rfl, hb, hm, rfl⟩ := tan_ell hLI hB
  have hll : l * l⁻¹ = 1 := mul_inv_cancel₀ hl
  have hmm : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
  rw [show O + b₁ • u + b₂ • v - (O + a₁ • u + a₂ • v) = (b₁ - a₁) • u + (b₂ - a₂) • v by module]
  have keyc : a₁ * b₂ - a₂ * b₁ = 0 →
      b₁ = (a₁ * b₁ + a₂ * b₂) * a₁ ∧ b₂ = (a₁ * b₁ + a₂ * b₂) * a₂ := by
    intro hcr
    exact ⟨by linear_combination -b₁ * ha - a₂ * hcr, by linear_combination -b₂ * ha + a₁ * hcr⟩
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨e1, e2⟩ := coords_eq' hLI ((show O + (0:ℝ) • u + (0:ℝ) • v = O by simp).trans (hk.trans
      (show O + a₁ • u + a₂ • v + k • ((b₁ - a₁) • u + (b₂ - a₂) • v) =
        O + (a₁ + k * (b₁ - a₁)) • u + (a₂ + k * (b₂ - a₂)) • v by module)))
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h1 : a₁ = 0 := by linarith
      have h2 : a₂ = 0 := by linarith
      rw [h1, h2] at ha; norm_num at ha
    have hcr : a₁ * b₂ - a₂ * b₁ = 0 :=
      (mul_eq_zero.1 (show k * (a₁ * b₂ - a₂ * b₁) = 0 by linear_combination -a₁ * e2 + a₂ * e1)).resolve_left hk0
    obtain ⟨hb1, hb2⟩ := keyc hcr
    set ρ := a₁ * b₁ + a₂ * b₂
    refine ⟨m * ρ * l⁻¹, ?_⟩
    rw [show (m * ρ * l⁻¹) • ((-(l * a₂)) • u + (l * a₁) • v) =
      (m * ρ * l⁻¹ * (-(l * a₂))) • u + (m * ρ * l⁻¹ * (l * a₁)) • v by module,
      show m * ρ * l⁻¹ * (-(l * a₂)) = -(m * b₂) by linear_combination m * hb2 - m * ρ * a₂ * hll,
      show m * ρ * l⁻¹ * (l * a₁) = m * b₁ by linear_combination -m * hb1 + m * ρ * a₁ * hll]
  · intro hO
    have hcr : a₁ * b₂ - a₂ * b₁ ≠ 0 := by
      intro hcr
      obtain ⟨hb1, hb2⟩ := keyc hcr
      set ρ := a₁ * b₁ + a₂ * b₂
      have hρ : (ρ - 1) * (ρ + 1) = 0 := by
        rw [hb1, hb2] at hb; linear_combination hb - ρ ^ 2 * ha
      rcases mul_eq_zero.1 hρ with h | h
      · apply hAB
        rw [hb1, hb2, show ρ = 1 by linarith, one_mul, one_mul]
      · apply hO
        refine ⟨1 / 2, ?_⟩
        rw [show O + a₁ • u + a₂ • v + (1 / 2 : ℝ) • ((b₁ - a₁) • u + (b₂ - a₂) • v) =
          O + ((a₁ + b₁) / 2) • u + ((a₂ + b₂) / 2) • v by module, hb1, hb2, show ρ = -1 by linarith]
        simp
    have hsum : ¬ (a₁ + b₁ = 0 ∧ a₂ + b₂ = 0) := by
      rintro ⟨h1, h2⟩; apply hcr
      rw [show b₁ = -a₁ by linarith, show b₂ = -a₂ by linarith]; ring
    have hg : 0 < 1 + a₁ * b₁ + a₂ * b₂ := by
      have hg2 : (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 = 2 * (1 + a₁ * b₁ + a₂ * b₂) := by linear_combination ha + hb
      have : 0 < (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 := by
        by_contra h; push Not at h; apply hsum
        constructor <;> nlinarith [sq_nonneg (a₁ + b₁), sq_nonneg (a₂ + b₂)]
      linarith
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, (1 + a₁ * b₁ + a₂ * b₂) * δ = 1 := ⟨_, mul_inv_cancel₀ hg.ne'⟩
    have hδp : 0 < δ := by
      by_contra h; push Not at h; nlinarith
    have hlin : ∀ x y : ℝ, O + x • u + y • v ∈ Ln O ((b₁ - a₁) • u + (b₂ - a₂) • v) →
        (b₁ - a₁) * y - (b₂ - a₂) * x = 0 := by
      intro x y ⟨s, hs⟩
      obtain ⟨rfl, rfl⟩ := coords_eq' hLI (hs.trans (show O + s • ((b₁ - a₁) • u + (b₂ - a₂) • v) =
        O + (s * (b₁ - a₁)) • u + (s * (b₂ - a₂)) • v by module))
      ring
    have notL : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        O + ((1 - r) * ((a₁ + b₁) * δ) + r * a₁) • u + ((1 - r) * ((a₂ + b₂) * δ) + r * a₂) • v ∉
          Ln O ((b₁ - a₁) • u + (b₂ - a₂) • v) := by
      intro r h0 h1 hL
      have := hlin _ _ hL
      have e : (a₁ * b₂ - a₂ * b₁) * ((1 - r) * (2 * δ) + r) = 0 := by linear_combination -this
      have : 0 < (1 - r) * (2 * δ) + r := by
        rcases eq_or_lt_of_le h0 with h | h
        · subst h; linarith
        · nlinarith
      exact hcr ((mul_eq_zero.1 e).resolve_right this.ne')
    refine ⟨O + ((a₁ + b₁) * δ) • u + ((a₂ + b₂) * δ) • v,
      (mem_Ln hLI).2 ⟨(a₁ * b₂ - a₂ * b₁) * δ * l⁻¹, ?_, ?_⟩,
      (mem_Ln hLI).2 ⟨(b₁ * a₂ - b₂ * a₁) * δ * m⁻¹, ?_, ?_⟩, ?_, ?_, ?_⟩
    · linear_combination a₁ * hδ - δ * b₁ * ha + (a₁ * b₂ - a₂ * b₁) * δ * a₂ * hll
    · linear_combination a₂ * hδ - δ * b₂ * ha - (a₁ * b₂ - a₂ * b₁) * δ * a₁ * hll
    · linear_combination b₁ * hδ - δ * a₁ * hb + (b₁ * a₂ - b₂ * a₁) * δ * b₂ * hmm
    · linear_combination b₂ * hδ - δ * a₂ * hb - (b₁ * a₂ - b₂ * a₁) * δ * b₁ * hmm
    · have := notL 0 le_rfl zero_le_one
      simpa using this
    · have := notL 1 zero_le_one le_rfl
      simpa using this
    · intro r h0 h1
      rw [show O + ((a₁ + b₁) * δ) • u + ((a₂ + b₂) * δ) • v +
          r • (O + a₁ • u + a₂ • v - (O + ((a₁ + b₁) * δ) • u + ((a₂ + b₂) * δ) • v)) =
        O + ((1 - r) * ((a₁ + b₁) * δ) + r * a₁) • u + ((1 - r) * ((a₂ + b₂) * δ) + r * a₂) • v by module]
      exact notL r h0 h1

theorem c41_true : c41 := by
  intro K I hK A B C D hA hB hC hD hAB hCD ⟨k, hk⟩ hCl
  obtain ⟨O, u, v, hLI, hcase⟩ := hK
  obtain ⟨a₁, a₂, rfl⟩ := exists_coords hLI O A
  obtain ⟨b₁, b₂, rfl⟩ := exists_coords hLI O B
  obtain ⟨c₁, c₂, rfl⟩ := exists_coords hLI O C
  obtain ⟨d₁, d₂, rfl⟩ := exists_coords hLI O D
  have hk' : (O + d₁ • u + d₂ • v) - (O + c₁ • u + c₂ • v) = (k * (b₁ - a₁)) • u + (k * (b₂ - a₂)) • v := by
    rw [hk]; module
  obtain ⟨ex, ey⟩ := diff_coords hLI hk'
  have hAB' : ¬ (a₁ = b₁ ∧ a₂ = b₂) := by rintro ⟨rfl, rfl⟩; exact hAB rfl
  have hCD' : ¬ (c₁ = d₁ ∧ c₂ = d₂) := by rintro ⟨rfl, rfl⟩; exact hCD rfl
  obtain ⟨α, β, γ, hαβ, hloc, z₁, z₂, hzK, hz⟩ : ∃ α β γ : ℝ, ¬ (α = 0 ∧ β = 0) ∧ (∀ x₁ y₁ x₂ y₂ k : ℝ,
      O + x₁ • u + y₁ • v ∈ K → O + x₂ • u + y₂ • v ∈ K → ¬ (x₁ = x₂ ∧ y₁ = y₂) →
      x₂ = x₁ + k * (b₁ - a₁) → y₂ = y₁ + k * (b₂ - a₂) → α * (x₁ + x₂) + β * (y₁ + y₂) = γ) ∧
      ∃ z₁ z₂ : ℝ, O + z₁ • u + z₂ • v ∈ K ∧ α * z₁ + β * z₂ = γ / 2 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hne : ¬ (b₁ - a₁ = 0 ∧ b₂ - a₂ = 0) := fun h => hAB' ⟨by linarith [h.1], by linarith [h.2]⟩
      obtain ⟨z₁, z₂, hzK, hz⟩ := ell_meet' (O := O) (u := u) (v := v) _ _ hne
      refine ⟨b₁ - a₁, b₂ - a₂, 0, hne, ?_, z₁, z₂, hzK, by linarith⟩
      intro x₁ y₁ x₂ y₂ k h1 h2 hne hx hy; exact loc_ell hLI h1 h2 hne hx hy
    · have hab : b₁ - a₁ ≠ 0 := (loc_parab hLI hA hB hAB' (w₁ := b₁ - a₁) (w₂ := b₂ - a₂) (k := 1) (by ring) (by ring)).2
      refine ⟨b₁ - a₁, 0, b₂ - a₂, fun h => hab h.1, ?_, (b₂ - a₂) / (2 * (b₁ - a₁)),
        ((b₂ - a₂) / (2 * (b₁ - a₁))) ^ 2, (mem_parab hLI).2 rfl, by field_simp <;> ring⟩
      intro x₁ y₁ x₂ y₂ k h1 h2 hne hx hy; exact (loc_parab hLI h1 h2 hne hx hy).1
    · obtain ⟨ha1, ha2⟩ := (mem_hyp_pp hLI).1 hA
      obtain ⟨hb1, hb2⟩ := (mem_hyp_pp hLI).1 hB
      obtain ⟨y, hy, hPy⟩ := inv_sqrt' (mul_pos ha1 hb1)
      refine ⟨b₂ - a₂, b₁ - a₁, 0, fun h => hAB' ⟨by linarith [h.2], by linarith [h.1]⟩, ?_, a₁ * b₁ * y, y,
        (mem_hyp_pp hLI).2 ⟨mul_pos (mul_pos ha1 hb1) hy, hPy⟩, by linear_combination y * (a₁ * hb2 - b₁ * ha2)⟩
      intro x₁ y₁ x₂ y₂ k h1 h2 hne hx hy; exact loc_hyp hLI h1 h2 hne hx hy
  have hM := hloc a₁ a₂ b₁ b₂ 1 hA hB hAB' (by ring) (by ring)
  have hN := hloc c₁ c₂ d₁ d₂ k hC hD hCD' ex ey
  have hMN : ¬ ((a₁ + b₁) / 2 = (c₁ + d₁) / 2 ∧ (a₂ + b₂) / 2 = (c₂ + d₂) / 2) := by
    rintro ⟨h1, h2⟩; apply hCl
    rw [show O + b₁ • u + b₂ • v - (O + a₁ • u + a₂ • v) = (b₁ - a₁) • u + (b₂ - a₂) • v by module, mem_Ln hLI]
    exact ⟨(1 - k) / 2, by linear_combination -h1 - ex / 2, by linear_combination -h2 - ey / 2⟩
  refine ⟨⟨midpoint ℝ (O + a₁ • u + a₂ • v) (O + b₁ • u + b₂ • v),
    midpoint ℝ (O + c₁ • u + c₂ • v) (O + d₁ • u + d₂ • v) - midpoint ℝ (O + a₁ • u + a₂ • v) (O + b₁ • u + b₂ • v),
    (O + b₁ • u + b₂ • v) - (O + a₁ • u + a₂ • v), ?_, rfl, sub_ne_zero.2 (Ne.symm hAB),
    ⟨_, hA, _, hB, hAB, 1, (one_smul ℝ _).symm⟩, ?_⟩, O + z₁ • u + z₂ • v, hzK, ?_⟩
  · rw [midpoint_coords, midpoint_coords]; intro h0
    obtain ⟨e1, e2⟩ := coords_eq' hLI (sub_eq_zero.1 h0)
    exact hMN ⟨e1.symm, e2.symm⟩
  · intro X hX Y hY hne ⟨k', hk''⟩
    obtain ⟨x₁, y₁, rfl⟩ := exists_coords hLI O X
    obtain ⟨x₂, y₂, rfl⟩ := exists_coords hLI O Y
    rw [show k' • (O + b₁ • u + b₂ • v - (O + a₁ • u + a₂ • v)) = (k' * (b₁ - a₁)) • u + (k' * (b₂ - a₂)) • v by
      module] at hk''
    obtain ⟨hx, hy⟩ := diff_coords hLI hk''
    have hZ := hloc x₁ y₁ x₂ y₂ k' hX hY (by rintro ⟨rfl, rfl⟩; exact hne rfl) hx hy
    rw [midpoint_coords, midpoint_coords, midpoint_coords]
    exact lineThru hLI hαβ (γ := γ / 2) (by linear_combination hM / 2) (by linear_combination hN / 2)
      (by linear_combination hZ / 2) hMN
  · rw [midpoint_coords, midpoint_coords]
    exact lineThru hLI hαβ (γ := γ / 2) (by linear_combination hM / 2) (by linear_combination hN / 2) hz hMN

theorem c42_true : c42 := by
  intro K I hK T A B hAB hTA hTB
  obtain ⟨O, u, v, hLI, hcase⟩ := hK
  obtain ⟨a₁, a₂, rfl⟩ := exists_coords hLI O A
  obtain ⟨b₁, b₂, rfl⟩ := exists_coords hLI O B
  obtain ⟨t₁, t₂, rfl⟩ := exists_coords hLI O T
  have hAB' : ¬ (a₁ = b₁ ∧ a₂ = b₂) := by rintro ⟨rfl, rfl⟩; exact hAB rfl
  have hAK := hTA.1
  have hBK := hTB.1
  obtain ⟨α, β, γ, hαβ, hloc, hT, hTM, z₁, z₂, hzK, hz⟩ : ∃ α β γ : ℝ, ¬ (α = 0 ∧ β = 0) ∧ (∀ x₁ y₁ x₂ y₂ k : ℝ,
      O + x₁ • u + y₁ • v ∈ K → O + x₂ • u + y₂ • v ∈ K → ¬ (x₁ = x₂ ∧ y₁ = y₂) →
      x₂ = x₁ + k * (b₁ - a₁) → y₂ = y₁ + k * (b₂ - a₂) → α * (x₁ + x₂) + β * (y₁ + y₂) = γ) ∧
      2 * (α * t₁ + β * t₂) = γ ∧ ¬ (t₁ = (a₁ + b₁) / 2 ∧ t₂ = (a₂ + b₂) / 2) ∧
      ∃ z₁ z₂ : ℝ, O + z₁ • u + z₂ • v ∈ K ∧ α * z₁ + β * z₂ = γ / 2 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨a₁', a₂', l, hA', ha, hl, hτ⟩ := tan_ell hLI hTA
      obtain ⟨rfl, rfl⟩ := coords_eq' hLI hA'
      obtain ⟨b₁', b₂', m, hB', hb, hm, hσ⟩ := tan_ell hLI hTB
      obtain ⟨rfl, rfl⟩ := coords_eq' hLI hB'
      obtain ⟨e1, e2⟩ := diff_coords hLI hτ
      obtain ⟨f1, f2⟩ := diff_coords hLI hσ
      have hne : ¬ (b₁ - a₁ = 0 ∧ b₂ - a₂ = 0) := fun h => hAB' ⟨by linarith [h.1], by linarith [h.2]⟩
      obtain ⟨z₁, z₂, hzK, hz⟩ := ell_meet' (O := O) (u := u) (v := v) _ _ hne
      refine ⟨b₁ - a₁, b₂ - a₂, 0, hne, ?_, ?_, ?_, z₁, z₂, hzK, by linarith⟩
      · intro x₁ y₁ x₂ y₂ k h1 h2 hne hx hy; exact loc_ell hLI h1 h2 hne hx hy
      · linear_combination 2 * b₁ * f1 + 2 * b₂ * f2 - 2 * a₁ * e1 - 2 * a₂ * e2 + 2 * hb - 2 * ha
      · rintro ⟨h1, h2⟩
        have : (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 = 0 := by
          linear_combination -ha + hb - 4 * a₁ * e1 - 4 * a₂ * e2 + 4 * a₁ * h1 + 4 * a₂ * h2
        apply hAB'
        constructor <;> nlinarith [sq_nonneg (a₁ - b₁), sq_nonneg (a₂ - b₂)]
    · rw [show O + t₁ • u + t₂ • v - (O + a₁ • u + a₂ • v) = (t₁ - a₁) • u + (t₂ - a₂) • v by module] at hTA
      rw [show O + t₁ • u + t₂ • v - (O + b₁ • u + b₂ • v) = (t₁ - b₁) • u + (t₂ - b₂) • v by module] at hTB
      obtain ⟨ha, e⟩ := tan_parab hLI hTA
      obtain ⟨hb, f⟩ := tan_parab hLI hTB
      have hab : b₁ - a₁ ≠ 0 := by
        intro h; apply hAB'
        have : b₁ = a₁ := by linarith
        exact ⟨this.symm, by rw [ha, hb, this]⟩
      have ht1 : (b₁ - a₁) * (2 * t₁ - (a₁ + b₁)) = 0 := by
        linear_combination e - f - hb + ha
      have ht1' : 2 * t₁ = a₁ + b₁ := by linarith [(mul_eq_zero.1 ht1).resolve_left hab]
      refine ⟨b₁ - a₁, 0, b₂ - a₂, fun h => hab h.1, ?_, ?_, ?_, (b₂ - a₂) / (2 * (b₁ - a₁)),
        ((b₂ - a₂) / (2 * (b₁ - a₁))) ^ 2, (mem_parab hLI).2 rfl, by field_simp <;> ring⟩
      · intro x₁ y₁ x₂ y₂ k h1 h2 hne hx hy; exact (loc_parab hLI h1 h2 hne hx hy).1
      · linear_combination (b₁ - a₁) * ht1' - hb + ha
      · rintro ⟨h1, h2⟩
        apply hab
        have : (a₁ - b₁) ^ 2 = 0 := by
          linear_combination ha - hb + 2 * e - 2 * h2 + 2 * a₁ * ht1'
        nlinarith
    · obtain ⟨ta, ca, hta, hca, hA', hτ⟩ := touch_hyp hLI hTA
      obtain ⟨rfl, rfl⟩ := coords_eq' hLI hA'
      obtain ⟨tb, cb, htb, hcb, hB', hσ⟩ := touch_hyp hLI hTB
      obtain ⟨rfl, rfl⟩ := coords_eq' hLI hB'
      obtain ⟨e1, e2⟩ := diff_coords hLI hτ
      obtain ⟨f1, f2⟩ := diff_coords hLI hσ
      have haa : a₁ * a₁⁻¹ = 1 := mul_inv_cancel₀ hta.ne'
      have hbb : b₁ * b₁⁻¹ = 1 := mul_inv_cancel₀ htb.ne'
      have g1 : t₁ * a₁⁻¹ + a₁ * t₂ = 2 := by
        linear_combination a₁⁻¹ * e1 + a₁ * e2 + (2 : ℝ) * haa
      have g2 : t₁ * b₁⁻¹ + b₁ * t₂ = 2 := by
        linear_combination b₁⁻¹ * f1 + b₁ * f2 + (2 : ℝ) * hbb
      obtain ⟨y, hy, hPy⟩ := inv_sqrt' (mul_pos hta htb)
      refine ⟨b₁⁻¹ - a₁⁻¹, b₁ - a₁, 0, fun h => hAB' ⟨by linarith [h.2], by linarith [h.1]⟩, ?_, ?_, ?_, a₁ * b₁ * y, y,
        (mem_hyp_pp hLI).2 ⟨mul_pos (mul_pos hta htb) hy, hPy⟩, by linear_combination y * (a₁ * hbb - b₁ * haa)⟩
      · intro x₁ y₁ x₂ y₂ k h1 h2 hne hx hy; exact loc_hyp hLI h1 h2 hne hx hy
      · linear_combination 2 * g2 - 2 * g1
      · rintro ⟨h1, h2⟩
        have hG : (a₁ - b₁) ^ 2 * a₁⁻¹ * b₁⁻¹ = 0 := by
          linear_combination 2 * g1 - 2 * haa - 2 * a₁⁻¹ * h1 - 2 * a₁ * h2 + a₁ * b₁⁻¹ * haa +
            b₁ * a₁⁻¹ * hbb - 2 * b₁ * b₁⁻¹ * haa - 2 * hbb
        have hsq := ((mul_eq_zero.1 hG).resolve_right (inv_ne_zero htb.ne'))
        have hsq' := (mul_eq_zero.1 hsq).resolve_right (inv_ne_zero hta.ne')
        have hab : a₁ = b₁ := by nlinarith [sq_nonneg (a₁ - b₁)]
        exact hAB' ⟨hab, by rw [hab]⟩
  have hM0 := hloc a₁ a₂ b₁ b₂ 1 hAK hBK hAB' (by ring) (by ring)
  refine ⟨⟨O + t₁ • u + t₂ • v, midpoint ℝ (O + a₁ • u + a₂ • v) (O + b₁ • u + b₂ • v) - (O + t₁ • u + t₂ • v),
    (O + b₁ • u + b₂ • v) - (O + a₁ • u + a₂ • v), ?_, rfl, sub_ne_zero.2 (Ne.symm hAB),
    ⟨_, hAK, _, hBK, hAB, 1, (one_smul ℝ _).symm⟩, ?_⟩, O + z₁ • u + z₂ • v, hzK, ?_⟩
  · rw [midpoint_coords]; intro h0
    obtain ⟨e1, e2⟩ := coords_eq' hLI (sub_eq_zero.1 h0)
    exact hTM ⟨e1.symm, e2.symm⟩
  · intro X hX Y hY hne ⟨k', hk''⟩
    obtain ⟨x₁, y₁, rfl⟩ := exists_coords hLI O X
    obtain ⟨x₂, y₂, rfl⟩ := exists_coords hLI O Y
    rw [show k' • (O + b₁ • u + b₂ • v - (O + a₁ • u + a₂ • v)) = (k' * (b₁ - a₁)) • u + (k' * (b₂ - a₂)) • v by
      module] at hk''
    obtain ⟨hx, hy⟩ := diff_coords hLI hk''
    have hZ := hloc x₁ y₁ x₂ y₂ k' hX hY (by rintro ⟨rfl, rfl⟩; exact hne rfl) hx hy
    have hM := hloc a₁ a₂ b₁ b₂ 1 hAK hBK hAB' (by ring) (by ring)
    rw [midpoint_coords, midpoint_coords]
    exact lineThru hLI hαβ (γ := γ / 2) (by linear_combination hT / 2) (by linear_combination hM / 2)
      (by linear_combination hZ / 2) hTM
  · rw [midpoint_coords]
    exact lineThru hLI hαβ (γ := γ / 2) (by linear_combination hT / 2) (by linear_combination hM0 / 2) hz hTM

theorem c26_true : c26 := by
  intro O u v hLI
  have hLI' := LinearIndependent.pair_iff.1 hLI
  have hu : u ≠ 0 := by
    intro h; have := hLI' 1 0 (by rw [h]; simp); norm_num at this
  have hv : v ≠ 0 := by
    intro h; have := hLI' 0 1 (by rw [h]; simp); norm_num at this
  have hm := iInf_norm_pos (q := v) hu (fun r h => by
    have := hLI' r 1 (by rw [one_smul]; exact h); norm_num at this)
  have hm' := iInf_norm_pos (q := u) hv (fun r h => by
    have := hLI' 1 r (by rw [one_smul, add_comm]; exact h); norm_num at this)
  set m := ⨅ r : ℝ, ‖r • u + v‖
  set m' := ⨅ r : ℝ, ‖r • v + u‖
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hlt
    simp only
    rw [ld_u ht₁, ld_u ht₂]
    exact mul_lt_mul_of_pos_right ((inv_lt_inv₀ ht₂ ht₁).2 hlt) hm
  · intro K hK
    refine ⟨2 * m / K, by positivity, ?_⟩
    rw [ld_u (by positivity), show (2 * m / K)⁻¹ * m = K / 2 by field_simp]
    linarith
  · intro t₁ ht₁ t₂ ht₂ hlt
    simp only
    rw [ld_v ht₁, ld_v ht₂]
    exact mul_lt_mul_of_pos_right hlt hm'
  · intro K hK
    refine ⟨K / (2 * m'), by positivity, ?_⟩
    rw [ld_v (by positivity), show K / (2 * m') * m' = K / 2 by field_simp]
    linarith

end OldestOpen.Listed.r3u19
