import Mathlib
import OldestOpen.Euclid.Basic

/-!
Unit r3u06, half a: Euclid, *Phaenomena* 9-18; Euclid's *Porisms* (Pappus VII); Euclid's *Surface Loci*
(Pappus VII, the auxiliary locus and the focus-directrix lemma); Zhuangzi 33; Plutarch on Clearchus;
ps.-Aristotle, *Mechanica* (introduction and ch. 1).

Conventions.

*Phaenomena* (claims c01-c13). The cosmos is the unit sphere turning uniformly about the axis of the poles; time
is measured by the angle turned (a full revolution takes time `2π`). In the equatorial frame (x toward the
spring equinox, z toward the north pole) the point of the circle of the signs at longitude `l` (counted in the
order of the signs; `l = π/2` is the summer tropic junction, the beginning of Cancer; `l = 3π/2` the winter
junction, the beginning of Capricorn; `l = 0, π` the equinoxes) is `(cos l, sin l cos ε, sin l sin ε)`, `ε` the
obliquity. At time `t` the sphere has turned by `t` from east to west; the pole of the horizon (zenith) is
`(cos φ, 0, sin φ)`, the north pole being at height `φ` above the horizon. `alt φ ε l t` is the height of the
point above the plane of the horizon and `rate` its time derivative (`hasDerivAt_alt`). A point *rises* at `t` when
it is on the horizon and going up, *sets* when it is on the horizon and going down.
* The arc of the signs from `a` to `b` (in the order of the signs) *rises in time* `s` when `a` rises at some `t`
  and `b` rises at `t + s`, with `0 < s < 2π` (the arcs rise and set in the order of the signs); likewise *sets*.
* An arc *crosses the visible hemisphere* in time `s` when it begins to rise (`a` rises) at `t` and has wholly set
  (`b` sets) at `t + s`, `0 < s ≤ 2π` (Euclid's proof of 14b: the time the leading point crosses its visible arc
  together with the time the arc sets); it crosses the invisible hemisphere from the setting of `a` to the
  rising of `b`.
* `Sky φ ε`: the north pole is above the horizon and the greatest always-visible circle (declination `π/2 - φ`)
  is less than the summer tropic (declination `ε`), i.e. `0 < φ`, `0 < ε`, `φ + ε < π/2` (Euclid's assumption in
  9, kept for all of 9-18). `ZenithBetween`: the pole of the horizon lies between the arctic circle and the
  summer tropic, `ε < φ < π/2 - φ` (stated in 14; kept for 16-18, whose proofs use 14).
* "Equal arcs" have the same length `ℓ`; an arc nearer a point is one whose middle is nearer it. Times are
  stated as relations: "A takes longer than B" says every time of A exceeds every time of B.

Conic sections (c16-c18), by Apollonius's definitions on the axis: for a vertex `V` and a point `W ≠ V` on the
axis, the abscissa of `X` is its signed distance from `V` along `VW` and the square on the ordinate is
`‖X - V‖² - abscissa²`. A parabola with parameter `p`: ordinate² = `p · abscissa`; an ellipse with transverse
side `d` and parameter `p`: ordinate² = `p · x - (p/d) · x²`; a hyperbola: ordinate² = `p · x + (p/d) · x²`
(both branches: the natural reading of the focus-directrix theorem, R8). Lines are given by points
(`Δ = A + s • (B - A)`); perpendicularity by the inner product.

*Mechanica*: a point at distance `r` from the centre, carried round by a radius turning through the angle `θ`,
traverses the arc `r * θ` (the length of an arc of radius `r` and angle `θ`). The two motions of ch. 1 are given
by the distances travelled along the two directions, as functions of time.
-/

namespace OldestOpen.Listed.r3u06

open Real OldestOpen.Euclid

namespace Ha

/-! ### The sphere of the cosmos -/

/-- Height above the horizon plane, at time `t`, of the point of the circle of the signs at longitude `l`. -/
noncomputable def alt (φ ε l t : ℝ) : ℝ :=
  cos φ * (cos l * cos t + sin l * cos ε * sin t) + sin φ * (sin l * sin ε)

/-- The rate of change of `alt` in time. -/
noncomputable def rate (φ ε l t : ℝ) : ℝ :=
  cos φ * (-(cos l * sin t) + sin l * cos ε * cos t)

theorem hasDerivAt_alt (φ ε l t : ℝ) : HasDerivAt (fun t => alt φ ε l t) (rate φ ε l t) t := by
  have h := ((((Real.hasDerivAt_cos t).const_mul (cos l)).add
    ((Real.hasDerivAt_sin t).const_mul (sin l * cos ε))).const_mul (cos φ)).add_const
    (sin φ * (sin l * sin ε))
  unfold alt rate
  convert h using 1
  ring

/-- The point at longitude `l` rises at time `t`. -/
def Rises (φ ε l t : ℝ) : Prop := alt φ ε l t = 0 ∧ 0 < rate φ ε l t

/-- The point at longitude `l` sets at time `t`. -/
def Sets (φ ε l t : ℝ) : Prop := alt φ ε l t = 0 ∧ rate φ ε l t < 0

/-- The arc from `a` to `b` rises in time `s`. -/
def RiseTime (φ ε a b s : ℝ) : Prop := 0 < s ∧ s < 2 * π ∧ ∃ t, Rises φ ε a t ∧ Rises φ ε b (t + s)

/-- The arc from `a` to `b` sets in time `s`. -/
def SetTime (φ ε a b s : ℝ) : Prop := 0 < s ∧ s < 2 * π ∧ ∃ t, Sets φ ε a t ∧ Sets φ ε b (t + s)

/-- The arc from `a` to `b` crosses the visible hemisphere in time `s`. -/
def VisTime (φ ε a b s : ℝ) : Prop := 0 < s ∧ s ≤ 2 * π ∧ ∃ t, Rises φ ε a t ∧ Sets φ ε b (t + s)

/-- The arc from `a` to `b` crosses the invisible hemisphere in time `s`. -/
def InvisTime (φ ε a b s : ℝ) : Prop := 0 < s ∧ s ≤ 2 * π ∧ ∃ t, Sets φ ε a t ∧ Rises φ ε b (t + s)

/-- North pole above the horizon; greatest always-visible circle less than the summer tropic. -/
def Sky (φ ε : ℝ) : Prop := 0 < ε ∧ 0 < φ ∧ φ + ε < π / 2

/-- The pole of the horizon lies between the arctic circle and the summer tropic. -/
def ZenithBetween (φ ε : ℝ) : Prop := ε < φ ∧ φ < π / 2 - φ

/-- Angular distance between two points of a circle given by their angles. -/
noncomputable def cdist (x y : ℝ) : ℝ := arccos (cos (x - y))

/-- Opposite points: one rises when the other sets. -/
lemma antip {φ ε l l' t : ℝ} (hc : cos l' = -cos l) (hs : sin l' = -sin l) :
    (Rises φ ε l t ↔ Sets φ ε l' t) ∧ (Sets φ ε l t ↔ Rises φ ε l' t) := by
  have h1 : alt φ ε l' t = -alt φ ε l t := by simp only [alt, hc, hs]; ring
  have h2 : rate φ ε l' t = -rate φ ε l t := by simp only [rate, hc, hs]; ring
  simp only [Rises, Sets, h1, h2, neg_eq_zero]
  constructor <;> constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linarith⟩

/-- Points symmetric about the solstitial colure: rising at `t` matches setting at `π - t`. -/
lemma solst {φ ε l l' t t' : ℝ} (hc : cos l' = -cos l) (hs : sin l' = sin l) (ht : t + t' = π) :
    (Rises φ ε l t ↔ Sets φ ε l' t') ∧ (Sets φ ε l t ↔ Rises φ ε l' t') := by
  obtain rfl : t' = π - t := by linarith
  have h1 : alt φ ε l' (π - t) = alt φ ε l t := by
    simp only [alt, hc, hs, cos_pi_sub, sin_pi_sub]; ring
  have h2 : rate φ ε l' (π - t) = -rate φ ε l t := by
    simp only [rate, hc, hs, cos_pi_sub, sin_pi_sub]; ring
  simp only [Rises, Sets, h1, h2]
  constructor <;> constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linarith⟩

/-- Points symmetric about the equinoctial colure: rising at `t` matches rising at `π - t`. -/
lemma equin {φ ε l l' t t' : ℝ} (hc : cos l' = cos l) (hs : sin l' = -sin l) (ht : t + t' = π) :
    (Rises φ ε l t ↔ Rises φ ε l' t') ∧ (Sets φ ε l t ↔ Sets φ ε l' t') := by
  obtain rfl : t' = π - t := by linarith
  have h1 : alt φ ε l' (π - t) = -alt φ ε l t := by
    simp only [alt, hc, hs, cos_pi_sub, sin_pi_sub]; ring
  have h2 : rate φ ε l' (π - t) = rate φ ε l t := by
    simp only [rate, hc, hs, cos_pi_sub, sin_pi_sub]; ring
  simp [Rises, Sets, h1, h2, neg_eq_zero]

lemma junction {J : ℝ} (hJ : J = π / 2 ∨ J = 3 * π / 2) (x : ℝ) :
    cos (2 * J - x) = -cos x ∧ sin (2 * J - x) = sin x := by
  rcases hJ with rfl | rfl
  · rw [show 2 * (π / 2) - x = π - x by ring, cos_pi_sub, sin_pi_sub]; exact ⟨rfl, rfl⟩
  · rw [show 2 * (3 * π / 2) - x = (π - x) + 2 * π by ring, cos_add_two_pi, sin_add_two_pi,
      cos_pi_sub, sin_pi_sub]; exact ⟨rfl, rfl⟩

lemma equinox {E : ℝ} (hE : E = 0 ∨ E = π) (x : ℝ) :
    cos (2 * E - x) = cos x ∧ sin (2 * E - x) = -sin x := by
  rcases hE with rfl | rfl
  · rw [show 2 * 0 - x = -x by ring, cos_neg, sin_neg]; exact ⟨rfl, rfl⟩
  · rw [show 2 * π - x = -x + 2 * π by ring, cos_add_two_pi, sin_add_two_pi, cos_neg, sin_neg]
    exact ⟨rfl, rfl⟩

/-! ### Plane helpers -/

lemma inner2 (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma normsq2 (u : Pt) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner2]; ring

/-- In the plane, a vector perpendicular to `u ≠ 0` is parallel to any other such vector. -/
lemma perp2D (v n u : Pt) (hu : u ≠ 0) (hv : inner ℝ v u = 0) (hn : inner ℝ n u = 0) :
    ‖v‖ ^ 2 * ‖n‖ ^ 2 = inner ℝ v n ^ 2 := by
  rw [normsq2, normsq2, inner2]
  rw [inner2] at hv hn
  have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hu
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hk : v 0 * n 1 - v 1 * n 0 = 0 := by
    rcases hu' with h | h
    · have : u 0 * (v 0 * n 1 - v 1 * n 0) = 0 := by linear_combination n 1 * hv - v 1 * hn
      exact (mul_eq_zero.mp this).resolve_left h
    · have : u 1 * (v 0 * n 1 - v 1 * n 0) = 0 := by linear_combination (-n 0) * hv + v 0 * hn
      exact (mul_eq_zero.mp this).resolve_left h
  linear_combination (v 0 * n 1 - v 1 * n 0) * hk

/-- Abscissa of `X` on the axis from the vertex `V` through `W`. -/
noncomputable def absc (V W X : Pt) : ℝ := inner ℝ (X - V) (W - V) / ‖W - V‖

/-- Square on the ordinate of `X` to the axis from `V` through `W`. -/
noncomputable def ordSq (V W X : Pt) : ℝ := ‖X - V‖ ^ 2 - absc V W X ^ 2

/-- Parabola with vertex `V`, axis toward `W`, parameter `p`. -/
def Parabola (V W : Pt) (p : ℝ) : Set Pt := {X | ordSq V W X = p * absc V W X}

/-- Ellipse with vertex `V`, axis toward `W`, transverse side `d`, parameter `p`. -/
def Ellipse (V W : Pt) (d p : ℝ) : Set Pt :=
  {X | ordSq V W X = p * absc V W X - p / d * absc V W X ^ 2}

/-- Hyperbola (both branches) with vertex `V`, axis toward `W`, transverse side `d`, parameter `p`. -/
def Hyperbola (V W : Pt) (d p : ℝ) : Set Pt :=
  {X | ordSq V W X = p * absc V W X + p / d * absc V W X ^ 2}

lemma absc_smul (V n X : Pt) {κ : ℝ} (hκ : 0 < κ) :
    absc V (V + κ • n) X = inner ℝ (X - V) n / ‖n‖ := by
  unfold absc
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hκ.le]
  rcases eq_or_ne ‖n‖ 0 with h | h
  · simp [h]
  · field_simp

/-- Every point of an ellipse lies within a bounded distance of its vertex. -/
lemma ellipse_bdd {V W X : Pt} {d p : ℝ} (hVW : V ≠ W) (hd : 0 < d) (hp : 0 < p)
    (hX : X ∈ Ellipse V W d p) : ‖X - V‖ ^ 2 ≤ d ^ 2 + p * d := by
  simp only [Ellipse, Set.mem_setOf_eq, ordSq] at hX
  set a := absc V W X
  have hn : 0 < ‖W - V‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hVW.symm)
  have ha : a ^ 2 ≤ ‖X - V‖ ^ 2 := by
    have h1 : |inner ℝ (X - V) (W - V)| ≤ ‖X - V‖ * ‖W - V‖ := abs_real_inner_le_norm _ _
    have : |a| ≤ ‖X - V‖ := by
      simp only [a, absc, abs_div, abs_of_pos hn]
      rw [div_le_iff₀ hn]; exact h1
    calc a ^ 2 = |a| ^ 2 := (sq_abs a).symm
      _ ≤ ‖X - V‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg a) this 2
  have hprod : 0 ≤ a * (d - a) := by
    have h2 : p * a - p / d * a ^ 2 = p / d * (a * (d - a)) := by field_simp; try ring
    have h3 : 0 ≤ p / d * (a * (d - a)) := by rw [← h2]; linarith
    exact (mul_nonneg_iff_of_pos_left (div_pos hp hd)).mp h3
  have ha0 : 0 ≤ a := by nlinarith
  have had : a ≤ d := by nlinarith
  have hpd : 0 ≤ p / d * a ^ 2 := by positivity
  nlinarith

end Ha

open Ha

/-! ### Euclid, Phaenomena -/

/-- euclid-phaenomena-9. "Of the circle of the signs, the semicircles which do not have their beginnings on the
same one of the parallels rise in unequal times: in the greatest time the one after Cancer, in less the ones next
after it, in the least the one after Capricorn, when the north pole is above the horizon and further the greatest
of the always-visible circles is less than the summer tropic; but those which have their beginnings on the same
one of the parallels rise in equal time." The semicircle after Cancer begins at the summer junction `π/2`; the
parallel of the beginning `l` is fixed by `sin l`. -/
def c01 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ a b s s', RiseTime φ ε a (a + π) s → RiseTime φ ε b (b + π) s' →
    (sin a ≠ sin b → s ≠ s') ∧
    (a = π / 2 → sin b ≠ 1 → s' < s) ∧
    (π / 2 ≤ a → a < b → b ≤ 3 * π / 2 → s' < s) ∧
    (b = 3 * π / 2 → sin a ≠ -1 → s' < s) ∧
    (sin a = sin b → s = s')

namespace Ha

/-- Half the time of rising of the semicircle from `a` has cosine `K φ ε a`. -/
noncomputable def K (φ ε a : ℝ) : ℝ := -(tan φ) * ((sin a * sin ε) / √(1 - (sin a * sin ε) ^ 2))

lemma trig_id (a ε t : ℝ) :
    (cos a * cos t + sin a * cos ε * sin t) ^ 2 + (-(cos a * sin t) + sin a * cos ε * cos t) ^ 2 =
      1 - (sin a * sin ε) ^ 2 := by
  linear_combination (cos a ^ 2 + sin a ^ 2 * cos ε ^ 2) * sin_sq_add_cos_sq t +
    sin a ^ 2 * sin_sq_add_cos_sq ε + sin_sq_add_cos_sq a

lemma semi {φ ε a s : ℝ} (hS : Sky φ ε) (h : RiseTime φ ε a (a + π) s) :
    cos (s / 2) = K φ ε a ∧ 0 < s / 2 ∧ s / 2 < π := by
  obtain ⟨hε, hφ, hφε⟩ := hS
  obtain ⟨h0, h2π, t, ⟨hA1, hA2⟩, hB⟩ := h
  obtain ⟨hB1, hB2⟩ := (antip (φ := φ) (ε := ε) (t := t + s) (cos_add_pi a) (sin_add_pi a)).2.mpr hB
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  simp only [alt, rate] at hA1 hA2 hB1 hB2
  have e1 := trig_id a ε t
  have e2 := trig_id a ε (t + s)
  rw [cos_add, sin_add] at hB1 hB2 e2
  set z := sin a * sin ε with hz
  set X := cos a * cos t + sin a * cos ε * sin t with hX
  set Y := -(cos a * sin t) + sin a * cos ε * cos t with hY
  have hX' : cos a * (cos t * cos s - sin t * sin s) + sin a * cos ε * (sin t * cos s + cos t * sin s) =
      X * cos s + Y * sin s := by simp only [hX, hY]; ring
  have hY' : -(cos a * (sin t * cos s + cos t * sin s)) + sin a * cos ε * (cos t * cos s - sin t * sin s) =
      Y * cos s - X * sin s := by simp only [hX, hY]; ring
  rw [hX'] at hB1 e2
  rw [hY'] at hB2 e2
  have hXX : X * cos s + Y * sin s = X := by
    have : cos φ * (X * cos s + Y * sin s) = cos φ * X := by linarith
    exact mul_left_cancel₀ hcφ.ne' this
  have hYpos : 0 < Y := pos_of_mul_pos_right hA2 hcφ.le
  have hY'neg : Y * cos s - X * sin s < 0 := by
    by_contra hc; push_neg at hc; nlinarith
  have hYY : Y * cos s - X * sin s = -Y := by
    rw [hXX] at e2
    have hsq : (Y * cos s - X * sin s) ^ 2 = Y ^ 2 := by linarith
    have : (Y * cos s - X * sin s - Y) * (Y * cos s - X * sin s + Y) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hs2 : s = 2 * (s / 2) := by ring
  set g := s / 2 with hg
  have hg0 : 0 < g := by linarith
  have hgπ : g < π := by linarith
  have hsn : 0 < sin g := sin_pos_of_pos_of_lt_pi hg0 hgπ
  rw [hs2, cos_two_mul, sin_two_mul] at hXX hYY
  have hpy := sin_sq_add_cos_sq g
  -- X sin g = Y cos g
  have hkey : X * sin g = Y * cos g := by
    have h2 : sin g * (X * sin g - Y * cos g) = 0 := by linear_combination (-1 / 2 : ℝ) * hXX + X * hpy
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · linarith
  have hD : 0 < X ^ 2 + Y ^ 2 := by positivity
  set D := √(X ^ 2 + Y ^ 2) with hDdef
  have hDpos : 0 < D := Real.sqrt_pos.mpr hD
  have hD2 : D ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt hD.le
  have hcX : 0 ≤ cos g * X := by
    have : cos g * X * sin g = Y * cos g ^ 2 := by linear_combination cos g * hkey
    have h3 : 0 ≤ cos g * X * sin g := by rw [this]; positivity
    exact (mul_nonneg_iff_of_pos_right hsn).mp h3
  have hcD : cos g * D = X := by
    have hsq : (cos g * D) ^ 2 = X ^ 2 := by
      rw [mul_pow, hD2]
      linear_combination (-(Y * cos g + X * sin g)) * hkey + X ^ 2 * hpy
    have : (cos g * D - X) * (cos g * D + X) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · have h7 : cos g * X = -(cos g ^ 2 * D) := by
        rw [show X = -(cos g * D) by linarith]; ring
      have h6 : 0 ≤ cos g ^ 2 * D := by positivity
      have h8 : cos g ^ 2 * D = 0 := by linarith
      have hc0 : cos g = 0 := by
        rcases mul_eq_zero.mp h8 with h9 | h9
        · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h9
        · exact absurd h9 hDpos.ne'
      rw [hc0] at h ⊢; linarith
  refine ⟨?_, hg0, hgπ⟩
  have hXq : X = -(tan φ) * z := by
    rw [tan_eq_sin_div_cos]; field_simp; linarith
  rw [K, ← hz, ← e1, ← hDdef]
  have h5 : -tan φ * (z / D) = X / D := by rw [hXq]; ring
  rw [h5, eq_div_iff hDpos.ne']
  exact hcD

lemma sinz_bounds {ε a : ℝ} (hε : 0 < ε) (hε2 : ε < π / 2) :
    -1 < sin a * sin ε ∧ sin a * sin ε < 1 := by
  have h1 : sin ε < 1 := by
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) le_rfl hε2
    rwa [sin_pi_div_two] at this
  have h2 : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε (by linarith [pi_pos])
  constructor <;> nlinarith [neg_one_le_sin a, sin_le_one a]

lemma semi_mono {φ ε a b s s' : ℝ} (hS : Sky φ ε) (h : RiseTime φ ε a (a + π) s)
    (h' : RiseTime φ ε b (b + π) s') (hab : sin a < sin b) : s < s' := by
  obtain ⟨c1, g1, g1'⟩ := semi hS h
  obtain ⟨c2, g2, g2'⟩ := semi hS h'
  obtain ⟨hε, hφ, hφε⟩ := hS
  have hza := sinz_bounds (a := a) hε (by linarith)
  have hzb := sinz_bounds (a := b) hε (by linarith)
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε (by linarith [pi_pos])
  have htan : 0 < tan φ := tan_pos_of_pos_of_lt_pi_div_two hφ (by linarith)
  have hz : sin a * sin ε < sin b * sin ε := mul_lt_mul_of_pos_right hab hsε
  have hgz : sin a * sin ε / √(1 - (sin a * sin ε) ^ 2) < sin b * sin ε / √(1 - (sin b * sin ε) ^ 2) := by
    rw [← tan_arcsin, ← tan_arcsin]
    apply strictMonoOn_tan
    · exact ⟨neg_pi_div_two_lt_arcsin.mpr hza.1, arcsin_lt_pi_div_two.mpr hza.2⟩
    · exact ⟨neg_pi_div_two_lt_arcsin.mpr hzb.1, arcsin_lt_pi_div_two.mpr hzb.2⟩
    · exact strictMonoOn_arcsin ⟨hza.1.le, hza.2.le⟩ ⟨hzb.1.le, hzb.2.le⟩ hz
  have hK : K φ ε b < K φ ε a := by
    simp only [K]; nlinarith
  have := arccos_lt_arccos (by rw [← c2]; exact neg_one_le_cos _) hK (by rw [← c1]; exact cos_le_one _)
  rw [← c1, ← c2, arccos_cos g1.le g1'.le, arccos_cos g2.le g2'.le] at this
  linarith

end Ha

theorem c01_true : c01 := by
  intro φ ε hS a b s s' h h'
  have mono := fun {a b s s'} (h : RiseTime φ ε a (a + π) s) (h' : RiseTime φ ε b (b + π) s')
    (hab : sin a < sin b) => Ha.semi_mono hS h h' hab
  have eq : sin a = sin b → s = s' := by
    intro hab
    obtain ⟨c1, g1, g1'⟩ := Ha.semi hS h
    obtain ⟨c2, g2, g2'⟩ := Ha.semi hS h'
    have : cos (s / 2) = cos (s' / 2) := by rw [c1, c2, Ha.K, Ha.K, hab]
    have := congrArg arccos this
    rw [arccos_cos g1.le g1'.le, arccos_cos g2.le g2'.le] at this
    linarith
  refine ⟨fun hne => ?_, fun ha hb => ?_, fun ha hab hb => ?_, fun hb ha => ?_, eq⟩
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (mono h h' hlt).ne
    · exact (mono h' h hlt).ne'
  · subst ha
    exact mono h' h (by rw [sin_pi_div_two]; exact lt_of_le_of_ne (sin_le_one b) hb)
  · have : sin b < sin a := by
      rw [← sin_pi_sub a, ← sin_pi_sub b]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    exact mono h' h this
  · subst hb
    have h3 : sin (3 * π / 2) = -1 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
    exact mono h' h (by rw [h3]; exact lt_of_le_of_ne (neg_one_le_sin a) (Ne.symm ha))

/-- euclid-phaenomena-10. "If two semicircles of the circle of the signs, having some arc in common, rise in
unequal times, the opposite [remaining] arcs also rise in unequal times, and the difference of the times in which
the semicircles rise and the opposite arcs rise will be the same; and if two semicircles having some arc in
common rise in equal time, the opposite arcs also rise in equal time." Semicircles from `a` and from `b`
(`a < b < a + π`); the remaining arcs are from `a` to `b` and from `a + π` to `b + π`. -/
def c02 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ a b, a < b → b < a + π → ∀ s₁ s₂ r₁ r₂,
    RiseTime φ ε a (a + π) s₁ → RiseTime φ ε b (b + π) s₂ →
    RiseTime φ ε a b r₁ → RiseTime φ ε (a + π) (b + π) r₂ →
    (s₁ ≠ s₂ → r₁ ≠ r₂ ∧ s₁ - s₂ = r₁ - r₂) ∧ (s₁ = s₂ → r₁ = r₂)

/-- euclid-phaenomena-11. "Of equal and opposite arcs of the circle of the signs, in the time in which the one
rises the other sets, and in the time in which the one sets the other rises." -/
def c03 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ a ℓ, 0 < ℓ → ℓ < 2 * π → ∀ s,
    (RiseTime φ ε a (a + ℓ) s ↔ SetTime φ ε (a + π) (a + π + ℓ) s) ∧
    (SetTime φ ε a (a + ℓ) s ↔ RiseTime φ ε (a + π) (a + π + ℓ) s)

theorem c03_true : c03 := by
  intro φ ε _ a ℓ _ _ s
  have hc : cos (a + π + ℓ) = -cos (a + ℓ) := by rw [show a + π + ℓ = (a + ℓ) + π by ring, cos_add_pi]
  have hs : sin (a + π + ℓ) = -sin (a + ℓ) := by rw [show a + π + ℓ = (a + ℓ) + π by ring, sin_add_pi]
  have P := fun t => antip (φ := φ) (ε := ε) (t := t) (cos_add_pi a) (sin_add_pi a)
  have Q := fun t => antip (φ := φ) (ε := ε) (t := t) hc hs
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨h0, h1, t, hA, hB⟩; exact ⟨h0, h1, t, (P t).1.1 hA, (Q _).1.1 hB⟩
  · rintro ⟨h0, h1, t, hA, hB⟩; exact ⟨h0, h1, t, (P t).1.2 hA, (Q _).1.2 hB⟩
  · rintro ⟨h0, h1, t, hA, hB⟩; exact ⟨h0, h1, t, (P t).2.1 hA, (Q _).2.1 hB⟩
  · rintro ⟨h0, h1, t, hA, hB⟩; exact ⟨h0, h1, t, (P t).2.2 hA, (Q _).2.2 hB⟩

/-- euclid-phaenomena-12. "Of the semicircle after Cancer the equal arcs set in unequal times: in the greatest
those at the junctions with the tropics, in less those next to them, in the least those at the equator; and in
equal time those equally distant from the equator both set and rise." The semicircle runs from `π/2` to `3π/2`,
crossing the equator at `π`; arcs of length `ℓ` from `a` and from `b` within it. -/
def c04 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ a b ℓ, 0 < ℓ → π / 2 ≤ a → a + ℓ ≤ 3 * π / 2 → π / 2 ≤ b → b + ℓ ≤ 3 * π / 2 →
    (|b + ℓ / 2 - π| < |a + ℓ / 2 - π| →
      ∀ s s', SetTime φ ε a (a + ℓ) s → SetTime φ ε b (b + ℓ) s' → s' < s) ∧
    (|a + ℓ / 2 - π| = |b + ℓ / 2 - π| →
      (∀ s s', SetTime φ ε a (a + ℓ) s → SetTime φ ε b (b + ℓ) s' → s = s') ∧
      (∀ s s', RiseTime φ ε a (a + ℓ) s → RiseTime φ ε b (b + ℓ) s' → s = s'))

/-- euclid-phaenomena-13. "Of the semicircle after Capricorn the equal arcs rise in unequal times: in the
greatest those at the junctions with the tropics, in less those next to them, in the least those at the equator;
and in equal times those equally distant from the equator both set and rise." The semicircle runs from `3π/2` to
`5π/2`, crossing the equator at `2π`. -/
def c05 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ a b ℓ, 0 < ℓ → 3 * π / 2 ≤ a → a + ℓ ≤ 5 * π / 2 → 3 * π / 2 ≤ b →
    b + ℓ ≤ 5 * π / 2 →
    (|b + ℓ / 2 - 2 * π| < |a + ℓ / 2 - 2 * π| →
      ∀ s s', RiseTime φ ε a (a + ℓ) s → RiseTime φ ε b (b + ℓ) s' → s' < s) ∧
    (|a + ℓ / 2 - 2 * π| = |b + ℓ / 2 - 2 * π| →
      (∀ s s', SetTime φ ε a (a + ℓ) s → SetTime φ ε b (b + ℓ) s' → s = s') ∧
      (∀ s s', RiseTime φ ε a (a + ℓ) s → RiseTime φ ε b (b + ℓ) s' → s = s'))

/-- euclid-phaenomena-13, lemma. "Of equal arcs of the circle of the signs equally distant from either tropic
junction, in the time in which the one rises the other sets, and conversely." The junction `J` is `π/2` or
`3π/2`; the arcs are from `J - d - ℓ` to `J - d` and from `J + d` to `J + d + ℓ`. -/
def c06 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ J, (J = π / 2 ∨ J = 3 * π / 2) → ∀ d ℓ, 0 ≤ d → 0 < ℓ → ∀ s,
    (RiseTime φ ε (J - d - ℓ) (J - d) s ↔ SetTime φ ε (J + d) (J + d + ℓ) s) ∧
    (SetTime φ ε (J - d - ℓ) (J - d) s ↔ RiseTime φ ε (J + d) (J + d + ℓ) s)

theorem c06_true : c06 := by
  intro φ ε _ J hJ d ℓ _ _ s
  have e1 := junction hJ (J - d - ℓ)
  have e2 := junction hJ (J - d)
  rw [show 2 * J - (J - d - ℓ) = J + d + ℓ by ring] at e1
  rw [show 2 * J - (J - d) = J + d by ring] at e2
  have R1 := fun t t' (h : t + t' = π) => solst (φ := φ) (ε := ε) e1.1 e1.2 h
  have R2 := fun t t' (h : t + t' = π) => solst (φ := φ) (ε := ε) e2.1 e2.2 h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨h0, h1, t, hA, hB⟩
    exact ⟨h0, h1, π - (t + s), (R2 _ _ (by ring)).1.1 hB, (R1 t _ (by ring)).1.1 hA⟩
  · rintro ⟨h0, h1, τ, hA, hB⟩
    exact ⟨h0, h1, π - (τ + s), (R1 _ _ (by ring)).1.2 hB, (R2 _ _ (by ring)).1.2 hA⟩
  · rintro ⟨h0, h1, t, hA, hB⟩
    exact ⟨h0, h1, π - (t + s), (R2 _ _ (by ring)).2.1 hB, (R1 t _ (by ring)).2.1 hA⟩
  · rintro ⟨h0, h1, τ, hA, hB⟩
    exact ⟨h0, h1, π - (τ + s), (R1 _ _ (by ring)).2.2 hB, (R2 _ _ (by ring)).2.2 hA⟩

/-- euclid-phaenomena-14 (first part). "Equal arcs of the circle of the signs do not cross the visible
hemisphere in equal time, but always in more the one nearer the summer tropic than the one farther, when the
pole of the horizon is between the arctic circle and the summer tropic." Arcs not greater than a semicircle
(Euclid's proof), in the semicircle from the winter junction `-π/2` to the summer junction `π/2`; the arc from `b`
is nearer the summer tropic when `a < b`. -/
def c07 : Prop :=
  ∀ φ ε, Sky φ ε → ZenithBetween φ ε → ∀ a b ℓ, 0 < ℓ → -(π / 2) ≤ a → b + ℓ ≤ π / 2 → a < b →
    ∀ s s', VisTime φ ε a (a + ℓ) s → VisTime φ ε b (b + ℓ) s' → s < s'

/-- euclid-phaenomena-14 (second part). "Likewise also of those in the other semicircle the equal arcs do not
cross the visible hemisphere in equal time, but always in more the one nearer the junction of the summer tropic
than the one farther; and in equal [time] those equally distant from either junction." The other semicircle runs
from `π/2` to `3π/2`; the arc from `b` is nearer the summer junction when `b < a`. -/
def c08 : Prop :=
  ∀ φ ε, Sky φ ε → ZenithBetween φ ε →
    (∀ a b ℓ, 0 < ℓ → π / 2 ≤ b → a + ℓ ≤ 3 * π / 2 → b < a →
      ∀ s s', VisTime φ ε a (a + ℓ) s → VisTime φ ε b (b + ℓ) s' → s < s') ∧
    (∀ J, (J = π / 2 ∨ J = 3 * π / 2) → ∀ d ℓ, 0 ≤ d → 0 < ℓ → ℓ ≤ π →
      ∀ s s', VisTime φ ε (J - d - ℓ) (J - d) s → VisTime φ ε (J + d) (J + d + ℓ) s' → s = s')

/-- euclid-phaenomena-15. "Of equal and opposite arcs of the circle of the signs, in the time in which the one
crosses the visible hemisphere, the other crosses the invisible; and in the time in which the one crosses the
invisible, the other the visible." -/
def c09 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ a ℓ, 0 < ℓ → ℓ < 2 * π → ∀ s,
    (VisTime φ ε a (a + ℓ) s ↔ InvisTime φ ε (a + π) (a + π + ℓ) s) ∧
    (InvisTime φ ε a (a + ℓ) s ↔ VisTime φ ε (a + π) (a + π + ℓ) s)

theorem c09_true : c09 := by
  intro φ ε _ a ℓ _ _ s
  have hc : cos (a + π + ℓ) = -cos (a + ℓ) := by rw [show a + π + ℓ = (a + ℓ) + π by ring, cos_add_pi]
  have hs : sin (a + π + ℓ) = -sin (a + ℓ) := by rw [show a + π + ℓ = (a + ℓ) + π by ring, sin_add_pi]
  have P := fun t => antip (φ := φ) (ε := ε) (t := t) (cos_add_pi a) (sin_add_pi a)
  have Q := fun t => antip (φ := φ) (ε := ε) (t := t) hc hs
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨h0, h1, t, hA, hB⟩; exact ⟨h0, h1, t, (P t).1.1 hA, (Q _).2.1 hB⟩
  · rintro ⟨h0, h1, t, hA, hB⟩; exact ⟨h0, h1, t, (P t).1.2 hA, (Q _).2.2 hB⟩
  · rintro ⟨h0, h1, t, hA, hB⟩; exact ⟨h0, h1, t, (P t).2.1 hA, (Q _).1.1 hB⟩
  · rintro ⟨h0, h1, t, hA, hB⟩; exact ⟨h0, h1, t, (P t).2.2 hA, (Q _).1.2 hB⟩

/-- euclid-phaenomena-16. "Equal arcs of the circle of the signs do not cross the invisible hemisphere in equal
time, but always in more the one nearer the junction of the winter tropic than the one farther, and in equal
those equally distant from either junction." Within either semicircle between the junctions (the winter junction
is `-π/2` for the first, `3π/2` for the second). -/
def c10 : Prop :=
  ∀ φ ε, Sky φ ε → ZenithBetween φ ε →
    (∀ a b ℓ, 0 < ℓ → -(π / 2) ≤ a → b + ℓ ≤ π / 2 → a < b →
      ∀ s s', InvisTime φ ε a (a + ℓ) s → InvisTime φ ε b (b + ℓ) s' → s' < s) ∧
    (∀ a b ℓ, 0 < ℓ → π / 2 ≤ a → b + ℓ ≤ 3 * π / 2 → a < b →
      ∀ s s', InvisTime φ ε a (a + ℓ) s → InvisTime φ ε b (b + ℓ) s' → s < s') ∧
    (∀ J, (J = π / 2 ∨ J = 3 * π / 2) → ∀ d ℓ, 0 ≤ d → 0 < ℓ → ℓ ≤ π →
      ∀ s s', InvisTime φ ε (J - d - ℓ) (J - d) s → InvisTime φ ε (J + d) (J + d + ℓ) s' → s = s')

/-- euclid-phaenomena-17. "Of arcs on either side of the equator, equal and equally distant from the equator, in
the time in which the one crosses the visible hemisphere the other crosses the invisible, and in the time in which
the one crosses the invisible hemisphere the other the visible." The equinox `E` is `0` or `π`; the arcs are from
`E - d - ℓ` to `E - d` and from `E + d` to `E + d + ℓ`, each within its semicircle (`d + ℓ ≤ π`). -/
def c11 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ E, (E = 0 ∨ E = π) → ∀ d ℓ, 0 ≤ d → 0 < ℓ → d + ℓ ≤ π → ∀ s,
    (VisTime φ ε (E - d - ℓ) (E - d) s ↔ InvisTime φ ε (E + d) (E + d + ℓ) s) ∧
    (InvisTime φ ε (E - d - ℓ) (E - d) s ↔ VisTime φ ε (E + d) (E + d + ℓ) s)

theorem c11_true : c11 := by
  intro φ ε _ E hE d ℓ _ _ _ s
  have e1 := equinox hE (E - d - ℓ)
  have e2 := equinox hE (E - d)
  rw [show 2 * E - (E - d - ℓ) = E + d + ℓ by ring] at e1
  rw [show 2 * E - (E - d) = E + d by ring] at e2
  have R1 := fun t t' (h : t + t' = π) => equin (φ := φ) (ε := ε) e1.1 e1.2 h
  have R2 := fun t t' (h : t + t' = π) => equin (φ := φ) (ε := ε) e2.1 e2.2 h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨h0, h1, t, hA, hB⟩
    exact ⟨h0, h1, π - (t + s), (R2 _ _ (by ring)).2.1 hB, (R1 t _ (by ring)).1.1 hA⟩
  · rintro ⟨h0, h1, τ, hA, hB⟩
    exact ⟨h0, h1, π - (τ + s), (R1 _ _ (by ring)).1.2 hB, (R2 _ _ (by ring)).2.2 hA⟩
  · rintro ⟨h0, h1, t, hA, hB⟩
    exact ⟨h0, h1, π - (t + s), (R2 _ _ (by ring)).1.1 hB, (R1 t _ (by ring)).2.1 hA⟩
  · rintro ⟨h0, h1, τ, hA, hB⟩
    exact ⟨h0, h1, π - (τ + s), (R1 _ _ (by ring)).2.2 hB, (R2 _ _ (by ring)).1.2 hA⟩

/-- euclid-phaenomena-18. "Of equal arcs in the semicircle cut off by the equator toward the summer tropic, one
of them crosses the visible hemisphere in more time than the remaining one the invisible, and any one than any
other." The semicircle from `0` to `π`; arcs less than the semicircle. -/
def c12 : Prop :=
  ∀ φ ε, Sky φ ε → ZenithBetween φ ε → ∀ a b ℓ, 0 < ℓ → ℓ < π → 0 ≤ a → a + ℓ ≤ π → 0 ≤ b →
    b + ℓ ≤ π → ∀ s s', VisTime φ ε a (a + ℓ) s → InvisTime φ ε b (b + ℓ) s' → s' < s

/-- euclid-phaenomena-18 (second part). "Likewise also of equal arcs in the other semicircle, cut off by the
equator toward the winter tropic, one of them crosses the invisible hemisphere in more time than the remaining one
the visible, and any one than any other." The semicircle from `π` to `2π`. -/
def c13 : Prop :=
  ∀ φ ε, Sky φ ε → ZenithBetween φ ε → ∀ a b ℓ, 0 < ℓ → ℓ < π → π ≤ a → a + ℓ ≤ 2 * π → π ≤ b →
    b + ℓ ≤ 2 * π → ∀ s s', InvisTime φ ε a (a + ℓ) s → VisTime φ ε b (b + ℓ) s' → s' < s

/-! ### Euclid, Porisms (Pappus VII) -/

/-- euclid-porisms-first. "If from two given points straight lines are inflected to a straight line given in
position, and one cuts off from a straight line given in position [a segment reaching to a given point on it], the
other also will cut off from another [a segment] having a given ratio [to the first]." "Given" as in Euclid's
Data (R14): the data are a set `S` of points; the two points `A`, `B`, the lines `L₁L₂`, `M₁M₂` and the point `E`
on `M₁M₂` are constructible from `S`; the conclusion is that there are a line `N₁N₂` and a point `F` on it,
constructible from `S`, and a ratio `k` of two lengths between constructible points, such that for every point
`P` of the first line, where `AP` meets `M₁M₂` in `X` and `BP` meets `N₁N₂` in `Y`, `FY = k · EX`. -/
def c14 : Prop :=
  ∀ (S : Set Pt) (A B L₁ L₂ M₁ M₂ E : Pt), Constructible S A → Constructible S B →
    (Constructible S L₁ ∧ Constructible S L₂ ∧ L₁ ≠ L₂) →
    (Constructible S M₁ ∧ Constructible S M₂ ∧ M₁ ≠ M₂) → Constructible S E → A ≠ B →
    line[ℝ, L₁, L₂] ≠ line[ℝ, M₁, M₂] →
    A ∉ line[ℝ, L₁, L₂] → B ∉ line[ℝ, L₁, L₂] → A ∉ line[ℝ, M₁, M₂] → E ∈ line[ℝ, M₁, M₂] →
    ∃ N₁ N₂ F : Pt, ∃ k : ℝ, (Constructible S N₁ ∧ Constructible S N₂ ∧ N₁ ≠ N₂) ∧
      line[ℝ, N₁, N₂] ≠ line[ℝ, M₁, M₂] ∧ B ∉ line[ℝ, N₁, N₂] ∧
      Constructible S F ∧ F ∈ line[ℝ, N₁, N₂] ∧
      (∃ K₁ K₂ K₃ K₄ : Pt, Constructible S K₁ ∧ Constructible S K₂ ∧ Constructible S K₃ ∧
        Constructible S K₄ ∧ K₁ ≠ K₂ ∧ K₃ ≠ K₄ ∧ k = dist K₁ K₂ / dist K₃ K₄) ∧
      ∀ P X Y : Pt, P ∈ line[ℝ, L₁, L₂] → X ∈ line[ℝ, M₁, M₂] → X ∈ line[ℝ, A, P] →
        Y ∈ line[ℝ, N₁, N₂] → Y ∈ line[ℝ, B, P] → dist F Y = k * dist E X

/-! ### Euclid, Surface Loci (Pappus VII) -/

/-- euclid-surface-loci-l2a. "Two points `A`, `B` being given and `ΓΔ` at right angles, let the ratio of the
square on `AΔ` to the squares on `ΓΔ`, `ΔB` be equal to equal. I say that `Γ` lies on a parabola [given] in
position passing through `Z` [the midpoint of `AB`]" — with axis `ZB` and parameter twice `AB` (the analysis), and
the part `ZΓH` of the parabola over `ZB` makes the locus (the synthesis: for `Δ` between `Z` and `B`, the
symptom `ΓΔ² = 2AB · ZΔ` gives back `AΔ² = ΓΔ² + ΔB²`). `Δ` on the line `AB`, `ΓΔ ⊥ AB`, `Γ ≠ Δ`. -/
def c16 : Prop :=
  ∀ (A B Γ Δ : Pt), A ≠ B → (∃ s : ℝ, Δ = A + s • (B - A)) → Γ ≠ Δ → inner ℝ (Γ - Δ) (B - A) = 0 →
    (dist A Δ ^ 2 = dist Γ Δ ^ 2 + dist Δ B ^ 2 →
      Γ ∈ Parabola ((1 / 2 : ℝ) • (A + B)) B (2 * dist A B)) ∧
    (Wbtw ℝ ((1 / 2 : ℝ) • (A + B)) Δ B →
      dist Γ Δ ^ 2 = 2 * dist A B * dist ((1 / 2 : ℝ) • (A + B)) Δ →
      dist A Δ ^ 2 = dist Γ Δ ^ 2 + dist Δ B ^ 2)

theorem c16_true : c16 := by
  intro A B Γ Δ hAB ⟨s, hΔ⟩ _ hperp
  set u := B - A with hu
  set w := Γ - Δ with hw
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set Z := (1 / 2 : ℝ) • (A + B) with hZ
  have hB : B = Z + (1 / 2 : ℝ) • u := by
    simp only [hZ, hu]; module
  have hX : Γ - Z = (s - 1 / 2) • u + w := by
    simp only [hZ, hu, hw, hΔ]; module
  have huw : inner ℝ u w = 0 := by rw [real_inner_comm]; exact hperp
  have hab : absc Z B Γ = (s - 1 / 2) * ‖u‖ := by
    rw [show absc Z B Γ = absc Z (Z + (1 / 2 : ℝ) • u) Γ by rw [← hB], absc_smul _ _ _ (by norm_num : (0:ℝ) < 1 / 2), hX, inner_add_left, inner_smul_left, hperp,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
    try ring
  have hnorm : ‖Γ - Z‖ ^ 2 = (s - 1 / 2) ^ 2 * ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [hX, norm_add_sq_real, inner_smul_left, huw, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp
  have hAΔ : dist A Δ = |s| * ‖u‖ := by
    rw [dist_eq_norm, hΔ, show A - (A + s • (B - A)) = -(s • u) by simp [hu], norm_neg, norm_smul,
      Real.norm_eq_abs]
  have hΔB : dist Δ B = |1 - s| * ‖u‖ := by
    rw [dist_eq_norm, hΔ, show A + s • (B - A) - B = -((1 - s) • u) by simp only [hu]; module, norm_neg,
      norm_smul, Real.norm_eq_abs]
  have hΓΔ : dist Γ Δ = ‖w‖ := dist_eq_norm _ _
  have hAB' : dist A B = ‖u‖ := by rw [dist_comm, dist_eq_norm]
  have key : dist A Δ ^ 2 = dist Γ Δ ^ 2 + dist Δ B ^ 2 → Γ ∈ Parabola Z B (2 * dist A B) := by
    simp only [Parabola, Set.mem_setOf_eq, ordSq, hab, hnorm, hAΔ, hΔB, hΓΔ, hAB', mul_pow, sq_abs]
    intro h; nlinarith [h]
  refine ⟨key, fun hW h => ?_⟩
  obtain ⟨t, ⟨ht0, -⟩, ht⟩ := hW
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at ht
  have e : (s - 1 / 2 - t / 2) • u = 0 := by
    have : (s - 1 / 2 - t / 2) • u = (A + s • (B - A)) - (t • (B - Z) + Z) := by
      simp only [hZ, hu]; module
    rw [this, ht, hΔ, sub_self]
  have hs : s - 1 / 2 - t / 2 = 0 := (smul_eq_zero.1 e).resolve_right hu0
  have hZΔ : dist Z Δ = (s - 1 / 2) * ‖u‖ := by
    rw [dist_eq_norm, hΔ, show Z - (A + s • (B - A)) = -((s - 1 / 2) • u) by simp only [hZ, hu]; module,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs, ht0])]
  rw [hZΔ, hΓΔ, hAB'] at h
  rw [hAΔ, hΔB, hΓΔ, mul_pow, mul_pow, sq_abs, sq_abs]
  linear_combination -h

/-- euclid-surface-loci-l2b. "Again let the two given points be `A`, `B`, and `ΔΓ` a straight line at right
angles, and let the ratio of the square on `AΔ` to the squares on `BΔ`, `ΔΓ` be, in the first case, less to
greater, in the second greater to less. I say that `Γ` lies on a section of a cone: in the first case an
ellipse, in the second a hyperbola." (The scribe's text; Hultsch and Commandino exchange the two cases.) -/
def c17 : Prop :=
  ∀ (A B : Pt), A ≠ B →
    (∀ k : ℝ, 0 < k → k < 1 → ∃ (V W : Pt) (d p : ℝ), V ≠ W ∧ 0 < d ∧ 0 < p ∧
      ∀ Γ Δ : Pt, (∃ s : ℝ, Δ = A + s • (B - A)) → Γ ≠ Δ → inner ℝ (Γ - Δ) (B - A) = 0 →
        dist A Δ ^ 2 = k * (dist B Δ ^ 2 + dist Δ Γ ^ 2) → Γ ∈ Ellipse V W d p) ∧
    (∀ k : ℝ, 1 < k → ∃ (V W : Pt) (d p : ℝ), V ≠ W ∧ 0 < d ∧ 0 < p ∧
      ∀ Γ Δ : Pt, (∃ s : ℝ, Δ = A + s • (B - A)) → Γ ≠ Δ → inner ℝ (Γ - Δ) (B - A) = 0 →
        dist A Δ ^ 2 = k * (dist B Δ ^ 2 + dist Δ Γ ^ 2) → Γ ∈ Hyperbola V W d p)

theorem c17_false : ¬ c17 := by
  intro h
  have hAB : (!₂[0, 0] : Pt) ≠ !₂[2, 0] := by
    intro h'
    have := congrArg (fun P : Pt => P 0) h'
    norm_num at this
  obtain ⟨V, W, d, p, hVW, hd, hp, hE⟩ := (h _ _ hAB).1 (1 / 2) (by norm_num) (by norm_num)
  set x : ℝ := ‖V‖ + d + p + 1 with hx
  have hx1 : 1 ≤ x := by have := norm_nonneg V; linarith
  have hy : 0 < x ^ 2 + 4 * x - 4 := by nlinarith
  set y := Real.sqrt (x ^ 2 + 4 * x - 4)
  have hy2 : y ^ 2 = x ^ 2 + 4 * x - 4 := Real.sq_sqrt hy.le
  have hy0 : 0 < y := Real.sqrt_pos.mpr hy
  have hmem := hE !₂[x, y] !₂[x, 0]
    ⟨x / 2, by ext i; fin_cases i <;> simp <;> ring⟩
    (by intro h'; have := congrArg (fun P : Pt => P 1) h'; simp at this; linarith)
    (by rw [inner2]; simp)
    (by
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
      nlinarith [hy2])
  have hb := ellipse_bdd hVW hd hp hmem
  have hG : ‖(!₂[x, y] : Pt)‖ ^ 2 = x ^ 2 + y ^ 2 := by rw [normsq2]; simp
  have hGx : x ≤ ‖(!₂[x, y] : Pt)‖ := by
    by_contra hc
    push_neg at hc
    nlinarith [norm_nonneg (!₂[x, y] : Pt)]
  have htri := norm_sub_norm_le (!₂[x, y] : Pt) V
  have hge : d + p + 1 ≤ ‖(!₂[x, y] : Pt) - V‖ := by linarith
  nlinarith

/-- euclid-surface-loci-l2. "Let `AB` be a straight line given in position and `Γ` given in the same plane, and let
`ΔΓ` be drawn and `ΔE` perpendicular, and let the ratio of `ΓΔ` to `ΔE` be given. I say that `Δ` lies on a section of
a cone: if the ratio is equal to equal, a parabola; if less to greater, an ellipse; if greater to less, a
hyperbola." `Γ` not on `AB`; `E` the foot on `AB` of the perpendicular from `Δ`; `e` the given ratio. -/
def c18 : Prop :=
  ∀ (A B Γ : Pt) (e : ℝ), A ≠ B → (∀ s : ℝ, Γ ≠ A + s • (B - A)) → 0 < e →
    (e = 1 → ∃ (V W : Pt) (p : ℝ), V ≠ W ∧ 0 < p ∧
      ∀ Δ E : Pt, (∃ r : ℝ, E = A + r • (B - A)) → inner ℝ (Δ - E) (B - A) = 0 →
        dist Γ Δ = e * dist Δ E → Δ ∈ Parabola V W p) ∧
    (e < 1 → ∃ (V W : Pt) (d p : ℝ), V ≠ W ∧ 0 < d ∧ 0 < p ∧
      ∀ Δ E : Pt, (∃ r : ℝ, E = A + r • (B - A)) → inner ℝ (Δ - E) (B - A) = 0 →
        dist Γ Δ = e * dist Δ E → Δ ∈ Ellipse V W d p) ∧
    (1 < e → ∃ (V W : Pt) (d p : ℝ), V ≠ W ∧ 0 < d ∧ 0 < p ∧
      ∀ Δ E : Pt, (∃ r : ℝ, E = A + r • (B - A)) → inner ℝ (Δ - E) (B - A) = 0 →
        dist Γ Δ = e * dist Δ E → Δ ∈ Hyperbola V W d p)

namespace Ha

/-- The focus-directrix computation: with `O` the foot of `Γ`, `n = Γ - O`, `c = ‖n‖`, vertex
`V = O + n/(1+e)`, and `W = Γ`, a point `Δ` with `ΓΔ = e · ΔE` has abscissa `σ - c/(1+e)` and square on the
ordinate `(e² - 1) σ² + 2 c σ - c²`, where `σ` is its signed distance from the directrix. -/
lemma focus_core (A B Γ : Pt) (e : ℝ) (hAB : A ≠ B) (hΓ : ∀ s : ℝ, Γ ≠ A + s • (B - A)) (he : 0 < e) :
    ∃ (V : Pt) (c : ℝ), 0 < c ∧ V ≠ Γ ∧ ∀ Δ E : Pt, (∃ r : ℝ, E = A + r • (B - A)) →
      inner ℝ (Δ - E) (B - A) = 0 → dist Γ Δ = e * dist Δ E →
      ∃ σ : ℝ, absc V Γ Δ = σ - c / (1 + e) ∧ ordSq V Γ Δ = (e ^ 2 - 1) * σ ^ 2 + 2 * c * σ - c ^ 2 := by
  set u := B - A with hu
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set t0 := inner ℝ (Γ - A) u / ‖u‖ ^ 2 with ht0
  set O := A + t0 • u with hO
  set n := Γ - O with hn
  have hnu : inner ℝ n u = 0 := by
    have hn' : n = (Γ - A) - t0 • u := by simp only [hn, hO]; abel
    rw [hn', inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial, ht0,
      div_mul_cancel₀ _ (pow_pos hun 2).ne', sub_self]
  have hn0 : n ≠ 0 := by
    intro h0; apply hΓ t0; rw [← sub_eq_zero]; simpa [hn, hO] using h0
  set c := ‖n‖ with hc
  have hc0 : 0 < c := norm_pos_iff.mpr hn0
  have he1 : 0 < 1 + e := by linarith
  set V := O + (1 / (1 + e)) • n with hV
  have hΓV : Γ = V + (e / (1 + e)) • n := by
    simp only [hV, hn]
    rw [add_assoc, ← add_smul, show 1 / (1 + e) + e / (1 + e) = 1 by field_simp, one_smul]; abel
  refine ⟨V, c, hc0, ?_, ?_⟩
  · intro hVΓ
    have : (e / (1 + e)) • n = 0 := by
      have := hΓV; rw [hVΓ] at this; simpa using this.symm
    rcases smul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact hn0 h
  intro Δ E ⟨r, hE⟩ hperp hratio
  refine ⟨inner ℝ (Δ - O) n / c, ?_, ?_⟩
  · conv_lhs => rw [hΓV]
    rw [absc_smul _ _ _ (by positivity), show Δ - V = (Δ - O) - (1 / (1 + e)) • n by simp only [hV]; abel,
      inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial, ← hc]
    field_simp
    try ring
  · -- distances
    set P := inner ℝ (Δ - O) n
    have hEO : E - O = (r - t0) • u := by simp only [hE, hO]; module
    have hEn : inner ℝ (Δ - E) n = P := by
      rw [show Δ - E = (Δ - O) - (E - O) by abel, inner_sub_left, hEO, inner_smul_left,
        real_inner_comm n u, hnu]
      simp [P]
    have hDE : ‖Δ - E‖ ^ 2 * c ^ 2 = P ^ 2 := by
      rw [← hEn]; exact perp2D _ _ _ hu0 hperp hnu
    have hDΓ : ‖Δ - Γ‖ ^ 2 = ‖Δ - O‖ ^ 2 - 2 * P + c ^ 2 := by
      rw [show Δ - Γ = (Δ - O) - n by simp only [hn]; abel, norm_sub_sq_real]
    have hr2 : ‖Δ - Γ‖ ^ 2 = e ^ 2 * ‖Δ - E‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm Δ Γ, hratio, mul_pow]
    have hN : ‖Δ - O‖ ^ 2 = e ^ 2 * P ^ 2 / c ^ 2 + 2 * P - c ^ 2 := by
      have hDE' : ‖Δ - E‖ ^ 2 = P ^ 2 / c ^ 2 := by field_simp; linarith
      rw [hDE'] at hr2
      have : e ^ 2 * P ^ 2 / c ^ 2 = e ^ 2 * (P ^ 2 / c ^ 2) := by ring
      linarith
    have habs : absc V Γ Δ = P / c - c / (1 + e) := by
      conv_lhs => rw [hΓV]
      rw [absc_smul _ _ _ (by positivity), show Δ - V = (Δ - O) - (1 / (1 + e)) • n by simp only [hV]; abel,
        inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial, ← hc]
      field_simp
      try ring
    have hnV : ‖Δ - V‖ ^ 2 = ‖Δ - O‖ ^ 2 - 2 / (1 + e) * P + c ^ 2 / (1 + e) ^ 2 := by
      rw [show Δ - V = (Δ - O) - (1 / (1 + e)) • n by simp only [hV]; abel, norm_sub_sq_real,
        inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (1 + e))]
      simp only [← hc, P]
      field_simp
      try ring
    rw [ordSq, hnV, habs, hN]
    field_simp
    try ring

end Ha

theorem c18_true : c18 := by
  intro A B Γ e hAB hΓ he
  obtain ⟨V, c, hc, hVΓ, hcore⟩ := focus_core A B Γ e hAB hΓ he
  have he1 : 0 < 1 + e := by linarith
  refine ⟨fun h1 => ⟨V, Γ, 2 * c, hVΓ, by positivity, ?_⟩, fun h1 => ⟨V, Γ, 2 * c * e / (1 - e ^ 2),
    2 * c * e, hVΓ, ?_, by positivity, ?_⟩, fun h1 => ⟨V, Γ, 2 * c * e / (e ^ 2 - 1), 2 * c * e, hVΓ, ?_,
    by positivity, ?_⟩⟩
  · intro Δ E hE hp hr
    obtain ⟨σ, ha, ho⟩ := hcore Δ E hE hp hr
    simp only [Parabola, Set.mem_setOf_eq, ha, ho, h1]
    field_simp; ring
  · have : 0 < 1 - e ^ 2 := by nlinarith
    positivity
  · intro Δ E hE hp hr
    obtain ⟨σ, ha, ho⟩ := hcore Δ E hE hp hr
    have : 0 < 1 - e ^ 2 := by nlinarith
    have : (1 - e) ≠ 0 := by nlinarith
    simp only [Ellipse, Set.mem_setOf_eq, ha, ho]
    field_simp; ring
  · have : 0 < e ^ 2 - 1 := by nlinarith
    positivity
  · intro Δ E hE hp hr
    obtain ⟨σ, ha, ho⟩ := hcore Δ E hE hp hr
    have : 0 < e ^ 2 - 1 := by nlinarith
    have : (e - 1) ≠ 0 := by nlinarith
    simp only [Hyperbola, Set.mem_setOf_eq, ha, ho]
    field_simp; ring

/-! ### Zhuangzi 33 -/

namespace Ha

/-- Length (in chi) of the stick left after `n` days of taking away half of it each day. -/
noncomputable def stick : ℕ → ℝ
  | 0 => 1
  | n + 1 => stick n - stick n / 2

end Ha

/-- zhuangzi-tianxia-hui-shi-paradoxes-d21. "A stick one chi long: take away half of it each day, and in ten
thousand generations it will not be exhausted." Stated for every number of days. -/
def c19 : Prop := ∀ n : ℕ, 0 < Ha.stick n

theorem c19_true : c19 := by
  intro n
  induction n with
  | zero => simp [Ha.stick]
  | succ n ih => simp only [Ha.stick]; linarith

/-! ### ps.-Aristotle, Mechanica -/

/-- ps-aristotle-mechanica-intro-d. "Of the points on the one line drawn from the centre, none is carried as fast
as another, but always the one farther from the fixed end is faster." Points at distances `r₁`, `r₂` from the
fixed end, while the line turns through the angle `θ`, traverse the arcs `r₁ θ`, `r₂ θ`. -/
def c21 : Prop :=
  ∀ r₁ r₂ θ : ℝ, 0 < r₁ → 0 < r₂ → 0 < θ → (r₁ ≠ r₂ → r₁ * θ ≠ r₂ * θ) ∧ (r₁ < r₂ → r₁ * θ < r₂ * θ)

theorem c21_true : c21 := by
  intro r₁ r₂ θ _ _ hθ
  refine ⟨fun h h' => h (mul_right_cancel₀ hθ.ne' h'), fun h => mul_lt_mul_of_pos_right h hθ⟩

/-- ps-aristotle-mechanica-1-c. "When it is carried in some ratio, what is carried must be carried in a straight
line, and this becomes the diagonal of the figure which the lines put together in this ratio make. ... Let the
ratio be that of `AB` to `AΓ`; ... `A` carried to `Δ` and `AB` to `E`; ... `AΔ` must have to `AE` this ratio ...
so `A` will be at `Z`; ... it will always be on the diagonal." The body moves the distance `d₁ t` along `AB` and
`d₂ t` along `AΓ`, with `d₁ : d₂ = AB : AΓ` at all times; it is always on the diagonal `AZ` of the
parallelogram on `AB`, `AΓ`; and ("it is clear then that what is carried along the diagonal by two motions must
be carried in the ratio of the sides") conversely. -/
def c24 : Prop :=
  ∀ (A B Γ : Pt) (d₁ d₂ : ℝ → ℝ), A ≠ B → A ≠ Γ → (∀ s : ℝ, Γ - A ≠ s • (B - A)) →
    ((∀ t, d₁ t * dist A Γ = d₂ t * dist A B) →
      ∀ t, ∃ c : ℝ, A + (d₁ t / dist A B) • (B - A) + (d₂ t / dist A Γ) • (Γ - A) =
        A + c • ((B - A) + (Γ - A))) ∧
    ((∀ t, ∃ c : ℝ, A + (d₁ t / dist A B) • (B - A) + (d₂ t / dist A Γ) • (Γ - A) =
        A + c • ((B - A) + (Γ - A))) →
      ∀ t, d₁ t * dist A Γ = d₂ t * dist A B)

theorem c24_true : c24 := by
  intro A B Γ d₁ d₂ hAB hAΓ hnot
  have h1 : 0 < dist A B := dist_pos.mpr hAB
  have h2 : 0 < dist A Γ := dist_pos.mpr hAΓ
  refine ⟨fun hr t => ⟨d₁ t / dist A B, ?_⟩, fun hd t => ?_⟩
  · have : d₂ t / dist A Γ = d₁ t / dist A B := by
      rw [div_eq_div_iff h2.ne' h1.ne']; linarith [hr t]
    rw [this, smul_add, add_assoc]
  · obtain ⟨c, hc⟩ := hd t
    have e : (d₁ t / dist A B - c) • (B - A) + (d₂ t / dist A Γ - c) • (Γ - A) = 0 := by
      have : (d₁ t / dist A B - c) • (B - A) + (d₂ t / dist A Γ - c) • (Γ - A) =
          (A + (d₁ t / dist A B) • (B - A) + (d₂ t / dist A Γ) • (Γ - A)) -
            (A + c • ((B - A) + (Γ - A))) := by module
      rw [this, hc, sub_self]
    have hβ : d₂ t / dist A Γ - c = 0 := by
      by_contra hne
      apply hnot (-(d₁ t / dist A B - c) / (d₂ t / dist A Γ - c))
      have : (d₂ t / dist A Γ - c) • (Γ - A) = -((d₁ t / dist A B - c) • (B - A)) :=
        eq_neg_of_add_eq_zero_right e
      calc Γ - A = (d₂ t / dist A Γ - c)⁻¹ • ((d₂ t / dist A Γ - c) • (Γ - A)) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = _ := by rw [this, smul_neg, smul_smul, ← neg_smul]; congr 1; ring
    rw [hβ, zero_smul, add_zero] at e
    have hα : d₁ t / dist A B - c = 0 := (smul_eq_zero.1 e).resolve_right (sub_ne_zero.2 hAB.symm)
    have : d₁ t / dist A B = d₂ t / dist A Γ := by linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at this; linarith

/-- ps-aristotle-mechanica-1-d. "If it is carried in no ratio, for no time, by two motions, it is impossible
that the motion be straight. ... So it becomes curved, being carried by two motions in no ratio for no time."
The body is at `A + x t • e₁ + y t • e₂`, moved along the two independent directions `e₁`, `e₂`. If on no interval
of time the two displacements keep a constant ratio, then on no interval does it move in a straight line. -/
def c25 : Prop :=
  ∀ (A e₁ e₂ : Pt) (x y : ℝ → ℝ), (∀ a b : ℝ, a • e₁ + b • e₂ = 0 → a = 0 ∧ b = 0) →
    (∀ t₀ t₁, t₀ < t₁ → ¬ ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      ∀ t ∈ Set.Icc t₀ t₁, β * (x t - x t₀) = α * (y t - y t₀)) →
    ∀ t₀ t₁, t₀ < t₁ → ¬ ∃ w : Pt, w ≠ 0 ∧ ∀ t ∈ Set.Icc t₀ t₁, ∃ c : ℝ,
      (A + x t • e₁ + y t • e₂) - (A + x t₀ • e₁ + y t₀ • e₂) = c • w

theorem c25_true : c25 := by
  intro A e₁ e₂ x y hind hno t₀ t₁ hlt ⟨w, hw, hc⟩
  apply hno t₀ t₁ hlt
  have hdisp : ∀ t, (A + x t • e₁ + y t • e₂) - (A + x t₀ • e₁ + y t₀ • e₂) =
      (x t - x t₀) • e₁ + (y t - y t₀) • e₂ := fun t => by module
  by_cases hall : ∀ t ∈ Set.Icc t₀ t₁, ∀ c : ℝ,
      (A + x t • e₁ + y t • e₂) - (A + x t₀ • e₁ + y t₀ • e₂) = c • w → c = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, fun t ht => ?_⟩
    obtain ⟨c, hct⟩ := hc t ht
    have h0 := hall t ht c hct
    rw [h0, zero_smul, hdisp] at hct
    have := hind _ _ hct
    simp [this.2]
  · push_neg at hall
    obtain ⟨ts, hts, cs, hcs, hcs0⟩ := hall
    rw [hdisp] at hcs
    refine ⟨x ts - x t₀, y ts - y t₀, ?_, fun t ht => ?_⟩
    · by_contra hz
      push_neg at hz
      rw [hz.1, hz.2, zero_smul, zero_smul, add_zero] at hcs
      exact (smul_eq_zero.mp hcs.symm).elim hcs0 hw
    · obtain ⟨c, hct⟩ := hc t ht
      rw [hdisp] at hct
      have key : (cs * (x t - x t₀) - c * (x ts - x t₀)) • e₁ +
          (cs * (y t - y t₀) - c * (y ts - y t₀)) • e₂ = 0 := by
        have : cs • ((x t - x t₀) • e₁ + (y t - y t₀) • e₂) =
            c • ((x ts - x t₀) • e₁ + (y ts - y t₀) • e₂) := by
          rw [hct, hcs, smul_smul, smul_smul, mul_comm]
        rw [sub_smul, sub_smul, ← smul_smul, ← smul_smul, ← smul_smul, ← smul_smul]
        rw [smul_add, smul_add] at this
        rw [show cs • (x t - x t₀) • e₁ - c • (x ts - x t₀) • e₁ + (cs • (y t - y t₀) • e₂ -
          c • (y ts - y t₀) • e₂) = (cs • (x t - x t₀) • e₁ + cs • (y t - y t₀) • e₂) -
          (c • (x ts - x t₀) • e₁ + c • (y ts - y t₀) • e₂) by abel, this, sub_self]
      obtain ⟨k1, k2⟩ := hind _ _ key
      apply mul_left_cancel₀ hcs0
      linear_combination (y ts - y t₀) * k1 - (x ts - x t₀) * k2

end OldestOpen.Listed.r3u06
