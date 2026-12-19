import Mathlib
import OldestOpen.Euclid.BookI

/-!
Archimedes, *On Touching Circles* (Thābit ibn Qurra's Arabic), the *Stomachion* (Arabic), Pappus on Nicomedes,
and Apollonius, *Cutting off of a Ratio* I (Halley's Latin) (claims c26-c50 of unit r4u01, half b).

Conventions:
* Plane geometry is in `Pt` with the notions of `OldestOpen.Euclid.Basic`; coordinates are used only in proofs.
* `Hb.Ray V d` is the open ray from `V` in the direction `d` (its points other than `V`); a segment "cut off" from
  the ray has its end on the ray and positive length (R1).
* *Cutting off of a Ratio*: a straight line "drawn through `Θ` cutting off from the rays `EP`, `ZQ` segments `EK`,
  `ZΛ`" is a pair of points `K` on the first ray and `Λ` on the second with `Θ` on the line `KΛ`
  (`Hb.Cut`); the line is determined by `K` and `Λ`, so "only one line" says that the pair is unique. The ratio
  cut off is `EK : ZΛ`. For two parallel lines `AB`, `ΓΔ` with given points `E`, `Z`, the transversal `EZH`
  (`H` beyond `Z`), `B` and `Δ` on the same side of `EZ`: the lines are given by `E`, `B` and by `Z`, `Δ` with
  `Δ - Z` a positive multiple of `B - E` (`Hb.Par`); the ray `EA` is the ray from `E` away from `B`, the ray `ZΓ`
  the ray from `Z` away from `Δ`. "Within the angle `PVQ`" is a positive combination of the arms (`Hb.InAng`).
  A given ratio in a construction is the ratio `N₁N₂ : O₁O₂` of two given straight lines (Apollonius takes it as
  `N : ΞO`), and the constructed points are `Constructible` from the given points (R6).
* Locus 3 (the lines meet at `E`, both given points at `E`): the point `Z` lies within the angle `BEΔ` (Halley's
  printed "angle ΑΕΒ" is garbled; the cases and their limits fix the angle `BEΔ`: the third case, cutting from
  `EB`, `EΔ`, is the unlimited one), and the ratio cut off is, as in Apollonius' proofs, the segment on `ΓΔ` to the
  segment on `AB` (`ΘE : EH`, `HE : EΘ`). `K` with `ZK ∥ ΓΔ` is on `AB`.
* "Lines nearer `Z`" (Loci 1, 2) are those whose point on `ΓΔ` is nearer `Z`; "lines nearer `E`" (Locus 3) are
  those whose point on `AB` is nearer `E`, except in the third case, where the text says "nearer `E` along `ΓΔ`".
* The summaries ("the problem is composed in the first and second ways, not in the third") are read as which cases
  have a line cutting off the given ratio (`Hb.Sol`).
-/

set_option linter.style.longLine false

namespace OldestOpen.Listed.r4u01

open OldestOpen.Euclid OldestOpen.Euclid.BookI.Prop43to46Aux EuclideanGeometry
open scoped Affine

namespace Hb

/-- The open ray from `V` in the direction `d`. -/
def Ray (V d : Pt) : Set Pt := {X | ∃ x : ℝ, 0 < x ∧ X = V + x • d}

/-- A line through `Θ` cutting off from the rays `(E, d₁)`, `(Z, d₂)` the segments `EK`, `ZΛ`. -/
def Cut (E d₁ Z d₂ Θ K Λ : Pt) : Prop := K ∈ Ray E d₁ ∧ Λ ∈ Ray Z d₂ ∧ Θ ∈ line[ℝ, K, Λ]

/-- `X` lies within the angle at `V` with arms along `d₁`, `d₂`. -/
def InAng (V d₁ d₂ X : Pt) : Prop := ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ X = V + s • d₁ + t • d₂

/-- Two parallel lines `EB`, `ZΔ` (`Z` off `EB`), with `B`, `Δ` on the same side of `EZ`. -/
def Par (E B Z Δ : Pt) : Prop := AffineIndependent ℝ ![E, B, Z] ∧ ∃ μ : ℝ, 0 < μ ∧ Δ - Z = μ • (B - E)

/-- Some line through `Θ` cuts off from the two rays segments in the ratio `r` (`EK : ZΛ`). -/
def Sol (E d₁ Z d₂ Θ : Pt) (r : ℝ) : Prop := ∃ K Λ : Pt, Cut E d₁ Z d₂ Θ K Λ ∧ dist E K / dist Z Λ = r

/-- The problem is solved by a constructible line, and by that line only. -/
def Solves (S : Set Pt) (E d₁ Z d₂ Θ : Pt) (r : ℝ) : Prop :=
  ∃ K Λ : Pt, Constructible S K ∧ Constructible S Λ ∧ Cut E d₁ Z d₂ Θ K Λ ∧ dist E K / dist Z Λ = r ∧
    ∀ K' Λ' : Pt, Cut E d₁ Z d₂ Θ K' Λ' → dist E K' / dist Z Λ' = r → K' = K ∧ Λ' = Λ

/-- Lines nearer `Z` cut off smaller ratios. -/
def NearSmaller (E d₁ Z d₂ Θ : Pt) : Prop :=
  ∀ K Λ K' Λ' : Pt, Cut E d₁ Z d₂ Θ K Λ → Cut E d₁ Z d₂ Θ K' Λ' → dist Z Λ < dist Z Λ' →
    dist E K / dist Z Λ < dist E K' / dist Z Λ'

/-- Lines nearer `Z` cut off greater ratios. -/
def NearGreater (E d₁ Z d₂ Θ : Pt) : Prop :=
  ∀ K Λ K' Λ' : Pt, Cut E d₁ Z d₂ Θ K Λ → Cut E d₁ Z d₂ Θ K' Λ' → dist Z Λ < dist Z Λ' →
    dist E K' / dist Z Λ' < dist E K / dist Z Λ

/-! ### Algebra -/

lemma indep {u v : Pt} (h : det2 u v ≠ 0) {α β : ℝ} (h0 : α * u 0 + β * v 0 = 0)
    (h1 : α * u 1 + β * v 1 = 0) : α = 0 ∧ β = 0 := by
  unfold det2 at h
  constructor
  · have : α * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
    exact (mul_eq_zero.1 this).resolve_right h
  · have : β * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
    exact (mul_eq_zero.1 this).resolve_right h

lemma dist_add_smul (E e : Pt) (X : ℝ) : dist E (E + X • e) = |X| * ‖e‖ := by
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]

lemma det_ne_of_ai {E B Z : Pt} (h : AffineIndependent ℝ ![E, B, Z]) : det2 (B - E) (Z - E) ≠ 0 :=
  affInd_iff.1 h

lemma ne_zero_of_det {u v : Pt} (h : det2 u v ≠ 0) : u ≠ 0 := by
  rintro rfl; apply h; simp [det2]

lemma ne_zero_of_det' {u v : Pt} (h : det2 u v ≠ 0) : v ≠ 0 := by
  rintro rfl; apply h; simp [det2]

lemma sq_one {σ : ℝ} (h : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases h with rfl | rfl <;> norm_num

/-- Membership of a point of the form `E + X • e` in a ray along `σ • e`. -/
lemma mem_ray_iff {E e : Pt} (he : e ≠ 0) {σ X : ℝ} (hσ : σ * σ = 1) :
    E + X • e ∈ Ray E (σ • e) ↔ 0 < σ * X := by
  constructor
  · rintro ⟨x, hx, h⟩
    have h' : X • e = (x * σ) • e := by
      rw [mul_smul]; exact add_left_cancel h
    have hX : X = x * σ := smul_left_injective ℝ he h'
    rw [hX]; nlinarith
  · intro h
    refine ⟨σ * X, h, ?_⟩
    rw [smul_smul]; congr 2; linear_combination (-X) * hσ

lemma ray_form {E e : Pt} {σ : ℝ} {K : Pt} (hK : K ∈ Ray E (σ • e)) (hσ : σ * σ = 1) :
    ∃ X : ℝ, K = E + X • e ∧ 0 < σ * X := by
  obtain ⟨x, hx, rfl⟩ := hK
  refine ⟨σ * x, by rw [smul_smul, mul_comm], ?_⟩
  rw [← mul_assoc, hσ, one_mul]; exact hx

lemma abs_of_sign {σ X : ℝ} (hσ : σ * σ = 1) (h : 0 < σ * X) : |X| = σ * X := by
  have : |σ| = 1 := by
    have := abs_mul_abs_self σ; rw [hσ] at this
    nlinarith [abs_nonneg σ]
  rw [← abs_of_pos h, abs_mul, this, one_mul]

/-- A pair of positive magnitudes `A`, `B` on the line `a = α A + β B` with ratio `ρ`. -/
lemma uniq_real {α β a A B ρ : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (h : a = α * A + β * B)
    (hr : A / B = ρ) : 0 < α * ρ + β ∧ B = a / (α * ρ + β) ∧ A = ρ * B := by
  have hAB : A = ρ * B := by rw [← hr]; field_simp
  have key : a = B * (α * ρ + β) := by rw [h, hAB]; ring
  have hpos : 0 < α * ρ + β := by
    by_contra hc; push Not at hc
    have : B * (α * ρ + β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB.le hc
    linarith
  exact ⟨hpos, by rw [key]; field_simp, hAB⟩

lemma mono_real {α β a A B A' B' : ℝ} (hB : 0 < B) (hB' : 0 < B') (ha : 0 < a)
    (h : a = α * A + β * B) (h' : a = α * A' + β * B') (hlt : B < B') :
    (α < 0 → A / B < A' / B') ∧ (0 < α → A' / B' < A / B) := by
  have key : α * (A * B' - A' * B) = a * (B' - B) := by linear_combination B * h' - B' * h
  have hp : 0 < a * (B' - B) := mul_pos ha (by linarith)
  rw [div_lt_div_iff₀ hB hB', div_lt_div_iff₀ hB' hB]
  constructor
  · intro hα
    by_contra hc; push Not at hc
    have : α * (A * B' - A' * B) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα.le (by linarith)
    linarith
  · intro hα
    by_contra hc; push Not at hc
    have : α * (A * B' - A' * B) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith)
    linarith

/-! ### Two parallel lines -/

lemma par_line {E B Z Θ : Pt} (hd : det2 (B - E) (Z - E) ≠ 0) {a τ X Y : ℝ}
    (hΘ : Θ = E + a • (B - E) + τ • (Z - E)) :
    Θ ∈ line[ℝ, E + X • (B - E), Z + Y • (B - E)] ↔ a = (1 - τ) * X + τ * Y := by
  rw [mem_line_iff]
  constructor
  · rintro ⟨r, hr⟩
    have h0 := congrArg (fun v : Pt => v 0) hr
    have h1 := congrArg (fun v : Pt => v 1) hr
    simp only [hΘ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
    obtain ⟨hα, hβ⟩ := indep hd (α := a - X - r * (Y - X)) (β := τ - r)
      (by simp only [PiLp.sub_apply]; linear_combination h0)
      (by simp only [PiLp.sub_apply]; linear_combination h1)
    have hr' : r = τ := by linarith
    subst hr'
    linarith
  · intro h
    refine ⟨τ, ext2 ?_ ?_⟩
    · simp only [hΘ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination (B 0 - E 0) * h
    · simp only [hΘ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination (B 1 - E 1) * h

/-- The data of a parallel configuration in coordinates along `e₁ = B - E`, `e₂ = Z - E`. -/
lemma par_cut {E B Z Δ Θ K Λ : Pt} {μ σ₁ σ₂ a τ : ℝ} (hd : det2 (B - E) (Z - E) ≠ 0)
    (hμ : Δ - Z = μ • (B - E)) (hμ0 : 0 < μ) (hs₁ : σ₁ * σ₁ = 1) (hs₂ : σ₂ * σ₂ = 1)
    (hΘ : Θ = E + a • (B - E) + τ • (Z - E)) (hc : Cut E (σ₁ • (B - E)) Z (σ₂ • (Δ - Z)) Θ K Λ) :
    ∃ X Y : ℝ, K = E + X • (B - E) ∧ Λ = Z + Y • (B - E) ∧ 0 < σ₁ * X ∧ 0 < σ₂ * Y ∧
      a = (1 - τ) * X + τ * Y ∧ dist E K / dist Z Λ = (σ₁ * X) / (σ₂ * Y) := by
  obtain ⟨hK, hΛ, hl⟩ := hc
  obtain ⟨X, rfl, hX⟩ := ray_form hK hs₁
  rw [hμ, smul_smul] at hΛ
  obtain ⟨x, hx, rfl⟩ := hΛ
  have he : B - E ≠ 0 := ne_zero_of_det hd
  have hΛe : Z + x • ((σ₂ * μ) • (B - E)) = Z + (σ₂ * (x * μ)) • (B - E) := by
    rw [smul_smul]; congr 2; ring
  rw [hΛe] at hl ⊢
  have hY : 0 < σ₂ * (σ₂ * (x * μ)) := by rw [← mul_assoc, hs₂, one_mul]; positivity
  refine ⟨X, σ₂ * (x * μ), rfl, rfl, hX, hY, (par_line hd hΘ).1 hl, ?_⟩
  rw [dist_add_smul, dist_add_smul, abs_of_sign hs₁ hX, abs_of_sign hs₂ hY]
  have : 0 < ‖B - E‖ := norm_pos_iff.2 he
  field_simp

lemma par_mk {E B Z Δ Θ : Pt} {μ σ₁ σ₂ a τ X Y : ℝ} (hd : det2 (B - E) (Z - E) ≠ 0)
    (hμ : Δ - Z = μ • (B - E)) (hμ0 : 0 < μ) (hs₁ : σ₁ * σ₁ = 1) (hs₂ : σ₂ * σ₂ = 1)
    (hΘ : Θ = E + a • (B - E) + τ • (Z - E)) (hX : 0 < σ₁ * X) (hY : 0 < σ₂ * Y)
    (h : a = (1 - τ) * X + τ * Y) :
    Cut E (σ₁ • (B - E)) Z (σ₂ • (Δ - Z)) Θ (E + X • (B - E)) (Z + Y • (B - E)) ∧
      dist E (E + X • (B - E)) / dist Z (Z + Y • (B - E)) = (σ₁ * X) / (σ₂ * Y) := by
  have he : B - E ≠ 0 := ne_zero_of_det hd
  refine ⟨⟨(mem_ray_iff he hs₁).2 hX, ?_, (par_line hd hΘ).2 h⟩, ?_⟩
  · refine ⟨σ₂ * Y / μ, by positivity, ?_⟩
    rw [hμ, smul_smul, smul_smul]; congr 2; field_simp; linear_combination (-Y) * hs₂
  · rw [dist_add_smul, dist_add_smul, abs_of_sign hs₁ hX, abs_of_sign hs₂ hY]
    have : 0 < ‖B - E‖ := norm_pos_iff.2 he
    field_simp

/-- `EΘ : ΘM`, `M` the meeting point of `EΘ` with `ΓΔ`. -/
lemma par_M {E B Z Δ Θ M : Pt} {μ a τ : ℝ} (hd : det2 (B - E) (Z - E) ≠ 0)
    (hμ : Δ - Z = μ • (B - E)) (hΘ : Θ = E + a • (B - E) + τ • (Z - E)) (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1)
    (hM1 : M ∈ line[ℝ, E, Θ]) (hM2 : M ∈ line[ℝ, Z, Δ]) :
    dist E Θ / dist Θ M = |τ| / |τ - 1| := by
  obtain ⟨l, rfl⟩ := mem_line_iff.1 hM1
  obtain ⟨ν, hν⟩ := mem_line_iff.1 hM2
  rw [hμ, hΘ] at hν
  have h0 := congrArg (fun v : Pt => v 0) hν
  have h1 := congrArg (fun v : Pt => v 1) hν
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
  obtain ⟨-, hβ⟩ := indep hd (α := l * a - ν * μ) (β := l * τ - 1)
    (by simp only [PiLp.sub_apply]; linear_combination h0)
    (by simp only [PiLp.sub_apply]; linear_combination h1)
  have hl : l = 1 / τ := by field_simp; linarith
  have hne : Θ - E ≠ 0 := by
    intro h0'
    rw [hΘ] at h0'
    have e0 := congrArg (fun v : Pt => v 0) h0'
    have e1 := congrArg (fun v : Pt => v 1) h0'
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply] at e0 e1
    obtain ⟨-, hb⟩ := indep hd (α := a) (β := τ)
      (by simp only [PiLp.sub_apply]; linear_combination e0)
      (by simp only [PiLp.sub_apply]; linear_combination e1)
    exact hτ0 hb
  have hn : 0 < ‖Θ - E‖ := norm_pos_iff.2 hne
  have e1 : dist E Θ = ‖Θ - E‖ := by rw [dist_comm, dist_eq_norm]
  have e2 : dist Θ (E + l • (Θ - E)) = |l - 1| * ‖Θ - E‖ := by
    rw [dist_comm, dist_eq_norm,
      show E + l • (Θ - E) - Θ = (l - 1) • (Θ - E) by module, norm_smul, Real.norm_eq_abs]
  rw [e1, e2, hl]
  have h1τ : 1 / τ - 1 = -((τ - 1) / τ) := by field_simp; ring
  rw [h1τ, abs_neg, abs_div]
  have : 0 < |τ - 1| := abs_pos.2 (sub_ne_zero.2 hτ1)
  have : 0 < |τ| := abs_pos.2 hτ0
  field_simp

/-- The constructed line for two parallel lines: its points on `AB` and `ΓΔ` are constructible. -/
lemma par_construct {S : Set Pt} {E B Z Θ : Pt} (hE : Constructible S E) (hB : Constructible S B)
    (hZ : Constructible S Z) (hΘc : Constructible S Θ) (hd : det2 (B - E) (Z - E) ≠ 0) {a τ κ X Y : ℝ}
    (hΘ : Θ = E + a • (B - E) + τ • (Z - E)) (ha : a ≠ 0)
    (hK : Constructible S (E + κ • (B - E))) (hY : Y * (κ * (1 - τ) + τ) = a) (hX : X = κ * Y) :
    Constructible S (E + X • (B - E)) ∧ Constructible S (Z + Y • (B - E)) := by
  have hD : κ * (1 - τ) + τ ≠ 0 := by rintro h; rw [h, mul_zero] at hY; exact ha hY.symm
  have hL : Constructible S (Z + (B - E)) := C_trans hE hB hZ
  subst hX hY
  by_cases hκ : κ = 1
  · subst hκ
    have hΘ' : Constructible S (Θ + (E - Z)) := C_trans hZ hE hΘc
    have hKc : Constructible S (E + (1 * Y) • (B - E)) := by
      refine C_inter hE hB hΘc hΘ' ?_ ?_ ?_
      · have : det2 (B - E) (Θ + (E - Z) - Θ) = - det2 (B - E) (Z - E) := by simp [det2]; ring
        rw [this]; exact neg_ne_zero.2 hd
      · simp [det2]; ring
      · rw [hΘ]; simp [det2]; ring
    refine ⟨hKc, ?_⟩
    convert C_trans hE hZ hKc using 1
    apply ext2 <;> simp <;> ring
  · have hκ1 : κ - 1 ≠ 0 := sub_ne_zero.2 hκ
    have hF : Constructible S (E + (κ / (κ - 1)) • (Z - E)) := by
      refine C_inter hK hL hE hZ ?_ ?_ ?_
      · have : det2 (Z + (B - E) - (E + κ • (B - E))) (Z - E) = (1 - κ) * det2 (B - E) (Z - E) := by
          simp [det2]; ring
        rw [this]; exact mul_ne_zero (by intro h; apply hκ; linarith) hd
      · simp [det2]; field_simp; ring
      · simp [det2]; ring
    have hnd : det2 (B - E) (E + (κ / (κ - 1)) • (Z - E) - Θ) =
        (κ * (1 - τ) + τ) / (κ - 1) * det2 (B - E) (Z - E) := by
      rw [hΘ]; simp [det2]; field_simp; ring
    have hnd' : det2 (B - E) (E + (κ / (κ - 1)) • (Z - E) - Θ) ≠ 0 := by
      rw [hnd]; exact mul_ne_zero (div_ne_zero hD hκ1) hd
    constructor
    · refine C_inter hE hB hΘc hF hnd' ?_ ?_
      · simp [det2]; ring
      · rw [hΘ]; simp [det2]; field_simp; ring
    · refine C_inter hZ hL hΘc hF ?_ ?_ ?_
      · simpa using hnd'
      · simp [det2]; ring
      · rw [hΘ]; simp [det2]; field_simp; ring

/-- The point dividing `PQ` from `P` in the ratio `N₁N₂ : O₁O₂` is constructible. -/
lemma ratio_pt {S : Set Pt} {P Q N₁ N₂ O₁ O₂ : Pt} (hP : Constructible S P) (hQ : Constructible S Q)
    (h1 : Constructible S N₁) (h2 : Constructible S N₂) (h3 : Constructible S O₁)
    (h4 : Constructible S O₂) (hPQ : P ≠ Q) (hO : O₁ ≠ O₂) :
    Constructible S (P + (dist N₁ N₂ / dist O₁ O₂) • (Q - P)) := by
  have hR : Constructible S (apex P Q (Real.sqrt 3 / 2)) := C_apex hP hQ hPQ sqrt3_sq
  set R := apex P Q (Real.sqrt 3 / 2) with hRdef
  have hdet : det2 (Q - P) (R - P) ≠ 0 := by
    have : det2 (Q - P) (R - P) = Real.sqrt 3 / 2 * ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) := by
      simp [hRdef, apex, det2]; ring
    rw [this]; have := nsq_pos hPQ; positivity
  have hPR : P ≠ R := by intro h; apply hdet; rw [← h]; simp [det2]
  have hdPR : 0 < dist R P := dist_pos.2 (Ne.symm hPR)
  have hdO : 0 < dist O₁ O₂ := dist_pos.2 hO
  obtain ⟨L, hL, hPL⟩ := BookI.Prop20to23Aux.constructible_transfer hP h3 h4
  obtain ⟨L', hL', hPL'⟩ := BookI.Prop20to23Aux.constructible_transfer hP h1 h2
  have hU : Constructible S (P + (dist O₁ O₂ / dist R P) • (R - P)) := by
    refine .lineCircle hP hR hP hL hPR ?_ ?_
    · rw [mem_line_iff]; exact ⟨_, rfl⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), dist_comm L P, hPL]
      field_simp
  have hV : Constructible S (P + (dist N₁ N₂ / dist R P) • (R - P)) := by
    refine .lineCircle hP hR hP hL' hPR ?_ ?_
    · rw [mem_line_iff]; exact ⟨_, rfl⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), dist_comm L' P, hPL']
      field_simp
  have hW := C_trans hU hQ hV
  have hc : dist N₁ N₂ / dist R P = dist N₁ N₂ / dist O₁ O₂ * (dist O₁ O₂ / dist R P) := by
    field_simp
  refine C_inter hP hQ hV hW ?_ ?_ ?_
  · have : det2 (Q - P) (P + (dist N₁ N₂ / dist R P) • (R - P) + (Q - (P + (dist O₁ O₂ / dist R P) • (R - P)))
        - (P + (dist N₁ N₂ / dist R P) • (R - P))) = - (dist O₁ O₂ / dist R P) * det2 (Q - P) (R - P) := by
      simp [det2]; ring
    rw [this]
    exact mul_ne_zero (neg_ne_zero.2 (by positivity)) hdet
  · simp [det2]; ring
  · rw [hc]; simp [det2]; ring

/-- The given ratio as a point on `EB`, with either sign. -/
lemma ratio_pts {S : Set Pt} {E B N₁ N₂ O₁ O₂ : Pt} (hE : Constructible S E) (hB : Constructible S B)
    (h1 : Constructible S N₁) (h2 : Constructible S N₂) (h3 : Constructible S O₁)
    (h4 : Constructible S O₂) (hEB : E ≠ B) (hO : O₁ ≠ O₂) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Constructible S (E + (σ * (dist N₁ N₂ / dist O₁ O₂)) • (B - E)) := by
  have hK1 := ratio_pt hE hB h1 h2 h3 h4 hEB hO
  rcases hσ with rfl | rfl
  · simpa using hK1
  · convert C_reflect hK1 hE using 1
    apply ext2 <;> simp <;> ring

lemma ss {σ : ℝ} (h : σ * σ = 1) (x : ℝ) : σ * (σ * x) = x := by rw [← mul_assoc, h, one_mul]

/-- The magnitudes of a cutting pair satisfy the line's equation. -/
lemma rel_abs {σ₁ σ₂ a τ X Y : ℝ} (q₁ : σ₁ * σ₁ = 1) (q₂ : σ₂ * σ₂ = 1) (hl : a = (1 - τ) * X + τ * Y) :
    a = (1 - τ) * σ₁ * (σ₁ * X) + τ * σ₂ * (σ₂ * Y) := by
  linear_combination hl - (1 - τ) * X * q₁ - τ * Y * q₂

/-- The pair of points for the ratio `r` (when `D ≠ 0`). -/
lemma rel_sol {σ₁ σ₂ a τ r D : ℝ} (hD : D = (1 - τ) * σ₁ * r + τ * σ₂) (hD0 : D ≠ 0) :
    a = (1 - τ) * (σ₁ * (r * (a / D))) + τ * (σ₂ * (a / D)) := by
  rw [show (1 - τ) * (σ₁ * (r * (a / D))) + τ * (σ₂ * (a / D)) = a / D * ((1 - τ) * σ₁ * r + τ * σ₂) by ring,
    ← hD, div_mul_cancel₀ _ hD0]

/-- Two parallel lines: a line through `Θ` cutting the rays `(E, σ₁ (B - E))`, `(Z, σ₂ (Δ - Z))` in the ratio `r`
exists exactly when `0 < (1 - τ) σ₁ r + τ σ₂`. -/
lemma par_sol_iff {E B Z Δ Θ d₁ d₂ : Pt} {μ σ₁ σ₂ a τ r : ℝ} (hd : det2 (B - E) (Z - E) ≠ 0)
    (hμ : Δ - Z = μ • (B - E)) (hμ0 : 0 < μ) (hs₁ : σ₁ = 1 ∨ σ₁ = -1) (hs₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₁ : d₁ = σ₁ • (B - E)) (h₂ : d₂ = σ₂ • (Δ - Z))
    (hΘ : Θ = E + a • (B - E) + τ • (Z - E)) (ha : 0 < a) (hr : 0 < r) :
    Sol E d₁ Z d₂ Θ r ↔ 0 < (1 - τ) * σ₁ * r + τ * σ₂ := by
  subst h₁ h₂
  have q₁ := sq_one hs₁
  have q₂ := sq_one hs₂
  constructor
  · rintro ⟨K, Λ, hc, hrat⟩
    obtain ⟨X, Y, rfl, rfl, hX, hY, hl, hR⟩ := par_cut hd hμ hμ0 q₁ q₂ hΘ hc
    rw [hR] at hrat
    exact (uniq_real hX hY ha (rel_abs q₁ q₂ hl) hrat).1
  · intro hpos
    obtain ⟨D, hD⟩ : ∃ D, D = (1 - τ) * σ₁ * r + τ * σ₂ := ⟨_, rfl⟩
    rw [← hD] at hpos
    refine ⟨E + (σ₁ * (r * (a / D))) • (B - E), Z + (σ₂ * (a / D)) • (B - E), ?_⟩
    have hX : 0 < σ₁ * (σ₁ * (r * (a / D))) := by rw [ss q₁]; exact mul_pos hr (div_pos ha hpos)
    have hY : 0 < σ₂ * (σ₂ * (a / D)) := by rw [ss q₂]; exact div_pos ha hpos
    obtain ⟨hc, hR⟩ := par_mk hd hμ hμ0 q₁ q₂ hΘ hX hY (rel_sol hD hpos.ne')
    refine ⟨hc, ?_⟩
    rw [hR, ss q₁, ss q₂]
    field_simp

/-- Two parallel lines: when the limit allows, the line is constructible and unique. -/
lemma par_solves {S : Set Pt} {E B Z Δ Θ N₁ N₂ O₁ O₂ d₁ d₂ : Pt} {μ σ₁ σ₂ a τ : ℝ}
    (hd : det2 (B - E) (Z - E) ≠ 0)
    (hμ : Δ - Z = μ • (B - E)) (hμ0 : 0 < μ) (hs₁ : σ₁ = 1 ∨ σ₁ = -1) (hs₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₁ : d₁ = σ₁ • (B - E)) (h₂ : d₂ = σ₂ • (Δ - Z))
    (hΘ : Θ = E + a • (B - E) + τ • (Z - E)) (ha : 0 < a)
    (hE : Constructible S E) (hB : Constructible S B) (hZ : Constructible S Z) (hΘc : Constructible S Θ)
    (c1 : Constructible S N₁) (c2 : Constructible S N₂) (c3 : Constructible S O₁)
    (c4 : Constructible S O₂) (hN : N₁ ≠ N₂) (hO : O₁ ≠ O₂)
    (hpos : 0 < (1 - τ) * σ₁ * (dist N₁ N₂ / dist O₁ O₂) + τ * σ₂) :
    Solves S E d₁ Z d₂ Θ (dist N₁ N₂ / dist O₁ O₂) := by
  subst h₁ h₂
  have q₁ := sq_one hs₁
  have q₂ := sq_one hs₂
  have hEB : E ≠ B := by intro h; apply hd; rw [h]; simp [det2]
  have hK := ratio_pts hE hB c1 c2 c3 c4 hEB hO (σ := σ₁ * σ₂) (by
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num)
  have hr : 0 < dist N₁ N₂ / dist O₁ O₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hO)
  obtain ⟨r, hrdef⟩ : ∃ r, r = dist N₁ N₂ / dist O₁ O₂ := ⟨_, rfl⟩
  rw [← hrdef] at hpos hr hK ⊢
  obtain ⟨D, hD⟩ : ∃ D, D = (1 - τ) * σ₁ * r + τ * σ₂ := ⟨_, rfl⟩
  rw [← hD] at hpos
  have hX : 0 < σ₁ * (σ₁ * (r * (a / D))) := by rw [ss q₁]; exact mul_pos hr (div_pos ha hpos)
  have hY : 0 < σ₂ * (σ₂ * (a / D)) := by rw [ss q₂]; exact div_pos ha hpos
  obtain ⟨hc, hR⟩ := par_mk hd hμ hμ0 q₁ q₂ hΘ hX hY (rel_sol hD hpos.ne')
  have haD : a / D * D = a := div_mul_cancel₀ _ hpos.ne'
  obtain ⟨cK, cΛ⟩ := par_construct hE hB hZ hΘc hd hΘ ha.ne' hK
    (Y := σ₂ * (a / D)) (X := σ₁ * (r * (a / D)))
    (by linear_combination (a / D * σ₁ * r * (1 - τ)) * q₂ + haD - (a / D) * hD)
    (by linear_combination (-(σ₁ * r * (a / D))) * q₂)
  refine ⟨_, _, cK, cΛ, hc, ?_, ?_⟩
  · rw [hR, ss q₁, ss q₂]; field_simp
  · intro K' Λ' hc' hr'
    obtain ⟨X', Y', rfl, rfl, hX', hY', hl', hR'⟩ := par_cut hd hμ hμ0 q₁ q₂ hΘ hc'
    rw [hR'] at hr'
    obtain ⟨-, hB', hA'⟩ := uniq_real hX' hY' ha (rel_abs q₁ q₂ hl') hr'
    rw [← hD] at hB'
    have eY : Y' = σ₂ * (a / D) := by rw [← hB', ss q₂]
    have eX : X' = σ₁ * (r * (a / D)) := by rw [← hB', ← hA', ss q₁]
    rw [eX, eY]; exact ⟨rfl, rfl⟩

/-- Two parallel lines: how the ratio changes as the line turns about `Θ`. -/
lemma par_mono {E B Z Δ Θ d₁ d₂ : Pt} {μ σ₁ σ₂ a τ : ℝ} (hd : det2 (B - E) (Z - E) ≠ 0)
    (hμ : Δ - Z = μ • (B - E)) (hμ0 : 0 < μ) (hs₁ : σ₁ = 1 ∨ σ₁ = -1) (hs₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₁ : d₁ = σ₁ • (B - E)) (h₂ : d₂ = σ₂ • (Δ - Z))
    (hΘ : Θ = E + a • (B - E) + τ • (Z - E)) (ha : 0 < a) :
    ((1 - τ) * σ₁ < 0 → NearSmaller E d₁ Z d₂ Θ) ∧ (0 < (1 - τ) * σ₁ → NearGreater E d₁ Z d₂ Θ) := by
  subst h₁ h₂
  have q₁ := sq_one hs₁
  have q₂ := sq_one hs₂
  have he : 0 < ‖B - E‖ := norm_pos_iff.2 (ne_zero_of_det hd)
  have key : ∀ K Λ K' Λ', Cut E (σ₁ • (B - E)) Z (σ₂ • (Δ - Z)) Θ K Λ →
      Cut E (σ₁ • (B - E)) Z (σ₂ • (Δ - Z)) Θ K' Λ' → dist Z Λ < dist Z Λ' →
      (((1 - τ) * σ₁ < 0 → dist E K / dist Z Λ < dist E K' / dist Z Λ') ∧
        (0 < (1 - τ) * σ₁ → dist E K' / dist Z Λ' < dist E K / dist Z Λ)) := by
    intro K Λ K' Λ' hc hc' hlt
    obtain ⟨X, Y, rfl, rfl, hX, hY, hl, hR⟩ := par_cut hd hμ hμ0 q₁ q₂ hΘ hc
    obtain ⟨X', Y', rfl, rfl, hX', hY', hl', hR'⟩ := par_cut hd hμ hμ0 q₁ q₂ hΘ hc'
    rw [hR, hR']
    rw [dist_add_smul, dist_add_smul, abs_of_sign q₂ hY, abs_of_sign q₂ hY'] at hlt
    have hlt' : σ₂ * Y < σ₂ * Y' := lt_of_mul_lt_mul_right hlt he.le
    exact mono_real hY hY' ha (rel_abs q₁ q₂ hl) (rel_abs q₁ q₂ hl') hlt'
  exact ⟨fun h K Λ K' Λ' hc hc' hlt => (key K Λ K' Λ' hc hc' hlt).1 h,
    fun h K Λ K' Λ' hc hc' hlt => (key K Λ K' Λ' hc hc' hlt).2 h⟩

/-- Locus 1 in coordinates. -/
lemma locus1 {E B Z Δ Θ : Pt} (hP : Par E B Z Δ) (hA : InAng Z (Δ - Z) (Z - E) Θ) :
    ∃ μ a τ : ℝ, det2 (B - E) (Z - E) ≠ 0 ∧ Δ - Z = μ • (B - E) ∧ 0 < μ ∧ 0 < a ∧ 1 < τ ∧
      Θ = E + a • (B - E) + τ • (Z - E) := by
  obtain ⟨hai, μ, hμ0, hμ⟩ := hP
  obtain ⟨s, t, hs, ht, rfl⟩ := hA
  refine ⟨μ, s * μ, 1 + t, det_ne_of_ai hai, hμ, hμ0, by positivity, by linarith, ?_⟩
  rw [hμ]; module

/-- Locus 2 in coordinates. -/
lemma locus2 {E B Z Δ Θ : Pt} (hP : Par E B Z Δ) (hA : InAng E (B - E) (Z - E) Θ)
    (hA' : InAng Z (Δ - Z) (E - Z) Θ) :
    ∃ μ a τ : ℝ, det2 (B - E) (Z - E) ≠ 0 ∧ Δ - Z = μ • (B - E) ∧ 0 < μ ∧ 0 < a ∧ 0 < τ ∧ τ < 1 ∧
      Θ = E + a • (B - E) + τ • (Z - E) := by
  obtain ⟨hai, μ, hμ0, hμ⟩ := hP
  have hd := det_ne_of_ai hai
  obtain ⟨s, t, hs, ht, rfl⟩ := hA
  obtain ⟨s', t', hs', ht', h⟩ := hA'
  rw [hμ] at h
  have h0 := congrArg (fun v : Pt => v 0) h
  have h1 := congrArg (fun v : Pt => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
  obtain ⟨-, hβ⟩ := indep hd (α := s - s' * μ) (β := t - 1 + t')
    (by simp only [PiLp.sub_apply]; linear_combination h0)
    (by simp only [PiLp.sub_apply]; linear_combination h1)
  exact ⟨μ, s, t, hd, hμ, hμ0, hs, ht, by linarith, rfl⟩

lemma rho_eq {E Θ M : Pt} {τ : ℝ} (h : dist E Θ / dist Θ M = |τ| / |τ - 1|) (h1 : 1 < τ) :
    dist E Θ / dist Θ M = τ / (τ - 1) := by
  rw [h, abs_of_pos (by linarith), abs_of_pos (by linarith)]

lemma rho_eq' {E Θ M : Pt} {τ : ℝ} (h : dist E Θ / dist Θ M = |τ| / |τ - 1|) (h0 : 0 < τ) (h1 : τ < 1) :
    dist E Θ / dist Θ M = τ / (1 - τ) := by
  rw [h, abs_of_pos h0, abs_of_neg (by linarith), neg_sub]

lemma d_one (B E : Pt) : B - E = (1 : ℝ) • (B - E) := (one_smul ℝ _).symm

lemma d_neg (B E : Pt) : E - B = (-1 : ℝ) • (B - E) := by rw [neg_one_smul, neg_sub]

lemma dZ_neg (Z Δ : Pt) : Z - Δ = (-1 : ℝ) • (Δ - Z) := by rw [neg_one_smul, neg_sub]

lemma one_or : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl

lemma neg_or : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl

/-! ### Two lines meeting at `E` (Locus 3) -/

/-- Some line through `Z` cuts off from the rays `(E, d₁)` (on `AB`) and `(E, d₂)` (on `ΓΔ`) segments `EK`, `EH`
with `EH : EK = r`. -/
def Sol3 (E d₁ d₂ Z : Pt) (r : ℝ) : Prop := ∃ K H : Pt, Cut E d₁ E d₂ Z K H ∧ dist E H / dist E K = r

/-- The problem of Locus 3 is solved by a constructible line, and by that line only. -/
def Solves3 (S : Set Pt) (E d₁ d₂ Z : Pt) (r : ℝ) : Prop :=
  ∃ K H : Pt, Constructible S K ∧ Constructible S H ∧ Cut E d₁ E d₂ Z K H ∧ dist E H / dist E K = r ∧
    ∀ K' H' : Pt, Cut E d₁ E d₂ Z K' H' → dist E H' / dist E K' = r → K' = K ∧ H' = H

/-- Lines whose point on `AB` is nearer `E` cut off greater ratios. -/
def NearKGreater (E d₁ d₂ Z : Pt) : Prop :=
  ∀ K H K' H' : Pt, Cut E d₁ E d₂ Z K H → Cut E d₁ E d₂ Z K' H' → dist E K < dist E K' →
    dist E H' / dist E K' < dist E H / dist E K

/-- Lines whose point on `AB` is nearer `E` cut off smaller ratios. -/
def NearKSmaller (E d₁ d₂ Z : Pt) : Prop :=
  ∀ K H K' H' : Pt, Cut E d₁ E d₂ Z K H → Cut E d₁ E d₂ Z K' H' → dist E K < dist E K' →
    dist E H / dist E K < dist E H' / dist E K'

/-- Lines nearer `E` along `ΓΔ` cut off smaller ratios. -/
def NearHSmaller (E d₁ d₂ Z : Pt) : Prop :=
  ∀ K H K' H' : Pt, Cut E d₁ E d₂ Z K H → Cut E d₁ E d₂ Z K' H' → dist E H < dist E H' →
    dist E H / dist E K < dist E H' / dist E K'

lemma meet_line {E B Δ Z : Pt} (hd : det2 (B - E) (Δ - E) ≠ 0) {p q X Y : ℝ}
    (hZ : Z = E + p • (B - E) + q • (Δ - E)) (hY : Y ≠ 0) :
    Z ∈ line[ℝ, E + X • (B - E), E + Y • (Δ - E)] ↔ p * Y + q * X = X * Y := by
  rw [mem_line_iff]
  constructor
  · rintro ⟨r, hr⟩
    have h0 := congrArg (fun v : Pt => v 0) hr
    have h1 := congrArg (fun v : Pt => v 1) hr
    simp only [hZ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
    obtain ⟨hα, hβ⟩ := indep hd (α := p - X + r * X) (β := q - r * Y)
      (by simp only [PiLp.sub_apply]; linear_combination h0)
      (by simp only [PiLp.sub_apply]; linear_combination h1)
    linear_combination Y * hα + X * hβ
  · intro h
    refine ⟨q / Y, ?_⟩
    have hq' : q * X / Y = X - p := by rw [div_eq_iff hY]; linear_combination h
    have hp : p = X - q / Y * X := by rw [div_mul_eq_mul_div, hq']; ring
    rw [hZ, hp]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp; ring

lemma meet_cut {E B Δ Z K H : Pt} {σ₁ σ₂ p q : ℝ} (hd : det2 (B - E) (Δ - E) ≠ 0)
    (q₁ : σ₁ * σ₁ = 1) (q₂ : σ₂ * σ₂ = 1) (hZ : Z = E + p • (B - E) + q • (Δ - E))
    (hc : Cut E (σ₁ • (B - E)) E (σ₂ • (Δ - E)) Z K H) :
    ∃ X Y : ℝ, K = E + X • (B - E) ∧ H = E + Y • (Δ - E) ∧ 0 < σ₁ * X ∧ 0 < σ₂ * Y ∧
      p * Y + q * X = X * Y ∧ dist E K = σ₁ * X * ‖B - E‖ ∧ dist E H = σ₂ * Y * ‖Δ - E‖ := by
  obtain ⟨hK, hH, hl⟩ := hc
  obtain ⟨X, rfl, hX⟩ := ray_form hK q₁
  obtain ⟨Y, rfl, hY⟩ := ray_form hH q₂
  have hY0 : Y ≠ 0 := by rintro rfl; simp at hY
  refine ⟨X, Y, rfl, rfl, hX, hY, (meet_line hd hZ hY0).1 hl, ?_, ?_⟩
  · rw [dist_add_smul, abs_of_sign q₁ hX]
  · rw [dist_add_smul, abs_of_sign q₂ hY]

lemma meet_mk {E B Δ Z : Pt} {σ₁ σ₂ p q X Y : ℝ} (hd : det2 (B - E) (Δ - E) ≠ 0)
    (q₁ : σ₁ * σ₁ = 1) (q₂ : σ₂ * σ₂ = 1) (hZ : Z = E + p • (B - E) + q • (Δ - E))
    (hX : 0 < σ₁ * X) (hY : 0 < σ₂ * Y) (h : p * Y + q * X = X * Y) :
    Cut E (σ₁ • (B - E)) E (σ₂ • (Δ - E)) Z (E + X • (B - E)) (E + Y • (Δ - E)) := by
  have hY0 : Y ≠ 0 := by rintro rfl; simp at hY
  exact ⟨(mem_ray_iff (ne_zero_of_det hd) q₁).2 hX, (mem_ray_iff (ne_zero_of_det' hd) q₂).2 hY,
    (meet_line hd hZ hY0).2 h⟩

/-- The solution of Locus 3: with `c n₂ = σ₁ σ₂ ρ n₁`, the line cuts `EH = (p c + q)`, `EK = (p c + q) / c`. -/
lemma meet_pair {σ₁ σ₂ p q ρ n₁ n₂ c X Y : ℝ} (q₁ : σ₁ * σ₁ = 1) (q₂ : σ₂ * σ₂ = 1) (hn₁ : 0 < n₁)
    (hn₂ : 0 < n₂) (hρ : 0 < ρ) (hcn : c * n₂ = σ₁ * σ₂ * ρ * n₁) (hX : 0 < σ₁ * X)
    (h : p * Y + q * X = X * Y) (hr : σ₂ * Y * n₂ / (σ₁ * X * n₁) = ρ) :
    Y = p * c + q ∧ Y = c * X := by
  have h' : σ₂ * Y * n₂ = ρ * (σ₁ * X * n₁) := (div_eq_iff (mul_pos hX hn₁).ne').1 hr
  have hYc : (Y - c * X) * n₂ = 0 := by linear_combination σ₂ * h' - Y * n₂ * q₂ - X * hcn
  have hYc' : Y = c * X := by
    have := (mul_eq_zero.1 hYc).resolve_right hn₂.ne'; linarith
  have hX0 : X ≠ 0 := by rintro rfl; simp at hX
  have : X * (p * c + q - Y) = 0 := by linear_combination h - p * hYc'
  exact ⟨by have := (mul_eq_zero.1 this).resolve_left hX0; linarith, hYc'⟩

lemma meet_exists {σ₁ σ₂ p q ρ n₁ n₂ c : ℝ} (q₁ : σ₁ * σ₁ = 1) (q₂ : σ₂ * σ₂ = 1) (hn₁ : 0 < n₁)
    (hn₂ : 0 < n₂) (hρ : 0 < ρ) (hcn : c * n₂ = σ₁ * σ₂ * ρ * n₁) (hpos : 0 < σ₂ * (p * c + q)) :
    c ≠ 0 ∧ 0 < σ₁ * ((p * c + q) / c) ∧ 0 < σ₂ * (p * c + q) ∧
      p * (p * c + q) + q * ((p * c + q) / c) = (p * c + q) / c * (p * c + q) ∧
      σ₂ * (p * c + q) * n₂ / (σ₁ * ((p * c + q) / c) * n₁) = ρ := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    have : σ₁ * σ₂ * ρ * n₁ = 0 := by linarith
    have h1 : σ₁ * σ₂ * ρ * n₁ * (σ₁ * σ₂) = ρ * n₁ := by linear_combination ρ * n₁ * σ₂ * σ₂ * q₁ + ρ * n₁ * q₂
    rw [this, zero_mul] at h1
    nlinarith [mul_pos hρ hn₁]
  have hX : σ₁ * ((p * c + q) / c) = σ₂ * (p * c + q) * n₂ / (ρ * n₁) := by
    rw [mul_div_assoc', div_eq_div_iff hc0 (by positivity)]
    linear_combination (-(σ₂ * (p * c + q))) * hcn - σ₁ * (p * c + q) * ρ * n₁ * q₂
  refine ⟨hc0, ?_, hpos, ?_, ?_⟩
  · rw [hX]; positivity
  · field_simp
  · have := hpos.ne'
    rw [hX]; field_simp; exact div_self this

lemma meet_sol_iff {E B Δ Z d₁ d₂ : Pt} {σ₁ σ₂ p q ρ c : ℝ} (hd : det2 (B - E) (Δ - E) ≠ 0)
    (hs₁ : σ₁ = 1 ∨ σ₁ = -1) (hs₂ : σ₂ = 1 ∨ σ₂ = -1) (h₁ : d₁ = σ₁ • (B - E)) (h₂ : d₂ = σ₂ • (Δ - E))
    (hZ : Z = E + p • (B - E) + q • (Δ - E)) (hρ : 0 < ρ)
    (hcn : c * ‖Δ - E‖ = σ₁ * σ₂ * ρ * ‖B - E‖) :
    Sol3 E d₁ d₂ Z ρ ↔ 0 < σ₂ * (p * c + q) := by
  subst h₁ h₂
  have q₁ := sq_one hs₁
  have q₂ := sq_one hs₂
  have hn₁ : 0 < ‖B - E‖ := norm_pos_iff.2 (ne_zero_of_det hd)
  have hn₂ : 0 < ‖Δ - E‖ := norm_pos_iff.2 (ne_zero_of_det' hd)
  constructor
  · rintro ⟨K, H, hc, hr⟩
    obtain ⟨X, Y, rfl, rfl, hX, hY, hl, dK, dH⟩ := meet_cut hd q₁ q₂ hZ hc
    rw [dK, dH] at hr
    rw [← (meet_pair q₁ q₂ hn₁ hn₂ hρ hcn hX hl hr).1]; exact hY
  · intro hpos
    obtain ⟨-, hX, hY, hl, hr⟩ := meet_exists q₁ q₂ hn₁ hn₂ hρ hcn hpos
    refine ⟨_, _, meet_mk hd q₁ q₂ hZ hX hY hl, ?_⟩
    rw [dist_add_smul, dist_add_smul, abs_of_sign q₁ hX, abs_of_sign q₂ hY, ← hr]

lemma meet_construct {S : Set Pt} {E B Δ Z : Pt} (hE : Constructible S E) (hB : Constructible S B)
    (hΔ : Constructible S Δ) (hZc : Constructible S Z) (hd : det2 (B - E) (Δ - E) ≠ 0) {p q c : ℝ}
    (hZ : Z = E + p • (B - E) + q • (Δ - E)) (hc : c ≠ 0)
    (hP : Constructible S (E + c • (Δ - E))) :
    Constructible S (E + ((p * c + q) / c) • (B - E)) ∧ Constructible S (E + (p * c + q) • (Δ - E)) := by
  have hW : Constructible S (Z + (E + c • (Δ - E) - B)) := C_trans hB hP hZc
  have hnd1 : det2 (B - E) (Z + (E + c • (Δ - E) - B) - Z) ≠ 0 := by
    have : det2 (B - E) (Z + (E + c • (Δ - E) - B) - Z) = c * det2 (B - E) (Δ - E) := by
      simp [det2]; ring
    rw [this]; exact mul_ne_zero hc hd
  constructor
  · refine C_inter hE hB hZc hW hnd1 ?_ ?_
    · simp [det2]; ring
    · rw [hZ]; simp [det2]; field_simp; ring
  · refine C_inter hE hΔ hZc hW ?_ ?_ ?_
    · have : det2 (Δ - E) (Z + (E + c • (Δ - E) - B) - Z) = det2 (B - E) (Δ - E) := by
        simp [det2]; ring
      rw [this]; exact hd
    · simp [det2]; ring
    · rw [hZ]; simp [det2]; ring

/-- The point of `ΓΔ` at distance `|EB|` from `E` towards `Δ`, scaled by `±` the given ratio, is constructible. -/
lemma meet_ratio_pt {S : Set Pt} {E B Δ N₁ N₂ O₁ O₂ : Pt} (hE : Constructible S E) (hB : Constructible S B)
    (hΔ : Constructible S Δ) (h1 : Constructible S N₁) (h2 : Constructible S N₂) (h3 : Constructible S O₁)
    (h4 : Constructible S O₂) (hd : det2 (B - E) (Δ - E) ≠ 0) (hO : O₁ ≠ O₂) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    Constructible S (E + (σ * (dist N₁ N₂ / dist O₁ O₂) * ‖B - E‖ / ‖Δ - E‖) • (Δ - E)) := by
  have hn₁ : 0 < ‖B - E‖ := norm_pos_iff.2 (ne_zero_of_det hd)
  have hn₂ : 0 < ‖Δ - E‖ := norm_pos_iff.2 (ne_zero_of_det' hd)
  have hEΔ : E ≠ Δ := by intro h; apply hd; rw [← h]; simp [det2]
  have hQ : Constructible S (E + (‖B - E‖ / ‖Δ - E‖) • (Δ - E)) := by
    refine .lineCircle hE hΔ hE hB hEΔ (mem_line_iff.2 ⟨_, rfl⟩) ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      dist_eq_norm]
    field_simp
  have hEQ : E ≠ E + (‖B - E‖ / ‖Δ - E‖) • (Δ - E) := by
    intro h
    have : (‖B - E‖ / ‖Δ - E‖) • (Δ - E) = 0 := by
      have := congrArg (fun v => v - E) h; simp at this; exact this.symm
    rcases smul_eq_zero.1 this with h0 | h0
    · have : 0 < ‖B - E‖ / ‖Δ - E‖ := by positivity
      linarith
    · exact (ne_zero_of_det' hd) h0
  have := ratio_pts hE hQ h1 h2 h3 h4 hEQ hO hσ
  convert this using 1
  rw [add_sub_cancel_left, smul_smul]
  congr 2; ring

/-- `ZK : KE`, `K` on `AB` with `ZK ∥ ΓΔ`. -/
lemma meet_K0 {E B Δ Z K₀ : Pt} {p q : ℝ} (hd : det2 (B - E) (Δ - E) ≠ 0)
    (hZ : Z = E + p • (B - E) + q • (Δ - E)) (hp : 0 < p) (hq : 0 < q) (hK1 : K₀ ∈ line[ℝ, E, B])
    (hK2 : line[ℝ, Z, K₀] ∥ line[ℝ, E, Δ]) :
    dist Z K₀ / dist K₀ E = q * ‖Δ - E‖ / (p * ‖B - E‖) := by
  obtain ⟨k, rfl⟩ := mem_line_iff.1 hK1
  have h := par_det hK2
  rw [hZ] at h
  have hk : (k - p) * det2 (B - E) (Δ - E) = 0 := by
    simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h ⊢
    linear_combination h
  have hk' : k = p := by have := (mul_eq_zero.1 hk).resolve_right hd; linarith
  subst hk'
  rw [hZ, dist_comm (E + k • (B - E)), dist_add_smul, abs_of_pos hp, dist_eq_norm,
    show E + k • (B - E) + q • (Δ - E) - (E + k • (B - E)) = q • (Δ - E) by abel, norm_smul,
    Real.norm_eq_abs, abs_of_pos hq]

/-- Locus 3: when the limit allows, the line is constructible and unique. -/
lemma meet_solves {S : Set Pt} {E B Δ Z N₁ N₂ O₁ O₂ d₁ d₂ : Pt} {σ₁ σ₂ p q : ℝ}
    (hd : det2 (B - E) (Δ - E) ≠ 0) (hs₁ : σ₁ = 1 ∨ σ₁ = -1) (hs₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₁ : d₁ = σ₁ • (B - E)) (h₂ : d₂ = σ₂ • (Δ - E)) (hZ : Z = E + p • (B - E) + q • (Δ - E))
    (hE : Constructible S E) (hB : Constructible S B) (hΔ : Constructible S Δ) (hZc : Constructible S Z)
    (c1 : Constructible S N₁) (c2 : Constructible S N₂) (c3 : Constructible S O₁)
    (c4 : Constructible S O₂) (hN : N₁ ≠ N₂) (hO : O₁ ≠ O₂)
    (hpos : 0 < σ₂ * (p * (σ₁ * σ₂ * (dist N₁ N₂ / dist O₁ O₂) * ‖B - E‖ / ‖Δ - E‖) + q)) :
    Solves3 S E d₁ d₂ Z (dist N₁ N₂ / dist O₁ O₂) := by
  subst h₁ h₂
  have q₁ := sq_one hs₁
  have q₂ := sq_one hs₂
  have hn₁ : 0 < ‖B - E‖ := norm_pos_iff.2 (ne_zero_of_det hd)
  have hn₂ : 0 < ‖Δ - E‖ := norm_pos_iff.2 (ne_zero_of_det' hd)
  have hP := meet_ratio_pt hE hB hΔ c1 c2 c3 c4 hd hO (σ := σ₁ * σ₂) (by
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num)
  have hρ : 0 < dist N₁ N₂ / dist O₁ O₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hO)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = dist N₁ N₂ / dist O₁ O₂ := ⟨_, rfl⟩
  rw [← hρdef] at hP hpos hρ ⊢
  obtain ⟨c, hc⟩ : ∃ c, c = σ₁ * σ₂ * ρ * ‖B - E‖ / ‖Δ - E‖ := ⟨_, rfl⟩
  rw [← hc] at hP hpos
  have hcn : c * ‖Δ - E‖ = σ₁ * σ₂ * ρ * ‖B - E‖ := by rw [hc]; field_simp
  obtain ⟨hc0, hX, hY, hl, hr⟩ := meet_exists q₁ q₂ hn₁ hn₂ hρ hcn hpos
  obtain ⟨cK, cH⟩ := meet_construct hE hB hΔ hZc hd hZ hc0 hP
  refine ⟨_, _, cK, cH, meet_mk hd q₁ q₂ hZ hX hY hl, ?_, ?_⟩
  · rw [dist_add_smul, dist_add_smul, abs_of_sign q₁ hX, abs_of_sign q₂ hY, ← hr]
  · intro K' H' hc' hr'
    obtain ⟨X', Y', rfl, rfl, hX', hY', hl', dK, dH⟩ := meet_cut hd q₁ q₂ hZ hc'
    rw [dK, dH] at hr'
    obtain ⟨e1, e2⟩ := meet_pair q₁ q₂ hn₁ hn₂ hρ hcn hX' hl' hr'
    have eX : X' = (p * c + q) / c := by rw [eq_div_iff hc0, ← e1, e2]; ring
    rw [eX, e1]; exact ⟨rfl, rfl⟩

lemma d_one' (Δ E : Pt) : Δ - E = (1 : ℝ) • (Δ - E) := (one_smul ℝ _).symm

lemma cond_eq {p q s ρ n₁ n₂ : ℝ} (hn₂ : 0 < n₂) :
    p * (s * ρ * n₁ / n₂) + q = (s * ρ * p * n₁ + q * n₂) / n₂ := by
  rw [eq_div_iff hn₂.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hn₂.ne']; ring

lemma pos_div_iff {σ x n : ℝ} (hn : 0 < n) : 0 < σ * (x / n) ↔ 0 < σ * x := by
  rw [← mul_div_assoc, div_pos_iff_of_pos_right hn]

/-- Locus 3 in coordinates. -/
lemma locus3 {E B Δ Z : Pt} (hai : AffineIndependent ℝ ![E, B, Δ]) (hA : InAng E (B - E) (Δ - E) Z) :
    ∃ p q : ℝ, det2 (B - E) (Δ - E) ≠ 0 ∧ 0 < p ∧ 0 < q ∧ Z = E + p • (B - E) + q • (Δ - E) ∧
      0 < ‖B - E‖ ∧ 0 < ‖Δ - E‖ := by
  have hd := det_ne_of_ai hai
  obtain ⟨p, q, hp, hq, hZ⟩ := hA
  exact ⟨p, q, hd, hp, hq, hZ, norm_pos_iff.2 (ne_zero_of_det hd), norm_pos_iff.2 (ne_zero_of_det' hd)⟩

lemma hcn_of {s ρ n₁ n₂ : ℝ} (hn₂ : 0 < n₂) : s * ρ * n₁ / n₂ * n₂ = s * ρ * n₁ := by
  field_simp

end Hb

/-! ## Apollonius, *Cutting off of a Ratio*, Book I -/

open Hb

/-- **apollonius-cutting-off-of-a-ratio-i-0** (Lib. I, enunciation).
"Let there be two infinite straight lines given in position in the same plane, either parallel to one another or
cutting one another, and a point given on each of them; let there also be a given ratio, and moreover a point given
outside the given lines. It is required to draw from the given point a straight line which, meeting the lines given
in position, cuts off from them segments (adjacent to the given points) which are to one another in the given
ratio."
As a construction (R6): for any two distinct lines `P₁Q₁`, `P₂Q₂`, points `E`, `Z` on them, a point `Θ` on neither
and a ratio `N₁N₂ : O₁O₂`, there are constructible points `K ≠ E` on the first line and `Λ ≠ Z` on the second with
`Θ` on the line `KΛ` and `EK : ZΛ` the given ratio. -/
def c32 : Prop :=
  ∀ P₁ Q₁ P₂ Q₂ E Z Θ N₁ N₂ O₁ O₂ : Pt, P₁ ≠ Q₁ → P₂ ≠ Q₂ → line[ℝ, P₁, Q₁] ≠ line[ℝ, P₂, Q₂] →
    E ∈ line[ℝ, P₁, Q₁] → Z ∈ line[ℝ, P₂, Q₂] → Θ ∉ line[ℝ, P₁, Q₁] → Θ ∉ line[ℝ, P₂, Q₂] →
    N₁ ≠ N₂ → O₁ ≠ O₂ →
    ∃ K Λ : Pt, Constructible {P₁, Q₁, P₂, Q₂, E, Z, Θ, N₁, N₂, O₁, O₂} K ∧
      Constructible {P₁, Q₁, P₂, Q₂, E, Z, Θ, N₁, N₂, O₁, O₂} Λ ∧
      K ∈ line[ℝ, P₁, Q₁] ∧ Λ ∈ line[ℝ, P₂, Q₂] ∧ K ≠ E ∧ Λ ≠ Z ∧ K ≠ Λ ∧ Θ ∈ line[ℝ, K, Λ] ∧
      dist E K / dist Z Λ = dist N₁ N₂ / dist O₁ O₂

theorem c32_false : ¬ c32 := by
  intro h
  obtain ⟨K, Λ, -, -, hK, hΛ, -, hΛZ, -, hl, hr⟩ := h !₂[0, 1] !₂[1, 1] !₂[0, 0] !₂[1, 0] !₂[0, 1] !₂[0, 0]
    !₂[0, -1] !₂[0, 0] !₂[1, 0] !₂[0, 0] !₂[1, 0]
    (by intro h; have := congrArg (fun v : Pt => v 0) h; simp at this)
    (by intro h; have := congrArg (fun v : Pt => v 0) h; simp at this)
    (by
      intro h
      have : (!₂[0, 0] : Pt) ∈ line[ℝ, (!₂[0, 1] : Pt), !₂[1, 1]] := by
        rw [h]; exact left_mem_affineSpan_pair ℝ _ _
      obtain ⟨r, hr⟩ := mem_line_iff.1 this
      have := congrArg (fun v : Pt => v 1) hr; simp at this)
    (left_mem_affineSpan_pair ℝ _ _) (left_mem_affineSpan_pair ℝ _ _)
    (by
      intro h; obtain ⟨r, hr⟩ := mem_line_iff.1 h
      have := congrArg (fun v : Pt => v 1) hr; simp at this; linarith)
    (by
      intro h; obtain ⟨r, hr⟩ := mem_line_iff.1 h
      have := congrArg (fun v : Pt => v 1) hr; simp at this)
    (by intro h; have := congrArg (fun v : Pt => v 0) h; simp at this)
    (by intro h; have := congrArg (fun v : Pt => v 0) h; simp at this)
  obtain ⟨k, rfl⟩ := mem_line_iff.1 hK
  obtain ⟨l, rfl⟩ := mem_line_iff.1 hΛ
  obtain ⟨t, ht⟩ := mem_line_iff.1 hl
  have e0 := congrArg (fun v : Pt => v 0) ht
  have e1 := congrArg (fun v : Pt => v 1) ht
  simp at e0 e1
  have ht2 : t = 2 := by linarith
  subst ht2
  have hk : k = 2 * l := by linarith
  subst hk
  have hl0 : l ≠ 0 := by
    rintro rfl; apply hΛZ; apply ext2 <;> simp
  have d1 : dist (!₂[0, 1] : Pt) (!₂[0, 1] + (2 * l) • (!₂[1, 1] - !₂[0, 1])) = 2 * |l| := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, EuclideanSpace.norm_eq]; simp
  have d2 : dist (!₂[0, 0] : Pt) (!₂[0, 0] + l • (!₂[1, 0] - !₂[0, 0])) = |l| := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, EuclideanSpace.norm_eq]; simp
  have d3 : dist (!₂[0, 0] : Pt) (!₂[1, 0]) = 1 := by
    rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]; simp
  rw [d1, d2, d3] at hr
  have : 0 < |l| := abs_pos.2 hl0
  field_simp at hr
  linarith

/-- **apollonius-cutting-off-of-a-ratio-i-1-1** (Lib. I, Locus 1, Case 1).
"Let the given point fall within the angle ΔZH, as the point Θ ... Case I. Let the straight line ΘK be drawn
according to the first mode, cutting off from EB, ZΔ segments EK, ZΛ having to one another a ratio equal to the
given ratio ... [composition, when the given ratio is less than EΘ : ΘM] I say that the straight line ΘΛK alone
solves the problem ... It is manifest that lines nearer the point Z cut off smaller ratios than those more remote."
`AB ∥ ΓΔ`, `Θ` within the angle `ΔZH`, `M` the meeting point of `EΘ` with `ΓΔ`: if the given ratio is less than
`EΘ : ΘM`, a constructible line through `Θ` cuts from `EB`, `ZΔ` segments in the given ratio, and only that one;
and of the lines through `Θ` cutting `EB`, `ZΔ`, those nearer `Z` cut off smaller ratios. -/
def c33 : Prop :=
  ∀ E B Z Δ Θ M N₁ N₂ O₁ O₂ : Pt, Par E B Z Δ → InAng Z (Δ - Z) (Z - E) Θ →
    M ∈ line[ℝ, E, Θ] → M ∈ line[ℝ, Z, Δ] → N₁ ≠ N₂ → O₁ ≠ O₂ →
    (dist N₁ N₂ / dist O₁ O₂ < dist E Θ / dist Θ M →
      Solves {E, B, Z, Δ, Θ, N₁, N₂, O₁, O₂} E (B - E) Z (Δ - Z) Θ (dist N₁ N₂ / dist O₁ O₂)) ∧
    NearSmaller E (B - E) Z (Δ - Z) Θ

theorem c33_true : c33 := by
  intro E B Z Δ Θ M N₁ N₂ O₁ O₂ hP hA hM1 hM2 hN hO
  obtain ⟨μ, a, τ, hd, hμ, hμ0, ha, hτ, hΘ⟩ := locus1 hP hA
  rw [rho_eq (par_M hd hμ hΘ (by linarith) (by linarith) hM1 hM2) hτ]
  refine ⟨fun hlt => par_solves hd hμ hμ0 one_or one_or (d_one B E) (d_one Δ Z) hΘ ha
    (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp))
    (.base (by simp)) (.base (by simp)) (.base (by simp)) hN hO ?_,
    (par_mono hd hμ hμ0 one_or one_or (d_one B E) (d_one Δ Z) hΘ ha).1 (by nlinarith)⟩
  rw [lt_div_iff₀ (by linarith)] at hlt
  nlinarith

/-- **apollonius-cutting-off-of-a-ratio-i-1-1d** (Lib. I, Locus 1, Case 1).
"Since ΛM is less than ZΛ, the ratio of EK to MΛ, that is of EΘ to ΘM, will be greater than the ratio of EK to ZΛ,
that is than the given ratio. The given ratio must therefore be less than the ratio of EΘ to ΘM."
If a line through `Θ` cuts from `EB`, `ZΔ` segments in the ratio `r`, then `r < EΘ : ΘM`. -/
def c34 : Prop :=
  ∀ E B Z Δ Θ M : Pt, ∀ r : ℝ, Par E B Z Δ → InAng Z (Δ - Z) (Z - E) Θ →
    M ∈ line[ℝ, E, Θ] → M ∈ line[ℝ, Z, Δ] → 0 < r → Sol E (B - E) Z (Δ - Z) Θ r →
    r < dist E Θ / dist Θ M

theorem c34_true : c34 := by
  intro E B Z Δ Θ M r hP hA hM1 hM2 hr hs
  obtain ⟨μ, a, τ, hd, hμ, hμ0, ha, hτ, hΘ⟩ := locus1 hP hA
  rw [rho_eq (par_M hd hμ hΘ (by linarith) (by linarith) hM1 hM2) hτ, lt_div_iff₀ (by linarith)]
  have := (par_sol_iff hd hμ hμ0 one_or one_or (d_one B E) (d_one Δ Z) hΘ ha hr).1 hs
  nlinarith

/-- **apollonius-cutting-off-of-a-ratio-i-1-2** (Lib. I, Locus 1, Case 2).
"The same remaining, let ΘK be drawn according to the second case, cutting off from EA, ZΔ the ratio EK to ZΛ equal
to the given ratio ... since ΛM can be either equal to ΛZ, or greater, or less, the ratios have no limits ... I say
that ΘK alone solves the problem ... lines nearer the point Z cut off greater ratios than those more remote."
For every given ratio a constructible line through `Θ` cuts from `EA`, `ZΔ` segments in that ratio, and only that
one; and of those lines, the ones nearer `Z` cut off greater ratios. -/
def c35 : Prop :=
  ∀ E B Z Δ Θ N₁ N₂ O₁ O₂ : Pt, Par E B Z Δ → InAng Z (Δ - Z) (Z - E) Θ → N₁ ≠ N₂ → O₁ ≠ O₂ →
    Solves {E, B, Z, Δ, Θ, N₁, N₂, O₁, O₂} E (E - B) Z (Δ - Z) Θ (dist N₁ N₂ / dist O₁ O₂) ∧
    NearGreater E (E - B) Z (Δ - Z) Θ

theorem c35_true : c35 := by
  intro E B Z Δ Θ N₁ N₂ O₁ O₂ hP hA hN hO
  obtain ⟨μ, a, τ, hd, hμ, hμ0, ha, hτ, hΘ⟩ := locus1 hP hA
  have hr : 0 < dist N₁ N₂ / dist O₁ O₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hO)
  refine ⟨par_solves hd hμ hμ0 neg_or one_or (d_neg B E) (d_one Δ Z) hΘ ha
    (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp))
    (.base (by simp)) (.base (by simp)) (.base (by simp)) hN hO (by nlinarith),
    (par_mono hd hμ hμ0 neg_or one_or (d_neg B E) (d_one Δ Z) hΘ ha).2 (by nlinarith)⟩

/-- **apollonius-cutting-off-of-a-ratio-i-1-3** (Lib. I, Locus 1, Case 3).
"The same remaining, let ΘK be drawn according to the third case, cutting off from EA, ZΓ the ratio EK to ZΛ equal
to the given ratio ... [composition, the given ratio being greater than EΘ : ΘM] I say that ΘK alone solves the
problem ... lines nearer the point Z cut off greater ratios than those more remote."
If the given ratio is greater than `EΘ : ΘM`, a constructible line through `Θ` cuts from `EA`, `ZΓ` segments in the
given ratio, and only that one; and of the lines through `Θ` cutting `EA`, `ZΓ`, those nearer `Z` cut off greater
ratios. -/
def c36 : Prop :=
  ∀ E B Z Δ Θ M N₁ N₂ O₁ O₂ : Pt, Par E B Z Δ → InAng Z (Δ - Z) (Z - E) Θ →
    M ∈ line[ℝ, E, Θ] → M ∈ line[ℝ, Z, Δ] → N₁ ≠ N₂ → O₁ ≠ O₂ →
    (dist E Θ / dist Θ M < dist N₁ N₂ / dist O₁ O₂ →
      Solves {E, B, Z, Δ, Θ, N₁, N₂, O₁, O₂} E (E - B) Z (Z - Δ) Θ (dist N₁ N₂ / dist O₁ O₂)) ∧
    NearGreater E (E - B) Z (Z - Δ) Θ

theorem c36_true : c36 := by
  intro E B Z Δ Θ M N₁ N₂ O₁ O₂ hP hA hM1 hM2 hN hO
  obtain ⟨μ, a, τ, hd, hμ, hμ0, ha, hτ, hΘ⟩ := locus1 hP hA
  rw [rho_eq (par_M hd hμ hΘ (by linarith) (by linarith) hM1 hM2) hτ]
  refine ⟨fun hlt => par_solves hd hμ hμ0 neg_or neg_or (d_neg B E) (dZ_neg Z Δ) hΘ ha
    (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp))
    (.base (by simp)) (.base (by simp)) (.base (by simp)) hN hO ?_,
    (par_mono hd hμ hμ0 neg_or neg_or (d_neg B E) (dZ_neg Z Δ) hΘ ha).2 (by nlinarith)⟩
  rw [div_lt_iff₀ (by linarith)] at hlt
  nlinarith

/-- **apollonius-cutting-off-of-a-ratio-i-1-3d** (Lib. I, Locus 1, Case 3).
"Since ZΛ is less than ΛM, the ratio of EK to ZΛ will be greater than the ratio of EK to ΛM. But EK is to ΛM as EΘ
to ΘM; therefore the ratio of EK to ZΛ is greater than the ratio of EΘ to ΘM: and so the given ratio must be greater
than the ratio of EΘ to ΘM."
If a line through `Θ` cuts from `EA`, `ZΓ` segments in the ratio `r`, then `r > EΘ : ΘM`. -/
def c37 : Prop :=
  ∀ E B Z Δ Θ M : Pt, ∀ r : ℝ, Par E B Z Δ → InAng Z (Δ - Z) (Z - E) Θ →
    M ∈ line[ℝ, E, Θ] → M ∈ line[ℝ, Z, Δ] → 0 < r → Sol E (E - B) Z (Z - Δ) Θ r →
    dist E Θ / dist Θ M < r

theorem c37_true : c37 := by
  intro E B Z Δ Θ M r hP hA hM1 hM2 hr hs
  obtain ⟨μ, a, τ, hd, hμ, hμ0, ha, hτ, hΘ⟩ := locus1 hP hA
  rw [rho_eq (par_M hd hμ hΘ (by linarith) (by linarith) hM1 hM2) hτ, div_lt_iff₀ (by linarith)]
  have := (par_sol_iff hd hμ hμ0 neg_or neg_or (d_neg B E) (dZ_neg Z Δ) hΘ ha hr).1 hs
  nlinarith

/-- **apollonius-cutting-off-of-a-ratio-i-1-dior** (Lib. I, Locus 1, summary).
"The given ratio will be either less than the ratio EΘ to ΘM, or equal to it, or greater. If the given ratio is
less than EΘ to ΘM, the problem is composed in two ways, namely the first and the second, but cannot be composed in
the third ... If it is equal, the problem is composed in the second way, not in the first ... nor in the third.
If it is greater, the problem can be solved in two ways, the second and the third, not the first."
With `ρ = EΘ : ΘM`: if `r < ρ` the first and second cases have a line, the third none; if `r = ρ` only the second;
if `r > ρ` the second and third, the first none. -/
def c38 : Prop :=
  ∀ E B Z Δ Θ M : Pt, ∀ r : ℝ, Par E B Z Δ → InAng Z (Δ - Z) (Z - E) Θ →
    M ∈ line[ℝ, E, Θ] → M ∈ line[ℝ, Z, Δ] → 0 < r →
    (r < dist E Θ / dist Θ M → Sol E (B - E) Z (Δ - Z) Θ r ∧ Sol E (E - B) Z (Δ - Z) Θ r ∧
      ¬ Sol E (E - B) Z (Z - Δ) Θ r) ∧
    (r = dist E Θ / dist Θ M → ¬ Sol E (B - E) Z (Δ - Z) Θ r ∧ Sol E (E - B) Z (Δ - Z) Θ r ∧
      ¬ Sol E (E - B) Z (Z - Δ) Θ r) ∧
    (dist E Θ / dist Θ M < r → ¬ Sol E (B - E) Z (Δ - Z) Θ r ∧ Sol E (E - B) Z (Δ - Z) Θ r ∧
      Sol E (E - B) Z (Z - Δ) Θ r)

theorem c38_true : c38 := by
  intro E B Z Δ Θ M r hP hA hM1 hM2 hr
  obtain ⟨μ, a, τ, hd, hμ, hμ0, ha, hτ, hΘ⟩ := locus1 hP hA
  rw [rho_eq (par_M hd hμ hΘ (by linarith) (by linarith) hM1 hM2) hτ,
    par_sol_iff hd hμ hμ0 one_or one_or (d_one B E) (d_one Δ Z) hΘ ha hr,
    par_sol_iff hd hμ hμ0 neg_or one_or (d_neg B E) (d_one Δ Z) hΘ ha hr,
    par_sol_iff hd hμ hμ0 neg_or neg_or (d_neg B E) (dZ_neg Z Δ) hΘ ha hr]
  have hτ1 : 0 < τ - 1 := by linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [lt_div_iff₀ hτ1] at h
    exact ⟨by nlinarith, by nlinarith, by intro h'; nlinarith⟩
  · rw [eq_div_iff hτ1.ne'] at h
    exact ⟨by intro h'; nlinarith, by nlinarith, by intro h'; nlinarith⟩
  · rw [div_lt_iff₀ hτ1] at h
    exact ⟨by intro h'; nlinarith, by nlinarith, by nlinarith⟩

/-- **apollonius-cutting-off-of-a-ratio-i-2-1** (Lib. I, Locus 2, Case 1).
"Let now the given point be within the angles BEZ, EZΔ, as the point Θ ... Case I. Let a straight line KΛ be drawn
according to the first case, cutting off from EB, ZΔ the ratio EK to ZΛ equal to the given ratio ... since either of
the lines ZΛ, ΛM can be greater than the other, the ratios in this case have no limits ... I say that it alone does
this ... Hence also lines nearer the point Z cut off greater ratios than those more remote from it."
`Θ` within the angles `BEZ` and `EZΔ`: for every given ratio a constructible line through `Θ` cuts from `EB`, `ZΔ`
segments in that ratio, and only that one; and those nearer `Z` cut off greater ratios. -/
def c39 : Prop :=
  ∀ E B Z Δ Θ N₁ N₂ O₁ O₂ : Pt, Par E B Z Δ → InAng E (B - E) (Z - E) Θ → InAng Z (Δ - Z) (E - Z) Θ →
    N₁ ≠ N₂ → O₁ ≠ O₂ →
    Solves {E, B, Z, Δ, Θ, N₁, N₂, O₁, O₂} E (B - E) Z (Δ - Z) Θ (dist N₁ N₂ / dist O₁ O₂) ∧
    NearGreater E (B - E) Z (Δ - Z) Θ

theorem c39_true : c39 := by
  intro E B Z Δ Θ N₁ N₂ O₁ O₂ hP hA hA' hN hO
  obtain ⟨μ, a, τ, hd, hμ, hμ0, ha, hτ0, hτ1, hΘ⟩ := locus2 hP hA hA'
  have hr : 0 < dist N₁ N₂ / dist O₁ O₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hO)
  refine ⟨par_solves hd hμ hμ0 one_or one_or (d_one B E) (d_one Δ Z) hΘ ha
    (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp))
    (.base (by simp)) (.base (by simp)) (.base (by simp)) hN hO (by nlinarith),
    (par_mono hd hμ hμ0 one_or one_or (d_one B E) (d_one Δ Z) hΘ ha).2 (by nlinarith)⟩

/-- **apollonius-cutting-off-of-a-ratio-i-2-2** (Lib. I, Locus 2, Case 2).
"Then let KΛ be drawn in the second way, cutting off from EA, ZΔ the ratio EK to ZΛ equal to the given ratio ...
[composition, the given ratio being less than EΘ : ΘM] ... Therefore KΛ alone solves the problem. And it is manifest
that lines nearer the point Z cut off greater ratios than lines more remote from it."
If the given ratio is less than `EΘ : ΘM`, a constructible line through `Θ` cuts from `EA`, `ZΔ` segments in that
ratio, and only that one; and of the lines through `Θ` cutting `EA`, `ZΔ`, those nearer `Z` cut off greater ratios.
False: the last clause fails (nearer lines cut off smaller ratios, as the text's own uniqueness proof shows). -/
def c40 : Prop :=
  ∀ E B Z Δ Θ M N₁ N₂ O₁ O₂ : Pt, Par E B Z Δ → InAng E (B - E) (Z - E) Θ → InAng Z (Δ - Z) (E - Z) Θ →
    M ∈ line[ℝ, E, Θ] → M ∈ line[ℝ, Z, Δ] → N₁ ≠ N₂ → O₁ ≠ O₂ →
    (dist N₁ N₂ / dist O₁ O₂ < dist E Θ / dist Θ M →
      Solves {E, B, Z, Δ, Θ, N₁, N₂, O₁, O₂} E (E - B) Z (Δ - Z) Θ (dist N₁ N₂ / dist O₁ O₂)) ∧
    NearGreater E (E - B) Z (Δ - Z) Θ

theorem c40_false : ¬ c40 := by
  intro h
  set E : Pt := !₂[0, 0]
  set B : Pt := !₂[1, 0]
  set Z : Pt := !₂[0, 1]
  set Δ : Pt := !₂[1, 1]
  set Θ : Pt := !₂[1, 1 / 2]
  have hP : Par E B Z Δ := by
    refine ⟨affInd_iff.2 (by simp [E, B, Z, det2]), 1, one_pos, ?_⟩
    apply ext2 <;> simp [E, B, Z, Δ]
  have hA : InAng E (B - E) (Z - E) Θ := ⟨1, 1 / 2, one_pos, by norm_num, by apply ext2 <;> simp [E, B, Z, Θ]⟩
  have hA' : InAng Z (Δ - Z) (E - Z) Θ :=
    ⟨1, 1 / 2, one_pos, by norm_num, by apply ext2 <;> simp [E, Δ, Z, Θ] <;> norm_num⟩
  have hM1 : (!₂[2, 1] : Pt) ∈ line[ℝ, E, Θ] :=
    mem_line_iff.2 ⟨2, by apply ext2 <;> simp [E, Θ] <;> norm_num⟩
  have hM2 : (!₂[2, 1] : Pt) ∈ line[ℝ, Z, Δ] :=
    mem_line_iff.2 ⟨2, by apply ext2 <;> simp [Z, Δ] <;> norm_num⟩
  have hEB : E ≠ B := by intro h; have := congrArg (fun v : Pt => v 0) h; simp [E, B] at this
  have hNG := (h E B Z Δ Θ _ E B E B hP hA hA' hM1 hM2 hEB hEB).2
  obtain ⟨μ, a, τ, hd, hμ, hμ0, ha, hτ0, hτ1, hΘ⟩ := locus2 hP hA hA'
  have hNS := (par_mono hd hμ hμ0 neg_or one_or (d_neg B E) (d_one Δ Z) hΘ ha).1 (by nlinarith)
  have q₁ := sq_one neg_or
  have q₂ := sq_one one_or
  have h1τ : 0 < 1 - τ := by linarith
  obtain ⟨c1, -⟩ := par_mk (X := -(a / (1 - τ))) (Y := 2 * a / τ) hd hμ hμ0 q₁ q₂ hΘ
    (by have : 0 < a / (1 - τ) := div_pos ha h1τ; linarith) (by have : 0 < 2 * a / τ := (by positivity); linarith)
    (by field_simp; ring)
  obtain ⟨c2, -⟩ := par_mk (X := -(2 * a / (1 - τ))) (Y := 3 * a / τ) hd hμ hμ0 q₁ q₂ hΘ
    (by have : 0 < 2 * a / (1 - τ) := div_pos (by linarith) h1τ; linarith)
    (by have : 0 < 3 * a / τ := (by positivity); linarith)
    (by field_simp; ring)
  rw [← d_neg, ← d_one] at c1 c2
  have hlt : dist Z (Z + (2 * a / τ) • (B - E)) < dist Z (Z + (3 * a / τ) • (B - E)) := by
    rw [dist_add_smul, dist_add_smul]
    have he : 0 < ‖B - E‖ := norm_pos_iff.2 (ne_zero_of_det hd)
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    apply mul_lt_mul_of_pos_right _ he
    apply div_lt_div_of_pos_right _ hτ0; linarith
  have := hNG _ _ _ _ c1 c2 hlt
  have := hNS _ _ _ _ c1 c2 hlt
  linarith

/-- **apollonius-cutting-off-of-a-ratio-i-2-2d** (Lib. I, Locus 2, Case 2).
"Since ZΛ is greater than ΛM, the ratio of EK to ΛM, that is of EΘ to ΘM, will be greater than the ratio of EK to
ZΛ; so the ratio proposed for the composition must be less than the ratio of EΘ to ΘM."
If a line through `Θ` cuts from `EA`, `ZΔ` segments in the ratio `r`, then `r < EΘ : ΘM`. -/
def c41 : Prop :=
  ∀ E B Z Δ Θ M : Pt, ∀ r : ℝ, Par E B Z Δ → InAng E (B - E) (Z - E) Θ → InAng Z (Δ - Z) (E - Z) Θ →
    M ∈ line[ℝ, E, Θ] → M ∈ line[ℝ, Z, Δ] → 0 < r → Sol E (E - B) Z (Δ - Z) Θ r →
    r < dist E Θ / dist Θ M

theorem c41_true : c41 := by
  intro E B Z Δ Θ M r hP hA hA' hM1 hM2 hr hs
  obtain ⟨μ, a, τ, hd, hμ, hμ0, ha, hτ0, hτ1, hΘ⟩ := locus2 hP hA hA'
  rw [rho_eq' (par_M hd hμ hΘ hτ0.ne' hτ1.ne hM1 hM2) hτ0 hτ1, lt_div_iff₀ (by linarith)]
  have := (par_sol_iff hd hμ hμ0 neg_or one_or (d_neg B E) (d_one Δ Z) hΘ ha hr).1 hs
  nlinarith

/-- **apollonius-cutting-off-of-a-ratio-i-2-3** (Lib. I, Locus 2, Case 3).
"Now let KΛ be drawn in the third way, cutting off from EB, ZΓ the ratio EK to ZΛ equal to the given ratio ...
[composition, the given ratio being greater than EΘ : ΘM] ... Therefore ΛK alone solves the problem. And it is
manifest that lines nearer the point Z cut off greater ratios than those more remote from it."
If the given ratio is greater than `EΘ : ΘM`, a constructible line through `Θ` cuts from `EB`, `ZΓ` segments in that
ratio, and only that one; and those nearer `Z` cut off greater ratios. -/
def c42 : Prop :=
  ∀ E B Z Δ Θ M N₁ N₂ O₁ O₂ : Pt, Par E B Z Δ → InAng E (B - E) (Z - E) Θ → InAng Z (Δ - Z) (E - Z) Θ →
    M ∈ line[ℝ, E, Θ] → M ∈ line[ℝ, Z, Δ] → N₁ ≠ N₂ → O₁ ≠ O₂ →
    (dist E Θ / dist Θ M < dist N₁ N₂ / dist O₁ O₂ →
      Solves {E, B, Z, Δ, Θ, N₁, N₂, O₁, O₂} E (B - E) Z (Z - Δ) Θ (dist N₁ N₂ / dist O₁ O₂)) ∧
    NearGreater E (B - E) Z (Z - Δ) Θ

theorem c42_true : c42 := by
  intro E B Z Δ Θ M N₁ N₂ O₁ O₂ hP hA hA' hM1 hM2 hN hO
  obtain ⟨μ, a, τ, hd, hμ, hμ0, ha, hτ0, hτ1, hΘ⟩ := locus2 hP hA hA'
  rw [rho_eq' (par_M hd hμ hΘ hτ0.ne' hτ1.ne hM1 hM2) hτ0 hτ1]
  refine ⟨fun hlt => par_solves hd hμ hμ0 one_or neg_or (d_one B E) (dZ_neg Z Δ) hΘ ha
    (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp))
    (.base (by simp)) (.base (by simp)) (.base (by simp)) hN hO ?_,
    (par_mono hd hμ hμ0 one_or neg_or (d_one B E) (dZ_neg Z Δ) hΘ ha).2 (by nlinarith)⟩
  rw [div_lt_iff₀ (by linarith)] at hlt
  nlinarith

/-- **apollonius-cutting-off-of-a-ratio-i-2-3d** (Lib. I, Locus 2, Case 3).
"Since ΛZ is less than ΛM, the ratio of EK to ZΛ will be greater than the ratio of EK to ΛM. But EK is to ΛM as EΘ
to ΘM; so the ratio of EK to ZΛ is greater than the ratio of EΘ to ΘM ... the given ratio must therefore be greater
than the ratio of EΘ to ΘM."
If a line through `Θ` cuts from `EB`, `ZΓ` segments in the ratio `r`, then `r > EΘ : ΘM`. -/
def c43 : Prop :=
  ∀ E B Z Δ Θ M : Pt, ∀ r : ℝ, Par E B Z Δ → InAng E (B - E) (Z - E) Θ → InAng Z (Δ - Z) (E - Z) Θ →
    M ∈ line[ℝ, E, Θ] → M ∈ line[ℝ, Z, Δ] → 0 < r → Sol E (B - E) Z (Z - Δ) Θ r →
    dist E Θ / dist Θ M < r

theorem c43_true : c43 := by
  intro E B Z Δ Θ M r hP hA hA' hM1 hM2 hr hs
  obtain ⟨μ, a, τ, hd, hμ, hμ0, ha, hτ0, hτ1, hΘ⟩ := locus2 hP hA hA'
  rw [rho_eq' (par_M hd hμ hΘ hτ0.ne' hτ1.ne hM1 hM2) hτ0 hτ1, div_lt_iff₀ (by linarith)]
  have := (par_sol_iff hd hμ hμ0 one_or neg_or (d_one B E) (dZ_neg Z Δ) hΘ ha hr).1 hs
  nlinarith

/-- **apollonius-cutting-off-of-a-ratio-i-2-dior** (Lib. I, Locus 2, summary).
"If the given ratio is equal to the ratio EΘ to ΘM, the proposition will be constructed in a single form, the first:
not in the second, since the given ratio is not less than EΘ to ΘM; nor in the third, since it is not greater. If
the given ratio is less than EΘ to ΘM, the problem will be constructed in two forms, the first and the second, but
not in the third ... If the given ratio is greater than EΘ to ΘM, the problem will be constructed in two forms, the
first and the third; it cannot be constructed in the second form."
With `ρ = EΘ : ΘM`: if `r = ρ` only the first case has a line; if `r < ρ` the first and second, not the third; if
`r > ρ` the first and third, not the second. -/
def c44 : Prop :=
  ∀ E B Z Δ Θ M : Pt, ∀ r : ℝ, Par E B Z Δ → InAng E (B - E) (Z - E) Θ → InAng Z (Δ - Z) (E - Z) Θ →
    M ∈ line[ℝ, E, Θ] → M ∈ line[ℝ, Z, Δ] → 0 < r →
    (r = dist E Θ / dist Θ M → Sol E (B - E) Z (Δ - Z) Θ r ∧ ¬ Sol E (E - B) Z (Δ - Z) Θ r ∧
      ¬ Sol E (B - E) Z (Z - Δ) Θ r) ∧
    (r < dist E Θ / dist Θ M → Sol E (B - E) Z (Δ - Z) Θ r ∧ Sol E (E - B) Z (Δ - Z) Θ r ∧
      ¬ Sol E (B - E) Z (Z - Δ) Θ r) ∧
    (dist E Θ / dist Θ M < r → Sol E (B - E) Z (Δ - Z) Θ r ∧ ¬ Sol E (E - B) Z (Δ - Z) Θ r ∧
      Sol E (B - E) Z (Z - Δ) Θ r)

theorem c44_true : c44 := by
  intro E B Z Δ Θ M r hP hA hA' hM1 hM2 hr
  obtain ⟨μ, a, τ, hd, hμ, hμ0, ha, hτ0, hτ1, hΘ⟩ := locus2 hP hA hA'
  rw [rho_eq' (par_M hd hμ hΘ hτ0.ne' hτ1.ne hM1 hM2) hτ0 hτ1,
    par_sol_iff hd hμ hμ0 one_or one_or (d_one B E) (d_one Δ Z) hΘ ha hr,
    par_sol_iff hd hμ hμ0 neg_or one_or (d_neg B E) (d_one Δ Z) hΘ ha hr,
    par_sol_iff hd hμ hμ0 one_or neg_or (d_one B E) (dZ_neg Z Δ) hΘ ha hr]
  have h1 : 0 < 1 - τ := by linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [eq_div_iff h1.ne'] at h
    exact ⟨by nlinarith, by intro h'; nlinarith, by intro h'; nlinarith⟩
  · rw [lt_div_iff₀ h1] at h
    exact ⟨by nlinarith, by nlinarith, by intro h'; nlinarith⟩
  · rw [div_lt_iff₀ h1] at h
    exact ⟨by nlinarith, by intro h'; nlinarith, by nlinarith⟩


/-- **apollonius-cutting-off-of-a-ratio-i-3-1** (Lib. I, Locus 3, Case 1).
"Now let the straight lines given in position AB, ΓΔ cut one another at the point E, and on each let the common
point E be taken ... Case I. First let ZH be drawn according to the first mode, cutting off from AE, EΔ the ratio
ΘE to EH equal to the given ratio. And through Z let ZK be drawn parallel to EΔ as far as K ... [composition, the
given ratio less than ZK : KE] I say that HZ solves the problem ... and that it alone does ... It is manifest that
lines nearer the point E always cut off greater ratios than those more remote from it."
`AB`, `ΓΔ` meeting at `E`, `Z` within the angle `BEΔ`, `K` on `AB` with `ZK ∥ ΓΔ`: if the given ratio is less than
`ZK : KE`, a constructible line through `Z` cuts from `EA`, `EΔ` segments whose ratio (the one on `ΓΔ` to the one on
`AB`) is the given one, and only that line; and of the lines through `Z` cutting `EA`, `EΔ`, those whose point on
`AB` is nearer `E` cut off greater ratios. -/
def c45 : Prop :=
  ∀ E B Δ Z K₀ N₁ N₂ O₁ O₂ : Pt, AffineIndependent ℝ ![E, B, Δ] → InAng E (B - E) (Δ - E) Z →
    K₀ ∈ line[ℝ, E, B] → line[ℝ, Z, K₀] ∥ line[ℝ, E, Δ] → N₁ ≠ N₂ → O₁ ≠ O₂ →
    (dist N₁ N₂ / dist O₁ O₂ < dist Z K₀ / dist K₀ E →
      Solves3 {E, B, Δ, Z, N₁, N₂, O₁, O₂} E (E - B) (Δ - E) Z (dist N₁ N₂ / dist O₁ O₂)) ∧
    NearKGreater E (E - B) (Δ - E) Z

theorem c45_true : c45 := by
  intro E B Δ Z K₀ N₁ N₂ O₁ O₂ hai hA hK1 hK2 hN hO
  obtain ⟨p, q, hd, hp, hq, hZ, hn₁, hn₂⟩ := locus3 hai hA
  rw [meet_K0 hd hZ hp hq hK1 hK2]
  constructor
  · intro hlt
    refine meet_solves hd neg_or one_or (d_neg B E) (d_one Δ E) hZ (.base (by simp)) (.base (by simp))
      (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp))
      (.base (by simp)) hN hO ?_
    rw [cond_eq hn₂, pos_div_iff hn₂]
    rw [lt_div_iff₀ (by positivity)] at hlt
    nlinarith
  · intro K H K' H' hc hc' hlt
    obtain ⟨X, Y, rfl, rfl, hX, hY, hl, dK, dH⟩ :=
      meet_cut hd (sq_one neg_or) (sq_one one_or) hZ ((d_neg B E) ▸ (d_one Δ E) ▸ hc)
    obtain ⟨X', Y', rfl, rfl, hX', hY', hl', dK', dH'⟩ :=
      meet_cut hd (sq_one neg_or) (sq_one one_or) hZ ((d_neg B E) ▸ (d_one Δ E) ▸ hc')
    rw [dK, dK'] at hlt
    rw [dK, dH, dK', dH']
    have hXX : X' < X := by nlinarith
    have key : (Y' * (-X) - Y * (-X')) * ((p - X) * (p - X')) = q * X * X' * (X' - X) := by
      linear_combination (-X * (p - X)) * hl' + (X' * (p - X')) * hl
    have hP : 0 < (p - X) * (p - X') := by nlinarith
    have hR : q * X * X' * (X' - X) < 0 := by
      have : 0 < X * X' := by nlinarith
      have : 0 < q * (X * X') := mul_pos hq this
      nlinarith
    have hneg : Y' * (-X) - Y * (-X') < 0 := by
      by_contra hc; push Not at hc
      have := mul_nonneg hc hP.le
      linarith
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_pos hn₁ hn₂]

/-- **apollonius-cutting-off-of-a-ratio-i-3-1d** (Lib. I, Locus 3, Case 1).
"And it is manifest that the given ratio must be less than the ratio ZK to KE."
If a line through `Z` cuts from `EA`, `EΔ` segments in the ratio `r` (the one on `ΓΔ` to the one on `AB`), then
`r < ZK : KE`. -/
def c46 : Prop :=
  ∀ E B Δ Z K₀ : Pt, ∀ r : ℝ, AffineIndependent ℝ ![E, B, Δ] → InAng E (B - E) (Δ - E) Z →
    K₀ ∈ line[ℝ, E, B] → line[ℝ, Z, K₀] ∥ line[ℝ, E, Δ] → 0 < r → Sol3 E (E - B) (Δ - E) Z r →
    r < dist Z K₀ / dist K₀ E

theorem c46_true : c46 := by
  intro E B Δ Z K₀ r hai hA hK1 hK2 hr hs
  obtain ⟨p, q, hd, hp, hq, hZ, hn₁, hn₂⟩ := locus3 hai hA
  rw [meet_K0 hd hZ hp hq hK1 hK2]
  have := (meet_sol_iff hd neg_or one_or (d_neg B E) (d_one Δ E) hZ hr (hcn_of hn₂)).1 hs
  rw [cond_eq hn₂, pos_div_iff hn₂] at this
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- **apollonius-cutting-off-of-a-ratio-i-3-2** (Lib. I, Locus 3, Case 2).
"Then let ZH be drawn in the second mode, cutting off from ΓE, EB a ratio equal to the given ratio. Through the point
Z let ZK be drawn parallel to ΓΔ ... [composition, the given ratio greater than ZK : KE] I say that ZH solves the
problem, and it alone ... It is manifest that lines nearer the point E always cut off smaller ratios than those more
remote from it."
If the given ratio is greater than `ZK : KE`, a constructible line through `Z` cuts from `EB`, `EΓ` segments whose
ratio (the one on `ΓΔ` to the one on `AB`) is the given one, and only that line; and those whose point on `AB` is
nearer `E` cut off smaller ratios. -/
def c47 : Prop :=
  ∀ E B Δ Z K₀ N₁ N₂ O₁ O₂ : Pt, AffineIndependent ℝ ![E, B, Δ] → InAng E (B - E) (Δ - E) Z →
    K₀ ∈ line[ℝ, E, B] → line[ℝ, Z, K₀] ∥ line[ℝ, E, Δ] → N₁ ≠ N₂ → O₁ ≠ O₂ →
    (dist Z K₀ / dist K₀ E < dist N₁ N₂ / dist O₁ O₂ →
      Solves3 {E, B, Δ, Z, N₁, N₂, O₁, O₂} E (B - E) (E - Δ) Z (dist N₁ N₂ / dist O₁ O₂)) ∧
    NearKSmaller E (B - E) (E - Δ) Z

theorem c47_true : c47 := by
  intro E B Δ Z K₀ N₁ N₂ O₁ O₂ hai hA hK1 hK2 hN hO
  obtain ⟨p, q, hd, hp, hq, hZ, hn₁, hn₂⟩ := locus3 hai hA
  rw [meet_K0 hd hZ hp hq hK1 hK2]
  constructor
  · intro hlt
    refine meet_solves hd one_or neg_or (d_one B E) (dZ_neg E Δ) hZ (.base (by simp)) (.base (by simp))
      (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp))
      (.base (by simp)) hN hO ?_
    rw [cond_eq hn₂, pos_div_iff hn₂]
    rw [div_lt_iff₀ (by positivity)] at hlt
    nlinarith
  · intro K H K' H' hc hc' hlt
    obtain ⟨X, Y, rfl, rfl, hX, hY, hl, dK, dH⟩ :=
      meet_cut hd (sq_one one_or) (sq_one neg_or) hZ ((d_one B E) ▸ (dZ_neg E Δ) ▸ hc)
    obtain ⟨X', Y', rfl, rfl, hX', hY', hl', dK', dH'⟩ :=
      meet_cut hd (sq_one one_or) (sq_one neg_or) hZ ((d_one B E) ▸ (dZ_neg E Δ) ▸ hc')
    rw [dK, dK'] at hlt
    rw [dK, dH, dK', dH']
    have hXX : X < X' := by nlinarith
    have hpX : 0 < p - X := by nlinarith
    have hpX' : 0 < p - X' := by nlinarith
    have key : ((-Y) * X' - (-Y') * X) * ((p - X) * (p - X')) = q * X * X' * (X - X') := by
      linear_combination (-X' * (p - X')) * hl + (X * (p - X)) * hl'
    have hP : 0 < (p - X) * (p - X') := mul_pos hpX hpX'
    have hR : q * X * X' * (X - X') < 0 := by
      have : 0 < q * (X * X') := mul_pos hq (by nlinarith)
      nlinarith
    have hneg : (-Y) * X' - (-Y') * X < 0 := by
      by_contra hc; push Not at hc
      have := mul_nonneg hc hP.le
      linarith
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_pos hn₁ hn₂]

/-- **apollonius-cutting-off-of-a-ratio-i-3-2d** (Lib. I, Locus 3, Case 2).
"It is evident that the given ratio must be greater than the ratio ZK to KE."
If a line through `Z` cuts from `EB`, `EΓ` segments in the ratio `r`, then `r > ZK : KE`. -/
def c48 : Prop :=
  ∀ E B Δ Z K₀ : Pt, ∀ r : ℝ, AffineIndependent ℝ ![E, B, Δ] → InAng E (B - E) (Δ - E) Z →
    K₀ ∈ line[ℝ, E, B] → line[ℝ, Z, K₀] ∥ line[ℝ, E, Δ] → 0 < r → Sol3 E (B - E) (E - Δ) Z r →
    dist Z K₀ / dist K₀ E < r

theorem c48_true : c48 := by
  intro E B Δ Z K₀ r hai hA hK1 hK2 hr hs
  obtain ⟨p, q, hd, hp, hq, hZ, hn₁, hn₂⟩ := locus3 hai hA
  rw [meet_K0 hd hZ hp hq hK1 hK2]
  have := (meet_sol_iff hd one_or neg_or (d_one B E) (dZ_neg E Δ) hZ hr (hcn_of hn₂)).1 hs
  rw [cond_eq hn₂, pos_div_iff hn₂] at this
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- **apollonius-cutting-off-of-a-ratio-i-3-3** (Lib. I, Locus 3, Case 3).
"Now let the straight line be drawn as HΘ according to the third mode, cutting off from BE, EΔ a ratio equal to the
given ratio ... The ratio is not limited, since KE may be equal to KΘ, or greater, or less ... I say that HΘ alone
solves the problem ... It is evident also that lines nearer the point E, along the straight line ΓΔ, cut off smaller
ratios than those cut off by lines more remote from it."
For every given ratio a constructible line through `Z` cuts from `EB`, `EΔ` segments in that ratio (the one on `ΓΔ`
to the one on `AB`), and only that line; and those whose point on `ΓΔ` is nearer `E` cut off smaller ratios. -/
def c49 : Prop :=
  ∀ E B Δ Z N₁ N₂ O₁ O₂ : Pt, AffineIndependent ℝ ![E, B, Δ] → InAng E (B - E) (Δ - E) Z →
    N₁ ≠ N₂ → O₁ ≠ O₂ →
    Solves3 {E, B, Δ, Z, N₁, N₂, O₁, O₂} E (B - E) (Δ - E) Z (dist N₁ N₂ / dist O₁ O₂) ∧
    NearHSmaller E (B - E) (Δ - E) Z

theorem c49_true : c49 := by
  intro E B Δ Z N₁ N₂ O₁ O₂ hai hA hN hO
  obtain ⟨p, q, hd, hp, hq, hZ, hn₁, hn₂⟩ := locus3 hai hA
  have hr : 0 < dist N₁ N₂ / dist O₁ O₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hO)
  constructor
  · refine meet_solves hd one_or one_or (d_one B E) (d_one Δ E) hZ (.base (by simp)) (.base (by simp))
      (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp))
      (.base (by simp)) hN hO ?_
    rw [cond_eq hn₂, pos_div_iff hn₂]
    have := mul_pos (mul_pos hr hp) hn₁
    nlinarith [mul_pos hq hn₂]
  · intro K H K' H' hc hc' hlt
    obtain ⟨X, Y, rfl, rfl, hX, hY, hl, dK, dH⟩ :=
      meet_cut hd (sq_one one_or) (sq_one one_or) hZ ((d_one B E) ▸ (d_one Δ E) ▸ hc)
    obtain ⟨X', Y', rfl, rfl, hX', hY', hl', dK', dH'⟩ :=
      meet_cut hd (sq_one one_or) (sq_one one_or) hZ ((d_one B E) ▸ (d_one Δ E) ▸ hc')
    rw [dH, dH'] at hlt
    rw [dK, dH, dK', dH']
    have hYY : Y < Y' := by nlinarith
    have key : p * (Y * X' - Y' * X) = X * X' * (Y - Y') := by linear_combination X' * hl - X * hl'
    have hneg : Y * X' - Y' * X < 0 := by
      have : X * X' * (Y - Y') < 0 := by
        have : 0 < X * X' := by nlinarith
        nlinarith
      by_contra hc; push Not at hc
      have := mul_nonneg hp.le hc
      linarith
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_pos hn₁ hn₂]

/-- **apollonius-cutting-off-of-a-ratio-i-3-dior** (Lib. I, Locus 3, summary).
"The given ratio will be either less than the ratio ZK to KE, or greater, or equal. If it is less than ZK to KE,
the problem is composed in two modes, the first and the third, not in the second ... If it is greater than ZK to KE,
the problem is composed in two modes, the second and the third, not in the first ... If the given ratio is equal to
ZK to KE, it is composed in one mode only, the third: not in the first ... nor in the second."
With `ρ = ZK : KE`: if `r < ρ` the first and third cases have a line, the second none; if `r > ρ` the second and
third, the first none; if `r = ρ` only the third. -/
def c50 : Prop :=
  ∀ E B Δ Z K₀ : Pt, ∀ r : ℝ, AffineIndependent ℝ ![E, B, Δ] → InAng E (B - E) (Δ - E) Z →
    K₀ ∈ line[ℝ, E, B] → line[ℝ, Z, K₀] ∥ line[ℝ, E, Δ] → 0 < r →
    (r < dist Z K₀ / dist K₀ E → Sol3 E (E - B) (Δ - E) Z r ∧ ¬ Sol3 E (B - E) (E - Δ) Z r ∧
      Sol3 E (B - E) (Δ - E) Z r) ∧
    (dist Z K₀ / dist K₀ E < r → ¬ Sol3 E (E - B) (Δ - E) Z r ∧ Sol3 E (B - E) (E - Δ) Z r ∧
      Sol3 E (B - E) (Δ - E) Z r) ∧
    (r = dist Z K₀ / dist K₀ E → ¬ Sol3 E (E - B) (Δ - E) Z r ∧ ¬ Sol3 E (B - E) (E - Δ) Z r ∧
      Sol3 E (B - E) (Δ - E) Z r)

theorem c50_true : c50 := by
  intro E B Δ Z K₀ r hai hA hK1 hK2 hr
  obtain ⟨p, q, hd, hp, hq, hZ, hn₁, hn₂⟩ := locus3 hai hA
  rw [meet_K0 hd hZ hp hq hK1 hK2,
    meet_sol_iff hd neg_or one_or (d_neg B E) (d_one Δ E) hZ hr (hcn_of hn₂),
    meet_sol_iff hd one_or neg_or (d_one B E) (dZ_neg E Δ) hZ hr (hcn_of hn₂),
    meet_sol_iff hd one_or one_or (d_one B E) (d_one Δ E) hZ hr (hcn_of hn₂),
    cond_eq hn₂, cond_eq hn₂, cond_eq hn₂, pos_div_iff hn₂, pos_div_iff hn₂, pos_div_iff hn₂]
  have hpn : 0 < p * ‖B - E‖ := mul_pos hp hn₁
  have h3 : 0 < r * p * ‖B - E‖ := by positivity
  have h4 : 0 < q * ‖Δ - E‖ := mul_pos hq hn₂
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [lt_div_iff₀ hpn] at h
    exact ⟨by nlinarith, by intro h'; nlinarith, by nlinarith⟩
  · rw [div_lt_iff₀ hpn] at h
    exact ⟨by intro h'; nlinarith, by nlinarith, by nlinarith⟩
  · rw [eq_div_iff hpn.ne'] at h
    exact ⟨by intro h'; nlinarith, by intro h'; nlinarith, by nlinarith⟩


/-! ## Archimedes, *On Touching Circles* (Thābit ibn Qurra's Arabic) -/

namespace Hb

lemma tri_real {t L c : ℝ} (hL : 0 < L) (hc : 0 < c) (hlt : c < L) (k : (2 * t - 1) * L = c) :
    1 / 2 < t ∧ t < 1 := by
  constructor <;> nlinarith

/-- The broken-chord computation, with the centre at the origin: `A, B, C, D` on the circle of square radius `r`,
`DA = DB`, `C`, `D` on the same side of `AB`. -/
lemma chord_real (a0 a1 b0 b1 c0 c1 d0 d1 r : ℝ) (ha : a0 ^ 2 + a1 ^ 2 = r) (hb : b0 ^ 2 + b1 ^ 2 = r)
    (hc : c0 ^ 2 + c1 ^ 2 = r) (hd : d0 ^ 2 + d1 ^ 2 = r) (hdu : d0 * (a0 - b0) + d1 * (a1 - b1) = 0)
    (hside : 0 < ((c0 - a0) * (b1 - a1) - (c1 - a1) * (b0 - a0)) * ((d0 - a0) * (b1 - a1) - (d1 - a1) * (b0 - a0)))
    (hab : 0 < (b0 - a0) ^ 2 + (b1 - a1) ^ 2) (hda : 0 < (d0 - a0) ^ 2 + (d1 - a1) ^ 2) :
    0 < d0 * (c0 - a0) + d1 * (c1 - a1) ∧
      4 * (d0 * (c0 - a0) + d1 * (c1 - a1)) ^ 2 =
        ((c0 - a0) ^ 2 + (c1 - a1) ^ 2) * ((c0 - b0) ^ 2 + (c1 - b1) ^ 2) := by
  set X := (b0 - a0) ^ 2 + (b1 - a1) ^ 2 with hX
  set P := (b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0) with hP
  set Q := (b0 - a0) * (d1 - a1) - (b1 - a1) * (d0 - a0) with hQ
  set T := (b0 - a0) * d1 - (b1 - a1) * d0 with hT
  set s := d0 * (c0 - a0) + d1 * (c1 - a1) with hs
  set t := d0 * (d0 - a0) + d1 * (d1 - a1) with ht
  have e1 : X * s = P * T := by
    simp only [hX, hP, hT, hs]
    linear_combination (-((b0 - a0) * (c0 - a0) + (b1 - a1) * (c1 - a1))) * hdu
  have e2 : X * t = Q * T := by
    simp only [hX, hQ, hT, ht]
    linear_combination (-((b0 - a0) * (d0 - a0) + (b1 - a1) * (d1 - a1))) * hdu
  have ht2 : 2 * t = (d0 - a0) ^ 2 + (d1 - a1) ^ 2 := by simp only [ht]; linear_combination hd - ha
  have htp : 0 < t := by linarith
  have hPQ : 0 < P * Q := by
    have : P * Q = ((c0 - a0) * (b1 - a1) - (c1 - a1) * (b0 - a0)) * ((d0 - a0) * (b1 - a1) - (d1 - a1) * (b0 - a0)) := by
      simp only [hP, hQ]; ring
    rw [this]; exact hside
  have hQT : 0 < Q * T := by rw [← e2]; exact mul_pos hab htp
  have hT0 : T ≠ 0 := by intro h0; rw [h0, mul_zero] at hQT; exact lt_irrefl _ hQT
  have hT2p : 0 < T ^ 2 := lt_of_le_of_ne (sq_nonneg T) (Ne.symm (pow_ne_zero 2 hT0))
  have hspos : 0 < s := by
    by_contra hc
    push Not at hc
    have h1 : P * T ≤ 0 := by rw [← e1]; exact mul_nonpos_of_nonneg_of_nonpos hab.le hc
    have h4 : 0 < (P * Q) * T ^ 2 := mul_pos hPQ hT2p
    nlinarith
  refine ⟨hspos, ?_⟩
  have hTX : T ^ 2 = X * r := by
    simp only [hT, hX]
    linear_combination (-(d0 * (a0 - b0) + d1 * (a1 - b1))) * hdu + ((b0 - a0) ^ 2 + (b1 - a1) ^ 2) * hd
  have area : 4 * r * P ^ 2 = X * ((c0 - a0) ^ 2 + (c1 - a1) ^ 2) * ((c0 - b0) ^ 2 + (c1 - b1) ^ 2) := by
    simp only [hX, hP]
    linear_combination (-a0^2*b0^2 + 2*a0^2*b0*c0 - a0^2*b1^2 + 2*a0^2*b1*c1 - a0^2*c0^2 - a0^2*c1^2 + 2*a0*b0^3 - 2*a0*b0^2*c0 + 2*a0*b0*b1^2 - 4*a0*b0*b1*c1 - 2*a0*b0*c0^2 + 2*a0*b0*c1^2 + 2*a0*b1^2*c0 - 4*a0*b1*c0*c1 + 2*a0*c0^3 + 2*a0*c0*c1^2 - a1^2*b0^2 + 2*a1^2*b0*c0 - a1^2*b1^2 + 2*a1^2*b1*c1 - a1^2*c0^2 - a1^2*c1^2 + 2*a1*b0^2*b1 + 2*a1*b0^2*c1 - 4*a1*b0*b1*c0 - 4*a1*b0*c0*c1 + 2*a1*b1^3 - 2*a1*b1^2*c1 + 2*a1*b1*c0^2 - 2*a1*b1*c1^2 + 2*a1*c0^2*c1 + 2*a1*c1^3 - b0^4 - 2*b0^3*c0 - 2*b0^2*b1^2 + 2*b0^2*b1*c1 + 6*b0^2*c0^2 - 2*b0^2*c1^2 - b0^2*r - 2*b0*b1^2*c0 + 8*b0*b1*c0*c1 - 2*b0*c0^3 - 2*b0*c0*c1^2 + 2*b0*c0*r - b1^4 + 2*b1^3*c1 - 2*b1^2*c0^2 - 2*b1^2*c1^2 + 3*b1^2*r + 2*b1*c0^2*c1 + 2*b1*c1^3 - 6*b1*c1*r - c0^4 - 2*c0^2*c1^2 - c0^2*r - c1^4 + 3*c1^2*r) * ha + (-4*a0*a1*b0*c1 - 4*a0*a1*b1*c0 + 8*a0*a1*c0*c1 + 2*a0*b0^2*c0 - 2*a0*b0*c0^2 + 2*a0*b0*c1^2 + 2*a0*b0*r + 2*a0*b1^2*c0 - 4*a0*b1*c0*c1 - 2*a0*c0^3 - 2*a0*c0*c1^2 + 4*a1^2*b0*c0 - 4*a1^2*b1*c1 - 8*a1^2*c0^2 + 4*a1^2*r + 2*a1*b0^2*c1 - 4*a1*b0*c0*c1 + 2*a1*b1^2*c1 + 2*a1*b1*c0^2 - 2*a1*b1*c1^2 + 2*a1*b1*r + 2*a1*c0^2*c1 + 2*a1*c1^3 - 4*a1*c1*r - b0^2*c0^2 - b0^2*c1^2 - b0^2*r + 2*b0*c0^3 + 2*b0*c0*c1^2 - 2*b0*c0*r - b1^2*c0^2 - b1^2*c1^2 - b1^2*r + 2*b1*c0^2*c1 + 2*b1*c1^3 + 2*b1*c1*r - c0^4 - 2*c0^2*c1^2 + 5*c0^2*r - c1^4 + c1^2*r - 2*r^2) * hb + (8*a0*a1*b0*b1 - 4*a0*a1*b0*c1 - 4*a0*a1*b1*c0 - 4*a0*b0*b1*c1 + 2*a0*b0*c0^2 + 2*a0*b0*c1^2 - 2*a0*b0*r + 4*a0*b1^2*c0 + 4*a1^2*b0*c0 + 8*a1^2*b1^2 - 4*a1^2*b1*c1 - 4*a1^2*r - 4*a1*b0*b1*c0 - 4*a1*b1^2*c1 + 2*a1*b1*c0^2 + 2*a1*b1*c1^2 - 2*a1*b1*r + 4*a1*c1*r - 4*b1^2*r + 4*b1*c1*r - 2*c0^2*r - 2*c1^2*r + 2*r^2) * hc
  have key : X ^ 2 * (4 * s ^ 2 - ((c0 - a0) ^ 2 + (c1 - a1) ^ 2) * ((c0 - b0) ^ 2 + (c1 - b1) ^ 2)) = 0 := by
    linear_combination 4 * (X * s + P * T) * e1 + 4 * P ^ 2 * hTX + X * area
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hab.ne'
  have := (mul_eq_zero.1 key).resolve_left hX2
  linarith

end Hb

/-- `archimedes-on-touching-circles-p17`: For a circle with centre O and diameter BC, D on BC produced beyond C, E on the circle with OE perpendicular to ED (DE touching), and Z the foot of the perpendicular from E on BC: BD : DC = BZ : ZC. -/
def c26 : Prop :=
  ∀ O B C D E Z : Pt, B ≠ C → O = midpoint ℝ B C → Sbtw ℝ B C D → dist E O = dist B O →
    inner ℝ (E - O) (D - E) = 0 → Z ∈ line[ℝ, B, C] → inner ℝ (E - Z) (C - B) = 0 →
    dist B D / dist D C = dist B Z / dist Z C

theorem c26_true : c26 := by
  intro O B C D E Z hBC hO hS hE ht hZ hp
  obtain ⟨⟨μ, ⟨hμ0, hμ1⟩, hC⟩, hCB, hCD⟩ := hS
  obtain ⟨ζ, rfl⟩ := mem_line_iff.1 hZ
  subst hO
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hC
  subst hC
  have hμ0' : μ ≠ 0 := by rintro rfl; apply hCB; simp
  have hμ1' : μ ≠ 1 := by rintro rfl; apply hCD; simp
  have hμp : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμ0')
  have hμl : μ < 1 := lt_of_le_of_ne hμ1 hμ1'
  have hDB : B ≠ D := by rintro rfl; apply hCB; simp
  have hW := nsq_pos hDB
  have h1 := congrArg (· ^ 2) hE
  simp only [dist_sq2] at h1
  rw [inner2] at ht hp
  simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul] at h1 ht hp
  have key : μ ^ 2 * ((D 0 - B 0) ^ 2 + (D 1 - B 1) ^ 2) * (ζ * (2 - μ) - 1) = 0 := by
    linear_combination 2 * μ * h1 + 2 * μ * ht - (2 - μ) * hp
  have hζ : ζ * (2 - μ) = 1 := by
    have := (mul_eq_zero.1 key).resolve_left (by positivity)
    linarith
  have h2μ : 0 < 2 - μ := by linarith
  have hζ0 : 0 < ζ := by
    by_contra h; push Not at h; nlinarith [mul_nonneg (neg_nonneg.2 h) h2μ.le]
  have hζ1 : ζ < 1 := by nlinarith [mul_pos hζ0 (show 0 < 1 - μ by linarith)]
  have hn : 0 < ‖D - B‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hDB))
  have e1 : dist B D = ‖D - B‖ := by rw [dist_comm, dist_eq_norm]
  have e2 : dist D (μ • (D - B) + B) = (1 - μ) * ‖D - B‖ := by
    rw [dist_eq_norm, show D - (μ • (D - B) + B) = (1 - μ) • (D - B) by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have e3 : dist B (B + ζ • (μ • (D - B) + B - B)) = ζ * μ * ‖D - B‖ := by
    rw [dist_comm, dist_eq_norm, show B + ζ • (μ • (D - B) + B - B) - B = (ζ * μ) • (D - B) by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have e4 : dist (B + ζ • (μ • (D - B) + B - B)) (μ • (D - B) + B) = (1 - ζ) * μ * ‖D - B‖ := by
    rw [dist_comm, dist_eq_norm,
      show μ • (D - B) + B - (B + ζ • (μ • (D - B) + B - B)) = ((1 - ζ) * μ) • (D - B) by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith) hμp)]
  rw [e1, e2, e3, e4, div_eq_div_iff (mul_pos (by linarith) hn).ne'
    (mul_pos (mul_pos (by linarith) hμp) hn).ne']
  linear_combination (-(μ * ‖D - B‖ ^ 2)) * hζ

/-- `archimedes-on-touching-circles-p18`: If A, B, C lie on a circle with centre O, D is on the circle with DA = DB and on the same side of AB as C, CB < AC, and E is the foot of the perpendicular from D on line AC, then AE = EC + CB. -/
def c27 : Prop :=
  ∀ O A B C D E : Pt, A ≠ B → dist A O = dist B O → dist C O = dist B O → dist D O = dist B O →
    line[ℝ, A, B].SSameSide C D → dist D A = dist D B → dist C B < dist A C →
    E ∈ line[ℝ, A, C] → inner ℝ (D - E) (C - A) = 0 → dist A E = dist E C + dist C B

theorem c27_true : c27 := by
  intro O A B C D E hAB hA hC hD hS hDAB hlt hE hperp
  have sA := congrArg (· ^ 2) hA
  have sC := congrArg (· ^ 2) hC
  have sD := congrArg (· ^ 2) hD
  have sDAB := congrArg (· ^ 2) hDAB
  simp only [dist_sq2] at sA sC sD sDAB
  have hside := BookI.Prop39to42Aux.sameSide_cross hAB hS
  simp only [BookI.Prop39to42Aux.cross, PiLp.sub_apply] at hside
  have hDA : A ≠ D := by rintro rfl; exact hS.2.2 (left_mem_affineSpan_pair ℝ _ _)
  have hCA : A ≠ C := by rintro rfl; exact hS.2.1 (left_mem_affineSpan_pair ℝ _ _)
  have hCB : C ≠ B := by rintro rfl; exact hS.2.1 (right_mem_affineSpan_pair ℝ _ _)
  obtain ⟨hs, h4⟩ := Hb.chord_real (A 0 - O 0) (A 1 - O 1) (B 0 - O 0) (B 1 - O 1) (C 0 - O 0) (C 1 - O 1)
    (D 0 - O 0) (D 1 - O 1) ((B 0 - O 0) ^ 2 + (B 1 - O 1) ^ 2) sA rfl sC sD
    (by linear_combination (1 / 2) * sA - (1 / 2) * sDAB) (by convert hside using 1; ring)
    (by convert nsq_pos hAB using 1; ring) (by convert nsq_pos hDA using 1; ring)
  set s := (D 0 - O 0) * (C 0 - O 0 - (A 0 - O 0)) + (D 1 - O 1) * (C 1 - O 1 - (A 1 - O 1)) with hsdef
  have hL : 0 < dist A C := dist_pos.2 hCA
  have hCBp : 0 < dist C B := dist_pos.2 hCB
  have hAC2 := dist_sq2 A C
  have hCB2 := dist_sq2 C B
  have h2s : 2 * s = dist A C * dist C B := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow (dist A C) (dist C B), hAC2, hCB2]
    linear_combination h4
  obtain ⟨t, rfl⟩ := mem_line_iff.1 hE
  rw [inner2] at hperp
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hperp
  have k1 : (2 * t - 1) * dist A C ^ 2 = 2 * s := by
    rw [hAC2, hsdef]; linear_combination (-2) * hperp + sA - sC
  have k2 : (2 * t - 1) * dist A C = dist C B := by
    have : dist A C * ((2 * t - 1) * dist A C - dist C B) = 0 := by linear_combination k1 + h2s
    have := (mul_eq_zero.1 this).resolve_left hL.ne'
    linarith
  obtain ⟨ht1, ht2⟩ := Hb.tri_real hL hCBp hlt k2
  have hn : ‖C - A‖ = dist A C := by rw [dist_comm, dist_eq_norm]
  rw [Hb.dist_add_smul, hn, abs_of_pos (by linarith), dist_eq_norm (A + t • (C - A)) C,
    show A + t • (C - A) - C = (t - 1) • (C - A) by module, norm_smul, Real.norm_eq_abs, hn,
    abs_of_neg (by linarith)]
  linarith

/-! ## The *Stomachion* (Arabic) -/

/-- **archimedes-stomachion-ar-ec-d** (Suter 1899 p. 495).
"... the triangle GNC is a quarter of DZG, because, if we produce EC, it meets the point D ..."
In the square `ABGD` (vertices in order) with `E` the midpoint of `BG`, `Z` on `AD` with `EZ ⊥ BG`, and `C` the
midpoint of `ZG`: `EC` produced passes through `D` (`C` lies between `E` and `D`). -/
def c30 : Prop :=
  ∀ A B G D E Z C : Pt, A ≠ B → dist A B = dist B G → inner ℝ (A - B) (G - B) = 0 → D = A + G - B →
    E = midpoint ℝ B G → Z ∈ line[ℝ, A, D] → inner ℝ (Z - E) (G - B) = 0 → C = midpoint ℝ Z G →
    Sbtw ℝ E C D

theorem c30_true : c30 := by
  intro A B G D E Z C hAB hsq hperp hD hE hZ hZE hC
  obtain ⟨l, rfl⟩ := mem_line_iff.1 hZ
  subst hD hE hC
  have hn := congrArg (· ^ 2) hsq
  simp only [dist_sq2] at hn
  have hA := nsq_pos hAB
  rw [inner2] at hperp hZE
  simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul] at hperp hZE
  have hl : (l - 1 / 2) * ((G 0 - B 0) ^ 2 + (G 1 - B 1) ^ 2) = 0 := by linear_combination hZE - hperp
  have hu : 0 < (G 0 - B 0) ^ 2 + (G 1 - B 1) ^ 2 := by nlinarith
  have hl' : l = 1 / 2 := by have := (mul_eq_zero.1 hl).resolve_right hu.ne'; linarith
  subst hl'
  have hED : midpoint ℝ B G ≠ A + G - B := by
    intro h
    have e0 := congrArg (fun v : Pt => v 0) h
    have e1 := congrArg (fun v : Pt => v 1) h
    simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul] at e0 e1
    nlinarith
  convert sbtw_midpoint_of_ne ℝ hED using 1
  apply ext2 <;> simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul] <;> ring


namespace Hb

open MeasureTheory

/-- The point with coordinates `x`, `y` along `BG`, `BA`. -/
noncomputable def sp (B G A : Pt) (x y : ℝ) : Pt := B + x • (G - B) + y • (A - B)

/-- The piece `P` stands in a rational ratio to the figure `S`. -/
def RatTo (S P : Set Pt) : Prop := ∃ q : ℚ, area P = q * area S

lemma coords {B G A : Pt} (hδ : det2 (G - B) (A - B) ≠ 0) (P : Pt) : ∃ p q : ℝ, P = sp B G A p q := by
  obtain ⟨δ, hd⟩ : ∃ δ, δ = det2 (G - B) (A - B) := ⟨_, rfl⟩
  rw [← hd] at hδ
  refine ⟨det2 (P - B) (A - B) / δ, det2 (G - B) (P - B) / δ, ?_⟩
  have k : ∀ i : Fin 2, (P i - B i) * δ =
      det2 (P - B) (A - B) * (G i - B i) + det2 (G - B) (P - B) * (A i - B i) := by
    intro i; fin_cases i <;> simp [hd, det2] <;> ring
  apply ext2
  · simp only [sp, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_assoc, ← add_div, ← k 0]
    field_simp; ring
  · simp only [sp, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_assoc, ← add_div, ← k 1]
    field_simp; ring

lemma line_eq {B G A X Y P : Pt} (hδ : det2 (G - B) (A - B) ≠ 0) {xX yX xY yY p q : ℝ}
    (hX : X = sp B G A xX yX) (hY : Y = sp B G A xY yY) (hP : P = sp B G A p q) (h : P ∈ line[ℝ, X, Y]) :
    (xY - xX) * (q - yX) - (yY - yX) * (p - xX) = 0 := by
  obtain ⟨r, hr⟩ := mem_line_iff.1 h
  have h0 : det2 (Y - X) (P - X) = 0 := by rw [hr]; simp [det2]; ring
  have : det2 (Y - X) (P - X) = ((xY - xX) * (q - yX) - (yY - yX) * (p - xX)) * det2 (G - B) (A - B) := by
    rw [hX, hY, hP]; simp [sp, det2]; ring
  rw [this] at h0
  exact (mul_eq_zero.1 h0).resolve_right hδ

lemma perp_eq {B G A P Q R S : Pt} {xP yP xQ yQ xR yR xS yS : ℝ}
    (huv : inner ℝ (A - B) (G - B) = 0) (hn : dist A B = dist B G) (hAB : A ≠ B)
    (hP : P = sp B G A xP yP) (hQ : Q = sp B G A xQ yQ) (hR : R = sp B G A xR yR) (hS : S = sp B G A xS yS)
    (h : inner ℝ (P - Q) (R - S) = 0) :
    (xP - xQ) * (xR - xS) + (yP - yQ) * (yR - yS) = 0 := by
  have hn2 := congrArg (· ^ 2) hn
  simp only [dist_sq2] at hn2
  rw [inner2] at huv h
  have hv := nsq_pos hAB
  rw [hP, hQ, hR, hS] at h
  simp only [sp, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h huv
  have key : ((xP - xQ) * (xR - xS) + (yP - yQ) * (yR - yS)) * ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) = 0 := by
    linear_combination h - ((xP - xQ) * (yR - yS) + (yP - yQ) * (xR - xS)) * huv +
      (xP - xQ) * (xR - xS) * hn2
  exact (mul_eq_zero.1 key).resolve_right (by
    have : 0 < (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by convert hv using 1; ring
    exact this.ne')

lemma mid_eq {B G A X Y : Pt} {x y x' y' : ℝ} (hX : X = sp B G A x y) (hY : Y = sp B G A x' y') :
    midpoint ℝ X Y = sp B G A ((x + x') / 2) ((y + y') / 2) := by
  subst hX hY
  apply ext2 <;> simp only [sp, midpoint_eq_smul_add, invOf_eq_inv, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul] <;> ring

lemma tri_area {B G A P₁ P₂ P₃ : Pt} {x₁ y₁ x₂ y₂ x₃ y₃ κ : ℝ} (hδ : det2 (G - B) (A - B) ≠ 0)
    (h₁ : P₁ = sp B G A x₁ y₁) (h₂ : P₂ = sp B G A x₂ y₂) (h₃ : P₃ = sp B G A x₃ y₃)
    (hk : (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁) = κ) (hκ : κ ≠ 0) :
    area (convexHull ℝ {P₁, P₂, P₃}) = |κ| / 2 * |det2 (G - B) (A - B)| := by
  have e : det2 (P₂ - P₁) (P₃ - P₁) = κ * det2 (G - B) (A - B) := by
    rw [h₁, h₂, h₃, ← hk]; simp [sp, det2]; ring
  rw [area_tri (affInd_iff.2 (by rw [e]; exact mul_ne_zero hκ hδ)), e, abs_mul]; ring

lemma half_v {B G A P R X : Pt} {xP yP xR yR xX yX σ : ℝ}
    (hP : P = sp B G A xP yP) (hR : R = sp B G A xR yR) (hX : X = sp B G A xX yX)
    (h : 0 ≤ σ * ((xR - xP) * (yX - yP) - (yR - yP) * (xX - xP))) :
    0 ≤ (σ * det2 (G - B) (A - B)) * det2 (R - P) (X - P) := by
  have e : det2 (R - P) (X - P) = ((xR - xP) * (yX - yP) - (yR - yP) * (xX - xP)) * det2 (G - B) (A - B) := by
    rw [hP, hR, hX]; simp [sp, det2]; ring
  rw [e, show σ * det2 (G - B) (A - B) * (((xR - xP) * (yX - yP) - (yR - yP) * (xX - xP)) *
    det2 (G - B) (A - B)) = σ * ((xR - xP) * (yX - yP) - (yR - yP) * (xX - xP)) * det2 (G - B) (A - B) ^ 2
    by ring]
  exact mul_nonneg h (sq_nonneg _)

lemma hull3_half {c : ℝ} {w P a b d : Pt} (ha : 0 ≤ c * det2 w (a - P)) (hb : 0 ≤ c * det2 w (b - P))
    (hd : 0 ≤ c * det2 w (d - P)) : ∀ x ∈ convexHull ℝ {a, b, d}, 0 ≤ c * det2 w (x - P) := by
  intro x hx
  have hconv : Convex ℝ {x : Pt | 0 ≤ c * det2 w (x - P)} := by
    intro x hx y hy α β hα hβ hαβ
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    have e : c * det2 w (α • x + β • y - P) = α * (c * det2 w (x - P)) + β * (c * det2 w (y - P)) := by
      simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (c * (w 0 * P 1 - w 1 * P 0)) * hαβ
    rw [e]; exact add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)
  refine convexHull_min ?_ hconv hx
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl <;> assumption

lemma cpt3 (a b d : Pt) : IsCompact (convexHull ℝ ({a, b, d} : Set Pt)) :=
  (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

lemma area_split {s t : Set Pt} {P R : Pt} {c c' : ℝ} (hc : c ≠ 0) (hc' : c' = -c) (hPR : P ≠ R)
    (hs : IsCompact s) (ht : IsCompact t) (hs' : ∀ x ∈ s, 0 ≤ c * det2 (R - P) (x - P))
    (ht' : ∀ x ∈ t, 0 ≤ c' * det2 (R - P) (x - P)) : area (s ∪ t) = area s + area t := by
  have hsub : s ∩ t ⊆ (line[ℝ, P, R] : Set Pt) := by
    rintro x ⟨h1, h2⟩
    have a1 := hs' x h1
    have a2 := ht' x h2
    rw [hc', neg_mul] at a2
    have : c * det2 (R - P) (x - P) = 0 := by linarith
    exact (mem_line_det hPR).2 ((mul_eq_zero.1 this).resolve_left hc)
  have hne : line[ℝ, P, R] ≠ ⊤ := by
    intro h
    have hx : P + !₂[-(R 1 - P 1), R 0 - P 0] ∈ line[ℝ, P, R] := by rw [h]; trivial
    rw [mem_line_det hPR] at hx
    simp [det2] at hx
    have := nsq_pos hPR
    nlinarith
  have hline : volume (line[ℝ, P, R] : Set Pt) = 0 := Measure.addHaar_affineSubspace volume (line[ℝ, P, R]) hne
  unfold area
  rw [measure_union₀ ht.isClosed.measurableSet.nullMeasurableSet (measure_mono_null hsub hline),
    ENNReal.toReal_add hs.measure_lt_top.ne ht.measure_lt_top.ne]

end Hb

/-- **archimedes-stomachion-ar-construction** (Suter 1899 p. 494).
"We draw a square, let it be ABGD, bisect BG at E, erect EZ perpendicular to BG, draw the diagonals AG, BZ and ZG,
bisect BE likewise at H, and erect HT perpendicular to BE; then we lay the ruler at the point H and sight towards the
point A and draw HK, bisect AL at M and draw BM, so the rectangle AE is divided into seven parts. Then we bisect GD
at N, likewise ZG at C, draw EC, lay the ruler at the points B and C and draw CO, draw also CN, so the rectangle ZG
too is divided into seven parts, but otherwise than the first, and hence the whole square into fourteen parts."
For any square `ABGD` (vertices in order) and the points as constructed (as in `c29`): the construction's points
are constructible from the square (R6), and the fourteen pieces (the triangles GNC, ONC, EFQ, GCQ, EGQ, ZLF, KHT,
BKH, ALZ, ABM, BML, the quadrilaterals DOCZ, FQCZ and the pentagon LFEHT, each a union of triangles) fill the square
and have disjoint interiors. -/
def c28 : Prop :=
  ∀ A B G D E Z H T K L M N C O F Q : Pt,
    A ≠ B → dist A B = dist B G → inner ℝ (A - B) (G - B) = 0 → D = A + G - B →
    E = midpoint ℝ B G → Z ∈ line[ℝ, A, D] → inner ℝ (Z - E) (G - B) = 0 →
    H = midpoint ℝ B E → T ∈ line[ℝ, B, Z] → inner ℝ (T - H) (E - B) = 0 →
    K ∈ line[ℝ, H, A] → K ∈ line[ℝ, B, Z] → L ∈ line[ℝ, A, G] → L ∈ line[ℝ, B, Z] → M = midpoint ℝ A L →
    N = midpoint ℝ G D → C = midpoint ℝ Z G → O ∈ line[ℝ, B, C] → O ∈ line[ℝ, G, D] →
    F ∈ line[ℝ, A, G] → F ∈ line[ℝ, E, Z] → Q ∈ line[ℝ, E, C] → Q ∈ line[ℝ, A, G] →
    let P : Fin 14 → Set Pt :=
      ![convexHull ℝ {G, N, C}, convexHull ℝ {O, N, C}, convexHull ℝ {D, O, C} ∪ convexHull ℝ {D, C, Z},
        convexHull ℝ {E, F, Q}, convexHull ℝ {G, C, Q}, convexHull ℝ {E, G, Q},
        convexHull ℝ {F, Q, C} ∪ convexHull ℝ {F, C, Z}, convexHull ℝ {Z, L, F}, convexHull ℝ {K, H, T},
        convexHull ℝ {B, K, H}, convexHull ℝ {A, L, Z}, convexHull ℝ {A, B, M}, convexHull ℝ {B, M, L},
        convexHull ℝ {L, F, E} ∪ convexHull ℝ {L, E, H} ∪ convexHull ℝ {L, H, T}]
    (∀ X ∈ ({E, Z, H, T, K, L, M, N, C, O} : Set Pt), Constructible {A, B, G, D} X) ∧
    (⋃ i, P i) = convexHull ℝ {A, B, G, D} ∧ Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))

/-- **archimedes-stomachion-ar-rational** (Suter 1899 pp. 494-496).
"We draw a square ABGD, bisect BG at E, erect EZ perpendicular to BG, draw the diagonals AG, BZ and ZG, bisect BE
likewise at H and erect HT perpendicular to BE; then we lay the ruler at the point H, sight towards the point A and
draw HK, bisect AL at M and draw BM ... Then we bisect GD at N, likewise ZG at C, draw EC, lay the ruler at the
points B and C and draw CO, draw also CN ... We now prove that each of the fourteen parts stands in a rational ratio
to the whole square ..." (the parts named in the proof: the triangles GNC, ONC, EFQ, GCQ, EGQ, ZLF, KHT, BKH, ALZ,
ABM, BML, the quadrilaterals DOCZ, FQCZ and the pentagon LFEHT).
In any square `ABGD` (vertices in order), with the points as constructed (`T` on `BZ`, `K` where `HA` meets `BZ`,
`L` where `AG` meets `BZ`, `O` where `BC` meets `GD`, `F` where `AG` meets `EZ`, `Q` where `EC` meets `AG`), each of
the fourteen pieces has an area in a rational ratio to the square's. A quadrilateral or pentagon is its region, the
union of the triangles into which a diagonal (from `D`, `F`, `L`) cuts it. -/
def c29 : Prop :=
  ∀ A B G D E Z H T K L M N C O F Q : Pt,
    A ≠ B → dist A B = dist B G → inner ℝ (A - B) (G - B) = 0 → D = A + G - B →
    E = midpoint ℝ B G → Z ∈ line[ℝ, A, D] → inner ℝ (Z - E) (G - B) = 0 →
    H = midpoint ℝ B E → T ∈ line[ℝ, B, Z] → inner ℝ (T - H) (E - B) = 0 →
    K ∈ line[ℝ, H, A] → K ∈ line[ℝ, B, Z] → L ∈ line[ℝ, A, G] → L ∈ line[ℝ, B, Z] → M = midpoint ℝ A L →
    N = midpoint ℝ G D → C = midpoint ℝ Z G → O ∈ line[ℝ, B, C] → O ∈ line[ℝ, G, D] →
    F ∈ line[ℝ, A, G] → F ∈ line[ℝ, E, Z] → Q ∈ line[ℝ, E, C] → Q ∈ line[ℝ, A, G] →
    let S := convexHull ℝ {A, B, G, D}
    RatTo S (convexHull ℝ {G, N, C}) ∧ RatTo S (convexHull ℝ {O, N, C}) ∧
    RatTo S (convexHull ℝ {D, O, C} ∪ convexHull ℝ {D, C, Z}) ∧
    RatTo S (convexHull ℝ {E, F, Q}) ∧ RatTo S (convexHull ℝ {G, C, Q}) ∧ RatTo S (convexHull ℝ {E, G, Q}) ∧
    RatTo S (convexHull ℝ {F, Q, C} ∪ convexHull ℝ {F, C, Z}) ∧
    RatTo S (convexHull ℝ {Z, L, F}) ∧ RatTo S (convexHull ℝ {K, H, T}) ∧ RatTo S (convexHull ℝ {B, K, H}) ∧
    RatTo S (convexHull ℝ {A, L, Z}) ∧ RatTo S (convexHull ℝ {A, B, M}) ∧ RatTo S (convexHull ℝ {B, M, L}) ∧
    RatTo S (convexHull ℝ {L, F, E} ∪ convexHull ℝ {L, E, H} ∪ convexHull ℝ {L, H, T})

theorem c29_true : c29 := by
  intro A B G D E Z H T K L M N C O F Q hAB hn huv hD hE hZ1 hZ2 hH hT1 hT2 hK1 hK2 hL1 hL2 hM hN hC hO1 hO2
    hF1 hF2 hQ1 hQ2 S
  -- the square in coordinates
  have hn2 := congrArg (· ^ 2) hn
  simp only [dist_sq2] at hn2
  have huv' := huv
  rw [inner2] at huv'
  simp only [PiLp.sub_apply] at huv'
  have hv := nsq_pos hAB
  set δ := det2 (G - B) (A - B) with hδdef
  have hδ2 : δ ^ 2 = ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) ^ 2 := by
    simp only [hδdef, det2, PiLp.sub_apply]
    linear_combination (-((A 0 - B 0) * (G 0 - B 0) + (A 1 - B 1) * (G 1 - B 1))) * huv' -
      ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) * hn2
  have hδ : δ ≠ 0 := by
    intro h0; rw [h0] at hδ2
    have : 0 < ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) ^ 2 := by positivity
    nlinarith
  have hS : area S = |δ| := by
    simp only [S]
    rw [area_pgram (by rw [hD]; abel)]
    congr 1; rw [hD, hδdef]; simp [det2]; ring
  have pB : B = sp B G A 0 0 := by simp [sp]
  have pG : G = sp B G A 1 0 := by simp [sp]
  have pA : A = sp B G A 0 1 := by simp [sp]
  have pD : D = sp B G A 1 1 := by rw [hD]; apply ext2 <;> simp [sp] <;> ring
  have pE : E = sp B G A (1 / 2) 0 := by rw [hE, mid_eq pB pG]; norm_num
  obtain ⟨z1, z2, pZ⟩ := coords hδ Z
  have e1 := line_eq hδ pA pD pZ hZ1
  have e2 := perp_eq huv hn hAB pZ pE pG pB hZ2
  have pZ' : Z = sp B G A (1 / 2) 1 := by
    rw [pZ, show z1 = 1 / 2 by linarith only [e1, e2], show z2 = 1 by linarith only [e1, e2]]
  have pH : H = sp B G A (1 / 4) 0 := by rw [hH, mid_eq pB pE]; norm_num
  obtain ⟨t1, t2, pT⟩ := coords hδ T
  have e3 := line_eq hδ pB pZ' pT hT1
  have e4 := perp_eq huv hn hAB pT pH pE pB hT2
  have pT' : T = sp B G A (1 / 4) (1 / 2) := by
    rw [pT, show t1 = 1 / 4 by linarith only [e3, e4], show t2 = 1 / 2 by linarith only [e3, e4]]
  obtain ⟨k1, k2, pK⟩ := coords hδ K
  have e5 := line_eq hδ pH pA pK hK1
  have e6 := line_eq hδ pB pZ' pK hK2
  have pK' : K = sp B G A (1 / 6) (1 / 3) := by
    rw [pK, show k1 = 1 / 6 by linarith only [e5, e6], show k2 = 1 / 3 by linarith only [e5, e6]]
  obtain ⟨l1, l2, pL⟩ := coords hδ L
  have e7 := line_eq hδ pA pG pL hL1
  have e8 := line_eq hδ pB pZ' pL hL2
  have pL' : L = sp B G A (1 / 3) (2 / 3) := by
    rw [pL, show l1 = 1 / 3 by linarith only [e7, e8], show l2 = 2 / 3 by linarith only [e7, e8]]
  have pM : M = sp B G A (1 / 6) (5 / 6) := by rw [hM, mid_eq pA pL']; norm_num
  have pN : N = sp B G A 1 (1 / 2) := by rw [hN, mid_eq pG pD]; norm_num
  have pC : C = sp B G A (3 / 4) (1 / 2) := by rw [hC, mid_eq pZ' pG]; norm_num
  obtain ⟨o1, o2, pO⟩ := coords hδ O
  have e9 := line_eq hδ pB pC pO hO1
  have e10 := line_eq hδ pG pD pO hO2
  have pO' : O = sp B G A 1 (2 / 3) := by
    rw [pO, show o1 = 1 by linarith only [e9, e10], show o2 = 2 / 3 by linarith only [e9, e10]]
  obtain ⟨f1, f2, pF⟩ := coords hδ F
  have e11 := line_eq hδ pA pG pF hF1
  have e12 := line_eq hδ pE pZ' pF hF2
  have pF' : F = sp B G A (1 / 2) (1 / 2) := by
    rw [pF, show f1 = 1 / 2 by linarith only [e11, e12], show f2 = 1 / 2 by linarith only [e11, e12]]
  obtain ⟨q1, q2, pQ⟩ := coords hδ Q
  have e13 := line_eq hδ pE pC pQ hQ1
  have e14 := line_eq hδ pA pG pQ hQ2
  have pQ' : Q = sp B G A (2 / 3) (1 / 3) := by
    rw [pQ, show q1 = 2 / 3 by linarith only [e13, e14], show q2 = 1 / 3 by linarith only [e13, e14]]
  -- areas
  have tri : ∀ {P₁ P₂ P₃ : Pt} {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ} (κ : ℚ), P₁ = sp B G A x₁ y₁ → P₂ = sp B G A x₂ y₂ →
      P₃ = sp B G A x₃ y₃ → (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁) = κ → (κ : ℝ) ≠ 0 →
      area (convexHull ℝ {P₁, P₂, P₃}) = ((|κ| / 2 : ℚ) : ℝ) * area S := by
    intro P₁ P₂ P₃ x₁ y₁ x₂ y₂ x₃ y₃ κ h₁ h₂ h₃ hk hκ
    rw [tri_area hδ h₁ h₂ h₃ hk hκ, hS]; push_cast; ring
  have rat1 : ∀ {P₁ P₂ P₃ : Pt} {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ} (κ : ℚ), P₁ = sp B G A x₁ y₁ → P₂ = sp B G A x₂ y₂ →
      P₃ = sp B G A x₃ y₃ → (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁) = κ → (κ : ℝ) ≠ 0 →
      RatTo S (convexHull ℝ {P₁, P₂, P₃}) := by
    intro P₁ P₂ P₃ x₁ y₁ x₂ y₂ x₃ y₃ κ h₁ h₂ h₃ hk hκ
    exact ⟨_, tri κ h₁ h₂ h₃ hk hκ⟩
  have hPR : ∀ {P R : Pt} {xP yP xR yR : ℝ}, P = sp B G A xP yP → R = sp B G A xR yR → xP ≠ xR → P ≠ R := by
    intro P R xP yP xR yR h1 h2 hx he
    rw [h1, h2] at he
    have := congrArg (fun v => det2 (v - B) (A - B)) he
    simp only [sp, det2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at this
    apply hx
    have h' : (xP - xR) * δ = 0 := by simp only [hδdef, det2, PiLp.sub_apply]; linear_combination this
    have := (mul_eq_zero.1 h').resolve_right hδ
    linarith
  refine ⟨rat1 (1 / 8) pG pN pC (by norm_num) (by norm_num), rat1 (-1 / 24) pO' pN pC (by norm_num) (by norm_num),
    ?_, rat1 (-1 / 12) pE pF' pQ' (by norm_num) (by norm_num), rat1 (1 / 12) pG pC pQ' (by norm_num) (by norm_num),
    rat1 (1 / 6) pE pG pQ' (by norm_num) (by norm_num), ?_,
    rat1 (1 / 12) pZ' pL' pF' (by norm_num) (by norm_num), rat1 (1 / 24) pK' pH pT' (by norm_num) (by norm_num),
    rat1 (-1 / 12) pB pK' pH (by norm_num) (by norm_num), rat1 (1 / 6) pA pL' pZ' (by norm_num) (by norm_num),
    rat1 (1 / 6) pA pB pM (by norm_num) (by norm_num), rat1 (-1 / 6) pB pM pL' (by norm_num) (by norm_num), ?_⟩
  · -- DOCZ
    refine ⟨(|(-1 / 12 : ℚ)| / 2 + |(-1 / 4 : ℚ)| / 2), ?_⟩
    rw [area_split (P := D) (R := C) (c := 1 * δ) (c' := -1 * δ) (by simpa using hδ) (by ring)
      (hPR pD pC (by norm_num)) (cpt3 _ _ _) (cpt3 _ _ _)
      (hull3_half (half_v pD pC pD (by norm_num)) (half_v pD pC pO' (by norm_num)) (half_v pD pC pC (by norm_num)))
      (hull3_half (half_v pD pC pD (by norm_num)) (half_v pD pC pC (by norm_num)) (half_v pD pC pZ' (by norm_num))),
      tri (-1 / 12) pD pO' pC (by norm_num) (by norm_num), tri (-1 / 4) pD pC pZ' (by norm_num) (by norm_num)]
    push_cast; ring
  · -- FQCZ
    refine ⟨(|(1 / 24 : ℚ)| / 2 + |(1 / 8 : ℚ)| / 2), ?_⟩
    rw [area_split (P := F) (R := C) (c := -1 * δ) (c' := 1 * δ) (by simpa using hδ) (by ring)
      (hPR pF' pC (by norm_num)) (cpt3 _ _ _) (cpt3 _ _ _)
      (hull3_half (half_v pF' pC pF' (by norm_num)) (half_v pF' pC pQ' (by norm_num)) (half_v pF' pC pC (by norm_num)))
      (hull3_half (half_v pF' pC pF' (by norm_num)) (half_v pF' pC pC (by norm_num)) (half_v pF' pC pZ' (by norm_num))),
      tri (1 / 24) pF' pQ' pC (by norm_num) (by norm_num), tri (1 / 8) pF' pC pZ' (by norm_num) (by norm_num)]
    push_cast; ring
  · -- LFEHT
    refine ⟨(|(-1 / 12 : ℚ)| / 2 + |(-1 / 6 : ℚ)| / 2 + |(-1 / 24 : ℚ)| / 2), ?_⟩
    have h12 : ∀ x ∈ convexHull ℝ {L, F, E} ∪ convexHull ℝ {L, E, H}, 0 ≤ (1 * δ) * det2 (H - L) (x - L) := by
      rintro x (hx | hx)
      · exact hull3_half (half_v pL' pH pL' (by norm_num)) (half_v pL' pH pF' (by norm_num))
          (half_v pL' pH pE (by norm_num)) x hx
      · exact hull3_half (half_v pL' pH pL' (by norm_num)) (half_v pL' pH pE (by norm_num))
          (half_v pL' pH pH (by norm_num)) x hx
    rw [area_split (P := L) (R := H) (c := 1 * δ) (c' := -1 * δ) (by simpa using hδ) (by ring)
      (hPR pL' pH (by norm_num)) ((cpt3 _ _ _).union (cpt3 _ _ _)) (cpt3 _ _ _) h12
      (hull3_half (half_v pL' pH pL' (by norm_num)) (half_v pL' pH pH (by norm_num)) (half_v pL' pH pT' (by norm_num))),
      area_split (P := L) (R := E) (c := 1 * δ) (c' := -1 * δ) (by simpa using hδ) (by ring)
      (hPR pL' pE (by norm_num)) (cpt3 _ _ _) (cpt3 _ _ _)
      (hull3_half (half_v pL' pE pL' (by norm_num)) (half_v pL' pE pF' (by norm_num)) (half_v pL' pE pE (by norm_num)))
      (hull3_half (half_v pL' pE pL' (by norm_num)) (half_v pL' pE pE (by norm_num)) (half_v pL' pE pH (by norm_num))),
      tri (-1 / 12) pL' pF' pE (by norm_num) (by norm_num), tri (-1 / 6) pL' pE pH (by norm_num) (by norm_num),
      tri (-1 / 24) pL' pH pT' (by norm_num) (by norm_num)]
    push_cast; ring

end OldestOpen.Listed.r4u01
