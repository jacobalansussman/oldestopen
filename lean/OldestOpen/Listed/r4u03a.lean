import Mathlib
import OldestOpen.Euclid.BookI

/-!
# r4u03, half a: Apollonius, *Cutting off of a Ratio* (Halley 1706), Book II, Locus 1 Case 5 – Locus 4 Case 3

Conventions (not fixed by the rules):
* The plane is `Pt`. The two given lines `AB`, `ΔE` meet at `M`. We write `u = B - M`, `v = E - M`, any two
  vectors with `det2 u v ≠ 0` (the lines are distinct and meet); `A` is on the far side of `M` from `B`, `Δ` on the
  far side from `E`. A point of `AB` is `M + n • u`, a point of `ΔE` is `M + p • v`. Nothing is placed on axes:
  every configuration of two meeting lines arises so. The data given to straightedge and compass are
  `M - u, M + u, M - v, M + v` (the two lines), `Γ`, `Z`, `H`, and the ends of two segments `a₁a₂`, `b₁b₂` whose
  ratio is the given ratio (`Ha.data`).
* As in all of Book II, `Γ = M + g • u` lies on `MA` (`g < 0`) and `Z = M + z • v` on `ME` (`0 < z`). In Loci 2–4
  the given point `H = M + h • u + k • v` is within the angle `EMB` (`0 < h`, `0 < k`); in Locus 1 it is within
  the angle `ΔMB` (`k < 0`). The parallel through `H` to `AB` meets `ΔE` at `K = M + k • v`: on `Z` (Locus 2,
  `k = z`), between `Z` and `M` (Locus 3, `k < z`), beyond `Z` (Locus 4, `z < k`, where moreover `HZ` meets `AB`
  at `M + s • u` between `Γ` and `A`, `s < g`).
* A line through `H` meeting `AB` at `N = M + n • u` and `ΔE` at `P = M + p • v`: `Ha.Ln`, i.e. `H, N, P`
  collinear (the line `HM` is `N = P = M`). It cuts off the ratio `ΓN : ZP`, `Ha.R Γ Z N P = dist Γ N / dist Z P`.
* The cases are fixed by the segments the text names: "from `ΓB`, `ZE`": `g < n`, `z < p`; "from `ΓA`, `ZΔ`":
  `n < g`, `p < z`; "from `ΓM`, `MZ`": `g < n ≤ 0`, `0 ≤ p < z`; the cases whose lines meet `MB` and `MΔ`
  (Locus 2 Case 4, Locus 3 Case 5, Locus 4 Case 2): `0 ≤ n`, `p ≤ 0`; Locus 3 Case 2 (lines meeting `KZ`):
  `k < p < z`; Locus 1 Case 5 ("from `ZΔ`, `ΓB`", the case left after Case 2 `ΓB, ZM` and Case 4 `ZΔ, ΓM`):
  `N` beyond `M` towards `B`, `P` beyond `M` towards `Δ`. These are the cases of the text's determinations.
* "The line is given in position" (an analysis): every line of the case cutting off the given ratio has its points
  `N`, `P` constructible from the data (`Ha.Con`). "It will be constructed"/"no limits": for every given ratio such
  a line exists, with `N`, `P` constructible (R6).
* A determination states the comparisons of ratios the text asserts. A point the text takes at a given distance
  on a line (e.g. "let `ΘN` be equal to `ZΘ`", "a mean proportional `ΘB`") is any point at that distance on the
  side the text puts it. A composition states the number of lines of the case that cut off the given ratio
  (`Set.encard` of the set of their points `N`; a line through `H` is fixed by `N`), together with the
  constructibility of every such line.
-/

namespace OldestOpen.Listed.r4u03

open EuclideanGeometry OldestOpen.Euclid OldestOpen.Euclid.BookI.Prop43to46Aux

namespace Ha

/-- The data: the lines `AB` (through `M ∓ u`), `ΔE` (through `M ∓ v`), the points `Γ`, `Z`, `H`, and the ends of
the two segments whose ratio is the given ratio. -/
def data (M u v Γ Z H a₁ a₂ b₁ b₂ : Pt) : Set Pt := {M - u, M + u, M - v, M + v, Γ, Z, H, a₁, a₂, b₁, b₂}

/-- The straight line through `H` meeting `AB` at `M + n • u` and `ΔE` at `M + p • v`. -/
def Ln (M u v H : Pt) (n p : ℝ) : Prop := Collinear ℝ {H, M + n • u, M + p • v}

/-- The ratio `ΓN : ZP`. -/
noncomputable def R (Γ Z N P : Pt) : ℝ := dist Γ N / dist Z P

/-- The points `N = M + n • u`, `P = M + p • v` are constructible from the data. -/
def Con (M u v Γ Z H a₁ a₂ b₁ b₂ : Pt) (n p : ℝ) : Prop :=
  Constructible (data M u v Γ Z H a₁ a₂ b₁ b₂) (M + n • u) ∧
    Constructible (data M u v Γ Z H a₁ a₂ b₁ b₂) (M + p • v)

/-! ### Straightedge and compass in the frame `M, u, v` -/

/-- A frame of constructible points. -/
structure Fr (S : Set Pt) (M u v : Pt) : Prop where
  hM : Constructible S M
  hu : Constructible S (M + u)
  hv : Constructible S (M + v)
  hD : det2 u v ≠ 0

lemma u_ne {u v : Pt} (hD : det2 u v ≠ 0) : u ≠ 0 := by
  rintro rfl; apply hD; simp [det2]

lemma v_ne {u v : Pt} (hD : det2 u v ≠ 0) : v ≠ 0 := by
  rintro rfl; apply hD; simp [det2]

lemma tr {S : Set Pt} {M u v : Pt} (hM : Constructible S M) (hu : Constructible S (M + u))
    (hv : Constructible S (M + v)) (hD : det2 u v ≠ 0) {x : ℝ} (hx : Constructible S (M + x • u)) :
    Constructible S (M + x • v) := by
  have hd := C_trans hu hv hx
  refine C_inter hM hv hx hd ?_ ?_ ?_
  · have : det2 (M + v - M) (M + x • u + (M + v - (M + u)) - (M + x • u)) = det2 u v := by
      simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact hD
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

section
variable {S : Set Pt} {M u v : Pt}

lemma Fr.symm (F : Fr S M u v) : Fr S M v u :=
  ⟨F.hM, F.hv, F.hu, by intro h; apply F.hD; simp only [det2] at h ⊢; linarith⟩

lemma Fr.tr (F : Fr S M u v) {x : ℝ} (hx : Constructible S (M + x • u)) : Constructible S (M + x • v) :=
  Ha.tr F.hM F.hu F.hv F.hD hx

lemma Fr.one (F : Fr S M u v) : Constructible S (M + (1 : ℝ) • u) := by rw [one_smul]; exact F.hu

lemma Fr.add (F : Fr S M u v) {x y : ℝ} (hx : Constructible S (M + x • u))
    (hy : Constructible S (M + y • u)) : Constructible S (M + (x + y) • u) := by
  have := C_trans F.hM hx hy
  rw [show M + (x + y) • u = M + y • u + (M + x • u - M) by module]; exact this

lemma Fr.neg (F : Fr S M u v) {x : ℝ} (hx : Constructible S (M + x • u)) :
    Constructible S (M + (-x) • u) := by
  have := C_reflect hx F.hM
  rw [show M + (-x) • u = M + (M - (M + x • u)) by module]; exact this

lemma Fr.mul (F : Fr S M u v) {x y : ℝ} (hx : Constructible S (M + x • u))
    (hy : Constructible S (M + y • u)) : Constructible S (M + (x * y) • u) := by
  have hyv := F.tr hy
  have hd := C_trans F.hv hx hyv
  refine C_inter F.hM F.hu hyv hd ?_ ?_ ?_
  · have : det2 (M + u - M) (M + y • v + (M + x • u - (M + v)) - (M + y • v)) = -det2 u v := by
      simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact neg_ne_zero.mpr F.hD
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma Fr.inv (F : Fr S M u v) {x : ℝ} (hx : Constructible S (M + x • u)) (hx0 : x ≠ 0) :
    Constructible S (M + x⁻¹ • u) := by
  have hd := C_trans hx F.hv F.hu
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  have h1 : Constructible S (M + x⁻¹ • v) := by
    refine C_inter F.hM F.hv F.hu hd ?_ ?_ ?_
    · have : det2 (M + v - M) (M + u + (M + v - (M + x • u)) - (M + u)) = x * det2 u v := by
        simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; exact mul_ne_zero hx0 F.hD
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-(u 0 * v 1 - u 1 * v 0)) * hxx
  exact F.symm.tr h1

lemma Fr.sqrt (F : Fr S M u v) {x : ℝ} (hx : Constructible S (M + x • u)) (hx0 : 0 ≤ x) :
    Constructible S (M + √x • u) := by
  have hu2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    by_contra hc
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    exact F.hD (by simp [det2, h0, h1])
  have hu0 : u ≠ 0 := u_ne F.hD
  have hm1 : Constructible S (M + (-1 : ℝ) • u) := F.neg F.one
  have hne : M + (-1 : ℝ) • u ≠ M + u := by
    intro h
    apply hu0
    have h2 : (2 : ℝ) • u = 0 := by
      calc (2 : ℝ) • u = (M + u) - (M + (-1 : ℝ) • u) := by module
        _ = 0 := by rw [h, sub_self]
    have := congrArg (fun w : Pt => (1 / 2 : ℝ) • w) h2
    simpa [smul_smul] using this
  have hs3 : (-(√3 / 2)) ^ 2 = 3 / 4 := by rw [neg_sq]; exact sqrt3_sq
  have e1 := C_apex hm1 F.hu hne sqrt3_sq
  have e2 := C_apex hm1 F.hu hne hs3
  have hC : Constructible S (M + ((x - 1) / 2) • u) := by
    have := F.mul (F.add hx (F.neg F.one)) (F.inv (F.add F.one F.one) (by norm_num))
    rw [show (x - 1) / 2 = (x + -1) * (1 + 1)⁻¹ by ring]; exact this
  have hsq : √x ^ 2 = x := Real.sq_sqrt hx0
  have hapne : apex (M + (-1 : ℝ) • u) (M + u) (√3 / 2) ≠ apex (M + (-1 : ℝ) • u) (M + u) (-(√3 / 2)) := by
    intro h
    have key : det2 (apex (M + (-1 : ℝ) • u) (M + u) (-(√3 / 2)) - apex (M + (-1 : ℝ) • u) (M + u) (√3 / 2)) u
        = 2 * √3 * (u 0 ^ 2 + u 1 ^ 2) := by
      simp [apex, det2]; ring
    rw [h, sub_self] at key
    have h0 : det2 (0 : Pt) u = 0 := by simp [det2]
    have : 0 < 2 * √3 * (u 0 ^ 2 + u 1 ^ 2) := by positivity
    linarith
  have hY : Constructible S (M + √x • (!₂[-u 1, u 0] : Pt)) := by
    refine Constructible.lineCircle e1 e2 hC hx hapne ?_ ?_
    · rw [mem_line_det hapne]; simp [apex, det2]; ring
    · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp
      linear_combination (u 0 ^ 2 + u 1 ^ 2) * hsq
  have hMu : M ≠ M + u := by
    intro h; apply hu0
    calc u = (M + u) - M := by abel
      _ = 0 := by rw [← h, sub_self]
  refine Constructible.lineCircle F.hM F.hu F.hM hY hMu ?_ ?_
  · rw [mem_line_iff]; exact ⟨√x, by simp⟩
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp; ring

lemma Fr.quad (F : Fr S M u v) {a b c n : ℝ} (ha : Constructible S (M + a • u))
    (hb : Constructible S (M + b • u)) (hc : Constructible S (M + c • u)) (ha0 : a ≠ 0)
    (h : a * n ^ 2 + b * n + c = 0) : Constructible S (M + n • u) := by
  have hd : Constructible S (M + (b ^ 2 - 4 * a * c) • u) := by
    have := F.add (F.mul hb hb) (F.neg (F.mul (F.add (F.add ha ha) (F.add ha ha)) hc))
    rw [show b ^ 2 - 4 * a * c = b * b + -((a + a + (a + a)) * c) by ring]; exact this
  have hdisc : b ^ 2 - 4 * a * c = (2 * a * n + b) ^ 2 := by linear_combination (-4 * a) * h
  have hs := F.sqrt hd (by rw [hdisc]; positivity)
  rw [hdisc, Real.sqrt_sq_eq_abs] at hs
  have ht : Constructible S (M + (2 * a * n + b) • u) := by
    rcases abs_cases (2 * a * n + b) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rwa [h1] at hs
    · rw [h1] at hs
      have := F.neg hs
      rwa [neg_neg] at this
  have h2a : a + a ≠ 0 := by intro h'; apply ha0; linarith
  have := F.mul (F.add ht (F.neg hb)) (F.inv (F.add ha ha) h2a)
  rw [show (2 * a * n + b + -b) * (a + a)⁻¹ = n by
    rw [show 2 * a * n + b + -b = n * (a + a) by ring, mul_inv_cancel_right₀ h2a]] at this
  exact this

/-- The algebra of an analysis: a line through `H` cutting off a ratio with constructible terms has `N`, `P`
constructible (its point `N` is a root of a quadratic with constructible coefficients). -/
lemma Fr.anal (F : Fr S M u v) {g z h k α β n p : ℝ}
    (Kg : Constructible S (M + g • u)) (Kz : Constructible S (M + z • u))
    (Kh : Constructible S (M + h • u)) (Kk : Constructible S (M + k • u))
    (Kα : Constructible S (M + α • u)) (Kβ : Constructible S (M + β • u))
    (hα : α ≠ 0) (hk : k ≠ 0) (hh : h ≠ 0)
    (hcol : (n - h) * p = k * n) (hr : |n - g| * α = |p - z| * β) :
    Constructible S (M + n • u) ∧ Constructible S (M + p • v) := by
  have hnh : n - h ≠ 0 := by
    intro h0
    have : k * n = 0 := by rw [← hcol, h0, zero_mul]
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hk h1
    · exact hh (by linarith)
  have Ks : ∀ s : ℝ, (s = 1 ∨ s = -1) → Constructible S (M + s • u) := by
    rintro s (rfl | rfl)
    · exact F.one
    · exact F.neg F.one
  obtain ⟨s1, hs1, e1⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |n - g| = s * (n - g) := by
    rcases abs_cases (n - g) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨1, Or.inl rfl, by rw [h1]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1]; ring⟩
  obtain ⟨s2, hs2, e2⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |p - z| = s * (p - z) := by
    rcases abs_cases (p - z) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨1, Or.inl rfl, by rw [h1]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1]; ring⟩
  have Ks1 := Ks s1 hs1
  have Ks2 := Ks s2 hs2
  have hs10 : s1 ≠ 0 := by rcases hs1 with rfl | rfl <;> norm_num
  have E : s1 * (n - g) * α = s2 * (p - z) * β := by rw [← e1, ← e2]; exact hr
  have Kn : Constructible S (M + n • u) := by
    refine F.quad (F.mul Ks1 Kα)
      (F.add (F.neg (F.mul (F.mul Ks1 Kα) (F.add Kg Kh)))
        (F.neg (F.mul (F.mul Ks2 Kβ) (F.add Kk (F.neg Kz)))))
      (F.add (F.mul (F.mul Ks1 Kα) (F.mul Kg Kh)) (F.neg (F.mul (F.mul Ks2 Kβ) (F.mul Kz Kh))))
      (mul_ne_zero hs10 hα) ?_
    linear_combination (n - h) * E + s2 * β * hcol
  refine ⟨Kn, F.tr ?_⟩
  have hnh' : n + -h ≠ 0 := by rwa [← sub_eq_add_neg]
  have := F.mul (F.mul Kk Kn) (F.inv (F.add Kn (F.neg Kh)) hnh')
  have hp : p = k * n * (n + -h)⁻¹ := by
    rw [← sub_eq_add_neg, eq_mul_inv_iff_mul_eq₀ hnh]; linear_combination hcol
  rw [hp]; exact this

end

lemma mem_data {M u v Γ Z H a₁ a₂ b₁ b₂ x : Pt}
    (hx : x = M - u ∨ x = M + u ∨ x = M - v ∨ x = M + v ∨ x = Γ ∨ x = Z ∨ x = H ∨ x = a₁ ∨ x = a₂ ∨ x = b₁ ∨
      x = b₂) : Constructible (data M u v Γ Z H a₁ a₂ b₁ b₂) x := by
  apply Constructible.base
  simp only [data, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact hx

lemma fr_data {M u v Γ Z H a₁ a₂ b₁ b₂ : Pt} (hD : det2 u v ≠ 0) :
    Fr (data M u v Γ Z H a₁ a₂ b₁ b₂) M u v := by
  have h1 : Constructible (data M u v Γ Z H a₁ a₂ b₁ b₂) (M - u) := mem_data (by simp)
  have h2 : Constructible (data M u v Γ Z H a₁ a₂ b₁ b₂) (M + u) := mem_data (by simp)
  have h3 : Constructible (data M u v Γ Z H a₁ a₂ b₁ b₂) (M - v) := mem_data (by simp)
  have h4 : Constructible (data M u v Γ Z H a₁ a₂ b₁ b₂) (M + v) := mem_data (by simp)
  refine ⟨?_, h2, h4, hD⟩
  refine C_inter h1 h2 h3 h4 ?_ ?_ ?_
  · have : det2 (M + u - (M - u)) (M + v - (M - v)) = 4 * det2 u v := by
      simp only [det2, PiLp.add_apply, PiLp.sub_apply]; ring
    rw [this]; exact mul_ne_zero (by norm_num) hD
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply]; ring
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply]; ring

lemma K_H {S : Set Pt} {M u v : Pt} (F : Fr S M u v) {h k : ℝ}
    (hH : Constructible S (M + h • u + k • v)) :
    Constructible S (M + h • u) ∧ Constructible S (M + k • u) := by
  constructor
  · have hd := C_trans F.hM F.hv hH
    refine C_inter F.hM F.hu hH hd ?_ ?_ ?_
    · have : det2 (M + u - M) (M + h • u + k • v + (M + v - M) - (M + h • u + k • v)) = det2 u v := by
        simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; exact F.hD
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · have hd := C_trans F.hM F.hu hH
    have : Constructible S (M + k • v) := by
      refine C_inter F.hM F.hv hH hd ?_ ?_ ?_
      · have : det2 (M + v - M) (M + h • u + k • v + (M + u - M) - (M + h • u + k • v)) = -det2 u v := by
          simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this]; exact neg_ne_zero.mpr F.hD
      · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact F.symm.tr this

/-! ### Coordinates -/

lemma dist_u (M u : Pt) (g n : ℝ) : dist (M + g • u) (M + n • u) = |n - g| * ‖u‖ := by
  rw [dist_eq_norm, show M + g • u - (M + n • u) = (g - n) • u by module, norm_smul, Real.norm_eq_abs,
    abs_sub_comm]

lemma dist_M (M u : Pt) (a : ℝ) : dist (M + a • u) M = |a| * ‖u‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]

lemma K_len {S : Set Pt} {M u v : Pt} (F : Fr S M u v) {a b : Pt} (ha : Constructible S a)
    (hb : Constructible S b) : Constructible S (M + (dist a b / ‖u‖) • u) := by
  have hu0 : u ≠ 0 := u_ne F.hD
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  have hMu : M ≠ M + u := by
    intro h; apply hu0
    calc u = (M + u) - M := by abel
      _ = 0 := by rw [← h, sub_self]
  refine Constructible.lineCircle F.hM F.hu F.hM (C_trans ha hb F.hM) hMu ?_ ?_
  · rw [mem_line_iff]; exact ⟨dist a b / ‖u‖, by simp⟩
  · rw [dist_M, abs_of_nonneg (div_nonneg dist_nonneg (norm_nonneg _)), div_mul_cancel₀ _ hn,
      dist_eq_norm (M + (b - a)) M, add_sub_cancel_left, dist_eq_norm, norm_sub_rev]

lemma col_eq {M u v : Pt} {h k n p : ℝ} (hD : det2 u v ≠ 0)
    (hL : Ln M u v (M + h • u + k • v) n p) : (n - h) * p = k * n := by
  unfold Ln at hL
  rw [collinear_iff_of_mem (p₀ := M + h • u + k • v) (by simp)] at hL
  obtain ⟨w, hw⟩ := hL
  obtain ⟨r1, hr1⟩ := hw (M + n • u) (by simp)
  obtain ⟨r2, hr2⟩ := hw (M + p • v) (by simp)
  have e2 : det2 (M + n • u - (M + h • u + k • v)) (M + p • v - (M + h • u + k • v)) =
      ((n - h) * p - k * n) * det2 u v := by
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e1 : det2 (M + n • u - (M + h • u + k • v)) (M + p • v - (M + h • u + k • v)) = 0 := by
    rw [hr1, hr2]
    simp only [vadd_eq_add, det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e2] at e1
  have := (mul_eq_zero.1 e1).resolve_right hD
  linarith

lemma col_of {M u v : Pt} {h k n p : ℝ} (hp : p ≠ 0) (hcol : (n - h) * p = k * n) :
    Ln M u v (M + h • u + k • v) n p := by
  apply collinear_insert_of_mem_affineSpan_pair
  rw [mem_line_iff]
  refine ⟨k / p, ?_⟩
  have e1 : k / p * p = k := div_mul_cancel₀ k hp
  have e2 : h = n - k / p * n := by
    have : k / p * n = n - h := by rw [div_mul_eq_mul_div, div_eq_iff hp]; linarith
    linarith
  apply ext2
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination u 0 * e2 - v 0 * e1
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination u 1 * e2 - v 1 * e1

lemma coord {M u v : Pt} (hD : det2 u v ≠ 0) {a b a' b' : ℝ}
    (h : M + a • u + b • v = M + a' • u + b' • v) : a = a' ∧ b = b' := by
  have h0 := congrArg (fun q : Pt => q 0) h
  have h1 := congrArg (fun q : Pt => q 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  have e1 : (a - a') * det2 u v = 0 := by simp only [det2]; linear_combination v 1 * h0 - v 0 * h1
  have e2 : (b - b') * det2 u v = 0 := by simp only [det2]; linear_combination u 0 * h1 - u 1 * h0
  exact ⟨by linarith [(mul_eq_zero.1 e1).resolve_right hD], by linarith [(mul_eq_zero.1 e2).resolve_right hD]⟩

/-- `Θ`, where `ΓH` meets `ΔE`. -/
lemma theta {M u v : Pt} (hD : det2 u v ≠ 0) {g h k θ : ℝ}
    (hΘ : M + θ • v ∈ line[ℝ, M + g • u, M + h • u + k • v]) : θ * (h - g) = -g * k := by
  obtain ⟨t, ht⟩ := mem_line_iff.1 hΘ
  have := coord hD (a := 0) (b := θ) (a' := g + t * (h - g)) (b' := t * k)
    (by rw [zero_smul, add_zero, ht]; module)
  linear_combination (h - g) * this.2 - k * this.1

/-- `Σ`, where `HZ` meets `AB`. -/
lemma sigma {M u v : Pt} (hD : det2 u v ≠ 0) {z h k s : ℝ}
    (hS : M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v]) : s * (k - z) = -z * h := by
  obtain ⟨t, ht⟩ := mem_line_iff.1 hS
  have := coord hD (a := s) (b := 0) (a' := h - t * h) (b' := k + t * (z - k))
    (by rw [zero_smul, add_zero, ht]; module)
  linear_combination (k - z) * this.1 - h * this.2

lemma R_eq {M u v : Pt} {g z n p : ℝ} (hng : g < n) (hpz : p < z) :
    R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = (n - g) / (z - p) * (‖u‖ / ‖v‖) := by
  unfold R
  rw [dist_u, dist_u, abs_of_pos (sub_pos.2 hng), abs_of_neg (sub_neg.2 hpz), neg_sub, div_mul_div_comm]

lemma R_MM {M u v : Pt} {g z : ℝ} (hg : g < 0) (hz : 0 < z) :
    R (M + g • u) (M + z • v) M M = (0 - g) / (z - 0) * (‖u‖ / ‖v‖) := by
  have := R_eq (M := M) (u := u) (v := v) (g := g) (z := z) (n := 0) (p := 0) hg hz
  rwa [zero_smul, add_zero, zero_smul, add_zero] at this

lemma cpos {u v : Pt} (hD : det2 u v ≠ 0) : 0 < ‖u‖ / ‖v‖ :=
  div_pos (norm_pos_iff.2 (u_ne hD)) (norm_pos_iff.2 (v_ne hD))

/-- Analysis in the data's terms. -/
lemma anal_pt {M u v a₁ a₂ b₁ b₂ : Pt} {g z h k n p : ℝ} (hD : det2 u v ≠ 0) (hk : k ≠ 0) (hh : h ≠ 0)
    (hb : b₁ ≠ b₂) (hpz : p ≠ z) (hL : Ln M u v (M + h • u + k • v) n p)
    (hR : R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂) :
    Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p := by
  have F : Fr (data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂) M u v := fr_data hD
  have KΓ : Constructible (data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂)
      (M + g • u) := mem_data (by simp)
  have KZ : Constructible (data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂)
      (M + z • v) := mem_data (by simp)
  have KH : Constructible (data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂)
      (M + h • u + k • v) := mem_data (by simp)
  have Ka1 : Constructible (data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂) a₁ :=
    mem_data (by simp)
  have Ka2 : Constructible (data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂) a₂ :=
    mem_data (by simp)
  have Kb1 : Constructible (data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂) b₁ :=
    mem_data (by simp)
  have Kb2 : Constructible (data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂) b₂ :=
    mem_data (by simp)
  have Kz := F.symm.tr KZ
  obtain ⟨Kh, Kk⟩ := K_H F KH
  have hu : 0 < ‖u‖ := norm_pos_iff.2 (u_ne hD)
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (v_ne hD)
  have hcol := col_eq hD hL
  have hd2 : 0 < dist b₁ b₂ := dist_pos.2 hb
  unfold R at hR
  rw [dist_u, dist_u, div_eq_div_iff (mul_ne_zero (abs_ne_zero.2 (sub_ne_zero.2 hpz)) hv.ne') hd2.ne']
    at hR
  have Kα := K_len F Kb1 Kb2
  have Kβ := F.mul (K_len F Ka1 Ka2) (K_len F F.hM F.hv)
  have hMv : dist M (M + v) = ‖v‖ := by rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  rw [hMv] at Kβ
  have hinv : ‖u‖ * ‖u‖⁻¹ = 1 := mul_inv_cancel₀ hu.ne'
  refine F.anal KΓ Kz Kh Kk Kα Kβ (div_ne_zero hd2.ne' hu.ne') hk hh hcol ?_
  linear_combination (‖u‖⁻¹) ^ 2 * hR - |n - g| * dist b₁ b₂ * ‖u‖⁻¹ * hinv

/-- Construction in the data's terms. -/
lemma fin {M u v a₁ a₂ b₁ b₂ : Pt} {g z h k n p : ℝ} (hD : det2 u v ≠ 0) (hk : k ≠ 0) (hh : h ≠ 0)
    (hb : b₁ ≠ b₂) (hp0 : p ≠ 0) (hpz : p ≠ z) (hcol : (n - h) * p = k * n)
    (hρ : |n - g| = dist a₁ a₂ / dist b₁ b₂ * (‖v‖ / ‖u‖) * |p - z|) :
    Ln M u v (M + h • u + k • v) n p ∧
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ ∧
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p := by
  have hL : Ln M u v (M + h • u + k • v) n p := col_of hp0 hcol
  have hu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 (u_ne hD)
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 (v_ne hD)
  have hpz' : |p - z| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hpz)
  have hR : R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ := by
    unfold R; rw [dist_u, dist_u, hρ, div_eq_iff (mul_ne_zero hpz' hv)]
    linear_combination (dist a₁ a₂ / dist b₁ b₂ * |p - z| * ‖v‖) * inv_mul_cancel₀ hu
  exact ⟨hL, hR, anal_pt hD hk hh hb hpz hL hR⟩

lemma pz_eq {z h k n : ℝ} (hnh : n - h ≠ 0) :
    k * n / (n - h) - z = ((k - z) * n + z * h) / (n - h) := by
  rw [eq_div_iff hnh, sub_mul, div_mul_cancel₀ _ hnh]; ring

lemma hcol_of {h k n : ℝ} (hnh : n - h ≠ 0) : (n - h) * (k * n / (n - h)) = k * n := by
  rw [mul_comm (n - h)]; exact div_mul_cancel₀ _ hnh

/-! ### The shapes of the ratio -/

/-- Loci 2, 3: `ΓN : ZP` as a function of `w = ΘP` (`P` on the side of `Θ` towards `M`). -/
noncomputable def G (a b w : ℝ) : ℝ := w / ((a + w) * (b + w))

lemma G_lt {a b w₁ w₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : 0 < w₁) (h12 : w₁ < w₂)
    (hm : w₁ * w₂ < a * b) : G a b w₁ < G a b w₂ := by
  have h2 : 0 < w₂ := by linarith
  unfold G
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hm)]

lemma G_gt {a b w₁ w₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : 0 < w₁) (h12 : w₁ < w₂)
    (hm : a * b < w₁ * w₂) : G a b w₂ < G a b w₁ := by
  have h2 : 0 < w₂ := by linarith
  unfold G
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hm)]

lemma Q23 {g h k z θ n p : ℝ} (hcol : (n - h) * p = k * n) (hθ : θ * (h - g) = -g * k) (hpk : p < k)
    (hpz : p < z) : (n - g) / (z - p) = (h - g) * G (k - θ) (z - θ) (θ - p) := by
  have e : (n - g) * (k - p) = (h - g) * (θ - p) := by linear_combination (-1 : ℝ) * hcol - hθ
  have _hz := hpz
  unfold G
  rw [show k - θ + (θ - p) = k - p by ring, show z - θ + (θ - p) = z - p by ring, ← mul_div_assoc, ← e,
    mul_comm (n - g) (k - p), mul_div_mul_left _ _ (sub_pos.2 hpk).ne']

/-- Locus 3, Case 2: `ΓN : ZP` as a function of `s = ΘP` (`P` between `K` and `Z`). -/
noncomputable def J (a b s : ℝ) : ℝ := s / ((s - a) * (b - s))

lemma J_dec {a b s₁ s₂ : ℝ} (ha : 0 < a) (h1 : a < s₁) (h12 : s₁ < s₂) (h2 : s₂ < b)
    (hm : s₁ * s₂ < a * b) : J a b s₂ < J a b s₁ := by
  have : 0 < s₁ - a := by linarith
  have : 0 < s₂ - a := by linarith
  have : 0 < b - s₁ := by linarith
  have : 0 < b - s₂ := by linarith
  unfold J
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hm)]

lemma J_inc {a b s₁ s₂ : ℝ} (ha : 0 < a) (h1 : a < s₁) (h12 : s₁ < s₂) (h2 : s₂ < b)
    (hm : a * b < s₁ * s₂) : J a b s₁ < J a b s₂ := by
  have : 0 < s₁ - a := by linarith
  have : 0 < s₂ - a := by linarith
  have : 0 < b - s₁ := by linarith
  have : 0 < b - s₂ := by linarith
  unfold J
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hm)]

lemma QJ {g h k z θ n p : ℝ} (hcol : (n - h) * p = k * n) (hθ : θ * (h - g) = -g * k) (hkp : k < p) :
    (n - g) / (z - p) = (h - g) * J (k - θ) (z - θ) (p - θ) := by
  have e : (n - g) * (p - k) = (h - g) * (p - θ) := by linear_combination hcol + hθ
  unfold J
  rw [show p - θ - (k - θ) = p - k by ring, show z - θ - (p - θ) = z - p by ring, ← mul_div_assoc, ← e,
    mul_comm (n - g) (p - k), mul_div_mul_left _ _ (sub_pos.2 hkp).ne']

/-- Locus 4: `ΓN : ZP` (times `k - z`) as a function of `w = ΣN`. -/
noncomputable def Hf (a b w : ℝ) : ℝ := (w - a) * (b - w) / w

lemma Hf_lt {a b w₁ w₂ : ℝ} (h1 : 0 < w₁) (h12 : w₁ < w₂) (hm : w₁ * w₂ < a * b) :
    Hf a b w₁ < Hf a b w₂ := by
  have h2 : 0 < w₂ := by linarith
  unfold Hf
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hm)]

lemma Hf_gt {a b w₁ w₂ : ℝ} (h1 : 0 < w₁) (h12 : w₁ < w₂) (hm : a * b < w₁ * w₂) :
    Hf a b w₂ < Hf a b w₁ := by
  have h2 : 0 < w₂ := by linarith
  unfold Hf
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hm)]

lemma Q4 {g h k z s n p : ℝ} (hcol : (n - h) * p = k * n) (hs : s * (k - z) = -z * h) (hnh : n < h) :
    (n - g) / (z - p) = Hf (g - s) (h - s) (n - s) / (k - z) := by
  have e : (z - p) * (h - n) = (k - z) * (n - s) := by linear_combination hcol + hs
  unfold Hf
  rw [show n - s - (g - s) = n - g by ring, show h - s - (n - s) = h - n by ring, div_div,
    mul_comm (n - s) (k - z), ← e, mul_div_mul_right _ _ (sub_pos.2 hnh).ne']

lemma z_gt4 {h k z s n p : ℝ} (hcol : (n - h) * p = k * n) (hs : s * (k - z) = -z * h) (hnh : n < h)
    (hsn : s < n) (hkz : z < k) : p < z := by
  have e : (z - p) * (h - n) = (k - z) * (n - s) := by linear_combination hcol + hs
  have : 0 < (z - p) * (h - n) := by rw [e]; exact mul_pos (by linarith) (by linarith)
  have := (pos_iff_pos_of_mul_pos this).2 (by linarith : 0 < h - n)
  linarith

/-! ### Where a line through `H` falls -/

lemma p_lt {g h k θ n p : ℝ} (hcol : (n - h) * p = k * n) (hθ : θ * (h - g) = -g * k) (hgn : g < n)
    (hnh : n < h) (hk : 0 < k) (hh : 0 < h) : p < θ := by
  have e : (p - θ) * ((n - h) * (h - g)) = k * h * (n - g) := by
    linear_combination (h - g) * hcol - (n - h) * hθ
  have hneg : (n - h) * (h - g) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hpos : 0 < k * h * (n - g) := mul_pos (mul_pos hk hh) (by linarith)
  nlinarith

lemma p_pos {h k n p : ℝ} (hcol : (n - h) * p = k * n) (hn : n < 0) (hh : 0 < h) (hk : 0 < k) : 0 < p := by
  nlinarith [mul_neg_of_pos_of_neg hk hn]

lemma p_nonneg {h k n p : ℝ} (hcol : (n - h) * p = k * n) (hn : n ≤ 0) (hh : 0 < h) (hk : 0 < k) :
    0 ≤ p := by
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le hn]

lemma nh_of {h k n p : ℝ} (hcol : (n - h) * p = k * n) (hn : 0 ≤ n) (hp : p ≤ 0) (hh : 0 < h)
    (hk : 0 < k) : n < h := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hc) hp, mul_pos hk hh]

lemma p_mono {h k n₁ n₂ p₁ p₂ : ℝ} (hcol1 : (n₁ - h) * p₁ = k * n₁) (hcol2 : (n₂ - h) * p₂ = k * n₂)
    (h12 : n₁ < n₂) (h2h : n₂ < h) (hk : 0 < k) (hh : 0 < h) : p₂ < p₁ := by
  have e : (p₁ - p₂) * ((n₁ - h) * (n₂ - h)) = k * h * (n₂ - n₁) := by
    linear_combination (n₂ - h) * hcol1 - (n₁ - h) * hcol2
  have hprod : 0 < (n₁ - h) * (n₂ - h) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hpos : 0 < k * h * (n₂ - n₁) := mul_pos (mul_pos hk hh) (by linarith)
  nlinarith

lemma n_uniq {h k n₁ n₂ p : ℝ} (hcol1 : (n₁ - h) * p = k * n₁) (hcol2 : (n₂ - h) * p = k * n₂)
    (hpk : p ≠ k) : n₁ = n₂ := by
  have : (n₁ - n₂) * (p - k) = 0 := by linear_combination hcol1 - hcol2
  have := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hpk)
  linarith

/-- The line through `H` and a point `M + q • v`, `0 < q < θ`, meets `ΓM`. -/
lemma o_neg {g h k θ q : ℝ} (hθ : θ * (h - g) = -g * k) (hg : g < 0) (hh : 0 < h) (hq0 : 0 < q)
    (hqθ : q < θ) (hθk : θ < k) : ∃ o, g < o ∧ o < 0 ∧ (o - h) * q = k * o := by
  have hqk : q - k < 0 := by linarith
  have hqk' : q - k ≠ 0 := hqk.ne
  have hhg : 0 < h - g := by linarith
  refine ⟨h * q / (q - k), ?_, div_neg_of_pos_of_neg (mul_pos hh hq0) hqk, ?_⟩
  · rw [lt_div_iff_of_neg hqk]
    nlinarith [mul_lt_mul_of_pos_left hqθ hhg]
  · field_simp
    ring

/-- The line through `H` and a point `M + q • v`, `q < 0`, meets `MB`. -/
lemma o_pos {h k q : ℝ} (hh : 0 < h) (hk : 0 < k) (hq : q < 0) :
    ∃ o, 0 < o ∧ o < h ∧ (o - h) * q = k * o := by
  have hqk : q - k < 0 := by linarith
  have hqk' : q - k ≠ 0 := hqk.ne
  refine ⟨h * q / (q - k), div_pos_iff.2 (Or.inr ⟨by nlinarith, hqk⟩), ?_, ?_⟩
  · rw [div_lt_iff_of_neg hqk]; nlinarith
  · field_simp
    ring

end Ha

open Ha

/-! ## Locus 1 -/

/-- **apollonius-cutting-off-of-a-ratio-ii-1-5** (Lib. II, Loc. 1, Cas. 5). "Let the line `PN` be drawn according
to the fifth case, cutting off from `ZΔ`, `ΓB` the ratio `ΓN : ZP` equal to the given ratio. Join `ΓH`; …
the line `PN` is given in position, by what was shown in the fourth locus and fourth case of the first book. …
The problem will be constructed thus …; I say that the line `PNN` solves the problem." (Locus 1: `H` within the
angle `ΔMB`.) For every given ratio there is a line through `H` meeting `AB` beyond `M` towards `B` and `ΔE`
beyond `M` towards `Δ` that cuts off `ΓN : ZP` equal to it, with `N`, `P` constructible. Moreover every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14). -/
def c01 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → k < 0 →
    a₁ ≠ a₂ → b₁ ≠ b₂ →
    (∃ n p : ℝ, 0 < n ∧ p < 0 ∧ Ln M u v (M + h • u + k • v) n p ∧
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ ∧
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p) ∧
    ∀ n p : ℝ, 0 < n → p < 0 → Ln M u v (M + h • u + k • v) n p →
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

theorem c01_true : c01 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k hD hg hz hh hk ha hb
  refine ⟨?_, fun n p _ h2 hL hR => anal_pt hD hk.ne hh.ne' hb (by linarith : p < z).ne hL hR⟩
  have hρ : 0 < dist a₁ a₂ / dist b₁ b₂ * (‖v‖ / ‖u‖) :=
    mul_pos (div_pos (dist_pos.2 ha) (dist_pos.2 hb)) (div_pos (norm_pos_iff.2 (v_ne hD)) (norm_pos_iff.2 (u_ne hD)))
  set ρ := dist a₁ a₂ / dist b₁ b₂ * (‖v‖ / ‖u‖) with hρdef
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 + ρ * (z - k) + ρ * (-k) * h := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT]; nlinarith [mul_pos hρ (by linarith : (0:ℝ) < z - k), mul_pos (mul_pos hρ (neg_pos.2 hk)) hh]
  obtain ⟨n, ⟨hn1, hn2⟩, hFn⟩ : ∃ n ∈ Set.Ioo h (h + T), (n - g) * (n - h) + ρ * ((k - z) * n + z * h) = 0 := by
    have hc : ContinuousOn (fun n : ℝ => (n - g) * (n - h) + ρ * ((k - z) * n + z * h)) (Set.Icc h (h + T)) := by
      fun_prop
    refine intermediate_value_Ioo (by linarith) hc ⟨?_, ?_⟩
    · nlinarith [mul_pos (mul_pos hρ (neg_pos.2 hk)) hh]
    ·
      have e : (h + T - g) * (h + T - h) + ρ * ((k - z) * (h + T) + z * h) =
          T + (h - g) * T + ρ * (-k) * h * (T - 1) := by rw [hT]; ring
      rw [e]
      have : 0 ≤ ρ * (-k) * h * (T - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg hρ.le (by linarith)) hh.le) (by linarith)
      nlinarith [mul_pos (by linarith : (0:ℝ) < h - g) (by linarith : (0:ℝ) < T)]
  have hnh : n - h ≠ 0 := by linarith
  have hn0 : 0 < n := by linarith
  have hA : 0 < -((k - z) * n + z * h) := by nlinarith
  have key : n - g = ρ * (-((k - z) * n + z * h) / (n - h)) := by
    rw [mul_div_assoc', eq_div_iff hnh]; linear_combination hFn
  have hpz : k * n / (n - h) - z < 0 := by
    rw [pz_eq hnh]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hp0 : k * n / (n - h) < 0 := div_neg_of_neg_of_pos (by nlinarith) (by linarith)
  refine ⟨n, k * n / (n - h), hn0, hp0, ?_⟩
  refine fin hD hk.ne hh.ne' hb hp0.ne (by linarith) (hcol_of hnh) ?_
  rw [abs_of_pos (by linarith : 0 < n - g), abs_of_neg hpz, pz_eq hnh, key]
  ring

/-! ## Locus 2 (`k = z`) -/

/-- **apollonius-cutting-off-of-a-ratio-ii-2-1** (Lib. II, Loc. 2, Cas. 1). "Let there now be two infinite straight
lines given in position, `AB`, `ΔE`, cutting one another at the point `M`; on `AB` take the point `Γ`, on `ΔE`
the point `Z`; and let the given point `H` be within the angle `EMB`, and let the straight line drawn through `H`
parallel to `AB` fall on the given point `Z` itself. … Case I. Let the line `NHP` be drawn cutting off from `ΓB`,
`ZE` the ratio `ΓN : ZP` equal to the given ratio. … The line `PHN` is given in position, by what was shown in
the first book, for the first case of the fifth locus. The problem will be constructed thus …; the line `NHP`
satisfies the problem." Moreover every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14). -/
def c02 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h →
    a₁ ≠ a₂ → b₁ ≠ b₂ →
    (∃ n p : ℝ, g < n ∧ z < p ∧ Ln M u v (M + h • u + z • v) n p ∧
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ ∧
      Con M u v (M + g • u) (M + z • v) (M + h • u + z • v) a₁ a₂ b₁ b₂ n p) ∧
    ∀ n p : ℝ, g < n → z < p → Ln M u v (M + h • u + z • v) n p →
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
      Con M u v (M + g • u) (M + z • v) (M + h • u + z • v) a₁ a₂ b₁ b₂ n p

theorem c02_true : c02 := by
  intro M u v a₁ a₂ b₁ b₂ g z h hD hg hz hh ha hb
  refine ⟨?_, fun n p _ h2 hL hR => anal_pt hD hz.ne' hh.ne' hb h2.ne' hL hR⟩
  have hρ : 0 < dist a₁ a₂ / dist b₁ b₂ * (‖v‖ / ‖u‖) :=
    mul_pos (div_pos (dist_pos.2 ha) (dist_pos.2 hb)) (div_pos (norm_pos_iff.2 (v_ne hD)) (norm_pos_iff.2 (u_ne hD)))
  set ρ := dist a₁ a₂ / dist b₁ b₂ * (‖v‖ / ‖u‖) with hρdef
  have hA0 : 0 < ρ * z * h := mul_pos (mul_pos hρ hz) hh
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 + ρ * z * h := ⟨_, rfl⟩
  obtain ⟨n, ⟨hn1, hn2⟩, hFn⟩ : ∃ n ∈ Set.Ioo h (h + T), (n - g) * (n - h) - ρ * ((z - z) * n + z * h) = 0 := by
    have hc : ContinuousOn (fun n : ℝ => (n - g) * (n - h) - ρ * ((z - z) * n + z * h)) (Set.Icc h (h + T)) := by
      fun_prop
    refine intermediate_value_Ioo (by linarith) hc ⟨?_, ?_⟩
    · nlinarith
    ·
      have e : (h + T - g) * (h + T - h) - ρ * ((z - z) * (h + T) + z * h) =
          T + (h - g) * T + ρ * z * h * (T - 1) := by rw [hT]; ring
      rw [e]
      nlinarith [mul_pos (by linarith : (0:ℝ) < h - g) (by linarith : (0:ℝ) < T),
        mul_nonneg hA0.le (by linarith : (0:ℝ) ≤ T - 1)]
  have hnh : n - h ≠ 0 := by linarith
  have hn0 : 0 < n := by linarith
  have key : n - g = ρ * (((z - z) * n + z * h) / (n - h)) := by
    rw [mul_div_assoc', eq_div_iff hnh]; linear_combination hFn
  have hpz : 0 < z * n / (n - h) - z := by
    rw [pz_eq hnh]; exact div_pos (by nlinarith) (by linarith)
  have hp0 : 0 < z * n / (n - h) := by linarith
  refine ⟨n, z * n / (n - h), by linarith, by linarith, ?_⟩
  refine fin hD hz.ne' hh.ne' hb hp0.ne' (by linarith) (hcol_of hnh) ?_
  rw [abs_of_pos (by linarith : 0 < n - g), abs_of_pos hpz, pz_eq hnh, key]

/-- **apollonius-cutting-off-of-a-ratio-ii-2-2** (Lib. II, Loc. 2, Cas. 2). "Let the line `HP` now be drawn
according to the second mode, cutting off from `ΓA`, `ZΔ` the ratio `ΓP : ZN` equal to the given ratio. … This line
`HNN` is given in position, by what was shown in the first book, for the second case of the fifth locus. The
problem will be constructed thus …; the line `HNP` satisfies the problem." Moreover every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14). -/
def c03 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h →
    a₁ ≠ a₂ → b₁ ≠ b₂ →
    (∃ n p : ℝ, n < g ∧ p < z ∧ Ln M u v (M + h • u + z • v) n p ∧
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ ∧
      Con M u v (M + g • u) (M + z • v) (M + h • u + z • v) a₁ a₂ b₁ b₂ n p) ∧
    ∀ n p : ℝ, n < g → p < z → Ln M u v (M + h • u + z • v) n p →
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
      Con M u v (M + g • u) (M + z • v) (M + h • u + z • v) a₁ a₂ b₁ b₂ n p

theorem c03_true : c03 := by
  intro M u v a₁ a₂ b₁ b₂ g z h hD hg hz hh ha hb
  refine ⟨?_, fun n p _ h2 hL hR => anal_pt hD hz.ne' hh.ne' hb h2.ne hL hR⟩
  have hρ : 0 < dist a₁ a₂ / dist b₁ b₂ * (‖v‖ / ‖u‖) :=
    mul_pos (div_pos (dist_pos.2 ha) (dist_pos.2 hb)) (div_pos (norm_pos_iff.2 (v_ne hD)) (norm_pos_iff.2 (u_ne hD)))
  set ρ := dist a₁ a₂ / dist b₁ b₂ * (‖v‖ / ‖u‖) with hρdef
  have hA0 : 0 < ρ * z * h := mul_pos (mul_pos hρ hz) hh
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 + ρ * z * h := ⟨_, rfl⟩
  obtain ⟨n, ⟨hn1, hn2⟩, hFn⟩ : ∃ n ∈ Set.Ioo (g - T) g, (n - g) * (n - h) - ρ * ((z - z) * n + z * h) = 0 := by
    have hc : ContinuousOn (fun n : ℝ => (n - g) * (n - h) - ρ * ((z - z) * n + z * h)) (Set.Icc (g - T) g) := by
      fun_prop
    refine intermediate_value_Ioo' (by linarith) hc ⟨?_, ?_⟩
    · nlinarith
    ·
      have e : (g - T - g) * (g - T - h) - ρ * ((z - z) * (g - T) + z * h) =
          T + (h - g) * T + ρ * z * h * (T - 1) := by rw [hT]; ring
      rw [e]
      nlinarith [mul_pos (by linarith : (0:ℝ) < h - g) (by linarith : (0:ℝ) < T),
        mul_nonneg hA0.le (by linarith : (0:ℝ) ≤ T - 1)]
  have hnh : n - h ≠ 0 := by linarith
  have hn0 : n < 0 := by linarith
  have key : n - g = ρ * (((z - z) * n + z * h) / (n - h)) := by
    rw [mul_div_assoc', eq_div_iff hnh]; linear_combination hFn
  have hpz : z * n / (n - h) - z < 0 := by
    rw [pz_eq hnh]; exact div_neg_of_pos_of_neg (by nlinarith) (by linarith)
  have hp0 : 0 < z * n / (n - h) := div_pos_of_neg_of_neg (by nlinarith) (by linarith)
  refine ⟨n, z * n / (n - h), hn2, by linarith, ?_⟩
  refine fin hD hz.ne' hh.ne' hb hp0.ne' (by linarith) (hcol_of hnh) ?_
  rw [abs_of_neg (by linarith : n - g < 0), abs_of_neg hpz, pz_eq hnh, key]
  ring

/-- **apollonius-cutting-off-of-a-ratio-ii-2-3** (Lib. II, Loc. 2, Cas. 3). "Let the line `HP` be drawn according
to the third case, cutting off from `ΓM`, `ZM` the ratio `ΓP : ZN` equal to the given ratio. … The line `HN`,
which will solve the problem, is given in position, by what is shown in the first book for the third case of the
fifth locus." Every line through `H` meeting `ΓM` and `MZ` that cuts off the given ratio has its points `N`, `P`
constructible from the data. -/
def c04 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h →
    a₁ ≠ a₂ → b₁ ≠ b₂ →
    ∀ n p : ℝ, g < n → n ≤ 0 → 0 ≤ p → p < z → Ln M u v (M + h • u + z • v) n p →
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
      Con M u v (M + g • u) (M + z • v) (M + h • u + z • v) a₁ a₂ b₁ b₂ n p

theorem c04_true : c04 := by
  intro M u v a₁ a₂ b₁ b₂ g z h hD _ hz hh _ hb n p _ _ _ hpz hL hR
  exact anal_pt hD hz.ne' hh.ne' hb hpz.ne hL hR

/-- **apollonius-cutting-off-of-a-ratio-ii-2-3max** (Lib. II, Loc. 2, Cas. 3, determination). "The straight line
`ZΘ` will be either less than `ΘM` or greater. First let it be not less, and join `HM`. I say that the line `HM`
cuts off the ratio `ΓM : MZ` greater than any other ratio which can be cut off by any lines drawn through `H`
meeting the lines `ΓM`, `MΘ`. … But if `ZΘ` is less than `ΘM`, let `ΘN` be made equal to `ZΘ`, and produce the
joined `HN` to `O`; … I say that the line `HNO` cuts off the ratio `ΓO : ZN` greater than any other ratio cut off
by a line drawn through `H` meeting the whole line `ΓM`; and that the line `HM` cuts off the ratio `ΓM : MZ` less
than any ratio cut off by a line drawn through `H` meeting `OM`." (`Θ`, where `ΓH` meets `ΔE`; `N = M + q • v`
on `ΘM`.) -/
def c05 : Prop :=
  ∀ (M u v : Pt) (g z h θ : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h →
    M + θ • v ∈ line[ℝ, M + g • u, M + h • u + z • v] →
    (dist (M + θ • v) M ≤ dist (M + z • v) (M + θ • v) →
      ∀ n p : ℝ, g < n → n < 0 → Ln M u v (M + h • u + z • v) n p →
        R (M + g • u) (M + z • v) (M + n • u) (M + p • v) < R (M + g • u) (M + z • v) M M) ∧
    (dist (M + z • v) (M + θ • v) < dist (M + θ • v) M →
      ∀ q : ℝ, dist (M + θ • v) (M + q • v) = dist (M + z • v) (M + θ • v) → q < θ →
        ∃ o : ℝ, g < o ∧ o < 0 ∧ Ln M u v (M + h • u + z • v) o q ∧
          (∀ n p : ℝ, g < n → n ≤ 0 → Ln M u v (M + h • u + z • v) n p → n ≠ o →
            R (M + g • u) (M + z • v) (M + n • u) (M + p • v) <
              R (M + g • u) (M + z • v) (M + o • u) (M + q • v)) ∧
          (∀ n p : ℝ, o < n → n < 0 → Ln M u v (M + h • u + z • v) n p →
            R (M + g • u) (M + z • v) M M < R (M + g • u) (M + z • v) (M + n • u) (M + p • v)))

theorem c05_true : c05 := by
  intro M u v g z h θ hD hg hz hh hΘ
  have hθ := theta hD hΘ
  have hhg : 0 < h - g := by linarith
  have hθ0 : 0 < θ := by nlinarith [mul_pos (neg_pos.2 hg) hz]
  have hθz : θ < z := by nlinarith [mul_pos hz hh]
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (v_ne hD)
  have hc := cpos hD
  have dΘM : dist (M + θ • v) M = θ * ‖v‖ := by rw [dist_M, abs_of_pos hθ0]
  have dZΘ : dist (M + z • v) (M + θ • v) = (z - θ) * ‖v‖ := by
    rw [dist_u, abs_of_neg (by linarith)]; ring
  have hMM := R_MM (M := M) (u := u) (v := v) hg hz
  have Q0 := Q23 (n := 0) (p := 0) (by ring) hθ hz hz
  refine ⟨fun hle n p hgn hn0 hL => ?_, fun hlt q hq hqθ => ?_⟩
  · rw [dΘM, dZΘ] at hle
    have hθm : θ ≤ z - θ := le_of_mul_le_mul_right hle hv
    have hcol := col_eq hD hL
    have hp0 : 0 < p := p_pos hcol hn0 hh hz
    have hpθ : p < θ := p_lt hcol hθ hgn (by linarith) hz hh
    rw [R_eq hgn (by linarith), hMM]
    refine mul_lt_mul_of_pos_right ?_ hc
    rw [Q23 hcol hθ (by linarith) (by linarith), Q0]
    refine mul_lt_mul_of_pos_left ?_ hhg
    refine G_lt (by linarith) (by linarith) (by linarith) (by linarith) ?_
    nlinarith [mul_lt_mul_of_pos_right (show θ - p < θ by linarith) hθ0,
      mul_le_mul hθm hθm hθ0.le (by linarith : (0:ℝ) ≤ z - θ)]
  · rw [dΘM, dZΘ] at hlt
    have hmθ : z - θ < θ := lt_of_mul_lt_mul_right hlt hv.le
    rw [dist_u, abs_of_neg (by linarith), dZΘ] at hq
    have hqm : θ - q = z - θ := by have := mul_right_cancel₀ hv.ne' hq; linarith
    have hq0 : 0 < q := by linarith
    obtain ⟨o, hgo, ho0, hcolo⟩ := o_neg hθ hg hh hq0 hqθ hθz
    refine ⟨o, hgo, ho0, col_of hq0.ne' hcolo, ?_, ?_⟩
    · intro n p hgn hn0 hL hno
      have hcol := col_eq hD hL
      have hp0 : 0 ≤ p := p_nonneg hcol hn0 hh hz
      have hpθ : p < θ := p_lt hcol hθ hgn (by linarith) hz hh
      have hpq : p ≠ q := fun e => hno (n_uniq hcol (e ▸ hcolo) (by linarith))
      rw [R_eq hgn (by linarith), R_eq hgo (by linarith)]
      refine mul_lt_mul_of_pos_right ?_ hc
      rw [Q23 hcol hθ (by linarith) (by linarith), Q23 hcolo hθ (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_left ?_ hhg
      rcases lt_or_gt_of_ne (show θ - p ≠ θ - q by intro e; exact hpq (by linarith)) with hl | hl
      · exact G_lt (by linarith) (by linarith) (by linarith) hl (by nlinarith)
      · exact G_gt (by linarith) (by linarith) (by linarith) hl (by nlinarith)
    · intro n p hon hn0 hL
      have hcol := col_eq hD hL
      have hp0 : 0 < p := p_pos hcol hn0 hh hz
      have hpq : p < q := p_mono hcolo hcol hon (by linarith) hz hh
      rw [hMM, R_eq (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_right ?_ hc
      rw [Q0, Q23 hcol hθ (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_left ?_ hhg
      exact G_gt (by linarith) (by linarith) (by linarith) (by linarith) (by nlinarith)

/-- **apollonius-cutting-off-of-a-ratio-ii-2-3c** (Lib. II, Loc. 2, Cas. 3, composition). "`ZΘ` will be either
less than `ΘM` or greater. First let `ZΘ` be not less than `ΘM` … If the ratio given to be constructed is the
ratio `ΓM : MZ`, the line `HM` satisfies the problem. But if the ratio be greater than `ΓM : MZ`, the problem
will not be constructed … But if it be less than `ΓM : MZ`, it will be constructed in one way only. … Now let
`ZΘ` be less than `ΘM`; let `ΘN` be made equal to `ZΘ`, and join `HN`, produced to `O` … if the ratio proposed
for composition be equal to the ratio `ΓO : ZN`, the line `HO` alone satisfies the problem … if greater, it will
not be constructed … But if it be less than `ΓO : ZN`, but greater than `ΓM : MZ`, the problem can be done in two
ways, namely on either side of the line `HNO`. But if it be not greater than `ΓM : MZ`, then it will be composed
in one way only, namely between `O` and `Γ` … If it be equal, the line `HM` does it; if less, the line falls
beyond `HM` and does not satisfy the problem." -/
def c06 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h θ : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h →
    a₁ ≠ a₂ → b₁ ≠ b₂ → M + θ • v ∈ line[ℝ, M + g • u, M + h • u + z • v] →
    let H := M + h • u + z • v
    let Γ := M + g • u
    let Z := M + z • v
    let ρ := dist a₁ a₂ / dist b₁ b₂
    let S := {n : ℝ | ∃ p, g < n ∧ n ≤ 0 ∧ Ln M u v H n p ∧ R Γ Z (M + n • u) (M + p • v) = ρ}
    (∀ n p : ℝ, g < n → n ≤ 0 → Ln M u v H n p → R Γ Z (M + n • u) (M + p • v) = ρ →
      Con M u v Γ Z H a₁ a₂ b₁ b₂ n p) ∧
    (dist (M + θ • v) M ≤ dist Z (M + θ • v) →
      (ρ = R Γ Z M M → (0 : ℝ) ∈ S) ∧ (R Γ Z M M < ρ → S = ∅) ∧ (ρ < R Γ Z M M → S.encard = 1)) ∧
    (dist Z (M + θ • v) < dist (M + θ • v) M →
      ∀ q o : ℝ, dist (M + θ • v) (M + q • v) = dist Z (M + θ • v) → q < θ → Ln M u v H o q →
        (ρ = R Γ Z (M + o • u) (M + q • v) → S = {o}) ∧
        (R Γ Z (M + o • u) (M + q • v) < ρ → S = ∅) ∧
        (R Γ Z M M < ρ → ρ < R Γ Z (M + o • u) (M + q • v) → S.encard = 2) ∧
        (ρ ≤ R Γ Z M M → {n ∈ S | n < o}.encard = 1) ∧
        (ρ = R Γ Z M M → (0 : ℝ) ∈ S) ∧
        (ρ < R Γ Z M M → S.encard = 1))

/-- **apollonius-cutting-off-of-a-ratio-ii-2-4** (Lib. II, Loc. 2, Cas. 4). "Let the line `HP` now be drawn,
according to the fourth case, cutting off from `ΓB`, `ZΔ` the ratio `ΓN : ZP` equal to the given ratio. … That
line `HP` is given in position, by what was shown in the first book, for the third case of the fifth locus." -/
def c07 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h →
    a₁ ≠ a₂ → b₁ ≠ b₂ →
    ∀ n p : ℝ, 0 ≤ n → p ≤ 0 → Ln M u v (M + h • u + z • v) n p →
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
      Con M u v (M + g • u) (M + z • v) (M + h • u + z • v) a₁ a₂ b₁ b₂ n p

theorem c07_true : c07 := by
  intro M u v a₁ a₂ b₁ b₂ g z h hD _ hz hh _ hb n p _ hp hL hR
  exact anal_pt hD hz.ne' hh.ne' hb (by linarith) hL hR

/-- **apollonius-cutting-off-of-a-ratio-ii-2-4max** (Lib. II, Loc. 2, Cas. 4, determination). "The line `ZΘ` can
be either greater or less than `ΘM`: first let it be not greater than `ΘM`. Join `HM`, and I say that the line
`HM` cuts off the ratio `ΓM : MZ` greater than any other line through `H` meeting `ΔM`. … Now let `ZΘ` be
greater than `ΘM`, and let the line `ΘP` be made equal to `ZΘ`; and joining `HP`, I say that the line `HP` cuts
off the ratio `ΓN : PZ` greater than any other line through `H` meeting `MΔ`. … I say moreover that the line
`HM` cuts off the ratio `ΓM : MZ` less than any ratio cut off by a line through `H` meeting `PM` only."
(`P = M + q • v` beyond `M`, `N = M + o • u`.) -/
def c08 : Prop :=
  ∀ (M u v : Pt) (g z h θ : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h →
    M + θ • v ∈ line[ℝ, M + g • u, M + h • u + z • v] →
    (dist (M + z • v) (M + θ • v) ≤ dist (M + θ • v) M →
      ∀ n p : ℝ, 0 < n → p ≤ 0 → Ln M u v (M + h • u + z • v) n p →
        R (M + g • u) (M + z • v) (M + n • u) (M + p • v) < R (M + g • u) (M + z • v) M M) ∧
    (dist (M + θ • v) M < dist (M + z • v) (M + θ • v) →
      ∀ q : ℝ, dist (M + θ • v) (M + q • v) = dist (M + z • v) (M + θ • v) → q < θ →
        ∃ o : ℝ, 0 < o ∧ Ln M u v (M + h • u + z • v) o q ∧
          (∀ n p : ℝ, 0 ≤ n → p ≤ 0 → Ln M u v (M + h • u + z • v) n p → n ≠ o →
            R (M + g • u) (M + z • v) (M + n • u) (M + p • v) <
              R (M + g • u) (M + z • v) (M + o • u) (M + q • v)) ∧
          (∀ n p : ℝ, 0 < n → n < o → Ln M u v (M + h • u + z • v) n p →
            R (M + g • u) (M + z • v) M M < R (M + g • u) (M + z • v) (M + n • u) (M + p • v)))

theorem c08_true : c08 := by
  intro M u v g z h θ hD hg hz hh hΘ
  have hθ := theta hD hΘ
  have hhg : 0 < h - g := by linarith
  have hθ0 : 0 < θ := by nlinarith [mul_pos (neg_pos.2 hg) hz]
  have hθz : θ < z := by nlinarith [mul_pos hz hh]
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (v_ne hD)
  have hc := cpos hD
  have dΘM : dist (M + θ • v) M = θ * ‖v‖ := by rw [dist_M, abs_of_pos hθ0]
  have dZΘ : dist (M + z • v) (M + θ • v) = (z - θ) * ‖v‖ := by
    rw [dist_u, abs_of_neg (by linarith)]; ring
  have hMM := R_MM (M := M) (u := u) (v := v) hg hz
  have Q0 := Q23 (n := 0) (p := 0) (by ring) hθ hz hz
  refine ⟨fun hle n p hn0 hp0 hL => ?_, fun hlt q hq hqθ => ?_⟩
  · rw [dΘM, dZΘ] at hle
    have hθm : z - θ ≤ θ := le_of_mul_le_mul_right hle hv
    have hcol := col_eq hD hL
    have hnh : n < h := nh_of hcol hn0.le hp0 hh hz
    have hp : p < 0 := by nlinarith
    rw [R_eq (by linarith) (by linarith), hMM]
    refine mul_lt_mul_of_pos_right ?_ hc
    rw [Q23 hcol hθ (by linarith) (by linarith), Q0]
    refine mul_lt_mul_of_pos_left ?_ hhg
    refine G_gt (by linarith) (by linarith) (by linarith) (by linarith) ?_
    nlinarith [mul_le_mul hθm hθm (by linarith : (0:ℝ) ≤ z - θ) hθ0.le,
      mul_lt_mul_of_pos_left (show θ < θ - p by linarith) hθ0]
  · rw [dΘM, dZΘ] at hlt
    have hmθ : θ < z - θ := lt_of_mul_lt_mul_right hlt hv.le
    rw [dist_u, abs_of_neg (by linarith), dZΘ] at hq
    have hqm : θ - q = z - θ := by have := mul_right_cancel₀ hv.ne' hq; linarith
    have hq0 : q < 0 := by linarith
    obtain ⟨o, ho0, hoh, hcolo⟩ := o_pos hh hz hq0
    refine ⟨o, ho0, col_of hq0.ne hcolo, ?_, ?_⟩
    · intro n p hn0 hp0 hL hno
      have hcol := col_eq hD hL
      have hnh : n < h := nh_of hcol hn0 hp0 hh hz
      have hpq : p ≠ q := fun e => hno (n_uniq hcol (e ▸ hcolo) (by linarith))
      rw [R_eq (by linarith) (by linarith), R_eq (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_right ?_ hc
      rw [Q23 hcol hθ (by linarith) (by linarith), Q23 hcolo hθ (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_left ?_ hhg
      rcases lt_or_gt_of_ne (show θ - p ≠ θ - q by intro e; exact hpq (by linarith)) with hl | hl
      · exact G_lt (by linarith) (by linarith) (by linarith) hl (by nlinarith)
      · exact G_gt (by linarith) (by linarith) (by linarith) hl (by nlinarith)
    · intro n p hn0 hno hL
      have hcol := col_eq hD hL
      have hqp : q < p := p_mono hcol hcolo hno hoh hz hh
      have hp : p < 0 := by
        have := p_mono (n₁ := 0) (p₁ := 0) (by ring) hcol hn0 (by linarith) hz hh
        linarith
      rw [hMM, R_eq (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_right ?_ hc
      rw [Q0, Q23 hcol hθ (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_left ?_ hhg
      exact G_lt (by linarith) (by linarith) (by linarith) (by linarith) (by nlinarith)

/-- **apollonius-cutting-off-of-a-ratio-ii-2-4c** (Lib. II, Loc. 2, Cas. 4, composition). "`ZΘ` can be either
greater or less than `ΘM`. First let `ZΘ` be not greater than `ΘM` … if the given ratio be equal to `ΓM : MZ`,
the line `HM` alone solves the problem … If the proposed ratio be greater, the problem cannot be composed …
But if a lesser ratio be proposed, it can be done in one way only. … Let `ZΘ` be greater than `ΘM`; let `ΘP` be
made equal to it … If the given ratio be equal to `ΓN : PZ`, the line `HP` alone solves the problem. If a ratio
greater than `ΓN : PZ` be proposed, the problem cannot be constructed … But if a ratio less than `ΓN : PZ`, but
greater than `ΓM : MZ`, be proposed, the problem will be constructed in two ways, since two lines can be drawn on
either side of `HP` which, meeting `MΔ`, satisfy the proposition. But if the ratio be not greater than `ΓM : MZ`,
then the problem has a single solution … of the two lines on either side of `HP`, one meets `MΔ` and satisfies the
problem; the other does not, since it meets not `PM` but `MΘ`." (For a ratio equal to `ΓM : MZ` the line `HM`
also cuts it off; the single solution of that clause is the one beyond `HP`.) -/
def c09 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h θ : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h →
    a₁ ≠ a₂ → b₁ ≠ b₂ → M + θ • v ∈ line[ℝ, M + g • u, M + h • u + z • v] →
    let H := M + h • u + z • v
    let Γ := M + g • u
    let Z := M + z • v
    let ρ := dist a₁ a₂ / dist b₁ b₂
    let S := {n : ℝ | ∃ p, 0 ≤ n ∧ p ≤ 0 ∧ Ln M u v H n p ∧ R Γ Z (M + n • u) (M + p • v) = ρ}
    (∀ n p : ℝ, 0 ≤ n → p ≤ 0 → Ln M u v H n p → R Γ Z (M + n • u) (M + p • v) = ρ →
      Con M u v Γ Z H a₁ a₂ b₁ b₂ n p) ∧
    (dist Z (M + θ • v) ≤ dist (M + θ • v) M →
      (ρ = R Γ Z M M → S = {0}) ∧ (R Γ Z M M < ρ → S = ∅) ∧ (ρ < R Γ Z M M → S.encard = 1)) ∧
    (dist (M + θ • v) M < dist Z (M + θ • v) →
      ∀ q o : ℝ, dist (M + θ • v) (M + q • v) = dist Z (M + θ • v) → q < θ → Ln M u v H o q →
        (ρ = R Γ Z (M + o • u) (M + q • v) → S = {o}) ∧
        (R Γ Z (M + o • u) (M + q • v) < ρ → S = ∅) ∧
        (R Γ Z M M < ρ → ρ < R Γ Z (M + o • u) (M + q • v) → S.encard = 2) ∧
        (ρ < R Γ Z M M → S.encard = 1) ∧
        (ρ ≤ R Γ Z M M → {n ∈ S | o < n}.encard = 1))

/-! ## Locus 3 (`0 < k < z`) -/

/-- **apollonius-cutting-off-of-a-ratio-ii-3-1** (Lib. II, Loc. 3, Cas. 1). "Now let the straight line drawn
through `H` parallel to `AB` meet the other line `ME` short of `Z`, i.e. between it and `M`, like the line `HK`;
and it is manifest that lines can be drawn through `H` in five different cases. Case I. Let the line `ab` be
drawn first, according to the first case, cutting off the segments `Γa`, `bZ` in the given ratio. … The line `aHb`
is given in position, by the first case of the seventh locus, and it has no limits. It will be constructed by
what is taught there." (Case 1: from `ΓB`, `ZE`.) Moreover every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14). -/
def c10 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → 0 < k → k < z →
    a₁ ≠ a₂ → b₁ ≠ b₂ →
    (∃ n p : ℝ, g < n ∧ z < p ∧ Ln M u v (M + h • u + k • v) n p ∧
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ ∧
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p) ∧
    ∀ n p : ℝ, g < n → z < p → Ln M u v (M + h • u + k • v) n p →
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

theorem c10_true : c10 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k hD hg hz hh hk hkz ha hb
  refine ⟨?_, fun n p _ h2 hL hR => anal_pt hD hk.ne' hh.ne' hb h2.ne' hL hR⟩
  have hρ : 0 < dist a₁ a₂ / dist b₁ b₂ * (‖v‖ / ‖u‖) :=
    mul_pos (div_pos (dist_pos.2 ha) (dist_pos.2 hb)) (div_pos (norm_pos_iff.2 (v_ne hD)) (norm_pos_iff.2 (u_ne hD)))
  set ρ := dist a₁ a₂ / dist b₁ b₂ * (‖v‖ / ‖u‖) with hρdef
  have hzk : 0 < z - k := by linarith
  have hzk' : z - k ≠ 0 := hzk.ne'
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = z * h / (z - k) := ⟨_, rfl⟩
  have hTh : T - h = k * h / (z - k) := by rw [hT]; field_simp; ring
  have hTh0 : 0 < T - h := by rw [hTh]; positivity
  have hAT : (k - z) * T + z * h = 0 := by rw [hT]; field_simp; ring
  obtain ⟨n, ⟨hn1, hn2⟩, hFn⟩ : ∃ n ∈ Set.Ioo h T, (n - g) * (n - h) - ρ * ((k - z) * n + z * h) = 0 := by
    have hc : ContinuousOn (fun n : ℝ => (n - g) * (n - h) - ρ * ((k - z) * n + z * h)) (Set.Icc h T) := by
      fun_prop
    refine intermediate_value_Ioo (by linarith) hc ⟨?_, ?_⟩
    · nlinarith [mul_pos (mul_pos hρ hk) hh]
    · rw [hAT, mul_zero, sub_zero]
      exact mul_pos (by linarith) hTh0
  have hnh : n - h ≠ 0 := by linarith
  have hA : 0 < (k - z) * n + z * h := by nlinarith
  have key : n - g = ρ * (((k - z) * n + z * h) / (n - h)) := by
    rw [mul_div_assoc', eq_div_iff hnh]; linear_combination hFn
  have hpz : 0 < k * n / (n - h) - z := by
    rw [pz_eq hnh]; exact div_pos hA (by linarith)
  have hp0 : 0 < k * n / (n - h) := by linarith
  refine ⟨n, k * n / (n - h), by linarith, by linarith, ?_⟩
  refine fin hD hk.ne' hh.ne' hb hp0.ne' (by linarith) (hcol_of hnh) ?_
  rw [abs_of_pos (by linarith : 0 < n - g), abs_of_pos hpz, pz_eq hnh, key]

/-- **apollonius-cutting-off-of-a-ratio-ii-3-2** (Lib. II, Loc. 3, Cas. 2). "Let the line `ab` be drawn according
to the second case, cutting off the given ratio `Γa : bZ`. … the line `ab` will also be given in position, by the
second case of the seventh locus." (Case 2: lines meeting `AB` beyond `Γ` towards `B` and `KZ`.) -/
def c11 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → 0 < k → k < z →
    a₁ ≠ a₂ → b₁ ≠ b₂ →
    ∀ n p : ℝ, g < n → k < p → p < z → Ln M u v (M + h • u + k • v) n p →
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

theorem c11_true : c11 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k hD _ _ hh hk _ _ hb n p _ _ hpz hL hR
  exact anal_pt hD hk.ne' hh.ne' hb hpz.ne hL hR

/-- **apollonius-cutting-off-of-a-ratio-ii-3-2min** (Lib. II, Loc. 3, Cas. 2, determination). "Let `ΘB` be taken
a mean proportional between `ZΘ`, `ΘK`; and joining `HB`, produced to `a`, I say that the line `ab` cuts off the
ratio `Γa : bZ` less than any other ratio which can be cut off by lines drawn through `H` and meeting `KZ`."
(`B = M + β • v` between `K` and `Z`, `a = M + a • u`.) -/
def c12 : Prop :=
  ∀ (M u v : Pt) (g z h k θ : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → 0 < k → k < z →
    M + θ • v ∈ line[ℝ, M + g • u, M + h • u + k • v] →
    ∀ β : ℝ, dist (M + θ • v) (M + β • v) =
        √(dist (M + z • v) (M + θ • v) * dist (M + θ • v) (M + k • v)) → θ < β →
      ∃ a : ℝ, g < a ∧ Ln M u v (M + h • u + k • v) a β ∧
        ∀ n p : ℝ, k < p → p < z → Ln M u v (M + h • u + k • v) n p → p ≠ β →
          R (M + g • u) (M + z • v) (M + a • u) (M + β • v) <
            R (M + g • u) (M + z • v) (M + n • u) (M + p • v)

theorem c12_true : c12 := by
  intro M u v g z h k θ hD hg hz hh hk hkz hΘ β hβ hθβ
  have hθ := theta hD hΘ
  have hhg : 0 < h - g := by linarith
  have hθ0 : 0 < θ := by nlinarith [mul_pos (neg_pos.2 hg) hk]
  have hkθ : (k - θ) * (h - g) = k * h := by linear_combination (-1 : ℝ) * hθ
  have hθk : θ < k := by nlinarith [mul_pos hk hh]
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (v_ne hD)
  have hc := cpos hD
  have dZΘ : dist (M + z • v) (M + θ • v) = (z - θ) * ‖v‖ := by
    rw [dist_u, abs_of_neg (by linarith)]; ring
  have dΘK : dist (M + θ • v) (M + k • v) = (k - θ) * ‖v‖ := by
    rw [dist_u, abs_of_pos (by linarith)]
  set m := √((z - θ) * (k - θ)) with hmdef
  have hm2 : m ^ 2 = (z - θ) * (k - θ) := Real.sq_sqrt (by nlinarith)
  have hm0 : 0 < m := Real.sqrt_pos.2 (by nlinarith)
  have hmp : √(dist (M + z • v) (M + θ • v) * dist (M + θ • v) (M + k • v)) = m * ‖v‖ := by
    rw [dZΘ, dΘK, show (z - θ) * ‖v‖ * ((k - θ) * ‖v‖) = (z - θ) * (k - θ) * ‖v‖ ^ 2 by ring,
      Real.sqrt_mul (by nlinarith), Real.sqrt_sq (norm_nonneg _)]
  rw [dist_u, abs_of_pos (by linarith), hmp] at hβ
  have hβm : β - θ = m := mul_right_cancel₀ hv.ne' hβ
  have hm1 : k - θ < m := by nlinarith
  have hm3 : m < z - θ := by nlinarith
  have hβk : k < β := by linarith
  have hβz : β < z := by linarith
  have hβk' : β - k ≠ 0 := by linarith
  have hacol : (h * β / (β - k) - h) * β = k * (h * β / (β - k)) := by field_simp; ring
  have ha0 : 0 < h * β / (β - k) := div_pos (mul_pos hh (by linarith)) (by linarith)
  refine ⟨h * β / (β - k), by linarith, col_of (by linarith) hacol, ?_⟩
  intro n p hkp hpz hL hpβ
  have hcol := col_eq hD hL
  have hn0 : 0 < n := by nlinarith [mul_pos hh (by linarith : (0:ℝ) < p)]
  rw [R_eq (by linarith) hβz, R_eq (by linarith) hpz]
  refine mul_lt_mul_of_pos_right ?_ hc
  rw [QJ hacol hθ hβk, QJ hcol hθ hkp]
  refine mul_lt_mul_of_pos_left ?_ hhg
  rcases lt_or_gt_of_ne (show p - θ ≠ β - θ by intro e; exact hpβ (by linarith)) with hl | hl
  · exact J_dec (by linarith) (by linarith) hl (by linarith) (by nlinarith)
  · exact J_inc (by linarith) (by linarith) hl (by linarith) (by nlinarith)

/-- **apollonius-cutting-off-of-a-ratio-ii-3-2c** (Lib. II, Loc. 3, Cas. 2, composition). "Let `ΘB` be a mean
proportional between the lines `ZΘ`, `ΘK`, and join `HB` produced to `a`. I say that the line `ab` will cut off
the ratio `Γa : BZ` less than any other ratio which any other line drawn through `H` and meeting `KZ` can cut off.
If the ratio proposed for construction be equal to the ratio `Γa : ZB`, then the line `ab` alone solves the
problem; if it be less, the composition cannot be made. But if it be greater, it will be composed in two ways, on
either side of `ab`." -/
def c13 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k θ : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → 0 < k → k < z →
    a₁ ≠ a₂ → b₁ ≠ b₂ → M + θ • v ∈ line[ℝ, M + g • u, M + h • u + k • v] →
    let H := M + h • u + k • v
    let Γ := M + g • u
    let Z := M + z • v
    let ρ := dist a₁ a₂ / dist b₁ b₂
    let S := {n : ℝ | ∃ p, k < p ∧ p < z ∧ Ln M u v H n p ∧ R Γ Z (M + n • u) (M + p • v) = ρ}
    (∀ n p : ℝ, k < p → p < z → Ln M u v H n p → R Γ Z (M + n • u) (M + p • v) = ρ →
      Con M u v Γ Z H a₁ a₂ b₁ b₂ n p) ∧
    ∀ β a : ℝ, dist (M + θ • v) (M + β • v) = √(dist Z (M + θ • v) * dist (M + θ • v) (M + k • v)) →
      θ < β → Ln M u v H a β →
      (ρ = R Γ Z (M + a • u) (M + β • v) → S = {a}) ∧
      (ρ < R Γ Z (M + a • u) (M + β • v) → S = ∅) ∧
      (R Γ Z (M + a • u) (M + β • v) < ρ → ∃ n₁ n₂ : ℝ, n₁ < a ∧ a < n₂ ∧ S = {n₁, n₂})

/-- **apollonius-cutting-off-of-a-ratio-ii-3-3** (Lib. II, Loc. 3, Cas. 3). "Now let a line be drawn according to
the third case, cutting off the given ratio. … the line is given in position, by the third case of the seventh
locus, which has no limits; and so the composition is manifest." (Case 3: from `ΓA`, `ZΔ`.) Moreover every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14). -/
def c14 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → 0 < k → k < z →
    a₁ ≠ a₂ → b₁ ≠ b₂ →
    (∃ n p : ℝ, n < g ∧ p < z ∧ Ln M u v (M + h • u + k • v) n p ∧
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ ∧
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p) ∧
    ∀ n p : ℝ, n < g → p < z → Ln M u v (M + h • u + k • v) n p →
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

theorem c14_true : c14 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k hD hg hz hh hk hkz ha hb
  refine ⟨?_, fun n p _ h2 hL hR => anal_pt hD hk.ne' hh.ne' hb h2.ne hL hR⟩
  have hρ : 0 < dist a₁ a₂ / dist b₁ b₂ * (‖v‖ / ‖u‖) :=
    mul_pos (div_pos (dist_pos.2 ha) (dist_pos.2 hb)) (div_pos (norm_pos_iff.2 (v_ne hD)) (norm_pos_iff.2 (u_ne hD)))
  set ρ := dist a₁ a₂ / dist b₁ b₂ * (‖v‖ / ‖u‖) with hρdef
  have hC0 : 0 < ρ * ((k - z) * g + z * h) := mul_pos hρ (by nlinarith)
  have hzk : 0 < ρ * (z - k) := mul_pos hρ (by linarith)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 + ρ * (z - k) + ρ * ((k - z) * g + z * h) := ⟨_, rfl⟩
  obtain ⟨n, ⟨hn1, hn2⟩, hFn⟩ : ∃ n ∈ Set.Ioo (g - T) g, (n - g) * (n - h) - ρ * ((k - z) * n + z * h) = 0 := by
    have hc : ContinuousOn (fun n : ℝ => (n - g) * (n - h) - ρ * ((k - z) * n + z * h)) (Set.Icc (g - T) g) := by
      fun_prop
    refine intermediate_value_Ioo' (by linarith) hc ⟨?_, ?_⟩
    · nlinarith
    · have e : (g - T - g) * (g - T - h) - ρ * ((k - z) * (g - T) + z * h) =
          T + (h - g) * T + ρ * ((k - z) * g + z * h) * (T - 1) := by rw [hT]; ring
      rw [e]
      nlinarith [mul_pos (by linarith : (0:ℝ) < h - g) (by linarith : (0:ℝ) < T),
        mul_nonneg hC0.le (by linarith : (0:ℝ) ≤ T - 1)]
  have hnh : n - h ≠ 0 := by linarith
  have hn0 : n < 0 := by linarith
  have hA : 0 < (k - z) * n + z * h := by nlinarith
  have key : n - g = ρ * (((k - z) * n + z * h) / (n - h)) := by
    rw [mul_div_assoc', eq_div_iff hnh]; linear_combination hFn
  have hpz : k * n / (n - h) - z < 0 := by
    rw [pz_eq hnh]; exact div_neg_of_pos_of_neg hA (by linarith)
  have hp0 : 0 < k * n / (n - h) := div_pos_of_neg_of_neg (by nlinarith) (by linarith)
  refine ⟨n, k * n / (n - h), hn2, by linarith, ?_⟩
  refine fin hD hk.ne' hh.ne' hb hp0.ne' (by linarith) (hcol_of hnh) ?_
  rw [abs_of_neg (by linarith : n - g < 0), abs_of_neg hpz, pz_eq hnh, key]
  ring

/-- **apollonius-cutting-off-of-a-ratio-ii-3-4** (Lib. II, Loc. 3, Cas. 4). "Let the line `HN` now be drawn,
according to the fourth mode, cutting off the given ratio `ΓN : ΛZ`. … whence the line `HN` is given in position;
for it is reduced to the fourth case of the seventh locus." (Case 4: from `ΓM`, `MZ`.) -/
def c15 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → 0 < k → k < z →
    a₁ ≠ a₂ → b₁ ≠ b₂ →
    ∀ n p : ℝ, g < n → n ≤ 0 → 0 ≤ p → p < z → Ln M u v (M + h • u + k • v) n p →
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

theorem c15_true : c15 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k hD _ _ hh hk _ _ hb n p _ _ _ hpz hL hR
  exact anal_pt hD hk.ne' hh.ne' hb hpz.ne hL hR

/-- **apollonius-cutting-off-of-a-ratio-ii-3-4max** (Lib. II, Loc. 3, Cas. 4, determination). "Let a mean
proportional be taken between `ZΘ` and `ΘK`. This will be either less than the line `ΘM`, or not less: first let
it be not less. Join `HM`, and I say that the line `HM` cuts off the ratio `ΓM : MZ` greater than any ratio cut off
by any line drawn through `H` and meeting `ΓM`. … Now let the mean proportional between `ZΘ` and `ΘK` be less than
`ΘM`, as `ΘΛ`. Join `HM`, `HΛ`, and produce `HΛ` to `a`. I say that the line `Ha` cuts off the ratio `Γa : ΛZ`
greater than any other ratio cut off by any line drawn through `H` meeting the whole line `ΓM`; and that the line
`HM` cuts off the ratio `ΓM : MZ` less than any other line meeting `aM`." (`Λ = M + q • v`, `a = M + o • u`.) -/
def c16 : Prop :=
  ∀ (M u v : Pt) (g z h k θ : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → 0 < k → k < z →
    M + θ • v ∈ line[ℝ, M + g • u, M + h • u + k • v] →
    (dist (M + θ • v) M ≤ √(dist (M + z • v) (M + θ • v) * dist (M + θ • v) (M + k • v)) →
      ∀ n p : ℝ, g < n → n < 0 → Ln M u v (M + h • u + k • v) n p →
        R (M + g • u) (M + z • v) (M + n • u) (M + p • v) < R (M + g • u) (M + z • v) M M) ∧
    (√(dist (M + z • v) (M + θ • v) * dist (M + θ • v) (M + k • v)) < dist (M + θ • v) M →
      ∀ q : ℝ, dist (M + θ • v) (M + q • v) =
          √(dist (M + z • v) (M + θ • v) * dist (M + θ • v) (M + k • v)) → q < θ →
        ∃ o : ℝ, g < o ∧ o < 0 ∧ Ln M u v (M + h • u + k • v) o q ∧
          (∀ n p : ℝ, g < n → n ≤ 0 → Ln M u v (M + h • u + k • v) n p → n ≠ o →
            R (M + g • u) (M + z • v) (M + n • u) (M + p • v) <
              R (M + g • u) (M + z • v) (M + o • u) (M + q • v)) ∧
          (∀ n p : ℝ, o < n → n < 0 → Ln M u v (M + h • u + k • v) n p →
            R (M + g • u) (M + z • v) M M < R (M + g • u) (M + z • v) (M + n • u) (M + p • v)))

theorem c16_true : c16 := by
  intro M u v g z h k θ hD hg hz hh hk hkz hΘ
  have hθ := theta hD hΘ
  have hhg : 0 < h - g := by linarith
  have hθ0 : 0 < θ := by nlinarith [mul_pos (neg_pos.2 hg) hk]
  have hθk : θ < k := by nlinarith [mul_pos hk hh]
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (v_ne hD)
  have hc := cpos hD
  have dΘM : dist (M + θ • v) M = θ * ‖v‖ := by rw [dist_M, abs_of_pos hθ0]
  have dZΘ : dist (M + z • v) (M + θ • v) = (z - θ) * ‖v‖ := by
    rw [dist_u, abs_of_neg (by linarith)]; ring
  have dΘK : dist (M + θ • v) (M + k • v) = (k - θ) * ‖v‖ := by
    rw [dist_u, abs_of_pos (by linarith)]
  set m := √((z - θ) * (k - θ)) with hmdef
  have hm2 : m ^ 2 = (z - θ) * (k - θ) := Real.sq_sqrt (by nlinarith)
  have hm0 : 0 < m := Real.sqrt_pos.2 (by nlinarith)
  have hmp : √(dist (M + z • v) (M + θ • v) * dist (M + θ • v) (M + k • v)) = m * ‖v‖ := by
    rw [dZΘ, dΘK, show (z - θ) * ‖v‖ * ((k - θ) * ‖v‖) = (z - θ) * (k - θ) * ‖v‖ ^ 2 by ring,
      Real.sqrt_mul (by nlinarith), Real.sqrt_sq (norm_nonneg _)]
  have hMM := R_MM (M := M) (u := u) (v := v) hg hz
  have Q0 := Q23 (n := 0) (p := 0) (by ring) hθ hk hz
  rw [hmp, dΘM]
  refine ⟨fun hle n p hgn hn0 hL => ?_, fun hlt q hq hqθ => ?_⟩
  · have hθm : θ ≤ m := le_of_mul_le_mul_right hle hv
    have hcol := col_eq hD hL
    have hp0 : 0 < p := p_pos hcol hn0 hh hk
    have hpθ : p < θ := p_lt hcol hθ hgn (by linarith) hk hh
    rw [R_eq hgn (by linarith), hMM]
    refine mul_lt_mul_of_pos_right ?_ hc
    rw [Q23 hcol hθ (by linarith) (by linarith), Q0]
    refine mul_lt_mul_of_pos_left ?_ hhg
    refine G_lt (by linarith) (by linarith) (by linarith) (by linarith) ?_
    nlinarith [mul_lt_mul_of_pos_right (show θ - p < θ by linarith) hθ0, mul_le_mul hθm hθm hθ0.le hm0.le]
  · have hmθ : m < θ := lt_of_mul_lt_mul_right hlt hv.le
    rw [dist_u, abs_of_neg (by linarith)] at hq
    have hqm : θ - q = m := by have := mul_right_cancel₀ hv.ne' hq; linarith
    have hq0 : 0 < q := by linarith
    obtain ⟨o, hgo, ho0, hcolo⟩ := o_neg hθ hg hh hq0 hqθ hθk
    refine ⟨o, hgo, ho0, col_of hq0.ne' hcolo, ?_, ?_⟩
    · intro n p hgn hn0 hL hno
      have hcol := col_eq hD hL
      have hp0 : 0 ≤ p := p_nonneg hcol hn0 hh hk
      have hpθ : p < θ := p_lt hcol hθ hgn (by linarith) hk hh
      have hpq : p ≠ q := fun e => hno (n_uniq hcol (e ▸ hcolo) (by linarith))
      rw [R_eq hgn (by linarith), R_eq hgo (by linarith)]
      refine mul_lt_mul_of_pos_right ?_ hc
      rw [Q23 hcol hθ (by linarith) (by linarith), Q23 hcolo hθ (by linarith) (by linarith), hqm]
      refine mul_lt_mul_of_pos_left ?_ hhg
      rcases lt_or_gt_of_ne (show θ - p ≠ m by intro e; exact hpq (by linarith)) with hl | hl
      · exact G_lt (by linarith) (by linarith) (by linarith) hl
          (by nlinarith [mul_lt_mul_of_pos_right hl hm0])
      · exact G_gt (by linarith) (by linarith) hm0 hl (by nlinarith [mul_lt_mul_of_pos_left hl hm0])
    · intro n p hon hn0 hL
      have hcol := col_eq hD hL
      have hp0 : 0 < p := p_pos hcol hn0 hh hk
      have hpq : p < q := p_mono hcolo hcol hon (by linarith) hk hh
      rw [hMM, R_eq (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_right ?_ hc
      rw [Q0, Q23 hcol hθ (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_left ?_ hhg
      refine G_gt (by linarith) (by linarith) (by linarith) (by linarith) ?_
      nlinarith [mul_lt_mul_of_pos_left (show m < θ - p by linarith) hm0,
        mul_lt_mul_of_pos_right (show m < θ by linarith) (show (0:ℝ) < θ - p by linarith)]

/-- **apollonius-cutting-off-of-a-ratio-ii-3-4c** (Lib. II, Loc. 3, Cas. 4, composition). "The mean proportional
between `ZΘ`, `ΘK` will be either less than `MΘ`, or not less. First let it be not less. Join `HM`; … if the
ratio given for construction be equal to the ratio `ΓM : MZ`, the line `HM`, and it alone, solves the problem. But
if the ratio be less, the problem will be constructed in one way only. … Now let the mean proportional between
`ZΘ` and `ΘK` be less than the line `ΘM`; let it be `ΘN`. Join `HM`, `HN`, and produce `HN` to `Σ`; … If the
ratio proposed for construction be equal to the ratio `ΓΣ : NZ`, it is manifest that the line `HΣ` alone will solve
the problem. If the proposed ratio be greater, it cannot be composed. But if it be less than the ratio `ΓΣ : NZ`,
but greater than `ΓM : MZ`, in this case the problem can be solved in two ways, by lines drawn on either side of
`HΣ` and meeting `ΓΣ`, `ΣM`. If the given ratio be equal to the ratio `ΓM : MZ`, it is plain also from the
determination premised that it can be solved in two ways, namely by the line `HM` and another line such as `HP`.
But if the ratio be less than `ΓM : MZ`, then one of the lines falls beyond `HM`, and so does not satisfy the
problem." -/
def c17 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k θ : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → 0 < k → k < z →
    a₁ ≠ a₂ → b₁ ≠ b₂ → M + θ • v ∈ line[ℝ, M + g • u, M + h • u + k • v] →
    let H := M + h • u + k • v
    let Γ := M + g • u
    let Z := M + z • v
    let ρ := dist a₁ a₂ / dist b₁ b₂
    let mp := √(dist Z (M + θ • v) * dist (M + θ • v) (M + k • v))
    let S := {n : ℝ | ∃ p, g < n ∧ n ≤ 0 ∧ Ln M u v H n p ∧ R Γ Z (M + n • u) (M + p • v) = ρ}
    (∀ n p : ℝ, g < n → n ≤ 0 → Ln M u v H n p → R Γ Z (M + n • u) (M + p • v) = ρ →
      Con M u v Γ Z H a₁ a₂ b₁ b₂ n p) ∧
    (dist (M + θ • v) M ≤ mp → (ρ = R Γ Z M M → S = {0}) ∧ (ρ < R Γ Z M M → S.encard = 1)) ∧
    (mp < dist (M + θ • v) M →
      ∀ q o : ℝ, dist (M + θ • v) (M + q • v) = mp → q < θ → Ln M u v H o q →
        (ρ = R Γ Z (M + o • u) (M + q • v) → S = {o}) ∧
        (R Γ Z (M + o • u) (M + q • v) < ρ → S = ∅) ∧
        (R Γ Z M M < ρ → ρ < R Γ Z (M + o • u) (M + q • v) → S.encard = 2) ∧
        (ρ = R Γ Z M M → (0 : ℝ) ∈ S ∧ S.encard = 2) ∧
        (ρ < R Γ Z M M → S.encard = 1))

/-- **apollonius-cutting-off-of-a-ratio-ii-3-5** (Lib. II, Loc. 3, Cas. 5, with its determination). "Let the line
`HA` now be drawn according to the fifth case, cutting off the given ratio `ΓA : ΛZ`. … whence the line `HA` also
is given in position, by what was shown in the fourth case of the seventh locus, which has a determination. It is
determined in this way. Since the mean proportional between `ZΘ`, `ΘK` can be either greater than the line `ΘM`
or less, first let it be not greater. Join `HM`, and it is manifest from the preceding limitations that the line
`HM` will cut off the ratio `ΓM : MZ` greater than all the ratios cut off by lines drawn through `H` and meeting
`ΛM`. But if the mean proportional between `ZΘ`, `ΘK` be greater than the line `ΘM`, as the line `ΘΛ`, join `HΛ`,
`HM`; and it is plain from the preceding limitations that the line `HΛ` will cut off the ratio `ΓA : ΛZ` greater
than any ratio cut off by lines through `H` meeting `ΛMΘ`, and the line `HM` the ratio `ΓM : MZ` less than any
ratio cut off by lines through `H` meeting `ΛM` alone." (Case 5: lines meeting `MB` and `MΔ`; `Λ = M + q • v`,
`A = M + o • u`.) -/
def c18 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k θ : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → 0 < k → k < z →
    a₁ ≠ a₂ → b₁ ≠ b₂ → M + θ • v ∈ line[ℝ, M + g • u, M + h • u + k • v] →
    (∀ n p : ℝ, 0 ≤ n → p ≤ 0 → Ln M u v (M + h • u + k • v) n p →
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p) ∧
    (√(dist (M + z • v) (M + θ • v) * dist (M + θ • v) (M + k • v)) ≤ dist (M + θ • v) M →
      ∀ n p : ℝ, 0 < n → p ≤ 0 → Ln M u v (M + h • u + k • v) n p →
        R (M + g • u) (M + z • v) (M + n • u) (M + p • v) < R (M + g • u) (M + z • v) M M) ∧
    (dist (M + θ • v) M < √(dist (M + z • v) (M + θ • v) * dist (M + θ • v) (M + k • v)) →
      ∀ q : ℝ, dist (M + θ • v) (M + q • v) =
          √(dist (M + z • v) (M + θ • v) * dist (M + θ • v) (M + k • v)) → q < θ →
        ∃ o : ℝ, 0 < o ∧ Ln M u v (M + h • u + k • v) o q ∧
          (∀ n p : ℝ, 0 ≤ n → p ≤ 0 → Ln M u v (M + h • u + k • v) n p → n ≠ o →
            R (M + g • u) (M + z • v) (M + n • u) (M + p • v) <
              R (M + g • u) (M + z • v) (M + o • u) (M + q • v)) ∧
          (∀ n p : ℝ, 0 < n → n < o → Ln M u v (M + h • u + k • v) n p →
            R (M + g • u) (M + z • v) M M < R (M + g • u) (M + z • v) (M + n • u) (M + p • v)))

theorem c18_true : c18 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k θ hD hg hz hh hk hkz _ hb hΘ
  have hθ := theta hD hΘ
  have hhg : 0 < h - g := by linarith
  have hθ0 : 0 < θ := by nlinarith [mul_pos (neg_pos.2 hg) hk]
  have hθk : θ < k := by nlinarith [mul_pos hk hh]
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (v_ne hD)
  have hc := cpos hD
  have dΘM : dist (M + θ • v) M = θ * ‖v‖ := by rw [dist_M, abs_of_pos hθ0]
  have dZΘ : dist (M + z • v) (M + θ • v) = (z - θ) * ‖v‖ := by
    rw [dist_u, abs_of_neg (by linarith)]; ring
  have dΘK : dist (M + θ • v) (M + k • v) = (k - θ) * ‖v‖ := by
    rw [dist_u, abs_of_pos (by linarith)]
  set m := √((z - θ) * (k - θ)) with hmdef
  have hm2 : m ^ 2 = (z - θ) * (k - θ) := Real.sq_sqrt (by nlinarith)
  have hm0 : 0 < m := Real.sqrt_pos.2 (by nlinarith)
  have hmp : √(dist (M + z • v) (M + θ • v) * dist (M + θ • v) (M + k • v)) = m * ‖v‖ := by
    rw [dZΘ, dΘK, show (z - θ) * ‖v‖ * ((k - θ) * ‖v‖) = (z - θ) * (k - θ) * ‖v‖ ^ 2 by ring,
      Real.sqrt_mul (by nlinarith), Real.sqrt_sq (norm_nonneg _)]
  have hMM := R_MM (M := M) (u := u) (v := v) hg hz
  have Q0 := Q23 (n := 0) (p := 0) (by ring) hθ hk hz
  rw [hmp, dΘM]
  refine ⟨fun n p _ hp hL hR => anal_pt hD hk.ne' hh.ne' hb (by linarith) hL hR,
    fun hle n p hn0 hp0 hL => ?_, fun hlt q hq hqθ => ?_⟩
  · have hθm : m ≤ θ := le_of_mul_le_mul_right hle hv
    have hcol := col_eq hD hL
    have hnh : n < h := nh_of hcol hn0.le hp0 hh hk
    have hp : p < 0 := by nlinarith
    rw [R_eq (by linarith) (by linarith), hMM]
    refine mul_lt_mul_of_pos_right ?_ hc
    rw [Q23 hcol hθ (by linarith) (by linarith), Q0]
    refine mul_lt_mul_of_pos_left ?_ hhg
    refine G_gt (by linarith) (by linarith) (by linarith) (by linarith) ?_
    nlinarith [mul_le_mul hθm hθm hm0.le hθ0.le, mul_lt_mul_of_pos_left (show θ < θ - p by linarith) hθ0]
  · have hmθ : θ < m := lt_of_mul_lt_mul_right hlt hv.le
    rw [dist_u, abs_of_neg (by linarith)] at hq
    have hqm : θ - q = m := by have := mul_right_cancel₀ hv.ne' hq; linarith
    have hq0 : q < 0 := by linarith
    obtain ⟨o, ho0, hoh, hcolo⟩ := o_pos hh hk hq0
    refine ⟨o, ho0, col_of hq0.ne hcolo, ?_, ?_⟩
    · intro n p hn0 hp0 hL hno
      have hcol := col_eq hD hL
      have hnh : n < h := nh_of hcol hn0 hp0 hh hk
      have hpq : p ≠ q := fun e => hno (n_uniq hcol (e ▸ hcolo) (by linarith))
      rw [R_eq (by linarith) (by linarith), R_eq (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_right ?_ hc
      rw [Q23 hcol hθ (by linarith) (by linarith), Q23 hcolo hθ (by linarith) (by linarith), hqm]
      refine mul_lt_mul_of_pos_left ?_ hhg
      rcases lt_or_gt_of_ne (show θ - p ≠ m by intro e; exact hpq (by linarith)) with hl | hl
      · exact G_lt (by linarith) (by linarith) (by linarith) hl
          (by nlinarith [mul_lt_mul_of_pos_right hl hm0])
      · exact G_gt (by linarith) (by linarith) hm0 hl (by nlinarith [mul_lt_mul_of_pos_left hl hm0])
    · intro n p hn0 hno hL
      have hcol := col_eq hD hL
      have hqp : q < p := p_mono hcol hcolo hno hoh hk hh
      have hp : p < 0 := by
        have := p_mono (n₁ := 0) (p₁ := 0) (by ring) hcol hn0 (by linarith) hk hh
        linarith
      rw [hMM, R_eq (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_right ?_ hc
      rw [Q0, Q23 hcol hθ (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_left ?_ hhg
      refine G_lt (by linarith) (by linarith) (by linarith) (by linarith) ?_
      nlinarith [mul_lt_mul_of_pos_right (show θ - p < m by linarith) (show (0:ℝ) < θ by linarith),
        mul_lt_mul_of_pos_left (show θ < m by linarith) hm0]

/-- **apollonius-cutting-off-of-a-ratio-ii-3-5c** (Lib. II, Loc. 3, Cas. 5, composition). "The mean proportional
between `ZΘ` and `ΘK` will be either greater than `ΘM` or not greater. First let it be not greater. Join `HM`,
cutting off the ratio `ΓM : MZ` greater than every ratio cut off by lines through `H` meeting `ΛM`; and if the
ratio given to be composed be as `ΓM : MZ`, the line `HM` alone solves the problem. If it be greater, it cannot be
constructed. But if the ratio be less, it is plain from what precedes that only one line can be drawn which,
meeting `ΛM`, satisfies the problem. But if `ΘΛ`, the mean proportional between `ZΘ` and `ΘK`, be greater than
`ΘM`, join `HM`, `HΛ`; … if a ratio be proposed for construction as `ΓA : ΛZ`, the line `HΛ` alone will solve the
problem; and if the ratio be greater, it cannot be constructed. But if it be less than `ΓA : ΛZ`, but greater than
`ΓM : MZ`, it is manifest that the problem can be done in two ways, by lines drawn on either side of `HΛ`, meeting
`ΛM`. If it be less than `ΓM : MZ`, the problem can be solved in one way only, namely by a line cutting `ΛM`.
Lastly if the ratio be equal to `ΓM : MZ`, it will have a double solution: for the line `HM`, and also another
meeting `ΛM` beyond `Λ`, do the thing." -/
def c19 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k θ : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → 0 < k → k < z →
    a₁ ≠ a₂ → b₁ ≠ b₂ → M + θ • v ∈ line[ℝ, M + g • u, M + h • u + k • v] →
    let H := M + h • u + k • v
    let Γ := M + g • u
    let Z := M + z • v
    let ρ := dist a₁ a₂ / dist b₁ b₂
    let mp := √(dist Z (M + θ • v) * dist (M + θ • v) (M + k • v))
    let S := {n : ℝ | ∃ p, 0 ≤ n ∧ p ≤ 0 ∧ Ln M u v H n p ∧ R Γ Z (M + n • u) (M + p • v) = ρ}
    (∀ n p : ℝ, 0 ≤ n → p ≤ 0 → Ln M u v H n p → R Γ Z (M + n • u) (M + p • v) = ρ →
      Con M u v Γ Z H a₁ a₂ b₁ b₂ n p) ∧
    (mp ≤ dist (M + θ • v) M →
      (ρ = R Γ Z M M → S = {0}) ∧ (R Γ Z M M < ρ → S = ∅) ∧ (ρ < R Γ Z M M → S.encard = 1)) ∧
    (dist (M + θ • v) M < mp →
      ∀ q o : ℝ, dist (M + θ • v) (M + q • v) = mp → q < θ → Ln M u v H o q →
        (ρ = R Γ Z (M + o • u) (M + q • v) → S = {o}) ∧
        (R Γ Z (M + o • u) (M + q • v) < ρ → S = ∅) ∧
        (R Γ Z M M < ρ → ρ < R Γ Z (M + o • u) (M + q • v) → S.encard = 2) ∧
        (ρ < R Γ Z M M → S.encard = 1) ∧
        (ρ = R Γ Z M M → (0 : ℝ) ∈ S ∧ S.encard = 2))

/-! ## Locus 4 (`z < k`; `HZ` meets `AB` at `M + s • u` between `Γ` and `A`) -/

/-- **apollonius-cutting-off-of-a-ratio-ii-4-1** (Lib. II, Loc. 4, Cas. 1). "Now let the line drawn through `H`
parallel to `AB` fall beyond the point `Z`, so that `Z` is between it and the point `M`; let it be the line `HK`.
The line drawn through the points `H`, `Z` and produced will fall either on the point `Γ` itself, or between it and
the point `A`, or between it and the point `M`. Let it first fall between it and the point `A`, as the line `HΘ`;
and it is manifest that the lines drawn through `H` can be disposed in five different cases. Case I. Let the line
`NHΣ` be drawn in the first mode, cutting off the given ratio `ΓN : ZΣ`. … The line `HΛ` is given in position, by
what was shown in the first case of the sixth locus; which case has no determination. The problem will be
composed in this way …; the line `NHΛ` solves the problem." (Case 1: from `ΓB`, `ZE`.) Moreover every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14). -/
def c20 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k s : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
    M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → s < g → a₁ ≠ a₂ → b₁ ≠ b₂ →
    (∃ n p : ℝ, g < n ∧ z < p ∧ Ln M u v (M + h • u + k • v) n p ∧
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ ∧
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p) ∧
    ∀ n p : ℝ, g < n → z < p → Ln M u v (M + h • u + k • v) n p →
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

theorem c20_true : c20 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k s hD hg hz hh hkz _ _ ha hb
  refine ⟨?_, fun n p _ h2 hL hR => anal_pt hD (by linarith : (0:ℝ) < k).ne' hh.ne' hb h2.ne' hL hR⟩
  have hk : 0 < k := by linarith
  have hρ : 0 < dist a₁ a₂ / dist b₁ b₂ * (‖v‖ / ‖u‖) :=
    mul_pos (div_pos (dist_pos.2 ha) (dist_pos.2 hb)) (div_pos (norm_pos_iff.2 (v_ne hD)) (norm_pos_iff.2 (u_ne hD)))
  set ρ := dist a₁ a₂ / dist b₁ b₂ * (‖v‖ / ‖u‖) with hρdef
  have hA0 : 0 < ρ * k * h := mul_pos (mul_pos hρ hk) hh
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 + ρ * (k - z) + ρ * k * h := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT]; nlinarith [mul_pos hρ (by linarith : (0:ℝ) < k - z)]
  obtain ⟨n, ⟨hn1, hn2⟩, hFn⟩ : ∃ n ∈ Set.Ioo h (h + T), (n - g) * (n - h) - ρ * ((k - z) * n + z * h) = 0 := by
    have hc : ContinuousOn (fun n : ℝ => (n - g) * (n - h) - ρ * ((k - z) * n + z * h)) (Set.Icc h (h + T)) := by
      fun_prop
    refine intermediate_value_Ioo (by linarith) hc ⟨?_, ?_⟩
    · nlinarith
    · have e : (h + T - g) * (h + T - h) - ρ * ((k - z) * (h + T) + z * h) =
          T + (h - g) * T + ρ * k * h * (T - 1) := by rw [hT]; ring
      rw [e]
      nlinarith [mul_pos (by linarith : (0:ℝ) < h - g) (by linarith : (0:ℝ) < T),
        mul_nonneg hA0.le (by linarith : (0:ℝ) ≤ T - 1)]
  have hnh : n - h ≠ 0 := by linarith
  have hA : 0 < (k - z) * n + z * h := by nlinarith
  have key : n - g = ρ * (((k - z) * n + z * h) / (n - h)) := by
    rw [mul_div_assoc', eq_div_iff hnh]; linear_combination hFn
  have hpz : 0 < k * n / (n - h) - z := by
    rw [pz_eq hnh]; exact div_pos hA (by linarith)
  have hp0 : 0 < k * n / (n - h) := by linarith
  refine ⟨n, k * n / (n - h), by linarith, by linarith, ?_⟩
  refine fin hD hk.ne' hh.ne' hb hp0.ne' (by linarith) (hcol_of hnh) ?_
  rw [abs_of_pos (by linarith : 0 < n - g), abs_of_pos hpz, pz_eq hnh, key]

/-- **apollonius-cutting-off-of-a-ratio-ii-4-2** (Lib. II, Loc. 4, Cas. 2). "Let the line `HΛ` now be drawn,
according to the second case, cutting off the given ratio `ΓN : ZΛ`; … Draw the line `HP`, according to the
second case of the sixth locus of Book I, cutting off the given ratio `ΣP : ΓN`; so the line `HP` is given in
position." (Case 2: lines meeting `MB` and `MΔ`.) -/
def c21 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k s : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
    M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → s < g → a₁ ≠ a₂ → b₁ ≠ b₂ →
    ∀ n p : ℝ, 0 ≤ n → p ≤ 0 → Ln M u v (M + h • u + k • v) n p →
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

theorem c21_true : c21 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k s hD _ hz hh hkz _ _ _ hb n p _ hp hL hR
  exact anal_pt hD (by linarith : (0:ℝ) < k).ne' hh.ne' hb (by linarith) hL hR

/-- **apollonius-cutting-off-of-a-ratio-ii-4-2max** (Lib. II, Loc. 4, Cas. 2, determination). "It has a
determination. Since the mean proportional between `ΘΣ` and `ΣΓ` can be greater than the line `ΣM`, or not
greater: first let it be not greater, and draw the line `HM`. I say that `HM` will cut off the ratio `ΓM : MZ`
greater than any ratio that can be cut off by lines drawn through `H` and meeting `MΔ`. … But if the mean
proportional between the lines `ΘΣ`, `ΣΓ` be greater than `ΣM`, let it be the line `ΣN`. Join `HN`, produced …
I say that the line `HN` cuts off the ratio `ΓN : ZΛ` greater than any other ratio cut off by lines through `H`
meeting the whole line `MΔ`. I say moreover that the line `HM` cuts off the ratio `ΓM : MZ` less than any ratio cut
off by lines through `H` meeting `MΛ` only." (`Σ = M + s • u` where `HZ` meets `AB`; `Θ = M + h • u` where the
parallel through `H` to `ΔE` meets `AB`; `N = M + ν • u`.) -/
def c22 : Prop :=
  ∀ (M u v : Pt) (g z h k s : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
    M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → s < g →
    (√(dist (M + h • u) (M + s • u) * dist (M + s • u) (M + g • u)) ≤ dist (M + s • u) M →
      ∀ n p : ℝ, 0 < n → p ≤ 0 → Ln M u v (M + h • u + k • v) n p →
        R (M + g • u) (M + z • v) (M + n • u) (M + p • v) < R (M + g • u) (M + z • v) M M) ∧
    (dist (M + s • u) M < √(dist (M + h • u) (M + s • u) * dist (M + s • u) (M + g • u)) →
      ∀ ν : ℝ, dist (M + s • u) (M + ν • u) = √(dist (M + h • u) (M + s • u) * dist (M + s • u) (M + g • u)) →
        s < ν →
        ∃ p₀ : ℝ, 0 < ν ∧ p₀ < 0 ∧ Ln M u v (M + h • u + k • v) ν p₀ ∧
          (∀ n p : ℝ, 0 ≤ n → p ≤ 0 → Ln M u v (M + h • u + k • v) n p → n ≠ ν →
            R (M + g • u) (M + z • v) (M + n • u) (M + p • v) <
              R (M + g • u) (M + z • v) (M + ν • u) (M + p₀ • v)) ∧
          (∀ n p : ℝ, 0 < n → n < ν → Ln M u v (M + h • u + k • v) n p →
            R (M + g • u) (M + z • v) M M < R (M + g • u) (M + z • v) (M + n • u) (M + p • v)))

theorem c22_true : c22 := by
  intro M u v g z h k s hD hg hz hh hkz hS hsg
  have hs := sigma hD hS
  have hk : 0 < k := by linarith
  have hkz' : 0 < k - z := by linarith
  have hu : 0 < ‖u‖ := norm_pos_iff.2 (u_ne hD)
  have hc := cpos hD
  have d1 : dist (M + h • u) (M + s • u) = (h - s) * ‖u‖ := by rw [dist_u, abs_of_neg (by linarith)]; ring
  have d2 : dist (M + s • u) (M + g • u) = (g - s) * ‖u‖ := by rw [dist_u, abs_of_pos (by linarith)]
  have d3 : dist (M + s • u) M = (-s) * ‖u‖ := by rw [dist_M, abs_of_neg (by linarith)]
  set m := √((h - s) * (g - s)) with hmdef
  have hm2 : m ^ 2 = (h - s) * (g - s) := Real.sq_sqrt (by nlinarith)
  have hm0 : 0 < m := Real.sqrt_pos.2 (by nlinarith)
  have hmp : √(dist (M + h • u) (M + s • u) * dist (M + s • u) (M + g • u)) = m * ‖u‖ := by
    rw [d1, d2, show (h - s) * ‖u‖ * ((g - s) * ‖u‖) = (h - s) * (g - s) * ‖u‖ ^ 2 by ring,
      Real.sqrt_mul (by nlinarith), Real.sqrt_sq (norm_nonneg _)]
  have hMM := R_MM (M := M) (u := u) (v := v) hg hz
  have Q0 := Q4 (g := g) (n := 0) (p := 0) (by ring) hs hh
  have cmp : ∀ x y : ℝ, x < y → x / (k - z) < y / (k - z) := fun x y hxy => by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_lt_mul_of_pos_right hxy (inv_pos.2 hkz')
  rw [hmp, d3]
  refine ⟨fun hle n p hn0 hp0 hL => ?_, fun hlt ν hν hsν => ?_⟩
  · have hms : m ≤ -s := le_of_mul_le_mul_right hle hu
    have hcol := col_eq hD hL
    have hnh : n < h := nh_of hcol hn0.le hp0 hh hk
    rw [R_eq (by linarith) (by linarith), hMM]
    refine mul_lt_mul_of_pos_right ?_ hc
    rw [Q4 hcol hs hnh, Q0]
    refine cmp _ _ (Hf_gt (by linarith) (by linarith) ?_)
    nlinarith [mul_le_mul hms hms hm0.le (by linarith : (0:ℝ) ≤ -s),
      mul_lt_mul_of_pos_left (show 0 - s < n - s by linarith) (show (0:ℝ) < -s by linarith)]
  · have hsm : -s < m := lt_of_mul_lt_mul_right hlt hu.le
    rw [dist_u, abs_of_pos (by linarith)] at hν
    have hνm : ν - s = m := mul_right_cancel₀ hu.ne' hν
    have hmh : m < h - s := by nlinarith
    have hν0 : 0 < ν := by linarith
    have hνh : ν - h ≠ 0 := by linarith
    have hp₀ : k * ν / (ν - h) < 0 := div_neg_of_pos_of_neg (by positivity) (by linarith)
    have hcolν := hcol_of (k := k) hνh
    refine ⟨k * ν / (ν - h), hν0, hp₀, col_of hp₀.ne hcolν, ?_, ?_⟩
    · intro n p hn0 hp0 hL hnν
      have hcol := col_eq hD hL
      have hnh : n < h := nh_of hcol hn0 hp0 hh hk
      rw [R_eq (by linarith) (by linarith), R_eq (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_right ?_ hc
      rw [Q4 hcol hs hnh, Q4 hcolν hs (by linarith), hνm]
      refine cmp _ _ ?_
      rcases lt_or_gt_of_ne (show n - s ≠ m by intro e; exact hnν (by linarith)) with hl | hl
      · exact Hf_lt (by linarith) hl (by nlinarith [mul_lt_mul_of_pos_right hl hm0])
      · exact Hf_gt hm0 hl (by nlinarith [mul_lt_mul_of_pos_left hl hm0])
    · intro n p hn0 hnν hL
      have hcol := col_eq hD hL
      have hnh : n < h := by linarith
      have hp : p < 0 := by nlinarith
      rw [hMM, R_eq (by linarith) (by linarith)]
      refine mul_lt_mul_of_pos_right ?_ hc
      rw [Q0, Q4 hcol hs hnh]
      refine cmp _ _ (Hf_lt (by linarith) (by linarith) ?_)
      nlinarith [mul_lt_mul_of_pos_right (show 0 - s < m by linarith) (show (0:ℝ) < n - s by linarith),
        mul_lt_mul_of_pos_left (show n - s < m by linarith) hm0]

/-- **apollonius-cutting-off-of-a-ratio-ii-4-2c** (Lib. II, Loc. 4, Cas. 2, composition). "First let the mean
proportional between `ΘΣ`, `ΣΓ` be not greater than `ΣM`. Join `HM`, and the line `HM` will cut off the ratio
`ΓM : MZ` greater than every ratio cut off by any line through `H` meeting the whole line `MΔ`. The ratio proposed
for construction will be either equal to the ratio `ΓM : MZ`, or greater, or less. If it be equal, the line `HM`
will solve the problem. If greater, it cannot be composed, since the proposed ratio is greater than the greatest.
But if the ratio be less, it will be done in one way only. … the line `HAP`, and it alone, solves the problem. But
if the mean proportional between `ΘΣ`, `ΣΓ` be greater than `ΣM`, let it be equal to `ΣN`; … If the ratio be equal
to `ΓN : ZΛ`, the line `HNΛ` alone satisfies the problem; and if it be greater, it will not be composed. But if it
be less, but greater than `ΓM : MZ`, the problem will be constructed in two ways, namely on either side of `HΛ`.
But if it be less than `ΓM : MZ`, it will be composed in one way only, namely beyond the point `N`." -/
def c23 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k s : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
    M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → s < g → a₁ ≠ a₂ → b₁ ≠ b₂ →
    let H := M + h • u + k • v
    let Γ := M + g • u
    let Z := M + z • v
    let ρ := dist a₁ a₂ / dist b₁ b₂
    let mp := √(dist (M + h • u) (M + s • u) * dist (M + s • u) Γ)
    let S := {n : ℝ | ∃ p, 0 ≤ n ∧ p ≤ 0 ∧ Ln M u v H n p ∧ R Γ Z (M + n • u) (M + p • v) = ρ}
    (∀ n p : ℝ, 0 ≤ n → p ≤ 0 → Ln M u v H n p → R Γ Z (M + n • u) (M + p • v) = ρ →
      Con M u v Γ Z H a₁ a₂ b₁ b₂ n p) ∧
    (mp ≤ dist (M + s • u) M →
      (ρ = R Γ Z M M → (0 : ℝ) ∈ S) ∧ (R Γ Z M M < ρ → S = ∅) ∧ (ρ < R Γ Z M M → S.encard = 1)) ∧
    (dist (M + s • u) M < mp →
      ∀ ν p₀ : ℝ, dist (M + s • u) (M + ν • u) = mp → s < ν → Ln M u v H ν p₀ →
        (ρ = R Γ Z (M + ν • u) (M + p₀ • v) → S = {ν}) ∧
        (R Γ Z (M + ν • u) (M + p₀ • v) < ρ → S = ∅) ∧
        (R Γ Z M M < ρ → ρ < R Γ Z (M + ν • u) (M + p₀ • v) → S.encard = 2) ∧
        (ρ < R Γ Z M M → S.encard = 1 ∧ ∀ n ∈ S, ν < n))

/-- **apollonius-cutting-off-of-a-ratio-ii-4-3** (Lib. II, Loc. 4, Cas. 3). "Let the line `HA` now be drawn,
according to the third mode, cutting off the given ratio `NΓ : ΛZ`. … The line `HA` is therefore given in
position, by what is had in the second case of the sixth locus of Book I." (Case 3: from `ΓM`, `MZ`.) -/
def c24 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k s : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
    M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → s < g → a₁ ≠ a₂ → b₁ ≠ b₂ →
    ∀ n p : ℝ, g < n → n ≤ 0 → 0 ≤ p → p < z → Ln M u v (M + h • u + k • v) n p →
      R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
      Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

theorem c24_true : c24 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k s hD _ hz hh hkz _ _ _ hb n p _ _ _ hpz hL hR
  exact anal_pt hD (by linarith : (0:ℝ) < k).ne' hh.ne' hb hpz.ne hL hR

/-- **apollonius-cutting-off-of-a-ratio-ii-4-3max** (Lib. II, Loc. 4, Cas. 3, determination). "It is determined in
this way. Since the mean proportional between `ΘΣ` and `ΘΓ` can be less than the line `ΘM`, or not less: first
let it be not less; and join the line `HM`, produced to `P`. It is manifest from what has been shown that the line
`HM` cuts off the ratio `ΓM : MZ` greater than any ratio cut off by any lines through `H` meeting `ΓM`. But if the
mean proportional between `ΘΣ` and `ΘΓ` be less than `ΘM`, let it be the line `ΘN`. Join `HM`, `HN` … it is plain
that the line `HN` cuts off the ratio `ΓN : ΛZ` greater than any ratio cut off by any lines through `H` meeting
`ΓM`; and that the line `HM` cuts off the ratio `ΓM : MZ` less than any ratio cut off by lines cutting `MN`."
(Here `Θ = M + s • u` is where `HZ` meets `AB`, `Σ = M + h • u` where the parallel through `H` to `ΔE` meets it;
`N = M + ν • u`.) -/
def c25 : Prop :=
  ∀ (M u v : Pt) (g z h k s : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
    M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → s < g →
    (dist (M + s • u) M ≤ √(dist (M + s • u) (M + h • u) * dist (M + s • u) (M + g • u)) →
      ∀ n p : ℝ, g < n → n < 0 → Ln M u v (M + h • u + k • v) n p →
        R (M + g • u) (M + z • v) (M + n • u) (M + p • v) < R (M + g • u) (M + z • v) M M) ∧
    (√(dist (M + s • u) (M + h • u) * dist (M + s • u) (M + g • u)) < dist (M + s • u) M →
      ∀ ν : ℝ, dist (M + s • u) (M + ν • u) = √(dist (M + s • u) (M + h • u) * dist (M + s • u) (M + g • u)) →
        s < ν →
        ∃ p₀ : ℝ, g < ν ∧ ν < 0 ∧ Ln M u v (M + h • u + k • v) ν p₀ ∧
          (∀ n p : ℝ, g < n → n ≤ 0 → Ln M u v (M + h • u + k • v) n p → n ≠ ν →
            R (M + g • u) (M + z • v) (M + n • u) (M + p • v) <
              R (M + g • u) (M + z • v) (M + ν • u) (M + p₀ • v)) ∧
          (∀ n p : ℝ, ν < n → n < 0 → Ln M u v (M + h • u + k • v) n p →
            R (M + g • u) (M + z • v) M M < R (M + g • u) (M + z • v) (M + n • u) (M + p • v)))

theorem c25_true : c25 := by
  intro M u v g z h k s hD hg hz hh hkz hS hsg
  have hs := sigma hD hS
  have hk : 0 < k := by linarith
  have hkz' : 0 < k - z := by linarith
  have hu : 0 < ‖u‖ := norm_pos_iff.2 (u_ne hD)
  have hc := cpos hD
  have d1 : dist (M + s • u) (M + h • u) = (h - s) * ‖u‖ := by rw [dist_u, abs_of_pos (by linarith)]
  have d2 : dist (M + s • u) (M + g • u) = (g - s) * ‖u‖ := by rw [dist_u, abs_of_pos (by linarith)]
  have d3 : dist (M + s • u) M = (-s) * ‖u‖ := by rw [dist_M, abs_of_neg (by linarith)]
  set m := √((h - s) * (g - s)) with hmdef
  have hm2 : m ^ 2 = (h - s) * (g - s) := Real.sq_sqrt (by nlinarith)
  have hm0 : 0 < m := Real.sqrt_pos.2 (by nlinarith)
  have hmp : √(dist (M + s • u) (M + h • u) * dist (M + s • u) (M + g • u)) = m * ‖u‖ := by
    rw [d1, d2, show (h - s) * ‖u‖ * ((g - s) * ‖u‖) = (h - s) * (g - s) * ‖u‖ ^ 2 by ring,
      Real.sqrt_mul (by nlinarith), Real.sqrt_sq (norm_nonneg _)]
  have hMM := R_MM (M := M) (u := u) (v := v) hg hz
  have Q0 := Q4 (g := g) (n := 0) (p := 0) (by ring) hs hh
  have cmp : ∀ x y : ℝ, x < y → x / (k - z) < y / (k - z) := fun x y hxy => by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_lt_mul_of_pos_right hxy (inv_pos.2 hkz')
  rw [hmp, d3]
  refine ⟨fun hle n p hgn hn0 hL => ?_, fun hlt ν hν hsν => ?_⟩
  · have hms : -s ≤ m := le_of_mul_le_mul_right hle hu
    have hcol := col_eq hD hL
    have hnh : n < h := by linarith
    rw [R_eq hgn (z_gt4 hcol hs hnh (by linarith) hkz), hMM]
    refine mul_lt_mul_of_pos_right ?_ hc
    rw [Q4 hcol hs hnh, Q0]
    refine cmp _ _ (Hf_lt (by linarith) (by linarith) ?_)
    nlinarith [mul_le_mul hms hms (by linarith : (0:ℝ) ≤ -s) hm0.le,
      mul_lt_mul_of_pos_right (show n - s < 0 - s by linarith) (show (0:ℝ) < -s by linarith)]
  · have hsm : m < -s := lt_of_mul_lt_mul_right hlt hu.le
    rw [dist_u, abs_of_pos (by linarith)] at hν
    have hνm : ν - s = m := mul_right_cancel₀ hu.ne' hν
    have hmg : g - s < m := by nlinarith
    have hν0 : ν < 0 := by linarith
    have hνh : ν - h ≠ 0 := by linarith
    have hcolν := hcol_of (k := k) hνh
    have hp₀ : 0 < k * ν / (ν - h) := div_pos_of_neg_of_neg (by nlinarith) (by linarith)
    have hp₀z : k * ν / (ν - h) < z := z_gt4 hcolν hs (by linarith) (by linarith) hkz
    refine ⟨k * ν / (ν - h), by linarith, hν0, col_of hp₀.ne' hcolν, ?_, ?_⟩
    · intro n p hgn hn0 hL hnν
      have hcol := col_eq hD hL
      have hnh : n < h := by linarith
      rw [R_eq hgn (z_gt4 hcol hs hnh (by linarith) hkz), R_eq (by linarith) hp₀z]
      refine mul_lt_mul_of_pos_right ?_ hc
      rw [Q4 hcol hs hnh, Q4 hcolν hs (by linarith), hνm]
      refine cmp _ _ ?_
      rcases lt_or_gt_of_ne (show n - s ≠ m by intro e; exact hnν (by linarith)) with hl | hl
      · exact Hf_lt (by linarith) hl (by nlinarith [mul_lt_mul_of_pos_right hl hm0])
      · exact Hf_gt hm0 hl (by nlinarith [mul_lt_mul_of_pos_left hl hm0])
    · intro n p hνn hn0 hL
      have hcol := col_eq hD hL
      have hnh : n < h := by linarith
      rw [hMM, R_eq (by linarith) (z_gt4 hcol hs hnh (by linarith) hkz)]
      refine mul_lt_mul_of_pos_right ?_ hc
      rw [Q0, Q4 hcol hs hnh]
      refine cmp _ _ (Hf_gt (by linarith) (by linarith) ?_)
      nlinarith [mul_lt_mul_of_pos_right (show m < n - s by linarith) (show (0:ℝ) < -s by linarith),
        mul_lt_mul_of_pos_left (show m < -s by linarith) hm0]

end OldestOpen.Listed.r4u03
