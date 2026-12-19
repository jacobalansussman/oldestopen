import OldestOpen.Listed.r3u28a
import OldestOpen.Listed.r3u28b
import OldestOpen.Fidelity.r3u28Blind

/-!
# Fidelity check for unit r3u28 (Theodosius, *Spherics*)

The main statements describe a circle by centre, radius and normal (`Ha.Circ c ρ n`, half a); the blind
statements describe it as a set (`Blind.IsCirc`). The bridge below shows that the two descriptions are the
same objects (every blind circle is some `Ha.Circ c ρ n` and conversely, with the same plane, centre, radius,
poles, greatness, bisection and contact), and each `_equiv` translates one statement into the other.
-/

namespace OldestOpen.Listed.r3u28

open RealInnerProductSpace

namespace FidA

open Ha

lemma f_ip (x y : E) : Blind.ip x y = ⟪x, y⟫ := rfl

lemma f_orth3 {n u w x : E} (hn : n ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0) (hnu : ⟪n, u⟫ = 0)
    (hwn : ⟪w, n⟫ = 0) (hwu : ⟪w, u⟫ = 0) (hxn : ⟪x, n⟫ = 0) (hxu : ⟪x, u⟫ = 0)
    (hxw : ⟪x, w⟫ = 0) : x = 0 := by
  obtain ⟨t, ht⟩ := perp2 (indep_orth hn hu hnu) hxn hxu hwn hwu hw
  subst ht
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hxw
  have : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [(mul_eq_zero.mp hxw).resolve_right this, zero_smul]

lemma f_frame {n : E} (hn : n ≠ 0) :
    ∃ u w : E, u ≠ 0 ∧ w ≠ 0 ∧ ⟪u, n⟫ = 0 ∧ ⟪w, n⟫ = 0 ∧ ⟪w, u⟫ = 0 := by
  obtain ⟨u, hu, hun, -⟩ := exists_perp n n
  obtain ⟨w, hw, hwn, hwu⟩ := exists_perp n u
  exact ⟨u, w, hu, hw, hun, hwn, hwu⟩

lemma f_pt {c n u : E} {ρ : ℝ} (hρ : 0 < ρ) (hu : u ≠ 0) (hun : ⟪u, n⟫ = 0) (s : ℝ) (hs : |s| = 1) :
    c + (s * (ρ / ‖u‖)) • u ∈ Circ c ρ n := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine mem_circ hun ?_
  rw [abs_mul, hs, one_mul, abs_of_pos (div_pos hρ hu'), div_mul_cancel₀ _ hu'.ne']

lemma f_eqd {x c u : E} {a : ℝ} (ha : a ≠ 0) (h : dist (c + a • u) x = dist (c + (-a) • u) x) :
    ⟪x - c, u⟫ = 0 := by
  have h2 : ‖(c - x) + a • u‖ ^ 2 = ‖(c - x) + (-a) • u‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm] at h
    rw [show (c - x) + a • u = c + a • u - x by abel,
      show (c - x) + (-a) • u = c + (-a) • u - x by abel, h]
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_smul_right, norm_smul,
    norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg] at h2
  have h3 : a * ⟪c - x, u⟫ = 0 := by linarith
  have h4 : ⟪c - x, u⟫ = 0 := (mul_eq_zero.mp h3).resolve_left ha
  rw [← neg_sub, inner_neg_left, h4, neg_zero]

/-- The plane of `Circ c ρ n` as an affine subspace. -/
noncomputable def plA (c n : E) : AffineSubspace ℝ E := AffineSubspace.mk' c (ℝ ∙ n)ᗮ

lemma f_span_le (c n : E) (ρ : ℝ) : affineSpan ℝ (Circ c ρ n) ≤ plA c n := by
  refine affineSpan_le.mpr fun X hX => ?_
  show X ∈ AffineSubspace.mk' c (ℝ ∙ n)ᗮ
  rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
  exact hX.1

lemma f_c_mem {O c n : E} {R ρ : ℝ} (h : InSph O R c ρ n) : c ∈ affineSpan ℝ (Circ c ρ n) := by
  obtain ⟨u, w, hu, hw, hun, hwn, hwu⟩ := f_frame h.2.1
  have h1 := mem_affineSpan ℝ (f_pt (c := c) h.1 hu hun 1 (by simp))
  have h2 := mem_affineSpan ℝ (f_pt (c := c) h.1 hu hun (-1) (by simp))
  have hd := AffineSubspace.vsub_mem_direction h1 h2
  have := AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem _ (-(1 / 2 : ℝ)) hd) h1
  convert this using 1
  simp only [vsub_eq_sub, vadd_eq_add, neg_mul, one_mul]
  module

lemma f_mem_dir {O c n : E} {R ρ : ℝ} (h : InSph O R c ρ n) (v : E) :
    v ∈ (affineSpan ℝ (Circ c ρ n)).direction ↔ ⟪v, n⟫ = 0 := by
  constructor
  · intro hv
    have := AffineSubspace.direction_le (f_span_le c n ρ) hv
    rw [plA, AffineSubspace.direction_mk', Submodule.mem_orthogonal_singleton_iff_inner_right,
      real_inner_comm] at this
    exact this
  · intro hvn
    obtain ⟨u, w, hu, hw, hun, hwn, hwu⟩ := f_frame h.2.1
    have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have mu : u ∈ (affineSpan ℝ (Circ c ρ n)).direction := by
      have hd := AffineSubspace.vsub_mem_direction
        (mem_affineSpan ℝ (f_pt (c := c) h.1 hu hun 1 (by simp)))
        (mem_affineSpan ℝ (f_pt (c := c) h.1 hu hun (-1) (by simp)))
      have := Submodule.smul_mem _ (‖u‖ / (2 * ρ)) hd
      convert this using 1
      simp only [vsub_eq_sub, neg_mul, one_mul, add_sub_add_left_eq_sub, ← sub_smul, sub_neg_eq_add,
        smul_smul]
      have : ‖u‖ / (2 * ρ) * (ρ / ‖u‖ + ρ / ‖u‖) = 1 := by
        have := h.1.ne'; field_simp; ring
      rw [this, one_smul]
    have mw : w ∈ (affineSpan ℝ (Circ c ρ n)).direction := by
      have hd := AffineSubspace.vsub_mem_direction
        (mem_affineSpan ℝ (f_pt (c := c) h.1 hw hwn 1 (by simp)))
        (mem_affineSpan ℝ (f_pt (c := c) h.1 hw hwn (-1) (by simp)))
      have := Submodule.smul_mem _ (‖w‖ / (2 * ρ)) hd
      convert this using 1
      simp only [vsub_eq_sub, neg_mul, one_mul, add_sub_add_left_eq_sub, ← sub_smul, sub_neg_eq_add,
        smul_smul]
      have : ‖w‖ / (2 * ρ) * (ρ / ‖w‖ + ρ / ‖w‖) = 1 := by
        have := h.1.ne'; field_simp; ring
      rw [this, one_smul]
    have hdec : v = (⟪v, u⟫ / ‖u‖ ^ 2) • u + (⟪v, w⟫ / ‖w‖ ^ 2) • w := by
      have hnu : ⟪n, u⟫ = 0 := by rw [real_inner_comm]; exact hun
      have := f_orth3 (x := v - ((⟪v, u⟫ / ‖u‖ ^ 2) • u + (⟪v, w⟫ / ‖w‖ ^ 2) • w)) h.2.1 hu hw hnu hwn
        hwu (by simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hvn, hun, hwn]; ring)
        (by
          simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hwu,
            real_inner_self_eq_norm_sq]
          field_simp; ring)
        (by
          have hwu' : ⟪u, w⟫ = 0 := by rw [real_inner_comm]; exact hwu
          simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hwu',
            real_inner_self_eq_norm_sq]
          field_simp; ring)
      exact (sub_eq_zero.mp this)
    rw [hdec]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ mu) (Submodule.smul_mem _ _ mw)

lemma f_mem_span {O c n : E} {R ρ : ℝ} (h : InSph O R c ρ n) (X : E) :
    X ∈ affineSpan ℝ (Circ c ρ n) ↔ ⟪X - c, n⟫ = 0 := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (f_c_mem h) X, f_mem_dir h]
  rfl

lemma f_isCirc {O c n : E} {R ρ : ℝ} (h : InSph O R c ρ n) : Blind.IsCirc O R (Circ c ρ n) := by
  refine ⟨c, n, h.2.1, ?_, ?_⟩
  · ext X
    simp only [Set.mem_ofPred_eq, Blind.OnS, f_ip]
    constructor
    · intro hX; exact ⟨h.2.2 hX, hX.1⟩
    · intro hX; exact mem_circ_of h hX.2 hX.1
  · obtain ⟨u, w, hu, hw, hun, hwn, hwu⟩ := f_frame h.2.1
    refine ⟨_, f_pt (c := c) h.1 hu hun 1 (by simp), _, f_pt (c := c) h.1 hu hun (-1) (by simp), ?_⟩
    intro heq
    have e : ⟪(c + (1 * (ρ / ‖u‖)) • u) - c, u⟫ = ⟪(c + (-1 * (ρ / ‖u‖)) • u) - c, u⟫ := by rw [heq]
    rw [add_sub_cancel_left, add_sub_cancel_left, real_inner_smul_left, real_inner_smul_left] at e
    have hpos : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr hu
    have ha : 0 < ρ / ‖u‖ := div_pos h.1 (norm_pos_iff.mpr hu)
    nlinarith

lemma f_desc {O : E} {R : ℝ} (hR : 0 < R) {C : Set E} (hC : Blind.IsCirc O R C) :
    ∃ (c : E) (ρ : ℝ) (n : E), InSph O R c ρ n ∧ C = Circ c ρ n := by
  obtain ⟨p, n, hn, rfl, hnt⟩ := hC
  have hn2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  set t := ⟪p - O, n⟫ / ‖n‖ ^ 2 with ht
  set c := O + t • n with hc
  have hcp : ∀ x, ⟪x - c, n⟫ = ⟪x - p, n⟫ := by
    intro x
    rw [show x - c = (x - p) + ((p - O) - t • n) by rw [hc]; abel, inner_add_left,
      inner_sub_left (p - O), real_inner_smul_left, real_inner_self_eq_norm_sq, ht,
      div_mul_cancel₀ _ hn2, sub_self, add_zero]
  have hcO : c - O = t • n := by rw [hc]; abel
  have hpar : Par (c - O) n := by rw [hcO]; exact par_smul t n
  have key : ∀ x, ⟪x - c, n⟫ = 0 → dist x O ^ 2 = dist x c ^ 2 + ‖c - O‖ ^ 2 := by
    intro x hx
    have hi : ⟪x - c, c - O⟫ = 0 := by rw [real_inner_comm]; exact hpar (x - c) hx
    rw [dist_eq_norm, dist_eq_norm, show x - O = (x - c) + (c - O) by abel, norm_add_sq_real, hi]
    ring
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := hnt
  simp only [Set.mem_ofPred_eq, Blind.OnS, f_ip] at hx₀ hx₁
  set ρ := dist x₀ c with hρ
  have hall : ∀ x, dist x O = R → ⟪x - p, n⟫ = 0 → dist x c = ρ := by
    intro x h1 h2
    have e1 := key x (by rw [hcp]; exact h2)
    have e0 := key x₀ (by rw [hcp]; exact hx₀.2)
    rw [h1] at e1; rw [hx₀.1] at e0
    exact eq_of_sq dist_nonneg dist_nonneg (by linarith)
  have hρpos : 0 < ρ := by
    rcases (dist_nonneg : 0 ≤ ρ).lt_or_eq with h | h
    · exact h
    · exfalso
      have a0 : x₀ = c := dist_eq_zero.mp h.symm
      have a1 : x₁ = c := dist_eq_zero.mp ((hall x₁ hx₁.1 hx₁.2).trans h.symm)
      exact hne (a0.trans a1.symm)
  have hsph : InSph O R c ρ n := by
    refine insph_of hR hρpos hn hpar ?_
    have e0 := key x₀ (by rw [hcp]; exact hx₀.2)
    rw [hx₀.1] at e0
    linarith
  refine ⟨c, ρ, n, hsph, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Blind.OnS, f_ip]
  constructor
  · intro hx; exact ⟨by rw [hcp]; exact hx.2, hall x hx.1 hx.2⟩
  · intro hx; exact ⟨hsph.2.2 hx, by rw [← hcp]; exact hx.1⟩

lemma f_centre {O c n : E} {R ρ : ℝ} (h : InSph O R c ρ n) (x : E) :
    Blind.IsCentre (Circ c ρ n) x ↔ x = c := by
  constructor
  · rintro ⟨hx, r, hr⟩
    obtain ⟨u, w, hu, hw, hun, hwn, hwu⟩ := f_frame h.2.1
    have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1 : ⟪x - c, u⟫ = 0 := by
      refine f_eqd (a := ρ / ‖u‖) (div_pos h.1 hu').ne' ?_
      have a := hr _ (f_pt (c := c) h.1 hu hun 1 (by simp))
      have b := hr _ (f_pt (c := c) h.1 hu hun (-1) (by simp))
      rw [one_mul] at a; rw [neg_one_mul] at b
      rw [a, b]
    have h2 : ⟪x - c, w⟫ = 0 := by
      refine f_eqd (a := ρ / ‖w‖) (div_pos h.1 hw').ne' ?_
      have a := hr _ (f_pt (c := c) h.1 hw hwn 1 (by simp))
      have b := hr _ (f_pt (c := c) h.1 hw hwn (-1) (by simp))
      rw [one_mul] at a; rw [neg_one_mul] at b
      rw [a, b]
    have hnu : ⟪n, u⟫ = 0 := by rw [real_inner_comm]; exact hun
    exact sub_eq_zero.mp (f_orth3 h.2.1 hu hw hnu hwn hwu ((f_mem_span h x).1 hx) h1 h2)
  · rintro rfl
    exact ⟨f_c_mem h, ρ, fun y hy => hy.2⟩

lemma f_rad_of {O c n : E} {R ρ : ℝ} (h : InSph O R c ρ n) : Blind.Rad (Circ c ρ n) ρ :=
  ⟨c, f_c_mem h, fun y hy => hy.2⟩

lemma f_rad {O c n : E} {R ρ : ℝ} (h : InSph O R c ρ n) (r : ℝ) :
    Blind.Rad (Circ c ρ n) r ↔ r = ρ := by
  constructor
  · rintro ⟨c', hc', hr⟩
    obtain rfl := (f_centre h c').1 ⟨hc', r, hr⟩
    obtain ⟨u, w, hu, hw, hun, hwn, hwu⟩ := f_frame h.2.1
    have hm := f_pt (c := c') h.1 hu hun 1 (by simp)
    rw [← hr _ hm, hm.2]
  · rintro rfl; exact f_rad_of h

lemma f_great {O c n : E} {R ρ : ℝ} (hR : 0 < R) (h : InSph O R c ρ n) :
    Blind.IsGreat O R (Circ c ρ n) ↔ IsGreat O R c ρ n := by
  constructor
  · intro hb
    exact ⟨h, fun c' ρ' n' h' => hb.2 _ ρ ρ' (f_isCirc h') (f_rad_of h) (f_rad_of h')⟩
  · intro hg
    refine ⟨f_isCirc h, fun D r s hD hr hs => ?_⟩
    obtain ⟨c', ρ', n', h', rfl⟩ := f_desc hR hD
    rw [(f_rad h r).1 hr, (f_rad h' s).1 hs]
    exact hg.2 c' ρ' n' h'

lemma f_pole {O c n : E} {R ρ : ℝ} (P : E) :
    Blind.Pole O R (Circ c ρ n) P ↔ IsPole O R c ρ n P := Iff.rfl

lemma f_bisects {O c₁ n₁ c₂ n₂ : E} {R ρ₁ ρ₂ : ℝ} (h₂ : InSph O R c₂ ρ₂ n₂) :
    Blind.Bisects (Circ c₁ ρ₁ n₁) (Circ c₂ ρ₂ n₂) ↔ Bisects c₁ ρ₁ n₁ c₂ ρ₂ n₂ := by
  constructor
  · rintro ⟨x, y, hxy, he, hm⟩
    exact ⟨x, y, hxy, he, ((hm c₂ ((f_centre h₂ c₂).2 rfl))).symm⟩
  · rintro ⟨x, y, hxy, he, hm⟩
    exact ⟨x, y, hxy, he, fun c hc => ((f_centre h₂ c).1 hc).trans hm.symm⟩

lemma f_touch (C D : Set E) : Blind.Touch C D ↔ ∃ X, C ∩ D = {X} := by
  simp only [Blind.Touch, Set.eq_singleton_iff_unique_mem]
  constructor
  · rintro ⟨x, hx, hu⟩; exact ⟨x, hx, fun y hy => hu y hy⟩
  · rintro ⟨x, hx, hu⟩; exact ⟨x, hx, fun y hy => hu y hy⟩

lemma f_touchAt (C D : Set E) (x : E) : Blind.TouchAt C D x ↔ C ∩ D = {x} := by
  rw [Set.eq_singleton_iff_unique_mem]; rfl

lemma f_normal {O c n : E} {R ρ : ℝ} (h : InSph O R c ρ n) (m : E) :
    Blind.Normal (Circ c ρ n) m ↔ m ≠ 0 ∧ ∃ k : ℝ, m = k • n := by
  constructor
  · rintro ⟨hm, hv⟩
    exact ⟨hm, par_span h.2.1 fun u hu => by rw [← f_ip]; exact hv u ((f_mem_dir h u).2 hu)⟩
  · rintro ⟨hm, k, rfl⟩
    refine ⟨hm, fun v hv => ?_⟩
    rw [f_ip, real_inner_smul_left, real_inner_comm, (f_mem_dir h v).1 hv, mul_zero]


lemma f_pt_ne {c u : E} {a : ℝ} (ha : 0 < a) (hu : u ≠ 0) : c + (1 * a) • u ≠ c + (-1 * a) • u := by
  intro heq
  have e : ⟪(c + (1 * a) • u) - c, u⟫ = ⟪(c + (-1 * a) • u) - c, u⟫ := by rw [heq]
  rw [add_sub_cancel_left, add_sub_cancel_left, real_inner_smul_left, real_inner_smul_left] at e
  have hpos : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr hu
  nlinarith

lemma f_not_two {O c n : E} {R ρ : ℝ} (h : InSph O R c ρ n) (A B : E) : Circ c ρ n ≠ {A, B} := by
  obtain ⟨u, w, hu, hw, hun, hwn, hwu⟩ := f_frame h.2.1
  have ha : 0 < ρ / ‖u‖ := div_pos h.1 (norm_pos_iff.mpr hu)
  have h1 := f_pt (c := c) h.1 hu hun 1 (by simp)
  have h2 := f_pt (c := c) h.1 hu hun (-1) (by simp)
  have h3 := f_pt (c := c) h.1 hw hwn 1 (by simp)
  have n12 := f_pt_ne (c := c) ha hu
  have hpos : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr hu
  have n13 : c + (1 * (ρ / ‖u‖)) • u ≠ c + (1 * (ρ / ‖w‖)) • w := by
    intro heq
    have e : ⟪(c + (1 * (ρ / ‖u‖)) • u) - c, u⟫ = ⟪(c + (1 * (ρ / ‖w‖)) • w) - c, u⟫ := by rw [heq]
    rw [add_sub_cancel_left, add_sub_cancel_left, real_inner_smul_left, real_inner_smul_left,
      hwu] at e
    nlinarith
  have n23 : c + (-1 * (ρ / ‖u‖)) • u ≠ c + (1 * (ρ / ‖w‖)) • w := by
    intro heq
    have e : ⟪(c + (-1 * (ρ / ‖u‖)) • u) - c, u⟫ = ⟪(c + (1 * (ρ / ‖w‖)) • w) - c, u⟫ := by rw [heq]
    rw [add_sub_cancel_left, add_sub_cancel_left, real_inner_smul_left, real_inner_smul_left,
      hwu] at e
    nlinarith
  intro he
  rw [he, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    first
    | exact n12 (h1.trans h2.symm)
    | exact n13 (h1.trans h3.symm)
    | exact n23 (h2.trans h3.symm)

lemma f_ne_of_bisects {O c₁ n₁ c₂ n₂ : E} {R ρ₁ ρ₂ : ℝ} (h₂ : InSph O R c₂ ρ₂ n₂)
    (hb : Bisects c₁ ρ₁ n₁ c₂ ρ₂ n₂) : Circ c₁ ρ₁ n₁ ≠ Circ c₂ ρ₂ n₂ := by
  intro he
  obtain ⟨A, B, -, hAB, -⟩ := hb
  rw [he, Set.inter_self] at hAB
  exact f_not_two h₂ A B hAB

lemma f_planesPerp {O c₁ n₁ c₂ n₂ : E} {R ρ₁ ρ₂ : ℝ} (h₁ : InSph O R c₁ ρ₁ n₁)
    (h₂ : InSph O R c₂ ρ₂ n₂) : Blind.PlanesPerp (Circ c₁ ρ₁ n₁) (Circ c₂ ρ₂ n₂) ↔ ⟪n₁, n₂⟫ = 0 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    obtain ⟨ha0, k, rfl⟩ := (f_normal h₁ a).1 ha
    obtain ⟨hb0, l, rfl⟩ := (f_normal h₂ b).1 hb
    have hk : k ≠ 0 := by rintro rfl; exact ha0 (zero_smul _ _)
    have hl : l ≠ 0 := by rintro rfl; exact hb0 (zero_smul _ _)
    rw [f_ip, real_inner_smul_left, real_inner_smul_right] at hab
    rcases mul_eq_zero.mp hab with h | h
    · exact absurd h hk
    · exact (mul_eq_zero.mp h).resolve_left hl
  · intro h
    exact ⟨n₁, n₂, (f_normal h₁ n₁).2 ⟨h₁.2.1, 1, (one_smul _ _).symm⟩,
      (f_normal h₂ n₂).2 ⟨h₂.2.1, 1, (one_smul _ _).symm⟩, h⟩

lemma f_cuts_perp {O cG g c n : E} {R ρG ρ : ℝ} (hR : 0 < R) (hG : IsGreat O R cG ρG g)
    (h : InSph O R c ρ n) (hgn : ⟪g, n⟫ = 0) : Blind.Cuts (Circ cG ρG g) (Circ c ρ n) := by
  obtain ⟨hcG, hρG⟩ := great_eq hR hG
  refine ⟨fun he => ?_, ?_⟩
  · have hd : (affineSpan ℝ (Circ cG ρG g)).direction = (affineSpan ℝ (Circ c ρ n)).direction := by
      rw [he]
    have hn : n ∈ (affineSpan ℝ (Circ cG ρG g)).direction := by
      rw [f_mem_dir hG.1, real_inner_comm]; exact hgn
    rw [hd, f_mem_dir h, real_inner_self_eq_norm_sq] at hn
    exact h.2.1 (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hn))
  · obtain ⟨w, hw, hwn, hwg⟩ := exists_perp n g
    have ha : 0 < ρ / ‖w‖ := div_pos h.1 (norm_pos_iff.mpr hw)
    have hcg : ⟪c - O, g⟫ = 0 := (kl h).1 g hgn
    have memG : ∀ s : ℝ, c + (s * (ρ / ‖w‖)) • w ∈ Circ c ρ n →
        c + (s * (ρ / ‖w‖)) • w ∈ Circ cG ρG g := by
      intro s hs
      refine mem_circ_of hG.1 ?_ (h.2.2 hs)
      rw [hcG, show c + (s * (ρ / ‖w‖)) • w - O = (c - O) + (s * (ρ / ‖w‖)) • w by abel,
        inner_add_left, real_inner_smul_left, hcg, hwg, mul_zero, add_zero]
    have p1 := f_pt (c := c) h.1 hw hwn 1 (by simp)
    have p2 := f_pt (c := c) h.1 hw hwn (-1) (by simp)
    exact ⟨_, ⟨memG 1 p1, p1⟩, _, ⟨memG (-1) p2, p2⟩, f_pt_ne ha hw⟩

lemma f_par {O c₁ n₁ c₂ n₂ : E} {R ρ₁ ρ₂ : ℝ} (h₁ : InSph O R c₁ ρ₁ n₁)
    (h₂ : InSph O R c₂ ρ₂ n₂) : Blind.Par (Circ c₁ ρ₁ n₁) (Circ c₂ ρ₂ n₂) ↔ Pl c₁ n₁ ∩ Pl c₂ n₂ = ∅ := by
  constructor
  · rintro ⟨hne, hd0⟩
    have hd : (affineSpan ℝ (Circ c₁ ρ₁ n₁)).direction = (affineSpan ℝ (Circ c₂ ρ₂ n₂)).direction := hd0
    have hp : Par n₁ n₂ := fun u hu => by
      have : u ∈ (affineSpan ℝ (Circ c₂ ρ₂ n₂)).direction := (f_mem_dir h₂ u).2 hu
      rw [← hd, f_mem_dir h₁] at this
      rw [real_inner_comm]; exact this
    obtain ⟨k, hk⟩ := par_span h₂.2.1 hp
    have hk0 : k ≠ 0 := by rintro rfl; rw [zero_smul] at hk; exact h₁.2.1 hk
    ext X
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hX1, hX2⟩
    exact hne (circ_eq_of_plane h₁ h₂ (same_plane hk hk0 hX1 hX2))
  · intro he
    obtain ⟨k, hk⟩ := par_planes h₂.2.1 he
    have hk0 : k ≠ 0 := by rintro rfl; rw [zero_smul] at hk; exact h₁.2.1 hk
    refine ⟨fun hc => ?_, ?_⟩
    · obtain ⟨u, w, hu, hw, hun, hwn, hwu⟩ := f_frame h₁.2.1
      have p1 := f_pt (c := c₁) h₁.1 hu hun 1 (by simp)
      have p2 : _ ∈ Circ c₂ ρ₂ n₂ := hc ▸ p1
      have : c₁ + (1 * (ρ₁ / ‖u‖)) • u ∈ Pl c₁ n₁ ∩ Pl c₂ n₂ := ⟨p1.1, p2.1⟩
      rw [he] at this; exact this
    · ext v
      rw [f_mem_dir h₁, f_mem_dir h₂, hk, real_inner_smul_right]
      constructor
      · intro h0; exact (mul_eq_zero.mp h0).resolve_left hk0
      · intro h0; rw [h0, mul_zero]

lemma f_line (P Q X : E) : X ∈ line[ℝ, P, Q] ↔ ∃ s : ℝ, X = P + s • (Q - P) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s, by rw [← hs]; abel⟩
  · rintro ⟨s, hs⟩; exact ⟨s, by rw [hs]; abel⟩

lemma f_dpl {O c n : E} {R ρ : ℝ} (h : InSph O R c ρ n) : Blind.dPl O (Circ c ρ n) = ‖c - O‖ := by
  unfold Blind.dPl
  apply le_antisymm
  · calc Metric.infDist O ((affineSpan ℝ (Circ c ρ n) : AffineSubspace ℝ E) : Set E) ≤ dist O c :=
          Metric.infDist_le_dist_of_mem (f_c_mem h)
      _ = ‖c - O‖ := by rw [dist_comm, dist_eq_norm]
  · rw [Metric.le_infDist ⟨c, f_c_mem h⟩]
    intro y hy
    have hy' : ⟪y - c, n⟫ = 0 := (f_mem_span h y).1 hy
    have hi : ⟪y - c, c - O⟫ = 0 := by rw [real_inner_comm]; exact (kl h).1 (y - c) hy'
    have e : dist O y ^ 2 = ‖y - c‖ ^ 2 + ‖c - O‖ ^ 2 := by
      rw [dist_comm, dist_eq_norm, show y - O = (y - c) + (c - O) by abel, norm_add_sq_real, hi]
      ring
    nlinarith [dist_nonneg (x := O) (y := y), norm_nonneg (c - O), sq_nonneg ‖y - c‖]

lemma f_pdist {O c n : E} {R ρ : ℝ} (h : InSph O R c ρ n) : pdist O c n = ‖c - O‖ := by
  obtain ⟨t, ht⟩ := par_span h.2.1 (kl h).1
  have hn : 0 < ‖n‖ := norm_pos_iff.mpr h.2.1
  have e : O - c = (-t) • n := by rw [neg_smul, ← ht, neg_sub]
  unfold pdist
  rw [e, ht, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_neg, abs_of_nonneg (sq_nonneg ‖n‖), div_eq_iff hn.ne']
  ring

/-! ## Equivalences -/

theorem c02_equiv : OldestOpen.Listed.r3u28.c02 ↔ OldestOpen.Listed.r3u28.Blind.c02 := by
  constructor
  · intro hm O R hR C c' hC hc' hne
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    rw [(f_centre h c').1 hc'] at hne ⊢
    refine ⟨Ne.symm hne, fun v hv => ?_⟩
    have hvn := (f_mem_dir h v).1 hv
    have := hm O R hR c ρ n h hne (c + v) (by show ⟪c + v - c, n⟫ = 0; rwa [add_sub_cancel_left]) c
      (by show ⟪c - c, n⟫ = 0; rw [sub_self, inner_zero_left])
    rw [f_ip]; rwa [add_sub_cancel_left] at this
  · intro hb O R hR c ρ n h hne X hX Y hY
    have := (hb O R hR _ c (f_isCirc h) ((f_centre h c).2 rfl) hne).2 (X - Y) ((f_mem_dir h _).2 (by
      have hX' : ⟪X - c, n⟫ = 0 := hX
      have hY' : ⟪Y - c, n⟫ = 0 := hY
      rw [show X - Y = (X - c) - (Y - c) by abel, inner_sub_left, hX', hY', sub_zero]))
    exact this

theorem c19_equiv : OldestOpen.Listed.r3u28.c19 ↔ OldestOpen.Listed.r3u28.Blind.c19 := c02_equiv

theorem c03_equiv : OldestOpen.Listed.r3u28.c03 ↔ OldestOpen.Listed.r3u28.Blind.c03 := by
  constructor
  · intro hm O R hR C m hC hN t hP
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    obtain ⟨-, k, rfl⟩ := (f_normal h m).1 hN
    exact hm O R hR c ρ n h _ hP ⟨t * k, by rw [smul_smul]⟩
  · rintro hb O R hR c ρ n h P hP ⟨t, rfl⟩
    exact hb O R hR _ n (f_isCirc h) ((f_normal h n).2 ⟨h.2.1, 1, (one_smul _ _).symm⟩) t hP

theorem c11_equiv : OldestOpen.Listed.r3u28.c11 ↔ OldestOpen.Listed.r3u28.Blind.c11 := by
  constructor
  · intro hm O R hR G P r hG hP hr x hx
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hG.1
    have hg := (f_great hR h).1 hG
    rw [(f_rad h r).1 hr, (great_eq hR hg).2]
    exact hm O R hR c ρ n hg P hP x hx
  · intro hb O R hR c ρ n hg P hP X hX
    have := hb O R hR _ P ρ ((f_great hR hg.1).2 hg) hP (f_rad_of hg.1) X hX
    rwa [(great_eq hR hg).2] at this

theorem c12_equiv : OldestOpen.Listed.r3u28.c12 ↔ OldestOpen.Listed.r3u28.Blind.c12 := by
  constructor
  · intro hm O R hR C P G r hC hP hG hr hd
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    obtain ⟨c', ρ', n', h', rfl⟩ := f_desc hR hG.1
    have hg' := (f_great hR h').1 hG
    rw [(f_rad h' r).1 hr, (great_eq hR hg').2] at hd
    exact (f_great hR h).2 (hm O R hR c ρ n h P hP hd)
  · intro hb O R hR c ρ n h P hP hd
    have hg0 := great_of (O := O) hR h.2.1
    exact (f_great hR h).1 (hb O R hR _ P _ R (f_isCirc h) hP ((f_great hR hg0.1).2 hg0)
      (f_rad_of hg0.1) hd)

theorem c15_equiv : OldestOpen.Listed.r3u28.c15 ↔ OldestOpen.Listed.r3u28.Blind.c15 := by
  constructor
  · intro hm O R hR A B hA hB hAB
    obtain ⟨c, ρ, n, hg, hAc, hBc⟩ := hm O R hR A B hA hB hAB
    exact ⟨_, (f_great hR hg.1).2 hg, hAc, hBc⟩
  · intro hb O R hR A B hA hB hAB
    obtain ⟨G, hG, hAG, hBG⟩ := hb O R hR A B hA hB hAB
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hG.1
    exact ⟨c, ρ, n, (f_great hR h).1 hG, hAG, hBG⟩

theorem c17_equiv : OldestOpen.Listed.r3u28.c17 ↔ OldestOpen.Listed.r3u28.Blind.c17 := by
  constructor
  · intro hm O R hR C hC
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    exact hm O R hR c ρ n h
  · intro hb O R hR c ρ n h
    exact hb O R hR _ (f_isCirc h)

theorem c01_equiv : OldestOpen.Listed.r3u28.c01 ↔ OldestOpen.Listed.r3u28.Blind.c01 := by
  constructor
  · intro hm O R hR
    refine ⟨fun C hC => ?_, fun C D r s hC hD hnC hnD hr hs => ?_⟩
    · obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC.1
      exact (f_mem_span h O).2 ((hm O R hR).1 c ρ n ((f_great hR h).1 hC))
    · obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
      obtain ⟨c', ρ', n', h', rfl⟩ := f_desc hR hD
      rw [(f_rad h r).1 hr, (f_rad h' s).1 hs, f_dpl h, f_dpl h']
      have := (hm O R hR).2 c ρ n c' ρ' n' h h' (fun hg => hnC ((f_great hR h).2 hg))
        (fun hg => hnD ((f_great hR h').2 hg))
      rwa [f_pdist h, f_pdist h'] at this
  · intro hb O R hR
    refine ⟨fun c ρ n hg => ?_, fun c ρ n c' ρ' n' h h' hnC hnD => ?_⟩
    · exact (f_mem_span hg.1 O).1 ((hb O R hR).1 _ ((f_great hR hg.1).2 hg))
    · have := (hb O R hR).2 _ _ ρ ρ' (f_isCirc h) (f_isCirc h') (fun hg => hnC ((f_great hR h).1 hg))
        (fun hg => hnD ((f_great hR h').1 hg)) (f_rad_of h) (f_rad_of h')
      rwa [f_dpl h, f_dpl h', ← f_pdist h, ← f_pdist h'] at this

theorem c05_equiv : OldestOpen.Listed.r3u28.c05 ↔ OldestOpen.Listed.r3u28.Blind.c05 := by
  constructor
  · intro hm O R hR C P Q hC hP hQ hPQ
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    obtain ⟨h1, h2, h3⟩ := hm O R hR c ρ n h P Q hP hQ hPQ
    refine ⟨⟨hPQ, fun v hv => ?_⟩, fun c' hc' => ?_, (f_line P Q O).2 h3⟩
    · have hvn := (f_mem_dir h v).1 hv
      have := h1 (c + v) (by show ⟪c + v - c, n⟫ = 0; rwa [add_sub_cancel_left]) c
        (by show ⟪c - c, n⟫ = 0; rw [sub_self, inner_zero_left])
      rw [f_ip]; rwa [add_sub_cancel_left] at this
    · rw [(f_centre h c').1 hc']; exact (f_line P Q c).2 h2
  · intro hb O R hR c ρ n h P Q hP hQ hPQ
    obtain ⟨h1, h2, h3⟩ := hb O R hR _ P Q (f_isCirc h) hP hQ hPQ
    refine ⟨fun X hX Y hY => ?_, (f_line P Q c).1 (h2 c ((f_centre h c).2 rfl)), (f_line P Q O).1 h3⟩
    have hX' : ⟪X - c, n⟫ = 0 := hX
    have hY' : ⟪Y - c, n⟫ = 0 := hY
    have := h1.2 (X - Y) ((f_mem_dir h _).2 (by
      rw [show X - Y = (X - c) - (Y - c) by abel, inner_sub_left, hX', hY', sub_zero]))
    exact this

theorem c06_equiv : OldestOpen.Listed.r3u28.c06 ↔ OldestOpen.Listed.r3u28.Blind.c06 := by
  constructor
  · intro hm O R hR C D hC hD hne
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC.1
    obtain ⟨c', ρ', n', h', rfl⟩ := f_desc hR hD.1
    obtain ⟨b1, b2⟩ := hm O R hR c ρ n c' ρ' n' ((f_great hR h).1 hC) ((f_great hR h').1 hD) hne
    exact ⟨(f_bisects h').2 b1, (f_bisects h).2 b2⟩
  · intro hb O R hR c ρ n c' ρ' n' hg hg' hne
    obtain ⟨b1, b2⟩ := hb O R hR _ _ ((f_great hR hg.1).2 hg) ((f_great hR hg'.1).2 hg') hne
    exact ⟨(f_bisects hg'.1).1 b1, (f_bisects hg.1).1 b2⟩

theorem c07_equiv : OldestOpen.Listed.r3u28.c07 ↔ OldestOpen.Listed.r3u28.Blind.c07 := by
  constructor
  · intro hm O R hR C D hC hD b1 b2
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    obtain ⟨c', ρ', n', h', rfl⟩ := f_desc hR hD
    have b1' := (f_bisects h').1 b1
    obtain ⟨g1, g2⟩ := hm O R hR c ρ n c' ρ' n' h h' (f_ne_of_bisects h' b1') b1' ((f_bisects h).1 b2)
    exact ⟨(f_great hR h).2 g1, (f_great hR h').2 g2⟩
  · intro hb O R hR c ρ n c' ρ' n' h h' _ b1 b2
    obtain ⟨g1, g2⟩ := hb O R hR _ _ (f_isCirc h) (f_isCirc h') ((f_bisects h').2 b1) ((f_bisects h).2 b2)
    exact ⟨(f_great hR h).1 g1, (f_great hR h').1 g2⟩

theorem c08_equiv : OldestOpen.Listed.r3u28.c08 ↔ OldestOpen.Listed.r3u28.Blind.c08 := by
  constructor
  · intro hm O R hR G C hG hC hcp
    obtain ⟨cG, ρG, g, hGs, rfl⟩ := f_desc hR hG.1
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    have hgn := (f_planesPerp hGs h).1 hcp.2
    obtain ⟨b, p⟩ := hm O R hR cG ρG g c ρ n ((f_great hR hGs).1 hG) h hcp.1.2.nonempty hgn
    exact ⟨(f_bisects h).2 b, p⟩
  · intro hb O R hR cG ρG g c ρ n hg h _ hgn
    obtain ⟨b, p⟩ := hb O R hR _ _ ((f_great hR hg.1).2 hg) (f_isCirc h)
      ⟨f_cuts_perp hR hg h hgn, (f_planesPerp hg.1 h).2 hgn⟩
    exact ⟨(f_bisects h).1 b, p⟩

theorem c09_equiv : OldestOpen.Listed.r3u28.c09 ↔ OldestOpen.Listed.r3u28.Blind.c09 := by
  constructor
  · intro hm O R hR G C hG hC hnC hbis
    obtain ⟨cG, ρG, g, hGs, rfl⟩ := f_desc hR hG.1
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    have hg := (f_great hR hGs).1 hG
    obtain ⟨hgn, p⟩ := hm O R hR cG ρG g c ρ n hg h (fun hc => hnC ((f_great hR h).2 hc))
      ((f_bisects h).1 hbis)
    exact ⟨⟨f_cuts_perp hR hg h hgn, (f_planesPerp hGs h).2 hgn⟩, p⟩
  · intro hb O R hR cG ρG g c ρ n hg h hnC hbis
    obtain ⟨hcp, p⟩ := hb O R hR _ _ ((f_great hR hg.1).2 hg) (f_isCirc h)
      (fun hc => hnC ((f_great hR h).1 hc)) ((f_bisects h).2 hbis)
    exact ⟨(f_planesPerp hg.1 h).1 hcp.2, p⟩

theorem c10_equiv : OldestOpen.Listed.r3u28.c10 ↔ OldestOpen.Listed.r3u28.Blind.c10 := by
  constructor
  · intro hm O R hR G C hG hC hcut hp
    obtain ⟨cG, ρG, g, hGs, rfl⟩ := f_desc hR hG.1
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    have hg := (f_great hR hGs).1 hG
    obtain ⟨b, hgn⟩ := hm O R hR cG ρG g c ρ n hg h hcut.2.nonempty hp
    exact ⟨(f_bisects h).2 b, hcut, (f_planesPerp hGs h).2 hgn⟩
  · intro hb O R hR cG ρG g c ρ n hg h _ hp
    have hcG := (great_eq hR hg).1
    have hgn : ⟪g, n⟫ = 0 := by
      rw [real_inner_comm]; exact perp_of_poles hR h (fun P hP => hcG ▸ hp P hP)
    obtain ⟨b, hcp⟩ := hb O R hR _ _ ((f_great hR hg.1).2 hg) (f_isCirc h)
      (f_cuts_perp hR hg h hgn) hp
    exact ⟨(f_bisects h).1 b, hgn⟩

theorem c16_equiv : OldestOpen.Listed.r3u28.c16 ↔ OldestOpen.Listed.r3u28.Blind.c16 := by
  have hset : ∀ (O : E) (R : ℝ), 0 < R → ∀ A B : E,
      {S : Set E | ∃ (c : E) (ρ : ℝ) (n : E), IsGreat O R c ρ n ∧ S = Circ c ρ n ∧ A ∈ S ∧ B ∈ S} =
        {G | Blind.IsGreat O R G ∧ A ∈ G ∧ B ∈ G} := by
    intro O R hR A B
    ext S
    constructor
    · rintro ⟨c, ρ, n, hg, rfl, hA, hB⟩
      exact ⟨(f_great hR hg.1).2 hg, hA, hB⟩
    · rintro ⟨hG, hA, hB⟩
      obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hG.1
      exact ⟨c, ρ, n, (f_great hR h).1 hG, rfl, hA, hB⟩
  constructor
  · intro hm O R hR A hA
    have hmid : midpoint ℝ A ((2 : ℝ) • O - A) = O := by
      rw [midpoint_eq_smul_add, show A + ((2 : ℝ) • O - A) = (2 : ℝ) • O by abel, smul_smul,
        invOf_mul_self, one_smul]
    have := hm O R hR A _ hA hmid
    rwa [hset O R hR] at this
  · intro hb O R hR A B hA hm
    have h2 : A + B = (2 : ℝ) • O := by
      rw [← hm, midpoint_eq_smul_add, smul_smul, mul_invOf_self, one_smul]
    have hB : B = (2 : ℝ) • O - A := by rw [← h2]; abel
    rw [hset O R hR, hB]
    exact hb O R hR A hA

theorem c20_equiv : OldestOpen.Listed.r3u28.c20 ↔ OldestOpen.Listed.r3u28.Blind.c20 := by
  constructor
  · intro hm O R hR C D hC hD hp
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    obtain ⟨c', ρ', n', h', rfl⟩ := f_desc hR hD
    exact hm O R hR c ρ n c' ρ' n' h h' ((f_par h h').1 hp)
  · intro hb O R hR c ρ n c' ρ' n' h h' he
    exact hb O R hR _ _ (f_isCirc h) (f_isCirc h') ((f_par h h').2 he)

theorem c21_equiv : OldestOpen.Listed.r3u28.c21 ↔ OldestOpen.Listed.r3u28.Blind.c21 := by
  constructor
  · intro hm O R hR C D hC hD hne hp
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    obtain ⟨c', ρ', n', h', rfl⟩ := f_desc hR hD
    exact (f_par h h').2 (hm O R hR c ρ n c' ρ' n' h h' hne hp)
  · intro hb O R hR c ρ n c' ρ' n' h h' hne hp
    exact (f_par h h').1 (hb O R hR _ _ (f_isCirc h) (f_isCirc h') hne hp)

theorem c22_equiv : OldestOpen.Listed.r3u28.c22 ↔ OldestOpen.Listed.r3u28.Blind.c22 := by
  constructor
  · intro hm O R hR G C D x hG hC hD hne hxG hxC hxD hpC hpD
    obtain ⟨cG, ρG, g, hGs, rfl⟩ := f_desc hR hG.1
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    obtain ⟨c', ρ', n', h', rfl⟩ := f_desc hR hD
    exact (f_touch _ _).2 (hm O R hR cG ρG g c ρ n c' ρ' n' x ((f_great hR hGs).1 hG) h h' hne hxG hxC
      hxD hpC hpD)
  · intro hb O R hR cG ρG g c ρ n c' ρ' n' X hg h h' hne hXG hXC hXD hpC hpD
    exact (f_touch _ _).1 (hb O R hR _ _ _ X ((f_great hR hg.1).2 hg) (f_isCirc h) (f_isCirc h') hne
      hXG hXC hXD hpC hpD)

theorem c23_equiv : OldestOpen.Listed.r3u28.c23 ↔ OldestOpen.Listed.r3u28.Blind.c23 := by
  constructor
  · intro hm O R hR G C D x hC hD ht hG hpC hpD
    obtain ⟨cG, ρG, g, hGs, rfl⟩ := f_desc hR hG.1
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    obtain ⟨c', ρ', n', h', rfl⟩ := f_desc hR hD
    exact hm O R hR c ρ n c' ρ' n' x cG ρG g h h' ((f_touchAt _ _ _).1 ht) ((f_great hR hGs).1 hG)
      hpC hpD
  · intro hb O R hR c ρ n c' ρ' n' X cG ρG g h h' ht hg hpC hpD
    exact hb O R hR _ _ _ X (f_isCirc h) (f_isCirc h') ((f_touchAt _ _ _).2 ht)
      ((f_great hR hg.1).2 hg) hpC hpD

theorem c24_equiv : OldestOpen.Listed.r3u28.c24 ↔ OldestOpen.Listed.r3u28.Blind.c24 := by
  constructor
  · intro hm O R hR G C D x hC hD ht hG hpC hxG
    obtain ⟨cG, ρG, g, hGs, rfl⟩ := f_desc hR hG.1
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    obtain ⟨c', ρ', n', h', rfl⟩ := f_desc hR hD
    exact hm O R hR c ρ n c' ρ' n' x cG ρG g h h' ((f_touchAt _ _ _).1 ht) ((f_great hR hGs).1 hG)
      hpC hxG
  · intro hb O R hR c ρ n c' ρ' n' X cG ρG g h h' ht hg hpC hXG
    exact hb O R hR _ _ _ X (f_isCirc h) (f_isCirc h') ((f_touchAt _ _ _).2 ht)
      ((f_great hR hg.1).2 hg) hpC hXG

theorem c25_equiv : OldestOpen.Listed.r3u28.c25 ↔ OldestOpen.Listed.r3u28.Blind.c25 := by
  constructor
  · intro hm O R hR G C hG hC ht
    obtain ⟨cG, ρG, g, hGs, rfl⟩ := f_desc hR hG.1
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    obtain ⟨c', ρ', n', h', hρ, he, ht'⟩ :=
      hm O R hR cG ρG g c ρ n ((f_great hR hGs).1 hG) h ((f_touch _ _).1 ht)
    refine ⟨_, f_isCirc h', (f_par h h').2 he, ⟨ρ, f_rad_of h, ?_⟩, (f_touch _ _).2 ht'⟩
    rw [← hρ]; exact f_rad_of h'
  · intro hb O R hR cG ρG g c ρ n hg h ht
    obtain ⟨D, hD, hp, ⟨r, hr1, hr2⟩, ht'⟩ :=
      hb O R hR _ _ ((f_great hR hg.1).2 hg) (f_isCirc h) ((f_touch _ _).2 ht)
    obtain ⟨c', ρ', n', h', rfl⟩ := f_desc hR hD
    refine ⟨c', ρ', n', h', ?_, (f_par h h').1 hp, (f_touch _ _).1 ht'⟩
    rw [← (f_rad h' r).1 hr2, (f_rad h r).1 hr1]

/-! ## Half b: circles written as `{P | Hb.OnC O r n d P}` (unit normal `n`, offset `d`) -/

lemma f_bset {O n : E} {r d : ℝ} (hr : 0 < r) (hn : ‖n‖ = 1) (hd : |d| < r) :
    InSph O r (O + d • n) (√(r ^ 2 - d ^ 2)) n ∧
      {P | Hb.OnC O r n d P} = Circ (O + d • n) (√(r ^ 2 - d ^ 2)) n := by
  have hn0 : n ≠ 0 := by rintro rfl; rw [norm_zero] at hn; exact zero_ne_one hn
  have hsq : d ^ 2 < r ^ 2 := sq_lt_sq' (abs_lt.mp hd).1 (abs_lt.mp hd).2
  have hρ : 0 < √(r ^ 2 - d ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hρ2 : √(r ^ 2 - d ^ 2) ^ 2 = r ^ 2 - d ^ 2 := Real.sq_sqrt (by linarith)
  have hins : InSph O r (O + d • n) (√(r ^ 2 - d ^ 2)) n :=
    insph_of hr hρ hn0 (by rw [add_sub_cancel_left]; exact par_smul d n)
      (by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs, hρ2]; ring)
  refine ⟨hins, ?_⟩
  have key : ∀ P, ⟪P - (O + d • n), n⟫ = ⟪P - O, n⟫ - d := by
    intro P
    rw [show P - (O + d • n) = (P - O) - d • n by abel, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hn]
    ring
  ext P
  simp only [Set.mem_ofPred_eq, Hb.OnC]
  constructor
  · rintro ⟨h1, h2⟩
    exact mem_circ_of hins (by rw [key, h2, sub_self]) (by rw [dist_eq_norm, h1])
  · intro hP
    refine ⟨?_, ?_⟩
    · have := hins.2.2 hP
      rw [Metric.mem_sphere, dist_eq_norm] at this
      exact this
    · have := hP.1
      rw [key] at this
      linarith

lemma f_bdesc {O : E} {R : ℝ} (hR : 0 < R) {C : Set E} (hC : Blind.IsCirc O R C) :
    ∃ (m : E) (d : ℝ), ‖m‖ = 1 ∧ |d| < R ∧ C = {P | Hb.OnC O R m d P} := by
  obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
  obtain ⟨t, ht⟩ := par_span h.2.1 (kl h).1
  have hn : 0 < ‖n‖ := norm_pos_iff.mpr h.2.1
  obtain ⟨m, hmdef⟩ : ∃ m : E, m = ‖n‖⁻¹ • n := ⟨_, rfl⟩
  obtain ⟨d, hddef⟩ : ∃ d : ℝ, d = t * ‖n‖ := ⟨_, rfl⟩
  have hm : ‖m‖ = 1 := by
    rw [hmdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hc : c = O + d • m := by
    rw [hddef, hmdef, smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one, ← ht]
    abel
  have hk := (kl h).2
  have hcO : ‖c - O‖ = |d| := by
    rw [hc, add_sub_cancel_left, norm_smul, hm, mul_one, Real.norm_eq_abs]
  have hdR : |d| < R := by
    rw [← hcO]; nlinarith [h.1, norm_nonneg (c - O)]
  obtain ⟨-, hset⟩ := f_bset (O := O) hR hm hdR
  have hρ : √(R ^ 2 - d ^ 2) = ρ := by
    rw [show R ^ 2 - d ^ 2 = ρ ^ 2 by rw [← hk, hcO, sq_abs]; ring]
    exact Real.sqrt_sq h.1.le
  refine ⟨m, d, hm, hdR, ?_⟩
  rw [hset, ← hc, hρ, hmdef, circ_smul c n ρ _ (inv_ne_zero hn.ne')]

lemma f_bcirc {O m : E} {R d : ℝ} (hR : 0 < R) (hm : ‖m‖ = 1) (hd : |d| < R) :
    Blind.IsCirc O R {P | Hb.OnC O R m d P} := by
  obtain ⟨hins, hset⟩ := f_bset (O := O) hR hm hd
  rw [hset]; exact f_isCirc hins

lemma f_bgreat {O m : E} {R d : ℝ} (hR : 0 < R) (hm : ‖m‖ = 1) (hd : |d| < R) :
    Blind.IsGreat O R {P | Hb.OnC O R m d P} ↔ d = 0 := by
  obtain ⟨hins, hset⟩ := f_bset (O := O) hR hm hd
  rw [hset, f_great hR hins, great_iff hR hins]
  constructor
  · intro h
    have e : ⟪(O + d • m) - O, m⟫ = ⟪O - O, m⟫ := by rw [h]
    rw [add_sub_cancel_left, sub_self, inner_zero_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hm] at e
    simpa using e
  · rintro rfl; rw [zero_smul, add_zero]

lemma f_bgreat_desc {O : E} {R : ℝ} (hR : 0 < R) {G : Set E} (hG : Blind.IsGreat O R G) :
    ∃ m : E, ‖m‖ = 1 ∧ G = {P | Hb.OnC O R m 0 P} := by
  obtain ⟨m, d, hm, hd, rfl⟩ := f_bdesc hR hG.1
  obtain rfl := (f_bgreat hR hm hd).1 hG
  exact ⟨m, hm, rfl⟩

lemma f_bgreat0 {O m : E} {R : ℝ} (hR : 0 < R) (hm : ‖m‖ = 1) :
    Blind.IsGreat O R {P | Hb.OnC O R m 0 P} :=
  (f_bgreat hR hm (by rw [abs_zero]; exact hR)).2 rfl

lemma f_brad {O m : E} {R d : ℝ} (hR : 0 < R) (hm : ‖m‖ = 1) (hd : |d| < R) (s : ℝ) :
    Blind.Rad {P | Hb.OnC O R m d P} s ↔ s = √(R ^ 2 - d ^ 2) := by
  obtain ⟨hins, hset⟩ := f_bset (O := O) hR hm hd
  rw [hset]; exact f_rad hins s

lemma f_bcentre {O m : E} {R d : ℝ} (hR : 0 < R) (hm : ‖m‖ = 1) (hd : |d| < R) (x : E) :
    Blind.IsCentre {P | Hb.OnC O R m d P} x ↔ x = O + d • m := by
  obtain ⟨hins, hset⟩ := f_bset (O := O) hR hm hd
  rw [hset]; exact f_centre hins x

lemma f_bdir {O m : E} {R d : ℝ} (hR : 0 < R) (hm : ‖m‖ = 1) (hd : |d| < R) (v : E) :
    v ∈ Blind.dir {P | Hb.OnC O R m d P} ↔ ⟪v, m⟫ = 0 := by
  obtain ⟨hins, hset⟩ := f_bset (O := O) hR hm hd
  show v ∈ (affineSpan ℝ {P | Hb.OnC O R m d P}).direction ↔ _
  rw [hset]; exact f_mem_dir hins v

lemma f_bneg (O n : E) (R d : ℝ) : {P | Hb.OnC O R (-n) d P} = {P | Hb.OnC O R n (-d) P} := by
  ext P
  simp only [Set.mem_ofPred_eq, Hb.OnC, inner_neg_right]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma f_bpar_same {O n n₂ : E} {R d d₂ : ℝ} (hR : 0 < R) (hn : ‖n‖ = 1) (hd : |d| < R)
    (hn₂ : ‖n₂‖ = 1) (hd₂ : |d₂| < R)
    (h : Blind.dir {P | Hb.OnC O R n₂ d₂ P} = Blind.dir {P | Hb.OnC O R n d P}) :
    ∃ d' : ℝ, |d'| = |d₂| ∧ {P | Hb.OnC O R n₂ d₂ P} = {P | Hb.OnC O R n d' P} := by
  have hn0 : n ≠ 0 := by rintro rfl; rw [norm_zero] at hn; exact zero_ne_one hn
  have hp : Par n₂ n := fun u hu => by
    have := (f_bdir (O := O) hR hn hd u).2 hu
    rw [← h, f_bdir hR hn₂ hd₂] at this
    rw [real_inner_comm]; exact this
  obtain ⟨k, hk⟩ := par_span hn0 hp
  have hk1 : |k| = 1 := by rw [← hn₂, hk, norm_smul, hn, mul_one, Real.norm_eq_abs]
  rcases (abs_eq zero_le_one).mp hk1 with h1 | h1
  · exact ⟨d₂, rfl, by rw [hk, h1, one_smul]⟩
  · exact ⟨-d₂, abs_neg d₂, by rw [hk, h1, neg_one_smul, f_bneg]⟩

lemma f_bne {O n : E} {R d d' : ℝ} (hR : 0 < R) (hn : ‖n‖ = 1) (hd : |d| < R) (hne : d ≠ d') :
    {P | Hb.OnC O R n d P} ≠ {P | Hb.OnC O R n d' P} := by
  intro he
  obtain ⟨hins, hset⟩ := f_bset (O := O) hR hn hd
  obtain ⟨u, w, hu, hw, hun, hwn, hwu⟩ := f_frame hins.2.1
  have p := f_pt (c := O + d • n) hins.1 hu hun 1 (by simp)
  rw [← hset] at p
  have p' : _ ∈ {P | Hb.OnC O R n d' P} := he ▸ p
  exact hne (p.2.symm.trans p'.2)

lemma f_brad_eq {R d d' : ℝ} (hd : |d| < R) (hd' : |d'| < R) :
    √(R ^ 2 - d ^ 2) = √(R ^ 2 - d' ^ 2) ↔ |d| = |d'| := by
  have h1 : d ^ 2 < R ^ 2 := sq_lt_sq' (abs_lt.mp hd).1 (abs_lt.mp hd).2
  have h2 : d' ^ 2 < R ^ 2 := sq_lt_sq' (abs_lt.mp hd').1 (abs_lt.mp hd').2
  rw [Real.sqrt_inj (by linarith) (by linarith), ← sq_eq_sq_iff_abs_eq_abs]
  constructor <;> intro h <;> linarith

lemma f_bthrough {O m n : E} {R d : ℝ} (hR : 0 < R) (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) (hd : |d| < R) :
    Blind.ThroughPoles O R {P | Hb.OnC O R m 0 P} {P | Hb.OnC O R n d P} ↔ ⟪m, n⟫ = 0 := by
  obtain ⟨hins, hset⟩ := f_bset (O := O) hR hn hd
  unfold Blind.ThroughPoles
  rw [hset]
  simp only [f_pole, pole_iff hins, Set.mem_ofPred_eq, Hb.OnC]
  constructor
  · intro h
    have := (h (O + R • n) ⟨by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one,
      Real.norm_eq_abs, abs_of_pos hR], by rw [add_sub_cancel_left]; exact par_smul R n⟩).2
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm] at this
    exact (mul_eq_zero.mp this).resolve_left hR.ne'
  · rintro hmn P ⟨hP, hpar⟩
    have hn0 : n ≠ 0 := by rintro rfl; rw [norm_zero] at hn; exact zero_ne_one hn
    obtain ⟨t, ht⟩ := par_span hn0 hpar
    refine ⟨by rw [← dist_eq_norm]; exact hP, ?_⟩
    rw [ht, real_inner_smul_left, real_inner_comm, hmn, mul_zero]

lemma f_bsamedir {O m n : E} {R d e : ℝ} (hR : 0 < R) (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) (hd : |d| < R)
    (he : |e| < R) :
    Blind.dir {P | Hb.OnC O R m e P} = Blind.dir {P | Hb.OnC O R n d P} ↔ m = n ∨ m = -n := by
  constructor
  · intro h
    obtain ⟨d', -, hs⟩ := f_bpar_same hR hn hd hm he h
    have hn0 : n ≠ 0 := by rintro rfl; rw [norm_zero] at hn; exact zero_ne_one hn
    have hp : Par m n := fun u hu => by
      have := (f_bdir (O := O) hR hn hd u).2 hu
      rw [← h, f_bdir hR hm he] at this
      rw [real_inner_comm]; exact this
    obtain ⟨k, hk⟩ := par_span hn0 hp
    have hk1 : |k| = 1 := by rw [← hm, hk, norm_smul, hn, mul_one, Real.norm_eq_abs]
    rcases (abs_eq zero_le_one).mp hk1 with h1 | h1
    · left; rw [hk, h1, one_smul]
    · right; rw [hk, h1, neg_one_smul]
  · rintro (rfl | rfl)
    · ext v; rw [f_bdir hR hm he, f_bdir hR hm hd]
    · ext v; rw [f_bdir hR hm he, f_bdir hR hn hd, inner_neg_right, neg_eq_zero]

lemma f_btouch (O : E) (R : ℝ) (m n : E) (e d : ℝ) :
    Blind.Touch {P | Hb.OnC O R m e P} {P | Hb.OnC O R n d P} ↔ Hb.Touch O R m e n d := Iff.rfl

theorem c26_equiv : OldestOpen.Listed.r3u28.c26 ↔ OldestOpen.Listed.r3u28.Blind.c26 := by
  constructor
  · intro hm O R hR G C D r hC hD hp hr1 hr2 hG ht
    obtain ⟨n, d, hn, hd, rfl⟩ := f_bdesc hR hC
    obtain ⟨n₂, d₂, hn₂, hd₂, rfl⟩ := f_bdesc hR hD
    obtain ⟨m, hm', rfl⟩ := f_bgreat_desc hR hG
    obtain ⟨d', hd'abs, hs⟩ := f_bpar_same hR hn hd hn₂ hd₂ hp.2.symm
    rw [hs] at hr2 ⊢
    have hd' : |d'| < R := hd'abs ▸ hd₂
    have hne : d ≠ d' := by rintro rfl; exact hp.1 hs.symm
    rw [(f_brad hR hn hd r).1 hr1, f_brad hR hn hd', f_brad_eq hd hd'] at hr2
    exact (f_btouch O R m n 0 d').2 (hm O n m R d d' hR hn hm' hd hd' hne hr2 ((f_btouch O R m n 0 d).1 ht))
  · intro hb O n m r d d' hr hn hm hd hd' hne habs ht
    have hpar : Blind.Par {P | Hb.OnC O r n d P} {P | Hb.OnC O r n d' P} :=
      ⟨f_bne hr hn hd hne, (f_bsamedir hr hn hn hd' hd).2 (Or.inl rfl)⟩
    have hr2 : Blind.Rad {P | Hb.OnC O r n d' P} (√(r ^ 2 - d ^ 2)) :=
      (f_brad hr hn hd' _).2 ((f_brad_eq hd hd').2 habs)
    exact (f_btouch O r m n 0 d').1 (hb O r hr _ _ _ _ (f_bcirc hr hn hd) (f_bcirc hr hn hd') hpar
      ((f_brad hr hn hd _).2 rfl) hr2 (f_bgreat0 hr hm) ((f_btouch O r m n 0 d).2 ht))

theorem c27_equiv : OldestOpen.Listed.r3u28.c27 ↔ OldestOpen.Listed.r3u28.Blind.c27 := by
  constructor
  · intro hm O R hR G C hG hC hob
    obtain ⟨n, d, hn, hd, rfl⟩ := f_bdesc hR hC
    obtain ⟨m, hm', rfl⟩ := f_bgreat_desc hR hG
    have hR0 : |(0 : ℝ)| < R := by rw [abs_zero]; exact hR
    have hob' : Hb.Oblq m n := by
      refine ⟨fun h0 => hob.2 ((f_bthrough hR hm' hn hd).2 h0), fun h0 => hob.1 ?_,
        fun h0 => hob.1 ?_⟩
      · exact (f_bsamedir hR hm' hn hd hR0).2 (Or.inl h0)
      · exact (f_bsamedir hR hm' hn hd hR0).2 (Or.inr h0)
    obtain ⟨d₁, d₂, h1, h2, hne, habs, t1, t2⟩ := hm O n m R d hR hn hd hm' hob'
    refine ⟨_, _, f_bne hR hn h1 hne, f_bcirc hR hn h1, f_bcirc hR hn h2,
      (f_bsamedir hR hn hn hd h1).2 (Or.inl rfl), (f_bsamedir hR hn hn hd h2).2 (Or.inl rfl),
      ⟨_, (f_brad hR hn h1 _).2 rfl, (f_brad hR hn h2 _).2 ((f_brad_eq h1 h2).2 habs)⟩, t1, t2⟩
  · intro hb O n m r d hr hn hd hm hob
    have hR0 : |(0 : ℝ)| < r := by rw [abs_zero]; exact hr
    obtain ⟨D₁, D₂, hne, hD₁, hD₂, hd₁, hd₂, ⟨s, hs1, hs2⟩, t1, t2⟩ :=
      hb O r hr {P | Hb.OnC O r m 0 P} {P | Hb.OnC O r n d P} (f_bgreat0 hr hm) (f_bcirc hr hn hd)
        ⟨fun h0 => by
          rcases (f_bsamedir hr hm hn hd hR0).1 h0 with h1 | h1
          · exact hob.2.1 h1
          · exact hob.2.2 h1,
         fun h0 => hob.1 ((f_bthrough hr hm hn hd).1 h0)⟩
    obtain ⟨n₁, e₁, hn₁, he₁, rfl⟩ := f_bdesc hr hD₁
    obtain ⟨n₂, e₂, hn₂, he₂, rfl⟩ := f_bdesc hr hD₂
    obtain ⟨d₁', a1, s1⟩ := f_bpar_same hr hn hd hn₁ he₁ hd₁
    obtain ⟨d₂', a2, s2⟩ := f_bpar_same hr hn hd hn₂ he₂ hd₂
    rw [s1] at hne hs1 t1
    rw [s2] at hne hs2 t2
    have h1 : |d₁'| < r := a1 ▸ he₁
    have h2 : |d₂'| < r := a2 ▸ he₂
    rw [f_brad hr hn h1] at hs1
    rw [f_brad hr hn h2, hs1, f_brad_eq h1 h2] at hs2
    exact ⟨d₁', d₂', h1, h2, fun h0 => hne (by rw [h0]), hs2, t1, t2⟩

theorem c33_equiv : OldestOpen.Listed.r3u28.c33 ↔ OldestOpen.Listed.r3u28.Blind.c33 := by
  constructor
  · intro hm O R hR C x hC hnC hx
    obtain ⟨n, d, hn, hd, rfl⟩ := f_bdesc hR hC
    have hd0 : d ≠ 0 := fun h0 => hnC ((f_bgreat hR hn hd).2 h0)
    obtain ⟨m, hm', hxm, ht⟩ := hm O n x R d hR hn hd hd0 hx
    exact ⟨_, f_bgreat0 hR hm', hxm, ht⟩
  · intro hb O n A r d hr hn hd hd0 hA
    obtain ⟨G, hG, hAG, ht⟩ := hb O r hr _ A (f_bcirc hr hn hd)
      (fun h0 => hd0 ((f_bgreat hr hn hd).1 h0)) hA
    obtain ⟨m, hm', rfl⟩ := f_bgreat_desc hr hG
    exact ⟨m, hm', hAG, ht⟩

lemma f_bineq {n x : E} {d : ℝ} (hn : ‖n‖ = 1) (hd0 : d ≠ 0) :
    |⟪x, d • n⟫| < ‖d • n‖ ^ 2 ↔ |⟪x, n⟫| < |d| := by
  rw [real_inner_smul_right, abs_mul, norm_smul, hn, mul_one, Real.norm_eq_abs, sq]
  exact mul_lt_mul_iff_right₀ (abs_pos.mpr hd0)

theorem c34_equiv : OldestOpen.Listed.r3u28.c34 ↔ OldestOpen.Listed.r3u28.Blind.c34 := by
  constructor
  · intro hm O R hR C c x hC hnC hc hx hin
    obtain ⟨n, d, hn, hd, rfl⟩ := f_bdesc hR hC
    have hd0 : d ≠ 0 := fun h0 => hnC ((f_bgreat hR hn hd).2 h0)
    rw [(f_bcentre hR hn hd c).1 hc, add_sub_cancel_left, f_ip, f_bineq hn hd0] at hin
    obtain ⟨m, hm', hxm, ht⟩ := hm O n x R d hR hn hd hd0 (by rw [← dist_eq_norm]; exact hx) hin
    exact ⟨_, f_bgreat0 hR hm', hxm, ht⟩
  · intro hb O n A r d hr hn hd hd0 hA hin
    obtain ⟨G, hG, hAG, ht⟩ := hb O r hr _ (O + d • n) A (f_bcirc hr hn hd)
      (fun h0 => hd0 ((f_bgreat hr hn hd).1 h0)) ((f_bcentre hr hn hd _).2 rfl)
      (by show dist A O = r; rw [dist_eq_norm]; exact hA)
      (by rw [add_sub_cancel_left, f_ip, f_bineq hn hd0]; exact hin)
    obtain ⟨m, hm', rfl⟩ := f_bgreat_desc hr hG
    exact ⟨m, hm', hAG, ht⟩

theorem c13_equiv : OldestOpen.Listed.r3u28.c13 ↔ OldestOpen.Listed.r3u28.Blind.c13 := by
  constructor
  · intro hm O R hR C r A B Γ hC hr hA hB hΓ h1 h2 h3 a b g d1 d2 d3
    obtain ⟨c, ρ, n, h, rfl⟩ := f_desc hR hC
    rw [(f_rad h r).1 hr]
    exact hm O R hR c ρ n h A B Γ hA hB hΓ h1 h2 h3 a b g d1 d2 d3
  · intro hb O R hR c ρ n h A B Γ hA hB hΓ h1 h2 h3 a b g d1 d2 d3
    exact hb O R hR _ ρ A B Γ (f_isCirc h) (f_rad_of h) hA hB hΓ h1 h2 h3 a b g d1 d2 d3

theorem c14_equiv : OldestOpen.Listed.r3u28.c14 ↔ OldestOpen.Listed.r3u28.Blind.c14 := Iff.rfl

theorem c18_equiv : OldestOpen.Listed.r3u28.c18 ↔ OldestOpen.Listed.r3u28.Blind.c18 := Iff.rfl

end FidA

end OldestOpen.Listed.r3u28
