import OldestOpen.Listed.r3u21a
import OldestOpen.Listed.r3u21b
import OldestOpen.Fidelity.r3u21Blind

/-!
# Unit r3u21: fidelity check (main vs blind)

For every name proved here, `<name>_equiv : OldestOpen.Listed.r3u21.<name> ↔ OldestOpen.Listed.r3u21.Blind.<name>`
is proved by rewriting one statement into the other: an affine bijection `f` of the main side (Book IV) is the
frame `O = f 0`, `u`, `v` of the blind side and back, and each predicate (section, outside, tangent, angle of the
asymptotes, harmonic division, ...) is translated through the coordinates `f.symm X`; in Book III the main
side's asymptote frame `u, v` of a hyperbola is the blind frame `u + v, u - v`. Where the main side fixes which of
the opposite sections plays which part, the blind configuration is brought to it by the reflection `u ↦ -u`. No
proof uses the truth or falsity of either statement.

Not proved here:
* c43, c45, c46, c49: the statements differ in content (see the fidelity record).
* c11, c14–c22: same content in two models of a central section's diameter (an arbitrary diameter `AB` with the
  upright side given by the ordinate property, vs. a frame along the diameter and its ordinates); identifying the
  two models is not done here.
-/

namespace OldestOpen.Fidelity.r3u21

open OldestOpen.Euclid EuclideanGeometry
open OldestOpen.Listed.r3u21

/-! ### Frames and affine bijections -/

/-- `f` is the coordinate map of the frame `O, u, v`. -/
def Co (f : Pt ≃ᵃ[ℝ] Pt) (O u v : Pt) : Prop := ∀ p : Pt, f p = O + p 0 • u + p 1 • v

lemma co_of_fr {u v : Pt} (hF : Blind.Fr u v) (O : Pt) : ∃ f : Pt ≃ᵃ[ℝ] Pt, Co f O u v := by
  let L : Pt →ₗ[ℝ] Pt :=
    { toFun := fun p => p 0 • u + p 1 • v
      map_add' := by intro p q; simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := by intro c p; simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  have hinj : Function.Injective L := by
    intro p q h
    have h' : O + p 0 • u + p 1 • v = O + q 0 • u + q 1 • v := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at h; rw [add_assoc, h, ← add_assoc]
    obtain ⟨h0, h1⟩ := Ha.fr_eq hF h'
    ext i; fin_cases i
    · exact h0
    · exact h1
  let e := LinearEquiv.ofInjectiveEndo L hinj
  refine ⟨e.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Pt O), fun p => ?_⟩
  simp only [AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, LinearEquiv.coe_toAffineEquiv, vadd_eq_add]
  show O + L p = _
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk]; rw [add_assoc]

lemma co_f (f : Pt ≃ᵃ[ℝ] Pt) : ∃ O u v : Pt, Blind.Fr u v ∧ Co f O u v := by
  set L := f.toAffineMap.linear
  have key : ∀ p : Pt, f p = f 0 + p 0 • L (EuclideanSpace.single 0 1) + p 1 • L (EuclideanSpace.single 1 1) := by
    intro p
    have h1 := f.toAffineMap.linear_apply_vsub p 0
    have hp : p = p 0 • EuclideanSpace.single 0 (1 : ℝ) + p 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    have h2 : L p = p 0 • L (EuclideanSpace.single 0 1) + p 1 • L (EuclideanSpace.single 1 1) := by
      conv_lhs => rw [hp]
      rw [map_add, map_smul, map_smul]
    simp only [vsub_eq_sub, sub_zero, AffineEquiv.coe_toAffineMap] at h1
    rw [add_assoc, ← h2, show L p = f p - f 0 from h1]; abel
  refine ⟨f 0, _, _, ?_, key⟩
  rw [Blind.Fr, LinearIndependent.pair_iff]
  intro s t hst
  set q : Pt := s • EuclideanSpace.single 0 (1 : ℝ) + t • EuclideanSpace.single 1 (1 : ℝ) with hq'
  have hq := key q
  have q0 : q 0 = s := by simp [q]
  have q1 : q 1 = t := by simp [q]
  rw [q0, q1, add_assoc, hst, add_zero] at hq
  have := f.injective hq
  constructor
  · rw [← q0, this]; simp
  · rw [← q1, this]; simp

section Coords

variable {f : Pt ≃ᵃ[ℝ] Pt} {O u v : Pt}

lemma co_rep (hf : Co f O u v) (X : Pt) : X = O + (f.symm X) 0 • u + (f.symm X) 1 • v := by
  rw [← hf, f.apply_symm_apply]

lemma co_symm (hf : Co f O u v) (hF : Blind.Fr u v) (s t : ℝ) :
    (f.symm (O + s • u + t • v)) 0 = s ∧ (f.symm (O + s • u + t • v)) 1 = t := by
  have h := hf (f.symm (O + s • u + t • v))
  rw [f.apply_symm_apply] at h
  obtain ⟨h0, h1⟩ := Ha.fr_eq hF h
  exact ⟨h0.symm, h1.symm⟩

lemma ex_co (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) (P : ℝ → ℝ → Prop) :
    (∃ s t : ℝ, X = O + s • u + t • v ∧ P s t) ↔ P ((f.symm X) 0) ((f.symm X) 1) := by
  constructor
  · rintro ⟨s, t, rfl, h⟩
    obtain ⟨h0, h1⟩ := co_symm hf hF s t
    rw [h0, h1]; exact h
  · intro h; exact ⟨_, _, co_rep hf X, h⟩

lemma sec_hyp (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) :
    X ∈ Hb.Sec f .hyp ↔ X ∈ Blind.cv .hyp O u v := by
  have := ex_co hf hF X (fun s t => s ^ 2 - t ^ 2 = 1 ∧ 0 < s)
  simp only [Blind.cv, Blind.Q, Blind.At, Set.mem_ofPred_eq, Hb.Sec, Hb.Q, Hb.Side] at this ⊢
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, t, e, h⟩ := this.2 ⟨by linarith, h2⟩
    exact ⟨s, t, h, e⟩
  · rintro ⟨s, t, h, e⟩
    have := this.1 ⟨s, t, e, h⟩
    exact ⟨by linarith [this.1], this.2⟩

lemma sec_hyn (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) :
    X ∈ Hb.Sec f .hyn ↔ X ∈ Blind.brN O u v := by
  have := ex_co hf hF X (fun s t => s ^ 2 - t ^ 2 = 1 ∧ s < 0)
  simp only [Blind.brN, Set.mem_ofPred_eq, Hb.Sec, Hb.Q, Hb.Side] at this ⊢
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, t, e, h⟩ := this.2 ⟨by linarith, h2⟩
    exact ⟨s, t, h.1, h.2, e⟩
  · rintro ⟨s, t, h, h', e⟩
    have := this.1 ⟨s, t, e, h, h'⟩
    exact ⟨by linarith [this.1], this.2⟩

lemma sec_ell (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) :
    X ∈ Hb.Sec f .ell ↔ X ∈ Blind.cv .ell O u v := by
  have := ex_co hf hF X (fun s t => s ^ 2 + t ^ 2 = 1)
  simp only [Blind.cv, Blind.Q, Blind.At, Set.mem_ofPred_eq, Hb.Sec, Hb.Q, Hb.Side, and_true] at this ⊢
  constructor
  · intro h1
    obtain ⟨s, t, e, h⟩ := this.2 (by linarith)
    exact ⟨s, t, h, e⟩
  · rintro ⟨s, t, h, e⟩
    have := this.1 ⟨s, t, e, h⟩
    linarith

lemma swap_eq (O u v : Pt) (s t : ℝ) : O + s • v + t • u = O + t • u + s • v := add_right_comm _ _ _

lemma sec_par (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) :
    X ∈ Hb.Sec f .par ↔ X ∈ Blind.cv .par O v u := by
  have := ex_co hf hF X (fun t s => t = s ^ 2)
  simp only [Blind.cv, Blind.Q, Blind.At, Set.mem_ofPred_eq, Hb.Sec, Hb.Q, Hb.Side, and_true] at this ⊢
  constructor
  · intro h1
    obtain ⟨t, s, e, h⟩ := this.2 (by linarith)
    exact ⟨s, t, h, by rw [e, swap_eq]⟩
  · rintro ⟨s, t, h, e⟩
    have := this.1 ⟨t, s, by rw [e, swap_eq], h⟩
    linarith

lemma sec_opp (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) :
    X ∈ Blind.cv .opp O u v ↔ X ∈ Hb.Sec f .hyp ∨ X ∈ Hb.Sec f .hyn := by
  have := ex_co hf hF X (fun s t => s ^ 2 - t ^ 2 = 1)
  simp only [Blind.cv, Blind.Q, Blind.At, Set.mem_ofPred_eq, Hb.Sec, Hb.Q, Hb.Side] at this ⊢
  constructor
  · rintro ⟨s, t, h, e⟩
    have h1 := this.1 ⟨s, t, e, h⟩
    rcases lt_trichotomy ((f.symm X) 0) 0 with h0 | h0 | h0
    · exact Or.inr ⟨by linarith, h0⟩
    · rw [h0] at h1; nlinarith [sq_nonneg ((f.symm X) 1)]
    · exact Or.inl ⟨by linarith, h0⟩
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · obtain ⟨s, t, e, h⟩ := this.2 (by linarith); exact ⟨s, t, h, e⟩
    · obtain ⟨s, t, e, h⟩ := this.2 (by linarith); exact ⟨s, t, h, e⟩

lemma out_hyp (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) :
    Hb.Outside f .hyp X ↔ Blind.outside .hyp O u v X := by
  have := ex_co hf hF X (fun s t => Blind.OutQ .hyp s t)
  simp only [Blind.outside, Blind.OutQ, Blind.At] at this ⊢
  rw [this]
  simp only [Hb.Outside, Hb.Sec, Hb.Ins, Set.mem_ofPred_eq, Hb.Q, Hb.Side]
  constructor
  · rintro ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases h3.lt_or_eq with h | h
    · exact h2 ⟨by linarith, h4⟩
    · exact h1 ⟨by linarith, h4⟩
  · intro h
    exact ⟨fun ⟨h1, h2⟩ => h ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ => h ⟨by linarith, h2⟩⟩

lemma out_ell (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) :
    Hb.Outside f .ell X ↔ Blind.outside .ell O u v X := by
  have := ex_co hf hF X (fun s t => Blind.OutQ .ell s t)
  simp only [Blind.outside, Blind.OutQ, Blind.At] at this ⊢
  rw [this]
  simp only [Hb.Outside, Hb.Sec, Hb.Ins, Set.mem_ofPred_eq, Hb.Q, Hb.Side, and_true]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h' | h'
    · exact h2 (by linarith)
    · exact h1 (by linarith)
  · intro h; exact ⟨fun h' => by linarith, fun h' => by linarith⟩

lemma out_par (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) :
    Hb.Outside f .par X ↔ Blind.outside .par O v u X := by
  have := ex_co hf hF X (fun t s => Blind.OutQ .par s t)
  simp only [Blind.outside, Blind.OutQ, Blind.At] at this ⊢
  constructor
  · intro h
    obtain ⟨t, s, e, h'⟩ := this.2 (by
      simp only [Hb.Outside, Hb.Sec, Hb.Ins, Set.mem_ofPred_eq, Hb.Q, Hb.Side, and_true] at h
      by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with h' | h'
      · exact h.2 (by linarith)
      · exact h.1 (by linarith))
    exact ⟨s, t, by rw [e, swap_eq], h'⟩
  · rintro ⟨s, t, e, h⟩
    have := this.1 ⟨t, s, by rw [e, swap_eq], h⟩
    simp only [Hb.Outside, Hb.Sec, Hb.Ins, Set.mem_ofPred_eq, Hb.Q, Hb.Side, and_true]
    exact ⟨fun h' => by linarith, fun h' => by linarith⟩

lemma out_opp (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) :
    Hb.Between f X ↔ Blind.outside .opp O u v X := by
  have := ex_co hf hF X (fun s t => Blind.OutQ .opp s t)
  simp only [Blind.outside, Blind.OutQ, Blind.At] at this ⊢
  rw [this]
  simp only [Hb.Between, Hb.Outside, Hb.Sec, Hb.Ins, Set.mem_ofPred_eq, Hb.Q, Hb.Side]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    by_contra h
    rcases lt_trichotomy ((f.symm X) 0) 0 with h0 | h0 | h0
    · rcases (not_lt.1 h).lt_or_eq with h' | h'
      · exact h4 ⟨by linarith, h0⟩
      · exact h3 ⟨by linarith, h0⟩
    · rw [h0] at h; nlinarith [sq_nonneg ((f.symm X) 1)]
    · rcases (not_lt.1 h).lt_or_eq with h' | h'
      · exact h2 ⟨by linarith, h0⟩
      · exact h1 ⟨by linarith, h0⟩
  · intro h
    exact ⟨⟨fun h' => by linarith [h'.1], fun h' => by linarith [h'.1]⟩,
      fun h' => by linarith [h'.1], fun h' => by linarith [h'.1]⟩

lemma ang1 (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) : Hb.InAngle f X ↔ Blind.InAng O u v X := by
  rw [Blind.InAng]; simp only [Blind.At]; rw [ex_co hf hF X (fun s t => |t| < s)]; rfl

lemma ang2 (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) : Hb.InAngles f X ↔ Blind.InAng2 O u v X := by
  rw [Blind.InAng2]; simp only [Blind.At]; rw [ex_co hf hF X (fun s t => |t| < |s|)]; rfl

lemma ang3 (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) : Hb.Adj f X ↔ Blind.AdjAng O u v X := by
  rw [Blind.AdjAng]; simp only [Blind.At]; rw [ex_co hf hF X (fun s t => |s| < |t|)]; rfl

lemma onasym (hf : Co f O u v) (hF : Blind.Fr u v) (σ : ℝ) (X : Pt) :
    Blind.OnAsym O u v σ X ↔ (σ = 1 ∨ σ = -1) ∧ Hb.OnAsym f σ X ∧ (f.symm X) 0 ≠ 0 := by
  simp only [Blind.OnAsym, Hb.OnAsym]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨κ, hκ, rfl⟩
    have e : O + κ • (u + σ • v) = O + κ • u + (κ * σ) • v := by module
    obtain ⟨h0, h1⟩ := co_symm hf hF κ (κ * σ)
    rw [e, h0, h1]; exact ⟨by ring, hκ⟩
  · rintro ⟨h1, h0⟩
    refine ⟨_, h0, ?_⟩
    conv_lhs => rw [co_rep hf X]
    rw [h1]; module

lemma fr_inj {u v : Pt} (hF : Blind.Fr u v) {a b c d : ℝ} (h : a • u + b • v = c • u + d • v) : a = c ∧ b = d :=
  Ha.fr_eq (O := 0) hF (by rw [add_assoc, add_assoc, h])

lemma par_co (hf : Co f O u v) (hF : Blind.Fr u v) (σ : ℝ) (X Y : Pt) :
    Blind.Par X Y (u + σ • v) ↔ (f.symm X - f.symm Y) 1 = σ * (f.symm X - f.symm Y) 0 := by
  have e : X - Y = ((f.symm X) 0 - (f.symm Y) 0) • u + ((f.symm X) 1 - (f.symm Y) 1) • v := by
    conv_lhs => rw [co_rep hf X, co_rep hf Y]
    module
  simp only [Blind.Par, PiLp.sub_apply, e]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨h0, h1⟩ := fr_inj hF (hr.trans (by module : r • (u + σ • v) = r • u + (r * σ) • v))
    rw [h0, h1]; ring
  · intro h
    exact ⟨(f.symm X) 0 - (f.symm Y) 0, by rw [h]; module⟩

lemma par_symm {X Y w : Pt} : Blind.Par X Y w ↔ Blind.Par Y X w := by
  constructor <;> rintro ⟨r, hr⟩ <;> exact ⟨-r, by rw [neg_smul, ← hr]; abel⟩

lemma parasym (hf : Co f O u v) (hF : Blind.Fr u v) (σ : ℝ) (P R : Pt) :
    Hb.ParAsym f σ P R ↔ P ≠ R ∧ Blind.Par R P (u + σ • v) := by
  rw [par_co hf hF]; rfl

lemma sub_dir (u v : Pt) (σ : ℝ) : u - σ • v = u + (-σ) • v := by rw [neg_smul, sub_eq_add_neg]

lemma tanHO (hf : Co f O u v) (hF : Blind.Fr u v) {A D : Pt} (k : Blind.Kind) (hk : k = .hyp ∨ k = .opp)
    (hA : Blind.Q k ((f.symm A) 0) ((f.symm A) 1)) :
    Blind.Tan k O u v A D ↔ Hb.Pol .hyp (f.symm D) (f.symm A) = 0 := by
  constructor
  · rintro ⟨s, t, r, hq, rfl, rfl⟩
    have hq' : s ^ 2 - t ^ 2 = 1 := by rcases hk with rfl | rfl; exacts [hq.1, hq]
    have e : O + s • u + t • v + r • Blind.tv k u v s t = O + (s + r * t) • u + (t + r * s) • v := by
      rcases hk with rfl | rfl <;> simp only [Blind.tv] <;> module
    simp only [Blind.At]
    rw [e]
    obtain ⟨h0, h1⟩ := co_symm hf hF (s + r * t) (t + r * s)
    obtain ⟨g0, g1⟩ := co_symm hf hF s t
    simp only [Hb.Pol, h0, h1, g0, g1]
    linear_combination -hq'
  · intro hP
    have hQ : (f.symm A) 1 ^ 2 - (f.symm A) 0 ^ 2 + 1 = 0 := by
      rcases hk with rfl | rfl
      · linarith [hA.1]
      · simp only [Blind.Q] at hA; linarith
    simp only [Hb.Pol] at hP
    have hDr := co_rep hf D
    have hAr := co_rep hf A
    generalize (f.symm D) 0 = d0 at hP hDr
    generalize (f.symm D) 1 = d1 at hP hDr
    generalize (f.symm A) 0 = a0 at hP hAr hQ hA
    generalize (f.symm A) 1 = a1 at hP hAr hQ hA
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (d1 - a1) * a0 - (d0 - a0) * a1 := ⟨_, rfl⟩
    refine ⟨a0, a1, r, hA, hAr, ?_⟩
    have e0 : d0 = a0 + r * a1 := by
      rw [hr]
      linear_combination (d0 - a0) * hQ - a0 * (hP - hQ)
    have e1 : d1 = a1 + r * a0 := by
      rw [hr]
      linear_combination (d1 - a1) * hQ - a1 * (hP - hQ)
    rw [hDr, hAr]
    simp only [Blind.At]
    rcases hk with rfl | rfl <;> simp only [Blind.tv] <;> rw [e0, e1] <;> module

lemma tanE (hf : Co f O u v) (hF : Blind.Fr u v) {A D : Pt} (hA : A ∈ Hb.Sec f .ell) :
    Blind.Tan .ell O u v A D ↔ Hb.Pol .ell (f.symm D) (f.symm A) = 0 := by
  constructor
  · rintro ⟨s, t, r, hq, rfl, rfl⟩
    have e : O + s • u + t • v + r • Blind.tv .ell u v s t = O + (s - r * t) • u + (t + r * s) • v := by
      simp only [Blind.tv]; module
    simp only [Blind.At]
    rw [e]
    obtain ⟨h0, h1⟩ := co_symm hf hF (s - r * t) (t + r * s)
    obtain ⟨g0, g1⟩ := co_symm hf hF s t
    simp only [Hb.Pol, h0, h1, g0, g1]
    simp only [Blind.Q] at hq
    linear_combination hq
  · intro hP
    have hQ : (f.symm A) 0 ^ 2 + (f.symm A) 1 ^ 2 - 1 = 0 := hA.1
    simp only [Hb.Pol] at hP
    have hDr := co_rep hf D
    have hAr := co_rep hf A
    generalize (f.symm D) 0 = d0 at hP hDr
    generalize (f.symm D) 1 = d1 at hP hDr
    generalize (f.symm A) 0 = a0 at hP hAr hQ
    generalize (f.symm A) 1 = a1 at hP hAr hQ
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (d1 - a1) * a0 - (d0 - a0) * a1 := ⟨_, rfl⟩
    refine ⟨a0, a1, r, by simp only [Blind.Q]; linarith, hAr, ?_⟩
    have e0 : d0 = a0 - r * a1 := by
      rw [hr]
      linear_combination -(d0 - a0) * hQ + a0 * (hP - hQ)
    have e1 : d1 = a1 + r * a0 := by
      rw [hr]
      linear_combination -(d1 - a1) * hQ + a1 * (hP - hQ)
    rw [hDr, hAr]
    simp only [Blind.At, Blind.tv]
    rw [e0, e1]; module

lemma tanP (hf : Co f O u v) (hF : Blind.Fr u v) {A D : Pt} (hA : A ∈ Hb.Sec f .par) :
    Blind.Tan .par O v u A D ↔ Hb.Pol .par (f.symm D) (f.symm A) = 0 := by
  constructor
  · rintro ⟨s, t, r, hq, rfl, rfl⟩
    have e : O + s • v + t • u + r • Blind.tv .par v u s t = O + (t + 2 * r * s) • u + (s + r) • v := by
      simp only [Blind.tv]; module
    simp only [Blind.At]
    rw [e]
    obtain ⟨h0, h1⟩ := co_symm hf hF (t + 2 * r * s) (s + r)
    obtain ⟨g0, g1⟩ := co_symm hf hF t s
    rw [swap_eq] at g0 g1
    simp only [Hb.Pol, h0, h1, g0, g1]
    simp only [Blind.Q] at hq
    linear_combination -hq
  · intro hP
    have hQ : (f.symm A) 1 ^ 2 - (f.symm A) 0 = 0 := hA.1
    simp only [Hb.Pol] at hP
    have hDr := co_rep hf D
    have hAr := co_rep hf A
    generalize (f.symm D) 0 = d0 at hP hDr
    generalize (f.symm D) 1 = d1 at hP hDr
    generalize (f.symm A) 0 = a0 at hP hAr hQ
    generalize (f.symm A) 1 = a1 at hP hAr hQ
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = d1 - a1 := ⟨_, rfl⟩
    refine ⟨a1, a0, r, by simp only [Blind.Q]; linarith, by rw [hAr, Blind.At, swap_eq], ?_⟩
    have e0 : d0 = a0 + 2 * r * a1 := by rw [hr]; linear_combination -2 * hP + 2 * hQ
    have e1 : d1 = a1 + r := by rw [hr]; ring
    rw [hDr, hAr]
    simp only [Blind.At, Blind.tv]
    rw [e0, e1]; module

lemma tanH (hf : Co f O u v) (hF : Blind.Fr u v) {A D : Pt} (hA : A ∈ Hb.Sec f .hyp) :
    Blind.Tan .hyp O u v A D ↔ Hb.Pol .hyp (f.symm D) (f.symm A) = 0 := by
  have h1 := hA.1
  simp only [Hb.Q] at h1
  exact tanHO hf hF .hyp (Or.inl rfl) ⟨by linarith, hA.2⟩

lemma tanN (hf : Co f O u v) (hF : Blind.Fr u v) {A D : Pt} (hA : A ∈ Hb.Sec f .hyp ∨ A ∈ Hb.Sec f .hyn) :
    Blind.Tan .opp O u v A D ↔ Hb.Pol .hyp (f.symm D) (f.symm A) = 0 := by
  have h1 : Hb.Q .hyp (f.symm A) = 0 := by rcases hA with h | h; exacts [h.1, h.1]
  simp only [Hb.Q] at h1
  exact tanHO hf hF .opp (Or.inr rfl) (by simp only [Blind.Q]; linarith)

lemma btw_iff (hf : Co f O u v) (hF : Blind.Fr u v) (X Y Z : Pt) :
    Blind.BtwBr O u v X Y Z ↔ Hb.Encl f X Z Y := by
  simp only [Blind.BtwBr, Hb.Encl, Blind.At]
  constructor
  · rintro ⟨s₁, t₁, s₂, t₂, s₃, t₃, rfl, rfl, rfl, h⟩
    rw [(co_symm hf hF s₁ t₁).2, (co_symm hf hF s₂ t₂).2, (co_symm hf hF s₃ t₃).2]
    exact h
  · intro h
    exact ⟨_, _, _, _, _, _, co_rep hf X, co_rep hf Y, co_rep hf Z, h⟩

lemma nest_iff (hf : Co f O u v) (hF : Blind.Fr u v) (Θ E H Z : Pt) :
    Blind.Nest O u v Θ E H Z ↔ Hb.Encl2 f Θ E H Z ∨ Hb.Encl2 f H Z Θ E := by
  simp only [Blind.Nest, Hb.Encl2, btw_iff hf hF]

lemma samebr (hf : Co f O u v) (hF : Blind.Fr u v) (X Y : Pt) :
    Blind.SameBr O u v X Y ↔ 0 < (f.symm X) 0 * (f.symm Y) 0 := by
  simp only [Blind.SameBr, Blind.At]
  constructor
  · rintro ⟨s, t, s', t', rfl, rfl, h⟩
    rw [(co_symm hf hF s t).1, (co_symm hf hF s' t').1]; exact h
  · intro h; exact ⟨_, _, _, _, co_rep hf X, co_rep hf Y, h⟩

end Coords

lemma ln_iff {X P R : Pt} : X ∈ line[ℝ, P, R] ↔ X ∈ Hb.Ln P R := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [Hb.Ln, Set.mem_ofPred_eq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨r, h⟩; exact ⟨r, by rw [← h]; abel⟩
  · rintro ⟨r, h⟩; exact ⟨r, by rw [h]; abel⟩

lemma ln_comm {X P R : Pt} : X ∈ line[ℝ, P, R] ↔ X ∈ line[ℝ, R, P] := by rw [Set.pair_comm]

lemma ln_swap {D C C' : Pt} (hDC : C ≠ D) (h : C' ∉ Hb.Ln D C) : C ∉ Hb.Ln D C' := by
  rintro ⟨t, ht⟩
  have ht0 : t ≠ 0 := by rintro rfl; apply hDC; rw [ht]; simp
  apply h
  refine ⟨t⁻¹, ?_⟩
  rw [ht, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0, one_smul, add_sub_cancel]

lemma harm_iff {D E C F : Pt} (hDE : D ≠ E) :
    Blind.Harm D E C F ↔ Sbtw ℝ E F C ∧ dist C F / dist F E = dist C D / dist D E := by
  unfold Blind.Harm
  constructor
  · rintro ⟨h, e⟩
    refine ⟨h, ?_⟩
    rw [div_eq_div_iff (dist_ne_zero.2 h.ne_left) (dist_ne_zero.2 hDE)]
    linear_combination e
  · rintro ⟨h, e⟩
    rw [div_eq_div_iff (dist_ne_zero.2 h.ne_left) (dist_ne_zero.2 hDE)] at e
    exact ⟨h, by linear_combination e⟩

/-! ### Kinds of section (Book IV, one section) -/

def BK : Hb.Kind → Blind.Kind
  | .par => .par
  | .ell => .ell
  | .hyp => .hyp
  | .hyn => .opp

def U1 : Hb.Kind → Pt → Pt → Pt
  | .par, _, v => v
  | _, u, _ => u

def U2 : Hb.Kind → Pt → Pt → Pt
  | .par, u, _ => u
  | _, _, v => v

lemma BK_ne {k : Hb.Kind} (hk : k ≠ .hyn) : BK k ≠ .opp := by cases k <;> simp_all [BK]

lemma BK_hyp {k : Hb.Kind} (h : BK k = .hyp) : k = .hyp := by cases k <;> simp_all [BK]

lemma K_fr (k : Hb.Kind) {u v : Pt} (hF : Blind.Fr u v) : Blind.Fr (U1 k u v) (U2 k u v) := by
  cases k
  · exact Ha.frame_swap hF
  all_goals exact hF

section K

variable {f : Pt ≃ᵃ[ℝ] Pt} {O u v : Pt} {k : Hb.Kind}

lemma K_sec (hk : k ≠ .hyn) (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) :
    X ∈ Hb.Sec f k ↔ X ∈ Blind.cv (BK k) O (U1 k u v) (U2 k u v) := by
  cases k
  · exact sec_par hf hF X
  · exact sec_ell hf hF X
  · exact sec_hyp hf hF X
  · exact absurd rfl hk

lemma K_out (hk : k ≠ .hyn) (hf : Co f O u v) (hF : Blind.Fr u v) (X : Pt) :
    Hb.Outside f k X ↔ Blind.outside (BK k) O (U1 k u v) (U2 k u v) X := by
  cases k
  · exact out_par hf hF X
  · exact out_ell hf hF X
  · exact out_hyp hf hF X
  · exact absurd rfl hk

lemma K_tan (hk : k ≠ .hyn) (hf : Co f O u v) (hF : Blind.Fr u v) {A D : Pt} (hA : A ∈ Hb.Sec f k) :
    Blind.Tan (BK k) O (U1 k u v) (U2 k u v) A D ↔ Hb.Pol k (f.symm D) (f.symm A) = 0 := by
  cases k
  · exact tanP hf hF hA
  · exact tanE hf hF hA
  · exact tanH hf hF hA
  · exact absurd rfl hk

lemma K_qpos (hk : k ≠ .hyn) {D : Pt} (hout : Hb.Outside f k D) (hang : k = .hyp → Hb.InAngle f D) :
    0 < Hb.Q k (f.symm D) := by
  cases k
  · exact Hb.qpos_out (Or.inl rfl) hout
  · exact Hb.qpos_out (Or.inr rfl) hout
  · exact Hb.qpos_angle hout (hang rfl)
  · exact absurd rfl hk

end K

lemma K_pick (k' : Blind.Kind) (hk' : k' ≠ .opp) (u v : Pt) :
    ∃ k a b, k ≠ .hyn ∧ BK k = k' ∧ U1 k a b = u ∧ U2 k a b = v ∧ (Blind.Fr u v → Blind.Fr a b) := by
  cases k'
  · exact ⟨.ell, u, v, by decide, rfl, rfl, rfl, id⟩
  · exact ⟨.par, v, u, by decide, rfl, rfl, rfl, Ha.frame_swap⟩
  · exact ⟨.hyp, u, v, by decide, rfl, rfl, rfl, id⟩
  · exact absurd rfl hk'

lemma polN {f : Pt ≃ᵃ[ℝ] Pt} {D A : Pt} (h : Hb.Touch f .hyn D A) : Hb.Pol .hyp (f.symm D) (f.symm A) = 0 := by
  have := Hb.polar_of_touch h; simpa only [Hb.Pol] using this

lemma touchN {f : Pt ≃ᵃ[ℝ] Pt} {D A : Pt} (hA : A ∈ Hb.Sec f .hyn) (hP : Hb.Pol .hyp (f.symm D) (f.symm A) = 0)
    (hQ : 0 < Hb.Q .hyp (f.symm D)) : Hb.Touch f .hyn D A :=
  Hb.touch_of_polar hA (by simpa only [Hb.Pol] using hP) (by simpa only [Hb.Q] using hQ)

/-! ### Book IV -/

theorem c26_equiv : OldestOpen.Listed.r3u21.c26 ↔ Blind.c26 := by
  constructor
  · intro hm k' O u v D B E C Z hk' hang ⟨hF, hout, hB, hT, hE, hC, h1, hH⟩
    obtain ⟨k, a, b, hk, rfl, rfl, rfl, hab⟩ := K_pick k' hk' u v
    have hab' := hab hF
    obtain ⟨f, hf⟩ := co_of_fr hab' O
    have hang' : k = .hyp → Hb.InAngle f D := by
      rintro rfl; exact (ang1 hf hab' D).2 (hang rfl)
    have hout' := (K_out hk hf hab' D).2 hout
    have hB' := (K_sec hk hf hab' B).2 hB
    have hQ := K_qpos hk hout' hang'
    have hT' := Hb.touch_of_polar hB' ((K_tan hk hf hab' hB').1 hT) hQ
    have hH' := (harm_iff h1.left_ne).1 hH
    obtain ⟨A, hA, hAB, hAl, hAT⟩ := hm f k hk D B E C Z hout' hang' hT' ((K_sec hk hf hab' E).2 hE)
      ((K_sec hk hf hab' C).2 hC) h1 hH'.1 hH'.2
    exact ⟨A, (K_sec hk hf hab' A).1 hA, hAB, ln_iff.2 hAl, (K_tan hk hf hab' hA).2 (Hb.polar_of_touch hAT)⟩
  · intro hb f k hk D B E C F hout hang hT hE hC h1 h2 hr
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQ := K_qpos hk hout hang
    obtain ⟨X, hX, hXB, hXl, hXT⟩ := hb (BK k) O (U1 k u v) (U2 k u v) D B E C F (BK_ne hk)
      (fun h => by
        have := BK_hyp h
        subst this; exact (ang1 hf hF D).1 (hang rfl))
      ⟨K_fr k hF, (K_out hk hf hF D).1 hout, (K_sec hk hf hF B).1 hT.1,
        (K_tan hk hf hF hT.1).2 (Hb.polar_of_touch hT), (K_sec hk hf hF E).1 hE, (K_sec hk hf hF C).1 hC, h1,
        (harm_iff h1.left_ne).2 ⟨h2, hr⟩⟩
    have hX' := (K_sec hk hf hF X).2 hX
    exact ⟨X, hX', hXB, ln_iff.1 hXl, Hb.touch_of_polar hX' ((K_tan hk hf hF hX').1 hXT) hQ⟩

theorem c27_equiv : OldestOpen.Listed.r3u21.c27 ↔ Blind.c27 := by
  constructor
  · intro hm O u v D B E C Z hang ⟨hF, hout, hB, hT, hE, hC, h1, hH⟩ hbt
    obtain ⟨f, hf⟩ := co_of_fr hF O
    have hout' := (out_hyp hf hF D).2 hout
    have hang' := (ang1 hf hF D).2 hang
    have hB' := (sec_hyp hf hF B).2 hB
    have hH' := (harm_iff h1.left_ne).1 hH
    obtain ⟨A, hA, hAB, hAl, hAT⟩ := hm f D B E C Z hout' hang'
      (Hb.touch_of_polar hB' ((tanH hf hF hB').1 hT) (Hb.qpos_angle hout' hang'))
      ((sec_hyp hf hF E).2 hE) ((sec_hyp hf hF C).2 hC) ((btw_iff hf hF E B C).1 hbt) h1 hH'.1 hH'.2
    exact ⟨A, (sec_hyp hf hF A).1 hA, hAB, ln_iff.2 hAl, (tanH hf hF hA).2 (Hb.polar_of_touch hAT)⟩
  · intro hb f D B E C F hout hang hT hE hC hen h1 h2 hr
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    obtain ⟨X, hX, hXB, hXl, hXT⟩ := hb O u v D B E C F ((ang1 hf hF D).1 hang)
      ⟨hF, (out_hyp hf hF D).1 hout, (sec_hyp hf hF B).1 hT.1, (tanH hf hF hT.1).2 (Hb.polar_of_touch hT),
        (sec_hyp hf hF E).1 hE, (sec_hyp hf hF C).1 hC, h1, (harm_iff h1.left_ne).2 ⟨h2, hr⟩⟩
      ((btw_iff hf hF E B C).2 hen)
    have hX' := (sec_hyp hf hF X).2 hX
    exact ⟨X, hX', hXB, ln_iff.1 hXl, Hb.touch_of_polar hX' ((tanH hf hF hX').1 hXT) (Hb.qpos_angle hout hang)⟩

theorem c28_equiv : OldestOpen.Listed.r3u21.c28 ↔ Blind.c28 := by
  constructor
  · intro hm O u v D B E C Z hang ⟨hF, hout, hB, hT, hE, hC, h1, hH⟩ hbt
    obtain ⟨f, hf⟩ := co_of_fr hF O
    have hout' := (out_hyp hf hF D).2 hout
    have hang' := (ang1 hf hF D).2 hang
    have hB' := (sec_hyp hf hF B).2 hB
    have hH' := (harm_iff h1.left_ne).1 hH
    obtain ⟨A, hA, hAB, hAl, hAT⟩ := hm f D B E C Z hout' hang'
      (Hb.touch_of_polar hB' ((tanH hf hF hB').1 hT) (Hb.qpos_angle hout' hang'))
      ((sec_hyp hf hF E).2 hE) ((sec_hyp hf hF C).2 hC) (fun h => hbt ((btw_iff hf hF E B C).2 h)) h1 hH'.1 hH'.2
    exact ⟨A, (sec_hyp hf hF A).1 hA, hAB, ln_iff.2 hAl, (tanH hf hF hA).2 (Hb.polar_of_touch hAT)⟩
  · intro hb f D B E C F hout hang hT hE hC hen h1 h2 hr
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    obtain ⟨X, hX, hXB, hXl, hXT⟩ := hb O u v D B E C F ((ang1 hf hF D).1 hang)
      ⟨hF, (out_hyp hf hF D).1 hout, (sec_hyp hf hF B).1 hT.1, (tanH hf hF hT.1).2 (Hb.polar_of_touch hT),
        (sec_hyp hf hF E).1 hE, (sec_hyp hf hF C).1 hC, h1, (harm_iff h1.left_ne).2 ⟨h2, hr⟩⟩
      (fun h => hen ((btw_iff hf hF E B C).1 h))
    have hX' := (sec_hyp hf hF X).2 hX
    exact ⟨X, hX', hXB, ln_iff.1 hXl, Hb.touch_of_polar hX' ((tanH hf hF hX').1 hXT) (Hb.qpos_angle hout hang)⟩

theorem c29_equiv : OldestOpen.Listed.r3u21.c29 ↔ Blind.c29 := by
  constructor
  · intro hm O u v D B E C Z hang ⟨hF, hout, hB, hT, hE, hC, h1, hH⟩ hbt
    obtain ⟨f, hf⟩ := co_of_fr hF O
    have hout' := (out_hyp hf hF D).2 hout
    have hang' := (ang3 hf hF D).2 hang
    have hB' := (sec_hyp hf hF B).2 hB
    have hH' := (harm_iff h1.left_ne).1 hH
    obtain ⟨A, hA, hAl, hAT⟩ := hm f D B E C Z hout' hang'
      (Hb.touch_of_polar hB' ((tanH hf hF hB').1 hT) (Hb.qpos_adj hang'))
      ((sec_hyp hf hF E).2 hE) ((sec_hyp hf hF C).2 hC) ((btw_iff hf hF E B C).1 hbt) h1 hH'.1 hH'.2
    exact ⟨A, (sec_hyn hf hF A).1 hA, ln_iff.2 hAl, (tanN hf hF (Or.inr hA)).2 (polN hAT)⟩
  · intro hb f D B E C F hout hang hT hE hC hen h1 h2 hr
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    obtain ⟨X, hX, hXl, hXT⟩ := hb O u v D B E C F ((ang3 hf hF D).1 hang)
      ⟨hF, (out_hyp hf hF D).1 hout, (sec_hyp hf hF B).1 hT.1, (tanH hf hF hT.1).2 (Hb.polar_of_touch hT),
        (sec_hyp hf hF E).1 hE, (sec_hyp hf hF C).1 hC, h1, (harm_iff h1.left_ne).2 ⟨h2, hr⟩⟩
      ((btw_iff hf hF E B C).2 hen)
    have hX' := (sec_hyn hf hF X).2 hX
    exact ⟨X, hX', ln_iff.1 hXl, touchN hX' ((tanN hf hF (Or.inr hX')).1 hXT) (Hb.qpos_adj hang)⟩


theorem c31_equiv : OldestOpen.Listed.r3u21.c31 ↔ Blind.c31 := by
  constructor
  · intro hm O u v D B E Z σ hang ⟨hF, hout, hB, hT, hσ, hE, hP, h1, h2⟩
    obtain ⟨f, hf⟩ := co_of_fr hF O
    have hout' := (out_hyp hf hF D).2 hout
    have hang' := (ang1 hf hF D).2 hang
    have hB' := (sec_hyp hf hF B).2 hB
    obtain ⟨A, hA, hAB, hAl, hAT⟩ := hm f σ hσ D B E Z hout' hang'
      (Hb.touch_of_polar hB' ((tanH hf hF hB').1 hT) (Hb.qpos_angle hout' hang'))
      ((sec_hyp hf hF E).2 hE) ((parasym hf hF σ D E).2 ⟨h1.left_ne, hP⟩) h1 h2
    exact ⟨A, (sec_hyp hf hF A).1 hA, hAB, ln_iff.2 hAl, (tanH hf hF hA).2 (Hb.polar_of_touch hAT)⟩
  · intro hb f σ hσ D B E Z hout hang hT hE hP h1 h2
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    obtain ⟨X, hX, hXB, hXl, hXT⟩ := hb O u v D B E Z σ ((ang1 hf hF D).1 hang)
      ⟨hF, (out_hyp hf hF D).1 hout, (sec_hyp hf hF B).1 hT.1, (tanH hf hF hT.1).2 (Hb.polar_of_touch hT), hσ,
        (sec_hyp hf hF E).1 hE, ((parasym hf hF σ D E).1 hP).2, h1, h2⟩
    have hX' := (sec_hyp hf hF X).2 hX
    exact ⟨X, hX', hXB, ln_iff.1 hXl, Hb.touch_of_polar hX' ((tanH hf hF hX').1 hXT) (Hb.qpos_angle hout hang)⟩

theorem c32_equiv : OldestOpen.Listed.r3u21.c32 ↔ Blind.c32 := by
  constructor
  · intro hm O u v D B E Z σ hang ⟨hF, hout, hB, hT, hσ, hE, hP, h1, h2⟩
    obtain ⟨f, hf⟩ := co_of_fr hF O
    have hout' := (out_hyp hf hF D).2 hout
    have hang' := (ang3 hf hF D).2 hang
    have hB' := (sec_hyp hf hF B).2 hB
    obtain ⟨A, hA, hAl, hAT⟩ := hm f σ hσ D B E Z hout' hang'
      (Hb.touch_of_polar hB' ((tanH hf hF hB').1 hT) (Hb.qpos_adj hang'))
      ((sec_hyp hf hF E).2 hE) ((parasym hf hF σ D E).2 ⟨h1.left_ne, hP⟩) h1 h2
    exact ⟨A, (sec_hyn hf hF A).1 hA, ln_iff.2 hAl, (tanN hf hF (Or.inr hA)).2 (polN hAT)⟩
  · intro hb f σ hσ D B E Z hout hang hT hE hP h1 h2
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    obtain ⟨X, hX, hXl, hXT⟩ := hb O u v D B E Z σ ((ang3 hf hF D).1 hang)
      ⟨hF, (out_hyp hf hF D).1 hout, (sec_hyp hf hF B).1 hT.1, (tanH hf hF hT.1).2 (Hb.polar_of_touch hT), hσ,
        (sec_hyp hf hF E).1 hE, ((parasym hf hF σ D E).1 hP).2, h1, h2⟩
    have hX' := (sec_hyn hf hF X).2 hX
    exact ⟨X, hX', ln_iff.1 hXl, touchN hX' ((tanN hf hF (Or.inr hX')).1 hXT) (Hb.qpos_adj hang)⟩

theorem c34_equiv : OldestOpen.Listed.r3u21.c34 ↔ Blind.c34 := by
  constructor
  · intro hm k' O u v D Θ E H Z Λ K hk' hang ⟨hF, hout, hΘ, hE, hH, hZ, h1, h2, hnot, hm1, hm2⟩
    obtain ⟨k, a, b, hk, rfl, rfl, rfl, hab⟩ := K_pick k' hk' u v
    have hab' := hab hF
    obtain ⟨f, hf⟩ := co_of_fr hab' O
    have hang' : k = .hyp → Hb.InAngle f D := by
      rintro rfl; exact (ang1 hf hab' D).2 (hang rfl)
    have hout' := (K_out hk hf hab' D).2 hout
    have hm1' := (harm_iff h1.left_ne).1 hm1
    have hm2' := (harm_iff h2.left_ne).1 hm2
    obtain ⟨A, A', hne, hA, hA', hAl, hA'l, hT, hT'⟩ := hm f k hk D Θ E Λ H Z K hout' hang'
      ((K_sec hk hf hab' Θ).2 hΘ) ((K_sec hk hf hab' E).2 hE) ((K_sec hk hf hab' H).2 hH)
      ((K_sec hk hf hab' Z).2 hZ) (fun h => hnot (ln_iff.2 h)) h1 hm1'.1 hm1'.2 h2 hm2'.1 hm2'.2
    exact ⟨A, (K_sec hk hf hab' A).1 hA, A', (K_sec hk hf hab' A').1 hA', hne, ln_iff.2 hAl, ln_iff.2 hA'l,
      (K_tan hk hf hab' hA).2 (Hb.polar_of_touch hT), (K_tan hk hf hab' hA').2 (Hb.polar_of_touch hT')⟩
  · intro hb f k hk D E C F E' C' F' hout hang hE hC hE' hC' hnot h1 h2 hr h1' h2' hr'
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQ := K_qpos hk hout hang
    obtain ⟨X, hX, Y, hY, hne, hXl, hYl, hXT, hYT⟩ := hb (BK k) O (U1 k u v) (U2 k u v) D E C E' C' F F'
      (BK_ne hk)
      (fun h => by
        have := BK_hyp h
        subst this; exact (ang1 hf hF D).1 (hang rfl))
      ⟨K_fr k hF, (K_out hk hf hF D).1 hout, (K_sec hk hf hF E).1 hE, (K_sec hk hf hF C).1 hC,
        (K_sec hk hf hF E').1 hE', (K_sec hk hf hF C').1 hC', h1, h1', fun h => hnot (ln_iff.1 h),
        (harm_iff h1.left_ne).2 ⟨h2, hr⟩, (harm_iff h1'.left_ne).2 ⟨h2', hr'⟩⟩
    have hX' := (K_sec hk hf hF X).2 hX
    have hY' := (K_sec hk hf hF Y).2 hY
    exact ⟨X, Y, hne, hX', hY', ln_iff.1 hXl, ln_iff.1 hYl,
      Hb.touch_of_polar hX' ((K_tan hk hf hF hX').1 hXT) hQ, Hb.touch_of_polar hY' ((K_tan hk hf hF hY').1 hYT) hQ⟩

theorem c35_equiv : OldestOpen.Listed.r3u21.c35 ↔ Blind.c35 := by
  constructor
  · intro hm O u v D Θ E H Z Λ K hang ⟨hF, hout, hΘ, hE, hH, hZ, h1, h2, hnot, hm1, hm2⟩ hN
    obtain ⟨f, hf⟩ := co_of_fr hF O
    have hout' := (out_hyp hf hF D).2 hout
    have hang' := (ang1 hf hF D).2 hang
    have hm1' := (harm_iff h1.left_ne).1 hm1
    have hm2' := (harm_iff h2.left_ne).1 hm2
    have hnot' : Z ∉ Hb.Ln D E := fun h => hnot (ln_iff.2 h)
    rcases (nest_iff hf hF Θ E H Z).1 hN with hN | hN
    · obtain ⟨A, A', hne, hA, hA', hAl, hA'l, hT, hT'⟩ := hm f D Θ E Λ H Z K hout' hang'
        ((sec_hyp hf hF Θ).2 hΘ) ((sec_hyp hf hF E).2 hE) ((sec_hyp hf hF H).2 hH) ((sec_hyp hf hF Z).2 hZ)
        hnot' h1 hm1'.1 hm1'.2 h2 hm2'.1 hm2'.2 hN
      exact ⟨A, (sec_hyp hf hF A).1 hA, A', (sec_hyp hf hF A').1 hA', hne, ln_iff.2 hAl, ln_iff.2 hA'l,
        (tanH hf hF hA).2 (Hb.polar_of_touch hT), (tanH hf hF hA').2 (Hb.polar_of_touch hT')⟩
    · obtain ⟨A, A', hne, hA, hA', hAl, hA'l, hT, hT'⟩ := hm f D H Z K Θ E Λ hout' hang'
        ((sec_hyp hf hF H).2 hH) ((sec_hyp hf hF Z).2 hZ) ((sec_hyp hf hF Θ).2 hΘ) ((sec_hyp hf hF E).2 hE)
        (ln_swap h1.left_ne_right.symm hnot') h2 hm2'.1 hm2'.2 h1 hm1'.1 hm1'.2 hN
      exact ⟨A, (sec_hyp hf hF A).1 hA, A', (sec_hyp hf hF A').1 hA', hne, ln_comm.1 (ln_iff.2 hAl),
        ln_comm.1 (ln_iff.2 hA'l), (tanH hf hF hA).2 (Hb.polar_of_touch hT), (tanH hf hF hA').2 (Hb.polar_of_touch hT')⟩
  · intro hb f D E C F E' C' F' hout hang hE hC hE' hC' hnot h1 h2 hr h1' h2' hr' hN
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQ := Hb.qpos_angle hout hang
    obtain ⟨X, hX, Y, hY, hne, hXl, hYl, hXT, hYT⟩ := hb O u v D E C E' C' F F' ((ang1 hf hF D).1 hang)
      ⟨hF, (out_hyp hf hF D).1 hout, (sec_hyp hf hF E).1 hE, (sec_hyp hf hF C).1 hC,
        (sec_hyp hf hF E').1 hE', (sec_hyp hf hF C').1 hC', h1, h1', fun h => hnot (ln_iff.1 h),
        (harm_iff h1.left_ne).2 ⟨h2, hr⟩, (harm_iff h1'.left_ne).2 ⟨h2', hr'⟩⟩ ((nest_iff hf hF E C E' C').2 (Or.inl hN))
    have hX' := (sec_hyp hf hF X).2 hX
    have hY' := (sec_hyp hf hF Y).2 hY
    exact ⟨X, Y, hne, hX', hY', ln_iff.1 hXl, ln_iff.1 hYl,
      Hb.touch_of_polar hX' ((tanH hf hF hX').1 hXT) hQ, Hb.touch_of_polar hY' ((tanH hf hF hY').1 hYT) hQ⟩

theorem c36_equiv : OldestOpen.Listed.r3u21.c36 ↔ Blind.c36 := by
  constructor
  · intro hm O u v D Θ E H Z Λ K ⟨hF, hout, hΘ, hE, hH, hZ, h1, h2, hnot, hm1, hm2⟩ hN
    obtain ⟨f, hf⟩ := co_of_fr hF O
    have hout' := (out_hyp hf hF D).2 hout
    have hm1' := (harm_iff h1.left_ne).1 hm1
    have hm2' := (harm_iff h2.left_ne).1 hm2
    obtain ⟨hang, A, A', hne, hA, hA', hAl, hA'l, hT, hT'⟩ := hm f D Θ E Λ H Z K hout'
      ((sec_hyp hf hF Θ).2 hΘ) ((sec_hyp hf hF E).2 hE) ((sec_hyp hf hF H).2 hH) ((sec_hyp hf hF Z).2 hZ)
      (fun h => hnot (ln_iff.2 h)) h1 hm1'.1 hm1'.2 h2 hm2'.1 hm2'.2
      (fun h => hN ((nest_iff hf hF Θ E H Z).2 (Or.inl h))) (fun h => hN ((nest_iff hf hF Θ E H Z).2 (Or.inr h)))
    exact ⟨(ang1 hf hF D).1 hang, A, (sec_hyp hf hF A).1 hA, A', (sec_hyp hf hF A').1 hA', hne, ln_iff.2 hAl,
      ln_iff.2 hA'l, (tanH hf hF hA).2 (Hb.polar_of_touch hT), (tanH hf hF hA').2 (Hb.polar_of_touch hT')⟩
  · intro hb f D E C F E' C' F' hout hE hC hE' hC' hnot h1 h2 hr h1' h2' hr' hn1 hn2
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    obtain ⟨hang, X, hX, Y, hY, hne, hXl, hYl, hXT, hYT⟩ := hb O u v D E C E' C' F F'
      ⟨hF, (out_hyp hf hF D).1 hout, (sec_hyp hf hF E).1 hE, (sec_hyp hf hF C).1 hC,
        (sec_hyp hf hF E').1 hE', (sec_hyp hf hF C').1 hC', h1, h1', fun h => hnot (ln_iff.1 h),
        (harm_iff h1.left_ne).2 ⟨h2, hr⟩, (harm_iff h1'.left_ne).2 ⟨h2', hr'⟩⟩
      (fun h => by rcases (nest_iff hf hF E C E' C').1 h with h | h; exacts [hn1 h, hn2 h])
    have hang' := (ang1 hf hF D).2 hang
    have hQ := Hb.qpos_angle hout hang'
    have hX' := (sec_hyp hf hF X).2 hX
    have hY' := (sec_hyp hf hF Y).2 hY
    exact ⟨hang', X, Y, hne, hX', hY', ln_iff.1 hXl, ln_iff.1 hYl,
      Hb.touch_of_polar hX' ((tanH hf hF hX').1 hXT) hQ, Hb.touch_of_polar hY' ((tanH hf hF hY').1 hYT) hQ⟩

theorem c37_equiv : OldestOpen.Listed.r3u21.c37 ↔ Blind.c37 := by
  constructor
  · intro hm O u v D Θ E H Z Λ K hang ⟨hF, hout, hΘ, hE, hH, hZ, h1, h2, hnot, hm1, hm2⟩ hN
    obtain ⟨f, hf⟩ := co_of_fr hF O
    have hout' := (out_hyp hf hF D).2 hout
    have hang' := (ang3 hf hF D).2 hang
    have hm1' := (harm_iff h1.left_ne).1 hm1
    have hm2' := (harm_iff h2.left_ne).1 hm2
    have hnot' : Z ∉ Hb.Ln D E := fun h => hnot (ln_iff.2 h)
    have fin : ∀ {P R : Pt}, (∃ A A', A ∈ Hb.Sec f .hyp ∧ A' ∈ Hb.Sec f .hyn ∧ A ∈ Hb.Ln P R ∧ A' ∈ Hb.Ln P R ∧
        Hb.Touch f .hyp D A ∧ Hb.Touch f .hyn D A') → (∀ X, X ∈ Hb.Ln P R → X ∈ line[ℝ, Λ, K]) →
        Blind.Two .opp O u v D Λ K (Blind.cv .hyp O u v) (Blind.brN O u v) := by
      intro P R ⟨A, A', hA, hA', hAl, hA'l, hT, hT'⟩ hl
      refine ⟨A, (sec_hyp hf hF A).1 hA, A', (sec_hyn hf hF A').1 hA', ?_, hl A hAl, hl A' hA'l,
        (tanN hf hF (Or.inl hA)).2 (Hb.polar_of_touch hT), (tanN hf hF (Or.inr hA')).2 (polN hT')⟩
      rintro rfl; linarith [hA.2, hA'.2, show (0 : ℝ) < (f.symm A) 0 from hA.2,
        show (f.symm A) 0 < 0 from hA'.2]
    rcases (nest_iff hf hF Θ E H Z).1 hN with hN | hN
    · exact fin (hm f D Θ E Λ H Z K hout' hang'
        ((sec_hyp hf hF Θ).2 hΘ) ((sec_hyp hf hF E).2 hE) ((sec_hyp hf hF H).2 hH) ((sec_hyp hf hF Z).2 hZ)
        hnot' h1 hm1'.1 hm1'.2 h2 hm2'.1 hm2'.2 hN) (fun X h => ln_iff.2 h)
    · exact fin (hm f D H Z K Θ E Λ hout' hang'
        ((sec_hyp hf hF H).2 hH) ((sec_hyp hf hF Z).2 hZ) ((sec_hyp hf hF Θ).2 hΘ) ((sec_hyp hf hF E).2 hE)
        (ln_swap h1.left_ne_right.symm hnot') h2 hm2'.1 hm2'.2 h1 hm1'.1 hm1'.2 hN)
        (fun X h => ln_comm.1 (ln_iff.2 h))
  · intro hb f D E C F E' C' F' hout hang hE hC hE' hC' hnot h1 h2 hr h1' h2' hr' hN
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQ := Hb.qpos_adj hang
    obtain ⟨X, hX, Y, hY, -, hXl, hYl, hXT, hYT⟩ := hb O u v D E C E' C' F F' ((ang3 hf hF D).1 hang)
      ⟨hF, (out_hyp hf hF D).1 hout, (sec_hyp hf hF E).1 hE, (sec_hyp hf hF C).1 hC,
        (sec_hyp hf hF E').1 hE', (sec_hyp hf hF C').1 hC', h1, h1', fun h => hnot (ln_iff.1 h),
        (harm_iff h1.left_ne).2 ⟨h2, hr⟩, (harm_iff h1'.left_ne).2 ⟨h2', hr'⟩⟩ ((nest_iff hf hF E C E' C').2 (Or.inl hN))
    have hX' := (sec_hyp hf hF X).2 hX
    have hY' := (sec_hyn hf hF Y).2 hY
    exact ⟨X, Y, hX', hY', ln_iff.1 hXl, ln_iff.1 hYl,
      Hb.touch_of_polar hX' ((tanN hf hF (Or.inl hX')).1 hXT) hQ, touchN hY' ((tanN hf hF (Or.inr hY')).1 hYT) hQ⟩

lemma centre_pol {f : Pt ≃ᵃ[ℝ] Pt} {σ : ℝ} {D X : Pt} (hD : Hb.OnAsym f σ D)
    (hP : Hb.Pol .hyp (f.symm D) (f.symm X) = 0) : (f.symm D) 0 ≠ 0 := by
  intro h0
  have hD1 : (f.symm D) 1 = σ * (f.symm D) 0 := hD
  rw [h0, mul_zero] at hD1
  simp only [Hb.Pol, h0, hD1] at hP
  norm_num at hP

theorem c30_equiv : OldestOpen.Listed.r3u21.c30 ↔ Blind.c30 := by
  constructor
  · intro hm O u v D B E C Z σ hD ⟨hF, hout, hB, hT, hE, hC, h1, hH⟩
    obtain ⟨f, hf⟩ := co_of_fr hF O
    obtain ⟨hσ, hD', -⟩ := (onasym hf hF σ D).1 hD
    have hB' := (sec_hyp hf hF B).2 hB
    have hH' := (harm_iff h1.left_ne).1 hH
    exact ((parasym hf hF σ B Z).1 (hm f σ hσ D B E C Z ((out_hyp hf hF D).2 hout) hD'
      (Hb.touch_of_polar hB' ((tanH hf hF hB').1 hT) (Hb.qpos_asym hσ hD'))
      ((sec_hyp hf hF E).2 hE) ((sec_hyp hf hF C).2 hC) h1 hH'.1 hH'.2)).2
  · intro hb f σ hσ D B E C F hout hD hT hE hC h1 h2 hr
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQD := Hb.qpos_asym hσ hD
    have hP := Hb.polar_of_touch hT
    obtain ⟨-, hQF, -⟩ := Hb.secant_in hE.1 hC.1 h1 h2 hr hQD
    have hne : B ≠ F := by intro h; have := hT.1.1; rw [h] at this; linarith
    exact (parasym hf hF σ B F).2 ⟨hne, hb O u v D B E C F σ
      ((onasym hf hF σ D).2 ⟨hσ, hD, centre_pol hD hP⟩)
      ⟨hF, (out_hyp hf hF D).1 hout, (sec_hyp hf hF B).1 hT.1, (tanH hf hF hT.1).2 hP,
        (sec_hyp hf hF E).1 hE, (sec_hyp hf hF C).1 hC, h1, (harm_iff h1.left_ne).2 ⟨h2, hr⟩⟩⟩

theorem c33_equiv : OldestOpen.Listed.r3u21.c33 ↔ Blind.c33 := by
  constructor
  · intro hm O u v D B E Z σ σ' hD ⟨hF, hout, hB, hT, hσ', hE, hP, h1, h2⟩
    obtain ⟨f, hf⟩ := co_of_fr hF O
    obtain ⟨hσ, hD', -⟩ := (onasym hf hF σ D).1 hD
    have hB' := (sec_hyp hf hF B).2 hB
    exact ((parasym hf hF σ B Z).1 (hm f σ σ' hσ hσ' D B E Z ((out_hyp hf hF D).2 hout) hD'
      (Hb.touch_of_polar hB' ((tanH hf hF hB').1 hT) (Hb.qpos_asym hσ hD'))
      ((sec_hyp hf hF E).2 hE) ((parasym hf hF σ' D E).2 ⟨h1.left_ne, hP⟩) h1 h2)).2
  · intro hb f σ σ' hσ hσ' D B E Z hout hD hT hE hpar h1 h2
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQD := Hb.qpos_asym hσ hD
    have hP := Hb.polar_of_touch hT
    obtain ⟨-, hQZ, -⟩ := Hb.dbl hE.1 (Hb.aq0 hσ' hpar) h1 h2
    have hne : B ≠ Z := by intro h; have := hT.1.1; rw [h, hQZ] at this; linarith
    exact (parasym hf hF σ B Z).2 ⟨hne, hb O u v D B E Z σ σ' ((onasym hf hF σ D).2 ⟨hσ, hD, centre_pol hD hP⟩)
      ⟨hF, (out_hyp hf hF D).1 hout, (sec_hyp hf hF B).1 hT.1, (tanH hf hF hT.1).2 hP, hσ',
        (sec_hyp hf hF E).1 hE, ((parasym hf hF σ' D E).1 hpar).2, h1, h2⟩⟩

theorem c38_equiv : OldestOpen.Listed.r3u21.c38 ↔ Blind.c38 := by
  constructor
  · intro hm O u v D Θ E H Z Λ K σ hD ⟨hF, hout, hΘ, hE, hH, hZ, h1, h2, hnot, hm1, hm2⟩
    obtain ⟨f, hf⟩ := co_of_fr hF O
    obtain ⟨hσ, hD', -⟩ := (onasym hf hF σ D).1 hD
    have hm1' := (harm_iff h1.left_ne).1 hm1
    have hm2' := (harm_iff h2.left_ne).1 hm2
    obtain ⟨hPa, A, hA, hAl, hAT⟩ := hm f σ hσ D Θ E Λ H Z K ((out_hyp hf hF D).2 hout) hD'
      ((sec_hyp hf hF Θ).2 hΘ) ((sec_hyp hf hF E).2 hE) ((sec_hyp hf hF H).2 hH) ((sec_hyp hf hF Z).2 hZ)
      (fun h => hnot (ln_iff.2 h)) h1 hm1'.1 hm1'.2 h2 hm2'.1 hm2'.2
    exact ⟨((parasym hf hF σ Λ K).1 hPa).2, A, (sec_hyp hf hF A).1 hA, ln_iff.2 hAl,
      (tanH hf hF hA).2 (Hb.polar_of_touch hAT)⟩
  · intro hb f σ hσ D E C F E' C' F' hout hD hE hC hE' hC' hl h1 h2 hr h1' h2' hr'
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQD := Hb.qpos_asym hσ hD
    obtain ⟨hPF, -, ⟨τ, hτ, hFτ⟩, -, -⟩ := Hb.secant_in hE.1 hC.1 h1 h2 hr hQD
    obtain ⟨-, -, ⟨τ', hτ', hF'τ⟩, -, -⟩ := Hb.secant_in hE'.1 hC'.1 h1' h2' hr' hQD
    have hne := Hb.ne_of_lines hFτ hF'τ hτ' hl
    obtain ⟨hPa, X, hX, hXl, hXT⟩ := hb O u v D E C E' C' F F' σ ((onasym hf hF σ D).2 ⟨hσ, hD, centre_pol hD hPF⟩)
      ⟨hF, (out_hyp hf hF D).1 hout, (sec_hyp hf hF E).1 hE, (sec_hyp hf hF C).1 hC,
        (sec_hyp hf hF E').1 hE', (sec_hyp hf hF C').1 hC', h1, h1', fun h => hl (ln_iff.1 h),
        (harm_iff h1.left_ne).2 ⟨h2, hr⟩, (harm_iff h1'.left_ne).2 ⟨h2', hr'⟩⟩
    have hX' := (sec_hyp hf hF X).2 hX
    exact ⟨(parasym hf hF σ F F').2 ⟨hne, hPa⟩, X, hX', ln_iff.1 hXl,
      Hb.touch_of_polar hX' ((tanH hf hF hX').1 hXT) hQD⟩

lemma ratio39 {D Th E K : Pt} (hDT : D ≠ Th) (hKT : K ≠ Th) :
    dist D E / dist D Th = dist E K / dist K Th ↔ dist E K * dist D Th = dist K Th * dist E D := by
  rw [div_eq_div_iff (dist_ne_zero.2 hDT) (dist_ne_zero.2 hKT), dist_comm E D]
  constructor <;> intro h <;> linear_combination -h

theorem c39_equiv : OldestOpen.Listed.r3u21.c39 ↔ Blind.c39 := by
  constructor
  · intro hm O u v D Θ E H K Λ σ hF hD hΘ hE h1 hK hH hP h3 hd
    obtain ⟨f, hf⟩ := co_of_fr hF O
    obtain ⟨hσ, hD', -⟩ := (onasym hf hF σ D).1 hD
    have hQD := Hb.qpos_asym hσ hD'
    have hout : Hb.Outside f .hyp D := ⟨fun h => by linarith [h.1], fun h => by linarith [h.1]⟩
    rw [sub_dir] at hP
    obtain ⟨hPa, A, hA, hAl, hAT⟩ := hm f σ hσ D Θ E K H Λ hout hD' ((sec_hyp hf hF Θ).2 hΘ)
      ((sec_hyp hf hF E).2 hE) h1 hK.1 ((ratio39 h1.left_ne hK.1.ne_left).2 hK.2) ((sec_hyp hf hF H).2 hH)
      ((parasym hf hF (-σ) D H).2 ⟨h3.left_ne, hP⟩) h3 hd
    exact ⟨((parasym hf hF σ K Λ).1 hPa).2, A, (sec_hyp hf hF A).1 hA, ln_iff.2 hAl,
      (tanH hf hF hA).2 (Hb.polar_of_touch hAT)⟩
  · intro hb f σ hσ D Th E K H L hout hD hTh hE h1 h2 hr hH hpar h3 hd
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQD := Hb.qpos_asym hσ hD
    have hx : (f.symm D) 0 ≠ 0 := by
      intro h0
      have hD1 : (f.symm D) 1 = σ * (f.symm D) 0 := hD
      rw [h0, mul_zero] at hD1
      have hp : (f.symm H - f.symm D) 1 = -σ * (f.symm H - f.symm D) 0 := hpar.2
      simp only [PiLp.sub_apply, h0, hD1, sub_zero] at hp
      have hq := hH.1
      simp only [Hb.Q] at hq
      rw [hp] at hq
      rcases hσ with rfl | rfl <;> nlinarith
    have hr' : dist E K / dist K Th = dist E D / dist D Th := by rw [dist_comm E D]; exact hr.symm
    obtain ⟨-, -, -, -, hαK⟩ := Hb.secant_in hTh.1 hE.1 h1 h2 hr' hQD
    have hs' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨-, -, hL2⟩ := Hb.dbl hH.1 (Hb.aq0 hs' hpar) h3 hd
    have hne : K ≠ L := by
      intro h; apply hαK; rw [h, hL2, Hb.Aq_smul, Hb.aq0 hs' hpar, mul_zero]
    have hP := ((parasym hf hF (-σ) D H).1 hpar).2
    rw [← sub_dir] at hP
    obtain ⟨hPa, X, hX, hXl, hXT⟩ := hb O u v D Th E H K L σ hF ((onasym hf hF σ D).2 ⟨hσ, hD, hx⟩)
      ((sec_hyp hf hF Th).1 hTh) ((sec_hyp hf hF E).1 hE) h1 ⟨h2, (ratio39 h1.left_ne h2.ne_left).1 hr⟩
      ((sec_hyp hf hF H).1 hH) hP h3 hd
    have hX' := (sec_hyp hf hF X).2 hX
    exact ⟨(parasym hf hF σ K L).2 ⟨hne, hPa⟩, X, hX', ln_iff.1 hXl,
      Hb.touch_of_polar hX' ((tanH hf hF hX').1 hXT) hQD⟩

lemma isSec_iff (C : Set Pt) : Blind.IsSec C ↔ ∃ (f : Pt ≃ᵃ[ℝ] Pt) (k : Hb.Kind), k ≠ .hyn ∧ C = Hb.Sec f k := by
  constructor
  · rintro ⟨k', O, u, v, hk', hF, rfl⟩
    obtain ⟨k, a, b, hk, rfl, rfl, rfl, hab⟩ := K_pick k' hk' u v
    obtain ⟨f, hf⟩ := co_of_fr (hab hF) O
    exact ⟨f, k, hk, Set.ext fun X => (K_sec hk hf (hab hF) X).symm⟩
  · rintro ⟨f, k, hk, rfl⟩
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    exact ⟨BK k, O, U1 k u v, U2 k u v, BK_ne hk, K_fr k hF, Set.ext fun X => K_sec hk hf hF X⟩

theorem c50_equiv : OldestOpen.Listed.r3u21.c50 ↔ Blind.c50 := by
  constructor
  · intro hm C₁ C₂ h₁ h₂ hne
    obtain ⟨f₁, k₁, hk₁, rfl⟩ := (isSec_iff C₁).1 h₁
    obtain ⟨f₂, k₂, hk₂, rfl⟩ := (isSec_iff C₂).1 h₂
    exact hm f₁ f₂ k₁ k₂ hk₁ hk₂ hne
  · intro hb f₁ f₂ k₁ k₂ hk₁ hk₂ hne
    exact hb _ _ ((isSec_iff _).2 ⟨f₁, k₁, hk₁, rfl⟩) ((isSec_iff _).2 ⟨f₂, k₂, hk₂, rfl⟩) hne

/-! ### Book III: the hyperbola in asymptote coordinates

The main side writes a hyperbola as `x y = 1` in a frame `u, v` along the asymptotes; the blind side as
`s² - t² = 1` in the frame `u + v, u - v` (`x = s + t`, `y = s - t`). -/

namespace H3

open Ha

variable {O u v : Pt}

lemma fr_hv (hF : Frame u v) : Blind.Fr (u + v) (u - v) := by
  rw [Blind.Fr, LinearIndependent.pair_iff]
  intro s t h
  have := (LinearIndependent.pair_iff.1 hF) (s + t) (s - t) (by rw [← h]; module)
  constructor <;> linarith [this.1, this.2]

lemma pick_hv {u' v' : Pt} (hF : Blind.Fr u' v') : ∃ u v : Pt, u' = u + v ∧ v' = u - v ∧ Frame u v := by
  refine ⟨(1 / 2 : ℝ) • (u' + v'), (1 / 2 : ℝ) • (u' - v'), by module, by module, ?_⟩
  rw [Frame, LinearIndependent.pair_iff]
  intro s t h
  have := (LinearIndependent.pair_iff.1 hF) ((s + t) / 2) ((s - t) / 2) (by rw [← h]; module)
  constructor <;> linarith [this.1, this.2]

lemma pt_hv (O u v : Pt) (x y : ℝ) :
    O + x • u + y • v = Blind.At O (u + v) (u - v) ((x + y) / 2) ((x - y) / 2) := by
  simp only [Blind.At]; module

lemma at_hv (O u v : Pt) (s t : ℝ) : Blind.At O (u + v) (u - v) s t = O + (s + t) • u + (s - t) • v := by
  simp only [Blind.At]; module

lemma hyp_eq (O u v : Pt) : hyp O u v = Blind.cv .hyp O (u + v) (u - v) := by
  ext X; constructor
  · rintro ⟨x, y, hx, hxy, rfl⟩
    have hy : 0 < y := by nlinarith
    exact ⟨(x + y) / 2, (x - y) / 2, ⟨by linear_combination hxy, by linarith⟩, pt_hv O u v x y⟩
  · rintro ⟨s, t, ⟨h1, h2⟩, rfl⟩
    refine ⟨s + t, s - t, ?_, by linear_combination h1, at_hv O u v s t⟩
    by_contra h; push_neg at h; nlinarith

lemma hypOpp_eq (O u v : Pt) : hypOpp O u v = Blind.brN O (u + v) (u - v) := by
  ext X; constructor
  · rintro ⟨x, y, hx, hxy, rfl⟩
    have hy : y < 0 := by nlinarith
    exact ⟨(x + y) / 2, (x - y) / 2, by linear_combination hxy, by linarith, pt_hv O u v x y⟩
  · rintro ⟨s, t, h1, h2, rfl⟩
    refine ⟨s + t, s - t, ?_, by linear_combination h1, at_hv O u v s t⟩
    by_contra h; push_neg at h; nlinarith

lemma opp_eq (O u v : Pt) : opp O u v = Blind.cv .opp O (u + v) (u - v) := by
  ext X; constructor
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨(x + y) / 2, (x - y) / 2, by simp only [Blind.Q]; linear_combination hxy, pt_hv O u v x y⟩
  · rintro ⟨s, t, h1, rfl⟩
    simp only [Blind.Q] at h1
    exact ⟨s + t, s - t, by linear_combination h1, at_hv O u v s t⟩

lemma br {X : Pt} (hX : X ∈ opp O u v) : X ∈ hyp O u v ∨ X ∈ hypOpp O u v := by
  obtain ⟨x, y, hxy, rfl⟩ := hX
  rcases lt_trichotomy x 0 with h | h | h
  · exact Or.inr ⟨x, y, h, hxy, rfl⟩
  · rw [h, zero_mul] at hxy; norm_num at hxy
  · exact Or.inl ⟨x, y, h, hxy, rfl⟩

lemma s_pos {X : Pt} (hF : Frame u v) (hX : X ∈ hyp O u v) {s t : ℝ} (h : X = Blind.At O (u + v) (u - v) s t) :
    0 < s := by
  obtain ⟨x, y, hx, hxy, rfl⟩ := hX
  rw [at_hv] at h
  obtain ⟨h1, h2⟩ := fr_eq hF h
  have hy : 0 < y := by nlinarith
  linarith

lemma s_neg {X : Pt} (hF : Frame u v) (hX : X ∈ hypOpp O u v) {s t : ℝ}
    (h : X = Blind.At O (u + v) (u - v) s t) : s < 0 := by
  obtain ⟨x, y, hx, hxy, rfl⟩ := hX
  rw [at_hv] at h
  obtain ⟨h1, h2⟩ := fr_eq hF h
  have hy : y < 0 := by nlinarith
  linarith

lemma sb (hF : Frame u v) {X Y : Pt} (hX : X ∈ opp O u v) (hY : Y ∈ opp O u v) :
    Blind.SameBr O (u + v) (u - v) X Y ↔
      (X ∈ hyp O u v ∧ Y ∈ hyp O u v) ∨ (X ∈ hypOpp O u v ∧ Y ∈ hypOpp O u v) := by
  constructor
  · rintro ⟨s, t, s', t', hX', hY', h⟩
    rcases br hX with h1 | h1 <;> rcases br hY with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · nlinarith [s_pos hF h1 hX', s_neg hF h2 hY']
    · nlinarith [s_neg hF h1 hX', s_pos hF h2 hY']
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨x, y, -, -, e1⟩ := id h1
      obtain ⟨x', y', -, -, e2⟩ := id h2
      have q1 := e1.trans (pt_hv O u v x y)
      have q2 := e2.trans (pt_hv O u v x' y')
      exact ⟨_, _, _, _, q1, q2, mul_pos (s_pos hF h1 q1) (s_pos hF h2 q2)⟩
    · obtain ⟨x, y, -, -, e1⟩ := id h1
      obtain ⟨x', y', -, -, e2⟩ := id h2
      have q1 := e1.trans (pt_hv O u v x y)
      have q2 := e2.trans (pt_hv O u v x' y')
      exact ⟨_, _, _, _, q1, q2, mul_pos_of_neg_of_neg (s_neg hF h1 q1) (s_neg hF h2 q2)⟩

lemma tan_hv (hF : Frame u v) (k : Blind.Kind) (hk : k = .hyp ∨ k = .opp) {P Δ : Pt} {x y : ℝ}
    (hP : P = O + x • u + y • v) (hq : Blind.Q k ((x + y) / 2) ((x - y) / 2)) :
    Blind.Tan k O (u + v) (u - v) P Δ ↔ ∃ r : ℝ, Δ = P + r • (x • u - y • v) := by
  constructor
  · rintro ⟨s, t, r, -, hP', rfl⟩
    rw [at_hv] at hP'
    obtain ⟨rfl, rfl⟩ := fr_eq hF (hP.symm.trans hP')
    refine ⟨r, ?_⟩
    congr 2
    rcases hk with rfl | rfl <;> simp only [Blind.tv] <;> module
  · rintro ⟨r, rfl⟩
    refine ⟨(x + y) / 2, (x - y) / 2, r, hq, hP.trans (pt_hv O u v x y), ?_⟩
    congr 2
    rcases hk with rfl | rfl <;> simp only [Blind.tv] <;> module

lemma touch_hv (hF : Frame u v) {K Kin : Set Pt}
    (hK : (K = hyp O u v ∧ Kin = hypIn O u v) ∨ (K = opp O u v ∧ Kin = oppIn O u v)) {P Δ : Pt} {x y : ℝ}
    (hP : P = O + x • u + y • v) (hxy : x * y = 1) (hPK : P ∈ K) :
    Touches K Kin P Δ ↔ P ≠ Δ ∧ ∃ r : ℝ, Δ = P + r • (x • u - y • v) := by
  constructor
  · intro hT
    refine ⟨hT.2.1, ?_⟩
    obtain ⟨a, b, hΔ⟩ := fr_span hF O Δ
    have hG : Gp kH x y a b = 0 := by
      rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (kd_hyp hF).2.2.1 _ _ hT x y a b hP hΔ
      · exact (kd_opp hF).2.2.1 _ _ hT x y a b hP hΔ
    simp only [Gp, kH] at hG
    have hG' : x * b + a * y = 2 := by linear_combination 2 * hG
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (a - x) * y := ⟨_, rfl⟩
    have e1 : x + r * x = a := by rw [hr]; linear_combination (a - x) * hxy
    have e2 : y - r * y = b := by rw [hr]; linear_combination -(y * hG') + (b + y) * hxy
    refine ⟨r, ?_⟩
    rw [hΔ, hP, ← e1, ← e2]; module
  · rintro ⟨hne, r, rfl⟩
    refine ⟨hPK, hne, fun s hs => ?_⟩
    have key : ∃ x' y' : ℝ, 1 < x' * y' ∧ P + s • (P + r • (x • u - y • v) - P) = O + x' • u + y' • v := by
      rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨x', y', -, h1, he⟩ := hs; exact ⟨x', y', h1, he⟩
      · exact hs
    obtain ⟨x', y', h1, he⟩ := key
    have e : P + s • (P + r • (x • u - y • v) - P) = O + (x + s * r * x) • u + (y - s * r * y) • v := by
      rw [hP]; module
    obtain ⟨rfl, rfl⟩ := fr_eq hF (e.symm.trans he)
    nlinarith [sq_nonneg (s * r)]

lemma T_opp (hF : Frame u v) {P Δ : Pt} (hP : P ∈ opp O u v) :
    Touches (opp O u v) (oppIn O u v) P Δ ↔ P ≠ Δ ∧ Blind.Tan .opp O (u + v) (u - v) P Δ := by
  obtain ⟨x, y, hxy, rfl⟩ := id hP
  rw [touch_hv hF (Or.inr ⟨rfl, rfl⟩) rfl hxy hP,
    tan_hv hF .opp (Or.inr rfl) rfl (by simp only [Blind.Q]; linear_combination hxy)]

lemma T_hyp (hF : Frame u v) {P Δ : Pt} (hP : P ∈ hyp O u v) (k : Blind.Kind) (hk : k = .hyp ∨ k = .opp) :
    Touches (hyp O u v) (hypIn O u v) P Δ ↔ P ≠ Δ ∧ Blind.Tan k O (u + v) (u - v) P Δ := by
  obtain ⟨x, y, hx, hxy, rfl⟩ := id hP
  have hy : 0 < y := by nlinarith
  rw [touch_hv hF (Or.inl ⟨rfl, rfl⟩) rfl hxy hP,
    tan_hv hF k hk rfl (by rcases hk with rfl | rfl <;> simp only [Blind.Q] <;>
      first | exact ⟨by linear_combination hxy, by linarith⟩ | linear_combination hxy)]

lemma T_opp_hyp (hF : Frame u v) {P Δ : Pt} (hP : P ∈ hyp O u v) :
    Touches (opp O u v) (oppIn O u v) P Δ ↔ Touches (hyp O u v) (hypIn O u v) P Δ := by
  rw [T_opp hF (hyp_sub hP), T_hyp hF hP .opp (Or.inr rfl)]

lemma tan_self (hF : Frame u v) {A B : Pt} (hB : B ∈ opp O u v) (hA : A ∈ opp O u v)
    (hT : Blind.Tan .opp O (u + v) (u - v) B A) : A = B := by
  obtain ⟨x, y, hxy, rfl⟩ := id hB
  obtain ⟨r, rfl⟩ := (tan_hv hF .opp (Or.inr rfl) rfl (by simp only [Blind.Q]; linear_combination hxy)).1 hT
  obtain ⟨x', y', hxy', he⟩ := hA
  have e : O + x • u + y • v + r • (x • u - y • v) = O + (x + r * x) • u + (y - r * y) • v := by module
  obtain ⟨rfl, rfl⟩ := fr_eq hF (e.symm.trans he)
  have : r = 0 := by nlinarith [sq_nonneg r]
  rw [this, zero_smul, add_zero]

lemma nsb (hF : Frame u v) {X Y : Pt} (hX : X ∈ hyp O u v) (hY : Y ∈ hypOpp O u v) :
    ¬ Blind.SameBr O (u + v) (u - v) X Y ∧ ¬ Blind.SameBr O (u + v) (u - v) Y X := by
  constructor
  · intro h
    rcases (sb hF (hyp_sub hX) (hypOpp_sub hY)).1 h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hyp_hypOpp hF h hY
    · exact hyp_hypOpp hF hX h
  · intro h
    rcases (sb hF (hypOpp_sub hY) (hyp_sub hX)).1 h with ⟨h, -⟩ | ⟨-, h⟩
    · exact hyp_hypOpp hF h hY
    · exact hyp_hypOpp hF hX h

lemma sb_self (hF : Frame u v) {X : Pt} (hX : X ∈ opp O u v) : Blind.SameBr O (u + v) (u - v) X X := by
  rcases br hX with h | h
  · exact (sb hF hX hX).2 (Or.inl ⟨h, h⟩)
  · exact (sb hF hX hX).2 (Or.inr ⟨h, h⟩)

/-- Two points of the opposite sections not on the same section: one on each. -/
lemma split (hF : Frame u v) {X Y : Pt} (hX : X ∈ opp O u v) (hY : Y ∈ opp O u v)
    (h : ¬ Blind.SameBr O (u + v) (u - v) X Y) :
    (X ∈ hyp O u v ∧ Y ∈ hypOpp O u v) ∨ (X ∈ hypOpp O u v ∧ Y ∈ hyp O u v) := by
  rcases br hX with h1 | h1 <;> rcases br hY with h2 | h2
  · exact absurd ((sb hF hX hY).2 (Or.inl ⟨h1, h2⟩)) h
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd ((sb hF hX hY).2 (Or.inr ⟨h1, h2⟩)) h

lemma nsb' (hF : Frame u v) {X Y : Pt}
    (h : (X ∈ hyp O u v ∧ Y ∈ hypOpp O u v) ∨ (X ∈ hypOpp O u v ∧ Y ∈ hyp O u v)) :
    ¬ Blind.SameBr O (u + v) (u - v) X Y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (nsb hF h1 h2).1
  · exact (nsb hF h2 h1).2

lemma ne_contact (hF : Frame u v) {A B Δ : Pt} (hA : A ∈ opp O u v) (hB : B ∈ opp O u v)
    (hAB : ¬ Blind.SameBr O (u + v) (u - v) A B) (hTB : Blind.Tan .opp O (u + v) (u - v) B Δ) : A ≠ Δ := by
  rintro rfl
  have := tan_self hF hB hA hTB
  subst this
  exact hAB (sb_self hF hA)

lemma mem_opp (X : Pt) : X ∈ opp O u v ↔ X ∈ Blind.cv .opp O (u + v) (u - v) := by rw [opp_eq]

lemma ne_contact2 (hF : Frame u v) {A B Δ : Pt} (hA : A ∈ opp O u v) (hB : B ∈ opp O u v) (hAB : A ≠ B)
    (hTB : Blind.Tan .opp O (u + v) (u - v) B Δ) : A ≠ Δ := by
  rintro rfl
  exact hAB (tan_self hF hB hA hTB)

lemma neg_frame (hF : Frame u v) : Frame (-u) (-v) := by
  rw [Frame, LinearIndependent.pair_iff] at *
  intro s t h
  have := hF (-s) (-t) (by rw [← h]; module)
  constructor <;> linarith [this.1, this.2]

lemma neg_hyp (O u v : Pt) : hyp O (-u) (-v) = hypOpp O u v := by
  ext X; constructor
  · rintro ⟨x, y, h1, h2, rfl⟩; exact ⟨-x, -y, by linarith, by linear_combination h2, by module⟩
  · rintro ⟨x, y, h1, h2, rfl⟩; exact ⟨-x, -y, by linarith, by linear_combination h2, by module⟩

lemma neg_hypOpp (O u v : Pt) : hypOpp O (-u) (-v) = hyp O u v := by
  ext X; constructor
  · rintro ⟨x, y, h1, h2, rfl⟩; exact ⟨-x, -y, by linarith, by linear_combination h2, by module⟩
  · rintro ⟨x, y, h1, h2, rfl⟩; exact ⟨-x, -y, by linarith, by linear_combination h2, by module⟩

lemma neg_opp (O u v : Pt) : opp O (-u) (-v) = opp O u v := by
  ext X; constructor
  · rintro ⟨x, y, h2, rfl⟩; exact ⟨-x, -y, by linear_combination h2, by module⟩
  · rintro ⟨x, y, h2, rfl⟩; exact ⟨-x, -y, by linear_combination h2, by module⟩

lemma neg_oppIn (O u v : Pt) : oppIn O (-u) (-v) = oppIn O u v := by
  ext X; constructor
  · rintro ⟨x, y, h2, rfl⟩; exact ⟨-x, -y, by linarith, by module⟩
  · rintro ⟨x, y, h2, rfl⟩; exact ⟨-x, -y, by linarith, by module⟩

lemma tan_line (hF : Frame u v) {P X Y : Pt} (hP : P ∈ opp O u v)
    (hX : Blind.Tan .opp O (u + v) (u - v) P X) (hne : P ≠ X) :
    Blind.Tan .opp O (u + v) (u - v) P Y ↔ ∃ s : ℝ, Y = P + s • (X - P) := by
  obtain ⟨x, y, hxy, rfl⟩ := id hP
  have hq : Blind.Q .opp ((x + y) / 2) ((x - y) / 2) := by simp only [Blind.Q]; linear_combination hxy
  rw [tan_hv hF .opp (Or.inr rfl) rfl hq] at hX ⊢
  obtain ⟨r, rfl⟩ := hX
  have hr : r ≠ 0 := by rintro rfl; apply hne; simp
  constructor
  · rintro ⟨r', rfl⟩; exact ⟨r' / r, by rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hr]⟩
  · rintro ⟨s, rfl⟩; exact ⟨s * r, by rw [add_sub_cancel_left, smul_smul]⟩

lemma asym_u_not (hF : Frame u v) {c : ℝ} (h : O + c • u ∈ opp O u v) : False := by
  obtain ⟨x, y, hxy, he⟩ := h
  have := fr_eq hF (show O + c • u + (0 : ℝ) • v = O + x • u + y • v by rw [zero_smul, add_zero]; exact he)
  rw [← this.2, mul_zero] at hxy; norm_num at hxy

lemma asym_v_not (hF : Frame u v) {d : ℝ} (h : O + d • v ∈ opp O u v) : False := by
  obtain ⟨x, y, hxy, he⟩ := h
  have := fr_eq hF (show O + (0 : ℝ) • u + d • v = O + x • u + y • v by rw [zero_smul, add_zero]; exact he)
  rw [← this.1, zero_mul] at hxy; norm_num at hxy

lemma tan_ho (hF : Frame u v) {P X : Pt} (hP : P ∈ hyp O u v) :
    Blind.Tan .hyp O (u + v) (u - v) P X ↔ Blind.Tan .opp O (u + v) (u - v) P X := by
  have h1 := T_hyp hF hP (Δ := X) .hyp (Or.inl rfl)
  have h2 := T_hyp hF hP (Δ := X) .opp (Or.inr rfl)
  by_cases hne : P = X
  · subst hne
    obtain ⟨x, y, hx, hxy, rfl⟩ := id hP
    have hy : 0 < y := by nlinarith
    rw [tan_hv hF .hyp (Or.inl rfl) rfl ⟨by linear_combination hxy, by linarith⟩,
      tan_hv hF .opp (Or.inr rfl) rfl (by simp only [Blind.Q]; linear_combination hxy)]
  · constructor
    · intro h; exact (h2.1 (h1.2 ⟨hne, h⟩)).2
    · intro h; exact (h1.1 (h2.2 ⟨hne, h⟩)).2

lemma uniq_u (hF : Frame u v) {X Y : Pt} (hX : X ∈ opp O u v) (hY : Y ∈ opp O u v) (h : ∃ s : ℝ, Y = X + s • v) :
    X = Y := by
  obtain ⟨x, y, hxy, rfl⟩ := hX
  obtain ⟨s, rfl⟩ := h
  obtain ⟨x', y', hxy', he⟩ := hY
  obtain ⟨rfl, rfl⟩ := fr_eq hF ((show O + x • u + (y + s) • v = O + x • u + y • v + s • v by module).trans he)
  have hx : x ≠ 0 := by rintro rfl; simp at hxy
  have : s = 0 := by
    have : x * s = 0 := by linear_combination hxy' - hxy
    exact (mul_eq_zero.1 this).resolve_left hx
  rw [this, zero_smul, add_zero]

lemma uniq_v (hF : Frame u v) {X Y : Pt} (hX : X ∈ opp O u v) (hY : Y ∈ opp O u v) (h : ∃ s : ℝ, Y = X + s • u) :
    X = Y := by
  obtain ⟨x, y, hxy, rfl⟩ := hX
  obtain ⟨s, rfl⟩ := h
  obtain ⟨x', y', hxy', he⟩ := hY
  obtain ⟨rfl, rfl⟩ := fr_eq hF ((show O + (x + s) • u + y • v = O + x • u + y • v + s • u by module).trans he)
  have hy : y ≠ 0 := by rintro rfl; simp at hxy
  have : s = 0 := by
    have : y * s = 0 := by linear_combination hxy' - hxy
    exact (mul_eq_zero.1 this).resolve_left hy
  rw [this, zero_smul, add_zero]

/-- A tangent to the section `hyp` meets the asymptote `u` at `O + c u` with `c > 0`. -/
lemma asym_pos_u (hF : Frame u v) {P : Pt} {c : ℝ} (hP : P ∈ hyp O u v)
    (hT : Touches (hyp O u v) (hypIn O u v) P (O + c • u)) : 0 < c := by
  obtain ⟨x, y, hx, hxy, rfl⟩ := id hP
  obtain ⟨-, r, hr⟩ := (touch_hv hF (Or.inl ⟨rfl, rfl⟩) rfl hxy hP).1 hT
  have := fr_eq hF ((show O + c • u + (0 : ℝ) • v = O + c • u by simp).trans
    (hr.trans (show O + x • u + y • v + r • (x • u - y • v) = O + (x + r * x) • u + (y - r * y) • v by module)))
  have hy : 0 < y := by nlinarith
  have r1 : 1 - r = 0 := (mul_eq_zero.1 (show y * (1 - r) = 0 by linear_combination -this.2)).resolve_left hy.ne'
  nlinarith [this.1]

lemma asym_pos_v (hF : Frame u v) {P : Pt} {c : ℝ} (hP : P ∈ hyp O u v)
    (hT : Touches (hyp O u v) (hypIn O u v) P (O + c • v)) : 0 < c := by
  obtain ⟨x, y, hx, hxy, rfl⟩ := id hP
  obtain ⟨-, r, hr⟩ := (touch_hv hF (Or.inl ⟨rfl, rfl⟩) rfl hxy hP).1 hT
  have := fr_eq hF ((show O + (0 : ℝ) • u + c • v = O + c • v by simp).trans
    (hr.trans (show O + x • u + y • v + r • (x • u - y • v) = O + (x + r * x) • u + (y - r * y) • v by module)))
  have hy : 0 < y := by nlinarith
  have r1 : 1 + r = 0 := (mul_eq_zero.1 (show x * (1 + r) = 0 by linear_combination -this.1)).resolve_left hx.ne'
  nlinarith [this.2]

end H3

lemma par_ln {R Δ A B : Pt} : Blind.Par R Δ (B - A) ↔ ∃ r : ℝ, R = Δ + r • (B - A) := by
  constructor
  · rintro ⟨r, h⟩; exact ⟨r, by rw [← h]; abel⟩
  · rintro ⟨r, h⟩; exact ⟨r, by rw [h]; abel⟩

theorem c08_equiv : OldestOpen.Listed.r3u21.c08 ↔ Blind.c08 := by
  constructor
  · intro hm O u' v' A B Δ P₁ P₂ Q₀ hF hA hB hAB hTA hTB h1 h2 h12 hl1 hl2 hl3
    obtain ⟨u, v, rfl, rfl, hFr⟩ := H3.pick_hv hF
    rw [← H3.mem_opp] at hA hB h1 h2
    have tA := (H3.T_opp hFr hA).2 ⟨H3.ne_contact hFr hA hB hAB hTB, hTA⟩
    have tB := (H3.T_opp hFr hB).2 ⟨H3.ne_contact hFr hB hA (fun h => hAB ((H3.sb hFr hA hB).2
      (by rcases (H3.sb hFr hB hA).1 h with h | h; exacts [Or.inl h.symm, Or.inr h.symm]))) hTA, hTB⟩
    have hEZ := H3.split hFr h1 h2 h12
    rcases H3.split hFr hA hB hAB with ⟨hA', hB'⟩ | ⟨hA', hB'⟩
    · exact hm O u v hFr A B Δ P₁ P₂ Q₀ hA' hB' tA tB hEZ (ln_iff.1 hl1) (ln_iff.1 hl2) (ln_iff.1 hl3)
    · exact hm O u v hFr B A Δ P₁ P₂ Q₀ hB' hA' tB tA hEZ (ln_iff.1 hl1) (ln_iff.1 hl2)
        (ln_iff.1 (ln_comm.1 hl3))
  · intro hb O u v hF P Q Δ E Z H hP hQ hTP hTQ hEZ hl1 hl2 hl3
    have hP' := Ha.hyp_sub hP
    have hQ' := Ha.hypOpp_sub hQ
    have hE' : E ∈ Ha.opp O u v := by rcases hEZ with ⟨h, -⟩ | ⟨h, -⟩; exacts [Ha.hyp_sub h, Ha.hypOpp_sub h]
    have hZ' : Z ∈ Ha.opp O u v := by rcases hEZ with ⟨-, h⟩ | ⟨-, h⟩; exacts [Ha.hypOpp_sub h, Ha.hyp_sub h]
    exact hb O (u + v) (u - v) P Q Δ E Z H (H3.fr_hv hF) ((H3.mem_opp P).1 hP') ((H3.mem_opp Q).1 hQ')
      (H3.nsb hF hP hQ).1 ((H3.T_opp hF hP').1 hTP).2 ((H3.T_opp hF hQ').1 hTQ).2 ((H3.mem_opp E).1 hE')
      ((H3.mem_opp Z).1 hZ') (H3.nsb' hF hEZ) (ln_iff.2 hl1) (ln_iff.2 hl2) (ln_iff.2 hl3)

theorem c09_equiv : OldestOpen.Listed.r3u21.c09 ↔ Blind.c09 := by
  constructor
  · intro hm O u' v' A B Δ P₁ P₂ R hF hA hB hAB hTA hTB h1 h2 h12 hl1 hl2 hR
    obtain ⟨u, v, rfl, rfl, hFr⟩ := H3.pick_hv hF
    rw [← H3.mem_opp] at hA hB h1 h2
    have tA := (H3.T_opp hFr hA).2 ⟨H3.ne_contact hFr hA hB hAB hTB, hTA⟩
    have tB := (H3.T_opp hFr hB).2 ⟨H3.ne_contact hFr hB hA (fun h => hAB ((H3.sb hFr hA hB).2
      (by rcases (H3.sb hFr hB hA).1 h with h | h; exacts [Or.inl h.symm, Or.inr h.symm]))) hTA, hTB⟩
    have hEZ := H3.split hFr h1 h2 h12
    obtain ⟨r, hr⟩ := par_ln.1 hR
    rcases H3.split hFr hA hB hAB with ⟨hA', hB'⟩ | ⟨hA', hB'⟩
    · exact (hm O u v hFr A B Δ P₁ P₂ R hA' hB' tA tB hEZ (ln_iff.1 hl1) (ln_iff.1 hl2) ⟨r, hr⟩).symm
    · rw [midpoint_comm] at hl1 hl2 ⊢
      exact (hm O u v hFr B A Δ P₁ P₂ R hB' hA' tB tA hEZ (ln_iff.1 hl1) (ln_iff.1 hl2)
        ⟨-r, by rw [hr]; module⟩).symm
  · intro hb O u v hF P Q Δ X₁ X₂ Z hP hQ hTP hTQ hEZ hl1 hl2 hl3
    have hP' := Ha.hyp_sub hP
    have hQ' := Ha.hypOpp_sub hQ
    have hE' : X₁ ∈ Ha.opp O u v := by rcases hEZ with ⟨h, -⟩ | ⟨h, -⟩; exacts [Ha.hyp_sub h, Ha.hypOpp_sub h]
    have hZ' : X₂ ∈ Ha.opp O u v := by rcases hEZ with ⟨-, h⟩ | ⟨-, h⟩; exacts [Ha.hypOpp_sub h, Ha.hyp_sub h]
    exact (hb O (u + v) (u - v) P Q Δ X₁ X₂ Z (H3.fr_hv hF) ((H3.mem_opp P).1 hP') ((H3.mem_opp Q).1 hQ')
      (H3.nsb hF hP hQ).1 ((H3.T_opp hF hP').1 hTP).2 ((H3.T_opp hF hQ').1 hTQ).2 ((H3.mem_opp _).1 hE')
      ((H3.mem_opp _).1 hZ') (H3.nsb' hF hEZ) (ln_iff.2 hl1) (ln_iff.2 hl2) (par_ln.2 hl3)).symm

theorem c24_equiv : OldestOpen.Listed.r3u21.c24 ↔ Blind.c24 := by
  constructor
  · intro hm O u' v' A B E Γ N M Θ hF hA hB hAB hTA hTB hΓ hΓA hΓB hNl hNp hMl hMp hΘ hΘp
    obtain ⟨u, v, rfl, rfl, hFr⟩ := H3.pick_hv hF
    rw [← H3.mem_opp] at hA hB hΓ hΘ
    have tA := (H3.T_opp hFr hA).2 ⟨H3.ne_contact hFr hA hB hAB hTB, hTA⟩
    have tB := (H3.T_opp hFr hB).2 ⟨H3.ne_contact2 hFr hB hA (fun h => hAB (by rw [h]; exact H3.sb_self hFr hA)) hTA, hTB⟩
    obtain ⟨r, hr⟩ := par_ln.1 hΘp
    rcases H3.split hFr hA hB hAB with ⟨hA', hB'⟩ | ⟨hA', hB'⟩
    · have h := hm O u v hFr A B E Θ Γ N M hA' hB' tA tB hΘ ⟨r, hr⟩ hΓ hΓA hΓB (par_ln.1 hNp) (ln_iff.1 hNl)
        (par_ln.1 hMp) (ln_iff.1 hMl)
      rw [dist_comm A E, dist_comm Θ E] at h; exact h
    · have h := hm O u v hFr B A E Θ Γ M N hB' hA' tB tA hΘ ⟨-r, by rw [hr]; module⟩ hΓ hΓB hΓA
        (par_ln.1 hMp) (ln_iff.1 hMl) (par_ln.1 hNp) (ln_iff.1 hNl)
      rw [dist_comm B A, dist_comm B E, dist_comm Θ E, mul_comm (dist B M), mul_comm (dist E B)] at h; exact h
  · intro hb O u v hF A Δ H Γ Z N Ξ hA hΔ hTA hTΔ hΓ hΓl hZ hZA hZΔ hN1 hN2 hΞ1 hΞ2
    have hA' := Ha.hyp_sub hA
    have hΔ' := Ha.hypOpp_sub hΔ
    have h := hb O (u + v) (u - v) A Δ H Z N Ξ Γ (H3.fr_hv hF) ((H3.mem_opp A).1 hA') ((H3.mem_opp Δ).1 hΔ')
      (H3.nsb hF hA hΔ).1 ((H3.T_opp hF hA').1 hTA).2 ((H3.T_opp hF hΔ').1 hTΔ).2 ((H3.mem_opp Z).1 hZ) hZA hZΔ
      (ln_iff.2 hN2) (par_ln.2 hN1) (ln_iff.2 hΞ2) (par_ln.2 hΞ1) ((H3.mem_opp Γ).1 hΓ) (par_ln.2 hΓl)
    rw [dist_comm H A, dist_comm H Γ] at h; exact h

theorem c25_equiv : OldestOpen.Listed.r3u21.c25 ↔ Blind.c25 := by
  constructor
  · intro hm O u' v' A B E Γ N M Λ hF hA hB hAB hsb hTA hTB hΓ hΓA hNl hNp hMl hMp hΛ hΛA hΛl
    obtain ⟨u, v, rfl, rfl, hFr⟩ := H3.pick_hv hF
    rw [← H3.mem_opp] at hA hB hΓ hΛ
    have tA := (H3.T_opp hFr hA).2 ⟨H3.ne_contact2 hFr hA hB hAB hTB, hTA⟩
    have tB := (H3.T_opp hFr hB).2 ⟨H3.ne_contact2 hFr hB hA hAB.symm hTA, hTB⟩
    rcases (H3.sb hFr hA hB).1 hsb with ⟨hA', hB'⟩ | ⟨hA', hB'⟩
    · have hΓ' : Γ ∈ Ha.hypOpp O u v := by
        rcases H3.split hFr hΓ hA hΓA with ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd h (fun h => Ha.hyp_hypOpp hFr hA' h)
        · exact h
      have hΛ' : Λ ∈ Ha.hypOpp O u v := by
        rcases H3.split hFr hΛ hA hΛA with ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd h (fun h => Ha.hyp_hypOpp hFr hA' h)
        · exact h
      have h := hm O u v hFr A B E Λ Γ N M hA' hB' hAB tA tB hΛ' (ln_iff.1 hΛl) hΓ' (par_ln.1 hNp)
        (ln_iff.1 hNl) (par_ln.1 hMp) (ln_iff.1 hMl)
      rw [dist_comm A E] at h; exact h
    · have hΓ' : Γ ∈ Ha.hyp O u v := by
        rcases H3.split hFr hΓ hA hΓA with ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · exact absurd hA' (fun h' => Ha.hyp_hypOpp hFr h h')
      have hΛ' : Λ ∈ Ha.hyp O u v := by
        rcases H3.split hFr hΛ hA hΛA with ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · exact absurd hA' (fun h' => Ha.hyp_hypOpp hFr h h')
      have hFn := H3.neg_frame hFr
      rw [← H3.neg_hyp] at hA' hB'
      rw [← H3.neg_hypOpp] at hΓ' hΛ'
      rw [← H3.neg_opp O u v, ← H3.neg_oppIn O u v] at tA tB
      have h := hm O (-u) (-v) hFn A B E Λ Γ N M hA' hB' hAB tA tB hΛ' (ln_iff.1 hΛl) hΓ' (par_ln.1 hNp)
        (ln_iff.1 hNl) (par_ln.1 hMp) (ln_iff.1 hMl)
      rw [dist_comm A E] at h; exact h
  · intro hb O u v hF A B Δ W Γ N M hA hB hAB hTA hTB hW hWl hΓ hN1 hN2 hM1 hM2
    have hA' := Ha.hyp_sub hA
    have hB' := Ha.hyp_sub hB
    have h := hb O (u + v) (u - v) A B Δ Γ N M W (H3.fr_hv hF) ((H3.mem_opp A).1 hA') ((H3.mem_opp B).1 hB') hAB
      ((H3.sb hF hA' hB').2 (Or.inl ⟨hA, hB⟩)) ((H3.T_opp hF hA').1 hTA).2 ((H3.T_opp hF hB').1 hTB).2
      ((H3.mem_opp Γ).1 (Ha.hypOpp_sub hΓ)) (H3.nsb hF hA hΓ).2 (ln_iff.2 hN2) (par_ln.2 hN1) (ln_iff.2 hM2)
      (par_ln.2 hM1) ((H3.mem_opp W).1 (Ha.hypOpp_sub hW)) (H3.nsb hF hA hW).2 (ln_iff.2 hWl)
    rw [dist_comm Δ A] at h; exact h

lemma asym_u {O u v X : Pt} : Blind.Par X O ((u + v) + (u - v)) ↔ ∃ c : ℝ, X = O + c • u := by
  constructor
  · rintro ⟨r, h⟩; exact ⟨2 * r, by rw [← sub_add_cancel X O, h]; module⟩
  · rintro ⟨c, rfl⟩; exact ⟨c / 2, by module⟩

lemma asym_v {O u v X : Pt} : Blind.Par X O ((u + v) - (u - v)) ↔ ∃ d : ℝ, X = O + d • v := by
  constructor
  · rintro ⟨r, h⟩; exact ⟨2 * r, by rw [← sub_add_cancel X O, h]; module⟩
  · rintro ⟨c, rfl⟩; exact ⟨c / 2, by module⟩

theorem c13_equiv : OldestOpen.Listed.r3u21.c13 ↔ Blind.c13 := by
  constructor
  · intro hm O u' v' A B X₁ Y₁ X₂ Y₂ hF hA hB hAB hTX1 hPX1 hTY1 hPY1 hTX2 hPX2 hTY2 hPY2
    obtain ⟨u, v, rfl, rfl, hFr⟩ := H3.pick_hv hF
    rw [← H3.mem_opp] at hA hB
    obtain ⟨c1, hc1⟩ := asym_u.1 hPX1
    obtain ⟨d1, hd1⟩ := asym_v.1 hPY1
    obtain ⟨c2, hc2⟩ := asym_u.1 hPX2
    obtain ⟨d2, hd2⟩ := asym_v.1 hPY2
    have nA : A ≠ X₁ := fun h => H3.asym_u_not hFr (by rw [← hc1, ← h]; exact hA)
    have nB : B ≠ X₂ := fun h => H3.asym_u_not hFr (by rw [← hc2, ← h]; exact hB)
    obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hm O u v hFr (Ha.opp O u v) (Ha.oppIn O u v) (Or.inr ⟨rfl, rfl⟩)
      A B X₁ Y₁ X₂ Y₂ hAB ((H3.T_opp hFr hA).2 ⟨nA, hTX1⟩) ⟨c1, hc1⟩ ⟨d1, hd1⟩
      ((H3.tan_line hFr hA hTX1 nA).1 hTY1) ((H3.T_opp hFr hB).2 ⟨nB, hTX2⟩) ⟨c2, hc2⟩ ⟨d2, hd2⟩
      ((H3.tan_line hFr hB hTX2 nB).1 hTY2)
    exact ⟨⟨k1, by rw [← neg_sub, hk1, ← smul_neg, neg_sub]⟩, ⟨-k2, by rw [hk2, neg_smul, ← smul_neg, neg_sub]⟩⟩
  · intro hb O u v hF K Kin hK P Q Γ₁ Δ₁ Γ₂ Δ₂ hPQ hT1 hc1 hd1 hs1 hT2 hc2 hd2 hs2
    have hP : P ∈ Ha.opp O u v := by rcases hK with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [Ha.hyp_sub hT1.1, hT1.1]
    have hQ : Q ∈ Ha.opp O u v := by rcases hK with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [Ha.hyp_sub hT2.1, hT2.1]
    have t1 : P ≠ Γ₁ ∧ Blind.Tan .opp O (u + v) (u - v) P Γ₁ := by
      rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(H3.T_hyp hF hT1.1 .opp (Or.inr rfl)).1 hT1, (H3.T_opp hF hT1.1).1 hT1]
    have t2 : Q ≠ Γ₂ ∧ Blind.Tan .opp O (u + v) (u - v) Q Γ₂ := by
      rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(H3.T_hyp hF hT2.1 .opp (Or.inr rfl)).1 hT2, (H3.T_opp hF hT2.1).1 hT2]
    obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hb O (u + v) (u - v) P Q Γ₁ Δ₁ Γ₂ Δ₂ (H3.fr_hv hF) ((H3.mem_opp P).1 hP)
      ((H3.mem_opp Q).1 hQ) hPQ t1.2 (asym_u.2 hc1) ((H3.tan_line hF hP t1.2 t1.1).2 hs1) (asym_v.2 hd1)
      t2.2 (asym_u.2 hc2) ((H3.tan_line hF hQ t2.2 t2.1).2 hs2) (asym_v.2 hd2)
    exact ⟨⟨k1, by rw [← neg_sub, hk1, ← smul_neg, neg_sub]⟩, ⟨-k2, by rw [hk2, neg_smul, ← smul_neg, neg_sub]⟩⟩

lemma par_smul {X Y w W : Pt} {c : ℝ} (hc : c ≠ 0) (hW : W = c • w) :
    Blind.Par X Y W ↔ ∃ r : ℝ, X = Y + r • w := by
  subst hW
  constructor
  · rintro ⟨r, h⟩; exact ⟨r * c, by rw [mul_smul, ← h]; abel⟩
  · rintro ⟨r, rfl⟩; exact ⟨r / c, by rw [smul_smul, div_mul_cancel₀ _ hc]; abel⟩

lemma d1 (u v : Pt) : (u + v) + (1 : ℝ) • (u - v) = (2 : ℝ) • u := by module
lemma d2 (u v : Pt) : (u + v) + (-1 : ℝ) • (u - v) = (2 : ℝ) • v := by module
lemma d3 (u v : Pt) : (u + v) - (1 : ℝ) • (u - v) = (2 : ℝ) • v := by module
lemma d4 (u v : Pt) : (u + v) - (-1 : ℝ) • (u - v) = (2 : ℝ) • u := by module

lemma onasym_hv {O u v X : Pt} {σ : ℝ} :
    Blind.OnAsym O (u + v) (u - v) σ X ↔
      (σ = 1 ∧ ∃ c : ℝ, c ≠ 0 ∧ X = O + c • u) ∨ (σ = -1 ∧ ∃ c : ℝ, c ≠ 0 ∧ X = O + c • v) := by
  constructor
  · rintro ⟨hσ | hσ, κ, hκ, rfl⟩ <;> subst hσ
    · exact Or.inl ⟨rfl, 2 * κ, by positivity, by rw [d1, smul_smul, mul_comm]⟩
    · exact Or.inr ⟨rfl, 2 * κ, by positivity, by rw [d2, smul_smul, mul_comm]⟩
  · rintro (⟨rfl, c, hc, rfl⟩ | ⟨rfl, c, hc, rfl⟩)
    · exact ⟨Or.inl rfl, c / 2, by positivity, by rw [d1, smul_smul]; congr 2; ring⟩
    · exact ⟨Or.inr rfl, c / 2, by positivity, by rw [d2, smul_smul]; congr 2; ring⟩

theorem c04_equiv : OldestOpen.Listed.r3u21.c04 ↔ Blind.c04 := by
  constructor
  · intro hm O u' v' Γ B A Z Δ σ hF hΓ hB hT hA hZ hAZ hZl hΔl hΔp
    obtain ⟨u, v, rfl, rfl, hFr⟩ := H3.pick_hv hF
    rw [← H3.hyp_eq] at hB hA hZ
    rcases onasym_hv.1 hΓ with ⟨rfl, c, -, rfl⟩ | ⟨rfl, c, -, rfl⟩
    · have nB : B ≠ O + c • u := fun h => H3.asym_u_not hFr (h ▸ Ha.hyp_sub hB)
      have h := hm O u v hFr u v (Or.inl ⟨rfl, rfl⟩) (O + c • u) B A Z Δ ⟨c, rfl⟩
        ((H3.T_hyp hFr hB .hyp (Or.inl rfl)).2 ⟨nB, hT⟩) hA hZ hAZ (ln_iff.1 hZl) (ln_iff.1 hΔl)
        ((par_smul two_ne_zero (d1 u v)).1 hΔp)
      rw [dist_comm Z, dist_comm Z Δ]; exact h
    · have nB : B ≠ O + c • v := fun h => H3.asym_v_not hFr (h ▸ Ha.hyp_sub hB)
      have h := hm O u v hFr v u (Or.inr ⟨rfl, rfl⟩) (O + c • v) B A Z Δ ⟨c, rfl⟩
        ((H3.T_hyp hFr hB .hyp (Or.inl rfl)).2 ⟨nB, hT⟩) hA hZ hAZ (ln_iff.1 hZl) (ln_iff.1 hΔl)
        ((par_smul two_ne_zero (d2 u v)).1 hΔp)
      rw [dist_comm Z, dist_comm Z Δ]; exact h
  · intro hb O u v hF w w' hw H P X₁ X₂ Kp ⟨c, hc⟩ hT hX1 hX2 hne hl1 hl2 hr
    have hP := hT.1
    rw [H3.hyp_eq] at hX1 hX2
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · subst hc
      have hc0 := H3.asym_pos_u hF hP hT
      have h := hb O (w + w') (w - w') (O + c • w) P X₁ X₂ Kp 1 (H3.fr_hv hF)
        (onasym_hv.2 (Or.inl ⟨rfl, c, hc0.ne', rfl⟩)) (by rw [← H3.hyp_eq]; exact hP)
        ((H3.T_hyp hF hP .hyp (Or.inl rfl)).1 hT).2 hX1 hX2 hne (ln_iff.2 hl1) (ln_iff.2 hl2)
        ((par_smul two_ne_zero (d1 w w')).2 hr)
      rw [dist_comm X₂, dist_comm X₂ Kp] at h; exact h
    · subst hc
      have hc0 := H3.asym_pos_v hF hP hT
      have h := hb O (w' + w) (w' - w) (O + c • w) P X₁ X₂ Kp (-1) (H3.fr_hv hF)
        (onasym_hv.2 (Or.inr ⟨rfl, c, hc0.ne', rfl⟩)) (by rw [← H3.hyp_eq]; exact hP)
        ((H3.T_hyp hF hP .hyp (Or.inl rfl)).1 hT).2 hX1 hX2 hne (ln_iff.2 hl1) (ln_iff.2 hl2)
        ((par_smul two_ne_zero (d2 w' w)).2 hr)
      rw [dist_comm X₂, dist_comm X₂ Kp] at h; exact h

lemma mid_co (O u v : Pt) (a b c d : ℝ) :
    midpoint ℝ (O + a • u + b • v) (O + c • u + d • v) = O + ((a + c) / 2) • u + ((b + d) / 2) • v := by
  rw [midpoint_eq_smul_add]; simp only [invOf_eq_inv]; module

lemma mid_line {M R : Pt} {w : Pt} {r : ℝ} (h : R = M + r • w) : midpoint ℝ M R = M + (r / 2) • w := by
  rw [h, midpoint_eq_smul_add]; simp only [invOf_eq_inv]; module

theorem c03_equiv : OldestOpen.Listed.r3u21.c03 ↔ Blind.c03 := by
  constructor
  · intro hm O u' v' Γ B K Θ σ hF hΓ hB hT hK hKp hΘ1 hΘ2
    obtain ⟨u, v, rfl, rfl, hFr⟩ := H3.pick_hv hF
    rw [← H3.hyp_eq] at hB hK
    rcases onasym_hv.1 hΓ with ⟨rfl, c, -, rfl⟩ | ⟨rfl, c, -, rfl⟩
    · have nB : B ≠ O + c • u := fun h => H3.asym_u_not hFr (h ▸ Ha.hyp_sub hB)
      obtain ⟨r1, hr1⟩ := (par_smul two_ne_zero (d3 u v)).1 hΘ1
      obtain ⟨r2, hr2⟩ := (par_smul two_ne_zero (d3 u v)).1 hKp
      have hmid := hm O u v hFr u v (Or.inl ⟨rfl, rfl⟩) (O + c • u) B Θ ⟨c, rfl⟩
        ((H3.T_hyp hFr hB .hyp (Or.inl rfl)).2 ⟨nB, hT⟩) ((par_smul two_ne_zero (d1 u v)).1 hΘ2) ⟨r1, hr1⟩
      exact (H3.uniq_u hFr (Ha.hyp_sub hmid) (Ha.hyp_sub hK)
        ⟨r2 - r1 / 2, by rw [hr2, mid_line hr1]; module⟩).symm
    · have nB : B ≠ O + c • v := fun h => H3.asym_v_not hFr (h ▸ Ha.hyp_sub hB)
      obtain ⟨r1, hr1⟩ := (par_smul two_ne_zero (d4 u v)).1 hΘ1
      obtain ⟨r2, hr2⟩ := (par_smul two_ne_zero (d4 u v)).1 hKp
      have hmid := hm O u v hFr v u (Or.inr ⟨rfl, rfl⟩) (O + c • v) B Θ ⟨c, rfl⟩
        ((H3.T_hyp hFr hB .hyp (Or.inl rfl)).2 ⟨nB, hT⟩) ((par_smul two_ne_zero (d2 u v)).1 hΘ2) ⟨r1, hr1⟩
      exact (H3.uniq_v hFr (Ha.hyp_sub hmid) (Ha.hyp_sub hK)
        ⟨r2 - r1 / 2, by rw [hr2, mid_line hr1]; module⟩).symm
  · intro hb O u v hF w w' hw H P Z ⟨c, hc⟩ hT hZ1 hZ2
    have hP := hT.1
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · subst hc
      have hc0 := H3.asym_pos_u hF hP hT
      have hK : O + c • w + c⁻¹ • w' ∈ Ha.hyp O w w' := ⟨c, c⁻¹, hc0, mul_inv_cancel₀ hc0.ne', rfl⟩
      have h := hb O (w + w') (w - w') (O + c • w) P (O + c • w + c⁻¹ • w') Z 1 (H3.fr_hv hF)
        (onasym_hv.2 (Or.inl ⟨rfl, c, hc0.ne', rfl⟩)) (by rw [← H3.hyp_eq]; exact hP)
        ((H3.T_hyp hF hP .hyp (Or.inl rfl)).1 hT).2 (by rw [← H3.hyp_eq]; exact hK)
        ((par_smul two_ne_zero (d3 w w')).2 ⟨c⁻¹, rfl⟩) ((par_smul two_ne_zero (d3 w w')).2 hZ2)
        ((par_smul two_ne_zero (d1 w w')).2 hZ1)
      rw [← h]; exact hK
    · subst hc
      have hc0 := H3.asym_pos_v hF hP hT
      have hK : O + c⁻¹ • w' + c • w ∈ Ha.hyp O w' w :=
        ⟨c⁻¹, c, inv_pos.2 hc0, inv_mul_cancel₀ hc0.ne', rfl⟩
      have h := hb O (w' + w) (w' - w) (O + c • w) P (O + c⁻¹ • w' + c • w) Z (-1) (H3.fr_hv hF)
        (onasym_hv.2 (Or.inr ⟨rfl, c, hc0.ne', rfl⟩)) (by rw [← H3.hyp_eq]; exact hP)
        ((H3.T_hyp hF hP .hyp (Or.inl rfl)).1 hT).2 (by rw [← H3.hyp_eq]; exact hK)
        ((par_smul two_ne_zero (d4 w' w)).2 ⟨c⁻¹, by abel⟩) ((par_smul two_ne_zero (d4 w' w)).2 hZ2)
        ((par_smul two_ne_zero (d2 w' w)).2 hZ1)
      rw [← h]; exact hK

theorem c01_equiv : OldestOpen.Listed.r3u21.c01 ↔ Blind.c01 := by
  constructor
  · intro hm O u' v' A B Z K R σ hF hσ hA hB hAB hTA hTB hK hKp hRp hRZ
    obtain ⟨u, v, rfl, rfl, hFr⟩ := H3.pick_hv hF
    rw [← H3.hyp_eq] at hA hB hK
    have tA := (H3.T_hyp hFr hA .hyp (Or.inl rfl)).2
      ⟨H3.ne_contact2 hFr (Ha.hyp_sub hA) (Ha.hyp_sub hB) hAB ((H3.tan_ho hFr hB).1 hTB), hTA⟩
    have tB := (H3.T_hyp hFr hB .hyp (Or.inl rfl)).2
      ⟨H3.ne_contact2 hFr (Ha.hyp_sub hB) (Ha.hyp_sub hA) hAB.symm ((H3.tan_ho hFr hA).1 hTA), hTB⟩
    rcases hσ with rfl | rfl
    · obtain ⟨r1, hr1⟩ := (par_smul two_ne_zero (d1 u v)).1 hRp
      obtain ⟨r2, hr2⟩ := (par_smul two_ne_zero (d1 u v)).1 hKp
      have hmid := hm O u v hFr A B Z R u (Or.inl rfl) tA tB hAB (par_ln.1 hRZ) ⟨r1, hr1⟩
      exact (H3.uniq_v hFr (Ha.hyp_sub hmid) (Ha.hyp_sub hK)
        ⟨r2 - r1 / 2, by rw [hr2, mid_line hr1]; module⟩).symm
    · obtain ⟨r1, hr1⟩ := (par_smul two_ne_zero (d2 u v)).1 hRp
      obtain ⟨r2, hr2⟩ := (par_smul two_ne_zero (d2 u v)).1 hKp
      have hmid := hm O u v hFr A B Z R v (Or.inr rfl) tA tB hAB (par_ln.1 hRZ) ⟨r1, hr1⟩
      exact (H3.uniq_u hFr (Ha.hyp_sub hmid) (Ha.hyp_sub hK)
        ⟨r2 - r1 / 2, by rw [hr2, mid_line hr1]; module⟩).symm
  · intro hb O u v hF P Q Δ Y w hw hTP hTQ hPQ hY1 hY2
    have hP := hTP.1
    have hQ := hTQ.1
    have tP := ((H3.T_hyp hF hP .hyp (Or.inl rfl)).1 hTP).2
    have tQ := ((H3.T_hyp hF hQ .hyp (Or.inl rfl)).1 hTQ).2
    have hP' : P ∈ Blind.cv .hyp O (u + v) (u - v) := by rw [← H3.hyp_eq]; exact hP
    have hQ' : Q ∈ Blind.cv .hyp O (u + v) (u - v) := by rw [← H3.hyp_eq]; exact hQ
    obtain ⟨p1, p2, hp1, hp, eP⟩ := id hP
    obtain ⟨q1, q2, hq1, hq, eQ⟩ := id hQ
    have hp2 : 0 < p2 := by nlinarith
    have hq2 : 0 < q2 := by nlinarith
    have hM : midpoint ℝ P Q = O + ((p1 + q1) / 2) • u + ((p2 + q2) / 2) • v := by rw [eP, eQ, mid_co]
    rcases hw with rfl | rfl
    · have hm : 0 < (p2 + q2) / 2 := by linarith
      have hK : O + ((p2 + q2) / 2)⁻¹ • w + ((p2 + q2) / 2) • v ∈ Ha.hyp O w v :=
        ⟨_, _, inv_pos.2 hm, inv_mul_cancel₀ hm.ne', rfl⟩
      have h := hb O (w + v) (w - v) P Q Δ _ Y 1 (H3.fr_hv hF) (Or.inl rfl) hP' hQ' hPQ tP tQ
        (by rw [← H3.hyp_eq]; exact hK)
        ((par_smul two_ne_zero (d1 w v)).2 ⟨((p2 + q2) / 2)⁻¹ - (p1 + q1) / 2, by rw [hM]; module⟩)
        ((par_smul two_ne_zero (d1 w v)).2 hY2) (par_ln.2 hY1)
      rw [← h]; exact hK
    · have hm : 0 < (p1 + q1) / 2 := by linarith
      have hK : O + ((p1 + q1) / 2) • u + ((p1 + q1) / 2)⁻¹ • w ∈ Ha.hyp O u w :=
        ⟨_, _, hm, mul_inv_cancel₀ hm.ne', rfl⟩
      have h := hb O (u + w) (u - w) P Q Δ _ Y (-1) (H3.fr_hv hF) (Or.inr rfl) hP' hQ' hPQ tP tQ
        (by rw [← H3.hyp_eq]; exact hK)
        ((par_smul two_ne_zero (d2 u w)).2 ⟨((p1 + q1) / 2)⁻¹ - (p2 + q2) / 2, by rw [hM]; module⟩)
        ((par_smul two_ne_zero (d2 u w)).2 hY2) (par_ln.2 hY1)
      rw [← h]; exact hK

/-- Tangents at a point and at its reflection in the centre do not meet. -/
lemma no_meet {O u v P Q Δ : Pt} (hF : Ha.Frame u v) {p1 p2 q1 q2 : ℝ} (eP : P = O + p1 • u + p2 • v)
    (eQ : Q = O + q1 • u + q2 • v) (hp : p1 * p2 = 1) (hq : q1 * q2 = 1)
    (hTP : Ha.Touches (Ha.opp O u v) (Ha.oppIn O u v) P Δ) (hTQ : Ha.Touches (Ha.opp O u v) (Ha.oppIn O u v) Q Δ)
    (h0 : p1 + q1 = 0 ∨ p2 + q2 = 0) : False := by
  obtain ⟨-, r, hr⟩ := (H3.touch_hv hF (Or.inr ⟨rfl, rfl⟩) eP hp hTP.1).1 hTP
  obtain ⟨-, r', hr'⟩ := (H3.touch_hv hF (Or.inr ⟨rfl, rfl⟩) eQ hq hTQ.1).1 hTQ
  have e := Ha.fr_eq hF ((show O + (p1 + r * p1) • u + (p2 - r * p2) • v = P + r • (p1 • u - p2 • v) by
    rw [eP]; module).trans (hr.symm.trans (hr'.trans (show Q + r' • (q1 • u - q2 • v) =
      O + (q1 + r' * q1) • u + (q2 - r' * q2) • v by rw [eQ]; module))))
  have hp1 : p1 ≠ 0 := by rintro rfl; simp at hp
  have hp2 : p2 ≠ 0 := by rintro rfl; simp at hp
  have hpq : q1 = -p1 ∧ q2 = -p2 := by
    rcases h0 with h | h
    · have hq1 : q1 = -p1 := by linarith
      refine ⟨hq1, ?_⟩
      have : p1 * (q2 + p2) = 0 := by rw [hq1] at hq; linear_combination -hq + hp
      have := (mul_eq_zero.1 this).resolve_left hp1; linarith
    · have hq2 : q2 = -p2 := by linarith
      refine ⟨?_, hq2⟩
      have : p2 * (q1 + p1) = 0 := by rw [hq2] at hq; linear_combination -hq + hp
      have := (mul_eq_zero.1 this).resolve_left hp2; linarith
  obtain ⟨rfl, rfl⟩ := hpq
  have a1 : p1 * (2 + r + r') = 0 := by linear_combination e.1
  have a2 : p2 * (2 - r - r') = 0 := by linear_combination e.2
  have b1 := (mul_eq_zero.1 a1).resolve_left hp1
  have b2 := (mul_eq_zero.1 a2).resolve_left hp2
  linarith

theorem c02_equiv : OldestOpen.Listed.r3u21.c02 ↔ Blind.c02 := by
  constructor
  · intro hm O u' v' A B Z K R σ hF hσ hA hB hAB hTA hTB hK hKp hRp hRZ
    obtain ⟨u, v, rfl, rfl, hFr⟩ := H3.pick_hv hF
    rw [← H3.mem_opp] at hA hB hK
    have tA := (H3.T_opp hFr hA).2 ⟨H3.ne_contact hFr hA hB hAB hTB, hTA⟩
    have tB := (H3.T_opp hFr hB).2 ⟨H3.ne_contact2 hFr hB hA (fun h => hAB (by rw [h]; exact H3.sb_self hFr hA)) hTA,
      hTB⟩
    obtain ⟨r0, hr0⟩ := par_ln.1 hRZ
    have key : ∀ (w : Pt), (∃ r1 : ℝ, R = midpoint ℝ A B + r1 • w) → (∃ r2 : ℝ, K = midpoint ℝ A B + r2 • w) →
        (w = u ∨ w = v) → K = midpoint ℝ (midpoint ℝ A B) R := by
      rintro w ⟨r1, hr1⟩ ⟨r2, hr2⟩ hw
      have hmid : midpoint ℝ (midpoint ℝ A B) R ∈ Ha.opp O u v := by
        rcases H3.split hFr hA hB hAB with ⟨hA', hB'⟩ | ⟨hA', hB'⟩
        · exact hm O u v hFr A B Z R w hw hA' hB' tA tB ⟨r0, hr0⟩ ⟨r1, hr1⟩
        · rw [midpoint_comm A B] at hr1 ⊢
          exact hm O u v hFr B A Z R w hw hB' hA' tB tA ⟨-r0, by rw [hr0]; module⟩ ⟨r1, hr1⟩
      rcases hw with rfl | rfl
      · exact (H3.uniq_v hFr hmid hK ⟨r2 - r1 / 2, by rw [hr2, mid_line hr1]; module⟩).symm
      · exact (H3.uniq_u hFr hmid hK ⟨r2 - r1 / 2, by rw [hr2, mid_line hr1]; module⟩).symm
    rcases hσ with rfl | rfl
    · exact key u ((par_smul two_ne_zero (d1 u v)).1 hRp) ((par_smul two_ne_zero (d1 u v)).1 hKp) (Or.inl rfl)
    · exact key v ((par_smul two_ne_zero (d2 u v)).1 hRp) ((par_smul two_ne_zero (d2 u v)).1 hKp) (Or.inr rfl)
  · intro hb O u v hF P Q Δ Y w hw hP hQ hTP hTQ hY1 hY2
    have hP' := Ha.hyp_sub hP
    have hQ' := Ha.hypOpp_sub hQ
    have tP := ((H3.T_opp hF hP').1 hTP).2
    have tQ := ((H3.T_opp hF hQ').1 hTQ).2
    obtain ⟨p1, p2, hp, eP⟩ := id hP'
    obtain ⟨q1, q2, hq, eQ⟩ := id hQ'
    have hM : midpoint ℝ P Q = O + ((p1 + q1) / 2) • u + ((p2 + q2) / 2) • v := by rw [eP, eQ, mid_co]
    have hm1 : (p1 + q1) / 2 ≠ 0 := fun h => no_meet hF eP eQ hp hq hTP hTQ (Or.inl (by linarith))
    have hm2 : (p2 + q2) / 2 ≠ 0 := fun h => no_meet hF eP eQ hp hq hTP hTQ (Or.inr (by linarith))
    rcases hw with rfl | rfl
    · have hK : O + ((p2 + q2) / 2)⁻¹ • w + ((p2 + q2) / 2) • v ∈ Ha.opp O w v :=
        ⟨_, _, inv_mul_cancel₀ hm2, rfl⟩
      have h := hb O (w + v) (w - v) P Q Δ _ Y 1 (H3.fr_hv hF) (Or.inl rfl) ((H3.mem_opp P).1 hP')
        ((H3.mem_opp Q).1 hQ') (H3.nsb hF hP hQ).1 tP tQ ((H3.mem_opp _).1 hK)
        ((par_smul two_ne_zero (d1 w v)).2 ⟨((p2 + q2) / 2)⁻¹ - (p1 + q1) / 2, by rw [hM]; module⟩)
        ((par_smul two_ne_zero (d1 w v)).2 hY2) (par_ln.2 hY1)
      rw [← h]; exact hK
    · have hK : O + ((p1 + q1) / 2) • u + ((p1 + q1) / 2)⁻¹ • w ∈ Ha.opp O u w :=
        ⟨_, _, mul_inv_cancel₀ hm1, rfl⟩
      have h := hb O (u + w) (u - w) P Q Δ _ Y (-1) (H3.fr_hv hF) (Or.inr rfl) ((H3.mem_opp P).1 hP')
        ((H3.mem_opp Q).1 hQ') (H3.nsb hF hP hQ).1 tP tQ ((H3.mem_opp _).1 hK)
        ((par_smul two_ne_zero (d2 u w)).2 ⟨((p1 + q1) / 2)⁻¹ - (p2 + q2) / 2, by rw [hM]; module⟩)
        ((par_smul two_ne_zero (d2 u w)).2 hY2) (par_ln.2 hY1)
      rw [← h]; exact hK

lemma hyp_scale {O u v : Pt} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1) :
    Ha.hyp O (a • u) (b • v) = Ha.hyp O u v := by
  ext X; constructor
  · rintro ⟨x, y, hx, hxy, rfl⟩
    exact ⟨x * a, y * b, mul_pos hx ha, by linear_combination (a * b) * hxy + hab, by module⟩
  · rintro ⟨x, y, hx, hxy, rfl⟩
    refine ⟨x / a, y / b, div_pos hx ha, by rw [div_mul_div_comm, hxy, hab, div_one], ?_⟩
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne']

lemma hypIn_scale {O u v : Pt} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1) :
    Ha.hypIn O (a • u) (b • v) = Ha.hypIn O u v := by
  ext X; constructor
  · rintro ⟨x, y, hx, hxy, rfl⟩
    refine ⟨x * a, y * b, mul_pos hx ha, ?_, by module⟩
    have : x * a * (y * b) = x * y := by linear_combination (x * y) * hab
    linarith
  · rintro ⟨x, y, hx, hxy, rfl⟩
    refine ⟨x / a, y / b, div_pos hx ha, by rw [div_mul_div_comm, hab, div_one]; exact hxy, ?_⟩
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne']

lemma frame_scale {u v : Pt} {a b : ℝ} (hF : Ha.Frame u v) (ha : a ≠ 0) (hb : b ≠ 0) :
    Ha.Frame (a • u) (b • v) := by
  rw [Ha.Frame, LinearIndependent.pair_iff] at *
  intro s t h
  have := hF (s * a) (t * b) (by rw [mul_smul, mul_smul]; exact h)
  exact ⟨(mul_eq_zero.1 this.1).resolve_right ha, (mul_eq_zero.1 this.2).resolve_right hb⟩

theorem c12_equiv : OldestOpen.Listed.r3u21.c12 ↔ Blind.c12 := by
  constructor
  · intro hm O u' v' P X Y hF hperp hP hTX hX hTY hY
    obtain ⟨u, v, rfl, rfl, hFr⟩ := H3.pick_hv hF
    rw [← H3.hyp_eq] at hP
    obtain ⟨c, hc⟩ := hX
    obtain ⟨d, hd⟩ := hY
    have hc' : X = O + (2 * c) • u := by rw [hc]; module
    have hd' : Y = O + (2 * d) • v := by rw [hd]; module
    have nX : P ≠ X := fun h => H3.asym_u_not hFr (by rw [← hc', ← h]; exact Ha.hyp_sub hP)
    have tX := (H3.T_hyp hFr hP .hyp (Or.inl rfl)).2 ⟨nX, hTX⟩
    have tX' := (H3.tan_ho hFr hP).1 hTX
    have hV : O + (1 : ℝ) • u + (1 : ℝ) • v ∈ Ha.hyp O u v := ⟨1, 1, one_pos, one_mul 1, rfl⟩
    have tV : Ha.Touches (Ha.hyp O u v) (Ha.hypIn O u v) (O + (1 : ℝ) • u + (1 : ℝ) • v) (O + (2 : ℝ) • u) := by
      rw [H3.touch_hv hFr (Or.inl ⟨rfl, rfl⟩) rfl (one_mul 1) hV]
      refine ⟨fun h => ?_, 1, by module⟩
      have := Ha.fr_eq hFr (h.trans (show O + (2 : ℝ) • u = O + (2 : ℝ) • u + (0 : ℝ) • v by simp))
      norm_num at this
    have h := hm O u v hFr P X Y (O + (1 : ℝ) • u + (1 : ℝ) • v) (O + (2 : ℝ) • u) (O + (2 : ℝ) • v) tX
      ⟨2 * c, hc'⟩ ⟨2 * d, hd'⟩
      ((H3.tan_line hFr (Ha.hyp_sub hP) tX' nX).1 ((H3.tan_ho hFr hP).1 hTY)) tV
      (by
        rw [show O + (2 : ℝ) • u - (O + (1 : ℝ) • u + (1 : ℝ) • v) = u - v by module,
          show O + (1 : ℝ) • u + (1 : ℝ) • v - O = u + v by module, real_inner_comm]
        exact hperp)
      ⟨2, rfl⟩ ⟨2, rfl⟩ ⟨-1, by module⟩
    rw [show O + (u + v) + (u - v) = O + (2 : ℝ) • u by module, show O + (u + v) - (u - v) = O + (2 : ℝ) • v by module]
    exact h
  · intro hb O u v hF P Γ Δ V Γ' Δ' hT hΓ hΔ hΔl hTV hperp hΓ' hΔ' hΔ'l
    obtain ⟨a, b, ha, hab, eV⟩ := id hTV.1
    have hb0 : 0 < b := by nlinarith
    obtain ⟨-, r, hr⟩ := (H3.touch_hv hF (Or.inl ⟨rfl, rfl⟩) eV hab hTV.1).1 hTV
    obtain ⟨c', hc'⟩ := hΓ'
    have e1 := Ha.fr_eq hF ((show O + c' • u + (0 : ℝ) • v = O + c' • u by simp).trans
      (hc'.symm.trans (hr.trans (show V + r • (a • u - b • v) = O + (a + r * a) • u + (b - r * b) • v by
        rw [eV]; module))))
    have hr1 : r = 1 := by
      have : b * (1 - r) = 0 := by linear_combination -e1.2
      linarith [(mul_eq_zero.1 this).resolve_left hb0.ne']
    subst hr1
    have eΓ' : Γ' = O + (2 * a) • u := by rw [hr, eV]; module
    obtain ⟨d', hd'⟩ := hΔ'
    obtain ⟨s, hs⟩ := hΔ'l
    have e2 := Ha.fr_eq hF ((show O + (0 : ℝ) • u + d' • v = O + d' • v by simp).trans
      (hd'.symm.trans (hs.trans (show V + s • (Γ' - V) = O + (a + s * a) • u + (b - s * b) • v by
        rw [eΓ', eV]; module))))
    have hs1 : s = -1 := by
      have : a * (1 + s) = 0 := by linear_combination -e2.1
      linarith [(mul_eq_zero.1 this).resolve_left ha.ne']
    subst hs1
    have eΔ' : Δ' = O + (2 * b) • v := by rw [hs, eΓ', eV]; module
    have hFab := frame_scale hF ha.ne' hb0.ne'
    have hP : P ∈ Ha.hyp O (a • u) (b • v) := by rw [hyp_scale ha hb0 hab]; exact hT.1
    have hT' : Ha.Touches (Ha.hyp O (a • u) (b • v)) (Ha.hypIn O (a • u) (b • v)) P Γ := by
      rw [hyp_scale ha hb0 hab, hypIn_scale ha hb0 hab]; exact hT
    have tΓ := (H3.T_hyp hFab hP .hyp (Or.inl rfl)).1 hT'
    have tΓ' := (H3.tan_ho hFab hP).1 tΓ.2
    obtain ⟨c, hc⟩ := hΓ
    obtain ⟨d, hd⟩ := hΔ
    have h := hb O (a • u + b • v) (a • u - b • v) P Γ Δ (H3.fr_hv hFab)
      (by
        have := hperp
        rw [eΓ', eV, show O + (2 * a) • u - (O + a • u + b • v) = a • u - b • v by module,
          show O + a • u + b • v - O = a • u + b • v by module, real_inner_comm] at this
        exact this)
      (by rw [← H3.hyp_eq]; exact hP) tΓ.2 ⟨c / (2 * a), by rw [hc, show a • u + b • v + (a • u - b • v) = (2 * a) • u by module, smul_smul,
        div_mul_cancel₀ _ (mul_pos two_pos ha).ne']⟩
      ((H3.tan_ho hFab hP).2 ((H3.tan_line hFab (Ha.hyp_sub hP) tΓ' tΓ.1).2 hΔl))
      ⟨d / (2 * b), by rw [hd, show a • u + b • v - (a • u - b • v) = (2 * b) • v by module, smul_smul,
        div_mul_cancel₀ _ (mul_pos two_pos hb0).ne']⟩
    rw [eΓ', eΔ']
    rw [show O + (a • u + b • v) + (a • u - b • v) = O + (2 * a) • u by module,
      show O + (a • u + b • v) - (a • u - b • v) = O + (2 * b) • v by module] at h
    exact h

/-! ### Book III: the parabola (same frame on both sides) -/

namespace P3

open Ha

variable {O u v : Pt}

lemma par_eq (O u v : Pt) : par O u v = Blind.cv .par O u v := by
  ext X; simp only [par, Blind.cv, Blind.Q, Blind.At, Set.mem_ofPred_eq]

lemma tan_par (hF : Frame u v) {P Δ : Pt} {x : ℝ} (hP : P = O + x • u + x ^ 2 • v) :
    Blind.Tan .par O u v P Δ ↔ ∃ r : ℝ, Δ = P + r • (u + (2 * x) • v) := by
  constructor
  · rintro ⟨s, t, r, hq, hP', rfl⟩
    simp only [Blind.Q] at hq
    simp only [Blind.At] at hP'
    obtain ⟨rfl, -⟩ := fr_eq hF (hP.symm.trans hP')
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨x, x ^ 2, r, rfl, hP, rfl⟩

lemma touch_par (hF : Frame u v) {P Δ : Pt} {x : ℝ} (hP : P = O + x • u + x ^ 2 • v) :
    Touches (par O u v) (parIn O u v) P Δ ↔ P ≠ Δ ∧ ∃ r : ℝ, Δ = P + r • (u + (2 * x) • v) := by
  constructor
  · intro hT
    refine ⟨hT.2.1, ?_⟩
    obtain ⟨a, b, hΔ⟩ := fr_span hF O Δ
    have hG := (kd_par hF).2.2.1 _ _ hT x (x ^ 2) a b hP hΔ
    simp only [Gp, kP] at hG
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = a - x := ⟨_, rfl⟩
    have e1 : x + r = a := by rw [hr]; ring
    have e2 : x ^ 2 + 2 * x * r = b := by rw [hr]; linear_combination 2 * hG
    refine ⟨r, ?_⟩
    rw [hΔ, hP, ← e1, ← e2]; module
  · rintro ⟨hne, r, rfl⟩
    refine ⟨⟨x, x ^ 2, rfl, hP⟩, hne, fun s hs => ?_⟩
    obtain ⟨x', y', h1, he⟩ := hs
    have e : P + s • (P + r • (u + (2 * x) • v) - P) = O + (x + s * r) • u + (x ^ 2 + 2 * x * (s * r)) • v := by
      rw [hP]; module
    obtain ⟨rfl, rfl⟩ := fr_eq hF (e.symm.trans he)
    nlinarith [sq_nonneg (s * r)]

lemma TP (hF : Frame u v) {P Δ : Pt} (hP : P ∈ par O u v) :
    Touches (par O u v) (parIn O u v) P Δ ↔ P ≠ Δ ∧ Blind.Tan .par O u v P Δ := by
  obtain ⟨x, y, rfl, rfl⟩ := id hP
  rw [touch_par hF rfl, tan_par hF rfl]

lemma coords {P : Pt} (hP : P ∈ par O u v) : ∃ x : ℝ, P = O + x • u + x ^ 2 • v := by
  obtain ⟨x, y, rfl, rfl⟩ := hP; exact ⟨x, rfl⟩

lemma tan_self (hF : Frame u v) {P A : Pt} (hP : P ∈ par O u v) (hA : A ∈ par O u v)
    (hT : Blind.Tan .par O u v P A) : A = P := by
  obtain ⟨x, rfl⟩ := coords hP
  obtain ⟨r, rfl⟩ := (tan_par hF rfl).1 hT
  obtain ⟨x', y', hy, he⟩ := hA
  have e : O + x • u + x ^ 2 • v + r • (u + (2 * x) • v) = O + (x + r) • u + (x ^ 2 + 2 * x * r) • v := by module
  obtain ⟨rfl, rfl⟩ := fr_eq hF (e.symm.trans he)
  have : r = 0 := by nlinarith [sq_nonneg r]
  rw [this, zero_smul, add_zero]

lemma cne (hF : Frame u v) {P Q W : Pt} (hP : P ∈ par O u v) (hQ : Q ∈ par O u v) (hPQ : P ≠ Q)
    (hT : Blind.Tan .par O u v Q W) : P ≠ W := by
  rintro rfl; exact hPQ (tan_self hF hQ hP hT)

lemma meet (hF : Frame u v) {P W : Pt} (hP : P ∈ par O u v) (hT : Blind.Tan .par O u v P W) :
    ∃ x a : ℝ, P = O + x • u + x ^ 2 • v ∧ W = O + a • u + (2 * x * a - x ^ 2) • v := by
  obtain ⟨x, rfl⟩ := coords hP
  obtain ⟨r, rfl⟩ := (tan_par hF rfl).1 hT
  exact ⟨x, x + r, rfl, by module⟩

lemma three (hF : Frame u v) {P₁ P₂ P₃ W : Pt} (h1 : P₁ ∈ par O u v) (h2 : P₂ ∈ par O u v) (h3 : P₃ ∈ par O u v)
    (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h23 : P₂ ≠ P₃) (t1 : Blind.Tan .par O u v P₁ W)
    (t2 : Blind.Tan .par O u v P₂ W) (t3 : Blind.Tan .par O u v P₃ W) : False := by
  obtain ⟨x1, a1, rfl, e1⟩ := meet hF h1 t1
  obtain ⟨x2, a2, rfl, e2⟩ := meet hF h2 t2
  obtain ⟨x3, a3, rfl, e3⟩ := meet hF h3 t3
  obtain ⟨q1, q2⟩ := fr_eq hF (e1.symm.trans e2)
  obtain ⟨q3, q4⟩ := fr_eq hF (e1.symm.trans e3)
  subst q1 q3
  have n12 : x1 - x2 ≠ 0 := fun h => h12 (by rw [show x1 = x2 by linarith])
  have n13 : x1 - x3 ≠ 0 := fun h => h13 (by rw [show x1 = x3 by linarith])
  have n23 : x2 - x3 ≠ 0 := fun h => h23 (by rw [show x2 = x3 by linarith])
  have m12 : (x1 - x2) * (2 * a1 - x1 - x2) = 0 := by linear_combination q2
  have m13 : (x1 - x3) * (2 * a1 - x1 - x3) = 0 := by linear_combination q4
  have s12 := (mul_eq_zero.1 m12).resolve_left n12
  have s13 := (mul_eq_zero.1 m13).resolve_left n13
  exact n23 (by linarith)

end P3

theorem c10_equiv : OldestOpen.Listed.r3u21.c10 ↔ Blind.c10 := by
  constructor
  · intro hm O u v P₁ P₂ P₃ X Y Z hF h1 h2 h3 h12 h13 h23 tZ1 tZ2 tX1 tX3 tY2 tY3
    rw [← P3.par_eq] at h1 h2 h3
    have hXP1 : X ≠ P₁ := (P3.cne hF h1 h3 h13 tX3).symm
    have hP3X : P₃ ≠ X := P3.cne hF h3 h1 h13.symm tX1
    have hYZ : Y ≠ Z := by
      rintro rfl; exact P3.three hF h1 h2 h3 h12 h13 h23 tZ1 tZ2 tY3
    obtain ⟨r1, r2⟩ := hm O u v hF P₁ P₃ P₂ X Z Y h13 h23.symm h12
      ((P3.TP hF h1).2 ⟨P3.cne hF h1 h2 h12 tZ2, tZ1⟩) ((P3.TP hF h2).2 ⟨P3.cne hF h2 h1 h12.symm tZ1, tZ2⟩)
      ((P3.TP hF h1).2 ⟨hXP1.symm, tX1⟩) ((P3.TP hF h3).2 ⟨hP3X, tX3⟩)
      ((P3.TP hF h3).2 ⟨P3.cne hF h3 h2 h23.symm tY2, tY3⟩) ((P3.TP hF h2).2 ⟨P3.cne hF h2 h3 h23 tY3, tY2⟩)
    rw [div_eq_div_iff (dist_ne_zero.2 hYZ) (dist_ne_zero.2 hXP1)] at r1
    rw [div_eq_div_iff (dist_ne_zero.2 hXP1) (dist_ne_zero.2 hP3X)] at r2
    refine ⟨?_, ?_⟩
    · rw [dist_comm P₁ X, dist_comm Y P₂, dist_comm X Z, dist_comm Z Y]; linear_combination r1
    · rw [dist_comm P₁ X, dist_comm P₃ Y, dist_comm X Z, dist_comm X P₃]; linear_combination -r2
  · intro hb O u v hF A B Γ Δ E Z hAB hBΓ hAΓ tAE tΓE tAΔ tBΔ tBZ tΓZ
    have hA := tAE.1
    have hB := tBΔ.1
    have hΓ := tΓE.1
    obtain ⟨q1, q2⟩ := hb O u v A Γ B Δ Z E hF (by rw [← P3.par_eq]; exact hA) (by rw [← P3.par_eq]; exact hΓ)
      (by rw [← P3.par_eq]; exact hB) hAΓ hAB hBΓ.symm ((P3.TP hF hA).1 tAE).2 ((P3.TP hF hΓ).1 tΓE).2
      ((P3.TP hF hA).1 tAΔ).2 ((P3.TP hF hB).1 tBΔ).2 ((P3.TP hF hΓ).1 tΓZ).2 ((P3.TP hF hB).1 tBZ).2
    have hAΔ : dist A Δ ≠ 0 := dist_ne_zero.2 tAΔ.2.1
    have hΓZ : dist Z Γ ≠ 0 := dist_ne_zero.2 tΓZ.2.1.symm
    have hZE : dist Z E ≠ 0 := by
      intro h
      rw [dist_comm E Z, h, mul_zero] at q1
      rcases mul_eq_zero.1 q1 with h' | h'
      exacts [hAΔ h', hΓZ h']
    have hΔA : dist Δ A ≠ 0 := by rw [dist_comm]; exact hAΔ
    have hBΔ : dist B Δ ≠ 0 := dist_ne_zero.2 tBΔ.2.1
    refine ⟨?_, ?_⟩
    · rw [div_eq_div_iff hZE hΔA]
      rw [dist_comm A Δ, dist_comm Z Γ, dist_comm Δ E, dist_comm E Z] at q1; linear_combination q1
    · rw [div_eq_div_iff hΔA hBΔ]
      rw [dist_comm A Δ, dist_comm Δ E, dist_comm Δ B, dist_comm B Z] at q2; linear_combination -q2

/-! ### Book III: the ellipse (same frame on both sides), and one section of each kind -/

namespace E3

open Ha

variable {O u v : Pt}

lemma ell_eq (O u v : Pt) : ell O u v = Blind.cv .ell O u v := by
  ext X; simp only [ell, Blind.cv, Blind.Q, Blind.At, Set.mem_ofPred_eq]

lemma tan_ell (hF : Frame u v) {P Δ : Pt} {x y : ℝ} (hP : P = O + x • u + y • v) (hq : x ^ 2 + y ^ 2 = 1) :
    Blind.Tan .ell O u v P Δ ↔ ∃ r : ℝ, Δ = P + r • ((-y) • u + x • v) := by
  constructor
  · rintro ⟨s, t, r, -, hP', rfl⟩
    simp only [Blind.At] at hP'
    obtain ⟨rfl, rfl⟩ := fr_eq hF (hP.symm.trans hP')
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨x, y, r, hq, hP, rfl⟩

lemma touch_ell (hF : Frame u v) {P Δ : Pt} {x y : ℝ} (hP : P = O + x • u + y • v) (hq : x ^ 2 + y ^ 2 = 1) :
    Touches (ell O u v) (ellIn O u v) P Δ ↔ P ≠ Δ ∧ ∃ r : ℝ, Δ = P + r • ((-y) • u + x • v) := by
  constructor
  · intro hT
    refine ⟨hT.2.1, ?_⟩
    obtain ⟨a, b, hΔ⟩ := fr_span hF O Δ
    have hG := (kd_ell hF).2.2.1 _ _ hT x y a b hP hΔ
    simp only [Gp, kE] at hG
    have hG' : x * a + y * b = 1 := by linear_combination hG
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (b - y) * x - (a - x) * y := ⟨_, rfl⟩
    have e1 : x - r * y = a := by rw [hr]; linear_combination a * hq - x * hG'
    have e2 : y + r * x = b := by rw [hr]; linear_combination b * hq - y * hG'
    refine ⟨r, ?_⟩
    rw [hΔ, hP, ← e1, ← e2]; module
  · rintro ⟨hne, r, rfl⟩
    refine ⟨⟨x, y, hq, hP⟩, hne, fun s hs => ?_⟩
    obtain ⟨x', y', h1, he⟩ := hs
    have e : P + s • (P + r • ((-y) • u + x • v) - P) = O + (x - s * r * y) • u + (y + s * r * x) • v := by
      rw [hP]; module
    obtain ⟨rfl, rfl⟩ := fr_eq hF (e.symm.trans he)
    nlinarith [sq_nonneg (s * r), sq_nonneg x, sq_nonneg y]

lemma TE (hF : Frame u v) {P Δ : Pt} (hP : P ∈ ell O u v) :
    Touches (ell O u v) (ellIn O u v) P Δ ↔ P ≠ Δ ∧ Blind.Tan .ell O u v P Δ := by
  obtain ⟨x, y, hq, rfl⟩ := id hP
  rw [touch_ell hF rfl hq, tan_ell hF rfl hq]

lemma tan_self (hF : Frame u v) {P A : Pt} (hP : P ∈ ell O u v) (hA : A ∈ ell O u v)
    (hT : Blind.Tan .ell O u v P A) : A = P := by
  obtain ⟨x, y, hq, rfl⟩ := id hP
  obtain ⟨r, rfl⟩ := (tan_ell hF rfl hq).1 hT
  obtain ⟨x', y', hq', he⟩ := hA
  have e : O + x • u + y • v + r • ((-y) • u + x • v) = O + (x - r * y) • u + (y + r * x) • v := by module
  obtain ⟨rfl, rfl⟩ := fr_eq hF (e.symm.trans he)
  have : r = 0 := by nlinarith [sq_nonneg r]
  rw [this, zero_smul, add_zero]

end E3

/-- A section of the main side (`K`, inside `Kin`) read as the blind section of kind `k` in the frame `O, u, v`. -/
def Mdl (K Kin : Set Pt) (k : Blind.Kind) (O u v : Pt) : Prop :=
  Blind.Fr u v ∧ k ≠ .opp ∧ K = Blind.cv k O u v ∧
    (∀ P ∈ K, ∀ Δ : Pt, Ha.Touches K Kin P Δ ↔ P ≠ Δ ∧ Blind.Tan k O u v P Δ) ∧
    (∀ P ∈ K, ∀ A ∈ K, Blind.Tan k O u v P A → A = P)

lemma mdl_par {O u v : Pt} (hF : Ha.Frame u v) : Mdl (Ha.par O u v) (Ha.parIn O u v) .par O u v :=
  ⟨hF, by decide, P3.par_eq O u v, fun _ hP _ => P3.TP hF hP, fun _ hP _ hA hT => P3.tan_self hF hP hA hT⟩

lemma mdl_ell {O u v : Pt} (hF : Ha.Frame u v) : Mdl (Ha.ell O u v) (Ha.ellIn O u v) .ell O u v :=
  ⟨hF, by decide, E3.ell_eq O u v, fun _ hP _ => E3.TE hF hP, fun _ hP _ hA hT => E3.tan_self hF hP hA hT⟩

lemma mdl_hyp {O u v : Pt} (hF : Ha.Frame u v) : Mdl (Ha.hyp O u v) (Ha.hypIn O u v) .hyp O (u + v) (u - v) :=
  ⟨H3.fr_hv hF, by decide, H3.hyp_eq O u v, fun _ hP _ => H3.T_hyp hF hP .hyp (Or.inl rfl),
    fun _ hP _ hA hT => H3.tan_self hF (Ha.hyp_sub hP) (Ha.hyp_sub hA) ((H3.tan_ho hF hP).1 hT)⟩

lemma sec3_mdl {K Kin : Set Pt} (h : Ha.Sec3 K Kin) : ∃ k O u v, Mdl K Kin k O u v := by
  obtain ⟨O, u, v, hF, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  exacts [⟨_, _, _, _, mdl_par hF⟩, ⟨_, _, _, _, mdl_ell hF⟩, ⟨_, _, _, _, mdl_hyp hF⟩]

lemma mdl_of (k : Blind.Kind) (O u v : Pt) (hF : Blind.Fr u v) (hk : k ≠ .opp) :
    ∃ K Kin, Ha.Sec3 K Kin ∧ Mdl K Kin k O u v := by
  cases k
  · exact ⟨_, _, ⟨O, u, v, hF, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, mdl_ell hF⟩
  · exact ⟨_, _, ⟨O, u, v, hF, Or.inl ⟨rfl, rfl⟩⟩, mdl_par hF⟩
  · obtain ⟨a, b, rfl, rfl, hab⟩ := H3.pick_hv hF
    exact ⟨_, _, ⟨O, a, b, hab, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, mdl_hyp hab⟩
  · exact absurd rfl hk

lemma param_of {M E X : Pt} (h : Sbtw ℝ M X E) : ∃ β : ℝ, 0 < β ∧ β < 1 ∧ X = E + β • (M - E) := by
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hX⟩, h1, h2⟩ := h
  rw [AffineMap.lineMap_apply] at hX
  simp only [vsub_eq_sub, vadd_eq_add] at hX
  have t0 : t ≠ 0 := by rintro rfl; apply h1; rw [← hX]; simp
  have t1 : t ≠ 1 := by rintro rfl; apply h2; rw [← hX]; simp
  have a := lt_of_le_of_ne ht0 (Ne.symm t0)
  have b := lt_of_le_of_ne ht1 t1
  exact ⟨1 - t, by linarith, by linarith, by rw [← hX]; module⟩

lemma sbtw_of {M E X : Pt} {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (hX : X = E + β • (M - E)) (hME : M ≠ E) :
    Sbtw ℝ M X E := by
  refine ⟨⟨1 - β, ⟨by linarith, by linarith⟩, ?_⟩, ?_, ?_⟩
  · rw [AffineMap.lineMap_apply, hX]; simp only [vsub_eq_sub, vadd_eq_add]; module
  · intro h
    have : (1 - β) • (M - E) = 0 := by
      rw [show (1 - β) • (M - E) = M - (E + β • (M - E)) by module, ← hX, h, sub_self]
    rcases smul_eq_zero.1 this with h' | h'
    · linarith
    · exact hME (sub_eq_zero.1 h')
  · intro h
    have : β • (M - E) = 0 := by
      rw [show β • (M - E) = (E + β • (M - E)) - E by module, ← hX, h, sub_self]
    rcases smul_eq_zero.1 this with h' | h'
    · linarith
    · exact hME (sub_eq_zero.1 h')

theorem c23_equiv : OldestOpen.Listed.r3u21.c23 ↔ Blind.c23 := by
  constructor
  · intro hm k O u v A B E Γ N M Θ hk hF hA hB hAB hTA hTB hΓ hΓA hΓB hNl hNp hMl hMp hΘ hS
    obtain ⟨K, Kin, hS3, hFr, -, hK, hT, hts⟩ := mdl_of k O u v hF hk
    rw [← hK] at hA hB hΓ hΘ
    have nA : A ≠ E := fun h => hAB (hts B hB A hA (h ▸ hTB))
    have nB : B ≠ E := fun h => hAB (hts A hA B hB (h ▸ hTA)).symm
    have h := hm K Kin hS3 A B E Θ Γ N M hAB ((hT A hA E).2 ⟨nA, hTA⟩) ((hT B hB E).2 ⟨nB, hTB⟩) hΘ
      (param_of hS) hΓ hΓA hΓB (par_ln.1 hNp) (ln_iff.1 hNl) (par_ln.1 hMp) (ln_iff.1 hMl)
    rw [dist_comm A E] at h; exact h
  · intro hb K Kin hS3 A Γ Δ Bp Θ Z H hAΓ hTA hTΓ hBp hβ hΘ hΘA hΘΓ hZ1 hZ2 hH1 hH2
    obtain ⟨k, O, u, v, hF, hk, hK, hT, hts⟩ := sec3_mdl hS3
    obtain ⟨β, hβ0, hβ1, hBpe⟩ := hβ
    have hA := hTA.1
    have hΓ := hTΓ.1
    have tA := ((hT A hA Δ).1 hTA).2
    have hMΔ : midpoint ℝ A Γ ≠ Δ := by
      intro h
      rw [h, sub_self, smul_zero, add_zero] at hBpe
      subst hBpe
      exact hTA.2.1 (hts A hA _ hBp tA).symm
    have h := hb k O u v A Γ Δ Θ Z H Bp hk hF (hK ▸ hA) (hK ▸ hΓ) hAΓ tA ((hT Γ hΓ Δ).1 hTΓ).2 (hK ▸ hΘ) hΘA hΘΓ
      (ln_iff.2 hZ2) (par_ln.2 hZ1) (ln_iff.2 hH2) (par_ln.2 hH1) (hK ▸ hBp) (sbtw_of hβ0 hβ1 hBpe hMΔ)
    rw [dist_comm Δ A] at h; exact h

/-- From a point in the adjacent angle, the parallels to the two asymptotes meet opposite sections. -/
lemma branch_adj {σ d0 d1 a0 a1 b0 b1 : ℝ} (hσ : σ = 1 ∨ σ = -1) (hadj : |d0| < |d1|)
    (hA : a1 ^ 2 - a0 ^ 2 + 1 = 0) (hpa : a1 - d1 = σ * (a0 - d0))
    (hB : b1 ^ 2 - b0 ^ 2 + 1 = 0) (hpb : b1 - d1 = -σ * (b0 - d0)) : a0 * b0 < 0 := by
  have hs2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ea : a1 = d1 + σ * (a0 - d0) := by linarith
  have eb : b1 = d1 - σ * (b0 - d0) := by linarith
  rw [ea] at hA
  rw [eb] at hB
  have e1 : 2 * a0 * (d0 - σ * d1) = (d0 - σ * d1) ^ 2 + 1 := by
    linear_combination -hA + ((a0 - d0) ^ 2 - d1 ^ 2) * hs2
  have e2 : 2 * b0 * (d0 + σ * d1) = (d0 + σ * d1) ^ 2 + 1 := by
    linear_combination -hB + ((b0 - d0) ^ 2 - d1 ^ 2) * hs2
  have hXY : (d0 - σ * d1) * (d0 + σ * d1) < 0 := by
    have : d0 ^ 2 < d1 ^ 2 := sq_lt_sq.2 hadj
    nlinarith
  have key : 4 * (a0 * b0) * ((d0 - σ * d1) * (d0 + σ * d1)) = ((d0 - σ * d1) ^ 2 + 1) * ((d0 + σ * d1) ^ 2 + 1) := by
    linear_combination (2 * b0 * (d0 + σ * d1)) * e1 + ((d0 - σ * d1) ^ 2 + 1) * e2
  by_contra h
  push_neg at h
  have h1 : 4 * (a0 * b0) * ((d0 - σ * d1) * (d0 + σ * d1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hXY.le
  have h2 : 0 < ((d0 - σ * d1) ^ 2 + 1) * ((d0 + σ * d1) ^ 2 + 1) := by positivity
  linarith

theorem c48_equiv : OldestOpen.Listed.r3u21.c48 ↔ Blind.c48 := by
  constructor
  · intro hm O u v D A B K H σ hF hadj hσ hA hpA hB hpB h1 h2 h3 h4
    obtain ⟨f, hf⟩ := co_of_fr hF O
    have hadj' := (ang3 hf hF D).2 hadj
    have hQ := Hb.qpos_adj hadj'
    have pA := (par_co hf hF σ A D).1 hpA
    rw [sub_dir] at hpB
    have pB := (par_co hf hF (-σ) B D).1 hpB
    have hA' := (sec_opp hf hF A).1 hA
    have hB' := (sec_opp hf hF B).1 hB
    have qA : (f.symm A) 1 ^ 2 - (f.symm A) 0 ^ 2 + 1 = 0 := by rcases hA' with h | h <;> exact h.1
    have qB : (f.symm B) 1 ^ 2 - (f.symm B) 0 ^ 2 + 1 = 0 := by rcases hB' with h | h <;> exact h.1
    simp only [PiLp.sub_apply] at pA pB
    have hneg := branch_adj hσ hadj' qA pA qB pB
    have fin : ∀ P R : Pt, (∃ X Y, X ∈ Hb.Sec f .hyp ∧ Y ∈ Hb.Sec f .hyn ∧ X ∈ Hb.Ln P R ∧ Y ∈ Hb.Ln P R ∧
        Hb.Touch f .hyp D X ∧ Hb.Touch f .hyn D Y) → (∀ X, X ∈ Hb.Ln P R → X ∈ line[ℝ, K, H]) →
        Blind.Two .opp O u v D K H (Blind.cv .hyp O u v) (Blind.brN O u v) := by
      rintro P R ⟨X, Y, hX, hY, hXl, hYl, hXT, hYT⟩ hl
      refine ⟨X, (sec_hyp hf hF X).1 hX, Y, (sec_hyn hf hF Y).1 hY, ?_, hl X hXl, hl Y hYl,
        (tanN hf hF (Or.inl hX)).2 (Hb.polar_of_touch hXT), (tanN hf hF (Or.inr hY)).2 (polN hYT)⟩
      rintro rfl; linarith [show (0 : ℝ) < (f.symm X) 0 from hX.2, show (f.symm X) 0 < 0 from hY.2]
    rcases hA' with hA' | hA'
    · have hB'' : B ∈ Hb.Sec f .hyn := by
        rcases hB' with h | h
        · nlinarith [show (0 : ℝ) < (f.symm A) 0 from hA'.2, show (0 : ℝ) < (f.symm B) 0 from h.2]
        · exact h
      exact fin H K (hm f σ hσ D A B K H hadj' hA' ((parasym hf hF σ D A).2 ⟨h1.left_ne, hpA⟩) hB''
        ((parasym hf hF (-σ) D B).2 ⟨h3.left_ne, hpB⟩) h1 h2 h3 h4) (fun X h => ln_comm.1 (ln_iff.2 h))
    · have hB'' : B ∈ Hb.Sec f .hyp := by
        rcases hB' with h | h
        · exact h
        · nlinarith [show (f.symm A) 0 < 0 from hA'.2, show (f.symm B) 0 < 0 from h.2]
      rw [← neg_neg σ] at hpA
      exact fin K H (hm f (-σ) (by rcases hσ with rfl | rfl <;> norm_num) D B A H K hadj' hB''
        ((parasym hf hF (-σ) D B).2 ⟨h3.left_ne, hpB⟩) hA' ((parasym hf hF (-(-σ)) D A).2 ⟨h1.left_ne, hpA⟩)
        h3 h4 h1 h2) (fun X h => ln_iff.2 h)
  · intro hb f σ hσ D B A H K hadj hB hpB hA hpA h1 h2 h3 h4
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQ := Hb.qpos_adj hadj
    have pA := ((parasym hf hF (-σ) D A).1 hpA).2
    rw [← sub_dir] at pA
    obtain ⟨X, hX, Y, hY, -, hXl, hYl, hXT, hYT⟩ := hb O u v D B A H K σ hF ((ang3 hf hF D).1 hadj) hσ
      ((sec_opp hf hF B).2 (Or.inl hB)) ((parasym hf hF σ D B).1 hpB).2 ((sec_opp hf hF A).2 (Or.inr hA)) pA
      h1 h2 h3 h4
    have hX' := (sec_hyp hf hF X).2 hX
    have hY' := (sec_hyn hf hF Y).2 hY
    exact ⟨X, Y, hX', hY', ln_iff.1 (ln_comm.1 hXl), ln_iff.1 (ln_comm.1 hYl),
      Hb.touch_of_polar hX' ((tanN hf hF (Or.inl hX')).1 hXT) hQ, touchN hY' ((tanN hf hF (Or.inr hY')).1 hYT) hQ⟩

lemma wbtw_t {G Th : Pt} (hGT : G ≠ Th) (t : ℝ) : Wbtw ℝ G (G + t • (Th - G)) Th ↔ 0 ≤ t ∧ t ≤ 1 := by
  constructor
  · rintro ⟨t', ⟨h0, h1⟩, he⟩
    rw [AffineMap.lineMap_apply] at he
    simp only [vsub_eq_sub, vadd_eq_add] at he
    rw [add_comm] at he
    have := smul_left_injective ℝ (sub_ne_zero.2 hGT.symm) (add_left_cancel he)
    rw [← this]; exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨t, ⟨h0, h1⟩, by rw [AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; abel⟩

/-- The point dividing `GΘ` externally as `D` divides it internally: two descriptions. -/
lemma harmout_iff {G D Th H : Pt} (hS : Sbtw ℝ G D Th) (hH : H ∈ Hb.Ln G Th) :
    (H ≠ D ∧ dist G H / dist H Th = dist G D / dist D Th) ↔
      (¬ Wbtw ℝ G H Th ∧ dist G H * dist D Th = dist H Th * dist G D) := by
  obtain ⟨a, ha0, ha1, rfl⟩ := Hb.sbtw_param hS
  obtain ⟨t, rfl⟩ := hH
  have hGT : G ≠ Th := hS.left_ne_right
  have hL : 0 < ‖Th - G‖ := norm_pos_iff.2 (sub_ne_zero.2 hGT.symm)
  rw [wbtw_t hGT, Hb.dist_ln0', Hb.dist_ln0', Hb.dist_ln1, Hb.dist_ln1, abs_of_pos ha0,
    abs_of_neg (by linarith : a - 1 < 0)]
  have hne : G + t • (Th - G) ≠ G + a • (Th - G) ↔ t ≠ a := by
    constructor
    · intro h e; exact h (by rw [e])
    · intro h e; exact h (smul_left_injective ℝ (sub_ne_zero.2 hGT.symm) (add_left_cancel e))
  rw [hne]
  have hL2 : 0 < ‖Th - G‖ * ‖Th - G‖ := mul_pos hL hL
  constructor
  · rintro ⟨hta, hr⟩
    have ht1 : t ≠ 1 := by
      rintro rfl
      simp only [sub_self, abs_zero, zero_mul, div_zero] at hr
      have : a * ‖Th - G‖ / (-(a - 1) * ‖Th - G‖) > 0 := by
        apply div_pos <;> nlinarith
      linarith
    have hd : |t - 1| * ‖Th - G‖ ≠ 0 := mul_ne_zero (abs_ne_zero.2 (sub_ne_zero.2 ht1)) hL.ne'
    rw [div_eq_div_iff hd (by nlinarith)] at hr
    refine ⟨fun ⟨h0, h1⟩ => hta ?_, by linear_combination hr⟩
    rw [abs_of_nonneg h0, abs_of_nonpos (by linarith : t - 1 ≤ 0)] at hr
    have : (t - a) * (‖Th - G‖ * ‖Th - G‖) = 0 := by linear_combination hr
    linarith [(mul_eq_zero.1 this).resolve_right hL2.ne']
  · rintro ⟨hw, hp⟩
    have hta : t ≠ a := by rintro rfl; exact hw ⟨ha0.le, ha1.le⟩
    have ht1 : t ≠ 1 := by
      rintro rfl
      exact hw ⟨zero_le_one, le_rfl⟩
    have hd : |t - 1| * ‖Th - G‖ ≠ 0 := mul_ne_zero (abs_ne_zero.2 (sub_ne_zero.2 ht1)) hL.ne'
    refine ⟨hta, ?_⟩
    rw [div_eq_div_iff hd (by nlinarith)]
    linear_combination hp

theorem c47_equiv : OldestOpen.Listed.r3u21.c47 ↔ Blind.c47 := by
  constructor
  · intro hm O u v D B K Γ Θ H σ hF hadj hσ hB hP h1 h2 ⟨hΓ, hΘ, hsb, h3, hHl, hw, hp⟩
    obtain ⟨f, hf⟩ := co_of_fr hF O
    have hadj' := (ang3 hf hF D).2 hadj
    have hQ := Hb.qpos_adj hadj'
    have hΓ' := (sec_opp hf hF Γ).1 hΓ
    have hΘ' := (sec_opp hf hF Θ).1 hΘ
    rw [samebr hf hF] at hsb
    have fin : ∀ X Y : Pt, X ∈ Hb.Sec f .hyp → Y ∈ Hb.Sec f .hyn → X ∈ Hb.Ln K H → Y ∈ Hb.Ln K H →
        Hb.Touch f .hyp D X → Hb.Touch f .hyn D Y →
        Blind.Two .opp O u v D K H (Blind.cv .hyp O u v) (Blind.brN O u v) := by
      intro X Y hX hY hXl hYl hXT hYT
      refine ⟨X, (sec_hyp hf hF X).1 hX, Y, (sec_hyn hf hF Y).1 hY, ?_, ln_iff.2 hXl, ln_iff.2 hYl,
        (tanN hf hF (Or.inl hX)).2 (Hb.polar_of_touch hXT), (tanN hf hF (Or.inr hY)).2 (polN hYT)⟩
      rintro rfl; linarith [show (0 : ℝ) < (f.symm X) 0 from hX.2, show (f.symm X) 0 < 0 from hY.2]
    have hB' := (sec_opp hf hF B).1 hB
    have hpar := (parasym hf hF σ D B).2 ⟨h1.left_ne, hP⟩
    rcases hΓ' with hΓ' | hΓ' <;> rcases hΘ' with hΘ' | hΘ'
    · exact absurd (mul_pos hΓ'.2 hΘ'.2) hsb
    · have hHl' : H ∈ Hb.Ln Θ Γ := ln_iff.1 (ln_comm.1 hHl)
      have h3' : Sbtw ℝ Θ D Γ := sbtw_comm.1 h3
      have hr := (harmout_iff h3' hHl').2 ⟨fun h => hw (wbtw_comm.1 h), by
        rw [dist_comm Θ H, dist_comm D Γ, dist_comm H Γ, dist_comm Θ D]; linear_combination -hp⟩
      obtain ⟨A, A', hA, hA', hAl, hA'l, hT, hT'⟩ := hm f σ hσ D B K Θ Γ H hadj' hB' hpar h1 h2 hΘ' hΓ' h3'
        hHl' hr.1 hr.2
      exact fin A A' hA hA' hAl hA'l hT hT'
    · have hr := (harmout_iff h3 (ln_iff.1 hHl)).2 ⟨hw, hp⟩
      obtain ⟨A, A', hA, hA', hAl, hA'l, hT, hT'⟩ := hm f σ hσ D B K Γ Θ H hadj' hB' hpar h1 h2 hΓ' hΘ' h3
        (ln_iff.1 hHl) hr.1 hr.2
      exact fin A A' hA hA' hAl hA'l hT hT'
    · exact absurd (mul_pos_of_neg_of_neg hΓ'.2 hΘ'.2) hsb
  · intro hb f σ hσ D B K G Th H hadj hB hpar h1 h2 hG hTh h3 hHl hHD hr
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQ := Hb.qpos_adj hadj
    have hw := (harmout_iff h3 hHl).1 ⟨hHD, hr⟩
    obtain ⟨X, hX, Y, hY, -, hXl, hYl, hXT, hYT⟩ := hb O u v D B K G Th H σ hF ((ang3 hf hF D).1 hadj) hσ
      ((sec_opp hf hF B).2 hB) ((parasym hf hF σ D B).1 hpar).2 h1 h2
      ⟨(sec_opp hf hF G).2 (Or.inr hG), (sec_opp hf hF Th).2 (Or.inl hTh),
        by rw [samebr hf hF]; nlinarith [show (f.symm G) 0 < 0 from hG.2, show (0 : ℝ) < (f.symm Th) 0 from hTh.2],
        h3, ln_iff.2 hHl, hw.1, hw.2⟩
    have hX' := (sec_hyp hf hF X).2 hX
    have hY' := (sec_hyn hf hF Y).2 hY
    exact ⟨X, Y, hX', hY', ln_iff.1 hXl, ln_iff.1 hYl,
      Hb.touch_of_polar hX' ((tanN hf hF (Or.inl hX')).1 hXT) hQ, touchN hY' ((tanN hf hF (Or.inr hY')).1 hYT) hQ⟩

/-! ### Reflection `u ↦ -u` of a blind frame (exchanges the two opposite sections) -/

namespace Rf

lemma at_neg (O u v : Pt) (s t : ℝ) : Blind.At O (-u) v s t = Blind.At O u v (-s) t := by
  simp only [Blind.At]; module

lemma fr_neg {u v : Pt} (hF : Blind.Fr u v) : Blind.Fr (-u) v := by
  rw [Blind.Fr, LinearIndependent.pair_iff] at *
  intro s t h
  have := hF (-s) t (by rw [← h]; module)
  exact ⟨by linarith [this.1], this.2⟩

lemma opp_neg (O u v : Pt) : Blind.cv .opp O (-u) v = Blind.cv .opp O u v := by
  ext X; simp only [Blind.cv, Blind.Q, Set.mem_ofPred_eq]; constructor
  · rintro ⟨s, t, h, rfl⟩; exact ⟨-s, t, by linear_combination h, at_neg O u v s t⟩
  · rintro ⟨s, t, h, rfl⟩; exact ⟨-s, t, by linear_combination h, by rw [at_neg, neg_neg]⟩

lemma hyp_neg (O u v : Pt) : Blind.cv .hyp O (-u) v = Blind.brN O u v := by
  ext X; simp only [Blind.cv, Blind.brN, Blind.Q, Set.mem_ofPred_eq]; constructor
  · rintro ⟨s, t, ⟨h, hs⟩, rfl⟩; exact ⟨-s, t, by linear_combination h, by linarith, at_neg O u v s t⟩
  · rintro ⟨s, t, h, hs, rfl⟩
    exact ⟨-s, t, ⟨by linear_combination h, by linarith⟩, by rw [at_neg, neg_neg]⟩

lemma tan_neg {O u v P X : Pt} : Blind.Tan .opp O (-u) v P X ↔ Blind.Tan .opp O u v P X := by
  constructor
  · rintro ⟨s, t, r, h, rfl, rfl⟩
    refine ⟨-s, t, -r, by simp only [Blind.Q] at h ⊢; linear_combination h, at_neg O u v s t, ?_⟩
    simp only [Blind.tv]; module
  · rintro ⟨s, t, r, h, rfl, rfl⟩
    refine ⟨-s, t, -r, by simp only [Blind.Q] at h ⊢; linear_combination h, by rw [at_neg, neg_neg], ?_⟩
    simp only [Blind.tv]; module

lemma ex_neg {O u v X : Pt} (P : ℝ → ℝ → Prop) (hP : ∀ s t, P (-s) t ↔ P s t) :
    (∃ s t, X = Blind.At O (-u) v s t ∧ P s t) ↔ (∃ s t, X = Blind.At O u v s t ∧ P s t) := by
  constructor
  · rintro ⟨s, t, rfl, h⟩; exact ⟨-s, t, at_neg O u v s t, (hP s t).2 h⟩
  · rintro ⟨s, t, rfl, h⟩; exact ⟨-s, t, by rw [at_neg, neg_neg], (hP s t).2 h⟩

lemma out_neg {O u v X : Pt} : Blind.outside .opp O (-u) v X ↔ Blind.outside .opp O u v X :=
  ex_neg (fun s t => Blind.OutQ .opp s t) (fun s t => by simp only [Blind.OutQ, neg_sq])

lemma ang2_neg {O u v X : Pt} : Blind.InAng2 O (-u) v X ↔ Blind.InAng2 O u v X :=
  ex_neg (fun s t => |t| < |s|) (fun s t => by simp only [abs_neg])

lemma adj_neg {O u v X : Pt} : Blind.AdjAng O (-u) v X ↔ Blind.AdjAng O u v X :=
  ex_neg (fun s t => |s| < |t|) (fun s t => by simp only [abs_neg])

lemma sb_neg {O u v X Y : Pt} : Blind.SameBr O (-u) v X Y ↔ Blind.SameBr O u v X Y := by
  constructor
  · rintro ⟨s, t, s', t', rfl, rfl, h⟩
    exact ⟨-s, t, -s', t', at_neg O u v s t, at_neg O u v s' t', by linarith [neg_mul_neg s s']⟩
  · rintro ⟨s, t, s', t', rfl, rfl, h⟩
    exact ⟨-s, t, -s', t', by rw [at_neg, neg_neg], by rw [at_neg, neg_neg], by linarith [neg_mul_neg s s']⟩

lemma onasym_neg {O u v X : Pt} {σ : ℝ} : Blind.OnAsym O (-u) v σ X ↔ Blind.OnAsym O u v (-σ) X := by
  constructor
  · rintro ⟨hσ, κ, hκ, rfl⟩
    exact ⟨by rcases hσ with rfl | rfl <;> norm_num, -κ, neg_ne_zero.2 hκ, by module⟩
  · rintro ⟨hσ, κ, hκ, rfl⟩
    exact ⟨by rcases hσ with h | h; exacts [Or.inr (by linarith), Or.inl (by linarith)], -κ, neg_ne_zero.2 hκ,
      by module⟩

lemma par_neg {X Y u v : Pt} {σ : ℝ} : Blind.Par X Y (-u + σ • v) ↔ Blind.Par X Y (u + (-σ) • v) := by
  constructor <;> rintro ⟨r, h⟩ <;> exact ⟨-r, by rw [h]; module⟩

lemma split {O u v X : Pt} (h : X ∈ Blind.cv .opp O u v) : X ∈ Blind.cv .hyp O u v ∨ X ∈ Blind.brN O u v := by
  obtain ⟨s, t, h, rfl⟩ := h
  simp only [Blind.Q] at h
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exact Or.inr ⟨s, t, h, hs, rfl⟩
  · subst hs; nlinarith [sq_nonneg t]
  · exact Or.inl ⟨s, t, ⟨h, hs⟩, rfl⟩

lemma brN_neg (O u v : Pt) : Blind.brN O (-u) v = Blind.cv .hyp O u v := by
  ext X; simp only [Blind.cv, Blind.brN, Blind.Q, Set.mem_ofPred_eq]; constructor
  · rintro ⟨s, t, h, hs, rfl⟩
    exact ⟨-s, t, ⟨by linear_combination h, by linarith⟩, at_neg O u v s t⟩
  · rintro ⟨s, t, ⟨h, hs⟩, rfl⟩
    exact ⟨-s, t, by linear_combination h, by linarith, by rw [at_neg, neg_neg]⟩

end Rf

lemma rat15 {A D B Γ : Pt} (hΓB : Γ ≠ B) (hDB : D ≠ B) :
    dist A Γ / dist Γ B = dist A D / dist D B ↔ dist A Γ * dist D B = dist Γ B * dist A D := by
  rw [div_eq_div_iff (dist_ne_zero.2 hΓB) (dist_ne_zero.2 hDB)]
  constructor <;> intro h <;> linear_combination h

/-- From a point inside an angle of the asymptotes and between the sections, a tangent to the section `x > 0`
forces the point into the angle containing that section. -/
lemma inangle_of {d z : Pt} (hP : Hb.Pol .hyp d z = 0) (hz : z 1 ^ 2 - z 0 ^ 2 + 1 = 0) (hz0 : 0 < z 0)
    (h2 : |d 1| < |d 0|) : |d 1| < d 0 := by
  by_contra hc
  have hd0 : d 0 < 0 := by
    rcases lt_trichotomy (d 0) 0 with h | h | h
    · exact h
    · rw [h, abs_zero] at h2; linarith [abs_nonneg (d 1)]
    · rw [abs_of_pos h] at h2; exact absurd h2 hc
  simp only [Hb.Pol] at hP
  have a1 : |z 1| < z 0 := by
    have := sq_lt_sq.1 (show z 1 ^ 2 < z 0 ^ 2 by linarith)
    rwa [abs_of_pos hz0] at this
  have a2 : |d 1| < -d 0 := by rwa [abs_of_neg hd0] at h2
  have a3 : -(d 1 * z 1) ≤ |d 1| * |z 1| := by rw [← abs_mul]; exact neg_le_abs _
  have a4 : |d 1| * |z 1| ≤ |d 1| * z 0 := mul_le_mul_of_nonneg_left a1.le (abs_nonneg _)
  have a5 : |d 1| * z 0 < -d 0 * z 0 := mul_lt_mul_of_pos_right a2 hz0
  linarith

theorem c40_equiv : OldestOpen.Listed.r3u21.c40 ↔ Blind.c40 := by
  constructor
  · intro hm
    have key : ∀ O u v D Z A B Γ, Z ∈ Blind.cv .hyp O u v → Blind.InAng2 O u v D → Blind.Set15 O u v D Z A B Γ →
        ∃ X ∈ Blind.cv .opp O u v, X ≠ Z ∧ Blind.SameBr O u v X Z ∧ X ∈ line[ℝ, Z, Γ] ∧
          Blind.Tan .opp O u v X D := by
      intro O u v D Z A B Γ hZh hang ⟨hF, hout, hZ, hT, hA, hB, hAZ, hBZ, h1, h2, hr⟩
      obtain ⟨f, hf⟩ := co_of_fr hF O
      have hbt := (out_opp hf hF D).2 hout
      have hQ := Hb.qpos_between hbt
      have hZ' := (sec_hyp hf hF Z).2 hZh
      have hPZ := (tanN hf hF (Or.inl hZ')).1 hT
      have hang' : Hb.InAngle f D := inangle_of hPZ hZ'.1 hZ'.2 ((ang2 hf hF D).2 hang)
      rw [samebr hf hF] at hAZ hBZ
      have hA' : A ∈ Hb.Sec f .hyn := by
        rcases (sec_opp hf hF A).1 hA with h | h
        · exact absurd (mul_pos h.2 hZ'.2) hAZ
        · exact h
      have hB' : B ∈ Hb.Sec f .hyp := by
        rcases (sec_opp hf hF B).1 hB with h | h
        · exact h
        · nlinarith [show (f.symm B) 0 < 0 from h.2, show (0 : ℝ) < (f.symm Z) 0 from hZ'.2]
      have h2' := Sbtw.trans_left_right h2 h1
      obtain ⟨X, hX, hXZ, hXl, hXT⟩ := hm f D Z A B Γ hbt hang' (Hb.touch_of_polar hZ' hPZ hQ) hA' hB' h1 h2'
        ((rat15 h2'.ne_right.symm h1.ne_right).2 hr)
      refine ⟨X, (sec_opp hf hF X).2 (Or.inl hX), hXZ, by rw [samebr hf hF]; exact mul_pos hX.2 hZ'.2,
        ln_iff.2 hXl, (tanN hf hF (Or.inl hX)).2 (Hb.polar_of_touch hXT)⟩
    intro O u v D Z A B Γ hang hS
    rcases Rf.split hS.2.2.1 with hZh | hZn
    · exact key O u v D Z A B Γ hZh hang hS
    · obtain ⟨hF, hout, hZ, hT, hA, hB, hAZ, hBZ, h1, h2, hr⟩ := hS
      obtain ⟨X, hX, hXZ, hsb, hXl, hXT⟩ := key O (-u) v D Z A B Γ (by rw [Rf.hyp_neg]; exact hZn)
        (by rwa [Rf.ang2_neg]) ⟨Rf.fr_neg hF, Rf.out_neg.2 hout, by rw [Rf.opp_neg]; exact hZ, Rf.tan_neg.2 hT,
          by rw [Rf.opp_neg]; exact hA, by rw [Rf.opp_neg]; exact hB, by rwa [Rf.sb_neg], by rwa [Rf.sb_neg],
          h1, h2, hr⟩
      exact ⟨X, by rw [← Rf.opp_neg]; exact hX, hXZ, Rf.sb_neg.1 hsb, hXl, Rf.tan_neg.1 hXT⟩
  · intro hb f D B C E F hbt hang hT hC hE h1 h2 hr
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQ := Hb.qpos_between hbt
    have hB := hT.1
    have h2' := Sbtw.trans_expand_right h1 h2
    obtain ⟨X, hX, hXB, hsb, hXl, hXT⟩ := hb O u v D B C E F
      ((ang2 hf hF D).1 (lt_of_lt_of_le hang (le_abs_self _)))
      ⟨hF, (out_opp hf hF D).1 hbt, (sec_opp hf hF B).2 (Or.inl hB), (tanN hf hF (Or.inl hB)).2 (Hb.polar_of_touch hT),
        (sec_opp hf hF C).2 (Or.inr hC), (sec_opp hf hF E).2 (Or.inl hE),
        by rw [samebr hf hF]; nlinarith [show (f.symm C) 0 < 0 from hC.2, show (0 : ℝ) < (f.symm B) 0 from hB.2],
        by rw [samebr hf hF]; exact mul_pos hE.2 hB.2, h1, h2', (rat15 h2.ne_right.symm h1.ne_right).1 hr⟩
    rw [samebr hf hF] at hsb
    have hX' : X ∈ Hb.Sec f .hyp := by
      rcases (sec_opp hf hF X).1 hX with h | h
      · exact h
      · nlinarith [show (f.symm X) 0 < 0 from h.2, show (0 : ℝ) < (f.symm B) 0 from hB.2]
    exact ⟨X, hX', hXB, ln_iff.1 hXl, Hb.touch_of_polar hX' ((tanN hf hF (Or.inl hX')).1 hXT) hQ⟩

theorem c41_equiv : OldestOpen.Listed.r3u21.c41 ↔ Blind.c41 := by
  constructor
  · intro hm
    have key : ∀ O u v D Z A B Γ, Z ∈ Blind.cv .hyp O u v → Blind.AdjAng O u v D → Blind.Set15 O u v D Z A B Γ →
        ∃ X ∈ Blind.cv .opp O u v, ¬ Blind.SameBr O u v X Z ∧ X ∈ line[ℝ, Z, Γ] ∧
          Blind.Tan .opp O u v X D := by
      intro O u v D Z A B Γ hZh hang ⟨hF, hout, hZ, hT, hA, hB, hAZ, hBZ, h1, h2, hr⟩
      obtain ⟨f, hf⟩ := co_of_fr hF O
      have hbt := (out_opp hf hF D).2 hout
      have hang' := (ang3 hf hF D).2 hang
      have hQ := Hb.qpos_adj hang'
      have hZ' := (sec_hyp hf hF Z).2 hZh
      have hPZ := (tanN hf hF (Or.inl hZ')).1 hT
      rw [samebr hf hF] at hAZ hBZ
      have hA' : A ∈ Hb.Sec f .hyn := by
        rcases (sec_opp hf hF A).1 hA with h | h
        · exact absurd (mul_pos h.2 hZ'.2) hAZ
        · exact h
      have hB' : B ∈ Hb.Sec f .hyp := by
        rcases (sec_opp hf hF B).1 hB with h | h
        · exact h
        · nlinarith [show (f.symm B) 0 < 0 from h.2, show (0 : ℝ) < (f.symm Z) 0 from hZ'.2]
      have h2' := Sbtw.trans_left_right h2 h1
      obtain ⟨X, hX, hXl, hXT⟩ := hm f D Z A B Γ hbt hang' (Hb.touch_of_polar hZ' hPZ hQ) hA' hB' h1 h2'
        ((rat15 h2'.ne_right.symm h1.ne_right).2 hr)
      refine ⟨X, (sec_opp hf hF X).2 (Or.inr hX), ?_, ln_iff.2 hXl, (tanN hf hF (Or.inr hX)).2 (polN hXT)⟩
      rw [samebr hf hF]
      nlinarith [show (f.symm X) 0 < 0 from hX.2, show (0 : ℝ) < (f.symm Z) 0 from hZ'.2]
    intro O u v D Z A B Γ hang hS
    rcases Rf.split hS.2.2.1 with hZh | hZn
    · exact key O u v D Z A B Γ hZh hang hS
    · obtain ⟨hF, hout, hZ, hT, hA, hB, hAZ, hBZ, h1, h2, hr⟩ := hS
      obtain ⟨X, hX, hsb, hXl, hXT⟩ := key O (-u) v D Z A B Γ (by rw [Rf.hyp_neg]; exact hZn)
        (by rwa [Rf.adj_neg]) ⟨Rf.fr_neg hF, Rf.out_neg.2 hout, by rw [Rf.opp_neg]; exact hZ, Rf.tan_neg.2 hT,
          by rw [Rf.opp_neg]; exact hA, by rw [Rf.opp_neg]; exact hB, by rwa [Rf.sb_neg], by rwa [Rf.sb_neg],
          h1, h2, hr⟩
      exact ⟨X, by rw [← Rf.opp_neg]; exact hX, fun h => hsb (Rf.sb_neg.2 h), hXl, Rf.tan_neg.1 hXT⟩
  · intro hb f D B C E F hbt hang hT hC hE h1 h2 hr
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQ := Hb.qpos_adj hang
    have hB := hT.1
    have h2' := Sbtw.trans_expand_right h1 h2
    obtain ⟨X, hX, hsb, hXl, hXT⟩ := hb O u v D B C E F ((ang3 hf hF D).1 hang)
      ⟨hF, (out_opp hf hF D).1 hbt, (sec_opp hf hF B).2 (Or.inl hB), (tanN hf hF (Or.inl hB)).2 (Hb.polar_of_touch hT),
        (sec_opp hf hF C).2 (Or.inr hC), (sec_opp hf hF E).2 (Or.inl hE),
        by rw [samebr hf hF]; nlinarith [show (f.symm C) 0 < 0 from hC.2, show (0 : ℝ) < (f.symm B) 0 from hB.2],
        by rw [samebr hf hF]; exact mul_pos hE.2 hB.2, h1, h2', (rat15 h2.ne_right.symm h1.ne_right).1 hr⟩
    rw [samebr hf hF] at hsb
    have hX' : X ∈ Hb.Sec f .hyn := by
      rcases (sec_opp hf hF X).1 hX with h | h
      · exact absurd (mul_pos h.2 hB.2) hsb
      · exact h
    exact ⟨X, hX', ln_iff.1 hXl, touchN hX' ((tanN hf hF (Or.inr hX')).1 hXT) hQ⟩

theorem c42_equiv : OldestOpen.Listed.r3u21.c42 ↔ Blind.c42 := by
  constructor
  · intro hm
    have key : ∀ O u v D Z A B Γ σ, Z ∈ Blind.cv .hyp O u v → Blind.OnAsym O u v σ D →
        Blind.Set15 O u v D Z A B Γ → Blind.Par Γ Z (u + σ • v) := by
      intro O u v D Z A B Γ σ hZh hD ⟨hF, hout, hZ, hT, hA, hB, hAZ, hBZ, h1, h2, hr⟩
      obtain ⟨f, hf⟩ := co_of_fr hF O
      have hbt := (out_opp hf hF D).2 hout
      obtain ⟨hσ, hD', -⟩ := (onasym hf hF σ D).1 hD
      have hQ := Hb.qpos_asym hσ hD'
      have hZ' := (sec_hyp hf hF Z).2 hZh
      have hPZ := (tanN hf hF (Or.inl hZ')).1 hT
      rw [samebr hf hF] at hAZ hBZ
      have hA' : A ∈ Hb.Sec f .hyn := by
        rcases (sec_opp hf hF A).1 hA with h | h
        · exact absurd (mul_pos h.2 hZ'.2) hAZ
        · exact h
      have hB' : B ∈ Hb.Sec f .hyp := by
        rcases (sec_opp hf hF B).1 hB with h | h
        · exact h
        · nlinarith [show (f.symm B) 0 < 0 from h.2, show (0 : ℝ) < (f.symm Z) 0 from hZ'.2]
      have h2' := Sbtw.trans_left_right h2 h1
      exact ((parasym hf hF σ Z Γ).1 (hm f σ hσ D Z A B Γ hbt hD' (Hb.touch_of_polar hZ' hPZ hQ) hA' hB' h1 h2'
        ((rat15 h2'.ne_right.symm h1.ne_right).2 hr))).2
    intro O u v D Z A B Γ σ hD hS
    rcases Rf.split hS.2.2.1 with hZh | hZn
    · exact key O u v D Z A B Γ σ hZh hD hS
    · obtain ⟨hF, hout, hZ, hT, hA, hB, hAZ, hBZ, h1, h2, hr⟩ := hS
      have := key O (-u) v D Z A B Γ (-σ) (by rw [Rf.hyp_neg]; exact hZn) (by rw [Rf.onasym_neg, neg_neg]; exact hD)
        ⟨Rf.fr_neg hF, Rf.out_neg.2 hout, by rw [Rf.opp_neg]; exact hZ, Rf.tan_neg.2 hT,
          by rw [Rf.opp_neg]; exact hA, by rw [Rf.opp_neg]; exact hB, by rwa [Rf.sb_neg], by rwa [Rf.sb_neg],
          h1, h2, hr⟩
      rw [Rf.par_neg, neg_neg] at this; exact this
  · intro hb f σ hσ D B C E F hbt hD hT hC hE h1 h2 hr
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQ := Hb.qpos_asym hσ hD
    have hB := hT.1
    obtain ⟨hPF, hQF, -, -⟩ := Hb.secant_out hC.1 hC.2 hE.1 hE.2 h1 h2 hr hQ
    have hne : B ≠ F := by intro h; have := hT.1.1; rw [h] at this; linarith
    have h2' := Sbtw.trans_expand_right h1 h2
    exact (parasym hf hF σ B F).2 ⟨hne, hb O u v D B C E F σ ((onasym hf hF σ D).2 ⟨hσ, hD, centre_pol hD hPF⟩)
      ⟨hF, (out_opp hf hF D).1 hbt, (sec_opp hf hF B).2 (Or.inl hB), (tanN hf hF (Or.inl hB)).2 (Hb.polar_of_touch hT),
        (sec_opp hf hF C).2 (Or.inr hC), (sec_opp hf hF E).2 (Or.inl hE),
        by rw [samebr hf hF]; nlinarith [show (f.symm C) 0 < 0 from hC.2, show (0 : ℝ) < (f.symm B) 0 from hB.2],
        by rw [samebr hf hF]; exact mul_pos hE.2 hB.2, h1, h2', (rat15 h2.ne_right.symm h1.ne_right).1 hr⟩⟩

lemma line_sbtw {C D E X : Pt} (h : Sbtw ℝ C D E) : X ∈ Hb.Ln C E ↔ X ∈ Hb.Ln D E := by
  obtain ⟨a, ha0, ha1, rfl⟩ := Hb.sbtw_param h
  have h1a : (1 - a) ≠ 0 := by linarith
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t - a) / (1 - a), ?_⟩
    have : (t - a) / (1 - a) * (1 - a) = t - a := div_mul_cancel₀ _ h1a
    calc C + t • (E - C) = C + a • (E - C) + ((t - a) / (1 - a) * (1 - a)) • (E - C) := by rw [this]; module
      _ = _ := by module
  · rintro ⟨t, rfl⟩
    exact ⟨a + t * (1 - a), by module⟩

theorem c44_equiv : OldestOpen.Listed.r3u21.c44 ↔ Blind.c44 := by
  constructor
  · intro hm
    have key : ∀ O u v D A B Γ' Θ K H, B ∈ Blind.cv .hyp O u v → Blind.AdjAng O u v D →
        Blind.Set18 O u v D A B Γ' Θ K H →
        Blind.Two .opp O u v D K H (Blind.cv .hyp O u v) (Blind.brN O u v) := by
      intro O u v D A B Γ' Θ K H hBh hang ⟨hF, hout, hA, hB, hΓ, hΘ, hAΓ, hBΘ, hAB, h1, h2, hnot, h3, hr3, h4, hr4⟩
      obtain ⟨f, hf⟩ := co_of_fr hF O
      have hbt := (out_opp hf hF D).2 hout
      have hang' := (ang3 hf hF D).2 hang
      have hQ := Hb.qpos_adj hang'
      have hB' := (sec_hyp hf hF B).2 hBh
      rw [samebr hf hF] at hAΓ hBΘ hAB
      have hA' : A ∈ Hb.Sec f .hyn := by
        rcases (sec_opp hf hF A).1 hA with h | h
        · exact absurd (mul_pos h.2 hB'.2) hAB
        · exact h
      have hΓ' : Γ' ∈ Hb.Sec f .hyn := by
        rcases (sec_opp hf hF Γ').1 hΓ with h | h
        · nlinarith [show (f.symm A) 0 < 0 from hA'.2, show (0 : ℝ) < (f.symm Γ') 0 from h.2]
        · exact h
      have hΘ' : Θ ∈ Hb.Sec f .hyp := by
        rcases (sec_opp hf hF Θ).1 hΘ with h | h
        · exact h
        · nlinarith [show (f.symm Θ) 0 < 0 from h.2, show (0 : ℝ) < (f.symm B) 0 from hB'.2]
      have h3' := Sbtw.trans_left_right h3 h1
      have h4' := Sbtw.trans_left_right h4 h2
      obtain ⟨X, Y, hX, hY, hXl, hYl, hXT, hYT⟩ := hm f D A B K Γ' Θ H hbt hang' hA' hB' hΓ' hΘ'
        (fun h => hnot (ln_iff.2 ((line_sbtw h1).2 h))) h1 h3' ((rat15 h3'.ne_right.symm h1.ne_right).2 hr3)
        h2 h4' ((rat15 h4'.ne_right.symm h2.ne_right).2 hr4)
      refine ⟨X, (sec_hyp hf hF X).1 hX, Y, (sec_hyn hf hF Y).1 hY, ?_, ln_iff.2 hXl, ln_iff.2 hYl,
        (tanN hf hF (Or.inl hX)).2 (Hb.polar_of_touch hXT), (tanN hf hF (Or.inr hY)).2 (polN hYT)⟩
      rintro rfl; linarith [show (0 : ℝ) < (f.symm X) 0 from hX.2, show (f.symm X) 0 < 0 from hY.2]
    intro O u v D A B Γ' Θ K H hang hS
    rcases Rf.split hS.2.2.2.1 with hBh | hBn
    · exact key O u v D A B Γ' Θ K H hBh hang hS
    · obtain ⟨hF, hout, hA, hB, hΓ, hΘ, hAΓ, hBΘ, hAB, h1, h2, hnot, h3, hr3, h4, hr4⟩ := hS
      obtain ⟨X, hX, Y, hY, hne, hXl, hYl, hXT, hYT⟩ := key O (-u) v D A B Γ' Θ K H (by rw [Rf.hyp_neg]; exact hBn)
        (by rwa [Rf.adj_neg]) ⟨Rf.fr_neg hF, Rf.out_neg.2 hout, by rw [Rf.opp_neg]; exact hA,
          by rw [Rf.opp_neg]; exact hB, by rw [Rf.opp_neg]; exact hΓ, by rw [Rf.opp_neg]; exact hΘ,
          by rwa [Rf.sb_neg], by rwa [Rf.sb_neg], by rwa [Rf.sb_neg], h1, h2, hnot, h3, hr3, h4, hr4⟩
      rw [Rf.hyp_neg] at hX
      rw [Rf.brN_neg] at hY
      exact ⟨Y, hY, X, hX, hne.symm, hYl, hXl, Rf.tan_neg.1 hYT, Rf.tan_neg.1 hXT⟩
  · intro hb f D C E F C' E' F' hbt hang hC hE hC' hE' hnot h1 h2 hr h1' h2' hr'
    obtain ⟨O, u, v, hF, hf⟩ := co_f f
    have hQ := Hb.qpos_adj hang
    have h2e := Sbtw.trans_expand_right h1 h2
    have h2e' := Sbtw.trans_expand_right h1' h2'
    obtain ⟨X, hX, Y, hY, -, hXl, hYl, hXT, hYT⟩ := hb O u v D C E C' E' F F' ((ang3 hf hF D).1 hang)
      ⟨hF, (out_opp hf hF D).1 hbt, (sec_opp hf hF C).2 (Or.inr hC), (sec_opp hf hF E).2 (Or.inl hE),
        (sec_opp hf hF C').2 (Or.inr hC'), (sec_opp hf hF E').2 (Or.inl hE'),
        by rw [samebr hf hF]; exact mul_pos_of_neg_of_neg hC.2 hC'.2, by rw [samebr hf hF]; exact mul_pos hE.2 hE'.2,
        by rw [samebr hf hF]; nlinarith [show (f.symm C) 0 < 0 from hC.2, show (0 : ℝ) < (f.symm E) 0 from hE.2],
        h1, h1', fun h => hnot ((line_sbtw h1).1 (ln_iff.1 h)), h2e, (rat15 h2.ne_right.symm h1.ne_right).1 hr,
        h2e', (rat15 h2'.ne_right.symm h1'.ne_right).1 hr'⟩
    have hX' := (sec_hyp hf hF X).2 hX
    have hY' := (sec_hyn hf hF Y).2 hY
    exact ⟨X, Y, hX', hY', ln_iff.1 hXl, ln_iff.1 hYl,
      Hb.touch_of_polar hX' ((tanN hf hF (Or.inl hX')).1 hXT) hQ, touchN hY' ((tanN hf hF (Or.inr hY')).1 hYT) hQ⟩

/-! ### III.36 (`c05`) -/

lemma tan_from_u {O u v X : Pt} (hF : Ha.Frame u v) {c : ℝ} (hX : X ∈ Ha.hyp O u v)
    (hT : Ha.Touches (Ha.hyp O u v) (Ha.hypIn O u v) X (O + c • u)) : X = O + (c / 2) • u + (2 / c) • v := by
  obtain ⟨x, y, hx, hxy, rfl⟩ := id hX
  obtain ⟨-, r, hr⟩ := (H3.touch_hv hF (Or.inl ⟨rfl, rfl⟩) rfl hxy hX).1 hT
  have := Ha.fr_eq hF ((show O + c • u + (0 : ℝ) • v = O + c • u by simp).trans
    (hr.trans (show O + x • u + y • v + r • (x • u - y • v) = O + (x + r * x) • u + (y - r * y) • v by module)))
  have hy : 0 < y := by nlinarith
  have r1 : 1 - r = 0 := (mul_eq_zero.1 (show y * (1 - r) = 0 by linear_combination -this.2)).resolve_left hy.ne'
  have hr1 : r = 1 := by linarith
  rw [hr1] at this
  have hc : c = 2 * x := by linarith [this.1]
  subst hc
  have e1 : 2 * x / 2 = x := by ring
  have e2 : 2 / (2 * x) = y := by
    rw [div_eq_iff (mul_pos two_pos hx).ne']; linear_combination -2 * hxy
  rw [e1, e2]

lemma three_roots {a b c s1 s2 s3 : ℝ} (hab : a * b ≠ 0) (h1 : (c + s1 * a) * (s1 * b) = 1)
    (h2 : (c + s2 * a) * (s2 * b) = 1) (h3 : (c + s3 * a) * (s3 * b) = 1) (n12 : s1 ≠ s2) (n13 : s1 ≠ s3) :
    s2 = s3 := by
  have e12 : (s1 - s2) * (a * b * (s1 + s2) + c * b) = 0 := by linear_combination h1 - h2
  have e13 : (s1 - s3) * (a * b * (s1 + s3) + c * b) = 0 := by linear_combination h1 - h3
  have f12 := (mul_eq_zero.1 e12).resolve_left (sub_ne_zero.2 n12)
  have f13 := (mul_eq_zero.1 e13).resolve_left (sub_ne_zero.2 n13)
  have : a * b * (s2 - s3) = 0 := by linear_combination f12 - f13
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hab)

lemma c05_mb (hm : OldestOpen.Listed.r3u21.c05) {O u v w w' : Pt} (hFr : Ha.Frame u v)
    (hw : w = u ∧ w' = v ∨ w = v ∧ w' = u) {c : ℝ} {B A wd : Pt}
    (hB : B ∈ Ha.hyp O u v) (hTB : Ha.Touches (Ha.hyp O u v) (Ha.hypIn O u v) B (O + c • w))
    (hA : A ∈ Ha.hyp O u v) (hAB : A ≠ B) {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ : A - (O + c • w) = ρ • wd)
    (hnw : ∀ k : ℝ, wd ≠ k • w) (hnw' : ∀ k : ℝ, wd ≠ k • w')
    (huniq : ∀ Y ∈ Ha.hyp O u v, (∃ r : ℝ, Y - (O + c • w) = r • wd) → Y = A) :
    ∃ A' ∈ Ha.hypOpp O u v, (∃ r : ℝ, A' - (O + c • w) = r • wd) ∧
      ∀ Δ : Pt, (∃ r : ℝ, Δ - (O + c • w) = r • wd) → (∃ r : ℝ, Δ = B + r • w) →
        dist A' Δ * dist (O + c • w) A = dist A Δ * dist A' (O + c • w) := by
  have hw0 : w ≠ 0 := by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [Ha.fr_g hFr, Ha.fr_h hFr]
  have hfr : Ha.Frame w wd := by
    rw [Ha.Frame, LinearIndependent.pair_iff]
    intro s t h
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero] at h
      exact ⟨(smul_eq_zero.1 h).resolve_right hw0, rfl⟩
    · exfalso
      apply hnw (-s / t)
      have h' : t • wd = (-s) • w := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h
      calc wd = t⁻¹ • (t • wd) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = (-s / t) • w := by rw [h', smul_smul]; congr 1; field_simp
  have hnot : ∀ k : ℝ, A - (O + c • w) ≠ k • w' := by
    intro k hk
    apply hnw' (k / ρ)
    calc wd = ρ⁻¹ • (ρ • wd) := by rw [smul_smul, inv_mul_cancel₀ hρ0, one_smul]
      _ = (k / ρ) • w' := by rw [← hρ, hk, smul_smul]; congr 1; field_simp
  have huniq' : ∀ X ∈ Ha.hyp O u v, (∃ s : ℝ, X = O + c • w + s • (A - (O + c • w))) → X = A := by
    rintro X hX ⟨s, rfl⟩
    exact huniq _ hX ⟨s * ρ, by rw [hρ]; module⟩
  have line : ∀ Δ : Pt, (∃ r : ℝ, Δ - (O + c • w) = r • wd) →
      ∃ s : ℝ, Δ = O + c • w + s • (A - (O + c • w)) := by
    rintro Δ ⟨r, hr⟩
    refine ⟨r / ρ, ?_⟩
    rw [hρ, smul_smul, div_mul_cancel₀ _ hρ0, ← hr]; abel
  obtain ⟨α, β, hαβ⟩ := Ha.fr_span hfr B (O + c • w)
  obtain ⟨⟨A', hA', s1, hs1⟩, -⟩ := hm O u v hFr w w' hw (O + c • w) B A (B + α • w) ⟨c, rfl⟩ hTB hA hAB hnot huniq'
    (line _ ⟨-β, by rw [hαβ]; module⟩) ⟨α, rfl⟩
  refine ⟨A', hA', ⟨s1 * ρ, by rw [hs1, add_sub_cancel_left, hρ, smul_smul]⟩, ?_⟩
  rintro Δ hΔ ⟨r2, hr2⟩
  obtain ⟨-, hall⟩ := hm O u v hFr w w' hw (O + c • w) B A Δ ⟨c, rfl⟩ hTB hA hAB hnot huniq' (line Δ hΔ) ⟨r2, hr2⟩
  have := hall A' hA' ⟨s1, hs1⟩
  rw [dist_comm Δ A] at this; exact this

lemma c05_bm (hb : Blind.c05) {O w w' : Pt} (hF : Ha.Frame w w') {c : ℝ} {P Θ Kp : Pt}
    (hT : Ha.Touches (Ha.hyp O w w') (Ha.hypIn O w w') P (O + c • w)) (hΘ : Θ ∈ Ha.hyp O w w') (hΘP : Θ ≠ P)
    (hnot : ∀ k : ℝ, Θ - (O + c • w) ≠ k • w')
    (huniq : ∀ X ∈ Ha.hyp O w w', (∃ s : ℝ, X = O + c • w + s • (Θ - (O + c • w))) → X = Θ)
    (hK1 : ∃ s : ℝ, Kp = O + c • w + s • (Θ - (O + c • w))) (hK2 : ∃ r : ℝ, Kp = P + r • w) :
    (∃ Δ ∈ Ha.hypOpp O w w', ∃ s : ℝ, Δ = O + c • w + s • (Θ - (O + c • w))) ∧
      ∀ Δ ∈ Ha.hypOpp O w w', (∃ s : ℝ, Δ = O + c • w + s • (Θ - (O + c • w))) →
        dist Δ Kp * dist (O + c • w) Θ = dist Kp Θ * dist Δ (O + c • w) := by
  have hP := hT.1
  have hc0 := H3.asym_pos_u hF hP hT
  have hΘH : Θ ≠ O + c • w := fun h => H3.asym_u_not hF (by rw [← h]; exact Ha.hyp_sub hΘ)
  obtain ⟨θ1, θ2, hθ1, hθ, eΘ⟩ := id hΘ
  have ha : θ1 - c ≠ 0 := by
    intro h
    apply hnot θ2
    rw [eΘ, show θ1 = c by linarith]; module
  have hb0 : θ2 ≠ 0 := by rintro rfl; simp at hθ
  have coords : ∀ s : ℝ, O + c • w + s • (Θ - (O + c • w)) = O + (c + s * (θ1 - c)) • w + (s * θ2) • w' := by
    intro s; rw [eΘ]; module
  have onopp : ∀ s : ℝ, O + c • w + s • (Θ - (O + c • w)) ∈ Ha.hypOpp O w w' →
      (c + s * (θ1 - c)) * (s * θ2) = 1 ∧ s ≠ 1 := by
    intro s h
    obtain ⟨x, y, hx, hxy, eX⟩ := h
    obtain ⟨rfl, rfl⟩ := Ha.fr_eq hF (eX.symm.trans (coords s))
    refine ⟨hxy, ?_⟩
    rintro rfl; linarith
  obtain ⟨A', hA', hpar, hall⟩ := hb O (w + w') (w - w') (O + c • w) P Θ (Θ - (O + c • w)) 1 (H3.fr_hv hF)
    (onasym_hv.2 (Or.inl ⟨rfl, c, hc0.ne', rfl⟩)) (by rw [← H3.hyp_eq]; exact hP)
    ((H3.T_hyp hF hP .hyp (Or.inl rfl)).1 hT).2 (sub_ne_zero.2 hΘH)
    (by
      rintro ⟨r, hr⟩
      apply H3.asym_u_not hF (c := c + 2 * r)
      rw [show O + (c + 2 * r) • w = Θ by rw [← sub_eq_zero, show Θ = O + c • w + (Θ - (O + c • w)) by abel,
        ← sub_zero (Θ - (O + c • w)), hr]; module]
      exact Ha.hyp_sub hΘ)
    (by
      rintro ⟨r, hr⟩
      exact hnot (2 * r) (by rw [← sub_zero (Θ - (O + c • w)), hr]; module))
    (by rw [← H3.hyp_eq]; exact hΘ) ⟨1, (one_smul _ _).symm⟩
    (by
      rintro Y hY ⟨r, hr⟩
      exact huniq Y (by rw [H3.hyp_eq]; exact hY) ⟨r, by rw [← hr]; abel⟩)
    (by
      intro h
      have hTΘ := (H3.T_hyp hF hΘ .hyp (Or.inl rfl)).2 ⟨hΘH, h⟩
      exact hΘP ((tan_from_u hF hΘ hTΘ).trans (tan_from_u hF hP hT).symm))
  obtain ⟨s1, hs1⟩ := hpar
  have eA' : A' = O + c • w + s1 • (Θ - (O + c • w)) := by rw [← hs1]; abel
  rw [← H3.hypOpp_eq] at hA'
  refine ⟨⟨A', hA', s1, eA'⟩, ?_⟩
  rintro Δ hΔ ⟨s, rfl⟩
  have h1 : (c + 1 * (θ1 - c)) * (1 * θ2) = 1 := by linear_combination hθ
  obtain ⟨h2, n2⟩ := onopp s1 (eA' ▸ hA')
  obtain ⟨h3, n3⟩ := onopp s hΔ
  have hss := three_roots (mul_ne_zero ha hb0) h1 h2 h3 n2.symm n3.symm
  subst hss
  rw [← eA']
  obtain ⟨r1, hr1⟩ := hK1
  have := hall Kp ⟨r1, by rw [hr1]; abel⟩ ((par_smul two_ne_zero (d1 w w')).2 hK2)
  rw [dist_comm Θ Kp] at this; exact this

theorem c05_equiv : OldestOpen.Listed.r3u21.c05 ↔ Blind.c05 := by
  constructor
  · intro hm O u' v' Γ B A wd σ hF hΓ hB hT hwd hnp1 hnp2 hA hAΓ huniq hnt
    obtain ⟨u, v, rfl, rfl, hFr⟩ := H3.pick_hv hF
    rw [← H3.hyp_eq] at hB hA
    have hnu : ∀ k : ℝ, wd ≠ k • u := fun k hk => hnp1 ⟨k / 2, by rw [hk]; module⟩
    have hnv : ∀ k : ℝ, wd ≠ k • v := fun k hk => hnp2 ⟨k / 2, by rw [hk]; module⟩
    have huniq' : ∀ Y ∈ Ha.hyp O u v, (∃ r : ℝ, Y - Γ = r • wd) → Y = A :=
      fun Y hY h => huniq Y (by rw [← H3.hyp_eq]; exact hY) h
    have hAB : A ≠ B := fun h => hnt (h ▸ hT)
    obtain ⟨ρ, hρ⟩ := hAΓ
    rcases onasym_hv.1 hΓ with ⟨rfl, c, -, rfl⟩ | ⟨rfl, c, -, rfl⟩
    · have hρ0 : ρ ≠ 0 := by
        rintro rfl; rw [zero_smul, sub_eq_zero] at hρ
        exact H3.asym_u_not hFr (hρ ▸ Ha.hyp_sub hA)
      have hTB := (H3.T_hyp hFr hB .hyp (Or.inl rfl)).2 ⟨fun h => H3.asym_u_not hFr (h ▸ Ha.hyp_sub hB), hT⟩
      obtain ⟨A', hA', hpar, hall⟩ := c05_mb hm hFr (Or.inl ⟨rfl, rfl⟩) hB hTB hA hAB hρ0 hρ hnu hnv huniq'
      exact ⟨A', by rw [← H3.hypOpp_eq]; exact hA', hpar,
        fun Δ h1 h2 => hall Δ h1 ((par_smul two_ne_zero (d1 u v)).1 h2)⟩
    · have hρ0 : ρ ≠ 0 := by
        rintro rfl; rw [zero_smul, sub_eq_zero] at hρ
        exact H3.asym_v_not hFr (hρ ▸ Ha.hyp_sub hA)
      have hTB := (H3.T_hyp hFr hB .hyp (Or.inl rfl)).2 ⟨fun h => H3.asym_v_not hFr (h ▸ Ha.hyp_sub hB), hT⟩
      obtain ⟨A', hA', hpar, hall⟩ := c05_mb hm hFr (Or.inr ⟨rfl, rfl⟩) hB hTB hA hAB hρ0 hρ hnv hnu huniq'
      exact ⟨A', by rw [← H3.hypOpp_eq]; exact hA', hpar,
        fun Δ h1 h2 => hall Δ h1 ((par_smul two_ne_zero (d2 u v)).1 h2)⟩
  · intro hb O u v hF w w' hw H P Θ Kp ⟨c, hc⟩ hT hΘ hΘP hnot huniq hK1 hK2
    subst hc
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact c05_bm hb hF hT hΘ hΘP hnot huniq hK1 hK2
    · rw [Ha.hyp_swap, Ha.hypIn_swap] at hT
      rw [Ha.hyp_swap] at hΘ huniq
      rw [Ha.hypOpp_swap]
      exact c05_bm hb (Ha.frame_swap hF) hT hΘ hΘP hnot huniq hK1 hK2

/-! ### III.37, III.38: one section cut twice -/

private lemma br_opp {O u v X₁ X₂ : Pt}
    (hX : X₁ ∈ Ha.hyp O u v ∧ X₂ ∈ Ha.hyp O u v ∨ X₁ ∈ Ha.hypOpp O u v ∧ X₂ ∈ Ha.hypOpp O u v) :
    X₁ ∈ Ha.opp O u v ∧ X₂ ∈ Ha.opp O u v := by
  rcases hX with ⟨a, b⟩ | ⟨a, b⟩
  exacts [⟨Ha.hyp_sub a, Ha.hyp_sub b⟩, ⟨Ha.hypOpp_sub a, Ha.hypOpp_sub b⟩]

theorem c06_equiv : OldestOpen.Listed.r3u21.c06 ↔ Blind.c06 := by
  constructor
  · rintro ⟨hm3, hmo⟩ k O u' v' A B E P₁ P₂ Q₀ hF hcase hA hB hAB hTA hTB h1 h2 h12 hl1 hl2 hl3
    rcases hcase with hk | ⟨rfl, hAB', hP12⟩
    · obtain ⟨K, Kin, hS3, -, -, hK, hT, hts⟩ := mdl_of k O u' v' hF hk
      rw [← hK] at hA hB h1 h2
      have nA : A ≠ E := fun h => hAB (hts B hB A hA (h ▸ hTB))
      have nB : B ≠ E := fun h => hAB (hts A hA B hB (h ▸ hTA)).symm
      exact hm3 K Kin hS3 A B E P₁ P₂ Q₀ hAB ((hT A hA E).2 ⟨nA, hTA⟩) ((hT B hB E).2 ⟨nB, hTB⟩) h1 h2 h12
        (ln_iff.1 hl1) (ln_iff.1 hl2) (ln_iff.1 hl3)
    · obtain ⟨u, v, rfl, rfl, hFr⟩ := H3.pick_hv hF
      rw [← H3.mem_opp] at hA hB h1 h2
      have tA := (H3.T_opp hFr hA).2 ⟨H3.ne_contact2 hFr hA hB hAB hTB, hTA⟩
      have tB := (H3.T_opp hFr hB).2 ⟨H3.ne_contact2 hFr hB hA (Ne.symm hAB) hTA, hTB⟩
      have hX := (H3.sb hFr h1 h2).1 hP12
      rcases H3.split hFr hA hB hAB' with ⟨hA', hB'⟩ | ⟨hA', hB'⟩
      · exact hmo O u v hFr A B E P₁ P₂ Q₀ hA' hB' tA tB hX h12 (ln_iff.1 hl1) (ln_iff.1 hl2) (ln_iff.1 hl3)
      · exact hmo O u v hFr B A E P₁ P₂ Q₀ hB' hA' tB tA hX h12 (ln_iff.1 hl1) (ln_iff.1 hl2)
          (ln_iff.1 (ln_comm.1 hl3))
  · intro hb
    refine ⟨?_, ?_⟩
    · intro K Kin hS3 P Q Δ X₁ X₂ H hPQ hTP hTQ h1 h2 h12 hl1 hl2 hl3
      obtain ⟨k, O, u, v, hF, hk, hK, hT, -⟩ := sec3_mdl hS3
      have hP := hTP.1
      have hQ := hTQ.1
      exact hb k O u v P Q Δ X₁ X₂ H hF (Or.inl hk) (hK ▸ hP) (hK ▸ hQ) hPQ ((hT P hP Δ).1 hTP).2
        ((hT Q hQ Δ).1 hTQ).2 (hK ▸ h1) (hK ▸ h2) h12 (ln_iff.2 hl1) (ln_iff.2 hl2) (ln_iff.2 hl3)
    · intro O u v hF P Q Δ X₁ X₂ H hP hQ hTP hTQ hX h12 hl1 hl2 hl3
      have hP' := Ha.hyp_sub hP
      have hQ' := Ha.hypOpp_sub hQ
      obtain ⟨h1, h2⟩ := br_opp hX
      have hPQ : P ≠ Q := by rintro rfl; exact Ha.hyp_hypOpp hF hP hQ
      exact hb .opp O (u + v) (u - v) P Q Δ X₁ X₂ H (H3.fr_hv hF)
        (Or.inr ⟨rfl, (H3.nsb hF hP hQ).1, (H3.sb hF h1 h2).2 hX⟩) ((H3.mem_opp P).1 hP') ((H3.mem_opp Q).1 hQ')
        hPQ ((H3.T_opp hF hP').1 hTP).2 ((H3.T_opp hF hQ').1 hTQ).2 ((H3.mem_opp _).1 h1)
        ((H3.mem_opp _).1 h2) h12 (ln_iff.2 hl1) (ln_iff.2 hl2) (ln_iff.2 hl3)

theorem c07_equiv : OldestOpen.Listed.r3u21.c07 ↔ Blind.c07 := by
  constructor
  · rintro ⟨hm3, hmo⟩ k O u' v' A B E P₁ P₂ R hF hcase hA hB hAB hTA hTB h1 h2 h12 hl1 hl2 hR
    obtain ⟨r, hr⟩ := par_ln.1 hR
    rcases hcase with hk | ⟨rfl, hAB', hP12⟩
    · obtain ⟨K, Kin, hS3, -, -, hK, hT, hts⟩ := mdl_of k O u' v' hF hk
      rw [← hK] at hA hB h1 h2
      have nA : A ≠ E := fun h => hAB (hts B hB A hA (h ▸ hTB))
      have nB : B ≠ E := fun h => hAB (hts A hA B hB (h ▸ hTA)).symm
      exact hm3 K Kin hS3 A B E P₁ P₂ R hAB ((hT A hA E).2 ⟨nA, hTA⟩) ((hT B hB E).2 ⟨nB, hTB⟩) h1 h2 h12
        (ln_iff.1 hl1) (ln_iff.1 hl2) ⟨r, hr⟩
    · obtain ⟨u, v, rfl, rfl, hFr⟩ := H3.pick_hv hF
      rw [← H3.mem_opp] at hA hB h1 h2
      have tA := (H3.T_opp hFr hA).2 ⟨H3.ne_contact2 hFr hA hB hAB hTB, hTA⟩
      have tB := (H3.T_opp hFr hB).2 ⟨H3.ne_contact2 hFr hB hA (Ne.symm hAB) hTA, hTB⟩
      have hX := (H3.sb hFr h1 h2).1 hP12
      rcases H3.split hFr hA hB hAB' with ⟨hA', hB'⟩ | ⟨hA', hB'⟩
      · exact hmo O u v hFr A B E P₁ P₂ R hA' hB' tA tB hX h12 (ln_iff.1 hl1) (ln_iff.1 hl2) ⟨r, hr⟩
      · rw [midpoint_comm] at hl1 hl2 ⊢
        exact hmo O u v hFr B A E P₁ P₂ R hB' hA' tB tA hX h12 (ln_iff.1 hl1) (ln_iff.1 hl2)
          ⟨-r, by rw [hr]; module⟩
  · intro hb
    refine ⟨?_, ?_⟩
    · intro K Kin hS3 P Q Δ X₁ X₂ Z hPQ hTP hTQ h1 h2 h12 hl1 hl2 hl3
      obtain ⟨k, O, u, v, hF, hk, hK, hT, -⟩ := sec3_mdl hS3
      have hP := hTP.1
      have hQ := hTQ.1
      exact hb k O u v P Q Δ X₁ X₂ Z hF (Or.inl hk) (hK ▸ hP) (hK ▸ hQ) hPQ ((hT P hP Δ).1 hTP).2
        ((hT Q hQ Δ).1 hTQ).2 (hK ▸ h1) (hK ▸ h2) h12 (ln_iff.2 hl1) (ln_iff.2 hl2) (par_ln.2 hl3)
    · intro O u v hF P Q Δ X₁ X₂ Z hP hQ hTP hTQ hX h12 hl1 hl2 hl3
      have hP' := Ha.hyp_sub hP
      have hQ' := Ha.hypOpp_sub hQ
      obtain ⟨h1, h2⟩ := br_opp hX
      have hPQ : P ≠ Q := by rintro rfl; exact Ha.hyp_hypOpp hF hP hQ
      exact hb .opp O (u + v) (u - v) P Q Δ X₁ X₂ Z (H3.fr_hv hF)
        (Or.inr ⟨rfl, (H3.nsb hF hP hQ).1, (H3.sb hF h1 h2).2 hX⟩) ((H3.mem_opp P).1 hP') ((H3.mem_opp Q).1 hQ')
        hPQ ((H3.T_opp hF hP').1 hTP).2 ((H3.T_opp hF hQ').1 hTQ).2 ((H3.mem_opp _).1 h1)
        ((H3.mem_opp _).1 h2) h12 (ln_iff.2 hl1) (ln_iff.2 hl2) (par_ln.2 hl3)

end OldestOpen.Fidelity.r3u21
