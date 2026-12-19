import OldestOpen.Listed.r4u04a
import OldestOpen.Listed.r4u04b
import OldestOpen.Fidelity.r4u04Blind

/-! Fidelity check for unit r4u04: main statements versus blind statements.

The main half b writes a configuration as `M Z G H` with `Setup` and parameters (`Z`, `Γ` at parameter 1); the
blind file writes it as a `Cfg` (`Γ = M + g u`, `Z = M + z v`). The bridge below carries one to the other: a `Cfg`
gives a `Setup` at parameters `b / z`, `a / g`, and a `Setup` gives the `Cfg` `toCfg h` with `g = z = 1`. -/

noncomputable section

namespace OldestOpen.Fidelity.r4u04

open OldestOpen.Euclid OldestOpen.Listed.r4u04

/-! ### Coordinates along two independent directions -/

lemma pt_ne {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {x y : ℝ} :
    M + x • u ≠ M + y • v ↔ (x ≠ 0 ∨ y ≠ 0) := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    apply h
    rw [h'.1, h'.2, zero_smul, zero_smul]
  · intro h he
    have e1 : x • u = y • v := add_left_cancel he
    have e : x • u + (-y) • v = 0 := by rw [e1, neg_smul, add_neg_cancel]
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli _ _ e
    rcases h with h | h
    · exact h h1
    · exact h (by linarith)

lemma memL {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {α β x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    M + α • u + β • v ∈ line[ℝ, M + x • u, M + y • v] ↔ α * y + β * x = x * y := by
  have hp := LinearIndependent.pair_iff.1 hli
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨c, hc⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hc
    have e : (x - c * x - α) • u + (c * y - β) • v =
        c • (M + y • v - (M + x • u)) + (M + x • u) - (M + α • u + β • v) := by module
    rw [hc, sub_self] at e
    obtain ⟨h1, h2⟩ := hp _ _ e
    linear_combination (-y) * h1 - x * h2
  · intro h
    by_cases hx : x = 0
    · have hy : y ≠ 0 := hxy.resolve_left (not_not.2 hx)
      subst hx
      have hα : α = 0 := by
        have h' : α * y = 0 := by linear_combination h
        exact (mul_eq_zero.1 h').resolve_right hy
      refine ⟨β / y, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hα]
      calc (β / y) • (M + y • v - (M + (0:ℝ) • u)) + (M + (0:ℝ) • u)
          = M + (0:ℝ) • u + (β / y * y) • v := by module
        _ = M + (0:ℝ) • u + β • v := by rw [div_mul_cancel₀ β hy]
    · refine ⟨1 - α / x, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      have h1 : x - (1 - α / x) * x = α := by rw [sub_mul, one_mul, div_mul_cancel₀ α hx]; ring
      have h3 : α / x * y = y - β := by
        rw [div_mul_eq_mul_div, div_eq_iff hx]; linear_combination h
      have h2 : (1 - α / x) * y = β := by rw [sub_mul, one_mul, h3]; ring
      calc (1 - α / x) • (M + y • v - (M + x • u)) + (M + x • u)
          = M + (x - (1 - α / x) * x) • u + ((1 - α / x) * y) • v := by module
        _ = M + α • u + β • v := by rw [h1, h2]

lemma colL {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {α β x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    Collinear ℝ ({M + α • u + β • v, M + x • u, M + y • v} : Set Pt) ↔ α * y + β * x = x * y := by
  rw [← memL hli hxy]
  constructor
  · intro h
    exact h.mem_affineSpan_of_mem_of_ne (p₁ := M + x • u) (p₂ := M + y • v) (p₃ := M + α • u + β • v)
      (by simp) (by simp) (by simp) ((pt_ne hli).2 hxy)
  · intro h
    exact collinear_insert_of_mem_affineSpan_pair h

lemma mdc (x : ℝ) {g : ℝ} (hg : g ≠ 0) : g * (x / g) = x := by
  rw [mul_div_assoc']; exact mul_div_cancel_left₀ x hg

lemma dmc (x : ℝ) {g : ℝ} (hg : g ≠ 0) : g * x / g = x := mul_div_cancel_left₀ x hg

/-! ### From a blind configuration to the main one -/

lemma pt_Z (c : Blind.Cfg) (k : ℝ) : Hb.pt c.M c.Zp k = c.Q (c.z * k) := by
  simp only [Hb.pt, Blind.Cfg.Zp, Blind.Cfg.Q, add_sub_cancel_left, smul_smul, mul_comm k]

lemma pt_G (c : Blind.Cfg) (l : ℝ) : Hb.pt c.M c.Gm l = c.P (c.g * l) := by
  simp only [Hb.pt, Blind.Cfg.Gm, Blind.Cfg.P, add_sub_cancel_left, smul_smul, mul_comm l]

lemma thru_iff (c : Blind.Cfg) (k l : ℝ) :
    Hb.thru c.M c.Zp c.Gm c.Hp k l ↔ c.Through (c.g * l) (c.z * k) := by
  unfold Hb.thru Blind.Cfg.Through
  rw [pt_Z, pt_G]
  unfold Blind.Cfg.P Blind.Cfg.Q Blind.Cfg.Hp
  constructor
  · rintro ⟨hne, hmem⟩
    have hxy := (pt_ne c.indep).1 (Ne.symm hne)
    refine ⟨hxy, ?_⟩
    rw [colL c.indep hxy]
    rw [Set.pair_comm] at hmem
    rwa [memL c.indep hxy] at hmem
  · rintro ⟨hxy, hcol⟩
    refine ⟨Ne.symm ((pt_ne c.indep).2 hxy), ?_⟩
    rw [Set.pair_comm, memL c.indep hxy]
    rwa [colL c.indep hxy] at hcol

lemma rat_eq (c : Blind.Cfg) (k l : ℝ) : Hb.rat c.M c.Zp c.Gm k l = c.rZG (c.g * l) (c.z * k) := by
  unfold Hb.rat Blind.Cfg.rZG
  rw [pt_Z, pt_G, dist_comm (c.Q _), dist_comm (c.P _)]

lemma setup_of (c : Blind.Cfg) (hg : c.g ≠ 0) (hz : c.z ≠ 0) :
    Hb.Setup c.M c.Zp c.Gm c.Hp (c.b / c.z) (c.a / c.g) := by
  refine ⟨?_, ?_⟩
  · rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    have e : ({c.M + (0:ℝ) • c.u + (0:ℝ) • c.v, c.M + c.g • c.u, c.M + c.z • c.v} : Set Pt) =
        {c.M, c.Zp, c.Gm} := by
      simp only [zero_smul, add_zero, Blind.Cfg.Zp, Blind.Cfg.Gm, Blind.Cfg.P, Blind.Cfg.Q]
      rw [Set.pair_comm]
    rw [← e, colL c.indep (Or.inl hg)] at hcol
    exact mul_ne_zero hg hz (by linear_combination -hcol)
  · show c.M + c.a • c.u + c.b • c.v =
      c.M + (c.b / c.z) • (c.M + c.z • c.v - c.M) + (c.a / c.g) • (c.M + c.g • c.u - c.M)
    rw [add_sub_cancel_left, add_sub_cancel_left, smul_smul, smul_smul, div_mul_cancel₀ _ hz,
      div_mul_cancel₀ _ hg]
    abel

lemma data_eq (c : Blind.Cfg) (N₁ N₂ O₁ O₂ : Pt) :
    Hb.data c.M c.Zp c.Gm c.Hp N₁ N₂ O₁ O₂ = c.data N₁ N₂ O₁ O₂ := by
  unfold Hb.data Blind.Cfg.data
  rw [Set.insert_comm c.Zp c.Gm]

/-! ### From a main configuration to a blind one -/

lemma li_of_setup {M Z G H : Pt} {a b : ℝ} (h : Hb.Setup M Z G H a b) :
    LinearIndependent ℝ ![G - M, Z - M] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_contra hne
  apply affineIndependent_iff_not_collinear_set.1 h.1
  rw [collinear_iff_of_mem (p₀ := M) (by simp)]
  by_cases hs : s = 0
  · have ht : t ≠ 0 := fun ht => hne ⟨hs, ht⟩
    rw [hs, zero_smul, zero_add] at hst
    have hZ : Z = M := sub_eq_zero.1 ((smul_eq_zero.1 hst).resolve_left ht)
    refine ⟨G - M, fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp <;> rw [hp]
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [hZ]⟩
    · exact ⟨1, by simp⟩
  · refine ⟨Z - M, fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp <;> rw [hp]
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · have hG : s • (G - M) = -(t • (Z - M)) := eq_neg_of_add_eq_zero_left hst
      refine ⟨-t / s, ?_⟩
      have : G - M = (-t / s) • (Z - M) := by
        calc G - M = s⁻¹ • (s • (G - M)) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
          _ = (-t / s) • (Z - M) := by
            rw [hG, smul_neg, smul_smul, ← neg_smul]; congr 1; ring
      rw [vadd_eq_add, ← this]; abel

/-- The blind configuration of a main one (`g = z = 1`). -/
def toCfg {M Z G H : Pt} {a b : ℝ} (h : Hb.Setup M Z G H a b) : Blind.Cfg where
  M := M
  u := G - M
  v := Z - M
  indep := li_of_setup h
  g := 1
  z := 1
  a := b
  b := a

section mk
variable {M Z G H : Pt} {a b : ℝ} (h : Hb.Setup M Z G H a b)

lemma mk_M : (toCfg h).M = M := rfl
lemma mk_g : (toCfg h).g = 1 := rfl
lemma mk_z : (toCfg h).z = 1 := rfl
lemma mk_a : (toCfg h).a = b := rfl
lemma mk_b : (toCfg h).b = a := rfl
lemma mk_Gm : (toCfg h).Gm = G := by show M + (1:ℝ) • (G - M) = G; simp
lemma mk_Zp : (toCfg h).Zp = Z := by show M + (1:ℝ) • (Z - M) = Z; simp
lemma mk_Hp : (toCfg h).Hp = H := by
  show M + b • (G - M) + a • (Z - M) = H
  rw [h.2]; abel
lemma mk_gpos : 0 < (toCfg h).g := by rw [mk_g]; exact one_pos
lemma mk_zpos : 0 < (toCfg h).z := by rw [mk_z]; exact one_pos

lemma thru_mk (k l : ℝ) : Hb.thru M Z G H k l ↔ (toCfg h).Through l k := by
  have := thru_iff (toCfg h) k l
  simp only [mk_M, mk_Zp, mk_Gm, mk_Hp, mk_g, mk_z, one_mul] at this
  exact this

lemma rat_mk (k l : ℝ) : Hb.rat M Z G k l = (toCfg h).rZG l k := by
  have := rat_eq (toCfg h) k l
  simp only [mk_M, mk_Zp, mk_Gm, mk_g, mk_z, one_mul] at this
  exact this

lemma data_mk (P₁ P₂ Q₁ Q₂ : Pt) : Hb.data M Z G H P₁ P₂ Q₁ Q₂ = (toCfg h).data P₁ P₂ Q₁ Q₂ := by
  have := data_eq (toCfg h) P₁ P₂ Q₁ Q₂
  simp only [mk_M, mk_Zp, mk_Gm, mk_Hp] at this
  exact this

end mk

/-! ### Transfer of the analysis, the determination and the composition -/

/-- A locus and a case of the blind file match a locus and a case of the main file. -/
structure Match (Lb : Blind.Cfg → Prop) (Lm : ℝ → ℝ → Prop) (m : Blind.Mode)
    (R : ℝ → ℝ → ℝ → ℝ → Prop) : Prop where
  hL : ∀ c : Blind.Cfg, Lb c ↔ 0 < c.g ∧ 0 < c.z ∧ Lm (c.b / c.z) (c.a / c.g)
  hR : ∀ c : Blind.Cfg, Lb c → ∀ x y, c.Through x y →
    (m c x y ↔ R (c.b / c.z) (c.a / c.g) (y / c.z) (x / c.g))

section transfer
variable {Lb : Blind.Cfg → Prop} {Lm : ℝ → ℝ → Prop} {m : Blind.Mode} {R : ℝ → ℝ → ℝ → ℝ → Prop}

lemma Match.L_mk (hM : Match Lb Lm m R) {M Z G H : Pt} {a b : ℝ} (h : Hb.Setup M Z G H a b) :
    Lb (toCfg h) ↔ Lm a b := by
  rw [hM.hL]; simp [mk_g, mk_z, mk_a, mk_b]

lemma Match.R_mk (hM : Match Lb Lm m R) {M Z G H : Pt} {a b : ℝ} (h : Hb.Setup M Z G H a b)
    (hl : Lm a b) (x y : ℝ) (hT : (toCfg h).Through x y) : m (toCfg h) x y ↔ R a b y x := by
  rw [hM.hR (toCfg h) ((hM.L_mk h).2 hl) x y hT]
  simp only [mk_a, mk_b, mk_g, mk_z, div_one]

theorem T_A (hM : Match Lb Lm m R) :
    Hb.Given Lm (fun S M Z G H a b r => Hb.analysis S M Z G H (R a b) r) ↔
      Blind.Analysis Lb m Blind.Cfg.rZG := by
  constructor
  · intro h c hc N₁ N₂ O₁ O₂ hN hO x y hs
    obtain ⟨hm, hT, hr⟩ := hs
    obtain ⟨hg, hz, hl⟩ := (hM.hL c).1 hc
    have hT' : Hb.thru c.M c.Zp c.Gm c.Hp (y / c.z) (x / c.g) := by
      rw [thru_iff, mdc _ hg.ne', mdc _ hz.ne']; exact hT
    have hr' : Hb.rat c.M c.Zp c.Gm (y / c.z) (x / c.g) = dist N₁ N₂ / dist O₁ O₂ := by
      rw [rat_eq, mdc _ hg.ne', mdc _ hz.ne']; exact hr
    have := h c.M c.Zp c.Gm c.Hp N₁ N₂ O₁ O₂ _ _ (setup_of c hg.ne' hz.ne') hl hN hO (y / c.z) (x / c.g)
      ((hM.hR c hc x y hT).1 hm) hT' hr'
    rw [data_eq, pt_Z, pt_G, mdc _ hg.ne', mdc _ hz.ne'] at this
    exact ⟨this.2, this.1⟩
  · intro h M Z G H P₁ P₂ Q₁ Q₂ a b hS hl hP hQ k l hR' hT hr
    have hT' := (thru_mk hS k l).1 hT
    have := h (toCfg hS) ((hM.L_mk hS).2 hl) P₁ P₂ Q₁ Q₂ hP hQ l k
      ⟨(hM.R_mk hS hl l k hT').2 hR', hT', by rw [← rat_mk hS]; exact hr⟩
    obtain ⟨h1, h2⟩ := this
    rw [← data_mk hS] at h1 h2
    exact ⟨h2, h1⟩

theorem T_N (hM : Match Lb Lm m R) (km : Pt → Pt → Pt → ℝ → ℝ → ℝ → Prop) (kb : Blind.Cond)
    (hk : ∀ c : Blind.Cfg, 0 < c.g → 0 < c.z → ∀ r, kb c r ↔ km c.M c.Zp c.Gm (c.b / c.z) (c.a / c.g) r) :
    (∀ (M Z G H : Pt) (a b : ℝ), Hb.Setup M Z G H a b → Lm a b → ∀ k l, R a b k l →
        Hb.thru M Z G H k l → km M Z G a b (Hb.rat M Z G k l)) ↔
      Blind.Necessary Lb m Blind.Cfg.rZG kb := by
  constructor
  · intro h c hc x y hm hT
    obtain ⟨hg, hz, hl⟩ := (hM.hL c).1 hc
    have hT' : Hb.thru c.M c.Zp c.Gm c.Hp (y / c.z) (x / c.g) := by
      rw [thru_iff, mdc _ hg.ne', mdc _ hz.ne']; exact hT
    have := h c.M c.Zp c.Gm c.Hp _ _ (setup_of c hg.ne' hz.ne') hl (y / c.z) (x / c.g)
      ((hM.hR c hc x y hT).1 hm) hT'
    rw [rat_eq, mdc _ hg.ne', mdc _ hz.ne'] at this
    exact (hk c hg hz _).2 this
  · intro h M Z G H a b hS hl k l hR' hT
    have hT' := (thru_mk hS k l).1 hT
    have := h (toCfg hS) ((hM.L_mk hS).2 hl) l k ((hM.R_mk hS hl l k hT').2 hR') hT'
    have h2 := (hk (toCfg hS) (mk_gpos hS) (mk_zpos hS) _).1 this
    simp only [mk_M, mk_Zp, mk_Gm, mk_a, mk_b, mk_g, mk_z, div_one] at h2
    rw [rat_mk hS]; exact h2

theorem T_C (hM : Match Lb Lm m R) (km : Pt → Pt → Pt → ℝ → ℝ → ℝ → Prop) (kb : Blind.Cond)
    (hk : ∀ c : Blind.Cfg, 0 < c.g → 0 < c.z → ∀ r, kb c r ↔ km c.M c.Zp c.Gm (c.b / c.z) (c.a / c.g) r) :
    Hb.Given Lm (fun S M Z G H a b r => km M Z G a b r → Hb.solves S M Z G H (R a b) r) ↔
      Blind.Compose Lb m Blind.Cfg.rZG kb := by
  constructor
  · intro h c hc N₁ N₂ O₁ O₂ hN hO hkr
    obtain ⟨hg, hz, hl⟩ := (hM.hL c).1 hc
    obtain ⟨k, l, hR', hT, hr, h1, h2⟩ := h c.M c.Zp c.Gm c.Hp N₁ N₂ O₁ O₂ _ _
      (setup_of c hg.ne' hz.ne') hl hN hO ((hk c hg hz _).1 hkr)
    rw [thru_iff] at hT
    rw [rat_eq] at hr
    rw [data_eq, pt_Z] at h1
    rw [data_eq, pt_G] at h2
    refine ⟨c.g * l, c.z * k, ⟨(hM.hR c hc _ _ hT).2 ?_, hT, hr⟩, h2, h1⟩
    rw [dmc _ hg.ne', dmc _ hz.ne']; exact hR'
  · intro h M Z G H P₁ P₂ Q₁ Q₂ a b hS hl hP hQ hkr
    have hk' := hk (toCfg hS) (mk_gpos hS) (mk_zpos hS) (dist P₁ P₂ / dist Q₁ Q₂)
    simp only [mk_M, mk_Zp, mk_Gm, mk_a, mk_b, mk_g, mk_z, div_one] at hk'
    obtain ⟨x, y, ⟨hm, hT, hr⟩, h1, h2⟩ := h (toCfg hS) ((hM.L_mk hS).2 hl) P₁ P₂ Q₁ Q₂ hP hQ (hk'.2 hkr)
    rw [← data_mk hS] at h1 h2
    exact ⟨y, x, (hM.R_mk hS hl x y hT).1 hm, (thru_mk hS y x).2 hT, by rw [rat_mk hS]; exact hr, h2, h1⟩

theorem T_ANC (hM : Match Lb Lm m R) (km : Pt → Pt → Pt → ℝ → ℝ → ℝ → Prop) (kb : Blind.Cond)
    (hk : ∀ c : Blind.Cfg, 0 < c.g → 0 < c.z → ∀ r, kb c r ↔ km c.M c.Zp c.Gm (c.b / c.z) (c.a / c.g) r) :
    Hb.Given Lm (fun S M Z G H a b r => Hb.analysis S M Z G H (R a b) r ∧
        (∀ k l, R a b k l → Hb.thru M Z G H k l → km M Z G a b (Hb.rat M Z G k l)) ∧
        (km M Z G a b r → Hb.solves S M Z G H (R a b) r)) ↔
      Blind.Analysis Lb m Blind.Cfg.rZG ∧ Blind.Necessary Lb m Blind.Cfg.rZG kb ∧
        Blind.Compose Lb m Blind.Cfg.rZG kb := by
  constructor
  · intro h
    refine ⟨(T_A hM).1 (fun M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4 =>
        (h M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4).1),
      (T_N hM km kb hk).1 (fun M Z G H a b hS hl =>
        (h M Z G H M Z M Z a b hS hl (Hb.ne_of_ai hS.1).1.symm (Hb.ne_of_ai hS.1).1.symm).2.1),
      (T_C hM km kb hk).1 (fun M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4 =>
        (h M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4).2.2)⟩
  · rintro ⟨hA, hN, hC⟩ M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4
    exact ⟨(T_A hM).2 hA M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4,
      (T_N hM km kb hk).2 hN M Z G H a b h1 h2,
      (T_C hM km kb hk).2 hC M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4⟩

theorem T_NC (hM : Match Lb Lm m R) (km : Pt → Pt → Pt → ℝ → ℝ → ℝ → Prop) (kb : Blind.Cond)
    (hk : ∀ c : Blind.Cfg, 0 < c.g → 0 < c.z → ∀ r, kb c r ↔ km c.M c.Zp c.Gm (c.b / c.z) (c.a / c.g) r) :
    Hb.Given Lm (fun S M Z G H a b r =>
        (∀ k l, R a b k l → Hb.thru M Z G H k l → km M Z G a b (Hb.rat M Z G k l)) ∧
        (km M Z G a b r → Hb.solves S M Z G H (R a b) r)) ↔
      Blind.Necessary Lb m Blind.Cfg.rZG kb ∧ Blind.Compose Lb m Blind.Cfg.rZG kb := by
  constructor
  · intro h
    refine ⟨(T_N hM km kb hk).1 (fun M Z G H a b hS hl =>
        (h M Z G H M Z M Z a b hS hl (Hb.ne_of_ai hS.1).1.symm (Hb.ne_of_ai hS.1).1.symm).1),
      (T_C hM km kb hk).1 (fun M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4 =>
        (h M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4).2)⟩
  · rintro ⟨hN, hC⟩ M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4
    exact ⟨(T_N hM km kb hk).2 hN M Z G H a b h1 h2,
      (T_C hM km kb hk).2 hC M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4⟩

theorem T_AS (hM : Match Lb Lm m R) :
    Hb.Given Lm (fun S M Z G H a b r => Hb.analysis S M Z G H (R a b) r ∧ Hb.solves S M Z G H (R a b) r) ↔
      Blind.Analysis Lb m Blind.Cfg.rZG ∧ Blind.Compose Lb m Blind.Cfg.rZG Blind.any := by
  have hC := T_C hM (fun _ _ _ _ _ _ => True) Blind.any (fun _ _ _ _ => Iff.rfl)
  constructor
  · intro h
    exact ⟨(T_A hM).1 (fun M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4 =>
        (h M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4).1),
      hC.1 (fun M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4 _ => (h M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4).2)⟩
  · rintro ⟨hA, hC'⟩ M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4
    exact ⟨(T_A hM).2 hA M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4,
      hC.2 hC' M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4 trivial⟩

lemma every_iff {P : Pt → Pt → Pt → ℝ → ℝ → Prop} :
    Hb.Every Lm R P ↔ ∀ (M Z G H : Pt) (a b : ℝ), Hb.Setup M Z G H a b → Lm a b → ∀ k l, R a b k l →
      Hb.thru M Z G H k l → P M Z G k l :=
  ⟨fun h M Z G H a b hS hL k l hR hT => h M Z G H a b k l hS hL hR hT,
    fun h M Z G H a b k l hS hL hR hT => h M Z G H a b hS hL k l hR hT⟩

end transfer

/-! ### The loci -/

lemma colZH (c : Blind.Cfg) (θ : ℝ) (hz : c.z ≠ 0) :
    Collinear ℝ ({c.Zp, c.Hp, c.P θ} : Set Pt) ↔ c.a * c.z + c.b * θ = θ * c.z := by
  have e : ({c.Zp, c.Hp, c.P θ} : Set Pt) =
      {c.M + c.a • c.u + c.b • c.v, c.M + θ • c.u, c.M + c.z • c.v} := by
    unfold Blind.Cfg.Zp Blind.Cfg.Hp Blind.Cfg.P Blind.Cfg.Q
    rw [Set.insert_comm, Set.pair_comm]
  rw [e, colL c.indep (Or.inr hz)]

lemma L10_iff (c : Blind.Cfg) : Blind.L10 c ↔ 0 < c.g ∧ 0 < c.z ∧ Hb.L10 (c.b / c.z) (c.a / c.g) := by
  unfold Blind.L10 Hb.L10
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h3, (one_lt_div h3).2 h4, (one_lt_div h1).2 h2⟩
  · rintro ⟨h1, h3, h4, h2⟩; exact ⟨h1, (one_lt_div h1).1 h2, h3, (one_lt_div h3).1 h4⟩

lemma L11_iff (c : Blind.Cfg) : Blind.L11 c ↔ 0 < c.g ∧ 0 < c.z ∧ Hb.L11 (c.b / c.z) (c.a / c.g) := by
  unfold Blind.L11 Hb.L11
  constructor
  · rintro ⟨ha, hag, hb, hbz, hcol⟩
    have hg : 0 < c.g := by linarith
    have hz : 0 < c.z := by linarith
    have e := (colZH c c.g hz.ne').1 hcol
    refine ⟨hg, hz, div_pos hb hz, div_pos ha hg, ?_⟩
    rw [div_add_div _ _ hz.ne' hg.ne', div_eq_one_iff_eq (mul_ne_zero hz.ne' hg.ne')]
    linear_combination e
  · rintro ⟨hg, hz, hb, ha, hs⟩
    rw [div_add_div _ _ hz.ne' hg.ne', div_eq_one_iff_eq (mul_ne_zero hz.ne' hg.ne')] at hs
    have ha' : 0 < c.a := by have := mul_pos ha hg; rwa [div_mul_cancel₀ _ hg.ne'] at this
    have hb' : 0 < c.b := by have := mul_pos hb hz; rwa [div_mul_cancel₀ _ hz.ne'] at this
    refine ⟨ha', ?_, hb', ?_, (colZH c c.g hz.ne').2 (by linear_combination hs)⟩
    · nlinarith [mul_pos hb' hg]
    · nlinarith [mul_pos ha' hz]

lemma L12_iff (c : Blind.Cfg) : Blind.L12 c ↔ 0 < c.g ∧ 0 < c.z ∧ Hb.L12 (c.b / c.z) (c.a / c.g) := by
  unfold Blind.L12 Hb.L12
  constructor
  · rintro ⟨ha, hag, hb, hbz, θ, hθ, hcol⟩
    have hg : 0 < c.g := by linarith
    have hz : 0 < c.z := by linarith
    have e := (colZH c θ hz.ne').1 hcol
    refine ⟨hg, hz, (div_lt_one hz).2 hbz, (div_lt_one hg).2 hag, ?_⟩
    rw [div_add_div _ _ hz.ne' hg.ne', one_lt_div (mul_pos hz hg)]
    nlinarith [mul_lt_mul_of_pos_right hθ (sub_pos.2 hbz)]
  · rintro ⟨hg, hz, hA, hB, hs⟩
    rw [div_add_div _ _ hz.ne' hg.ne', one_lt_div (mul_pos hz hg)] at hs
    have hbz := (div_lt_one hz).1 hA
    have hag := (div_lt_one hg).1 hB
    have ha : 0 < c.a := by nlinarith [mul_lt_mul_of_pos_right hbz hg]
    have hb : 0 < c.b := by nlinarith [mul_lt_mul_of_pos_left hag hz]
    have hzb : 0 < c.z - c.b := sub_pos.2 hbz
    refine ⟨ha, hag, hb, hbz, c.a * c.z / (c.z - c.b), ?_, (colZH c _ hz.ne').2 ?_⟩
    · rw [lt_div_iff₀ hzb]; nlinarith
    · have : c.a * c.z / (c.z - c.b) * (c.z - c.b) = c.a * c.z := div_mul_cancel₀ _ hzb.ne'
      linear_combination -this

lemma L13_iff (c : Blind.Cfg) : Blind.L13 c ↔ 0 < c.g ∧ 0 < c.z ∧ Hb.L13 (c.b / c.z) (c.a / c.g) := by
  unfold Blind.L13 Hb.L13
  constructor
  · rintro ⟨ha, hag, hb, hbz, θ, hθ0, hθ, hcol⟩
    have hg : 0 < c.g := by linarith
    have hz : 0 < c.z := by linarith
    have e := (colZH c θ hz.ne').1 hcol
    refine ⟨hg, hz, div_pos hb hz, div_pos ha hg, ?_⟩
    rw [div_add_div _ _ hz.ne' hg.ne', div_lt_one (mul_pos hz hg)]
    nlinarith [mul_lt_mul_of_pos_right hθ (sub_pos.2 hbz)]
  · rintro ⟨hg, hz, hb, ha, hs⟩
    rw [div_add_div _ _ hz.ne' hg.ne', div_lt_one (mul_pos hz hg)] at hs
    have ha' : 0 < c.a := by have := mul_pos ha hg; rwa [div_mul_cancel₀ _ hg.ne'] at this
    have hb' : 0 < c.b := by have := mul_pos hb hz; rwa [div_mul_cancel₀ _ hz.ne'] at this
    have hag : c.a < c.g := by nlinarith [mul_pos hb' hg]
    have hbz : c.b < c.z := by nlinarith [mul_pos ha' hz]
    have hzb : 0 < c.z - c.b := sub_pos.2 hbz
    refine ⟨ha', hag, hb', hbz, c.a * c.z / (c.z - c.b), div_pos (mul_pos ha' hz) hzb, ?_,
      (colZH c _ hz.ne').2 ?_⟩
    · rw [div_lt_iff₀ hzb]; nlinarith
    · have : c.a * c.z / (c.z - c.b) * (c.z - c.b) = c.a * c.z := div_mul_cancel₀ _ hzb.ne'
      linear_combination -this

/-! ### The cases -/

theorem M10_4 : Match Blind.L10 Hb.L10 Blind.L10m4 Hb.r10c4 :=
  ⟨L10_iff, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L10_iff c).1 hc
    simp only [Blind.L10m4, Hb.r10c4, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']
    tauto⟩

theorem M11_2 : Match Blind.L11 Hb.L11 Blind.L11m2 Hb.r11c2 :=
  ⟨L11_iff, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L11_iff c).1 hc
    simp only [Blind.L11m2, Hb.r11c2, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']
    tauto⟩

theorem M11_3 : Match Blind.L11 Hb.L11 Blind.L11m3 Hb.r11c3 :=
  ⟨L11_iff, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L11_iff c).1 hc
    simp only [Blind.L11m3, Hb.r11c3, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']
    tauto⟩

theorem M11_4 : Match Blind.L11 Hb.L11 Blind.L11m4 Hb.r11c4 :=
  ⟨L11_iff, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L11_iff c).1 hc
    simp only [Blind.L11m4, Hb.r11c4, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']
    tauto⟩

theorem M12_2 : Match Blind.L12 Hb.L12 Blind.L12m2 Hb.r12c2 :=
  ⟨L12_iff, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L12_iff c).1 hc
    simp only [Blind.L12m2, Hb.r12c2, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']
    tauto⟩

theorem M13_4 : Match Blind.L13 Hb.L13 Blind.L13m4 Hb.r13c4 :=
  ⟨L13_iff, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L13_iff c).1 hc
    simp only [Blind.L13m4, Hb.r13c4, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']
    tauto⟩

/-- Locus 12, case 4 of the blind file (`X` beyond `Γ`, `Y` beyond `Z`) is the main case `r12c4`: on a line through
`H` the bounds by `kg`, `th` hold of themselves. -/
theorem M12_4 : Match Blind.L12 Hb.L12 Blind.L12m4 Hb.r12c4 :=
  ⟨L12_iff, fun c hc x y hT => by
    obtain ⟨hg, hz, hl⟩ := (L12_iff c).1 hc
    obtain ⟨hxy, hcol⟩ := hT
    have heq := (colL c.indep hxy).1 hcol
    have ha : c.a = c.a / c.g * c.g := (div_mul_cancel₀ _ hg.ne').symm
    have hb : c.b = c.b / c.z * c.z := (div_mul_cancel₀ _ hz.ne').symm
    obtain ⟨l, rfl⟩ : ∃ l, x = l * c.g := ⟨x / c.g, (div_mul_cancel₀ x hg.ne').symm⟩
    obtain ⟨k, rfl⟩ : ∃ k, y = k * c.z := ⟨y / c.z, (div_mul_cancel₀ y hz.ne').symm⟩
    rw [mul_div_cancel_right₀ l hg.ne', mul_div_cancel_right₀ k hz.ne']
    generalize c.a / c.g = B at *
    generalize c.b / c.z = A at *
    obtain ⟨hA1, hB1, hAB⟩ := hl
    have hline : B * k + A * l = k * l := by
      have h0 : c.g * c.z * (B * k + A * l - k * l) = 0 := by
        rw [ha, hb] at heq; linear_combination heq
      have := (mul_eq_zero.1 h0).resolve_left (mul_ne_zero hg.ne' hz.ne')
      linarith
    have hA0 : 0 < A := by linarith
    have hB0 : 0 < B := by linarith
    unfold Blind.L12m4 Hb.r12c4 Hb.kg Hb.th
    constructor
    · rintro ⟨h1, h2⟩
      have hl1 : 1 < l := by nlinarith
      have hk1 : 1 < k := by nlinarith
      refine ⟨hk1, ?_, hl1, ?_⟩
      · rw [lt_div_iff₀ (by linarith)]
        nlinarith [mul_pos (mul_pos hB0 (by linarith : (0:ℝ) < k)) (by linarith : (0:ℝ) < l - 1)]
      · rw [lt_div_iff₀ (by linarith)]
        nlinarith [mul_pos (mul_pos hA0 (by linarith : (0:ℝ) < l)) (by linarith : (0:ℝ) < k - 1)]
    · rintro ⟨hk1, -, hl1, -⟩
      constructor <;> nlinarith⟩

/-- Locus 13, case 2 of the blind file is the main case `r13c2`. -/
theorem M13_2 : Match Blind.L13 Hb.L13 Blind.L13m2 Hb.r13c2 :=
  ⟨L13_iff, fun c hc x y hT => by
    obtain ⟨hg, hz, hl⟩ := (L13_iff c).1 hc
    obtain ⟨hxy, hcol⟩ := hT
    have heq := (colL c.indep hxy).1 hcol
    have ha : c.a = c.a / c.g * c.g := (div_mul_cancel₀ _ hg.ne').symm
    have hb : c.b = c.b / c.z * c.z := (div_mul_cancel₀ _ hz.ne').symm
    obtain ⟨l, rfl⟩ : ∃ l, x = l * c.g := ⟨x / c.g, (div_mul_cancel₀ x hg.ne').symm⟩
    obtain ⟨k, rfl⟩ : ∃ k, y = k * c.z := ⟨y / c.z, (div_mul_cancel₀ y hz.ne').symm⟩
    rw [mul_div_cancel_right₀ l hg.ne', mul_div_cancel_right₀ k hz.ne']
    generalize c.a / c.g = B at *
    generalize c.b / c.z = A at *
    obtain ⟨hA0, hB0, hAB⟩ := hl
    have hline : B * k + A * l = k * l := by
      have h0 : c.g * c.z * (B * k + A * l - k * l) = 0 := by
        rw [ha, hb] at heq; linear_combination heq
      have := (mul_eq_zero.1 h0).resolve_left (mul_ne_zero hg.ne' hz.ne')
      linarith
    unfold Blind.L13m2 Hb.r13c2 Hb.kg Hb.th
    rw [ha, hb]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hBl : B < l := by nlinarith
      have hl1 : l < 1 := by nlinarith
      have hAk : A < k := by nlinarith
      have hk1 : k < 1 := by nlinarith
      have hl0 : 0 < l := by linarith
      have hk0 : 0 < k := by linarith
      refine ⟨?_, hk1, ?_, hl1⟩
      · rw [div_lt_iff₀ (by linarith)]
        nlinarith [mul_pos (mul_pos hB0 hk0) (by linarith : (0:ℝ) < 1 - l)]
      · rw [div_lt_iff₀ (by linarith)]
        nlinarith [mul_pos (mul_pos hA0 hl0) (by linarith : (0:ℝ) < 1 - k)]
    · rintro ⟨h1, hk1, h2, hl1⟩
      rw [div_lt_iff₀ (by linarith)] at h1 h2
      have hk0 : 0 < k := by nlinarith
      have hl0 : 0 < l := by nlinarith
      have hBl : B < l := by nlinarith [mul_pos hl0 hA0]
      have hAk : A < k := by nlinarith [mul_pos hk0 hB0]
      exact ⟨mul_lt_mul_of_pos_right hBl hg, by nlinarith, mul_lt_mul_of_pos_right hAk hz, by nlinarith⟩⟩

/-! ### Equivalences -/

theorem c25_equiv : OldestOpen.Listed.r4u04.c25 ↔ OldestOpen.Listed.r4u04.Blind.c25 := by
  constructor
  · intro h c hc x y hm hT
    obtain ⟨hg, hga, hz, hzb⟩ := hc
    obtain ⟨hx0, hxg, hy⟩ := hm
    obtain ⟨hxy, hcol⟩ := hT
    have hli' : LinearIndependent ℝ ![c.g • c.u, c.z • c.v] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      rw [smul_smul, smul_smul] at hst
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 c.indep _ _ hst
      exact ⟨(mul_eq_zero.1 h1).resolve_right hg.ne', (mul_eq_zero.1 h2).resolve_right hz.ne'⟩
    have hmem : c.M + (c.a / c.g) • (c.g • c.u) + (c.b / c.z) • (c.z • c.v) ∈
        line[ℝ, c.M + (x / c.g) • (c.g • c.u), c.M + (y / c.z) • (c.z • c.v)] := by
      simp only [smul_smul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']
      exact (memL c.indep hxy).2 ((colL c.indep hxy).1 hcol)
    have key := h c.M (c.g • c.u) (c.z • c.v) hli' (c.a / c.g) (c.b / c.z) ((one_lt_div hg).2 hga)
      ((one_lt_div hz).2 hzb) (x / c.g) (y / c.z) hmem (div_pos hx0 hg) ((div_lt_one hg).2 hxg)
      (div_neg_of_neg_of_pos hy hz)
    simp only [smul_smul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne'] at key
    exact key
  · intro h M u v hli s t hs ht a b hmem ha0 ha1 hb
    have hcol : Collinear ℝ ({M + s • u + t • v, M + a • u, M + b • v} : Set Pt) :=
      collinear_insert_of_mem_affineSpan_pair hmem
    have := h ⟨M, u, v, hli, 1, 1, s, t⟩ ⟨one_pos, hs, one_pos, ht⟩ a b ⟨ha0, ha1, hb⟩
      ⟨Or.inl ha0.ne', hcol⟩
    have this' : dist (M + (1:ℝ) • v) M / dist M (M + (1:ℝ) • u) <
        dist (M + (1:ℝ) • v) (M + b • v) / dist (M + (1:ℝ) • u) (M + a • u) := this
    simpa only [one_smul] using this'

theorem c27_equiv : OldestOpen.Listed.r4u04.c27 ↔ OldestOpen.Listed.r4u04.Blind.c27 := by
  unfold OldestOpen.Listed.r4u04.c27 OldestOpen.Listed.r4u04.Blind.c27
  rw [every_iff]
  exact T_N M10_4 (fun M Z G _ _ r => r < dist Z M / dist M G) Blind.ltZG (fun _ _ _ _ => Iff.rfl)

theorem c32_equiv : OldestOpen.Listed.r4u04.c32 ↔ OldestOpen.Listed.r4u04.Blind.c32 :=
  T_NC M11_2 (fun M Z G a b r => dist Z (Hb.pt M Z a) / dist (Hb.pt M G b) G < r)
    (fun c r => Blind.lim11 c < r) (fun c hg hz r => by
      show dist c.Zp (c.Q c.b) / dist (c.P c.a) c.Gm < r ↔ _
      rw [pt_Z, pt_G, mdc _ hz.ne', mdc _ hg.ne'])

theorem c33_equiv : OldestOpen.Listed.r4u04.c33 ↔ OldestOpen.Listed.r4u04.Blind.c33 :=
  T_ANC M11_3 (fun M Z G _ _ r => dist Z M / dist M G < r) Blind.gtZG (fun _ _ _ _ => Iff.rfl)

theorem c34_equiv : OldestOpen.Listed.r4u04.c34 ↔ OldestOpen.Listed.r4u04.Blind.c34 := by
  unfold OldestOpen.Listed.r4u04.c34 OldestOpen.Listed.r4u04.Blind.c34
  rw [every_iff]
  exact T_N M11_3 (fun M Z G _ _ r => dist Z M / dist M G < r) Blind.gtZG (fun _ _ _ _ => Iff.rfl)

theorem c35_equiv : OldestOpen.Listed.r4u04.c35 ↔ OldestOpen.Listed.r4u04.Blind.c35 :=
  T_ANC M11_4 (fun M Z G _ _ r => r < dist Z M / dist M G) Blind.ltZG (fun _ _ _ _ => Iff.rfl)

theorem c36_equiv : OldestOpen.Listed.r4u04.c36 ↔ OldestOpen.Listed.r4u04.Blind.c36 := by
  unfold OldestOpen.Listed.r4u04.c36 OldestOpen.Listed.r4u04.Blind.c36
  rw [every_iff]
  exact T_N M11_4 (fun M Z G _ _ r => r < dist Z M / dist M G) Blind.ltZG (fun _ _ _ _ => Iff.rfl)

theorem c39_equiv : OldestOpen.Listed.r4u04.c39 ↔ OldestOpen.Listed.r4u04.Blind.c39 :=
  T_ANC M12_2 (fun M Z G _ _ r => dist Z M / dist M G < r) Blind.gtZG (fun _ _ _ _ => Iff.rfl)

theorem c40_equiv : OldestOpen.Listed.r4u04.c40 ↔ OldestOpen.Listed.r4u04.Blind.c40 := by
  unfold OldestOpen.Listed.r4u04.c40 OldestOpen.Listed.r4u04.Blind.c40
  rw [every_iff]
  exact T_N M12_2 (fun M Z G _ _ r => dist Z M / dist M G < r) Blind.gtZG (fun _ _ _ _ => Iff.rfl)

theorem c49_equiv : OldestOpen.Listed.r4u04.c49 ↔ OldestOpen.Listed.r4u04.Blind.c49 :=
  T_ANC M13_4 (fun M Z G _ _ r => dist Z M / dist M G < r) Blind.gtZG (fun _ _ _ _ => Iff.rfl)

theorem c50_equiv : OldestOpen.Listed.r4u04.c50 ↔ OldestOpen.Listed.r4u04.Blind.c50 := by
  unfold OldestOpen.Listed.r4u04.c50 OldestOpen.Listed.r4u04.Blind.c50
  rw [every_iff]
  exact T_N M13_4 (fun M Z G _ _ r => dist Z M / dist M G < r) Blind.gtZG (fun _ _ _ _ => Iff.rfl)

theorem c43_equiv : OldestOpen.Listed.r4u04.c43 ↔ OldestOpen.Listed.r4u04.Blind.c43 :=
  T_AS M12_4

theorem c47_equiv : OldestOpen.Listed.r4u04.c47 ↔ OldestOpen.Listed.r4u04.Blind.c47 :=
  T_AS M13_2

/-! ### Half b: the remaining matches -/

section transfer2
variable {Lb : Blind.Cfg → Prop} {Lm : ℝ → ℝ → Prop} {m : Blind.Mode} {R : ℝ → ℝ → ℝ → ℝ → Prop}

theorem T_AN (hM : Match Lb Lm m R) (km : Pt → Pt → Pt → ℝ → ℝ → ℝ → Prop) (kb : Blind.Cond)
    (hk : ∀ c : Blind.Cfg, 0 < c.g → 0 < c.z → ∀ r, kb c r ↔ km c.M c.Zp c.Gm (c.b / c.z) (c.a / c.g) r) :
    Hb.Given Lm (fun S M Z G H a b r => Hb.analysis S M Z G H (R a b) r ∧
        (∀ k l, R a b k l → Hb.thru M Z G H k l → km M Z G a b (Hb.rat M Z G k l))) ↔
      Blind.Analysis Lb m Blind.Cfg.rZG ∧ Blind.Necessary Lb m Blind.Cfg.rZG kb := by
  constructor
  · intro h
    exact ⟨(T_A hM).1 (fun M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4 => (h M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4).1),
      (T_N hM km kb hk).1 (fun M Z G H a b hS hl =>
        (h M Z G H M Z M Z a b hS hl (Hb.ne_of_ai hS.1).1.symm (Hb.ne_of_ai hS.1).1.symm).2)⟩
  · rintro ⟨hA, hN⟩ M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4
    exact ⟨(T_A hM).2 hA M Z G H P₁ P₂ Q₁ Q₂ a b h1 h2 h3 h4, (T_N hM km kb hk).2 hN M Z G H a b h1 h2⟩

end transfer2

theorem M11_1 : Match Blind.L11 Hb.L11 Blind.L11m1 Hb.r11c1 :=
  ⟨L11_iff, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L11_iff c).1 hc
    simp only [Blind.L11m1, Hb.r11c1, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']
    tauto⟩

/-- Locus 13, case 1 of both files: `Y` beyond `Z` (then `X` falls between `E` and `Θ`). -/
theorem M13_1 : Match Blind.L13 Hb.L13 Blind.L13m1 Hb.r13c1 :=
  ⟨L13_iff, fun c hc x y hT => by
    obtain ⟨hg, hz, hl⟩ := (L13_iff c).1 hc
    obtain ⟨hxy, hcol⟩ := hT
    have heq := (colL c.indep hxy).1 hcol
    have ha : c.a = c.a / c.g * c.g := (div_mul_cancel₀ _ hg.ne').symm
    have hb : c.b = c.b / c.z * c.z := (div_mul_cancel₀ _ hz.ne').symm
    obtain ⟨l, rfl⟩ : ∃ l, x = l * c.g := ⟨x / c.g, (div_mul_cancel₀ x hg.ne').symm⟩
    obtain ⟨k, rfl⟩ : ∃ k, y = k * c.z := ⟨y / c.z, (div_mul_cancel₀ y hz.ne').symm⟩
    rw [mul_div_cancel_right₀ l hg.ne', mul_div_cancel_right₀ k hz.ne']
    generalize c.a / c.g = B at *
    generalize c.b / c.z = A at *
    obtain ⟨hA0, hB0, hAB⟩ := hl
    have hline : B * k + A * l = k * l := by
      have h0 : c.g * c.z * (B * k + A * l - k * l) = 0 := by
        rw [ha, hb] at heq; linear_combination heq
      have := (mul_eq_zero.1 h0).resolve_left (mul_ne_zero hg.ne' hz.ne')
      linarith
    unfold Blind.L13m1 Hb.r13c1 Hb.th
    rw [ha]
    constructor
    · rintro ⟨h1, h2⟩
      have hBl : B < l := lt_of_mul_lt_mul_right h1 hg.le
      have hk1 : 1 < k := by nlinarith
      refine ⟨hk1, hBl, ?_⟩
      rw [lt_div_iff₀ (by linarith)]
      nlinarith [mul_pos (sub_pos.2 hk1) (sub_pos.2 hBl)]
    · rintro ⟨hk1, hBl, -⟩
      exact ⟨mul_lt_mul_of_pos_right hBl hg, by nlinarith⟩⟩

/-- Locus 13, case 3 of both files: `X` beyond `Γ`, `Y` between `Δ` and `Z`. -/
theorem M13_3 : Match Blind.L13 Hb.L13 Blind.L13m3 Hb.r13c3 :=
  ⟨L13_iff, fun c hc x y hT => by
    obtain ⟨hg, hz, hl⟩ := (L13_iff c).1 hc
    obtain ⟨hxy, hcol⟩ := hT
    have heq := (colL c.indep hxy).1 hcol
    have ha : c.a = c.a / c.g * c.g := (div_mul_cancel₀ _ hg.ne').symm
    have hb : c.b = c.b / c.z * c.z := (div_mul_cancel₀ _ hz.ne').symm
    obtain ⟨l, rfl⟩ : ∃ l, x = l * c.g := ⟨x / c.g, (div_mul_cancel₀ x hg.ne').symm⟩
    obtain ⟨k, rfl⟩ : ∃ k, y = k * c.z := ⟨y / c.z, (div_mul_cancel₀ y hz.ne').symm⟩
    rw [mul_div_cancel_right₀ l hg.ne', mul_div_cancel_right₀ k hz.ne']
    generalize c.a / c.g = B at *
    generalize c.b / c.z = A at *
    obtain ⟨hA0, hB0, hAB⟩ := hl
    have hline : B * k + A * l = k * l := by
      have h0 : c.g * c.z * (B * k + A * l - k * l) = 0 := by
        rw [ha, hb] at heq; linear_combination heq
      have := (mul_eq_zero.1 h0).resolve_left (mul_ne_zero hg.ne' hz.ne')
      linarith
    unfold Blind.L13m3 Hb.r13c3 Hb.kg
    rw [hb]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hl1 : 1 < l := by nlinarith
      have hAk : A < k := lt_of_mul_lt_mul_right h2 hz.le
      have hk0 : 0 < k := by linarith
      have hl0 : 0 < l := by linarith
      refine ⟨hAk, ?_, hl1⟩
      rw [lt_div_iff₀ (by linarith)]
      have e : (k * (1 - B) - A) * l = B * k * (1 - l) := by linear_combination (-1 : ℝ) * hline
      have hn : B * k * (1 - l) < 0 := mul_neg_of_pos_of_neg (mul_pos hB0 hk0) (by linarith)
      nlinarith
    · rintro ⟨hAk, -, hl1⟩
      have hlB : 0 < l - B := by linarith
      have hk1 : k < 1 := by nlinarith [mul_pos (sub_pos.2 hl1) (by linarith : (0:ℝ) < 1 - A)]
      exact ⟨by nlinarith, mul_lt_mul_of_pos_right hAk hz, by nlinarith⟩⟩

/-! ### Half a: the main statements written with `M`, `u`, `v` (`Γ = M + u`, `Z = M + v`)

A blind configuration `c` is carried to `u' = g u`, `v' = z v`, `H = M + (a / g) u' + (b / z) v'`; the point `P x`
is `M + (x / g) u'`. Conversely `M`, `u`, `v`, `s`, `t` give the blind configuration `mk0` with `g = z = 1`. -/

namespace HalfA

lemma li_scale (c : Blind.Cfg) (hg : c.g ≠ 0) (hz : c.z ≠ 0) :
    LinearIndependent ℝ ![c.g • c.u, c.z • c.v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [smul_smul, smul_smul] at hst
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 c.indep _ _ hst
  exact ⟨(mul_eq_zero.1 h1).resolve_right hg, (mul_eq_zero.1 h2).resolve_right hz⟩

lemma sP (c : Blind.Cfg) (hg : c.g ≠ 0) (x : ℝ) : c.M + (x / c.g) • (c.g • c.u) = c.P x := by
  show _ = c.M + x • c.u
  rw [smul_smul, div_mul_cancel₀ _ hg]

lemma sQ (c : Blind.Cfg) (hz : c.z ≠ 0) (y : ℝ) : c.M + (y / c.z) • (c.z • c.v) = c.Q y := by
  show _ = c.M + y • c.v
  rw [smul_smul, div_mul_cancel₀ _ hz]

lemma sH (c : Blind.Cfg) (hg : c.g ≠ 0) (hz : c.z ≠ 0) :
    Ha.Hp c.M (c.g • c.u) (c.z • c.v) (c.a / c.g) (c.b / c.z) = c.Hp := by
  show c.M + (c.a / c.g) • (c.g • c.u) + (c.b / c.z) • (c.z • c.v) = c.M + c.a • c.u + c.b • c.v
  rw [smul_smul, smul_smul, div_mul_cancel₀ _ hg, div_mul_cancel₀ _ hz]

lemma sData (c : Blind.Cfg) (hg : c.g ≠ 0) (hz : c.z ≠ 0) (N₁ N₂ O₁ O₂ : Pt) :
    Ha.data c.M (c.g • c.u) (c.z • c.v) (Ha.Hp c.M (c.g • c.u) (c.z • c.v) (c.a / c.g) (c.b / c.z))
      N₁ N₂ O₁ O₂ = c.data N₁ N₂ O₁ O₂ := by
  rw [sH c hg hz] <;> rfl

lemma thr_iff {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {α β x y : ℝ} (hα : α ≠ 0) :
    M + α • u + β • v ∈ line[ℝ, M + x • u, M + y • v] ↔
      (x ≠ 0 ∨ y ≠ 0) ∧ Collinear ℝ ({M + α • u + β • v, M + x • u, M + y • v} : Set Pt) := by
  by_cases hxy : x ≠ 0 ∨ y ≠ 0
  · rw [memL hli hxy, colL hli hxy]
    exact ⟨fun h => ⟨hxy, h⟩, fun h => h.2⟩
  · simp only [not_or, not_not] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    refine ⟨fun h => ?_, fun h => absurd h.1 (by simp)⟩
    exfalso
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h
    obtain ⟨r, hr⟩ := h
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hr
    have e : α • u + β • v = (M + α • u + β • v) - M := by abel
    rw [← hr] at e
    simp only [zero_smul, add_zero, sub_self, smul_zero, zero_add] at e
    exact hα (LinearIndependent.pair_iff.1 hli _ _ e).1

lemma sThr (c : Blind.Cfg) (hg : c.g ≠ 0) (hz : c.z ≠ 0) (ha : c.a ≠ 0) (x y : ℝ) :
    Ha.thr c.M (c.g • c.u) (c.z • c.v) (c.a / c.g) (c.b / c.z) (x / c.g) (y / c.z) ↔ c.Through x y := by
  unfold Ha.thr
  rw [sH c hg hz, sP c hg, sQ c hz]
  unfold Blind.Cfg.Through Blind.Cfg.Hp Blind.Cfg.P Blind.Cfg.Q
  exact thr_iff c.indep ha

/-- The blind configuration of `M`, `u`, `v` and `H = M + s u + t v` (`g = z = 1`). -/
def mk0 (M u v : Pt) (hli : LinearIndependent ℝ ![u, v]) (s t : ℝ) : Blind.Cfg := ⟨M, u, v, hli, 1, 1, s, t⟩

section mk0
variable {M u v : Pt} {hli : LinearIndependent ℝ ![u, v]} {s t : ℝ}
lemma mk0_M : (mk0 M u v hli s t).M = M := rfl
lemma mk0_u : (mk0 M u v hli s t).u = u := rfl
lemma mk0_v : (mk0 M u v hli s t).v = v := rfl
lemma mk0_g : (mk0 M u v hli s t).g = 1 := rfl
lemma mk0_z : (mk0 M u v hli s t).z = 1 := rfl
lemma mk0_a : (mk0 M u v hli s t).a = s := rfl
lemma mk0_b : (mk0 M u v hli s t).b = t := rfl
end mk0

lemma mk0_data {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) (s t : ℝ) (N₁ N₂ O₁ O₂ : Pt) :
    (mk0 M u v hli s t).data N₁ N₂ O₁ O₂ = Ha.data M u v (Ha.Hp M u v s t) N₁ N₂ O₁ O₂ := by
  show ({M, M + (1 : ℝ) • u, M + (1 : ℝ) • v, M + s • u + t • v, N₁, N₂, O₁, O₂} : Set Pt) = _
  rw [one_smul, one_smul] <;> rfl

lemma mk0_thr {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {s t : ℝ} (hs : s ≠ 0) (x y : ℝ) :
    (mk0 M u v hli s t).Through x y ↔ Ha.thr M u v s t x y := by
  unfold Ha.thr Ha.Hp
  rw [thr_iff hli hs] <;> exact Iff.rfl

/-- A locus and a case of the blind file match a locus and a case of main half a. -/
structure MA (Lb : Blind.Cfg → Prop) (Lm : ℝ → ℝ → Prop) (m : Blind.Mode) (R : ℝ → ℝ → ℝ → ℝ → Prop) :
    Prop where
  hL : ∀ c : Blind.Cfg, Lb c ↔ 0 < c.g ∧ 0 < c.z ∧ Lm (c.a / c.g) (c.b / c.z)
  hs : ∀ s t, Lm s t → s ≠ 0
  hR : ∀ c : Blind.Cfg, Lb c → ∀ x y, c.Through x y →
    (m c x y ↔ R (c.a / c.g) (c.b / c.z) (x / c.g) (y / c.z))

/-- The ratios match. -/
def QA (qm : Pt → Pt → Pt → ℝ → ℝ → ℝ) (qb : Blind.Rat) : Prop :=
  ∀ c : Blind.Cfg, c.g ≠ 0 → c.z ≠ 0 → ∀ x y,
    qb c x y = qm c.M (c.g • c.u) (c.z • c.v) (x / c.g) (y / c.z)

/-- The conditions on the given ratio match. -/
def KA (km : Pt → Pt → Pt → ℝ → ℝ → ℝ → Prop) (kb : Blind.Cond) : Prop :=
  ∀ c : Blind.Cfg, c.g ≠ 0 → c.z ≠ 0 → ∀ r,
    kb c r ↔ km c.M (c.g • c.u) (c.z • c.v) (c.a / c.g) (c.b / c.z) r

section transferA
variable {Lb : Blind.Cfg → Prop} {Lm : ℝ → ℝ → Prop} {m : Blind.Mode} {R : ℝ → ℝ → ℝ → ℝ → Prop}
  {qm : Pt → Pt → Pt → ℝ → ℝ → ℝ} {qb : Blind.Rat}
  {km : Pt → Pt → Pt → ℝ → ℝ → ℝ → Prop} {kb : Blind.Cond}

lemma MA.view (hM : MA Lb Lm m R) {c : Blind.Cfg} (hc : Lb c) :
    c.g ≠ 0 ∧ c.z ≠ 0 ∧ c.a ≠ 0 ∧ Lm (c.a / c.g) (c.b / c.z) ∧
      LinearIndependent ℝ ![c.g • c.u, c.z • c.v] := by
  obtain ⟨hg, hz, hl⟩ := (hM.hL c).1 hc
  have ha : c.a ≠ 0 := fun h => hM.hs _ _ hl (by rw [h, zero_div])
  exact ⟨hg.ne', hz.ne', ha, hl, li_scale c hg.ne' hz.ne'⟩

lemma mk0_L (hM : MA Lb Lm m R) {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {s t : ℝ} (hl : Lm s t) :
    Lb (mk0 M u v hli s t) :=
  (hM.hL _).2 ⟨one_pos, one_pos, by rw [mk0_a, mk0_b, mk0_g, mk0_z, div_one, div_one]; exact hl⟩

lemma mk0_R (hM : MA Lb Lm m R) {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {s t : ℝ} (hl : Lm s t)
    {x y : ℝ} (hT : Ha.thr M u v s t x y) :
    (mk0 M u v hli s t).Through x y ∧ (m (mk0 M u v hli s t) x y ↔ R s t x y) := by
  have hT' := (mk0_thr hli (hM.hs s t hl) x y).2 hT
  refine ⟨hT', ?_⟩
  have := hM.hR _ (mk0_L hM hli hl) x y hT'
  rwa [mk0_a, mk0_b, mk0_g, mk0_z, div_one, div_one, div_one, div_one] at this

lemma mk0_q (hq : QA qm qb) {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) (s t x y : ℝ) :
    qb (mk0 M u v hli s t) x y = qm M u v x y := by
  have := hq (mk0 M u v hli s t) one_ne_zero one_ne_zero x y
  rwa [mk0_M, mk0_u, mk0_v, mk0_g, mk0_z, one_smul, one_smul, div_one, div_one] at this

lemma mk0_k (hk : KA km kb) {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) (s t r : ℝ) :
    kb (mk0 M u v hli s t) r ↔ km M u v s t r := by
  have := hk (mk0 M u v hli s t) one_ne_zero one_ne_zero r
  rwa [mk0_M, mk0_u, mk0_v, mk0_g, mk0_z, mk0_a, mk0_b, one_smul, one_smul, div_one, div_one] at this

theorem TA_ana (hM : MA Lb Lm m R) (hq : QA qm qb) : Ha.Ana Lm R qm ↔ Blind.Analysis Lb m qb := by
  constructor
  · rintro h c hc N₁ N₂ O₁ O₂ hN hO x y ⟨hm, hT, hr⟩
    obtain ⟨hg, hz, ha, hl, hli⟩ := hM.view hc
    have := h c.M (c.g • c.u) (c.z • c.v) N₁ N₂ O₁ O₂ hli hN hO _ _ hl (x / c.g) (y / c.z)
      ((hM.hR c hc x y hT).1 hm) ((sThr c hg hz ha x y).2 hT) (by rw [← hq c hg hz]; exact hr)
    rw [sData c hg hz, sP c hg, sQ c hz] at this
    exact this
  · intro h M u v N₁ N₂ S₁ S₂ hli hN hS s t hl a b hR' hT hr
    obtain ⟨hT', hm⟩ := mk0_R hM hli hl hT
    have := h _ (mk0_L hM hli hl) N₁ N₂ S₁ S₂ hN hS a b ⟨hm.2 hR', hT', by rw [mk0_q hq]; exact hr⟩
    unfold Blind.Cfg.Cons at this
    rw [mk0_data] at this
    exact this

theorem TA_nec (hM : MA Lb Lm m R) (hq : QA qm qb) (hk : KA km kb) :
    Ha.Nec Lm R qm km ↔ Blind.Necessary Lb m qb kb := by
  constructor
  · intro h c hc x y hm hT
    obtain ⟨hg, hz, ha, hl, hli⟩ := hM.view hc
    have := h c.M (c.g • c.u) (c.z • c.v) hli _ _ hl (x / c.g) (y / c.z) ((hM.hR c hc x y hT).1 hm)
      ((sThr c hg hz ha x y).2 hT)
    rw [hk c hg hz, hq c hg hz]
    exact this
  · intro h M u v hli s t hl a b hR' hT
    obtain ⟨hT', hm⟩ := mk0_R hM hli hl hT
    have := h _ (mk0_L hM hli hl) a b (hm.2 hR') hT'
    rw [mk0_k hk, mk0_q hq] at this
    exact this

theorem TA_comp (hM : MA Lb Lm m R) (hq : QA qm qb) (hk : KA km kb) :
    Ha.Comp Lm R qm km ↔ Blind.Compose Lb m qb kb := by
  constructor
  · intro h c hc N₁ N₂ O₁ O₂ hN hO hkr
    obtain ⟨hg, hz, ha, hl, hli⟩ := hM.view hc
    obtain ⟨a, b, hR', hT, hr, hA, hB⟩ := h c.M (c.g • c.u) (c.z • c.v) N₁ N₂ O₁ O₂ hli hN hO _ _ hl
      ((hk c hg hz _).1 hkr)
    obtain ⟨x, rfl⟩ : ∃ x, a = x / c.g := ⟨c.g * a, (mul_div_cancel_left₀ a hg).symm⟩
    obtain ⟨y, rfl⟩ : ∃ y, b = y / c.z := ⟨c.z * b, (mul_div_cancel_left₀ b hz).symm⟩
    have hT' := (sThr c hg hz ha x y).1 hT
    rw [sData c hg hz, sP c hg] at hA
    rw [sData c hg hz, sQ c hz] at hB
    exact ⟨x, y, ⟨(hM.hR c hc x y hT').2 hR', hT', by rw [hq c hg hz]; exact hr⟩, hA, hB⟩
  · intro h M u v N₁ N₂ S₁ S₂ hli hN hS s t hl hkr
    obtain ⟨a, b, ⟨hm, hT, hr⟩, hA, hB⟩ :=
      h _ (mk0_L hM hli hl) N₁ N₂ S₁ S₂ hN hS (by rw [mk0_k hk]; exact hkr)
    have hT' := (mk0_thr hli (hM.hs s t hl) a b).1 hT
    rw [mk0_data] at hA hB
    exact ⟨a, b, (mk0_R hM hli hl hT').2.1 hm, hT', by rw [← mk0_q hq hli s t a b]; exact hr, hA, hB⟩

theorem TA_uniq (hM : MA Lb Lm m R) (hq : QA qm qb) (hk : KA km kb) :
    Ha.Uniq Lm R qm km ↔ Blind.Unique Lb m qb kb := by
  constructor
  · rintro h c hc r hkr x y x' y' ⟨hm, hT, hr⟩ ⟨hm', hT', hr'⟩
    obtain ⟨hg, hz, ha, hl, hli⟩ := hM.view hc
    rw [hq c hg hz] at hr hr'
    obtain ⟨e1, e2⟩ := h c.M (c.g • c.u) (c.z • c.v) hli _ _ hl r ((hk c hg hz r).1 hkr) _ _ _ _
      ((hM.hR c hc x y hT).1 hm) ((sThr c hg hz ha x y).2 hT) hr
      ((hM.hR c hc x' y' hT').1 hm') ((sThr c hg hz ha x' y').2 hT') hr'
    exact ⟨(div_left_inj' hg).1 e1, (div_left_inj' hz).1 e2⟩
  · intro h M u v hli s t hl r hkr a b a' b' hR1 hT hr hR2 hT' hr'
    obtain ⟨hT1, hm1⟩ := mk0_R hM hli hl hT
    obtain ⟨hT2, hm2⟩ := mk0_R hM hli hl hT'
    exact h _ (mk0_L hM hli hl) r ((mk0_k hk hli s t r).2 hkr) a b a' b'
      ⟨hm1.2 hR1, hT1, by rw [mk0_q hq]; exact hr⟩ ⟨hm2.2 hR2, hT2, by rw [mk0_q hq]; exact hr'⟩

end transferA

lemma qGZ : QA Ha.rGZ Blind.Cfg.rGZ := by
  intro c hg hz x y
  unfold Ha.rGZ
  rw [sP c hg, sQ c hz] <;> rfl

lemma qZG : QA Ha.rZG Blind.Cfg.rZG := by
  intro c hg hz x y
  unfold Ha.rZG
  rw [sP c hg, sQ c hz] <;> rfl

lemma kAny : KA Ha.anyK Blind.any := fun _ _ _ _ => Iff.rfl
lemma kLtGZ : KA Ha.ltGZ Blind.ltGZ := fun _ _ _ _ => Iff.rfl
lemma kGtGZ : KA Ha.gtGZ Blind.gtGZ := fun _ _ _ _ => Iff.rfl
lemma kGtZG : KA Ha.gtZG Blind.gtZG := fun _ _ _ _ => Iff.rfl

lemma L7_iff (c : Blind.Cfg) : Blind.L7 c ↔ 0 < c.g ∧ 0 < c.z ∧ Ha.Loc7 (c.a / c.g) (c.b / c.z) := by
  unfold Blind.L7 Ha.Loc7
  constructor
  · rintro ⟨hg, hz, ha, hb⟩
    exact ⟨hg, hz, by rw [ha, div_self hg.ne'], by rw [hb, div_self hz.ne']⟩
  · rintro ⟨hg, hz, ha, hb⟩
    exact ⟨hg, hz, (div_eq_one_iff_eq hg.ne').1 ha, (div_eq_one_iff_eq hz.ne').1 hb⟩

lemma L8_iff (c : Blind.Cfg) : Blind.L8 c ↔ 0 < c.g ∧ 0 < c.z ∧ Ha.Loc8 (c.a / c.g) (c.b / c.z) := by
  unfold Blind.L8 Ha.Loc8
  constructor
  · rintro ⟨hg, ha, hb, hbz⟩
    have hz : 0 < c.z := hb.trans hbz
    exact ⟨hg, hz, by rw [ha, div_self hg.ne'], div_pos hb hz, (div_lt_one hz).2 hbz⟩
  · rintro ⟨hg, hz, ha, hb, hbz⟩
    refine ⟨hg, (div_eq_one_iff_eq hg.ne').1 ha, ?_, (div_lt_one hz).1 hbz⟩
    have := mul_pos hb hz
    rwa [div_mul_cancel₀ _ hz.ne'] at this

lemma L9_iff (c : Blind.Cfg) : Blind.L9 c ↔ 0 < c.g ∧ 0 < c.z ∧ Ha.Loc9 (c.a / c.g) (c.b / c.z) := by
  unfold Blind.L9 Ha.Loc9
  constructor
  · rintro ⟨hg, ha, hz, hzb⟩
    exact ⟨hg, hz, by rw [ha, div_self hg.ne'], (one_lt_div hz).2 hzb⟩
  · rintro ⟨hg, hz, ha, hb⟩
    exact ⟨hg, (div_eq_one_iff_eq hg.ne').1 ha, hz, (one_lt_div hz).1 hb⟩

lemma L10_iffA (c : Blind.Cfg) : Blind.L10 c ↔ 0 < c.g ∧ 0 < c.z ∧ Ha.Loc10 (c.a / c.g) (c.b / c.z) := by
  unfold Blind.L10 Ha.Loc10
  constructor
  · rintro ⟨hg, hga, hz, hzb⟩
    exact ⟨hg, hz, (one_lt_div hg).2 hga, (one_lt_div hz).2 hzb⟩
  · rintro ⟨hg, hz, ha, hb⟩
    exact ⟨hg, (one_lt_div hg).1 ha, hz, (one_lt_div hz).1 hb⟩

theorem M7_3 : MA Blind.L7 Ha.Loc7 Blind.L7m3 Ha.m7c3 :=
  ⟨L7_iff, fun _ _ h => by obtain ⟨rfl, -⟩ := h; exact one_ne_zero, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L7_iff c).1 hc
    simp only [Blind.L7m3, Ha.m7c3, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']⟩

theorem M8_1 : MA Blind.L8 Ha.Loc8 Blind.L8m1 Ha.m8c1 :=
  ⟨L8_iff, fun _ _ h => by obtain ⟨rfl, -⟩ := h; exact one_ne_zero, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L8_iff c).1 hc
    simp only [Blind.L8m1, Ha.m8c1, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']⟩

theorem M8_3 : MA Blind.L8 Ha.Loc8 Blind.L8m3 Ha.m8c3 :=
  ⟨L8_iff, fun _ _ h => by obtain ⟨rfl, -⟩ := h; exact one_ne_zero, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L8_iff c).1 hc
    simp only [Blind.L8m3, Ha.m8c3, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']⟩

theorem M8_4 : MA Blind.L8 Ha.Loc8 Blind.L8m4 Ha.m8c4 :=
  ⟨L8_iff, fun _ _ h => by obtain ⟨rfl, -⟩ := h; exact one_ne_zero, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L8_iff c).1 hc
    simp only [Blind.L8m4, Ha.m8c4, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']⟩

theorem M9_1 : MA Blind.L9 Ha.Loc9 Blind.L9m1 Ha.m9c1 :=
  ⟨L9_iff, fun _ _ h => by obtain ⟨rfl, -⟩ := h; exact one_ne_zero, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L9_iff c).1 hc
    simp only [Blind.L9m1, Ha.m9c1, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']⟩

theorem M9_2 : MA Blind.L9 Ha.Loc9 Blind.L9m2 Ha.m9c2 :=
  ⟨L9_iff, fun _ _ h => by obtain ⟨rfl, -⟩ := h; exact one_ne_zero, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L9_iff c).1 hc
    simp only [Blind.L9m2, Ha.m9c2, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']⟩

theorem M9_3 : MA Blind.L9 Ha.Loc9 Blind.L9m3 Ha.m9c3 :=
  ⟨L9_iff, fun _ _ h => by obtain ⟨rfl, -⟩ := h; exact one_ne_zero, fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L9_iff c).1 hc
    simp only [Blind.L9m3, Ha.m9c3, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']⟩

theorem M10_1 : MA Blind.L10 Ha.Loc10 Blind.L10m1 Ha.m10c1 :=
  ⟨L10_iffA, fun _ _ h => by obtain ⟨h1, -⟩ := h; exact (zero_lt_one.trans h1).ne', fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L10_iffA c).1 hc
    simp only [Blind.L10m1, Ha.m10c1, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']⟩

theorem M10_3 : MA Blind.L10 Ha.Loc10 Blind.L10m3 Ha.m10c3 :=
  ⟨L10_iffA, fun _ _ h => by obtain ⟨h1, -⟩ := h; exact (zero_lt_one.trans h1).ne', fun c hc x y _ => by
    obtain ⟨hg, hz, -⟩ := (L10_iffA c).1 hc
    simp only [Blind.L10m3, Ha.m10c3, lt_div_iff₀ hg, div_lt_iff₀ hg, lt_div_iff₀ hz, div_lt_iff₀ hz,
      zero_mul, one_mul, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hz.ne']⟩

end HalfA

open HalfA in
theorem c02_equiv : OldestOpen.Listed.r4u04.c02 ↔ OldestOpen.Listed.r4u04.Blind.c02 :=
  and_congr (TA_ana M7_3 qGZ) (and_congr (TA_nec M7_3 qGZ kGtGZ)
    (and_congr (TA_comp M7_3 qGZ kGtGZ) (TA_uniq M7_3 qGZ kGtGZ)))

open HalfA in
theorem c04_equiv : OldestOpen.Listed.r4u04.c04 ↔ OldestOpen.Listed.r4u04.Blind.c04 :=
  and_congr (TA_ana M8_1 qGZ) (TA_comp M8_1 qGZ kAny)

open HalfA in
theorem c09_equiv : OldestOpen.Listed.r4u04.c09 ↔ OldestOpen.Listed.r4u04.Blind.c09 :=
  and_congr (TA_ana M8_3 qGZ) (and_congr (TA_nec M8_3 qGZ kLtGZ) (TA_comp M8_3 qGZ kLtGZ))

open HalfA in
theorem c11_equiv : OldestOpen.Listed.r4u04.c11 ↔ OldestOpen.Listed.r4u04.Blind.c11 :=
  and_congr (TA_ana M8_4 qGZ) (and_congr (TA_nec M8_4 qGZ kGtGZ) (TA_comp M8_4 qGZ kGtGZ))

open HalfA in
theorem c13_equiv : OldestOpen.Listed.r4u04.c13 ↔ OldestOpen.Listed.r4u04.Blind.c13 :=
  and_congr (TA_ana M9_1 qGZ) (TA_comp M9_1 qGZ kAny)

open HalfA in
theorem c14_equiv : OldestOpen.Listed.r4u04.c14 ↔ OldestOpen.Listed.r4u04.Blind.c14 :=
  and_congr (TA_ana M9_2 qGZ) (and_congr (TA_nec M9_2 qGZ kLtGZ) (TA_comp M9_2 qGZ kLtGZ))

open HalfA in
theorem c16_equiv : OldestOpen.Listed.r4u04.c16 ↔ OldestOpen.Listed.r4u04.Blind.c16 :=
  and_congr (TA_ana M9_3 qGZ) (and_congr (TA_nec M9_3 qGZ kGtGZ) (TA_comp M9_3 qGZ kGtGZ))

open HalfA in
theorem c20_equiv : OldestOpen.Listed.r4u04.c20 ↔ OldestOpen.Listed.r4u04.Blind.c20 :=
  and_congr (TA_ana M10_1 qZG) (TA_comp M10_1 qZG kAny)

open HalfA in
theorem c24_equiv : OldestOpen.Listed.r4u04.c24 ↔ OldestOpen.Listed.r4u04.Blind.c24 :=
  and_congr (TA_ana M10_3 qZG) (and_congr (TA_nec M10_3 qZG kGtZG) (TA_comp M10_3 qZG kGtZG))

theorem c26_equiv : OldestOpen.Listed.r4u04.c26 ↔ OldestOpen.Listed.r4u04.Blind.c26 :=
  T_ANC M10_4 (fun M Z G _ _ r => r < dist Z M / dist M G) Blind.ltZG (fun _ _ _ _ => Iff.rfl)

theorem c30_equiv : OldestOpen.Listed.r4u04.c30 ↔ OldestOpen.Listed.r4u04.Blind.c30 :=
  T_AN M11_1 (fun M Z G a b r => r < dist Z (Hb.pt M Z a) / dist (Hb.pt M G b) G)
    (fun c r => r < Blind.lim11 c) (fun c hg hz r => by
      show r < dist c.Zp (c.Q c.b) / dist (c.P c.a) c.Gm ↔ _
      rw [pt_Z, pt_G, mdc _ hz.ne', mdc _ hg.ne'])

theorem c31_equiv : OldestOpen.Listed.r4u04.c31 ↔ OldestOpen.Listed.r4u04.Blind.c31 :=
  T_N M11_1 (fun M Z G a b r => r < dist Z (Hb.pt M Z a) / dist (Hb.pt M G b) G)
    (fun c r => r < Blind.lim11 c) (fun c hg hz r => by
      show r < dist c.Zp (c.Q c.b) / dist (c.P c.a) c.Gm ↔ _
      rw [pt_Z, pt_G, mdc _ hz.ne', mdc _ hg.ne'])

theorem c46_equiv : OldestOpen.Listed.r4u04.c46 ↔ OldestOpen.Listed.r4u04.Blind.c46 :=
  T_AS M13_1

theorem c48_equiv : OldestOpen.Listed.r4u04.c48 ↔ OldestOpen.Listed.r4u04.Blind.c48 :=
  T_AS M13_3


end OldestOpen.Fidelity.r4u04
