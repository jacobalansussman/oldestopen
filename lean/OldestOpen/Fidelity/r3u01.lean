import OldestOpen.Listed.r3u01a
import OldestOpen.Listed.r3u01b
import OldestOpen.Fidelity.r3u01Blind

/-!
# Unit r3u01 (Euclid, *Elements* X.87 - X.115, XI.1 - XI.19): main and blind statements agree

For each entry proved here, `<name>_equiv : OldestOpen.Listed.r3u01.<name> ↔ OldestOpen.Listed.r3u01.Blind.<name>`.
Each proof translates the definitions of one side into those of the other (commensurability with a positive
or an arbitrary rational factor, rationality relative to `ρ` or to a line commensurable with it, the six kinds of
terms and the six orders, parallel lines as coplanar and disjoint or as having one direction, orthogonality of
directions as inner products). No proof uses the truth of either statement.
-/

namespace OldestOpen.Fidelity.r3u01

open OldestOpen.Listed.r3u01

macro "fsr" : tactic => `(tactic| first | ring1 | (field_simp; done) | (field_simp; ring1))

/-! ## Book X: blind definitions against those of half a -/

lemma qpos {x y : ℝ} {q : ℚ} (hx : 0 < x) (hy : 0 ≤ y) (h : x = q * y) : (0 : ℚ) < q := by
  have : (0 : ℝ) < q := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr hc) hy]
  exact_mod_cast this

lemma comm_iff {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) : Ha.Comm x y ↔ ∃ q : ℚ, x = q * y :=
  ⟨fun ⟨q, _, h⟩ => ⟨q, h⟩, fun ⟨q, h⟩ => ⟨q, qpos hx hy h, h⟩⟩

lemma cl_iff {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) : Blind.CommLen x y ↔ Ha.Comm x y :=
  (comm_iff hx hy).symm

lemma csq_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Blind.CommSq x y ↔ Ha.Comm (x ^ 2) (y ^ 2) :=
  (comm_iff (pow_pos hx 2) (sq_nonneg y)).symm

lemma ctrans {x y z : ℝ} : Ha.Comm x y → Ha.Comm y z → Ha.Comm x z :=
  fun ⟨q, hq, h1⟩ ⟨p, hp, h2⟩ => ⟨q * p, mul_pos hq hp, by rw [h1, h2]; push_cast; ring⟩

lemma csymm {x y : ℝ} : Ha.Comm x y → Ha.Comm y x := by
  rintro ⟨q, hq, rfl⟩
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  exact ⟨q⁻¹, inv_pos.2 hq, by push_cast; field_simp⟩

lemma comm_pos {x y : ℝ} (hy : 0 < y) (h : Ha.Comm x y) : 0 < x := by
  obtain ⟨q, hq, rfl⟩ := h; exact mul_pos (by exact_mod_cast hq) hy

lemma comm_two {x y : ℝ} : Ha.Comm (2 * x) y ↔ Ha.Comm x y := by
  simpa using Ha.comm_qmul (x := x) (y := y) (q := 2) (by norm_num)

lemma rl_iff {ρ x : ℝ} : Blind.RatLine ρ x ↔ Ha.RatLine ρ x :=
  and_congr_right fun hx => (comm_iff (pow_pos hx 2) (sq_nonneg ρ)).symm

lemma ra_iff {ρ A : ℝ} : Blind.RatArea ρ A ↔ Ha.RatArea ρ A :=
  and_congr_right fun hA => (comm_iff hA (sq_nonneg ρ)).symm

lemma csq_of_rl {ρ a b : ℝ} (ha : Ha.RatLine ρ a) (hb : Ha.RatLine ρ b) : Blind.CommSq a b := by
  obtain ⟨-, q, -, hqa⟩ := ha
  obtain ⟨-, p, hp, hpb⟩ := hb
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨q / p, ?_⟩
  rw [hqa, hpb]; push_cast; fsr

lemma ma_iff {ρ A : ℝ} : Blind.MedArea ρ A ↔ Ha.MedialArea ρ A := by
  constructor
  · rintro ⟨a, b, ha, hb, ⟨-, hn⟩, rfl⟩
    rw [rl_iff] at ha hb
    exact ⟨a, b, ha, hb, fun h => hn ((cl_iff ha.1 hb.1.le).2 h), rfl⟩
  · rintro ⟨a, b, ha, hb, hn, rfl⟩
    exact ⟨a, b, rl_iff.2 ha, rl_iff.2 hb, ⟨csq_of_rl ha hb, fun h => hn ((cl_iff ha.1 hb.1.le).1 h)⟩,
      rfl⟩

lemma ml_iff {ρ x : ℝ} : Blind.MedLine ρ x ↔ Ha.MedialLine ρ x := and_congr_right fun _ => ma_iff

lemma ra_two {ρ A : ℝ} : Ha.RatArea ρ (2 * A) ↔ Ha.RatArea ρ A := by
  unfold Ha.RatArea; rw [comm_two]
  constructor <;> rintro ⟨h0, h⟩ <;> exact ⟨by linarith, h⟩

lemma ma_two {ρ A : ℝ} : Ha.MedialArea ρ (2 * A) ↔ Ha.MedialArea ρ A := by
  constructor
  · rintro ⟨a, b, ha, hb, hn, he⟩
    refine ⟨((1 / 2 : ℚ) : ℝ) * a, b, Ha.rl_scale (by norm_num) ha, hb,
      fun h => hn ((Ha.comm_qmul (by norm_num)).1 h), ?_⟩
    push_cast; linear_combination he / 2
  · rintro ⟨a, b, ha, hb, hn, he⟩
    refine ⟨((2 : ℚ) : ℝ) * a, b, Ha.rl_scale (by norm_num) ha, hb,
      fun h => hn ((Ha.comm_qmul (by norm_num)).1 h), ?_⟩
    push_cast; linear_combination 2 * he

lemma commA_two {S P : ℝ} (hS : 0 < S) (hP : 0 < P) : Blind.CommA S (2 * P) ↔ Ha.Comm S P := by
  rw [comm_iff hS hP.le]
  constructor
  · rintro ⟨q, h⟩; exact ⟨2 * q, by push_cast; linear_combination h⟩
  · rintro ⟨q, h⟩; exact ⟨q / 2, by push_cast; linear_combination h⟩

/-- The six kinds of terms of half a, indexed as in the blind file. -/
def HK : ℕ → ℝ → ℝ → ℝ → Prop
  | 1 => Ha.BinTerms
  | 2 => Ha.FirstBimedTerms
  | 3 => Ha.SecondBimedTerms
  | 4 => Ha.MajorTerms
  | 5 => Ha.RatMedTerms
  | 6 => Ha.TwoMedTerms
  | _ => fun _ _ _ => False

/-- The six orders of apotomes of half a. -/
def HO : ℕ → ℝ → ℝ → ℝ → Prop
  | 1 => Ha.FirstOrd
  | 2 => Ha.SecondOrd
  | 3 => Ha.ThirdOrd
  | 4 => Ha.FourthOrd
  | 5 => Ha.FifthOrd
  | 6 => Ha.SixthOrd
  | _ => fun _ _ _ => False

lemma tc_iff (ρ : ℝ) (k : ℕ) (x y : ℝ) : Blind.TermCond ρ k x y ↔ HK k ρ x y := by
  match k with
  | 0 => exact Iff.rfl
  | 1 =>
    show _ ↔ Ha.BinTerms ρ x y
    simp only [Blind.TermCond, Ha.BinTerms, Blind.CommSqOnly, rl_iff]
    constructor
    · rintro ⟨hx, hy, -, hn⟩; exact ⟨hx, hy, fun h => hn ((cl_iff hx.1 hy.1.le).2 h)⟩
    · rintro ⟨hx, hy, hn⟩; exact ⟨hx, hy, csq_of_rl hx hy, fun h => hn ((cl_iff hx.1 hy.1.le).1 h)⟩
  | 2 =>
    show _ ↔ Ha.FirstBimedTerms ρ x y
    simp only [Blind.TermCond, Ha.FirstBimedTerms, Blind.CommSqOnly, ml_iff, ra_iff]
    constructor
    · rintro ⟨hx, hy, ⟨hs, hn⟩, hr⟩
      exact ⟨hx, hy, (csq_iff hx.1 hy.1).1 hs, fun h => hn ((cl_iff hx.1 hy.1.le).2 h), hr⟩
    · rintro ⟨hx, hy, hs, hn, hr⟩
      exact ⟨hx, hy, ⟨(csq_iff hx.1 hy.1).2 hs, fun h => hn ((cl_iff hx.1 hy.1.le).1 h)⟩, hr⟩
  | 3 =>
    show _ ↔ Ha.SecondBimedTerms ρ x y
    simp only [Blind.TermCond, Ha.SecondBimedTerms, Blind.CommSqOnly, ml_iff, ma_iff]
    constructor
    · rintro ⟨hx, hy, ⟨hs, hn⟩, hr⟩
      exact ⟨hx, hy, (csq_iff hx.1 hy.1).1 hs, fun h => hn ((cl_iff hx.1 hy.1.le).2 h), hr⟩
    · rintro ⟨hx, hy, hs, hn, hr⟩
      exact ⟨hx, hy, ⟨(csq_iff hx.1 hy.1).2 hs, fun h => hn ((cl_iff hx.1 hy.1.le).1 h)⟩, hr⟩
  | 4 =>
    show _ ↔ Ha.MajorTerms ρ x y
    simp only [Blind.TermCond, Ha.MajorTerms, ra_iff, ma_iff]
    exact and_congr_right fun hx => and_congr_right fun hy => by rw [csq_iff hx hy]
  | 5 =>
    show _ ↔ Ha.RatMedTerms ρ x y
    simp only [Blind.TermCond, Ha.RatMedTerms, ra_iff, ma_iff, ra_two]
    exact and_congr_right fun hx => and_congr_right fun hy => by rw [csq_iff hx hy]
  | 6 =>
    show _ ↔ Ha.TwoMedTerms ρ x y
    simp only [Blind.TermCond, Ha.TwoMedTerms, ma_iff, ma_two]
    exact and_congr_right fun hx => and_congr_right fun hy => by
      rw [csq_iff hx hy, commA_two (add_pos (pow_pos hx 2) (pow_pos hy 2)) (mul_pos hx hy)]
  | _ + 7 => exact Iff.rfl

lemma tc_pos {ρ : ℝ} {k : ℕ} {x y : ℝ} (h : Blind.TermCond ρ k x y) : 0 < x ∧ 0 < y := by
  match k, h with
  | 1, h => exact ⟨h.1.1, h.2.1.1⟩
  | 2, h => exact ⟨h.1.1, h.2.1.1⟩
  | 3, h => exact ⟨h.1.1, h.2.1.1⟩
  | 4, h => exact ⟨h.1, h.2.1⟩
  | 5, h => exact ⟨h.1, h.2.1⟩
  | 6, h => exact ⟨h.1, h.2.1⟩
  | 0, h => exact False.elim h
  | _ + 7, h => exact False.elim h

lemma g_iff {x y : ℝ} (hy : 0 < y) (hl : y < x) (P : ℝ → Prop) :
    P (Real.sqrt (x ^ 2 - y ^ 2)) ↔ ∃ g, 0 < g ∧ x ^ 2 = y ^ 2 + g ^ 2 ∧ P g := by
  have hd : 0 < x ^ 2 - y ^ 2 := by nlinarith
  constructor
  · intro h; exact ⟨_, Real.sqrt_pos.2 hd, by rw [Real.sq_sqrt hd.le]; ring, h⟩
  · rintro ⟨g, hg, he, h⟩
    have : Real.sqrt (x ^ 2 - y ^ 2) = g := by
      rw [show x ^ 2 - y ^ 2 = g ^ 2 by linarith]; exact Real.sqrt_sq hg.le
    rwa [this]

lemma e1 {x y : ℝ} (hy : 0 < y) (hl : y < x) :
    Blind.CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ↔ ∃ g, 0 < g ∧ x ^ 2 = y ^ 2 + g ^ 2 ∧ Ha.Comm g x :=
  (cl_iff (Real.sqrt_pos.2 (by nlinarith)) (by linarith)).trans (g_iff hy hl (fun g => Ha.Comm g x))

lemma e2 {x y : ℝ} (hy : 0 < y) (hl : y < x) :
    ¬ Blind.CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x ↔
      ∃ g, 0 < g ∧ x ^ 2 = y ^ 2 + g ^ 2 ∧ ¬ Ha.Comm g x :=
  (Iff.not (cl_iff (Real.sqrt_pos.2 (by nlinarith)) (by linarith))).trans
    (g_iff hy hl (fun g => ¬ Ha.Comm g x))

lemma ho_iff {σ : ℝ} (hσ : 0 < σ) (k : ℕ) (x y : ℝ) :
    HO k σ x y ↔ Ha.BinTerms σ x y ∧ y < x ∧ Blind.OrdCond σ k x y := by
  match k with
  | 0 => exact ⟨False.elim, fun h => False.elim h.2.2⟩
  | 1 =>
    show Ha.FirstOrd σ x y ↔ _
    unfold Ha.FirstOrd; simp only [Blind.OrdCond]
    exact and_congr_right fun hB => and_congr_right fun hl => by
      rw [e1 hB.2.1.1 hl, cl_iff hB.1.1 hσ.le]
  | 2 =>
    show Ha.SecondOrd σ x y ↔ _
    unfold Ha.SecondOrd; simp only [Blind.OrdCond]
    exact and_congr_right fun hB => and_congr_right fun hl => by
      rw [e1 hB.2.1.1 hl, cl_iff hB.2.1.1 hσ.le]
  | 3 =>
    show Ha.ThirdOrd σ x y ↔ _
    unfold Ha.ThirdOrd; simp only [Blind.OrdCond]
    exact and_congr_right fun hB => and_congr_right fun hl => by
      rw [e1 hB.2.1.1 hl, cl_iff hB.1.1 hσ.le, cl_iff hB.2.1.1 hσ.le]
  | 4 =>
    show Ha.FourthOrd σ x y ↔ _
    unfold Ha.FourthOrd; simp only [Blind.OrdCond]
    exact and_congr_right fun hB => and_congr_right fun hl => by
      rw [e2 hB.2.1.1 hl, cl_iff hB.1.1 hσ.le]
  | 5 =>
    show Ha.FifthOrd σ x y ↔ _
    unfold Ha.FifthOrd; simp only [Blind.OrdCond]
    exact and_congr_right fun hB => and_congr_right fun hl => by
      rw [e2 hB.2.1.1 hl, cl_iff hB.2.1.1 hσ.le]
  | 6 =>
    show Ha.SixthOrd σ x y ↔ _
    unfold Ha.SixthOrd; simp only [Blind.OrdCond]
    exact and_congr_right fun hB => and_congr_right fun hl => by
      rw [e2 hB.2.1.1 hl, cl_iff hB.1.1 hσ.le, cl_iff hB.2.1.1 hσ.le]
  | _ + 7 => exact ⟨False.elim, fun h => False.elim h.2.2⟩

lemma ho_bt {σ : ℝ} (hσ : 0 < σ) {k : ℕ} {x y : ℝ} (h : HO k σ x y) : Ha.BinTerms σ x y ∧ y < x :=
  let h' := (ho_iff hσ k x y).1 h; ⟨h'.1, h'.2.1⟩

/-! ### Changing the line set out to one commensurable with it in square -/

lemma rl_inv {ρ σ : ℝ} (h : Ha.RatLine ρ σ) (x : ℝ) : Ha.RatLine σ x ↔ Ha.RatLine ρ x :=
  and_congr_right fun _ => ⟨fun hc => ctrans hc h.2, fun hc => ctrans hc (csymm h.2)⟩

lemma ra_inv {ρ σ : ℝ} (h : Ha.RatLine ρ σ) (A : ℝ) : Ha.RatArea σ A ↔ Ha.RatArea ρ A :=
  and_congr_right fun _ => ⟨fun hc => ctrans hc h.2, fun hc => ctrans hc (csymm h.2)⟩

lemma ma_inv {ρ σ : ℝ} (h : Ha.RatLine ρ σ) (A : ℝ) : Ha.MedialArea σ A ↔ Ha.MedialArea ρ A := by
  simp only [Ha.MedialArea, rl_inv h]

lemma ml_inv {ρ σ : ℝ} (h : Ha.RatLine ρ σ) (x : ℝ) : Ha.MedialLine σ x ↔ Ha.MedialLine ρ x := by
  simp only [Ha.MedialLine, ma_inv h]

lemma hk_inv {ρ σ : ℝ} (h : Ha.RatLine ρ σ) (k : ℕ) (x y : ℝ) : HK k σ x y ↔ HK k ρ x y := by
  match k with
  | 0 => exact Iff.rfl
  | 1 => show Ha.BinTerms σ x y ↔ Ha.BinTerms ρ x y; simp only [Ha.BinTerms, rl_inv h]
  | 2 => show Ha.FirstBimedTerms σ x y ↔ Ha.FirstBimedTerms ρ x y
         simp only [Ha.FirstBimedTerms, ml_inv h, ra_inv h]
  | 3 => show Ha.SecondBimedTerms σ x y ↔ Ha.SecondBimedTerms ρ x y
         simp only [Ha.SecondBimedTerms, ml_inv h, ma_inv h]
  | 4 => show Ha.MajorTerms σ x y ↔ Ha.MajorTerms ρ x y; simp only [Ha.MajorTerms, ra_inv h, ma_inv h]
  | 5 => show Ha.RatMedTerms σ x y ↔ Ha.RatMedTerms ρ x y; simp only [Ha.RatMedTerms, ra_inv h, ma_inv h]
  | 6 => show Ha.TwoMedTerms σ x y ↔ Ha.TwoMedTerms ρ x y; simp only [Ha.TwoMedTerms, ma_inv h]
  | _ + 7 => exact Iff.rfl

lemma rl_of_comm {ρ r : ℝ} (hρ : 0 < ρ) (h : Ha.Comm r ρ) : Ha.RatLine ρ r := by
  refine ⟨comm_pos hρ h, ?_⟩
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q ^ 2, pow_pos hq 2, by push_cast; ring⟩

lemma rlself {ρ : ℝ} (hρ : 0 < ρ) : Ha.RatLine ρ ρ := ⟨hρ, Ha.commSelfR⟩

lemma oc_congr {σ τ x y : ℝ} (h1 : Blind.CommLen x σ ↔ Blind.CommLen x τ)
    (h2 : Blind.CommLen y σ ↔ Blind.CommLen y τ) (k : ℕ) :
    Blind.OrdCond σ k x y ↔ Blind.OrdCond τ k x y := by
  match k with
  | 0 => exact Iff.rfl
  | 1 => simp only [Blind.OrdCond, h1]
  | 2 => simp only [Blind.OrdCond, h2]
  | 3 => simp only [Blind.OrdCond, h1, h2]
  | 4 => simp only [Blind.OrdCond, h1]
  | 5 => simp only [Blind.OrdCond, h2]
  | 6 => simp only [Blind.OrdCond, h1, h2]
  | _ + 7 => exact Iff.rfl

lemma ho_trans {ρ r : ℝ} (hρ : 0 < ρ) (hr : Ha.Comm r ρ) (k : ℕ) (x y : ℝ) :
    HO k r x y ↔ HO k ρ x y := by
  have hr0 := comm_pos hρ hr
  have hrl := rl_of_comm hρ hr
  have cx : ∀ {z : ℝ}, 0 < z → (Blind.CommLen z r ↔ Blind.CommLen z ρ) := fun hz => by
    rw [cl_iff hz hr0.le, cl_iff hz hρ.le]
    exact ⟨fun h => ctrans h hr, fun h => ctrans h (csymm hr)⟩
  rw [ho_iff hr0, ho_iff hρ]
  constructor
  · rintro ⟨hB, hl, hO⟩
    have hB' : Ha.BinTerms ρ x y := (hk_inv hrl 1 x y).1 hB
    exact ⟨hB', hl, (oc_congr (cx hB'.1.1) (cx hB'.2.1.1) k).1 hO⟩
  · rintro ⟨hB, hl, hO⟩
    have hB' : Ha.BinTerms r x y := (hk_inv hrl 1 x y).2 hB
    exact ⟨hB', hl, (oc_congr (cx hB.1.1) (cx hB.2.1.1) k).2 hO⟩

lemma apo_iff {ρ σ w : ℝ} (hσ : 0 < σ) (h : Ha.RatLine ρ σ) (k : ℕ) :
    Blind.ApoOrd ρ σ k w ↔ ∃ x y, HO k σ x y ∧ w = x - y := by
  constructor
  · rintro ⟨x, y, hw, hl, hB, hO⟩
    exact ⟨x, y, (ho_iff hσ k x y).2 ⟨(hk_inv h 1 x y).2 ((tc_iff ρ 1 x y).1 hB), hl, hO⟩, hw⟩
  · rintro ⟨x, y, hO, hw⟩
    obtain ⟨hB, hl, hc⟩ := (ho_iff hσ k x y).1 hO
    exact ⟨x, y, hw, hl, (tc_iff ρ 1 x y).2 ((hk_inv h 1 x y).1 hB), hc⟩

lemma isSub_iff {ρ : ℝ} {k : ℕ} {z : ℝ} : Blind.IsSub ρ k z ↔ ∃ c d, HK k ρ c d ∧ d < c ∧ z = c - d := by
  simp only [Blind.IsSub, tc_iff]

/-! ### X.91 - X.102 -/

/-- Half a's form of X.91 - X.96 for the kind `k`. -/
def MS (k : ℕ) : Prop := ∀ ρ r a b x : ℝ, 0 < ρ → Ha.Comm r ρ → HO k ρ a b → 0 < x →
  x ^ 2 = r * (a - b) → ∃ c d, HK k ρ c d ∧ d < c ∧ x = c - d

theorem ms_iff (k : ℕ) : MS k ↔ Blind.SideOfArea k := by
  constructor
  · intro hM ρ hρ σ w hσ hA
    have hσ' := rl_iff.1 hσ
    have hσ0 := hσ'.1
    obtain ⟨x, y, hO, rfl⟩ := (apo_iff hσ0 hσ' k).1 hA
    obtain ⟨hB, hl⟩ := ho_bt hσ0 hO
    have hp : 0 < σ * (x - y) := mul_pos hσ0 (by linarith)
    obtain ⟨c, d, hK, hdc, he⟩ :=
      hM σ σ x y _ hσ0 Ha.commSelfR hO (Real.sqrt_pos.2 hp) (Real.sq_sqrt hp.le)
    exact isSub_iff.2 ⟨c, d, (hk_inv hσ' k c d).1 hK, hdc, he⟩
  · intro hS ρ r a b x hρ hr hO hx hxe
    have hrl := rl_of_comm hρ hr
    have hA : Blind.ApoOrd ρ r k (a - b) :=
      (apo_iff (comm_pos hρ hr) hrl k).2 ⟨a, b, (ho_trans hρ hr k a b).2 hO, rfl⟩
    have hs := hS ρ hρ r (a - b) (rl_iff.2 hrl) hA
    rw [← hxe, Real.sqrt_sq hx.le] at hs
    exact isSub_iff.1 hs

/-- Half a's form of X.97 - X.102 for the kind `k`. -/
def MA (k : ℕ) : Prop := ∀ ρ a b r w : ℝ, 0 < ρ → HK k ρ a b → b < a → Ha.Comm r ρ →
  r * w = (a - b) ^ 2 → ∃ e f, HO k ρ e f ∧ w = e - f

theorem ma_iff' (k : ℕ) : MA k ↔ Blind.Applied k := by
  constructor
  · intro hM ρ hρ σ z hσ hz
    have hσ' := rl_iff.1 hσ
    have hσ0 := hσ'.1
    obtain ⟨a, b, hK, hl, rfl⟩ := isSub_iff.1 hz
    obtain ⟨e, f, hO, hw⟩ := hM σ a b σ ((a - b) ^ 2 / σ) hσ0 ((hk_inv hσ' k a b).2 hK) hl
      Ha.commSelfR (by have := hσ0.ne'; field_simp)
    exact (apo_iff hσ0 hσ' k).2 ⟨e, f, hO, hw⟩
  · intro hS ρ a b r w hρ hK hl hr hw
    have hrl := rl_of_comm hρ hr
    have hr0 := comm_pos hρ hr
    obtain ⟨e, f, hO, he⟩ := (apo_iff hr0 hrl k).1
      (hS ρ hρ r (a - b) (rl_iff.2 hrl) (isSub_iff.2 ⟨a, b, hK, hl, rfl⟩))
    refine ⟨e, f, (ho_trans hρ hr k e f).1 hO, ?_⟩
    rw [← he, eq_div_iff hr0.ne']; linear_combination hw

/-! ### X.103 - X.107 -/

lemma exists_ord {ρ x y : ℝ} (hρ : 0 < ρ) (hB : Ha.BinTerms ρ x y) (hl : y < x) : ∃ k, HO k ρ x y := by
  by_cases hc : Blind.CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x
  · by_cases hA : Blind.CommLen x ρ
    · exact ⟨1, (ho_iff hρ 1 x y).2 ⟨hB, hl, hc, hA⟩⟩
    · by_cases hB' : Blind.CommLen y ρ
      · exact ⟨2, (ho_iff hρ 2 x y).2 ⟨hB, hl, hc, hB'⟩⟩
      · exact ⟨3, (ho_iff hρ 3 x y).2 ⟨hB, hl, hc, hA, hB'⟩⟩
  · by_cases hA : Blind.CommLen x ρ
    · exact ⟨4, (ho_iff hρ 4 x y).2 ⟨hB, hl, hc, hA⟩⟩
    · by_cases hB' : Blind.CommLen y ρ
      · exact ⟨5, (ho_iff hρ 5 x y).2 ⟨hB, hl, hc, hB'⟩⟩
      · exact ⟨6, (ho_iff hρ 6 x y).2 ⟨hB, hl, hc, hA, hB'⟩⟩

theorem so_all_iff : (∀ k, Ha.SameOrder (HO k)) ↔ Blind.c17 := by
  constructor
  · intro hS ρ hρ z z' hz hz' hc
    obtain ⟨a, b, hK, hl, rfl⟩ := isSub_iff.1 hz
    have hcm : Ha.Comm z' (a - b) := (cl_iff hz' (by linarith)).1 hc
    obtain ⟨k, hk⟩ := exists_ord hρ hK hl
    obtain ⟨c, d, hO, rfl⟩ := hS k ρ a b z' hρ hk hcm
    obtain ⟨hB', hl'⟩ := ho_bt hρ hO
    refine ⟨isSub_iff.2 ⟨c, d, hB', hl', rfl⟩, fun j hj => ?_⟩
    obtain ⟨e, f, hO', he⟩ := (apo_iff hρ (rlself hρ) j).1 hj
    obtain ⟨g, h, hO'', he'⟩ := hS j ρ e f (c - d) hρ hO' (by rw [← he]; exact hcm)
    exact (apo_iff hρ (rlself hρ) j).2 ⟨g, h, hO'', he'⟩
  · intro hS k ρ a b y hρ hO hc
    obtain ⟨hB, hl⟩ := ho_bt hρ hO
    have hy := comm_pos (sub_pos.2 hl) hc
    obtain ⟨-, h2⟩ := hS ρ hρ (a - b) y (isSub_iff.2 ⟨a, b, hB, hl, rfl⟩) hy
      ((cl_iff hy (by linarith)).2 hc)
    obtain ⟨c, d, hO', he⟩ :=
      (apo_iff hρ (rlself hρ) k).1 (h2 k ((apo_iff hρ (rlself hρ) k).2 ⟨a, b, hO, rfl⟩))
    exact ⟨c, d, hO', he⟩

/-- Half a's form of X.104 - X.107 for the kind `k`. -/
def SK (k : ℕ) : Prop := Ha.SameOrder (fun ρ a b => HK k ρ a b ∧ b < a)

theorem sk_iff (k : ℕ) : SK k ↔ Blind.CommKeeps k := by
  constructor
  · intro h ρ hρ z z' hz hz' hc
    obtain ⟨a, b, hK, hl, rfl⟩ := isSub_iff.1 hz
    obtain ⟨c, d, ⟨hK', hl'⟩, he⟩ := h ρ a b z' hρ ⟨hK, hl⟩ ((cl_iff hz' (by linarith)).1 hc)
    exact isSub_iff.2 ⟨c, d, hK', hl', he⟩
  · intro h
    rintro ρ a b y hρ ⟨hK, hl⟩ hc
    have hy := comm_pos (sub_pos.2 hl) hc
    obtain ⟨c, d, hK', hl', he⟩ := isSub_iff.1 (h ρ hρ (a - b) y (isSub_iff.2 ⟨a, b, hK, hl, rfl⟩) hy
      ((cl_iff hy (by linarith)).2 hc))
    exact ⟨c, d, ⟨hK', hl'⟩, he⟩

lemma ma_pos {ρ A : ℝ} (h : Ha.MedialArea ρ A) : 0 < A := by
  obtain ⟨x, y, hx, hy, -, rfl⟩ := h; exact mul_pos hx.1 hy.1

/-! ### Book X: blind definitions against those of half b -/

lemma cl_hb {x y : ℝ} (hy : y ≠ 0) : Hb.CommL x y ↔ Blind.CommLen x y := by
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [hq]; fsr⟩
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [hq]; fsr⟩

lemma rl_hb {ρ x : ℝ} (hρ : ρ ≠ 0) (hx : 0 < x) : Hb.RatLine ρ x ↔ Blind.RatLine ρ x := by
  unfold Hb.RatLine; rw [div_pow]
  exact (cl_hb (x := x ^ 2) (pow_ne_zero 2 hρ)).trans ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

lemma ra_hb {ρ A : ℝ} (hρ : ρ ≠ 0) (hA : 0 < A) : Hb.RatArea ρ A ↔ Blind.RatArea ρ A :=
  (cl_hb (x := A) (pow_ne_zero 2 hρ)).trans ⟨fun h => ⟨hA, h⟩, fun h => h.2⟩

lemma csq_hb {x y : ℝ} (hy : y ≠ 0) : Hb.CommSq x y ↔ Blind.CommSq x y :=
  cl_hb (x := x ^ 2) (pow_ne_zero 2 hy)

lemma commA_hb {A B : ℝ} (hB : B ≠ 0) : Hb.CommA A B ↔ Blind.CommA A B := cl_hb (x := A) hB

lemma cA_symm {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) : Blind.CommA X Y ↔ Blind.CommA Y X := by
  rw [show Blind.CommA X Y ↔ Ha.Comm X Y from (comm_iff hX hY.le).symm,
    show Blind.CommA Y X ↔ Ha.Comm Y X from (comm_iff hY hX.le).symm]
  exact ⟨csymm, csymm⟩

lemma ma_hb {ρ A : ℝ} (hρ : ρ ≠ 0) : Hb.MedArea ρ A ↔ Blind.MedArea ρ A := by
  constructor
  · rintro ⟨a, b, ha, hb, h1, h2, h3, h4, rfl⟩
    exact ⟨a, b, (rl_hb hρ ha).1 h1, (rl_hb hρ hb).1 h2,
      ⟨(csq_hb hb.ne').1 h3, fun h => h4 ((cl_hb hb.ne').2 h)⟩, rfl⟩
  · rintro ⟨a, b, h1, h2, ⟨h3, h4⟩, rfl⟩
    have ha := h1.1
    have hb := h2.1
    exact ⟨a, b, ha, hb, (rl_hb hρ ha).2 h1, (rl_hb hρ hb).2 h2, (csq_hb hb.ne').2 h3,
      fun h => h4 ((cl_hb hb.ne').1 h), rfl⟩

lemma med_hb {ρ x : ℝ} (hρ : ρ ≠ 0) : Hb.Medial ρ x ↔ Blind.MedLine ρ x :=
  and_congr_right fun _ => ma_hb hρ

lemma cond_hb {ρ a b : ℝ} (hρ : ρ ≠ 0) (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    Hb.Cond ρ k a b ↔ Blind.TermCond ρ k a b := by
  have hs : 0 < a ^ 2 + b ^ 2 := add_pos (pow_pos ha 2) (pow_pos hb 2)
  have hp : 0 < a * b := mul_pos ha hb
  have h2p : 0 < 2 * (a * b) := by positivity
  match k with
  | 0 => exact Iff.rfl
  | 1 => simp only [Hb.Cond, Blind.TermCond, Blind.CommSqOnly, rl_hb hρ ha, rl_hb hρ hb,
      csq_hb hb.ne', cl_hb hb.ne']
  | 2 => simp only [Hb.Cond, Blind.TermCond, Blind.CommSqOnly, med_hb hρ, csq_hb hb.ne',
      cl_hb hb.ne', ra_hb hρ hp, and_assoc]
  | 3 => simp only [Hb.Cond, Blind.TermCond, Blind.CommSqOnly, med_hb hρ, csq_hb hb.ne',
      cl_hb hb.ne', ma_hb hρ, and_assoc]
  | 4 => simp only [Hb.Cond, Blind.TermCond, csq_hb hb.ne', ra_hb hρ hs, ma_hb hρ, ha, hb, true_and]
  | 5 => simp only [Hb.Cond, Blind.TermCond, csq_hb hb.ne', ra_hb hρ h2p, ma_hb hρ, ha, hb, true_and]
  | 6 => simp only [Hb.Cond, Blind.TermCond, csq_hb hb.ne', ma_hb hρ, commA_hb hs.ne', cA_symm h2p hs,
      ha, hb, true_and]
  | _ + 7 => exact Iff.rfl

lemma acls_hb {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) (x : ℝ) : Hb.ACls ρ (k + 1) x ↔ Blind.IsSub ρ (k + 1) x := by
  constructor
  · rintro ⟨a, b, hb, hl, hc, rfl⟩
    exact ⟨a, b, (cond_hb hρ.ne' (hb.trans hl) hb _).1 hc, hl, rfl⟩
  · rintro ⟨a, b, hc, hl, rfl⟩
    have hp := tc_pos hc
    exact ⟨a, b, hp.2, hl, (cond_hb hρ.ne' hp.1 hp.2 _).2 hc, rfl⟩

lemma acls0 {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ} : Hb.ACls ρ 0 x ↔ Blind.MedLine ρ x := med_hb hρ.ne'

lemma isSub_zero {ρ z : ℝ} : ¬ Blind.IsSub ρ 0 z := fun ⟨_, _, h, _⟩ => h

lemma terms_hb {ρ a b : ℝ} (hρ : 0 < ρ) : Hb.Terms ρ a b ↔ Blind.TermCond ρ 1 a b ∧ b < a := by
  constructor
  · rintro ⟨hb, hl, h1, h2, h3, h4⟩
    exact ⟨(cond_hb hρ.ne' (hb.trans hl) hb 1).1 ⟨h1, h2, h3, h4⟩, hl⟩
  · rintro ⟨hc, hl⟩
    have hp := tc_pos hc
    obtain ⟨h1, h2, h3, h4⟩ := (cond_hb hρ.ne' hp.1 hp.2 1).2 hc
    exact ⟨hp.2, hl, h1, h2, h3, h4⟩

lemma ord_hb {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (k : ℕ) : Hb.Ord ρ k a b ↔ Blind.OrdCond ρ k a b := by
  unfold Hb.Ord
  rw [cl_hb ha.ne', cl_hb (x := a) hρ.ne', cl_hb (x := b) hρ.ne']
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => exact Iff.rfl

lemma exists_oc {ρ x y : ℝ} (hρ : 0 < ρ) (hc : Blind.TermCond ρ 1 x y) (hl : y < x) :
    ∃ k, Blind.OrdCond ρ k x y :=
  let ⟨k, hk⟩ := exists_ord hρ ((tc_iff ρ 1 x y).1 hc) hl
  ⟨k, ((ho_iff hρ k x y).1 hk).2.2⟩

lemma oc_unique {ρ x y : ℝ} (hy : 0 < y) (hn : ¬ Blind.CommLen x y) {k j : ℕ}
    (hk : Blind.OrdCond ρ k x y) (hj : Blind.OrdCond ρ j x y) : k = j := by
  classical
  have hAB : ¬ (Blind.CommLen x ρ ∧ Blind.CommLen y ρ) := by
    rintro ⟨⟨q, hq⟩, ⟨p, hp⟩⟩
    apply hn
    have hp0 : (p : ℝ) ≠ 0 := by rintro h; rw [h, zero_mul] at hp; linarith
    refine ⟨q / p, ?_⟩
    rw [hq, hp]; push_cast; fsr
  have key : ∀ k, Blind.OrdCond ρ k x y → k =
      (if Blind.CommLen (Real.sqrt (x ^ 2 - y ^ 2)) x then
        (if Blind.CommLen x ρ then 1 else if Blind.CommLen y ρ then 2 else 3)
      else (if Blind.CommLen x ρ then 4 else if Blind.CommLen y ρ then 5 else 6)) := by
    intro k hk
    match k, hk with
    | 1, ⟨h1, h2⟩ => simp [h1, h2]
    | 2, ⟨h1, h2⟩ => simp [h1, h2, show ¬ Blind.CommLen x ρ from fun h => hAB ⟨h, h2⟩]
    | 3, ⟨h1, h2, h3⟩ => simp [h1, h2, h3]
    | 4, ⟨h1, h2⟩ => simp [h1, h2]
    | 5, ⟨h1, h2⟩ => simp [h1, h2, show ¬ Blind.CommLen x ρ from fun h => hAB ⟨h, h2⟩]
    | 6, ⟨h1, h2, h3⟩ => simp [h1, h2, h3]
    | 0, h => exact False.elim h
    | _ + 7, h => exact False.elim h
  rw [key k hk, key j hj]

/-! ## Book X equivalences -/

theorem c05_equiv : OldestOpen.Listed.r3u01.c05 ↔ OldestOpen.Listed.r3u01.Blind.c05 := ms_iff 1
theorem c06_equiv : OldestOpen.Listed.r3u01.c06 ↔ OldestOpen.Listed.r3u01.Blind.c06 := ms_iff 2
theorem c07_equiv : OldestOpen.Listed.r3u01.c07 ↔ OldestOpen.Listed.r3u01.Blind.c07 := ms_iff 3
theorem c08_equiv : OldestOpen.Listed.r3u01.c08 ↔ OldestOpen.Listed.r3u01.Blind.c08 := ms_iff 4
theorem c09_equiv : OldestOpen.Listed.r3u01.c09 ↔ OldestOpen.Listed.r3u01.Blind.c09 := ms_iff 5
theorem c10_equiv : OldestOpen.Listed.r3u01.c10 ↔ OldestOpen.Listed.r3u01.Blind.c10 := ms_iff 6
theorem c11_equiv : OldestOpen.Listed.r3u01.c11 ↔ OldestOpen.Listed.r3u01.Blind.c11 := ma_iff' 1
theorem c12_equiv : OldestOpen.Listed.r3u01.c12 ↔ OldestOpen.Listed.r3u01.Blind.c12 := ma_iff' 2
theorem c13_equiv : OldestOpen.Listed.r3u01.c13 ↔ OldestOpen.Listed.r3u01.Blind.c13 := ma_iff' 3
theorem c14_equiv : OldestOpen.Listed.r3u01.c14 ↔ OldestOpen.Listed.r3u01.Blind.c14 := ma_iff' 4
theorem c15_equiv : OldestOpen.Listed.r3u01.c15 ↔ OldestOpen.Listed.r3u01.Blind.c15 := ma_iff' 5
theorem c16_equiv : OldestOpen.Listed.r3u01.c16 ↔ OldestOpen.Listed.r3u01.Blind.c16 := ma_iff' 6

theorem c17_equiv : OldestOpen.Listed.r3u01.c17 ↔ OldestOpen.Listed.r3u01.Blind.c17 := by
  refine Iff.trans ?_ so_all_iff
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ k
    match k with
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | 0 => intro _ _ _ _ _ h; exact False.elim h
    | _ + 7 => intro _ _ _ _ _ h; exact False.elim h
  · intro h; exact ⟨h 1, h 2, h 3, h 4, h 5, h 6⟩

theorem c18_equiv : OldestOpen.Listed.r3u01.c18 ↔ OldestOpen.Listed.r3u01.Blind.c18 := by
  have e : OldestOpen.Listed.r3u01.c18 ↔ SK 2 ∧ SK 3 := Iff.rfl
  rw [e, sk_iff, sk_iff]
  constructor
  · rintro ⟨h2, h3⟩ ρ hρ z z' hz hz' hc
    have a2 := fun h => h2 ρ hρ z z' h hz' hc
    have a3 := fun h => h3 ρ hρ z z' h hz' hc
    exact ⟨hz.elim (fun h => Or.inl (a2 h)) (fun h => Or.inr (a3 h)), a2, a3⟩
  · intro h
    exact ⟨fun ρ hρ z z' hz hz' hc => (h ρ hρ z z' (Or.inl hz) hz' hc).2.1 hz,
      fun ρ hρ z z' hz hz' hc => (h ρ hρ z z' (Or.inr hz) hz' hc).2.2 hz⟩

theorem c19_equiv : OldestOpen.Listed.r3u01.c19 ↔ OldestOpen.Listed.r3u01.Blind.c19 := sk_iff 4
theorem c20_equiv : OldestOpen.Listed.r3u01.c20 ↔ OldestOpen.Listed.r3u01.Blind.c20 := sk_iff 5
theorem c21_equiv : OldestOpen.Listed.r3u01.c21 ↔ OldestOpen.Listed.r3u01.Blind.c21 := sk_iff 6

theorem c22_equiv : OldestOpen.Listed.r3u01.c22 ↔ OldestOpen.Listed.r3u01.Blind.c22 := by
  constructor
  · intro h ρ hρ A B hA hB hl
    have hd := sub_pos.2 hl
    rcases h ρ A B _ hρ (ra_iff.1 hA) (ma_iff.1 hB) hl (Real.sqrt_pos.2 hd) (Real.sq_sqrt hd.le)
      with h1 | h1
    · exact Or.inl (isSub_iff.2 h1)
    · exact Or.inr (isSub_iff.2 h1)
  · intro h ρ R M x hρ hR hM hl hx hxe
    have hs : Real.sqrt (R - M) = x := by rw [← hxe, Real.sqrt_sq hx.le]
    rcases h ρ hρ R M (ra_iff.2 hR) (ma_iff.2 hM) hl with h1 | h1 <;> rw [hs] at h1
    · exact Or.inl (isSub_iff.1 h1)
    · exact Or.inr (isSub_iff.1 h1)

theorem c23_equiv : OldestOpen.Listed.r3u01.c23 ↔ OldestOpen.Listed.r3u01.Blind.c23 := by
  constructor
  · intro h ρ hρ A B hA hB hl
    have hd := sub_pos.2 hl
    rcases h ρ A B _ hρ (ma_iff.1 hA) (ra_iff.1 hB) hl (Real.sqrt_pos.2 hd) (Real.sq_sqrt hd.le)
      with h1 | h1
    · exact Or.inl (isSub_iff.2 h1)
    · exact Or.inr (isSub_iff.2 h1)
  · intro h ρ M R x hρ hM hR hl hx hxe
    have hs : Real.sqrt (M - R) = x := by rw [← hxe, Real.sqrt_sq hx.le]
    rcases h ρ hρ M R (ma_iff.2 hM) (ra_iff.2 hR) hl with h1 | h1 <;> rw [hs] at h1
    · exact Or.inl (isSub_iff.1 h1)
    · exact Or.inr (isSub_iff.1 h1)

theorem c24_equiv : OldestOpen.Listed.r3u01.c24 ↔ OldestOpen.Listed.r3u01.Blind.c24 := by
  have cA : ∀ {ρ A B : ℝ}, Ha.MedialArea ρ A → Ha.MedialArea ρ B →
      (Blind.CommA B A ↔ Ha.Comm B A) := fun hA hB => (comm_iff (ma_pos hB) (ma_pos hA).le).symm
  constructor
  · intro h ρ hρ A B hA hB hn hl
    have hd := sub_pos.2 hl
    have hA' := ma_iff.1 hA
    have hB' := ma_iff.1 hB
    rcases h ρ A B _ hρ hA' hB' (fun c => hn ((cA hA' hB').2 c)) hl (Real.sqrt_pos.2 hd)
      (Real.sq_sqrt hd.le) with h1 | h1
    · exact Or.inl (isSub_iff.2 h1)
    · exact Or.inr (isSub_iff.2 h1)
  · intro h ρ M N x hρ hM hN hn hl hx hxe
    have hs : Real.sqrt (M - N) = x := by rw [← hxe, Real.sqrt_sq hx.le]
    rcases h ρ hρ M N (ma_iff.2 hM) (ma_iff.2 hN) (fun c => hn ((cA hM hN).1 c)) hl with h1 | h1 <;>
      rw [hs] at h1
    · exact Or.inl (isSub_iff.1 h1)
    · exact Or.inr (isSub_iff.1 h1)

theorem c25_equiv : OldestOpen.Listed.r3u01.c25 ↔ OldestOpen.Listed.r3u01.Blind.c25 := by
  constructor
  · rintro h ρ hρ z hz ⟨x, y, ht, he⟩
    obtain ⟨a, b, hK, hl, rfl⟩ := isSub_iff.1 hz
    exact h ρ a b x y hρ hK hl ((tc_iff ρ 1 x y).1 ht) he
  · intro h ρ a b c d hρ hab hl hcd he
    exact h ρ hρ (a - b) (isSub_iff.2 ⟨a, b, hab, hl, rfl⟩) ⟨c, d, (tc_iff ρ 1 c d).2 hcd, he⟩

theorem c26_equiv : OldestOpen.Listed.r3u01.c26 ↔ OldestOpen.Listed.r3u01.Blind.c26 := by
  constructor
  · intro h ρ hρ
    refine ⟨fun z k hm hs => ?_, fun z i j hi hj => ?_⟩
    · cases k with
      | zero => exact isSub_zero hs
      | succ k => exact absurd (h ρ hρ 0 (k + 1) z ((acls0 hρ).2 hm) ((acls_hb hρ k z).2 hs)) (by omega)
    · cases i with
      | zero => exact (isSub_zero hi).elim
      | succ i =>
        cases j with
        | zero => exact (isSub_zero hj).elim
        | succ j => exact h ρ hρ _ _ z ((acls_hb hρ i z).2 hi) ((acls_hb hρ j z).2 hj)
  · intro h ρ hρ i j x hi hj
    obtain ⟨h1, h2⟩ := h ρ hρ
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact absurd ((acls_hb hρ j x).1 hj) (h1 x _ ((acls0 hρ).1 hi))
    | succ i =>
      cases j with
      | zero => exact absurd ((acls_hb hρ i x).1 hi) (h1 x _ ((acls0 hρ).1 hj))
      | succ j => exact h2 x _ _ ((acls_hb hρ i x).1 hi) ((acls_hb hρ j x).1 hj)

theorem c27_equiv : OldestOpen.Listed.r3u01.c27 ↔ OldestOpen.Listed.r3u01.Blind.c27 := by
  constructor
  · intro h ρ hρ σ x y hσ hc hl
    have hp := tc_pos hc
    obtain ⟨a', b', hT, he, h1, h2, hr, ho⟩ :=
      h ρ σ x y hρ hσ.1 ((rl_hb hρ.ne' hσ.1).2 hσ) ((terms_hb hρ).2 ⟨hc, hl⟩)
    obtain ⟨hc', hl'⟩ := (terms_hb hρ).1 hT
    have hp' := tc_pos hc'
    exact ⟨a', b', he, hl', hc', (cl_hb hp.1.ne').1 h1, (cl_hb hp.2.ne').1 h2, hr,
      fun k hk => (ord_hb hρ hp'.1 k).1 ((ho k).2 ((ord_hb hρ hp.1 k).2 hk))⟩
  · intro h ρ r a b hρ hr hrl hT
    obtain ⟨hc, hl⟩ := (terms_hb hρ).1 hT
    have hp := tc_pos hc
    obtain ⟨a', b', he, hl', hc', h1, h2, hr', ho⟩ := h ρ hρ r a b ((rl_hb hρ.ne' hr).1 hrl) hc hl
    have hp' := tc_pos hc'
    refine ⟨a', b', (terms_hb hρ).2 ⟨hc', hl'⟩, he, (cl_hb hp.1.ne').2 h1, (cl_hb hp.2.ne').2 h2, hr',
      fun k => ⟨fun hk' => ?_, fun hk => (ord_hb hρ hp'.1 k).2 (ho k ((ord_hb hρ hp.1 k).1 hk))⟩⟩
    obtain ⟨j, hj⟩ := exists_oc hρ hc hl
    have hkj : k = j := oc_unique hp'.2 hc'.2.2.2 ((ord_hb hρ hp'.1 k).1 hk') (ho j hj)
    rw [ord_hb hρ hp.1, hkj]; exact hj

theorem c28_equiv : OldestOpen.Listed.r3u01.c28 ↔ OldestOpen.Listed.r3u01.Blind.c28 := by
  constructor
  · intro h ρ hρ σ x y hσ hc hl
    have hp := tc_pos hc
    obtain ⟨a', b', hT, he, h1, h2, hr, ho⟩ :=
      h ρ σ x y hρ hσ.1 ((rl_hb hρ.ne' hσ.1).2 hσ) ((terms_hb hρ).2 ⟨hc, hl⟩)
    obtain ⟨hc', hl'⟩ := (terms_hb hρ).1 hT
    have hp' := tc_pos hc'
    exact ⟨a', b', he, hl', hc', (cl_hb hp.1.ne').1 h1, (cl_hb hp.2.ne').1 h2, hr,
      fun k hk => (ord_hb hρ hp'.1 k).1 ((ho k).2 ((ord_hb hρ hp.1 k).2 hk))⟩
  · intro h ρ r a b hρ hr hrl hT
    obtain ⟨hc, hl⟩ := (terms_hb hρ).1 hT
    have hp := tc_pos hc
    obtain ⟨a', b', he, hl', hc', h1, h2, hr', ho⟩ := h ρ hρ r a b ((rl_hb hρ.ne' hr).1 hrl) hc hl
    have hp' := tc_pos hc'
    refine ⟨a', b', (terms_hb hρ).2 ⟨hc', hl'⟩, he, (cl_hb hp.1.ne').2 h1, (cl_hb hp.2.ne').2 h2, hr',
      fun k => ⟨fun hk' => ?_, fun hk => (ord_hb hρ hp'.1 k).2 (ho k ((ord_hb hρ hp.1 k).1 hk))⟩⟩
    obtain ⟨j, hj⟩ := exists_oc hρ hc hl
    have hkj : k = j := oc_unique hp'.2 hc'.2.2.2 ((ord_hb hρ hp'.1 k).1 hk') (ho j hj)
    rw [ord_hb hρ hp.1, hkj]; exact hj

theorem c29_equiv : OldestOpen.Listed.r3u01.c29 ↔ OldestOpen.Listed.r3u01.Blind.c29 := by
  constructor
  · intro h ρ hρ x y x' y' h1 hl h2 hl' c1 c2 hr
    have p1 := tc_pos h1
    have p2 := tc_pos h2
    have hs : 0 < Real.sqrt ((x - y) * (x' + y')) :=
      Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))
    exact (rl_hb hρ.ne' hs).1 (h ρ x y x' y' hρ ((terms_hb hρ).2 ⟨h1, hl⟩) ((terms_hb hρ).2 ⟨h2, hl'⟩)
      ((cl_hb p1.1.ne').2 c1) ((cl_hb p1.2.ne').2 c2) hr)
  · intro h ρ a b a' b' hρ t1 t2 c1 c2 hr
    obtain ⟨h1, hl⟩ := (terms_hb hρ).1 t1
    obtain ⟨h2, hl'⟩ := (terms_hb hρ).1 t2
    have p1 := tc_pos h1
    have p2 := tc_pos h2
    have hs : 0 < Real.sqrt ((a - b) * (a' + b')) :=
      Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))
    exact (rl_hb hρ.ne' hs).2 (h ρ hρ a b a' b' h1 hl h2 hl' ((cl_hb p1.1.ne').1 c1)
      ((cl_hb p1.2.ne').1 c2) hr)

theorem c30_equiv : OldestOpen.Listed.r3u01.c30 ↔ OldestOpen.Listed.r3u01.Blind.c30 := by
  constructor
  · intro h ρ hρ
    obtain ⟨x, y, hx, hy, h1, h2, h3⟩ := h ρ hρ
    exact ⟨x, y, ⟨hx, fun h => h1 ((rl_hb hρ.ne' hx).2 ⟨hx, h⟩)⟩,
      ⟨hy, fun h => h2 ((rl_hb hρ.ne' hy).2 ⟨hy, h⟩)⟩, (ra_hb hρ.ne' (mul_pos hx hy)).1 h3⟩
  · intro h ρ hρ
    obtain ⟨x, y, ⟨hx, h1⟩, ⟨hy, h2⟩, h3⟩ := h ρ hρ
    exact ⟨x, y, hx, hy, fun h => h1 ((rl_hb hρ.ne' hx).1 h).2, fun h => h2 ((rl_hb hρ.ne' hy).1 h).2,
      (ra_hb hρ.ne' (mul_pos hx hy)).2 h3⟩

/-! ## Book XI -/

open Module

namespace XI

open OldestOpen.Listed.r3u01.Hb (Sp)

lemma fr3 : finrank ℝ Sp = 3 := finrank_euclideanSpace_fin

lemma pt_of {L : AffineSubspace ℝ Sp} (h : 0 < finrank ℝ L.direction) : ∃ p, p ∈ L := by
  have hne : L ≠ ⊥ := by
    rintro rfl; rw [AffineSubspace.direction_bot, finrank_bot] at h; exact lt_irrefl 0 h
  exact (AffineSubspace.nonempty_iff_ne_bot L).2 hne

lemma vec_of {K : Submodule ℝ Sp} (h : 0 < finrank ℝ K) : ∃ v ∈ K, v ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (by rintro rfl; rw [finrank_bot] at h; exact lt_irrefl 0 h)

lemma ptL {L : AffineSubspace ℝ Sp} (h : Hb.IsLine L) : ∃ p, p ∈ L := pt_of (by rw [h]; norm_num)

lemma eq_span {K : Submodule ℝ Sp} (h : finrank ℝ K = 1) {v : Sp} (hv : v ∈ K) (h0 : v ≠ 0) :
    K = ℝ ∙ v :=
  (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
    (by rw [finrank_span_singleton h0, h])).symm

lemma le_of_two {L M : AffineSubspace ℝ Sp} (hL : Hb.IsLine L) {p q : Sp} (hpL : p ∈ L)
    (hqL : q ∈ L) (hpq : p ≠ q) (hpM : p ∈ M) (hqM : q ∈ M) : L ≤ M := by
  have hv : q -ᵥ p ∈ L.direction := AffineSubspace.vsub_mem_direction hqL hpL
  have hs := eq_span hL hv (vsub_ne_zero.2 hpq.symm)
  intro r hr
  have hr' : r -ᵥ p ∈ L.direction := AffineSubspace.vsub_mem_direction hr hpL
  rw [hs, Submodule.mem_span_singleton] at hr'
  obtain ⟨t, ht⟩ := hr'
  have : r -ᵥ p ∈ M.direction :=
    ht ▸ Submodule.smul_mem _ t (AffineSubspace.vsub_mem_direction hqM hpM)
  rw [← vsub_vadd r p]; exact AffineSubspace.vadd_mem_of_mem_direction this hpM

lemma inf_bot {K₁ K₂ : Submodule ℝ Sp} (h1 : finrank ℝ K₁ = 1) (h2 : finrank ℝ K₂ = 1)
    (hne : K₁ ≠ K₂) : K₁ ⊓ K₂ = ⊥ := by
  by_contra hb
  have hpos : 0 < finrank ℝ ↥(K₁ ⊓ K₂) :=
    Nat.pos_of_ne_zero (fun e => hb (Submodule.finrank_eq_zero.1 e))
  have m1 := Submodule.finrank_mono (inf_le_left : K₁ ⊓ K₂ ≤ K₁)
  have m2 := Submodule.finrank_mono (inf_le_right : K₁ ⊓ K₂ ≤ K₂)
  have e1 : K₁ ⊓ K₂ = K₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  have e2 : K₁ ⊓ K₂ = K₂ := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
  exact hne (e1.symm.trans e2)

lemma plane_of_ncol {a b c : Sp} (h : ¬ Collinear ℝ {a, b, c}) :
    Hb.IsPlane (affineSpan ℝ {a, b, c}) := by
  have hi := affineIndependent_iff_not_collinear_set.2 h
  have := hi.finrank_vectorSpan (n := 2) (by simp)
  have hr : Set.range ![a, b, c] = {a, b, c} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  unfold Hb.IsPlane; rw [direction_affineSpan, ← hr]; exact this

lemma par_dir {L M : AffineSubspace ℝ Sp} (hL : Hb.IsLine L) (hM : Hb.IsLine M) (h : Hb.ParL L M) :
    L.direction = M.direction := by
  obtain ⟨⟨P, hP, hLP, hMP⟩, hn⟩ := h
  by_contra hd
  have hs := Submodule.finrank_sup_add_finrank_inf_eq L.direction M.direction
  rw [inf_bot hL hM hd, finrank_bot] at hs
  have he : L.direction ⊔ M.direction = P.direction := by
    unfold Hb.IsLine at hL hM; unfold Hb.IsPlane at hP
    exact Submodule.eq_of_le_of_finrank_eq
      (sup_le (AffineSubspace.direction_le hLP) (AffineSubspace.direction_le hMP)) (by omega)
  obtain ⟨p, hp⟩ := ptL hL; obtain ⟨q, hq⟩ := ptL hM
  have hqp : q -ᵥ p ∈ L.direction ⊔ M.direction :=
    he ▸ AffineSubspace.vsub_mem_direction (hMP hq) (hLP hp)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hqp
  refine hn ⟨y +ᵥ p, AffineSubspace.vadd_mem_of_mem_direction hy hp, ?_⟩
  have e : y +ᵥ p = (-z) +ᵥ q := by
    have : y = q -ᵥ p - z := by rw [← hyz]; abel
    rw [this, vadd_eq_add, vadd_eq_add, vsub_eq_sub]; abel
  rw [e]; exact AffineSubspace.vadd_mem_of_mem_direction (M.direction.neg_mem hz) hq

lemma par_of_dir {L M : AffineSubspace ℝ Sp} (hL : Hb.IsLine L) (hM : Hb.IsLine M)
    (hd : L.direction = M.direction) (hne : L ≠ M) : Hb.ParL L M := by
  refine ⟨?_, fun ⟨r, hr1, hr2⟩ => hne (AffineSubspace.ext_of_direction_eq hd ⟨r, hr1, hr2⟩)⟩
  obtain ⟨o, ho⟩ := ptL hL; obtain ⟨p, hp⟩ := ptL hM
  obtain ⟨v, hv, hv0⟩ := vec_of (K := L.direction) (by rw [hL]; norm_num)
  have hpL : p ∉ L := fun h => hne (AffineSubspace.ext_of_direction_eq hd ⟨p, h, hp⟩)
  have hoo : o ≠ v +ᵥ o := by intro h; apply hv0; simpa using h
  have hvL : v +ᵥ o ∈ L := AffineSubspace.vadd_mem_of_mem_direction hv ho
  have hncol : ¬ Collinear ℝ {o, v +ᵥ o, p} := by
    intro hc
    exact hpL ((affineSpan_pair_le_of_mem_of_mem ho hvL)
      (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hoo))
  have hoP : o ∈ affineSpan ℝ {o, v +ᵥ o, p} := mem_affineSpan ℝ (by simp)
  have hvP : v +ᵥ o ∈ affineSpan ℝ {o, v +ᵥ o, p} := mem_affineSpan ℝ (by simp)
  have hpP : p ∈ affineSpan ℝ {o, v +ᵥ o, p} := mem_affineSpan ℝ (by simp)
  have hvd : v ∈ (affineSpan ℝ {o, v +ᵥ o, p}).direction := by
    simpa using AffineSubspace.vsub_mem_direction hvP hoP
  have hpp : p ≠ v +ᵥ p := by intro h; apply hv0; simpa using h
  exact ⟨_, plane_of_ncol hncol, le_of_two hL ho hvL hoo hoP hvP,
    le_of_two hM hp (AffineSubspace.vadd_mem_of_mem_direction (hd ▸ hv) hp) hpp hpP
      (AffineSubspace.vadd_mem_of_mem_direction hvd hpP)⟩

lemma inter_line {P Q : AffineSubspace ℝ Sp} (hP : Hb.IsPlane P) (hQ : Hb.IsPlane Q) (hne : P ≠ Q)
    (hm : Hb.Meet P Q) : Hb.IsLine (P ⊓ Q) := by
  obtain ⟨o, hoP, hoQ⟩ := hm
  unfold Hb.IsLine; rw [AffineSubspace.direction_inf_of_mem_inf (⟨hoP, hoQ⟩ : o ∈ P ⊓ Q)]
  unfold Hb.IsPlane at hP hQ
  have hs := Submodule.finrank_sup_add_finrank_inf_eq P.direction Q.direction
  have h3 : finrank ℝ ↥(P.direction ⊔ Q.direction) ≤ 3 := (Submodule.finrank_le _).trans_eq fr3
  have h2 : finrank ℝ ↥(P.direction ⊔ Q.direction) ≠ 2 := by
    intro e
    have e1 := Submodule.eq_of_le_of_finrank_eq (le_sup_left : P.direction ≤ _) (by rw [hP, e])
    have e2 := Submodule.eq_of_le_of_finrank_eq (le_sup_right : Q.direction ≤ _) (by rw [hQ, e])
    exact hne (AffineSubspace.ext_of_direction_eq (e1.trans e2.symm) ⟨o, hoP, hoQ⟩)
  have h2' := Submodule.finrank_mono (le_sup_left : P.direction ≤ P.direction ⊔ Q.direction)
  omega

/-! ### Translations -/

lemma perp_iff (L P : AffineSubspace ℝ Sp) : Blind.PerpTo L P ↔ Hb.RightLP L P :=
  ⟨fun h => ⟨h.1, Submodule.isOrtho_iff_inner_eq.2 h.2⟩,
    fun h => ⟨h.1, Submodule.isOrtho_iff_inner_eq.1 h.2⟩⟩

lemma parL_iff {L M : AffineSubspace ℝ Sp} (hL : Hb.IsLine L) (hM : Hb.IsLine M) :
    Hb.ParL L M ↔ Blind.ParLines L M := by
  constructor
  · intro h
    have hd := par_dir hL hM h
    obtain ⟨p, hp⟩ := ptL hL
    obtain ⟨q, hq⟩ := ptL hM
    refine ⟨hL, hM, fun e => h.2 ⟨p, hp, e ▸ hp⟩, ?_⟩
    refine AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.2 ⟨hd, ?_⟩
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e] at hp; exact absurd hp (AffineSubspace.notMem_bot _ _ p)
    · rw [e] at hq; exact absurd hq (AffineSubspace.notMem_bot _ _ q)
  · intro h
    exact par_of_dir hL hM h.2.2.2.direction_eq h.2.2.1

lemma disj_iff (P Q : AffineSubspace ℝ Sp) : Disjoint (P : Set Sp) (Q : Set Sp) ↔ Hb.ParP P Q :=
  ⟨fun h ⟨_, h1, h2⟩ => Set.disjoint_left.1 h h1 h2,
    fun h => Set.disjoint_left.2 fun x h1 h2 => h ⟨x, h1, h2⟩⟩

lemma pp_iff (Q P : AffineSubspace ℝ Sp) : Hb.RightPP Q P ↔ Blind.PlanePerp Q P := by
  constructor
  · rintro ⟨⟨hne, o, hoQ, hoP⟩, h⟩
    refine ⟨hne, ⟨o, hoQ, hoP⟩, fun u hu hw v hv => ?_⟩
    by_cases hu0 : u = 0
    · subst hu0; simp [Blind.ip]
    have hMd : (AffineSubspace.mk' o (ℝ ∙ u)).direction = ℝ ∙ u := AffineSubspace.direction_mk' _ _
    have hM : Hb.IsLine (AffineSubspace.mk' o (ℝ ∙ u)) := by
      unfold Hb.IsLine; rw [hMd]; exact finrank_span_singleton hu0
    have hMQ : AffineSubspace.mk' o (ℝ ∙ u) ≤ Q := by
      intro p hp
      rw [AffineSubspace.mem_mk'] at hp
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hp
      have : p -ᵥ o ∈ Q.direction := ht ▸ Submodule.smul_mem _ t hu
      rw [← vsub_vadd p o]; exact AffineSubspace.vadd_mem_of_mem_direction this hoQ
    have hRL : Hb.RightLL (AffineSubspace.mk' o (ℝ ∙ u)) (Q ⊓ P) := by
      refine ⟨⟨o, AffineSubspace.self_mem_mk' _ _, ⟨hoQ, hoP⟩⟩, ?_⟩
      rw [hMd]
      refine Submodule.isOrtho_iff_inner_eq.2 fun a ha w hw' => ?_
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [inner_smul_left]; exact mul_eq_zero_of_right _ (hw w hw')
    have ho := (h _ hM hMQ hRL).2
    rw [hMd] at ho
    exact Submodule.isOrtho_iff_inner_eq.1 ho u (Submodule.mem_span_singleton_self u) v hv
  · rintro ⟨hne, hm, h⟩
    refine ⟨⟨hne, hm⟩, fun M _ hMQ hRL => ⟨?_, ?_⟩⟩
    · obtain ⟨p, hpM, hp⟩ := hRL.1
      exact ⟨p, hpM, ((AffineSubspace.mem_inf_iff _ _ _).1 hp).2⟩
    · exact Submodule.isOrtho_iff_inner_eq.2 fun u hu v hv =>
        h u (AffineSubspace.direction_le hMQ hu)
          (fun w hw => Submodule.isOrtho_iff_inner_eq.1 hRL.2 u hu w hw) v hv

lemma col_iff {A E B : Sp} (hAB : A ≠ B) : Collinear ℝ {A, E, B} ↔ E ∈ line[ℝ, A, B] := by
  constructor
  · intro hc; exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAB
  · intro h
    have := collinear_insert_of_mem_affineSpan_pair h
    rwa [Set.insert_comm] at this

end XI

open XI

theorem c34_equiv : OldestOpen.Listed.r3u01.c34 ↔ OldestOpen.Listed.r3u01.Blind.c34 :=
  ⟨fun h P Q hP hQ hne hm => h P Q hP hQ ⟨hne, hm⟩, fun h P Q hP hQ hc => h P Q hP hQ hc.1 hc.2⟩

theorem c37_equiv : OldestOpen.Listed.r3u01.c37 ↔ OldestOpen.Listed.r3u01.Blind.c37 :=
  ⟨fun h P L M hP hL hM hne h1 h2 => (parL_iff hL hM).1
      (h L M P hL hM hP hne ((perp_iff _ _).1 h1) ((perp_iff _ _).1 h2)),
    fun h L M P hL hM hP hne h1 h2 => (parL_iff hL hM).2
      (h P L M hP hL hM hne ((perp_iff _ _).2 h1) ((perp_iff _ _).2 h2))⟩

theorem c39_equiv : OldestOpen.Listed.r3u01.c39 ↔ OldestOpen.Listed.r3u01.Blind.c39 :=
  ⟨fun h P L M hP hpar h1 => (perp_iff _ _).2 (h L M P hpar.1 hpar.2.1 hP
      ((parL_iff hpar.1 hpar.2.1).2 hpar) ((perp_iff _ _).1 h1)),
    fun h L M P hL hM hP hpar h1 => (perp_iff _ _).1 (h P L M hP ((parL_iff hL hM).1 hpar)
      ((perp_iff _ _).2 h1))⟩

theorem c40_equiv : OldestOpen.Listed.r3u01.c40 ↔ OldestOpen.Listed.r3u01.Blind.c40 :=
  ⟨fun h L M N h1 h2 hn => (parL_iff h1.1 h2.1).1 (h L M N h1.1 h2.1 h1.2.1
      ((parL_iff h1.1 h1.2.1).2 h1) ((parL_iff h2.1 h2.2.1).2 h2) hn),
    fun h L M N hL hM hN h1 h2 hn => (parL_iff hL hM).2 (h L M N ((parL_iff hL hN).1 h1)
      ((parL_iff hM hN).1 h2) hn)⟩

theorem c45_equiv : OldestOpen.Listed.r3u01.c45 ↔ OldestOpen.Listed.r3u01.Blind.c45 :=
  ⟨fun h L P Q hL hP hQ hne h1 h2 => (disj_iff P Q).2
      (h L P Q hL hP hQ hne ((perp_iff _ _).1 h1) ((perp_iff _ _).1 h2)),
    fun h L P Q hL hP hQ hne h1 h2 => (disj_iff P Q).1
      (h L P Q hL hP hQ hne ((perp_iff _ _).2 h1) ((perp_iff _ _).2 h2))⟩

theorem c47_equiv : OldestOpen.Listed.r3u01.c47 ↔ OldestOpen.Listed.r3u01.Blind.c47 := by
  constructor
  · intro h P Q R hP hQ hR hd m1 m2
    have hPR : P ≠ R := by
      rintro rfl; obtain ⟨x, h1, h2⟩ := m2; exact Set.disjoint_left.1 hd h2 h1
    have hQR : Q ≠ R := by
      rintro rfl; obtain ⟨x, h1, h2⟩ := m1; exact Set.disjoint_left.1 hd h1 h2
    exact (parL_iff (inter_line hP hR hPR m1) (inter_line hQ hR hQR m2)).1
      (h P Q R hP hQ hR ((disj_iff P Q).1 hd) ⟨hPR, m1⟩ ⟨hQR, m2⟩)
  · intro h P Q R hP hQ hR hpq c1 c2
    exact (parL_iff (inter_line hP hR c1.1 c1.2) (inter_line hQ hR c2.1 c2.2)).2
      (h P Q R hP hQ hR ((disj_iff P Q).2 hpq) c1.2 c2.2)

theorem c48_equiv : OldestOpen.Listed.r3u01.c48 ↔ OldestOpen.Listed.r3u01.Blind.c48 := by
  have ne : ∀ {P₁ P₃ : AffineSubspace ℝ Hb.Sp} {A B : Hb.Sp}, Hb.ParP P₁ P₃ → A ∈ P₁ → B ∈ P₃ → A ≠ B :=
    fun h hA hB e => h ⟨_, hA, e ▸ hB⟩
  constructor
  · intro h P₁ P₂ P₃ h1 h2 h3 d12 d23 d13 A X B C Y D hA hX hB hC hY hD cA cC
    have p12 := (disj_iff _ _).1 d12
    have p23 := (disj_iff _ _).1 d23
    have p13 := (disj_iff _ _).1 d13
    exact h P₁ P₂ P₃ A X B C Y D h1 h2 h3 p12 p23 p13 hA hX hB hC hY hD
      ((col_iff (ne p13 hA hB)).1 cA) ((col_iff (ne p13 hC hD)).1 cC)
  · intro h P₁ P₂ P₃ A E B C F D h1 h2 h3 p12 p23 p13 hA hE hB hC hF hD eA eC
    exact h P₁ P₂ P₃ h1 h2 h3 ((disj_iff _ _).2 p12) ((disj_iff _ _).2 p23) ((disj_iff _ _).2 p13)
      A E B C F D hA hE hB hC hF hD ((col_iff (ne p13 hA hB)).2 eA) ((col_iff (ne p13 hC hD)).2 eC)

theorem c49_equiv : OldestOpen.Listed.r3u01.c49 ↔ OldestOpen.Listed.r3u01.Blind.c49 :=
  ⟨fun h L P hL hP h1 Q hQ hLQ => (pp_iff Q P).1 (h L P hL hP ((perp_iff _ _).1 h1) Q hQ hLQ),
    fun h L P hL hP h1 Q hQ hLQ => (pp_iff Q P).2 (h L P hL hP ((perp_iff _ _).2 h1) Q hQ hLQ)⟩

theorem c50_equiv : OldestOpen.Listed.r3u01.c50 ↔ OldestOpen.Listed.r3u01.Blind.c50 :=
  ⟨fun h P Q R hP hQ hR hne hm h1 h2 =>
      (perp_iff _ _).2 (h Q R P hQ hR hP ⟨hne, hm⟩ ((pp_iff _ _).2 h1) ((pp_iff _ _).2 h2)).2,
    fun h Q₁ Q₂ P hQ₁ hQ₂ hP hc h1 h2 => ⟨inter_line hQ₁ hQ₂ hc.1 hc.2,
      (perp_iff _ _).1 (h P Q₁ Q₂ hP hQ₁ hQ₂ hc.1 hc.2 ((pp_iff _ _).1 h1) ((pp_iff _ _).1 h2))⟩⟩

lemma scon_iff {S : Set OldestOpen.Listed.r3u01.Hb.Sp} {p : OldestOpen.Listed.r3u01.Hb.Sp} :
    OldestOpen.Listed.r3u01.Hb.SCon S p ↔ OldestOpen.Listed.r3u01.Blind.Con3 S p := by
  constructor
  · intro h
    induction h with
    | base h => exact .base h
    | lineLine _ _ _ _ h1 h2 h3 h4 h5 ia ib ic id => exact .lineLine ia ib ic id h1 h2 h3 h4 h5
    | lineCircle _ _ _ _ _ h1 h2 h3 ia ib ic id ie => exact .lineCircle ia ib ic id ie h1 h2 h3
    | circleCircle _ _ _ _ _ _ _ h1 h2 h3 h4 i1 i2 i3 i4 i5 i6 i7 =>
      exact .circleCircle i1 i2 i3 i4 i5 i6 i7 h1 h2 h3 h4
  · intro h
    induction h with
    | base h => exact .base h
    | lineLine _ _ _ _ h1 h2 h3 h4 h5 ia ib ic id => exact .lineLine ia ib ic id h1 h2 h3 h4 h5
    | lineCircle _ _ _ _ _ h1 h2 h3 ia ib ic id ie => exact .lineCircle ia ib ic id ie h1 h2 h3
    | circleCircle _ _ _ _ _ _ _ h1 h2 h3 h4 i1 i2 i3 i4 i5 i6 i7 =>
      exact .circleCircle i1 i2 i3 i4 i5 i6 i7 h1 h2 h3 h4

theorem c42_equiv : OldestOpen.Listed.r3u01.c42 ↔ OldestOpen.Listed.r3u01.Blind.c42 := by
  simp only [OldestOpen.Listed.r3u01.c42, OldestOpen.Listed.r3u01.Blind.c42, scon_iff,
    OldestOpen.Listed.r3u01.Blind.ip]

theorem c43_equiv : OldestOpen.Listed.r3u01.c43 ↔ OldestOpen.Listed.r3u01.Blind.c43 := by
  simp only [OldestOpen.Listed.r3u01.c43, OldestOpen.Listed.r3u01.Blind.c43, scon_iff,
    OldestOpen.Listed.r3u01.Blind.ip]

end OldestOpen.Fidelity.r3u01
