import OldestOpen.Listed.r2u10a
import OldestOpen.Listed.r2u10b
import OldestOpen.Fidelity.r2u10Blind

/-!
# Fidelity check for unit r2u10 (Euclid, *Elements* X.41 – X.86)

Equivalences `cNN_equiv : OldestOpen.Listed.r2u10.cNN ↔ OldestOpen.Listed.r2u10.Blind.cNN`. Each proof rewrites
one statement into the other: the notions of Book X (commensurable, rational, medial, the six irrationals by
addition, the binomials by order) are matched definition by definition, and a statement made relative to a
rational line `σ` is moved to the line set out `ρ` (they give the same rational lines and areas).

Not proved here: c09 – c14 (the blind side finds only the whole binomial line, the main side also its point of
division), c15, c34, c35 (the main side states a further clause of the source).
-/

namespace OldestOpen.Listed.r2u10.Fid

open OldestOpen.Listed.r2u10

/-! ## Commensurability -/

lemma cl_trans {x y z : ℝ} : Blind.CommLen x y → Blind.CommLen y z → Blind.CommLen x z := by
  rintro ⟨p, rfl⟩ ⟨q, rfl⟩
  exact ⟨p * q, by push_cast; ring⟩

lemma cl_symm {x y : ℝ} (hx : x ≠ 0) : Blind.CommLen x y → Blind.CommLen y x := by
  rintro ⟨p, rfl⟩
  have hp : (p : ℝ) ≠ 0 := left_ne_zero_of_mul hx
  exact ⟨p⁻¹, by push_cast; rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]⟩

lemma cl_cs {x y : ℝ} : Blind.CommLen x y → Blind.CommSq x y := by
  rintro ⟨p, rfl⟩
  exact ⟨p ^ 2, by push_cast; ring⟩

lemma cs_trans {x y z : ℝ} (h1 : Blind.CommSq x y) (h2 : Blind.CommSq y z) : Blind.CommSq x z :=
  cl_trans (x := x ^ 2) (y := y ^ 2) (z := z ^ 2) h1 h2

lemma cs_symm {x y : ℝ} (hx : x ≠ 0) (h : Blind.CommSq x y) : Blind.CommSq y x :=
  cl_symm (x := x ^ 2) (y := y ^ 2) (pow_ne_zero 2 hx) h

lemma cl_iff_q {x y : ℝ} (hy : y ≠ 0) : Blind.CommLen x y ↔ HalfB.IsQ (x / y) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, by rw [mul_div_assoc, div_self hy, mul_one]⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [hq, div_mul_cancel₀ x hy]⟩

/-- Half a's `Comm` (positive rational ratio). -/
lemma ac_iff {x y : ℝ} (hy : 0 < y) : Comm x y ↔ 0 < x ∧ Blind.CommLen x y := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨mul_pos (by exact_mod_cast hq) hy, q, rfl⟩
  · rintro ⟨hx, q, rfl⟩
    refine ⟨q, ?_, rfl⟩
    have : (0 : ℝ) < q := by
      by_contra h
      push_neg at h
      nlinarith
    exact_mod_cast this

lemma ac_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Comm x y ↔ Blind.CommLen x y := by
  rw [ac_iff hy]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-! ## Half a's notions in the blind terms -/

variable {ρ : ℝ}

lemma a_rl (hρ : 0 < ρ) {x : ℝ} : RatLine ρ x ↔ Blind.RatLine ρ x := by
  unfold RatLine Blind.RatLine
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, ((ac_iff (by positivity)).1 h).2⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, (ac_iff (by positivity)).2 ⟨by positivity, h⟩⟩

lemma a_ra (hρ : 0 < ρ) {A : ℝ} : RatArea ρ A ↔ Blind.RatArea ρ A := by
  unfold RatArea Blind.RatArea
  constructor
  · rintro ⟨hA, h⟩; exact ⟨hA, ((ac_iff (by positivity)).1 h).2⟩
  · rintro ⟨hA, h⟩; exact ⟨hA, (ac_iff (by positivity)).2 ⟨hA, h⟩⟩

lemma rl_cs {x y : ℝ} (hx : Blind.RatLine ρ x) (hy : Blind.RatLine ρ y) : Blind.CommSq x y :=
  cs_trans hx.2 (cs_symm hy.1.ne' hy.2)

lemma a_ma (hρ : 0 < ρ) {A : ℝ} : MedialArea ρ A ↔ Blind.MedArea ρ A := by
  unfold MedialArea Blind.MedArea
  simp only [a_rl hρ]
  constructor
  · rintro ⟨x, y, hx, hy, hn, rfl⟩
    exact ⟨x, y, hx, hy, ⟨rl_cs hx hy, fun h => hn ((ac_pos hx.1 hy.1).2 h)⟩, rfl⟩
  · rintro ⟨x, y, hx, hy, ⟨-, hn⟩, rfl⟩
    exact ⟨x, y, hx, hy, fun h => hn ((ac_pos hx.1 hy.1).1 h), rfl⟩

lemma a_ml (hρ : 0 < ρ) {x : ℝ} : MedialLine ρ x ↔ Blind.MedLine ρ x := by
  unfold MedialLine Blind.MedLine; rw [a_ma hρ]

/-- Half a's terms of the six irrationals by addition, indexed as the blind `AddCond`. -/
def ATerms : ℕ → ℝ → ℝ → ℝ → Prop
  | 1 => BinTerms
  | 2 => FirstBimedTerms
  | 3 => SecondBimedTerms
  | 4 => MajorTerms
  | 5 => RatMedTerms
  | 6 => TwoMedTerms
  | _ => fun _ _ _ => False

lemma aterms (hρ : 0 < ρ) : ∀ (k : ℕ) (a b : ℝ), ATerms k ρ a b ↔ Blind.AddCond ρ k a b
  | 0, _, _ => Iff.rfl
  | 1, a, b => by
    show BinTerms ρ a b ↔ _
    unfold BinTerms
    simp only [Blind.AddCond, Blind.CommSqOnly, a_rl hρ]
    constructor
    · rintro ⟨hx, hy, hn⟩
      exact ⟨hx, hy, rl_cs hx hy, fun h => hn ((ac_pos hx.1 hy.1).2 h)⟩
    · rintro ⟨hx, hy, -, hn⟩
      exact ⟨hx, hy, fun h => hn ((ac_pos hx.1 hy.1).1 h)⟩
  | 2, a, b => by
    show FirstBimedTerms ρ a b ↔ _
    unfold FirstBimedTerms
    simp only [Blind.AddCond, Blind.CommSqOnly, a_ml hρ, a_ra hρ]
    constructor
    · rintro ⟨ha, hb, hc, hn, hr⟩
      exact ⟨ha, hb, ⟨(ac_pos (pow_pos ha.1 2) (pow_pos hb.1 2)).1 hc,
        fun h => hn ((ac_pos ha.1 hb.1).2 h)⟩, hr⟩
    · rintro ⟨ha, hb, ⟨hc, hn⟩, hr⟩
      exact ⟨ha, hb, (ac_pos (pow_pos ha.1 2) (pow_pos hb.1 2)).2 hc,
        fun h => hn ((ac_pos ha.1 hb.1).1 h), hr⟩
  | 3, a, b => by
    show SecondBimedTerms ρ a b ↔ _
    unfold SecondBimedTerms
    simp only [Blind.AddCond, Blind.CommSqOnly, a_ml hρ, a_ma hρ]
    constructor
    · rintro ⟨ha, hb, hc, hn, hr⟩
      exact ⟨ha, hb, ⟨(ac_pos (pow_pos ha.1 2) (pow_pos hb.1 2)).1 hc,
        fun h => hn ((ac_pos ha.1 hb.1).2 h)⟩, hr⟩
    · rintro ⟨ha, hb, ⟨hc, hn⟩, hr⟩
      exact ⟨ha, hb, (ac_pos (pow_pos ha.1 2) (pow_pos hb.1 2)).2 hc,
        fun h => hn ((ac_pos ha.1 hb.1).1 h), hr⟩
  | 4, a, b => by
    show MajorTerms ρ a b ↔ _
    unfold MajorTerms
    simp only [Blind.AddCond, a_ra hρ, a_ma hρ]
    constructor
    · rintro ⟨ha, hb, hc, h1, h2⟩
      exact ⟨ha, hb, fun h => hc ((ac_pos (pow_pos ha 2) (pow_pos hb 2)).2 h), h1, h2⟩
    · rintro ⟨ha, hb, hc, h1, h2⟩
      exact ⟨ha, hb, fun h => hc ((ac_pos (pow_pos ha 2) (pow_pos hb 2)).1 h), h1, h2⟩
  | 5, a, b => by
    show RatMedTerms ρ a b ↔ _
    unfold RatMedTerms
    simp only [Blind.AddCond, a_ra hρ, a_ma hρ]
    constructor
    · rintro ⟨ha, hb, hc, h1, h2⟩
      exact ⟨ha, hb, fun h => hc ((ac_pos (pow_pos ha 2) (pow_pos hb 2)).2 h), h1, h2⟩
    · rintro ⟨ha, hb, hc, h1, h2⟩
      exact ⟨ha, hb, fun h => hc ((ac_pos (pow_pos ha 2) (pow_pos hb 2)).1 h), h1, h2⟩
  | 6, a, b => by
    show TwoMedTerms ρ a b ↔ _
    unfold TwoMedTerms
    simp only [Blind.AddCond, a_ma hρ]
    constructor
    · rintro ⟨ha, hb, hc, h1, h2, h3⟩
      have hS : 0 < a ^ 2 + b ^ 2 := by positivity
      exact ⟨ha, hb, fun h => hc ((ac_pos (pow_pos ha 2) (pow_pos hb 2)).2 h), h1, h2,
        fun h => h3 ((ac_pos hS (mul_pos ha hb)).2 (cl_symm (mul_pos ha hb).ne' h))⟩
    · rintro ⟨ha, hb, hc, h1, h2, h3⟩
      have hS : 0 < a ^ 2 + b ^ 2 := by positivity
      exact ⟨ha, hb, fun h => hc ((ac_pos (pow_pos ha 2) (pow_pos hb 2)).1 h), h1, h2,
        fun h => h3 (cl_symm hS.ne' ((ac_pos hS (mul_pos ha hb)).1 h))⟩
  | _ + 7, _, _ => Iff.rfl

lemma addcond_pos : ∀ (k : ℕ) (x y : ℝ), Blind.AddCond ρ k x y → 0 < x ∧ 0 < y
  | 0, _, _, h => False.elim h
  | 1, _, _, h => ⟨h.1.1, h.2.1.1⟩
  | 2, _, _, h => ⟨h.1.1, h.2.1.1⟩
  | 3, _, _, h => ⟨h.1.1, h.2.1.1⟩
  | 4, _, _, h => ⟨h.1, h.2.1⟩
  | 5, _, _, h => ⟨h.1, h.2.1⟩
  | 6, _, _, h => ⟨h.1, h.2.1⟩
  | _ + 7, _, _, h => False.elim h

lemma addcond_range : ∀ (k : ℕ) (x y : ℝ), Blind.AddCond ρ k x y → 1 ≤ k ∧ k ≤ 6
  | 0, _, _, h => False.elim h
  | 1, _, _, _ => by norm_num
  | 2, _, _, _ => by norm_num
  | 3, _, _, _ => by norm_num
  | 4, _, _, _ => by norm_num
  | 5, _, _, _ => by norm_num
  | 6, _, _, _ => by norm_num
  | _ + 7, _, _, h => False.elim h

lemma isadd_pos {k : ℕ} {z : ℝ} (h : Blind.IsAdd ρ k z) : 0 < z := by
  obtain ⟨x, y, h, rfl⟩ := h
  have := addcond_pos k x y h
  exact add_pos this.1 this.2

lemma isadd_range {k : ℕ} {z : ℝ} (h : Blind.IsAdd ρ k z) : 1 ≤ k ∧ k ≤ 6 := by
  obtain ⟨x, y, h, rfl⟩ := h
  exact addcond_range k x y h

/-! ## Orders of binomials -/

lemma gex {a b : ℝ} (hb : 0 < b) (hba : b < a) (P : ℝ → Prop) :
    (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ P g) ↔ P (Real.sqrt (a ^ 2 - b ^ 2)) := by
  have hpos : 0 < a ^ 2 - b ^ 2 := by nlinarith
  constructor
  · rintro ⟨g, hg, he, hp⟩
    have : Real.sqrt (a ^ 2 - b ^ 2) = g := by
      rw [show a ^ 2 - b ^ 2 = g ^ 2 by linarith, Real.sqrt_sq hg.le]
    rwa [this]
  · intro hp
    exact ⟨_, Real.sqrt_pos.2 hpos, by rw [Real.sq_sqrt hpos.le]; ring, hp⟩

lemma gexC {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a) :
    (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ Comm g a) ↔ Blind.CommLen (Real.sqrt (a ^ 2 - b ^ 2)) a :=
  (gex hb hba (fun g => Comm g a)).trans (ac_pos (Real.sqrt_pos.2 (by nlinarith)) ha)

lemma gexN {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a) :
    (∃ g, 0 < g ∧ a ^ 2 = b ^ 2 + g ^ 2 ∧ ¬ Comm g a) ↔
      ¬ Blind.CommLen (Real.sqrt (a ^ 2 - b ^ 2)) a :=
  (gex hb hba (fun g => ¬ Comm g a)).trans (not_congr (ac_pos (Real.sqrt_pos.2 (by nlinarith)) ha))

/-- Half a's binomials of order `k`, by greater and lesser term. -/
def ABin : ℕ → ℝ → ℝ → ℝ → Prop
  | 1 => FirstBin
  | 2 => SecondBin
  | 3 => ThirdBin
  | 4 => FourthBin
  | 5 => FifthBin
  | 6 => SixthBin
  | _ => fun _ _ _ => False

lemma bt (hρ : 0 < ρ) {a b : ℝ} : BinTerms ρ a b ↔ Blind.AddCond ρ 1 a b := aterms hρ 1 a b

lemma abin (hρ : 0 < ρ) : ∀ (k : ℕ) (a b : ℝ),
    ABin k ρ a b ↔ Blind.AddCond ρ 1 a b ∧ b < a ∧ Blind.OrdCond ρ k a b
  | 0, _, _ => ⟨fun h => False.elim h, fun h => False.elim h.2.2⟩
  | 1, a, b => by
    show FirstBin ρ a b ↔ _
    unfold FirstBin; rw [bt hρ]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    have := addcond_pos 1 a b h1
    rw [gexC this.1 this.2 h2, ac_pos this.1 hρ]; exact Iff.rfl
  | 2, a, b => by
    show SecondBin ρ a b ↔ _
    unfold SecondBin; rw [bt hρ]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    have := addcond_pos 1 a b h1
    rw [gexC this.1 this.2 h2, ac_pos this.2 hρ]; exact Iff.rfl
  | 3, a, b => by
    show ThirdBin ρ a b ↔ _
    unfold ThirdBin; rw [bt hρ]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    have := addcond_pos 1 a b h1
    rw [gexC this.1 this.2 h2, ac_pos this.1 hρ, ac_pos this.2 hρ]; exact Iff.rfl
  | 4, a, b => by
    show FourthBin ρ a b ↔ _
    unfold FourthBin; rw [bt hρ]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    have := addcond_pos 1 a b h1
    rw [gexN this.1 this.2 h2, ac_pos this.1 hρ]; exact Iff.rfl
  | 5, a, b => by
    show FifthBin ρ a b ↔ _
    unfold FifthBin; rw [bt hρ]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    have := addcond_pos 1 a b h1
    rw [gexN this.1 this.2 h2, ac_pos this.2 hρ]; exact Iff.rfl
  | 6, a, b => by
    show SixthBin ρ a b ↔ _
    unfold SixthBin; rw [bt hρ]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    have := addcond_pos 1 a b h1
    rw [gexN this.1 this.2 h2, ac_pos this.1 hρ, ac_pos this.2 hρ]; exact Iff.rfl
  | _ + 7, _, _ => ⟨fun h => False.elim h, fun h => False.elim h.2.2⟩

/-- The order relative to a line commensurable in length with `ρ` is the order relative to `ρ`. -/
lemma ord_tr {σ : ℝ} (hc : Blind.CommLen σ ρ) (hσ : σ ≠ 0) :
    ∀ (k : ℕ) (x y : ℝ), Blind.OrdCond σ k x y ↔ Blind.OrdCond ρ k x y := by
  have h : ∀ x, Blind.CommLen x σ ↔ Blind.CommLen x ρ :=
    fun x => ⟨fun h => cl_trans h hc, fun h => cl_trans h (cl_symm hσ hc)⟩
  intro k x y
  match k with
  | 0 => exact Iff.rfl
  | 1 => simp only [Blind.OrdCond, h]
  | 2 => simp only [Blind.OrdCond, h]
  | 3 => simp only [Blind.OrdCond, h]
  | 4 => simp only [Blind.OrdCond, h]
  | 5 => simp only [Blind.OrdCond, h]
  | 6 => simp only [Blind.OrdCond, h]
  | _ + 7 => exact Iff.rfl

/-! ## Moving the line set out: `σ` rational relative to `ρ` -/

section tr
variable {σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hs : Blind.CommSq σ ρ)
include hρ hσ hs

lemma rl_tr {x : ℝ} : Blind.RatLine σ x ↔ Blind.RatLine ρ x :=
  ⟨fun h => ⟨h.1, cs_trans h.2 hs⟩, fun h => ⟨h.1, cs_trans h.2 (cs_symm hσ.ne' hs)⟩⟩

lemma ra_tr {A : ℝ} : Blind.RatArea σ A ↔ Blind.RatArea ρ A :=
  ⟨fun h => ⟨h.1, cl_trans (x := A) (y := σ ^ 2) (z := ρ ^ 2) h.2 hs⟩,
   fun h => ⟨h.1, cl_trans (x := A) (y := ρ ^ 2) (z := σ ^ 2) h.2
     (cl_symm (x := σ ^ 2) (y := ρ ^ 2) (by positivity) hs)⟩⟩

lemma ma_tr {A : ℝ} : Blind.MedArea σ A ↔ Blind.MedArea ρ A := by
  unfold Blind.MedArea; simp only [rl_tr hρ hσ hs]

lemma ml_tr {x : ℝ} : Blind.MedLine σ x ↔ Blind.MedLine ρ x := by
  unfold Blind.MedLine; rw [ma_tr hρ hσ hs]

lemma ac_tr : ∀ (k : ℕ) (x y : ℝ), Blind.AddCond σ k x y ↔ Blind.AddCond ρ k x y
  | 0, _, _ => Iff.rfl
  | 1, _, _ => by simp only [Blind.AddCond, rl_tr hρ hσ hs]
  | 2, _, _ => by simp only [Blind.AddCond, ml_tr hρ hσ hs, ra_tr hρ hσ hs]
  | 3, _, _ => by simp only [Blind.AddCond, ml_tr hρ hσ hs, ma_tr hρ hσ hs]
  | 4, _, _ => by simp only [Blind.AddCond, ra_tr hρ hσ hs, ma_tr hρ hσ hs]
  | 5, _, _ => by simp only [Blind.AddCond, ra_tr hρ hσ hs, ma_tr hρ hσ hs]
  | 6, _, _ => by simp only [Blind.AddCond, ma_tr hρ hσ hs]
  | _ + 7, _, _ => Iff.rfl

lemma bo_tr {τ w : ℝ} {k : ℕ} : Blind.BinOrd σ τ k w ↔ Blind.BinOrd ρ τ k w := by
  unfold Blind.BinOrd; simp only [rl_tr hρ hσ hs]

end tr

/-! ## Half b's notions in the blind terms -/

lemma hb_cl {x y : ℝ} (hy : y ≠ 0) : HalfB.CommL x y ↔ Blind.CommLen x y := (cl_iff_q hy).symm

lemma hb_cs {x y : ℝ} (hy : y ≠ 0) : HalfB.CommSq x y ↔ Blind.CommSq x y :=
  (cl_iff_q (x := x ^ 2) (pow_ne_zero 2 hy)).symm

lemma hb_ca {A B : ℝ} (hB : B ≠ 0) : HalfB.CommA A B ↔ Blind.CommA A B := (cl_iff_q hB).symm

lemma hb_rl (hρ : ρ ≠ 0) {x : ℝ} : HalfB.RatLine ρ x ↔ Blind.CommSq x ρ := by
  unfold HalfB.RatLine; rw [div_pow]; exact (cl_iff_q (x := x ^ 2) (pow_ne_zero 2 hρ)).symm

lemma hb_rlp (hρ : ρ ≠ 0) {x : ℝ} (hx : 0 < x) : HalfB.RatLine ρ x ↔ Blind.RatLine ρ x := by
  rw [hb_rl hρ]; exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

lemma irr_iff (hρ : ρ ≠ 0) {x : ℝ} (hx : 0 < x) : ¬ HalfB.RatLine ρ x ↔ Blind.IrrLine ρ x := by
  rw [hb_rl hρ]; exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

lemma hb_ra (hρ : ρ ≠ 0) {A : ℝ} : HalfB.RatArea ρ A ↔ Blind.CommLen A (ρ ^ 2) :=
  (cl_iff_q (pow_ne_zero 2 hρ)).symm

lemma hb_rap (hρ : ρ ≠ 0) {A : ℝ} (hA : 0 < A) : HalfB.RatArea ρ A ↔ Blind.RatArea ρ A := by
  rw [hb_ra hρ]; exact ⟨fun h => ⟨hA, h⟩, fun h => h.2⟩

lemma cso_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (HalfB.CommSq a b ∧ ¬ HalfB.CommL a b) ↔ Blind.CommSqOnly b a := by
  rw [hb_cs hb.ne', hb_cl hb.ne']
  exact ⟨fun ⟨h1, h2⟩ => ⟨cs_symm ha.ne' h1, fun h => h2 (cl_symm hb.ne' h)⟩,
    fun ⟨h1, h2⟩ => ⟨cs_symm hb.ne' h1, fun h => h2 (cl_symm ha.ne' h)⟩⟩

lemma cso_iff' {a b : ℝ} (hb : 0 < b) :
    (HalfB.CommSq a b ∧ ¬ HalfB.CommL a b) ↔ Blind.CommSqOnly a b := by
  rw [hb_cs hb.ne', hb_cl hb.ne']; exact Iff.rfl

lemma hb_ma (hρ : 0 < ρ) {A : ℝ} : HalfB.MedArea ρ A ↔ Blind.MedArea ρ A := by
  constructor
  · rintro ⟨a, b, ha, hb, hra, hrb, hcs, hcl, rfl⟩
    exact ⟨a, b, ⟨ha, (hb_rl hρ.ne').1 hra⟩, ⟨hb, (hb_rl hρ.ne').1 hrb⟩,
      (cso_iff' hb).1 ⟨hcs, hcl⟩, rfl⟩
  · rintro ⟨a, b, ⟨ha, hra⟩, ⟨hb, hrb⟩, hc, rfl⟩
    have := (cso_iff' hb).2 hc
    exact ⟨a, b, ha, hb, (hb_rl hρ.ne').2 hra, (hb_rl hρ.ne').2 hrb, this.1, this.2, rfl⟩

lemma hb_md (hρ : 0 < ρ) {x : ℝ} : HalfB.Medial ρ x ↔ Blind.MedLine ρ x := by
  unfold HalfB.Medial Blind.MedLine; rw [hb_ma hρ]

lemma hb_cls (hρ : 0 < ρ) : ∀ (j : ℕ) (x : ℝ), HalfB.Cls ρ (j + 1) x ↔ Blind.IsAdd ρ (j + 1) x
  | 0, x => by
    show HalfB.Binomial ρ x ↔ _
    constructor
    · rintro ⟨a, b, ha, hb, hra, hrb, hcs, hcl, rfl⟩
      exact ⟨a, b, ⟨⟨ha, (hb_rl hρ.ne').1 hra⟩, ⟨hb, (hb_rl hρ.ne').1 hrb⟩,
        (cso_iff' hb).1 ⟨hcs, hcl⟩⟩, rfl⟩
    · rintro ⟨a, b, ⟨⟨ha, hra⟩, ⟨hb, hrb⟩, hc⟩, rfl⟩
      have := (cso_iff' hb).2 hc
      exact ⟨a, b, ha, hb, (hb_rl hρ.ne').2 hra, (hb_rl hρ.ne').2 hrb, this.1, this.2, rfl⟩
  | 1, x => by
    show HalfB.FirstBimedial ρ x ↔ _
    constructor
    · rintro ⟨a, b, ha, hb, hma, hmb, hcs, hcl, hra, rfl⟩
      exact ⟨a, b, ⟨(hb_md hρ).1 hma, (hb_md hρ).1 hmb, (cso_iff' hb).1 ⟨hcs, hcl⟩,
        (hb_rap hρ.ne' (mul_pos ha hb)).1 hra⟩, rfl⟩
    · rintro ⟨a, b, ⟨hma, hmb, hc, hra⟩, rfl⟩
      have := (cso_iff' hmb.1).2 hc
      exact ⟨a, b, hma.1, hmb.1, (hb_md hρ).2 hma, (hb_md hρ).2 hmb, this.1, this.2,
        (hb_rap hρ.ne' (mul_pos hma.1 hmb.1)).2 hra, rfl⟩
  | 2, x => by
    show HalfB.SecondBimedial ρ x ↔ _
    constructor
    · rintro ⟨a, b, ha, hb, hma, hmb, hcs, hcl, hra, rfl⟩
      exact ⟨a, b, ⟨(hb_md hρ).1 hma, (hb_md hρ).1 hmb, (cso_iff' hb).1 ⟨hcs, hcl⟩,
        (hb_ma hρ).1 hra⟩, rfl⟩
    · rintro ⟨a, b, ⟨hma, hmb, hc, hra⟩, rfl⟩
      have := (cso_iff' hmb.1).2 hc
      exact ⟨a, b, hma.1, hmb.1, (hb_md hρ).2 hma, (hb_md hρ).2 hmb, this.1, this.2,
        (hb_ma hρ).2 hra, rfl⟩
  | 3, x => by
    show HalfB.Major ρ x ↔ _
    constructor
    · rintro ⟨a, b, ha, hb, hc, hr, hm, rfl⟩
      exact ⟨a, b, ⟨ha, hb, fun h => hc ((hb_cs hb.ne').2 h),
        (hb_rap hρ.ne' (by positivity)).1 hr, (hb_ma hρ).1 hm⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb, hc, hr, hm⟩, rfl⟩
      exact ⟨a, b, ha, hb, fun h => hc ((hb_cs hb.ne').1 h),
        (hb_rap hρ.ne' (by positivity)).2 hr, (hb_ma hρ).2 hm, rfl⟩
  | 4, x => by
    show HalfB.RatMed ρ x ↔ _
    constructor
    · rintro ⟨a, b, ha, hb, hc, hm, hr, rfl⟩
      exact ⟨a, b, ⟨ha, hb, fun h => hc ((hb_cs hb.ne').2 h),
        (hb_ma hρ).1 hm, (hb_rap hρ.ne' (by positivity)).1 hr⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb, hc, hm, hr⟩, rfl⟩
      exact ⟨a, b, ha, hb, fun h => hc ((hb_cs hb.ne').1 h),
        (hb_ma hρ).2 hm, (hb_rap hρ.ne' (by positivity)).2 hr, rfl⟩
  | 5, x => by
    show HalfB.TwoMed ρ x ↔ _
    constructor
    · rintro ⟨a, b, ha, hb, hc, hm, hm', hn, rfl⟩
      have hS : (a ^ 2 + b ^ 2) ≠ 0 := by positivity
      exact ⟨a, b, ⟨ha, hb, fun h => hc ((hb_cs hb.ne').2 h),
        (hb_ma hρ).1 hm, (hb_ma hρ).1 hm', fun h => hn ((hb_ca hS).2 h)⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb, hc, hm, hm', hn⟩, rfl⟩
      have hS : (a ^ 2 + b ^ 2) ≠ 0 := by positivity
      exact ⟨a, b, ha, hb, fun h => hc ((hb_cs hb.ne').1 h),
        (hb_ma hρ).2 hm, (hb_ma hρ).2 hm', fun h => hn ((hb_ca hS).1 h), rfl⟩
  | _ + 6, _ => ⟨fun h => False.elim h, fun ⟨_, _, h, _⟩ => False.elim h⟩

lemma hb_ord {σ a b : ℝ} (ha : a ≠ 0) (hσ : σ ≠ 0) :
    ∀ k : ℕ, Blind.OrdCond σ k a b ↔ HalfB.BinCond σ k a b (Real.sqrt (a ^ 2 - b ^ 2))
  | 0 => Iff.rfl
  | 1 => by simp only [Blind.OrdCond, HalfB.BinCond, HalfB.OrdCond, hb_cl ha, hb_cl hσ]
  | 2 => by simp only [Blind.OrdCond, HalfB.BinCond, HalfB.OrdCond, hb_cl ha, hb_cl hσ]
  | 3 => by simp only [Blind.OrdCond, HalfB.BinCond, HalfB.OrdCond, hb_cl ha, hb_cl hσ]
  | 4 => by simp only [Blind.OrdCond, HalfB.BinCond, HalfB.OrdCond, hb_cl ha, hb_cl hσ]
  | 5 => by simp only [Blind.OrdCond, HalfB.BinCond, HalfB.OrdCond, hb_cl ha, hb_cl hσ]
  | 6 => by simp only [Blind.OrdCond, HalfB.BinCond, HalfB.OrdCond, hb_cl ha, hb_cl hσ]
  | _ + 7 => Iff.rfl

lemma hb_binord {σ : ℝ} (hσ : 0 < σ) (k : ℕ) (w : ℝ) :
    HalfB.BinOrd σ k w ↔ Blind.BinOrd σ σ k w := by
  constructor
  · rintro ⟨a, b, d, hb, hba, hd, hra, hrb, hcs, hcl, rfl, hsq, hord⟩
    have ha : 0 < a := hb.trans hba
    have hdd : Real.sqrt (a ^ 2 - b ^ 2) = d := by
      rw [show a ^ 2 - b ^ 2 = d ^ 2 by linarith, Real.sqrt_sq hd.le]
    refine ⟨a, b, rfl, hba, ⟨ha, (hb_rl hσ.ne').1 hra⟩, ⟨hb, (hb_rl hσ.ne').1 hrb⟩,
      (cso_iff' hb).1 ⟨hcs, hcl⟩, ?_⟩
    rw [hb_ord ha.ne' hσ.ne', hdd]; exact hord
  · rintro ⟨a, b, rfl, hba, ⟨ha, hra⟩, ⟨hb, hrb⟩, hc, hord⟩
    have hpos : 0 < a ^ 2 - b ^ 2 := by nlinarith
    have := (cso_iff' hb).2 hc
    exact ⟨a, b, Real.sqrt (a ^ 2 - b ^ 2), hb, hba, Real.sqrt_pos.2 hpos, (hb_rl hσ.ne').2 hra,
      (hb_rl hσ.ne').2 hrb, this.1, this.2, rfl, by rw [Real.sq_sqrt hpos.le]; ring,
      (hb_ord ha.ne' hσ.ne' k).1 hord⟩

lemma hb_apoord {σ : ℝ} (hσ : 0 < σ) (k : ℕ) (w : ℝ) :
    HalfB.ApoOrd σ k w ↔ Blind.ApoOrd σ σ k w := by
  constructor
  · rintro ⟨a, b, d, hb, hba, hd, hra, hrb, hcs, hcl, rfl, hsq, hord⟩
    have ha : 0 < a := hb.trans hba
    have hdd : Real.sqrt (a ^ 2 - b ^ 2) = d := by
      rw [show a ^ 2 - b ^ 2 = d ^ 2 by linarith, Real.sqrt_sq hd.le]
    refine ⟨a, b, rfl, hba, ⟨ha, (hb_rl hσ.ne').1 hra⟩, ⟨hb, (hb_rl hσ.ne').1 hrb⟩,
      (cso_iff' hb).1 ⟨hcs, hcl⟩, ?_⟩
    rw [hb_ord ha.ne' hσ.ne', hdd]; exact hord
  · rintro ⟨a, b, rfl, hba, ⟨ha, hra⟩, ⟨hb, hrb⟩, hc, hord⟩
    have hpos : 0 < a ^ 2 - b ^ 2 := by nlinarith
    have := (cso_iff' hb).2 hc
    exact ⟨a, b, Real.sqrt (a ^ 2 - b ^ 2), hb, hba, Real.sqrt_pos.2 hpos, (hb_rl hσ.ne').2 hra,
      (hb_rl hσ.ne').2 hrb, this.1, this.2, rfl, by rw [Real.sq_sqrt hpos.le]; ring,
      (hb_ord ha.ne' hσ.ne' k).1 hord⟩

lemma binord_pos {σ τ : ℝ} {k : ℕ} {w : ℝ} (h : Blind.BinOrd σ τ k w) : 0 < w := by
  obtain ⟨x, y, rfl, -, hx, hy, -⟩ := h
  exact add_pos hx.1 hy.1

/-! ## Medial areas -/

lemma ma_smul (q : ℚ) (hq : 0 < q) {A B : ℝ} (h : Blind.MedArea ρ A) (hB : B = q * A) :
    Blind.MedArea ρ B := by
  obtain ⟨a, b, ha, hb, ⟨hcs, hcl⟩, rfl⟩ := h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨r, hr⟩ := ha.2
  obtain ⟨s, hs⟩ := hcs
  refine ⟨q * a, b, ⟨mul_pos hq' ha.1, q ^ 2 * r, ?_⟩, hb, ⟨⟨q ^ 2 * s, ?_⟩, ?_⟩, by rw [hB]; ring⟩
  · push_cast; rw [mul_pow, hr]; ring
  · push_cast; rw [mul_pow, hs]; ring
  · rintro ⟨t, ht⟩
    apply hcl
    refine ⟨t / q, ?_⟩
    rw [Rat.cast_div]
    field_simp
    linarith

lemma ml_cs {y w : ℝ} (hy : Blind.MedLine ρ y) (hw : 0 < w) (h : Blind.CommSq w y) :
    Blind.MedLine ρ w := by
  obtain ⟨q, hq⟩ := h
  have hq0 : (0 : ℝ) < q := by
    by_contra h'
    push_neg at h'
    nlinarith [pow_pos hw 2, pow_pos hy.1 2]
  exact ⟨hw, ma_smul q (by exact_mod_cast hq0) hy.2 hq⟩

lemma ma_comm {A B : ℝ} (h : Blind.MedArea ρ A) (e : A = B) : Blind.MedArea ρ B := e ▸ h

/-! ## Uniqueness of the annex -/

theorem annex_equiv {AM : ℝ → ℝ → ℝ → Prop} {Kind : ℝ → ℝ → Prop} {Ann : ℝ → ℝ → ℝ → Prop}
    (H1 : ∀ ρ z, 0 < ρ → (Kind ρ z ↔ 0 < z ∧ ∃ b, Ann ρ z b))
    (H2 : ∀ ρ z b, 0 < ρ → 0 < z → (AM ρ z b ↔ Ann ρ z b)) :
    (∀ ρ x : ℝ, 0 < ρ → 0 < x → (∃ b, AM ρ x b) → ∃! b, AM ρ x b) ↔ Blind.OneAnnex Kind Ann := by
  constructor
  · intro h ρ hρ z hz y₁ y₂ h₁ h₂
    obtain ⟨hz0, hex⟩ := (H1 ρ z hρ).1 hz
    obtain ⟨b, hb⟩ := hex
    exact (h ρ z hρ hz0 ⟨b, (H2 ρ z b hρ hz0).2 hb⟩).unique ((H2 ρ z y₁ hρ hz0).2 h₁)
      ((H2 ρ z y₂ hρ hz0).2 h₂)
  · rintro h ρ x hρ hx ⟨b, hb⟩
    refine ⟨b, hb, fun b' hb' => ?_⟩
    exact h ρ hρ x ((H1 ρ x hρ).2 ⟨hx, b, (H2 ρ x b hρ hx).1 hb⟩) b' b ((H2 ρ x b' hρ hx).1 hb')
      ((H2 ρ x b hρ hx).1 hb)

end OldestOpen.Listed.r2u10.Fid

namespace OldestOpen.Listed.r2u10

open Fid

/-! ## X.41 and the lemmas -/

theorem c01_equiv : c01 ↔ Blind.c01 := by
  constructor
  · intro h ρ hρ x y hx hy h1 h2 h3 h4
    have := h ρ x y hρ ((aterms hρ 6 x y).2 ⟨hx, hy, h1, h2, h3, h4⟩)
    rw [a_rl hρ] at this
    exact ⟨add_pos hx hy, fun hc => this ⟨add_pos hx hy, hc⟩⟩
  · intro h ρ a b hρ hab
    rw [a_rl hρ]
    obtain ⟨hx, hy, h1, h2, h3, h4⟩ := (aterms hρ 6 a b).1 hab
    exact fun hr => (h ρ hρ a b hx hy h1 h2 h3 h4).2 hr.2

theorem c02_equiv : c02 ↔ Blind.c02 := by
  constructor
  · intro h L c d hd hdc hcL hc2 hd2 hcd
    have := h d (c - d) (L - c) hd (by linarith) (by linarith) (by intro e; apply hc2; linarith)
      (by intro e; apply hd2; linarith) (by linarith)
    nlinarith [this]
  · intro h x y z hx hy hz h1 h2 h3
    have := h (x + y + z) (x + y) x hx (by linarith) (by linarith) (by intro e; apply h1; linarith)
      (by intro e; apply h2; linarith) (by linarith)
    nlinarith [this]

theorem c22_equiv : c22 ↔ Blind.c22 := Iff.rfl

/-! ## X.42 – X.47 -/

theorem div_equiv (k : ℕ) :
    (∀ ρ a b c d : ℝ, 0 < ρ → ATerms k ρ a b → ATerms k ρ c d → a + b = c + d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ↔ Blind.UniqueDiv k :=
  ⟨fun h ρ hρ x y x' y' h1 h2 he => h ρ x y x' y' hρ ((aterms hρ k x y).2 h1) ((aterms hρ k x' y').2 h2) he,
   fun h ρ a b c d hρ h1 h2 he => h ρ hρ a b c d ((aterms hρ k a b).1 h1) ((aterms hρ k c d).1 h2) he⟩

theorem c03_equiv : c03 ↔ Blind.c03 := div_equiv 1
theorem c04_equiv : c04 ↔ Blind.c04 := div_equiv 2
theorem c05_equiv : c05 ↔ Blind.c05 := div_equiv 3
theorem c06_equiv : c06 ↔ Blind.c06 := div_equiv 4
theorem c07_equiv : c07 ↔ Blind.c07 := div_equiv 5
theorem c08_equiv : c08 ↔ Blind.c08 := div_equiv 6

/-! ## X.54 – X.59 -/

theorem side_equiv (k : ℕ) :
    (∀ ρ r a b x : ℝ, 0 < ρ → Comm r ρ → ABin k ρ a b → 0 < x → x ^ 2 = r * (a + b) →
      ∃ c d, ATerms k ρ c d ∧ x = c + d) ↔ Blind.SideOfArea k := by
  constructor
  · intro hM ρ hρ σ w hσ hw
    have hσ0 : 0 < σ := hσ.1
    obtain ⟨x, y, rfl, hyx, hx, hy, hxy, hord⟩ := hw
    have hw0 : 0 < σ * (x + y) := mul_pos hσ0 (add_pos hx.1 hy.1)
    obtain ⟨c, d, hcd, he⟩ := hM σ σ x y (Real.sqrt (σ * (x + y))) hσ0 ⟨1, one_pos, by simp⟩
      ((abin hσ0 k x y).2 ⟨(ac_tr hρ hσ0 hσ.2 1 x y).2 ⟨hx, hy, hxy⟩, hyx, hord⟩)
      (Real.sqrt_pos.2 hw0) (Real.sq_sqrt hw0.le)
    exact ⟨c, d, (ac_tr hρ hσ0 hσ.2 k c d).1 ((aterms hσ0 k c d).1 hcd), he⟩
  · intro hB ρ r a b x hρ hr hab hx hxe
    obtain ⟨hr0, hrc⟩ := (ac_iff hρ).1 hr
    obtain ⟨h1, hba, hord⟩ := (abin hρ k a b).1 hab
    have hord' : Blind.OrdCond r k a b := (ord_tr hrc hr0.ne' k a b).2 hord
    obtain ⟨c, d, hcd, he⟩ := hB ρ hρ r (a + b) ⟨hr0, cl_cs hrc⟩
      ⟨a, b, rfl, hba, h1.1, h1.2.1, h1.2.2, hord'⟩
    refine ⟨c, d, (aterms hρ k c d).2 hcd, ?_⟩
    rw [← he, ← hxe, Real.sqrt_sq hx.le]

theorem c16_equiv : c16 ↔ Blind.c16 := side_equiv 1
theorem c17_equiv : c17 ↔ Blind.c17 := side_equiv 2
theorem c18_equiv : c18 ↔ Blind.c18 := side_equiv 3
theorem c19_equiv : c19 ↔ Blind.c19 := side_equiv 4
theorem c20_equiv : c20 ↔ Blind.c20 := side_equiv 5
theorem c21_equiv : c21 ↔ Blind.c21 := side_equiv 6

/-! ## X.60 – X.62 -/

theorem app_equiv (k : ℕ) :
    (∀ ρ a b r w : ℝ, 0 < ρ → ATerms k ρ a b → Comm r ρ → r * w = (a + b) ^ 2 →
      ∃ e f, ABin k ρ e f ∧ w = e + f) ↔ Blind.Applied k := by
  constructor
  · intro hM ρ hρ σ z hσ hz
    have hσ0 : 0 < σ := hσ.1
    obtain ⟨x, y, hxy, rfl⟩ := hz
    obtain ⟨e, f, hef, he⟩ := hM σ x y σ ((x + y) ^ 2 / σ) hσ0
      ((aterms hσ0 k x y).2 ((ac_tr hρ hσ0 hσ.2 k x y).2 hxy)) ⟨1, one_pos, by simp⟩
      (by field_simp)
    obtain ⟨h1, hfe, hord⟩ := (abin hσ0 k e f).1 hef
    have h1' := (ac_tr hρ hσ0 hσ.2 1 e f).1 h1
    exact ⟨e, f, he, hfe, h1'.1, h1'.2.1, h1'.2.2, hord⟩
  · intro hB ρ a b r w hρ hab hr hrw
    obtain ⟨hr0, hrc⟩ := (ac_iff hρ).1 hr
    have := hB ρ hρ r (a + b) ⟨hr0, cl_cs hrc⟩ ⟨a, b, (aterms hρ k a b).1 hab, rfl⟩
    have hw : w = (a + b) ^ 2 / r := (eq_div_iff hr0.ne').2 (by rw [mul_comm]; exact hrw)
    rw [← hw] at this
    obtain ⟨e, f, he, hfe, hre, hrf, hcs, hord⟩ := this
    exact ⟨e, f, (abin hρ k e f).2 ⟨⟨hre, hrf, hcs⟩, hfe, (ord_tr hrc hr0.ne' k e f).1 hord⟩, he⟩

theorem c23_equiv : c23 ↔ Blind.c23 := app_equiv 1
theorem c24_equiv : c24 ↔ Blind.c24 := app_equiv 2
theorem c25_equiv : c25 ↔ Blind.c25 := app_equiv 3

/-! ## X.63 – X.65 -/

theorem appB_equiv (j : ℕ) :
    (∀ ρ σ x : ℝ, 0 < ρ → 0 < σ → HalfB.RatLine ρ σ → HalfB.Cls ρ (j + 1) x →
      HalfB.BinOrd σ (j + 1) (x ^ 2 / σ)) ↔ Blind.Applied (j + 1) := by
  constructor
  · intro h ρ hρ σ z hσ hz
    have := h ρ σ z hρ hσ.1 ((hb_rl hρ.ne').2 hσ.2) ((hb_cls hρ j z).2 hz)
    rw [hb_binord hσ.1] at this
    exact (bo_tr hρ hσ.1 hσ.2).1 this
  · intro h ρ σ x hρ hσ hs hx
    rw [hb_binord hσ]
    exact (bo_tr hρ hσ ((hb_rl hρ.ne').1 hs)).2
      (h ρ hρ σ x ⟨hσ, (hb_rl hρ.ne').1 hs⟩ ((hb_cls hρ j x).1 hx))

theorem c26_equiv : c26 ↔ Blind.c26 := appB_equiv 3
theorem c27_equiv : c27 ↔ Blind.c27 := appB_equiv 4
theorem c28_equiv : c28 ↔ Blind.c28 := appB_equiv 5

/-! ## X.66 – X.70 -/

theorem c29_equiv : c29 ↔ Blind.c29 := by
  constructor
  · intro h ρ hρ z z' hz hz' hc
    obtain ⟨h1, h2⟩ := h ρ z z' hρ hz' ((hb_cls hρ 0 z).2 hz) ((hb_cl (isadd_pos hz).ne').2 hc)
    refine ⟨(hb_cls hρ 0 z').1 h1, fun k hk => ?_⟩
    rw [← hb_binord hρ] at hk ⊢
    exact h2 k hk
  · intro h ρ x y hρ hy hx hc
    have hx' := (hb_cls hρ 0 x).1 hx
    obtain ⟨h1, h2⟩ := h ρ hρ x y hx' hy ((hb_cl (isadd_pos hx').ne').1 hc)
    refine ⟨(hb_cls hρ 0 y).2 h1, fun k hk => ?_⟩
    rw [hb_binord hρ] at hk ⊢
    exact h2 k hk

theorem c30_equiv : c30 ↔ Blind.c30 := by
  constructor
  · intro h ρ hρ z z' hz hz' hc
    have hz0 : 0 < z := hz.elim isadd_pos isadd_pos
    have h' := h ρ z z' hρ hz' ((hb_cl hz0.ne').2 hc)
    have A : Blind.IsAdd ρ 2 z → Blind.IsAdd ρ 2 z' :=
      fun h2 => (hb_cls hρ 1 z').1 (h'.1 ((hb_cls hρ 1 z).2 h2))
    have B : Blind.IsAdd ρ 3 z → Blind.IsAdd ρ 3 z' :=
      fun h3 => (hb_cls hρ 2 z').1 (h'.2 ((hb_cls hρ 2 z).2 h3))
    exact ⟨hz.imp A B, A, B⟩
  · intro h ρ x y hρ hy hc
    constructor
    · intro hx
      have hx' := (hb_cls hρ 1 x).1 hx
      exact (hb_cls hρ 1 y).2
        ((h ρ hρ x y (Or.inl hx') hy ((hb_cl (isadd_pos hx').ne').1 hc)).2.1 hx')
    · intro hx
      have hx' := (hb_cls hρ 2 x).1 hx
      exact (hb_cls hρ 2 y).2
        ((h ρ hρ x y (Or.inr hx') hy ((hb_cl (isadd_pos hx').ne').1 hc)).2.2 hx')

theorem keep_equiv (j : ℕ) :
    (∀ ρ x y : ℝ, 0 < ρ → 0 < y → HalfB.Cls ρ (j + 1) x → HalfB.CommL y x → HalfB.Cls ρ (j + 1) y) ↔
      Blind.CommKeeps (j + 1) := by
  constructor
  · intro h ρ hρ z z' hz hz' hc
    exact (hb_cls hρ j z').1
      (h ρ z z' hρ hz' ((hb_cls hρ j z).2 hz) ((hb_cl (isadd_pos hz).ne').2 hc))
  · intro h ρ x y hρ hy hx hc
    have hx' := (hb_cls hρ j x).1 hx
    exact (hb_cls hρ j y).2 (h ρ hρ x y hx' hy ((hb_cl (isadd_pos hx').ne').1 hc))

theorem c31_equiv : c31 ↔ Blind.c31 := keep_equiv 3
theorem c32_equiv : c32 ↔ Blind.c32 := keep_equiv 4
theorem c33_equiv : c33 ↔ Blind.c33 := keep_equiv 5

/-! ## Note after X.72 -/

theorem c36_equiv : c36 ↔ Blind.c36 := by
  constructor
  · intro h ρ hρ
    have hρρ := h ρ ρ hρ hρ ((hb_rl hρ.ne').2 ⟨1, by simp⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z k hz hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (isadd_range hk).1; omega⟩
      exact absurd (hρρ.2.2.2.2 0 (j + 1) z ((hb_md hρ).2 hz) ((hb_cls hρ j z).2 hk)) (by omega)
    · intro z i j hi hj
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by have := (isadd_range hi).1; omega⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := (isadd_range hj).1; omega⟩
      exact hρρ.2.2.2.2 _ _ z ((hb_cls hρ i z).2 hi) ((hb_cls hρ j z).2 hj)
    · intro σ z hσ hz
      have hσσ := h ρ σ hρ hσ.1 ((hb_rl hρ.ne').2 hσ.2)
      obtain ⟨h1, h2⟩ := hσσ.1 z ((hb_md hρ).2 hz)
      have hw : 0 < z ^ 2 / σ := div_pos (pow_pos hz.1 2) hσ.1
      exact ⟨⟨hw, cs_trans ((hb_rl hσ.1.ne').1 h1) hσ.2⟩, fun hc => h2 ((hb_cl hσ.1.ne').2 hc)⟩
    · intro σ z k hσ hz
      have hσσ := h ρ σ hρ hσ.1 ((hb_rl hρ.ne').2 hσ.2)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (isadd_range hz).1; omega⟩
      have := hσσ.2.1 (j + 1) z (by omega) (isadd_range hz).2 ((hb_cls hρ j z).2 hz)
      rw [hb_binord hσ.1] at this
      exact (bo_tr hρ hσ.1 hσ.2).1 this
    · intro σ w k hσ hw hrw
      have hσσ := h ρ σ hρ hσ.1 ((hb_rl hρ.ne').2 hσ.2)
      exact hσσ.2.2.1 k w ((hb_rl hσ.1.ne').2 (cs_trans hrw.2 (cs_symm hσ.1.ne' hσ.2)))
        ((hb_binord hσ.1 k w).2 ((bo_tr hρ hσ.1 hσ.2).2 hw))
    · intro σ w i j hσ hi hj
      have hσσ := h ρ σ hρ hσ.1 ((hb_rl hρ.ne').2 hσ.2)
      exact hσσ.2.2.2.1 i j w ((hb_binord hσ.1 i w).2 ((bo_tr hρ hσ.1 hσ.2).2 hi))
        ((hb_binord hσ.1 j w).2 ((bo_tr hρ hσ.1 hσ.2).2 hj))
  · intro h ρ σ hρ hσ hs
    obtain ⟨A, B, C, D, E, F⟩ := h ρ hρ
    have hs' : Blind.RatLine ρ σ := ⟨hσ, (hb_rl hρ.ne').1 hs⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨h1, h2⟩ := C σ x hs' ((hb_md hρ).1 hx)
      exact ⟨(hb_rl hσ.ne').2 (cs_trans h1.2 (cs_symm hσ.ne' hs'.2)),
        fun hc => h2 ((hb_cl hσ.ne').1 hc)⟩
    · intro k x h1 h6 hx
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hb_binord hσ, bo_tr hρ hσ hs'.2]
      exact D σ x (j + 1) hs' ((hb_cls hρ j x).1 hx)
    · intro k w hw hb
      rw [hb_binord hσ] at hb
      have hb' := (bo_tr hρ hσ hs'.2).1 hb
      exact E σ w k hs' hb' ⟨binord_pos hb', cs_trans ((hb_rl hσ.ne').1 hw) hs'.2⟩
    · intro i j w hi hj
      rw [hb_binord hσ, bo_tr hρ hσ hs'.2] at hi hj
      exact F σ w i j hs' hi hj
    · intro i j x hi hj
      rcases i with _ | i <;> rcases j with _ | j
      · rfl
      · exact (A x (j + 1) ((hb_md hρ).1 hi) ((hb_cls hρ j x).1 hj)).elim
      · exact (A x (i + 1) ((hb_md hρ).1 hj) ((hb_cls hρ i x).1 hi)).elim
      · exact B x _ _ ((hb_cls hρ i x).1 hi) ((hb_cls hρ j x).1 hj)

/-! ## X.73 – X.78 -/

theorem c37_equiv : c37 ↔ Blind.c37 := by
  constructor
  · intro h ρ hρ x y hx hy hyx hc
    have hc' := (cso_iff hx.1 hy.1).2 hc
    exact (irr_iff hρ.ne' (sub_pos.2 hyx)).1 (h ρ x y hρ hy.1 hyx ((hb_rlp hρ.ne' hx.1).2 hx)
      ((hb_rlp hρ.ne' hy.1).2 hy) hc'.1 hc'.2)
  · intro h ρ a b hρ hb hba hra hrb hcs hcl
    have ha := hb.trans hba
    exact (irr_iff hρ.ne' (sub_pos.2 hba)).2 (h ρ hρ a b ((hb_rlp hρ.ne' ha).1 hra)
      ((hb_rlp hρ.ne' hb).1 hrb) hba ((cso_iff ha hb).1 ⟨hcs, hcl⟩))

theorem c38_equiv : c38 ↔ Blind.c38 := by
  constructor
  · intro h ρ hρ x y hx hy hyx hc hr
    have hc' := (cso_iff hx.1 hy.1).2 hc
    exact (irr_iff hρ.ne' (sub_pos.2 hyx)).1 (h ρ x y hρ hy.1 hyx ((hb_md hρ).2 hx)
      ((hb_md hρ).2 hy) hc'.1 hc'.2
      ((hb_rap hρ.ne' (mul_pos hx.1 hy.1)).2 (by rw [mul_comm]; exact hr)))
  · intro h ρ a b hρ hb hba hma hmb hcs hcl hr
    have ha := hb.trans hba
    exact (irr_iff hρ.ne' (sub_pos.2 hba)).2 (h ρ hρ a b ((hb_md hρ).1 hma)
      ((hb_md hρ).1 hmb) hba ((cso_iff ha hb).1 ⟨hcs, hcl⟩)
      (by rw [mul_comm]; exact (hb_rap hρ.ne' (mul_pos ha hb)).1 hr))

theorem c39_equiv : c39 ↔ Blind.c39 := by
  constructor
  · intro h ρ hρ x y hx hy hyx hc hr
    have hc' := (cso_iff hx.1 hy.1).2 hc
    exact (irr_iff hρ.ne' (sub_pos.2 hyx)).1 (h ρ x y hρ hy.1 hyx ((hb_md hρ).2 hx)
      ((hb_md hρ).2 hy) hc'.1 hc'.2 ((hb_ma hρ).2 (by rw [mul_comm]; exact hr)))
  · intro h ρ a b hρ hb hba hma hmb hcs hcl hr
    have ha := hb.trans hba
    exact (irr_iff hρ.ne' (sub_pos.2 hba)).2 (h ρ hρ a b ((hb_md hρ).1 hma)
      ((hb_md hρ).1 hmb) hba ((cso_iff ha hb).1 ⟨hcs, hcl⟩)
      (by rw [mul_comm]; exact (hb_ma hρ).1 hr))

lemma ncs_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ¬ HalfB.CommSq a b ↔ ¬ Blind.CommSq b a := by
  rw [hb_cs hb.ne']
  exact not_congr ⟨cs_symm ha.ne', cs_symm hb.ne'⟩

theorem c40_equiv : c40 ↔ Blind.c40 := by
  constructor
  · intro h ρ hρ x y hy hyx hc hr hm
    have hx := hy.trans hyx
    exact (irr_iff hρ.ne' (sub_pos.2 hyx)).1 (h ρ x y hρ hy hyx ((ncs_iff hx hy).2 hc)
      ((hb_rap hρ.ne' (by positivity)).2 hr) ((hb_ma hρ).2 hm))
  · intro h ρ a b hρ hb hba hc hr hm
    have ha := hb.trans hba
    exact (irr_iff hρ.ne' (sub_pos.2 hba)).2 (h ρ hρ a b hb hba ((ncs_iff ha hb).1 hc)
      ((hb_rap hρ.ne' (by positivity)).1 hr) ((hb_ma hρ).1 hm))

theorem c41_equiv : c41 ↔ Blind.c41 := by
  constructor
  · intro h ρ hρ x y hy hyx hc hm hr
    have hx := hy.trans hyx
    exact (irr_iff hρ.ne' (sub_pos.2 hyx)).1 (h ρ x y hρ hy hyx ((ncs_iff hx hy).2 hc)
      ((hb_ma hρ).2 hm) ((hb_rap hρ.ne' (by positivity)).2 hr))
  · intro h ρ a b hρ hb hba hc hm hr
    have ha := hb.trans hba
    exact (irr_iff hρ.ne' (sub_pos.2 hba)).2 (h ρ hρ a b hb hba ((ncs_iff ha hb).1 hc)
      ((hb_ma hρ).1 hm) ((hb_rap hρ.ne' (by positivity)).1 hr))

theorem c42_equiv : c42 ↔ Blind.c42 := by
  constructor
  · intro h ρ hρ x y hy hyx hc hm hm' hn
    have hx := hy.trans hyx
    exact (irr_iff hρ.ne' (sub_pos.2 hyx)).1 (h ρ x y hρ hy hyx ((ncs_iff hx hy).2 hc)
      ((hb_ma hρ).2 hm) ((hb_ma hρ).2 hm') (fun hc' => hn ((hb_ca (by positivity)).1 hc')))
  · intro h ρ a b hρ hb hba hc hm hm' hn
    have ha := hb.trans hba
    exact (irr_iff hρ.ne' (sub_pos.2 hba)).2 (h ρ hρ a b hb hba ((ncs_iff ha hb).1 hc)
      ((hb_ma hρ).1 hm) ((hb_ma hρ).1 hm') (fun hc' => hn ((hb_ca (by positivity)).2 hc')))

/-! ## X.79 – X.84 -/

theorem c43_equiv : c43 ↔ Blind.c43 := by
  refine annex_equiv (fun ρ z hρ => ?_) (fun ρ z b hρ hz => ?_)
  · constructor
    · rintro ⟨x, y, hx, hy, hyx, hc, rfl⟩
      exact ⟨sub_pos.2 hyx, y, hy, by rw [sub_add_cancel]; exact hc⟩
    · rintro ⟨hz, b, hrb, hc⟩
      exact ⟨z + b, b, ⟨add_pos hz hrb.1, cs_trans (cs_symm hrb.1.ne' hc.1) hrb.2⟩, hrb,
        by linarith [hrb.1], hc, by ring⟩
  · constructor
    · rintro ⟨hb, -, hrb, hcs, hcl⟩
      exact ⟨(hb_rlp hρ.ne' hb).1 hrb, (cso_iff (by linarith) hb).1 ⟨hcs, hcl⟩⟩
    · rintro ⟨hrb, hc⟩
      have := (cso_iff (add_pos hz hrb.1) hrb.1).2 hc
      exact ⟨hrb.1, (hb_rl hρ.ne').2 (cs_trans (cs_symm hrb.1.ne' hc.1) hrb.2),
        (hb_rl hρ.ne').2 hrb.2, this.1, this.2⟩

theorem c44_equiv : c44 ↔ Blind.c44 := by
  refine annex_equiv (fun ρ z hρ => ?_) (fun ρ z b hρ hz => ?_)
  · constructor
    · rintro ⟨x, y, hx, hy, hyx, hc, hr, rfl⟩
      exact ⟨sub_pos.2 hyx, y, hy, by rw [sub_add_cancel]; exact hc, by rw [sub_add_cancel]; exact hr⟩
    · rintro ⟨hz, b, hb, hc, hr⟩
      exact ⟨z + b, b, ml_cs hb (add_pos hz hb.1) (cs_symm hb.1.ne' hc.1), hb,
        by linarith [hb.1], hc, hr, by ring⟩
  · constructor
    · rintro ⟨hb, -, hmb, hcs, hcl, hra⟩
      exact ⟨(hb_md hρ).1 hmb, (cso_iff (by linarith) hb).1 ⟨hcs, hcl⟩,
        (hb_rap hρ.ne' (mul_pos hb (by linarith))).1 (by rw [mul_comm]; exact hra)⟩
    · rintro ⟨hmb, hc, hra⟩
      have hw : 0 < z + b := add_pos hz hmb.1
      have := (cso_iff hw hmb.1).2 hc
      exact ⟨hmb.1, (hb_md hρ).2 (ml_cs hmb hw (cs_symm hmb.1.ne' hc.1)), (hb_md hρ).2 hmb,
        this.1, this.2, by rw [mul_comm]; exact (hb_rap hρ.ne' (mul_pos hmb.1 hw)).2 hra⟩

theorem c45_equiv : c45 ↔ Blind.c45 := by
  refine annex_equiv (fun ρ z hρ => ?_) (fun ρ z b hρ hz => ?_)
  · constructor
    · rintro ⟨x, y, hx, hy, hyx, hc, hr, rfl⟩
      exact ⟨sub_pos.2 hyx, y, hy, by rw [sub_add_cancel]; exact hc, by rw [sub_add_cancel]; exact hr⟩
    · rintro ⟨hz, b, hb, hc, hr⟩
      exact ⟨z + b, b, ml_cs hb (add_pos hz hb.1) (cs_symm hb.1.ne' hc.1), hb,
        by linarith [hb.1], hc, hr, by ring⟩
  · constructor
    · rintro ⟨hb, -, hmb, hcs, hcl, hra⟩
      exact ⟨(hb_md hρ).1 hmb, (cso_iff (by linarith) hb).1 ⟨hcs, hcl⟩,
        (hb_ma hρ).1 (by rw [mul_comm]; exact hra)⟩
    · rintro ⟨hmb, hc, hra⟩
      have hw : 0 < z + b := add_pos hz hmb.1
      have := (cso_iff hw hmb.1).2 hc
      exact ⟨hmb.1, (hb_md hρ).2 (ml_cs hmb hw (cs_symm hmb.1.ne' hc.1)), (hb_md hρ).2 hmb,
        this.1, this.2, by rw [mul_comm]; exact (hb_ma hρ).2 hra⟩

theorem c46_equiv : c46 ↔ Blind.c46 := by
  refine annex_equiv (fun ρ z hρ => ?_) (fun ρ z b hρ hz => ?_)
  · constructor
    · rintro ⟨x, y, hy, hyx, hc, hr, hm, rfl⟩
      exact ⟨sub_pos.2 hyx, y, hy, by rw [sub_add_cancel]; exact hc,
        by rw [sub_add_cancel]; exact hr, ma_smul 2 (by norm_num) hm (by push_cast; ring)⟩
    · rintro ⟨hz, b, hb, hc, hr, hm⟩
      exact ⟨z + b, b, hb, by linarith, hc, hr,
        ma_smul (1 / 2) (by norm_num) hm (by push_cast; ring), by ring⟩
  · have hw (hb : 0 < b) : 0 < z + b := add_pos hz hb
    constructor
    · rintro ⟨hb, hc, hr, hm⟩
      exact ⟨hb, (ncs_iff (hw hb) hb).1 hc, (hb_rap hρ.ne' (by positivity)).1 hr, (hb_ma hρ).1 hm⟩
    · rintro ⟨hb, hc, hr, hm⟩
      exact ⟨hb, (ncs_iff (hw hb) hb).2 hc, (hb_rap hρ.ne' (by positivity)).2 hr, (hb_ma hρ).2 hm⟩

theorem c47_equiv : c47 ↔ Blind.c47 := by
  refine annex_equiv (fun ρ z hρ => ?_) (fun ρ z b hρ hz => ?_)
  · constructor
    · rintro ⟨x, y, hy, hyx, hc, hm, hr, rfl⟩
      exact ⟨sub_pos.2 hyx, y, hy, by rw [sub_add_cancel]; exact hc,
        by rw [sub_add_cancel]; exact hm, by rw [sub_add_cancel]; exact hr⟩
    · rintro ⟨hz, b, hb, hc, hm, hr⟩
      exact ⟨z + b, b, hb, by linarith, hc, hm, hr, by ring⟩
  · have hw (hb : 0 < b) : 0 < z + b := add_pos hz hb
    constructor
    · rintro ⟨hb, hc, hm, hr⟩
      exact ⟨hb, (ncs_iff (hw hb) hb).1 hc, (hb_ma hρ).1 hm, (hb_rap hρ.ne' (by positivity)).1 hr⟩
    · rintro ⟨hb, hc, hm, hr⟩
      exact ⟨hb, (ncs_iff (hw hb) hb).2 hc, (hb_ma hρ).2 hm, (hb_rap hρ.ne' (by positivity)).2 hr⟩

theorem c48_equiv : c48 ↔ Blind.c48 := by
  refine annex_equiv (fun ρ z hρ => ?_) (fun ρ z b hρ hz => ?_)
  · constructor
    · rintro ⟨x, y, hy, hyx, hc, hm, hm', hn, rfl⟩
      have hx := hy.trans hyx
      refine ⟨sub_pos.2 hyx, y, hy, by rw [sub_add_cancel]; exact hc,
        by rw [sub_add_cancel]; exact hm, by rw [sub_add_cancel]; exact hm', ?_⟩
      rw [sub_add_cancel]
      exact fun h' => hn (cl_symm (by positivity) h')
    · rintro ⟨hz, b, hb, hc, hm, hm', hn⟩
      have hx : 0 < z + b := add_pos hz hb
      exact ⟨z + b, b, hb, by linarith, hc, hm, hm', fun h' => hn (cl_symm (by positivity) h'),
        by ring⟩
  · have hw (hb : 0 < b) : 0 < z + b := add_pos hz hb
    constructor
    · rintro ⟨hb, hc, hm, hm', hn⟩
      have := hw hb
      exact ⟨hb, (ncs_iff (hw hb) hb).1 hc, (hb_ma hρ).1 hm, (hb_ma hρ).1 hm',
        fun h' => hn ((hb_ca (by positivity)).2 h')⟩
    · rintro ⟨hb, hc, hm, hm', hn⟩
      have := hw hb
      exact ⟨hb, (ncs_iff (hw hb) hb).2 hc, (hb_ma hρ).2 hm, (hb_ma hρ).2 hm',
        fun h' => hn ((hb_ca (by positivity)).1 h')⟩

/-! ## X.85, X.86 -/

theorem apo_find_equiv (k : ℕ) :
    (∀ O E : OldestOpen.Euclid.Pt, O ≠ E → ∃ R S : OldestOpen.Euclid.Pt,
      OldestOpen.Euclid.Constructible {O, E} R ∧ OldestOpen.Euclid.Constructible {O, E} S ∧
        HalfB.ApoOrd (dist O E) k (dist R S)) ↔ Blind.Findable (fun ρ w => Blind.ApoOrd ρ ρ k w) := by
  unfold Blind.Findable
  refine forall_congr' fun O => forall_congr' fun E => imp_congr_right fun h => ?_
  have hρ : 0 < dist O E := dist_pos.2 h
  exact exists_congr fun R => exists_congr fun S =>
    and_congr_right' (and_congr_right' (hb_apoord hρ k _))

theorem c49_equiv : c49 ↔ Blind.c49 := apo_find_equiv 1
theorem c50_equiv : c50 ↔ Blind.c50 := apo_find_equiv 2

end OldestOpen.Listed.r2u10
