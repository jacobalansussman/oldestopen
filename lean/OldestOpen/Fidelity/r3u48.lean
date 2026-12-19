import OldestOpen.Listed.r3u48a
import OldestOpen.Listed.r3u48b
import OldestOpen.Fidelity.r3u48Blind

/-! Fidelity check for unit r3u48: main statements versus blind statements.

Each proof turns one statement into the other: the blind rectangle `IsRect a b c d` is a right angle at `b` with
`d = a + c - b` (`rectIff`); a blind square region `SqOf s Q` has area `s²` and exists for every `s > 0`; a disc
has area `π r²`; the Cleonides note systems agree up to the unit (quarter-tones vs twelfths of a tone) and the
place of the synemmenon notes in the list. -/

namespace OldestOpen.Fidelity.r3u48

open EuclideanGeometry Real OldestOpen.Euclid
open OldestOpen.Listed.r3u48
open OldestOpen.Euclid.BookI.Prop47to48Aux (angle_eq_pi_div_two_iff_coord dist_sq_coord area_rectangle
  area_square_on exists_square_on)

/-! ### Plane helpers -/

theorem dsq {p q : Pt} {s : ℝ} (hs : 0 ≤ s) (h : dist p q ^ 2 = s ^ 2) : dist p q = s :=
  (pow_left_inj₀ dist_nonneg hs two_ne_zero).1 h

theorem par4 {a b c d : Pt} (h1 : ∠ d a b = π / 2) (h2 : ∠ a b c = π / 2) (h3 : ∠ b c d = π / 2)
    (h4 : ∠ c d a = π / 2) : d = a + c - b := by
  have e1 := (angle_eq_pi_div_two_iff_coord _ _ _).1 h1
  have e2 := (angle_eq_pi_div_two_iff_coord _ _ _).1 h2
  have e3 := (angle_eq_pi_div_two_iff_coord _ _ _).1 h3
  have e4 := (angle_eq_pi_div_two_iff_coord _ _ _).1 h4
  have key : (d 0 - a 0 - c 0 + b 0) ^ 2 + (d 1 - a 1 - c 1 + b 1) ^ 2 = 0 := by
    linear_combination e1 + e2 + e3 + e4
  have k0 : d 0 - a 0 - c 0 + b 0 = 0 := by
    nlinarith [sq_nonneg (d 0 - a 0 - c 0 + b 0), sq_nonneg (d 1 - a 1 - c 1 + b 1)]
  have k1 : d 1 - a 1 - c 1 + b 1 = 0 := by
    nlinarith [sq_nonneg (d 0 - a 0 - c 0 + b 0), sq_nonneg (d 1 - a 1 - c 1 + b 1)]
  ext i
  fin_cases i
  · simp [PiLp.add_apply, PiLp.sub_apply]; linarith
  · simp [PiLp.add_apply, PiLp.sub_apply]; linarith

theorem rectIff (a b c d : Pt) :
    Blind.IsRect a b c d ↔ a ≠ b ∧ b ≠ c ∧ ∠ a b c = π / 2 ∧ d = a + c - b := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    exact ⟨h0, h1, h3, par4 h2 h3 h4 h5⟩
  · rintro ⟨h0, h1, h3, rfl⟩
    have e := (angle_eq_pi_div_two_iff_coord _ _ _).1 h3
    refine ⟨h0, h1, ?_, h3, ?_, ?_⟩ <;> rw [angle_eq_pi_div_two_iff_coord] <;>
      simp only [PiLp.add_apply, PiLp.sub_apply] <;>
      first | linear_combination e | linear_combination -e

theorem dPar1 (a b c : Pt) : dist a (a + c - b) = dist b c := by
  rw [dist_eq_norm, dist_eq_norm]; congr 1; abel

theorem dPar2 (a b c : Pt) : dist c (a + c - b) = dist a b := by
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev a b]; congr 1; abel

theorem rectArea {a b c d : Pt} (h : Blind.IsRect a b c d) :
    area (Blind.quad a b c d) = dist a b * dist b c := by
  obtain ⟨-, -, -, rfl⟩ := (rectIff a b c d).1 h
  obtain ⟨-, -, h2, h3, -, -⟩ := h
  unfold Blind.quad
  rw [area_rectangle (dPar2 a b c).symm h2 h3, dPar1]

theorem sqArea {s : ℝ} {Q : Set Pt} (h : Blind.SqOf s Q) : area Q = s ^ 2 := by
  obtain ⟨a, b, c, d, ⟨hR, hs⟩, rfl, rfl⟩ := h
  rw [rectArea hR, ← hs]; ring

theorem rectOfArea {s t : ℝ} {Q : Set Pt} (h : Blind.RectOf s t Q) : area Q = s * t := by
  obtain ⟨a, b, c, d, hR, rfl, rfl, rfl⟩ := h
  exact rectArea hR

theorem rt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ A B C : Pt, ∠ A B C = π / 2 ∧ dist A B = x ∧ dist B C = y := by
  refine ⟨WithLp.toLp 2 ![x, 0], 0, WithLp.toLp 2 ![0, y], ?_, ?_, ?_⟩
  · rw [angle_eq_pi_div_two_iff_coord]; simp
  · apply dsq hx; rw [dist_sq_coord]; simp
  · apply dsq hy; rw [dist_sq_coord]; simp

theorem rectOfExists (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : ∃ Q, Blind.RectOf s t Q := by
  obtain ⟨A, B, C, h, h1, h2⟩ := rt s t hs.le ht.le
  have hAB : A ≠ B := dist_pos.1 (h1 ▸ hs)
  have hBC : B ≠ C := dist_pos.1 (h2 ▸ ht)
  exact ⟨_, A, B, C, A + C - B, (rectIff _ _ _ _).2 ⟨hAB, hBC, h, rfl⟩, h1, h2, rfl⟩

theorem sqExists (s : ℝ) (hs : 0 < s) : ∃ Q, Blind.SqOf s Q := by
  obtain ⟨A, B, C, h, h1, h2⟩ := rt s s hs.le hs.le
  have hAB : A ≠ B := dist_pos.1 (h1 ▸ hs)
  have hBC : B ≠ C := dist_pos.1 (h2 ▸ hs)
  exact ⟨_, A, B, C, A + C - B, ⟨(rectIff _ _ _ _).2 ⟨hAB, hBC, h, rfl⟩, h1.trans h2.symm⟩, h1, rfl⟩

theorem ballArea (O : Pt) (r : ℝ) (hr : 0 ≤ r) : area (Metric.closedBall O r) = π * r ^ 2 := by
  rw [area, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal pi_pos.le]
  ring

theorem segMem (x y : Pt) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : x + θ • (y - x) ∈ segment ℝ x y := by
  rw [segment_eq_image']; exact ⟨θ, ⟨h0, h1⟩, rfl⟩

theorem distSmul (B v : Pt) (k : ℝ) (hk : 0 ≤ k) : dist B (B + k • v) = k * ‖v‖ := by
  rw [dist_eq_norm, show B - (B + k • v) = -(k • v) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hk]

theorem angSeg {p q r u : Pt} (h : ∠ p q r = π / 2) (hu : u ∈ segment ℝ q r) : ∠ p q u = π / 2 := by
  rw [segment_eq_image'] at hu
  obtain ⟨θ, -, rfl⟩ := hu
  have e := (angle_eq_pi_div_two_iff_coord _ _ _).1 h
  rw [angle_eq_pi_div_two_iff_coord]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination θ * e

theorem angScale {A B C : Pt} (k : ℝ) (h : ∠ A B C = π / 2) : ∠ (k • A) (k • B) (k • C) = π / 2 := by
  have e := (angle_eq_pi_div_two_iff_coord _ _ _).1 h
  rw [angle_eq_pi_div_two_iff_coord]
  simp only [PiLp.smul_apply, smul_eq_mul]
  linear_combination k ^ 2 * e

/-- The figure of 1.30-31 (blind form) has a right angle at `t` between `t x` and `t p`. -/
theorem fwd32 {p q r s t u x : Pt} {b : ℝ} (hS : Blind.IsSq p q r s) (ht : t ∈ segment ℝ p s)
    (hpt : dist p t = b) (hu : u ∈ segment ℝ q r) (hqu : dist q u = b) (hx : x ∈ segment ℝ t u) :
    ∠ x t p = π / 2 := by
  obtain ⟨-, hqr, hang, rfl⟩ := (rectIff _ _ _ _).1 hS.1
  rw [segment_eq_image'] at ht hu hx
  obtain ⟨θ₁, ⟨h10, -⟩, rfl⟩ := ht
  obtain ⟨θ₂, ⟨h20, -⟩, rfl⟩ := hu
  obtain ⟨θ₃, -, rfl⟩ := hx
  have hn : ‖p + r - q - p‖ = ‖r - q‖ := by congr 1; abel
  rw [distSmul _ _ _ h10, hn] at hpt
  rw [distSmul _ _ _ h20] at hqu
  have hpos : 0 < ‖r - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hqr.symm)
  have h12 : θ₂ = θ₁ := by
    have := hpt.trans hqu.symm
    exact (mul_right_cancel₀ hpos.ne' this).symm
  subst h12
  have e := (angle_eq_pi_div_two_iff_coord _ _ _).1 hang
  rw [angle_eq_pi_div_two_iff_coord]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  first | linear_combination (θ₃ * θ₂) * e | linear_combination (-(θ₃ * θ₂)) * e

/-- The figure of 1.30-31 built on a right triangle `A B C` (right angle at `B`, `BC < AC`). -/
theorem con32 (A B C : Pt) (hang : ∠ A B C = π / 2) (hBC : 0 < dist B C) (hlt : dist B C < dist A C) :
    ∃ p q r s t u x : Pt, Blind.IsSq p q r s ∧ t ∈ segment ℝ p s ∧ dist p t = dist B C ∧
      u ∈ segment ℝ q r ∧ dist q u = dist B C ∧ x ∈ segment ℝ t u ∧ dist p x = dist p q ∧
      dist p q = dist A C ∧ dist t x = dist A B := by
  have hp := Hb.pyth hang
  have hAB : 0 < dist A B := by
    by_contra hc
    have h0 : dist A B = 0 := le_antisymm (not_lt.1 hc) dist_nonneg
    rw [h0] at hp
    nlinarith [dist_nonneg (x := A) (y := C)]
  have hAC : 0 < dist A C := hBC.trans hlt
  have hABC : dist A B < dist A C := by nlinarith
  set v : Pt := B - C with hv
  set w : Pt := A - B with hw
  have nv : ‖v‖ = dist B C := (dist_eq_norm B C).symm
  have nw : ‖w‖ = dist A B := (dist_eq_norm A B).symm
  set k := dist A C / dist A B with hk
  set m := dist A C / dist B C with hm
  have kpos : 0 < k := div_pos hAC hAB
  have mpos : 0 < m := div_pos hAC hBC
  set q : Pt := C + k • w with hq
  set s : Pt := C + m • v with hs
  set r : Pt := q + (s - C) with hr
  have hsC : s - C = m • v := by rw [hs]; abel
  have hrq : r - q = m • v := by rw [hr, hsC]; abel
  have dpq : dist C q = dist A C := by
    rw [hq, distSmul _ _ _ kpos.le, nw, hk]; field_simp
  have dqr : dist q r = dist A C := by
    rw [hr, hsC, distSmul _ _ _ mpos.le, nv, hm]; field_simp
  have e := (angle_eq_pi_div_two_iff_coord _ _ _).1 hang
  have hangq : ∠ C q r = π / 2 := by
    rw [angle_eq_pi_div_two_iff_coord, hr, hsC, hq, hv, hw]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    first | linear_combination (k * m) * e | linear_combination (-(k * m)) * e
  have hS : Blind.IsSq C q r s := by
    refine ⟨(rectIff _ _ _ _).2 ⟨?_, ?_, hangq, ?_⟩, dpq.trans dqr.symm⟩
    · exact dist_pos.1 (dpq ▸ hAC)
    · exact dist_pos.1 (dqr ▸ hAC)
    · rw [hr]; abel
  set θ := dist B C / dist A C with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hBC.le hAC.le
  have hθ1 : θ ≤ 1 := (div_le_one hAC).2 hlt.le
  have hθm : θ * m = 1 := by rw [hθ, hm]; field_simp
  have hB : C + θ • (s - C) = B := by
    rw [hsC, smul_smul, hθm, one_smul, hv]; abel
  set u : Pt := q + θ • (r - q) with hu
  have hu' : u = q + v := by rw [hu, hrq, smul_smul, hθm, one_smul]
  have hθ' : dist A B / dist A C * k = 1 := by rw [hk]; field_simp
  have hA : B + (dist A B / dist A C) • (u - B) = A := by
    have : u - B = k • w := by rw [hu', hq, hv]; abel
    rw [this, smul_smul, hθ', one_smul, hw]; abel
  refine ⟨C, q, r, s, B, u, A, hS, ?_, by rw [dist_comm], segMem _ _ _ hθ0 hθ1, ?_, ?_, ?_, dpq,
    by rw [dist_comm]⟩
  · rw [← hB]; exact segMem _ _ _ hθ0 hθ1
  · rw [hu, distSmul _ _ _ hθ0, ← dist_eq_norm_sub', dqr, hθ]
    · field_simp
  · rw [← hA]
    exact segMem _ _ _ (div_nonneg hAB.le hAC.le) ((div_le_one hAC).2 hABC.le)
  · rw [dist_comm, dpq]

/-! ### Half a -/

theorem reflSelf (n : Pt) (hn : n ≠ 0) : Ha.reflN n n = n := by
  have hnn : @inner ℝ Pt _ n n ≠ 0 := fun h0 => hn (inner_self_eq_zero.1 h0)
  rw [Ha.reflN, div_self hnn, mul_one, two_smul]; abel

theorem ang0 {O P X : Pt} (h : O ≠ P) : ∠ X P O = 0 ↔ ∃ t : ℝ, 0 < t ∧ X - P = t • (O - P) := by
  rw [angle_comm, EuclideanGeometry.angle, InnerProductGeometry.angle_eq_zero_iff]
  simp only [vsub_eq_sub]
  exact ⟨fun ⟨_, t, ht, e⟩ => ⟨t, ht, e⟩, fun ⟨t, ht, e⟩ => ⟨sub_ne_zero.2 h, t, ht, e⟩⟩

theorem c06_equiv : c06 ↔ Blind.c06 := by
  constructor
  · rintro h O r M X hr hd ⟨hOM, hXM, heq, -⟩
    have h0 : ∠ X M O = 0 := by rw [← heq]; exact angle_self_of_ne hOM
    obtain ⟨t, ht, e⟩ := h O M X r hr hd (by
      obtain ⟨t, ht, e⟩ := (ang0 hOM).1 h0
      exact ⟨t, ht, by rw [e, reflSelf _ (sub_ne_zero.2 hOM)]⟩)
    exact (ang0 hOM).2 ⟨t, ht, e⟩
  · rintro h O P X r hr hd ⟨t, ht, e⟩
    have hOP : O ≠ P := by
      rintro rfl; rw [dist_self] at hd; linarith
    rw [reflSelf _ (sub_ne_zero.2 hOP)] at e
    have hXP : X ≠ P := by
      intro hx; rw [hx, sub_self] at e
      exact hOP (sub_eq_zero.1 ((smul_eq_zero.1 e.symm).resolve_left ht.ne'))
    have h0 : ∠ X P O = 0 := (ang0 hOP).2 ⟨t, ht, e⟩
    have hR : Blind.Reflects O P X O := by
      refine ⟨hOP, hXP, by rw [h0]; exact angle_self_of_ne hOP, ?_⟩
      intro hs
      exact hs.left_notMem (right_mem_affineSpan_pair ℝ P O)
    exact (ang0 hOP).1 (h O r P X hr hd hR)

def gb : Ha.Gen → Blind.Genus
  | .enh => .enh
  | .chrom => .chr
  | .diat => .dia

/-- Position in the blind list of note `i` of the main list (the synemmenon notes come last there). -/
def σ (i : ℕ) : ℕ := if i ≤ 7 then i else if i ≤ 10 then i + 7 else i - 3

/-- The two note systems agree: blind pitches (twelfths of a tone) are three times the main ones
(quarter-tones), note `i` of the main list being note `σ i` of the blind one. -/
theorem corr14 : ∀ i < 18, ∀ g : Ha.Gen, (Blind.pitches (gb g))[σ i]! = 3 * (Ha.n18 g).getD i 0 := by
  decide

theorem mem14 : ∀ i < 18, (i ∈ [0, 1, 4, 7, 10, 11, 14, 17] ↔ σ i ∈ ({0, 1, 4, 7, 17, 8, 11, 14} : Finset ℕ)) := by
  decide

theorem surj14 : ∀ j < 18, ∃ i < 18, σ i = j := by decide

theorem σlt : ∀ i < 18, σ i < 18 := by decide

theorem c14_equiv : c14 ↔ Blind.c14 := by
  have key : ∀ i < 18, ((∀ g g' : Ha.Gen, (Ha.n18 g).getD i 0 = (Ha.n18 g').getD i 0) ↔
      ((Blind.pitches .enh)[σ i]! = (Blind.pitches .chr)[σ i]! ∧
        (Blind.pitches .chr)[σ i]! = (Blind.pitches .dia)[σ i]!)) := by
    intro i hi
    have e1 := corr14 i hi .enh
    have e2 := corr14 i hi .chrom
    have e3 := corr14 i hi .diat
    simp only [gb] at e1 e2 e3
    rw [e1, e2, e3]
    constructor
    · intro h; exact ⟨by rw [h .enh .chrom], by rw [h .chrom .diat]⟩
    · rintro ⟨h1, h2⟩ g g'
      cases g <;> cases g' <;> omega
  constructor
  · intro h j hj
    obtain ⟨i, hi, rfl⟩ := surj14 j hj
    rw [← key i hi, h i hi, mem14 i hi]
  · intro h i hi
    rw [key i hi, h (σ i) (σlt i hi), mem14 i hi]

theorem perm244 (l : List ℕ) (h : l.Perm [2, 4, 4]) : l = [2, 4, 4] ∨ l = [4, 2, 4] ∨ l = [4, 4, 2] := by
  have hl := h.length_eq
  have hc := h.count_eq 2
  have hm : ∀ x ∈ l, x = 2 ∨ x = 4 := fun x hx => by have := h.subset hx; simpa using this
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp at hl
  have ha := hm a (by simp)
  have hb := hm b (by simp)
  have hc' := hm c (by simp)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc' with rfl | rfl <;> revert hc <;> decide

theorem c18_equiv : c18 ↔ Blind.c18 := by
  have w1 : Blind.window .dia 1 3 = (Ha.st .diat 1 4).map (3 * ·) := by decide
  have w2 : Blind.window .dia 2 3 = (Ha.st .diat 2 5).map (3 * ·) := by decide
  have w3 : Blind.window .dia 3 3 = (Ha.st .diat 3 6).map (3 * ·) := by decide
  have inj : Function.Injective (List.map (3 * · : ℕ → ℕ)) :=
    List.map_injective_iff.2 (fun a b h => by simpa using h)
  unfold Blind.c18
  rw [w1, w2, w3, show ([6, 12, 12] : List ℕ) = [2, 4, 4].map (3 * ·) from rfl,
    show ([12, 12, 6] : List ℕ) = [4, 4, 2].map (3 * ·) from rfl,
    show ([12, 6, 12] : List ℕ) = [4, 2, 4].map (3 * ·) from rfl, inj.eq_iff, inj.eq_iff, inj.eq_iff]
  constructor
  · intro h
    have a := h.2 (1, 4, 0) (by simp)
    have b := h.2 (2, 5, 2) (by simp)
    have c := h.2 (3, 6, 1) (by simp)
    dsimp only at a b c
    refine ⟨?_, ?_, ?_⟩
    · rcases perm244 _ a.1 with e | e | e <;> rw [e] at a ⊢ <;> simp at a
    · rcases perm244 _ b.1 with e | e | e <;> rw [e] at b ⊢ <;> simp at b
    · rcases perm244 _ c.1 with e | e | e <;> rw [e] at c ⊢ <;> simp at c
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.map_nil]
      rw [h1, h2, h3]; decide
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · dsimp only; rw [h1]; decide
      · dsimp only; rw [h2]; decide
      · dsimp only; rw [h3]; decide

theorem c23_equiv : c23 ↔ Blind.c23 := by
  constructor
  · intro h A B C D hAB
    refine ⟨h A B C hAB, fun h1 h2 => h B A D hAB.symm ?_ ?_⟩
    · rw [dist_comm B A]; exact h1
    · rw [dist_comm B A]; exact h2
  · intro h A B C hAB
    exact (h A B C C hAB).1

theorem c24_equiv : c24 ↔ Blind.c24 :=
  ⟨fun h A B C hAB h1 h2 => h A B C hAB h2 h1, fun h A B C hAB h1 h2 => h A B C hAB h2 h1⟩

theorem sqOnSqOf {X X' Y' Y : Pt} (h : Ha.SqOn X X' Y' Y) (hne : X ≠ Y) :
    Blind.SqOf (dist X Y) (convexHull ℝ {X, X', Y', Y}) := by
  obtain ⟨h1, h2, h3, a1, a2, a3, a4⟩ := h
  have hXY : dist X X' = dist X Y := by rw [h1, h2, h3, dist_comm]
  have p1 : X ≠ X' := dist_pos.1 (hXY ▸ dist_pos.2 hne)
  have p2 : X' ≠ Y' := dist_pos.1 (h1 ▸ hXY ▸ dist_pos.2 hne)
  exact ⟨X, X', Y', Y, ⟨⟨p1, p2, a1, a2, a3, a4⟩, h1⟩, hXY, rfl⟩

theorem c25_equiv : c25 ↔ Blind.c25 := by
  constructor
  · intro h a b c d hR hlt Q Q₁ Q₂ hQ hQ₁ hQ₂
    rw [sqArea hQ, sqArea hQ₁, sqArea hQ₂]
    obtain ⟨hab, hbc, hang, hd⟩ := (rectIff _ _ _ _).1 hR
    obtain ⟨-, -, a1, a2, a3, a4⟩ := hR
    have hR' : Ha.IsRect a b c d := by
      refine ⟨dist_pos.2 hab, ?_, ?_, a1, a2, a3, a4⟩
      · rw [hd, dPar1]; exact dist_pos.2 hbc
      · rw [hd, dPar2]
    obtain ⟨X₁, Y₁, s1⟩ := exists_square_on a c
    obtain ⟨X₂, Y₂, s2⟩ := exists_square_on a b
    obtain ⟨X₃, Y₃, s3⟩ := exists_square_on b c
    have := h a b c d hR' hlt X₁ Y₁ X₂ Y₂ X₃ Y₃ s1 s2 s3
    rwa [area_square_on s1, area_square_on s2, area_square_on s3] at this
  · intro h P Q R S hR hlt X₁ Y₁ X₂ Y₂ X₃ Y₃ h1 h2 h3
    obtain ⟨d1, d2, -, a1, a2, a3, a4⟩ := hR
    have hS := par4 a1 a2 a3 a4
    have hQR : Q ≠ R := by
      intro e; rw [hS, e, add_sub_cancel_right, dist_self] at d2; exact lt_irrefl _ d2
    have hPR : P ≠ R := by
      intro e
      have := Hb.pyth a2
      rw [e, dist_self] at this
      rw [e] at d1
      nlinarith [mul_pos d1 d1, dist_comm Q R]
    exact h P Q R S ⟨dist_pos.1 d1, hQR, a1, a2, a3, a4⟩ hlt _ _ _ (sqOnSqOf h1 hPR)
      (sqOnSqOf h2 (dist_pos.1 d1)) (sqOnSqOf h3 hQR)

/-! ### Half b -/

theorem hypPos {A B C : Pt} (hang : ∠ A B C = π / 2) (hAB : A ≠ B) : 0 < dist A C := by
  have := Hb.pyth hang
  have h1 := dist_pos.2 hAB
  by_contra hc
  have h0 : dist A C = 0 := le_antisymm (not_lt.1 hc) dist_nonneg
  rw [h0] at this
  nlinarith [sq_nonneg (dist B C)]

theorem c26_equiv : c26 ↔ Blind.c26 := by
  constructor
  · rintro h a b c d ⟨hR, hs⟩ Q hQ
    obtain ⟨hab, -, hang, -⟩ := (rectIff _ _ _ _).1 hR
    rw [sqArea hQ, rectArea hR, h a b c hab hang hs, ← hs]; ring
  · intro h A B C hAB hang hs
    have hBC : B ≠ C := dist_pos.1 (hs ▸ dist_pos.2 hAB)
    have hR := (rectIff A B C (A + C - B)).2 ⟨hAB, hBC, hang, rfl⟩
    obtain ⟨Q, hQ⟩ := sqExists _ (hypPos hang hAB)
    have := h A B C _ ⟨hR, hs⟩ Q hQ
    rw [sqArea hQ, rectArea hR, ← hs] at this
    rw [this]; ring

theorem c28_equiv : c28 ↔ Blind.c28 := by
  constructor
  · intro h a b c d hR Q₀ Q₁ Q₂ h0 h1 h12 h2
    rw [sqArea h0, sqArea h1] at h12
    rw [sqArea h2, sqArea h0]
    obtain ⟨hab, hbc, hang, -⟩ := (rectIff _ _ _ _).1 hR
    have hbc' := dist_pos.2 hbc
    obtain ⟨A, B, C, hABC, e1, e2⟩ := rt (dist b c) (dist b c) hbc'.le hbc'.le
    have hAB : A ≠ B := dist_pos.1 (e1 ▸ hbc')
    have hAC : dist A C = dist a b := by
      apply dsq dist_nonneg
      rw [Hb.pyth hABC, e1, e2, h12]; ring
    have := h A B C c b a hAB hABC (e1.trans e2.symm) (by rw [angle_comm]; exact hang)
      (by rw [dist_comm, e1]) (by rw [dist_comm, hAC])
    rw [dist_comm, this, e1]
  · intro h A B C D E F hAB hang hs hang2 hDE hEF
    have hAC := hypPos hang hAB
    have hFE : F ≠ E := dist_pos.1 (by rw [dist_comm, hEF]; exact hAC)
    have hED : E ≠ D := dist_pos.1 (by rw [dist_comm, hDE]; exact dist_pos.2 hAB)
    have hR := (rectIff F E D (F + D - E)).2 ⟨hFE, hED, by rw [angle_comm]; exact hang2, rfl⟩
    obtain ⟨Q₀, h0⟩ := sqExists _ (dist_pos.2 hED)
    obtain ⟨Q₁, h1⟩ := sqExists _ (dist_pos.2 hFE)
    obtain ⟨Q₂, h2⟩ := sqExists (dist F D) (hypPos (by rw [angle_comm]; exact hang2) hFE)
    have := h F E D _ hR Q₀ Q₁ Q₂ h0 h1 (by
      rw [sqArea h0, sqArea h1, dist_comm F E, hEF, dist_comm E D, hDE, Hb.pyth hang, ← hs]; ring) h2
    rw [sqArea h0, sqArea h2, dist_comm E D, hDE] at this
    rw [dist_comm D F, this]

theorem c30_equiv : c30 ↔ Blind.c30 := by
  constructor
  · rintro h a b c d ⟨hR, hs⟩ Q₁ Q₂ Q h1 h2 hQ
    obtain ⟨hab, -, hang, -⟩ := (rectIff _ _ _ _).1 hR
    rw [sqArea h1, sqArea h2, sqArea hQ, h a b c hab hang hs, ← hs]
  · intro h A B C hAB hang hs
    have hBC : B ≠ C := dist_pos.1 (hs ▸ dist_pos.2 hAB)
    have hR := (rectIff A B C (A + C - B)).2 ⟨hAB, hBC, hang, rfl⟩
    obtain ⟨Q₁, h1⟩ := sqExists _ (dist_pos.2 hAB)
    obtain ⟨Q, hQ⟩ := sqExists _ (hypPos hang hAB)
    have := h A B C _ ⟨hR, hs⟩ Q₁ Q₁ Q h1 h1 hQ
    rw [sqArea h1, sqArea hQ] at this
    rw [this, ← hs]

theorem c31_equiv : c31 ↔ Blind.c31 := by
  constructor
  · rintro h p q r s t u b ⟨hR, hsq⟩ hb hbl - - hu hqu Qb Q hQb hQ
    obtain ⟨-, -, hang, -⟩ := (rectIff _ _ _ _).1 hR
    rw [sqArea hQb, sqArea hQ, rectArea hR,
      h p q u (angSeg hang hu) (by rw [hqu]; exact hb) (by rw [hqu]; exact hbl), hqu, ← hsq]
    ring
  · intro h A B C hang hBC hlt
    have hAB : A ≠ B := dist_pos.1 (hBC.trans hlt)
    have hABne : dist A B ≠ 0 := (dist_pos.2 hAB).ne'
    set k := dist A B / dist B C with hk
    have kpos : 0 < k := div_pos (hBC.trans hlt) hBC
    set r : Pt := B + k • (C - B) with hr
    have dBr : dist B r = dist A B := by
      rw [hr, distSmul _ _ _ kpos.le, ← dist_eq_norm, dist_comm, hk]; field_simp
    have e := (angle_eq_pi_div_two_iff_coord _ _ _).1 hang
    have hangr : ∠ A B r = π / 2 := by
      rw [angle_eq_pi_div_two_iff_coord, hr]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination k * e
    have hBr : B ≠ r := dist_pos.1 (dBr ▸ dist_pos.2 hAB)
    have hR := (rectIff A B r (A + r - B)).2 ⟨hAB, hBr, hangr, rfl⟩
    set θ := dist B C / dist A B with hθ
    have hθ0 : 0 ≤ θ := div_nonneg hBC.le dist_nonneg
    have hθ1 : θ ≤ 1 := (div_le_one (hBC.trans hlt)).2 hlt.le
    have hθk : θ * k = 1 := by rw [hθ, hk]; field_simp
    have hC : B + θ • (r - B) = C := by
      rw [hr, show B + k • (C - B) - B = k • (C - B) by abel, smul_smul, hθk, one_smul]; abel
    have hsA : A + r - B - A = r - B := by abel
    have hdt : dist A (A + θ • (A + r - B - A)) = dist B C := by
      rw [distSmul _ _ _ hθ0, hsA, ← dist_eq_norm_sub', dBr, hθ]
      field_simp
    obtain ⟨Qb, hQb⟩ := sqExists _ hBC
    obtain ⟨Q, hQ⟩ := sqExists (dist A C) (hypPos hang hAB)
    have := h A B r (A + r - B) _ C (dist B C) ⟨hR, dBr.symm⟩ hBC hlt
      (segMem _ _ _ hθ0 hθ1) hdt (by rw [← hC]; exact segMem _ _ _ hθ0 hθ1) rfl Qb Q hQb hQ
    rw [sqArea hQb, sqArea hQ, rectArea hR, dBr] at this
    rw [this]; ring

theorem c32_equiv : c32 ↔ Blind.c32 := by
  constructor
  · rintro h p q r s t u x b hS hb hbl ht hpt hu hqu hx hpx Qb Q hQb hQ
    have hang := fwd32 hS ht hpt hu hqu hx
    have := h x t p hang (by rw [dist_comm, hpt]; exact hb) (by rw [dist_comm, hpt, dist_comm, hpx]; exact hbl)
    rw [sqArea hQb, sqArea hQ, rectArea hS.1, ← hS.2, dist_comm t x, this, dist_comm t p, hpt,
      dist_comm, hpx]
    ring
  · intro h A B C hang hBC hlt
    obtain ⟨p, q, r, s, t, u, x, hS, ht, hpt, hu, hqu, hx, hpx, hpq, htx⟩ := con32 A B C hang hBC hlt
    obtain ⟨Qb, hQb⟩ := sqExists _ hBC
    have hAB : 0 < dist A B := by
      have := Hb.pyth hang
      nlinarith [dist_nonneg (x := A) (y := B)]
    obtain ⟨Q, hQ⟩ := sqExists (dist t x) (htx ▸ hAB)
    have := h p q r s t u x _ hS hBC (hpq ▸ hlt) ht hpt hu hqu hx hpx Qb Q hQb hQ
    rw [sqArea hQb, sqArea hQ, rectArea hS.1, ← hS.2, htx, hpq] at this
    rw [this]; ring

theorem c33_equiv : c33 ↔ Blind.c33 := by
  constructor
  · rintro h p q r s t u x b hS hb hbl ht hpt hu hqu hx hpx Qb Q hQb h4 hQ
    have hang := fwd32 hS ht hpt hu hqu hx
    rw [sqArea hQb, rectArea hS.1, ← hS.2] at h4
    have hpq : dist p q = 2 * b := by
      apply dsq (by positivity); rw [← sq] at h4; rw [h4]; ring
    have hbi : 0 < b⁻¹ := inv_pos.2 hb
    have := h (b⁻¹ • x) (b⁻¹ • t) (b⁻¹ • p) (angScale _ hang)
      (by rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hbi, dist_comm, hpt]; field_simp)
      (by rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hbi, dist_comm, hpx, hpq]; field_simp)
    have h3 := this.2.2.2
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hbi, mul_pow, inv_pow] at h3
    have htx : dist t x ^ 2 = 3 * b ^ 2 := by
      rw [dist_comm]; field_simp at h3; linarith
    rw [sqArea hQb, sqArea hQ, rectArea hS.1, ← hS.2, htx, hpq]
    constructor <;> ring
  · intro h A B C hang hBC hAC
    obtain ⟨p, q, r, s, t, u, x, hS, ht, hpt, hu, hqu, hx, hpx, hpq, htx⟩ :=
      con32 A B C hang (by rw [hBC]; norm_num) (by rw [hBC, hAC]; norm_num)
    obtain ⟨Qb, hQb⟩ := sqExists (dist B C) (by rw [hBC]; norm_num)
    have hAB : 0 < dist A B := by
      have := Hb.pyth hang
      rw [hBC, hAC] at this
      nlinarith [dist_nonneg (x := A) (y := B)]
    obtain ⟨Q, hQ⟩ := sqExists (dist t x) (htx ▸ hAB)
    have := h p q r s t u x _ hS (by rw [hBC]; norm_num) (by rw [hpq, hBC, hAC]; norm_num) ht hpt hu hqu
      hx hpx Qb Q hQb (by rw [rectArea hS.1, ← hS.2, sqArea hQb, hpq, hBC, hAC]; norm_num) hQ
    rw [sqArea hQb, sqArea hQ, htx, hBC] at this
    have h3 : dist A B ^ 2 = 3 := by linarith [this.2]
    refine ⟨by rw [hAC]; norm_num, by rw [hAC, hBC, h3]; norm_num, by rw [hBC]; norm_num, h3⟩

theorem c35_core (a b c d : Pt) (hS : Blind.IsSq a b c d) :
    area (Metric.closedBall (midpoint ℝ a c)
        (dist a b / 2 + (dist (midpoint ℝ a c) a - dist a b / 2) / 3)) =
      π * (dist a b / 2 + (dist a b * √2 / 2 - dist a b / 2) / 3) ^ 2 ∧
    area (Blind.quad a b c d) = dist a b ^ 2 := by
  obtain ⟨hR, hs⟩ := hS
  obtain ⟨hab, -, hang, -⟩ := (rectIff _ _ _ _).1 hR
  have hac : dist a c = √2 * dist a b := by
    apply dsq (by positivity)
    rw [Hb.pyth hang, ← hs, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hm : dist (midpoint ℝ a c) a = dist a b * √2 / 2 := by
    rw [dist_midpoint_left, hac]; simp; ring
  have s1 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hab' := dist_pos.2 hab
  rw [hm, ballArea _ _ (by nlinarith), rectArea hR, ← hs]
  exact ⟨rfl, by ring⟩

theorem c35_equiv : c35 ↔ Blind.c35 := by
  constructor
  · intro h a b c d hS
    dsimp only
    rw [(c35_core a b c d hS).1, (c35_core a b c d hS).2]
    have hab := dist_pos.2 ((rectIff _ _ _ _).1 hS.1).1
    exact h _ hab
  · intro h a ha he
    obtain ⟨A, B, C, hang, h1, h2⟩ := rt a a ha.le ha.le
    have hAB : A ≠ B := dist_pos.1 (h1 ▸ ha)
    have hBC : B ≠ C := dist_pos.1 (h2 ▸ ha)
    have hS : Blind.IsSq A B C (A + C - B) := ⟨(rectIff _ _ _ _).2 ⟨hAB, hBC, hang, rfl⟩, h1.trans h2.symm⟩
    have := h A B C _ hS
    dsimp only at this
    rw [(c35_core _ _ _ _ hS).1, (c35_core _ _ _ _ hS).2, h1] at this
    exact this he

theorem c36_equiv : c36 ↔ Blind.c36 := by
  constructor
  · intro h O d Q hd hQ he
    rw [sqArea hQ, ballArea _ _ (by positivity)] at he
    exact h d hd (by rw [← he]; ring)
  · intro h d hd he
    obtain ⟨Q, hQ⟩ := sqExists (13 / 15 * d) (by positivity)
    exact h 0 d Q hd hQ (by rw [sqArea hQ, ballArea _ _ (by positivity), ← he]; ring)

theorem c38_equiv : c38 ↔ Blind.c38 := by
  constructor
  · intro h a b Q Qa R Qb ha hb hQ hQa hR hQb
    rw [sqArea hQ, sqArea hQa, rectOfArea hR, sqArea hQb, h a b ha hb]
  · intro h a b ha hb
    obtain ⟨Q, hQ⟩ := sqExists (a + b) (by positivity)
    obtain ⟨Qa, hQa⟩ := sqExists a ha
    obtain ⟨R, hR⟩ := rectOfExists a b ha hb
    obtain ⟨Qb, hQb⟩ := sqExists b hb
    have := h a b Q Qa R Qb ha hb hQ hQa hR hQb
    rw [sqArea hQ, sqArea hQa, rectOfArea hR, sqArea hQb] at this
    rw [this]

theorem c47_equiv : c47 ↔ Blind.c47 := by
  constructor
  · intro h S₁ S₂ A₂ A₁ hS
    obtain ⟨hR, hs⟩ := hS
    obtain ⟨h12, h2a, hang, rfl⟩ := (rectIff _ _ _ _).1 hR
    have hd : dist (S₁ + A₂ - S₂) A₂ = dist S₁ S₂ := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    have hD : S₁ + A₂ - S₂ + S₂ - A₂ = S₁ := by abel
    have e := (angle_eq_pi_div_two_iff_coord _ _ _).1 hang
    have hang' : ∠ (S₁ + A₂ - S₂) A₂ S₂ = π / 2 := by
      rw [angle_eq_pi_div_two_iff_coord]
      simp only [PiLp.add_apply, PiLp.sub_apply]
      first | linear_combination e | linear_combination -e
    have := h (S₁ + A₂ - S₂) A₂ S₂ (area (Blind.quad S₁ S₂ A₂ (S₁ + A₂ - S₂)) / 2)
      (dist_pos.1 (hd ▸ dist_pos.2 h12)) (by rw [hd, hs, dist_comm]) hang' (by
        rw [hD]; unfold Blind.quad
        rw [show ({S₁ + A₂ - S₂, A₂, S₂, S₁} : Set Pt) = {S₁, S₂, A₂, S₁ + A₂ - S₂} by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
        ring)
    rw [hD, midpoint_comm] at this
    rw [show ({S₁, S₂, midpoint ℝ (S₁ + A₂ - S₂) A₂} : Set Pt) =
        {midpoint ℝ (S₁ + A₂ - S₂) A₂, S₂, S₁} by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
    rw [midpoint_comm] at this
    exact this
  · intro h A B C X hAB hs hang hX
    have hDC : dist (A + C - B) C = dist A B := by rw [dist_comm, dPar2]
    have hS : Blind.IsSq (A + C - B) C B A := by
      have e := (angle_eq_pi_div_two_iff_coord _ _ _).1 hang
      refine ⟨(rectIff _ _ _ _).2 ⟨dist_pos.1 (hDC ▸ dist_pos.2 hAB), ?_, ?_, by abel⟩, ?_⟩
      · exact dist_pos.1 (by rw [dist_comm, ← hs]; exact dist_pos.2 hAB)
      · rw [angle_eq_pi_div_two_iff_coord]
        simp only [PiLp.add_apply, PiLp.sub_apply]
        first | linear_combination e | linear_combination -e
      · rw [hDC, hs, dist_comm]
    have := h _ _ _ _ hS
    unfold Blind.quad at this
    rw [show ({A + C - B, C, B, A} : Set Pt) = {A, B, C, A + C - B} by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto, hX,
      show ({A + C - B, C, midpoint ℝ A B} : Set Pt) = {midpoint ℝ A B, C, A + C - B} by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] at this
    rw [this]; ring

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · intro h a b c d hR
    obtain ⟨hab, hbc, hang, rfl⟩ := (rectIff _ _ _ _).1 hR
    have := h a b c (area (Blind.quad a b c (a + c - b)) / 2) hab hbc hang (by unfold Blind.quad; ring)
    exact this
  · intro h A B C X hAB hBC hang hX
    have := h A B C (A + C - B) ((rectIff _ _ _ _).2 ⟨hAB, hBC, hang, rfl⟩)
    unfold Blind.quad at this
    rw [this, hX]; ring

/-! ### Statements restated to the faithful (independent) form: the same proposition -/

theorem c01_equiv : c01 ↔ Blind.c01 := Iff.rfl

theorem c02_equiv : c02 ↔ Blind.c02 := Iff.rfl

theorem c08_equiv : c08 ↔ Blind.c08 := Iff.rfl

theorem c27_equiv : c27 ↔ Blind.c27 := Iff.rfl

theorem c29_equiv : c29 ↔ Blind.c29 := Iff.rfl

theorem c34_equiv : c34 ↔ Blind.c34 := Iff.rfl

theorem c37_equiv : c37 ↔ Blind.c37 := Iff.rfl

theorem c39_equiv : c39 ↔ Blind.c39 := Iff.rfl

theorem c43_equiv : c43 ↔ Blind.c43 := Iff.rfl

theorem c45_equiv : c45 ↔ Blind.c45 := Iff.rfl

theorem c46_equiv : c46 ↔ Blind.c46 := Iff.rfl

end OldestOpen.Fidelity.r3u48
