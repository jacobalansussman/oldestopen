import Mathlib
import OldestOpen.Listed.r3u45a
import OldestOpen.Listed.r3u45b
import OldestOpen.Fidelity.r3u45Blind

/-!
# r3u45: main statements against blind statements

Not proved here: c02, c03, c04 (they differ in content), c09 (same content, bridge not completed).
-/

namespace OldestOpen.Listed.r3u45.Fidelity

open EuclideanGeometry OldestOpen.Euclid
open scoped Real

/-! ## Bridges -/

lemma affInd_of_right {A B C : Pt} (hA : A ≠ C) (hB : B ≠ C) (h : ∠ A C B = π / 2) :
    AffineIndependent ℝ ![A, B, C] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  have e : ({A, C, B} : Set Pt) = {A, B, C} := by rw [Set.pair_comm C B]
  rw [← e] at hcol
  rcases (collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi).1 hcol with h1 | h1 | h1 | h1
  · exact hA h1
  · exact hB h1
  · rw [h] at h1; linarith [Real.pi_pos]
  · rw [h] at h1; linarith [Real.pi_pos]

lemma rightAngle {P Q R : Pt} (h : inner ℝ (P - Q) (R - Q) = 0) : ∠ P Q R = π / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simpa using h

def toSyl : Bool → Blind.Syl
  | false => .g
  | true => .l

def ofSyl : Blind.Syl → Bool
  | .g => false
  | .l => true

lemma toSyl_inj : Function.Injective toSyl := by
  intro a b h; cases a <;> cases b <;> simp_all [toSyl]

lemma to_of (s : Blind.Syl) : toSyl (ofSyl s) = s := by cases s <;> rfl

lemma map_to_of (w : List Blind.Syl) : (w.map ofSyl).map toSyl = w := by
  induction w with
  | nil => rfl
  | cons s w ih => simp only [List.map_cons, to_of, ih]

lemma prastara_map : ∀ n, Blind.prastara n = (Ha.prastara n).map (List.map toSyl)
  | 0 => by simp [Blind.prastara, Ha.prastara]
  | n + 1 => by
    simp [Blind.prastara, Ha.prastara, prastara_map n, List.map_map, Function.comp_def, toSyl]

lemma nasta_map : ∀ n k, Blind.nasta n k = (Ha.nasta n k).map toSyl
  | 0, _ => by simp [Blind.nasta, Ha.nasta]
  | n + 1, k => by
    rw [Blind.nasta, Ha.nasta]
    split_ifs <;> simp [nasta_map n, toSyl]

lemma uddista_cons (s : Bool) (w : List Bool) :
    Ha.uddista (s :: w) = if s then 2 * Ha.uddista w else 2 * Ha.uddista w - 1 := rfl

lemma uddista_map (w : List Bool) : Blind.uddista (w.map toSyl) = Ha.uddista w := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp [Blind.uddista, uddista_cons, ih, toSyl]

lemma card_syl : Fintype.card Blind.Syl = 2 := rfl

lemma len_card (n : ℕ) : (Ha.prastara n).length = Fintype.card (Fin n → Blind.Syl) := by
  rw [Ha.length_prastara, Fintype.card_fun, Fintype.card_fin, card_syl]

lemma sankhya_same (n : ℕ) : Blind.sankhya n = Ha.sankhya n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [Blind.sankhya, Ha.sankhya]
    · rw [Blind.sankhya, Ha.sankhya]
      split_ifs
      · rw [ih _ (by omega)]
      · rw [ih _ (by omega)]

lemma idx_eq {α : Type*} [BEq α] [LawfulBEq α] {l : List α} (hl : l.Nodup) (k : ℕ) (hk : k < l.length) :
    l.idxOf l[k] = k := by
  have h1 : l.idxOf l[k] < l.length := List.idxOf_lt_length_of_mem (List.getElem_mem hk)
  exact (hl.getElem_inj_iff).1 (List.getElem_idxOf h1)

lemma exists_frac {o : ℚ} (ho : 0 < o) : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ o = (p : ℚ) / q := by
  have hn : 0 < o.num := Rat.num_pos.mpr ho
  refine ⟨o.num.toNat, o.den, by omega, o.den_pos, ?_⟩
  have h1 : ((o.num.toNat : ℕ) : ℚ) = (o.num : ℚ) := by
    have : ((o.num.toNat : ℕ) : ℤ) = o.num := Int.toNat_of_nonneg hn.le
    exact_mod_cast this
  rw [h1, Rat.num_div_den]

lemma mulQ_iff {X Y : ℕ} (hY : 0 < Y) : Blind.multipleQ ((X : ℚ) / Y) ↔ Hb.Multiple X Y := by
  have hY' : (Y : ℚ) ≠ 0 := by exact_mod_cast hY.ne'
  constructor
  · rintro ⟨k, hk, e⟩
    refine ⟨k, hk, ?_⟩
    rw [div_eq_iff hY'] at e
    exact_mod_cast e
  · rintro ⟨k, hk, e⟩
    refine ⟨k, hk, ?_⟩
    rw [div_eq_iff hY']
    exact_mod_cast e

lemma spQ_iff {X Y : ℕ} (hY : 0 < Y) : Blind.superparticularQ ((X : ℚ) / Y) ↔ Hb.Superpart X Y := by
  have hY' : (Y : ℚ) ≠ 0 := by exact_mod_cast hY.ne'
  constructor
  · rintro ⟨n, hn, e⟩
    refine ⟨n, hn, ?_⟩
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [div_eq_div_iff hY' hn'] at e
    have : ((n * X : ℕ) : ℚ) = ((n + 1) * Y : ℕ) := by push_cast; linear_combination e
    exact_mod_cast this
  · rintro ⟨n, hn, e⟩
    refine ⟨n, hn, ?_⟩
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [div_eq_div_iff hY' hn']
    have : ((n * X : ℕ) : ℚ) = ((n + 1) * Y : ℕ) := by rw [e]
    push_cast at this
    linear_combination this

lemma eqc {X Y a b : ℕ} (hY : 0 < Y) (hb : 0 < b) : (X : ℚ) / Y = (a : ℚ) / b ↔ X * b = a * Y := by
  rw [div_eq_div_iff (by exact_mod_cast hY.ne') (by exact_mod_cast hb.ne')]
  norm_cast

lemma lec {X Y a b : ℕ} (hY : 0 < Y) (hb : 0 < b) : (X : ℚ) / Y ≤ (a : ℚ) / b ↔ X * b ≤ a * Y := by
  rw [div_le_div_iff₀ (by exact_mod_cast hY) (by exact_mod_cast hb)]
  norm_cast

lemma eq32 {X Y : ℕ} (hY : 0 < Y) : (X : ℚ) / Y = 3 / 2 ↔ 2 * X = 3 * Y := by
  have := eqc (X := X) (a := 3) (b := 2) hY (by norm_num)
  push_cast at this
  rw [this]; constructor <;> intro <;> omega

lemma eq43 {X Y : ℕ} (hY : 0 < Y) : (X : ℚ) / Y = 4 / 3 ↔ 3 * X = 4 * Y := by
  have := eqc (X := X) (a := 4) (b := 3) hY (by norm_num)
  push_cast at this
  rw [this]; constructor <;> intro <;> omega

lemma le32 {X Y : ℕ} (hY : 0 < Y) : (X : ℚ) / Y ≤ 3 / 2 ↔ 2 * X ≤ 3 * Y := by
  have := lec (X := X) (a := 3) (b := 2) hY (by norm_num)
  push_cast at this
  rw [this]; constructor <;> intro <;> omega

lemma le43 {X Y : ℕ} (hY : 0 < Y) : (X : ℚ) / Y ≤ 4 / 3 ↔ 3 * X ≤ 4 * Y := by
  have := lec (X := X) (a := 4) (b := 3) hY (by norm_num)
  push_cast at this
  rw [this]; constructor <;> intro <;> omega

lemma ltQ {X Y Z : ℕ} (hY : 0 < Y) (hZ : 0 < Z) : (Y : ℚ) / Z < (X : ℚ) / Y ↔ Y * Y < X * Z := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hZ) (by exact_mod_cast hY)]
  norm_cast

lemma prod_eq {X Y Z : ℕ} (hY : 0 < Y) : (X : ℚ) / Y * ((Y : ℚ) / Z) = (X : ℚ) / Z := by
  rw [div_mul_div_comm, mul_comm (X : ℚ) (Y : ℚ), mul_div_mul_left _ _ (by exact_mod_cast hY.ne')]

lemma sqfrac {A B C : ℕ} (hB : 0 < B) (hC : 0 < C) (e : A * C = B * B) :
    ((A : ℚ) / B) ^ 2 = (A : ℚ) / C := by
  have hB' : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  have hC' : (C : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
  have e' : (A : ℚ) * C = B * B := by exact_mod_cast e
  rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hB') hC']
  linear_combination (A : ℚ) * e'

lemma pq_sq {p q : ℕ} : ((p : ℚ) / q) ^ 2 = ((p * p : ℕ) : ℚ) / ((q * q : ℕ) : ℚ) := by
  push_cast; ring

lemma pq_one {p q : ℕ} (hp : 0 < p) : (p : ℚ) / q = ((p * p : ℕ) : ℚ) / ((p * q : ℕ) : ℚ) := by
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast hp.ne')]

/-! ## Jiuzhang suanshu -/

theorem c01_equiv : c01 ↔ Blind.c01 := by
  constructor
  · intro h a b n p e ha hb hn hp he hab hd hbn
    obtain ⟨N, q, hN, hq, hnq⟩ := exists_frac hn
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    have hNq : (N : ℚ) = n * q := by rw [hnq, div_mul_cancel₀ _ hq']
    obtain ⟨h1, -⟩ := h N a b (p * q) (e * q) hN ha hb (by positivity) hab
      (by rw [hNq, ← hbn]; ring)
      (hd.imp (fun hd => by rw [hNq]; linear_combination (q : ℚ) * hd)
        (fun hd => by rw [hNq]; linear_combination (-(q : ℚ)) * hd))
    rw [hNq, mul_div_right_comm] at h1
    exact ⟨mul_right_cancel₀ hq' h1, hbn.symm⟩
  · intro h n a b P e hn ha hb he hab hbn hd
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    have hP : 0 < P := by rw [← hbn]; positivity
    exact h a b n P e ha hb (by exact_mod_cast hn) hP he hab
      (hd.imp (fun h => by linarith) (fun h => by linarith)) hbn

theorem c04_equiv : c04 ↔ Blind.c04 := Iff.rfl

theorem c06_equiv : c06 ↔ Blind.c06 := by
  constructor <;> intro h A B C hT hang <;> exact h A B C hT (by rwa [angle_comm] at hang)

theorem c07_equiv : c07 ↔ Blind.c07 := by
  constructor
  · intro h A B C hT hang
    have hp := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C B).2
      (by rwa [angle_comm] at hang)
    rw [dist_comm A C, dist_comm B C] at hp
    have ha : 0 < dist C A := dist_pos.2 (Ha.ne02 hT).symm
    have hw : 0 < dist C B := dist_pos.2 (Ha.ne12 hT).symm
    have hL : 0 ≤ dist A B := dist_nonneg
    have hd : 0 < dist A B - dist C B := by nlinarith [mul_pos ha ha]
    obtain ⟨h1, -⟩ := h (2 * dist C A) (dist A B - dist C B) (dist C B) (dist A B) (by positivity) hd hw
      (by linarith) (by ring) (by linear_combination -hp)
    dsimp only
    refine ⟨?_, by ring⟩
    calc dist C B = _ := h1
      _ = _ := by ring
  · intro h s d w L hs hd hw hL hLwd hpy
    have hCA : dist (0 : Pt) (EuclideanSpace.single 0 (s / 2)) = s / 2 := by
      rw [dist_zero_left, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hs)]
    have hCB : dist (0 : Pt) (EuclideanSpace.single 1 w) = w := by
      rw [dist_zero_left, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hw]
    have hang : ∠ (EuclideanSpace.single 0 (s / 2) : Pt) (0 : Pt) (EuclideanSpace.single 1 w) = π / 2 := by
      apply rightAngle
      simp [EuclideanSpace.inner_single_left]
    have hT := affInd_of_right (by intro e; rw [e, dist_self] at hCA; linarith)
      (by intro e; rw [e, dist_self] at hCB; linarith) hang
    have hp := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two _ _ _).2 hang
    rw [dist_comm _ (0 : Pt), dist_comm (EuclideanSpace.single 1 w : Pt) (0 : Pt), hCA, hCB] at hp
    have hAB : dist (EuclideanSpace.single 0 (s / 2) : Pt) (EuclideanSpace.single 1 w) = L := by
      have h0 := dist_nonneg (x := (EuclideanSpace.single 0 (s / 2) : Pt)) (y := EuclideanSpace.single 1 w)
      have hm : (dist (EuclideanSpace.single 0 (s / 2) : Pt) (EuclideanSpace.single 1 w) - L) *
          (dist (EuclideanSpace.single 0 (s / 2) : Pt) (EuclideanSpace.single 1 w) + L) = 0 := by
        linear_combination hp + hpy
      have := (mul_eq_zero.1 hm).resolve_right (by linarith)
      linarith
    have h1 := h _ _ _ hT (by rwa [angle_comm] at hang)
    dsimp only at h1
    rw [hCA, hCB, hAB] at h1
    have hd' : d = L - w := by linarith
    subst hd'
    exact ⟨h1.1, hLwd⟩

theorem c08_equiv : c08 ↔ Blind.c08 := by
  constructor
  · intro h A B C hT hang P Q R hP hQ hR hPC hd hv
    rw [vsub_eq_sub, vsub_eq_sub] at hv
    exact h A B C P R Q hT hang (mem_segment_iff_wbtw.1 hP) (mem_segment_iff_wbtw.1 hQ)
      (mem_segment_iff_wbtw.1 hR) (by calc R - C = (P - C) + (R - P) := by abel
                                        _ = _ := by rw [hv]) hd hPC
  · intro h A B C P Q R hT hang hP hR hQ hv hd hPC
    exact h A B C hT hang P R Q (mem_segment_iff_wbtw.2 hP) (mem_segment_iff_wbtw.2 hR)
      (mem_segment_iff_wbtw.2 hQ) hPC hd (by
        rw [vsub_eq_sub, vsub_eq_sub]
        calc Q - P = (Q - C) - (P - C) := by abel
          _ = R - C := by rw [hv]; abel)

theorem c10_equiv : c10 ↔ Blind.c10 := by
  constructor
  · intro h k l m x hk hl hm hx hcol
    apply h k l m x hk hl hm hx
    rw [collinear_iff_of_mem (p₀ := ((0 : ℝ), x / 2 + k)) (by simp)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r1, hr1⟩ := hv (-(x / 2), x / 2) (by simp)
    obtain ⟨r2, hr2⟩ := hv (-m, -(x / 2) - l) (by simp)
    have e1 := congrArg Prod.fst hr1
    have e2 := congrArg Prod.snd hr1
    have e3 := congrArg Prod.fst hr2
    have e4 := congrArg Prod.snd hr2
    simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2 e3 e4
    have hA : r1 * v.1 = -(x / 2) := by linarith
    have hB : r1 * v.2 = -k := by linarith
    have hC : r2 * v.1 = -m := by linarith
    have hD : r2 * v.2 = -(x + k + l) := by linarith
    have key : x / 2 * (k + x + l) = m * k := by
      linear_combination (k + x + l) * hA - (r1 * v.1) * hD - m * hB + (r1 * v.2) * hC
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact key
  · intro h k l m x hk hl hm hx hr
    apply h k l m x hk hl hm hx
    rw [div_eq_div_iff (by positivity) (by positivity)] at hr
    rw [collinear_iff_of_mem (p₀ := ((0 : ℝ), x / 2 + k)) (by simp)]
    refine ⟨(-(x / 2), -k), ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · refine ⟨1, ?_⟩
      rw [vadd_eq_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_eq_mul, Prod.mk.injEq]
      constructor <;> ring
    · refine ⟨(k + x + l) / k, ?_⟩
      rw [vadd_eq_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_eq_mul, Prod.mk.injEq]
      have hm' : m = x / 2 * (k + x + l) / k := by rw [eq_div_iff hk.ne']; linarith
      constructor
      · rw [hm']; ring
      · field_simp; ring

/-! ## Zhoubi suanjing -/

theorem c11_equiv : c11 ↔ Blind.c11 := by
  constructor
  · intro h A B C hang h3 h4
    have hang' : ∠ A C B = π / 2 := by rwa [angle_comm] at hang
    exact h A B C (affInd_of_right (fun e => by rw [e, dist_self] at h3; norm_num at h3)
      (fun e => by rw [e, dist_self] at h4; norm_num at h4) hang') hang' h3 h4
  · intro h A B C _ hang h3 h4
    exact h A B C (by rwa [angle_comm] at hang) h3 h4

theorem c13_equiv : c13 ↔ Blind.c13 := by
  constructor
  · intro h r d hr hd k hk
    have := (h d (fun j : ℕ => r + j * d) (by simpa using hr) hd (fun j => by push_cast; ring)).2.2 k hk
    simp only [Nat.cast_zero, zero_mul, add_zero] at this
    exact this
  · intro h d r hr0 hd hrec
    have key : ∀ k : ℕ, r k = r 0 + k * d := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [hrec, ih]; push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · have := h (r 0) d hr0 hd 1 (by norm_num); rw [key 1]; push_cast at this ⊢; linarith
    · have := h (r 0) d hr0 hd 2 (by norm_num); rw [key 2]; push_cast at this ⊢; linarith
    · intro k hk; rw [key k]; exact h (r 0) d hr0 hd k hk

/-! ## Pingala -/

theorem c15_equiv : c15 ↔ Blind.c15 := by
  constructor
  · intro h n hn
    obtain ⟨hnd, hmem⟩ := h n hn
    rw [prastara_map]
    refine ⟨hnd.map (List.map_injective_iff.2 toSyl_inj), fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
      rw [List.length_map]; exact (hmem u).1 hu
    · exact List.mem_map.2 ⟨w.map ofSyl, (hmem _).2 (by rw [List.length_map]; exact hw), map_to_of w⟩
  · intro h n hn
    obtain ⟨hnd, hmem⟩ := h n hn
    rw [prastara_map] at hnd hmem
    refine ⟨List.Nodup.of_map _ hnd, fun w => ?_⟩
    rw [← List.length_map (f := toSyl), ← hmem (w.map toSyl)]
    exact (List.mem_map_of_injective (List.map_injective_iff.2 toSyl_inj)).symm

theorem c16_equiv : c16 ↔ Blind.c16 := by
  rw [c16, Blind.c16, len_card]

theorem c17_equiv : c17 ↔ Blind.c17 := by
  constructor
  · intro h n k hn hk1 hk2
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : j < (Ha.prastara n).length := by rw [Ha.length_prastara]; omega
    rw [prastara_map, nasta_map, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_eq_getElem hj,
      h n hn j hj]
    rfl
  · intro h n hn k hk
    have hk' := hk
    rw [Ha.length_prastara] at hk'
    have := h n (k + 1) hn (by omega) (by omega)
    rw [prastara_map, nasta_map, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_eq_getElem hk] at this
    have e : List.map toSyl (Ha.prastara n)[k] = List.map toSyl (Ha.nasta n (k + 1)) := Option.some.inj this
    exact (List.map_injective_iff.2 toSyl_inj e).symm

theorem c18_equiv : c18 ↔ Blind.c18 := by
  have hnd : ∀ n, ((Ha.prastara n).map (List.map toSyl)).Nodup := fun n =>
    (Ha.nodup_prastara n).map (List.map_injective_iff.2 toSyl_inj)
  constructor
  · intro h n hn w hw
    rw [prastara_map] at hw ⊢
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    have hk := List.idxOf_lt_length_of_mem hu
    have hku := List.getElem_idxOf hk
    have hk' : (Ha.prastara n).idxOf u < ((Ha.prastara n).map (List.map toSyl)).length := by
      rw [List.length_map]; exact hk
    have e1 : ((Ha.prastara n).map (List.map toSyl))[(Ha.prastara n).idxOf u] = List.map toSyl u := by
      rw [List.getElem_map, hku]
    rw [uddista_map, ← e1, idx_eq (hnd n) _ hk']
    have := h n hn _ hk
    rw [hku] at this
    exact this
  · intro h n hn k hk
    have hw : List.map toSyl (Ha.prastara n)[k] ∈ Blind.prastara n := by
      rw [prastara_map]; exact List.mem_map_of_mem (List.getElem_mem hk)
    have := h n hn _ hw
    have hk' : k < ((Ha.prastara n).map (List.map toSyl)).length := by rw [List.length_map]; exact hk
    have e1 : ((Ha.prastara n).map (List.map toSyl))[k] = List.map toSyl (Ha.prastara n)[k] := by
      rw [List.getElem_map]
    rw [uddista_map, prastara_map, ← e1, idx_eq (hnd n) _ hk'] at this
    exact this

theorem c19_equiv : c19 ↔ Blind.c19 := by
  simp only [c19, Blind.c19, len_card, sankhya_same]

theorem c20_equiv : c20 ↔ Blind.c20 := by
  simp only [c20, Blind.c20, len_card]

/-! ## Caraka -/

theorem c21_equiv : c21 ↔ Blind.c21 := by
  rw [c21, Blind.c21, Finset.powerset_univ]

theorem c22_equiv : c22 ↔ Blind.c22 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun s hs => ?_⟩
    obtain ⟨t, rfl⟩ := h2 s hs
    refine ⟨t, rfl, fun t' ht' => ?_⟩
    by_contra hne
    have : t' ∈ Finset.univ.erase t := Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
    rw [ht'] at this
    simp at this
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun s hs => (h2 s hs).exists⟩

/-! ## Siculus Flaccus -/

lemma sq_fourth {X X' Y' Y : Pt} (h : Hb.IsSquare X X' Y' Y) : Y' = X' + (Y - X) := by
  obtain ⟨_, d2, d3, _, a2, a3, _⟩ := h
  have o2 := Ha.orth a2
  have o3 := Ha.orth a3
  have hwu : inner ℝ (Y' - X') (X' - X) = 0 := by
    rw [show X' - X = -(X - X') by abel, inner_neg_right, real_inner_comm, o2, neg_zero]
  have hww : inner ℝ (Y' - X') (Y - X) = inner ℝ (Y' - X') (Y' - X') := by
    rw [show X' - Y' = -(Y' - X') by abel, show Y - Y' = (Y - X) - (X' - X) - (Y' - X') by abel,
      inner_neg_left, inner_sub_right, inner_sub_right, hwu] at o3
    linarith
  have hn : ‖Y' - X'‖ = ‖Y - X‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, d2, d3]
  have h0 : ‖(Y' - X') - (Y - X)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hn, hww, real_inner_self_eq_norm_sq, hn]; ring
  have h1 := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0))
  rw [← h1]; abel

theorem c30_equiv : c30 ↔ Blind.c30 := by
  constructor
  · intro h A B D h1 h2 hang
    have h0 : inner ℝ (B - A) (D - A) = 0 := Ha.orth hang
    have hBE : dist B (B + (D - A)) = 10 := by
      rw [dist_eq_norm, show B - (B + (D - A)) = -(D - A) by abel, norm_neg, ← dist_eq_norm, dist_comm, h2]
    have hED : dist (B + (D - A)) D = 10 := by
      rw [dist_eq_norm, show B + (D - A) - D = B - A by abel, ← dist_eq_norm, dist_comm, h1]
    have hDA : dist D A = 10 := by rw [dist_comm, h2]
    have hsq : Hb.IsSquare A B (B + (D - A)) D := by
      refine ⟨by rw [h1, hBE], by rw [hBE, hED], by rw [hED, hDA], by rwa [angle_comm] at hang, ?_, ?_, ?_⟩
      · apply rightAngle
        rw [show B + (D - A) - B = D - A by abel, show A - B = -(B - A) by abel, inner_neg_left, h0, neg_zero]
      · apply rightAngle
        rw [show B - (B + (D - A)) = -(D - A) by abel, show D - (B + (D - A)) = -(B - A) by abel,
          inner_neg_left, inner_neg_right, neg_neg, real_inner_comm, h0]
      · apply rightAngle
        rw [show B + (D - A) - D = B - A by abel, show A - D = -(D - A) by abel, inner_neg_right, h0,
          neg_zero]
    have := h A B (B + (D - A)) D hsq h2
    rw [Hb.iugerum] at this
    rw [Blind.iugerum]
    exact this
  · intro h X X' Y' Y hsq hd
    have hY' := sq_fourth hsq
    obtain ⟨d1, d2, d3, a1, _, _, _⟩ := hsq
    have hXX' : dist X X' = 10 := d1.trans (d2.trans (d3.trans (by rw [dist_comm]; exact hd)))
    have := h X X' Y hXX' hd (by rwa [angle_comm] at a1)
    subst hY'
    rw [Blind.iugerum] at this
    rw [Hb.iugerum]
    exact this

theorem c31_equiv : c31 ↔ Blind.c31 := c30_equiv

/-! ## Euclid, Sectio canonis -/

theorem c32_equiv : c32 ↔ Blind.c32 := by
  constructor
  · intro h B C D hC hCB hD e hm
    exact h B C D (by omega) hC hD e hm
  · intro h B C D _ hC hD e hm
    have hCB : C < B := by obtain ⟨k, hk, hkB⟩ := hm; nlinarith
    exact h B C D hC hCB hD e hm

theorem c33_equiv : c33 ↔ Blind.c33 := by
  constructor
  · intro h B C D hC hCB hD e hm
    exact h B C D (by omega) hC hD e hm
  · intro h B C D _ hC hD e hm
    have hCB : C < B := by
      obtain ⟨k, hk, hkD⟩ := hm
      by_contra hh
      push_neg at hh
      subst hkD
      nlinarith [Nat.mul_le_mul hh hh, mul_pos hC hC]
    exact h B C D hC hCB hD e hm

theorem c34_equiv : c34 ↔ Blind.c34 := by
  constructor
  · intro h f m hm hpos hc hd i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact dvd_refl _
    rcases lt_or_eq_of_le hi with him | rfl
    · exact h f m ⟨hm, hpos, fun i hi => by rw [hc i hi]; ring⟩ hd i hi0 him
    · exact hd
  · rintro h a m ⟨hm, hpos, hc⟩ hd i _ him
    exact h a m hm hpos (fun i hi => by rw [hc i hi]; ring) hd i him.le

theorem c35_equiv : c35 ↔ Blind.c35 := by
  constructor
  · rintro h B C hC hs k hk ⟨f, h0, hk1, hpos, hc⟩
    have hB : 0 < B := by
      obtain ⟨n, hn, e⟩ := hs
      have : 0 < (n + 1) * C := Nat.mul_pos (by omega) hC
      rw [← e] at this
      exact Nat.pos_of_ne_zero (by rintro rfl; simp at this)
    exact h B C hB hC hs ⟨f, k + 1, ⟨by omega, hpos, fun i hi => by rw [hc i hi]; ring⟩, h0, hk1⟩
  · rintro h B C _ hC hs ⟨a, m, ⟨hm, hpos, hc⟩, h0, hmB⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact h B C hC hs k (by omega) ⟨a, h0, hmB, hpos, fun i hi => by rw [hc i hi]; ring⟩

lemma least_iff (a b : ℕ) : Hb.Least a b ↔ 0 < a ∧ 0 < b ∧ Nat.Coprime a b := by
  constructor
  · rintro ⟨ha, hb, hmin⟩
    obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd a b := ⟨_, rfl⟩
    obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
    rw [← hg] at ha' hb'
    have hg0 : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_left b ha
    have ha'0 : 0 < a' := by
      rcases Nat.eq_zero_or_pos a' with h | h
      · rw [h] at ha'; omega
      · exact h
    have hb'0 : 0 < b' := by
      rcases Nat.eq_zero_or_pos b' with h | h
      · rw [h] at hb'; omega
      · exact h
    have hle := hmin a' b' ha'0 hb'0 (by rw [ha', hb']; ring)
    have hg1 : g = 1 := by
      rcases Nat.lt_or_ge g 2 with h | h
      · omega
      · nlinarith
    refine ⟨ha, hb, ?_⟩
    show Nat.gcd a b = 1
    rw [← hg]; exact hg1
  · rintro ⟨ha, hb, hcop⟩
    refine ⟨ha, hb, fun a' b' ha' _ e => Nat.le_of_dvd ha' ?_⟩
    exact hcop.dvd_of_dvd_mul_right ⟨b', by rw [e]; ring⟩

theorem c36_equiv : c36 ↔ Blind.c36 := by
  constructor
  · intro h a b p q ha hb hp hq hcop e k hmk
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨fun i => if i = 0 then p else q, by simp, by simp, ?_, fun i hi => by omega⟩
      intro i _; dsimp only; split_ifs <;> assumption
    obtain ⟨f, h0, h1, hpos, hc⟩ := hmk
    obtain ⟨s, ⟨_, hpos', hc'⟩, s0, sm⟩ := h a b p q (k + 1) ((least_iff a b).2 ⟨ha, hb, hcop⟩) hp hq
      (by rw [Nat.mul_comm p b, Nat.mul_comm q a]; exact e.symm)
      ⟨f, ⟨by omega, hpos, fun i hi => by rw [hc i hi]; ring⟩, h0, h1⟩
    exact ⟨s, s0, sm, hpos', fun i hi => by rw [hc' i hi]; ring⟩
  · rintro h a b A B m hl hA hB e ⟨s, ⟨hm, hpos, hc⟩, s0, sm⟩
    obtain ⟨ha, hb, hcop⟩ := (least_iff a b).1 hl
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨f, f0, f1, fpos, fc⟩ := h a b A B ha hb hA hB hcop
      (by rw [Nat.mul_comm a B, Nat.mul_comm b A]; exact e.symm) k
      ⟨s, s0, sm, hpos, fun i hi => by rw [hc i hi]; ring⟩
    exact ⟨f, ⟨hm, fpos, fun i hi => by rw [fc i hi]; ring⟩, f0, f1⟩

theorem c37_equiv : c37 ↔ Blind.c37 := by
  constructor
  · intro h B C D hC hCB hD e hm
    exact h B C D (by omega) hC hD e hm
  · intro h B C D _ hC hD e hm
    rcases lt_or_ge C B with hCB | hBC
    · exact h B C D hC hCB hD e hm
    · have hDC : D ≤ C := by nlinarith [Nat.mul_le_mul hBC hBC]
      refine ⟨fun ⟨k, hk, hkD⟩ => by nlinarith, fun ⟨n, hn, hnD⟩ => by nlinarith [Nat.mul_le_mul_left n hDC]⟩

theorem c38_equiv : c38 ↔ Blind.c38 := by
  constructor
  · intro h B C D hC hCB hD e hn
    exact h B C D (by omega) hC hD e hn
  · intro h B C D _ hC hD e hn hm
    have hCB : C < B := by obtain ⟨k, hk, hkB⟩ := hm; nlinarith
    exact h B C D hC hCB hD e hn hm

lemma q32 : (3 / 2 : ℚ) = ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by norm_num
lemma q43 : (4 / 3 : ℚ) = ((4 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) := by norm_num

theorem c39_equiv : c39 ↔ Blind.c39 := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun A B C hC e1 e2 => h1 A B C (by omega) (by omega) hC e1 e2, ?_, ?_, ?_⟩
    · rw [q32]; exact (spQ_iff (by norm_num)).2 h2
    · rw [q43]; exact (spQ_iff (by norm_num)).2 h3
    · intro r hr
      obtain ⟨n, hn, rfl⟩ := hr
      have hsp : Hb.Superpart (n + 1) n := ⟨n, hn, by ring⟩
      rw [show ((n : ℚ) + 1) / n = ((n + 1 : ℕ) : ℚ) / ((n : ℕ) : ℚ) by push_cast; ring]
      exact ⟨(le32 (by omega)).2 (h4 _ _ (by omega) (by omega) hsp),
        fun hne => (le43 (by omega)).2 (h5 _ _ (by omega) (by omega) hsp
          (fun heq => hne ((eq32 (by omega)).2 heq)))⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun A B C _ _ hC e1 e2 => h1 A B C hC e1 e2, ?_, ?_, ?_, ?_⟩
    · rw [q32] at h2; exact (spQ_iff (by norm_num)).1 h2
    · rw [q43] at h3; exact (spQ_iff (by norm_num)).1 h3
    · intro X Y _ hY hs
      exact (le32 hY).1 (h4 _ ((spQ_iff hY).2 hs)).1
    · intro X Y _ hY hs hne
      exact (le43 hY).1 ((h4 _ ((spQ_iff hY).2 hs)).2 (fun heq => hne ((eq32 hY).1 heq)))

theorem c40_equiv : c40 ↔ Blind.c40 := by
  constructor
  · intro h A B C _ e1 e2; exact h A B C e1 e2
  · intro h A B C e1 e2
    rcases Nat.eq_zero_or_pos C with rfl | hC
    · omega
    · exact h A B C hC e1 e2

theorem c41_equiv : c41 ↔ Blind.c41 := by
  constructor
  · intro h A B C _ e1 e2; exact h A B C e1 e2
  · intro h A B C e1 e2
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · omega
    · exact h A B C hB e1 e2

theorem c42_equiv : c42 ↔ Blind.c42 := Iff.rfl

theorem c43_equiv : c43 ↔ Blind.c43 := by
  constructor
  · intro h o ho hc
    obtain ⟨p, q, hp, hq, rfl⟩ := exists_frac (by linarith : (0 : ℚ) < o)
    have hC : 0 < q * q := Nat.mul_pos hq hq
    have hB : 0 < p * q := Nat.mul_pos hp hq
    rw [pq_sq, mulQ_iff hC, spQ_iff hC] at hc
    rw [pq_one hp, mulQ_iff hB]
    exact h (p * p) (p * q) (q * q) (Nat.mul_pos hp hp) hB hC (by ring) hc
  · intro h A B C hA hB hC e hc
    rcases le_or_gt A B with hAB | hAB
    · exfalso
      have hCA : A ≤ C := by nlinarith [Nat.mul_le_mul hAB hAB]
      rcases hc with ⟨k, hk, hk'⟩ | ⟨n, hn, hn'⟩
      · nlinarith
      · nlinarith [Nat.mul_le_mul_left n hCA]
    · have h1 : (1 : ℚ) < A / B := by
        rw [lt_div_iff₀ (by exact_mod_cast hB), one_mul]; exact_mod_cast hAB
      have := h (A / B) h1 (by rw [sqfrac hB hC e, mulQ_iff hC, spQ_iff hC]; exact hc)
      exact (mulQ_iff hB).1 this

theorem c44_equiv : c44 ↔ Blind.c44 := by
  constructor
  · intro h r hr hnm hc
    obtain ⟨p, q, hp, hq, rfl⟩ := exists_frac (by linarith : (0 : ℚ) < r)
    have hC : 0 < q * q := Nat.mul_pos hq hq
    have hB : 0 < p * q := Nat.mul_pos hp hq
    rw [pq_sq, mulQ_iff hC] at hnm
    rw [pq_one hp, mulQ_iff hB, spQ_iff hB] at hc
    rw [pq_one hp, spQ_iff hB]
    exact h (p * p) (p * q) (q * q) (Nat.mul_pos hp hp) hB hC (by ring) hnm hc
  · intro h A B C hA hB hC e hnm hc
    rcases le_or_gt A B with hAB | hAB
    · exfalso
      rcases hc with ⟨k, hk, hk'⟩ | ⟨n, hn, hn'⟩
      · nlinarith
      · nlinarith [Nat.mul_le_mul_left n hAB]
    · have h1 : (1 : ℚ) < A / B := by
        rw [lt_div_iff₀ (by exact_mod_cast hB), one_mul]; exact_mod_cast hAB
      have := h (A / B) h1 (by rw [sqfrac hB hC e, mulQ_iff hC]; exact hnm)
        (by rw [mulQ_iff hB, spQ_iff hB]; exact hc)
      exact (spQ_iff hB).1 this

lemma frac_n (n m : ℕ) (hm : 2 ≤ m) :
    ((n : ℚ) + 1) / n = (((n + 1) * (m + 1) : ℕ) : ℚ) / ((n * (m + 1) : ℕ) : ℚ) := by
  push_cast
  rw [mul_div_mul_right _ _ (by positivity)]

lemma frac_m (n m : ℕ) (hn : 2 ≤ n) :
    ((m : ℚ) + 1) / m = ((n * (m + 1) : ℕ) : ℚ) / ((n * m : ℕ) : ℚ) := by
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast (show n ≠ 0 by omega))]

theorem c45_equiv : c45 ↔ Blind.c45 := by
  constructor
  · intro h o f t ho hf ht e
    obtain ⟨n, hn, rfl⟩ := hf
    obtain ⟨m, hm, rfl⟩ := ht
    have hY : 0 < n * (m + 1) := Nat.mul_pos (by omega) (by omega)
    have hZ : 0 < n * m := Nat.mul_pos (by omega) (by omega)
    rw [frac_n n m hm, frac_m n m hn, prod_eq hY] at e
    rw [e, mulQ_iff hZ] at ho
    have := h ((n + 1) * (m + 1)) (n * (m + 1)) (n * m) (by positivity) hY hZ ho ⟨n, hn, by ring⟩
      ⟨m, hm, by ring⟩
    rw [e, this, Nat.cast_mul, mul_div_assoc, div_self (by exact_mod_cast hZ.ne'), mul_one]
    norm_num
  · intro h X Y Z _ hY hZ hm hs1 hs2
    have := h (X / Z) (X / Y) (Y / Z) ((mulQ_iff hZ).2 hm) ((spQ_iff hY).2 hs1) ((spQ_iff hZ).2 hs2)
      (prod_eq hY).symm
    rw [div_eq_iff (by exact_mod_cast hZ.ne')] at this
    exact_mod_cast this

theorem c46_equiv : c46 ↔ Blind.c46 := by
  constructor
  · intro h o f t ho hf ht e hlt
    obtain ⟨n, hn, rfl⟩ := hf
    obtain ⟨m, hm, rfl⟩ := ht
    have hY : 0 < n * (m + 1) := Nat.mul_pos (by omega) (by omega)
    have hZ : 0 < n * m := Nat.mul_pos (by omega) (by omega)
    rw [frac_n n m hm, frac_m n m hn] at e hlt ⊢
    rw [prod_eq hY] at e
    rw [ltQ hY hZ] at hlt
    rw [eq32 hY, eq43 hZ]
    refine h ((n + 1) * (m + 1)) (n * (m + 1)) (n * m) (by positivity) hY hZ ?_ ⟨n, hn, by ring⟩
      ⟨m, hm, by ring⟩ hlt
    have h2 : (((n + 1) * (m + 1) : ℕ) : ℚ) / ((n * m : ℕ) : ℚ) = 2 := by rw [← e, ho]
    rw [div_eq_iff (by exact_mod_cast hZ.ne')] at h2
    exact_mod_cast h2
  · intro h X Y Z _ hY hZ hXZ hs1 hs2 hlt
    have := h (X / Z) (X / Y) (Y / Z)
      (by rw [div_eq_iff (by exact_mod_cast hZ.ne')]; exact_mod_cast hXZ)
      ((spQ_iff hY).2 hs1) ((spQ_iff hZ).2 hs2) (prod_eq hY).symm ((ltQ hY hZ).2 hlt)
    exact ⟨(eq32 hY).1 this.1, (eq43 hZ).1 this.2⟩

theorem c47_equiv : c47 ↔ Blind.c47 := by
  constructor
  · intro h o f ho hf
    subst ho hf
    have h6 := h 6 3 2 rfl rfl
    rw [show (2 : ℚ) * (3 / 2) = ((6 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) * (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) by norm_num,
      prod_eq (by norm_num), h6]
    norm_num
  · intro h X Y Z e1 e2
    rcases Nat.eq_zero_or_pos Z with rfl | hZ
    · omega
    have hY : 0 < Y := by omega
    have := h (X / Y) (Y / Z) (by rw [div_eq_iff (by exact_mod_cast hY.ne')]; exact_mod_cast e1)
      ((eq32 hZ).2 e2)
    rw [prod_eq hY, div_eq_iff (by exact_mod_cast hZ.ne')] at this
    exact_mod_cast this

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · intro h o ho
    subst ho
    have h4 := h 4 2 1 rfl rfl
    rw [show (2 : ℚ) * 2 = ((4 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) * (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) by norm_num,
      prod_eq (by norm_num), h4]
    norm_num
  · intro h X Y Z e1 e2
    rcases Nat.eq_zero_or_pos Z with rfl | hZ
    · omega
    have hY : 0 < Y := by omega
    have ho : (X : ℚ) / Y = 2 := by rw [div_eq_iff (by exact_mod_cast hY.ne')]; exact_mod_cast e1
    have ho' : (Y : ℚ) / Z = 2 := by rw [div_eq_iff (by exact_mod_cast hZ.ne')]; exact_mod_cast e2
    have := h _ ho
    rw [show (X : ℚ) / Y * (X / Y) = X / Y * (Y / Z) by rw [ho', ho], prod_eq hY,
      div_eq_iff (by exact_mod_cast hZ.ne')] at this
    exact_mod_cast this

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · intro h f t tone hf ht e
    have ht0 : t ≠ 0 := by rw [ht]; norm_num
    have h1 : tone = f / t := by rw [eq_div_iff ht0, e]
    have h2 : f / t = ((9 : ℕ) : ℚ) / ((8 : ℕ) : ℚ) := by
      rw [hf, ht]; norm_num
    rw [h1, h2]; norm_num
  · intro h A B C e1 e2
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · omega
    have hC : 0 < C := by omega
    have := h (A / B) (C / B) (A / C) ((eq32 hB).2 e1) ((eq43 hB).2 e2) (prod_eq hC)
    have := (eqc (a := 9) (b := 8) hC (by norm_num)).1 (by rw [this]; norm_num)
    omega

theorem c50_equiv : c50 ↔ Blind.c50 := by
  constructor
  · intro h o tone ho ht
    subst ho ht
    have := h 2 1 (fun i => 8 ^ (6 - i) * 9 ^ i) (by norm_num) (by norm_num) rfl
      (by intro i hi; interval_cases i <;> norm_num)
    have h' : (2 : ℚ) * 8 ^ 6 < 9 ^ 6 := by
      have : 2 * 8 ^ 6 < 9 ^ 6 := by norm_num
      exact_mod_cast this
    rw [div_pow, lt_div_iff₀ (by norm_num)]
    exact h'
  · intro h X Y a hY ha0 hX hc
    have hb := h 2 (9 / 8) rfl rfl
    have step : ∀ i, i < 6 → (a (i + 1) : ℚ) = 9 / 8 * a i := by
      intro i hi
      have h8 : ((8 * a (i + 1) : ℕ) : ℚ) = ((9 * a i : ℕ) : ℚ) := by rw [hc i hi]
      push_cast at h8
      linarith
    have s6 : (a 6 : ℚ) = 9 / 8 * a 5 := step 5 (by norm_num)
    have s5 : (a 5 : ℚ) = 9 / 8 * a 4 := step 4 (by norm_num)
    have s4 : (a 4 : ℚ) = 9 / 8 * a 3 := step 3 (by norm_num)
    have s3 : (a 3 : ℚ) = 9 / 8 * a 2 := step 2 (by norm_num)
    have s2 : (a 2 : ℚ) = 9 / 8 * a 1 := step 1 (by norm_num)
    have s1 : (a 1 : ℚ) = 9 / 8 * a 0 := step 0 (by norm_num)
    have hP : (0 : ℚ) < Y * a 0 := mul_pos (by exact_mod_cast hY) (by exact_mod_cast ha0)
    have hm := mul_lt_mul_of_pos_right hb hP
    have : ((X * a 0 : ℕ) : ℚ) < ((a 6 * Y : ℕ) : ℚ) := by
      push_cast
      rw [s6, s5, s4, s3, s2, s1, hX]
      push_cast
      nlinarith
    exact_mod_cast this

end OldestOpen.Listed.r3u45.Fidelity
