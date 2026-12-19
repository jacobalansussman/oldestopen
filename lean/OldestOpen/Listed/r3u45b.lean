import Mathlib
import OldestOpen.Euclid.BookI

/-!
Unit r3u45, half b.

Conventions:
* Euclid, Sectio canonis: an interval is a ratio `X : Y` of positive whole numbers, the greater term named
  first. `X` is *multiple* of `Y` when `X = k Y` with `k ≥ 2` (Elements V def. 2); `X : Y` is *superparticular*
  when `X` is `Y` and one part of it, `n X = (n+1) Y` with `n ≥ 2` (a part is less than the whole,
  Elements VII def. 3). Hemiolic `2X = 3Y`, epitritic `3X = 4Y`, epogdoic `8X = 9Y`, double `X = 2Y`.
  "The interval `B : C` compounded twice" is `D : C` with `C : B = B : D`, i.e. `C D = B B`.
  Numbers `a 0, …, a m` are in continued proportion (`Hb.ContProp`) when `m ≥ 2` (at least three terms), all
  are positive and `a i : a (i+1) = a (i+1) : a (i+2)`. A number "falls as a mean" between `C` and `B` when
  `C, …, B` is such a sequence. Comparison of intervals: `X : Y < U : V` iff `X V < U Y`.
  Musical premises of props. 10-12 (consonances are multiple or superparticular; the double fourth is
  dissonant; the fifth is greater than the fourth) are taken as hypotheses.
* Pañcasiddhāntikā 12 (Paitāmaha): the yuga constants are those of verse 1: 5 years = 60 solar months, an
  intercalary month every 30 months (62 lunar months = 1860 tithis), an omitted tithi in every 62 tithis
  (30), so 1830 civil days; the sun makes 5 sidereal revolutions and the moon 62 + 5 = 67 in the yuga,
  each of 27 nakṣatras. A rule "gives" a quantity when it equals the mean count after `d` days.
* Siculus Flaccus: unit of length 1 actus; 1 iugerum = 2 square actus (Roman definition, not in the text).
  A square `X X' Y' Y` is as in `BookI.Prop47to48Aux.area_square_on`; its region is the convex hull.
-/

namespace OldestOpen.Listed.r3u45

open EuclideanGeometry OldestOpen.Euclid
open scoped Real

namespace Hb

/-- `X` is multiple of `Y`. -/
def Multiple (X Y : ℕ) : Prop := ∃ k, 2 ≤ k ∧ X = k * Y

/-- `X : Y` is superparticular. -/
def Superpart (X Y : ℕ) : Prop := ∃ n, 2 ≤ n ∧ n * X = (n + 1) * Y

/-- `a 0, …, a m` are numbers in continued proportion. -/
def ContProp (a : ℕ → ℕ) (m : ℕ) : Prop :=
  2 ≤ m ∧ (∀ i, i ≤ m → 0 < a i) ∧ ∀ i, i + 2 ≤ m → a i * a (i + 2) = a (i + 1) * a (i + 1)

/-- The least numbers in their ratio. -/
def Least (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ a' b', 0 < a' → 0 < b' → a' * b = b' * a → a ≤ a'

lemma gp_id {a : ℕ → ℕ} {m : ℕ} (h : ContProp a m) :
    ∀ i, i ≤ m → a i * a 0 ^ i = a 0 * a 1 ^ i := by
  have h0 : 0 < a 0 := h.2.1 0 (by omega)
  have h1 : 0 < a 1 := h.2.1 1 (by have := h.1; omega)
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ => intro _; simp
    | 1, _ => intro _; ring
    | (j + 2), ih =>
      intro hj
      have e1 := ih j (by omega) (by omega)
      have e2 := ih (j + 1) (by omega) (by omega)
      have e3 := h.2.2 j (by omega)
      have hpos : 0 < a 0 * a 1 ^ j := Nat.mul_pos h0 (pow_pos h1 _)
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc a 0 * a 1 ^ j * (a (j + 2) * a 0 ^ (j + 2))
          = (a j * a 0 ^ j) * (a (j + 2) * a 0 ^ (j + 2)) := by rw [e1]
        _ = (a j * a (j + 2)) * a 0 ^ (2 * j + 2) := by ring
        _ = (a (j + 1) * a (j + 1)) * a 0 ^ (2 * j + 2) := by rw [e3]
        _ = (a (j + 1) * a 0 ^ (j + 1)) * (a (j + 1) * a 0 ^ (j + 1)) := by ring
        _ = (a 0 * a 1 ^ (j + 1)) * (a 0 * a 1 ^ (j + 1)) := by rw [e2]
        _ = a 0 * a 1 ^ j * (a 0 * a 1 ^ (j + 2)) := by ring

lemma three {C B D : ℕ} (hC : 0 < C) (hB : 0 < B) (hD : 0 < D) (h : C * D = B * B) :
    ContProp (fun i => if i = 0 then C else if i = 1 then B else D) 2 := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [hC, hB, hD]
  · intro i hi
    have : i = 0 := by omega
    subst this; simpa using h

lemma no_cons_pow {c y m : ℕ} (hm : 2 ≤ m) (hc : 2 ≤ c ^ m) (h : c ^ m + 1 = y ^ m) : False := by
  have hm0 : m ≠ 0 := by omega
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; rw [zero_pow hm0] at hc; omega
    · exact h0
  have hlt : c < y := (Nat.pow_lt_pow_iff_left hm0).1 (by omega)
  have key : ∀ k, 2 ≤ k → c ^ k + 2 ≤ (c + 1) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => nlinarith
    | succ k hk ih =>
      have := Nat.mul_le_mul_right (c + 1) ih
      have := Nat.one_le_pow k c hc1
      rw [pow_succ, pow_succ]; nlinarith
  have h1 := key m hm
  have h2 : (c + 1) ^ m ≤ y ^ m := Nat.pow_le_pow_left hlt m
  omega

lemma no_mean {n C x m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hC : 0 < C)
    (h : (n + 1) * C ^ m = n * x ^ m) : False := by
  obtain ⟨c, y, hcop, hCc, hxy⟩ := Nat.exists_coprime C x
  set g := Nat.gcd C x
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hC
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  rw [hCc, hxy, mul_pow, mul_pow] at h
  have h' : (n + 1) * c ^ m = n * y ^ m := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hg m)
    calc (n + 1) * c ^ m * g ^ m = (n + 1) * (c ^ m * g ^ m) := by ring
      _ = n * (y ^ m * g ^ m) := h
      _ = _ := by ring
  have hcp : Nat.Coprime (c ^ m) (y ^ m) := Nat.Coprime.pow m m hcop
  have hcm : 0 < c ^ m := pow_pos hc m
  have hy : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0; rw [zero_pow (by omega)] at h'; simp at h'; omega
    · exact h0
  have hym : 0 < y ^ m := pow_pos hy m
  have d1 : c ^ m ∣ n := hcp.dvd_of_dvd_mul_right ⟨n + 1, by rw [← h']; ring⟩
  have d2 : y ^ m ∣ n + 1 := hcp.symm.dvd_of_dvd_mul_right ⟨n, by rw [h']; ring⟩
  obtain ⟨s, hs⟩ := d1
  obtain ⟨u, hu⟩ := d2
  have hus : u = s := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hcm hym)
    calc c ^ m * y ^ m * u = c ^ m * (y ^ m * u) := by ring
      _ = (n + 1) * c ^ m := by rw [← hu]; ring
      _ = n * y ^ m := h'
      _ = (c ^ m * s) * y ^ m := by rw [← hs]
      _ = _ := by ring
  subst hus
  have a1 : u ∣ n := ⟨c ^ m, by rw [hs]; ring⟩
  have a2 : u ∣ n + 1 := ⟨y ^ m, by rw [hu]; ring⟩
  have hu1 : u = 1 := Nat.dvd_one.1 ((Nat.dvd_add_right a1).1 a2)
  subst hu1
  exact no_cons_pow (c := c) (y := y) hm (by rw [mul_one] at hs; omega) (by rw [mul_one] at hs hu; omega)

lemma sp_le {X Y : ℕ} (h : Superpart X Y) : 2 * X ≤ 3 * Y := by
  obtain ⟨n, hn, e⟩ := h
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  calc n * (2 * X) = (2 * n + 2) * Y := by rw [← mul_assoc, mul_comm n 2, mul_assoc, e]; ring
    _ ≤ (3 * n) * Y := Nat.mul_le_mul_right Y (by omega)
    _ = n * (3 * Y) := by ring

lemma sp_le2 {X Y : ℕ} (h : Superpart X Y) (hh : ¬ 2 * X = 3 * Y) : 3 * X ≤ 4 * Y := by
  obtain ⟨n, hn, e⟩ := h
  have hn3 : 3 ≤ n := by
    by_contra hc
    have : n = 2 := by omega
    subst this; omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  calc n * (3 * X) = (3 * n + 3) * Y := by rw [← mul_assoc, mul_comm n 3, mul_assoc, e]; ring
    _ ≤ (4 * n) * Y := Nat.mul_le_mul_right Y (by omega)
    _ = n * (4 * Y) := by ring

/-- One year-cycle (yuga) of the Paitāmaha: lunar months. -/
def yugaLunarMonths : ℚ := 60 + 60 / 30
/-- Tithis in the yuga. -/
def yugaTithis : ℚ := 30 * yugaLunarMonths
/-- Civil days in the yuga. -/
def yugaDays : ℚ := yugaTithis - yugaTithis / 62
/-- Nakṣatras traversed by the sun in the yuga. -/
def sunNak : ℚ := 5 * 27
/-- Nakṣatras traversed by the moon in the yuga. -/
def moonNak : ℚ := (yugaLunarMonths + 5) * 27

/-- The iugerum in square actus. -/
def iugerum : ℝ := 2

/-- A square `X X' Y' Y` (equilateral, four right angles), as in `BookI.Prop47to48Aux.area_square_on`. -/
def IsSquare (X X' Y' Y : Pt) : Prop :=
  dist X X' = dist X' Y' ∧ dist X' Y' = dist Y' Y ∧ dist Y' Y = dist Y X ∧
    ∠ Y X X' = π / 2 ∧ ∠ X X' Y' = π / 2 ∧ ∠ X' Y' Y = π / 2 ∧ ∠ Y' Y X = π / 2

end Hb

open Hb

/-- paitamaha-siddhanta-earliest-version-3a (PS 12.3): "When the ahargaṇa is increased by its sixty-first part,
[it gives] the tithi." -/
def c27 : Prop := ∀ d : ℕ, (d : ℚ) * yugaTithis / yugaDays = d + d / 61

theorem c27_true : c27 := by
  intro d; norm_num [yugaTithis, yugaDays, yugaLunarMonths]; ring

/-- paitamaha-siddhanta-earliest-version-3b (PS 12.3): "[The ahargaṇa] multiplied by nine and divided by
122 [gives] the sun's nakṣatra." -/
def c28 : Prop := ∀ d : ℕ, (d : ℚ) * 9 / 122 = d * sunNak / yugaDays

theorem c28_true : c28 := by
  intro d; norm_num [sunNak, yugaTithis, yugaDays, yugaLunarMonths]; ring

/-- paitamaha-siddhanta-earliest-version-3c (PS 12.3): "[The ahargaṇa] diminished by seven 610th parts [gives]
the moon's nakṣatra, beginning with Dhaniṣṭhā." -/
def c29 : Prop := ∀ d : ℕ, (d : ℚ) - d * 7 / 610 = d * moonNak / yugaDays

theorem c29_true : c29 := by
  intro d; norm_num [moonNak, yugaTithis, yugaDays, yugaLunarMonths]; ring

/-- `siculus-flaccus-de-condicionibus-agrorum-c1-7`: For every square in the plane (equilateral with four right angles) of side 10 (unit: 1 actus), the area of its region is 50 iugera, with 1 iugerum = 2 square actus. -/
def c30 : Prop :=
  ∀ X X' Y' Y : Pt, IsSquare X X' Y' Y → dist X Y = 10 →
    area (convexHull ℝ {X, X', Y', Y}) = 50 * iugerum

theorem c30_true : c30 := by
  intro X X' Y' Y h hd
  rw [BookI.Prop47to48Aux.area_square_on h, hd, iugerum]; norm_num

/-- `siculus-flaccus-de-condicionibus-agrorum-c3-1`: For every square in the plane (equilateral with four right angles) of side 10 (unit: 1 actus), the area of its region is 50 iugera, with 1 iugerum = 2 square actus. -/
def c31 : Prop :=
  ∀ X X' Y' Y : Pt, IsSquare X X' Y' Y → dist X Y = 10 →
    area (convexHull ℝ {X, X', Y', Y}) = 50 * iugerum

theorem c31_true : c31 := c30_true

/-- euclid-sectio-canonis-1: "If a multiple interval compounded twice makes some interval, that too will be
multiple." -/
def c32 : Prop :=
  ∀ B C D : ℕ, 0 < B → 0 < C → 0 < D → C * D = B * B → Multiple B C → Multiple D C

theorem c32_true : c32 := by
  rintro B C D - hC - h ⟨k, hk, rfl⟩
  refine ⟨k * k, by nlinarith, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hC
  rw [h]; ring

/-- euclid-sectio-canonis-2: "If an interval compounded twice makes the whole multiple, it itself will also be
multiple." -/
def c33 : Prop :=
  ∀ B C D : ℕ, 0 < B → 0 < C → 0 < D → C * D = B * B → Multiple D C → Multiple B C

theorem c33_true : c33 := by
  rintro B C D - hC - h ⟨k, hk, rfl⟩
  have hd : C ^ 2 ∣ B ^ 2 := ⟨k, by rw [sq, sq, ← h]; ring⟩
  obtain ⟨j, rfl⟩ := (Nat.pow_dvd_pow_iff (by norm_num)).1 hd
  have hjk : j * j = k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hC hC)
    calc C * C * (j * j) = C * j * (C * j) := by ring
      _ = C * (k * C) := h.symm
      _ = _ := by ring
  refine ⟨j, ?_, by ring⟩
  by_contra hj
  have : j ≤ 1 := by omega
  have : j * j ≤ 1 := by nlinarith
  omega

/-- euclid-sectio-canonis-2-lemma: "We have learned that, if any numbers whatever are in proportion and the first
measures the last, it will also measure those between." -/
def c34 : Prop :=
  ∀ (a : ℕ → ℕ) (m : ℕ), ContProp a m → a 0 ∣ a m → ∀ i, 0 < i → i < m → a 0 ∣ a i

theorem c34_true : c34 := by
  intro a m h hdv i _ him
  have h0 : 0 < a 0 := h.2.1 0 (by omega)
  have hm0 : m ≠ 0 := by have := h.1; omega
  obtain ⟨t, ht⟩ := hdv
  have em := gp_id h m le_rfl
  have e1 : t * a 0 ^ m = a 1 ^ m := by
    apply Nat.eq_of_mul_eq_mul_left h0
    rw [← em, ht]; ring
  obtain ⟨k, hk⟩ := (Nat.pow_dvd_pow_iff hm0).1 (Dvd.intro_left t e1)
  have ei := gp_id h i him.le
  refine ⟨k ^ i, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (pow_pos h0 i)
  rw [ei, hk]; ring

/-- euclid-sectio-canonis-3: "Of a superparticular interval no number, neither one nor more, will fall between as
a mean in proportion." -/
def c35 : Prop :=
  ∀ B C : ℕ, 0 < B → 0 < C → Superpart B C →
    ¬ ∃ (a : ℕ → ℕ) (m : ℕ), ContProp a m ∧ a 0 = C ∧ a m = B

theorem c35_true : c35 := by
  rintro B C - hC ⟨n, hn, hsp⟩ ⟨a, m, h, ha0, ham⟩
  have hid := gp_id h m le_rfl
  rw [ham, ha0] at hid
  apply no_mean h.1 hn hC (x := a 1)
  apply Nat.eq_of_mul_eq_mul_left hC
  calc C * ((n + 1) * C ^ m) = ((n + 1) * C) * C ^ m := by ring
    _ = (n * B) * C ^ m := by rw [hsp]
    _ = n * (B * C ^ m) := by ring
    _ = n * (C * a 1 ^ m) := by rw [hid]
    _ = _ := by ring

/-- euclid-sectio-canonis-3-lemma: "As many means in proportion as fall between the least [numbers], so many will
also fall between those having the same ratio." -/
def c36 : Prop :=
  ∀ (a b A B m : ℕ), Least a b → 0 < A → 0 < B → A * b = B * a →
    (∃ s : ℕ → ℕ, ContProp s m ∧ s 0 = a ∧ s m = b) →
    ∃ s : ℕ → ℕ, ContProp s m ∧ s 0 = A ∧ s m = B

theorem c36_true : c36 := by
  rintro a b A B m ⟨ha, hb, hl⟩ hA hB hAB ⟨s, hs, hs0, hsm⟩
  obtain ⟨a', b', -, ea, eb⟩ := Nat.exists_coprime a b
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  have ha' : 0 < a' := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hb' : 0 < b' := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hrat : a' * b = b' * a := by
    calc a' * b = a' * (b' * Nat.gcd a b) := by rw [← eb]
      _ = b' * (a' * Nat.gcd a b) := by ring
      _ = b' * a := by rw [← ea]
  have hle := hl a' b' ha' hb' hrat
  have hg1 : Nat.gcd a b = 1 := by
    rcases Nat.lt_or_ge 1 (Nat.gcd a b) with h | h
    · exfalso; have : a' * 1 < a' * Nat.gcd a b := Nat.mul_lt_mul_of_pos_left h ha'
      omega
    · omega
  have hcop : Nat.Coprime a b := hg1
  obtain ⟨t, rfl⟩ := hcop.dvd_of_dvd_mul_right ⟨B, by rw [hAB]; ring⟩
  have hBt : B = t * b := by
    apply Nat.eq_of_mul_eq_mul_left ha
    calc a * B = B * a := by ring
      _ = a * t * b := hAB.symm
      _ = _ := by ring
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  refine ⟨fun i => t * s i, ⟨hs.1, fun i hi => Nat.mul_pos ht (hs.2.1 i hi), fun i hi => ?_⟩, ?_, ?_⟩
  · calc t * s i * (t * s (i + 2)) = t * t * (s i * s (i + 2)) := by ring
      _ = t * t * (s (i + 1) * s (i + 1)) := by rw [hs.2.2 i hi]
      _ = _ := by ring
  · simp only [hs0]; ring
  · simp only [hsm, hBt]

/-- euclid-sectio-canonis-4: "If a non-multiple interval is compounded twice, the whole will be neither multiple
nor superparticular." -/
def c37 : Prop :=
  ∀ B C D : ℕ, 0 < B → 0 < C → 0 < D → C * D = B * B → ¬ Multiple B C →
    ¬ Multiple D C ∧ ¬ Superpart D C

theorem c37_true : c37 := by
  intro B C D hB hC hD h hnm
  refine ⟨fun hm => hnm (c33_true B C D hB hC hD h hm), fun hsp => ?_⟩
  exact c35_true D C hD hC hsp ⟨_, 2, three hC hB hD h, by simp, by simp⟩

/-- euclid-sectio-canonis-5: "If an interval compounded twice does not make the whole multiple, it itself will
not be multiple either." -/
def c38 : Prop :=
  ∀ B C D : ℕ, 0 < B → 0 < C → 0 < D → C * D = B * B → ¬ Multiple D C → ¬ Multiple B C

theorem c38_true : c38 := fun B C D hB hC hD h hn hm => hn (c32_true B C D hB hC hD h hm)

/-- euclid-sectio-canonis-6: "The double interval is composed of the two greatest superparticulars, the hemiolic
and the epitritic." -/
def c39 : Prop :=
  (∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → 2 * A = 3 * B → 3 * B = 4 * C → A = 2 * C) ∧
    Superpart 3 2 ∧ Superpart 4 3 ∧
    (∀ X Y : ℕ, 0 < X → 0 < Y → Superpart X Y → 2 * X ≤ 3 * Y) ∧
    (∀ X Y : ℕ, 0 < X → 0 < Y → Superpart X Y → ¬ 2 * X = 3 * Y → 3 * X ≤ 4 * Y)

theorem c39_true : c39 :=
  ⟨fun _ _ _ _ _ _ h1 h2 => by omega, ⟨2, le_rfl, rfl⟩, ⟨3, by norm_num, rfl⟩,
    fun _ _ _ _ h => sp_le h, fun _ _ _ _ h hh => sp_le2 h hh⟩

/-- euclid-sectio-canonis-7: "From the double interval and the hemiolic a triple interval arises." -/
def c40 : Prop := ∀ A B C : ℕ, A = 2 * B → 2 * B = 3 * C → A = 3 * C

theorem c40_true : c40 := fun _ _ _ h1 h2 => by omega

/-- euclid-sectio-canonis-8: "If an epitritic interval is taken away from a hemiolic interval, the remainder left
is epogdoic." -/
def c41 : Prop := ∀ A B C : ℕ, 2 * A = 3 * B → 3 * C = 4 * B → 8 * A = 9 * C

theorem c41_true : c41 := fun _ _ _ h1 h2 => by omega

/-- euclid-sectio-canonis-9: "Six epogdoic intervals are greater than one double interval." -/
def c42 : Prop := ∀ a : ℕ → ℕ, 0 < a 0 → (∀ i, i < 6 → 8 * a (i + 1) = 9 * a i) → 2 * a 0 < a 6

theorem c42_true : c42 := by
  intro a h0 h
  have e0 : 8 * a 1 = 9 * a 0 := h 0 (by norm_num)
  have e1 : 8 * a 2 = 9 * a 1 := h 1 (by norm_num)
  have e2 : 8 * a 3 = 9 * a 2 := h 2 (by norm_num)
  have e3 : 8 * a 4 = 9 * a 3 := h 3 (by norm_num)
  have e4 : 8 * a 5 = 9 * a 4 := h 4 (by norm_num)
  have e5 : 8 * a 6 = 9 * a 5 := h 5 (by norm_num)
  linarith

/-- euclid-sectio-canonis-10: "The octave interval is multiple." (A the highest, B the middle, C the lowest note;
the double octave `A : C` is consonant, hence multiple or superparticular.) -/
def c43 : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A * C = B * B → (Multiple A C ∨ Superpart A C) → Multiple A B

theorem c43_true : c43 := by
  rintro A B C hA hB hC h (hm | hs)
  · obtain ⟨j, hj, rfl⟩ := c33_true B C A hB hC hA (by rw [mul_comm, h]) hm
    refine ⟨j, hj, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hC
    rw [h]; ring
  · exact absurd ⟨_, 2, three hC hB hA (by rw [mul_comm, h]), by simp, by simp⟩ (c35_true A C hA hC hs)

/-- euclid-sectio-canonis-11: "The interval of the fourth and that of the fifth are each superparticular."
(A, B, C three notes a fourth apart; the double fourth `A : C` is dissonant, so not multiple; the fourth is
consonant, so multiple or superparticular. The same proof serves for the fifth.) -/
def c44 : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → A * C = B * B → ¬ Multiple A C →
    (Multiple A B ∨ Superpart A B) → Superpart A B

theorem c44_true : c44 := by
  rintro A B C hA hB hC h hn (⟨j, hj, rfl⟩ | hs)
  · exfalso; apply hn
    have hBj : B = j * C := by
      apply Nat.eq_of_mul_eq_mul_left hB
      calc B * B = j * B * C := h.symm
        _ = _ := by ring
    exact ⟨j * j, by nlinarith, by rw [hBj]; ring⟩
  · exact hs

/-- euclid-sectio-canonis-12: "The octave interval is double." (The octave `X : Z` is multiple and is composed of
the fifth `X : Y` and the fourth `Y : Z`, both superparticular.) -/
def c45 : Prop :=
  ∀ X Y Z : ℕ, 0 < X → 0 < Y → 0 < Z → Multiple X Z → Superpart X Y → Superpart Y Z → X = 2 * Z

theorem c45_true : c45 := by
  rintro X Y Z - - hZ ⟨k, hk, rfl⟩ h1 h2
  have a := sp_le h1
  have b := sp_le h2
  have : 4 * k * Z ≤ 9 * Z := by nlinarith
  have : 4 * k ≤ 9 := Nat.le_of_mul_le_mul_right this hZ
  have : k = 2 := by omega
  subst this; ring

/-- euclid-sectio-canonis-12b: "The fifth, since it is greater, would be hemiolic, and the fourth epitritic."
(The octave `X : Z` is double, composed of the fifth `X : Y` and the fourth `Y : Z`, both superparticular,
the fifth the greater.) -/
def c46 : Prop :=
  ∀ X Y Z : ℕ, 0 < X → 0 < Y → 0 < Z → X = 2 * Z → Superpart X Y → Superpart Y Z →
    Y * Y < X * Z → 2 * X = 3 * Y ∧ 3 * Y = 4 * Z

theorem c46_true : c46 := by
  rintro X Y Z - hY hZ rfl ⟨n, hn, e1⟩ ⟨p, hp, e2⟩ hlt
  have key : 2 * n * p = (n + 1) * (p + 1) := by
    apply Nat.eq_of_mul_eq_mul_right hZ
    calc 2 * n * p * Z = p * (n * (2 * Z)) := by ring
      _ = (n + 1) * (p * Y) := by rw [e1]; ring
      _ = _ := by rw [e2]; ring
  have hn3 : n ≤ 3 := by nlinarith
  have hp3 : p ≤ 3 := by nlinarith
  interval_cases n <;> interval_cases p <;> first | omega | (exfalso; nlinarith)

/-- euclid-sectio-canonis-12c: "It is clear that the fifth and octave is triple; for we showed that from a double
interval and a hemiolic a triple interval arises." -/
def c47 : Prop := ∀ X Y Z : ℕ, X = 2 * Y → 2 * Y = 3 * Z → X = 3 * Z

theorem c47_true : c47 := fun _ _ _ h1 h2 => by omega

/-- euclid-sectio-canonis-12d: "The double octave is quadruple." -/
def c48 : Prop := ∀ X Y Z : ℕ, X = 2 * Y → Y = 2 * Z → X = 4 * Z

theorem c48_true : c48 := fun _ _ _ h1 h2 => by omega

/-- euclid-sectio-canonis-13: "It remains to show of the tone interval that it is epogdoic: ... if the fourth is
taken away from the fifth, the remainder is the tone interval." (Fifth `A : B` hemiolic, fourth `C : B`
epitritic, tone `A : C`.) -/
def c49 : Prop := ∀ A B C : ℕ, 2 * A = 3 * B → 3 * C = 4 * B → 8 * A = 9 * C

theorem c49_true : c49 := fun _ _ _ h1 h2 => by omega

/-- euclid-sectio-canonis-14: "The octave is less than six tones." (Octave `X : Y` double; six tones the
interval `a 6 : a 0` of six successive epogdoic intervals.) -/
def c50 : Prop :=
  ∀ (X Y : ℕ) (a : ℕ → ℕ), 0 < Y → 0 < a 0 → X = 2 * Y →
    (∀ i, i < 6 → 8 * a (i + 1) = 9 * a i) → X * a 0 < a 6 * Y

theorem c50_true : c50 := by
  rintro X Y a hY h0 rfl h
  have := c42_true a h0 h
  nlinarith

end OldestOpen.Listed.r3u45
