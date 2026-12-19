import OldestOpen.Listed.r4u09a
import OldestOpen.Listed.r4u09b
import OldestOpen.Fidelity.r4u09Blind

/-!
# Unit r4u09: the main statements against the independent ones

Left out (the two sides differ in content): c04, c23, c29, c30.
-/

namespace OldestOpen.Fidelity.r4u09

open OldestOpen.Listed.r4u09

lemma ratio_nat (r : ℚ) (hr : 0 < r) : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ (p : ℚ) / q = r := by
  have hn := Rat.num_pos.mpr hr
  refine ⟨r.num.natAbs, r.den, by omega, r.den_pos, ?_⟩
  rw [show (r.num.natAbs : ℚ) = ((r.num.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm,
    Int.natAbs_of_nonneg hn.le]
  exact Rat.num_div_den r

lemma apSum_cast (d N : ℕ) :
    (Hb.apSum d N : ℤ) = ∑ i ∈ Finset.range N, (1 + (i : ℤ) * d) := by
  unfold Hb.apSum; push_cast
  exact Finset.sum_congr rfl fun i _ => by ring

lemma poly_cast (a N : ℕ) (ha : 2 ≤ a) :
    (Hb.polygonal a N : ℤ) = Blind.polygonal a N := by
  unfold Hb.polygonal Blind.polygonal
  have h1 : ((N * (N - 1) / 2 : ℕ) : ℤ) = (N : ℤ) * ((N : ℤ) - 1) / 2 := by
    rw [Int.natCast_div]
    congr 1
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · push_cast [Nat.cast_sub (by omega : 1 ≤ N)]; ring
  rw [Nat.cast_add, Nat.cast_mul, h1, Nat.cast_sub ha]
  push_cast
  ring

lemma sum_poly_iff (d N a : ℕ) (ha : a = d + 2) :
    Hb.apSum d N = Hb.polygonal a N ↔
      ∑ i ∈ Finset.range N, (1 + (i : ℤ) * d) = Blind.polygonal a N := by
  subst ha
  rw [← apSum_cast, ← poly_cast _ _ (by omega)]
  exact Nat.cast_inj.symm

lemma e1 (N : ℕ) : Hb.apSum 1 N = Hb.polygonal 3 N ↔
    ∑ i ∈ Finset.range N, (1 + (i : ℤ)) = Blind.polygonal 3 N := by
  have := sum_poly_iff 1 N 3 rfl
  simp only [Nat.cast_one, mul_one, Nat.cast_ofNat] at this
  exact this

lemma e2 (N : ℕ) : Hb.apSum 2 N = Hb.polygonal 4 N ↔
    ∑ i ∈ Finset.range N, (1 + (i : ℤ) * 2) = Blind.polygonal 4 N := by
  have := sum_poly_iff 2 N 4 rfl
  simp only [Nat.cast_ofNat] at this
  exact this

lemma e3 (N : ℕ) : Hb.apSum 3 N = Hb.polygonal 5 N ↔
    ∑ i ∈ Finset.range N, (1 + (i : ℤ) * 3) = Blind.polygonal 5 N := by
  have := sum_poly_iff 3 N 5 rfl
  simp only [Nat.cast_ofNat] at this
  exact this

theorem c01_equiv : c01 ↔ Blind.c01 := by
  constructor
  · intro h d e x y hd he hx hxy h1 h2; exact h x y d e hx (by linarith) hd he h1 h2
  · intro h a b d e ha hb hd he h1 h2; exact h d e a b hd he ha (by linarith) h1 h2

theorem c02_equiv : c02 ↔ Blind.c02 := by
  constructor
  · intro h x y hx hxy h2; exact h x y (y - x) hx (by linarith) (by linarith) rfl h2
  · intro h a b d ha hb hd h1 h2; subst h1; exact h a b ha (by linarith) h2

theorem c03_equiv : c03 ↔ Blind.c03 := Iff.rfl

theorem c05_equiv : c05 ↔ Blind.c05 := Iff.rfl

theorem c06_equiv : c06 ↔ Blind.c06 := by
  simp only [c06, Blind.c06, isSquare_iff_exists_sq]

theorem c07_equiv : c07 ↔ Blind.c07 := by
  constructor
  · intro h x y hx hy; rw [isSquare_iff_exists_sq]; exact h x y hx (by linarith) hy
  · intro h x y hx _ hy; exact (isSquare_iff_exists_sq _).mp (h x y hx hy)

theorem c08_equiv : c08 ↔ Blind.c08 := by
  simp only [c08, Blind.c08, isSquare_iff_exists_sq, mul_assoc]

theorem c09_equiv : c09 ↔ Blind.c09 := by
  constructor
  · intro h a b hb hab
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := h b a hb (by linarith) hab
    exact ⟨⟨r, by linear_combination hr⟩, ⟨s, by linear_combination hs⟩⟩
  · intro h a b ha hb hab
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := h b a ha hab
    exact ⟨⟨r, by linear_combination hr⟩, ⟨s, by linear_combination hs⟩⟩

theorem c10_equiv : c10 ↔ Blind.c10 := by
  simp only [c10, Blind.c10, isSquare_iff_exists_sq]

theorem c11_equiv : c11 ↔ Blind.c11 := by
  simp only [c11, Blind.c11, isSquare_iff_exists_sq]

theorem c12_equiv : c12 ↔ Blind.c12 := by
  simp only [c12, Blind.c12, isSquare_iff_exists_sq]

theorem c13_equiv : c13 ↔ Blind.c13 := by
  simp only [c13, Blind.c13, isSquare_iff_exists_sq]

theorem c14_equiv : c14 ↔ Blind.c14 := by
  simp only [c14, Blind.c14, isSquare_iff_exists_sq]

theorem c15_equiv : c15 ↔ Blind.c15 := by
  unfold c15 Blind.c15
  have e : {p : ℚ × ℚ | 0 < p.2 ∧ IsSquare p.1 ∧ IsSquare p.2 ∧ p.1 - p.2 = 48} =
      Prod.swap '' {p : ℚ × ℚ | 0 < p.1 ∧ (∃ r : ℚ, p.1 = r ^ 2) ∧ (∃ s : ℚ, p.2 = s ^ 2) ∧
        p.2 - p.1 = 48} := by
    rw [Set.image_swap_eq_preimage_swap]
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Prod.swap_prod_mk, isSquare_iff_exists_sq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h3, h2, h4⟩
  rw [e, Set.infinite_image_iff Prod.swap_injective.injOn]

theorem c17_equiv : c17 ↔ Blind.c17 := by
  constructor
  · intro h x y hx hy
    obtain ⟨p, q, hp, hq, e⟩ := h y x (by linarith) hx hy
    refine ⟨p, q, by exact_mod_cast hp, by exact_mod_cast hq, ?_⟩
    have hq' : (0 : ℚ) < q := by exact_mod_cast hq
    rw [div_eq_div_iff (by linarith) (by positivity)] at e
    linear_combination e
  · intro h a b ha hb hab
    obtain ⟨s, t, hs, ht, e⟩ := h b a hb hab
    obtain ⟨p, q, hp, hq, hpq⟩ := ratio_nat (s / t) (div_pos hs ht)
    refine ⟨p, q, hp, hq, ?_⟩
    rw [← div_pow, hpq, div_pow, div_eq_div_iff (by linarith) (by positivity)]
    linear_combination e

theorem c18_equiv : c18 ↔ Blind.c18 := by
  constructor
  · intro h x y hx hy
    obtain ⟨p, q, hp, hq, e⟩ := h y x (by linarith) hx hy
    refine ⟨p, q, by exact_mod_cast hp, by exact_mod_cast hq, ?_⟩
    have hq' : (0 : ℚ) < q := by exact_mod_cast hq
    rw [div_eq_div_iff (by linarith) (by positivity)] at e
    linear_combination e
  · intro h a b ha hb hab
    obtain ⟨s, t, hs, ht, e⟩ := h b a hb hab
    obtain ⟨p, q, hp, hq, hpq⟩ := ratio_nat (s / t) (div_pos hs ht)
    refine ⟨p, q, hp, hq, ?_⟩
    rw [← div_pow, hpq, div_pow, div_eq_div_iff (by linarith) (by positivity)]
    linear_combination e

theorem c19_equiv : c19 ↔ Blind.c19 := by
  simp only [c19, Blind.c19, isSquare_iff_exists_sq]

theorem c20_equiv : c20 ↔ Blind.c20 := by
  simp only [c20, Blind.c20, isSquare_iff_exists_sq]

theorem c21_equiv : c21 ↔ Blind.c21 := by
  simp only [c21, Blind.c21, isSquare_iff_exists_sq, mul_assoc]

theorem c22_equiv : c22 ↔ Blind.c22 := by
  constructor
  · rintro ⟨h1, h2, -, -⟩; exact ⟨h1, h2, by norm_num, by norm_num⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, ⟨2, 3, by norm_num, by norm_num, h3⟩, ⟨1, 2, by norm_num, by norm_num, h4⟩⟩

theorem c24_equiv : c24 ↔ Blind.c24 := by
  simp only [c24, Blind.c24, isSquare_iff_exists_sq]

theorem c25_equiv : c25 ↔ Blind.c25 := by
  simp only [c25, Blind.c25, isSquare_iff_exists_sq]

theorem c26_equiv : c26 ↔ Blind.c26 := Iff.rfl

theorem c27_equiv : c27 ↔ Blind.c27 := by
  constructor
  · intro h x hx; obtain ⟨c, -, hc⟩ := h x hx; exact ⟨c, hc⟩
  · intro h x hx
    obtain ⟨r, hr⟩ := h x hx
    refine ⟨r, ?_, hr⟩
    have e : x * (x ^ 2 - x) + (x + (x ^ 2 - x)) = x ^ 3 := by ring
    have h3 : 0 < x ^ 3 := pow_pos (by linarith) 3
    by_contra hn; push_neg at hn
    nlinarith [sq_nonneg r]

theorem c28_equiv : c28 ↔ Blind.c28 := Iff.rfl

theorem c32_equiv : c32 ↔ Blind.c32 := Iff.rfl

theorem c33_equiv : c33 ↔ Blind.c33 := Iff.rfl

theorem c34_equiv : c34 ↔ Blind.c34 := by
  constructor
  · rintro h a ha hex ⟨k, hk⟩
    exact h a (by exact_mod_cast ha) hex k (by rw [hk]; push_cast; ring)
  · intro h a ha hex k hk
    subst hk
    apply h (2 + 8 * k) (by omega) ?_ ⟨k, rfl⟩
    push_cast; exact hex

theorem c35_equiv : c35 ↔ Blind.c35 := Iff.rfl

theorem c36_equiv : c36 ↔ Blind.c36 := by
  constructor
  · intro h a b c ha hb hc habc; exact h b a c hb ha hc (by linarith)
  · intro h a b c ha hb hc habc; exact h b a c hb ha hc (by linarith)

theorem c37_equiv : c37 ↔ Blind.c37 := by
  constructor
  · intro h m n hn hm
    have := h m n (by linarith) hn hm
    simpa only [mul_assoc] using this
  · intro h m n _ hn hm
    have := h m n hn hm
    simpa only [mul_assoc] using this

theorem c38_equiv : c38 ↔ Blind.c38 := by
  have e : ∀ a b : ℚ, {s : ℚ | 0 < s ∧ IsSquare s ∧ IsSquare (s * a + b)} =
      {s : ℚ | 0 < s ∧ IsSquare s ∧ IsSquare (a * s + b)} := by
    intro a b; ext s; simp only [Set.mem_setOf_eq, mul_comm s a]
  unfold c38 Blind.c38
  simp only [e]

theorem c39_equiv : c39 ↔ Blind.c39 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun ⟨z, y, hz, hy⟩ => h2 ⟨z, hz, y, by rw [hy]; ring⟩,
      fun ⟨u, v, h⟩ => h1 ⟨u, v, h.symm⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun ⟨u, v, h⟩ => h2 ⟨u, v, h.symm⟩,
      fun ⟨z, hz, y, hy⟩ => h1 ⟨z, y, hz, by rw [hy]; ring⟩⟩

theorem c40_equiv : c40 ↔ Blind.c40 := Iff.rfl

theorem c41_equiv : c41 ↔ Blind.c41 := by
  simp only [c41, Blind.c41, mul_assoc]

theorem c43_equiv : c43 ↔ Blind.c43 := by
  constructor
  · intro h a b c hc hcb hba hab
    lift c to ℕ using (by omega)
    lift b to ℕ using (by omega)
    lift a to ℕ using (by omega)
    have := h a b c (by exact_mod_cast hc) (by exact_mod_cast hcb) (by exact_mod_cast hba)
      (by omega)
    have h' : ((8 * (a * b) + c ^ 2 : ℕ) : ℤ) = (((a + 2 * b) ^ 2 : ℕ) : ℤ) := by rw [this]
    push_cast at h'
    linear_combination h'
  · intro h a b c hc hcb hba hab
    have := h a b c (by exact_mod_cast hc) (by exact_mod_cast hcb) (by exact_mod_cast hba)
      (by omega)
    have h' : ((8 * (a * b) + c ^ 2 : ℕ) : ℤ) = (((a + 2 * b) ^ 2 : ℕ) : ℤ) := by
      push_cast; linear_combination this
    exact_mod_cast h'

lemma ap_pos (k : ℕ) (u : ℕ → ℤ) (d : ℤ) (hd : 0 < d) (hu0 : 0 < u 0)
    (hstep : ∀ i, i + 1 < k → u (i + 1) - u i = d) : ∀ i, i < k → 0 < u i := by
  intro i
  induction i with
  | zero => intro _; exact hu0
  | succ i ih =>
    intro hi
    have := hstep i hi
    have := ih (by omega)
    linarith

theorem c44_equiv : c44 ↔ Blind.c44 := by
  constructor
  · intro h k u d hk hd hu0 hstep
    have hpos := ap_pos k u d hd hu0 hstep
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ i, i < k → (x i : ℤ) = u i :=
      ⟨fun i => (u i).toNat, fun i hi => Int.toNat_of_nonneg (hpos i hi).le⟩
    lift d to ℕ using hd.le
    have h0 := hx 0 (by omega)
    have := h k d x hk (by omega) (by exact_mod_cast hd) (fun i hi => by
      have := hstep i hi; have e1 := hx (i + 1) hi; have e2 := hx i (by omega); omega)
    have hle : x 0 ≤ x (k - 1) := by
      have : 0 < d * (k - 1) := Nat.mul_pos (by exact_mod_cast hd) (by omega)
      omega
    have e : ((x (k - 1) - x 0 : ℕ) : ℤ) = ((d * (k - 1) : ℕ) : ℤ) := by rw [this]
    push_cast [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ k)] at e
    rw [← hx (k - 1) (by omega), ← h0]
    linear_combination e
  · intro h n d x hn hx0 hd hstep
    have e : (x (n - 1) : ℤ) - x 0 = ((n : ℤ) - 1) * d :=
      h n (fun i => (x i : ℤ)) d hn (by exact_mod_cast hd) (by exact_mod_cast hx0)
        (fun i hi => by show (x (i + 1) : ℤ) - x i = d; rw [hstep i hi]; push_cast; ring)
    have hle : x 0 ≤ x (n - 1) := by
      have : (0 : ℤ) ≤ ((n : ℤ) - 1) * d := by
        apply mul_nonneg
        · have : (3 : ℤ) ≤ n := by exact_mod_cast hn
          linarith
        · positivity
      have : (x 0 : ℤ) ≤ x (n - 1) := by linarith
      exact_mod_cast this
    zify [hle]
    rw [e]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    ring

theorem c45_equiv : c45 ↔ Blind.c45 := by
  constructor
  · intro h k u d hk hd hu0 hstep
    have hpos := ap_pos k u d hd hu0 hstep
    obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ i, i < k → (x i : ℤ) = u i :=
      ⟨fun i => (u i).toNat, fun i hi => Int.toNat_of_nonneg (hpos i hi).le⟩
    lift d to ℕ using hd.le
    have h0 := hx 0 (by omega)
    have := h k d x hk (by omega) (by exact_mod_cast hd) (fun i hi => by
      have := hstep i hi; have e1 := hx (i + 1) hi; have e2 := hx i (by omega); omega)
    have e : (((x 0 + x (k - 1)) * k : ℕ) : ℤ) = ((2 * ∑ i ∈ Finset.range k, x i : ℕ) : ℤ) := by
      rw [this]
    push_cast at e
    have hs : ∑ i ∈ Finset.range k, (x i : ℤ) = ∑ i ∈ Finset.range k, u i :=
      Finset.sum_congr rfl (fun i hi => hx i (Finset.mem_range.mp hi))
    rw [hs, h0, hx (k - 1) (by omega)] at e
    exact e
  · intro h n d x hn hx0 hd hstep
    have e : ((x 0 : ℤ) + x (n - 1)) * n = 2 * ∑ i ∈ Finset.range n, (x i : ℤ) :=
      h n (fun i => (x i : ℤ)) d hn (by exact_mod_cast hd) (by exact_mod_cast hx0)
        (fun i hi => by show (x (i + 1) : ℤ) - x i = d; rw [hstep i hi]; push_cast; ring)
    exact_mod_cast e

theorem c46_equiv : c46 ↔ Blind.c46 := by
  constructor
  · intro h d m hd hm
    lift d to ℕ using (by omega)
    obtain ⟨r, hr, e, k, hk1, hk2⟩ := h d m (by exact_mod_cast hd) hm
    refine ⟨r, hr, by rw [← apSum_cast]; exact e, ?_⟩
    rw [hk1]
    have : (k : ℤ) = 2 * m - 1 := by omega
    rw [this]
  · intro h d N hd hN
    obtain ⟨R, hR, e, e2⟩ := h d N (by exact_mod_cast hd) hN
    refine ⟨R, hR, by rw [apSum_cast]; exact e, 2 * N - 1, ?_, by omega⟩
    rw [e2]
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * N)]
    ring

theorem c47_equiv : c47 ↔ Blind.c47 := by
  constructor
  · intro h A B C hA hB hC
    lift A to ℕ using hA.le
    lift B to ℕ using hB.le
    subst hC
    have := h A B (A * B) (by exact_mod_cast hA) (by exact_mod_cast hB) rfl
    exact_mod_cast this
  · intro h A B C hA hB hC
    subst hC
    have := h A B ((A : ℤ) * B) (by exact_mod_cast hA) (by exact_mod_cast hB) rfl
    exact_mod_cast this

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · intro h d m hd hm
    lift d to ℕ using (by omega)
    have := (sum_poly_iff d m (d + 2) rfl).1 (h d m (by exact_mod_cast hd) hm)
    push_cast at this
    exact this
  · intro h d N hd hN
    apply (sum_poly_iff d N (d + 2) rfl).2
    have := h d N (by exact_mod_cast hd) hN
    push_cast
    exact this

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨c48_equiv.1 h4, fun m hm => ⟨(e1 m).1 (h1 m hm), (e2 m).1 (h2 m hm),
      (e3 m).1 (h3 m hm)⟩⟩
  · rintro ⟨h4, h⟩
    exact ⟨fun N hN => (e1 N).2 (h N hN).1, fun N hN => (e2 N).2 (h N hN).2.1,
      fun N hN => (e3 N).2 (h N hN).2.2, c48_equiv.2 h4⟩

lemma p3 (N : ℕ) : (Hb.polygonal 3 N : ℤ) = Blind.polygonal 3 N := by
  have := poly_cast 3 N (by norm_num)
  simp only [Nat.cast_ofNat] at this
  exact this

theorem c50_equiv : c50 ↔ Blind.c50 := by
  constructor
  · intro h m hm
    obtain ⟨h1, h2, h3⟩ := h m hm
    refine ⟨(e1 m).1 h1, by omega, ?_⟩
    rw [← p3]
    rw [h2] at h3
    exact_mod_cast h3
  · intro h N hN
    obtain ⟨h1, -, h3⟩ := h N hN
    have h2' : 1 + 1 * (N - 1) = N := by omega
    refine ⟨(e1 N).2 h1, h2', ?_⟩
    rw [h2']
    rw [← p3] at h3
    exact_mod_cast h3

theorem c16_equiv : c16 ↔ Blind.c16 := by
  refine forall_congr' fun m => imp_congr_right fun _ => ?_
  exact ⟨fun ⟨r, hr⟩ => ⟨r, by rw [hr]; ring⟩, fun ⟨r, hr⟩ => ⟨r, by rw [hr]; ring⟩⟩

theorem c31_equiv : c31 ↔ Blind.c31 := by
  constructor
  · intro h n a b h1 h2 h3 h4 h5 h6
    obtain ⟨x, hx, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h n a b h1 h2 h3 h4 h5 h6
    · exact ⟨x, hx, Or.inl ⟨by linarith, by linarith⟩⟩
    · exact ⟨x, hx, Or.inr ⟨by linarith, by linarith⟩⟩
  · intro h n a b h1 h2 h3 h4 h5 h6
    obtain ⟨x, hx, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h n a b h1 h2 h3 h4 h5 h6
    · exact ⟨x, hx, Or.inl ⟨by linarith, by linarith⟩⟩
    · exact ⟨x, hx, Or.inr ⟨by linarith, by linarith⟩⟩

theorem c42_equiv : c42 ↔ Blind.c42 := by
  constructor
  · intro h a n ha hn
    lift a to ℕ using (by omega)
    lift n to ℕ using (by omega)
    obtain ⟨r, hr⟩ := h a n (by omega) (by omega)
    rw [← poly_cast a n (by omega)]
    exact ⟨r, by rw [hr]; ring⟩
  · intro h a N ha hN
    obtain ⟨r, hr⟩ := h (a : ℤ) (N : ℤ) (by omega) (by omega)
    rw [poly_cast a N (by omega)]
    exact ⟨r, by rw [hr]; ring⟩

end OldestOpen.Fidelity.r4u09
