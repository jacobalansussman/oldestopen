import Mathlib

/-!
# Wave 5B: Indeterminate Linear Analysis, Compound Ratios, Practical Geometry, and Trigonometry (c. 880–1270 CE)

Formal statements and verified resolutions for Wave 5B sources in `survey-100-1277/problems/`:

1. **Abū Kāmil Shujāʿ ibn Aslam, *Kitāb al-ṭarāʾif fī al-ḥisāb* (c. 880–925 CE)**
   — All 6 bird problems ("Hundred Fowls" indeterminate linear Diophantine systems), with exact
   algebraic parameterizations and verified solution counts (`1`, `6`, `98`, `304`, `0` [impossible],
   and `2678` [correcting Abū Kāmil's famous count `2676`]).
2. **Jordanus Nemorarius & Campanus of Novara, *De proportione et proportionalitate* (c. 1255–1270 CE)**
   — Transitive compound-ratio laws, converse law, combinatorial accounting (`30 × 12 = 360` total,
   `18 + 18 = 36` valid modes), all 18 valid permutations of `a/b = (c/d)·(e/f)`, non-validity of the
   10 remaining modes for `a/b`, and Campanus's scaling proof that the 6 "useless" pairs
   (`a/d, a/f, b/c, b/e, c/e, d/f`) admit no universal compound-ratio representation.
3. **Fibonacci (Leonardo of Pisa), *Practica geometriae* (1220–1221 CE)**
   — 13–14–15 triangle altitude and area, Heron's formula (general + worked `20–13–11` and `13–14–15`),
   obtuse 13–4–15 triangle, square inscribed in a triangle (`s = bh/(b+h)` and equilateral side 10),
   decagon golden ratio, pentagon–hexagon–decagon Pythagorean & diagonal identities, regular hexagon
   and octagon areas, common-angle triangle ratio, dividing triangles by parallel lines, regular
   tetrahedron altitude and volume, pyramid frustum volume `V = (h/3)(A + B + √(AB))`, and cubic
   scaling of similar solids.
4. **Naṣīr al-Dīn al-Ṭūsī, *Kitāb shakl al-qiṭāʿ* (1260 CE)**
   — Compound-ratio chains, plane Menelaus transversal theorem, plane Law of Sines, altitude /
   Law of Cosines projection formula, sum/difference of arcs sine-ratio identity, spherical Menelaus
   theorem on `S²`, spherical Law of Sines (`sin a / sin A = sin b / sin B = sin c / sin C`),
   spherical Pythagorean theorem (`cos c = cos a · cos b`), and spherical Rule of Tangents (*figure
   ombrée*) with Corollaries 1–3.

Every resolution is proved without `sorry`, `native_decide`, `push_neg`, or custom axioms.
-/

namespace OldestOpen1277.Wave5GeometryAndAlgebra

/-! ==========================================================================
## Shared Helpers (Fast Kernel Summation & 3D Vector Geometry)
========================================================================== -/

private lemma Icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private def sumUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumUpTo f n + f (n + 1)

private lemma sum_Icc_one_eq_sumUpTo (f : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = sumUpTo f n := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih, sumUpTo, add_comm]

/-- 3D dot product on `ℝ × ℝ × ℝ`. -/
def dot3 (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- 3D cross product on `ℝ × ℝ × ℝ`. -/
def cross3 (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- 3D scalar triple product (determinant) `det(u, v, w) = u · (v × w)`. -/
def det3 (u v w : ℝ × ℝ × ℝ) : ℝ :=
  dot3 u (cross3 v w)

private lemma dot3_comm (u v : ℝ × ℝ × ℝ) : dot3 u v = dot3 v u := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  simp only [dot3]
  ring

private lemma binet_cauchy3 (u v w z : ℝ × ℝ × ℝ) :
    dot3 (cross3 u v) (cross3 w z) = dot3 u w * dot3 v z - dot3 u z * dot3 v w := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  rcases w with ⟨w1, w2, w3⟩
  rcases z with ⟨z1, z2, z3⟩
  simp only [dot3, cross3]
  ring

private lemma norm_cross3_sq (u v : ℝ × ℝ × ℝ) :
    dot3 (cross3 u v) (cross3 u v) = dot3 u u * dot3 v v - (dot3 u v) ^ 2 := by
  rw [binet_cauchy3, dot3_comm v u, sq]

private lemma cross_cross_det3 (u v w : ℝ × ℝ × ℝ) :
    dot3 (cross3 (cross3 u v) (cross3 u w)) (cross3 (cross3 u v) (cross3 u w)) =
      (det3 u v w) ^ 2 * dot3 u u := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  rcases w with ⟨w1, w2, w3⟩
  simp only [dot3, cross3, det3]
  ring

private lemma det3_cyclic (u v w : ℝ × ℝ × ℝ) :
    det3 u v w = det3 v w u ∧ det3 v w u = det3 w u v := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  rcases w with ⟨w1, w2, w3⟩
  simp only [det3, dot3, cross3]
  constructor <;> ring

private lemma det3_linear_comb (uA uB uC : ℝ × ℝ × ℝ)
    (α₁ β₁ α₂ β₂ α₃ β₃ : ℝ) :
    let uD : ℝ × ℝ × ℝ :=
      (α₁ * uB.1 + β₁ * uC.1, α₁ * uB.2.1 + β₁ * uC.2.1, α₁ * uB.2.2 + β₁ * uC.2.2)
    let uE : ℝ × ℝ × ℝ :=
      (α₂ * uC.1 + β₂ * uA.1, α₂ * uC.2.1 + β₂ * uA.2.1, α₂ * uC.2.2 + β₂ * uA.2.2)
    let uF : ℝ × ℝ × ℝ :=
      (α₃ * uA.1 + β₃ * uB.1, α₃ * uA.2.1 + β₃ * uB.2.1, α₃ * uA.2.2 + β₃ * uB.2.2)
    det3 uD uE uF = (α₁ * α₂ * α₃ + β₁ * β₂ * β₃) * det3 uA uB uC := by
  rcases uA with ⟨a1, a2, a3⟩
  rcases uB with ⟨b1, b2, b3⟩
  rcases uC with ⟨c1, c2, c3⟩
  dsimp only [det3, dot3, cross3]
  ring


/-! ==========================================================================
## 1. Abū Kāmil, *Kitāb al-ṭarāʾif fī al-ḥisāb* (6 Bird Problems, c. 880–925 CE)
========================================================================== -/

/-- **abu-kamil-taraif-bird-prob1** (Problem 1: 3 species — ducks at 5, hens at 1, sparrows at 1/20).
Buying 100 birds for 100 dirhams in positive integers has the unique solution `(19, 1, 80)`. -/
def AbuKamilBirdProb1 : Prop :=
  ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z →
    (x + y + z = 100 ∧ 100 * x + 20 * y + z = 2000 ↔ x = 19 ∧ y = 1 ∧ z = 80)

theorem AbuKamilBirdProb1_true : AbuKamilBirdProb1 := by
  intro x y z _ _ _
  constructor <;> intro h <;> omega

/-- **abu-kamil-taraif-bird-prob2** (Problem 2: 3 species — ducks at 2, doves at 1/2, ringdoves at 1/3).
Buying 100 birds for 100 dirhams in positive integers is parameterized bijectively by
`x ∈ Finset.Icc 34 39` (`y = 400 - 10x`, `z = 9x - 300`), yielding exactly `6` solutions. -/
def AbuKamilBirdProb2 : Prop :=
  (∀ x y z : ℕ,
    (1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ x + y + z = 100 ∧ 12 * x + 3 * y + 2 * z = 600) ↔
      (x ∈ Finset.Icc 34 39 ∧ y = 400 - 10 * x ∧ z = 9 * x - 300)) ∧
  (Finset.Icc 34 39).card = 6

theorem AbuKamilBirdProb2_true : AbuKamilBirdProb2 := by
  refine ⟨?_, by decide⟩
  intro x y z
  simp only [Finset.mem_Icc]
  constructor <;> intro h <;> omega

/-- **abu-kamil-taraif-bird-prob3** (Problem 3: 4 species — geese at 4, hens at 1, pigeons at 1/2,
starlings at 1/10). Buying 100 birds for 100 dirhams in positive integers (`a+b+c+d=100`,
`40a+10b+5c+d=1000`) is parameterized bijectively by `(k, a)` with `k ∈ [1, 19]` and
`a ∈ [(3k+2)/2, (99+4k)/7]` (`d = 5k`, `c = 6a - 9k`, `b = 100 + 4k - 7a`), giving exactly `98`
solutions (correcting Abū Kāmil's manuscript count of `96`). -/
def AbuKamilBirdProb3 : Prop :=
  (∀ a b c d : ℕ,
    (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ a + b + c + d = 100 ∧ 40 * a + 10 * b + 5 * c + d = 1000) ↔
      (∃ k : ℕ, k ∈ Finset.Icc 1 19 ∧
        a ∈ Finset.Icc ((3 * k + 2) / 2) ((99 + 4 * k) / 7) ∧
        d = 5 * k ∧ c = 6 * a - 9 * k ∧ b = 100 + 4 * k - 7 * a)) ∧
  ((Finset.Icc 1 19).sigma (fun k => Finset.Icc ((3 * k + 2) / 2) ((99 + 4 * k) / 7))).card = 98

theorem AbuKamilBirdProb3_true : AbuKamilBirdProb3 := by
  refine ⟨?_, ?_⟩
  · intro a b c d
    constructor
    · rintro ⟨ha, hb, hc, hd, hsum, hcost⟩
      refine ⟨d / 5, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc]; omega
      · omega
      · omega
      · omega
    · rintro ⟨k, hk, ha, rfl, rfl, rfl⟩
      simp only [Finset.mem_Icc] at hk ha
      omega
  · rw [Finset.card_sigma]
    have hcard : ∀ k : ℕ,
        (Finset.Icc ((3 * k + 2) / 2) ((99 + 4 * k) / 7)).card =
          (99 + 4 * k) / 7 + 1 - (3 * k + 2) / 2 := fun k => Nat.card_Icc _ _
    simp_rw [hcard]
    rw [sum_Icc_one_eq_sumUpTo]
    decide

/-- **abu-kamil-taraif-bird-prob4** (Problem 4: 4 species — ducks at 2, hens at 1, doves at 1/2,
ringdoves at 1/3). Buying 100 birds for 100 dirhams in positive integers (`a+b+c+d=100`,
`12a+6b+3c+2d=600`) is parameterized bijectively by `(k, a)` with `k ∈ [1, 19]` and
`a ∈ [2k+1, (99+k)/3]` (`d = 3k`, `c = 2a - 4k`, `b = 100 + k - 3a`), giving exactly `304`
solutions. -/
def AbuKamilBirdProb4 : Prop :=
  (∀ a b c d : ℕ,
    (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ a + b + c + d = 100 ∧ 12 * a + 6 * b + 3 * c + 2 * d = 600) ↔
      (∃ k : ℕ, k ∈ Finset.Icc 1 19 ∧
        a ∈ Finset.Icc (2 * k + 1) ((99 + k) / 3) ∧
        d = 3 * k ∧ c = 2 * a - 4 * k ∧ b = 100 + k - 3 * a)) ∧
  ((Finset.Icc 1 19).sigma (fun k => Finset.Icc (2 * k + 1) ((99 + k) / 3))).card = 304

theorem AbuKamilBirdProb4_true : AbuKamilBirdProb4 := by
  refine ⟨?_, ?_⟩
  · intro a b c d
    constructor
    · rintro ⟨ha, hb, hc, hd, hsum, hcost⟩
      refine ⟨d / 3, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc]; omega
      · omega
      · omega
      · omega
    · rintro ⟨k, hk, ha, rfl, rfl, rfl⟩
      simp only [Finset.mem_Icc] at hk ha
      omega
  · rw [Finset.card_sigma]
    have hcard : ∀ k : ℕ,
        (Finset.Icc (2 * k + 1) ((99 + k) / 3)).card =
          (99 + k) / 3 + 1 - (2 * k + 1) := fun k => Nat.card_Icc _ _
    simp_rw [hcard]
    rw [sum_Icc_one_eq_sumUpTo]
    decide

/-- **abu-kamil-taraif-bird-prob5** (Problem 5: impossible 3-species system — ducks at 5,
doves at 1/2, sparrows at 1/20). Buying 100 birds for 100 dirhams (`x+y+z=100`, `100x+10y+z=2000`)
has no integer solution (since `99x + 9y = 1900` is impossible modulo 9). -/
def AbuKamilBirdProb5 : Prop :=
  ¬ ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ x + y + z = 100 ∧ 100 * x + 10 * y + z = 2000

theorem AbuKamilBirdProb5_true : AbuKamilBirdProb5 := by
  rintro ⟨x, y, z, _, _, _, h1, h2⟩
  omega

/-- **abu-kamil-taraif-bird-prob6** (Problem 6: 5 species — ducks at 2, hens at 1, doves at 1/2,
ringdoves at 1/3, larks at 1/4). Buying 100 birds for 100 dirhams in positive integers
(`a+b+c+d+e=100`, `24a+12b+6c+4d+3e=1200`) is parameterized bijectively by `(u, v, a)` with
`u ∈ [1, 19]`, `v ∈ [1, 27]`, `a ∈ [2u + (3v+2)/2, (99+u+v)/3]` (`d = 3u`, `e = 2v`,
`c = 2a - 4u - 3v`, `b = 100 + u + v - 3a`), giving exactly `2678` solutions (correcting
Abū Kāmil's celebrated count `2676` by 2, as discovered by O'Beirne 1965 / Rashed 2012). -/
def AbuKamilBirdProb6 : Prop :=
  (∀ a b c d e : ℕ,
    (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ e ∧
      a + b + c + d + e = 100 ∧ 24 * a + 12 * b + 6 * c + 4 * d + 3 * e = 1200) ↔
      (∃ u v : ℕ, u ∈ Finset.Icc 1 19 ∧ v ∈ Finset.Icc 1 27 ∧
        a ∈ Finset.Icc (2 * u + (3 * v + 2) / 2) ((99 + u + v) / 3) ∧
        d = 3 * u ∧ e = 2 * v ∧ c = 2 * a - 4 * u - 3 * v ∧ b = 100 + u + v - 3 * a)) ∧
  (((Finset.Icc 1 19) ×ˢ (Finset.Icc 1 27)).sigma
    (fun uv => Finset.Icc (2 * uv.1 + (3 * uv.2 + 2) / 2) ((99 + uv.1 + uv.2) / 3))).card = 2678

theorem AbuKamilBirdProb6_true : AbuKamilBirdProb6 := by
  refine ⟨?_, ?_⟩
  · intro a b c d e
    constructor
    · rintro ⟨ha, hb, hc, hd, he, hsum, hcost⟩
      refine ⟨d / 3, e / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc]; omega
      · omega
      · omega
      · omega
      · omega
    · rintro ⟨u, v, hu, hv, ha, rfl, rfl, rfl, rfl⟩
      simp only [Finset.mem_Icc] at hu hv ha
      omega
  · rw [Finset.card_sigma]
    have hcard : ∀ uv : ℕ × ℕ,
        (Finset.Icc (2 * uv.1 + (3 * uv.2 + 2) / 2) ((99 + uv.1 + uv.2) / 3)).card =
          (99 + uv.1 + uv.2) / 3 + 1 - (2 * uv.1 + (3 * uv.2 + 2) / 2) := fun _ => Nat.card_Icc _ _
    simp_rw [hcard]
    rw [Finset.sum_product]
    simp_rw [sum_Icc_one_eq_sumUpTo]
    decide


/-! ==========================================================================
## 2. Jordanus & Campanus, *De proportione et proportionalitate* (Busard 1971)
========================================================================== -/

/-- **campanus-prop1-3-compound-transitivity** (Campanus Props. 1–3, Busard 1971 pp. 213–214).
Denomination product (`a / b = x → x * b = a`) and transitive composition of ratios across one
or two interposed means (`a/c = (a/b)·(b/c)`, `a/d = (a/b)·(b/c)·(c/d)`). -/
def CampanusProp1To3 : Prop :=
  (∀ a b x : ℝ, 0 < b → a / b = x → x * b = a) ∧
  (∀ a b c : ℝ, 0 < b → 0 < c → a / c = (a / b) * (b / c)) ∧
  (∀ a b c d : ℝ, 0 < b → 0 < c → 0 < d → a / d = (a / b) * (b / c) * (c / d))

theorem CampanusProp1To3_true : CampanusProp1To3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b x hb h; rw [← h]; exact div_mul_cancel₀ a hb.ne'
  · intro a b c hb hc; field_simp [hb.ne', hc.ne'] <;> ring
  · intro a b c d hb hc hd; field_simp [hb.ne', hc.ne', hd.ne'] <;> ring

/-- **campanus-prop4-converse-compound-ratio** (Campanus Prop. 1 of modes, Busard 1971 p. 214).
*Si qua proportio componitur ex duabus, eius conversa componitur ex conversis*:
`a/b = (c/d)·(e/f) ↔ b/a = (d/c)·(f/e)`. -/
def CampanusConverseCompound : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    (a / b = (c / d) * (e / f) ↔ b / a = (d / c) * (f / e))

theorem CampanusConverseCompound_true : CampanusConverseCompound := by
  intro a b c d e f ha hb hc hd he hf
  constructor <;> intro h
  · have h1 : a * d * f = b * c * e := by
      have hmul : (a / b) * (b * d * f) = ((c / d) * (e / f)) * (b * d * f) := by rw [h]
      have hl : (a / b) * (b * d * f) = a * d * f := by field_simp [hb.ne'] <;> ring
      have hr : ((c / d) * (e / f)) * (b * d * f) = b * c * e := by
        field_simp [hd.ne', hf.ne'] <;> ring
      linarith
    have hmul : (b / a) * (a * c * e) = ((d / c) * (f / e)) * (a * c * e) := by
      have hl : (b / a) * (a * c * e) = b * c * e := by field_simp [ha.ne'] <;> ring
      have hr : ((d / c) * (f / e)) * (a * c * e) = a * d * f := by
        field_simp [hc.ne', he.ne'] <;> ring
      linarith
    exact mul_right_cancel₀ (by positivity : a * c * e ≠ 0) hmul
  · have h1 : b * c * e = a * d * f := by
      have hmul : (b / a) * (a * c * e) = ((d / c) * (f / e)) * (a * c * e) := by rw [h]
      have hl : (b / a) * (a * c * e) = b * c * e := by field_simp [ha.ne'] <;> ring
      have hr : ((d / c) * (f / e)) * (a * c * e) = a * d * f := by
        field_simp [hc.ne', he.ne'] <;> ring
      linarith
    have hmul : (a / b) * (b * d * f) = ((c / d) * (e / f)) * (b * d * f) := by
      have hl : (a / b) * (b * d * f) = a * d * f := by field_simp [hb.ne'] <;> ring
      have hr : ((c / d) * (e / f)) * (b * d * f) = b * c * e := by
        field_simp [hd.ne', hf.ne'] <;> ring
      linarith
    exact mul_right_cancel₀ (by positivity : b * d * f ≠ 0) hmul

/-- **campanus-prop5-combinatorics-360-36** (Campanus Prop. 5, Busard 1971 pp. 214–217).
Exact combinatorial classification of compound ratios on 6 quantities:
`10 + 8 + 6 + 4 + 2 = 30` ordered pairs (`15` unordered pairs: `9` useful, `6` useless),
`24 / 2 = 12` distinct compound ratios on the remaining 4 quantities, `30 × 12 = 360` total formal
modes, of which `9 × 2 = 18` direct + `18` converses = `36` are valid (*utiles*) and `324` are
invalid (*inutiles*). -/
def CampanusCombinatorics360 : Prop :=
  (10 + 8 + 6 + 4 + 2 = 30) ∧
  (24 / 2 = 12) ∧
  (30 * 12 = 360) ∧
  (9 + 6 = 15 ∧ 9 * 2 = 18 ∧ 18 + 18 = 36 ∧ 360 - 36 = 324)

theorem CampanusCombinatorics360_true : CampanusCombinatorics360 := by
  unfold CampanusCombinatorics360
  norm_num

private lemma six_prod_of_ratio {a b c d e f : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : a / b = (c / d) * (e / f)) : a * d * f = b * c * e := by
  have hmul : (a / b) * (b * d * f) = ((c / d) * (e / f)) * (b * d * f) := by rw [h]
  have hl : (a / b) * (b * d * f) = a * d * f := by field_simp [hb.ne'] <;> ring
  have hr : ((c / d) * (e / f)) * (b * d * f) = b * c * e := by
    field_simp [hd.ne', hf.ne'] <;> ring
  linarith

private lemma ratio_of_six_prod {u v p q r s : ℝ}
    (hv : 0 < v) (hq : 0 < q) (hs : 0 < s)
    (h : u * q * s = v * p * r) : u / v = (p / q) * (r / s) := by
  have hmul : (u / v) * (v * q * s) = ((p / q) * (r / s)) * (v * q * s) := by
    have hl : (u / v) * (v * q * s) = u * q * s := by field_simp [hv.ne'] <;> ring
    have hr : ((p / q) * (r / s)) * (v * q * s) = v * p * r := by
      field_simp [hq.ne', hs.ne'] <;> ring
    linarith
  exact mul_right_cancel₀ (by positivity : v * q * s ≠ 0) hmul

/-- **campanus-modes-1-to-6-a-ratios** (Campanus Modes 1–6, Busard 1971 p. 217).
Given `a/b = (c/d)·(e/f)` for positive reals, the first 6 valid modes expressing `a/b`, `a/c`,
and `a/e` each in two ways. -/
def CampanusModes1To6 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = (c / d) * (e / f) →
      (a / b = (c / d) * (e / f) ∧ a / b = (c / f) * (e / d)) ∧
      (a / c = (b / d) * (e / f) ∧ a / c = (b / f) * (e / d)) ∧
      (a / e = (b / f) * (c / d) ∧ a / e = (b / d) * (c / f))

theorem CampanusModes1To6_true : CampanusModes1To6 := by
  intro a b c d e f ha hb hc hd he hf h
  have hp := six_prod_of_ratio hb hd hf h
  refine ⟨⟨h, ratio_of_six_prod hb hf hd (by linear_combination hp)⟩,
    ⟨ratio_of_six_prod hc hd hf (by linear_combination hp),
     ratio_of_six_prod hc hf hd (by linear_combination hp)⟩,
    ⟨ratio_of_six_prod he hf hd (by linear_combination hp),
     ratio_of_six_prod he hd hf (by linear_combination hp)⟩⟩

/-- **campanus-modes-7-to-18-remaining** (Campanus Modes 7–18, Busard 1971 pp. 217–218).
Given `a/b = (c/d)·(e/f)` for positive reals, all remaining 12 valid modes expressing `b/d`, `b/f`,
`c/d`, `c/f`, `d/e`, and `e/f` each in two ways (completing the 18 valid modes). -/
def CampanusModes7To18 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = (c / d) * (e / f) →
      (b / d = (a / c) * (f / e) ∧ b / d = (a / e) * (f / c)) ∧
      (b / f = (a / e) * (d / c) ∧ b / f = (a / c) * (d / e)) ∧
      (c / d = (a / b) * (f / e) ∧ c / d = (a / e) * (f / b)) ∧
      (c / f = (a / b) * (d / e) ∧ c / f = (a / e) * (d / b)) ∧
      (d / e = (b / a) * (c / f) ∧ d / e = (b / f) * (c / a)) ∧
      (e / f = (a / b) * (d / c) ∧ e / f = (a / c) * (d / b))

theorem CampanusModes7To18_true : CampanusModes7To18 := by
  intro a b c d e f ha hb hc hd he hf h
  have hp := six_prod_of_ratio hb hd hf h
  refine ⟨⟨ratio_of_six_prod hd hc he (by linear_combination -hp),
           ratio_of_six_prod hd he hc (by linear_combination -hp)⟩,
    ⟨ratio_of_six_prod hf he hc (by linear_combination -hp),
     ratio_of_six_prod hf hc he (by linear_combination -hp)⟩,
    ⟨ratio_of_six_prod hd hb he (by linear_combination -hp),
     ratio_of_six_prod hd he hb (by linear_combination -hp)⟩,
    ⟨ratio_of_six_prod hf hb he (by linear_combination -hp),
     ratio_of_six_prod hf he hb (by linear_combination -hp)⟩,
    ⟨ratio_of_six_prod he ha hf (by linear_combination hp),
     ratio_of_six_prod he hf ha (by linear_combination hp)⟩,
    ⟨ratio_of_six_prod hf hb hc (by linear_combination -hp),
     ratio_of_six_prod hf hc hb (by linear_combination -hp)⟩⟩

/-- **campanus-ten-invalid-modes-for-ab** (Campanus, Busard 1971 pp. 218–219).
Given `a/b = (c/d)·(e/f)` for generic positive quantities, none of the 10 remaining compound
ratios of `{c, d, e, f}` holds universally (witnessed on `a=10, b=21, c=2, d=3, e=5, f=7`). -/
def CampanusTenInvalidModesAB : Prop :=
  ∃ a b c d e f : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    a / b = (c / d) * (e / f) ∧
    a / b ≠ (c / d) * (f / e) ∧ a / b ≠ (c / f) * (d / e) ∧
    a / b ≠ (c / e) * (d / f) ∧ a / b ≠ (c / e) * (f / d) ∧
    a / b ≠ (d / c) * (e / f) ∧ a / b ≠ (d / c) * (f / e) ∧
    a / b ≠ (d / e) * (f / c) ∧ a / b ≠ (d / f) * (e / c) ∧
    a / b ≠ (e / c) * (f / d) ∧ a / b ≠ (e / d) * (f / c)

theorem CampanusTenInvalidModesAB_true : CampanusTenInvalidModesAB :=
  ⟨10, 21, 2, 3, 5, 7, by norm_num⟩

/-- Helper: all 12 compound ratios formed from 4 quantities `(p, q, r, s)`. -/
def twelveCompoundRatios (p q r s : ℚ) : Finset ℚ :=
  {(p / q) * (r / s), (p / q) * (s / r), (p / r) * (q / s), (p / r) * (s / q),
   (p / s) * (q / r), (p / s) * (r / q), (q / p) * (r / s), (q / p) * (s / r),
   (q / r) * (s / p), (q / s) * (r / p), (r / p) * (s / q), (r / q) * (s / p)}

/-- **campanus-six-useless-pairs-impossible** (Campanus, Busard 1971 pp. 219–220).
None of the 6 "useless" pairs (`a/d, a/f, b/c, b/e, c/e, d/f`) universally equals any of the 12
compound ratios of the remaining 4 quantities under `a/b = (c/d)·(e/f)` (each refuted by
Campanus's scaling invariance argument: scaling the pair by `(2, 1/2)` preserves `a·d·f = b·c·e`
while sending their ratio to `4 ≠ 1`). -/
def CampanusSixUselessPairs : Prop :=
  (∃ a b c d e f : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    a / b = (c / d) * (e / f) ∧ a / d ∉ twelveCompoundRatios b c e f) ∧
  (∃ a b c d e f : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    a / b = (c / d) * (e / f) ∧ a / f ∉ twelveCompoundRatios b c d e) ∧
  (∃ a b c d e f : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    a / b = (c / d) * (e / f) ∧ b / c ∉ twelveCompoundRatios a d e f) ∧
  (∃ a b c d e f : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    a / b = (c / d) * (e / f) ∧ b / e ∉ twelveCompoundRatios a c d f) ∧
  (∃ a b c d e f : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    a / b = (c / d) * (e / f) ∧ c / e ∉ twelveCompoundRatios a b d f) ∧
  (∃ a b c d e f : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    a / b = (c / d) * (e / f) ∧ d / f ∉ twelveCompoundRatios a b c e)

theorem CampanusSixUselessPairs_true : CampanusSixUselessPairs := by
  refine ⟨⟨2, 1, 1, 1 / 2, 1, 1, ?_⟩, ⟨2, 1, 1, 1, 1, 1 / 2, ?_⟩,
    ⟨1, 2, 1 / 2, 1, 1, 1, ?_⟩, ⟨1, 2, 1, 1, 1 / 2, 1, ?_⟩,
    ⟨1, 1, 2, 1, 1 / 2, 1, ?_⟩, ⟨1, 1, 1, 2, 1, 1 / 2, ?_⟩⟩ <;>
    (simp only [twelveCompoundRatios, Finset.mem_insert, Finset.mem_singleton]; norm_num)


/-! ==========================================================================
## 3. Fibonacci, *Practica geometriae* (Boncompagni 1862, Vol. II, 1220 CE)
========================================================================== -/

/-- **fibonacci-pg-13-14-15-altitude-area** (Dist. III, Boncompagni pp. 34–36).
Fibonacci's three projection methods for the foot of the altitude `bd` on base `c = 14` in the
`13–14–15` triangle give `bd = 5`, `dc = 9`, altitude `h = 12`, and area `84`; in general, for
`x + y = c` with `a² - x² = b² - y²`, `x = (a² + c² - b²)/(2c)` and `y = (b² + c² - a²)/(2c)`. -/
def FibonacciPG13_14_15 : Prop :=
  (∀ a b c x y : ℝ, c ≠ 0 → x + y = c → a ^ 2 - x ^ 2 = b ^ 2 - y ^ 2 →
    x = (a ^ 2 + c ^ 2 - b ^ 2) / (2 * c) ∧ y = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * c)) ∧
  (((13 : ℚ) ^ 2 + 14 ^ 2 - 15 ^ 2) / (2 * 14) = 5 ∧
   14 - 5 = (9 : ℚ) ∧
   (13 : ℚ) ^ 2 - 5 ^ 2 = 12 ^ 2 ∧
   (15 : ℚ) ^ 2 - 9 ^ 2 = 12 ^ 2 ∧
   12 * (14 / 2 : ℚ) = 84)

theorem FibonacciPG13_14_15_true : FibonacciPG13_14_15 := by
  refine ⟨?_, by norm_num⟩
  intro a b c x y hc hsum hsq
  have hx : 2 * c * x = a ^ 2 + c ^ 2 - b ^ 2 := by
    linear_combination (y - x + c) * hsum - hsq
  have hy : 2 * c * y = b ^ 2 + c ^ 2 - a ^ 2 := by
    linear_combination (x - y + c) * hsum + hsq
  constructor
  · rw [eq_div_iff (mul_ne_zero two_ne_zero hc)]; linear_combination hx
  · rw [eq_div_iff (mul_ne_zero two_ne_zero hc)]; linear_combination hy

/-- **fibonacci-pg-heron-area-formula** (Dist. III, Boncompagni p. 41).
General algebraic equivalence of Heron's formula with base–altitude area:
`(c·h/2)² = s(s - a)(s - b)(s - c)` where `s = (a+b+c)/2`, `x = (a²+c²-b²)/(2c)`, `h² = a² - x²`;
plus Fibonacci's worked examples `(20, 13, 11) ⇒ 22·2·9·11 = 4356 = 66²` and
`(13, 14, 15) ⇒ 21·8·7·6 = 7056 = 84²`. -/
def FibonacciPGHeronFormula : Prop :=
  (∀ a b c : ℝ, c ≠ 0 →
    let s := (a + b + c) / 2
    let x := (a ^ 2 + c ^ 2 - b ^ 2) / (2 * c)
    (c / 2) ^ 2 * (a ^ 2 - x ^ 2) = s * (s - a) * (s - b) * (s - c)) ∧
  (let s₁ : ℚ := (20 + 13 + 11) / 2
   s₁ * (s₁ - 20) * (s₁ - 13) * (s₁ - 11) = 4356 ∧ (66 : ℚ) ^ 2 = 4356) ∧
  (let s₂ : ℚ := (13 + 14 + 15) / 2
   s₂ * (s₂ - 13) * (s₂ - 14) * (s₂ - 15) = 7056 ∧ (84 : ℚ) ^ 2 = 7056)

theorem FibonacciPGHeronFormula_true : FibonacciPGHeronFormula := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro a b c hc
  dsimp only
  field_simp [hc] <;> ring

/-- **fibonacci-pg-obtuse-triangle-13-4-15** (Dist. III, Boncompagni pp. 38–39).
Obtuse triangle with sides `13, 4, 15`: external projection `bd = 5`, altitude `ad = 12`,
and area `A = 54 - 30 = 24`. -/
def FibonacciPGObtuse13_4_15 : Prop :=
  ((15 : ℚ) ^ 2 - 13 ^ 2 - 4 ^ 2) / (2 * 4) = 5 ∧
  (13 : ℚ) ^ 2 - 5 ^ 2 = 12 ^ 2 ∧
  (15 : ℚ) ^ 2 - (5 + 4) ^ 2 = 12 ^ 2 ∧
  (12 * (5 + 4) / 2 - 12 * 5 / 2 : ℚ) = 24 ∧
  (12 * 4 / 2 : ℚ) = 24

theorem FibonacciPGObtuse13_4_15_true : FibonacciPGObtuse13_4_15 := by
  unfold FibonacciPGObtuse13_4_15
  norm_num

/-- **fibonacci-pg-inscribed-square-triangle** (Dist. VIII, Boncompagni p. 221).
A square of side `s > 0` inscribed on base `b > 0` of a triangle of altitude `h > 0` satisfies
`(h - s)/h = s/b ↔ s = b·h / (b + h)`. In Fibonacci's worked equilateral triangle of side `10`
(`b = 10, h = 5√3`), `s = 20√3 - 30` and `x = s² = 2100 - 1200√3` solves Fibonacci's quadratic
`x² + 90000 = 4200x`. -/
def FibonacciPGInscribedSquare : Prop :=
  (∀ b h s : ℝ, 0 < b → 0 < h → ((h - s) / h = s / b ↔ s = b * h / (b + h))) ∧
  (let b : ℝ := 10
   let h : ℝ := 5 * Real.sqrt 3
   let s : ℝ := 20 * Real.sqrt 3 - 30
   0 < s ∧ s = b * h / (b + h) ∧
   s ^ 2 = 2100 - 1200 * Real.sqrt 3 ∧
   (s ^ 2) ^ 2 + 90000 = 4200 * (s ^ 2))

theorem FibonacciPGInscribedSquare_true : FibonacciPGInscribedSquare := by
  refine ⟨?_, ?_⟩
  · intro b h s hb hh
    have hbh : b + h ≠ 0 := by positivity
    constructor
    · intro heq
      have hclear : (h - s) * b = s * h := by
        have hmul : ((h - s) / h) * (h * b) = (s / b) * (h * b) := by rw [heq]
        have hl : ((h - s) / h) * (h * b) = (h - s) * b := by field_simp [hh.ne'] <;> ring
        have hr : (s / b) * (h * b) = s * h := by field_simp [hb.ne'] <;> ring
        linarith
      have hmul : s * (b + h) = (b * h / (b + h)) * (b + h) := by
        rw [div_mul_cancel₀ _ hbh]; linear_combination -hclear
      exact mul_right_cancel₀ hbh hmul
    · intro heq
      rw [heq]
      field_simp [hb.ne', hh.ne', hbh] <;> ring
  · dsimp only
    have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hden : (10 : ℝ) + 5 * Real.sqrt 3 ≠ 0 := by positivity
    refine ⟨by nlinarith, ?_, ?_, ?_⟩
    · have hmul : (20 * Real.sqrt 3 - 30) * (10 + 5 * Real.sqrt 3) = 10 * (5 * Real.sqrt 3) := by
        linear_combination 100 * hs3
      exact (eq_div_iff hden).mpr hmul
    · linear_combination 400 * hs3
    · have hx : (20 * Real.sqrt 3 - 30) ^ 2 = 2100 - 1200 * Real.sqrt 3 := by
        linear_combination 400 * hs3
      rw [hx]
      linear_combination 1440000 * hs3

/-- **fibonacci-pg-decagon-golden-ratio** (Dist. III p. 109 & Dist. VIII pp. 207–208).
The side `s₁₀ = r·(√5 - 1)/2` of a regular decagon inscribed in a circle of radius `r > 0`
satisfies extreme and mean ratio `(r + s₁₀)/r = r/s₁₀` (`s₁₀² + r·s₁₀ = r²`); for Fibonacci's
worked circle of diameter `8` (`r = 4`), `s₁₀ = √20 - 2` and `s₁₀² = 24 - √320`. -/
def FibonacciPGDecagonGoldenRatio : Prop :=
  (∀ r : ℝ, 0 < r →
    let s10 := r * (Real.sqrt 5 - 1) / 2
    0 < s10 ∧ s10 ^ 2 + r * s10 = r ^ 2 ∧ (r + s10) / r = r / s10) ∧
  (4 * (Real.sqrt 5 - 1) / 2 = Real.sqrt 20 - 2 ∧
   (Real.sqrt 20 - 2) ^ 2 = 24 - Real.sqrt 320)

theorem FibonacciPGDecagonGoldenRatio_true : FibonacciPGDecagonGoldenRatio := by
  have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_gt1 : 1 < Real.sqrt 5 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    dsimp only
    have hs10_pos : 0 < r * (Real.sqrt 5 - 1) / 2 := by
      have : 0 < Real.sqrt 5 - 1 := by linarith
      positivity
    have hquad : (r * (Real.sqrt 5 - 1) / 2) ^ 2 + r * (r * (Real.sqrt 5 - 1) / 2) = r ^ 2 := by
      linear_combination (r ^ 2 / 4) * hs5
    refine ⟨hs10_pos, hquad, ?_⟩
    have hmul : ((r + r * (Real.sqrt 5 - 1) / 2) / r) * (r * (r * (Real.sqrt 5 - 1) / 2)) =
        (r / (r * (Real.sqrt 5 - 1) / 2)) * (r * (r * (Real.sqrt 5 - 1) / 2)) := by
      have hl : ((r + r * (Real.sqrt 5 - 1) / 2) / r) * (r * (r * (Real.sqrt 5 - 1) / 2)) =
          (r * (Real.sqrt 5 - 1) / 2) ^ 2 + r * (r * (Real.sqrt 5 - 1) / 2) := by
        field_simp [hr.ne'] <;> ring
      have hrr : (r / (r * (Real.sqrt 5 - 1) / 2)) * (r * (r * (Real.sqrt 5 - 1) / 2)) = r ^ 2 := by
        field_simp [hs10_pos.ne'] <;> ring
      linarith
    exact mul_right_cancel₀ (by positivity : r * (r * (Real.sqrt 5 - 1) / 2) ≠ 0) hmul
  · have h20 : Real.sqrt 20 = 2 * Real.sqrt 5 := by
      rw [show (20 : ℝ) = (2 * Real.sqrt 5) ^ 2 by linear_combination -4 * hs5,
        Real.sqrt_sq (by positivity)]
    rw [h20]; ring
  · have h20 : Real.sqrt 20 = 2 * Real.sqrt 5 := by
      rw [show (20 : ℝ) = (2 * Real.sqrt 5) ^ 2 by linear_combination -4 * hs5,
        Real.sqrt_sq (by positivity)]
    have h320 : Real.sqrt 320 = 8 * Real.sqrt 5 := by
      rw [show (320 : ℝ) = (8 * Real.sqrt 5) ^ 2 by linear_combination -64 * hs5,
        Real.sqrt_sq (by positivity)]
    rw [h20, h320]
    linear_combination 4 * hs5

/-- **fibonacci-pg-pentagon-hexagon-decagon** (Dist. III p. 109, Dist. VI p. 197, Dist. VIII p. 210).
For a circle of radius `r > 0`:
- Euclid XIII.10 / Fibonacci: `s₅² = r² + s₁₀² = r²·(5 - √5)/2` (`= 40 - √320` for `r = 4`);
- Pentagon diagonal `d₅ = s₅·(1 + √5)/2` satisfies `d₅² = r²·(5 + √5)/2`;
- Sum of squares identity (Boncompagni p. 197): `s₅² + d₅² = 5·r²`. -/
def FibonacciPGPentagonHexDec : Prop :=
  ∀ r : ℝ, 0 < r →
    let s10 := r * (Real.sqrt 5 - 1) / 2
    let s5_sq := r ^ 2 + s10 ^ 2
    let d5_sq := s5_sq * ((1 + Real.sqrt 5) / 2) ^ 2
    s5_sq = r ^ 2 * (5 - Real.sqrt 5) / 2 ∧
    d5_sq = r ^ 2 * (5 + Real.sqrt 5) / 2 ∧
    s5_sq + d5_sq = 5 * r ^ 2

theorem FibonacciPGPentagonHexDec_true : FibonacciPGPentagonHexDec := by
  intro r _
  dsimp only
  have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_eq : r ^ 2 + (r * (Real.sqrt 5 - 1) / 2) ^ 2 = r ^ 2 * (5 - Real.sqrt 5) / 2 := by
    linear_combination (r ^ 2 / 4) * hs5
  have hd5_eq :
      (r ^ 2 + (r * (Real.sqrt 5 - 1) / 2) ^ 2) * ((1 + Real.sqrt 5) / 2) ^ 2 =
        r ^ 2 * (5 + Real.sqrt 5) / 2 := by
    rw [hs5_eq]
    have hphi : ((1 + Real.sqrt 5) / 2) ^ 2 = (3 + Real.sqrt 5) / 2 := by
      linear_combination hs5 / 4
    rw [hphi]
    linear_combination -(r ^ 2 / 4) * hs5
  refine ⟨hs5_eq, hd5_eq, by linarith⟩

/-- **fibonacci-pg-regular-hexagon-area** (Dist. VI, Boncompagni p. 168).
A regular hexagon of side `r > 0` inscribed in a circle of diameter `d = 2r` has chord `c₆ = r√3`
and area `d · (3/4) · c₆ = (3/4) · d · c₆ = (3√3/2)·r² = 6 · ((√3/4)·r²)`. -/
def FibonacciPGRegularHexagonArea : Prop :=
  ∀ r : ℝ, 0 < r →
    let d := 2 * r
    let c6 := r * Real.sqrt 3
    d * ((3 / 4 : ℝ) * c6) = 6 * (Real.sqrt 3 / 4 * r ^ 2) ∧
    (3 / 4 : ℝ) * d * c6 = (3 * Real.sqrt 3 / 2) * r ^ 2

theorem FibonacciPGRegularHexagonArea_true : FibonacciPGRegularHexagonArea := by
  intro r _
  dsimp only
  constructor <;> ring

/-- **fibonacci-pg-regular-octagon-area** (Dist. III p. 111 & Dist. VI p. 168).
A regular octagon inscribed in a circle of diameter `d = 2r` has inscribed-square chord `s₄ = r√2`
and area `d · s₄ = 2√2·r² = 8 · (1/2) · r² · sin(π/4)`; for Fibonacci's worked circle `d = 8`
(`r = 4`), `16 · √8 = 32√2`. -/
def FibonacciPGRegularOctagonArea : Prop :=
  (∀ r : ℝ, 0 < r →
    let d := 2 * r
    let s4 := r * Real.sqrt 2
    d * s4 = 2 * Real.sqrt 2 * r ^ 2 ∧
    8 * ((1 / 2 : ℝ) * r ^ 2 * Real.sin (Real.pi / 4)) = d * s4) ∧
  ((16 : ℝ) * Real.sqrt 8 = 32 * Real.sqrt 2)

theorem FibonacciPGRegularOctagonArea_true : FibonacciPGRegularOctagonArea := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · intro r _
    dsimp only
    rw [Real.sin_pi_div_four]
    constructor <;> ring
  · have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = (2 * Real.sqrt 2) ^ 2 by linear_combination -4 * hs2,
        Real.sqrt_sq (by positivity)]
    rw [h8]; ring

/-- **fibonacci-pg-common-angle-triangle-ratio** (Dist. IV, Boncompagni pp. 110–111).
Two triangles sharing an angle `θ` (`sin θ > 0`) have areas in the compound ratio of the enclosing
sides `(a·b)/(a'·b')`, and have equal areas iff `a·b = a'·b'`. -/
def FibonacciPGCommonAngleRatio : Prop :=
  ∀ a b a' b' θ : ℝ, 0 < a → 0 < b → 0 < a' → 0 < b' → 0 < Real.sin θ →
    ((1 / 2 : ℝ) * a * b * Real.sin θ) / ((1 / 2 : ℝ) * a' * b' * Real.sin θ) =
      (a * b) / (a' * b') ∧
    ((1 / 2 : ℝ) * a * b * Real.sin θ = (1 / 2 : ℝ) * a' * b' * Real.sin θ ↔ a * b = a' * b')

theorem FibonacciPGCommonAngleRatio_true : FibonacciPGCommonAngleRatio := by
  intro a b a' b' θ ha hb ha' hb' hsin
  constructor
  · field_simp [ha'.ne', hb'.ne', hsin.ne'] <;> ring
  · constructor
    · intro h
      have h1 : (a * b - a' * b') * Real.sin θ = 0 := by linear_combination 2 * h
      rcases mul_eq_zero.mp h1 with h2 | h3 <;> linarith
    · intro h; linear_combination (Real.sin θ / 2) * h

/-- **fibonacci-pg-divide-triangle-parallel** (Dist. IV pp. 111–113 & Dist. VIII pp. 218–219).
Cutting a triangle by a parallel line at scale `t ∈ (0, 1)` gives top-area ratio `t²` (so
bisection requires `t = 1/√2`); in Fibonacci's equilateral triangle of side `10` (area `25√3`),
removing a bottom trapezoid of area `10` leaves top side `x > 0` satisfying `x² = 100 - 40/√3`. -/
def FibonacciPGDivideTriangleParallel : Prop :=
  (∀ b h t : ℝ, 0 < b → 0 < h → 0 < t →
    ((1 / 2 : ℝ) * (t * b) * (t * h)) / ((1 / 2 : ℝ) * b * h) = t ^ 2) ∧
  (∀ x : ℝ, 0 < x →
    (Real.sqrt 3 / 4 * x ^ 2 + 10 = Real.sqrt 3 / 4 * 10 ^ 2 ↔
      x ^ 2 = 100 - 40 / Real.sqrt 3))

theorem FibonacciPGDivideTriangleParallel_true : FibonacciPGDivideTriangleParallel := by
  refine ⟨?_, ?_⟩
  · intro b h t hb hh _
    field_simp [hb.ne', hh.ne'] <;> ring
  · intro x _
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    constructor
    · intro h
      have hmul : x ^ 2 * Real.sqrt 3 = (100 - 40 / Real.sqrt 3) * Real.sqrt 3 := by
        have hr : (100 - 40 / Real.sqrt 3) * Real.sqrt 3 = 100 * Real.sqrt 3 - 40 := by
          field_simp [hs3_pos.ne'] <;> ring
        rw [hr]; linear_combination 4 * h
      exact mul_right_cancel₀ hs3_pos.ne' hmul
    · intro h
      have hmul : x ^ 2 * Real.sqrt 3 = 100 * Real.sqrt 3 - 40 := by
        rw [h]; field_simp [hs3_pos.ne'] <;> ring
      linear_combination hmul / 4

/-- **fibonacci-pg-regular-tetrahedron** (Dist. VI, Boncompagni pp. 169–170).
For a regular tetrahedron of edge `a > 0`: base circumradius squared `R² = a²/3`, altitude
squared `h² = (2/3)a²`, base area `B = (√3/4)a²`, and volume `V = (1/3)Bh` satisfies `V² = a⁶/72`;
at Fibonacci's worked example `a = 12`: `R² = 48`, `h² = 96`, `B² = 3888`, `V² = 41472`. -/
def FibonacciPGRegularTetrahedron : Prop :=
  (∀ a : ℝ, 0 < a →
    let R_sq := a ^ 2 / 3
    let h_sq := a ^ 2 - R_sq
    let B_sq := 3 / 16 * a ^ 4
    h_sq = 2 / 3 * a ^ 2 ∧ (1 / 9 : ℝ) * B_sq * h_sq = a ^ 6 / 72) ∧
  ((12 : ℚ) ^ 2 / 3 = 48 ∧ 2 / 3 * (12 : ℚ) ^ 2 = 96 ∧
   3 / 16 * (12 : ℚ) ^ 4 = 3888 ∧ (12 : ℚ) ^ 6 / 72 = 41472)

theorem FibonacciPGRegularTetrahedron_true : FibonacciPGRegularTetrahedron := by
  refine ⟨?_, by norm_num⟩
  intro a _
  dsimp only
  constructor <;> ring

/-- **fibonacci-pg-pyramid-frustum-volume** (Dist. VI, Boncompagni pp. 174–175).
General frustum volume formula: cutting a pyramid of height `H = h + h_top` and base area `A > B > 0`
at height `h` leaves top area `B` with `h_top / H = √B / √A` and frustum volume
`V = (1/3)(A·H - B·h_top) = (h/3)·(A + B + √(A·B))`; at Fibonacci's 13–14–15 worked example
(`A = 84, B = 21, H = 24, h = 12`), `V = 588`. -/
def FibonacciPGPyramidFrustum : Prop :=
  (∀ A B h H h_top : ℝ, 0 < B → B < A → 0 < h →
    H = h + h_top → h_top * Real.sqrt A = H * Real.sqrt B →
    (1 / 3 : ℝ) * A * H - (1 / 3 : ℝ) * B * h_top =
      (h / 3) * (A + B + Real.sqrt (A * B))) ∧
  ((12 / 3 : ℝ) * (84 + 21 + Real.sqrt (84 * 21)) = 588)

theorem FibonacciPGPyramidFrustum_true : FibonacciPGPyramidFrustum := by
  refine ⟨?_, ?_⟩
  · intro A B h H h_top hB hBA hh hH hsim
    have hA : 0 < A := lt_trans hB hBA
    have hsA : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA.le
    have hsB : (Real.sqrt B) ^ 2 = B := Real.sq_sqrt hB.le
    have hsAB : Real.sqrt (A * B) = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA.le B
    have hdiff_pos : 0 < Real.sqrt A - Real.sqrt B :=
      sub_pos.mpr (Real.sqrt_lt_sqrt hB.le hBA)
    -- From h_top * √A = (h + h_top) * √B, we get h_top * (√A - √B) = h * √B and H * (√A - √B) = h * √A
    have hht : h_top * (Real.sqrt A - Real.sqrt B) = h * Real.sqrt B := by
      rw [hH] at hsim; linear_combination hsim
    have hHH : H * (Real.sqrt A - Real.sqrt B) = h * Real.sqrt A := by
      linear_combination Real.sqrt A * hH + hsim
    have hmul :
        ((1 / 3 : ℝ) * A * H - (1 / 3 : ℝ) * B * h_top) * (Real.sqrt A - Real.sqrt B) =
          ((h / 3) * (A + B + Real.sqrt (A * B))) * (Real.sqrt A - Real.sqrt B) := by
      rw [hsAB]
      have hL :
          ((1 / 3 : ℝ) * A * H - (1 / 3 : ℝ) * B * h_top) * (Real.sqrt A - Real.sqrt B) =
            (h / 3) * (A * Real.sqrt A - B * Real.sqrt B) := by
        linear_combination (A / 3) * hHH - (B / 3) * hht
      have hR :
          ((h / 3) * (A + B + Real.sqrt A * Real.sqrt B)) * (Real.sqrt A - Real.sqrt B) =
            (h / 3) * (A * Real.sqrt A - B * Real.sqrt B) := by
        linear_combination (h / 3 * Real.sqrt B) * hsA - (h / 3 * Real.sqrt A) * hsB
      linarith
    exact mul_right_cancel₀ hdiff_pos.ne' hmul
  · have h1 : (84 : ℝ) * 21 = 42 ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
    norm_num

/-- **fibonacci-pg-similar-solids-cube-ratio** (Dist. VI, Boncompagni p. 168).
Similar solids scale in volume as the cube of corresponding linear dimensions (`(k·l)³ / l³ = k³`),
illustrated by Fibonacci's linear ratio `2 : 3` yielding volume ratio `8 : 27` via the continued
proportion `8 : 12 = 12 : 18 = 18 : 27 = 2 : 3`. -/
def FibonacciPGSimilarSolidsCube : Prop :=
  (∀ l₁ l₂ : ℝ, 0 < l₁ → 0 < l₂ → l₁ ^ 3 / l₂ ^ 3 = (l₁ / l₂) ^ 3) ∧
  ((8 : ℚ) / 12 = 2 / 3 ∧ (12 : ℚ) / 18 = 2 / 3 ∧ (18 : ℚ) / 27 = 2 / 3 ∧
   (8 : ℚ) / 27 = (2 / 3) ^ 3)

theorem FibonacciPGSimilarSolidsCube_true : FibonacciPGSimilarSolidsCube := by
  refine ⟨?_, by norm_num⟩
  intro l₁ l₂ _ hl2
  field_simp [hl2.ne'] <;> ring


/-! ==========================================================================
## 4. Naṣīr al-Dīn al-Ṭūsī, *Kitāb shakl al-qiṭāʿ* (Carathéodory 1891, 1260 CE)
========================================================================== -/

/-- **tusi-shakl-book1-compound-ratio-chain** (Book I Props. II–III, Carathéodory 1891 p. 5).
Compound ratio composition for 3 and 4 homogeneous positive quantities (`a/c = (a/b)·(b/c)`,
`a/d = (a/b)·(b/c)·(c/d)`), together with al-Ṭūsī's symmetric inversion and term-exchange laws
for `a/b = (c/d)·(e/f)`. -/
def TusiCompoundRatioChain : Prop :=
  (∀ a b c : ℝ, 0 < b → 0 < c → a / c = (a / b) * (b / c)) ∧
  (∀ a b c d : ℝ, 0 < b → 0 < c → 0 < d → a / d = (a / b) * (b / c) * (c / d)) ∧
  (∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = (c / d) * (e / f) →
      b / a = (d / c) * (f / e) ∧ a / b = (c / f) * (e / d) ∧ c / d = (a / b) * (f / e))

theorem TusiCompoundRatioChain_true : TusiCompoundRatioChain := by
  refine ⟨CampanusProp1To3_true.2.1, CampanusProp1To3_true.2.2, ?_⟩
  intro a b c d e f ha hb hc hd he hf h
  exact ⟨(CampanusConverseCompound_true a b c d e f ha hb hc hd he hf).mp h,
    (CampanusModes1To6_true a b c d e f ha hb hc hd he hf h).1.2,
    (CampanusModes7To18_true a b c d e f ha hb hc hd he hf h).2.2.1.1⟩

/-- **tusi-shakl-book2-plane-menelaus** (Book II Ch. II, Carathéodory 1891 pp. 30–36).
Plane Menelaus transversal theorem: for a non-degenerate plane triangle `(A, B, C)` and points
`D = (1-t₁)B + t₁C`, `E = (1-t₂)C + t₂A`, `F = (1-t₃)A + t₃B` on its sidelines (`tᵢ ≠ 0, 1`),
`D, E, F` are collinear (their signed triangle area vanishes) if and only if the compound signed
ratio satisfies `(t₁/(1-t₁)) · (t₂/(1-t₂)) · (t₃/(1-t₃)) = -1`. -/
def TusiPlaneMenelaus : Prop :=
  ∀ (a1 a2 b1 b2 c1 c2 t1 t2 t3 : ℝ),
    (b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1) ≠ 0 →
    1 - t1 ≠ 0 → 1 - t2 ≠ 0 → 1 - t3 ≠ 0 →
    let d1 := (1 - t1) * b1 + t1 * c1
    let d2 := (1 - t1) * b2 + t1 * c2
    let e1 := (1 - t2) * c1 + t2 * a1
    let e2 := (1 - t2) * c2 + t2 * a2
    let f1 := (1 - t3) * a1 + t3 * b1
    let f2 := (1 - t3) * a2 + t3 * b2
    ((e1 - d1) * (f2 - d2) - (e2 - d2) * (f1 - d1) = 0 ↔
      (t1 / (1 - t1)) * (t2 / (1 - t2)) * (t3 / (1 - t3)) = -1)

theorem TusiPlaneMenelaus_true : TusiPlaneMenelaus := by
  intro a1 a2 b1 b2 c1 c2 t1 t2 t3 harea h1 h2 h3
  dsimp only
  have hdet :
      (((1 - t2) * c1 + t2 * a1) - ((1 - t1) * b1 + t1 * c1)) *
        (((1 - t3) * a2 + t3 * b2) - ((1 - t1) * b2 + t1 * c2)) -
      (((1 - t2) * c2 + t2 * a2) - ((1 - t1) * b2 + t1 * c2)) *
        (((1 - t3) * a1 + t3 * b1) - ((1 - t1) * b1 + t1 * c1)) =
      ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) *
        (t1 * t2 * t3 + (1 - t1) * (1 - t2) * (1 - t3)) := by ring
  rw [hdet]
  have hden : (1 - t1) * (1 - t2) * (1 - t3) ≠ 0 := mul_ne_zero (mul_ne_zero h1 h2) h3
  constructor
  · intro h
    have h0 : t1 * t2 * t3 + (1 - t1) * (1 - t2) * (1 - t3) = 0 := by
      rcases mul_eq_zero.mp h with ha | hb
      · exact absurd ha harea
      · exact hb
    have hmul :
        ((t1 / (1 - t1)) * (t2 / (1 - t2)) * (t3 / (1 - t3))) * ((1 - t1) * (1 - t2) * (1 - t3)) =
          (-1) * ((1 - t1) * (1 - t2) * (1 - t3)) := by
      have hl :
          ((t1 / (1 - t1)) * (t2 / (1 - t2)) * (t3 / (1 - t3))) * ((1 - t1) * (1 - t2) * (1 - t3)) =
            t1 * t2 * t3 := by field_simp [h1, h2, h3] <;> ring
      linarith
    exact mul_right_cancel₀ hden hmul
  · intro h
    have h0 : t1 * t2 * t3 + (1 - t1) * (1 - t2) * (1 - t3) = 0 := by
      have hmul :
          ((t1 / (1 - t1)) * (t2 / (1 - t2)) * (t3 / (1 - t3))) * ((1 - t1) * (1 - t2) * (1 - t3)) =
            (-1) * ((1 - t1) * (1 - t2) * (1 - t3)) := by rw [h]
      have hl :
          ((t1 / (1 - t1)) * (t2 / (1 - t2)) * (t3 / (1 - t3))) * ((1 - t1) * (1 - t2) * (1 - t3)) =
            t1 * t2 * t3 := by field_simp [h1, h2, h3] <;> ring
      linarith
    rw [h0, mul_zero]

/-- **tusi-shakl-book3-plane-law-of-sines** (Book III Ch. II, Carathéodory 1891 pp. 66–70).
Plane Law of Sines:
(1) Al-Ṭūsī's altitude proof (p. 70): dropping altitude `h` from `A` gives `h = c·sin B = b·sin C`,
hence `c / b = sin C / sin B` (i.e., `b / sin B = c / sin C`);
(2) Full circumcircle formulation (p. 66): for `a = 2R·sin A, b = 2R·sin B, c = 2R·sin C`
with `sin A, sin B, sin C > 0`, `a / sin A = b / sin B = c / sin C = 2R`. -/
def TusiPlaneLawOfSines : Prop :=
  (∀ b c h B C : ℝ, 0 < b → 0 < c → 0 < Real.sin B → 0 < Real.sin C →
    h = c * Real.sin B → h = b * Real.sin C →
    c / b = Real.sin C / Real.sin B ∧ b / Real.sin B = c / Real.sin C) ∧
  (∀ a b c R A B C : ℝ, 0 < Real.sin A → 0 < Real.sin B → 0 < Real.sin C →
    a = 2 * R * Real.sin A → b = 2 * R * Real.sin B → c = 2 * R * Real.sin C →
    a / Real.sin A = b / Real.sin B ∧ b / Real.sin B = c / Real.sin C ∧ c / Real.sin C = 2 * R)

theorem TusiPlaneLawOfSines_true : TusiPlaneLawOfSines := by
  refine ⟨?_, ?_⟩
  · intro b c h B C hb _ hsB hsC h1 h2
    have heq : c * Real.sin B = b * Real.sin C := by linarith
    constructor
    · have hmul : (c / b) * (b * Real.sin B) = (Real.sin C / Real.sin B) * (b * Real.sin B) := by
        have hl : (c / b) * (b * Real.sin B) = c * Real.sin B := by field_simp [hb.ne'] <;> ring
        have hr : (Real.sin C / Real.sin B) * (b * Real.sin B) = b * Real.sin C := by
          field_simp [hsB.ne'] <;> ring
        linarith
      exact mul_right_cancel₀ (by positivity : b * Real.sin B ≠ 0) hmul
    · have hmul :
          (b / Real.sin B) * (Real.sin B * Real.sin C) =
            (c / Real.sin C) * (Real.sin B * Real.sin C) := by
        have hl : (b / Real.sin B) * (Real.sin B * Real.sin C) = b * Real.sin C := by
          field_simp [hsB.ne'] <;> ring
        have hr : (c / Real.sin C) * (Real.sin B * Real.sin C) = c * Real.sin B := by
          field_simp [hsC.ne'] <;> ring
        linarith
      exact mul_right_cancel₀ (by positivity : Real.sin B * Real.sin C ≠ 0) hmul
  · intro a b c R A B C hsA hsB hsC ha hb hc
    rw [ha, hb, hc, mul_div_cancel_right₀ _ hsA.ne', mul_div_cancel_right₀ _ hsB.ne',
      mul_div_cancel_right₀ _ hsC.ne']
    exact ⟨rfl, rfl, rfl⟩

/-- **tusi-shakl-book3-altitude-law-of-cosines** (Book III Ch. II Case IV, Carathéodory 1891 pp. 69–70).
Given three sides `a, b, c > 0` satisfying `b² = a² + c² - 2ac·cos B`, the foot projection
`BE = (c² + a² - b²)/(2a)` equals `c·cos B`, and the squared altitude `c² - BE²` equals
`c²·sin² B`. -/
def TusiPlaneAltitudeCosines : Prop :=
  ∀ a b c B : ℝ, 0 < a → b ^ 2 = a ^ 2 + c ^ 2 - 2 * a * c * Real.cos B →
    (c ^ 2 + a ^ 2 - b ^ 2) / (2 * a) = c * Real.cos B ∧
    c ^ 2 - ((c ^ 2 + a ^ 2 - b ^ 2) / (2 * a)) ^ 2 = c ^ 2 * (Real.sin B) ^ 2

theorem TusiPlaneAltitudeCosines_true : TusiPlaneAltitudeCosines := by
  intro a b c B ha hcos
  have hBE : (c ^ 2 + a ^ 2 - b ^ 2) / (2 * a) = c * Real.cos B := by
    have hnum : c ^ 2 + a ^ 2 - b ^ 2 = (2 * a) * (c * Real.cos B) := by linear_combination -hcos
    rw [hnum, mul_div_cancel_left₀ _ (by positivity : 2 * a ≠ 0)]
  refine ⟨hBE, ?_⟩
  rw [hBE]
  have hpyth := Real.sin_sq_add_cos_sq B
  linear_combination -c ^ 2 * hpyth

/-- **tusi-shakl-book3-sum-diff-arcs-sines** (Book III Ch. III, Carathéodory 1891 p. 81).
Given the sum (or difference) of two arcs `α, β` and the ratio of their sines `sin α / sin β = r`:
- `(sin α + sin β) · tan((α - β)/2) = (sin α - sin β) · tan((α + β)/2)` (Law of Tangents);
- Radius–sine–cosine relation (p. 81): for `sin θ > 0`, `√(sin² θ + cos² θ) / sin θ = 1 / sin θ`. -/
def TusiSumDiffArcsSines : Prop :=
  (∀ α β : ℝ, Real.cos ((α + β) / 2) ≠ 0 → Real.cos ((α - β) / 2) ≠ 0 →
    (Real.sin α + Real.sin β) * Real.tan ((α - β) / 2) =
      (Real.sin α - Real.sin β) * Real.tan ((α + β) / 2)) ∧
  (∀ θ : ℝ, Real.sqrt ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) = 1)

theorem TusiSumDiffArcsSines_true : TusiSumDiffArcsSines := by
  refine ⟨?_, ?_⟩
  · intro α β hc1 hc2
    set u := (α + β) / 2
    set v := (α - β) / 2
    have hα : α = u + v := by dsimp only [u, v]; ring
    have hβ : β = u - v := by dsimp only [u, v]; ring
    rw [hα, hβ, Real.sin_add, Real.sin_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hc1, hc2] <;> ring
  · intro θ
    rw [Real.sin_sq_add_cos_sq, Real.sqrt_one]

/-- **tusi-shakl-book4-spherical-menelaus-identity** (Book IV, Carathéodory 1891 pp. 89, 109).
Spherical Menelaus theorem on the unit sphere `S²`: for three non-coplanar vertices
`uA, uB, uC ∈ ℝ³` (`det(uA, uB, uC) ≠ 0`) and three points `uD, uE, uF` on the great-circle
sidelines satisfying `uD = sin(DC)·uB + sin(BD)·uC`, `uE = sin(EA)·uC + sin(CE)·uA`, and
`uF = sin(FB)·uA - sin(AF)·uB` (external transversal intersection `F`), the three points `uD, uE, uF`
are coplanar (lie on a great circle, `det(uD, uE, uF) = 0`) if and only if
`sin(BD) / sin(DC) · sin(CE) / sin(EA) · sin(AF) / sin(FB) = 1`
(equivalently `sin(AF) / sin(FB) = (sin(DC) / sin(BD)) · (sin(EA) / sin(CE))`). -/
def TusiSphericalMenelaus : Prop :=
  ∀ (uA uB uC : ℝ × ℝ × ℝ) (BD DC CE EA AF FB : ℝ),
    det3 uA uB uC ≠ 0 →
    Real.sin DC ≠ 0 → Real.sin EA ≠ 0 → Real.sin FB ≠ 0 →
    let uD : ℝ × ℝ × ℝ :=
      (Real.sin DC * uB.1 + Real.sin BD * uC.1,
       Real.sin DC * uB.2.1 + Real.sin BD * uC.2.1,
       Real.sin DC * uB.2.2 + Real.sin BD * uC.2.2)
    let uE : ℝ × ℝ × ℝ :=
      (Real.sin EA * uC.1 + Real.sin CE * uA.1,
       Real.sin EA * uC.2.1 + Real.sin CE * uA.2.1,
       Real.sin EA * uC.2.2 + Real.sin CE * uA.2.2)
    let uF : ℝ × ℝ × ℝ :=
      (Real.sin FB * uA.1 + (-Real.sin AF) * uB.1,
       Real.sin FB * uA.2.1 + (-Real.sin AF) * uB.2.1,
       Real.sin FB * uA.2.2 + (-Real.sin AF) * uB.2.2)
    (det3 uD uE uF = 0 ↔
      (Real.sin BD / Real.sin DC) * (Real.sin CE / Real.sin EA) * (Real.sin AF / Real.sin FB) = 1)

theorem TusiSphericalMenelaus_true : TusiSphericalMenelaus := by
  intro uA uB uC BD DC CE EA AF FB hdet hDC hEA hFB
  dsimp only
  rw [det3_linear_comb uA uB uC (Real.sin DC) (Real.sin BD) (Real.sin EA) (Real.sin CE)
    (Real.sin FB) (-Real.sin AF)]
  have hden : Real.sin DC * Real.sin EA * Real.sin FB ≠ 0 := mul_ne_zero (mul_ne_zero hDC hEA) hFB
  constructor
  · intro h
    have h0 : Real.sin DC * Real.sin EA * Real.sin FB - Real.sin BD * Real.sin CE * Real.sin AF = 0 := by
      rcases mul_eq_zero.mp h with h1 | h2
      · linear_combination h1
      · exact absurd h2 hdet
    have hmul :
        ((Real.sin BD / Real.sin DC) * (Real.sin CE / Real.sin EA) * (Real.sin AF / Real.sin FB)) *
          (Real.sin DC * Real.sin EA * Real.sin FB) =
        1 * (Real.sin DC * Real.sin EA * Real.sin FB) := by
      have hl :
          ((Real.sin BD / Real.sin DC) * (Real.sin CE / Real.sin EA) * (Real.sin AF / Real.sin FB)) *
            (Real.sin DC * Real.sin EA * Real.sin FB) =
          Real.sin BD * Real.sin CE * Real.sin AF := by field_simp [hDC, hEA, hFB] <;> ring
      linarith
    exact mul_right_cancel₀ hden hmul
  · intro h
    have h0 : Real.sin DC * Real.sin EA * Real.sin FB + Real.sin BD * Real.sin CE * (-Real.sin AF) = 0 := by
      have hmul :
          ((Real.sin BD / Real.sin DC) * (Real.sin CE / Real.sin EA) * (Real.sin AF / Real.sin FB)) *
            (Real.sin DC * Real.sin EA * Real.sin FB) =
          1 * (Real.sin DC * Real.sin EA * Real.sin FB) := by rw [h]
      have hl :
          ((Real.sin BD / Real.sin DC) * (Real.sin CE / Real.sin EA) * (Real.sin AF / Real.sin FB)) *
            (Real.sin DC * Real.sin EA * Real.sin FB) =
          Real.sin BD * Real.sin CE * Real.sin AF := by field_simp [hDC, hEA, hFB] <;> ring
      linear_combination -hmul + hl
    rw [h0, zero_mul]

/-- **tusi-shakl-book5-spherical-law-of-sines** (Book V, Carathéodory 1891 pp. 144–152).
Spherical Law of Sines (*al-shakl al-mughnī*): for a spherical triangle on the unit sphere `S²`
with unit vertices `uA, uB, uC`, side arcs `a, b, c` (`dot3 uB uC = cos a`, `dot3 uC uA = cos b`,
`dot3 uA uB = cos c`, `sin a, sin b, sin c > 0`), and dihedral angles `A, B, C`
(`dot3 (cross3 uA uB) (cross3 uA uC) = sin c · sin b · cos A`, etc., `sin A, sin B, sin C > 0`),
we have `sin a / sin A = sin b / sin B = sin c / sin C`. -/
def TusiSphericalLawOfSines : Prop :=
  ∀ (uA uB uC : ℝ × ℝ × ℝ) (a b c A B C : ℝ),
    dot3 uA uA = 1 → dot3 uB uB = 1 → dot3 uC uC = 1 →
    dot3 uB uC = Real.cos a → dot3 uC uA = Real.cos b → dot3 uA uB = Real.cos c →
    dot3 (cross3 uA uB) (cross3 uA uC) = Real.sin c * Real.sin b * Real.cos A →
    dot3 (cross3 uB uC) (cross3 uB uA) = Real.sin a * Real.sin c * Real.cos B →
    dot3 (cross3 uC uA) (cross3 uC uB) = Real.sin b * Real.sin a * Real.cos C →
    0 < Real.sin a → 0 < Real.sin b → 0 < Real.sin c →
    0 < Real.sin A → 0 < Real.sin B → 0 < Real.sin C →
    Real.sin a / Real.sin A = Real.sin b / Real.sin B ∧
    Real.sin b / Real.sin B = Real.sin c / Real.sin C

theorem TusiSphericalLawOfSines_true : TusiSphericalLawOfSines := by
  intro uA uB uC a b c A B C huA huB huC hBC hCA hAB hdA hdB hdC hsa hsb hsc hsA hsB hsC
  have hnormAB : dot3 (cross3 uA uB) (cross3 uA uB) = (Real.sin c) ^ 2 := by
    rw [norm_cross3_sq, huA, huB, hAB]
    linear_combination -Real.sin_sq_add_cos_sq c
  have hnormAC : dot3 (cross3 uA uC) (cross3 uA uC) = (Real.sin b) ^ 2 := by
    rw [norm_cross3_sq, huA, huC, dot3_comm uA uC, hCA]
    linear_combination -Real.sin_sq_add_cos_sq b
  have hnormBC : dot3 (cross3 uB uC) (cross3 uB uC) = (Real.sin a) ^ 2 := by
    rw [norm_cross3_sq, huB, huC, hBC]
    linear_combination -Real.sin_sq_add_cos_sq a
  have hnormBA : dot3 (cross3 uB uA) (cross3 uB uA) = (Real.sin c) ^ 2 := by
    rw [norm_cross3_sq, huB, huA, dot3_comm uB uA, hAB]
    linear_combination -Real.sin_sq_add_cos_sq c
  have hnormCA : dot3 (cross3 uC uA) (cross3 uC uA) = (Real.sin b) ^ 2 := by
    rw [norm_cross3_sq, huC, huA, hCA]
    linear_combination -Real.sin_sq_add_cos_sq b
  have hnormCB : dot3 (cross3 uC uB) (cross3 uC uB) = (Real.sin a) ^ 2 := by
    rw [norm_cross3_sq, huC, huB, dot3_comm uC uB, hBC]
    linear_combination -Real.sin_sq_add_cos_sq a
  have hsqA : (Real.sin c * Real.sin b * Real.sin A) ^ 2 = (det3 uA uB uC) ^ 2 := by
    have h1 := cross_cross_det3 uA uB uC
    rw [norm_cross3_sq, hnormAB, hnormAC, hdA, huA, mul_one] at h1
    linear_combination (Real.sin c) ^ 2 * (Real.sin b) ^ 2 * Real.sin_sq_add_cos_sq A + h1
  have hsqB : (Real.sin a * Real.sin c * Real.sin B) ^ 2 = (det3 uB uC uA) ^ 2 := by
    have h1 := cross_cross_det3 uB uC uA
    rw [norm_cross3_sq, hnormBC, hnormBA, hdB, huB, mul_one] at h1
    linear_combination (Real.sin a) ^ 2 * (Real.sin c) ^ 2 * Real.sin_sq_add_cos_sq B + h1
  have hsqC : (Real.sin b * Real.sin a * Real.sin C) ^ 2 = (det3 uC uA uB) ^ 2 := by
    have h1 := cross_cross_det3 uC uA uB
    rw [norm_cross3_sq, hnormCA, hnormCB, hdC, huC, mul_one] at h1
    linear_combination (Real.sin b) ^ 2 * (Real.sin a) ^ 2 * Real.sin_sq_add_cos_sq C + h1
  have hcyc := det3_cyclic uA uB uC
  have hAB_sq : (Real.sin c * Real.sin b * Real.sin A) ^ 2 = (Real.sin a * Real.sin c * Real.sin B) ^ 2 := by
    rw [hsqA, hsqB, hcyc.1]
  have hBC_sq : (Real.sin a * Real.sin c * Real.sin B) ^ 2 = (Real.sin b * Real.sin a * Real.sin C) ^ 2 := by
    rw [hsqB, hsqC, hcyc.2]
  have hpA : 0 < Real.sin c * Real.sin b * Real.sin A := by positivity
  have hpB : 0 < Real.sin a * Real.sin c * Real.sin B := by positivity
  have hpC : 0 < Real.sin b * Real.sin a * Real.sin C := by positivity
  have heqAB : Real.sin c * Real.sin b * Real.sin A = Real.sin a * Real.sin c * Real.sin B := by
    have hfac :
        (Real.sin c * Real.sin b * Real.sin A - Real.sin a * Real.sin c * Real.sin B) *
          (Real.sin c * Real.sin b * Real.sin A + Real.sin a * Real.sin c * Real.sin B) = 0 := by
      linear_combination hAB_sq
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
  have heqBC : Real.sin a * Real.sin c * Real.sin B = Real.sin b * Real.sin a * Real.sin C := by
    have hfac :
        (Real.sin a * Real.sin c * Real.sin B - Real.sin b * Real.sin a * Real.sin C) *
          (Real.sin a * Real.sin c * Real.sin B + Real.sin b * Real.sin a * Real.sin C) = 0 := by
      linear_combination hBC_sq
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
  have h1 : Real.sin b * Real.sin A = Real.sin a * Real.sin B := by
    have : Real.sin c * (Real.sin b * Real.sin A) = Real.sin c * (Real.sin a * Real.sin B) := by
      linear_combination heqAB
    exact mul_left_cancel₀ hsc.ne' this
  have h2 : Real.sin c * Real.sin B = Real.sin b * Real.sin C := by
    have : Real.sin a * (Real.sin c * Real.sin B) = Real.sin a * (Real.sin b * Real.sin C) := by
      linear_combination heqBC
    exact mul_left_cancel₀ hsa.ne' this
  constructor
  · have hmul :
        (Real.sin a / Real.sin A) * (Real.sin A * Real.sin B) =
          (Real.sin b / Real.sin B) * (Real.sin A * Real.sin B) := by
      have hl : (Real.sin a / Real.sin A) * (Real.sin A * Real.sin B) = Real.sin a * Real.sin B := by
        field_simp [hsA.ne'] <;> ring
      have hr : (Real.sin b / Real.sin B) * (Real.sin A * Real.sin B) = Real.sin b * Real.sin A := by
        field_simp [hsB.ne'] <;> ring
      linarith
    exact mul_right_cancel₀ (by positivity : Real.sin A * Real.sin B ≠ 0) hmul
  · have hmul :
        (Real.sin b / Real.sin B) * (Real.sin B * Real.sin C) =
          (Real.sin c / Real.sin C) * (Real.sin B * Real.sin C) := by
      have hl : (Real.sin b / Real.sin B) * (Real.sin B * Real.sin C) = Real.sin b * Real.sin C := by
        field_simp [hsB.ne'] <;> ring
      have hr : (Real.sin c / Real.sin C) * (Real.sin B * Real.sin C) = Real.sin c * Real.sin B := by
        field_simp [hsC.ne'] <;> ring
      linarith
    exact mul_right_cancel₀ (by positivity : Real.sin B * Real.sin C ≠ 0) hmul

/-- **tusi-shakl-book5-spherical-pythagorean** (Book V, Carathéodory 1891 p. 159).
Spherical Pythagorean theorem: in a right spherical triangle with right angle at `B`
(`dot3 (cross3 uB uA) (cross3 uB uC) = 0`), the cosine of the hypotenuse equals the product of
the cosines of the two legs: `cos c = cos a · cos b` (written by al-Ṭūsī as
`cos BC / cos AC = 1 / cos AB`). -/
def TusiSphericalPythagorean : Prop :=
  ∀ (uA uB uC : ℝ × ℝ × ℝ) (a b c : ℝ),
    dot3 uB uB = 1 →
    dot3 uB uC = Real.cos a → dot3 uB uA = Real.cos b → dot3 uA uC = Real.cos c →
    dot3 (cross3 uB uA) (cross3 uB uC) = 0 →
    Real.cos c = Real.cos a * Real.cos b

theorem TusiSphericalPythagorean_true : TusiSphericalPythagorean := by
  intro uA uB uC a b c huB ha hb hc horth
  have hAB : dot3 uA uB = Real.cos b := by
    rcases uA with ⟨a1, a2, a3⟩; rcases uB with ⟨b1, b2, b3⟩
    simp only [dot3] at hb ⊢; linarith
  have h1 := binet_cauchy3 uB uA uB uC
  rw [horth, huB, ha, hAB, hc, one_mul] at h1
  linarith

/-- **tusi-shakl-book5-spherical-tangent-corollaries** (Book V, Carathéodory 1891 pp. 177–179).
Al-Ṭūsī's Rule of Tangents (*la figure ombrée*) and Corollaries 1–3 for a right spherical
triangle (right angle at `B`, hypotenuse `c`, legs `a = BC`, `b = AB`, opposite angles `A, C`):
- Rule of Tangents: `tan a = sin b · tan A`;
- Corollary 1 (p. 177–178): `cos A = tan b / tan c`;
- Corollary 2 (p. 179): `cos c = (1 / tan A) / tan C` (i.e., `cos c · tan A · tan C = 1`);
- Corollary 3 (p. 179): `(1 / tan A) / tan b = cos c / sin a`. -/
def TusiSphericalTangentCorollaries : Prop :=
  ∀ a b c A C : ℝ,
    0 < Real.sin a → 0 < Real.sin b → 0 < Real.sin c →
    0 < Real.cos a → 0 < Real.cos b → 0 < Real.cos c →
    0 < Real.sin A → 0 < Real.sin C → 0 < Real.cos A → 0 < Real.cos C →
    Real.cos c = Real.cos a * Real.cos b →
    Real.sin a = Real.sin c * Real.sin A →
    Real.sin b = Real.sin c * Real.sin C →
    Real.cos A = Real.sin C * Real.cos a →
    Real.cos C = Real.sin A * Real.cos b →
    Real.tan a = Real.sin b * Real.tan A ∧
    Real.cos A = Real.tan b / Real.tan c ∧
    Real.cos c * Real.tan A * Real.tan C = 1 ∧
    (1 / Real.tan A) / Real.tan b = Real.cos c / Real.sin a

theorem TusiSphericalTangentCorollaries_true : TusiSphericalTangentCorollaries := by
  intro a b c A C hsa hsb hsc hca hcb hcc hsA hsC hcA hcC hpyth hsinA hsinC hcosA hcosC
  simp only [Real.tan_eq_sin_div_cos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- sin a / cos a = sin b * (sin A / cos A)
    have hmul :
        (Real.sin a / Real.cos a) * (Real.cos a * Real.cos A) =
          (Real.sin b * (Real.sin A / Real.cos A)) * (Real.cos a * Real.cos A) := by
      have hl : (Real.sin a / Real.cos a) * (Real.cos a * Real.cos A) = Real.sin a * Real.cos A := by
        field_simp [hca.ne'] <;> ring
      have hr : (Real.sin b * (Real.sin A / Real.cos A)) * (Real.cos a * Real.cos A) =
          Real.sin b * Real.sin A * Real.cos a := by
        field_simp [hcA.ne'] <;> ring
      rw [hl, hr, hsinA, hsinC, hcosA]; ring
    exact mul_right_cancel₀ (by positivity : Real.cos a * Real.cos A ≠ 0) hmul
  · -- cos A = (sin b / cos b) / (sin c / cos c)
    have hmul :
        Real.cos A * (Real.cos b * Real.sin c) =
          ((Real.sin b / Real.cos b) / (Real.sin c / Real.cos c)) * (Real.cos b * Real.sin c) := by
      have hr :
          ((Real.sin b / Real.cos b) / (Real.sin c / Real.cos c)) * (Real.cos b * Real.sin c) =
            Real.sin b * Real.cos c := by
        field_simp [hcb.ne', hsc.ne', hcc.ne'] <;> ring
      rw [hr, hsinC, hpyth, hcosA]; ring
    exact mul_right_cancel₀ (by positivity : Real.cos b * Real.sin c ≠ 0) hmul
  · -- cos c * (sin A / cos A) * (sin C / cos C) = 1
    have hmul :
        (Real.cos c * (Real.sin A / Real.cos A) * (Real.sin C / Real.cos C)) *
          (Real.cos A * Real.cos C) =
        1 * (Real.cos A * Real.cos C) := by
      have hl :
          (Real.cos c * (Real.sin A / Real.cos A) * (Real.sin C / Real.cos C)) *
            (Real.cos A * Real.cos C) =
          Real.cos c * Real.sin A * Real.sin C := by
        field_simp [hcA.ne', hcC.ne'] <;> ring
      rw [hl, one_mul, hcosA, hcosC, hpyth]; ring
    exact mul_right_cancel₀ (by positivity : Real.cos A * Real.cos C ≠ 0) hmul
  · -- (1 / (sin A / cos A)) / (sin b / cos b) = cos c / sin a
    have hmul :
        ((1 / (Real.sin A / Real.cos A)) / (Real.sin b / Real.cos b)) *
          (Real.sin A * Real.sin b * Real.sin a) =
        (Real.cos c / Real.sin a) * (Real.sin A * Real.sin b * Real.sin a) := by
      have hl :
          ((1 / (Real.sin A / Real.cos A)) / (Real.sin b / Real.cos b)) *
            (Real.sin A * Real.sin b * Real.sin a) =
          Real.cos A * Real.cos b * Real.sin a := by
        field_simp [hsA.ne', hcA.ne', hsb.ne', hcb.ne'] <;> ring
      have hr :
          (Real.cos c / Real.sin a) * (Real.sin A * Real.sin b * Real.sin a) =
            Real.cos c * Real.sin A * Real.sin b := by
        field_simp [hsa.ne'] <;> ring
      rw [hl, hr, hcosA, hsinA, hsinC, hpyth]; ring
    exact mul_right_cancel₀ (by positivity : Real.sin A * Real.sin b * Real.sin a ≠ 0) hmul

end OldestOpen1277.Wave5GeometryAndAlgebra
