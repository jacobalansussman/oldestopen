import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u50: independent (blind) statements

Conventions not fixed by the rules:
- Circumference of a circle of diameter `d` is `π * d`; area of a circle is the measure of the open disc.
- Arcs are parametrised by the half central angle `θ`: in a circle of radius `r`, an arc of half-angle `θ`
  has length `2 r θ`, chord `2 r sin θ`, arrow (sagitta) `r (1 - cos θ)`.
- Jain length units (Jambudvipaprajnapti 2.6): 1 yojana = 4 krosa (gāuya), 1 krosa = 2000 dhanus,
  1 dhanus = 96 aṅgulas; values are expressed in yojanas.
- "X and a little more" (kiṃci visesāhie / savisesa / sāirega): `X < v < X + u`, `u` the smallest unit
  in which `X` is stated (half aṅgula when "addhaṅgulaṃ" is stated, the multiple for "three times").
- Jain number classes (yugma): of a positive whole number, diminished by fours, the remainder is
  4 (kṛtayugma), 3 (tryoja), 2 (dvāparayugma), 1 (kalyoja).
- Bhagavatī 25.3 shapes are represented by the point counts the text assigns to their minimal
  (odd/even, plane/solid) forms; a śreṇī-āyata (line-long) shape is a row of at least 2 points.
- Anuyogadvāra: ānānupūrvī of `n` items = orderings other than the forward and the reverse one.
  In s.103 (ūrdhvaloka) the OCR reads "dugāiāe"; read as "egāiāe" (series 1, 2, ..., 15).
- Anuyogadvāra s.146 infinite numbers: `x` is the least asaṅkhyāta-asaṅkhyāta (a whole number ≥ 2),
  `A` the number of abhavya souls; "mutual multiplication of `m` heaps each `m`" is `m ^ m`; the
  greatest of each class is the least of the next class less one (Maladhārin's commentary).
-/

namespace OldestOpen.Listed.r3u50.Blind

open OldestOpen.Euclid EuclideanGeometry Real

/-! ## Jyotiṣkaraṇḍaka -/

/-- `jyotiskarandaka-v194`, the independent statement. -/
def c01 : Prop :=
  ∀ r θ : ℝ, 0 < r → 0 < θ → θ < π →
    2 * r * Real.sin θ = Real.sqrt ((2 * r * θ) ^ 2 - 6 * (r * (1 - Real.cos θ)) ^ 2)

/-- `jyotiskarandaka-v195`, the independent statement. -/
def c02 : Prop :=
  ∀ r θ₁ θ₂ : ℝ, 0 < r → 0 < θ₁ → θ₁ < θ₂ → θ₂ < π →
    r * (θ₂ - θ₁) = (2 * r * θ₂ - 2 * r * θ₁) / 2

/-- `jyotiskarandaka-v196a`, the independent statement. -/
def c03 : Prop := ∀ d : ℝ, 0 < d → π * d = Real.sqrt (10 * d ^ 2)

/-- `jyotiskarandaka-v196b`, the independent statement. -/
def c04 : Prop := ∀ (c : Pt) (d : ℝ), 0 < d → area (Metric.ball c (d / 2)) = (π * d) * (d / 4)

/-- `jyotiskarandaka-v200`, the independent statement. -/
def c06 : Prop :=
  ∀ (w : ℝ → ℝ) (t b h : ℝ), 0 < t → 0 < b → 0 < h → (∃ m k : ℝ, ∀ y, w y = m * y + k) →
    w 0 = t → w h = b → ∀ y, w (y + 1) - w y = (b - t) / h

/-- `jyotiskarandaka-v201`, the independent statement. -/
def c07 : Prop :=
  ∀ A B C D : Pt, A ≠ B → D ≠ C → dist D C < dist A B →
    midpoint ℝ A B ≠ midpoint ℝ D C →
    inner ℝ (midpoint ℝ D C - midpoint ℝ A B) (B - A) = 0 →
    inner ℝ (midpoint ℝ D C - midpoint ℝ A B) (C - D) = 0 →
    (line[ℝ, midpoint ℝ A B, midpoint ℝ D C]).SSameSide A D →
    dist A D = Real.sqrt (((dist A B - dist D C) / 2) ^ 2 + dist (midpoint ℝ A B) (midpoint ℝ D C) ^ 2)

/-- `jyotiskarandaka-v229`, the independent statement. -/
def c08 : Prop :=
  ∀ (d : ℕ → ℝ) (δ : ℝ), 0 < δ → 0 < d 1 → (∀ k, 1 ≤ k → d (k + 1) = d k + δ) →
    ∀ n, 1 ≤ n → d n = d 1 + ((n : ℝ) - 1) * δ

/-! ## Circumference values -/

/-- `X` and a little more: `X < v < X + u`. -/
def littleMore (X u v : ℝ) : Prop := X < v ∧ v < X + u

/-- krosa, dhanus, aṅgula in yojanas. -/
noncomputable def krosa : ℝ := 1 / 4
noncomputable def dhanus : ℝ := 1 / 8000
noncomputable def angula : ℝ := 1 / 768000

/-- `suryaprajnapti-jambu-circ-1-1`, the independent statement. -/
def c11 : Prop :=
  littleMore (300227 + 3 * krosa + 128 * dhanus + (27 / 2) * angula) (angula / 2) (π * 100000)

/-- `jambudvipaprajnapti-j01`, the independent statement. -/
def c20 : Prop :=
  littleMore (316227 + 3 * krosa + 128 * dhanus + (27 / 2) * angula) (angula / 2) (π * 100000)

/-- `jambudvipaprajnapti-j10`, the independent statement. -/
def c21 : Prop := littleMore 3 1 (π * 1)

/-- `jambudvipaprajnapti-j54`, the independent statement. -/
def c22 : Prop :=
  littleMore (316227 + 3 * krosa + 128 * dhanus + (27 / 2) * angula) (angula / 2) (π * 100000) ∧
    ∀ h : ℝ, littleMore 99000 1000 h → littleMore 100000 1000 (1000 + h)

/-- `jivajivabhigama-sutra-circumferences-s112-add316`, the independent statement. -/
def c23 : Prop := ∀ d : ℝ, 0 < d → π * (d + 100) = π * d + 316

/-- `uttaradhyayana-sutra-mathematical-passages-xxxvi-59`, the independent statement. -/
def c25 : Prop := π * 4500000 = 3 * 4500000

/-- Anuyogadvāra s.139: round pit one yojana across, circumference three times and a little more. -/
def c32 : Prop := littleMore 3 1 (π * 1)

/-- Anuyogadvāra s.146: pit 100000 yojanas across. -/
def c34 : Prop :=
  littleMore (316227 + 3 * krosa + 128 * dhanus + (27 / 2) * angula) (angula / 2) (π * 100000)

/-! ## Yugma classes and Bhagavatī shapes -/

def krtayugma (n : ℕ) : Prop := n % 4 = 0
def tryoja (n : ℕ) : Prop := n % 4 = 3
def dvapara (n : ℕ) : Prop := n % 4 = 2
def kalyoja (n : ℕ) : Prop := n % 4 = 1

/-- Bh 25.3: least odd line-long shape has 3 points, least even one 2. -/
def c13 : Prop := IsLeast {n : ℕ | 2 ≤ n ∧ Odd n} 3 ∧ IsLeast {n : ℕ | 2 ≤ n ∧ Even n} 2

/-- Bh 25.3: one object (1) is kalyoja, not kṛtayugma, tryoja, dvāparayugma. -/
def c14 : Prop := kalyoja 1 ∧ ¬ krtayugma 1 ∧ ¬ tryoja 1 ∧ ¬ dvapara 1

/-- Bh 25.3: round shape (5, 12, 7, 32): kṛtayugma, tryoja, kalyoja by turns, never dvāparayugma. -/
def c15 : Prop :=
  let S : Finset ℕ := {5, 12, 7, 32}
  (∃ n ∈ S, krtayugma n) ∧ (∃ n ∈ S, tryoja n) ∧ (∃ n ∈ S, kalyoja n) ∧ ∀ n ∈ S, ¬ dvapara n

/-- Bh 25.3: triangle (3, 6, 35, 4): kṛtayugma, tryoja, dvāparayugma by turns, never kalyoja. -/
def c16 : Prop :=
  let S : Finset ℕ := {3, 6, 35, 4}
  (∃ n ∈ S, krtayugma n) ∧ (∃ n ∈ S, tryoja n) ∧ (∃ n ∈ S, dvapara n) ∧ ∀ n ∈ S, ¬ kalyoja n

/-- Bh 25.3: square (9, 4, 27, 8) like the round one. -/
def c17 : Prop :=
  let S : Finset ℕ := {9, 4, 27, 8}
  (∃ n ∈ S, krtayugma n) ∧ (∃ n ∈ S, tryoja n) ∧ (∃ n ∈ S, kalyoja n) ∧ ∀ n ∈ S, ¬ dvapara n

/-- Bh 25.3: long shape (3, 2, 15, 6, 45, 12): all four classes by turns. -/
def c18 : Prop :=
  let S : Finset ℕ := {3, 2, 15, 6, 45, 12}
  (∃ n ∈ S, krtayugma n) ∧ (∃ n ∈ S, tryoja n) ∧ (∃ n ∈ S, dvapara n) ∧ (∃ n ∈ S, kalyoja n)

/-- Bh 25.3: ring shapes (20, 40) occupy kṛtayugma points only. -/
def c19 : Prop :=
  ∀ n ∈ ({20, 40} : Finset ℕ), krtayugma n ∧ ¬ tryoja n ∧ ¬ dvapara n ∧ ¬ kalyoja n

/-- `sthananga-sutra-number-classes-and-bhanga-4-364-jumma`, the independent statement. -/
def c24 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃! k : Fin 4, (k = 0 ∧ krtayugma n) ∨ (k = 1 ∧ tryoja n) ∨ (k = 2 ∧ dvapara n) ∨ (k = 3 ∧ kalyoja n)

/-! ## Anuyogadvāra -/

/-- Orderings of `n` items other than the forward and the reverse. -/
def nonSequential (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ ≠ 1 ∧ σ ≠ Fin.revPerm)).card

/-- Mutual product of the series 1, 2, ..., n. -/
def seriesProduct (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, (i + 1)

def c26 : Prop := nonSequential 7 = seriesProduct 7 - 2
def c27 : Prop := nonSequential 15 = seriesProduct 15 - 2
def c28 : Prop := nonSequential 6 = seriesProduct 6 - 2
def c29 : Prop := nonSequential 6 = seriesProduct 6 - 2

/-- s.142: second square root of the aṅgula times its third square root = cube of the third root. -/
def c33 : Prop :=
  ∀ a : ℝ, 0 < a →
    Real.sqrt (Real.sqrt a) * Real.sqrt (Real.sqrt (Real.sqrt a)) =
      (Real.sqrt (Real.sqrt (Real.sqrt a))) ^ 3

/-- Least parīta-ananta: `x ^ x`. -/
def leastPA (x : ℕ) : ℕ := x ^ x
/-- Greatest asaṅkhyāta-asaṅkhyāta: least parīta-ananta less one. -/
def greatestAA (x : ℕ) : ℕ := leastPA x - 1
/-- Greatest parīta-ananta: least parīta-ananta raised to itself, less one. -/
def greatestPA (x : ℕ) : ℕ := leastPA x ^ leastPA x - 1
/-- Least yukta-ananta: least parīta-ananta raised to itself, full. -/
def leastYA (x : ℕ) : ℕ := leastPA x ^ leastPA x
/-- Greatest yukta-ananta: abhavyas times least yukta-ananta, raised to itself, less one. -/
def greatestYA (x A : ℕ) : ℕ := (A * leastYA x) ^ (A * leastYA x) - 1
/-- Least ananta-ananta: abhavyas times least yukta-ananta, raised to itself, full. -/
def leastAnAn (x A : ℕ) : ℕ := (A * leastYA x) ^ (A * leastYA x)

def c35 : Prop := ∀ x : ℕ, 2 ≤ x → leastPA x = greatestAA x + 1 ∧ leastPA x + 1 < greatestPA x
def c36 : Prop := ∀ x : ℕ, 2 ≤ x → greatestPA x = leastYA x - 1
def c37 : Prop := ∀ x A : ℕ, 2 ≤ x → 1 ≤ A → greatestYA x A = leastAnAn x A - 1
def c38 : Prop :=
  ∀ x A : ℕ, 2 ≤ x → 1 ≤ A →
    leastAnAn x A = greatestYA x A + 1 ∧ ¬ ∃ g, IsGreatest {n : ℕ | leastAnAn x A ≤ n} g

/-! ## Book of Lemmas -/

/-- `archimedes-book-of-lemmas-p01`, the independent statement. -/
def c44 : Prop :=
  ∀ (U Q B R K : Pt) (ρ σ : ℝ), 0 < σ → σ < ρ → dist U Q = ρ - σ → dist U B = ρ → dist Q B = σ →
    dist U R = ρ → K - Q = (σ / ρ) • (R - U) → Wbtw ℝ R K B

/-- `archimedes-book-of-lemmas-p02`, the independent statement. -/
def c45 : Prop :=
  ∀ R U Q K A X : Pt, R ≠ U → dist (midpoint ℝ R U) Q = dist R U / 2 → Q ≠ R → Q ≠ U →
    inner ℝ (K - R) (R - midpoint ℝ R U) = 0 → inner ℝ (K - Q) (Q - midpoint ℝ R U) = 0 →
    A ∈ line[ℝ, R, U] → inner ℝ (Q - A) (U - R) = 0 →
    X ∈ line[ℝ, U, K] → X ∈ line[ℝ, Q, A] → dist Q X = dist X A

/-- `archimedes-book-of-lemmas-p02-lem`, the independent statement. -/
def c46 : Prop :=
  ∀ R Q H K : Pt, AffineIndependent ℝ ![R, Q, H] → ∠ R Q H = π / 2 → Sbtw ℝ R K H →
    inner ℝ (K - Q) (H - R) = 0 → dist Q K = dist K R → dist K R = dist K H

/-- `archimedes-book-of-lemmas-p03`, the independent statement. -/
def c47 : Prop :=
  ∀ (O R U K X Q A : Pt) (r : ℝ), 0 < r → dist R O = r → dist U O = r → dist K O = r →
    dist X O = r → R ≠ U → K ≠ R → K ≠ U →
    Q ∈ line[ℝ, R, U] → inner ℝ (K - Q) (U - R) = 0 → Q = midpoint ℝ U A →
    dist K X = dist K U → X ≠ U → dist R X = dist R A

/-- The arbelos on `R K U`, on the side of `Q`. -/
def arbelos (R K U Q : Pt) : Set Pt :=
  {P | dist P (midpoint ℝ R U) < dist R U / 2 ∧ dist R K / 2 < dist P (midpoint ℝ R K) ∧
    dist K U / 2 < dist P (midpoint ℝ K U) ∧ (line[ℝ, R, U]).SSameSide P Q}

/-- `archimedes-book-of-lemmas-p04`, the independent statement. -/
def c48 : Prop :=
  ∀ R K U Q : Pt, Sbtw ℝ R K U → dist (midpoint ℝ R U) Q = dist R U / 2 →
    inner ℝ (Q - K) (U - R) = 0 → Q ≠ K →
    area (arbelos R K U Q) = area (Metric.ball (midpoint ℝ K Q) (dist K Q / 2))

/-- `archimedes-book-of-lemmas-p04-mean`, the independent statement. -/
def c49 : Prop :=
  ∀ R K U Q : Pt, Sbtw ℝ R K U → dist (midpoint ℝ R U) Q = dist R U / 2 →
    inner ℝ (Q - K) (U - R) = 0 → Q ≠ K →
    dist R K / dist K Q = dist K Q / dist K U ∧ dist R K * dist K U = dist K Q ^ 2

/-- `archimedes-book-of-lemmas-p05`, the independent statement. -/
def c50 : Prop :=
  ∀ (R K U Q C₁ C₂ : Pt) (t₁ t₂ : ℝ), Sbtw ℝ R K U → dist (midpoint ℝ R U) Q = dist R U / 2 →
    inner ℝ (Q - K) (U - R) = 0 → Q ≠ K → 0 < t₁ → 0 < t₂ →
    Metric.infDist C₁ (line[ℝ, K, Q] : Set Pt) = t₁ → (line[ℝ, K, Q]).SSameSide C₁ R →
    (line[ℝ, R, U]).SSameSide C₁ Q →
    dist C₁ (midpoint ℝ R U) = dist R U / 2 - t₁ → dist C₁ (midpoint ℝ R K) = dist R K / 2 + t₁ →
    Metric.infDist C₂ (line[ℝ, K, Q] : Set Pt) = t₂ → (line[ℝ, K, Q]).SSameSide C₂ U →
    (line[ℝ, R, U]).SSameSide C₂ Q →
    dist C₂ (midpoint ℝ R U) = dist R U / 2 - t₂ → dist C₂ (midpoint ℝ K U) = dist K U / 2 + t₂ →
    t₁ = t₂

end OldestOpen.Listed.r3u50.Blind
