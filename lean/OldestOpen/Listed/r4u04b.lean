import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r4u04, half b: Apollonius, *Cutting off of a Ratio* II, Loci 10–13 (Halley 1706)

Setting of Book II. Two straight lines `MZ` and `MΓ` (here `M Z G`, not collinear) meet at `M`; `Z` and `Γ` are the
given points on them, `H` the given point. A line through `H` meets line `MZ` at `K` and line `MΓ` at `Λ` and cuts
off the ratio `KZ : ΛΓ` (the segment on `MZ` first, as in all these enunciations).

Conventions (not fixed by the rules):
* Points on the two lines are written by parameters: `Hb.pt M Z k = M + k (Z - M)` (so `M` is `0` and `Z` is `1`),
  likewise `Hb.pt M G l` on `MΓ`. The given point is `H = M + a (Z - M) + b (G - M)`; `a`, `b` are where the
  parallels through `H` to `MΓ` and to `MZ` meet `MZ` and `MΓ` (Halley's feet `A`/`Λ` and `E`).
* Locus 10: both parallels fall beyond `Z` and `Γ` on the rays `MZ`, `MΓ` (`1 < a`, `1 < b`). Loci 11–13: both
  fall short of `Z` and `Γ` (`0 < a < 1`, `0 < b < 1`) and the line `ZH` produced falls on `Γ` (Locus 11,
  `a + b = 1`), beyond `Γ` (Locus 12, `a + b > 1`) or short of `Γ` (Locus 13, `a + b < 1`).
  `Θ` is where `ZH` meets `MΓ`, parameter `θ = b / (1 - a)`; the line `HΓ` meets `MZ` at parameter `κ = a / (1 - b)`.
* The "cases" are fixed by Halley's figures, which the text only names. They are reconstructed from the
  analysis: a line through `H` turning about it passes through the arcs of positions bounded by the lines
  through `H` parallel to either given line, through `M`, through `Z` and through `Γ`; each case is one arc, read
  off from the determinations the text gives for it (`ZM : MΓ`, the mean proportionals at `Θ`, "meeting ZA", etc.).
  Each case is stated as the position of `K` and of `Λ` (the parameters `k`, `l`). The three cases of Locus 13
  without limits are taken in the order in which `Λ` moves out from `E` (between `E` and `Θ`, between `Θ` and `Γ`,
  beyond `Γ`), the order Apollonius follows in Locus 12 (cases 3, 4, 5).
* A given ratio is that of two given segments `P₁P₂ : Q₁Q₂`; the data are `{M, Z, Γ, H, P₁, P₂, Q₁, Q₂}`.
* The analysis "the line is given in position" (Data, R14): every line of the case through `H` cutting the given
  ratio has its two points `K`, `Λ` constructible from the data. "Has a determination / limits": some positive
  ratio is cut by no line of the case. "No determination": every given ratio is cut. The composition: there is
  such a line with `K`, `Λ` constructible. "In two ways, on either side of `HB`": two such lines, `Λ` on either
  side of `B`.
* A determination "the ratio must be less (greater) than ..." is stated as: every line of the case through `H`
  cuts off a ratio less (greater) than it.
-/

namespace OldestOpen.Listed.r4u04

open OldestOpen.Euclid EuclideanGeometry

namespace Hb

/-- The point with parameter `k` on the line `MZ` (`M` at `0`, `Z` at `1`). -/
def pt (M Z : Pt) (k : ℝ) : Pt := M + k • (Z - M)

/-- The two given lines `MZ`, `MΓ` meet at `M` (non-collinear), and `H` has parallel-coordinates `a`, `b`. -/
def Setup (M Z G H : Pt) (a b : ℝ) : Prop :=
  AffineIndependent ℝ ![M, Z, G] ∧ H = M + a • (Z - M) + b • (G - M)

/-- The line through `K = pt M Z k` and `Λ = pt M G l` passes through `H`. -/
def thru (M Z G H : Pt) (k l : ℝ) : Prop :=
  pt M Z k ≠ pt M G l ∧ H ∈ line[ℝ, pt M Z k, pt M G l]

/-- The ratio `KZ : ΛΓ` cut off. -/
noncomputable def rat (M Z G : Pt) (k l : ℝ) : ℝ := dist (pt M Z k) Z / dist (pt M G l) G

/-- Locus 10: both parallels through `H` fall beyond `Z` and `Γ`. -/
def L10 (a b : ℝ) : Prop := 1 < a ∧ 1 < b
/-- Locus 11: both fall short, and `ZH` falls on `Γ`. -/
def L11 (a b : ℝ) : Prop := 0 < a ∧ 0 < b ∧ a + b = 1
/-- Locus 12: both fall short, and `ZH` meets `MΓ` beyond `Γ`. -/
def L12 (a b : ℝ) : Prop := a < 1 ∧ b < 1 ∧ 1 < a + b
/-- Locus 13: both fall short, and `ZH` meets `MΓ` short of `Γ`. -/
def L13 (a b : ℝ) : Prop := 0 < a ∧ 0 < b ∧ a + b < 1

/-- Parameter of `Θ`, where `ZH` meets `MΓ`. -/
noncomputable def th (a b : ℝ) : ℝ := b / (1 - a)
/-- Parameter on `MZ` of the line `HΓ`. -/
noncomputable def kg (a b : ℝ) : ℝ := a / (1 - b)

/-! Cases (positions of `K` and `Λ`). -/
def r10c4 (_a _b k l : ℝ) : Prop := 0 < k ∧ k < 1 ∧ l < 0
def r10c5 (a b k l : ℝ) : Prop := 1 < k ∧ k < a ∧ l < th a b
def r11c1 (a _b k l : ℝ) : Prop := a < k ∧ k < 1 ∧ 1 < l
def r11c2 (_a b k l : ℝ) : Prop := 1 < k ∧ b < l ∧ l < 1
def r11c3 (_a b k l : ℝ) : Prop := k < 0 ∧ 0 < l ∧ l < b
def r11c4 (a _b k l : ℝ) : Prop := 0 < k ∧ k < a ∧ l < 0
def r12c1 (a _b k l : ℝ) : Prop := 0 < k ∧ k < a ∧ l < 0
def r12c2 (_a b k l : ℝ) : Prop := k < 0 ∧ 0 < l ∧ l < b
def r12c3 (a b k l : ℝ) : Prop := kg a b < k ∧ b < l ∧ l < 1
def r12c4 (a b k l : ℝ) : Prop := 1 < k ∧ k < kg a b ∧ 1 < l ∧ l < th a b
def r12c5 (a b k l : ℝ) : Prop := a < k ∧ k < 1 ∧ th a b < l
def r13c1 (a b k l : ℝ) : Prop := 1 < k ∧ b < l ∧ l < th a b
def r13c2 (a b k l : ℝ) : Prop := kg a b < k ∧ k < 1 ∧ th a b < l ∧ l < 1
def r13c3 (a b k l : ℝ) : Prop := a < k ∧ k < kg a b ∧ 1 < l
def r13c4 (_a b k l : ℝ) : Prop := k < 0 ∧ 0 < l ∧ l < b

/-- The data: the four points and the two segments of the given ratio. -/
def data (M Z G H P₁ P₂ Q₁ Q₂ : Pt) : Set Pt := {M, Z, G, H, P₁, P₂, Q₁, Q₂}

/-- `(k, l)` is a line of case `R` through `H` cutting off the ratio `r`, with `K`, `Λ` constructible from `S`. -/
def sol (S : Set Pt) (M Z G H : Pt) (R : ℝ → ℝ → Prop) (r k l : ℝ) : Prop :=
  R k l ∧ thru M Z G H k l ∧ rat M Z G k l = r ∧ Constructible S (pt M Z k) ∧ Constructible S (pt M G l)

/-- Composition: some line of case `R` solves the problem. -/
def solves (S : Set Pt) (M Z G H : Pt) (R : ℝ → ℝ → Prop) (r : ℝ) : Prop := ∃ k l, sol S M Z G H R r k l

/-- Analysis: every line of case `R` through `H` cutting `r` is given in position. -/
def analysis (S : Set Pt) (M Z G H : Pt) (R : ℝ → ℝ → Prop) (r : ℝ) : Prop :=
  ∀ k l, R k l → thru M Z G H k l → rat M Z G k l = r →
    Constructible S (pt M Z k) ∧ Constructible S (pt M G l)

/-- The case has a determination (limits): some positive ratio is cut by no line of the case. -/
def limited (M Z G H : Pt) (R : ℝ → ℝ → Prop) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ¬ ∃ k l, R k l ∧ thru M Z G H k l ∧ rat M Z G k l = r

/-- For every configuration of locus `L` and every given ratio `r`, `body` holds. -/
def Given (L : ℝ → ℝ → Prop) (body : Set Pt → Pt → Pt → Pt → Pt → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ (M Z G H P₁ P₂ Q₁ Q₂ : Pt) (a b : ℝ), Setup M Z G H a b → L a b → P₁ ≠ P₂ → Q₁ ≠ Q₂ →
    body (data M Z G H P₁ P₂ Q₁ Q₂) M Z G H a b (dist P₁ P₂ / dist Q₁ Q₂)

/-- For every configuration of locus `L`, every line of case `R` through `H` satisfies `P`. -/
def Every (L : ℝ → ℝ → Prop) (R : ℝ → ℝ → ℝ → ℝ → Prop) (P : Pt → Pt → Pt → ℝ → ℝ → Prop) : Prop :=
  ∀ (M Z G H : Pt) (a b k l : ℝ), Setup M Z G H a b → L a b → R a b k l → thru M Z G H k l → P M Z G k l

lemma dist_pt (M Z : Pt) (k : ℝ) : dist (pt M Z k) Z = |k - 1| * dist Z M := by
  rw [dist_eq_norm, dist_eq_norm]
  have : pt M Z k - Z = (k - 1) • (Z - M) := by unfold pt; module
  rw [this, norm_smul, Real.norm_eq_abs]

lemma ne_of_ai {M Z G : Pt} (h : AffineIndependent ℝ ![M, Z, G]) : Z ≠ M ∧ G ≠ M := by
  constructor
  · have := h.injective.ne (show (1 : Fin 3) ≠ 0 by decide); simpa using this
  · have := h.injective.ne (show (2 : Fin 3) ≠ 0 by decide); simpa using this

lemma rat_lt {M Z G : Pt} {k l : ℝ} (hZ : Z ≠ M) (hG : G ≠ M) (h : |k - 1| < |l - 1|) :
    rat M Z G k l < dist Z M / dist M G := by
  unfold rat; rw [dist_pt, dist_pt, dist_comm M G]
  have hz : 0 < dist Z M := dist_pos.2 hZ
  have hg : 0 < dist G M := dist_pos.2 hG
  have hl : 0 < |l - 1| := lt_of_le_of_lt (abs_nonneg _) h
  rw [div_lt_div_iff₀ (by positivity) hg]
  nlinarith [mul_pos (mul_pos hz hg) (sub_pos.2 h)]

lemma rat_gt {M Z G : Pt} {k l : ℝ} (hZ : Z ≠ M) (hG : G ≠ M) (h : |l - 1| < |k - 1|) (hl1 : l ≠ 1) :
    dist Z M / dist M G < rat M Z G k l := by
  unfold rat; rw [dist_pt, dist_pt, dist_comm M G]
  have hz : 0 < dist Z M := dist_pos.2 hZ
  have hg : 0 < dist G M := dist_pos.2 hG
  have hl : 0 < |l - 1| := abs_pos.2 (sub_ne_zero.2 hl1)
  rw [div_lt_div_iff₀ hg (by positivity)]
  nlinarith [mul_pos (mul_pos hz hg) (sub_pos.2 h)]

end Hb

open Hb

/-- apollonius-cutting-off-of-a-ratio-ii-10-4 (Lib. II, Loc. 10, Cas. 4). "Let now HP be drawn according to the
fourth case, cutting off a given ratio AZ to BΓ … the line HP is given in position, being resolved in the same way as
the preceding. It is determined thus: … the problem can be composed if the given ratio is less than ZM to MΓ. It is
composed thus: let the given ratio be P to N, less than MZ to MΓ … the line HAP solves the problem." Stated by its
parts: the analysis, the determination (every line of the case cuts off a ratio less than `ZM : MΓ`) and the
composition. -/
def c26 : Prop := Given L10 fun S M Z G H a b r =>
  analysis S M Z G H (r10c4 a b) r ∧
  (∀ k l, r10c4 a b k l → thru M Z G H k l → rat M Z G k l < dist Z M / dist M G) ∧
  (r < dist Z M / dist M G → solves S M Z G H (r10c4 a b) r)

/-- apollonius-cutting-off-of-a-ratio-ii-10-4d (Lib. II, Loc. 10, Cas. 4). "It is determined thus: … join HM and
produce it to B; it is manifest that the problem can be composed if the given ratio is less than ZM to MΓ." -/
def c27 : Prop := Every L10 r10c4 fun M Z G k l => rat M Z G k l < dist Z M / dist M G

/-- apollonius-cutting-off-of-a-ratio-ii-10-5 (Lib. II, Loc. 10, Cas. 5). "Let now AB be drawn according to the
fifth case, cutting off a given ratio ZA to ΓB. Since the ratio ZA to ΘO is given, and also ΘO to ΓB, the line HB
is given in position. For it is resolved by the fourth case of the sixth locus, which case has limits." -/
def c28 : Prop := Given L10 fun S M Z G H a b r =>
  analysis S M Z G H (r10c5 a b) r ∧ limited M Z G H (r10c5 a b)

/-- apollonius-cutting-off-of-a-ratio-ii-10-5max (Lib. II, Loc. 10, Cas. 5). "Take ΘB a mean proportional between EΘ
and ΘΓ, and join HB: it will cut off a ratio greater than any other line through H meeting the whole ZA … It is
manifest that the problem can be composed in two ways, by lines drawn on either side of HB." Here `Θ`, `E`, `B` have
parameters `θ`, `b`, `lB` on `MΓ`, with `B` beyond `Θ` from `Γ`. -/
def c29 : Prop := Given L10 fun S M Z G H a b r =>
  ∀ lB : ℝ, lB < th a b →
    dist (pt M G (th a b)) (pt M G lB) ^ 2 =
      dist (pt M G (th a b)) (pt M G b) * dist (pt M G (th a b)) G →
    ∃ kB, r10c5 a b kB lB ∧ thru M Z G H kB lB ∧
      (∀ k l, r10c5 a b k l → thru M Z G H k l → l ≠ lB → rat M Z G k l < rat M Z G kB lB) ∧
      (r < rat M Z G kB lB → ∃ k₁ l₁ k₂ l₂, l₁ < lB ∧ lB < l₂ ∧
        sol S M Z G H (r10c5 a b) r k₁ l₁ ∧ sol S M Z G H (r10c5 a b) r k₂ l₂)

/-- apollonius-cutting-off-of-a-ratio-ii-11-1 (Lib. II, Loc. 11, Cas. 1). "Let the line AB be drawn according to the
first case, cutting off a given ratio BZ to ΓA … The line AB is given in position by the first case of the third
locus, which has a determination. For the ratio to be composed must be less than the ratio ΔZ to EΓ." (OCR
"a z ad B r"; `Δ` is the foot on `MZ` of the parallel through `H` to `MΓ`, `E` that on `MΓ` of the parallel to
`MZ`, as in the bound `ZA : EΓ` of the next case.) The analysis and the determination: every line of the case cuts
off a ratio less than `ZΔ : EΓ`. -/
def c30 : Prop := Given L11 fun S M Z G H a b r =>
  analysis S M Z G H (r11c1 a b) r ∧
  (∀ k l, r11c1 a b k l → thru M Z G H k l → rat M Z G k l < dist Z (pt M Z a) / dist (pt M G b) G)

/-- apollonius-cutting-off-of-a-ratio-ii-11-1d (Lib. II, Loc. 11, Cas. 1). "For the ratio to be composed must be less
than the ratio ΔZ to EΓ." (OCR "a z ad B r".) Every line of the first case through `H` cuts off a ratio less than
`ZΔ : EΓ`, `Δ` and `E` being the feet of the parallels through `H` on `MZ` and on `MΓ`. -/
def c31 : Prop :=
  ∀ (M Z G H : Pt) (a b : ℝ), Setup M Z G H a b → L11 a b → ∀ k l, r11c1 a b k l → thru M Z G H k l →
    rat M Z G k l < dist Z (pt M Z a) / dist (pt M G b) G

/-- apollonius-cutting-off-of-a-ratio-ii-11-2 (Lib. II, Loc. 11, Cas. 2). "… therefore the given ratio must be
greater than ZA to EΓ. The problem is composed thus: let the given ratio be P to N, greater than ZA to EΓ … it is
clear that AΘB satisfies the problem." `A` is the foot on `MZ` of the parallel through `H` to `MΓ`, `E` that on
`MΓ` of the parallel to `MZ`. -/
def c32 : Prop := Given L11 fun S M Z G H a b r =>
  (∀ k l, r11c2 a b k l → thru M Z G H k l →
      dist Z (pt M Z a) / dist (pt M G b) G < rat M Z G k l) ∧
  (dist Z (pt M Z a) / dist (pt M G b) G < r → solves S M Z G H (r11c2 a b) r)

/-- apollonius-cutting-off-of-a-ratio-ii-11-3 (Lib. II, Loc. 11, Cas. 3). "Let AH be drawn according to the third
case, cutting off a given ratio AZ to ΓB … the line AB is given in position by the third case of the third locus. The
determination is manifest: the ratio to be composed must be greater than ZM to MΓ … Thus the problem is composed …
it is evident that BHΘA solves the problem." -/
def c33 : Prop := Given L11 fun S M Z G H a b r =>
  analysis S M Z G H (r11c3 a b) r ∧
  (∀ k l, r11c3 a b k l → thru M Z G H k l → dist Z M / dist M G < rat M Z G k l) ∧
  (dist Z M / dist M G < r → solves S M Z G H (r11c3 a b) r)

/-- apollonius-cutting-off-of-a-ratio-ii-11-3d (Lib. II, Loc. 11, Cas. 3). "The determination is manifest: the ratio
to be composed must be greater than ZM to MΓ, since the ratio AZ to BΓ is evidently greater than ZM to MΓ." -/
def c34 : Prop := Every L11 r11c3 fun M Z G k l => dist Z M / dist M G < rat M Z G k l

/-- apollonius-cutting-off-of-a-ratio-ii-11-4 (Lib. II, Loc. 11, Cas. 4). "Let ΛHB be drawn according to the fourth
case, cutting off a given ratio ΘZ to ΓA … AB is given in position. The given ratio must be less than ZM to MΓ …
Thus the problem is composed … it is manifest that AΘB solves the problem." -/
def c35 : Prop := Given L11 fun S M Z G H a b r =>
  analysis S M Z G H (r11c4 a b) r ∧
  (∀ k l, r11c4 a b k l → thru M Z G H k l → rat M Z G k l < dist Z M / dist M G) ∧
  (r < dist Z M / dist M G → solves S M Z G H (r11c4 a b) r)

/-- apollonius-cutting-off-of-a-ratio-ii-11-4d (Lib. II, Loc. 11, Cas. 4). "The given ratio for the composition must
be less than ZM to MΓ, by what has been shown." -/
def c36 : Prop := Every L11 r11c4 fun M Z G k l => rat M Z G k l < dist Z M / dist M G

/-- apollonius-cutting-off-of-a-ratio-ii-12-1 (Lib. II, Loc. 12, Cas. 1). "Let now the line through Z and H meet MΓ
beyond Γ, as ZHΘ; lines can be drawn through H in five cases. Let HB be drawn in the form of the first case, cutting
off a given ratio KZ to BΓ … AB is given in position by the first case of the sixth locus. The ratio to be composed
must be less than ZM to MΓ, since KZ is less than ZM and ΓB greater than ΓM. It is composed thus … this line solves
the problem." -/
def c37 : Prop := Given L12 fun S M Z G H a b r =>
  analysis S M Z G H (r12c1 a b) r ∧
  (∀ k l, r12c1 a b k l → thru M Z G H k l →
    dist (pt M Z k) Z < dist Z M ∧ dist G M < dist (pt M G l) G ∧
      rat M Z G k l < dist Z M / dist M G) ∧
  (r < dist Z M / dist M G → solves S M Z G H (r12c1 a b) r)

/-- apollonius-cutting-off-of-a-ratio-ii-12-1d (Lib. II, Loc. 12, Cas. 1). "It is plain that the ratio to be composed
must be less than ZM to MΓ, since KZ is less than ZM and ΓB greater than ΓM." -/
def c38 : Prop := Every L12 r12c1 fun M Z G k l =>
  dist (pt M Z k) Z < dist Z M ∧ dist G M < dist (pt M G l) G ∧ rat M Z G k l < dist Z M / dist M G

/-- apollonius-cutting-off-of-a-ratio-ii-12-2 (Lib. II, Loc. 12, Cas. 2). "Let HB be drawn according to the second
case, cutting off a given ratio ZB to ΓK … AB is given in position by the same case as the preceding. The ratio to be
composed must be greater than ZM to MΓ. The problem is composed … altogether as in the preceding case." -/
def c39 : Prop := Given L12 fun S M Z G H a b r =>
  analysis S M Z G H (r12c2 a b) r ∧
  (∀ k l, r12c2 a b k l → thru M Z G H k l → dist Z M / dist M G < rat M Z G k l) ∧
  (dist Z M / dist M G < r → solves S M Z G H (r12c2 a b) r)

/-- apollonius-cutting-off-of-a-ratio-ii-12-2d (Lib. II, Loc. 12, Cas. 2). "The ratio to be composed must be greater
than ZM to MΓ." -/
def c40 : Prop := Every L12 r12c2 fun M Z G k l => dist Z M / dist M G < rat M Z G k l

/-- apollonius-cutting-off-of-a-ratio-ii-12-3 (Lib. II, Loc. 12, Cas. 3). "Let HB be drawn according to the third
case, cutting off a given ratio ZB to KΓ … the line AB is given in position by the resolution of the second case of
the sixth locus, which has a diorism." -/
def c41 : Prop := Given L12 fun S M Z G H a b r =>
  analysis S M Z G H (r12c3 a b) r ∧ limited M Z G H (r12c3 a b)

/-- apollonius-cutting-off-of-a-ratio-ii-12-3min (Lib. II, Loc. 12, Cas. 3). "Take ΘK a mean proportional between ΘE
and ΘΓ, and join HK … It is plain that the line BK cuts off a ratio ZB to KΓ less than any other line meeting EΓ.
The problem is to be composed by the prescription of these limits, and in two ways, on either side of BK." `K` has
parameter `lK` on `MΓ`, between `Θ` and `Γ`'s side (`lK < θ`). -/
def c42 : Prop := Given L12 fun S M Z G H a b r =>
  ∀ lK : ℝ, lK < th a b →
    dist (pt M G (th a b)) (pt M G lK) ^ 2 =
      dist (pt M G (th a b)) (pt M G b) * dist (pt M G (th a b)) G →
    ∃ kK, r12c3 a b kK lK ∧ thru M Z G H kK lK ∧
      (∀ k l, r12c3 a b k l → thru M Z G H k l → l ≠ lK → rat M Z G kK lK < rat M Z G k l) ∧
      (rat M Z G kK lK < r → ∃ k₁ l₁ k₂ l₂, l₁ < lK ∧ lK < l₂ ∧
        sol S M Z G H (r12c3 a b) r k₁ l₁ ∧ sol S M Z G H (r12c3 a b) r k₂ l₂)

/-- apollonius-cutting-off-of-a-ratio-ii-12-4 (Lib. II, Loc. 12, Cas. 4). "Let AB be drawn in the fourth way,
cutting off a given ratio ZB to KΓ … AB is given in position by the rules of the third case of the sixth locus, which
has no determination. The composition is manifest from what has been described." -/
def c43 : Prop := Given L12 fun S M Z G H a b r =>
  analysis S M Z G H (r12c4 a b) r ∧ solves S M Z G H (r12c4 a b) r

/-- apollonius-cutting-off-of-a-ratio-ii-12-5 (Lib. II, Loc. 12, Cas. 5). "Let AB be drawn according to the fifth
way, cutting off a given ratio BZ to ΛΓ … AB is given in position by the precepts of the fourth case of the sixth
locus, which has limits." -/
def c44 : Prop := Given L12 fun S M Z G H a b r =>
  analysis S M Z G H (r12c5 a b) r ∧ limited M Z G H (r12c5 a b)

/-- apollonius-cutting-off-of-a-ratio-ii-12-5max (Lib. II, Loc. 12, Cas. 5). "Take ΘΔ a mean proportional between ΘE
and ΘΓ and join HΔ … the line AB cuts off a ratio BZ to ΛΓ greater than any other line through H meeting the whole
ΓΔ. The composition is evident, and can be done in two ways, on either side of AB." `Δ` has parameter `lD > θ`. -/
def c45 : Prop := Given L12 fun S M Z G H a b r =>
  ∀ lD : ℝ, th a b < lD →
    dist (pt M G (th a b)) (pt M G lD) ^ 2 =
      dist (pt M G (th a b)) (pt M G b) * dist (pt M G (th a b)) G →
    ∃ kD, r12c5 a b kD lD ∧ thru M Z G H kD lD ∧
      (∀ k l, r12c5 a b k l → thru M Z G H k l → l ≠ lD → rat M Z G k l < rat M Z G kD lD) ∧
      (r < rat M Z G kD lD → ∃ k₁ l₁ k₂ l₂, l₁ < lD ∧ lD < l₂ ∧
        sol S M Z G H (r12c5 a b) r k₁ l₁ ∧ sol S M Z G H (r12c5 a b) r k₂ l₂)

/-- apollonius-cutting-off-of-a-ratio-ii-13-1 (Lib. II, Loc. 13, Cas. 1). "Let the line through H, Z produced fall
short of Γ … Let lines AB be drawn in the manner of the first, second and third cases … they are given in position:
in the first case by the first case of the fourth locus … Nor do they have limits. The composition is manifest."
First case: `K` beyond `Z`, `Λ` between `E` and `Θ`. -/
def c46 : Prop := Given L13 fun S M Z G H a b r =>
  analysis S M Z G H (r13c1 a b) r ∧ solves S M Z G H (r13c1 a b) r

/-- apollonius-cutting-off-of-a-ratio-ii-13-2 (Lib. II, Loc. 13, Cas. 2). As `c46`, second case ("in the second, by
the second of the same … nor do they have limits"). -/
def c47 : Prop := Given L13 fun S M Z G H a b r =>
  analysis S M Z G H (r13c2 a b) r ∧ solves S M Z G H (r13c2 a b) r

/-- apollonius-cutting-off-of-a-ratio-ii-13-3 (Lib. II, Loc. 13, Cas. 3). As `c46`, third case ("and in the third by
the third … nor do they have limits"): `Λ` beyond `Γ`, `K` between the foot `A` and the line `HΓ`. -/
def c48 : Prop := Given L13 fun S M Z G H a b r =>
  analysis S M Z G H (r13c3 a b) r ∧ solves S M Z G H (r13c3 a b) r

/-- apollonius-cutting-off-of-a-ratio-ii-13-4 (Lib. II, Loc. 13, Cas. 4). "Let HB be drawn according to the fourth
case, cutting off a given ratio ZB to ΓK … AB is given in position by the fourth case of the fourth locus. It is plain
that the ratio to be composed must be greater than ZM to MΓ. The problem is composed thus … the line AB solves the
problem." -/
def c49 : Prop := Given L13 fun S M Z G H a b r =>
  analysis S M Z G H (r13c4 a b) r ∧
  (∀ k l, r13c4 a b k l → thru M Z G H k l → dist Z M / dist M G < rat M Z G k l) ∧
  (dist Z M / dist M G < r → solves S M Z G H (r13c4 a b) r)

/-- apollonius-cutting-off-of-a-ratio-ii-13-4d (Lib. II, Loc. 13, Cas. 4). "It is plain that the ratio to be composed
must be greater than ZM to MΓ." -/
def c50 : Prop := Every L13 r13c4 fun M Z G k l => dist Z M / dist M G < rat M Z G k l

private lemma li_setup {M Z G H : Pt} {a b : ℝ} (h : Setup M Z G H a b) :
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

/-- A line through `H` meeting `MZ` at `k` and `MΓ` at `l`: `a / k + b / l = 1`. -/
private lemma thru_eq {M Z G H : Pt} {a b k l : ℝ} (h : Setup M Z G H a b) (hT : thru M Z G H k l) :
    a * l + b * k = k * l := by
  obtain ⟨-, hm⟩ := hT
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hm
  obtain ⟨c, hc⟩ := hm
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h.2] at hc
  unfold pt at hc
  have e : (c * l - b) • (G - M) + ((1 - c) * k - a) • (Z - M) =
      c • (M + l • (G - M) - (M + k • (Z - M))) + (M + k • (Z - M)) - (M + a • (Z - M) + b • (G - M)) := by
    module
  rw [hc, sub_self] at e
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (li_setup h) _ _ e
  linear_combination (-k) * h1 + (-l) * h2

theorem c31_true : c31 := by
  intro M Z G H a b hS hL k l hR hT
  obtain ⟨hZ, hG⟩ := ne_of_ai hS.1
  obtain ⟨ha, hb, hab⟩ := hL
  obtain ⟨h1, h2, h3⟩ := hR
  have heq := thru_eq hS hT
  obtain rfl : b = 1 - a := by linarith
  have hz : 0 < dist Z M := dist_pos.2 hZ
  have hg : 0 < dist G M := dist_pos.2 hG
  have key : a * (1 - k) < (1 - a) * (l - 1) := by
    have e : (1 - a) * (l - 1) - a * (1 - k) = (l - 1) * (1 - k) := by
      linear_combination (l + k - 1) * hab - heq
    nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 h2)]
  unfold rat
  rw [dist_comm Z (pt M Z a), dist_pt, dist_pt, dist_pt, dist_pt, abs_of_neg (by linarith : k - 1 < 0),
    abs_of_pos (by linarith : 0 < l - 1), abs_of_neg (by linarith : a - 1 < 0),
    abs_of_neg (by linarith : 1 - a - 1 < 0),
    div_lt_div_iff₀ (mul_pos (by linarith) hg) (mul_pos (by linarith) hg)]
  nlinarith [mul_lt_mul_of_pos_right key (mul_pos hz hg)]

theorem c27_true : c27 := by
  intro M Z G H a b k l hS _ hR _
  obtain ⟨hZ, hG⟩ := ne_of_ai hS.1
  obtain ⟨h1, h2, h3⟩ := hR
  apply rat_lt hZ hG
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith

theorem c34_true : c34 := by
  intro M Z G H a b k l hS hL hR _
  obtain ⟨hZ, hG⟩ := ne_of_ai hS.1
  obtain ⟨ha, hb, hab⟩ := hL
  obtain ⟨h1, h2, h3⟩ := hR
  apply rat_gt hZ hG _ (by intro h; linarith)
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith

theorem c36_true : c36 := by
  intro M Z G H a b k l hS hL hR _
  obtain ⟨hZ, hG⟩ := ne_of_ai hS.1
  obtain ⟨ha, hb, hab⟩ := hL
  obtain ⟨h1, h2, h3⟩ := hR
  apply rat_lt hZ hG
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith

theorem c38_true : c38 := by
  intro M Z G H a b k l hS hL hR _
  obtain ⟨hZ, hG⟩ := ne_of_ai hS.1
  obtain ⟨ha, hb, hab⟩ := hL
  obtain ⟨h1, h2, h3⟩ := hR
  have hz : 0 < dist Z M := dist_pos.2 hZ
  have hg : 0 < dist G M := dist_pos.2 hG
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_pt, abs_of_neg (by linarith)]; nlinarith
  · rw [dist_pt, abs_of_neg (by linarith)]; nlinarith
  · apply rat_lt hZ hG
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith

theorem c40_true : c40 := by
  intro M Z G H a b k l hS hL hR _
  obtain ⟨hZ, hG⟩ := ne_of_ai hS.1
  obtain ⟨ha, hb, hab⟩ := hL
  obtain ⟨h1, h2, h3⟩ := hR
  apply rat_gt hZ hG _ (by intro h; linarith)
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith

theorem c50_true : c50 := by
  intro M Z G H a b k l hS hL hR _
  obtain ⟨hZ, hG⟩ := ne_of_ai hS.1
  obtain ⟨ha, hb, hab⟩ := hL
  obtain ⟨h1, h2, h3⟩ := hR
  apply rat_gt hZ hG _ (by intro h; linarith)
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith

end OldestOpen.Listed.r4u04
