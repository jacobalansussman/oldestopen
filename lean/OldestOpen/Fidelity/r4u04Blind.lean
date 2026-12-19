import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r4u04, independent statements (blind)

Apollonius, *De sectione rationis* Book II (Halley 1706), Loci 7–13.

Setting (Book II): two straight lines given in position meet at `M`; the point `Γ` is taken on the first, `Z` on
the second, and `H` is the given point. A line through `H` meets the first line at `X` and the second at `Y`, and
it must cut off segments `ΓX`, `ZY` in a given ratio.

Conventions not fixed by the rules:
* The lines are `M + t • u` (first, through `Γ`) and `M + t • v` (second, through `Z`) with `u, v` linearly
  independent; `Γ = M + g • u`, `Z = M + z • v`, `H = M + a • u + b • v`. Taking `g, z > 0` (and the angle
  containing `H` as the one with `a, b > 0`) loses no generality, since `u, v` are arbitrary. A point on the
  first line is named by its parameter `x` (`P x`), on the second by `y` (`Q y`). The positional "modes" of the
  cases (which side of `M`, `Γ`, `Z`, the feet of the parallels, a point falls) are stated as inequalities on
  these parameters.
* The feet of the parallels through `H`: `E = P a` on the first line, `Δ = Q b` on the second.
  Locus 7: `Γ, Z` are these feet. Locus 8: the parallel to the second line falls on `Γ`, the other falls
  between `M` and `Z`. Locus 9: same, the other falls beyond `Z`. Locus 10: both beyond `Γ`, `Z`. Loci 11–13:
  both short of `Γ`, `Z`, and the line `ZH` meets the first line at `Γ` (11), beyond `Γ` (12), short of `Γ` (13).
* "A line through `H` meeting the two lines at `X`, `Y`": `X ≠ Y` and `H, X, Y` collinear (`Cfg.Through`).
* The given ratio is `dist N₁ N₂ / dist O₁ O₂` (two given straight lines); the data for constructibility are
  `M, Γ, Z, H, N₁, N₂, O₁, O₂`.
* Each case is stated by its parts that the cited lines contain: the analysis ("the point is given": every
  solution in that mode is constructible from the data), the diorism (every line in that mode cuts a ratio on
  the stated side of the bound), the composition (for every ratio meeting the condition a solution exists, with
  constructible points), and uniqueness where the text says "only".
* The order of the ratio follows the text: Loci 7–9 `ΓX : ZY`, Loci 10–13 `ZY : ΓX`.
* c31/c30: the bound is read "ΔZ : EΓ" (OCR "AZ ad BΓ"), as the bound of the next case (c32) names it.
* c46–c48: Locus 13, cases 1–3 (all three with no limits) are taken in the order in which `X` moves out from
  `E`: between `E` and `Θ`, between `Θ` and `Γ`, beyond `Γ` (as the cases of Locus 12 are ordered).
* c06: "not always possible": for every configuration some ratio admits no line in that mode.
-/

noncomputable section

namespace OldestOpen.Listed.r4u04.Blind

open OldestOpen.Euclid

/-- A configuration of Book II. -/
structure Cfg where
  M : Pt
  u : Pt
  v : Pt
  indep : LinearIndependent ℝ ![u, v]
  g : ℝ
  z : ℝ
  a : ℝ
  b : ℝ

namespace Cfg

variable (c : Cfg)

/-- Point of the first line. -/
def P (t : ℝ) : Pt := c.M + t • c.u
/-- Point of the second line. -/
def Q (t : ℝ) : Pt := c.M + t • c.v
/-- `Γ`. -/
def Gm : Pt := c.P c.g
/-- `Z`. -/
def Zp : Pt := c.Q c.z
/-- `H`. -/
def Hp : Pt := c.M + c.a • c.u + c.b • c.v

/-- The line through `H` meeting the first line at `P x` and the second at `Q y`. -/
def Through (x y : ℝ) : Prop :=
  (x ≠ 0 ∨ y ≠ 0) ∧ Collinear ℝ ({c.Hp, c.P x, c.Q y} : Set Pt)

/-- Ratio `ΓX : ZY`. -/
def rGZ (x y : ℝ) : ℝ := dist c.Gm (c.P x) / dist c.Zp (c.Q y)
/-- Ratio `ZY : ΓX`. -/
def rZG (x y : ℝ) : ℝ := dist c.Zp (c.Q y) / dist c.Gm (c.P x)

/-- `ΓM : MZ`. -/
def bGZ : ℝ := dist c.Gm c.M / dist c.M c.Zp
/-- `ZM : MΓ`. -/
def bZG : ℝ := dist c.Zp c.M / dist c.M c.Gm

/-- The given things. -/
def data (N₁ N₂ O₁ O₂ : Pt) : Set Pt := {c.M, c.Gm, c.Zp, c.Hp, N₁, N₂, O₁, O₂}

/-- Both cut points constructible from the data. -/
def Cons (N₁ N₂ O₁ O₂ : Pt) (x y : ℝ) : Prop :=
  Constructible (c.data N₁ N₂ O₁ O₂) (c.P x) ∧ Constructible (c.data N₁ N₂ O₁ O₂) (c.Q y)

end Cfg

/-- Modes, ratios, conditions. -/
abbrev Mode := Cfg → ℝ → ℝ → Prop
abbrev Rat := Cfg → ℝ → ℝ → ℝ
abbrev Cond := Cfg → ℝ → Prop

/-- `(x, y)` is a line through `H` in the mode cutting ratio `r`. -/
def Sol (m : Mode) (q : Rat) (c : Cfg) (r x y : ℝ) : Prop :=
  m c x y ∧ c.Through x y ∧ q c x y = r

/-- Analysis: every solution in the mode has constructible points. -/
def Analysis (L : Cfg → Prop) (m : Mode) (q : Rat) : Prop :=
  ∀ c, L c → ∀ N₁ N₂ O₁ O₂ : Pt, N₁ ≠ N₂ → O₁ ≠ O₂ → ∀ x y,
    Sol m q c (dist N₁ N₂ / dist O₁ O₂) x y → c.Cons N₁ N₂ O₁ O₂ x y

/-- Diorism: every line in the mode cuts a ratio satisfying the condition. -/
def Necessary (L : Cfg → Prop) (m : Mode) (q : Rat) (k : Cond) : Prop :=
  ∀ c, L c → ∀ x y, m c x y → c.Through x y → k c (q c x y)

/-- Composition: every ratio meeting the condition is cut by a constructible line in the mode. -/
def Compose (L : Cfg → Prop) (m : Mode) (q : Rat) (k : Cond) : Prop :=
  ∀ c, L c → ∀ N₁ N₂ O₁ O₂ : Pt, N₁ ≠ N₂ → O₁ ≠ O₂ → k c (dist N₁ N₂ / dist O₁ O₂) →
    ∃ x y, Sol m q c (dist N₁ N₂ / dist O₁ O₂) x y ∧ c.Cons N₁ N₂ O₁ O₂ x y

/-- Only one line in the mode cuts a ratio meeting the condition. -/
def Unique (L : Cfg → Prop) (m : Mode) (q : Rat) (k : Cond) : Prop :=
  ∀ c, L c → ∀ r, k c r → ∀ x y x' y', Sol m q c r x y → Sol m q c r x' y' → x = x' ∧ y = y'

/-- Composition in two ways, the two solutions separated as `s₁`, `s₂` say. -/
def ComposeTwo (c : Cfg) (m : Mode) (q : Rat) (N₁ N₂ O₁ O₂ : Pt) (s₁ s₂ : ℝ → ℝ → Prop) : Prop :=
  ∃ x y x' y', Sol m q c (dist N₁ N₂ / dist O₁ O₂) x y ∧ c.Cons N₁ N₂ O₁ O₂ x y ∧ s₁ x y ∧
    Sol m q c (dist N₁ N₂ / dist O₁ O₂) x' y' ∧ c.Cons N₁ N₂ O₁ O₂ x' y' ∧ s₂ x' y'

def any : Cond := fun _ _ => True
def ltGZ : Cond := fun c r => r < c.bGZ
def gtGZ : Cond := fun c r => c.bGZ < r
def ltZG : Cond := fun c r => r < c.bZG
def gtZG : Cond := fun c r => c.bZG < r

/-! ## Locus 7 -/

def L7 (c : Cfg) : Prop := 0 < c.g ∧ 0 < c.z ∧ c.a = c.g ∧ c.b = c.z
def L7m2 : Mode := fun c x y => 0 < x ∧ x < c.g ∧ y < 0
def L7m3 : Mode := fun c x y => x < 0 ∧ 0 < y ∧ y < c.z

def c01 : Prop := Necessary L7 L7m2 Cfg.rGZ ltGZ
def c02 : Prop :=
  Analysis L7 L7m3 Cfg.rGZ ∧ Necessary L7 L7m3 Cfg.rGZ gtGZ ∧ Compose L7 L7m3 Cfg.rGZ gtGZ ∧
    Unique L7 L7m3 Cfg.rGZ gtGZ
def c03 : Prop := Necessary L7 L7m3 Cfg.rGZ gtGZ

/-! ## Locus 8 -/

def L8 (c : Cfg) : Prop := 0 < c.g ∧ c.a = c.g ∧ 0 < c.b ∧ c.b < c.z
def L8m1 : Mode := fun c x y => c.g < x ∧ c.z < y
def L8m2 : Mode := fun c x y => c.g < x ∧ c.b < y ∧ y < c.z
def L8m3 : Mode := fun c x y => 0 < x ∧ x < c.g ∧ y < 0
def L8m4 : Mode := fun c x y => x < 0 ∧ 0 < y ∧ y < c.b

def c04 : Prop := Analysis L8 L8m1 Cfg.rGZ ∧ Compose L8 L8m1 Cfg.rGZ any
def c05 : Prop := Analysis L8 L8m2 Cfg.rGZ
def c06 : Prop := ∀ c, L8 c → ∃ r : ℝ, 0 < r ∧ ¬ ∃ x y, Sol L8m2 Cfg.rGZ c r x y
/-- `Θ` the midpoint of `ΔZ`; `HΘ` meets the first line at `E = P e`. -/
def c07 : Prop :=
  ∀ c, L8 c → ∀ e, c.Through e ((c.b + c.z) / 2) → ∀ x y, L8m2 c x y → c.Through x y →
    y ≠ (c.b + c.z) / 2 → c.rGZ e ((c.b + c.z) / 2) < c.rGZ x y
def c08 : Prop :=
  ∀ c, L8 c → ∀ e, c.Through e ((c.b + c.z) / 2) →
    (∀ x y, Sol L8m2 Cfg.rGZ c (c.rGZ e ((c.b + c.z) / 2)) x y → x = e ∧ y = (c.b + c.z) / 2) ∧
    (∀ r, r < c.rGZ e ((c.b + c.z) / 2) → ¬ ∃ x y, Sol L8m2 Cfg.rGZ c r x y) ∧
    (∀ N₁ N₂ O₁ O₂ : Pt, N₁ ≠ N₂ → O₁ ≠ O₂ → c.rGZ e ((c.b + c.z) / 2) < dist N₁ N₂ / dist O₁ O₂ →
      ∃ x y x' y', Sol L8m2 Cfg.rGZ c (dist N₁ N₂ / dist O₁ O₂) x y ∧ c.Cons N₁ N₂ O₁ O₂ x y ∧
        Sol L8m2 Cfg.rGZ c (dist N₁ N₂ / dist O₁ O₂) x' y' ∧ c.Cons N₁ N₂ O₁ O₂ x' y' ∧ y ≠ y')
def c09 : Prop :=
  Analysis L8 L8m3 Cfg.rGZ ∧ Necessary L8 L8m3 Cfg.rGZ ltGZ ∧ Compose L8 L8m3 Cfg.rGZ ltGZ
def c10 : Prop := Necessary L8 L8m3 Cfg.rGZ ltGZ
def c11 : Prop :=
  Analysis L8 L8m4 Cfg.rGZ ∧ Necessary L8 L8m4 Cfg.rGZ gtGZ ∧ Compose L8 L8m4 Cfg.rGZ gtGZ
def c12 : Prop := Necessary L8 L8m4 Cfg.rGZ gtGZ

/-! ## Locus 9 -/

def L9 (c : Cfg) : Prop := 0 < c.g ∧ c.a = c.g ∧ 0 < c.z ∧ c.z < c.b
def L9m1 : Mode := fun c x y => c.g < x ∧ c.b < y
def L9m2 : Mode := fun c x y => 0 < x ∧ x < c.g ∧ y < 0
def L9m3 : Mode := fun c x y => x < 0 ∧ 0 < y ∧ y < c.z
def L9m4 : Mode := fun c x y => x < 0 ∧ c.z < y ∧ y < c.b

def c13 : Prop := Analysis L9 L9m1 Cfg.rGZ ∧ Compose L9 L9m1 Cfg.rGZ any
def c14 : Prop :=
  Analysis L9 L9m2 Cfg.rGZ ∧ Necessary L9 L9m2 Cfg.rGZ ltGZ ∧ Compose L9 L9m2 Cfg.rGZ ltGZ
def c15 : Prop := Necessary L9 L9m2 Cfg.rGZ ltGZ
def c16 : Prop :=
  Analysis L9 L9m3 Cfg.rGZ ∧ Necessary L9 L9m3 Cfg.rGZ gtGZ ∧ Compose L9 L9m3 Cfg.rGZ gtGZ
def c17 : Prop := Necessary L9 L9m3 Cfg.rGZ gtGZ
def c18 : Prop := Analysis L9 L9m4 Cfg.rGZ
/-- `B` the midpoint of `ZΔ`; `HB` meets the first line at `A = P e`. Least ratio, and composition in two
ways for a greater ratio, the lines meeting `BZ` and `BΔ`. -/
def c19 : Prop :=
  ∀ c, L9 c → ∀ e, c.Through e ((c.z + c.b) / 2) →
    (∀ x y, L9m4 c x y → c.Through x y → y ≠ (c.z + c.b) / 2 →
      c.rGZ e ((c.z + c.b) / 2) < c.rGZ x y) ∧
    (∀ N₁ N₂ O₁ O₂ : Pt, N₁ ≠ N₂ → O₁ ≠ O₂ → c.rGZ e ((c.z + c.b) / 2) < dist N₁ N₂ / dist O₁ O₂ →
      ComposeTwo c L9m4 Cfg.rGZ N₁ N₂ O₁ O₂ (fun _ y => y < (c.z + c.b) / 2)
        (fun _ y => (c.z + c.b) / 2 < y))

/-! ## Locus 10 -/

def L10 (c : Cfg) : Prop := 0 < c.g ∧ c.g < c.a ∧ 0 < c.z ∧ c.z < c.b
def L10m1 : Mode := fun c x y => c.a < x ∧ c.b < y
def L10m2 : Mode := fun c x y => c.g < x ∧ x < c.a ∧ y < 0
def L10m3 : Mode := fun c x y => 0 < x ∧ x < c.g ∧ y < 0
def L10m4 : Mode := fun c x y => x < 0 ∧ 0 < y ∧ y < c.z
def L10m5 : Mode := fun c x y => x < 0 ∧ c.z < y ∧ y < c.b

def c20 : Prop := Analysis L10 L10m1 Cfg.rZG ∧ Compose L10 L10m1 Cfg.rZG any
def c21 : Prop := Analysis L10 L10m2 Cfg.rZG
/-- `Θ = P θ` where `ZH` meets the first line; `ΘΔ` (`Δ = P d` between `Γ` and `E`) a mean proportional
between `ΘE` and `ΘΓ`; `HΔ` meets the second line at `Q yd`. -/
def c22 : Prop :=
  ∀ c, L10 c → ∀ θ, Collinear ℝ ({c.Zp, c.Hp, c.P θ} : Set Pt) → ∀ d, c.g < d → d < c.a →
    dist (c.P θ) (c.P d) ^ 2 = dist (c.P θ) (c.P c.a) * dist (c.P θ) c.Gm → ∀ yd, c.Through d yd →
    ∀ x y, L10m2 c x y → c.Through x y → x ≠ d → c.rZG d yd < c.rZG x y
def c23 : Prop :=
  ∀ c, L10 c → ∀ θ, Collinear ℝ ({c.Zp, c.Hp, c.P θ} : Set Pt) → ∀ d, c.g < d → d < c.a →
    dist (c.P θ) (c.P d) ^ 2 = dist (c.P θ) (c.P c.a) * dist (c.P θ) c.Gm → ∀ yd, c.Through d yd →
    (∀ x y, Sol L10m2 Cfg.rZG c (c.rZG d yd) x y → x = d ∧ y = yd) ∧
    (∀ r, r < c.rZG d yd → ¬ ∃ x y, Sol L10m2 Cfg.rZG c r x y) ∧
    (∀ N₁ N₂ O₁ O₂ : Pt, N₁ ≠ N₂ → O₁ ≠ O₂ → c.rZG d yd < dist N₁ N₂ / dist O₁ O₂ →
      ComposeTwo c L10m2 Cfg.rZG N₁ N₂ O₁ O₂ (fun x _ => d < x) (fun x _ => x < d))
def c24 : Prop :=
  Analysis L10 L10m3 Cfg.rZG ∧ Necessary L10 L10m3 Cfg.rZG gtZG ∧ Compose L10 L10m3 Cfg.rZG gtZG
def c25 : Prop := Necessary L10 L10m3 Cfg.rZG gtZG
def c26 : Prop :=
  Analysis L10 L10m4 Cfg.rZG ∧ Necessary L10 L10m4 Cfg.rZG ltZG ∧ Compose L10 L10m4 Cfg.rZG ltZG
def c27 : Prop := Necessary L10 L10m4 Cfg.rZG ltZG
def c28 : Prop := Analysis L10 L10m5 Cfg.rZG
/-- `ΘB` (`B = P d` beyond `Θ`) a mean proportional between `EΘ` and `ΘΓ`: greatest ratio, and two lines,
one on each side of `HB`, for a less ratio. -/
def c29 : Prop :=
  ∀ c, L10 c → ∀ θ, Collinear ℝ ({c.Zp, c.Hp, c.P θ} : Set Pt) → ∀ d, d < θ →
    dist (c.P θ) (c.P d) ^ 2 = dist (c.P θ) (c.P c.a) * dist (c.P θ) c.Gm → ∀ yd, c.Through d yd →
    (∀ x y, L10m5 c x y → c.Through x y → x ≠ d → c.rZG x y < c.rZG d yd) ∧
    (∀ N₁ N₂ O₁ O₂ : Pt, N₁ ≠ N₂ → O₁ ≠ O₂ → dist N₁ N₂ / dist O₁ O₂ < c.rZG d yd →
      ComposeTwo c L10m5 Cfg.rZG N₁ N₂ O₁ O₂ (fun _ y => y < yd) (fun _ y => yd < y))

/-! ## Locus 11 -/

def L11 (c : Cfg) : Prop :=
  0 < c.a ∧ c.a < c.g ∧ 0 < c.b ∧ c.b < c.z ∧ Collinear ℝ ({c.Zp, c.Hp, c.Gm} : Set Pt)
def L11m1 : Mode := fun c x y => c.g < x ∧ c.b < y ∧ y < c.z
def L11m2 : Mode := fun c x y => c.a < x ∧ x < c.g ∧ c.z < y
def L11m3 : Mode := fun c x y => 0 < x ∧ x < c.a ∧ y < 0
def L11m4 : Mode := fun c x y => x < 0 ∧ 0 < y ∧ y < c.b
/-- `ZΔ : EΓ`. -/
def lim11 (c : Cfg) : ℝ := dist c.Zp (c.Q c.b) / dist (c.P c.a) c.Gm

def c30 : Prop :=
  Analysis L11 L11m1 Cfg.rZG ∧ Necessary L11 L11m1 Cfg.rZG (fun c r => r < lim11 c)
def c31 : Prop := Necessary L11 L11m1 Cfg.rZG (fun c r => r < lim11 c)
def c32 : Prop :=
  Necessary L11 L11m2 Cfg.rZG (fun c r => lim11 c < r) ∧
    Compose L11 L11m2 Cfg.rZG (fun c r => lim11 c < r)
def c33 : Prop :=
  Analysis L11 L11m3 Cfg.rZG ∧ Necessary L11 L11m3 Cfg.rZG gtZG ∧ Compose L11 L11m3 Cfg.rZG gtZG
def c34 : Prop := Necessary L11 L11m3 Cfg.rZG gtZG
def c35 : Prop :=
  Analysis L11 L11m4 Cfg.rZG ∧ Necessary L11 L11m4 Cfg.rZG ltZG ∧ Compose L11 L11m4 Cfg.rZG ltZG
def c36 : Prop := Necessary L11 L11m4 Cfg.rZG ltZG

/-! ## Locus 12 -/

def L12 (c : Cfg) : Prop :=
  0 < c.a ∧ c.a < c.g ∧ 0 < c.b ∧ c.b < c.z ∧
    ∃ θ, c.g < θ ∧ Collinear ℝ ({c.Zp, c.Hp, c.P θ} : Set Pt)
def L12m1 : Mode := fun c x y => x < 0 ∧ 0 < y ∧ y < c.b
def L12m2 : Mode := fun c x y => 0 < x ∧ x < c.a ∧ y < 0
def L12m3 : Mode := fun c x y => c.a < x ∧ x < c.g ∧ c.z < y
def L12m4 : Mode := fun c x y => c.g < x ∧ c.z < y
def L12m5 : Mode := fun c x y => c.g < x ∧ c.b < y ∧ y < c.z

def c37 : Prop :=
  Analysis L12 L12m1 Cfg.rZG ∧ Necessary L12 L12m1 Cfg.rZG ltZG ∧ Compose L12 L12m1 Cfg.rZG ltZG
def c38 : Prop := Necessary L12 L12m1 Cfg.rZG ltZG
def c39 : Prop :=
  Analysis L12 L12m2 Cfg.rZG ∧ Necessary L12 L12m2 Cfg.rZG gtZG ∧ Compose L12 L12m2 Cfg.rZG gtZG
def c40 : Prop := Necessary L12 L12m2 Cfg.rZG gtZG
def c41 : Prop := Analysis L12 L12m3 Cfg.rZG
/-- `ΘK` (`K = P k` between `E` and `Γ`) a mean proportional between `ΘE` and `ΘΓ`: least ratio, and two lines
for a greater ratio, cutting from `EK` and `KΓ`. -/
def c42 : Prop :=
  ∀ c, L12 c → ∀ θ, Collinear ℝ ({c.Zp, c.Hp, c.P θ} : Set Pt) → ∀ k, c.a < k → k < c.g →
    dist (c.P θ) (c.P k) ^ 2 = dist (c.P θ) (c.P c.a) * dist (c.P θ) c.Gm → ∀ yk, c.Through k yk →
    (∀ x y, L12m3 c x y → c.Through x y → x ≠ k → c.rZG k yk < c.rZG x y) ∧
    (∀ N₁ N₂ O₁ O₂ : Pt, N₁ ≠ N₂ → O₁ ≠ O₂ → c.rZG k yk < dist N₁ N₂ / dist O₁ O₂ →
      ComposeTwo c L12m3 Cfg.rZG N₁ N₂ O₁ O₂ (fun x _ => x < k) (fun x _ => k < x))
def c43 : Prop := Analysis L12 L12m4 Cfg.rZG ∧ Compose L12 L12m4 Cfg.rZG any
def c44 : Prop := Analysis L12 L12m5 Cfg.rZG
/-- `ΘA` (`A = P d` beyond `Θ`) a mean proportional between `ΘE` and `ΘΓ`: greatest ratio, and two lines,
one on each side of `HA`, for a less ratio. -/
def c45 : Prop :=
  ∀ c, L12 c → ∀ θ, Collinear ℝ ({c.Zp, c.Hp, c.P θ} : Set Pt) → ∀ d, θ < d →
    dist (c.P θ) (c.P d) ^ 2 = dist (c.P θ) (c.P c.a) * dist (c.P θ) c.Gm → ∀ yd, c.Through d yd →
    (∀ x y, L12m5 c x y → c.Through x y → x ≠ d → c.rZG x y < c.rZG d yd) ∧
    (∀ N₁ N₂ O₁ O₂ : Pt, N₁ ≠ N₂ → O₁ ≠ O₂ → dist N₁ N₂ / dist O₁ O₂ < c.rZG d yd →
      ComposeTwo c L12m5 Cfg.rZG N₁ N₂ O₁ O₂ (fun x _ => x < d) (fun x _ => d < x))

/-! ## Locus 13 -/

def L13 (c : Cfg) : Prop :=
  0 < c.a ∧ c.a < c.g ∧ 0 < c.b ∧ c.b < c.z ∧
    ∃ θ, 0 < θ ∧ θ < c.g ∧ Collinear ℝ ({c.Zp, c.Hp, c.P θ} : Set Pt)
def L13m1 : Mode := fun c x y => c.a < x ∧ c.z < y
def L13m2 : Mode := fun c x y => c.a < x ∧ x < c.g ∧ c.b < y ∧ y < c.z
def L13m3 : Mode := fun c x y => c.g < x ∧ c.b < y ∧ y < c.z
def L13m4 : Mode := fun c x y => 0 < x ∧ x < c.a ∧ y < 0

def c46 : Prop := Analysis L13 L13m1 Cfg.rZG ∧ Compose L13 L13m1 Cfg.rZG any
def c47 : Prop := Analysis L13 L13m2 Cfg.rZG ∧ Compose L13 L13m2 Cfg.rZG any
def c48 : Prop := Analysis L13 L13m3 Cfg.rZG ∧ Compose L13 L13m3 Cfg.rZG any
def c49 : Prop :=
  Analysis L13 L13m4 Cfg.rZG ∧ Necessary L13 L13m4 Cfg.rZG gtZG ∧ Compose L13 L13m4 Cfg.rZG gtZG
def c50 : Prop := Necessary L13 L13m4 Cfg.rZG gtZG

end OldestOpen.Listed.r4u04.Blind
