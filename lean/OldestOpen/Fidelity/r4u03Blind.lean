import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Apollonius, *Cutting off of a Ratio*, Book II (Halley 1706), Loci 1–7: blind statements

Conventions (not fixed by the rules):

* The two given lines are `AB` and `ΔE` (`D` for Δ), meeting at `M`, with `M` strictly between `A`, `B` and
  between `D`, `E`. The given point `Γ` lies on ray `MA` (`Sbtw ℝ Γ M B`), `Z` on ray `ME` (`Sbtw ℝ Z M D`); this is
  forced by the case lists of Loci 1–2 ("ΓB, ZE; ΓB, ZM; ...", "ΓM, MZ").
  Locus 1: `H` inside angle `ΔMB`; Loci 2–6: `H` inside angle `EMB`. Locus 7: `Γ`, `Z` are where the parallels
  through `H` meet the lines (`H = Γ + (Z - M)`).
* A line through `H` cuts `AB` at `P` and `ΔE` at `N` (`Cut`). Every solution set is indexed by `P` (distinct lines
  through `H` meet `AB` in distinct points). Ratios are written in the source's order: `rAB` = (segment on `AB`) :
  (segment on `ΔE`) as in Loci 1–4, `rDE` the reverse as in Loci 4 (Case 5), 5, 6.
* "Segment from Γ toward B" is the open ray from `Γ` in the direction `B - M`; a segment "ΓM" is the closed segment
  (the line `HM` belongs to the cases that the text lets it solve). For Loci 3–6 the five (four) cases are not named
  in words; each is identified from its reduction and determinations (checked numerically): the cases go round
  the pencil of lines through `H`.
* Auxiliary points: `K` where the parallel through `H` to `AB` meets `ΔE`; `Θ` where `ΓH` meets `ΔE` (Loci 2, 3);
  `X` where `HZ` meets `AB` (Loci 4, 5; the text's Σ in Case 2 and Θ in Cases 3, 5 of Locus 4); `F` where the
  parallel through `H` to `ΔE` meets `AB`.
* A ratio is given (R14) when it is the ratio of two distances between given points; "the line is given" means each
  solution point is `Constructible` from the data `S`. Analyses are stated as `Given`, compositions without limits as
  `Always ∧ Given`, determinations with `Greatest` / `Least`, and compositions with limits by counting solutions.
-/

namespace OldestOpen.Listed.r4u03.Blind

open EuclideanGeometry OldestOpen.Euclid

/-- Open ray from `O` in direction `u`. -/
def DRay (O u : Pt) : Set Pt := {P | ∃ t : ℝ, 0 < t ∧ P = O + t • u}

/-- Closed ray from `O` in direction `u`. -/
def CRay (O u : Pt) : Set Pt := {P | ∃ t : ℝ, 0 ≤ t ∧ P = O + t • u}

/-- `H` strictly inside the angle `XMY`. -/
def InAngle (M X Y H : Pt) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ H = M + s • (X - M) + t • (Y - M)

/-- The given lines `AB`, `ΔE` meet at `M`; `Γ` on ray `MA`, `Z` on ray `ME`. -/
def Frame (A B D E M Γ Z : Pt) : Prop :=
  Sbtw ℝ A M B ∧ Sbtw ℝ D M E ∧ ¬ Collinear ℝ {A, B, E} ∧ Sbtw ℝ Γ M B ∧ Sbtw ℝ Z M D

/-- The given points belong to the data. -/
def Data (S : Set Pt) (A B D E Γ Z H : Pt) : Prop :=
  A ∈ S ∧ B ∈ S ∧ D ∈ S ∧ E ∈ S ∧ Γ ∈ S ∧ Z ∈ S ∧ H ∈ S

/-- A ratio is given: the ratio of two positive distances between given points. -/
def GivenRatio (S : Set Pt) (r : ℝ) : Prop :=
  ∃ a b c d : Pt, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ a ≠ b ∧ c ≠ d ∧ r = dist a b / dist c d

/-- A line through `H` meets `AB` at `P` and `ΔE` at `N`. -/
def Cut (A B D E H P N : Pt) : Prop :=
  P ∈ line[ℝ, A, B] ∧ N ∈ line[ℝ, D, E] ∧ Collinear ℝ {H, P, N}

noncomputable def rAB (Γ Z : Pt) (P N : Pt) : ℝ := dist Γ P / dist Z N
noncomputable def rDE (Γ Z : Pt) (P N : Pt) : ℝ := dist Z N / dist Γ P

/-- Solutions (indexed by the point on `AB`) cutting ratio `r`, with `P ∈ U`, `N ∈ V`. -/
def Sol (A B D E H : Pt) (U V : Set Pt) (ρ : Pt → Pt → ℝ) (r : ℝ) : Set Pt :=
  {P | P ∈ U ∧ ∃ N ∈ V, Cut A B D E H P N ∧ ρ P N = r}

/-- The analysis: every solution for a given ratio is given. -/
def Given (S : Set Pt) (sol : ℝ → Set Pt) : Prop :=
  ∀ r, GivenRatio S r → ∀ P ∈ sol r, Constructible S P

/-- No limits: every ratio can be cut. -/
def Always (sol : ℝ → Set Pt) : Prop := ∀ r : ℝ, 0 < r → (sol r).Nonempty

/-- The line `H P₀ N₀` cuts a greater ratio than any other line through `H` meeting the regions. -/
def Greatest (A B D E H : Pt) (U V : Set Pt) (ρ : Pt → Pt → ℝ) (P₀ N₀ : Pt) : Prop :=
  Cut A B D E H P₀ N₀ ∧
    ∀ P N, P ∈ U → N ∈ V → Cut A B D E H P N → P ≠ P₀ → ρ P N < ρ P₀ N₀

/-- The line `H P₀ N₀` cuts a smaller ratio than any other line through `H` meeting the regions. -/
def Least (A B D E H : Pt) (U V : Set Pt) (ρ : Pt → Pt → ℝ) (P₀ N₀ : Pt) : Prop :=
  Cut A B D E H P₀ N₀ ∧
    ∀ P N, P ∈ U → N ∈ V → Cut A B D E H P N → P ≠ P₀ → ρ P₀ N₀ < ρ P N

/-- `K`: the parallel through `H` to `AB` meets `ΔE` at `K`. -/
def Par (D E M B H K : Pt) : Prop := K ∈ line[ℝ, D, E] ∧ ∃ t : ℝ, H = K + t • (B - M)

/-- `F`: the parallel through `H` to `ΔE` meets `AB` at `F`. -/
def Foot (A B M E H F : Pt) : Prop := F ∈ line[ℝ, A, B] ∧ ∃ t : ℝ, H = F + t • (E - M)

/-- `Θ`: the line `ΓH` meets `ΔE` at `Θ`. -/
def ThetaPt (D E Γ H Θ : Pt) : Prop := Θ ∈ line[ℝ, D, E] ∧ Collinear ℝ {Γ, H, Θ}

/-- `X`: the line `HZ` meets `AB` at `X`. -/
def XPt (A B H Z X : Pt) : Prop := X ∈ line[ℝ, A, B] ∧ Collinear ℝ {H, Z, X}

def Loc1 (S : Set Pt) (A B D E M Γ Z H : Pt) : Prop :=
  Frame A B D E M Γ Z ∧ InAngle M D B H ∧ Data S A B D E Γ Z H

/-- Locus 2: the parallel through `H` to `AB` falls on `Z`. -/
def Loc2 (S : Set Pt) (A B D E M Γ Z H : Pt) : Prop :=
  Frame A B D E M Γ Z ∧ InAngle M E B H ∧ (∃ t : ℝ, H = Z + t • (B - M)) ∧ Data S A B D E Γ Z H

/-- Locus 3: the parallel meets `ΔE` at `K` between `Z` and `M`. -/
def Loc3 (S : Set Pt) (A B D E M Γ Z H K : Pt) : Prop :=
  Frame A B D E M Γ Z ∧ InAngle M E B H ∧ Par D E M B H K ∧ Sbtw ℝ M K Z ∧ Data S A B D E Γ Z H

/-- Locus 4: the parallel falls beyond `Z`; `HZ` meets `AB` at `X` beyond `Γ` (between `Γ` and `A`). -/
def Loc4 (S : Set Pt) (A B D E M Γ Z H K X : Pt) : Prop :=
  Frame A B D E M Γ Z ∧ InAngle M E B H ∧ Par D E M B H K ∧ Sbtw ℝ M Z K ∧ XPt A B H Z X ∧
    Sbtw ℝ X Γ M ∧ Data S A B D E Γ Z H

/-- Locus 5: `HZ` meets `AB` at `X` between `Γ` and `M`. -/
def Loc5 (S : Set Pt) (A B D E M Γ Z H K X : Pt) : Prop :=
  Frame A B D E M Γ Z ∧ InAngle M E B H ∧ Par D E M B H K ∧ Sbtw ℝ M Z K ∧ XPt A B H Z X ∧
    Sbtw ℝ Γ X M ∧ Data S A B D E Γ Z H

/-- Locus 6: `HZ` passes through `Γ`. -/
def Loc6 (S : Set Pt) (A B D E M Γ Z H K : Pt) : Prop :=
  Frame A B D E M Γ Z ∧ InAngle M E B H ∧ Par D E M B H K ∧ Sbtw ℝ M Z K ∧
    Collinear ℝ {H, Z, Γ} ∧ Data S A B D E Γ Z H

/-- Locus 7: `Γ`, `Z` are the feet of the parallels through `H`. -/
def Loc7 (S : Set Pt) (A B D E M Γ Z H : Pt) : Prop :=
  Sbtw ℝ A M B ∧ Sbtw ℝ D M E ∧ ¬ Collinear ℝ {A, B, E} ∧ Γ ∈ line[ℝ, A, B] ∧ Z ∈ line[ℝ, D, E] ∧
    Γ ≠ M ∧ Z ≠ M ∧ H = Γ + (Z - M) ∧ Data S A B D E Γ Z H

/-! ## Locus 1 -/

/-- L1 C5: segments from `ZΔ`, `ΓB`, ratio `ΓN : ZP`: always possible; the line is given. -/
def c01 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H : Pt), Loc1 S A B D E M Γ Z H →
    Always (Sol A B D E H (DRay Γ (B - M)) (DRay Z (D - M)) (rAB Γ Z)) ∧
    Given S (Sol A B D E H (DRay Γ (B - M)) (DRay Z (D - M)) (rAB Γ Z))

/-! ## Locus 2 -/

def c02 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H : Pt), Loc2 S A B D E M Γ Z H →
    Always (Sol A B D E H (DRay Γ (B - M)) (DRay Z (E - M)) (rAB Γ Z)) ∧
    Given S (Sol A B D E H (DRay Γ (B - M)) (DRay Z (E - M)) (rAB Γ Z))

def c03 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H : Pt), Loc2 S A B D E M Γ Z H →
    Always (Sol A B D E H (DRay Γ (A - M)) (DRay Z (D - M)) (rAB Γ Z)) ∧
    Given S (Sol A B D E H (DRay Γ (A - M)) (DRay Z (D - M)) (rAB Γ Z))

def c04 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H : Pt), Loc2 S A B D E M Γ Z H →
    Given S (Sol A B D E H (segment ℝ Γ M) (segment ℝ Z M) (rAB Γ Z))

/-- L2 C3 determination. -/
def c05 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H Θ : Pt), Loc2 S A B D E M Γ Z H → ThetaPt D E Γ H Θ →
    (dist Θ M ≤ dist Z Θ → Greatest A B D E H (segment ℝ Γ M) Set.univ (rAB Γ Z) M M) ∧
    (dist Z Θ < dist Θ M → ∀ N O : Pt, N ∈ segment ℝ Θ M → dist Θ N = dist Z Θ →
      O ∈ line[ℝ, A, B] → Collinear ℝ {H, N, O} →
      Greatest A B D E H (segment ℝ Γ M) Set.univ (rAB Γ Z) O N ∧
      Least A B D E H (segment ℝ O M) Set.univ (rAB Γ Z) M M)

/-- L2 C3 composition. At `ΓM : MZ` with `ZΘ < ΘM` the source both says "one way" and that `HM` and a second
line solve; the detailed proof (two) is followed. -/
def c06 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H Θ : Pt), Loc2 S A B D E M Γ Z H → ThetaPt D E Γ H Θ →
    let sol := Sol A B D E H (segment ℝ Γ M) Set.univ (rAB Γ Z)
    let r₀ := dist Γ M / dist M Z
    (dist Θ M ≤ dist Z Θ →
      M ∈ sol r₀ ∧ (∀ r, r₀ < r → sol r = ∅) ∧ (∀ r, 0 < r → r < r₀ → (sol r).encard = 1)) ∧
    (dist Z Θ < dist Θ M → ∀ N O : Pt, N ∈ segment ℝ Θ M → dist Θ N = dist Z Θ →
      O ∈ line[ℝ, A, B] → Collinear ℝ {H, N, O} →
      let r₁ := dist Γ O / dist Z N
      sol r₁ = {O} ∧ (∀ r, r₁ < r → sol r = ∅) ∧ (∀ r, r₀ < r → r < r₁ → (sol r).encard = 2) ∧
      (M ∈ sol r₀ ∧ (sol r₀).encard = 2) ∧ (∀ r, 0 < r → r < r₀ → (sol r).encard = 1))

def c07 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H : Pt), Loc2 S A B D E M Γ Z H →
    Given S (Sol A B D E H (DRay Γ (B - M)) (DRay Z (D - M)) (rAB Γ Z))

/-- L2 C4 determination (lines meeting `MΔ`). -/
def c08 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H Θ : Pt), Loc2 S A B D E M Γ Z H → ThetaPt D E Γ H Θ →
    (dist Z Θ ≤ dist Θ M → Greatest A B D E H Set.univ (CRay M (D - M)) (rAB Γ Z) M M) ∧
    (dist Θ M < dist Z Θ → ∀ P Q : Pt, P ∈ CRay M (D - M) → dist Θ P = dist Z Θ →
      Q ∈ line[ℝ, A, B] → Collinear ℝ {H, P, Q} →
      Greatest A B D E H Set.univ (CRay M (D - M)) (rAB Γ Z) Q P ∧
      Least A B D E H Set.univ (segment ℝ M P) (rAB Γ Z) M M)

/-- L2 C4 composition ("not greater than ΓM:MZ: one solution", as the source says). -/
def c09 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H Θ : Pt), Loc2 S A B D E M Γ Z H → ThetaPt D E Γ H Θ →
    let sol := Sol A B D E H Set.univ (CRay M (D - M)) (rAB Γ Z)
    let r₀ := dist Γ M / dist M Z
    (dist Z Θ ≤ dist Θ M →
      sol r₀ = {M} ∧ (∀ r, r₀ < r → sol r = ∅) ∧ (∀ r, 0 < r → r < r₀ → (sol r).encard = 1)) ∧
    (dist Θ M < dist Z Θ → ∀ P Q : Pt, P ∈ CRay M (D - M) → dist Θ P = dist Z Θ →
      Q ∈ line[ℝ, A, B] → Collinear ℝ {H, P, Q} →
      let r₁ := dist Γ Q / dist Z P
      sol r₁ = {Q} ∧ (∀ r, r₁ < r → sol r = ∅) ∧ (∀ r, r₀ < r → r < r₁ → (sol r).encard = 2) ∧
      (∀ r, 0 < r → r ≤ r₀ → (sol r).encard = 1))

/-! ## Locus 3 (`m` = mean proportional between `ZΘ` and `ΘK`) -/

def c10 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K : Pt), Loc3 S A B D E M Γ Z H K →
    Always (Sol A B D E H Set.univ (DRay Z (E - M)) (rAB Γ Z)) ∧
    Given S (Sol A B D E H Set.univ (DRay Z (E - M)) (rAB Γ Z))

def c11 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K : Pt), Loc3 S A B D E M Γ Z H K →
    Given S (Sol A B D E H Set.univ (openSegment ℝ K Z) (rAB Γ Z))

def c12 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K Θ Bp A' : Pt), Loc3 S A B D E M Γ Z H K → ThetaPt D E Γ H Θ →
    Bp ∈ segment ℝ K Z → dist Θ Bp = Real.sqrt (dist Z Θ * dist Θ K) →
    A' ∈ line[ℝ, A, B] → Collinear ℝ {H, Bp, A'} →
    Least A B D E H Set.univ (openSegment ℝ K Z) (rAB Γ Z) A' Bp

def c13 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K Θ Bp A' : Pt), Loc3 S A B D E M Γ Z H K → ThetaPt D E Γ H Θ →
    Bp ∈ segment ℝ K Z → dist Θ Bp = Real.sqrt (dist Z Θ * dist Θ K) →
    A' ∈ line[ℝ, A, B] → Collinear ℝ {H, Bp, A'} →
    let sol := Sol A B D E H Set.univ (openSegment ℝ K Z) (rAB Γ Z)
    let r₁ := dist Γ A' / dist Z Bp
    sol r₁ = {A'} ∧ (∀ r, r < r₁ → sol r = ∅) ∧ (∀ r, r₁ < r → (sol r).encard = 2)

def c14 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K : Pt), Loc3 S A B D E M Γ Z H K →
    Always (Sol A B D E H (DRay Γ (A - M)) Set.univ (rAB Γ Z)) ∧
    Given S (Sol A B D E H (DRay Γ (A - M)) Set.univ (rAB Γ Z))

def c15 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K : Pt), Loc3 S A B D E M Γ Z H K →
    Given S (Sol A B D E H (segment ℝ Γ M) Set.univ (rAB Γ Z))

def c16 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K Θ : Pt), Loc3 S A B D E M Γ Z H K → ThetaPt D E Γ H Θ →
    (dist Θ M ≤ Real.sqrt (dist Z Θ * dist Θ K) →
      Greatest A B D E H (segment ℝ Γ M) Set.univ (rAB Γ Z) M M) ∧
    (Real.sqrt (dist Z Θ * dist Θ K) < dist Θ M → ∀ L L' : Pt, L ∈ segment ℝ Θ M →
      dist Θ L = Real.sqrt (dist Z Θ * dist Θ K) → L' ∈ line[ℝ, A, B] → Collinear ℝ {H, L, L'} →
      Greatest A B D E H (segment ℝ Γ M) Set.univ (rAB Γ Z) L' L ∧
      Least A B D E H Set.univ (segment ℝ L M) (rAB Γ Z) M M)

def c17 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K Θ : Pt), Loc3 S A B D E M Γ Z H K → ThetaPt D E Γ H Θ →
    let sol := Sol A B D E H (segment ℝ Γ M) Set.univ (rAB Γ Z)
    let r₀ := dist Γ M / dist M Z
    let m := Real.sqrt (dist Z Θ * dist Θ K)
    (dist Θ M ≤ m → sol r₀ = {M} ∧ (∀ r, 0 < r → r < r₀ → (sol r).encard = 1)) ∧
    (m < dist Θ M → ∀ L L' : Pt, L ∈ segment ℝ Θ M → dist Θ L = m → L' ∈ line[ℝ, A, B] →
      Collinear ℝ {H, L, L'} →
      let r₁ := dist Γ L' / dist Z L
      sol r₁ = {L'} ∧ (∀ r, r₁ < r → sol r = ∅) ∧ (∀ r, r₀ < r → r < r₁ → (sol r).encard = 2) ∧
      (M ∈ sol r₀ ∧ (sol r₀).encard = 2) ∧ (∀ r, 0 < r → r < r₀ → (sol r).encard = 1))

def c18 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K Θ : Pt), Loc3 S A B D E M Γ Z H K → ThetaPt D E Γ H Θ →
    Given S (Sol A B D E H Set.univ (CRay M (D - M)) (rAB Γ Z)) ∧
    (Real.sqrt (dist Z Θ * dist Θ K) ≤ dist Θ M →
      Greatest A B D E H Set.univ (CRay M (D - M)) (rAB Γ Z) M M) ∧
    (dist Θ M < Real.sqrt (dist Z Θ * dist Θ K) → ∀ L L' : Pt, Sbtw ℝ Θ M L →
      dist Θ L = Real.sqrt (dist Z Θ * dist Θ K) → L' ∈ line[ℝ, A, B] → Collinear ℝ {H, L, L'} →
      Greatest A B D E H Set.univ (CRay M (D - M)) (rAB Γ Z) L' L ∧
      Least A B D E H Set.univ (segment ℝ M L) (rAB Γ Z) M M)

def c19 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K Θ : Pt), Loc3 S A B D E M Γ Z H K → ThetaPt D E Γ H Θ →
    let sol := Sol A B D E H Set.univ (CRay M (D - M)) (rAB Γ Z)
    let r₀ := dist Γ M / dist M Z
    let m := Real.sqrt (dist Z Θ * dist Θ K)
    (m ≤ dist Θ M →
      sol r₀ = {M} ∧ (∀ r, r₀ < r → sol r = ∅) ∧ (∀ r, 0 < r → r < r₀ → (sol r).encard = 1)) ∧
    (dist Θ M < m → ∀ L L' : Pt, Sbtw ℝ Θ M L → dist Θ L = m → L' ∈ line[ℝ, A, B] →
      Collinear ℝ {H, L, L'} →
      let r₁ := dist Γ L' / dist Z L
      sol r₁ = {L'} ∧ (∀ r, r₁ < r → sol r = ∅) ∧ (∀ r, r₀ < r → r < r₁ → (sol r).encard = 2) ∧
      (∀ r, 0 < r → r < r₀ → (sol r).encard = 1) ∧ (sol r₀).encard = 2)

/-! ## Locus 4 (`m` = mean proportional between `XF` and `XΓ`) -/

def c20 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc4 S A B D E M Γ Z H K X →
    Always (Sol A B D E H Set.univ (DRay K (E - M)) (rAB Γ Z)) ∧
    Given S (Sol A B D E H Set.univ (DRay K (E - M)) (rAB Γ Z))

def c21 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc4 S A B D E M Γ Z H K X →
    Given S (Sol A B D E H Set.univ (CRay M (D - M)) (rAB Γ Z))

def c22 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X F : Pt), Loc4 S A B D E M Γ Z H K X → Foot A B M E H F →
    (Real.sqrt (dist X F * dist X Γ) ≤ dist X M →
      Greatest A B D E H Set.univ (CRay M (D - M)) (rAB Γ Z) M M) ∧
    (dist X M < Real.sqrt (dist X F * dist X Γ) → ∀ N L : Pt, N ∈ line[ℝ, A, B] → Sbtw ℝ X M N →
      dist X N = Real.sqrt (dist X F * dist X Γ) → L ∈ line[ℝ, D, E] → Collinear ℝ {H, N, L} →
      Greatest A B D E H Set.univ (CRay M (D - M)) (rAB Γ Z) N L ∧
      Least A B D E H (segment ℝ M N) Set.univ (rAB Γ Z) M M)

def c23 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X F : Pt), Loc4 S A B D E M Γ Z H K X → Foot A B M E H F →
    let sol := Sol A B D E H Set.univ (CRay M (D - M)) (rAB Γ Z)
    let r₀ := dist Γ M / dist M Z
    let m := Real.sqrt (dist X F * dist X Γ)
    (m ≤ dist X M →
      M ∈ sol r₀ ∧ (∀ r, r₀ < r → sol r = ∅) ∧ (∀ r, 0 < r → r < r₀ → (sol r).encard = 1)) ∧
    (dist X M < m → ∀ N L : Pt, N ∈ line[ℝ, A, B] → Sbtw ℝ X M N → dist X N = m →
      L ∈ line[ℝ, D, E] → Collinear ℝ {H, N, L} →
      let r₁ := dist Γ N / dist Z L
      sol r₁ = {N} ∧ (∀ r, r₁ < r → sol r = ∅) ∧ (∀ r, r₀ < r → r < r₁ → (sol r).encard = 2) ∧
      (∀ r, 0 < r → r < r₀ → (sol r).encard = 1))

def c24 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc4 S A B D E M Γ Z H K X →
    Given S (Sol A B D E H (segment ℝ Γ M) Set.univ (rAB Γ Z))

def c25 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X F : Pt), Loc4 S A B D E M Γ Z H K X → Foot A B M E H F →
    (dist X M ≤ Real.sqrt (dist X F * dist X Γ) →
      Greatest A B D E H (segment ℝ Γ M) Set.univ (rAB Γ Z) M M) ∧
    (Real.sqrt (dist X F * dist X Γ) < dist X M → ∀ N L : Pt, N ∈ segment ℝ X M →
      dist X N = Real.sqrt (dist X F * dist X Γ) → L ∈ line[ℝ, D, E] → Collinear ℝ {H, N, L} →
      Greatest A B D E H (segment ℝ Γ M) Set.univ (rAB Γ Z) N L ∧
      Least A B D E H (segment ℝ N M) Set.univ (rAB Γ Z) M M)

def c26 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X F : Pt), Loc4 S A B D E M Γ Z H K X → Foot A B M E H F →
    let sol := Sol A B D E H (segment ℝ Γ M) Set.univ (rAB Γ Z)
    let r₀ := dist Γ M / dist M Z
    let m := Real.sqrt (dist X F * dist X Γ)
    (dist X M ≤ m →
      sol r₀ = {M} ∧ (∀ r, r₀ < r → sol r = ∅) ∧ (∀ r, 0 < r → r < r₀ → (sol r).encard = 1)) ∧
    (m < dist X M → ∀ N L : Pt, N ∈ segment ℝ X M → dist X N = m → L ∈ line[ℝ, D, E] →
      Collinear ℝ {H, N, L} →
      let r₁ := dist Γ N / dist Z L
      sol r₁ = {N} ∧ (∀ r, r₁ < r → sol r = ∅) ∧ (∀ r, r₀ < r → r < r₁ → (sol r).encard = 2) ∧
      (∀ r, 0 < r → r < r₀ → (sol r).encard = 1) ∧ (M ∈ sol r₀ ∧ (sol r₀).encard = 2))

def c27 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc4 S A B D E M Γ Z H K X →
    Always (Sol A B D E H (openSegment ℝ X Γ) Set.univ (rAB Γ Z)) ∧
    Given S (Sol A B D E H (openSegment ℝ X Γ) Set.univ (rAB Γ Z))

def c28 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc4 S A B D E M Γ Z H K X →
    Given S (Sol A B D E H (DRay X (A - M)) Set.univ (rDE Γ Z))

def c29 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X F N L : Pt), Loc4 S A B D E M Γ Z H K X → Foot A B M E H F →
    N ∈ line[ℝ, A, B] → Sbtw ℝ N X Γ → dist X N = Real.sqrt (dist X F * dist X Γ) →
    L ∈ line[ℝ, D, E] → Collinear ℝ {H, N, L} →
    Greatest A B D E H (DRay X (A - M)) Set.univ (rDE Γ Z) N L

def c30 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X F N L : Pt), Loc4 S A B D E M Γ Z H K X → Foot A B M E H F →
    N ∈ line[ℝ, A, B] → Sbtw ℝ N X Γ → dist X N = Real.sqrt (dist X F * dist X Γ) →
    L ∈ line[ℝ, D, E] → Collinear ℝ {H, N, L} →
    let sol := Sol A B D E H (DRay X (A - M)) Set.univ (rDE Γ Z)
    let r₁ := dist Z L / dist Γ N
    sol r₁ = {N} ∧ (∀ r, r₁ < r → sol r = ∅) ∧ (∀ r, 0 < r → r < r₁ → (sol r).encard = 2)

/-! ## Locus 5 (ratio `ZN : ΓP`) -/

def c31 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc5 S A B D E M Γ Z H K X →
    Always (Sol A B D E H (DRay Γ (A - M)) Set.univ (rDE Γ Z)) ∧
    Given S (Sol A B D E H (DRay Γ (A - M)) Set.univ (rDE Γ Z))

def c32 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc5 S A B D E M Γ Z H K X →
    Always (Sol A B D E H (openSegment ℝ Γ X) Set.univ (rDE Γ Z)) ∧
    Given S (Sol A B D E H (openSegment ℝ Γ X) Set.univ (rDE Γ Z))

def c33 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc5 S A B D E M Γ Z H K X →
    Given S (Sol A B D E H (segment ℝ X M) Set.univ (rDE Γ Z))

def c34 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc5 S A B D E M Γ Z H K X →
    Greatest A B D E H (segment ℝ X M) Set.univ (rDE Γ Z) M M

def c35 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc5 S A B D E M Γ Z H K X →
    let sol := Sol A B D E H (segment ℝ X M) Set.univ (rDE Γ Z)
    let r₀ := dist Z M / dist Γ M
    sol r₀ = {M} ∧ (∀ r, r₀ < r → sol r = ∅) ∧ (∀ r, 0 < r → r < r₀ → (sol r).encard = 1)

def c36 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc5 S A B D E M Γ Z H K X →
    Given S (Sol A B D E H Set.univ (CRay M (D - M)) (rDE Γ Z))

def c37 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc5 S A B D E M Γ Z H K X →
    Least A B D E H Set.univ (CRay M (D - M)) (rDE Γ Z) M M

def c38 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc5 S A B D E M Γ Z H K X →
    let sol := Sol A B D E H Set.univ (CRay M (D - M)) (rDE Γ Z)
    let r₀ := dist Z M / dist Γ M
    sol r₀ = {M} ∧ (∀ r, r < r₀ → sol r = ∅) ∧ (∀ r, r₀ < r → (sol r).encard = 1)

def c39 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K X : Pt), Loc5 S A B D E M Γ Z H K X →
    Always (Sol A B D E H Set.univ (DRay K (E - M)) (rDE Γ Z)) ∧
    Given S (Sol A B D E H Set.univ (DRay K (E - M)) (rDE Γ Z))

/-! ## Locus 6 (ratio `ZN : ΓP`; `F` is the text's N in Case 1) -/

def c40 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K F : Pt), Loc6 S A B D E M Γ Z H K → Foot A B M E H F →
    (∀ r : ℝ, 0 < r →
      ((Sol A B D E H (DRay Γ (A - M)) Set.univ (rDE Γ Z) r).Nonempty ↔ r < dist K Z / dist Γ F)) ∧
    Given S (Sol A B D E H (DRay Γ (A - M)) Set.univ (rDE Γ Z))

def c41 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K F : Pt), Loc6 S A B D E M Γ Z H K → Foot A B M E H F →
    ∀ P N : Pt, P ∈ DRay Γ (A - M) → Cut A B D E H P N → rDE Γ Z P N < dist K Z / dist Γ F

def c42 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K : Pt), Loc6 S A B D E M Γ Z H K →
    Given S (Sol A B D E H (segment ℝ Γ M) Set.univ (rDE Γ Z))

def c43 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K : Pt), Loc6 S A B D E M Γ Z H K →
    Greatest A B D E H (segment ℝ Γ M) Set.univ (rDE Γ Z) M M

def c44 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K : Pt), Loc6 S A B D E M Γ Z H K →
    let sol := Sol A B D E H (segment ℝ Γ M) Set.univ (rDE Γ Z)
    let r₀ := dist Z M / dist Γ M
    sol r₀ = {M} ∧ (∀ r, r₀ < r → sol r = ∅) ∧ (∀ r, 0 < r → r < r₀ → (sol r).encard = 1)

def c45 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K : Pt), Loc6 S A B D E M Γ Z H K →
    Given S (Sol A B D E H Set.univ (CRay M (D - M)) (rDE Γ Z))

/-- "Lines meeting the whole MB" read as the lines of this case (meeting `MΔ`); over all of ray `MB` the claim
fails for the Case 4 lines. -/
def c46 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K : Pt), Loc6 S A B D E M Γ Z H K →
    Least A B D E H Set.univ (CRay M (D - M)) (rDE Γ Z) M M

def c47 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K : Pt), Loc6 S A B D E M Γ Z H K →
    let sol := Sol A B D E H Set.univ (CRay M (D - M)) (rDE Γ Z)
    let r₀ := dist Z M / dist Γ M
    sol r₀ = {M} ∧ (∀ r, r < r₀ → sol r = ∅) ∧ (∀ r, r₀ < r → (sol r).encard = 1)

def c48 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H K : Pt), Loc6 S A B D E M Γ Z H K →
    Always (Sol A B D E H Set.univ (DRay K (E - M)) (rDE Γ Z)) ∧
    Given S (Sol A B D E H Set.univ (DRay K (E - M)) (rDE Γ Z))

/-! ## Locus 7 -/

/-- C1: cut points beyond `Γ` and `Z` (away from `M`), ratio `ZB : AΓ`; `ZB·AΓ = ZH·HΓ`. -/
def c49 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H : Pt), Loc7 S A B D E M Γ Z H →
    (∀ P N : Pt, P ∈ DRay Γ (Γ - M) → N ∈ DRay Z (Z - M) → Cut A B D E H P N →
      dist Z N * dist P Γ = dist Z H * dist H Γ) ∧
    Always (Sol A B D E H (DRay Γ (Γ - M)) (DRay Z (Z - M)) (rDE Γ Z)) ∧
    Given S (Sol A B D E H (DRay Γ (Γ - M)) (DRay Z (Z - M)) (rDE Γ Z))

/-- C2: `A` between `Γ` and `M`, `K` beyond `M`, ratio `ΓA : KZ`; `ΓA·KZ = ΓM·MZ`; the ratio must be less than
`ΓM : MZ`, and then one line only. -/
def c50 : Prop :=
  ∀ (S : Set Pt) (A B D E M Γ Z H : Pt), Loc7 S A B D E M Γ Z H →
    let sol := Sol A B D E H (openSegment ℝ Γ M) (DRay M (M - Z)) (rAB Γ Z)
    (∀ P N : Pt, P ∈ openSegment ℝ Γ M → N ∈ DRay M (M - Z) → Cut A B D E H P N →
      dist Γ P * dist N Z = dist Γ M * dist M Z) ∧
    (∀ r, ∀ P ∈ sol r, r < dist Γ M / dist M Z) ∧
    (∀ r, 0 < r → r < dist Γ M / dist M Z → (sol r).encard = 1) ∧
    Given S sol

end OldestOpen.Listed.r4u03.Blind
